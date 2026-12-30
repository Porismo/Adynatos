"""Reductions between polynomial equations, and facade for full-context AND/OR search.

Two layers:
  1. Single-equation scaling/mirror chain search (`discover`, `pulled`, `emit`) aimed at
     typed curve methods (`quadratic_identity`, etc.).
  2. Full-context AND/OR solver (`andor.py`) and Lean emitter (`andor_emit.py`),
     re-exported here (`discover_context`, `solve_context`, `emit_context`) for
     backward compatibility.
"""
import math

import andor
from andor import (
    ANDOR_DEPTH, ANDOR_NODES, MAX_DIVISOR_CONST, MAX_INTERVAL_SPLIT,
    _collect_andor_leaves, _ctx_canonical_key, _find_divisor_const, _find_elimination,
    _find_interval_split, _find_product_zero, _find_shear, _find_translation,
    _has_small_mod_obstruction, _is_native_alias_residue, _parse_ctx, _solve_component,
    _sub_ctx, _try_leaf, _var_priority, discover_context, solve_context,
)
import andor_emit
from andor_emit import _emit_andor_node, _poly_to_residue_form, emit_context
import exhaustive
import jump

DEPTH = 2          # reductions in one chain
LIMIT = 10 ** 6    # largest leading coefficient that is scaled away


def mirror(poly, v):
    """Q(v) = P(-v)."""
    image = {t: c * (-1) ** t.count(v) for t, c in poly.items()}
    return dict(kind='mirror', variable=v, factor=-1, multiplier=1, image=image)


def least_root(a, n):
    """The least b > 0 with a | b^n."""
    b, p = 1, 2
    while p * p <= a:
        e = 0
        while a % p == 0:
            a, e = a // p, e + 1
        b *= p ** -(-e // n)
        p += 1
    return b * a


def scaling(poly, v):
    """The monic Q(V) = (b^n/a) * P(V/b) for the least b > 0 that keeps Q integral, or None.

    P must have one term of top degree n >= 2 in v, the pure power a*v^n with
    1 < |a| <= LIMIT. Q is monic in V when a divides b^n. The coefficient of v^k stays an
    integer when a divides b^(n-k) times it, which holds exactly for the multiples of one
    number. So the least b is a least common multiple, and b = |a| always works. A larger
    b gives the same equation on a coarser lattice: for b' = k*b the image is
    k^n * Q(V/k), and an integer root of that monic polynomial is k times one of Q."""
    n = max(t.count(v) for t in poly)
    if n < 2 or [t for t in poly if t.count(v) == n] != [v * n]:
        return None
    a = poly[v * n]
    if not 1 < abs(a) <= LIMIT:
        return None
    b = least_root(abs(a), n)
    for t, coef in poly.items():
        if t.count(v) < n:
            b = math.lcm(b, least_root(abs(a) // math.gcd(a, coef), n - t.count(v)))
    c = b ** n // a
    image = {t: c * coef // b ** t.count(v) for t, coef in poly.items()}
    return dict(kind='scale', variable=v, factor=b, multiplier=c, image=image)


def images(poly, read):
    """The reductions of a polynomial: the scaling of each variable, then the mirrors.

    A scaling serves to make an equation readable, and its image holds the solutions on a
    coarser lattice. So it is left out when a typed method already reads the polynomial."""
    letters = sorted({v for t in poly for v in t})
    for v in letters:
        step = None if read else scaling(poly, v)
        if step:
            yield step
    for v in letters:
        yield mirror(poly, v)


def shape(poly):
    """The polynomial up to its overall sign."""
    return min(tuple(sorted(poly.items())), tuple(sorted((t, -c) for t, c in poly.items())))


def tree(poly, index):
    """The polynomial as Lean reports one, with each letter at its binder."""
    total = None
    for term, c in poly.items():
        node = c
        for v in sorted(set(term)):
            k = term.count(v)
            node = ['*', node, ['var', index[v]] if k == 1 else ['^', ['var', index[v]], k]]
        total = node if total is None else ['+', total, node]
    return 0 if total is None else total


def statement(poly, variables):
    return f'∀ {" ".join(variables)} : ℤ, {exhaustive.equation(poly)} → False'


def reread(seed, letters):
    """The polynomial a seed refutes, in the letters of the binders it names."""
    if len(seed['variables']) != len(seed['args']):
        return None
    names = {own: letters[i] for own, i in zip(seed['variables'], seed['args'])}
    return {''.join(sorted(names[v] for v in t)): c for t, c in seed['poly'].items()}


def close(poly, node, letters, typed, searched):
    """The first typed method that takes the image, has not searched it and finds a seed."""
    image, substitution, multiplier, steps = node
    index = {v: i for i, v in enumerate(letters)}
    for method in typed:
        reading = method.view(image)
        if reading is None or method.key(reading) in searched[method.name]:
            continue
        searched[method.name].add(method.key(reading))
        seed = method.find(dict(id='', polynomials=[tree(image, index)], divides=[]))
        if seed is None or reread(seed, letters) != image:
            continue
        # The composed step applies the method's step, so that step must refute the image as read.
        inner, _ = method.module.emit(seed['poly'], seed['variables'], seed['plan'])
        if inner != statement(seed['poly'], seed['variables']):
            continue
        if jump.substitute(image, substitution) != {t: multiplier * c for t, c in poly.items()}:
            continue
        return dict(steps=steps, multiplier=multiplier, image=image,
                    arguments=[substitution[letters[i]] for i in seed['args']], seed=seed)
    return None


def restrict(poly, node, letters, typed, searched):
    """The first typed method with a plan for the polynomial from a scaled image, read on
    the classes that the substitution reaches."""
    image, substitution, multiplier, steps = node
    if not any(step['kind'] == 'scale' for step in steps):
        return None
    for method in typed:
        reading = None if method.given is None else method.view(image)
        if reading is None or method.key(reading) in searched[method.name]:
            continue
        searched[method.name].add(method.key(reading))
        plan = method.given(poly, image, substitution, multiplier)
        if plan:
            return dict(method=method.name, plan=plan, steps=steps)
    return None


def search(poly, letters, typed, depth=DEPTH, close=close):
    """A chain of at most `depth` reductions that ends in the seed of a typed method.

    `letters` holds the letter of each binder, in order. The direct pass has already run
    every method on the polynomial, so its own readings count as searched."""
    searched = {method.name: set() for method in typed}
    for method in typed:
        reading = method.view(poly)
        if reading is not None:
            searched[method.name].add(method.key(reading))
    seen = {shape(poly)}
    frontier = [(poly, {v: {v: 1} for v in letters}, 1, [])]
    for _ in range(depth):
        following = []
        for image, substitution, multiplier, steps in frontier:
            read = any(method.view(image) is not None for method in typed)
            for step in images(image, read):
                if shape(step['image']) in seen:
                    continue
                seen.add(shape(step['image']))
                v = step['variable']
                moved = dict(substitution)
                moved[v] = {t: c * step['factor'] for t, c in substitution[v].items()}
                record = {k: step[k] for k in ('kind', 'variable', 'factor', 'multiplier')}
                node = (step['image'], moved, multiplier * step['multiplier'], steps + [record])
                plan = close(poly, node, letters, typed, searched)
                if plan:
                    return plan
                following.append(node)
        frontier = following
    return None


def discover(trees, typed, depth=DEPTH):
    """The seed of a composed step for the first polynomial that has a chain."""
    for t in trees:
        binders = {}
        try:
            poly = jump.read_tree(t, binders)
        except ValueError:
            continue
        letters = list(binders.values())
        plan = search(poly, letters, typed, depth) if poly else None
        if plan:
            return dict(method='compose', poly=poly, variables=''.join(letters),
                        args=list(binders), plan=plan)
    return None


def pulled(trees, typed, depth=DEPTH):
    """The seed of a method for the first polynomial with a scaled image that the method
    settles on the classes its solutions reach. The seed refutes the polynomial itself."""
    for t in trees:
        binders = {}
        try:
            poly = jump.read_tree(t, binders)
        except ValueError:
            continue
        letters = list(binders.values())
        found = search(poly, letters, typed, depth, restrict) if poly else None
        if found:
            return dict(method=found['method'], poly=poly, variables=''.join(letters),
                        args=list(binders), plan=found['plan'], reduced=found['steps'])
    return None



def leaves(seed):
    """The seeds whose Lean modules a seed needs."""
    if seed.get('method') == 'compose':
        return [seed['plan']['seed']]
    if seed.get('method') == 'compose_andor':
        out = [dict(method='algebraic_cert')]
        _collect_andor_leaves(seed['plan']['tree'], out)
        return out
    return [seed]


def emit(poly, variables, plan):
    """The multiplier times the equation is the image equation at the substituted arguments."""
    if plan.get('andor'):
        return emit_context(plan)
    inner = plan['seed']
    arguments = ' '.join(f'({jump.expr(p)})' for p in plan['arguments'])
    proof = (f'intro {" ".join(variables)} eq\n'
             f'exact {inner["name"]} {arguments} (by linear_combination ({plan["multiplier"]}) * eq)')
    return statement(poly, variables), proof
