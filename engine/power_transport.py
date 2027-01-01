"""Pull back nonvanishing obstructions along integral monomial substitutions."""
from math import gcd, isqrt

import exhaustive
import jump


def exact_root(n, degree):
    if degree == 4:
        r = isqrt(isqrt(n))
    else:
        lo, hi = 0, 1 << ((n.bit_length()+2)//3)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**3 <= n:
                lo = mid
            else:
                hi = mid
        r = lo
    return r if r**degree == n else None


def search(poly):
    """Match A^n+B^n=C^n up to nonzero content, signs and term order."""
    if len(poly) != 3:
        return
    content = gcd(*poly.values())
    for n in (3, 4):
        # Even powers need two terms on one side and one on the other.
        terms = sorted(poly, key=poly.get)
        if n == 4 and poly[terms[0]]*poly[terms[-1]] > 0:
            continue
        if poly[terms[1]] > 0:
            terms.reverse()
        scale = content if poly[terms[1]] > 0 else -content
        roots = []
        for j, t in enumerate(terms):
            c = poly[t]//scale * (-1 if j == 2 else 1)
            r = exact_root(abs(c), n)
            powers = {}
            for ch in t:
                powers[ch] = powers.get(ch, 0) + 1
            if r is None or any(e % n for e in powers.values()):
                break
            monomial = ''.join(v*(e//n) for v,e in powers.items())
            roots.append([r if c > 0 else -r, monomial])
        else:
            return dict(degree=n, scale=scale, roots=roots)


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree, binders)
        except ValueError:
            continue
        if plan := search(poly):
            return dict(method='power_transport', poly=poly, variables=''.join(binders.values()),
                        args=list(binders), plan=plan)


def emit(poly, variables, plan):
    vs = ' '.join(variables)
    n, scale = plan['degree'], plan['scale']
    bases = ' '.join(f'({jump.expr({t:c})})' for c,t in plan['roots'])
    active = sorted(set(''.join(poly)))
    result = ' ∨ '.join(f'{v} = 0' for v in active)
    names = ','.join('h'+v for v in active)
    destruct = f'rcases h with ⟨{names}⟩\n' if len(active)>1 else ''
    prop = f'∀ {vs} : ℤ, {exhaustive.equation(poly)} → {result}'
    theorem = {3:'fermatLastTheoremThree', 4:'fermatLastTheoremFour'}[n]
    def _nz_proof(c_val, mon):
        # Prove `c * x1 * ... * xk ≠ 0` directly without bare `simp [*]`.
        factors = [f'(by decide : ({c_val} : ℤ) ≠ 0)'] + [f'h{v}' for v in mon]
        if len(factors) == 1:
            return factors[0]
        acc = factors[0]
        for f in factors[1:]:
            acc = f'(mul_ne_zero {acc} {f})'
        return acc

    nz_args = ' '.join(_nz_proof(c, t) for c, t in plan['roots'])
    proof = (f'intro {vs} eq\nby_contra! h\n{destruct}'
             f'apply (fermatLastTheoremFor_iff_int.mp {theorem}) {bases}\n'
             f'  {nz_args}\n'
             f'apply Int.eq_of_mul_eq_mul_left (show ({scale}:ℤ) ≠ 0 by decide)\n'
             'linear_combination eq')
    return prop, proof
