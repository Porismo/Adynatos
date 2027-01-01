import AdynatosResidues
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/- A quadratic identity H*T = U^2 + d*V^2 on the integer points of a curve
   (Grechuk and Go, arXiv:2610.18916, Proposition 2). If the Jacobi symbol of -d at the
   part of H that the residue tables fix is -1, a prime p with symbol -1 divides H, T,
   U and V. A Bezout identity bounds p, and a sweep modulo each remaining prime finds
   no common zero. Two identities that each settle part of the residue classes combine
   when their parts cover every solution. -/
namespace Adynatos.QuadraticIdentity
open Adynatos.Residues

/-- Descent on n: each prime with symbol -1 divides u and v, so either it divides t
    or its square divides n, and the quotient keeps the symbol -1. -/
theorem common_prime (d : ℤ) : ∀ (n : ℕ) (t u v : ℤ), jacobiSym (-d) n = -1 →
    (n : ℤ) * t = u ^ 2 + d * v ^ 2 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ jacobiSym (-d) p = -1 ∧
      (p : ℤ) ∣ t ∧ (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t u v hJ hn
    obtain ⟨p, hp, hpn, hJp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
    have := Fact.mk hp
    have hdiv : (p : ℤ) ∣ u ^ 2 - (-d) * v ^ 2 := by
      have e : u ^ 2 - (-d) * v ^ 2 = (n : ℤ) * t := by rw [hn]; ring
      rw [e]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpn) t
    obtain ⟨hu, hv⟩ := jacobiSym.prime_dvd_of_eq_neg_one hJp hdiv
    by_cases ht : (p : ℤ) ∣ t
    · exact ⟨p, hp, hpn, hJp, ht, hu, hv⟩
    · obtain ⟨u', rfl⟩ := hu
      obtain ⟨v', rfl⟩ := hv
      have hn0 : n ≠ 0 := by
        rintro rfl
        simp at hJ
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have h2 : (p : ℤ) ^ 2 ∣ (n : ℤ) * t := ⟨u' ^ 2 + d * v' ^ 2, by rw [hn]; ring⟩
      have h3 : (p : ℤ) ^ 2 ∣ (n : ℤ) := hpz.pow_dvd_of_dvd_mul_right 2 ht h2
      have h4 : p ^ 2 ∣ n := by exact_mod_cast h3
      obtain ⟨m, rfl⟩ := h4
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hn0
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
      have hlt : m < p ^ 2 * m := by
        have : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.one_lt
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) this
      have hJm : jacobiSym (-d) m = -1 := by
        rw [jacobiSym.mul_right' _ hp2 hm0, jacobiSym.pow_right, hJp] at hJ
        simpa using hJ
      have hm : (m : ℤ) * t = u' ^ 2 + d * v' ^ 2 := by
        have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
        apply mul_left_cancel₀ hp0
        push_cast at hn
        linear_combination hn
      obtain ⟨q, hq, hqm, hJq, hqt, hqu, hqv⟩ := ih m hlt t u' v' hJm hm
      exact ⟨q, hq, dvd_mul_of_dvd_right hqm _, hJq, hqt,
        dvd_mul_of_dvd_right hqu _, dvd_mul_of_dvd_right hqv _⟩

/-- Strip a known factor s of H and keep the sign of the cofactor out of the way. -/
theorem witness {d H T U V : ℤ} (s : ℕ) (hs : (s : ℤ) ∣ H)
    (iden : H * T = U ^ 2 + d * V ^ 2) (hJ : jacobiSym (-d) (H / s).natAbs = -1) :
    ∃ p : ℕ, p.Prime ∧ jacobiSym (-d) p = -1 ∧ (p : ℤ) ∣ H ∧ (p : ℤ) ∣ s * T ∧
      (p : ℤ) ∣ U ∧ (p : ℤ) ∣ V := by
  obtain ⟨k, hk⟩ := hs
  have hs0 : (s : ℤ) ≠ 0 := by
    rintro h
    rw [h, Int.ediv_zero] at hJ
    simp at hJ
  have hq : H / s = k := by rw [hk]; exact Int.mul_ediv_cancel_left k hs0
  rw [hq] at hJ
  have lift : ∀ p : ℕ, p ∣ k.natAbs → (p : ℤ) ∣ H := fun p h => by
    rw [hk]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h) _
  rcases Int.natAbs_eq k with h | h
  · obtain ⟨p, hp, hpn, hJp, ht, hu, hv⟩ :=
      common_prime d k.natAbs (s * T) U V hJ (by rw [← h, ← iden, hk]; ring)
    exact ⟨p, hp, hJp, lift p hpn, ht, hu, hv⟩
  · obtain ⟨p, hp, hpn, hJp, ht, hu, hv⟩ :=
      common_prime d k.natAbs (-(s * T)) U V hJ
        (by rw [← iden, hk]; linear_combination (-(s * T)) * h)
    exact ⟨p, hp, hJp, lift p hpn, (dvd_neg).mp ht, hu, hv⟩

/-- Reciprocity for a top argument that is 1 mod 4. -/
theorem reciprocal {a : ℤ} (ha : a % 4 = 1) {m : ℕ} (hm : Odd m) :
    jacobiSym a m = jacobiSym m a.natAbs := by
  obtain ⟨A, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hA : A % 4 = 1 := by omega
    simpa using jacobiSym.quadratic_reciprocity_one_mod_four hA hm
  · have hA : A % 4 = 3 := by omega
    rw [jacobiSym.neg _ hm, Int.natAbs_neg, Int.natAbs_natCast]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h, one_mul]
      exact jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) h
    · rw [ZMod.χ₄_nat_three_mod_four h, jacobiSym.quadratic_reciprocity_three_mod_four hA h]
      ring

/-- When a is 1 mod 8 the prime 2 splits, so J(a | n) depends on n mod |a| alone,
    even for even n: no residue table at 2 is needed. -/
theorem splits {a : ℤ} (ha : a % 8 = 1) {n : ℕ} (hn : 0 < n) (k : ℕ) (rs : List ℕ)
    (hk : a.natAbs = k) (hr : n % k ∈ rs) (bad : ∀ r ∈ rs, jacobiSym r k = -1) :
    jacobiSym a n = -1 := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have two : jacobiSym a 2 = 1 := by
    rw [jacobiSym.mod_left, show a % ((2 : ℕ) : ℤ) = 1 by push_cast; omega]
    exact jacobiSym.one_left 2
  have hk8 : k % 8 = 1 ∨ k % 8 = 7 := by omega
  have twok : jacobiSym 2 k = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
    rcases hk8 with h | h <;> simp [h, show k % 2 = 1 by omega]
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [jacobiSym.mul_right' a (pow_ne_zero _ two_ne_zero) hm0, jacobiSym.pow_right, two, one_pow,
    one_mul, reciprocal (by omega) hm, hk]
  have lift : jacobiSym ((2 ^ e * m : ℕ) : ℤ) k = jacobiSym (m : ℤ) k := by
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, twok, one_pow, one_mul]
  rw [← lift, jacobiSym.mod_left]
  have : ((2 ^ e * m : ℕ) : ℤ) % (k : ℤ) = (((2 ^ e * m) % k : ℕ) : ℤ) := by push_cast; rfl
  rw [this]
  exact bad _ hr

/-- A prime dividing a power of a product of primes is one of them. -/
theorem listed {p : ℕ} (hp : p.Prime) : ∀ (l : List ℕ) (e : ℕ), (∀ q ∈ l, q.Prime) →
    p ∣ l.prod ^ e → p ∈ l
  | [], e, _, h => by
    simp only [List.prod_nil, one_pow, Nat.dvd_one] at h
    exact absurd h hp.one_lt.ne'
  | q :: l, e, hl, h => by
    have h' := hp.dvd_of_dvd_pow h
    rw [List.prod_cons] at h'
    rcases (Nat.Prime.dvd_mul hp).mp h' with h'' | h''
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
        (hl q List.mem_cons_self)).mp h''))
    · exact List.mem_cons_of_mem _ (listed hp l 1 (fun r hr => hl r (List.mem_cons_of_mem _ hr))
        (by simpa using h''))

/-- The symbol from the residue of n modulo 4|a|, when the residue is one of a listed few. -/
theorem symbols {a : ℤ} {n : ℕ} (k : ℕ) (rs : List ℕ) (hk : 4 * a.natAbs = k) (odd : n % 2 = 1)
    (hr : n % k ∈ rs) (bad : ∀ r ∈ rs, jacobiSym a r = -1) : jacobiSym a n = -1 := by
  rw [jacobiSym.mod_right a (Nat.odd_iff.mpr odd), hk]
  exact bad _ hr

/-- A prime dividing N is among the listed primes whose power N divides. -/
theorem bounded {p : ℕ} (hp : p.Prime) {N : ℤ} (hN : (p : ℤ) ∣ N) (l : List ℕ) (e : ℕ)
    (hl : ∀ q ∈ l, q.Prime) (cover : N.natAbs ∣ l.prod ^ e) : p ∈ l :=
  listed hp l e hl (dvd_trans (Int.natCast_dvd.mp hN) cover)

/-- A prime with symbol -1 does not divide the stripped factor s. -/
theorem strip {d T : ℤ} {p s : ℕ} (hp : p.Prime) (hJ : jacobiSym (-d) p = -1)
    (hs : (p : ℤ) ∣ s * T) (l : List ℕ) (e : ℕ) (hl : ∀ q ∈ l, q.Prime)
    (cover : s ∣ l.prod ^ e) (good : ∀ q ∈ l, jacobiSym (-d) q ≠ -1) : (p : ℤ) ∣ T := by
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hs with h | h
  · exact absurd hJ (good p (listed hp l e hl (dvd_trans (Int.natCast_dvd_natCast.mp h) cover)))
  · exact h

/-- U^2 + d V^2 is positive for d > 0 when U and V never vanish together. -/
theorem norm_pos {U V E G d N : ℤ} (hd : 0 < d) (hN : N ≠ 0) (e : N = E * U + G * V) :
    0 < U ^ 2 + d * V ^ 2 := by
  rcases eq_or_ne U 0 with hU | hU
  · rcases eq_or_ne V 0 with hV | hV
    · exact absurd (by rw [e, hU, hV]; ring) hN
    · have : 0 < V ^ 2 := by positivity
      nlinarith [sq_nonneg U]
  · have : 0 < U ^ 2 := by positivity
    nlinarith [sq_nonneg V]

/-- A nonnegative factor of a positive product is positive. -/
theorem left_pos {H T R : ℤ} (h : H * T = R) (hR : 0 < R) (hH : 0 ≤ H) : 0 < H := by
  rcases hH.lt_or_eq with hH | hH
  · exact hH
  · rw [← hH, zero_mul] at h; omega

/-- The other factor's sign: a positive product with a nonnegative cofactor. -/
theorem right_pos {H T R : ℤ} (h : H * T = R) (hR : 0 < R) (hT : 0 ≤ T) : 0 < H := by
  rcases lt_or_ge 0 H with hH | hH
  · exact hH
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hH hT]

/-- A positive product with a nonnegative sum forces both factors positive. -/
theorem sum_pos {H T R : ℤ} (h : H * T = R) (hR : 0 < R) (hs : 0 ≤ H + T) : 0 < H := by
  rcases lt_or_ge 0 H with hH | hH
  · exact hH
  · have hT : 0 ≤ T := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hH hT]

/-- S^2 * W = D with D > 0 forces W ≥ 0. On a curve y^3 + a y^2 + b y + c = 0, F_y^2 * W = -Δ(x)
    for W = 3y^2 + 2ay + 4b - a^2, so W ≥ 0 wherever the discriminant Δ is negative. -/
theorem disc_nonneg {S W D : ℤ} (h : S ^ 2 * W = D) (hD : 0 < D) : 0 ≤ W := by
  by_contra hW
  have : S ^ 2 * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg S) (by omega)
  linarith

/-- Every variable index of a form is below k. -/
def within {α} (k : ℕ) : Form α → Bool
  | .atom _ | .lit _ => true
  | .var i => decide (i < k)
  | .add a b | .sub a b | .mul a b => within k a && within k b
  | .neg a | .pow a _ => within k a

theorem eval_take (k : ℕ) (xs : List ℤ) : ∀ f : Form ℤ, within k f = true →
    eval f xs = eval f (xs.take k)
  | .atom _, _ | .lit _, _ => rfl
  | .var i, h => by
    simp only [within, decide_eq_true_eq] at h
    simp [eval, h]
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [within, Bool.and_eq_true] at h
    simp only [eval, eval_take k xs a h.1, eval_take k xs b h.2]
  | .neg a, h | .pow a _, h => by
    simp only [within] at h
    simp only [eval, eval_take k xs a h]

/-- Each listed form is divisible by m at the point. -/
def AllDvd (m : ℤ) (xs : List ℤ) : List (Form ℤ) → Prop
  | [] => True
  | f :: fs => m ∣ eval f xs ∧ AllDvd m xs fs

theorem allDvd_mem {m : ℤ} {xs : List ℤ} : ∀ {fs : List (Form ℤ)}, AllDvd m xs fs →
    ∀ f ∈ fs, m ∣ eval f xs
  | [], _, f, h => absurd h List.not_mem_nil
  | g :: gs, ⟨hg, hgs⟩, f, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact hg
    · exact allDvd_mem hgs f h

/-- Evaluation commutes with reducing the point modulo m. -/
theorem eval_mod (m : ℤ) (xs : List ℤ) : ∀ f : Form ℤ, eval f xs ≡ eval f (xs.map (· % m)) [ZMOD m]
  | .atom _ | .lit _ => Int.ModEq.refl _
  | .var i => by
    simp only [eval, List.getElem?_map]
    rcases xs[i]? with _ | x
    · exact Int.ModEq.refl _
    · exact (Int.mod_modEq x m).symm
  | .add a b => (eval_mod m xs a).add (eval_mod m xs b)
  | .sub a b => (eval_mod m xs a).sub (eval_mod m xs b)
  | .mul a b => (eval_mod m xs a).mul (eval_mod m xs b)
  | .neg a => (eval_mod m xs a).neg
  | .pow a n => (eval_mod m xs a).pow n

/-- Compiled pure-`ℕ` polynomial AST modulo `m`: inner kernel loops execute exclusively
    Lean 4 C++ GMP `Nat` primitives (`Nat.add`, `Nat.mul`, `Nat.pow`, `Nat.mod`, `Nat.beq`)
    instead of unfolding `Int` sign-dispatch definitions at every residue grid point. -/
inductive NatForm where
  | var0
  | var1
  | varGe2 (i : ℕ)
  | lit (n : ℕ)
  | add (a b : NatForm)
  | mul (a b : NatForm)
  | pow (a : NatForm) (n : ℕ)

/-- Negate a `NatForm` modulo `m`, folding constants directly without an extra multiply. -/
def negNat (m : ℕ) : NatForm → NatForm
  | .lit c => .lit ((m - c % m) % m)
  | nf => .mul (.lit ((m - 1) % m)) nf

/-- Compile `Form ℤ` into a `NatForm` modulo `m` ONCE outside any residue scan loop. -/
def compileNat (m : ℕ) : Form ℤ → NatForm
  | .var 0 => .var0
  | .var 1 => .var1
  | .var (i + 2) => .varGe2 i
  | .atom c | .lit c => .lit (c % (m : ℤ)).toNat
  | .add a b => .add (compileNat m a) (compileNat m b)
  | .sub a b => .add (compileNat m a) (negNat m (compileNat m b))
  | .mul a b => .mul (compileNat m a) (compileNat m b)
  | .neg a => negNat m (compileNat m a)
  | .pow a n => .pow (compileNat m a) n

def evalNat (xs : List ℕ) : NatForm → ℕ
  | .var0 => xs[0]?.getD 0
  | .var1 => xs[1]?.getD 0
  | .varGe2 i => xs[i + 2]?.getD 0
  | .lit c => c
  | .add a b => evalNat xs a + evalNat xs b
  | .mul a b => evalNat xs a * evalNat xs b
  | .pow a n => evalNat xs a ^ n

def evalNat1 (x : ℕ) : NatForm → ℕ
  | .var0 => x
  | .var1 => 0
  | .varGe2 _ => 0
  | .lit c => c
  | .add a b => evalNat1 x a + evalNat1 x b
  | .mul a b => evalNat1 x a * evalNat1 x b
  | .pow a n => evalNat1 x a ^ n

def evalNat2 (x y : ℕ) : NatForm → ℕ
  | .var0 => x
  | .var1 => y
  | .varGe2 _ => 0
  | .lit c => c
  | .add a b => evalNat2 x y a + evalNat2 x y b
  | .mul a b => evalNat2 x y a * evalNat2 x y b
  | .pow a n => evalNat2 x y a ^ n

theorem evalNat1_eq (x : ℕ) : ∀ nf : NatForm, evalNat1 x nf = evalNat [x] nf
  | .var0 | .var1 | .varGe2 _ | .lit _ => rfl
  | .add a b => by simp only [evalNat1, evalNat, evalNat1_eq x a, evalNat1_eq x b]
  | .mul a b => by simp only [evalNat1, evalNat, evalNat1_eq x a, evalNat1_eq x b]
  | .pow a _ => by simp only [evalNat1, evalNat, evalNat1_eq x a]

theorem evalNat2_eq (x y : ℕ) : ∀ nf : NatForm, evalNat2 x y nf = evalNat [x, y] nf
  | .var0 | .var1 | .varGe2 _ | .lit _ => rfl
  | .add a b => by simp only [evalNat2, evalNat, evalNat2_eq x y a, evalNat2_eq x y b]
  | .mul a b => by simp only [evalNat2, evalNat, evalNat2_eq x y a, evalNat2_eq x y b]
  | .pow a _ => by simp only [evalNat2, evalNat, evalNat2_eq x y a]

private theorem mod_toNat_modEq {m : ℕ} (pos : 0 < m) (c : ℤ) :
    (((c % (m : ℤ)).toNat : ℕ) : ℤ) ≡ c [ZMOD (m : ℤ)] := by
  have hm : (0 : ℤ) < m := by omega
  rw [Int.toNat_of_nonneg (Int.emod_nonneg c hm.ne')]
  exact Int.mod_modEq c (m : ℤ)

private theorem pred_modEq_neg_one {m : ℕ} (pos : 0 < m) :
    ((((m - 1) % m : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m : ℤ)] := by
  have hm : (0 : ℤ) < m := by omega
  rw [Int.ModEq, Int.natCast_emod]
  have h1 : (((m - 1 : ℕ) : ℤ)) = (m : ℤ) - 1 := by omega
  rw [h1]
  have : ((m : ℤ) - 1) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
    rw [show (m : ℤ) - 1 = (-1 : ℤ) + (m : ℤ) by ring, Int.add_emod_right]
  rw [Int.emod_emod, this]

private theorem evalNat_negNat_modEq {m : ℕ} (pos : 0 < m) (xs : List ℕ) (nf : NatForm) :
    ((evalNat xs (negNat m nf) : ℕ) : ℤ) ≡ -(evalNat xs nf : ℤ) [ZMOD (m : ℤ)] := by
  cases nf with
  | lit c =>
    simp only [negNat, evalNat]
    have hlt : c % m < m := Nat.mod_lt c pos
    have hle : c % m ≤ m := hlt.le
    rw [Int.ModEq, Int.natCast_emod, Nat.cast_sub hle, Int.natCast_emod]
    have h1 : ((m : ℤ) - (c : ℤ) % (m : ℤ)) % (m : ℤ) = (-(c : ℤ)) % (m : ℤ) := by
      have hsub : (m : ℤ) - (c : ℤ) % (m : ℤ) ≡ -(c : ℤ) [ZMOD (m : ℤ)] := by
        have hcm : ((c : ℤ) % (m : ℤ)) ≡ (c : ℤ) [ZMOD (m : ℤ)] := Int.mod_modEq _ _
        simpa using (Int.modEq_zero_iff_dvd.mpr (dvd_refl (m : ℤ))).sub hcm
      exact hsub.eq
    rw [Int.emod_emod, h1]
  | _ =>
    change (((((m - 1) % m) * evalNat xs _ : ℕ) : ℤ)) ≡ -(evalNat xs _ : ℤ) [ZMOD (m : ℤ)]
    rw [Nat.cast_mul]
    simpa using (pred_modEq_neg_one pos).mul (Int.ModEq.refl _)

theorem evalNat_modEq {m : ℕ} (pos : 0 < m) (zs : List ℤ) :
    ∀ f : Form ℤ,
      ((evalNat (zs.map fun z => (z % (m : ℤ)).toNat) (compileNat m f) : ℕ) : ℤ) ≡
        eval f zs [ZMOD (m : ℤ)]
  | .atom c | .lit c => mod_toNat_modEq pos c
  | .var 0 => by
    simp only [compileNat, evalNat, eval, List.getElem?_map]
    rcases zs[0]? with _ | z
    · exact Int.ModEq.refl 0
    · simpa using mod_toNat_modEq pos z
  | .var 1 => by
    simp only [compileNat, evalNat, eval, List.getElem?_map]
    rcases zs[1]? with _ | z
    · exact Int.ModEq.refl 0
    · simpa using mod_toNat_modEq pos z
  | .var (i + 2) => by
    simp only [compileNat, evalNat, eval, List.getElem?_map]
    rcases zs[i + 2]? with _ | z
    · exact Int.ModEq.refl 0
    · simpa using mod_toNat_modEq pos z
  | .add a b => by
    simp only [compileNat, evalNat, eval, Nat.cast_add]
    exact (evalNat_modEq pos zs a).add (evalNat_modEq pos zs b)
  | .sub a b => by
    simp only [compileNat, evalNat, eval, Nat.cast_add]
    have hb := (evalNat_negNat_modEq pos (zs.map fun z => (z % (m : ℤ)).toNat) (compileNat m b)).trans
      (evalNat_modEq pos zs b).neg
    simpa [sub_eq_add_neg] using (evalNat_modEq pos zs a).add hb
  | .mul a b => by
    simp only [compileNat, evalNat, eval, Nat.cast_mul]
    exact (evalNat_modEq pos zs a).mul (evalNat_modEq pos zs b)
  | .neg a => by
    simp only [compileNat, eval]
    exact (evalNat_negNat_modEq pos (zs.map fun z => (z % (m : ℤ)).toNat) (compileNat m a)).trans
      (evalNat_modEq pos zs a).neg
  | .pow a n => by
    simp only [compileNat, evalNat, eval, Nat.cast_pow]
    exact (evalNat_modEq pos zs a).pow n

theorem evalNat_mod {m : ℕ} (pos : 0 < m) (zs : List ℤ) (f : Form ℤ) :
    ((evalNat (zs.map fun z => (z % (m : ℤ)).toNat) (compileNat m f) % m : ℕ) : ℤ) =
      eval f zs % (m : ℤ) := by
  rw [Int.natCast_emod]
  exact (evalNat_modEq pos zs f).eq

theorem evalNat1_mod {m : ℕ} (pos : 0 < m) (x : ℤ) (f : Form ℤ) :
    ((evalNat1 (x % (m : ℤ)).toNat (compileNat m f) % m : ℕ) : ℤ) = eval f [x] % (m : ℤ) := by
  rw [evalNat1_eq]
  simpa using evalNat_mod pos [x] f

theorem evalNat2_mod {m : ℕ} (pos : 0 < m) (x y : ℤ) (f : Form ℤ) :
    ((evalNat2 (x % (m : ℤ)).toNat (y % (m : ℤ)).toNat (compileNat m f) % m : ℕ) : ℤ) =
      eval f [x, y] % (m : ℤ) := by
  rw [evalNat2_eq]
  simpa using evalNat_mod pos [x, y] f

def powModNat (m a : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n + 1 => (a * powModNat m a n) % m

/-- Modular pure-`ℕ` evaluation keeping every intermediate `< m²` (unboxed 63-bit fixnum
    for `m ≤ 5000`, avoiding multi-limb GMP allocation on `4999^8 ≈ 3.9e29`). -/
def evalNatMod (m : ℕ) (xs : List ℕ) : NatForm → ℕ
  | .var0 => xs[0]?.getD 0 % m
  | .var1 => xs[1]?.getD 0 % m
  | .varGe2 i => xs[i + 2]?.getD 0 % m
  | .lit c => c % m
  | .add a b => (evalNatMod m xs a + evalNatMod m xs b) % m
  | .mul a b => (evalNatMod m xs a * evalNatMod m xs b) % m
  | .pow a n => powModNat m (evalNatMod m xs a) n

def evalNat1Mod (m x : ℕ) : NatForm → ℕ
  | .var0 => x % m
  | .var1 => 0
  | .varGe2 _ => 0
  | .lit c => c % m
  | .add a b => (evalNat1Mod m x a + evalNat1Mod m x b) % m
  | .mul a b => (evalNat1Mod m x a * evalNat1Mod m x b) % m
  | .pow a n => powModNat m (evalNat1Mod m x a) n

def evalNat2Mod (m x y : ℕ) : NatForm → ℕ
  | .var0 => x % m
  | .var1 => y % m
  | .varGe2 _ => 0
  | .lit c => c % m
  | .add a b => (evalNat2Mod m x y a + evalNat2Mod m x y b) % m
  | .mul a b => (evalNat2Mod m x y a * evalNat2Mod m x y b) % m
  | .pow a n => powModNat m (evalNat2Mod m x y a) n

private theorem powModNat_mod (m a : ℕ) : ∀ n : ℕ, powModNat m a n % m = a ^ n % m
  | 0 => by simp [powModNat]
  | n + 1 => by
    simp only [powModNat, Nat.mod_mod, pow_succ']
    rw [Nat.mul_mod, powModNat_mod m a n, ← Nat.mul_mod]

theorem evalNatMod_eq (m : ℕ) (xs : List ℕ) : ∀ nf : NatForm, evalNatMod m xs nf % m = evalNat xs nf % m
  | .var0 | .var1 | .varGe2 _ | .lit _ => by simp [evalNatMod, evalNat]
  | .add a b => by
    simp only [evalNatMod, evalNat, Nat.mod_mod]
    rw [Nat.add_mod, evalNatMod_eq m xs a, evalNatMod_eq m xs b, ← Nat.add_mod]
  | .mul a b => by
    simp only [evalNatMod, evalNat, Nat.mod_mod]
    rw [Nat.mul_mod, evalNatMod_eq m xs a, evalNatMod_eq m xs b, ← Nat.mul_mod]
  | .pow a n => by
    simp only [evalNatMod, evalNat]
    rw [powModNat_mod, Nat.pow_mod, evalNatMod_eq m xs a, ← Nat.pow_mod]

theorem evalNat1Mod_eq (m x : ℕ) : ∀ nf : NatForm, evalNat1Mod m x nf = evalNatMod m [x] nf
  | .var0 | .var1 | .varGe2 _ | .lit _ => by simp [evalNat1Mod, evalNatMod]
  | .add a b => by simp only [evalNat1Mod, evalNatMod, evalNat1Mod_eq m x a, evalNat1Mod_eq m x b]
  | .mul a b => by simp only [evalNat1Mod, evalNatMod, evalNat1Mod_eq m x a, evalNat1Mod_eq m x b]
  | .pow a _ => by simp only [evalNat1Mod, evalNatMod, evalNat1Mod_eq m x a]

theorem evalNat2Mod_eq (m x y : ℕ) : ∀ nf : NatForm, evalNat2Mod m x y nf = evalNatMod m [x, y] nf
  | .var0 | .var1 | .varGe2 _ | .lit _ => by simp [evalNat2Mod, evalNatMod]
  | .add a b => by simp only [evalNat2Mod, evalNatMod, evalNat2Mod_eq m x y a, evalNat2Mod_eq m x y b]
  | .mul a b => by simp only [evalNat2Mod, evalNatMod, evalNat2Mod_eq m x y a, evalNat2Mod_eq m x y b]
  | .pow a _ => by simp only [evalNat2Mod, evalNatMod, evalNat2Mod_eq m x y a]

theorem evalNatMod_lt {m : ℕ} (pos : 0 < m) (xs : List ℕ) : ∀ nf : NatForm, evalNatMod m xs nf < m
  | .var0 | .var1 | .varGe2 _ | .lit _ => Nat.mod_lt _ pos
  | .add _ _ | .mul _ _ => Nat.mod_lt _ pos
  | .pow _ n => by cases n <;> exact Nat.mod_lt _ pos

theorem evalNatMod_mod {m : ℕ} (pos : 0 < m) (zs : List ℤ) (f : Form ℤ) :
    ((evalNatMod m (zs.map fun z => (z % (m : ℤ)).toNat) (compileNat m f) : ℕ) : ℤ) =
      eval f zs % (m : ℤ) := by
  have hlt := evalNatMod_lt pos (zs.map fun z => (z % (m : ℤ)).toNat) (compileNat m f)
  rw [← Nat.mod_eq_of_lt hlt, evalNatMod_eq]
  exact evalNat_mod pos zs f

theorem evalNat1Mod_mod {m : ℕ} (pos : 0 < m) (x : ℤ) (f : Form ℤ) :
    ((evalNat1Mod m (x % (m : ℤ)).toNat (compileNat m f) : ℕ) : ℤ) = eval f [x] % (m : ℤ) := by
  rw [evalNat1Mod_eq]
  simpa using evalNatMod_mod pos [x] f

theorem evalNat2Mod_mod {m : ℕ} (pos : 0 < m) (x y : ℤ) (f : Form ℤ) :
    ((evalNat2Mod m (x % (m : ℤ)).toNat (y % (m : ℤ)).toNat (compileNat m f) : ℕ) : ℤ) =
      eval f [x, y] % (m : ℤ) := by
  rw [evalNat2Mod_eq]
  simpa using evalNatMod_mod pos [x, y] f

/-- Zero-allocation structural countdown over `0, 1, ..., k - 1` in pure `ℕ`. -/
def allNat (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => P k && allNat P k

theorem allNat_spec {P : ℕ → Bool} : ∀ {k : ℕ}, allNat P k = true → ∀ r : ℕ, r < k → P r = true
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | k + 1, h, r, hr => by
    simp only [allNat, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact allNat_spec h.2 r hlt
    · exact h.1

theorem allNat_mod {m : ℕ} (pos : 0 < m) {P : ℕ → Bool} (h : allNat P m = true) (x : ℤ) :
    P (x % (m : ℤ)).toNat = true := by
  have hm : (0 : ℤ) < m := by omega
  have hlt : (x % (m : ℤ)).toNat < m := by
    have := Int.emod_lt_of_pos x hm
    omega
  exact allNat_spec h _ hlt

/-- Pure `ℕ` list membership using native `Nat.beq`. -/
def memNat (v : ℕ) : List ℕ → Bool
  | [] => false
  | a :: t => (v == a) || memNat v t

theorem memNat_iff (v : ℕ) : ∀ l : List ℕ, memNat v l = true ↔ v ∈ l
  | [] => by simp [memNat]
  | a :: t => by simp [memNat, memNat_iff v t]

/-- Pre-compile canonical nonnegative residue list `rs : List ℤ` to `List ℕ` outside loops. -/
def natRes (m : ℕ) (rs : List ℤ) : List ℕ :=
  rs.filterMap fun r => if 0 ≤ r ∧ r < (m : ℤ) then some r.toNat else none

theorem mem_of_memNat_natRes {m v : ℕ} {rs : List ℤ} (h : memNat v (natRes m rs) = true) :
    (v : ℤ) ∈ rs := by
  have hv := (memNat_iff v (natRes m rs)).mp h
  obtain ⟨r, hr, hsome⟩ := List.mem_filterMap.mp hv
  split_ifs at hsome with hbound
  injection hsome with heq
  rw [← heq, Int.toNat_of_nonneg hbound.1]
  exact hr

/-- At every residue point that solves f modulo m, d lies in rs. Pre-compiles `f, d, rs`
    once to pure `ℕ` and runs zero-allocation `allNat` loops with modular intermediate reduction. -/
def scanAux (m : ℕ) (cf cd : NatForm) (rsn : List ℕ) : ℕ → List ℕ → Bool
  | 0, xs => evalNatMod m xs cf != 0 || memNat (evalNatMod m xs cd) rsn
  | n + 1, xs => allNat (fun r => scanAux m cf cd rsn n (xs ++ [r])) m

def scan (m : ℕ) (f d : Form ℤ) (rs : List ℤ) : ℕ → List ℤ → Bool
  | 2, [] =>
    let cf := compileNat m f
    let cd := compileNat m d
    let rsn := natRes m rs
    allNat (fun x => allNat (fun y =>
      evalNat2Mod m x y cf != 0 || memNat (evalNat2Mod m x y cd) rsn) m) m
  | n, xs =>
    let cf := compileNat m f
    let cd := compileNat m d
    let rsn := natRes m rs
    scanAux m cf cd rsn n (xs.map fun z => (z % (m : ℤ)).toNat)

theorem restrict (m : ℕ) (f d : Form ℤ) (rs xs : List ℤ) (pos : 0 < m)
    (cert : scan m f d rs xs.length [] = true) (h : eval f xs = 0) :
    eval d xs % (m : ℤ) ∈ rs := by
  have hz : eval f xs % (m : ℤ) = 0 := by rw [h, Int.zero_emod]
  cases xs with
  | nil =>
    simp only [List.length_nil, scan, scanAux, List.map_nil, Bool.or_eq_true, bne_iff_ne, ne_eq] at cert
    rcases cert with ok | ok
    · have := evalNatMod_mod pos [] f
      rw [hz] at this
      exact absurd (by exact_mod_cast this) ok
    · rw [← evalNatMod_mod pos [] d]
      exact mem_of_memNat_natRes ok
  | cons x0 t1 =>
    cases t1 with
    | nil =>
      simp only [List.length_cons, List.length_nil, scan, scanAux, List.map_nil] at cert
      have c0 := allNat_mod pos cert x0
      simp only [List.nil_append, Bool.or_eq_true, bne_iff_ne, ne_eq] at c0
      rcases c0 with ok | ok
      · have := evalNatMod_mod pos [x0] f
        rw [hz] at this
        exact absurd (by exact_mod_cast this) ok
      · rw [← evalNatMod_mod pos [x0] d]
        exact mem_of_memNat_natRes ok
    | cons x1 t2 =>
      cases t2 with
      | nil =>
        simp only [List.length_cons, List.length_nil, scan] at cert
        have c0 := allNat_mod pos (allNat_mod pos cert x0) x1
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at c0
        rcases c0 with ok | ok
        · have := evalNat2Mod_mod pos x0 x1 f
          rw [hz] at this
          exact absurd (by exact_mod_cast this) ok
        · rw [← evalNat2Mod_mod pos x0 x1 d]
          exact mem_of_memNat_natRes ok
      | cons x2 t3 =>
        let xs' := x0 :: x1 :: x2 :: t3
        have cert' : scanAux m (compileNat m f) (compileNat m d) (natRes m rs) xs'.length [] = true := cert
        have specialize (ys : List ℤ) (zs : List ℕ)
            (ok : scanAux m (compileNat m f) (compileNat m d) (natRes m rs) ys.length zs = true) :
            scanAux m (compileNat m f) (compileNat m d) (natRes m rs) 0
              (zs ++ ys.map fun z => (z % (m : ℤ)).toNat) = true := by
          induction ys generalizing zs with
          | nil => simpa using ok
          | cons y ys ih =>
            rw [List.length_cons, scanAux] at ok
            simpa only [List.map_cons, List.append_assoc, List.singleton_append]
              using ih _ (allNat_mod pos ok y)
        have ok := specialize xs' [] cert'
        simp only [List.nil_append, scanAux, Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
        rcases ok with ok | ok
        · have := evalNatMod_mod pos xs' f
          rw [hz] at this
          exact absurd (by exact_mod_cast this) ok
        · rw [← evalNatMod_mod pos xs' d]
          exact mem_of_memNat_natRes ok

/-- At every residue point that solves f modulo m, d lies in rs or e lies in ts. -/
def scanOrAux (m : ℕ) (cf cd ce : NatForm) (rsn tsn : List ℕ) : ℕ → List ℕ → Bool
  | 0, xs => evalNatMod m xs cf != 0 || memNat (evalNatMod m xs cd) rsn || memNat (evalNatMod m xs ce) tsn
  | n + 1, xs => allNat (fun r => scanOrAux m cf cd ce rsn tsn n (xs ++ [r])) m

def scanOr (m : ℕ) (f d e : Form ℤ) (rs ts : List ℤ) : ℕ → List ℤ → Bool
  | 2, [] =>
    let cf := compileNat m f
    let cd := compileNat m d
    let ce := compileNat m e
    let rsn := natRes m rs
    let tsn := natRes m ts
    allNat (fun x => allNat (fun y =>
      evalNat2Mod m x y cf != 0 || memNat (evalNat2Mod m x y cd) rsn ||
        memNat (evalNat2Mod m x y ce) tsn) m) m
  | n, xs =>
    let cf := compileNat m f
    let cd := compileNat m d
    let ce := compileNat m e
    let rsn := natRes m rs
    let tsn := natRes m ts
    scanOrAux m cf cd ce rsn tsn n (xs.map fun z => (z % (m : ℤ)).toNat)

/-- Two identities that each settle part of the residue classes: every solution falls in
    the part of one of them. -/
theorem restrict_or (m : ℕ) (f d e : Form ℤ) (rs ts xs : List ℤ) (pos : 0 < m)
    (cert : scanOr m f d e rs ts xs.length [] = true) (h : eval f xs = 0) :
    eval d xs % (m : ℤ) ∈ rs ∨ eval e xs % (m : ℤ) ∈ ts := by
  have hz : eval f xs % (m : ℤ) = 0 := by rw [h, Int.zero_emod]
  cases xs with
  | nil =>
    simp only [List.length_nil, scanOr, scanOrAux, List.map_nil, Bool.or_eq_true, bne_iff_ne, ne_eq] at cert
    rcases cert with (ok | ok) | ok
    · have := evalNatMod_mod pos [] f; rw [hz] at this; exact absurd (by exact_mod_cast this) ok
    · exact Or.inl (by rw [← evalNatMod_mod pos [] d]; exact mem_of_memNat_natRes ok)
    · exact Or.inr (by rw [← evalNatMod_mod pos [] e]; exact mem_of_memNat_natRes ok)
  | cons x0 t1 =>
    cases t1 with
    | nil =>
      simp only [List.length_cons, List.length_nil, scanOr, scanOrAux, List.map_nil] at cert
      have c0 := allNat_mod pos cert x0
      simp only [List.nil_append, Bool.or_eq_true, bne_iff_ne, ne_eq] at c0
      rcases c0 with (ok | ok) | ok
      · have := evalNatMod_mod pos [x0] f; rw [hz] at this; exact absurd (by exact_mod_cast this) ok
      · exact Or.inl (by rw [← evalNatMod_mod pos [x0] d]; exact mem_of_memNat_natRes ok)
      · exact Or.inr (by rw [← evalNatMod_mod pos [x0] e]; exact mem_of_memNat_natRes ok)
    | cons x1 t2 =>
      cases t2 with
      | nil =>
        simp only [List.length_cons, List.length_nil, scanOr] at cert
        have c0 := allNat_mod pos (allNat_mod pos cert x0) x1
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at c0
        rcases c0 with (ok | ok) | ok
        · have := evalNat2Mod_mod pos x0 x1 f; rw [hz] at this; exact absurd (by exact_mod_cast this) ok
        · exact Or.inl (by rw [← evalNat2Mod_mod pos x0 x1 d]; exact mem_of_memNat_natRes ok)
        · exact Or.inr (by rw [← evalNat2Mod_mod pos x0 x1 e]; exact mem_of_memNat_natRes ok)
      | cons x2 t3 =>
        let xs' := x0 :: x1 :: x2 :: t3
        have cert' : scanOrAux m (compileNat m f) (compileNat m d) (compileNat m e)
            (natRes m rs) (natRes m ts) xs'.length [] = true := cert
        have specialize (ys : List ℤ) (zs : List ℕ)
            (ok : scanOrAux m (compileNat m f) (compileNat m d) (compileNat m e)
              (natRes m rs) (natRes m ts) ys.length zs = true) :
            scanOrAux m (compileNat m f) (compileNat m d) (compileNat m e)
              (natRes m rs) (natRes m ts) 0 (zs ++ ys.map fun z => (z % (m : ℤ)).toNat) = true := by
          induction ys generalizing zs with
          | nil => simpa using ok
          | cons y ys ih =>
            rw [List.length_cons, scanOrAux] at ok
            simpa only [List.map_cons, List.append_assoc, List.singleton_append]
              using ih _ (allNat_mod pos ok y)
        have ok := specialize xs' [] cert'
        simp only [List.nil_append, scanOrAux, Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
        rcases ok with (ok | ok) | ok
        · have := evalNatMod_mod pos xs' f; rw [hz] at this; exact absurd (by exact_mod_cast this) ok
        · exact Or.inl (by rw [← evalNatMod_mod pos xs' d]; exact mem_of_memNat_natRes ok)
        · exact Or.inr (by rw [← evalNatMod_mod pos xs' e]; exact mem_of_memNat_natRes ok)

/-- Modulo m, f vanishes at no point over x0 (pure `ℕ` inner loop with modular reduction). -/
def fibre (m : ℕ) (f : Form ℤ) (x0 : ℤ) : Bool :=
  let cf := compileNat m f
  let rx := (x0 % (m : ℤ)).toNat
  allNat (fun r => evalNat2Mod m rx r cf != 0) m

/-- No integer point of f lies over x0. -/
theorem off_fibre (m : ℕ) (f : Form ℤ) (x0 x y : ℤ) (pos : 0 < m) (cert : fibre m f x0 = true)
    (hx : x = x0) (h : eval f [x, y] = 0) : False := by
  rw [hx] at h
  have c := allNat_mod pos cert y
  simp only [bne_iff_ne, ne_eq] at c
  have he := evalNat2Mod_mod pos x0 y f
  rw [h, Int.zero_emod] at he
  exact c (by exact_mod_cast he)

/-- Some listed form is nonzero modulo m at these residues. -/
def clear (m : ℕ) (fs : List (Form ℤ)) (xs : List ℤ) : Bool :=
  fs.any fun f => eval f xs % (m : ℤ) != 0

def clearNat1 (m : ℕ) (cfs : List NatForm) (x : ℕ) : Bool :=
  cfs.any fun cf => evalNat1Mod m x cf != 0

def clearNat2 (m : ℕ) (cgs : List NatForm) (x y : ℕ) : Bool :=
  cgs.any fun cg => evalNat2Mod m x y cg != 0

/-- First sweep the residues of the first variable against the forms in it alone,
    then the second variable against the rest. Pre-compiles all forms once to pure `ℕ`. -/
def sweep (m : ℕ) (fs gs : List (Form ℤ)) : Bool :=
  let cfs := fs.map (compileNat m)
  let cgs := gs.map (compileNat m)
  fs.all (within 1) && allNat (fun r =>
    clearNat1 m cfs r || allNat (fun r' => clearNat2 m cgs r r') m) m

theorem cleared {m : ℕ} {fs : List (Form ℤ)} {xs : List ℤ}
    (c : clear m fs (xs.map (· % (m : ℤ))) = true) (h : ∀ f ∈ fs, (m : ℤ) ∣ eval f xs) : False := by
  obtain ⟨f, hf, hz⟩ := List.any_eq_true.mp c
  have e := (eval_mod (m : ℤ) xs f).eq
  rw [Int.emod_eq_zero_of_dvd (h f hf)] at e
  simp only [bne_iff_ne, ne_eq] at hz
  exact hz e.symm

/-- No common zero modulo m of the equation and the listed forms. -/
theorem exclude (m : ℕ) (f : Form ℤ) (fs gs : List (Form ℤ)) (x y : ℤ) (pos : 0 < m)
    (cert : sweep m fs (f :: gs) = true) (eq : eval f [x, y] = 0)
    (hf : AllDvd (m : ℤ) [x, y] fs) (hg : AllDvd (m : ℤ) [x, y] gs) : False := by
  simp only [sweep, Bool.and_eq_true] at cert
  obtain ⟨below, rows⟩ := cert
  have below' := List.all_eq_true.mp below
  have row := allNat_mod pos rows x
  rcases Bool.or_eq_true_iff.mp row with c | c
  · obtain ⟨cf, hcf, hz⟩ := List.any_eq_true.mp c
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hcf
    have hd := allDvd_mem hf g hg'
    rw [eval_take 1 [x, y] g (below' g hg')] at hd
    simp only [List.take_succ_cons, List.take_zero] at hd
    have he := evalNat1Mod_mod pos x g
    rw [Int.emod_eq_zero_of_dvd hd] at he
    simp only [bne_iff_ne, ne_eq] at hz
    exact hz (by exact_mod_cast he)
  · have row2 := allNat_mod pos c y
    obtain ⟨cg, hcg, hz⟩ := List.any_eq_true.mp row2
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hcg
    have hd : (m : ℤ) ∣ eval g [x, y] := by
      rcases List.mem_cons.mp hg' with rfl | hg'
      · rw [eq]; exact dvd_zero _
      · exact allDvd_mem hg g hg'
    have he := evalNat2Mod_mod pos x y g
    rw [Int.emod_eq_zero_of_dvd hd] at he
    simp only [bne_iff_ne, ne_eq] at hz
    exact hz (by exact_mod_cast he)

end Adynatos.QuadraticIdentity
