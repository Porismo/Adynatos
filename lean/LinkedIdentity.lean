import HilbertSymbol
import QuadraticIdentity

/- A linked pair of quadratic identities on the integer points of a curve (Grechuk and Go,
   arXiv:2610.18916, Section 2): A * TA = R1^2 - B * C1^2 and B * TB = R2^2 - A * C2^2.
   The Hilbert symbol of A and B is 1 at every odd prime outside a finite list, so the
   symbols at 2, at infinity and at the listed primes multiply to 1. At each of those
   primes a scan of the residue classes of the curve modulo a power of the prime gives the
   symbol: from the residues of A and B, or from those of a cofactor, which has the symbol
   of its partner. The kernel evaluates valuations by division and Legendre symbols by
   Euler's criterion. -/
namespace Adynatos.LinkedIdentity
open Adynatos.Residues Adynatos.Hilbert

/-- The power of p in r and the rest, by at most n divisions. -/
def split (p : ℕ) : ℕ → ℤ → ℕ × ℤ
  | 0, r => (0, r)
  | n + 1, r => if r % (p : ℤ) = 0 then (split p n (r / p)).map (· + 1) id else (0, r)

theorem split_eq (p : ℕ) : ∀ (n : ℕ) (r : ℤ), r = (p : ℤ) ^ (split p n r).1 * (split p n r).2
  | 0, r => by simp [split]
  | n + 1, r => by
    rw [split]
    split_ifs with h
    · have ih := split_eq p n (r / p)
      have hd : (p : ℤ) * (r / p) = r := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)
      rw [Prod.map_fst, Prod.map_snd]
      calc r = (p : ℤ) * (r / p) := hd.symm
        _ = (p : ℤ) * ((p : ℤ) ^ (split p n (r / p)).1 * (split p n (r / p)).2) := by rw [← ih]
        _ = (p : ℤ) ^ ((split p n (r / p)).1 + 1) * id (split p n (r / p)).2 := by
          rw [id]; ring
    · simp

/-- Euler's criterion on the residue of u modulo p. -/
def leg (p : ℕ) (u : ℤ) : ℤ := if (u % (p : ℤ)).toNat ^ (p / 2) % p = 1 then 1 else -1

theorem leg_eq {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    leg p u = jacobiSym u p := by
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm h2)⟩
  have hnn : 0 ≤ u % (p : ℤ) := Int.emod_nonneg u (prime_ne_zero hp)
  have cast : ((u % (p : ℤ)).toNat : ZMod p) = (u : ZMod p) := by
    have c : (((u % (p : ℤ)).toNat : ℤ) : ZMod p) = ((u % (p : ℤ) : ℤ) : ZMod p) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [Int.cast_natCast] at c
    rw [c, ZMod.intCast_mod]
  have hne : (u : ZMod p) ≠ 0 := fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h)
  have key : ((legendreSym p u : ℤ) : ZMod p) =
      (((u % (p : ℤ)).toNat ^ (p / 2) % p : ℕ) : ZMod p) := by
    rw [legendreSym.eq_pow, ZMod.natCast_mod, Nat.cast_pow, cast]
  rw [← jacobiSym.legendreSym.to_jacobiSym p u]
  unfold leg
  rcases legendreSym.eq_one_or_neg_one p hne with h | h
  · rw [h] at key ⊢
    have one : (u % (p : ℤ)).toNat ^ (p / 2) % p = 1 := by
      have h1 : ((1 : ℕ) : ZMod p) = (((u % (p : ℤ)).toNat ^ (p / 2) % p : ℕ) : ZMod p) := by
        rw [← key]; simp
      have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
      rw [Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt] at h3
      exact h3.symm
    rw [ite_eq_left one]
  · rw [h] at key ⊢
    have other : ¬ (u % (p : ℤ)).toNat ^ (p / 2) % p = 1 := by
      intro h1
      rw [h1] at key
      exact ZMod.neg_one_ne_one (n := p) (by simpa using key)
    rw [ite_eq_right other]

/-- If the residue of A modulo p^e is p^k * u with k < e and u prime to p, then A has
    valuation k and a unit with the Legendre symbol of u. -/
theorem residue_decomposed {p : ℕ} (hp : p.Prime) {A u : ℤ} {e k : ℕ}
    (h : A % (p : ℤ) ^ e = (p : ℤ) ^ k * u) (hk : k < e) (hu : ¬ (p : ℤ) ∣ u) :
    padicValInt p A = k ∧ jacobiSym (unit p A) p = jacobiSym u p := by
  obtain ⟨d, rfl⟩ : ∃ d, e = k + d + 1 := ⟨e - k - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, A = (p : ℤ) ^ k * u + (p : ℤ) ^ (k + d + 1) * q :=
    ⟨A / (p : ℤ) ^ (k + d + 1), by rw [← h]; exact (Int.emod_add_mul_ediv A _).symm⟩
  have hA : A = (p : ℤ) ^ k * (u + (p : ℤ) * ((p : ℤ) ^ d * q)) := by rw [hq]; ring
  have hw : ¬ (p : ℤ) ∣ u + (p : ℤ) * ((p : ℤ) ^ d * q) := fun hd =>
    hu ((dvd_add_left (dvd_mul_right _ _)).mp hd)
  obtain ⟨hv, hunit⟩ := decomposed hp hA hw
  refine ⟨hv, ?_⟩
  rw [hunit]
  exact jac_congr ⟨(p : ℤ) ^ d * q, by ring⟩

/-- The symbol at an odd prime p from two residues with valuations k, l and units u, v,
    or 0 when a residue is 0 modulo p^e. -/
def oddCore (p e k : ℕ) (u : ℤ) (l : ℕ) (v : ℤ) : ℤ :=
  if k < e ∧ l < e ∧ u % (p : ℤ) ≠ 0 ∧ v % (p : ℤ) ≠ 0 then
    leg p (-1) ^ (k * l) * (leg p u ^ l * leg p v ^ k)
  else 0

/-- The symbol at an odd prime p from residues modulo p^e, or 0 when they do not fix it.
    A unit that is a square has symbol 1 with every integer. -/
def oddAt (p e : ℕ) (r s : ℤ) : ℤ :=
  if r % (p : ℤ) ≠ 0 ∧ leg p r = 1 then 1
  else if s % (p : ℤ) ≠ 0 ∧ leg p s = 1 then 1
  else oddCore p e (split p e r).1 (split p e r).2 (split p e s).1 (split p e s).2

theorem oddAt_sound {p e m : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : 0 < e)
    (hm : (m : ℤ) = (p : ℤ) ^ e) {A B ε : ℤ} (h : oddAt p e (A % m) (B % m) = ε) (hε : ε ≠ 0) :
    oddSym p A B = ε := by
  have hdiv : (p : ℤ) ∣ (m : ℤ) := by rw [hm]; exact dvd_pow_self _ (by omega)
  have mod : ∀ X : ℤ, X % (m : ℤ) % (p : ℤ) = X % (p : ℤ) := fun X => Int.emod_emod_of_dvd X hdiv
  have legm : ∀ X : ℤ, leg p (X % (m : ℤ)) = leg p X := fun X => by unfold leg; rw [mod]
  have square : ∀ X : ℤ, X % (m : ℤ) % (p : ℤ) ≠ 0 ∧ leg p (X % (m : ℤ)) = 1 →
      ¬ (p : ℤ) ∣ X ∧ jacobiSym X p = 1 := by
    rintro X ⟨hX, hl⟩
    rw [mod] at hX
    have hnd : ¬ (p : ℤ) ∣ X := fun hd => hX (Int.emod_eq_zero_of_dvd hd)
    refine ⟨hnd, ?_⟩
    rw [← leg_eq hp h2 hnd, ← legm]
    exact hl
  unfold oddAt at h
  split_ifs at h with c1 c2
  · obtain ⟨hnd, hJ⟩ := square A c1
    rw [← h]
    exact oddSym_square hp hnd hJ B
  · obtain ⟨hnd, hJ⟩ := square B c2
    rw [← h, oddSym_comm]
    exact oddSym_square hp hnd hJ A
  · unfold oddCore at h
    split_ifs at h with c3
    · obtain ⟨hk, hl, hu, hv⟩ := c3
      have hu' : ¬ (p : ℤ) ∣ (split p e (A % m)).2 := fun hd => hu (Int.emod_eq_zero_of_dvd hd)
      have hv' : ¬ (p : ℤ) ∣ (split p e (B % m)).2 := fun hd => hv (Int.emod_eq_zero_of_dvd hd)
      have eA : A % (p : ℤ) ^ e = (p : ℤ) ^ (split p e (A % m)).1 * (split p e (A % m)).2 := by
        rw [← hm]
        exact split_eq p e (A % m)
      have eB : B % (p : ℤ) ^ e = (p : ℤ) ^ (split p e (B % m)).1 * (split p e (B % m)).2 := by
        rw [← hm]
        exact split_eq p e (B % m)
      obtain ⟨vA, jA⟩ := residue_decomposed hp eA hk hu'
      obtain ⟨vB, jB⟩ := residue_decomposed hp eB hl hv'
      rw [← h]
      unfold oddSym
      rw [vA, vB, jA, jB, leg_eq hp h2 (not_dvd_neg_one hp), leg_eq hp h2 hu', leg_eq hp h2 hv']
    · exact absurd h.symm hε

/-- The residues give the symbol ε at p: those of a and b, or those of a cofactor in
    place of its partner. -/
def oddOk (p e : ℕ) (ε a b ta tb : ℤ) : Bool :=
  decide (oddAt p e a b = ε) || (decide (ta ≠ 0) && decide (oddAt p e ta b = ε)) ||
    (decide (tb ≠ 0) && decide (oddAt p e a tb = ε))

theorem oddOk_sound {p e m : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : 0 < e)
    (hm : (m : ℤ) = (p : ℤ) ^ e) {ε a b ta tb r1 c1 r2 c2 : ℤ} (hε : ε ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (i1 : a * ta = r1 ^ 2 - b * c1 ^ 2) (i2 : b * tb = r2 ^ 2 - a * c2 ^ 2)
    (ok : oddOk p e ε (a % m) (b % m) (ta % m) (tb % m) = true) : oddSym p a b = ε := by
  simp only [oddOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with (ok | ⟨nz, ok⟩) | ⟨nz, ok⟩
  · exact oddAt_sound hp h2 he hm ok hε
  · have ht : ta ≠ 0 := by
      rintro rfl
      exact nz (Int.zero_emod _)
    rw [oddSym_cofactor hp ha hb ht i1]
    exact oddAt_sound hp h2 he hm ok hε
  · have ht : tb ≠ 0 := by
      rintro rfl
      exact nz (Int.zero_emod _)
    rw [oddSym_comm, oddSym_cofactor hp hb ha ht i2, oddSym_comm]
    exact oddAt_sound hp h2 he hm ok hε

/-- If the residue of A modulo 2^e is 2^k * u with k + 3 ≤ e and u odd, then A has
    valuation k and a unit that is u modulo 8. -/
theorem residue_decomposed_two {A u : ℤ} {e k : ℕ} (h : A % (2 : ℤ) ^ e = (2 : ℤ) ^ k * u)
    (hk : k + 3 ≤ e) (hu : u % 2 = 1) : padicValInt 2 A = k ∧ unit 2 A % 8 = u % 8 := by
  obtain ⟨d, rfl⟩ : ∃ d, e = k + d + 3 := ⟨e - k - 3, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, A = (2 : ℤ) ^ k * u + (2 : ℤ) ^ (k + d + 3) * q :=
    ⟨A / (2 : ℤ) ^ (k + d + 3), by rw [← h]; exact (Int.emod_add_mul_ediv A _).symm⟩
  have hA : A = ((2 : ℕ) : ℤ) ^ k * (u + 8 * ((2 : ℤ) ^ d * q)) := by
    rw [hq]; push_cast; ring
  have hw : ¬ ((2 : ℕ) : ℤ) ∣ u + 8 * ((2 : ℤ) ^ d * q) := by
    intro hd
    have hd' : (2 : ℤ) ∣ u + 8 * ((2 : ℤ) ^ d * q) := by exact_mod_cast hd
    have h8 : (2 : ℤ) ∣ 8 * ((2 : ℤ) ^ d * q) := Dvd.dvd.mul_right (by norm_num) _
    have hu2 : (2 : ℤ) ∣ u := (dvd_add_left h8).mp hd'
    omega
  obtain ⟨hv, hunit⟩ := decomposed Nat.prime_two hA hw
  exact ⟨hv, by rw [hunit, Int.add_mul_emod_self_left]⟩

theorem quarter_congr {u u' v v' : ℤ} (hu : u % 8 = u' % 8) (hv : v % 8 = v' % 8) :
    quarter u v = quarter u' v' := by
  have h1 : u % 4 = u' % 4 := by omega
  have h2 : v % 4 = v' % 4 := by omega
  unfold quarter
  rw [h1, h2]

theorem eighth_congr {u u' : ℤ} (hu : u % 8 = u' % 8) : eighth u = eighth u' := by
  unfold eighth
  rw [hu]

/-- The symbol at 2 from two residues with valuations k, l and odd parts u, v, or 0 when
    a residue leaves its odd part modulo 8 open. -/
def twoCore (e k : ℕ) (u : ℤ) (l : ℕ) (v : ℤ) : ℤ :=
  if k + 3 ≤ e ∧ l + 3 ≤ e ∧ u % 2 = 1 ∧ v % 2 = 1 then
    quarter u v * (eighth u ^ l * eighth v ^ k)
  else 0

/-- The symbol at 2 from residues modulo 2^e, or 0 when they do not fix it. An integer
    that is 1 modulo 8 has symbol 1 with every integer. -/
def twoAt (e : ℕ) (r s : ℤ) : ℤ :=
  if 3 ≤ e ∧ r % 8 = 1 then 1
  else if 3 ≤ e ∧ s % 8 = 1 then 1
  else twoCore e (split 2 e r).1 (split 2 e r).2 (split 2 e s).1 (split 2 e s).2

theorem twoAt_sound {e m : ℕ} (hm : (m : ℤ) = (2 : ℤ) ^ e) {A B ε : ℤ}
    (h : twoAt e (A % m) (B % m) = ε) (hε : ε ≠ 0) : twoSym A B = ε := by
  have h8 : 3 ≤ e → (8 : ℤ) ∣ (m : ℤ) := fun he => by
    obtain ⟨d, hd⟩ : ∃ d, e = d + 3 := ⟨e - 3, by omega⟩
    rw [hm, hd]
    exact ⟨2 ^ d, by ring⟩
  unfold twoAt at h
  split_ifs at h with c1 c2
  · obtain ⟨he, hA⟩ := c1
    rw [Int.emod_emod_of_dvd A (h8 he)] at hA
    rw [← h]
    exact twoSym_one hA B
  · obtain ⟨he, hB⟩ := c2
    rw [Int.emod_emod_of_dvd B (h8 he)] at hB
    rw [← h, twoSym_comm]
    exact twoSym_one hB A
  · unfold twoCore at h
    split_ifs at h with c3
    · obtain ⟨hk, hl, hu, hv⟩ := c3
      have eA : A % (2 : ℤ) ^ e = (2 : ℤ) ^ (split 2 e (A % m)).1 * (split 2 e (A % m)).2 := by
        rw [← hm]
        exact_mod_cast split_eq 2 e (A % m)
      have eB : B % (2 : ℤ) ^ e = (2 : ℤ) ^ (split 2 e (B % m)).1 * (split 2 e (B % m)).2 := by
        rw [← hm]
        exact_mod_cast split_eq 2 e (B % m)
      obtain ⟨vA, uA⟩ := residue_decomposed_two eA hk hu
      obtain ⟨vB, uB⟩ := residue_decomposed_two eB hl hv
      rw [← h]
      unfold twoSym
      rw [vA, vB, quarter_congr uA uB, eighth_congr uA, eighth_congr uB]
    · exact absurd h.symm hε

/-- The residues give the symbol ε at 2: those of a and b, or those of a cofactor in
    place of its partner. -/
def twoOk (e : ℕ) (ε a b ta tb : ℤ) : Bool :=
  decide (twoAt e a b = ε) || (decide (ta ≠ 0) && decide (twoAt e ta b = ε)) ||
    (decide (tb ≠ 0) && decide (twoAt e a tb = ε))

theorem twoOk_sound {e m : ℕ} (hm : (m : ℤ) = (2 : ℤ) ^ e) {ε a b ta tb r1 c1 r2 c2 : ℤ}
    (hε : ε ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (i1 : a * ta = r1 ^ 2 - b * c1 ^ 2)
    (i2 : b * tb = r2 ^ 2 - a * c2 ^ 2)
    (ok : twoOk e ε (a % m) (b % m) (ta % m) (tb % m) = true) : twoSym a b = ε := by
  simp only [twoOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with (ok | ⟨nz, ok⟩) | ⟨nz, ok⟩
  · exact twoAt_sound hm ok hε
  · have ht : ta ≠ 0 := by
      rintro rfl
      exact nz (Int.zero_emod _)
    rw [twoSym_cofactor ha hb ht i1]
    exact twoAt_sound hm ok hε
  · have ht : tb ≠ 0 := by
      rintro rfl
      exact nz (Int.zero_emod _)
    rw [twoSym_comm, twoSym_cofactor hb ha ht i2, twoSym_comm]
    exact twoAt_sound hm ok hε

/-- At every residue point that solves f modulo m, the check accepts the residues of the
    four forms. -/
def scan (m : ℕ) (c : ℤ → ℤ → ℤ → ℤ → Bool) (f fa fb fta ftb : Form ℤ) : ℕ → List ℤ → Bool
  | 0, xs => eval f xs % m != 0 ||
      c (eval fa xs % m) (eval fb xs % m) (eval fta xs % m) (eval ftb xs % m)
  | n + 1, xs => (residues m).all fun r => scan m c f fa fb fta ftb n (xs ++ [r])

theorem checked (m : ℕ) (c : ℤ → ℤ → ℤ → ℤ → Bool) (f fa fb fta ftb : Form ℤ) (xs : List ℤ)
    (pos : 0 < m) (cert : scan m c f fa fb fta ftb xs.length [] = true) (h : eval f xs = 0) :
    c (eval fa xs % m) (eval fb xs % m) (eval fta xs % m) (eval ftb xs % m) = true := by
  have specialize (ys zs : List ℤ) (ok : scan m c f fa fb fta ftb ys.length zs = true) :
      scan m c f fa fb fta ftb 0 (zs ++ ys.map (· % (m : ℤ))) = true := by
    induction ys generalizing zs with
    | nil => simpa using ok
    | cons y ys ih =>
      rw [List.length_cons, scan] at ok
      simpa only [List.map_cons, List.append_assoc, List.singleton_append]
        using ih _ (List.all_eq_true.mp ok _ (memResidues m pos y))
  have ok := specialize xs [] cert
  rw [List.nil_append, scan] at ok
  have hf := (QuadraticIdentity.eval_mod (m : ℤ) xs f).eq
  rw [h] at hf
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
  rcases ok with ok | ok
  · exact absurd (by simpa using hf.symm) ok
  · rw [(QuadraticIdentity.eval_mod (m : ℤ) xs fa).eq, (QuadraticIdentity.eval_mod (m : ℤ) xs fb).eq,
      (QuadraticIdentity.eval_mod (m : ℤ) xs fta).eq, (QuadraticIdentity.eval_mod (m : ℤ) xs ftb).eq]
    exact ok

/-- The symbol at an odd prime p of a linked pair on a curve f, by a scan modulo m = p^e. -/
theorem odd_symbol (p e m : ℕ) (ε : ℤ) (f fa fb fta ftb : Form ℤ) (xs : List ℤ)
    {r1 c1 r2 c2 : ℤ} (hp : p.Prime) (h2 : p ≠ 2) (he : 0 < e) (hm : (m : ℤ) = (p : ℤ) ^ e)
    (hε : ε ≠ 0) (cert : scan m (oddOk p e ε) f fa fb fta ftb xs.length [] = true)
    (h : eval f xs = 0) (ha : eval fa xs ≠ 0) (hb : eval fb xs ≠ 0)
    (i1 : eval fa xs * eval fta xs = r1 ^ 2 - eval fb xs * c1 ^ 2)
    (i2 : eval fb xs * eval ftb xs = r2 ^ 2 - eval fa xs * c2 ^ 2) :
    oddSym p (eval fa xs) (eval fb xs) = ε := by
  have pos : (0 : ℤ) < m := by
    rw [hm]
    exact pow_pos (by exact_mod_cast hp.pos) e
  exact oddOk_sound hp h2 he hm hε ha hb i1 i2
    (checked m _ f fa fb fta ftb xs (by exact_mod_cast pos) cert h)

/-- The symbol at 2 of a linked pair on a curve f, by a scan modulo m = 2^e. -/
theorem two_symbol (e m : ℕ) (ε : ℤ) (f fa fb fta ftb : Form ℤ) (xs : List ℤ)
    {r1 c1 r2 c2 : ℤ} (hm : (m : ℤ) = (2 : ℤ) ^ e) (hε : ε ≠ 0)
    (cert : scan m (twoOk e ε) f fa fb fta ftb xs.length [] = true)
    (h : eval f xs = 0) (ha : eval fa xs ≠ 0) (hb : eval fb xs ≠ 0)
    (i1 : eval fa xs * eval fta xs = r1 ^ 2 - eval fb xs * c1 ^ 2)
    (i2 : eval fb xs * eval ftb xs = r2 ^ 2 - eval fa xs * c2 ^ 2) :
    twoSym (eval fa xs) (eval fb xs) = ε := by
  have pos : (0 : ℤ) < m := by
    rw [hm]
    positivity
  exact twoOk_sound hm hε ha hb i1 i2
    (checked m _ f fa fb fta ftb xs (by exact_mod_cast pos) cert h)

/-- The product formula of a linked pair: the symbols at infinity, at 2 and at the odd
    primes of the Bezout constants and the cross constant multiply to 1. -/
theorem pair (E : List ℕ) (k : ℕ) {a b ta tb r1 c1 r2 c2 e1 g1 n1 e2 g2 n2 l m n : ℤ}
    (hE : ∀ p ∈ E, p.Prime) (odd : ∀ p ∈ E, p ≠ 2) (nd : E.Nodup) (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a * ta = r1 ^ 2 - b * c1 ^ 2) (h2 : b * tb = r2 ^ 2 - a * c2 ^ 2)
    (bz1 : e1 * r1 + g1 * c1 = n1) (bz2 : e2 * r2 + g2 * c2 = n2) (cross : l * a + m * b = n)
    (cover : (n1 * n2 * n).natAbs ∣ (2 * E.prod) ^ k) :
    realSym a b * twoSym a b * (E.map fun p => oddSym p a b).prod = 1 :=
  edge E hE odd nd ha hb h1 h2 bz1 bz2 cross fun p hp hd => by
    have hl : ∀ q ∈ 2 :: E, q.Prime := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.prime_two
      · exact hE q hq
    have mem := QuadraticIdentity.listed hp (2 :: E) k hl (by
      rw [List.prod_cons]
      exact dvd_trans (Int.natCast_dvd.mp hd) cover)
    exact List.mem_cons.mp mem

end Adynatos.LinkedIdentity
