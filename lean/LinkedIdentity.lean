import HilbertSymbol
import QuadraticIdentity

/- A linked pair of quadratic identities on the integer points of a curve (Grechuk and Go,
   arXiv:2610.18916): A * TA = R1^2 - B * C1^2 and B * TB = R2^2 - A * C2^2.
   The Hilbert symbol of A and B is 1 at every odd prime outside a finite list, so the
   symbols at 2, at infinity and at the listed primes multiply to 1. At each of those
   primes a scan of the residue classes of the curve modulo a power of the prime gives the
   symbol: from the residues of A and B, or from those of a cofactor, which has the symbol
   of its partner. The kernel compiles the curve and forms once into pure `ℕ` ASTs and
   evaluates valuations by `Nat.div`/`Nat.mod`, Legendre symbols by binary modular
   exponentiation, and Hilbert symbols by boolean parity XOR. -/
namespace Adynatos.LinkedIdentity
open Adynatos.Residues Adynatos.Hilbert

/-- The power of p in natural number r and the rest, by at most n pure-`ℕ` divisions. -/
def splitNat (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, r => (0, r)
  | n + 1, r =>
    if r % p == 0 then
      let sp := splitNat p n (r / p)
      (sp.1 + 1, sp.2)
    else (0, r)

theorem splitNat_eq (p : ℕ) : ∀ (n r : ℕ), r = p ^ (splitNat p n r).1 * (splitNat p n r).2
  | 0, r => by simp [splitNat]
  | n + 1, r => by
    unfold splitNat
    by_cases h : (r % p == 0) = true
    · simp only [h, ↓reduceIte]
      have hd : p * (r / p) = r := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h))
      have ih := splitNat_eq p n (r / p)
      calc r = p * (r / p) := hd.symm
        _ = p * (p ^ (splitNat p n (r / p)).1 * (splitNat p n (r / p)).2) := by rw [← ih]
        _ = p ^ ((splitNat p n (r / p)).1 + 1) * (splitNat p n (r / p)).2 := by ring
    · simp only [h, Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul]

/-- Structurally recursive binary modular exponentiation `(acc * b ^ e) % m`.
    Unconditionally equal to `(acc * b ^ e) % m`; finishes in ≤ 32 native `Nat` steps. -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, e, acc => (acc * b ^ e) % m
  | fuel + 1, b, e, acc =>
    if e == 0 then acc % m
    else if e % 2 == 0 then powModAux m fuel ((b * b) % m) (e / 2) acc
    else powModAux m fuel ((b * b) % m) (e / 2) ((acc * b) % m)

theorem powModAux_eq (m : ℕ) :
    ∀ (fuel b e acc : ℕ), powModAux m fuel b e acc = (acc * b ^ e) % m
  | 0, _, _, _ => rfl
  | fuel + 1, b, e, acc => by
    unfold powModAux
    by_cases he0 : (e == 0) = true
    · have h0 : e = 0 := beq_iff_eq.mp he0
      subst h0
      simp
    · simp only [he0, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : (e % 2 == 0) = true
      · have h2 : e % 2 = 0 := beq_iff_eq.mp hm
        have heq : e = 2 * (e / 2) := by omega
        simp only [hm, ↓reduceIte]
        rw [powModAux_eq m fuel ((b * b) % m) (e / 2) acc]
        conv_rhs => rw [heq, pow_mul, pow_two]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      · have h2 : e % 2 = 1 := by
          have : e % 2 ≠ 0 := fun z => hm (beq_iff_eq.mpr z)
          omega
        have heq : e = 2 * (e / 2) + 1 := by omega
        simp only [hm, Bool.false_eq_true, ↓reduceIte]
        rw [powModAux_eq m fuel ((b * b) % m) (e / 2) ((acc * b) % m)]
        conv_rhs => rw [heq, pow_succ, pow_mul, pow_two]
        rw [show acc * ((b * b) ^ (e / 2) * b) = (acc * b) * (b * b) ^ (e / 2) by ring]
        rw [Nat.mul_mod ((acc * b) % m), Nat.mod_mod, Nat.pow_mod ((b * b) % m), Nat.mod_mod,
          ← Nat.pow_mod, ← Nat.mul_mod]

def powMod (b e m : ℕ) : ℕ := powModAux m 32 (b % m) e 1

theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModAux_eq, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

/-- Pure-`ℕ` Euler's criterion returning `true` iff `(u | p) = +1` (for `¬ p ∣ u`). -/
def legNat (p u : ℕ) : Bool := powMod (u % p) (p / 2) p == 1

theorem legNat_eq {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {u : ℕ} (hu : ¬ (p : ℤ) ∣ (u : ℤ)) :
    (if legNat p u then (1 : ℤ) else -1) = jacobiSym (u : ℤ) p := by
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm h2)⟩
  have cast : (((u % p : ℕ) : ZMod p)) = ((u : ℤ) : ZMod p) := by
    rw [ZMod.natCast_mod, Int.cast_natCast]
  have hne : ((u : ℤ) : ZMod p) ≠ 0 := fun h =>
    hu ((ZMod.intCast_zmod_eq_zero_iff_dvd (u : ℤ) p).mp h)
  have key : ((legendreSym p (u : ℤ) : ℤ) : ZMod p) =
      (((u % p) ^ (p / 2) % p : ℕ) : ZMod p) := by
    rw [legendreSym.eq_pow, ZMod.natCast_mod, Nat.cast_pow, cast]
  rw [← jacobiSym.legendreSym.to_jacobiSym p (u : ℤ)]
  unfold legNat
  rw [powMod_eq]
  rcases legendreSym.eq_one_or_neg_one p hne with h | h
  · rw [h] at key ⊢
    have one : (u % p) ^ (p / 2) % p = 1 := by
      have h1 : ((1 : ℕ) : ZMod p) = (((u % p) ^ (p / 2) % p : ℕ) : ZMod p) := by
        rw [← key]; simp
      have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
      rw [Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt] at h3
      exact h3.symm
    simp only [one, beq_self_eq_true, ↓reduceIte]
  · rw [h] at key ⊢
    have other : ¬ (u % p) ^ (p / 2) % p = 1 := by
      intro h1
      rw [h1] at key
      exact ZMod.neg_one_ne_one (n := p) (by simpa using key)
    simp only [beq_false_of_ne other, Bool.false_eq_true, ↓reduceIte]

private theorem sign_pow_parity (neg : Bool) (n : ℕ) :
    (if neg then (-1 : ℤ) else 1) ^ n = if neg && (n % 2 == 1) then -1 else 1 := by
  cases neg
  · simp
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have hev : Even n := Nat.even_iff.mpr h
      simp [h, hev.neg_one_pow]
    · have hodd : Odd n := Nat.odd_iff.mpr h
      simp [h, hodd.neg_one_pow]

private theorem sign_mul_xor (a b c : Bool) :
    (if a then (-1 : ℤ) else 1) * ((if b then (-1 : ℤ) else 1) * (if c then (-1 : ℤ) else 1)) =
      if xor a (xor b c) then -1 else 1 := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem negOne_jacobi_eq {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (if p % 4 == 3 then (-1 : ℤ) else 1) = jacobiSym (-1) p := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr hodd), ZMod.χ₄_nat_eq_if_mod_four]
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h | h <;> simp [h, hodd]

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

/-- Pure `ℕ`/`Bool` odd-prime Hilbert symbol check: returns `true` only when residues `r, s`
    modulo `p^e` force `(A, B)_p = (if wantNeg then -1 else 1)`. -/
def oddAtNat (p e : ℕ) (wantNeg : Bool) (r s : ℕ) : Bool :=
  if r % p != 0 && legNat p r then !wantNeg
  else if s % p != 0 && legNat p s then !wantNeg
  else
    let sp1 := splitNat p e r
    let sp2 := splitNat p e s
    sp1.1 < e && sp2.1 < e && sp1.2 % p != 0 && sp2.2 % p != 0 &&
      (xor ((p % 4 == 3) && ((sp1.1 * sp2.1) % 2 == 1))
        (xor (!legNat p sp1.2 && (sp2.1 % 2 == 1))
          (!legNat p sp2.2 && (sp1.1 % 2 == 1))) == wantNeg)

theorem oddAtNat_sound {p e m : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : 0 < e)
    (hm : (m : ℤ) = (p : ℤ) ^ e) {A B : ℤ} {wantNeg : Bool}
    (h : oddAtNat p e wantNeg (A % (m : ℤ)).toNat (B % (m : ℤ)).toNat = true) :
    oddSym p A B = if wantNeg then -1 else 1 := by
  have hmpos : (0 : ℤ) < m := by rw [hm]; exact pow_pos (by exact_mod_cast hp.pos) e
  have hdiv : (p : ℤ) ∣ (m : ℤ) := by rw [hm]; exact dvd_pow_self _ (by omega)
  have hcast : ∀ X : ℤ, (((X % (m : ℤ)).toNat : ℕ) : ℤ) = X % (m : ℤ) := fun X =>
    Int.toNat_of_nonneg (Int.emod_nonneg X hmpos.ne')
  have square : ∀ X : ℤ, (X % (m : ℤ)).toNat % p ≠ 0 → legNat p (X % (m : ℤ)).toNat = true →
      ¬ (p : ℤ) ∣ X ∧ jacobiSym X p = 1 := by
    intro X hnz hleg
    have hndm : ¬ (p : ℤ) ∣ (((X % (m : ℤ)).toNat : ℕ) : ℤ) := by
      intro hd
      exact hnz (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hd))
    have hnd : ¬ (p : ℤ) ∣ X := by
      intro hd
      apply hndm
      rw [hcast X]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.emod_emod_of_dvd X hdiv]; exact Int.emod_eq_zero_of_dvd hd)
    refine ⟨hnd, ?_⟩
    have hJ := legNat_eq hp h2 hndm
    rw [hleg, hcast X] at hJ
    simp only [↓reduceIte] at hJ
    have hmod : X % (m : ℤ) ≡ X [ZMOD (p : ℤ)] := by
      rw [Int.ModEq, Int.emod_emod_of_dvd X hdiv]
    rw [jac_congr (Int.modEq_iff_dvd.mp hmod.symm)] at hJ
    exact hJ.symm
  unfold oddAtNat at h
  by_cases c1 : ((A % (m : ℤ)).toNat % p != 0 && legNat p (A % (m : ℤ)).toNat) = true
  · simp only [c1, ↓reduceIte] at h
    have hwn : wantNeg = false := by cases wantNeg <;> simp at h ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at c1
    obtain ⟨hnd, hJ⟩ := square A c1.1 c1.2
    rw [hwn]
    exact oddSym_square hp hnd hJ B
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c2 : ((B % (m : ℤ)).toNat % p != 0 && legNat p (B % (m : ℤ)).toNat) = true
    · simp only [c2, ↓reduceIte] at h
      have hwn : wantNeg = false := by cases wantNeg <;> simp at h ⊢
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at c2
      obtain ⟨hnd, hJ⟩ := square B c2.1 c2.2
      rw [hwn, oddSym_comm]
      exact oddSym_square hp hnd hJ A
    · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hk, hl⟩, hu⟩, hv⟩, hxor⟩ := h
      set sp1 := splitNat p e (A % (m : ℤ)).toNat
      set sp2 := splitNat p e (B % (m : ℤ)).toNat
      have hu' : ¬ (p : ℤ) ∣ (sp1.2 : ℤ) := fun hd =>
        hu (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hd))
      have hv' : ¬ (p : ℤ) ∣ (sp2.2 : ℤ) := fun hd =>
        hv (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hd))
      have eA : A % (p : ℤ) ^ e = (p : ℤ) ^ sp1.1 * (sp1.2 : ℤ) := by
        rw [← hm, ← hcast A]
        exact_mod_cast splitNat_eq p e (A % (m : ℤ)).toNat
      have eB : B % (p : ℤ) ^ e = (p : ℤ) ^ sp2.1 * (sp2.2 : ℤ) := by
        rw [← hm, ← hcast B]
        exact_mod_cast splitNat_eq p e (B % (m : ℤ)).toNat
      obtain ⟨vA, jA⟩ := residue_decomposed hp eA hk hu'
      obtain ⟨vB, jB⟩ := residue_decomposed hp eB hl hv'
      unfold oddSym
      rw [vA, vB, jA, jB, ← negOne_jacobi_eq hp h2, ← legNat_eq hp h2 hu', ← legNat_eq hp h2 hv']
      have flipLeg : ∀ b : Bool, (if b then (1 : ℤ) else -1) = if !b then (-1 : ℤ) else 1 := by
        intro b; cases b <;> rfl
      rw [flipLeg (legNat p sp1.2), flipLeg (legNat p sp2.2)]
      rw [sign_pow_parity, sign_pow_parity, sign_pow_parity, sign_mul_xor, hxor]

/-- The residues give the symbol ε at p: those of a and b, or those of a cofactor in
    place of its partner. -/
def oddOk (p e : ℕ) (ε : ℤ) (a b ta tb : ℕ) : Bool :=
  let wantNeg := decide (ε = -1)
  (decide (ε = 1) || wantNeg) &&
    (oddAtNat p e wantNeg a b ||
      (ta != 0 && oddAtNat p e wantNeg ta b) ||
      (tb != 0 && oddAtNat p e wantNeg a tb))

theorem oddOk_sound {p e m : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : 0 < e)
    (hm : (m : ℤ) = (p : ℤ) ^ e) {ε a b ta tb r1 c1 r2 c2 : ℤ} (_hε : ε ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (i1 : a * ta = r1 ^ 2 - b * c1 ^ 2) (i2 : b * tb = r2 ^ 2 - a * c2 ^ 2)
    (ok : oddOk p e ε (a % m).toNat (b % m).toNat (ta % m).toNat (tb % m).toNat = true) :
    oddSym p a b = ε := by
  dsimp only [oddOk] at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at ok
  obtain ⟨hpm, ok⟩ := ok
  have heps : (if decide (ε = -1) then (-1 : ℤ) else 1) = ε := by
    rcases hpm with rfl | rfl <;> rfl
  rw [← heps]
  rcases ok with (ok | ⟨nz, ok⟩) | ⟨nz, ok⟩
  · exact oddAtNat_sound hp h2 he hm ok
  · have ht : ta ≠ 0 := by
      rintro rfl
      exact nz (by simp)
    rw [oddSym_cofactor hp ha hb ht i1]
    exact oddAtNat_sound hp h2 he hm ok
  · have ht : tb ≠ 0 := by
      rintro rfl
      exact nz (by simp)
    rw [oddSym_comm, oddSym_cofactor hp hb ha ht i2, oddSym_comm]
    exact oddAtNat_sound hp h2 he hm ok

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

/-- Pure `ℕ`/`Bool` Hilbert symbol check at `p = 2`. -/
def twoAtNat (e : ℕ) (wantNeg : Bool) (r s : ℕ) : Bool :=
  if 3 ≤ e && r % 8 == 1 then !wantNeg
  else if 3 ≤ e && s % 8 == 1 then !wantNeg
  else
    let sp1 := splitNat 2 e r
    let sp2 := splitNat 2 e s
    sp1.1 + 3 ≤ e && sp2.1 + 3 ≤ e && sp1.2 % 2 == 1 && sp2.2 % 2 == 1 &&
      (xor ((sp1.2 % 4 == 3) && (sp2.2 % 4 == 3))
        (xor ((sp1.2 % 8 == 3 || sp1.2 % 8 == 5) && (sp2.1 % 2 == 1))
          ((sp2.2 % 8 == 3 || sp2.2 % 8 == 5) && (sp1.1 % 2 == 1))) == wantNeg)

theorem twoAtNat_sound {e m : ℕ} (hm : (m : ℤ) = (2 : ℤ) ^ e) {A B : ℤ} {wantNeg : Bool}
    (h : twoAtNat e wantNeg (A % (m : ℤ)).toNat (B % (m : ℤ)).toNat = true) :
    twoSym A B = if wantNeg then -1 else 1 := by
  have hmpos : (0 : ℤ) < m := by rw [hm]; positivity
  have hcast : ∀ X : ℤ, (((X % (m : ℤ)).toNat : ℕ) : ℤ) = X % (m : ℤ) := fun X =>
    Int.toNat_of_nonneg (Int.emod_nonneg X hmpos.ne')
  have h8 : 3 ≤ e → (8 : ℤ) ∣ (m : ℤ) := fun he => by
    obtain ⟨d, hd⟩ : ∃ d, e = d + 3 := ⟨e - 3, by omega⟩
    rw [hm, hd]
    exact ⟨2 ^ d, by ring⟩
  have mod8 : ∀ X : ℤ, 3 ≤ e → (X % (m : ℤ)).toNat % 8 = 1 → X % 8 = 1 := fun X he h1 => by
    have hz : (X % (m : ℤ)) % 8 = 1 := by
      rw [← hcast X]
      exact_mod_cast h1
    rwa [Int.emod_emod_of_dvd X (h8 he)] at hz
  unfold twoAtNat at h
  by_cases c1 : (3 ≤ e && (A % (m : ℤ)).toNat % 8 == 1) = true
  · simp only [c1, ↓reduceIte] at h
    have hwn : wantNeg = false := by cases wantNeg <;> simp at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c1
    rw [hwn]
    exact twoSym_one (mod8 A c1.1 c1.2) B
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c2 : (3 ≤ e && (B % (m : ℤ)).toNat % 8 == 1) = true
    · simp only [c2, ↓reduceIte] at h
      have hwn : wantNeg = false := by cases wantNeg <;> simp at h ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c2
      rw [hwn, twoSym_comm]
      exact twoSym_one (mod8 B c2.1 c2.2) A
    · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hk, hl⟩, hu⟩, hv⟩, hxor⟩ := h
      set sp1 := splitNat 2 e (A % (m : ℤ)).toNat
      set sp2 := splitNat 2 e (B % (m : ℤ)).toNat
      have hu' : (sp1.2 : ℤ) % 2 = 1 := by exact_mod_cast hu
      have hv' : (sp2.2 : ℤ) % 2 = 1 := by exact_mod_cast hv
      have eA : A % (2 : ℤ) ^ e = (2 : ℤ) ^ sp1.1 * (sp1.2 : ℤ) := by
        rw [← hm, ← hcast A]
        exact_mod_cast splitNat_eq 2 e (A % (m : ℤ)).toNat
      have eB : B % (2 : ℤ) ^ e = (2 : ℤ) ^ sp2.1 * (sp2.2 : ℤ) := by
        rw [← hm, ← hcast B]
        exact_mod_cast splitNat_eq 2 e (B % (m : ℤ)).toNat
      obtain ⟨vA, uA⟩ := residue_decomposed_two eA hk hu'
      obtain ⟨vB, uB⟩ := residue_decomposed_two eB hl hv'
      unfold twoSym
      rw [vA, vB, quarter_congr uA uB, eighth_congr uA, eighth_congr uB]
      have hq : quarter (sp1.2 : ℤ) (sp2.2 : ℤ) =
          if (sp1.2 % 4 == 3) && (sp2.2 % 4 == 3) then (-1 : ℤ) else 1 := by
        unfold quarter
        have h1 : (sp1.2 : ℤ) % 4 = 3 ↔ sp1.2 % 4 = 3 := by omega
        have h2 : (sp2.2 : ℤ) % 4 = 3 ↔ sp2.2 % 4 = 3 := by omega
        by_cases a : sp1.2 % 4 = 3 <;> by_cases b : sp2.2 % 4 = 3 <;> simp [h1, h2, a, b]
      have he_eq : ∀ u : ℕ, u % 2 = 1 →
          eighth (u : ℤ) = if (u % 8 == 3 || u % 8 == 5) then (-1 : ℤ) else 1 := by
        intro u ho
        unfold eighth
        have hm8 : (u : ℤ) % 8 = ((u % 8 : ℕ) : ℤ) := by push_cast; rfl
        rw [hm8]
        have hcases : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
        rcases hcases with h8 | h8 | h8 | h8 <;> simp [h8]
      rw [hq, he_eq sp1.2 hu, he_eq sp2.2 hv, sign_pow_parity, sign_pow_parity, sign_mul_xor, hxor]

/-- The residues give the symbol ε at 2: those of a and b, or those of a cofactor in
    place of its partner. -/
def twoOk (e : ℕ) (ε : ℤ) (a b ta tb : ℕ) : Bool :=
  let wantNeg := decide (ε = -1)
  (decide (ε = 1) || wantNeg) &&
    (twoAtNat e wantNeg a b ||
      (ta != 0 && twoAtNat e wantNeg ta b) ||
      (tb != 0 && twoAtNat e wantNeg a tb))

theorem twoOk_sound {e m : ℕ} (hm : (m : ℤ) = (2 : ℤ) ^ e) {ε a b ta tb r1 c1 r2 c2 : ℤ}
    (_hε : ε ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (i1 : a * ta = r1 ^ 2 - b * c1 ^ 2)
    (i2 : b * tb = r2 ^ 2 - a * c2 ^ 2)
    (ok : twoOk e ε (a % m).toNat (b % m).toNat (ta % m).toNat (tb % m).toNat = true) :
    twoSym a b = ε := by
  dsimp only [twoOk] at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at ok
  obtain ⟨hpm, ok⟩ := ok
  have heps : (if decide (ε = -1) then (-1 : ℤ) else 1) = ε := by
    rcases hpm with rfl | rfl <;> rfl
  rw [← heps]
  rcases ok with (ok | ⟨nz, ok⟩) | ⟨nz, ok⟩
  · exact twoAtNat_sound hm ok
  · have ht : ta ≠ 0 := by
      rintro rfl
      exact nz (by simp)
    rw [twoSym_cofactor ha hb ht i1]
    exact twoAtNat_sound hm ok
  · have ht : tb ≠ 0 := by
      rintro rfl
      exact nz (by simp)
    rw [twoSym_comm, twoSym_cofactor hb ha ht i2, twoSym_comm]
    exact twoAtNat_sound hm ok

/-- At every residue point that solves f modulo m, the check accepts the residues of the
    four forms. Compiles all five forms once to pure `ℕ` ASTs and runs `allNat` loops. -/
def scanAux (m : ℕ) (c : ℕ → ℕ → ℕ → ℕ → Bool)
    (cf cfa cfb cfta cftb : QuadraticIdentity.NatForm) : ℕ → List ℕ → Bool
  | 0, xs => QuadraticIdentity.evalNat xs cf % m != 0 ||
      c (QuadraticIdentity.evalNat xs cfa % m) (QuadraticIdentity.evalNat xs cfb % m)
        (QuadraticIdentity.evalNat xs cfta % m) (QuadraticIdentity.evalNat xs cftb % m)
  | n + 1, xs => QuadraticIdentity.allNat (fun r => scanAux m c cf cfa cfb cfta cftb n (xs ++ [r])) m

def scan (m : ℕ) (c : ℕ → ℕ → ℕ → ℕ → Bool) (f fa fb fta ftb : Form ℤ) : ℕ → List ℤ → Bool
  | 2, [] =>
    let cf := QuadraticIdentity.compileNat m f
    let cfa := QuadraticIdentity.compileNat m fa
    let cfb := QuadraticIdentity.compileNat m fb
    let cfta := QuadraticIdentity.compileNat m fta
    let cftb := QuadraticIdentity.compileNat m ftb
    QuadraticIdentity.allNat (fun x => QuadraticIdentity.allNat (fun y =>
      QuadraticIdentity.evalNat2 x y cf % m != 0 ||
        c (QuadraticIdentity.evalNat2 x y cfa % m) (QuadraticIdentity.evalNat2 x y cfb % m)
          (QuadraticIdentity.evalNat2 x y cfta % m) (QuadraticIdentity.evalNat2 x y cftb % m)) m) m
  | n, xs =>
    let cf := QuadraticIdentity.compileNat m f
    let cfa := QuadraticIdentity.compileNat m fa
    let cfb := QuadraticIdentity.compileNat m fb
    let cfta := QuadraticIdentity.compileNat m fta
    let cftb := QuadraticIdentity.compileNat m ftb
    scanAux m c cf cfa cfb cfta cftb n (xs.map fun z => (z % (m : ℤ)).toNat)

theorem checked (m : ℕ) (c : ℕ → ℕ → ℕ → ℕ → Bool) (f fa fb fta ftb : Form ℤ) (xs : List ℤ)
    (pos : 0 < m) (cert : scan m c f fa fb fta ftb xs.length [] = true) (h : eval f xs = 0) :
    c (eval fa xs % m).toNat (eval fb xs % m).toNat
      (eval fta xs % m).toNat (eval ftb xs % m).toNat = true := by
  have hz : eval f xs % (m : ℤ) = 0 := by rw [h, Int.zero_emod]
  have toNatEq : ∀ (n : ℕ) (z : ℤ), (n : ℤ) = z → n = z.toNat := fun n z he => by
    rw [← he, Int.toNat_natCast]
  cases xs with
  | nil =>
    simp only [List.length_nil, scan, scanAux, List.map_nil, Bool.or_eq_true, bne_iff_ne, ne_eq] at cert
    rcases cert with ok | ok
    · have := QuadraticIdentity.evalNat_mod pos [] f
      rw [hz] at this; exact absurd (by exact_mod_cast this) ok
    · rw [← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos [] fa),
          ← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos [] fb),
          ← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos [] fta),
          ← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos [] ftb)]
      exact ok
  | cons x0 t1 =>
    cases t1 with
    | nil =>
      simp only [List.length_cons, List.length_nil, scan, scanAux, List.map_nil] at cert
      have c0 := QuadraticIdentity.allNat_mod pos cert x0
      simp only [List.nil_append, Bool.or_eq_true, bne_iff_ne, ne_eq] at c0
      rcases c0 with ok | ok
      · have := QuadraticIdentity.evalNat_mod pos [x0] f
        rw [hz] at this; exact absurd (by exact_mod_cast this) ok
      · rw [← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos [x0] fa),
            ← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos [x0] fb),
            ← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos [x0] fta),
            ← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos [x0] ftb)]
        simpa using ok
    | cons x1 t2 =>
      cases t2 with
      | nil =>
        simp only [List.length_cons, List.length_nil, scan] at cert
        have c0 := QuadraticIdentity.allNat_mod pos (QuadraticIdentity.allNat_mod pos cert x0) x1
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at c0
        rcases c0 with ok | ok
        · have := QuadraticIdentity.evalNat2_mod pos x0 x1 f
          rw [hz] at this; exact absurd (by exact_mod_cast this) ok
        · rw [← toNatEq _ _ (QuadraticIdentity.evalNat2_mod pos x0 x1 fa),
              ← toNatEq _ _ (QuadraticIdentity.evalNat2_mod pos x0 x1 fb),
              ← toNatEq _ _ (QuadraticIdentity.evalNat2_mod pos x0 x1 fta),
              ← toNatEq _ _ (QuadraticIdentity.evalNat2_mod pos x0 x1 ftb)]
          exact ok
      | cons x2 t3 =>
        let xs' := x0 :: x1 :: x2 :: t3
        have cert' : scanAux m c (QuadraticIdentity.compileNat m f)
            (QuadraticIdentity.compileNat m fa) (QuadraticIdentity.compileNat m fb)
            (QuadraticIdentity.compileNat m fta) (QuadraticIdentity.compileNat m ftb)
            xs'.length [] = true := cert
        have specialize (ys : List ℤ) (zs : List ℕ)
            (ok : scanAux m c (QuadraticIdentity.compileNat m f)
              (QuadraticIdentity.compileNat m fa) (QuadraticIdentity.compileNat m fb)
              (QuadraticIdentity.compileNat m fta) (QuadraticIdentity.compileNat m ftb)
              ys.length zs = true) :
            scanAux m c (QuadraticIdentity.compileNat m f)
              (QuadraticIdentity.compileNat m fa) (QuadraticIdentity.compileNat m fb)
              (QuadraticIdentity.compileNat m fta) (QuadraticIdentity.compileNat m ftb)
              0 (zs ++ ys.map fun z => (z % (m : ℤ)).toNat) = true := by
          induction ys generalizing zs with
          | nil => simpa using ok
          | cons y ys ih =>
            rw [List.length_cons, scanAux] at ok
            simpa only [List.map_cons, List.append_assoc, List.singleton_append]
              using ih _ (QuadraticIdentity.allNat_mod pos ok y)
        have ok := specialize xs' [] cert'
        simp only [List.nil_append, scanAux, Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
        rcases ok with ok | ok
        · have := QuadraticIdentity.evalNat_mod pos xs' f
          rw [hz] at this; exact absurd (by exact_mod_cast this) ok
        · rw [← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos xs' fa),
              ← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos xs' fb),
              ← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos xs' fta),
              ← toNatEq _ _ (QuadraticIdentity.evalNat_mod pos xs' ftb)]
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
