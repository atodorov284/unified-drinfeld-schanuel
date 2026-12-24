module

public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.CrossTerms
public import UnifiedDrinfeldSchanuel.Carlitz.Cancellation.DeterminantDenominator

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The auxiliary value: exact valuation and common denominator (Note 15, (11)–(12))

Every matrix entry and every aligned sum `A_r` has the single denominator
`δ_n = D_n θ^{BM}`. Hence `x_n` has denominator `θ^{C_n} δ_n^{d+1}`, whose degree is
`C_n + (d+1)(n q^n + BM)` with `C_n = q^n · normExp`.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- Values with a prescribed polynomial denominator. -/
def HasDenom (δ : A F) (y : KInf F) : Prop := ∃ P : A F, y = polynomialMap P / polynomialMap δ

omit [Fintype F] in
theorem HasDenom.add {δ : A F} {y z : KInf F} (hy : HasDenom δ y) (hz : HasDenom δ z) :
    HasDenom δ (y + z) := by
  obtain ⟨P, rfl⟩ := hy
  obtain ⟨Q, rfl⟩ := hz
  exact ⟨P + Q, by rw [map_add, add_div]⟩

omit [Fintype F] in
theorem HasDenom.zero (δ : A F) : HasDenom δ 0 := ⟨0, by simp⟩

omit [Fintype F] in
theorem HasDenom.sum {ι : Type*} {δ : A F} (s : Finset ι) {f : ι → KInf F}
    (h : ∀ i ∈ s, HasDenom δ (f i)) : HasDenom δ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasDenom.zero δ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fintype F] in
theorem HasDenom.poly_mul {δ : A F} {y : KInf F} (Q : A F) (hy : HasDenom δ y) :
    HasDenom δ (polynomialMap Q * y) := by
  obtain ⟨P, rfl⟩ := hy
  exact ⟨Q * P, by rw [map_mul, mul_div_assoc]⟩

omit [Fintype F] in
theorem polynomialMap_ne_zero {P : A F} (hP : P ≠ 0) : polynomialMap P ≠ 0 :=
  (map_ne_zero_iff polynomialMap polynomialMap_injective).mpr hP

namespace AffineData

variable (R : AffineData F)

/-- The largest `H`-degree `B`. -/
def maxDeg : ℕ := R.I.sup id

omit [Fintype F] in
theorem le_maxDeg {b : ℕ} (hb : b ∈ R.I) : b ≤ R.maxDeg :=
  Finset.le_sup (f := id) hb

/-- The common row denominator `δ_n = D_n θ^{BM}`. -/
def rowDenom (n : ℕ) : A F := D (Fq := F) n * X ^ (R.maxDeg * scale F n)

theorem rowDenom_ne_zero (n : ℕ) : R.rowDenom n ≠ 0 :=
  mul_ne_zero (D_ne_zero Fintype.one_lt_card n) (pow_ne_zero _ X_ne_zero)

theorem natDegree_rowDenom (n : ℕ) :
    (R.rowDenom n).natDegree = n * q F ^ n + R.maxDeg * scale F n := by
  rw [rowDenom, natDegree_mul (D_ne_zero Fintype.one_lt_card n) (pow_ne_zero _ X_ne_zero),
    D_natDegree, natDegree_X_pow]

/-- The product `X_{b,r} b_r^b` has denominator `δ_n`. -/
theorem hasDenom_approx_prefix (n r b : ℕ) (hb : b ∈ R.I) (hn : r + R.J ≤ n)
    (hr : r ≤ scaleIndex F n) :
    HasDenom (R.rowDenom n) (R.approx b r n * prefixPow n r ^ b) := by
  obtain ⟨P1, h1⟩ := R.exists_approx_eq_div b r n hn
  obtain ⟨P2, h2⟩ := exists_prefixPow_eq_div (F := F) n r hr
  have hB := R.le_maxDeg hb
  refine ⟨P1 * P2 ^ b * X ^ ((R.maxDeg - b) * scale F n), ?_⟩
  have hD := polynomialMap_ne_zero (D_ne_zero (Fq := F) Fintype.one_lt_card n)
  have ht : polynomialMap (X : A F) ≠ 0 := polynomialMap_ne_zero X_ne_zero
  have hM : R.maxDeg * scale F n = (R.maxDeg - b) * scale F n + scale F n * b := by
    rw [mul_comm (scale F n) b, ← Nat.add_mul, Nat.sub_add_cancel hB]
  rw [h1, h2, rowDenom, hM]
  simp only [map_mul, map_pow, pow_add, pow_mul, div_pow]
  field_simp

theorem hasDenom_poly (n : ℕ) (P : A F) :
    HasDenom (R.rowDenom n) (polynomialMap P) :=
  ⟨P * R.rowDenom n, by rw [map_mul, mul_div_cancel_right₀ _ (polynomialMap_ne_zero
    (R.rowDenom_ne_zero n))]⟩

theorem hasDenom_entry (L ν g n : ℕ) (x : R.Row L g) (r : ℕ) (hr : r ≤ R.dim L g)
    (hn : R.dim L g + R.J ≤ n) :
    HasDenom (R.rowDenom n) (R.entry L ν g n x r) := by
  have hrn : r ≤ scaleIndex F n := by simp only [scaleIndex]; omega
  rcases x with (_ | ⟨b, p⟩) | ⟨j, ⟨b, a⟩⟩
  · apply HasDenom.sum
    intro b hb
    rw [mul_comm, periodCoeffMap_eq_pow, ← map_pow]
    exact (R.hasDenom_approx_prefix n r b (Finset.mem_insert_of_mem hb) (by omega) hrn).poly_mul _
  · simp only [entry]
    rw [mul_comm, periodCoeffMap_eq_pow, ← map_pow]
    exact (R.hasDenom_approx_prefix n r b (Finset.mem_insert_of_mem b.2) (by omega)
      hrn).poly_mul _
  · simp only [entry]
    obtain ⟨P2, h2⟩ := exists_prefixPow_eq_div (F := F) n r hrn
    have hB := R.le_maxDeg b.2
    refine ⟨(K F r).eval (Tpow F (n + j.val + 1)) * P2 ^ (b : ℕ) *
      X ^ ((R.maxDeg - b) * scale F n) * (R.rowBasis L b a : A F) ^ (q F ^ r) *
        D (Fq := F) n, ?_⟩
    have hD := polynomialMap_ne_zero (D_ne_zero (Fq := F) Fintype.one_lt_card n)
    have ht : polynomialMap (X : A F) ≠ 0 := polynomialMap_ne_zero X_ne_zero
    have hM : R.maxDeg * scale F n = (R.maxDeg - b) * scale F n + scale F n * b := by
      rw [mul_comm (scale F n) b, ← Nat.add_mul, Nat.sub_add_cancel hB]
    rw [h2, periodCoeffMap_eq_pow, rowDenom, hM]
    simp only [map_mul, map_pow, pow_add, pow_mul, div_pow]
    field_simp

theorem hasDenom_alignedSum (n r : ℕ) (hn : r + R.J ≤ n) (hr : r ≤ scaleIndex F n) :
    HasDenom (R.rowDenom n) (R.alignedSum n r) :=
  HasDenom.sum _ fun b hb => R.hasDenom_approx_prefix n r b hb hn hr

theorem hasDenom_coeffVec (L ν g n : ℕ) (hn : R.dim L g + R.J ≤ n)
    (r : Fin (R.dim L g + 1)) :
    HasDenom (X ^ (q F ^ n * R.normExp L g) * R.rowDenom n ^ R.dim L g)
      (R.coeffVec L ν g n r) := by
  classical
  let M' : Matrix (Fin (R.dim L g)) (Fin (R.dim L g)) (KInf F) :=
    (R.mat L ν g n).submatrix (R.targetIdx L g).succAbove r.succAbove
  have hent (a c : Fin (R.dim L g)) : HasDenom (R.rowDenom n) (M' a c) := by
    have h := R.mat_rowEquiv L ν g n ((R.rowEquiv L g).symm ((R.targetIdx L g).succAbove a))
      (r.succAbove c)
    rw [Equiv.apply_symm_apply] at h
    change HasDenom _ (R.mat L ν g n _ _)
    rw [h]
    exact R.hasDenom_entry L ν g n _ _ (Nat.lt_succ_iff.mp (r.succAbove c).isLt) hn
  choose P hP using hent
  have hdet := det_eq_div_rowDenominators M' (Matrix.of P) (fun _ => R.rowDenom n)
    (fun a c => hP a c)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdet
  refine ⟨(-1) ^ ((R.targetIdx L g : ℕ) + r) * (Matrix.of P).det, ?_⟩
  have hX : polynomialMap (X : A F) = theta := by simp [polynomialMap]
  have ht : (theta : KInf F) ≠ 0 := hX ▸ polynomialMap_ne_zero X_ne_zero
  change (u : KInf F) ^ (q F ^ n * R.normExp L g) *
    ((-1) ^ ((R.targetIdx L g : ℕ) + r) * M'.det) = _
  have hu : (u : KInf F) ≠ 0 := fun h => ht (by rw [theta, h, inv_zero])
  rw [hdet]
  simp only [map_mul, map_pow, map_neg, map_one, hX, theta, inv_pow]
  field_simp

/-- Note 15, (12): the auxiliary value has the explicit common denominator. -/
theorem hasDenom_aux (L ν g n : ℕ) (hn : R.dim L g + R.J ≤ n) :
    HasDenom (X ^ (q F ^ n * R.normExp L g) * R.rowDenom n ^ (R.dim L g + 1))
      (R.aux L ν g n) := by
  have hneg : ∀ {δ : A F} {y : KInf F}, HasDenom δ y → HasDenom δ (-y) := by
    rintro δ y ⟨P, rfl⟩
    exact ⟨-P, by rw [map_neg, neg_div]⟩
  apply hneg
  apply HasDenom.sum
  intro r _
  obtain ⟨P1, h1⟩ := R.hasDenom_coeffVec L ν g n hn r
  obtain ⟨P2, h2⟩ := R.hasDenom_alignedSum n r.val (by have := r.isLt; omega)
    (by have := r.isLt; simp only [scaleIndex]; omega)
  refine ⟨P1 * P2, ?_⟩
  rw [h1, h2, pow_succ, ← mul_assoc, div_mul_div_comm]
  simp only [map_mul]

theorem natDegree_auxDenom (L g n : ℕ) :
    (X ^ (q F ^ n * R.normExp L g) * R.rowDenom n ^ (R.dim L g + 1) : A F).natDegree =
      q F ^ n * R.normExp L g + (R.dim L g + 1) * (n * q F ^ n + R.maxDeg * scale F n) := by
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (R.rowDenom_ne_zero n)),
    natDegree_X_pow, natDegree_pow, natDegree_rowDenom]

end AffineData

end

end Carlitz
