module

public import UnifiedDrinfeldSchanuel.Carlitz.Period.TailSplit

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Affine Frobenius relations and their aligned exponential tails

A hypothetical relation of Note 15, §3, has the form
`∑_{b ∈ I} S_b(e) H^b = 0` with `S_b(X) = s_{b,*} + ∑_{j ≤ J} s_{b,j} X^{q^j}`
and coefficients in `A = F[θ]`. This file records, for one such relation,
the aligned approximants `X_{b,r} = S_{b,n-r}^{q^r}` of Note 15, §4, the exact
tail identity (1), its valuation bound, and the common denominator (2).

Lean's `E N` sums the factorial indices below `N`, so Note 15's `E_{N-j}` is
`E (N - j + 1)` here.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F]

/-- The coefficient data of an affine Frobenius-linear relation in `e` with
polynomial dependence on `H`. The relation uses `b ∈ insert 0 Iplus`. -/
structure AffineData (F : Type*) [Field F] where
  Iplus : Finset ℕ
  J : ℕ
  sStar : ℕ → A F
  s : ℕ → ℕ → A F

namespace AffineData

variable (R : AffineData F)

/-- All `H`-degrees occurring in the relation. -/
def I : Finset ℕ := insert 0 R.Iplus

variable [Fintype F]

/-- The value `S_b(e)`. -/
def value (b : ℕ) : KInf F :=
  polynomialMap (R.sStar b) +
    ∑ j ∈ Finset.range (R.J + 1), polynomialMap (R.s b j) * expOne ^ (q F ^ j)

/-- The aligned approximant `X_{b,r} = S_{b,n-r}^{q^r}`. -/
def approx (b r n : ℕ) : KInf F :=
  (polynomialMap (R.sStar b) +
    ∑ j ∈ Finset.range (R.J + 1),
      polynomialMap (R.s b j) * E (n - r - j + 1) ^ (q F ^ j)) ^ (q F ^ r)

/-- The error summand at factorial index `h`; see `errTerm_eq`. -/
def errTerm (b r h : ℕ) : KInf F :=
  ∑ j ∈ Finset.range (R.J + 1), polynomialMap (R.s b j) ^ (q F ^ r) * alignedExpTerm (r + j) h

/-- The kernel polynomial `R_b(T) = ∑_j s_{b,j} K_j(T)`. -/
def kernelPoly (b : ℕ) : Polynomial (A F) :=
  ∑ j ∈ Finset.range (R.J + 1), C (R.s b j) * K F j

omit [Fintype F] in
private theorem fractionMap_div (P Q : A F) :
    fractionMap (algebraMap (A F) (k F) P / algebraMap (A F) (k F) Q) =
      polynomialMap P / polynomialMap Q := by
  unfold fractionMap
  exact RatFunc.liftAlgHom_apply_div (φ := polynomialMap (F := F)) _ P Q

private theorem frob_pow_pow (x : KInf F) (r j : ℕ) :
    (x ^ (q F ^ j)) ^ (q F ^ r) = x ^ (q F ^ (r + j)) := by
  rw [← pow_mul, ← pow_add, add_comm]

/-- Note 15, (1): the aligned exponential error is a convergent sum
starting at factorial index `n + 1`. -/
theorem hasSum_errTerm (b r n : ℕ) (hn : r + R.J ≤ n) :
    HasSum (fun i => R.errTerm b r (n + 1 + i)) (R.value b ^ (q F ^ r) - R.approx b r n) := by
  have hdiff : R.value b ^ (q F ^ r) - R.approx b r n =
      ∑ j ∈ Finset.range (R.J + 1), polynomialMap (R.s b j) ^ (q F ^ r) *
        (expOne - E (n - (r + j) + 1)) ^ (q F ^ (r + j)) := by
    rw [value, approx, ← tailFrobenius_apply, ← tailFrobenius_apply, ← map_sub]
    simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [tailFrobenius_apply, tailFrobenius_apply, ← tailFrobenius_apply (F := F) j,
      ← tailFrobenius_apply (F := F) j, ← map_sub, tailFrobenius_apply, frob_pow_pow,
      Nat.sub_sub]
  rw [hdiff]
  apply hasSum_sum
  intro j hj
  have hj' : r + j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  exact (hasSum_alignedExpTail n (r + j) hj').mul_left _

/-- The approximants converge to the Frobenius twist of the value. -/
theorem tendsto_approx (b r : ℕ) :
    Tendsto (fun n => R.approx b r n) atTop (𝓝 (R.value b ^ (q F ^ r))) := by
  apply Tendsto.pow
  apply Tendsto.const_add
  apply tendsto_finsetSum
  intro j _
  apply Tendsto.const_mul
  apply Tendsto.pow
  apply (tendsto_E (F := F)).comp
  apply tendsto_atTop_atTop.mpr
  intro N
  exact ⟨N + r + j, fun n hn => by omega⟩

/-- Note 15, (2): every aligned approximant has denominator `D_n`. -/
theorem exists_approx_eq_div (b r n : ℕ) (hn : r + R.J ≤ n) :
    ∃ P : A F, R.approx b r n = polynomialMap P / polynomialMap (D (Fq := F) n) := by
  classical
  have hD : polynomialMap (D (Fq := F) n) ≠ 0 :=
    (map_ne_zero_iff polynomialMap polynomialMap_injective).mpr
      (D_ne_zero Fintype.one_lt_card n)
  have hterm (j : ℕ) (hj : j ∈ Finset.range (R.J + 1)) : ∃ P : A F,
      (polynomialMap (R.s b j) * E (n - r - j + 1) ^ (q F ^ j)) ^ (q F ^ r) =
        polynomialMap P / polynomialMap (D (Fq := F) n) := by
    have hj' : r + j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    obtain ⟨P, hP⟩ := exists_polynomial_E_pow_common (F := F) n (r + j) hj'
    refine ⟨R.s b j ^ (q F ^ r) * P, ?_⟩
    rw [mul_pow, frob_pow_pow, Nat.sub_sub, hP, map_mul, map_pow, mul_div_assoc]
  choose! P hP using hterm
  refine ⟨R.sStar b ^ (q F ^ r) * D (Fq := F) n + ∑ j ∈ Finset.range (R.J + 1), P j, ?_⟩
  rw [approx, ← tailFrobenius_apply, map_add, map_sum]
  simp only [tailFrobenius_apply]
  rw [Finset.sum_congr rfl hP, ← Finset.sum_div, map_add, map_sum, add_div, map_mul, map_pow,
    mul_div_cancel_right₀ _ hD]

/-- The error summand through the kernel polynomial: in Note 15 notation,
`K_r(T_h) R_b^{(r)}(T_h) / D_h`. -/
theorem errTerm_eq (b r h : ℕ) :
    R.errTerm b r h =
      polynomialMap ((K F r).eval (Tpow F h)) *
        (R.kernelPoly b).eval₂ (periodCoeffMap r) (polynomialMap (Tpow F h)) /
          polynomialMap (D (Fq := F) h) := by
  have hK (j : ℕ) : (K F (r + j)).eval (Tpow F h) =
      (K F r).eval (Tpow F h) *
        ∏ i ∈ Finset.range j, (Tpow F h - X ^ (q F ^ (r + i))) := by
    simp [K, eval_prod, Finset.prod_range_add]
  have hKj (j : ℕ) : (K F j).eval₂ (periodCoeffMap r) (polynomialMap (Tpow F h)) =
      polynomialMap (∏ i ∈ Finset.range j, (Tpow F h - X ^ (q F ^ (r + i)))) := by
    rw [K, ← coe_eval₂RingHom, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [coe_eval₂RingHom, eval₂_sub, eval₂_X, eval₂_C, map_sub]
    congr 1
    simp only [periodCoeffMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      tailFrobenius_apply, map_pow]
    rw [← pow_mul, ← pow_add]
  rw [errTerm, kernelPoly, ← coe_eval₂RingHom, map_sum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [coe_eval₂RingHom, alignedExpTerm, fractionMap_div, hK, eval₂_mul, eval₂_C, hKj]
  simp only [periodCoeffMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
    tailFrobenius_apply, map_mul]
  ring


omit [Fintype F] in
/-- A polynomial of degree at most `N` has valuation at most `exp N` at infinity. -/
theorem w_polynomialMap_le {P : A F} {N : ℕ} (h : P.natDegree ≤ N) :
    w (polynomialMap P) ≤ exp (N : ℤ) := by
  by_cases hP : P = 0
  · simp [hP]
  rw [w_polynomial hP, exp_le_exp]
  exact_mod_cast h

/-- `deg K_r(T_h) ≤ r q^h` once `r ≤ h`. -/
theorem natDegree_K_eval_le (r h : ℕ) (hr : r ≤ h) :
    ((K F r).eval (Tpow F h)).natDegree ≤ r * q F ^ h := by
  have hq : 1 < q F := Fintype.one_lt_card
  rw [eval_K, Kr_eval]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    ∑ i ∈ Finset.range r, (Tpow F h - X ^ (q F ^ i)).natDegree
        ≤ ∑ _i ∈ Finset.range r, q F ^ h := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : q F ^ i ≤ q F ^ h :=
        Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hi; omega)
      refine (natDegree_sub_le _ _).trans ?_
      simp only [Tpow, natDegree_pow, natDegree_X, mul_one]
      exact max_le le_rfl hi'
    _ = r * q F ^ h := by simp

/-- Valuation of one aligned error summand. -/
theorem w_errTerm_le (b r h σ : ℕ) (hσ : ∀ j ≤ R.J, (R.s b j).natDegree ≤ σ)
    (hh : r + R.J ≤ h) :
    w (R.errTerm b r h) ≤
      exp (((q F ^ r * σ + (r + R.J) * q F ^ h : ℕ) : ℤ) - (h * q F ^ h : ℕ)) := by
  have hq : 1 < q F := Fintype.one_lt_card
  apply w.map_sum_le
  intro j hj
  have hj' : j ≤ R.J := by have := Finset.mem_range.mp hj; omega
  rw [map_mul, alignedExpTerm, fractionMap_div, map_div₀, map_pow,
    w_polynomial (D_ne_zero hq h), D_natDegree]
  have h1 : w (polynomialMap (R.s b j)) ^ (q F ^ r) ≤ exp ((q F ^ r * σ : ℕ) : ℤ) := by
    calc
      _ ≤ exp (σ : ℤ) ^ (q F ^ r) := pow_le_pow_left₀ zero_le (w_polynomialMap_le (hσ j hj')) _
      _ = _ := by rw [← exp_nsmul]; push_cast; ring_nf
  have h2 : w (polynomialMap ((K F (r + j)).eval (Tpow F h))) ≤
      exp (((r + R.J) * q F ^ h : ℕ) : ℤ) :=
    (w_polynomialMap_le (natDegree_K_eval_le (r + j) h (by omega))).trans
      (exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right _ (by omega)))
  calc
    _ ≤ exp ((q F ^ r * σ : ℕ) : ℤ) *
        (exp (((r + R.J) * q F ^ h : ℕ) : ℤ) / exp ((h * q F ^ h : ℕ) : ℤ)) := by
      apply mul_le_mul' h1
      exact div_le_div_of_nonneg_right h2 zero_le
    _ = _ := by rw [← exp_sub, ← exp_add]; push_cast; ring_nf

/-- `R_b` has `T`-degree at most `J`. -/
theorem natDegree_kernelPoly_le (b : ℕ) : (R.kernelPoly b).natDegree ≤ R.J := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc
    ∑ i ∈ Finset.range j, (X - C (X ^ (q F ^ i)) : Polynomial (A F)).natDegree
        ≤ ∑ _i ∈ Finset.range j, 1 := Finset.sum_le_sum fun i _ => by
          rw [natDegree_X_sub_C]
    _ ≤ R.J := by simp; have := Finset.mem_range.mp hj; omega

/-- The twisted kernel evaluated at `x`, expanded in powers of `x`. -/
theorem kernelPoly_eval₂_eq_sum (b r : ℕ) (x : KInf F) :
    (R.kernelPoly b).eval₂ (periodCoeffMap r) x =
      ∑ t ∈ Finset.range (R.J + 1), periodCoeffMap r ((R.kernelPoly b).coeff t) * x ^ t :=
  eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (R.natDegree_kernelPoly_le b)) x

end AffineData

end

end Carlitz
