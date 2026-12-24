module

public import UnifiedDrinfeldSchanuel.Carlitz.Period.TailSplit
public import UnifiedDrinfeldSchanuel.Carlitz.Period.PrefixDenominator
public import UnifiedDrinfeldSchanuel.Carlitz.Period.Unit
public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Arithmetic
public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Relation

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The aligned period side at the scale of Note 15, (5)

For the factorial index `n` put `m = n + ⌊log_q n⌋` and `M = q^(m+1)`, so that
`n q^n < M ≤ q n q^n`. For a Frobenius offset `r ≤ m` the prefix
`b_r = Hpartial (m - r) ^ q^r` has denominator `θ^M`, and

`(H^{q^r})^b = b_r^b Φ_{b,r}`,  `Φ_{b,r} = ∑_l f_{b,l}(θ)^{q^r} θ^{-lM}`.

The tail `Φ_{b,r}` is split at the first surviving index `ν`.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `m = n + ⌊log_q n⌋`. -/
def scaleIndex (F : Type*) [Fintype F] (n : ℕ) : ℕ := n + Nat.log (q F) n

/-- `M = q^(m+1)`. -/
def scale (F : Type*) [Fintype F] (n : ℕ) : ℕ := q F ^ (scaleIndex F n + 1)

theorem scale_bounds' {n : ℕ} (hn : n ≠ 0) :
    n * q F ^ n < scale F n ∧ scale F n ≤ q F * (n * q F ^ n) :=
  scale_bounds Fintype.one_lt_card hn

/-- The aligned prefix `b_r`. -/
def prefixPow (n r : ℕ) : KInf F := Hpartial (scaleIndex F n - r) ^ (q F ^ r)

/-- One term of the aligned period tail. -/
def periodTerm (b r n l : ℕ) : KInf F :=
  periodCoeffMap r (periodCoeff F b l) * (u : KInf F) ^ (scale F n * l)

/-- The aligned period tail `Φ_{b,r}`. -/
def periodTail (b r n : ℕ) : KInf F := ∑' l, periodTerm b r n l

omit [Fintype F] in
theorem fractionMap_algebraMap_div (P Q : A F) :
    fractionMap (algebraMap (A F) (k F) P / algebraMap (A F) (k F) Q) =
      polynomialMap P / polynomialMap Q := by
  unfold fractionMap
  exact RatFunc.liftAlgHom_apply_div (φ := polynomialMap (F := F)) _ P Q

omit [Fintype F] in
private theorem w_u_pow (j : ℕ) : w ((u : KInf F) ^ j) = exp (-(j : ℤ)) := by
  rw [map_pow, w_u, ← exp_nsmul]
  simp

theorem w_periodCoeffMap_le (r : ℕ) {P : A F} {N : ℕ} (h : P.natDegree ≤ N) :
    w (periodCoeffMap r P) ≤ exp ((q F ^ r * N : ℕ) : ℤ) := by
  change w (tailFrobenius r (polynomialMap P)) ≤ _
  rw [tailFrobenius_apply, map_pow]
  calc
    _ ≤ exp (N : ℤ) ^ (q F ^ r) :=
      pow_le_pow_left₀ zero_le (AffineData.w_polynomialMap_le h) _
    _ = _ := by rw [← exp_nsmul]; push_cast; ring_nf

theorem w_periodTerm_le (b r n l : ℕ) :
    w (periodTerm (F := F) b r n l) ≤
      exp (((q F ^ r * l : ℕ) : ℤ) - (scale F n * l : ℕ)) := by
  rw [periodTerm, map_mul, w_u_pow]
  have h := w_periodCoeffMap_le (F := F) r (periodCoeff_natDegree_le_index (F := F) b l)
  calc
    _ ≤ exp ((q F ^ r * l : ℕ) : ℤ) * exp (-((scale F n * l : ℕ) : ℤ)) :=
      mul_le_mul_left h _
    _ = _ := by rw [← exp_add, ← sub_eq_add_neg]

theorem scale_ge (n r : ℕ) (hr : r ≤ scaleIndex F n) : q F ^ r + 1 ≤ scale F n := by
  have hq : 1 < q F := Fintype.one_lt_card
  have h1 : q F ^ (r + 1) ≤ scale F n := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : q F ^ r + 1 ≤ q F ^ (r + 1) := by
    rw [pow_succ]
    nlinarith [Nat.one_le_pow r (q F) (by omega)]
  omega

theorem hasSum_periodTerm (b r n : ℕ) (hr : r ≤ scaleIndex F n) :
    HasSum (periodTerm (F := F) b r n) (periodTail b r n) := by
  have hle (l : ℕ) : w (periodTerm (F := F) b r n l) ≤ exp (-(l : ℤ)) := by
    refine (w_periodTerm_le b r n l).trans (exp_le_exp.mpr ?_)
    have h := Nat.mul_le_mul_right l (scale_ge (F := F) n r hr)
    push_cast at h ⊢
    nlinarith only [h]
  let : NonarchimedeanAddGroup (KInf F) := laurent_nonarchimedean
  exact (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (by simpa [Nat.cofinite_eq_atTop] using tendsto_zero_of_w_le_neg_index hle)).hasSum

/-- Note 15, (6) at the common scale `M`. -/
theorem H_pow_eq_prefix_mul_tail (b r n : ℕ) (hr : r ≤ scaleIndex F n) :
    ((H (F := F)) ^ (q F ^ r)) ^ b = prefixPow n r ^ b * periodTail b r n := by
  rw [H_pow_eq_aligned_period_tail (scaleIndex F n - r) r b, prefixPow, periodTail]
  congr 2
  funext l
  rw [periodTerm, periodTailArgument, Nat.sub_add_cancel hr, ← pow_mul, scale]

theorem periodCoeff_zero_index (b : ℕ) : periodCoeff F b 0 = 1 := by
  simp [periodCoeff, periodTrunc, coeff_zero_eq_eval_zero]

theorem periodCoeff_zero_power (l : ℕ) (hl : l ≠ 0) : periodCoeff F 0 l = 0 := by
  simp [periodCoeff, periodTrunc, coeff_one, hl]

theorem w_prefixPow (n r : ℕ) : w (prefixPow (F := F) n r) = 1 := by
  rw [prefixPow, map_pow, w_Hpartial, one_pow]

theorem tendsto_prefixPow (r : ℕ) :
    Tendsto (fun n => prefixPow (F := F) n r) atTop (𝓝 ((H (F := F)) ^ (q F ^ r))) := by
  apply Tendsto.pow
  apply (tendsto_Hpartial (F := F)).comp
  apply tendsto_atTop_atTop.mpr
  intro N
  exact ⟨N + r, fun n hn => by simp only [scaleIndex]; omega⟩

/-- The aligned prefix has the single denominator `θ^M`. -/
theorem exists_prefixPow_eq_div (n r : ℕ) (hr : r ≤ scaleIndex F n) :
    ∃ P : A F, prefixPow (F := F) n r = polynomialMap P / polynomialMap (X ^ scale F n) := by
  refine ⟨periodPrefixCommonNumerator F (scaleIndex F n) r, ?_⟩
  have hX : (RatFunc.X : k F) ^ (q F ^ (scaleIndex F n + 1)) =
      algebraMap (A F) (k F) (X ^ (q F ^ (scaleIndex F n + 1))) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [prefixPow, ← fractionMap_periodPrefix_common _ _ hr, scale, hX]
  exact fractionMap_algebraMap_div _ _

/-- The tail at and beyond the first surviving index `ν`. -/
theorem periodTail_split (b r n ν : ℕ) (hr : r ≤ scaleIndex F n) :
    periodTail (F := F) b r n =
      (∑ l ∈ Finset.range ν, periodTerm b r n l) + ∑' i, periodTerm b r n (i + ν) :=
  ((hasSum_periodTerm b r n hr).summable.sum_add_tsum_nat_add ν).symm

theorem w_periodTail_low_le (b r n ν : ℕ) (hr : r ≤ scaleIndex F n) :
    w (∑ l ∈ Finset.range ν, periodTerm (F := F) b r n l) ≤ 1 := by
  apply w.map_sum_le
  intro l _
  refine (w_periodTerm_le b r n l).trans ?_
  rw [← exp_zero, exp_le_exp]
  have h := Nat.mul_le_mul_right l (scale_ge (F := F) n r hr)
  push_cast at h ⊢
  nlinarith only [h]

theorem w_periodTail_high_le (b r n ν : ℕ) (hr : r ≤ scaleIndex F n) :
    w (∑' i, periodTerm (F := F) b r n (i + ν)) ≤
      exp (-((ν * (scale F n - q F ^ r) : ℕ) : ℤ)) := by
  have hs : HasSum (fun i => periodTerm (F := F) b r n (i + ν))
      (∑' i, periodTerm (F := F) b r n (i + ν)) :=
    ((summable_nat_add_iff ν).mpr (hasSum_periodTerm b r n hr).summable).hasSum
  apply w_le_of_hasSum hs
  intro i
  refine (w_periodTerm_le b r n (i + ν)).trans (exp_le_exp.mpr ?_)
  have hge := scale_ge (F := F) n r hr
  have h1 : ν * (scale F n - q F ^ r) ≤ (i + ν) * (scale F n - q F ^ r) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (i + ν) * (scale F n - q F ^ r) + q F ^ r * (i + ν) = scale F n * (i + ν) := by
    rw [Nat.mul_sub, Nat.mul_comm (i + ν) (scale F n), Nat.mul_comm (i + ν) (q F ^ r)]
    have : q F ^ r * (i + ν) ≤ scale F n * (i + ν) := Nat.mul_le_mul_right _ (by omega)
    omega
  push_cast at h1 h2 ⊢
  linarith

end

end Carlitz
