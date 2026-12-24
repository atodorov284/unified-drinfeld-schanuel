module

public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Relation

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Rational-kernel exponential values (Note 18, §6, with `α = 1`)

For `N, Q ∈ A[T]` with `Q(T_h) ≠ 0` for `h ≥ h₀`, put

`S(N/Q) = ∑_{h ≥ h₀} N(T_h) / (Q(T_h) D_h)`.

The value lies in the Laurent field. Its `q^r`-th power differs from the aligned
approximant `(∑_{h₀ ≤ h ≤ n - r} …)^{q^r}` by the tail
`∑_{h > n} K_r(T_h) N^{(r)}(T_h) / (Q^{(r)}(T_h) D_h)`, Note 18, (4).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The `r`-fold coefficient Frobenius on `A = F[θ]`. -/
def polyFrobenius (r : ℕ) : A F →ₐ[F] A F := (FiniteField.frobeniusAlgHom F (A F)) ^ r

theorem polyFrobenius_apply (r : ℕ) (x : A F) : polyFrobenius r x = x ^ (q F ^ r) := by
  induction r with
  | zero => simp [polyFrobenius]
  | succ r ih =>
    rw [polyFrobenius, pow_succ', AlgHom.mul_apply, ← polyFrobenius, ih,
      FiniteField.frobeniusAlgHom_apply, ← pow_mul, pow_succ, q, Nat.mul_comm]

/-- Coefficientwise twist `R ↦ R^{(r)}` of a polynomial kernel. -/
def twist (r : ℕ) (N : Polynomial (A F)) : Polynomial (A F) :=
  N.map (polyFrobenius (F := F) r).toRingHom

theorem eval_twist (r h : ℕ) (N : Polynomial (A F)) :
    (twist r N).eval (Tpow F (h + r)) = (N.eval (Tpow F h)) ^ (q F ^ r) := by
  have hT : polyFrobenius (F := F) r (Tpow F h) = Tpow F (h + r) := by
    rw [polyFrobenius_apply, Tpow, Tpow, ← pow_mul, ← pow_add]
  rw [← hT, ← polyFrobenius_apply, twist, eval_map]
  exact eval₂_hom (polyFrobenius (F := F) r).toRingHom (Tpow F h)

/-- One summand of a rational-kernel value. -/
def kernelTerm (N Q : Polynomial (A F)) (h : ℕ) : KInf F :=
  polynomialMap (N.eval (Tpow F h)) /
    (polynomialMap (Q.eval (Tpow F h)) * polynomialMap (D (Fq := F) h))

/-- `w(N(T_h)/(Q(T_h) D_h)) ≤ exp(c + t q^h - h q^h)` when `N` has `T`-degree `≤ t`
and coefficients of degree `≤ c`. -/
theorem w_kernelTerm_le (N Q : Polynomial (A F)) (h c tN : ℕ)
    (hc : ∀ j, (N.coeff j).natDegree ≤ c) (ht : N.natDegree ≤ tN)
    (hQ : Q.eval (Tpow F h) ≠ 0) :
    w (kernelTerm N Q h) ≤ exp (((c + tN * q F ^ h : ℕ) : ℤ) - (h * q F ^ h : ℕ)) := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hdeg : (N.eval (Tpow F h)).natDegree ≤ c + tN * q F ^ h := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le ht)]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    refine (natDegree_mul_le).trans ?_
    rw [Tpow, ← pow_mul, natDegree_X_pow]
    have := Finset.mem_range.mp hj
    have : j * q F ^ h ≤ tN * q F ^ h := Nat.mul_le_mul_right _ (by omega)
    have := hc j
    nlinarith [mul_comm (q F ^ h) j]
  rw [kernelTerm, map_div₀, map_mul, w_polynomial (D_ne_zero hq h), D_natDegree,
    w_polynomial hQ]
  have h1 := AffineData.w_polynomialMap_le (F := F) hdeg
  calc
    _ ≤ exp ((c + tN * q F ^ h : ℕ) : ℤ) /
        (exp (((Q.eval (Tpow F h)).natDegree : ℕ) : ℤ) * exp ((h * q F ^ h : ℕ) : ℤ)) :=
      div_le_div_of_nonneg_right h1 zero_le
    _ ≤ _ := by
      rw [← exp_add, ← exp_sub, exp_le_exp]
      omega

/-- A uniform bound for the coefficient degrees of `N`. -/
def coeffBound (N : Polynomial (A F)) : ℕ :=
  ∑ j ∈ Finset.range (N.natDegree + 1), (N.coeff j).natDegree

omit [Fintype F] in
theorem coeff_natDegree_le_coeffBound (N : Polynomial (A F)) (j : ℕ) :
    (N.coeff j).natDegree ≤ coeffBound N := by
  by_cases hj : j ≤ N.natDegree
  · exact Finset.single_le_sum (f := fun j => (N.coeff j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), natDegree_zero]; exact Nat.zero_le _

theorem w_kernelTerm_le_neg (N Q : Polynomial (A F)) (h : ℕ)
    (hh : N.natDegree + coeffBound N + 1 ≤ h) :
    w (kernelTerm N Q h) ≤ exp (-(h : ℤ)) := by
  by_cases hQ : Q.eval (Tpow F h) = 0
  · simp [kernelTerm, hQ]
  refine (w_kernelTerm_le N Q h (coeffBound N) N.natDegree
    (coeff_natDegree_le_coeffBound N) le_rfl hQ).trans (exp_le_exp.mpr ?_)
  have hq : 1 < q F := Fintype.one_lt_card
  have hp : h + 1 ≤ q F ^ h := Nat.lt_pow_self hq
  have key : coeffBound N + N.natDegree * q F ^ h + h ≤ h * q F ^ h := by
    obtain ⟨m, rfl⟩ : ∃ m, h = N.natDegree + coeffBound N + 1 + m := ⟨_, (Nat.add_sub_cancel' hh).symm⟩
    nlinarith
  have key' := (Nat.cast_le (α := ℤ)).mpr key
  push_cast at key' ⊢
  linarith

/-- The rational-kernel value `S(N/Q) = ∑_{h ≥ h₀} N(T_h)/(Q(T_h) D_h)`. -/
def kernelValue (N Q : Polynomial (A F)) (h0 : ℕ) : KInf F := ∑' i, kernelTerm N Q (h0 + i)

theorem tendsto_kernelTerm (N Q : Polynomial (A F)) :
    Tendsto (kernelTerm (F := F) N Q) atTop (𝓝 0) := by
  set H1 := N.natDegree + coeffBound N + 1
  rw [← tendsto_add_atTop_iff_nat H1]
  apply tendsto_zero_of_w_le_neg_index
  intro i
  refine (w_kernelTerm_le_neg N Q (i + H1) (by omega)).trans (exp_le_exp.mpr ?_)
  push_cast
  omega

theorem summable_kernelTerm (N Q : Polynomial (A F)) (h0 : ℕ) :
    Summable (fun i => kernelTerm (F := F) N Q (h0 + i)) := by
  let : NonarchimedeanAddGroup (KInf F) := laurent_nonarchimedean
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact (tendsto_kernelTerm N Q).comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun i hi => by omega⟩)

/-- The aligned summand `K_r(T_h) N^{(r)}(T_h) / (Q^{(r)}(T_h) D_h)`. -/
def alignedKernelTerm (N Q : Polynomial (A F)) (r h : ℕ) : KInf F :=
  polynomialMap ((K F r).eval (Tpow F h)) * polynomialMap ((twist r N).eval (Tpow F h)) /
    (polynomialMap ((twist r Q).eval (Tpow F h)) * polynomialMap (D (Fq := F) h))

theorem kernelTerm_pow_eq_aligned (N Q : Polynomial (A F)) (r h : ℕ) (hr : r ≤ h) :
    kernelTerm (F := F) N Q (h - r) ^ (q F ^ r) = alignedKernelTerm N Q r h := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hD (j : ℕ) : polynomialMap (D (Fq := F) j) ≠ 0 :=
    (map_ne_zero_iff polynomialMap polynomialMap_injective).mpr (D_ne_zero hq j)
  have hsplit := congrArg (polynomialMap (F := F)) (D_factorial_identity (Fq := F) h r hr)
  rw [map_mul, map_pow, ← eval_K] at hsplit
  have hK : polynomialMap ((K F r).eval (Tpow F h)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hsplit
    exact hD h hsplit
  have hev (P : Polynomial (A F)) :
      polynomialMap ((twist r P).eval (Tpow F h)) =
        polynomialMap (P.eval (Tpow F (h - r))) ^ (q F ^ r) := by
    rw [← map_pow, ← eval_twist, Nat.sub_add_cancel hr]
  rw [kernelTerm, alignedKernelTerm, hev N, hev Q, div_pow, mul_pow]
  by_cases hQ : polynomialMap (Q.eval (Tpow F (h - r))) = 0
  · simp [hQ, zero_pow (pow_ne_zero _ (by omega : q F ≠ 0))]
  rw [hsplit]
  field_simp

/-- Note 18, (4): the twisted value minus its aligned approximant is the tail
starting at factorial index `n + 1`. -/
theorem hasSum_alignedKernelTail (N Q : Polynomial (A F)) (h0 n r : ℕ) (hr : r ≤ n)
    (hh0 : h0 ≤ n - r + 1) :
    HasSum (fun i => alignedKernelTerm (F := F) N Q r (n + 1 + i))
      (kernelValue N Q h0 ^ (q F ^ r) -
        (∑ h ∈ Finset.Ico h0 (n - r + 1), kernelTerm N Q h) ^ (q F ^ r)) := by
  have hs := (summable_kernelTerm (F := F) N Q h0).hasSum
  obtain ⟨m, hm⟩ : ∃ m, n - r + 1 = h0 + m := ⟨n - r + 1 - h0, by omega⟩
  have htail : HasSum (fun i => kernelTerm (F := F) N Q (h0 + (i + m)))
      (kernelValue N Q h0 - ∑ h ∈ Finset.Ico h0 (n - r + 1), kernelTerm N Q h) := by
    have h1 := (hasSum_nat_add_iff' m).mpr hs
    convert h1 using 1
    rw [kernelValue, hm, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hc : Continuous (tailFrobenius (F := F) r) := by
    change Continuous (fun x : KInf F => tailFrobenius r x)
    simp only [tailFrobenius_apply]
    exact continuous_id.pow _
  have hpow := htail.map (tailFrobenius (F := F) r).toAddMonoidHom hc
  change HasSum (fun i => tailFrobenius r (kernelTerm (F := F) N Q (h0 + (i + m))))
    (tailFrobenius r (kernelValue N Q h0 - _)) at hpow
  rw [map_sub, tailFrobenius_apply, tailFrobenius_apply] at hpow
  convert hpow using 1
  funext i
  rw [tailFrobenius_apply, ← kernelTerm_pow_eq_aligned N Q r (n + 1 + i) (by omega)]
  congr 2
  omega

end

end Carlitz
