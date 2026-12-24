module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.ExponentialTail

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Exact valuation of factorial-kernel tails

For a fixed nonzero kernel polynomial, evaluation at `T_h` is dominated by
the leading term once `q ^ h` exceeds the coefficient degrees. The resulting
valuation shows that the first summand dominates the entire aligned tail.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero WithZeroTopology IntermediateField
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- Every evaluated monomial has its exact valuation from its two degrees. -/
private theorem w_kernelMonomial (R : Polynomial (A F)) (h : ℕ)
    {i : ℕ} (hi : i ∈ R.support) :
    w (polynomialMap (R.coeff i * Tpow F h ^ i)) =
      exp (((R.coeff i).natDegree + i * q F ^ h : ℕ) : ℤ) := by
  have hT : polynomialMap (Tpow F h) = (theta : KInf F) ^ (q F ^ h) := by
    simp [Tpow, polynomialMap]
  rw [map_mul, map_pow, hT, map_mul w, w_polynomial (mem_support_iff.mp hi),
    map_pow, map_pow, w_theta, ← exp_nsmul, ← exp_nsmul, ← exp_add]
  push_cast
  simp

/-- Exact valuation at `T_h` for kernels whose coefficients are smaller
in degree than the separation between consecutive monomials. -/
theorem w_eval_kernel_at_Tpow (R : Polynomial (A F)) (h : ℕ) (hR : R ≠ 0)
    (hcoeff : ∀ i ∈ R.support, (R.coeff i).natDegree < q F ^ h) :
    w (polynomialMap (R.eval (Tpow F h))) =
      exp ((R.leadingCoeff.natDegree + R.natDegree * q F ^ h : ℕ) : ℤ) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum,
    w.map_sum_eq_of_lt (natDegree_mem_support_of_ne_zero hR),
    w_kernelMonomial R h (natDegree_mem_support_of_ne_zero hR), coeff_natDegree]
  intro i hi
  have himem := (Finset.mem_sdiff.mp hi).1
  have hine := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hi).2
  have hlt : i < R.natDegree := lt_of_le_of_ne (le_natDegree_of_mem_supp i himem) hine
  rw [w_kernelMonomial R h himem,
    w_kernelMonomial R h (natDegree_mem_support_of_ne_zero hR), exp_lt_exp]
  exact_mod_cast calc
    (R.coeff i).natDegree + i * q F ^ h < q F ^ h + i * q F ^ h :=
      Nat.add_lt_add_right (hcoeff i himem) _
    _ = (i + 1) * q F ^ h := by rw [Nat.add_mul, one_mul, Nat.add_comm]
    _ ≤ R.natDegree * q F ^ h := Nat.mul_le_mul_right _ hlt
    _ ≤ _ := Nat.le_add_left _ _

/-- A factorial tail with a fixed polynomial numerator evaluated at `T_h`. -/
def factorialKernelTerm (R : Polynomial (A F)) (h : ℕ) : KInf F :=
  polynomialMap (R.eval (Tpow F h)) / polynomialMap (D (Fq := F) h)

theorem w_factorialKernelTerm (R : Polynomial (A F)) (h : ℕ) (hR : R ≠ 0)
    (hcoeff : ∀ i ∈ R.support, (R.coeff i).natDegree < q F ^ h) (hh : R.natDegree ≤ h) :
    w (factorialKernelTerm R h) =
      exp ((R.leadingCoeff.natDegree : ℤ) - ((h - R.natDegree) * q F ^ h : ℕ)) := by
  rw [factorialKernelTerm, map_div₀, w_eval_kernel_at_Tpow R h hR hcoeff,
    w_polynomial (D_ne_zero Fintype.one_lt_card h), D_natDegree, ← exp_sub]
  congr 1
  push_cast [Nat.cast_sub hh]
  ring

/-- The first term determines the exact valuation of a convergent kernel tail. -/
theorem w_factorialKernelTail (R : Polynomial (A F)) (h : ℕ) (hR : R ≠ 0)
    (hcoeff : ∀ i ∈ R.support, (R.coeff i).natDegree < q F ^ h) (hh : R.natDegree ≤ h)
    {a : KInf F} (hs : HasSum (fun i : ℕ => factorialKernelTerm R (h + i)) a) :
    w a = exp ((R.leadingCoeff.natDegree : ℤ) - ((h - R.natDegree) * q F ^ h : ℕ)) := by
  let J := R.natDegree
  let C := (R.leadingCoeff.natDegree : ℤ)
  have hq : 1 < q F := Fintype.one_lt_card
  have hTerms (k : ℕ) (hk : h ≤ k) :
      w (factorialKernelTerm R k) = exp (C - ((k - J) * q F ^ k : ℕ)) :=
    w_factorialKernelTerm R k hR
      (fun i hi => (hcoeff i hi).trans_le (Nat.pow_le_pow_right (by omega) hk)) (hh.trans hk)
  have hTail : HasSum (fun i : ℕ => factorialKernelTerm R (h + 1 + i))
      (a - factorialKernelTerm R h) := by
    have ht := (hasSum_nat_add_iff' 1).mpr hs
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
  have hbound : w (a - factorialKernelTerm R h) ≤
      exp (C - ((h + 1 - J) * q F ^ (h + 1) : ℕ)) := by
    apply w_le_of_hasSum hTail
    intro i
    rw [hTerms _ (by omega), exp_le_exp, sub_le_sub_iff_left]
    exact_mod_cast Nat.mul_le_mul (Nat.sub_le_sub_right (by omega : h + 1 ≤ h + 1 + i) J)
      (Nat.pow_le_pow_right (by omega : 0 < q F) (by omega : h + 1 ≤ h + 1 + i))
  have hgap : (h - J) * q F ^ h < (h + 1 - J) * q F ^ (h + 1) := by
    have hJ : J ≤ h := hh
    exact (Nat.mul_lt_mul_of_pos_right (by omega : h - J < h + 1 - J)
      (pow_pos (by omega : 0 < q F) _)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ h)))
  have hstrict : w (a - factorialKernelTerm R h) < w (factorialKernelTerm R h) := by
    rw [hTerms h le_rfl]
    apply hbound.trans_lt
    rw [exp_lt_exp, sub_lt_sub_iff_left]
    exact_mod_cast hgap
  calc
    w a = w ((a - factorialKernelTerm R h) + factorialKernelTerm R h) := by rw [sub_add_cancel]
    _ = w (factorialKernelTerm R h) := w.map_add_eq_of_lt_right hstrict
    _ = _ := hTerms h le_rfl

/-- A nonzero aligned kernel tail cannot have denominator dividing `D_n`
once the cutoff exceeds the displayed degree threshold. -/
theorem factorialKernelTail_ne_div_D (R : Polynomial (A F)) (n : ℕ) (hR : R ≠ 0)
    (hcoeff : ∀ i ∈ R.support, (R.coeff i).natDegree < q F ^ (n + 1))
    (hn : 2 * R.natDegree + R.leadingCoeff.natDegree ≤ n)
    {a : KInf F} (hs : HasSum (fun i : ℕ => factorialKernelTerm R (n + 1 + i)) a)
    (P : A F) : a ≠ polynomialMap P / polynomialMap (D (Fq := F) n) := by
  let J := R.natDegree
  let C := R.leadingCoeff.natDegree
  have hn' : 2 * J + C ≤ n := hn
  have hq : 1 < q F := Fintype.one_lt_card
  have hval := w_factorialKernelTail R (n + 1) hR hcoeff (by change J ≤ n + 1; omega) hs
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hval
    exact exp_ne_zero hval.symm
  have hgap : n * q F ^ n + C < (n + 1 - J) * q F ^ (n + 1) := by
    have hlinear : n + (C + 1) ≤ (n + 1 - J) * q F := by
      calc
        _ ≤ (n + 1 - J) * 2 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hq
    have hscaled := Nat.mul_le_mul_right (q F ^ n) hlinear
    have hC : C + 1 ≤ (C + 1) * q F ^ n := by
      simpa using Nat.mul_le_mul_left (C + 1) (Nat.one_le_pow n _ (by omega : 0 < q F))
    rw [Nat.add_mul] at hscaled
    rw [pow_succ, Nat.mul_comm (q F ^ n) (q F), ← Nat.mul_assoc]
    omega
  have hsmall : w a < exp (-(n * q F ^ n : ℕ) : ℤ) := by
    rw [hval, exp_lt_exp]
    have hgap' : (n * q F ^ n : ℕ) + (C : ℤ) <
        ((n + 1 - J) * q F ^ (n + 1) : ℕ) := by exact_mod_cast hgap
    change (C : ℤ) - ((n + 1 - J) * q F ^ (n + 1) : ℕ) < -
      ((n * q F ^ n : ℕ) : ℤ)
    omega
  intro he
  have hP : P ≠ 0 := by
    intro h
    exact ha (by simp [he, h])
  rw [he, map_div₀, w_polynomial hP, w_polynomial (D_ne_zero hq n), D_natDegree,
    ← exp_sub, exp_lt_exp] at hsmall
  omega

private theorem K_monic_natDegree (j : ℕ) :
    (K F j).Monic ∧ (K F j).natDegree = j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [K_succ]
    have hm := monic_X_sub_C (X ^ (q F ^ j) : A F)
    exact ⟨ih.1.mul hm, by rw [natDegree_mul ih.1.ne_zero hm.ne_zero, ih.2, natDegree_X_sub_C]⟩

private theorem alignedExpTerm_eq_kernelTerm (r h : ℕ) :
    alignedExpTerm (F := F) r h = factorialKernelTerm (K F r) h := by
  unfold alignedExpTerm factorialKernelTerm fractionMap
  exact RatFunc.liftAlgHom_apply_div (φ := polynomialMap (F := F)) _ _ _

/-- A nonzero affine relation in the Frobenius powers of the Carlitz
exponential at one cannot have coefficients in the base polynomial ring. -/
theorem affine_frobenius_expOne_ne_zero (J : ℕ) (s : ℕ → A F) (s₀ : A F)
    (hs : s J ≠ 0) :
    polynomialMap s₀ + ∑ j ∈ Finset.range (J + 1),
      polynomialMap (s j) * (expOne : KInf F) ^ (q F ^ j) ≠ 0 := by
  classical
  intro hrel
  let R : Polynomial (A F) := ∑ j ∈ Finset.range (J + 1), C (s j) * K F j
  have htop : R.coeff J = s J := by
    dsimp only [R]
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem J (Finset.mem_range.mpr (Nat.lt_succ_self J))]
    · obtain ⟨hm, hd⟩ := K_monic_natDegree (F := F) J
      have hh := (coeff_natDegree (p := K F J)).trans hm
      rw [hd] at hh
      rw [coeff_C_mul, hh, mul_one]
    · intro j hj hjne
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [(K_monic_natDegree (F := F) j).2]
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hjne
  have hR : R ≠ 0 := fun h => hs (by simpa only [h, coeff_zero] using htop.symm)
  let d := R.support.sup (fun i => (R.coeff i).natDegree)
  let n := J + 2 * R.natDegree + R.leadingCoeff.natDegree + d
  have hnR : 2 * R.natDegree + R.leadingCoeff.natDegree ≤ n := by dsimp [n]; omega
  have hJn : J ≤ n := by dsimp [n]; omega
  have hq : 1 < q F := Fintype.one_lt_card
  have hcoeff : ∀ i ∈ R.support, (R.coeff i).natDegree < q F ^ (n + 1) := by
    intro i hi
    have hl := Finset.le_sup (f := fun i => (R.coeff i).natDegree) hi
    have hdn : d ≤ n := by dsimp [n]; omega
    exact hl.trans_lt (hdn.trans_lt ((Nat.lt_succ_self n).trans (Nat.lt_pow_self hq)))
  let a : KInf F := ∑ j ∈ Finset.range (J + 1),
    polynomialMap (s j) * ((expOne : KInf F) - E (n - j + 1)) ^ (q F ^ j)
  have hsum : HasSum (fun i : ℕ => factorialKernelTerm R (n + 1 + i)) a := by
    have hj (j : ℕ) (hj : j ∈ Finset.range (J + 1)) : j ≤ n :=
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hJn
    have h := hasSum_sum (fun j hj' =>
      (hasSum_alignedExpTail (F := F) n j (hj j hj')).mul_left (polynomialMap (s j)))
    have hterm (i : ℕ) :
        (∑ j ∈ Finset.range (J + 1), polynomialMap (s j) *
          alignedExpTerm j (n + 1 + i)) = factorialKernelTerm R (n + 1 + i) := by
      simp only [alignedExpTerm_eq_kernelTerm, factorialKernelTerm, R, Polynomial.eval_finsetSum,
        eval_mul, eval_C, map_sum, map_mul, Finset.sum_div, mul_div_assoc]
    simpa only [Finset.sum_fn, a, hterm] using h
  have he (j : ℕ) (hj : j ∈ Finset.range (J + 1)) :
      ∃ P : A F, E (F := F) (n - j + 1) ^ (q F ^ j) =
        polynomialMap P / polynomialMap (D (Fq := F) n) :=
    exists_polynomial_E_pow_common n j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hJn)
  choose! P hP using he
  let numerator := -(s₀ * D (Fq := F) n + ∑ j ∈ Finset.range (J + 1), s j * P j)
  apply factorialKernelTail_ne_div_D R n hR hcoeff hnR hsum numerator
  have hD : polynomialMap (D (Fq := F) n) ≠ 0 :=
    (map_ne_zero_iff polynomialMap polynomialMap_injective).mpr (D_ne_zero hq n)
  have hprefix :
      (∑ j ∈ Finset.range (J + 1), polynomialMap (s j) *
        E (F := F) (n - j + 1) ^ (q F ^ j)) =
        polynomialMap (∑ j ∈ Finset.range (J + 1), s j * P j) /
          polynomialMap (D (Fq := F) n) := by
    rw [map_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hP j hj, map_mul, mul_div_assoc]
  -- Apply the Frobenius subtraction law to each summand.
  have htail :
      a = (∑ j ∈ Finset.range (J + 1), polynomialMap (s j) *
        (expOne : KInf F) ^ (q F ^ j)) -
        ∑ j ∈ Finset.range (J + 1), polynomialMap (s j) * E (n - j + 1) ^ (q F ^ j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_sub]
    congr 1
    rw [← tailFrobenius_apply, map_sub, tailFrobenius_apply, tailFrobenius_apply]
  dsimp only [numerator]
  rw [htail, hprefix, map_neg, map_add, map_mul, neg_div, add_div,
    mul_div_cancel_right₀ _ hD]
  linear_combination hrel

/-- The canonical scalar action of the rational-function field on its
Laurent-series completion. -/
@[instance_reducible]
def fractionAlgebra : Algebra (k F) (KInf F) := (fractionMap (F := F)).toAlgebra

omit [Fintype F] in
private theorem fractionMap_algebraMap_polynomial (P : A F) :
    fractionMap (algebraMap (A F) (k F) P) = polynomialMap P := by
  unfold fractionMap
  simpa only [map_one, div_one] using
    (RatFunc.liftAlgHom_apply_div (φ := polynomialMap (F := F)) _ P 1)

open scoped nonZeroDivisors in
/-- The Carlitz exponential at one is transcendental over the base rational
function field. -/
theorem transcendental_expOne :
    @Transcendental (k F) (KInf F) _ _ fractionAlgebra expOne := by
  classical
  let : Algebra (k F) (KInf F) := fractionAlgebra
  intro halg
  let L := (k F)⟮(expOne : KInf F)⟯
  let : FiniteDimensional (k F) L := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  let y : L := IntermediateField.AdjoinSimple.gen (k F) (expOne : KInf F)
  let f : ℕ → L := fun i => Nat.casesOn i 1 (fun j => y ^ (q F ^ j))
  obtain ⟨l, hl, hln⟩ := not_linearIndependent_iff_finsupp.mp
    (Module.Finite.not_linearIndependent_of_infinite (R := k F) f)
  let N := l.support.sup id
  have hsup := Finset.sup_mem_of_nonempty (f := id) (Finsupp.support_nonempty_iff.mpr hln)
  obtain ⟨m, hm, hmN⟩ := hsup
  have hNmem : N ∈ l.support := by
    change m = N at hmN
    exact hmN ▸ hm
  have hsub : l.support ⊆ Finset.range (N + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hlin : (∑ i ∈ Finset.range (N + 1), l i • f i) = 0 := by
    rw [← Finset.sum_subset hsub]
    · exact hl
    · intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  have hpos : 0 < N := by
    by_contra! h
    have hzero : N = 0 := by omega
    have hl0 : l 0 ≠ 0 := Finsupp.mem_support_iff.mp (hzero ▸ hNmem)
    have hval : algebraMap (k F) L (l 0) = 0 := by simpa [hzero, f, Algebra.smul_def] using hlin
    exact hl0 ((algebraMap (k F) L).injective (by simpa only [map_zero] using hval))
  obtain ⟨J, hNJ⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlTop : l (J + 1) ≠ 0 := by
    apply Finsupp.mem_support_iff.mp
    rw [show J + 1 = N from hNJ.symm]
    exact hNmem
  let v : ℕ → KInf F := fun i => Nat.casesOn i 1
    (fun j => (expOne : KInf F) ^ (q F ^ j))
  have hv (i : ℕ) : L.val (f i) = v i := by
    cases i <;> simp [f, v, y, L]
  have hLaurent : ∑ i ∈ Finset.range (J + 1 + 1), fractionMap (l i) * v i = 0 := by
    have h := congrArg L.val hlin
    have hm (i : ℕ) : L.val (l i • f i) = fractionMap (l i) * v i := by
      rw [map_smul, hv, Algebra.smul_def]
      rfl
    simpa only [map_sum, map_zero, hm, hNJ] using h
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (A F)⁰
    (Finset.range (J + 1 + 1)) (l : ℕ → k F)
  choose! s hs using hb
  have hsTop : s (J + 1) ≠ 0 := by
    intro hz
    have hmul := hs (J + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _))
    rw [hz, map_zero, Algebra.smul_def] at hmul
    exact mul_ne_zero (fun h => nonZeroDivisors.ne_zero b.property
      ((IsFractionRing.injective (A F) (k F)) (by simpa only [map_zero] using h))) hlTop hmul.symm
  have hsLaurent : ∑ i ∈ Finset.range (J + 1 + 1), polynomialMap (s i) * v i = 0 := by
    calc
      _ = polynomialMap (b : A F) *
          ∑ i ∈ Finset.range (J + 1 + 1), fractionMap (l i) * v i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← fractionMap_algebraMap_polynomial (s i), hs i hi, Algebra.smul_def,
          map_mul, fractionMap_algebraMap_polynomial, mul_assoc]
      _ = 0 := by rw [hLaurent, mul_zero]
  rw [Finset.sum_range_succ'] at hsLaurent
  exact affine_frobenius_expOne_ne_zero J (fun j => s (j + 1)) (s 0) hsTop
    (by rw [add_comm]; simpa [v] using hsLaurent)

end
end Carlitz
