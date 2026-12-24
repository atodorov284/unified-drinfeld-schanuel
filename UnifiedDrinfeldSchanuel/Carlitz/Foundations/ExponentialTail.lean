module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.Exponential
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.FactorialAlignment
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Aligned Carlitz exponential tails

In Note 15, §4, the aligned tail starts at factorial index `n + 1`.
Since `E N` sums indices below `N`, taking the `q ^ r` power of
the tail after `E (n - r + 1)` gives exactly that starting index.
-/

namespace Carlitz

open Filter Polynomial Topology WithZero WithZeroTopology

noncomputable section

variable {F : Type*} [Field F]

/-- The Laurent topology has a basis of open additive subgroups. -/
theorem laurent_nonarchimedean : NonarchimedeanAddGroup (KInf F) := by
  constructor
  intro U hU
  obtain ⟨γ, _, hγ⟩ :=
    (Valued.hasBasis_nhds_zero (KInf F) (WithZero (Multiplicative ℤ))).mem_iff.mp hU
  exact ⟨⟨w.restrict.ltAddSubgroup γ, Valued.isOpen_ball (KInf F) γ.val⟩, hγ⟩

/-- A uniform valuation bound on summands passes to their sum. -/
theorem w_le_of_hasSum {f : ℕ → KInf F} {a : KInf F}
    (hs : HasSum f a) {c : WithZero (Multiplicative ℤ)} (hf : ∀ i, w (f i) ≤ c) :
    w a ≤ c := by
  have hw : Continuous (w : KInf F → WithZero (Multiplicative ℤ)) :=
    Valued.continuous_valuation_of_surjective (LaurentSeries.valuation_surjective F)
  exact (isClosed_le hw continuous_const).mem_of_tendsto hs.tendsto_sum_nat
    (Eventually.of_forall fun n => w.map_sum_le fun i _ => hf i)

variable [Fintype F]

/-- The factorial terms sum to the existing Laurent-field limit. -/
theorem hasSum_expTerm : HasSum (expTerm (F := F)) expOne := by
  have he := tendsto_E (F := F)
  have hdiff := (he.comp (tendsto_add_atTop_nat 1)).sub he
  have hzero : Tendsto (expTerm (F := F)) atTop (𝓝 0) := by
    simpa [Function.comp_def, E, Finset.sum_range_succ] using hdiff
  let : NonarchimedeanAddGroup (KInf F) := laurent_nonarchimedean
  have hs : Summable (expTerm (F := F)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (by simpa [Nat.cofinite_eq_atTop] using hzero)
  rw [← tendsto_nhds_unique hs.hasSum.tendsto_sum_nat he]
  exact hs.hasSum

/-- The `r`-fold coefficient-field Frobenius on the Laurent field. -/
def tailFrobenius (r : ℕ) : KInf F →ₐ[F] KInf F :=
  (FiniteField.frobeniusAlgHom F (KInf F)) ^ r

theorem tailFrobenius_apply (r : ℕ) (x : KInf F) :
    tailFrobenius r x = x ^ (q F ^ r) := by
  induction r with
  | zero => simp [tailFrobenius]
  | succ r ih =>
    rw [tailFrobenius, pow_succ', AlgHom.mul_apply, ← tailFrobenius, ih,
      FiniteField.frobeniusAlgHom_apply, ← pow_mul, pow_succ, q, Nat.mul_comm]

/-- The aligned term is the image of the rational-function fraction
`K_r(T_h) / D_h` under the existing Laurent embedding. -/
def alignedExpTerm (r h : ℕ) : KInf F :=
  fractionMap (algebraMap (A F) (k F) ((K F r).eval (Tpow F h)) /
    algebraMap (A F) (k F) (D (Fq := F) h))

theorem expTerm_pow_eq_aligned (h r : ℕ) (hr : r ≤ h) :
    (expTerm (F := F) (h - r)) ^ (q F ^ r) = alignedExpTerm r h := by
  have hmap (P Q : A F) :
      fractionMap (algebraMap (A F) (k F) P / algebraMap (A F) (k F) Q) =
        polynomialMap P / polynomialMap Q := by
    unfold fractionMap
    exact RatFunc.liftAlgHom_apply_div (φ := polynomialMap (F := F)) _ P Q
  rw [expTerm, alignedExpTerm, hmap, eval_K]
  have hD (j : ℕ) : polynomialMap (D (Fq := F) j) ≠ 0 :=
    (map_ne_zero_iff polynomialMap polynomialMap_injective).mpr (D_ne_zero Fintype.one_lt_card j)
  have hsplit := congrArg (polynomialMap (F := F)) (D_factorial_identity (Fq := F) h r hr)
  change polynomialMap (D (Fq := F) h) =
    polynomialMap (D (Fq := F) (h - r) ^ (q F ^ r) * Kr_eval F r h) at hsplit
  rw [map_mul, map_pow] at hsplit
  apply (eq_div_iff (hD h)).2
  rw [hsplit, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hD (h - r))), one_mul]

/-- All indices on the right are `h > n`, starting at `h = n + 1`. -/
theorem hasSum_alignedExpTail (n r : ℕ) (hr : r ≤ n) :
    HasSum (fun i : ℕ => alignedExpTerm (F := F) r (n + 1 + i))
      ((expOne - E (n - r + 1)) ^ (q F ^ r)) := by
  have hs : HasSum (fun i : ℕ => expTerm (F := F) (i + (n - r + 1)))
      (expOne - E (n - r + 1)) :=
    (hasSum_nat_add_iff' (n - r + 1)).mpr hasSum_expTerm
  have hc : Continuous (tailFrobenius (F := F) r) := by
    change Continuous (fun x : KInf F => tailFrobenius r x)
    simp only [tailFrobenius_apply]
    exact continuous_id.pow _
  have hpow := hs.map (tailFrobenius (F := F) r).toAddMonoidHom hc
  change HasSum (fun i : ℕ => tailFrobenius r (expTerm (F := F) (i + (n - r + 1))))
    (tailFrobenius r (expOne - E (n - r + 1))) at hpow
  simp only [tailFrobenius_apply] at hpow
  have hterm (i : ℕ) : (expTerm (F := F) (i + (n - r + 1))) ^ (q F ^ r) =
      alignedExpTerm r (n + 1 + i) := by
    have hi : n + 1 + i - r = i + (n - r + 1) := by omega
    rw [← hi, expTerm_pow_eq_aligned _ _ (by omega)]
  simpa only [hterm] using hpow

theorem alignedExpTail_tsum (n r : ℕ) (hr : r ≤ n) :
    (expOne - E (F := F) (n - r + 1)) ^ (q F ^ r) =
      ∑' i : ℕ, alignedExpTerm r (n + 1 + i) :=
  (hasSum_alignedExpTail (F := F) n r hr).tsum_eq.symm

/-- Every Frobenius-aligned prefix can be written over the single
denominator `D_n`, as in Note 15, §4. -/
theorem exists_polynomial_E_pow_common (n r : ℕ) (hr : r ≤ n) :
    ∃ P : A F, E (F := F) (n - r + 1) ^ (q F ^ r) =
      polynomialMap P / polynomialMap (D (Fq := F) n) := by
  classical
  have hq : 1 < q F := Fintype.one_lt_card
  have hD (j : ℕ) : polynomialMap (D (Fq := F) j) ≠ 0 :=
    (map_ne_zero_iff polynomialMap polynomialMap_injective).mpr (D_ne_zero hq j)
  have hdiv (j : ℕ) (hj : j ∈ Finset.range (n - r + 1)) :
      D (Fq := F) j ^ (q F ^ r) ∣ D n := by
    have hj' := Finset.mem_range.mp hj
    have hjn : j ≤ n := by omega
    have hrj : r ≤ n - j := by omega
    apply (pow_dvd_pow _ (Nat.pow_le_pow_right (by omega : 0 < q F) hrj)).trans
    rw [D_factorial_identity n (n - j) (Nat.sub_le n j),
      Nat.sub_sub_self hjn]
    exact dvd_mul_right _ _
  choose! Q hQ using hdiv
  refine ⟨∑ j ∈ Finset.range (n - r + 1), Q j, ?_⟩
  rw [← tailFrobenius_apply, E, map_sum, map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [tailFrobenius_apply, expTerm, inv_pow]
  apply (eq_div_iff (hD n)).mpr
  rw [hQ j hj, map_mul, map_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hD j)), one_mul]

end
end Carlitz
