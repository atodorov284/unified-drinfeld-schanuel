module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TheoremT11
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.ExponentialTail

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Early and late error bounds (E4, E4′)

E4 (`w_aligned_le`): uniformly in `r ≤ d`, the aligned kernel terms satisfy
`|K_r(T_h) R^{(r)}(T_h) / D_h| ≤ θ^{-(h - c₀) q^h}` for large `h` ([P, (2.6)]).

E4′ (`errorBounds_holds`): the early error `E_{r,n}(1/D_n) = ∑_{1 ≤ j ≤ g}` (terms at `n + j`)
and the late error (the tail beyond `n + g`) are bounded by `θ^{-(n+1-c₀) q^{n+1}}` and
`θ^{-(n+g+1-c₀) q^{n+g+1}}`.
-/

namespace Carlitz

open Polynomial Filter WithZero

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- **E4**, one kernel: for `r ≤ d` and `h ≥ h₀ + d + tN`, with `c ≥` the coefficient degrees
of `N` and `tN ≥ deg N`, the aligned term is at most `θ^{c q^d - (h - (d + tN)) q^h}`. -/
theorem w_aligned_le (N Q : Polynomial (A F)) (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0)
    {c tN d r h : ℕ} (hc : ∀ j, (N.coeff j).natDegree ≤ c) (ht : N.natDegree ≤ tN)
    (hr : r ≤ d) (hh : h₀ + d + tN ≤ h) :
    w (alignedKernelTerm N Q r h) ≤
      exp (((c * q F ^ d : ℕ) : ℤ) - ((h - (d + tN)) * q F ^ h : ℕ)) := by
  rw [← kernelTerm_pow_eq_aligned N Q r h (by omega), map_pow]
  have hk := w_kernelTerm_le N Q (h - r) c tN hc ht (hQ _ (by omega))
  have hqr : q F ^ r * q F ^ (h - r) = q F ^ h := by rw [← pow_add]; congr 1; omega
  calc w (kernelTerm N Q (h - r)) ^ (q F ^ r)
      ≤ exp (((c + tN * q F ^ (h - r) : ℕ) : ℤ) - ((h - r) * q F ^ (h - r) : ℕ)) ^ (q F ^ r) :=
        pow_le_pow_left₀ zero_le hk _
    _ = exp ((q F ^ r : ℕ) * ((((c + tN * q F ^ (h - r) : ℕ) : ℤ) -
          ((h - r) * q F ^ (h - r) : ℕ)))) := by
        rw [← exp_nsmul, nsmul_eq_mul]
    _ ≤ _ := by
        rw [exp_le_exp]
        have h1 : c * q F ^ r ≤ c * q F ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hr)
        have h2 : (h - (d + tN)) + tN ≤ h - r := by omega
        have h1' := (Nat.cast_le (α := ℤ)).mpr h1
        have h2' := (Nat.cast_le (α := ℤ)).mpr h2
        have hqr' : ((q F ^ r : ℕ) : ℤ) * ((q F ^ (h - r) : ℕ) : ℤ) = ((q F ^ h : ℕ) : ℤ) := by
          exact_mod_cast hqr
        push_cast at h1' h2' hqr' ⊢
        have hQh : (0 : ℤ) ≤ (q F : ℤ) ^ h := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h2' hQh]

theorem gap_mono' (Dc h m : ℕ) (hmh : m ≤ h) : (m - Dc) * q F ^ m ≤ (h - Dc) * q F ^ h :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right Fintype.card_pos hmh)

/-- **E4′.** -/
theorem errorBounds_holds : ErrorBounds F := by
  intro R d g
  set c := ∑ i, coeffBound (R.N i)
  set tN := ∑ i, (R.N i).natDegree
  set D₀ := d + tN with hD₀
  refine ⟨D₀ + c * q F ^ d, ?_, ?_⟩ <;>
    filter_upwards [eventually_ge_atTop (R.h₀ + D₀ + d + c * q F ^ d)] with n hn r hr i
  all_goals
    have hc : ∀ j, ((R.N i).coeff j).natDegree ≤ c := fun j =>
      (coeff_natDegree_le_coeffBound _ j).trans (Finset.single_le_sum
        (f := fun i => coeffBound (R.N i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have ht : (R.N i).natDegree ≤ tN := Finset.single_le_sum
      (f := fun i => (R.N i).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    -- the per-term bound in normalized form
    have hterm : ∀ h, n + 1 ≤ h → w (alignedKernelTerm (R.N i) R.Q r h) ≤
        exp (-(((h - (D₀ + c * q F ^ d)) * q F ^ h : ℕ) : ℤ)) := by
      intro h hh
      refine (w_aligned_le (R.N i) R.Q R.h₀ R.hQ hc ht hr (by omega)).trans ?_
      rw [exp_le_exp]
      have hq1 : 1 ≤ q F ^ h := Nat.one_le_pow _ _ Fintype.card_pos
      have key : (h - (D₀ + c * q F ^ d)) * q F ^ h + c * q F ^ d ≤ (h - D₀) * q F ^ h := by
        have : c * q F ^ d ≤ c * q F ^ d * q F ^ h := Nat.le_mul_of_pos_right _ hq1
        have e : (h - D₀) * q F ^ h ≥ (h - (D₀ + c * q F ^ d)) * q F ^ h + c * q F ^ d * q F ^ h := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      have key' := (Nat.cast_le (α := ℤ)).mpr key
      push_cast at key' ⊢
      linarith
  · -- early
    show w ((errPoly (R.N i) R.Q n g r).eval (polynomialMap (Carlitz.D (Fq := F) n))⁻¹) ≤ _
    rw [errPoly_eval]
    apply Valuation.map_sum_le
    intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    refine (hterm (n + j) (by omega)).trans (exp_le_exp.mpr ?_)
    have := gap_mono' (F := F) (D₀ + c * q F ^ d) (n + j) (n + 1) (by omega)
    omega
  · -- late
    have hrn : r ≤ n := by omega
    have hs := hasSum_alignedKernelTail (F := F) (R.N i) R.Q R.h₀ n r hrn (by omega)
    have hs' := (hasSum_nat_add_iff' g).mpr hs
    have hearly : ∑ k ∈ Finset.range g, alignedKernelTerm (F := F) (R.N i) R.Q r (n + 1 + k) =
        R.early n g r i := by
      simp only [KernelRel.early]
      rw [errPoly_eval, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        show g + 1 - 1 = g by omega]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      omega
    rw [hearly] at hs'
    have hlate : R.late n g r i = kernelValue (R.N i) R.Q R.h₀ ^ (q F ^ r) -
        (∑ h ∈ Finset.Ico R.h₀ (n - r + 1), kernelTerm (R.N i) R.Q h) ^ (q F ^ r) -
          R.early n g r i := rfl
    rw [hlate]
    refine w_le_of_hasSum hs' fun k => (hterm _ (by omega)).trans (exp_le_exp.mpr ?_)
    have := gap_mono' (F := F) (D₀ + c * q F ^ d) (n + 1 + (k + g)) (n + g + 1) (by omega)
    omega

end

end Carlitz
