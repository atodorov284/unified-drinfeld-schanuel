module

public import UnifiedDrinfeldSchanuel.Carlitz.LinearAlgebra.BlockLimit
public import UnifiedDrinfeldSchanuel.Carlitz.LinearAlgebra.CofactorIsolation
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Convergence of normalized cofactors

Replace the deleted row by a coordinate vector. Its weighted,
normalized entries still converge, so the normalized cofactor has a
limit by the same weighted determinant theorem.
-/

namespace Carlitz

open Filter Topology WithZero WithZeroTopology
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

theorem tendsto_normalizedCofactor {m : ℕ} {B : Type*} [LinearOrder B]
    {block : Fin (m + 1) → B} {weight : B → ℕ} (hb : Monotone block) (hw : StrictMono weight)
    (a : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) (KInf F))
    (limit : Matrix (Fin (m + 1)) (Fin (m + 1)) (KInf F))
    (ha : ∀ i j, Tendsto (fun n => a n i j) atTop (𝓝 (limit i j)))
    (i j : Fin (m + 1)) :
    ∃ c : KInf F, Tendsto (fun n : ℕ =>
      (u : KInf F) ^ (q F ^ n * (∑ k : Fin (m + 1), weight (block k) * k.val)) *
        cofactor (Matrix.of (fun k l : Fin (m + 1) =>
          (theta : KInf F) ^ (q F ^ n * (weight (block k) * l.val)) * a n k l)) i j)
      atTop (𝓝 c) := by
  classical
  let row : Fin (m + 1) → KInf F := Pi.single j 1
  let a' (n : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) (KInf F) :=
    fun k l => if k = i then
      (u : KInf F) ^ (q F ^ n * (weight (block k) * l.val)) * row l else a n k l
  let limit' : Matrix (Fin (m + 1)) (Fin (m + 1)) (KInf F) :=
    fun k l => if k = i then
      if weight (block k) * l.val = 0 then row l else 0 else limit k l
  have ha' (k l : Fin (m + 1)) : Tendsto (fun n => a' n k l) atTop (𝓝 (limit' k l)) := by
    by_cases hk : k = i
    · subst k
      by_cases hw₀ : weight (block i) * l.val = 0
      · simpa only [a', limit', ↓reduceIte, hw₀, mul_zero, pow_zero, one_mul] using
          (tendsto_const_nhds (x := row l) (f := (atTop : Filter ℕ)))
      · simpa only [a', limit', ↓reduceIte, hw₀, zero_mul] using
          (tendsto_scaled_u_pow (F := F) _ (Nat.pos_of_ne_zero hw₀)).mul_const (row l)
    · simpa only [a', limit', hk, ↓reduceIte] using ha k l
  have hM (n : ℕ) :
      (fun k l : Fin (m + 1) =>
        (theta : KInf F) ^ (q F ^ n * (weight (block k) * l.val)) * a' n k l) =
      (Matrix.of (fun k l : Fin (m + 1) =>
        (theta : KInf F) ^ (q F ^ n * (weight (block k) * l.val)) * a n k l)).updateRow i row := by
    funext k l
    by_cases hk : k = i
    · subst k
      have hU : (u : KInf F) ≠ 0 := by
        intro hz
        have h := w_u (F := F)
        rw [hz, map_zero] at h
        exact exp_ne_zero h.symm
      simp only [a', ↓reduceIte, Matrix.updateRow_self, theta, inv_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hU), one_mul]
    · simp [a', hk, Matrix.updateRow_ne]
  have hcofactor (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (KInf F)) :
      (M.updateRow i row).det = cofactor M i j := by
    rw [cofactor_eq_adjugate, Matrix.adjugate_def, Matrix.of_apply,
      Matrix.cramer_transpose_apply]
  refine ⟨Matrix.det (fun k l : Fin (m + 1) =>
    if block k = block l then limit' k l else 0), ?_⟩
  have h := tendsto_weightedDet_blockDiagonal hb hw a' limit' ha'
  simpa only [hM, hcofactor] using h

omit [Fintype F] in
/-- A convergent Laurent sequence is eventually bounded at infinity. -/
theorem eventually_w_le_exp_of_tendsto {f : ℕ → KInf F} {c : KInf F}
    (h : Tendsto f atTop (𝓝 c)) : ∃ J : ℤ, ∀ᶠ n in atTop, w (f n) ≤ exp J := by
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, w c < exp J := by
    by_cases hz : w c = 0
    · exact ⟨0, hz ▸ zero_lt_one⟩
    · refine ⟨(w c).log + 1, ?_⟩
      conv_lhs => rw [← exp_log hz]
      rw [exp_lt_exp]
      omega
  have hw : Continuous (w : KInf F → WithZero (Multiplicative ℤ)) :=
    Valued.continuous_valuation_of_surjective (LaurentSeries.valuation_surjective F)
  refine ⟨J, ?_⟩
  filter_upwards [((hw.tendsto c).comp h).eventually (WithZeroTopology.Iio_mem_nhds hJ)] with n hn
  exact hn.le

end
end Carlitz
