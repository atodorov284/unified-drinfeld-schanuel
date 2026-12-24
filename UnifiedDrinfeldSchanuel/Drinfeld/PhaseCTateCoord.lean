module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCColumns
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCKummer

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase C: uniqueness of Tate coordinates

Moved verbatim from `PhaseCZariski.lean` so that `PhaseCTwistsep.lean` (imported by
`PhaseCZariski.lean`) can use it: a `tateComb` of a Tate basis vanishes only trivially
(`tateComb_eq_zero`), so the chosen coordinates `tateCoord` are the coordinates (`tateCoord_eq`);
and the compatibility of `tateComb` with sums, the `O`-action, endomorphisms and Galois.
-/

namespace DenisAxSchanuel

namespace Columns

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Uniqueness of Tate coordinates -/

section TateCoords

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]

theorem actPS_zero_left (ψ : DrinfeldData Fq K₀) (y : ℕ → AlgebraicClosure K₀) :
    actPS (AlgebraicClosure K₀) ψ 0 y = 0 := by
  funext n
  simp [actPS]

theorem tateComb_sub (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (α β : Fin r → PowerSeries Fq) :
    tateComb ψ ω (α - β) = tateComb ψ ω α - tateComb ψ ω β := by
  have h : ∀ (a b : PowerSeries Fq) (y : ℕ → AlgebraicClosure K₀),
      actPS (AlgebraicClosure K₀) ψ (a - b) y =
        actPS (AlgebraicClosure K₀) ψ a y - actPS (AlgebraicClosure K₀) ψ b y := by
    intro a b y
    rw [eq_sub_iff_add_eq, ← actPS_add_left, sub_add_cancel]
  simp only [tateComb, Pi.sub_apply, h, Finset.sum_sub_distrib]

/-- A combination of a Tate basis vanishes only trivially (level by level, `hωb`). -/
theorem tateComb_eq_zero (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (α : Fin r → PowerSeries Fq) (h : tateComb ψ ω α = 0) : α = 0 := by
  have key : ∀ i, ∀ j, PowerSeries.coeff i (α j) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      have hi := congrFun h i
      simp only [tateComb, Finset.sum_apply, Pi.zero_apply, actPS] at hi
      have : (fun j => PowerSeries.coeff i (α j)) = 0 := by
        apply hωb
        rw [← hi]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        · congr 1
          have := tower_iter (hω j) i 0
          simpa using this.symm
        · intro i' hi'
          rw [ih i' (Finset.mem_range.1 hi') j]
          simp
      exact fun j => congrFun this j
  funext j
  ext i
  simp [key i j]

/-- The chosen coordinates are the coordinates. -/
theorem tateCoord_eq (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    {α : Fin r → PowerSeries Fq} {y : ℕ → AlgebraicClosure K₀} (h : tateComb ψ ω α = y) :
    tateCoord ψ ω y = α := by
  have hex : ∃ α, tateComb ψ ω α = y := ⟨α, h⟩
  unfold tateCoord
  rw [dif_pos hex]
  exact sub_eq_zero.1 (tateComb_eq_zero ψ ω hω hωb _
    (by rw [tateComb_sub, hex.choose_spec, h, sub_self]))

theorem tateComb_single (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (j : Fin r) : tateComb ψ ω (fun i => if i = j then 1 else 0) = ω j := by
  unfold tateComb
  rw [Finset.sum_eq_single j]
  · simp [actPS_one]
  · intro i _ hi
    simp [hi, actPS_zero_left]
  · simp

theorem tateComb_zero (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀) :
    tateComb ψ ω 0 = 0 := by
  simp [tateComb, actPS_zero_left]


theorem actPS_finset_sum_right (ψ : DrinfeldData Fq K₀) (a : PowerSeries Fq) {ι : Type*}
    (s : Finset ι) (y : ι → ℕ → AlgebraicClosure K₀) :
    actPS (AlgebraicClosure K₀) ψ a (∑ i ∈ s, y i) =
      ∑ i ∈ s, actPS (AlgebraicClosure K₀) ψ a (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext m
    simp [actPS, kum_iter_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, actPS_add_right, ih]

theorem actPS_finset_sum_left (ψ : DrinfeldData Fq K₀) {ι : Type*} (s : Finset ι)
    (a : ι → PowerSeries Fq) (y : ℕ → AlgebraicClosure K₀) :
    actPS (AlgebraicClosure K₀) ψ (∑ i ∈ s, a i) y =
      ∑ i ∈ s, actPS (AlgebraicClosure K₀) ψ (a i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [actPS_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, actPS_add_left, ih]

/-- `actPS a` of a combination. -/
theorem actPS_tateComb (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ) (a : PowerSeries Fq)
    (β : Fin r → PowerSeries Fq) :
    actPS (AlgebraicClosure K₀) ψ a (tateComb ψ ω β) = tateComb ψ ω (fun k => a * β k) := by
  rw [tateComb, actPS_finset_sum_right, tateComb]
  exact Finset.sum_congr rfl fun k _ => (actPS_mul a (β k) (hω k)).symm

theorem tateComb_finset_sum (ψ : DrinfeldData Fq K₀) {r : ℕ}
    (ω : Fin r → ℕ → AlgebraicClosure K₀) {ι : Type*} (s : Finset ι)
    (β : ι → Fin r → PowerSeries Fq) :
    ∑ i ∈ s, tateComb ψ ω (β i) = tateComb ψ ω (fun k => ∑ i ∈ s, β i k) := by
  simp only [tateComb, actPS_finset_sum_left]
  exact Finset.sum_comm

/-- `σ` commutes with the `O`-action on sequences. -/
theorem actPS_galois (ψ : DrinfeldData Fq K₀) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)
    (a : PowerSeries Fq) (y : ℕ → AlgebraicClosure K₀) :
    (fun b => σ (actPS (AlgebraicClosure K₀) ψ a y b)) =
      actPS (AlgebraicClosure K₀) ψ a (fun b => σ (y b)) := by
  funext b
  have hit : ∀ (j : ℕ) (z : AlgebraicClosure K₀),
      σ ((fun z : AlgebraicClosure K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] z) =
        (fun z : AlgebraicClosure K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (σ z) := by
    intro j
    induction j with
    | zero => intro z; rfl
    | succ j ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
        kum_evalAdd_alg]
  simp only [actPS, map_sum, map_mul, hit]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ (AlgebraicClosure K₀), AlgEquiv.commutes,
    ← IsScalarTower.algebraMap_apply]

theorem tateComb_galois (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (β : Fin r → PowerSeries Fq) :
    (fun b => σ (tateComb ψ ω β b)) =
      ∑ k, actPS (AlgebraicClosure K₀) ψ (β k) (fun b => σ (ω k b)) := by
  funext b
  simp only [tateComb, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => congrFun (actPS_galois ψ σ (β k) (ω k)) b

/-- An endomorphism commutes with combinations. -/
theorem mapPoly_tateComb (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {e : ℕ → K₀}
    (he : IsMorphG ψ ψ e) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (β : Fin r → PowerSeries Fq) :
    mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (tateComb ψ ω β) =
      ∑ k, actPS (AlgebraicClosure K₀) ψ (β k) (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (ω k)) := by
  obtain ⟨N, hN⟩ := he.2.2.1
  funext b
  simp only [tateComb, mapPoly, Finset.sum_apply]
  rw [endo_eval_sum_finset hN]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (congrFun (actPS_comm_endo ψ hs he (β k) (ω k)) b).symm

/-- `σ` commutes with an endomorphism. -/
theorem mapPoly_galois {e : ℕ → K₀} (ψ : DrinfeldData Fq K₀) (he : IsMorphG ψ ψ e)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (y : ℕ → AlgebraicClosure K₀) :
    (fun b => σ (mapPoly (Fq := Fq) (AlgebraicClosure K₀) e y b)) =
      mapPoly (Fq := Fq) (AlgebraicClosure K₀) e (fun b => σ (y b)) := by
  obtain ⟨N, hN⟩ := he.2.2.1
  funext b
  simp only [mapPoly]
  rw [endo_eval_sum hN, endo_eval_sum hN, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, AlgEquiv.commutes]

end TateCoords

end Columns

end DenisAxSchanuel
