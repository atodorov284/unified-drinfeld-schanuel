module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.HyperKernels

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Corollary 1.6 of [P] at the level of kernels

The values `S_1(R_s)`, `0 ≤ s ≤ N`, of the hyperderivative kernels (6.2) and the normalized
reciprocal period `H` satisfy no nonzero polynomial relation over `A`
(`eq_zero_of_relation_hyper_period`). Condition (2) for this family is Lemma 6.6
(`cond2_hyper`).

By [P, Lemma 6.5], `∂_θ^{[s]} e_C(1) - S_1(R_s) ∈ k`, so this is [P, Corollary 1.6]
(`trdeg_k k(π̃, e_C(1), ∂^{[1]} e_C(1), …, ∂^{[N]} e_C(1)) = N + 2`) once the Hasse derivatives
on `K_∞` and Lemma 6.5 are formalized (checklist H1, H2b, H5).
-/

namespace Carlitz

open Polynomial Filter

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

theorem eval_twist_hyperDen_ne_zero (N r h : ℕ) (hh : r + N < h) :
    (twist (F := F) r (hyperDen N)).eval (Tpow F h) ≠ 0 := by
  rw [twist_hyperDen, eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => by
    rw [eval_pow]; exact pow_ne_zero _ (eval_Lfac_ne_zero (by have := j.isLt; omega))

/-- **Condition (2) for the hyperderivative kernels** ([P, Lemma 6.6]). -/
theorem cond2_hyper (N : ℕ) :
    Cond2 F (fun s : Fin (N + 1) => hyperNum (F := F) N s) (hyperDen N) := by
  classical
  intro S d hd
  -- transport to pairs of naturals
  let e : Fin (N + 1) × ℕ → ℕ × ℕ := fun x => ((x.1 : ℕ), x.2)
  have he : Function.Injective e := by
    rintro ⟨a, r⟩ ⟨b, r'⟩ h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) h.2
  let S' := S.image e
  let d' : ℕ × ℕ → A F := fun y => if hy : y.1 < N + 1 then d (⟨y.1, hy⟩, y.2) else 0
  have hd' : ∀ x, d' (e x) = d x := fun x => by
    have hx : (x.1 : ℕ) < N + 1 := x.1.isLt
    simp only [d', e, hx, ↓reduceDIte]
  have hR : S'.image Prod.snd = S.image Prod.snd := by
    simp only [S', Finset.image_image]
    rfl
  set Rs := S.image Prod.snd
  set Φ : Polynomial (A F) := ∑ x ∈ S', C (d' x) * K F x.2 * twist (F := F) x.2 (hyperNum N x.1) *
    ∏ r' ∈ (S'.image Prod.snd).erase x.2, twist (F := F) r' (hyperDen N)
  have hΦ : ∀ᶠ h in atTop, Φ.eval (Tpow F h) = 0 := by
    filter_upwards [hd, eventually_gt_atTop (Rs.sup id + N)] with h hh hbig
    have hQne : ∀ r' ∈ Rs, polynomialMap (F := F)
        ((twist (F := F) r' (hyperDen N)).eval (Tpow F h)) ≠ 0 := fun r' hr' =>
      (map_ne_zero_iff _ polynomialMap_injective).mpr (eval_twist_hyperDen_ne_zero N r' h (by
        have := Finset.le_sup (f := id) hr'; simp only [id] at this; omega))
    set PP := ∏ r' ∈ Rs, polynomialMap (F := F) ((twist (F := F) r' (hyperDen N)).eval (Tpow F h))
    have hPP : PP ≠ 0 := Finset.prod_ne_zero_iff.mpr hQne
    have key : polynomialMap (Φ.eval (Tpow F h)) =
        PP * ∑ x ∈ S, polynomialMap (d x) * kernelSequence (hyperNum (F := F) N x.1) (hyperDen N) x.2 h := by
      simp only [Φ, S', Finset.sum_image (he.injOn), hR, eval_finsetSum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      have hxR : x.2 ∈ Rs := Finset.mem_image_of_mem _ hx
      rw [hd' x, kernelSequence, show PP = _ from (Finset.mul_prod_erase Rs (fun r' =>
        polynomialMap (F := F) ((twist (F := F) r' (hyperDen N)).eval (Tpow F h))) hxR).symm]
      simp only [e, eval_mul, eval_C, eval_prod, map_mul, map_prod]
      field_simp [hQne x.2 hxR]
    rw [hh, mul_zero] at key
    exact polynomialMap_injective (key.trans (map_zero _).symm)
  have hΦ0 := eq_zero_of_eventually_eval_Tpow hΦ
  have h66 := lemma66 (F := F) N S' (fun y hy => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.lt_succ_iff.mp x.1.isLt) d' hΦ0
  intro x hx
  have := h66 (e x) (Finset.mem_image_of_mem _ hx)
  rwa [hd'] at this

/-- **[P, Corollary 1.6] at the level of kernels.** The values `S_1(R_0), …, S_1(R_N)` and `H`
(equivalently `π̃`) satisfy no nonzero polynomial relation over `A`. -/
theorem eq_zero_of_relation_hyper_period (N : ℕ)
    (P : Polynomial (MvPolynomial (Fin (N + 1)) (A F)))
    (hP : P.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom
      (fun s : Fin (N + 1) => kernelValue (hyperNum (F := F) N s) (hyperDen N) (N + 1))) H = 0) :
    P = 0 :=
  algebraicIndependent_kernelValues_period (t := N + 1)
    (fun s : Fin (N + 1) => hyperNum (F := F) N s) (hyperDen N) (N + 1)
    (fun h hh => by
      rw [hyperDen, eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by
        rw [eval_pow]; exact pow_ne_zero _ (eval_Lfac_ne_zero (by have := j.isLt; omega)))
    (cond2_hyper N) P hP

end

end Carlitz
