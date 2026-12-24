module

public import UnifiedDrinfeldSchanuel.Foundations.DefsC
@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Phase C wave 3: split of Lemma `kum` (Kummer theory at `T`)

Preprint `main.tex`, §`sec:galois`, subsection "One module", Lemma `kum` and its proof.
The statement `kummer` itself lives in `Drinfeld/PhaseCJoint.lean` (W3-K2) and is proved there
from `kummer_of_parts` (now in `Drinfeld/PhaseCKummerSpan.lean`).

## Plan

Write `Ω = AlgebraicClosure K₀`, `T_T ψ = TateTower Ω ψ`, `ker ρ = towerKer ψ` (the automorphisms
fixing every tower pointwise) and `c(σ) = cocyc x σ = (σ x_i - x_i)_i`. Let
`W = c(ker ρ) ⊆ (T_T ψ)^d`.

1. *Elementary Galois algebra* (`towerMap_mem`, `cocyc_mem`, `cocyc_mul`, `towerKer_*`,
   `cocycImage_*`): `W` is an additive group, stable under the action of every `γ`
   (conjugation: `c(γδγ⁻¹) = γ c(δ)` for `δ ∈ ker ρ`).
2. *The `𝔽_q⟦T⟧`-action* (`actPS_*`): additivity in the scalar, `actPS 1 = id`, compatibility with
   multiplication by `T^c` and division of towers by `T^c` (`tower_div`).
3. *Scalars from Pink* (`kummer_scalars`): for some `c₁`, every `1 + T^{c₁} u` acts as some `γ`.
   From `H_Pink` and `actPS_unit_isTowerAut` (`1 + T^c u` commutes with all endomorphisms).
4. *Spanning* (`kummer_span_proof` in `PhaseCKummerSpan.lean`, the deep part of Lemma `kum`): `W` contains finitely many elements
   whose `𝔽_q⟦T⟧`-span contains `T^{c₀} (T_T ψ)^d`. Proof in the preprint: Pink (the
   `K_T`-span is `End_{E_T}`-stable), a deficient span gives a relation over `R ⊗ O`, then the
   bounded-pole (Northcott on a normal projective model) argument and `R`-independence.
5. *Assembly* (`kummer_of_parts`, in `PhaseCKummerSpan.lean`): with `b = c₀ + c₁`, divide `y` by `T^{c₁}`, write the quotient
   in the span, and realize each `T^{c₁} α_k w_k = (γ_k - 1) w_k` in `W` by `γ_k δ_k γ_k⁻¹ δ_k⁻¹`.
-/

universe w

namespace DenisAxSchanuel

open Classical

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable {Ω : Type*} [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]

/-! ### Elementary properties of `ψ_T` on `Ω` -/

/-- `ψ_T(z)` as a finite sum. -/
theorem kum_evalAdd_eq (ψ : DrinfeldData Fq K₀) (z : Ω) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG z =
      ∑ i ∈ Finset.range (ψ.r + 1),
        algebraMap K₀ Ω (ψ.phiCoeffsG i) * z ^ (Fintype.card Fq ^ i) := by
  unfold evalAdd
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  apply hi
  have h0 : ψ.phiCoeffsG i = 0 := by
    have hi0 : i ≠ 0 := by omega
    simp only [DrinfeldData.phiCoeffsG, hi0, ite_false]
    exact ψ.κ_supp i (Or.inr (by omega))
  rw [h0, map_zero, zero_mul]

/-- `ψ_T` commutes with `K₀`-automorphisms. -/
theorem kum_evalAdd_alg (ψ : DrinfeldData Fq K₀) (σ : Ω ≃ₐ[K₀] Ω) (z : Ω) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG (σ z) = σ (evalAdd (Fintype.card Fq) ψ.phiCoeffsG z) := by
  rw [kum_evalAdd_eq, kum_evalAdd_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, AlgEquiv.commutes]

/-- `ψ_T` is additive on `Ω`. -/
theorem kum_evalAdd_add (ψ : DrinfeldData Fq K₀) (u v : Ω) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG (u + v) =
      evalAdd (Fintype.card Fq) ψ.phiCoeffsG u + evalAdd (Fintype.card Fq) ψ.phiCoeffsG v := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hcard⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP Ω (ringChar Fq) :=
    charP_of_injective_ringHom
      ((algebraMap (RatFunc Fq) Ω).comp (algebraMap Fq (RatFunc Fq))).injective _
  rw [kum_evalAdd_eq, kum_evalAdd_eq, kum_evalAdd_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcard, ← pow_mul, add_pow_char_pow, mul_add]

theorem kum_evalAdd_zero (ψ : DrinfeldData Fq K₀) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG (0 : Ω) = 0 := by
  have h := kum_evalAdd_add (Ω := Ω) ψ 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h |>.symm ▸ rfl

theorem kum_evalAdd_neg (ψ : DrinfeldData Fq K₀) (u : Ω) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG (-u) = -evalAdd (Fintype.card Fq) ψ.phiCoeffsG u := by
  have h := kum_evalAdd_add (Ω := Ω) ψ u (-u)
  rw [add_neg_cancel, kum_evalAdd_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem kum_evalAdd_sub (ψ : DrinfeldData Fq K₀) (u v : Ω) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG (u - v) =
      evalAdd (Fintype.card Fq) ψ.phiCoeffsG u - evalAdd (Fintype.card Fq) ψ.phiCoeffsG v := by
  rw [sub_eq_add_neg, kum_evalAdd_add, kum_evalAdd_neg, ← sub_eq_add_neg]

/-! ### Towers, the kernel of `ρ` and the cocycle -/

theorem tateTower_add {ψ : DrinfeldData Fq K₀} {y z : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) (hz : z ∈ TateTower Ω ψ) : y + z ∈ TateTower Ω ψ := by
  refine ⟨?_, fun b => ?_⟩
  · show evalAdd _ _ (y 0 + z 0) = 0
    rw [kum_evalAdd_add, hy.1, hz.1, add_zero]
  · show evalAdd _ _ (y (b + 1) + z (b + 1)) = y b + z b
    rw [kum_evalAdd_add, hy.2, hz.2]

theorem tateTower_neg {ψ : DrinfeldData Fq K₀} {y : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) : -y ∈ TateTower Ω ψ := by
  refine ⟨?_, fun b => ?_⟩
  · show evalAdd _ _ (-y 0) = 0
    rw [kum_evalAdd_neg, hy.1, neg_zero]
  · show evalAdd _ _ (-y (b + 1)) = -y b
    rw [kum_evalAdd_neg, hy.2]

/-- Galois automorphisms map towers to towers. -/
theorem towerMap_mem {ψ : DrinfeldData Fq K₀} (σ : Ω ≃ₐ[K₀] Ω) {z : ℕ → Ω}
    (hz : z ∈ TateTower Ω ψ) : (fun c => σ (z c)) ∈ TateTower Ω ψ := by
  refine ⟨?_, fun b => ?_⟩
  · show evalAdd _ _ (σ (z 0)) = 0
    rw [kum_evalAdd_alg, hz.1, map_zero]
  · show evalAdd _ _ (σ (z (b + 1))) = σ (z b)
    rw [kum_evalAdd_alg, hz.2]

/-- The kernel of `ρ_ψ`: automorphisms fixing every tower pointwise. -/
def towerKer (ψ : DrinfeldData Fq K₀) : Set (Ω ≃ₐ[K₀] Ω) :=
  {σ | ∀ z ∈ TateTower Ω ψ, (fun c => σ (z c)) = z}

/-- The Kummer cocycle `c(σ) = (σ x_i - x_i)_i`. -/
def cocyc {d : ℕ} (x : Fin d → ℕ → Ω) (σ : Ω ≃ₐ[K₀] Ω) : Fin d → ℕ → Ω :=
  fun i c => σ (x i c) - x i c

/-- Division towers above `α_i ∈ K₀`. -/
def IsDivTowers (ψ : DrinfeldData Fq K₀) {d : ℕ} (α : Fin d → K₀) (x : Fin d → ℕ → Ω) : Prop :=
  (∀ i, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x i 0) = algebraMap K₀ Ω (α i)) ∧
  ∀ i b, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x i (b + 1)) = x i b

/-- The cocycle takes values in towers. -/
theorem cocyc_mem {ψ : DrinfeldData Fq K₀} {d : ℕ} {α : Fin d → K₀} {x : Fin d → ℕ → Ω}
    (hx : IsDivTowers ψ α x) (σ : Ω ≃ₐ[K₀] Ω) (i : Fin d) :
    cocyc x σ i ∈ TateTower Ω ψ := by
  refine ⟨?_, fun b => ?_⟩
  · show evalAdd _ _ (σ (x i 0) - x i 0) = 0
    rw [kum_evalAdd_sub, kum_evalAdd_alg, hx.1, AlgEquiv.commutes, sub_self]
  · show evalAdd _ _ (σ (x i (b + 1)) - x i (b + 1)) = σ (x i b) - x i b
    rw [kum_evalAdd_sub, kum_evalAdd_alg, hx.2]

/-- Cocycle law `c(στ) = σ c(τ) + c(σ)`. -/
theorem cocyc_mul {d : ℕ} (x : Fin d → ℕ → Ω) (σ τ : Ω ≃ₐ[K₀] Ω) :
    cocyc x (σ * τ) = fun i c => σ (cocyc x τ i c) + cocyc x σ i c := by
  funext i c
  simp only [cocyc, AlgEquiv.mul_apply, map_sub]
  ring

theorem towerKer_one (ψ : DrinfeldData Fq K₀) : (1 : Ω ≃ₐ[K₀] Ω) ∈ towerKer ψ :=
  fun _ _ => rfl

theorem towerKer_mul {ψ : DrinfeldData Fq K₀} {σ τ : Ω ≃ₐ[K₀] Ω}
    (hσ : σ ∈ towerKer ψ) (hτ : τ ∈ towerKer ψ) : σ * τ ∈ towerKer ψ := by
  intro z hz
  have h1 := hτ z hz
  have h2 := hσ z hz
  funext c
  simp only [AlgEquiv.mul_apply]
  rw [show τ (z c) = z c from congrFun h1 c]
  exact congrFun h2 c

theorem towerKer_inv {ψ : DrinfeldData Fq K₀} {σ : Ω ≃ₐ[K₀] Ω}
    (hσ : σ ∈ towerKer ψ) : σ⁻¹ ∈ towerKer ψ := by
  intro z hz
  funext c
  have h := congrFun (hσ z hz) c
  beta_reduce at h
  conv_lhs => rw [← h]
  exact σ.symm_apply_apply (z c)

theorem towerKer_conj {ψ : DrinfeldData Fq K₀} (γ : Ω ≃ₐ[K₀] Ω) {δ : Ω ≃ₐ[K₀] Ω}
    (hδ : δ ∈ towerKer ψ) : γ * δ * γ⁻¹ ∈ towerKer ψ := by
  intro z hz
  funext c
  have h := congrFun (hδ _ (towerMap_mem γ⁻¹ hz)) c
  beta_reduce at h
  simp only [AlgEquiv.mul_apply, h]
  exact γ.apply_symm_apply (z c)

/-- The image `W = c(ker ρ)`. -/
def cocycImage (ψ : DrinfeldData Fq K₀) {d : ℕ} (x : Fin d → ℕ → Ω) : Set (Fin d → ℕ → Ω) :=
  {v | ∃ σ ∈ towerKer ψ, cocyc x σ = v}

theorem cocycImage_zero (ψ : DrinfeldData Fq K₀) {d : ℕ} (x : Fin d → ℕ → Ω) :
    (0 : Fin d → ℕ → Ω) ∈ cocycImage ψ x :=
  ⟨1, towerKer_one ψ, by funext i c; simp [cocyc]⟩

theorem cocycImage_add {ψ : DrinfeldData Fq K₀} {d : ℕ} {α : Fin d → K₀} {x : Fin d → ℕ → Ω}
    (hx : IsDivTowers ψ α x) {v v' : Fin d → ℕ → Ω}
    (hv : v ∈ cocycImage ψ x) (hv' : v' ∈ cocycImage ψ x) : v + v' ∈ cocycImage ψ x := by
  obtain ⟨σ, hσ, rfl⟩ := hv
  obtain ⟨τ, hτ, rfl⟩ := hv'
  refine ⟨σ * τ, towerKer_mul hσ hτ, ?_⟩
  rw [cocyc_mul]
  funext i c
  have := congrFun (hσ _ (cocyc_mem hx τ i)) c
  beta_reduce at this
  simp only [Pi.add_apply, this]
  ring

theorem cocycImage_neg {ψ : DrinfeldData Fq K₀} {d : ℕ} {α : Fin d → K₀} {x : Fin d → ℕ → Ω}
    (hx : IsDivTowers ψ α x) {v : Fin d → ℕ → Ω}
    (hv : v ∈ cocycImage ψ x) : -v ∈ cocycImage ψ x := by
  obtain ⟨σ, hσ, rfl⟩ := hv
  refine ⟨σ⁻¹, towerKer_inv hσ, ?_⟩
  have h := cocyc_mul x σ⁻¹ σ
  rw [inv_mul_cancel] at h
  funext i c
  have h1 := congrFun (congrFun h i) c
  have h2 := congrFun (towerKer_inv hσ _ (cocyc_mem hx σ i)) c
  beta_reduce at h2
  simp only [cocyc, AlgEquiv.one_apply, sub_self] at h1
  simp only [Pi.neg_apply, cocyc] at h2 ⊢
  -- h1 : 0 = σ⁻¹ (σ x - x) + (σ⁻¹ x - x)
  rw [h2] at h1
  linear_combination -h1

theorem cocycImage_sum {ψ : DrinfeldData Fq K₀} {d : ℕ} {α : Fin d → K₀} {x : Fin d → ℕ → Ω}
    (hx : IsDivTowers ψ α x) {N : ℕ} (v : Fin N → Fin d → ℕ → Ω)
    (hv : ∀ k, v k ∈ cocycImage ψ x) : ∑ k, v k ∈ cocycImage ψ x :=
  Finset.sum_induction _ (· ∈ cocycImage ψ x) (fun _ _ h h' => cocycImage_add hx h h')
    (cocycImage_zero ψ x) (fun k _ => hv k)

/-- Conjugation: `c(γδγ⁻¹) = γ c(δ)` for `δ ∈ ker ρ`. -/
theorem cocyc_conj {ψ : DrinfeldData Fq K₀} {d : ℕ} {α : Fin d → K₀} {x : Fin d → ℕ → Ω}
    (hx : IsDivTowers ψ α x) (γ : Ω ≃ₐ[K₀] Ω) {δ : Ω ≃ₐ[K₀] Ω} (hδ : δ ∈ towerKer ψ) :
    cocyc x (γ * δ * γ⁻¹) = fun i c => γ (cocyc x δ i c) := by
  funext i c
  -- `w = γ⁻¹ x - x` is a tower, hence fixed by `δ`
  have hw := congrFun (hδ _ (cocyc_mem hx γ⁻¹ i)) c
  simp only [cocyc] at hw
  rw [map_sub] at hw
  simp only [cocyc, AlgEquiv.mul_apply, map_sub]
  have : δ (γ⁻¹ (x i c)) = γ⁻¹ (x i c) - x i c + δ (x i c) := by
    rw [← hw]; ring
  rw [this, map_add, map_sub]
  have hγ : γ (γ⁻¹ (x i c)) = x i c := γ.apply_symm_apply _
  rw [hγ]
  ring

/-! ### The `𝔽_q⟦T⟧`-action on towers -/

theorem actPS_add_left (ψ : DrinfeldData Fq K₀) (a b : PowerSeries Fq) (y : ℕ → Ω) :
    actPS Ω ψ (a + b) y = actPS Ω ψ a y + actPS Ω ψ b y := by
  funext n
  simp only [actPS, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem actPS_one (ψ : DrinfeldData Fq K₀) (y : ℕ → Ω) : actPS Ω ψ 1 y = y := by
  funext n
  simp only [actPS]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [PowerSeries.coeff_one, hj]
  · simp


/-- `ψ_T` is `𝔽_q`-linear. -/
theorem kum_evalAdd_smul (ψ : DrinfeldData Fq K₀) (a : Fq) (z : Ω) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG
        (algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) a) * z) =
      algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) a) *
        evalAdd (Fintype.card Fq) ψ.phiCoeffsG z := by
  rw [kum_evalAdd_eq, kum_evalAdd_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← map_pow, ← map_pow, FiniteField.pow_card_pow]
  ring

/-- `ψ_T` as an additive endomorphism of `Ω`. -/
def kumHom (ψ : DrinfeldData Fq K₀) : AddMonoid.End Ω where
  toFun z := evalAdd (Fintype.card Fq) ψ.phiCoeffsG z
  map_zero' := kum_evalAdd_zero ψ
  map_add' := kum_evalAdd_add ψ

theorem kumHom_pow_apply (ψ : DrinfeldData Fq K₀) (j : ℕ) (z : Ω) :
    (kumHom ψ ^ j) z = (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] z := by
  rw [AddMonoid.End.coe_pow]; rfl

theorem kum_iter_add (ψ : DrinfeldData Fq K₀) (j : ℕ) (u v : Ω) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (u + v) =
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] u +
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] v := by
  simp only [← kumHom_pow_apply, map_add]

theorem kum_iter_sum (ψ : DrinfeldData Fq K₀) (j : ℕ) {ι : Type*} (s : Finset ι) (g : ι → Ω) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (∑ i ∈ s, g i) =
      ∑ i ∈ s, (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (g i) := by
  simp only [← kumHom_pow_apply, map_sum]

theorem kum_iter_zero (ψ : DrinfeldData Fq K₀) (j : ℕ) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] 0 = 0 := by
  simp only [← kumHom_pow_apply, map_zero]

theorem kum_iter_smul (ψ : DrinfeldData Fq K₀) (j : ℕ) (a : Fq) (z : Ω) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j]
        (algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) a) * z) =
      algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) a) *
        (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, kum_evalAdd_smul, ih]

/-- Along a tower, `ψ_T^j(y_{m+j}) = y_m`. -/
theorem tower_iter {ψ : DrinfeldData Fq K₀} {y : ℕ → Ω} (hy : y ∈ TateTower Ω ψ) (j m : ℕ) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (y (m + j)) = y m := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', show m + (j + 1) = (m + 1) + j by omega, ih]
    exact hy.2 m

/-- Along a tower, `ψ_T^j(y_m) = 0` for `m < j`. -/
theorem tower_iter_zero {ψ : DrinfeldData Fq K₀} {y : ℕ → Ω} (hy : y ∈ TateTower Ω ψ)
    {j m : ℕ} (h : m < j) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (y m) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show m + k + 1 = k + (m + 1) by omega, Function.iterate_add_apply,
    Function.iterate_succ_apply', show y m = y (0 + m) by simp, tower_iter hy, hy.1,
    kum_iter_zero]

/-- On a tower, the sum defining `actPS` may be extended past the level. -/
theorem actPS_eq_sum_range {ψ : DrinfeldData Fq K₀} (a : PowerSeries Fq) {y : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) {m N : ℕ} (hN : m ≤ N) :
    actPS Ω ψ a y m = ∑ j ∈ Finset.range (N + 1),
      algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) (PowerSeries.coeff j a)) *
        (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (y m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show m + k + 1 = (m + 1) + k by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range k), add_zero]
  · rfl
  · intro l _
    rw [tower_iter_zero hy (by omega), mul_zero]

/-- `ψ_T^c ∘ actPS a = actPS (T^c a)` on towers. -/
theorem iter_actPS {ψ : DrinfeldData Fq K₀} (a : PowerSeries Fq) {y : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) (c m : ℕ) :
    (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[c] (actPS Ω ψ a y m) =
      actPS Ω ψ (PowerSeries.X ^ c * a) y m := by
  conv_rhs => rw [actPS_eq_sum_range _ hy (show m ≤ c + m by omega),
    show c + m + 1 = c + (m + 1) by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range c), zero_add]
  · simp only [actPS, kum_iter_sum, kum_iter_smul, ← Function.iterate_add_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left]
  · intro j hj
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by simp at hj; omega)]
    simp

/-- `actPS (T^c) = ψ_T^c` on towers. -/
theorem actPS_X_pow {ψ : DrinfeldData Fq K₀} {y : ℕ → Ω} (hy : y ∈ TateTower Ω ψ) (c m : ℕ) :
    actPS Ω ψ (PowerSeries.X ^ c) y m =
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[c] (y m) := by
  have h := iter_actPS (1 : PowerSeries Fq) hy c m
  rw [mul_one, actPS_one] at h
  exact h.symm

/-- **(M)** `actPS` maps towers to towers. -/
theorem actPS_mem (ψ : DrinfeldData Fq K₀) (a : PowerSeries Fq) {y : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) : actPS Ω ψ a y ∈ TateTower Ω ψ := by
  refine ⟨?_, fun m => ?_⟩
  · have h := iter_actPS a hy 1 0
    simp only [Function.iterate_one] at h
    rw [h]
    simp [actPS]
  · have h := iter_actPS a hy 1 (m + 1)
    simp only [Function.iterate_one] at h
    rw [h]
    simp only [actPS]
    rw [Finset.sum_range_succ']
    simp only [pow_one, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, map_zero,
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.iterate_succ_apply, hy.2 m]

/-- **(M)** Division of towers by `T^c`: a tower vanishing at the levels `< c₀ + c` is `T^c`
times a tower vanishing at the levels `< c₀`. Route: `y'_m := y_{m+c}` (then
`ψ_{T^c}(y'_m) = y_m`, which is `actPS (X^c)`; `y'_m = y_{m+c} = 0` for `m + c < c₀ + c`). -/
theorem tower_div (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) (c c₀ : ℕ) {y : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) (hy0 : ∀ m < c₀ + c, y m = 0) :
    ∃ y' ∈ TateTower Ω ψ, (∀ m < c₀, y' m = 0) ∧ actPS Ω ψ (PowerSeries.X ^ c) y' = y := by
  have hy' : (fun m => y (m + c)) ∈ TateTower Ω ψ := by
    refine ⟨?_, fun m => ?_⟩
    · show evalAdd _ _ (y (0 + c)) = 0
      rcases c with _ | c
      · exact hy.1
      · rw [show 0 + (c + 1) = c + 1 by omega, hy.2 c]
        exact hy0 c (by omega)
    · show evalAdd _ _ (y (m + 1 + c)) = y (m + c)
      rw [show m + 1 + c = (m + c) + 1 by omega]
      exact hy.2 _
  refine ⟨_, hy', fun m hm => hy0 _ (by omega), ?_⟩
  funext m
  rw [actPS_X_pow hy' c m]
  exact tower_iter hy c m

/-- **(M)** `T^c` times an `𝔽_q⟦T⟧`-combination of towers. Route: `actPS` is additive in the
tower (`ψ_T` additive) and `actPS (a * b) = actPS a ∘ actPS b` on towers
(`ψ_T^{j} y_m = 0` for `j > m`). -/
theorem actPS_X_pow_sum (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) (c : ℕ) {N : ℕ}
    (a : Fin N → PowerSeries Fq) (w : Fin N → ℕ → Ω) (hw : ∀ k, w k ∈ TateTower Ω ψ) :
    actPS Ω ψ (PowerSeries.X ^ c) (∑ k, actPS Ω ψ (a k) (w k)) =
      ∑ k, actPS Ω ψ (PowerSeries.X ^ c * a k) (w k) := by
  have hsum : ∑ k, actPS Ω ψ (a k) (w k) ∈ TateTower Ω ψ :=
    Finset.sum_induction _ (· ∈ TateTower Ω ψ) (fun _ _ h h' => tateTower_add h h')
      ⟨kum_evalAdd_zero ψ, fun _ => kum_evalAdd_zero ψ⟩ (fun k _ => actPS_mem ψ (a k) (hw k))
  funext m
  rw [actPS_X_pow hsum c m, Finset.sum_apply, Finset.sum_apply, kum_iter_sum]
  exact Finset.sum_congr rfl fun k _ => iter_actPS (a k) (hw k) c m

theorem actPS_add_right (ψ : DrinfeldData Fq K₀) (a : PowerSeries Fq) (x y : ℕ → Ω) :
    actPS Ω ψ a (x + y) = actPS Ω ψ a x + actPS Ω ψ a y := by
  funext m
  simp only [actPS, Pi.add_apply, kum_iter_add, mul_add, Finset.sum_add_distrib]

theorem coeff_mul_eq_sum_range (a b : PowerSeries Fq) {l m : ℕ} (hl : l ≤ m) :
    PowerSeries.coeff l (a * b) =
      ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff j a * PowerSeries.coeff l (PowerSeries.X ^ j * b) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show l + k + 1 = (l + 1) + k by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range k), add_zero]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
  · intro j _
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]

/-- `actPS` is multiplicative on towers. -/
theorem actPS_mul {ψ : DrinfeldData Fq K₀} (a b : PowerSeries Fq) {y : ℕ → Ω}
    (hy : y ∈ TateTower Ω ψ) : actPS Ω ψ (a * b) y = actPS Ω ψ a (actPS Ω ψ b y) := by
  funext m
  rw [show actPS Ω ψ a (actPS Ω ψ b y) m = ∑ j ∈ Finset.range (m + 1),
      algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) (PowerSeries.coeff j a)) *
        (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (actPS Ω ψ b y m) from rfl]
  simp only [iter_actPS b hy]
  simp only [actPS, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [Finset.mem_range] at hl
  rw [coeff_mul_eq_sum_range a b (show l ≤ m by omega), map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul]
  ring

/-- Evaluation of a composite of finitely supported additive polynomials is composition. -/
theorem evalAdd_addCompG_K {a b : ℕ → K₀} {A B : ℕ} (ha : ∀ i, A < i → a i = 0)
    (hb : ∀ i, B < i → b i = 0) (z : Ω) :
    evalAdd (Fintype.card Fq) (addCompG (Fintype.card Fq) a b) z =
      evalAdd (Fintype.card Fq) a (evalAdd (Fintype.card Fq) b z) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hcard⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP Ω (ringChar Fq) :=
    charP_of_injective_ringHom
      ((algebraMap (RatFunc Fq) Ω).comp (algebraMap Fq (RatFunc Fq))).injective _
  have hq0 : ∀ i, Fintype.card Fq ^ i ≠ 0 := fun i => pow_ne_zero _ Fintype.card_ne_zero
  have hsum : ∀ {c : ℕ → K₀} {M : ℕ}, (∀ i, M < i → c i = 0) → ∀ y : Ω,
      evalAdd (Fintype.card Fq) c y = ∑ i ∈ Finset.range (M + 1), algebraMap K₀ Ω (c i) * y ^ (Fintype.card Fq ^ i) := by
    intro c M hM y
    unfold evalAdd
    apply finsum_eq_sum_of_support_subset
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hi
    rw [hM i (by omega), map_zero, zero_mul]
  have hab : ∀ n, A + B < n → addCompG (Fintype.card Fq) a b n = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hiA : A < i
    · rw [ha i hiA, zero_mul]
    · rw [hb (n - i) (by omega), zero_pow (hq0 i), mul_zero]
  have hpow : ∀ (s : Finset ℕ) (g : ℕ → Ω) (i : ℕ),
      (∑ k ∈ s, g k) ^ (Fintype.card Fq ^ i) = ∑ k ∈ s, g k ^ (Fintype.card Fq ^ i) := by
    intro s g i
    rw [hcard, ← pow_mul, sum_pow_char_pow]
  set ι := algebraMap K₀ Ω
  set F : ℕ → ℕ → Ω := fun i k => ι (a i) * ι (b k) ^ (Fintype.card Fq ^ i) * z ^ (Fintype.card Fq ^ (i + k)) with hF
  rw [hsum hab, hsum ha, hsum hb]
  have hR : ∀ i, ι (a i) * (∑ k ∈ Finset.range (B + 1), ι (b k) * z ^ (Fintype.card Fq ^ k)) ^ (Fintype.card Fq ^ i) =
      ∑ k ∈ Finset.range (B + 1), F i k := by
    intro i
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_add, add_comm k i]
    simp only [hF]; ring
  have hL : ∀ n, ι (addCompG (Fintype.card Fq) a b n) * z ^ (Fintype.card Fq ^ n) =
      ∑ i ∈ Finset.range (n + 1), F i (n - i) := by
    intro n
    simp only [addCompG, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    simp only [hF]
    rw [show i + (n - i) = n by omega, map_mul, map_pow]
  simp only [hL, hR]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun x _ _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨n, i⟩ h1 h2
    simp only [Finset.mem_sigma, Finset.mem_range] at h1
    simp only [Finset.mem_product, Finset.mem_range]
    constructor
    · by_contra h; apply h2; simp only [hF, ha i (by omega), map_zero, zero_mul]
    · by_contra h
      apply h2; simp only [hF, hb (n - i) (by omega), map_zero, zero_pow (hq0 i), mul_zero, zero_mul]
  · rintro ⟨n, i⟩ h1 _ ⟨n', i'⟩ h1' _ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h1 h1'
    simp only [Prod.mk.injEq] at h
    have : n = n' := by omega
    subst this; rw [h.1]
  · rintro ⟨i, k⟩ h1 _
    simp only [Finset.mem_product, Finset.mem_range] at h1
    refine ⟨⟨i + k, i⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, ?_, ?_⟩
    · simpa using ‹F i k ≠ 0›
    · simp
  · rintro ⟨n, i⟩ _ _
    rfl

/-- **(M)** Endomorphisms commute with `ψ_T` on `Ω`. Route: the coefficient identity
`e ∘ ψ_T = ψ_T ∘ e` (`IsInterSeq`) evaluated at `z`; evaluation of `addCompG` is composition
(Frobenius additivity, finite supports, reindexing the double sum). -/
theorem endo_comm_psiT (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {e : ℕ → K₀}
    (he : IsMorphG ψ ψ e) (z : Ω) :
    evalAdd (Fintype.card Fq) e (evalAdd (Fintype.card Fq) ψ.phiCoeffsG z) =
      evalAdd (Fintype.card Fq) ψ.phiCoeffsG (evalAdd (Fintype.card Fq) e z) := by
  obtain ⟨N, hN⟩ := he.2.2.1
  have hφ : ∀ i, ψ.r < i → ψ.phiCoeffsG i = 0 := by
    intro i hi
    have hi0 : i ≠ 0 := by omega
    simp only [DrinfeldData.phiCoeffsG, hi0, ite_false]
    exact ψ.κ_supp i (Or.inr hi)
  rw [← evalAdd_addCompG_K hN hφ, he.2.2.2, evalAdd_addCompG_K hφ hN]

/-- An endomorphism (finite support) is additive and `𝔽_q`-linear on `Ω`. -/
theorem endo_eval_sum {e : ℕ → K₀} {N : ℕ} (hN : ∀ i, N < i → e i = 0) (z : Ω) :
    evalAdd (Fintype.card Fq) e z =
      ∑ i ∈ Finset.range (N + 1), algebraMap K₀ Ω (e i) * z ^ (Fintype.card Fq ^ i) := by
  unfold evalAdd
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  apply hi
  rw [hN i (by omega), map_zero, zero_mul]

theorem endo_eval_add {e : ℕ → K₀} {N : ℕ} (hN : ∀ i, N < i → e i = 0) (u v : Ω) :
    evalAdd (Fintype.card Fq) e (u + v) =
      evalAdd (Fintype.card Fq) e u + evalAdd (Fintype.card Fq) e v := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hcard⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP Ω (ringChar Fq) :=
    charP_of_injective_ringHom
      ((algebraMap (RatFunc Fq) Ω).comp (algebraMap Fq (RatFunc Fq))).injective _
  rw [endo_eval_sum (Ω := Ω) hN, endo_eval_sum (Ω := Ω) hN, endo_eval_sum (Ω := Ω) hN,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcard, ← pow_mul, add_pow_char_pow, mul_add]

theorem endo_eval_smul {e : ℕ → K₀} {N : ℕ} (hN : ∀ i, N < i → e i = 0) (a : Fq) (z : Ω) :
    evalAdd (Fintype.card Fq) e (algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) a) * z) =
      algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) a) * evalAdd (Fintype.card Fq) e z := by
  rw [endo_eval_sum (Ω := Ω) hN, endo_eval_sum (Ω := Ω) hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← map_pow, ← map_pow, FiniteField.pow_card_pow]
  ring

theorem endo_eval_sum_finset {e : ℕ → K₀} {N : ℕ} (hN : ∀ i, N < i → e i = 0) {ι : Type*}
    (s : Finset ι) (g : ι → Ω) :
    evalAdd (Fintype.card Fq) e (∑ i ∈ s, g i) = ∑ i ∈ s, evalAdd (Fintype.card Fq) e (g i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := endo_eval_add (Fq := Fq) (Ω := Ω) hN 0 0
    rw [add_zero] at h
    exact (left_eq_add.mp h).symm ▸ rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, endo_eval_add hN, ih]

theorem endo_iter_comm (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {e : ℕ → K₀}
    (he : IsMorphG ψ ψ e) (j : ℕ) (z : Ω) :
    evalAdd (Fintype.card Fq) e ((fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] z) =
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (evalAdd (Fintype.card Fq) e z) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', endo_comm_psiT ψ hs he, ih]

/-- The scalar action commutes with endomorphisms. -/
theorem actPS_comm_endo (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {e : ℕ → K₀}
    (he : IsMorphG ψ ψ e) (a : PowerSeries Fq) (x : ℕ → Ω) :
    actPS Ω ψ a (mapPoly (Fq := Fq) Ω e x) = mapPoly (Fq := Fq) Ω e (actPS Ω ψ a x) := by
  obtain ⟨N, hN⟩ := he.2.2.1
  funext m
  simp only [actPS, mapPoly, endo_eval_sum_finset hN, endo_eval_smul hN, endo_iter_comm ψ hs he]

/-- **(M)** The scalar `1 + T^c u` (`c > 0`) is an automorphism of `T_T ψ` commuting with all
endomorphisms over `K₀`, and it is the identity on the levels `< c`. Route: inverse
`actPS (1 + T^c u)⁻¹` (`actPS` multiplicative on towers); additivity of `ψ_T`; an endomorphism
`e` (`IsMorphG ψ ψ e`) satisfies `e(ψ_T z) = ψ_T(e z)` and `e(a z) = a e(z)` for `a ∈ 𝔽_q`, so
it commutes with every `∑ a_j ψ_T^j`; at level `m < c` only `j ≤ m < c` occurs and
`coeff j (1 + T^c u) = [j = 0]`. -/
theorem actPS_unit_isTowerAut (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {c : ℕ} (hc : 0 < c)
    (u : PowerSeries Fq) :
    IsTowerAut Ω ψ (actPS Ω ψ (1 + PowerSeries.X ^ c * u)) ∧
      ∀ y ∈ TateTower Ω ψ, ∀ m < c, actPS Ω ψ (1 + PowerSeries.X ^ c * u) y m = y m := by
  set g := 1 + PowerSeries.X ^ c * u with hg
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := by
    rw [hg, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hc.ne']
    simp
  have hinv : ∀ y ∈ TateTower Ω ψ, actPS Ω ψ g (actPS Ω ψ g⁻¹ y) = y := fun y hy => by
    rw [← actPS_mul _ _ hy, PowerSeries.mul_inv_cancel g hg0, actPS_one]
  have hinv' : ∀ y ∈ TateTower Ω ψ, actPS Ω ψ g⁻¹ (actPS Ω ψ g y) = y := fun y hy => by
    rw [← actPS_mul _ _ hy, PowerSeries.inv_mul_cancel g hg0, actPS_one]
  refine ⟨⟨⟨fun y hy => actPS_mem ψ g hy, fun x hx y hy hxy => ?_, fun y hy => ?_⟩,
    fun x _ y _ => actPS_add_right ψ g x y, fun e he x _ => actPS_comm_endo ψ hs he g x⟩, ?_⟩
  · rw [← hinv' x hx, ← hinv' y hy]
    exact congrArg _ hxy
  · exact ⟨_, actPS_mem ψ _ hy, hinv y hy⟩
  · intro y _ m hm
    rw [hg, actPS_add_left, actPS_one, Pi.add_apply, add_eq_left]
    simp only [actPS]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    simp

/-! ### Scalars from Pink, spanning, assembly -/

/-- **(S, from `H_Pink`)** For some `c₁`, every scalar `1 + T^{c₁} u` is realized by a Galois
automorphism. -/
theorem kummer_scalars (hP : H_Pink.{w} Fq) (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀]
    (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (hEnd : ∀ e : ℕ → AlgebraicClosure K₀,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀))) :
    ∃ c₁ : ℕ, ∀ u : PowerSeries Fq, ∃ γ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
      ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ,
        (fun c => γ (z c)) = actPS (AlgebraicClosure K₀) ψ (1 + PowerSeries.X ^ c₁ * u) z := by
  obtain ⟨b, hb⟩ := hP K₀ hfg ψ hs hEnd
  refine ⟨b + 1, fun u => ?_⟩
  obtain ⟨hg, hfix⟩ := actPS_unit_isTowerAut (Ω := AlgebraicClosure K₀) ψ hs
    (Nat.succ_pos b) u
  obtain ⟨σ, hσ⟩ := hb _ hg (fun y hy m hm => hfix y hy m (by omega))
  exact ⟨σ, fun z hz => (hσ z hz).symm⟩

/- The sorried statement `kummer_span` (the spanning part of Lemma `kum`) that stood here is
proved as `kummer_span_proof` in `Drinfeld/PhaseCKummerSpan.lean`; the assembly
`kummer_of_parts` moved there (opus-wire, 2026-12-24). Original route:
**(L) The spanning part of Lemma `kum`.** `W = c(ker ρ)` contains finitely many elements
`w_k` whose `𝔽_q⟦T⟧`-span contains `T^{c₀}(T_T ψ)^d`, i.e. `W` spans `V_ψ^d` over `K_T`.
Route (preprint, proof of Lemma `kum`, first three paragraphs): the `K_T`-span of `W` is stable
under `End_{E_T}(V_ψ)` (`H_Pink`: `1 + t^b X` in the image of `Γ`, `cocyc_conj`); a proper span
gives a nonzero row `(a_i)` over `R ⊗ O` with `∑ a_i w_i = 0` on `W`; with a central
`g₀ = 1 + t^b`, `y_m = ψ_{T^b}(∑ a_{im}(x_{im})) - ζ_m ∈ K₀` and
`ψ_{T^m}(y_m) = ψ_{T^b}(∑ a_{im}(α_i))`; bounded poles on a normal projective model of `K₀`
(Riemann-Roch finiteness, Hartshorne III.5) give `y_{m'} = y_{m''}`, so `a_{i,m''} = T^{m''-m'}
a_{i,m'}` by `hα`, contradicting a finite `t`-adic order. -/

end

end DenisAxSchanuel
