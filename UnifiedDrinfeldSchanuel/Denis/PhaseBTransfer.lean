module

public import UnifiedDrinfeldSchanuel.Transfer.SecondAssertion
public import UnifiedDrinfeldSchanuel.Denis.PhaseBTri

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# The second assertion of `thm:transfer` for Carlitz families (helpers for PB-T1, PB-T2)

Reviewer's route (goals/denis-ax-schanuel/reviews/phaseA2B-statements.md): PB-T1/T2 follow from
`theoremA2_arithmetic_proof` / `theoremA2_relative_proof` applied to the whole family, with the
collection `𝒟` of all nonzero `k_ρ`-linear forms `∑_{i ∈ R, r_i = ρ} v_i X_i` in the retained
arguments (`linForm`). Their coefficients lie in the finite extension `k_S` of `k`,
`S = ∏_i r_i` (`carlitzKr_mono`, `carlitzKr_finiteDimensional`); they are polynomials, hence
entire; `D(ξ) ≠ 0` is the block independence `hR` of the `ξ_i`; and at a numerical point `u`,
`D(u) ≠ 0` for all `D` is the block independence of the `u_i` over `k_ρ ⊆ M` (every element of
`k_ρ ⊆ M` comes from `k_ρ ⊆ C` through `ι`, by counting the roots of `X^{q^ρ} - X`,
`carlitzKr_pullback`), so `hnum` gives the numerical hypothesis (`numColHyp_linForm`).
-/

namespace DenisAxSchanuel

open scoped RatFunc

universe u

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### The fields `k_ρ` -/

section Kr

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

private lemma pow_pow_eq_self {x : C} {N : ℕ} (hx : x ^ N = x) (t : ℕ) : x ^ (N ^ t) = x := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_mul, ih, hx]

theorem carlitzKr_mono {ρ S : ℕ} (h : ρ ∣ S) : carlitzKr Fq C ρ ≤ carlitzKr Fq C S := by
  obtain ⟨t, rfl⟩ := h
  unfold carlitzKr
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  apply IntermediateField.subset_adjoin
  simp only [Set.mem_setOf_eq] at hx ⊢
  rw [pow_mul]
  exact pow_pow_eq_self hx t

theorem one_lt_card_pow {S : ℕ} (hS : 0 < S) : 1 < Fintype.card Fq ^ S :=
  lt_of_lt_of_le Fintype.one_lt_card (Nat.le_self_pow hS.ne' _)

theorem carlitzKr_finiteDimensional {S : ℕ} (hS : 0 < S) :
    FiniteDimensional (RatFunc Fq) (carlitzKr Fq C S) := by
  classical
  have hN : 1 < Fintype.card Fq ^ S := one_lt_card_pow hS
  have hP : (Polynomial.X ^ (Fintype.card Fq ^ S) - Polynomial.X : Polynomial C) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hN
  have hsub : {x : C | x ^ (Fintype.card Fq ^ S) = x} ⊆
      ((Polynomial.X ^ (Fintype.card Fq ^ S) - Polynomial.X : Polynomial C).roots.toFinset :
        Set C) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP,
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hx.out, sub_self]
  haveI : Finite {x : C | x ^ (Fintype.card Fq ^ S) = x} :=
    (Set.Finite.subset (Finset.finite_toSet _) hsub).to_subtype
  unfold carlitzKr
  apply IntermediateField.finiteDimensional_adjoin
  intro x hx
  apply IsAlgebraic.isIntegral
  refine ⟨Polynomial.X ^ (Fintype.card Fq ^ S) - Polynomial.X, Polynomial.X_pow_sub_X_ne_zero hN,
    ?_⟩
  simp only [map_sub, map_pow, Polynomial.aeval_X]
  rw [hx.out, sub_self]

theorem carlitzKr_isAlgebraic {ρ : ℕ} (hρ : 0 < ρ) {x : C} (hx : x ∈ carlitzKr Fq C ρ) :
    IsAlgebraic (RatFunc Fq) x := by
  haveI := carlitzKr_finiteDimensional (Fq := Fq) (C := C) hρ
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : carlitzKr Fq C ρ)).algHom
    (carlitzKr Fq C ρ).val

/-- `k_ρ` is carried into `k_ρ` by a `k`-algebra map. -/
theorem carlitzKr_map {D : Type*} [Field D] [Algebra (RatFunc Fq) D] (f : C →ₐ[RatFunc Fq] D)
    {ρ : ℕ} {x : C} (hx : x ∈ carlitzKr Fq C ρ) : f x ∈ carlitzKr Fq D ρ := by
  have hmem : f x ∈ (carlitzKr Fq C ρ).map f := ⟨x, hx, rfl⟩
  unfold carlitzKr at hmem ⊢
  rw [IntermediateField.adjoin_map] at hmem
  refine (IntermediateField.adjoin_le_iff.mpr ?_) hmem
  rintro _ ⟨y, hy, rfl⟩
  apply IntermediateField.subset_adjoin
  simp only [Set.mem_setOf_eq] at hy ⊢
  rw [← map_pow, hy]

end Kr

section Pullback

private lemma charP_of_algebra (C : Type*) [Field C] [Algebra (RatFunc Fq) C] :
    CharP C (ringChar Fq) :=
  have : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) C) (ringChar Fq)).mp this

private lemma ringChar_dvd_card_pow {ρ : ℕ} (hρ : 0 < ρ) :
    ringChar Fq ∣ Fintype.card Fq ^ ρ := by
  have h1 : ringChar Fq ∣ Fintype.card Fq :=
    (CharP.cast_eq_zero_iff Fq (ringChar Fq) _).mp (FiniteField.cast_card_eq_zero Fq)
  exact dvd_pow h1 hρ.ne'

/-- Every element of `k_ρ ⊆ M` is the image under `ι` of an element of `k_ρ ⊆ C`
(`C` algebraically closed: `X^{q^ρ} - X` has `q^ρ` roots in `C` and at most `q^ρ` in `M`). -/
theorem carlitzKr_pullback {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {M : Type*} [Field M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) {ρ : ℕ} (hρ : 0 < ρ) {y : M}
    (hy : y ∈ carlitzKr Fq M ρ) :
    ∃ x : C, ∃ hx : x ∈ carlitzKr Fq C ρ,
      ι ⟨x, mem_algebraicClosure_iff.2 (carlitzKr_isAlgebraic hρ hx)⟩ = y := by
  classical
  set N := Fintype.card Fq ^ ρ with hNdef
  have hN : 1 < N := one_lt_card_pow hρ
  have hle : carlitzKr Fq C ρ ≤ algebraicClosure (RatFunc Fq) C := fun x hx =>
    mem_algebraicClosure_iff.2 (carlitzKr_isAlgebraic hρ hx)
  let ψ : carlitzKr Fq C ρ →ₐ[RatFunc Fq] M := ι.comp (IntermediateField.inclusion hle)
  suffices hsub : carlitzKr Fq M ρ ≤ ψ.fieldRange by
    obtain ⟨x, hx⟩ := hsub hy
    exact ⟨x.1, x.2, hx⟩
  show IntermediateField.adjoin (RatFunc Fq) {x : M | x ^ N = x} ≤ ψ.fieldRange
  rw [IntermediateField.adjoin_le_iff]
  intro z hz
  haveI := charP_of_algebra (Fq := Fq) C
  haveI := charP_of_algebra (Fq := Fq) M
  set PC : Polynomial C := Polynomial.X ^ N - Polynomial.X with hPCdef
  set PM : Polynomial M := Polynomial.X ^ N - Polynomial.X with hPMdef
  have hPC : PC ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hN
  have hPM : PM ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hN
  have hmemC : ∀ x : C, x ∈ PC.roots.toFinset ↔ x ^ N = x := by
    intro x
    simp [PC, Polynomial.mem_roots hPC, sub_eq_zero]
  have hmemM : ∀ x : M, x ∈ PM.roots.toFinset ↔ x ^ N = x := by
    intro x
    simp [PM, Polynomial.mem_roots hPM, sub_eq_zero]
  have hcardC : PC.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots
      (galois_poly_separable (ringChar Fq) N (ringChar_dvd_card_pow hρ))),
      IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_X hN]
  have hcardM : PM.roots.toFinset.card ≤ N :=
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_X_pow_sub_X hN).le)
  let g : C → M := fun x => if hx : x ^ N = x then
    ψ (⟨x, IntermediateField.subset_adjoin (RatFunc Fq) _ hx⟩ : carlitzKr Fq C ρ) else 0
  have hg_root : ∀ x, x ^ N = x → g x ^ N = g x := by
    intro x hx
    simp only [g, dif_pos hx]
    rw [← map_pow]
    congr 1
    exact Subtype.ext hx
  have hg_inj : Set.InjOn g PC.roots.toFinset := by
    intro x hx x' hx' h
    have hx1 := (hmemC x).1 hx
    have hx1' := (hmemC x').1 hx'
    simp only [g, dif_pos hx1, dif_pos hx1'] at h
    exact congrArg Subtype.val (ψ.injective h)
  have himg : PC.roots.toFinset.image g = PM.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact (hmemM _).2 (hg_root x ((hmemC x).1 hx))
    · rw [Finset.card_image_of_injOn hg_inj, hcardC]
      exact hcardM
  have hz' : z ∈ PM.roots.toFinset := (hmemM z).2 hz
  rw [← himg] at hz'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz'
  have hx1 := (hmemC x).1 hx
  simp only [g, dif_pos hx1]
  exact ⟨_, rfl⟩

end Pullback

/-! ### The collection `𝒟` of linear forms -/

section LinForm

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}

variable (Fq C) in
/-- Index type of `𝒟`: a rank `ρ` and a nonzero vector `v` over `k_ρ` on the retained indices of
rank `ρ`. -/
def LinIdx (r : Fin n → ℕ) (R : Finset (Fin n)) : Type _ :=
  Σ ρ : ℕ, {v : {i : R // r i.1 = ρ} → carlitzKr Fq C ρ // v ≠ 0}

variable {r : Fin n → ℕ} {R : Finset (Fin n)}

/-- The linear form `∑_{i ∈ R, r_i = ρ} v_i X_i`. -/
noncomputable def linForm (j : LinIdx Fq C r R) : MvPowerSeries (Fin n) C :=
  ∑ i : {i : R // r i.1 = j.1}, MvPowerSeries.C (j.2.1 i : C) * MvPowerSeries.X i.1.1

/-- The support of `linForm j`. -/
noncomputable def linSupp (j : LinIdx Fq C r R) : Finset (Fin n →₀ ℕ) :=
  Finset.univ.image fun i : {i : R // r i.1 = j.1} => Finsupp.single i.1.1 1

theorem linSupp_inj (j : LinIdx Fq C r R) :
    Function.Injective fun i : {i : R // r i.1 = j.1} => Finsupp.single i.1.1 1 := by
  intro a b h
  have h1 := (Finsupp.single_left_inj one_ne_zero).mp h
  exact Subtype.ext (Subtype.ext h1)

open Classical in
theorem coeff_linForm (j : LinIdx Fq C r R) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m (linForm j) =
      ∑ i : {i : R // r i.1 = j.1}, if m = Finsupp.single i.1.1 1 then (j.2.1 i : C) else 0 := by
  unfold linForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs <;> simp

theorem coeff_linForm_single (j : LinIdx Fq C r R) (i : {i : R // r i.1 = j.1}) :
    MvPowerSeries.coeff (Finsupp.single i.1.1 1) (linForm j) = (j.2.1 i : C) := by
  classical
  rw [coeff_linForm, Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (linSupp_inj j h).symm
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem coeff_linForm_of_not_mem (j : LinIdx Fq C r R) (m : Fin n →₀ ℕ) (hm : m ∉ linSupp j) :
    MvPowerSeries.coeff m (linForm j) = 0 := by
  classical
  rw [coeff_linForm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  rintro rfl
  exact hm (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem linIdx_rank_pos (hr : ∀ i, 0 < r i) (j : LinIdx Fq C r R) : 0 < j.1 := by
  by_contra h
  apply j.2.2
  funext i
  exfalso
  have := hr i.1.1
  rw [i.2] at this
  exact h this

theorem finiteCoeffs_linForm (hr : ∀ i, 0 < r i) :
    FiniteCoeffs Fq (fun j : LinIdx Fq C r R => linForm j) := by
  classical
  refine ⟨carlitzKr Fq C (∏ i, r i),
    carlitzKr_finiteDimensional (Finset.prod_pos fun i _ => hr i), fun j m => ?_⟩
  rw [coeff_linForm]
  refine IntermediateField.sum_mem _ (fun i _ => ?_)
  split_ifs
  · have hdvd : j.1 ∣ ∏ i, r i := by
      rw [← i.2]
      exact Finset.dvd_prod_of_mem r (Finset.mem_univ _)
    exact carlitzKr_mono hdvd (j.2.1 i).2
  · exact zero_mem _

theorem isRestricted_of_finite_supp {σ R : Type*} [NormedRing R] (c : σ → ℝ)
    (f : MvPowerSeries σ R) (s : Finset (σ →₀ ℕ))
    (hs : ∀ t ∉ s, MvPowerSeries.coeff t f = 0) : MvPowerSeries.IsRestricted c f := by
  refine tendsto_nhds_of_eventually_eq ?_
  rw [Filter.eventually_cofinite]
  refine (s.finite_toSet).subset ?_
  intro t ht
  by_contra h
  exact ht (by simp [hs t h])

theorem algEmb_of_isAlgebraic {M : Type*} [Field M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) {x : C}
    (hx : IsAlgebraic (RatFunc Fq) x) :
    algEmb ι x = ι ⟨x, mem_algebraicClosure_iff.2 hx⟩ := by
  unfold algEmb
  rw [dif_pos hx]

theorem algEmb_zero {M : Type*} [Field M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) : algEmb ι (0 : C) = 0 := by
  rw [algEmb_of_isAlgebraic ι isAlgebraic_zero]
  exact map_zero ι

theorem algEmb_algebraMap {M : Type*} [Field M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (y : RatFunc Fq) :
    algEmb ι (algebraMap (RatFunc Fq) C y) = algebraMap (RatFunc Fq) M y := by
  rw [algEmb_of_isAlgebraic ι (isAlgebraic_algebraMap y)]
  exact ι.commutes y

theorem algEntire_linForm {C : Type u} [Field C] [Algebra (RatFunc Fq) C]
    {r : Fin n → ℕ} {R : Finset (Fin n)} (j : LinIdx Fq C r R) :
    AlgEntire.{u, u} Fq (linForm j) := by
  intro M _ _ _ ι ρ _
  apply isRestricted_of_finite_supp _ _ (linSupp j)
  intro t ht
  show algEmb ι (MvPowerSeries.coeff t (linForm j)) = 0
  rw [coeff_linForm_of_not_mem j t ht, algEmb_zero]

theorem evalEntire_linForm {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (j : LinIdx Fq C r R) (hρ : 0 < j.1)
    (u : Fin n → M) :
    evalEntire ι (linForm j) u = ∑ i : {i : R // r i.1 = j.1},
      ι ⟨(j.2.1 i : C), mem_algebraicClosure_iff.2 (carlitzKr_isAlgebraic hρ (j.2.1 i).2)⟩ *
        u i.1.1 := by
  classical
  unfold evalEntire
  rw [tsum_eq_sum (s := linSupp j) (fun t ht => by
    rw [coeff_linForm_of_not_mem j t ht, algEmb_zero, zero_mul])]
  rw [linSupp, Finset.sum_image (fun a _ b _ h => linSupp_inj j h)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_linForm_single, algEmb_of_isAlgebraic _ (carlitzKr_isAlgebraic hρ (j.2.1 i).2)]
  congr 1
  rw [Finset.prod_eq_single i.1.1]
  · simp
  · intro b _ hb
    rw [Finsupp.single_eq_of_ne hb, pow_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end LinForm

/-! ### The numerical hypothesis -/

section NumCol

theorem funCoeffF_eq_algebraMap {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (r : ℕ)
    (hr : 0 < r) (b m : ℕ) :
    (carlitzRankDataF (Fq := Fq) (C := C) r hr).funCoeff b m =
      algebraMap (RatFunc Fq) C ((carlitzRankDataF (Fq := Fq) (C := RatFunc Fq) r hr).funCoeff b m) := by
  unfold DrinfeldData.funCoeff
  rw [expCoeffF_map (Algebra.ofId (RatFunc Fq) C), map_mul, map_pow, map_inv₀,
    ← theta_map (Algebra.ofId (RatFunc Fq) C)]
  rfl

private lemma indep_map_embedding {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (g : ι ↪ κ) (f : κ → A) (s : Finset ι)
    (hs : AlgebraicIndependent R (fun j : s => f (g j))) :
    AlgebraicIndependent R (fun j : s.map g => f j) := by
  classical
  let h : (s.map g) → s := fun j =>
    ⟨(Finset.mem_map.mp j.2).choose, (Finset.mem_map.mp j.2).choose_spec.1⟩
  have hgh : ∀ j, g (h j) = j := fun j => (Finset.mem_map.mp j.2).choose_spec.2
  have hinj : Function.Injective h := fun a b hab =>
    Subtype.ext (by rw [← hgh a, ← hgh b, hab])
  have := hs.comp h hinj
  convert this using 1
  funext j
  simp only [Function.comp_apply, hgh]

/-- The numerical column of a Carlitz family is the Hasse derivative of `G = σ f`. -/
theorem numCol_carlitz_eq {C : Type u} [Field C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankDataF (Fq := Fq) (C := C) (r i) (hr i))
    {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (u : Fin F.n → M) (i : Fin F.n)
    (a : Fin (F.l i)) :
    F.numCol ι u ⟨i, (a, ⟨0, (F.φ i).r_pos⟩)⟩ =
      hasseT a.1 ((carlitzRankData (Fq := Fq) (K := M) (r i) (hr i)).Gcol (u i)
        ⟨0, Nat.one_pos⟩) := by
  ext b
  simp only [Family.numCol, PowerSeries.coeff_mk, coeff_hasseT, DrinfeldData.Gcol, coeffPow,
    DrinfeldData.fSeries]
  rw [hφ i]
  congr 3
  funext m
  rw [funCoeffF_eq_algebraMap, algEmb_algebraMap, carlitzRankData_eq_F]
  exact (funCoeffF_eq_algebraMap (C := M) _ _ _ _).symm

/-- The numerical hypothesis of `theoremA2_*` for the collection of linear forms, from the
numerical functional degree of the retained entries. -/
theorem numColHyp_linForm {C : Type u} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankDataF (Fq := Fq) (C := C) (r i) (hr i))
    (R : Finset (Fin F.n)) (d : ℕ)
    (hnum : ∀ (M : Type u) [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]
      (u : R → M),
      (∀ ρ : ℕ, LinearIndependent (carlitzKr Fq M ρ) (fun i : {i : R // r i.1 = ρ} => u i.1)) →
      ∃ s : Finset (Σ i : R, Fin (F.l i.1)), s.card = d ∧
        AlgebraicIndependent (RatFunc M) (fun j : s =>
          (HahnSeries.ofPowerSeries ℤ M (hasseT j.1.2.1
            ((carlitzRankData (Fq := Fq) (K := M) (r j.1.1.1) (hr j.1.1.1)).Gcol (u j.1.1)
              ⟨0, Nat.one_pos⟩)) : LaurentSeries M))) :
    F.NumColHyp.{u, u} Fq (fun j : LinIdx Fq C r R => linForm j) d := by
  classical
  intro M _ _ _ ι u hu
  have hli : ∀ ρ, LinearIndependent (carlitzKr Fq M ρ)
      (fun i : {i : R // r i.1 = ρ} => u i.1.1) := by
    intro ρ
    rw [Fintype.linearIndependent_iff]
    intro g hg i0
    by_contra hne
    have hρ : 0 < ρ := i0.2 ▸ hr i0.1.1
    choose κ hκ hικ using fun i => carlitzKr_pullback ι hρ (g i).2
    let v : {i : R // r i.1 = ρ} → carlitzKr Fq C ρ := fun i => ⟨κ i, hκ i⟩
    have hv : v ≠ 0 := by
      intro h
      apply hne
      have h0 : κ i0 = 0 := congrArg (fun f => (f i0 : C)) h
      apply Subtype.ext
      rw [← hικ i0]
      simp only [h0]
      exact map_zero ι
    apply hu ⟨ρ, v, hv⟩
    rw [evalEntire_linForm ι ⟨ρ, v, hv⟩ hρ u]
    have hsum : ∑ i, (g i : M) * u i.1.1 = 0 := by
      rw [← hg]
      rfl
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hικ i]
  obtain ⟨s, hs, hind⟩ := hnum M (fun i : R => u i.1) hli
  let g : (Σ i : R, Fin (F.l i.1)) → F.FunIdx :=
    fun x => ⟨x.1.1, (x.2, ⟨0, (F.φ x.1.1).r_pos⟩)⟩
  have hg : Function.Injective g := by
    rintro ⟨xi, xa⟩ ⟨yi, ya⟩ h
    have h1 : xi.1 = yi.1 := congrArg Sigma.fst h
    have h2 : xi = yi := Subtype.ext h1
    subst h2
    simp only [g, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
    rw [h.1]
  refine ⟨s.map ⟨g, hg⟩, (Finset.card_map _).trans hs, ?_⟩
  refine indep_map_embedding ⟨g, hg⟩
    (fun j => (HahnSeries.ofPowerSeries ℤ M (F.numCol ι u j) : LaurentSeries M)) s ?_
  have heq : (fun j : s => (HahnSeries.ofPowerSeries ℤ M (F.numCol ι u (g j.1)) :
      LaurentSeries M)) = (fun j : s => (HahnSeries.ofPowerSeries ℤ M (hasseT j.1.2.1
        ((carlitzRankData (Fq := Fq) (K := M) (r j.1.1.1) (hr j.1.1.1)).Gcol (u j.1.1.1)
          ⟨0, Nat.one_pos⟩)) : LaurentSeries M)) := by
    funext j
    exact congrArg (HahnSeries.ofPowerSeries ℤ M)
      (numCol_carlitz_eq F r hr hφ ι u j.1.1.1 j.1.2)
  exact heq ▸ hind

end NumCol

/-! ### `D(ξ) ≠ 0` -/

section DXi

theorem addX_inputCoeff {C : Type*} [Field C] {n : ℕ} (Q : ℕ) (i : Fin n) :
    addX Q (DrinfeldData.inputCoeff : ℕ → C) i = MvPowerSeries.X i := by
  classical
  ext m
  rw [MvPowerSeries.coeff_X]
  show (if h : ∃ k, m = Finsupp.single i (Q ^ k) then DrinfeldData.inputCoeff (Nat.find h)
    else 0) = _
  by_cases hm : m = Finsupp.single i 1
  · have hex : ∃ k, m = Finsupp.single i (Q ^ k) := ⟨0, by simpa using hm⟩
    rw [dif_pos hex, if_pos hm]
    have : Nat.find hex = 0 := (Nat.find_eq_zero hex).mpr (by simpa using hm)
    simp [this, DrinfeldData.inputCoeff]
  · rw [if_neg hm]
    split_ifs with hex
    · have : Nat.find hex ≠ 0 := by
        intro h0
        have := Nat.find_spec hex
        rw [h0] at this
        exact hm (by simpa using this)
      simp [this, DrinfeldData.inputCoeff]
    · rfl

theorem addConst_inputCoeff {K : Type*} [NormedField K] (Q : ℕ) (c : K) :
    addConst Q DrinfeldData.inputCoeff c = c := by
  unfold addConst
  rw [tsum_eq_single 0]
  · simp [DrinfeldData.inputCoeff]
  · intro b hb
    simp [DrinfeldData.inputCoeff, hb]

private lemma algebraMap_C_S {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] (x : C) :
    algebraMap C (F.S 𝔭) x = Ideal.Quotient.mk 𝔭 (MvPowerSeries.C x) := by
  rfl

theorem obs_inl_eq {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)
    (ev : ℕ → (ℕ → C) → Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (i : Fin F.n) :
    F.obs ev 𝔭 ⟨i, Sum.inl ()⟩ = algebraMap (F.S 𝔭) (F.L 𝔭) (Ideal.Quotient.mk 𝔭
      (MvPowerSeries.C (ev (F.φ i).Q0 DrinfeldData.inputCoeff i) + MvPowerSeries.X i)) := by
  show F.addVal ev 𝔭 (F.φ i).Q0 DrinfeldData.inputCoeff i = _
  unfold Family.addVal
  rw [addX_inputCoeff, algebraMap_C_S]
  simp only [map_add]

theorem linear_val_ne_zero {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)
    (ev : ℕ → (ℕ → C) → Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (r : Fin F.n → ℕ) (R : Finset (Fin F.n))
    (hR : ∀ ρ : ℕ, LinearIndependent (carlitzKr Fq (F.L 𝔭) ρ)
      (fun i : {i : R // r i.1 = ρ} => F.obs ev 𝔭 ⟨i.1.1, Sum.inl ()⟩))
    (j : LinIdx Fq C r R) :
    algebraMap (F.S 𝔭) (F.L 𝔭) (Ideal.Quotient.mk 𝔭 (∑ i : {i : R // r i.1 = j.1},
      MvPowerSeries.C (j.2.1 i : C) * (MvPowerSeries.C (ev (F.φ i.1.1).Q0
        DrinfeldData.inputCoeff i.1.1) + MvPowerSeries.X i.1.1))) ≠ 0 := by
  intro h0
  have hmem : ∀ i : {i : R // r i.1 = j.1},
      algebraMap C (F.L 𝔭) (j.2.1 i : C) ∈ carlitzKr Fq (F.L 𝔭) j.1 := fun i =>
    carlitzKr_map (IsScalarTower.toAlgHom (RatFunc Fq) C (F.L 𝔭)) (j.2.1 i).2
  have hsum : ∑ i : {i : R // r i.1 = j.1},
      (⟨_, hmem i⟩ : carlitzKr Fq (F.L 𝔭) j.1) • F.obs ev 𝔭 ⟨i.1.1, Sum.inl ()⟩ = 0 := by
    rw [← h0, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, obs_inl_eq, ← algebraMap_C_S,
      ← IsScalarTower.algebraMap_apply C (F.S 𝔭) (F.L 𝔭)]
    rfl
  apply j.2.2
  funext i
  have h1 := (Fintype.linearIndependent_iff.mp (hR j.1)) _ hsum i
  apply Subtype.ext
  have h' : algebraMap C (F.L 𝔭) (j.2.1 i : C) = 0 := congrArg Subtype.val h1
  exact (map_eq_zero_iff _ (algebraMap C (F.L 𝔭)).injective).mp h'

private lemma prod_single_choose {K : Type*} [Field K] {n : ℕ} (c : Fin n → K) (a : Fin n)
    (β : Fin n →₀ ℕ) :
    ∏ i', ((((Finsupp.single a 1 : Fin n →₀ ℕ) i').choose (β i') : ℕ) : K) *
        c i' ^ ((Finsupp.single a 1 : Fin n →₀ ℕ) i' - β i') =
      MvPowerSeries.coeff β (MvPowerSeries.C (c a) + MvPowerSeries.X a) := by
  classical
  rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
  by_cases hle : ∀ i', β i' ≤ (Finsupp.single a 1 : Fin n →₀ ℕ) i'
  · have hβa : β a ≤ 1 := by simpa using hle a
    have hoth : ∀ i', i' ≠ a → β i' = 0 := fun i' h => by
      have := hle i'
      rw [Finsupp.single_eq_of_ne h] at this
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hβa with h0 | h1
    · have hβ : β = 0 := by
        ext i'
        by_cases h : i' = a
        · subst h; simpa using h0
        · simpa using hoth i' h
      subst hβ
      rw [if_pos rfl, if_neg (by
        intro h
        have := congrArg (fun f => f a) h
        simp at this)]
      rw [Finset.prod_eq_single a]
      · simp
      · intro b _ hb
        simp [Finsupp.single_eq_of_ne hb]
      · simp
    · have hβ : β = Finsupp.single a 1 := by
        ext i'
        by_cases h : i' = a
        · subst h; simpa using h1
        · rw [hoth i' h, Finsupp.single_eq_of_ne h]
      subst hβ
      rw [if_pos rfl, if_neg (by
        intro h
        have := congrArg (fun f => f a) h
        simp at this)]
      simp
  · push_neg at hle
    obtain ⟨i', hi'⟩ := hle
    rw [Finset.prod_eq_zero (Finset.mem_univ i') (by rw [Nat.choose_eq_zero_of_lt hi']; simp)]
    have hne0 : β ≠ 0 := by
      intro h
      rw [h] at hi'
      simp at hi'
    have hne1 : β ≠ Finsupp.single a 1 := by
      intro h
      rw [h] at hi'
      exact lt_irrefl _ hi'
    rw [if_neg hne0, if_neg hne1, add_zero]

theorem shiftSeries_linForm {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] {n : ℕ}
    {r : Fin n → ℕ} {R : Finset (Fin n)} (c : Fin n → K) (j : LinIdx Fq K r R) :
    shiftSeries c (linForm j) = ∑ i : {i : R // r i.1 = j.1},
      MvPowerSeries.C (j.2.1 i : K) * (MvPowerSeries.C (c i.1.1) + MvPowerSeries.X i.1.1) := by
  classical
  ext β
  show ∑' m : Fin n →₀ ℕ, MvPowerSeries.coeff m (linForm j) *
      ∏ i, (((m i).choose (β i) : ℕ) : K) * c i ^ (m i - β i) = _
  rw [tsum_eq_sum (s := linSupp j) (fun t ht => by rw [coeff_linForm_of_not_mem j t ht, zero_mul])]
  rw [linSupp, Finset.sum_image (fun a _ b _ h => linSupp_inj j h), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_linForm_single, MvPowerSeries.coeff_C_mul, prod_single_choose]

end DXi

end DenisAxSchanuel
