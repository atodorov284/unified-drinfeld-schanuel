module

public import UnifiedDrinfeldSchanuel.Defs
public import UnifiedDrinfeldSchanuel.Bridge.Basic
public import UnifiedDrinfeldSchanuel.Foundations.DefsA2
public import UnifiedDrinfeldSchanuel.Foundations.DefsB
@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

/-!
# Identification of the definitions, families

Transport between the definitions of Drinfeld modules, families and observations in `Defs.lean`
and those of the development, used for `Results/Families.lean` and
`Results/FamiliesSupport.lean`.
-/

open scoped RatFunc

universe u v

namespace UnifiedDrinfeldSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The lab copy of a release `DrinfeldData` (same fields). -/
abbrev DrinfeldData.toLab {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) : DenisAxSchanuel.DrinfeldData Fq C :=
  ⟨φ.s, φ.s_pos, φ.r, φ.r_pos, φ.κ, φ.κ_alg, φ.κ_top, φ.κ_supp⟩

/-- The lab copy of a release `Family` (same fields, modules transported by `toLab`). -/
abbrev Family.toLab {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C) :
    DenisAxSchanuel.Family Fq C :=
  ⟨F.n, fun i => (F.φ i).toLab, F.l, F.l_pos⟩

end UnifiedDrinfeldSchanuel

namespace DenisAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The release copy of a lab `DrinfeldData`. -/
abbrev DrinfeldData.toRelease {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) : UnifiedDrinfeldSchanuel.DrinfeldData Fq C :=
  ⟨φ.s, φ.s_pos, φ.r, φ.r_pos, φ.κ, φ.κ_alg, φ.κ_top, φ.κ_supp⟩

/-- The release copy of a lab `Family`. -/
abbrev Family.toRelease {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C) :
    UnifiedDrinfeldSchanuel.Family Fq C :=
  ⟨F.n, fun i => (F.φ i).toRelease, F.l, F.l_pos⟩

section Structures

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

@[simp] theorem DrinfeldData.toLab_toRelease (φ : DrinfeldData Fq C) :
    φ.toRelease.toLab = φ := rfl

@[simp] theorem DrinfeldData.toRelease_toLab (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) :
    φ.toLab.toRelease = φ := rfl

@[simp] theorem Family.toLab_toRelease (F : Family Fq C) : F.toRelease.toLab = F := rfl

@[simp] theorem Family.toRelease_toLab (F : UnifiedDrinfeldSchanuel.Family Fq C) :
    F.toLab.toRelease = F := rfl

/-- `toLab` is injective on Drinfeld data. -/
theorem release_drinfeldData_toLab_injective :
    Function.Injective (UnifiedDrinfeldSchanuel.DrinfeldData.toLab (Fq := Fq) (C := C)) :=
  fun φ ψ h => by rw [← DrinfeldData.toRelease_toLab φ, h, DrinfeldData.toRelease_toLab]

@[simp] theorem release_family_toLab_n (F : UnifiedDrinfeldSchanuel.Family Fq C) :
    F.toLab.n = F.n := rfl

@[simp] theorem release_family_toLab_φ (F : UnifiedDrinfeldSchanuel.Family Fq C) (i : Fin F.n) :
    F.toLab.φ i = (F.φ i).toLab := rfl

@[simp] theorem release_family_toLab_l (F : UnifiedDrinfeldSchanuel.Family Fq C) :
    F.toLab.l = F.l := rfl

@[simp] theorem release_drinfeldData_toLab_r (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) :
    φ.toLab.r = φ.r := rfl

@[simp] theorem release_drinfeldData_toLab_s (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) :
    φ.toLab.s = φ.s := rfl

@[simp] theorem release_drinfeldData_toLab_κ (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) :
    φ.toLab.κ = φ.κ := rfl

/-- The index types and the rings `S`, `L` of `F.toLab` are those of `F` (definitionally). -/
theorem release_family_toLab_obsIdx (F : UnifiedDrinfeldSchanuel.Family Fq C) :
    F.toLab.ObsIdx = F.ObsIdx := rfl

theorem release_family_toLab_funIdx (F : UnifiedDrinfeldSchanuel.Family Fq C) :
    F.toLab.FunIdx = F.FunIdx := rfl

theorem release_family_toLab_L (F : UnifiedDrinfeldSchanuel.Family Fq C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) : F.toLab.L 𝔭 = F.L 𝔭 := rfl

end Structures

section Coefficients

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

@[simp] theorem release_Q0_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) :
    φ.toLab.Q0 = φ.Q0 := rfl

theorem release_inputCoeff_eq :
    (UnifiedDrinfeldSchanuel.DrinfeldData.inputCoeff : ℕ → C) = DrinfeldData.inputCoeff := rfl

/-- The coefficients of `e_φ` (well-founded recursion on both sides): release and lab agree. -/
@[simp] theorem release_expCoeff_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) :
    φ.toLab.expCoeff = φ.expCoeff := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [DrinfeldData.expCoeff, UnifiedDrinfeldSchanuel.DrinfeldData.expCoeff]
    | succ n =>
      rw [DrinfeldData.expCoeff, UnifiedDrinfeldSchanuel.DrinfeldData.expCoeff]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [ih (n - j) (by omega)]
      rfl

@[simp] theorem release_colCoeff_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) (a j : ℕ) :
    φ.toLab.colCoeff a j = φ.colCoeff a j := by
  unfold DrinfeldData.colCoeff UnifiedDrinfeldSchanuel.DrinfeldData.colCoeff
  rw [release_expCoeff_eq]
  rfl

@[simp] theorem release_funCoeff_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) (b : ℕ) :
    φ.toLab.funCoeff b = φ.funCoeff b := by
  unfold DrinfeldData.funCoeff UnifiedDrinfeldSchanuel.DrinfeldData.funCoeff
  rw [release_expCoeff_eq]
  rfl

omit [Algebra (RatFunc Fq) C] in
theorem release_addX_eq {n : ℕ} (Q : ℕ) (a : ℕ → C) (i : Fin n) :
    UnifiedDrinfeldSchanuel.addX Q a i = addX Q a i := rfl

omit [Algebra (RatFunc Fq) C] in
theorem release_addConst_eq [TopologicalSpace C] (Q : ℕ) (a : ℕ → C) (c : C) :
    UnifiedDrinfeldSchanuel.addConst Q a c = addConst Q a c := rfl

omit [Algebra (RatFunc Fq) C] in
@[simp] theorem release_arithEv_eq [TopologicalSpace C] {n : ℕ} (c : Fin n → C) :
    UnifiedDrinfeldSchanuel.arithEv c = arithEv c := rfl

omit [Algebra (RatFunc Fq) C] in
@[simp] theorem release_relEv_eq {n : ℕ} :
    (UnifiedDrinfeldSchanuel.relEv : ℕ → (ℕ → C) → Fin n → C) = relEv := rfl

end Coefficients

section FamilyLayer

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
  (F : UnifiedDrinfeldSchanuel.Family Fq C)

theorem release_addVal_eq (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (Q : ℕ) (a : ℕ → C) (i : Fin F.n) :
    F.toLab.addVal ev 𝔭 Q a i = F.addVal ev 𝔭 Q a i := rfl

/-- The observations `𝒴`: release and lab agree. -/
@[simp] theorem release_obs_eq (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) :
    F.toLab.obs ev 𝔭 = F.obs ev 𝔭 := by
  funext x
  rcases x with ⟨i, _ | _ | ⟨a, j⟩⟩
  · rfl
  · change F.toLab.addVal ev 𝔭 _ (F.φ i).toLab.expCoeff i = _
    rw [release_expCoeff_eq]
    rfl
  · change F.toLab.addVal ev 𝔭 _ ((F.φ i).toLab.colCoeff a.1 j.1) i = _
    rw [release_colCoeff_eq]
    rfl

/-- The functional columns `𝒢`: release and lab agree. -/
@[simp] theorem release_funCol_eq (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) :
    F.toLab.funCol ev 𝔭 = F.funCol ev 𝔭 := by
  funext x
  rcases x with ⟨i, a, j⟩
  change PowerSeries.mk (fun b => ((b + a : ℕ).choose a : F.toLab.L 𝔭) *
      F.toLab.addVal ev 𝔭 (F.φ i).Q0 ((F.φ i).toLab.funCoeff (b + a)) i ^
        ((F.φ i).Q0 ^ (j.1 + 1))) = _
  simp only [release_funCoeff_eq]
  rfl

/-- Algebraic independence of observations transfers along `toLab` (for any base ring `B`). -/
theorem release_algebraicIndependent_obs_iff (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (B : Type*) [CommRing B] [Algebra B (F.L 𝔭)]
    (s : Finset F.ObsIdx) :
    AlgebraicIndependent (A := F.L 𝔭) B (fun j : s => F.toLab.obs ev 𝔭 j.1) ↔
      AlgebraicIndependent B (fun j : s => F.obs ev 𝔭 j.1) :=
  Iff.of_eq (congrArg (fun f : F.ObsIdx → F.L 𝔭 => AlgebraicIndependent B (fun j : s => f j.1))
    (release_obs_eq F ev 𝔭))

/-- Algebraic independence of functional columns over `L(t)` transfers along `toLab`. -/
theorem release_algebraicIndependent_funCol_iff (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] (s : Finset F.FunIdx) :
    AlgebraicIndependent (RatFunc (F.L 𝔭)) (fun j : s =>
        (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.toLab.funCol ev 𝔭 j.1) : LaurentSeries (F.L 𝔭))) ↔
      AlgebraicIndependent (RatFunc (F.L 𝔭)) (fun j : s =>
        (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol ev 𝔭 j.1) : LaurentSeries (F.L 𝔭))) :=
  Iff.of_eq (congrArg (fun f : F.FunIdx → PowerSeries (F.L 𝔭) =>
    AlgebraicIndependent (RatFunc (F.L 𝔭)) (fun j : s =>
      (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (f j.1) : LaurentSeries (F.L 𝔭))))
    (release_funCol_eq F ev 𝔭))

/-- The hypothesis `F.φ i = C^{(r_i)}` of `thm:main`(b) transfers along `toLab`. -/
theorem release_family_toLab_carlitz (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = UnifiedDrinfeldSchanuel.carlitzRankData (Fq := Fq) (C := C) (r i) (hr i))
    (i : Fin F.n) : F.toLab.φ i = carlitzRankDataF (Fq := Fq) (C := C) (r i) (hr i) :=
  congrArg UnifiedDrinfeldSchanuel.DrinfeldData.toLab (hφ i)

end FamilyLayer

section SecondAssertion

variable {C : Type v} [Field C] [Algebra (RatFunc Fq) C]

theorem release_algEmb_eq {M : Type*} [Field M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) :
    UnifiedDrinfeldSchanuel.algEmb ι = algEmb ι := rfl

theorem release_mapAlgSeries_eq {M : Type*} [Field M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) {n : ℕ}
    (D : MvPowerSeries (Fin n) C) :
    UnifiedDrinfeldSchanuel.mapAlgSeries ι D = mapAlgSeries ι D := rfl

@[simp] theorem release_evalEntire_eq {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) {n : ℕ}
    (D : MvPowerSeries (Fin n) C) (u : Fin n → M) :
    UnifiedDrinfeldSchanuel.evalEntire ι D u = evalEntire ι D u := rfl

omit [Fintype Fq] in
@[simp] theorem release_shiftSeries_eq {K : Type*} [NormedField K] {n : ℕ} (c : Fin n → K)
    (D : MvPowerSeries (Fin n) K) :
    UnifiedDrinfeldSchanuel.shiftSeries c D = shiftSeries c D := rfl

@[simp] theorem release_finiteCoeffs_iff {n : ℕ} {J : Type*} (D : J → MvPowerSeries (Fin n) C) :
    UnifiedDrinfeldSchanuel.FiniteCoeffs Fq D ↔ FiniteCoeffs Fq D := Iff.rfl

/-- Entire series: release and lab agree (the `CinfField` binder is converted). -/
@[simp] theorem release_algEntire_iff {n : ℕ} (D : MvPowerSeries (Fin n) C) :
    UnifiedDrinfeldSchanuel.AlgEntire.{u} Fq D ↔ AlgEntire.{u} Fq D := by
  constructor
  · intro h M _ _ _ ι r hr
    have := release_cinfField_of_cinfField (Fq := Fq) (K := M)
    exact h M ι r hr
  · intro h M _ _ _ ι r hr
    exact h M ι r hr

variable (F : UnifiedDrinfeldSchanuel.Family Fq C)

/-- The numerical functional columns `𝒢(u)`: release and lab agree. -/
@[simp] theorem release_numCol_eq {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (u : Fin F.n → M) :
    F.toLab.numCol ι u = F.numCol ι u := by
  funext x
  rcases x with ⟨i, a, j⟩
  change PowerSeries.mk (fun b => ((b + a.1).choose a.1 : M) *
      addConst (F.φ i).Q0 (fun m => algEmb ι ((F.φ i).toLab.funCoeff (b + a.1) m)) (u i) ^
        ((F.φ i).Q0 ^ (j.1 + 1))) = _
  simp only [release_funCoeff_eq]
  rfl

/-- The numerical hypothesis of the second assertion: release and lab agree. -/
@[simp] theorem release_numColHyp_iff {J : Type*} (D : J → MvPowerSeries (Fin F.n) C) (d : ℕ) :
    UnifiedDrinfeldSchanuel.Family.NumColHyp.{u} Fq F D d ↔
      Family.NumColHyp.{u} Fq F.toLab D d := by
  constructor
  · intro h M _ _ _ ι u hu
    have := release_cinfField_of_cinfField (Fq := Fq) (K := M)
    obtain ⟨s, hs, hind⟩ := h M ι u hu
    exact ⟨s, hs, (congrArg (fun f : F.FunIdx → PowerSeries M => AlgebraicIndependent (RatFunc M)
      (fun j : s => (HahnSeries.ofPowerSeries ℤ M (f j.1) : LaurentSeries M)))
        (release_numCol_eq F ι u)).mpr hind⟩
  · intro h M _ _ _ ι u hu
    obtain ⟨s, hs, hind⟩ := h M ι u hu
    exact ⟨s, hs, (congrArg (fun f : F.FunIdx → PowerSeries M => AlgebraicIndependent (RatFunc M)
      (fun j : s => (HahnSeries.ofPowerSeries ℤ M (f j.1) : LaurentSeries M)))
        (release_numCol_eq F ι u)).mp hind⟩

end SecondAssertion

section PhaseB

omit [Fintype Fq] in
/-- The release `C^{(r)}` (over a field) is the lab's `carlitzRankDataF`. -/
@[simp] theorem release_carlitzRankData_toLab_F {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (r : ℕ) (hr : 0 < r) :
    (UnifiedDrinfeldSchanuel.carlitzRankData (Fq := Fq) (C := C) r hr).toLab =
      carlitzRankDataF r hr := rfl

omit [Fintype Fq] in
/-- The release `C^{(r)}` (over a normed field) is the lab's `carlitzRankData`. -/
theorem release_carlitzRankData_toLab {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (r : ℕ) (hr : 0 < r) :
    (UnifiedDrinfeldSchanuel.carlitzRankData (Fq := Fq) (C := K) r hr).toLab =
      carlitzRankData r hr := rfl

omit [Fintype Fq] in
theorem release_carlitzKr_eq (Fq : Type*) [Field Fq] [Fintype Fq] (L : Type*) [Field L]
    [Algebra (RatFunc Fq) L] (ρ : ℕ) :
    UnifiedDrinfeldSchanuel.carlitzKr Fq L ρ = carlitzKr Fq L ρ := rfl

@[simp] theorem release_carlitzDelta_eq {L : Type*} [Field L] [Algebra (RatFunc Fq) L] {n : ℕ}
    (r l : Fin n → ℕ) (ξ : Fin n → L) :
    UnifiedDrinfeldSchanuel.carlitzDelta (Fq := Fq) r l ξ = carlitzDelta (Fq := Fq) r l ξ := rfl

/-- `e_{r_i}^{[a]}(ξ_i)`: release and lab agree. -/
@[simp] theorem release_hyperObs_eq {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (F : UnifiedDrinfeldSchanuel.Family Fq C) (r : Fin F.n → ℕ)
    (ev : ℕ → (ℕ → C) → Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) :
    F.toLab.hyperObs r ev 𝔭 = F.hyperObs r ev 𝔭 := by
  funext i a
  unfold Family.hyperObs UnifiedDrinfeldSchanuel.Family.hyperObs carlitzRankHyperCoeff
  simp only [release_expRankCoeff_eq]
  rfl

end PhaseB

end DenisAxSchanuel
