module

public import UnifiedDrinfeldSchanuel.Defs
public import UnifiedDrinfeldSchanuel.Bridge.Families
public import UnifiedDrinfeldSchanuel.Foundations.DefsC
public import UnifiedDrinfeldSchanuel.Foundations.DefsE
@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

/-!
# Identification of the definitions, Theorem 1(a)

Transport between the definitions of morphisms, normalizations, the count `Δ`, the hypotheses
`H_Pink` and `H_Tate` and the period fields in `Defs.lean` and those of the development, used
for `Results/DrinfeldModules.lean`.
-/

open scoped RatFunc

universe u v w

namespace UnifiedDrinfeldSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section Structures

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem release_addCompPow_eq (Q : ℕ) (D : ℕ → C) (m : ℕ) :
    DenisAxSchanuel.addCompPowG Q D m = addCompPow Q D m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show DenisAxSchanuel.addCompG Q D (DenisAxSchanuel.addCompPowG Q D m) =
      addComp Q D (addCompPow Q D m)
    rw [ih]
    rfl

/-- The lab copy of a release normalization (same fields, modules transported by `toLab`). -/
def NormData.toLab {φ : DrinfeldData Fq C} (N : NormData φ) : DenisAxSchanuel.NormData φ.toLab where
  m := N.m
  m_eq := N.m_eq
  φ' := N.φ'.toLab
  P := N.P
  P_morph := N.P_morph
  P_zero := N.P_zero
  D := N.D
  D_morph := N.D_morph
  D_pow := (release_addCompPow_eq _ _ _).trans N.D_pow
  φnat := N.φnat.toLab
  φnat_s := N.φnat_s
  φnat_coeff := N.φnat_coeff

/-- The lab copy of a release choice of isogeny classes. -/
def ClassData.toLab {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N) :
    DenisAxSchanuel.ClassData F.toLab (fun i => (N i).toLab) where
  ℓ := cd.ℓ
  cls := cd.cls
  cls_surj := cd.cls_surj
  ψ := fun lam => (cd.ψ lam).toLab
  ψ_s := cd.ψ_s
  iso := cd.iso
  iso_morph := cd.iso_morph
  iso_ne := cd.iso_ne
  sep := cd.sep

/-- A lab normalization of `φ.toLab` as a release normalization of `φ`. -/
def NormData.ofLab {φ : DrinfeldData Fq C} (N : DenisAxSchanuel.NormData φ.toLab) : NormData φ where
  m := N.m
  m_eq := N.m_eq
  φ' := N.φ'.toRelease
  P := N.P
  P_morph := N.P_morph
  P_zero := N.P_zero
  D := N.D
  D_morph := N.D_morph
  D_pow := (release_addCompPow_eq _ _ _).symm.trans N.D_pow
  φnat := N.φnat.toRelease
  φnat_s := N.φnat_s
  φnat_coeff := N.φnat_coeff

/-- A lab choice of classes for `F.toLab` and the lab copies of `N` as a release choice. -/
def ClassData.ofLab {F : Family Fq C} {N : ∀ i, NormData (F.φ i)}
    (cd : DenisAxSchanuel.ClassData F.toLab (fun i => (N i).toLab)) : ClassData F N where
  ℓ := cd.ℓ
  cls := cd.cls
  cls_surj := cd.cls_surj
  ψ := fun lam => (cd.ψ lam).toRelease
  ψ_s := cd.ψ_s
  iso := cd.iso
  iso_morph := cd.iso_morph
  iso_ne := cd.iso_ne
  sep := cd.sep

@[simp] theorem ClassData.toLab_ofLab {F : Family Fq C} {N : ∀ i, NormData (F.φ i)}
    (cd : ClassData F N) : ClassData.ofLab cd.toLab = cd := rfl

/-- The lab copy of a release hyperderivative extension. -/
def HyperDeriv.toLab {A : Subalgebra (RatFunc Fq) C} (D : HyperDeriv Fq A) :
    DenisAxSchanuel.HyperDeriv Fq A :=
  ⟨D.toHom, D.constantCoeff_toHom, D.coeff_algebraMap⟩

end Structures

end UnifiedDrinfeldSchanuel

namespace DenisAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The release copy of a lab hyperderivative extension. -/
def HyperDeriv.toRelease {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {A : Subalgebra (RatFunc Fq) C} (D : HyperDeriv Fq A) :
    UnifiedDrinfeldSchanuel.HyperDeriv Fq A :=
  ⟨D.toHom, D.constantCoeff_toHom, D.coeff_algebraMap⟩

section Morphisms

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem release_phiCoeffs_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) :
    φ.toLab.phiCoeffsG = φ.phiCoeffs := rfl

theorem release_isMorphG_iff (φ ψ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) (b : ℕ → C) :
    IsMorphG φ.toLab ψ.toLab b ↔ UnifiedDrinfeldSchanuel.IsMorphG φ ψ b := Iff.rfl

theorem release_endField_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) :
    endField φ.toLab = UnifiedDrinfeldSchanuel.endField φ := rfl

@[simp] theorem release_normData_toLab_m {φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C}
    (N : UnifiedDrinfeldSchanuel.NormData φ) : N.toLab.m = N.m := rfl

end Morphisms

section Galois

/-- Pink's theorem in the release form implies the lab form. -/
theorem release_H_Pink_toLab (h : UnifiedDrinfeldSchanuel.H_Pink.{w} Fq) : H_Pink.{w} Fq := by
  intro K₀ _ _ hfg ψ hs hEnd
  obtain ⟨b, hb⟩ := h K₀ hfg ψ.toRelease hs hEnd
  exact ⟨b, fun g hg hfix => hb g ⟨hg.bij, hg.add, hg.comm⟩ hfix⟩

/-- The Tate conjecture in the release form implies the lab form. -/
theorem release_H_Tate_toLab (h : UnifiedDrinfeldSchanuel.H_Tate.{w} Fq) : H_Tate.{w} Fq := by
  intro K₀ _ _ hfg φ ψ hφ hψ f hf hadd hconst hT hgal
  exact h K₀ hfg φ.toRelease ψ.toRelease hφ hψ f hf hadd hconst hT hgal

end Galois

section Counting

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem release_xi_eq (F : UnifiedDrinfeldSchanuel.Family Fq C) (c : Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (i : Fin F.n) :
    F.toLab.xi c 𝔭 i = F.xi c 𝔭 i := rfl

variable {F : UnifiedDrinfeldSchanuel.Family Fq C}
  {N : ∀ i, UnifiedDrinfeldSchanuel.NormData (F.φ i)} (cd : UnifiedDrinfeldSchanuel.ClassData F N)
  (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C))

theorem release_W_eq (lam : Fin cd.ℓ) (j : ℕ) : cd.toLab.W c 𝔭 lam j = cd.W c 𝔭 lam j := rfl

theorem release_sumD_eq (P : ∀ lam : Fin cd.ℓ,
    Submodule (UnifiedDrinfeldSchanuel.endField (cd.ψ lam)) (F.S 𝔭)) :
    sumD cd.toLab c 𝔭 P = UnifiedDrinfeldSchanuel.sumD cd c 𝔭 P := rfl

@[simp] theorem release_deltaF_eq : cd.toLab.DeltaF c 𝔭 = cd.DeltaF c 𝔭 := rfl

end Counting

section Arith

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

@[simp] theorem release_expVal_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq K) (x : K) :
    φ.toLab.expVal x = φ.expVal x := by
  unfold DrinfeldData.expVal UnifiedDrinfeldSchanuel.DrinfeldData.expVal
  rw [release_expCoeff_eq]
  rfl

@[simp] theorem release_kerExp_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq K) :
    φ.toLab.kerExp = φ.kerExp := by
  ext x
  change φ.toLab.expVal x = 0 ↔ φ.expVal x = 0
  rw [release_expVal_eq]

theorem release_obsConst_eq (ψ : UnifiedDrinfeldSchanuel.DrinfeldData Fq K) (l : ℕ) (x : K) :
    obsConst ψ.toLab l x = UnifiedDrinfeldSchanuel.obsConst ψ l x := by
  funext idx
  rcases idx with _ | _ | ⟨a, j⟩
  · rfl
  · change addConst ψ.Q0 ψ.toLab.expCoeff x = _
    rw [release_expCoeff_eq]
    rfl
  · change addConst ψ.Q0 (ψ.toLab.colCoeff a.1 j.1) x = _
    rw [release_colCoeff_eq]
    rfl

variable {F : UnifiedDrinfeldSchanuel.Family Fq K}
  {N : ∀ i, UnifiedDrinfeldSchanuel.NormData (F.φ i)} (cd : UnifiedDrinfeldSchanuel.ClassData F N)
  (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K))

theorem release_periodSpace_eq (lam : Fin cd.ℓ) :
    cd.toLab.periodSpace 𝔭 lam = cd.periodSpace 𝔭 lam := by
  unfold ClassData.periodSpace UnifiedDrinfeldSchanuel.ClassData.periodSpace
  change Submodule.span _ (algebraMap K (F.S 𝔭) '' (cd.ψ lam).toLab.kerExp) = _
  rw [release_kerExp_eq]
  rfl

theorem release_periodConsts_eq (lam : Fin cd.ℓ) (j : ℕ) :
    cd.toLab.periodConsts c 𝔭 lam j = cd.periodConsts c 𝔭 lam j := by
  unfold ClassData.periodConsts UnifiedDrinfeldSchanuel.ClassData.periodConsts
  change {x | x ∈ Submodule.span _ (cd.ψ lam).toLab.kerExp ∧ _} = _
  rw [release_kerExp_eq]
  rfl

theorem release_periodField_eq : cd.toLab.periodField c 𝔭 = cd.periodField c 𝔭 := by
  unfold ClassData.periodField UnifiedDrinfeldSchanuel.ClassData.periodField
  congr 1
  ext y
  change (∃ (lam : Fin cd.ℓ) (j : ℕ) (x : K), 1 ≤ j ∧ x ∈ cd.toLab.periodConsts c 𝔭 lam j ∧
      ∃ idx, y = obsConst (cd.ψ lam).toLab j x idx) ↔ _
  simp only [release_periodConsts_eq, release_obsConst_eq]
  rfl

@[simp] theorem release_deltaN_eq : cd.toLab.DeltaN c 𝔭 = cd.DeltaN c 𝔭 := by
  unfold ClassData.DeltaN UnifiedDrinfeldSchanuel.ClassData.DeltaN ClassData.gPeriod
    UnifiedDrinfeldSchanuel.ClassData.gPeriod
  rw [release_periodField_eq]
  congr 1
  rw [show cd.toLab.periodSpace 𝔭 = cd.periodSpace 𝔭 from funext (release_periodSpace_eq cd 𝔭)]
  rfl

theorem release_jointPeriodField_eq (F : UnifiedDrinfeldSchanuel.Family Fq K) :
    F.toLab.jointPeriodField = F.jointPeriodField := by
  unfold Family.jointPeriodField UnifiedDrinfeldSchanuel.Family.jointPeriodField
  congr 1
  ext y
  change y ∈ (algebraicClosure (RatFunc Fq) K : Set K) ∨
      (∃ i, ∃ ω ∈ (F.φ i).toLab.kerExp, ∃ idx, y = obsConst (F.φ i).toLab 1 ω idx) ↔ _
  simp only [release_kerExp_eq, release_obsConst_eq]
  rfl

theorem release_jointPeriodFieldL_eq (F : UnifiedDrinfeldSchanuel.Family Fq K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    F.toLab.jointPeriodFieldL 𝔭 = F.jointPeriodFieldL 𝔭 := by
  unfold Family.jointPeriodFieldL UnifiedDrinfeldSchanuel.Family.jointPeriodFieldL
  rw [release_jointPeriodField_eq]

end Arith

section Periods

theorem release_hyperDeriv_bounded_iff {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    {A : Subalgebra (RatFunc Fq) K} (D : UnifiedDrinfeldSchanuel.HyperDeriv Fq A) :
    D.toLab.Bounded ↔ D.Bounded := Iff.rfl

theorem release_kinfLambda_eq (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] (lam : K) :
    kinfLambda Fq K lam = UnifiedDrinfeldSchanuel.kinfLambda Fq K lam := rfl

end Periods

section Intersections

theorem release_graphSeries_eq (K : Type*) [Field K] [Algebra (RatFunc Fq) K] {n : ℕ}
    (r l : Fin n → ℕ) :
    graphSeries (Fq := Fq) K r l = UnifiedDrinfeldSchanuel.graphSeries (Fq := Fq) K r l := by
  funext x
  rcases x with i | ⟨i, a⟩
  · rfl
  · unfold graphSeries UnifiedDrinfeldSchanuel.graphSeries carlitzRankHyperCoeff
    simp only [release_expRankCoeff_eq]
    rfl

theorem release_graphEval_eq (K : Type*) [Field K] [Algebra (RatFunc Fq) K] {n : ℕ}
    (r l : Fin n → ℕ)
    (P : MvPolynomial (UnifiedDrinfeldSchanuel.graphCoord n l)
      (algebraicClosure (RatFunc Fq) K)) :
    graphEval (Fq := Fq) K r l P = UnifiedDrinfeldSchanuel.graphEval (Fq := Fq) K r l P := by
  unfold graphEval UnifiedDrinfeldSchanuel.graphEval
  rw [release_graphSeries_eq]

theorem release_linIndepOnPrime_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    [Algebra (RatFunc Fq) K] {n : ℕ} (ρ : Fin n → ℝ) (r : Fin n → ℕ)
    (𝔓 : Ideal (UnifiedDrinfeldSchanuel.polydiscRing K ρ)) :
    LinIndepOnPrime Fq ρ r 𝔓 ↔ UnifiedDrinfeldSchanuel.LinIndepOnPrime Fq ρ r 𝔓 := Iff.rfl

end Intersections

end DenisAxSchanuel
