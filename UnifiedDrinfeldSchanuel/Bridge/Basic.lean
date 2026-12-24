module

public import UnifiedDrinfeldSchanuel.Defs
public import UnifiedDrinfeldSchanuel.Foundations.Setup

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Identification of the definitions, Carlitz exponential

The development states its results with its own copies of the definitions of `Defs.lean`. This
file proves that the two copies agree, so that its results transfer to the statements in
`Main.lean` and `Results/`.
-/

namespace DenisAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

omit [Fintype Fq] in
/-- The release `θ` is the lab's `θ`. -/
theorem release_theta_eq (C : Type*) [Field C] [Algebra (RatFunc Fq) C] :
    UnifiedDrinfeldSchanuel.theta Fq C = DenisAxSchanuel.theta Fq C :=
  rfl

omit [Field Fq] in
/-- The release `q_r` is the lab's `q_r`. -/
theorem release_qRank_eq (r : ℕ) :
    UnifiedDrinfeldSchanuel.qRank (Fq := Fq) r = CarlitzAxSchanuelB.qRank (Fq := Fq) r :=
  rfl

/-- The release Carlitz factorial `D_{r,a}` (recursion on both arguments) is the lab's one
(recursion on `a` for fixed `r`). Proved by induction on `a`. -/
theorem release_drank_eq (r a : ℕ) :
    UnifiedDrinfeldSchanuel.Drank (Fq := Fq) r a = CarlitzAxSchanuelB.Drank (Fq := Fq) r a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [UnifiedDrinfeldSchanuel.Drank, CarlitzAxSchanuelB.Drank, ih]
    rfl

/-- `D_{r,a}` as a rational function: release and lab agree. -/
theorem release_drankRat_eq (r a : ℕ) :
    UnifiedDrinfeldSchanuel.DrankRat (Fq := Fq) r a =
      CarlitzAxSchanuelB.DrankRat (Fq := Fq) r a := by
  unfold UnifiedDrinfeldSchanuel.DrankRat CarlitzAxSchanuelB.DrankRat
  rw [release_drank_eq]

omit [Fintype Fq] in
/-- The Taylor substitution on polynomials: release and lab agree. -/
theorem release_taylorPoly_eq :
    UnifiedDrinfeldSchanuel.taylorPoly (Fq := Fq) = CarlitzAxSchanuelB.taylorPoly (Fq := Fq) :=
  rfl

/-- The Taylor substitution on rational functions: release and lab agree. -/
theorem release_taylorHom_eq :
    UnifiedDrinfeldSchanuel.taylorHom (Fq := Fq) = CarlitzAxSchanuelB.taylorHom (Fq := Fq) :=
  rfl

/-- The coefficient hyperderivatives `∂^{[j]}`: release and lab agree. -/
theorem release_hasseDerivRat_eq (j : ℕ) (c : RatFunc Fq) :
    UnifiedDrinfeldSchanuel.hasseDerivRat (Fq := Fq) j c =
      CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) j c :=
  rfl

/-- The coefficients of `E_{r,j}`: release and lab agree. -/
theorem release_expRankCoeff_eq (r j m : ℕ) :
    UnifiedDrinfeldSchanuel.expRankCoeff (Fq := Fq) r j m =
      CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r j m := by
  unfold UnifiedDrinfeldSchanuel.expRankCoeff CarlitzAxSchanuelB.expRankCoeff
  simp only [release_drankRat_eq, release_hasseDerivRat_eq]
  rfl

/-- The two `C_∞`-like field classes agree. -/
theorem release_cinfField_iff (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] :
    UnifiedDrinfeldSchanuel.CinfField Fq K ↔ DenisAxSchanuel.CinfField Fq K :=
  ⟨fun h => ⟨h.ultrametric, h.complete, h.algClosed, h.norm_theta, h.norm_const⟩,
    fun h => ⟨h.ultrametric, h.complete, h.algClosed, h.norm_theta, h.norm_const⟩⟩

/-- A `C_∞`-like field in the sense of the release is one in the sense of the lab. -/
instance (priority := 100) cinfField_of_release {K : Type*} [NormedField K]
    [Algebra (RatFunc Fq) K] [h : UnifiedDrinfeldSchanuel.CinfField Fq K] :
    DenisAxSchanuel.CinfField Fq K :=
  (release_cinfField_iff K).1 h

/-- A `C_∞`-like field in the sense of the lab is one in the sense of the release. -/
theorem release_cinfField_of_cinfField {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [h : DenisAxSchanuel.CinfField Fq K] : UnifiedDrinfeldSchanuel.CinfField Fq K :=
  (release_cinfField_iff K).2 h

/-- The Carlitz hyperderivative exponentials `e_C^{[a]}`: release and lab agree. -/
theorem release_carlitzHyperExp_eq {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] :
    (UnifiedDrinfeldSchanuel.carlitzHyperExp (Fq := Fq) : ℕ → K → K) =
      DenisAxSchanuel.carlitzHyperExp (Fq := Fq) := by
  funext a u
  unfold UnifiedDrinfeldSchanuel.carlitzHyperExp DenisAxSchanuel.carlitzHyperExp
  simp only [release_expRankCoeff_eq]

end DenisAxSchanuel

