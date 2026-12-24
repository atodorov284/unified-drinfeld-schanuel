module

public import UnifiedDrinfeldSchanuel.Consequences.Counting
public import UnifiedDrinfeldSchanuel.Foundations.CompletedClosure
public import UnifiedDrinfeldSchanuel.Consequences.CarlitzPeriodEmbed
public import UnifiedDrinfeldSchanuel.Consequences.CarlitzKernel

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase E: existence of hyperderivative extensions (release requirement R1)

Owner `claude-formal`; worker `opus-e1`. The frozen statements `carlitz_periods`,
`carlitz_period_hyperderivs` and `single_sep_*` take a `HyperDeriv` as input. This file proves
that such extensions exist (non-vacuity, review `reviews/phaseE-statements.md`, R1).

* PE-S9 `exists_hyperDeriv_sep_proof`: on `k(κ)` for separable `κ_j`. Route: the Taylor map
  `τ : k → C⟦w⟧` extends along any finite separable extension `L/k` inside `C` by Hensel's lemma
  in `C⟦w⟧` (complete for the `w`-adic topology): the minimal polynomial `μ` of a primitive
  element `β` is separable, so `μ^τ` has a unique root `≡ β mod w`
  (`exists_liftPowerSeries_of_separable`).
* PE-P7 `exists_hyperDeriv_kinfLambda`: split below into PE-P7a/b/c.
-/

namespace DenisAxSchanuel

open scoped RatFunc
open Polynomial

noncomputable section

/-! ## Hensel extension along finite separable extensions -/

/-- **Hensel lifting along a finite separable extension.** Let `L/F` be finite separable,
`τ : F → C⟦w⟧` a ring map and `ι : L → C` a ring map with `τ ≡ ι mod w` on `F`. Then there is
a ring map `ψ : L → C⟦w⟧` extending `τ` with `ψ ≡ ι mod w`. -/
theorem exists_liftPowerSeries_of_separable {F L C : Type*} [Field F] [Field L] [Field C]
    [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (τ : F →+* PowerSeries C) (ι : L →+* C)
    (hτ : ∀ c : F, PowerSeries.constantCoeff (τ c) = ι (algebraMap F L c)) :
    ∃ ψ : L →+* PowerSeries C, (∀ c : F, ψ (algebraMap F L c) = τ c) ∧
      ∀ x : L, PowerSeries.constantCoeff (ψ x) = ι x := by
  classical
  let pb : PowerBasis F L := Field.powerBasisOfFiniteOfSeparable F L
  let μ : F[X] := minpoly F pb.gen
  have hμmon : μ.Monic := minpoly.monic (Algebra.IsSeparable.isIntegral F pb.gen)
  have hμsep : μ.Separable := Algebra.IsSeparable.isSeparable F pb.gen
  -- constant coefficient of an evaluation through `τ`
  have hcc : ∀ (p : F[X]) (a : PowerSeries C),
      PowerSeries.constantCoeff ((p.map τ).eval a) =
        (p.map (ι.comp (algebraMap F L))).eval (PowerSeries.constantCoeff a) := by
    intro p a
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
    congr 1
    ext c
    simp [hτ]
  have hιμ : (μ.map (ι.comp (algebraMap F L))).eval (ι pb.gen) = 0 := by
    rw [← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom, Polynomial.eval_map,
      ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hιμ' : (μ.derivative.map (ι.comp (algebraMap F L))).eval (ι pb.gen) ≠ 0 := by
    rw [← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact (map_ne_zero ι).2 (hμsep.aeval_derivative_ne_zero (minpoly.aeval F pb.gen))
  -- Hensel in `C⟦w⟧`
  have hH := (inferInstance : HenselianRing (PowerSeries C)
    (Ideal.span {PowerSeries.X})).is_henselian
  have hmemI : ∀ a : PowerSeries C, a ∈ Ideal.span {PowerSeries.X} ↔
      PowerSeries.constantCoeff a = 0 := by
    intro a
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  obtain ⟨y, hy, hyI⟩ := hH (μ.map τ) (hμmon.map τ) (PowerSeries.C (ι pb.gen))
    (by rw [hmemI, hcc]; simpa using hιμ)
    (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.derivative_map, hcc]
      simpa using hιμ'.isUnit)
  have hy0 : PowerSeries.constantCoeff y = ι pb.gen := by
    have := (hmemI _).1 hyI
    simpa [sub_eq_zero] using this
  let _ : Algebra F (PowerSeries C) := τ.toAlgebra
  have haeval : aeval y μ = 0 := by
    rw [Polynomial.aeval_def]
    have : (μ.map τ).eval y = 0 := hy
    rwa [Polynomial.eval_map] at this
  let ψ : L →ₐ[F] PowerSeries C := pb.lift y haeval
  refine ⟨ψ.toRingHom, fun c => ψ.commutes c, ?_⟩
  -- uniqueness of `F`-algebra maps out of `L` on the generator
  let _ : Algebra F C := (ι.comp (algebraMap F L)).toAlgebra
  let c₁ : L →ₐ[F] C :=
    { (PowerSeries.constantCoeff (R := C)).comp ψ.toRingHom with
      commutes' := fun c => by
        show PowerSeries.constantCoeff (ψ (algebraMap F L c)) = ι (algebraMap F L c)
        rw [ψ.commutes c]
        exact hτ c }
  let c₂ : L →ₐ[F] C := { ι with commutes' := fun c => rfl }
  have : c₁ = c₂ := pb.algHom_ext (by
    show PowerSeries.constantCoeff (ψ pb.gen) = ι pb.gen
    simpa [ψ, PowerBasis.lift_gen] using hy0)
  intro x
  exact congrArg (fun f : L →ₐ[F] C => f x) this

/-! ## PE-S9: hyperderivatives on `k(κ)` -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The constant coefficient of the Taylor map `c(θ) ↦ c(θ + w)` is `c`. -/
theorem constantCoeff_taylorHom (c : RatFunc Fq) :
    PowerSeries.constantCoeff (CarlitzAxSchanuelB.taylorHom (Fq := Fq) c) = c := by
  classical
  have h : (PowerSeries.constantCoeff (R := RatFunc Fq)).comp
      (CarlitzAxSchanuelB.taylorHom (Fq := Fq)) = RingHom.id (RatFunc Fq) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial Fq))
    refine RingHom.ext fun P => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [show CarlitzAxSchanuelB.taylorHom (Fq := Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) P)
        = CarlitzAxSchanuelB.taylorPoly (Fq := Fq) P by
      unfold CarlitzAxSchanuelB.taylorHom
      exact IsLocalization.lift_eq _ _]
    induction P using Polynomial.induction_on with
    | C a => simp [CarlitzAxSchanuelB.taylorPoly]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | monomial n a _ => simp [CarlitzAxSchanuelB.taylorPoly]
  exact congrArg (fun f : RatFunc Fq →+* RatFunc Fq => f c) h

/-- **Hyperderivatives on a finite separable extension inside `C`.** For any intermediate
field `L` of `C/k`, finite and separable over `k`, there is a hyperderivative extension on `L`. -/
theorem exists_hyperDeriv_of_separable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (L : IntermediateField (RatFunc Fq) C) [FiniteDimensional (RatFunc Fq) L]
    [Algebra.IsSeparable (RatFunc Fq) L] : Nonempty (HyperDeriv Fq L.toSubalgebra) := by
  classical
  let τ : RatFunc Fq →+* PowerSeries C :=
    (PowerSeries.map (algebraMap (RatFunc Fq) C)).comp (CarlitzAxSchanuelB.taylorHom (Fq := Fq))
  obtain ⟨ψ, hψτ, hψ0⟩ := exists_liftPowerSeries_of_separable (F := RatFunc Fq) (L := L)
    τ L.val.toRingHom (fun c => by
      show PowerSeries.constantCoeff (PowerSeries.map (algebraMap (RatFunc Fq) C)
        (CarlitzAxSchanuelB.taylorHom (Fq := Fq) c)) = algebraMap (RatFunc Fq) C c
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorHom])
  exact ⟨{ toHom := ψ
           constantCoeff_toHom := hψ0
           coeff_algebraMap := fun c j => by
             rw [show (algebraMap (RatFunc Fq) L.toSubalgebra c) = algebraMap (RatFunc Fq) L c
               from rfl, hψτ c]
             simp [τ, CarlitzAxSchanuelB.hasseDerivRat] }⟩

/-- **PE-S9. Existence of the hyperderivative extension on `k(κ)`** for separable coefficients
(the statement of `exists_hyperDeriv_sep` in `Consequences/Single.lean`). -/
theorem exists_hyperDeriv_sep_proof {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) :
    Nonempty (HyperDeriv Fq φ.coeffField.toSubalgebra) := by
  classical
  have hfin : (Set.range φ.κ).Finite := by
    refine ((Finset.range (φ.r + 1)).image φ.κ).finite_toSet.subset ?_
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ≤ φ.r
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
    · rw [φ.κ_supp j (Or.inr (by omega))]
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega),
        φ.κ_supp 0 (Or.inl rfl)⟩)
  have : Finite (Set.range φ.κ) := hfin.to_subtype
  have : FiniteDimensional (RatFunc Fq) φ.coeffField :=
    IntermediateField.finiteDimensional_adjoin (fun x ⟨j, hj⟩ => hj ▸ (hsep j).isIntegral)
  have : Algebra.IsSeparable (RatFunc Fq) φ.coeffField :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).2 (fun x ⟨j, hj⟩ => hj ▸ hsep j)
  exact exists_hyperDeriv_of_separable φ.coeffField

/-- On polynomials the Taylor map is `P ↦ ∑_j (hasseDeriv j P) w^j`. -/
theorem hasseDerivRat_algebraMap_polynomial (j : ℕ) (P : Polynomial Fq) :
    CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) j (algebraMap (Polynomial Fq) (RatFunc Fq) P) =
      algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.hasseDeriv j P) := by
  classical
  have h1 : CarlitzAxSchanuelB.taylorHom (Fq := Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) P)
      = CarlitzAxSchanuelB.taylorPoly (Fq := Fq) P := by
    unfold CarlitzAxSchanuelB.taylorHom
    exact IsLocalization.lift_eq _ _
  have h2 : ∀ Q : Polynomial Fq, CarlitzAxSchanuelB.taylorPoly (Fq := Fq) Q =
      ((Polynomial.taylor (RatFunc.X : RatFunc Fq) (Q.map (algebraMap Fq (RatFunc Fq))) :
        Polynomial (RatFunc Fq)) : PowerSeries (RatFunc Fq)) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, hp, hq, Polynomial.map_add, map_add, Polynomial.coe_add]
    | monomial n a =>
      rw [Polynomial.map_monomial, Polynomial.taylor_monomial]
      simp [CarlitzAxSchanuelB.taylorPoly, Polynomial.coe_pow, add_comm]
  have h3 : ∀ Q : Polynomial Fq,
      Polynomial.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X Q =
        algebraMap (Polynomial Fq) (RatFunc Fq) Q := by
    intro Q
    induction Q using Polynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq, map_add]
    | monomial n a => simp
  rw [CarlitzAxSchanuelB.hasseDerivRat, h1, h2, Polynomial.coeff_coe, Polynomial.taylor_coeff,
    Polynomial.hasseDeriv_map, Polynomial.eval_map, h3]

/-- The Taylor map is multiplicative: `∂^{[j]}(ab) = ∑_{a+b=j} ∂^{[a]}a ∂^{[b]}b`. -/
theorem hasseDerivRat_mul (j : ℕ) (a b : RatFunc Fq) :
    CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) j (a * b) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) p.1 a *
        CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) p.2 b := by
  rw [CarlitzAxSchanuelB.hasseDerivRat, map_mul, PowerSeries.coeff_mul]
  rfl

theorem hasseDerivRat_zero (c : RatFunc Fq) : CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) 0 c = c := by
  rw [CarlitzAxSchanuelB.hasseDerivRat, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_taylorHom]

/-! ## PE-P7: hyperderivatives on `k_∞(λ)` -/

section Kinf

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

variable (Fq K) in
/-- `k_∞`, the closure of `k` in `K`, as a subfield. -/
def kinfField : Subfield K := (algebraMap (RatFunc Fq) K).fieldRange.topologicalClosure

theorem algebraMap_mem_kinfField (c : RatFunc Fq) :
    algebraMap (RatFunc Fq) K c ∈ kinfField Fq K :=
  Subfield.le_topologicalClosure _ ⟨c, rfl⟩

/-- **PE-P7a-1.** The hyperderivatives do not increase the `∞`-adic norm on `k`:
`‖∂^{[j]} c‖ ≤ ‖c‖`. Route: for a polynomial, `∂^{[j]}` lowers the degree; for `c = P/Q` use
`∑_{a+b=j} c^{(a)} Q^{(b)} = P^{(j)}` and strong induction on `j`. -/
theorem norm_hasseDerivRat_le (j : ℕ) (c : RatFunc Fq) :
    ‖algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) j c)‖ ≤
      ‖algebraMap (RatFunc Fq) K c‖ := by
  classical
  have : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  set ι := algebraMap (RatFunc Fq) K
  -- polynomials
  have hpoly : ∀ (n : ℕ) (P : Polynomial Fq),
      ‖ι (algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.hasseDeriv n P))‖ ≤
        ‖ι (algebraMap (Polynomial Fq) (RatFunc Fq) P)‖ := by
    intro n P
    by_cases h0 : Polynomial.hasseDeriv n P = 0
    · rw [h0, map_zero, map_zero, norm_zero]; exact norm_nonneg _
    have hP : P ≠ 0 := by rintro rfl; exact h0 (by simp)
    rw [CinfField.norm_algebraMap_polynomial _ h0, CinfField.norm_algebraMap_polynomial _ hP]
    have hq : (1 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.card_pos
    exact pow_le_pow_right₀ hq ((Polynomial.natDegree_hasseDeriv_le P n).trans (Nat.sub_le _ _))
  -- write `c = P / Q`
  set P := c.num
  set Q := c.denom
  have hQ : Q ≠ 0 := RatFunc.denom_ne_zero c
  set Pk := algebraMap (Polynomial Fq) (RatFunc Fq) P
  set Qk := algebraMap (Polynomial Fq) (RatFunc Fq) Q
  have hcQ : c * Qk = Pk := by
    have := RatFunc.num_div_denom c
    rw [div_eq_iff (by simpa [Qk] using hQ)] at this
    exact this.symm
  have hQn : 0 < ‖ι Qk‖ := by
    rw [norm_pos_iff, map_ne_zero_iff _ ι.injective]; simpa [Qk] using hQ
  have hPn : ‖ι Pk‖ = ‖ι c‖ * ‖ι Qk‖ := by rw [← hcQ, map_mul, norm_mul]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  -- `c^{(j)} Q = P^{(j)} - ∑_{a<j} c^{(a)} Q^{(j-a)}`
  have hrel := congrArg (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) j) hcQ
  rw [hasseDerivRat_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ] at hrel
  simp only [Nat.sub_self, hasseDerivRat_zero] at hrel
  have hsol : ι (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) j c) * ι Qk =
      ι (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) j Pk) -
        ∑ a ∈ Finset.range j, ι (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a c) *
          ι (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (j - a) Qk) := by
    rw [← hrel, map_add, map_sum]
    simp only [map_mul]
    ring
  have hbound : ‖ι (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) j c) * ι Qk‖ ≤
      ‖ι c‖ * ‖ι Qk‖ := by
    rw [hsol]
    refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [← hPn, hasseDerivRat_algebraMap_polynomial]; exact hpoly j P
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun a ha => ?_)
      rw [norm_mul]
      have ha' : a < j := Finset.mem_range.1 ha
      refine mul_le_mul (ih a ha') ?_ (norm_nonneg _) (norm_nonneg _)
      rw [hasseDerivRat_algebraMap_polynomial]; exact hpoly _ Q
  rw [norm_mul] at hbound
  exact le_of_mul_le_mul_right hbound hQn

open PowerSeries.WithPiTopology in
/-- **PE-P7a. Hyperderivatives on `k_∞`.** The Taylor map extends by continuity from `k` to its
closure `k_∞`, with `‖f^{(j)}‖ ≤ ‖f‖`. Route: `IsDenseInducing.extendRingHom` into `K⟦w⟧` with
the product uniformity; each coefficient is Lipschitz on `k` by PE-P7a-1. -/
theorem exists_hyperDeriv_kinfField :
    ∃ D : kinfField Fq K →+* PowerSeries K,
      (∀ x, PowerSeries.constantCoeff (D x) = (x : K)) ∧
      (∀ (c : RatFunc Fq) (j : ℕ),
        PowerSeries.coeff j (D ⟨algebraMap (RatFunc Fq) K c, algebraMap_mem_kinfField c⟩) =
          algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) j c)) ∧
      (∀ (j : ℕ) (x : kinfField Fq K), ‖PowerSeries.coeff j (D x)‖ ≤ ‖(x : K)‖) := by
  classical
  have : CompleteSpace K := CinfField.complete (Fq := Fq)
  let k0 : Subfield K := (algebraMap (RatFunc Fq) K).fieldRange
  have hle : k0 ≤ kinfField Fq K := Subfield.le_topologicalClosure _
  let i : k0 →+* kinfField Fq K := Subfield.inclusion hle
  let e : RatFunc Fq ≃+* k0 := (algebraMap (RatFunc Fq) K).rangeRestrictFieldEquiv
  let τ : RatFunc Fq →+* PowerSeries K :=
    (PowerSeries.map (algebraMap (RatFunc Fq) K)).comp (CarlitzAxSchanuelB.taylorHom (Fq := Fq))
  let f : k0 →+* PowerSeries K := τ.comp e.symm.toRingHom
  have he : ∀ c : RatFunc Fq, ((e c : k0) : K) = algebraMap (RatFunc Fq) K c := fun c => rfl
  have hfcoeff : ∀ (n : ℕ) (x : k0), PowerSeries.coeff n (f x) =
      algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) n (e.symm x)) := by
    intro n x
    simp [f, τ, PowerSeries.coeff_map, CarlitzAxSchanuelB.hasseDerivRat]
  have hfb : ∀ (n : ℕ) (x : k0), ‖PowerSeries.coeff n (f x)‖ ≤ ‖x‖ := by
    intro n x
    rw [hfcoeff]
    have := norm_hasseDerivRat_le (K := K) n (e.symm x)
    have hx : algebraMap (RatFunc Fq) K (e.symm x) = (x : K) := by
      rw [← he, RingEquiv.apply_symm_apply]
    rw [hx] at this
    exact this
  have ue : IsUniformInducing i := (isUniformEmbedding_set_inclusion (show (k0 : Set K) ⊆ kinfField Fq K from hle)).isUniformInducing
  have dr : DenseRange i := by
    show DenseRange (Set.inclusion (show (k0 : Set K) ⊆ kinfField Fq K from hle))
    rw [denseRange_inclusion_iff]
    exact fun x hx => hx
  have hf : UniformContinuous f := by
    have key : ∀ d : Unit →₀ ℕ, UniformContinuous (fun x => (f x : (Unit →₀ ℕ) → K) d) := by
      intro d
      have hd : d = Finsupp.single () (d ()) := by
        refine Finsupp.ext fun u => ?_
        cases u
        simp
      let g : k0 →+ K :=
        (PowerSeries.coeff (R := K) (d ())).toAddMonoidHom.comp f.toAddMonoidHom
      have hg : (fun x => (f x : (Unit →₀ ℕ) → K) d) = g := by
        funext x
        show (f x : (Unit →₀ ℕ) → K) d = PowerSeries.coeff (d ()) (f x)
        conv_lhs => rw [hd]
        rfl
      rw [hg]
      exact AddMonoidHomClass.uniformContinuous_of_bound g 1 (fun x => by
        rw [one_mul]; exact hfb (d ()) x)
    exact uniformContinuous_pi.2 key
  let D : kinfField Fq K →+* PowerSeries K := IsDenseInducing.extendRingHom ue dr hf
  have hDc : Continuous D := (uniformContinuous_uniformly_extend ue dr hf).continuous
  have hDi : ∀ a : k0, D (i a) = f a := fun a =>
    IsDenseInducing.extend_eq (ue.isDenseInducing dr) hf.continuous a
  refine ⟨D, fun x => ?_, fun c j => ?_, fun j x => ?_⟩
  · refine DenseRange.induction_on dr x ?_ (fun a => ?_)
    · exact isClosed_eq ((continuous_constantCoeff K).comp hDc) continuous_subtype_val
    · rw [hDi, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hfcoeff]
      have h0 : ∀ c : RatFunc Fq, CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) 0 c = c := fun c => by
        rw [CarlitzAxSchanuelB.hasseDerivRat, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constantCoeff_taylorHom]
      rw [h0, ← he, RingEquiv.apply_symm_apply]
      rfl
  · have : (⟨algebraMap (RatFunc Fq) K c, algebraMap_mem_kinfField c⟩ : kinfField Fq K) =
        i (e c) := rfl
    rw [this, hDi, hfcoeff, RingEquiv.symm_apply_apply]
  · refine DenseRange.induction_on dr x ?_ (fun a => ?_)
    · exact isClosed_le (continuous_norm.comp ((continuous_coeff K j).comp hDc))
        (continuous_norm.comp continuous_subtype_val)
    · rw [hDi]
      exact hfb j a

/-- **PE-P7c-1. A period of the expected size in `k_∞(λ)`.** `π̃ = λθ∏_{i≥1}(1 - θ^{1-q^i})^{-1}`:
the product converges in `k_∞` and has norm one, so `‖π̃‖ = ‖θ‖‖λ‖`, i.e. `‖π̃‖^{q-1} = q^q`, and
`e_C(π̃) = 0` (Goss 1996, Thm 3.2.8; concrete `Ω` version: `Carlitz.fundamentalPeriod`,
`Verified/Carlitz/Period/FundamentalPeriod.lean`, and `Verified/Carlitz/Algebraic/AlgPeriodRelation.lean`). -/
theorem exists_period_kinfLambda (lam : K) (hlam : lam ^ (Fintype.card Fq - 1) = -theta Fq K) :
    ∃ π ∈ kinfLambda Fq K lam, carlitzHyperExp (Fq := Fq) 0 π = 0 ∧
      ‖π‖ ^ (Fintype.card Fq - 1) = (Fintype.card Fq : ℝ) ^ Fintype.card Fq := by
  obtain ⟨Hk, hHcl, hHn, hexp⟩ := exists_carlitzPeriod_closure Fq lam hlam
  have hHk : Hk ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hHn; exact zero_ne_one hHn
  have hcl : ∀ x : K, x ∈ closure (Set.range (algebraMap (RatFunc Fq) K)) →
      x ∈ kinfField Fq K := by
    intro x hx
    show x ∈ closure ((algebraMap (RatFunc Fq) K).fieldRange : Set K)
    rwa [RingHom.coe_fieldRange]
  have hinv : Hk⁻¹ ∈ kinfField Fq K := inv_mem (hcl Hk hHcl)
  refine ⟨theta Fq K * lam * Hk⁻¹, ?_, by rwa [← div_eq_mul_inv], ?_⟩
  · refine mul_mem (mul_mem (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Or.inr rfl))) (Algebra.subset_adjoin (Or.inl ?_))
    show Hk⁻¹ ∈ closure ((algebraMap (RatFunc Fq) K).range : Set K)
    rw [RingHom.coe_range]
    have : Hk⁻¹ ∈ closure ((algebraMap (RatFunc Fq) K).fieldRange : Set K) := hinv
    rwa [RingHom.coe_fieldRange] at this
  · have hq : 1 ≤ Fintype.card Fq := Fintype.card_pos
    have hlamn : ‖lam‖ ^ (Fintype.card Fq - 1) = (Fintype.card Fq : ℝ) := by
      rw [← norm_pow, hlam, norm_neg, CinfField.norm_theta]
    rw [norm_mul, norm_mul, norm_inv, hHn, inv_one, mul_one, CinfField.norm_theta, mul_pow, hlamn,
      ← pow_succ]
    congr 1
    omega

/-- **PE-P7c-2. `ker e_C = 𝔽_q[θ] π` for a period `π` of norm `q^{q/(q-1)}`.** Route as in
`Carlitz.expΩ_eq_zero_iff` (`Verified/Carlitz/Algebraic/AlgPeriodKernel.lean`), redone in `K`:
`e_C` is injective on the ball `‖u‖^{q-1} ≤ q` (`‖e_C(u) - u‖ < ‖u‖`), the `q^n` values
`e_C(aπ/θ^n)`, `deg a < n`, are all the roots of `φ_{θ^n}`, and for `e_C(z) = 0` one compares
`z/θ^n` with these. -/
theorem carlitz_kernel_eq (π : K) (hπ : carlitzHyperExp (Fq := Fq) 0 π = 0)
    (hπn : ‖π‖ ^ (Fintype.card Fq - 1) = (Fintype.card Fq : ℝ) ^ Fintype.card Fq)
    (ϖ : K) (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0) :
    ∃ a : Polynomial Fq, ϖ = algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a) * π :=
  carlitz_kernel_eq_proof π hπ hπn ϖ hper

/-- **PE-P7c. Every Carlitz period lies in `k_∞(λ)`** (from PE-P7c-1 and PE-P7c-2). -/
theorem period_mem_kinfLambda (lam : K) (hlam : lam ^ (Fintype.card Fq - 1) = -theta Fq K)
    (ϖ : K) (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0) : ϖ ∈ kinfLambda Fq K lam := by
  obtain ⟨π, hπA, hπ0, hπn⟩ := exists_period_kinfLambda lam hlam
  obtain ⟨a, rfl⟩ := carlitz_kernel_eq π hπ0 hπn ϖ hper
  exact mul_mem (Subalgebra.algebraMap_mem _ _) hπA

end Kinf

/-! ### Bounded Hensel extension over a complete normed subfield -/

/-- **PE-P7b. Bounded extension to a finite separable extension of a complete field.** Let
`F` be a complete nontrivially normed field with `K` a normed `F`-algebra, `L/F` finite separable
inside `K`, and `τ : F → K⟦w⟧` with `τ ≡ id mod w` and bounded coefficients. Then the Hensel
extension `ψ : L → K⟦w⟧` (`exists_liftPowerSeries_of_separable`) has bounded coefficients.
Route: write `x = ∑ c_i b_i` in a basis; the coordinates are continuous linear (finite dimension
over a complete field), hence bounded, and `ψ x = ∑ τ(c_i) ψ(b_i)`. -/
theorem exists_bounded_liftPowerSeries {K : Type*} [NormedField K] {F : Type*}
    [NontriviallyNormedField F] [CompleteSpace F] [NormedAlgebra F K]
    (L : IntermediateField F K) [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (τ : F →+* PowerSeries K) (hτ0 : ∀ c, PowerSeries.constantCoeff (τ c) = algebraMap F K c)
    (hτb : ∀ j : ℕ, ∃ M : ℝ, ∀ c : F, ‖PowerSeries.coeff j (τ c)‖ ≤ M * ‖c‖) :
    ∃ ψ : L →+* PowerSeries K, (∀ c : F, ψ (algebraMap F L c) = τ c) ∧
      (∀ x : L, PowerSeries.constantCoeff (ψ x) = (x : K)) ∧
      ∀ j : ℕ, ∃ M : ℝ, ∀ x : L, ‖PowerSeries.coeff j (ψ x)‖ ≤ M * ‖(x : K)‖ := by
  classical
  obtain ⟨ψ, hψτ, hψ0⟩ := exists_liftPowerSeries_of_separable (F := F) (L := L) τ
    L.val.toRingHom (fun c => hτ0 c)
  refine ⟨ψ, hψτ, hψ0, fun j => ?_⟩
  let b := Module.finBasis F L
  -- coordinates are bounded
  have hcoord : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ x : L, ‖b.coord i x‖ ≤ C * ‖x‖ := fun i =>
    SemilinearMapClass.bound_of_continuous (b.coord i)
      (b.coord i).continuous_of_finiteDimensional
  choose C hC0 hC using hcoord
  choose M hM using hτb
  -- `ψ x = ∑ τ(c_i) ψ(b_i)`
  have hexp : ∀ x : L, ψ x = ∑ i, τ (b.repr x i) * ψ (b i) := by
    intro x
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, hψτ]
  let B : ℝ := ∑ i, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
    |M p.1| * C i * ‖PowerSeries.coeff p.2 (ψ (b i))‖
  refine ⟨B, fun x => ?_⟩
  rw [hexp x, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  have h1 : ‖PowerSeries.coeff p.1 (τ (b.repr x i))‖ ≤ |M p.1| * (C i * ‖(x : K)‖) := by
    refine (hM p.1 _).trans ?_
    have hc : ‖b.repr x i‖ ≤ C i * ‖x‖ := by simpa using hC i x
    calc M p.1 * ‖b.repr x i‖ ≤ |M p.1| * ‖b.repr x i‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |M p.1| * (C i * ‖x‖) := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ = |M p.1| * (C i * ‖(x : K)‖) := rfl
  calc ‖PowerSeries.coeff p.1 (τ (b.repr x i))‖ * ‖PowerSeries.coeff p.2 (ψ (b i))‖
      ≤ |M p.1| * (C i * ‖(x : K)‖) * ‖PowerSeries.coeff p.2 (ψ (b i))‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = |M p.1| * C i * ‖PowerSeries.coeff p.2 (ψ (b i))‖ * ‖(x : K)‖ := by ring

section KinfAssembly

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

theorem norm_theta_kinf : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta

/-- `k_∞` is a nontrivially normed field (`‖θ‖ = q > 1`). -/
noncomputable instance kinfField.instNontriviallyNormedField :
    NontriviallyNormedField (kinfField Fq K) where
  __ := SubfieldClass.toNormedField (kinfField Fq K)
  non_trivial := ⟨⟨theta Fq K, algebraMap_mem_kinfField _⟩, by
    show 1 < ‖theta Fq K‖
    rw [norm_theta_kinf]
    exact_mod_cast Fintype.one_lt_card⟩

/-- `k_∞` is complete (closed in the complete field `K`). -/
instance kinfField.instCompleteSpace : CompleteSpace (kinfField Fq K) := by
  have : CompleteSpace K := CinfField.complete (Fq := Fq)
  exact (Subfield.isClosed_topologicalClosure _).completeSpace_coe

/-- `K` is a normed `k_∞`-algebra. -/
noncomputable instance kinfField.instNormedAlgebra : NormedAlgebra (kinfField Fq K) K where
  __ := (inferInstance : Algebra (kinfField Fq K) K)
  norm_smul_le c x := by
    show ‖(c : K) * x‖ ≤ ‖c‖ * ‖x‖
    rw [norm_mul]
    rfl

/-- `λ` is integral and separable over `k_∞`. -/
theorem isSeparable_lam_kinf (lam : K) (hlam : lam ^ (Fintype.card Fq - 1) = -theta Fq K) :
    IsSeparable (kinfField Fq K) lam := by
  classical
  set F := kinfField Fq K
  set q := Fintype.card Fq
  have hq : 1 < q := Fintype.one_lt_card
  let θF : F := ⟨theta Fq K, algebraMap_mem_kinfField _⟩
  have hθ : θF ≠ 0 := by
    intro h
    have : theta Fq K = 0 := congrArg Subtype.val h
    have h1 : ‖theta Fq K‖ = (q : ℝ) := norm_theta_kinf
    rw [this, norm_zero] at h1
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    linarith
  have hcard : ((q : ℕ) : K) = 0 := by
    have : ((q : ℕ) : Fq) = 0 := FiniteField.cast_card_eq_zero Fq
    have h2 := congrArg (fun x : Fq => algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) x)) this
    simpa using h2
  have hn : ((q - 1 : ℕ) : F) ≠ 0 := by
    intro h
    have h' : ((q - 1 : ℕ) : K) = 0 := by
      have := congrArg (fun x : F => (x : K)) h
      simpa using this
    rw [Nat.cast_sub (by omega), hcard] at h'
    simp at h'
  have hsep : (X ^ (q - 1) - C (-θF) : F[X]).Separable :=
    separable_X_pow_sub_C (-θF) hn (neg_ne_zero.2 hθ)
  have hroot : aeval lam (X ^ (q - 1) - C (-θF) : F[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hlam]
    show -theta Fq K - ((-θF : F) : K) = 0
    simp [θF]
  have hint : IsIntegral F lam := by
    refine ⟨X ^ (q - 1) - C (-θF), monic_X_pow_sub_C _ (by omega), ?_⟩
    rwa [← Polynomial.aeval_def]
  exact hsep.of_dvd (minpoly.dvd F lam hroot)

/-- `kinfLambda` (a `k`-subalgebra) has the same elements as `k_∞(λ)`. -/
theorem mem_kinfLambda_iff (lam : K) (hlam : lam ^ (Fintype.card Fq - 1) = -theta Fq K)
    (x : K) : x ∈ kinfLambda Fq K lam ↔
      x ∈ IntermediateField.adjoin (kinfField Fq K) {lam} := by
  classical
  have hint : IsIntegral (kinfField Fq K) lam := (isSeparable_lam_kinf lam hlam).isIntegral
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact IntermediateField.algebraMap_mem _ (⟨y, hy⟩ : kinfField Fq K)
      · rw [Set.mem_singleton_iff.1 hy]
        exact IntermediateField.mem_adjoin_simple_self _ _
    | algebraMap c =>
      exact IntermediateField.algebraMap_mem _
        (⟨algebraMap (RatFunc Fq) K c, algebraMap_mem_kinfField c⟩ : kinfField Fq K)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  · intro hx
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact Algebra.subset_adjoin (Or.inr rfl)
    | algebraMap c => exact Algebra.subset_adjoin (Or.inl c.2)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz

/-- **PE-P7 assembly** (`exists_hyperDeriv_kinfLambda`, from PE-P7a, PE-P7b and PE-P7c). -/
theorem exists_hyperDeriv_kinfLambda_proof (lam : K)
    (hlam : lam ^ (Fintype.card Fq - 1) = -theta Fq K) :
    ∃ D : HyperDeriv Fq (kinfLambda Fq K lam), D.Bounded ∧
      ∀ ϖ : K, carlitzHyperExp (Fq := Fq) 0 ϖ = 0 → ϖ ∈ kinfLambda Fq K lam := by
  classical
  set F := kinfField Fq K
  let L : IntermediateField F K := IntermediateField.adjoin F {lam}
  have hsep := isSeparable_lam_kinf lam hlam
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hsep.isIntegral
  have : Algebra.IsSeparable F L :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F K).2 hsep
  obtain ⟨D0, hD00, hD0k, hD0b⟩ := exists_hyperDeriv_kinfField (Fq := Fq) (K := K)
  obtain ⟨ψ, hψτ, hψ0, hψb⟩ := exists_bounded_liftPowerSeries L D0 hD00
    (fun j => ⟨1, fun c => by rw [one_mul]; exact hD0b j c⟩)
  have hmem : ∀ x : kinfLambda Fq K lam, (x : K) ∈ L := fun x =>
    (mem_kinfLambda_iff lam hlam x).1 x.2
  let D : kinfLambda Fq K lam →+* PowerSeries K :=
    { toFun := fun x => ψ ⟨x, hmem x⟩
      map_one' := by rw [← map_one ψ]; rfl
      map_mul' := fun x y => by rw [← map_mul ψ]; rfl
      map_zero' := by rw [← map_zero ψ]; rfl
      map_add' := fun x y => by rw [← map_add ψ]; rfl }
  refine ⟨⟨D, fun f => hψ0 _, fun c j => ?_⟩, fun j => ?_, period_mem_kinfLambda lam hlam⟩
  · show PowerSeries.coeff j (ψ ⟨algebraMap (RatFunc Fq) K c, _⟩) = _
    have : (⟨algebraMap (RatFunc Fq) K c, hmem (algebraMap (RatFunc Fq) _ c)⟩ : L) =
        algebraMap F L ⟨algebraMap (RatFunc Fq) K c, algebraMap_mem_kinfField c⟩ := rfl
    rw [this, hψτ, hD0k]
  · obtain ⟨M, hM⟩ := hψb j
    exact ⟨M, fun f => hM _⟩

end KinfAssembly

end

end DenisAxSchanuel
