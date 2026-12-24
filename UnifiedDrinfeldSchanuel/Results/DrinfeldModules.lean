module

public import UnifiedDrinfeldSchanuel.Defs
public import UnifiedDrinfeldSchanuel.Bridge.DrinfeldModules
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCMain
public import UnifiedDrinfeldSchanuel.Consequences.Periods
public import UnifiedDrinfeldSchanuel.Consequences.Intersections
public import UnifiedDrinfeldSchanuel.Consequences.PeriodFields

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 1(a), several period fields, Corollary 5 and Corollary 7

The statements, in the definitions of `Defs.lean`, of Theorem 1(a) in settings (N) and (F), of
the bounds with several period fields (Section 13), of Corollary 5 (Carlitz periods) and of
Corollary 7 (analytic subvarieties of graphs), with the supporting statements that
normalizations and isogeny class data exist and that the period contribution is finite.
Theorem 1(a) and the period field bounds assume `H_Pink` and `H_Tate`. Each statement is proved
from the development through `Bridge/DrinfeldModules.lean`.
-/

namespace UnifiedDrinfeldSchanuel

open Family
open scoped RatFunc

universe w

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Theorem 1(a) -/

/-- **Theorem 1(a) (`thm:main`), setting (N).** Let `K` be a `C_∞`-like field, `φ_1, …, φ_n`
Drinfeld modules over `𝔽_q[T]` with coefficients algebraic over `k`, lengths `l_i ≥ 1` and
arguments `ξ_i = c_i + x_i` in the formal family `S = K⟦X⟧/𝔭`. For every choice of
normalizations `N` and isogeny classes `cd`, and every `h ≤ dim S`, some `h + Δ` of the
observations `𝒴_{φ_i,l_i}(ξ_i)` are algebraically independent over `k`, where
`Δ = g + ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` (`DeltaN`). Assumes Pink's open image theorem and the Tate
conjecture for Drinfeld modules over finitely generated fields in the universe of `K`. -/
theorem mainA_drinfeld_arith {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx, s.card = h + cd.DeltaN c 𝔭 ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.mainA_drinfeld_arith_assembly
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab hs (fun i => (N i).toLab) cd.toLab c 𝔭 h hh
  refine ⟨s, by rw [hs', DenisAxSchanuel.release_deltaN_eq], ?_⟩
  rwa [DenisAxSchanuel.release_obs_eq] at hind

/-- **Theorem 1(a) (`thm:main`), setting (F).** `C` algebraically closed, `ξ_i = x_i`: some
`h + Δ` observations are algebraically independent over `C`, where `g = 0`, `P_λ = 0` and
`Δ = ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` (`DeltaF`). Assumes `H_Pink` and `H_Tate` in the universe of
`C`. -/
theorem mainA_drinfeld_rel {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx, s.card = h + cd.DeltaF (fun _ => (0 : C)) 𝔭 ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.mainA_drinfeld_rel_assembly
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab hs (fun i => (N i).toLab) cd.toLab 𝔭 h hh
  refine ⟨s, hs', ?_⟩
  rwa [DenisAxSchanuel.release_obs_eq] at hind

/-! ### Supporting statements for Theorem 1(a) -/

/-- **Normalizations exist** (§`sec:norm`): every Drinfeld module over `𝔽_q[T]` with coefficients
in an algebraically closed field has a normalization, so Theorem 1(a) is not vacuous. -/
theorem exists_normData {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (hs : φ.s = 1) : Nonempty (NormData φ) :=
  (DenisAxSchanuel.exists_normData φ.toLab hs).map NormData.ofLab

/-- **Isogeny classes exist** (§`ssec:intro-main`): for every family and every choice of
normalizations there is a choice of classes, representatives and isogenies. -/
theorem exists_classData {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (N : ∀ i, NormData (F.φ i)) : Nonempty (ClassData F N) :=
  (DenisAxSchanuel.exists_classData F.toLab (fun i => (N i).toLab)).map ClassData.ofLab

/-- **The period term `g` is finite** (Lemma 9.1 `isog`), so `gPeriod` (a `toNat`) is the
transcendence degree itself. -/
theorem gPeriod_finite {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {F : Family Fq K} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N) (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    Algebra.trdeg (RatFunc Fq) (cd.periodField c 𝔭) < Cardinal.aleph0 := by
  rw [← DenisAxSchanuel.release_periodField_eq]
  exact DenisAxSchanuel.gPeriod_finite cd.toLab c 𝔭

/-- **`dim_{E_φ} k Λ_φ = r / [E_φ : k]`** (§`ssec:intro-drinfeld`), stated as
`dim_{E_φ} (E_φ-span of Λ_φ) · [E_φ : k] = r`. -/
theorem endField_period_dim {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (φ : DrinfeldData Fq K) (hs : φ.s = 1) :
    Module.finrank (endField φ) (Submodule.span (endField φ) φ.kerExp) *
      Module.finrank (RatFunc Fq) (endField φ) = φ.r := by
  have h := DenisAxSchanuel.endField_period_dim φ.toLab hs
  rw [DenisAxSchanuel.release_kerExp_eq] at h
  exact h

/-! ### Several period fields -/

/-- **Several period fields, first display (§13).** Setting (N), all lengths one. With `P` the
joint field of periods and quasi-periods of the `φ_i` (over `k̄`), some `h + R*` observations
are algebraically independent over `P`, `R* = ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` (so
`trdeg_k P(𝒴) ≥ trdeg_k P + h + R*`). Assumes `H_Pink` and `H_Tate`. -/
theorem periodField_obs_arith {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (hl : ∀ i, F.l i = 1)
    (N : ∀ i, NormData (F.φ i)) (cd : ClassData F N) (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx, s.card = h + sumD cd c 𝔭 (cd.periodSpace 𝔭) ∧
      AlgebraicIndependent (F.jointPeriodFieldL 𝔭) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.periodField_obs_arith_assembly
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab hs hl (fun i => (N i).toLab) cd.toLab c 𝔭 h hh
  refine ⟨s, ?_, ?_⟩
  · rw [hs', show cd.toLab.periodSpace 𝔭 = cd.periodSpace 𝔭 from
      funext (DenisAxSchanuel.release_periodSpace_eq cd 𝔭)]
    rfl
  · rw [DenisAxSchanuel.release_obs_eq, DenisAxSchanuel.release_jointPeriodFieldL_eq] at hind
    exact hind

/-- **Several period fields, eq. (19) `familyend` (§13).** Retaining only the arguments and
the exponential values: some `h + ∑_λ d_λ` of `ξ_i` (index `inl i`) and `e_{φ_i}(ξ_i)` (index
`inr i`) are algebraically independent over the joint period field `P`, with
`d_λ = d_{λ1}`. Assumes `H_Pink` and `H_Tate`. -/
theorem periodField_exp_arith {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (hl : ∀ i, F.l i = 1)
    (N : ∀ i, NormData (F.φ i)) (cd : ClassData F N) (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ Fin F.n),
      s.card = h + ∑ lam, dCount (cd.W c 𝔭 lam 1) (cd.periodSpace 𝔭 lam) ∧
      AlgebraicIndependent (F.jointPeriodFieldL 𝔭) (fun j : s => match j.1 with
        | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩) := by
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.periodField_exp_arith_assembly
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab hs hl (fun i => (N i).toLab) cd.toLab c 𝔭 h hh
  refine ⟨s, ?_, ?_⟩
  · rw [hs', show cd.toLab.periodSpace 𝔭 = cd.periodSpace 𝔭 from
      funext (DenisAxSchanuel.release_periodSpace_eq cd 𝔭)]
    rfl
  · rw [DenisAxSchanuel.release_obs_eq, DenisAxSchanuel.release_jointPeriodFieldL_eq] at hind
    convert hind using 1
    funext j
    rcases j with ⟨j | j, hj⟩ <;> rfl

/-! ### Corollary 5 (`cor:periods`) -/

section Periods

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- **A nonzero Carlitz period is transcendental over `k`** (used in the proof of Corollary 5;
Wade 1941). -/
theorem carlitz_period_transcendental (ϖ : K) (hϖ0 : ϖ ≠ 0)
    (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0) : Transcendental (RatFunc Fq) ϖ :=
  DenisAxSchanuel.carlitz_period_transcendental_assembly ϖ hϖ0
    (by rw [← DenisAxSchanuel.release_carlitzHyperExp_eq]; exact hper)

/-- **Corollary 5 (`cor:periods`), last assertion.** `e_C(1)` and a nonzero Carlitz period are
algebraically independent over `k`, for every `q`. -/
theorem carlitz_period_ec_one (ϖ : K) (hϖ0 : ϖ ≠ 0)
    (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0) :
    AlgebraicIndependent (RatFunc Fq) ![ϖ, carlitzHyperExp (Fq := Fq) 0 1] := by
  rw [DenisAxSchanuel.release_carlitzHyperExp_eq]
  exact DenisAxSchanuel.carlitz_period_ec_one_assembly ϖ hϖ0
    (by rw [← DenisAxSchanuel.release_carlitzHyperExp_eq]; exact hper)

/-- **Corollary 5 (`cor:periods`).** Let `α_1, …, α_n` be algebraic over `k` and linearly
independent over `k`, and `l_0, l_1, …, l_n ≥ 0`. For every bounded hyperderivative extension
`D` on a `k`-subalgebra `A ⊆ K` and every nonzero period `ϖ ∈ A` of `e_C`, the hyperderivatives
`ϖ^{(a)}` (`a < l_0`, the coefficient of `w^a` in `D ϖ`) and the values `e_C^{[a]}(α_i)`
(`a < l_i`) are algebraically independent over `k`. -/
theorem carlitz_periods {A : Subalgebra (RatFunc Fq) K} (D : HyperDeriv Fq A)
    (hD : D.Bounded) (ϖ : K) (hϖA : ϖ ∈ A) (hϖ0 : ϖ ≠ 0)
    (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0)
    (n : ℕ) (α : Fin n → K) (hα_alg : ∀ i, IsAlgebraic (RatFunc Fq) (α i))
    (hα : LinearIndependent (RatFunc Fq) α) (l0 : ℕ) (l : Fin n → ℕ) :
    AlgebraicIndependent (RatFunc Fq) (fun j : Fin l0 ⊕ (Σ i : Fin n, Fin (l i)) => match j with
      | Sum.inl a => PowerSeries.coeff a.1 (D.toHom ⟨ϖ, hϖA⟩)
      | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (α i)) := by
  have h := DenisAxSchanuel.carlitz_periods_assembly D.toLab hD ϖ hϖA hϖ0
    (by rw [← DenisAxSchanuel.release_carlitzHyperExp_eq]; exact hper) n α hα_alg hα l0 l
  rw [← DenisAxSchanuel.release_carlitzHyperExp_eq] at h
  convert h using 1
  funext j
  rcases j with a | ⟨i, a⟩ <;> rfl

/-- **Corollary 5 (`cor:periods`), second assertion.** A nonzero Carlitz period and all its
hyperderivatives are algebraically independent over `k` (Maurischat 2022, Theorem 0.1). -/
theorem carlitz_period_hyperderivs {A : Subalgebra (RatFunc Fq) K} (D : HyperDeriv Fq A)
    (hD : D.Bounded) (ϖ : K) (hϖA : ϖ ∈ A) (hϖ0 : ϖ ≠ 0)
    (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0) :
    AlgebraicIndependent (RatFunc Fq) (fun a : ℕ => PowerSeries.coeff a (D.toHom ⟨ϖ, hϖA⟩)) :=
  DenisAxSchanuel.carlitz_period_hyperderivs_assembly D.toLab hD ϖ hϖA hϖ0
    (by rw [← DenisAxSchanuel.release_carlitzHyperExp_eq]; exact hper)

/-- **Non-vacuity of Corollary 5: Maurischat's hyperderivatives on `k_∞(λ_θ)`.** For `λ` with
`λ^{q-1} = -θ` there is a bounded hyperderivative extension on `F₁ = k_∞(λ)`, and every period
of `e_C` lies in `F₁`. -/
theorem exists_hyperDeriv_kinfLambda (lam : K)
    (hlam : lam ^ (Fintype.card Fq - 1) = -theta Fq K) :
    ∃ D : HyperDeriv Fq (kinfLambda Fq K lam), D.Bounded ∧
      ∀ ϖ : K, carlitzHyperExp (Fq := Fq) 0 ϖ = 0 → ϖ ∈ kinfLambda Fq K lam := by
  obtain ⟨D, hD, hmem⟩ := DenisAxSchanuel.exists_hyperDeriv_kinfLambda_assembly lam hlam
  refine ⟨D.toRelease, hD, fun ϖ hϖ => hmem ϖ ?_⟩
  rw [← DenisAxSchanuel.release_carlitzHyperExp_eq]
  exact hϖ

end Periods

/-! ### Corollary 7 (`cor:intersections`) -/

/-- **Corollary 7 (`cor:intersections`).** Let `𝒯 = K⟨U/ρ⟩` be the affinoid algebra of a closed
polydisc with radii in `|K^×|`, `I` an ideal of `k̄[U, φ]` (`W = V(I)`, coordinates `U_i` and
`φ_{i,a} = e_{r_i}^{[a]}(U_i)`, `a < l_i`) and `𝔓` a prime of `𝒯` (`Y = V(𝔓)`) containing
`P(U, φ(U))` for every `P ∈ I`. If for every `r` the `U_i` with `r_i = r` are linearly
independent over `k_r` on `Y`, then `dim Y + l_1 + ⋯ + l_n ≤ dim W`. -/
theorem analytic_graph_dim {K : Type*} [NormedField K] [IsUltrametricDist K]
    [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {n : ℕ} (r : Fin n → ℕ) (hr : ∀ i, 0 < r i) (l : Fin n → ℕ)
    (ρ : Fin n → ℝ) (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i)
    (I : Ideal (MvPolynomial (graphCoord n l) (algebraicClosure (RatFunc Fq) K)))
    (𝔓 : Ideal (polydiscRing K ρ)) [𝔓.IsPrime]
    (hI : ∀ P ∈ I, ∀ f : polydiscRing K ρ,
      (f : MvPowerSeries (Fin n) K) = graphEval (Fq := Fq) K r l P → f ∈ 𝔓)
    (hlin : LinIndepOnPrime Fq ρ r 𝔓) :
    ringKrullDim (polydiscRing K ρ ⧸ 𝔓) + ((∑ i, l i : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (graphCoord n l) (algebraicClosure (RatFunc Fq) K) ⧸ I) :=
  DenisAxSchanuel.analytic_graph_dim_assembly r hr l ρ hρ I 𝔓
    (fun P hP f hf => hI P hP f (by rw [hf, DenisAxSchanuel.release_graphEval_eq])) hlin

end UnifiedDrinfeldSchanuel
