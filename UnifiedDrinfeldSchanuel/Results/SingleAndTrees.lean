module

public import UnifiedDrinfeldSchanuel.Defs
public import UnifiedDrinfeldSchanuel.Bridge.SingleAndTrees
public import UnifiedDrinfeldSchanuel.Consequences.Single
public import UnifiedDrinfeldSchanuel.Consequences.Trees

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Corollary 4 and Corollary 9

The statements, in the definitions of `Defs.lean`, of the three inequalities of Corollary 4 for
a single Drinfeld module over `𝔽_q[T]` in settings (N) and (F), with the existence of the
hyperderivative extension used in the third, and of Corollary 9 (trees of values). They assume
`H_Pink` and `H_Tate`, and are proved from the development through
`Bridge/SingleAndTrees.lean`.
-/

namespace UnifiedDrinfeldSchanuel

open Family
open scoped RatFunc

universe w

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Corollary 4 (`cor:single`) -/

/-- **Corollary 4 (`cor:single`), first inequality (eq. (18) `one`), setting (N).** Let `φ` be a
Drinfeld module of rank `r` over `𝔽_q[T]` with endomorphism field `E = E_φ`, used for every
argument, and let `ρ_j` be the dimension of the `E`-span of the arguments `ξ_i` with `l_i ≥ j`.
Then some `h + r ∑_{j ≥ 1} ρ_j` of the observations `𝒴_{φ,l_i}(ξ_i)` are algebraically
independent over `k`. Assumes `H_Pink` and `H_Tate`. -/
theorem single_rank_arith {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (φ : DrinfeldData Fq K) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx, s.card = h + φ.r * F.singleSum φ c 𝔭 ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.single_rank_arith_assembly
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab φ.toLab hs (fun i => congrArg DrinfeldData.toLab (hφ i)) c 𝔭 h hh
  refine ⟨s, hs', ?_⟩
  rwa [DenisAxSchanuel.release_obs_eq] at hind

/-- **Corollary 4 (`cor:single`), first inequality, setting (F)** (`ξ_i = x_i`, base `C`
algebraically closed). Assumes `H_Pink` and `H_Tate`. -/
theorem single_rank_rel {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx, s.card = h + φ.r * F.singleSum φ (fun _ => 0) 𝔭 ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.single_rank_rel_assembly
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab φ.toLab hs (fun i => congrArg DrinfeldData.toLab (hφ i)) 𝔭 h hh
  refine ⟨s, hs', ?_⟩
  rwa [DenisAxSchanuel.release_obs_eq] at hind

/-- **Corollary 4 (`cor:single`), second inequality, setting (N).** Some `h + ρ_1` of the
arguments `ξ_i` (index `inl i`) and the exponential values `e_φ(ξ_i)` (index `inr i`) are
algebraically independent over `k`. Assumes `H_Pink` and `H_Tate`. -/
theorem single_exp_arith {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (φ : DrinfeldData Fq K) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ Fin F.n), s.card = h + F.argSpanRank (endField φ) c 𝔭 1 ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => match j.1 with
        | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩) := by
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.single_exp_arith_assembly
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab φ.toLab hs (fun i => congrArg DrinfeldData.toLab (hφ i)) c 𝔭 h hh
  refine ⟨s, hs', ?_⟩
  rw [DenisAxSchanuel.release_obs_eq] at hind
  convert hind using 1
  funext j
  rcases j with ⟨j | j, hj⟩ <;> rfl

/-- **Corollary 4 (`cor:single`), second inequality, setting (F).** Assumes `H_Pink` and
`H_Tate`. -/
theorem single_exp_rel {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ Fin F.n), s.card = h + F.argSpanRank (endField φ) (fun _ => 0) 𝔭 1 ∧
      AlgebraicIndependent C (fun j : s => match j.1 with
        | Sum.inl i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr i => F.obs relEv 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩) := by
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.single_exp_rel_assembly
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab φ.toLab hs (fun i => congrArg DrinfeldData.toLab (hφ i)) 𝔭 h hh
  refine ⟨s, hs', ?_⟩
  rw [DenisAxSchanuel.release_obs_eq] at hind
  convert hind using 1
  funext j
  rcases j with ⟨j | j, hj⟩ <;> rfl

/-- **Corollary 4 (`cor:single`), third inequality, setting (N).** If the coefficients of `φ`
are separable over `k`, then for the (unique) hyperderivative extension `D` on `k(κ)` some
`h + ∑_{j ≥ 1} ρ_j` of the arguments `ξ_i` (index `inl i`) and the values `e_φ^{[a]}(ξ_i)`,
`a < l_i` (index `inr ⟨i, a⟩`; `e_φ^{[a]}` has the coefficients `hyperExpCoeff φ D a`) are
algebraically independent over `k`. Assumes `H_Pink` and `H_Tate`. -/
theorem single_sep_arith {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (φ : DrinfeldData Fq K) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i))), s.card = h + F.singleSum φ c 𝔭 ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => match j.1 with
        | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr ⟨i, a⟩ => F.addVal (arithEv c) 𝔭 φ.Q0 (φ.hyperExpCoeff D a.1) i) := by
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.single_sep_arith_assembly
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab φ.toLab hs (fun i => congrArg DrinfeldData.toLab (hφ i)) hsep D.toLab c 𝔭 h hh
  refine ⟨s, hs', ?_⟩
  rw [DenisAxSchanuel.release_obs_eq] at hind
  convert hind using 1
  funext j
  rcases j with ⟨j | ⟨i, a⟩, hj⟩
  · rfl
  · change _ = F.toLab.addVal (arithEv c) 𝔭 φ.toLab.Q0 (φ.toLab.hyperExpCoeff D.toLab a.1) i
    rw [DenisAxSchanuel.release_hyperExpCoeff_eq]
    rfl

/-- **Corollary 4 (`cor:single`), third inequality, setting (F).** Assumes `H_Pink` and
`H_Tate`. -/
theorem single_sep_rel {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i))),
      s.card = h + F.singleSum φ (fun _ => 0) 𝔭 ∧
      AlgebraicIndependent C (fun j : s => match j.1 with
        | Sum.inl i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr ⟨i, a⟩ => F.addVal relEv 𝔭 φ.Q0 (φ.hyperExpCoeff D a.1) i) := by
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.single_sep_rel_assembly
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab φ.toLab hs (fun i => congrArg DrinfeldData.toLab (hφ i)) hsep D.toLab 𝔭 h hh
  refine ⟨s, hs', ?_⟩
  rw [DenisAxSchanuel.release_obs_eq] at hind
  convert hind using 1
  funext j
  rcases j with ⟨j | ⟨i, a⟩, hj⟩
  · rfl
  · change _ = F.toLab.addVal relEv 𝔭 φ.toLab.Q0 (φ.toLab.hyperExpCoeff D.toLab a.1) i
    rw [DenisAxSchanuel.release_hyperExpCoeff_eq]
    rfl

/-- **Non-vacuity of the third inequality of Corollary 4.** If the coefficients of `φ` are
separable over `k`, the hyperderivatives `θ ↦ θ + w` extend to `k(κ)` (Hensel's lemma for the
separable minimal polynomial of a primitive element). -/
theorem exists_hyperDeriv_sep {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) :
    Nonempty (HyperDeriv Fq φ.coeffField.toSubalgebra) :=
  (DenisAxSchanuel.exists_hyperDeriv_sep φ.toLab hsep).map DenisAxSchanuel.HyperDeriv.toRelease

/-! ### Corollary 9 (`cor:trees`) -/

/-- **Corollary 9 (`cor:trees`, trees of values).** Let `φ` be a Drinfeld module over `𝔽_q[T]`
with endomorphism field `E`, `α_1, …, α_m` algebraic over `k` and linearly independent over `E`
(the roots), and `len` a positive length at every vertex. The children of a vertex `u` of
length `l` are the `r l` outputs `e_φ(u), F_1(u), …, F_{r-1}(u)` and the entries of
`𝒟_t^{[a]}G_{φ,u}(θ)`, `1 ≤ a < l` (`treeOutput`). The values at all vertices other than the
roots (paths of length `≥ 2`) are algebraically independent over
`B_φ = k̄(𝒴_{φ,l}(w) : e_φ(w) ∈ k̄, l ≥ 1)`. Assumes `H_Pink` and `H_Tate`. -/
theorem tree_values {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (φ : DrinfeldData Fq K) (hs : φ.s = 1)
    {m : ℕ} (α : Fin m → K) (hα_alg : ∀ i, IsAlgebraic (RatFunc Fq) (α i))
    (hα : LinearIndependent (endField φ) α)
    (len : List ℕ → ℕ) (hlen : ∀ p, IsTreeVertex m φ.r len p → 0 < len p) :
    AlgebraicIndependent φ.treeBaseField
      (fun p : {p : List ℕ // IsTreeVertex m φ.r len p ∧ 2 ≤ p.length} => φ.treeVal α p.1) := by
  have h := DenisAxSchanuel.tree_values_assembly
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    φ.toLab hs α hα_alg hα len
    (by rw [DenisAxSchanuel.release_isTreeVertex_eq]; exact hlen)
  rw [DenisAxSchanuel.release_treeBaseField_eq, DenisAxSchanuel.release_treeVal_eq,
    DenisAxSchanuel.release_isTreeVertex_eq] at h
  exact h

end UnifiedDrinfeldSchanuel
