module

public import UnifiedDrinfeldSchanuel.Defs
public import UnifiedDrinfeldSchanuel.Bridge.Families
public import UnifiedDrinfeldSchanuel.Transfer.SecondAssertion
public import UnifiedDrinfeldSchanuel.Denis.PhaseB
public import UnifiedDrinfeldSchanuel.Denis.Iterations

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 8, Theorem 1(b), Corollary 3 and Corollary 6

The statements, in the definitions of `Defs.lean`, of both assertions of Theorem 8 (from
functions to numbers) in settings (N) and (F), of Theorem 1(b) and Corollary 3 (the Carlitz
exponentials of several ranks) and of Corollary 6 (iterated exponentials). Each is proved from
the development through `Bridge/Families.lean`.
-/

namespace UnifiedDrinfeldSchanuel

open Family
open scoped RatFunc

universe u

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### `thm:transfer`, first assertion -/

/-- **Theorem 8 (`thm:transfer`), first assertion, setting (F).** Let `C` be an algebraically
closed field containing `k`, `S = C⟦X_1,…,X_n⟧/𝔭` with `𝔭` prime, `L = Frac(S)` and
`ξ_i = x_i = X_i mod 𝔭`. If `D₀` entries of the functional columns `𝒢_{φ_i,l_i}(ξ_i)` are
algebraically independent over `L(t)` inside `L((t))`, then for every `h ≤ dim S` some `h + D₀`
of the observations `𝒴_{φ_i,l_i}(ξ_i)` are algebraically independent over `C`. Equivalently,
`trdeg_C C(𝒴) ≥ dim S + trdeg_{L(t)} L(t)(𝒢)`. -/
theorem transfer_relative {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    (D₀ : ℕ) (hD : ∃ s : Finset F.FunIdx, s.card = D₀ ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j.1) :
          LaurentSeries (F.L 𝔭)))) :
    ∃ s : Finset F.ObsIdx, s.card = h + D₀ ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  obtain ⟨s, hs, hind⟩ := @DenisAxSchanuel.theoremA_relative_proof _ _ _ _ _ _ _ F.toLab 𝔭
    ‹𝔭.IsPrime› h hh D₀
    ((congrArg (fun f : F.FunIdx → PowerSeries (F.L 𝔭) => ∃ s : Finset F.FunIdx, s.card = D₀ ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (f j.1) : LaurentSeries (F.L 𝔭))))
      (DenisAxSchanuel.release_funCol_eq F relEv 𝔭)).mpr hD)
  exact ⟨s, hs, (congrArg (fun f : F.ObsIdx → F.L 𝔭 => AlgebraicIndependent C (fun j : s => f j.1))
      (DenisAxSchanuel.release_obs_eq F relEv 𝔭)).mp hind⟩

/-- **Theorem 8 (`thm:transfer`), first assertion, setting (N).** Let `K` be a `C_∞`-like field
(`CinfField`, for instance `C_∞`), `S = K⟦X_1,…,X_n⟧/𝔭` with `𝔭` prime, `L = Frac(S)` and
`ξ_i = c_i + x_i` with centres `c_i ∈ K`. If `D₀` entries of the functional columns
`𝒢_{φ_i,l_i}(ξ_i)` are algebraically independent over `L(t)` inside `L((t))`, then for every
`h ≤ dim S` some `h + D₀` of the observations `𝒴_{φ_i,l_i}(ξ_i)` are algebraically independent
over `k`. Equivalently, `trdeg_k k(𝒴) ≥ dim S + trdeg_{L(t)} L(t)(𝒢)`. -/
theorem transfer_arithmetic {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    (D₀ : ℕ) (hD : ∃ s : Finset F.FunIdx, s.card = D₀ ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
          LaurentSeries (F.L 𝔭)))) :
    ∃ s : Finset F.ObsIdx, s.card = h + D₀ ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  obtain ⟨s, hs, hind⟩ := @DenisAxSchanuel.theoremA_arithmetic_proof _ _ _ _ _ _ _ F.toLab c 𝔭
    ‹𝔭.IsPrime› h hh D₀
    ((congrArg (fun f : F.FunIdx → PowerSeries (F.L 𝔭) => ∃ s : Finset F.FunIdx, s.card = D₀ ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (f j.1) : LaurentSeries (F.L 𝔭))))
      (DenisAxSchanuel.release_funCol_eq F (arithEv c) 𝔭)).mpr hD)
  exact ⟨s, hs, (congrArg
      (fun f : F.ObsIdx → F.L 𝔭 => AlgebraicIndependent (RatFunc Fq) (fun j : s => f j.1))
      (DenisAxSchanuel.release_obs_eq F (arithEv c) 𝔭)).mp hind⟩

/-! ### `thm:transfer`, second assertion -/

/-- **Theorem 8 (`thm:transfer`), second assertion, setting (N).** Let `K`, `S`, `ξ` be as in
`transfer_arithmetic`. Let `D_j` (`j ∈ J`) be entire power series in the input variables whose
coefficients lie in one finite extension of `k` (`FiniteCoeffs`, `AlgEntire`), with
`D_j(ξ) ≠ 0`, that is, `D_j(c + X) ∉ 𝔭`. Suppose that for every `C_∞`-like field `M`, every
`k`-embedding `ι` of the algebraic closure of `k` in `K` into `M` and every `u ∈ M^n` with
`D_j(u) ≠ 0` for all `j`, some `d` entries of `𝒢_{φ_i,l_i}(u_i)` are algebraically independent
over `M(t)` (`NumColHyp`). Then for every `h ≤ dim S` some `h + d` of the observations
`𝒴_{φ_i,l_i}(ξ_i)` are algebraically independent over `k`. The fields `M` range over the
universe of `K`, which only weakens the hypothesis. -/
theorem transfer2_arithmetic {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    {J : Type*} (D : J → MvPowerSeries (Fin F.n) K)
    (hDfin : FiniteCoeffs Fq D) (hDent : ∀ j, AlgEntire.{u, u} Fq (D j))
    (hDξ : ∀ j, shiftSeries c (D j) ∉ 𝔭)
    (d : ℕ) (hd : F.NumColHyp.{u, u} Fq D d) :
    ∃ s : Finset F.ObsIdx, s.card = h + d ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  obtain ⟨s, hs, hind⟩ := @DenisAxSchanuel.theoremA2_arithmetic_proof _ _ _ _ _ _ _ F.toLab c 𝔭
    ‹𝔭.IsPrime› h hh _ D hDfin
    (fun j => (DenisAxSchanuel.release_algEntire_iff (D j)).1 (hDent j)) hDξ d
    ((DenisAxSchanuel.release_numColHyp_iff F D d).1 hd)
  exact ⟨s, hs, (congrArg
      (fun f : F.ObsIdx → F.L 𝔭 => AlgebraicIndependent (RatFunc Fq) (fun j : s => f j.1))
      (DenisAxSchanuel.release_obs_eq F (arithEv c) 𝔭)).mp hind⟩

/-- **Theorem 8 (`thm:transfer`), second assertion, setting (F).** Same as
`transfer2_arithmetic` with `C` algebraically closed containing `k`, `ξ_i = x_i`,
`D_j(ξ) = D_j mod 𝔭` and base field `C`. The field `C` carries no norm, so the series `D_j` are
entire through their transports to `C_∞`-like fields (`AlgEntire`). -/
theorem transfer2_relative {C : Type u} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    {J : Type*} (D : J → MvPowerSeries (Fin F.n) C)
    (hDfin : FiniteCoeffs Fq D) (hDent : ∀ j, AlgEntire.{u, u} Fq (D j))
    (hDξ : ∀ j, D j ∉ 𝔭)
    (d : ℕ) (hd : F.NumColHyp.{u, u} Fq D d) :
    ∃ s : Finset F.ObsIdx, s.card = h + d ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  obtain ⟨s, hs, hind⟩ := @DenisAxSchanuel.theoremA2_relative_proof _ _ _ _ _ _ _ F.toLab 𝔭
    ‹𝔭.IsPrime› h hh _ D hDfin
    (fun j => (DenisAxSchanuel.release_algEntire_iff (D j)).1 (hDent j)) hDξ d
    ((DenisAxSchanuel.release_numColHyp_iff F D d).1 hd)
  exact ⟨s, hs, (congrArg (fun f : F.ObsIdx → F.L 𝔭 => AlgebraicIndependent C (fun j : s => f j.1))
      (DenisAxSchanuel.release_obs_eq F relEv 𝔭)).mp hind⟩

/-! ### `thm:main`(b) and `cor:carlitz` -/

/-- **Theorem 1(b) (`thm:main`), setting (N).** Every `φ_i` is the Carlitz module `C^{(r_i)}`
(`carlitzRankData`). With `K`, `S`, `ξ` as in `transfer_arithmetic`, for every `h ≤ dim S` some
`h + Δ` of the observations `𝒴_{C^{(r_i)},l_i}(ξ_i)` are algebraically independent over `k`,
where `Δ = ∑_r ∑_{j≥1} dim_{k_r} Span_{k_r}{ξ_i : r_i = r, l_i ≥ j}` and
`k_r = 𝔽_{q^r}(θ)` (`carlitzDelta`). -/
theorem mainB_carlitz_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (F : Family Fq K) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankData (Fq := Fq) (C := K) (r i) (hr i))
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx,
      s.card = h + carlitzDelta (Fq := Fq) r F.l (fun i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩) ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  obtain ⟨s, hs, hind⟩ := @DenisAxSchanuel.mainB_carlitz_arith_proof _ _ _ _ _ _ _ F.toLab r hr
    (fun i => (congrArg DrinfeldData.toLab (hφ i)).trans
      (DenisAxSchanuel.release_carlitzRankData_toLab (r i) (hr i))) c 𝔭 ‹𝔭.IsPrime› h hh
  exact ⟨s, hs, (congrArg
      (fun f : F.ObsIdx → F.L 𝔭 => AlgebraicIndependent (RatFunc Fq) (fun j : s => f j.1))
      (DenisAxSchanuel.release_obs_eq F (arithEv c) 𝔭)).mp hind⟩

/-- **Theorem 1(b) (`thm:main`), setting (F).** Same as `mainB_carlitz_arith` with `C`
algebraically closed containing `k`, `ξ_i = x_i` and base field `C`. -/
theorem mainB_carlitz_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankData (Fq := Fq) (C := C) (r i) (hr i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx,
      s.card = h + carlitzDelta (Fq := Fq) r F.l (fun i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩) ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  obtain ⟨s, hs, hind⟩ := @DenisAxSchanuel.mainB_carlitz_rel_proof _ _ _ _ _ _ _ F.toLab r hr
    (fun i => (congrArg DrinfeldData.toLab (hφ i)).trans
      (DenisAxSchanuel.release_carlitzRankData_toLab_F (r i) (hr i))) 𝔭 ‹𝔭.IsPrime› h hh
  exact ⟨s, hs, (congrArg (fun f : F.ObsIdx → F.L 𝔭 => AlgebraicIndependent C (fun j : s => f j.1))
      (DenisAxSchanuel.release_obs_eq F relEv 𝔭)).mp hind⟩

/-- **Corollary 3 (`cor:carlitz`, Schanuel and Ax for Carlitz exponentials), setting (N).**
With the hypotheses of `mainB_carlitz_arith`,
`trdeg_k k(ξ_i, e_{r_i}^{[a]}(ξ_i) : i, 0 ≤ a < l_i) ≥ h + Δ`: some `h + Δ` elements among the
`ξ_i` (index `inl i`) and the `e_{r_i}^{[a]}(ξ_i)` (index `inr ⟨i, a⟩`, `Family.hyperObs`) are
algebraically independent over `k`. -/
theorem carlitz_schanuel_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankData (Fq := Fq) (C := K) (r i) (hr i))
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i))),
      s.card = h + carlitzDelta (Fq := Fq) r F.l (fun i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩) ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => match j.1 with
        | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr ⟨i, a⟩ => F.hyperObs r (arithEv c) 𝔭 i a.1) := by
  obtain ⟨s, hs, hind⟩ := @DenisAxSchanuel.carlitz_schanuel_arith_proof _ _ _ _ _ _ _ F.toLab r hr
    (fun i => (congrArg DrinfeldData.toLab (hφ i)).trans
      (DenisAxSchanuel.release_carlitzRankData_toLab (r i) (hr i))) c 𝔭 ‹𝔭.IsPrime› h hh
  refine ⟨s, hs, (congrArg (fun f : s → F.L 𝔭 => AlgebraicIndependent (RatFunc Fq) f) ?_).mp hind⟩
  funext j
  rcases j with ⟨j | ⟨i, a⟩, hj⟩
  · rfl
  · exact congrFun (congrFun
      (DenisAxSchanuel.release_hyperObs_eq F r (DenisAxSchanuel.arithEv c) 𝔭) i) a.1

/-- **Corollary 3 (`cor:carlitz`), setting (F).** Same as `carlitz_schanuel_arith` with `C`
algebraically closed containing `k`, `ξ_i = x_i` and base field `C`. -/
theorem carlitz_schanuel_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankData (Fq := Fq) (C := C) (r i) (hr i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i))),
      s.card = h + carlitzDelta (Fq := Fq) r F.l (fun i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩) ∧
      AlgebraicIndependent C (fun j : s => match j.1 with
        | Sum.inl i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr ⟨i, a⟩ => F.hyperObs r relEv 𝔭 i a.1) := by
  obtain ⟨s, hs, hind⟩ := @DenisAxSchanuel.carlitz_schanuel_rel_proof _ _ _ _ _ _ _ F.toLab r hr
    (fun i => (congrArg DrinfeldData.toLab (hφ i)).trans
      (DenisAxSchanuel.release_carlitzRankData_toLab_F (r i) (hr i))) 𝔭 ‹𝔭.IsPrime› h hh
  refine ⟨s, hs, (congrArg (fun f : s → F.L 𝔭 => AlgebraicIndependent C f) ?_).mp hind⟩
  funext j
  rcases j with ⟨j | ⟨i, a⟩, hj⟩
  · rfl
  · exact congrFun (congrFun
      (DenisAxSchanuel.release_hyperObs_eq F r DenisAxSchanuel.relEv 𝔭) i) a.1

/-! ### `cor:iterations` -/

/-- **Corollary 6 (`cor:iterations`, iterated exponentials).** Let `z_0 = 1` and
`z_{i+1} = e_C(z_i)` in a `C_∞`-like field, where `e_C = carlitzHyperExp 0` is the Carlitz
exponential. Then `z_1,…,z_n` are algebraically independent over `k` for every `n`. -/
theorem iterated_exponentials {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (z : ℕ → K) (hz0 : z 0 = 1)
    (hz : ∀ i, z (i + 1) = carlitzHyperExp (Fq := Fq) 0 (z i)) (n : ℕ) :
    AlgebraicIndependent (RatFunc Fq) (fun i : Fin n => z (i + 1)) := by
  rw [DenisAxSchanuel.release_carlitzHyperExp_eq] at hz
  exact DenisAxSchanuel.iterated_exponentials_proof z hz0 hz n

end UnifiedDrinfeldSchanuel
