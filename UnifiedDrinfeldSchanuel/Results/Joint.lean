module

public import UnifiedDrinfeldSchanuel.Defs
public import UnifiedDrinfeldSchanuel.Bridge.DrinfeldModules
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCUpper

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 11.1: the transcendence degree of the generating functions

The statements, in the definitions of `Defs.lean`, of Theorem 11.1 (`joint`): eq. `exactfunc`,
which says that the transcendence degree over `L(t)` of the functional columns equals
`Δ = g + ∑_λ n_λ ∑_{j ≥ 1} d_{λj}`, and its consequence that `Δ` does not depend on the choices of
normalizations and isogeny class data. Transcendence degrees are stated in the finite-subset form
used throughout: some `Δ` columns are algebraically independent, and every algebraically
independent set of columns has at most `Δ` elements. The upper bound holds without `H_Pink` and
`H_Tate`. The lower bound, and hence the equality and the independence of `Δ`, use them. Each
statement is proved from the development through `Bridge/DrinfeldModules.lean`.
-/

namespace UnifiedDrinfeldSchanuel

open Family
open scoped RatFunc

universe w

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **Theorem 11.1 (`joint`), upper bound of eq. `exactfunc`, setting (N).** For every choice of
normalizations `N` and isogeny class data `cd`, at most `Δ = g + ∑_λ n_λ ∑_{j ≥ 1} d_{λj}`
(`DeltaN`) of the functional columns `𝒢_{φ_i,l_i}(ξ_i)` are algebraically independent over `L(t)`
inside `L((t))`. Does not assume `H_Pink` or `H_Tate`. -/
theorem joint_upper_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] (s : Finset F.FunIdx)
    (hind : AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
        LaurentSeries (F.L 𝔭)))) :
    s.card ≤ cd.DeltaN c 𝔭 := by
  have h := DenisAxSchanuel.joint_functional_upper_arith F.toLab hs (fun i => (N i).toLab)
    cd.toLab c 𝔭 s ((DenisAxSchanuel.release_algebraicIndependent_funCol_iff F (arithEv c) 𝔭 s).2
      hind)
  rwa [DenisAxSchanuel.release_deltaN_eq] at h

/-- **Theorem 11.1 (`joint`), upper bound of eq. `exactfunc`, setting (F).** At most
`Δ = ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` (`DeltaF`) of the functional columns `𝒢_{φ_i,l_i}(x_i)` are
algebraically independent over `L(t)`. Does not assume `H_Pink` or `H_Tate`. -/
theorem joint_upper_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (N : ∀ i, NormData (F.φ i)) (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] (s : Finset F.FunIdx)
    (hind : AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j.1) :
        LaurentSeries (F.L 𝔭)))) :
    s.card ≤ cd.DeltaF (fun _ => (0 : C)) 𝔭 :=
  DenisAxSchanuel.joint_functional_upper_rel F.toLab (fun i => (N i).toLab) cd.toLab 𝔭 s
    ((DenisAxSchanuel.release_algebraicIndependent_funCol_iff F relEv 𝔭 s).2 hind)

/-- **Theorem 11.1 (`joint`), eq. `exactfunc` as two bounds, setting (N).** Let `K`, `φ_i`, `l_i`, `ξ_i`, `N`
and `cd` be as in `mainA_drinfeld_arith`. The transcendence degree over `L(t)` of the functional
columns `𝒢_{φ_i,l_i}(ξ_i)` inside `L((t))` equals `Δ = g + ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` (`DeltaN`):
some `Δ` of the columns are algebraically independent over `L(t)`, and every algebraically
independent set of columns has at most `Δ` elements. Assumes `H_Pink` and `H_Tate` in the
universe of `K`. -/
theorem joint_bounds_arith {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    (∃ s : Finset F.FunIdx, s.card = cd.DeltaN c 𝔭 ∧ AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
        LaurentSeries (F.L 𝔭)))) ∧
    ∀ s : Finset F.FunIdx, AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
        LaurentSeries (F.L 𝔭))) → s.card ≤ cd.DeltaN c 𝔭 := by
  refine ⟨?_, fun s hind => joint_upper_arith F hs N cd c 𝔭 s hind⟩
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.joint_functional_arith
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab hs (fun i => (N i).toLab) cd.toLab c 𝔭
  exact ⟨s, by rw [hs', DenisAxSchanuel.release_deltaN_eq],
    (DenisAxSchanuel.release_algebraicIndependent_funCol_iff F (arithEv c) 𝔭 s).1 hind⟩

/-- **Theorem 11.1 (`joint`), eq. `exactfunc` as two bounds, setting (F).** With `C`, `φ_i`, `l_i`, `N` and `cd`
as in `mainA_drinfeld_rel`, the transcendence degree over `L(t)` of the functional columns
`𝒢_{φ_i,l_i}(x_i)` equals `Δ = ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` (`DeltaF`). Assumes `H_Pink` and
`H_Tate` in the universe of `C`. -/
theorem joint_bounds_rel {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    (∃ s : Finset F.FunIdx, s.card = cd.DeltaF (fun _ => (0 : C)) 𝔭 ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j.1) :
        LaurentSeries (F.L 𝔭)))) ∧
    ∀ s : Finset F.FunIdx, AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j.1) :
        LaurentSeries (F.L 𝔭))) → s.card ≤ cd.DeltaF (fun _ => (0 : C)) 𝔭 := by
  refine ⟨?_, fun s hind => joint_upper_rel F N cd 𝔭 s hind⟩
  obtain ⟨s, hs', hind⟩ := DenisAxSchanuel.joint_functional_rel
    (DenisAxSchanuel.release_H_Pink_toLab hP) (DenisAxSchanuel.release_H_Tate_toLab hT)
    F.toLab hs (fun i => (N i).toLab) cd.toLab 𝔭
  exact ⟨s, hs', (DenisAxSchanuel.release_algebraicIndependent_funCol_iff F relEv 𝔭 s).1 hind⟩

/-- **Theorem 11.1 (`joint`), independence of `Δ`, setting (N).** The number
`Δ = g + ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` (`DeltaN`) does not depend on the choices: any two choices of
normalizations and isogeny class data `(N, cd)` and `(N', cd')` give the same value. Assumes
`H_Pink` and `H_Tate`. -/
theorem delta_indep_arith {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq) (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1)
    (N : ∀ i, NormData (F.φ i)) (cd : ClassData F N)
    (N' : ∀ i, NormData (F.φ i)) (cd' : ClassData F N') (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    cd.DeltaN c 𝔭 = cd'.DeltaN c 𝔭 := by
  obtain ⟨⟨s, hs1, hi⟩, hle⟩ := joint_bounds_arith hP hT F hs N cd c 𝔭
  obtain ⟨⟨s', hs1', hi'⟩, hle'⟩ := joint_bounds_arith hP hT F hs N' cd' c 𝔭
  exact le_antisymm (hs1 ▸ hle' s hi) (hs1' ▸ hle s' hi')

/-- **Theorem 11.1 (`joint`), independence of `Δ`, setting (F).** The number
`Δ = ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` (`DeltaF`) is the same for any two choices of normalizations and
isogeny class data. Assumes `H_Pink` and `H_Tate`. -/
theorem delta_indep_rel {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq) (F : Family Fq C) (hs : ∀ i, (F.φ i).s = 1)
    (N : ∀ i, NormData (F.φ i)) (cd : ClassData F N)
    (N' : ∀ i, NormData (F.φ i)) (cd' : ClassData F N')
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    cd.DeltaF (fun _ => (0 : C)) 𝔭 = cd'.DeltaF (fun _ => (0 : C)) 𝔭 := by
  obtain ⟨⟨s, hs1, hi⟩, hle⟩ := joint_bounds_rel hP hT F hs N cd 𝔭
  obtain ⟨⟨s', hs1', hi'⟩, hle'⟩ := joint_bounds_rel hP hT F hs N' cd' 𝔭
  exact le_antisymm (hs1 ▸ hle' s hi) (hs1' ▸ hle s' hi')

/-- **Theorem 11.1 (`joint`), setting (N).** With `K`, `φ_i`, `ξ_i`, `N`, `cd` as in
`mainA_drinfeld_arith`, the transcendence degree over `L(t)` of the functional columns
`𝒢_{φ_i,l_i}(ξ_i)` equals `Δ = g + ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` (`DeltaN`): some `Δ` columns are
algebraically independent over `L(t)` and every algebraically independent set of columns has at
most `Δ` elements. Moreover `Δ` does not depend on the choices: every other choice `(N', cd')` of
normalizations and isogeny class data gives the same value. Assumes `H_Pink` and `H_Tate`. -/
theorem joint_exact_arith {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    (∃ s : Finset F.FunIdx, s.card = cd.DeltaN c 𝔭 ∧ AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
        LaurentSeries (F.L 𝔭)))) ∧
    (∀ s : Finset F.FunIdx, AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
        LaurentSeries (F.L 𝔭))) → s.card ≤ cd.DeltaN c 𝔭) ∧
    ∀ (N' : ∀ i, NormData (F.φ i)) (cd' : ClassData F N'), cd'.DeltaN c 𝔭 = cd.DeltaN c 𝔭 :=
  ⟨(joint_bounds_arith hP hT F hs N cd c 𝔭).1, (joint_bounds_arith hP hT F hs N cd c 𝔭).2,
    fun N' cd' => delta_indep_arith hP hT F hs N' cd' N cd c 𝔭⟩

/-- **Theorem 11.1 (`joint`), setting (F).** The same for `C` algebraically closed and
`ξ_i = x_i`, with `Δ = ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` (`DeltaF`). Assumes `H_Pink` and `H_Tate`. -/
theorem joint_exact_rel {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    (∃ s : Finset F.FunIdx, s.card = cd.DeltaF (fun _ => (0 : C)) 𝔭 ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j.1) :
        LaurentSeries (F.L 𝔭)))) ∧
    (∀ s : Finset F.FunIdx, AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j.1) :
        LaurentSeries (F.L 𝔭))) → s.card ≤ cd.DeltaF (fun _ => (0 : C)) 𝔭) ∧
    ∀ (N' : ∀ i, NormData (F.φ i)) (cd' : ClassData F N'),
      cd'.DeltaF (fun _ => (0 : C)) 𝔭 = cd.DeltaF (fun _ => (0 : C)) 𝔭 :=
  ⟨(joint_bounds_rel hP hT F hs N cd 𝔭).1, (joint_bounds_rel hP hT F hs N cd 𝔭).2,
    fun N' cd' => delta_indep_rel hP hT F hs N' cd' N cd 𝔭⟩

end UnifiedDrinfeldSchanuel
