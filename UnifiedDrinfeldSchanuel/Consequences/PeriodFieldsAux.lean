module

public import UnifiedDrinfeldSchanuel.Foundations.DefsE
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCReshapeObs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Helpers for PE-F4a2 (opus-f4)

Helpers for `periodField_obs_isAlgebraic_of_span` (`Consequences/PeriodFields.lean`,
§`sec:consequences`, "Several period fields"): Lemmas `isog`, `reshape` (observation level,
`reshape_obs`) and eq. `midentity` chain the observations of `φ_i` at `ξ_i` to those of
`ψ_λ` at `u_i`, and the observations of `ψ_λ` at a period to the joint period field `P`.
-/

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

/-- Algebraicity over an intermediate field `Z ⊇ P ⊇ k` through a field generated over `k`. -/
theorem pf4_isAlgebraic_tower_adjoin {k P L : Type*} [Field k] [Field P] [Field L] [Algebra k P]
    [Algebra k L] [Algebra P L] [IsScalarTower k P L] (Z : IntermediateField P L) (T : Set L)
    {x : L} (hT : ∀ t ∈ T, IsAlgebraic Z t)
    (hx : IsAlgebraic (IntermediateField.adjoin k T) x) : IsAlgebraic Z x := by
  set Zk := Z.restrictScalars k
  have conv : ∀ y : L, IsAlgebraic Z y ↔ IsAlgebraic Zk y := fun y => Iff.rfl
  set M := algebraicClosure Zk L
  have hle : IntermediateField.adjoin k T ≤ (M.restrictScalars k) := by
    rw [IntermediateField.adjoin_le_iff]
    intro t ht
    exact mem_algebraicClosure_iff.2 ((conv t).1 (hT t ht))
  let _ : Algebra (IntermediateField.adjoin k T) M :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (IntermediateField.adjoin k T) M L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : IsAlgebraic M x := hx.extendScalars (IntermediateField.inclusion_injective hle)
  exact (conv x).2 (h2.restrictScalars Zk)

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

omit [CinfField Fq K] in
/-- Observations depend only on the image of the argument in `S` (`valAt_congr_arith`). -/
theorem obsAt_congr_arith {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime]
    (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) (len : ℕ) (x y : FormalArg K n)
    (hxy : x.toS 𝔭 = y.toS 𝔭) :
    obsAt arithEv1 𝔭 ψ len x = obsAt arithEv1 𝔭 ψ len y := by
  funext idx
  rcases idx with _ | _ | ⟨a, j⟩ <;>
    simp only [obsAt, valAt_congr_arith 𝔭 ψ hs x y hxy]

/-- `e · c = (e c)` for constant arguments. -/
theorem constArg_smul {n : ℕ} (e w : K) :
    (constArg w : FormalArg K n).smul e = constArg (e * w) := by
  simp [constArg, FormalArg.smul]

/-- `c^m` for constant arguments. -/
theorem constArg_pow {n : ℕ} (w : K) (m : ℕ) (hm : m ≠ 0) :
    (constArg w : FormalArg K n).pow m hm = constArg (w ^ m) := by
  simp [constArg, FormalArg.pow, hm]

/-- A morphism maps periods to periods: `e_ψ(P_0 ω) = P(e_φ(ω)) = 0`. -/
theorem isMorphG_kerExp {φ ψ : DrinfeldData Fq K} {P : ℕ → K} (hP : IsMorphG φ ψ P) {ω : K}
    (hω : ω ∈ φ.kerExp) : P 0 * ω ∈ ψ.kerExp := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have h := IsMorphism.eval_expVal ((isMorphG_iff φ ψ P).1 hP) ω
  have hω' : φ.expVal ω = 0 := hω
  show ψ.expVal (P 0 * ω) = 0
  rw [← h, hω']
  have hq : Fintype.card Fq ≠ 0 := Fintype.card_ne_zero
  simp [zero_pow (pow_ne_zero _ hq)]

/-- Lemmas `reshape` and `isog`: the observations of `φ_i` at `ξ_i` and those of `ψ_λ` (length
`b_i`) at `u_i` generate algebraically equivalent fields over `k`. -/
theorem obs_equiv_normArg {F : Family Fq K} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] (i : Fin F.n) :
    AlgEquivalent (RatFunc Fq) (obsAt arithEv1 𝔭 (F.φ i) (F.l i) (F.arg c i))
      (obsAt arithEv1 𝔭 (cd.ψ (cd.cls i)) (cd.b i) (normArg cd c i)) :=
  (reshape_obs (N i) 𝔭 (F.l i) (F.arg c i)).trans
    (isog_obs (cd.iso_morph i) (cd.iso_ne i) 𝔭 _ _)

/-- The same with the class given as a variable. -/
theorem obs_normArg_isAlgebraic {F : Family Fq K} {N : ∀ i, NormData (F.φ i)}
    (cd : ClassData F N) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (i' : Fin F.n) (lam : Fin cd.ℓ) (h : cd.cls i' = lam) (j : ObsIdxAt (cd.ψ lam) (cd.b i')) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc Fq)
        (Set.range (obsAt arithEv1 𝔭 (F.φ i') (F.l i') (F.arg c i'))))
      (obsAt arithEv1 𝔭 (cd.ψ lam) (cd.b i') (normArg cd c i') j) := by
  subst h
  exact (obs_equiv_normArg cd c 𝔭 i').2 j

omit [CinfField Fq K] in
/-- Length-one observations of `φ_i` at a period lie in the joint period field. -/
theorem obsAt_period_mem {F : Family Fq K} (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (i : Fin F.n) {ω : K} (hω : ω ∈ (F.φ i).kerExp) (len : ℕ) (hlen : len = 1)
    (j : ObsIdxAt (F.φ i) len) :
    obsAt arithEv1 𝔭 (F.φ i) len (constArg ω) j ∈ F.jointPeriodFieldL 𝔭 := by
  subst hlen
  have h1 := obsAt_const (F.φ i) 𝔭 1 ω j
  refine ⟨obsConst (F.φ i) 1 ω j, IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, ω, hω, j, rfl⟩),
    ?_⟩
  change algebraMap K (F.L 𝔭) _ = _
  exact (IsScalarTower.algebraMap_apply K (F.S 𝔭) (F.L 𝔭) _).trans h1.symm

/-- **Periods of `ψ_λ`.** The observations of `ψ_{cls i}` of length `b_i` at a period are
algebraic over the joint period field `P`. Route: reverse isogeny `ψ_λ → φ_i^♮` (Lemma `isog`),
eq. `midentity` (`Λ_{φ^♮} = Λ_{φ'}^m`), Lemma `reshape` (`reshape_obs_nat`), reverse isogeny
`φ_i' → φ_i` (Lemma `isog`); periods go to periods. -/
theorem period_obs_isAlgebraic {F : Family Fq K} (hl : ∀ i, F.l i = 1)
    {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] (i : Fin F.n) {ω : K}
    (hω : ω ∈ (cd.ψ (cd.cls i)).kerExp) (idx : ObsIdxAt (cd.ψ (cd.cls i)) (cd.b i)) :
    IsAlgebraic (F.jointPeriodFieldL 𝔭)
      (obsAt arithEv1 𝔭 (cd.ψ (cd.cls i)) (cd.b i) (constArg ω) idx) := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  set P := F.jointPeriodFieldL 𝔭
  obtain ⟨Q, -, -, -, hQ, hQne, -⟩ := exists_reverse_isogeny_phi (cd.iso_morph i) (cd.iso_ne i)
  have hw0 := isMorphG_kerExp hQ hω
  rw [midentity_lattice (N i)] at hw0
  obtain ⟨w, hw, hw0eq⟩ := hw0
  have hPne : (N i).P ≠ 0 := fun h => by simpa [h] using (N i).P_zero
  obtain ⟨Q', -, -, -, hQ', hQ'ne, -⟩ := exists_reverse_isogeny_phi (N i).P_morph hPne
  have hω' := isMorphG_kerExp hQ' hw
  -- level 3: `φ_i` at `Q'_0 w`
  have h3 : ∀ t ∈ Set.range (obsAt arithEv1 𝔭 (F.φ i) (F.l i) (constArg (Q' 0 * w))),
      IsAlgebraic P t := by
    rintro _ ⟨j, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, obsAt_period_mem 𝔭 i hω' (F.l i) (hl i) j⟩ : P)
  -- level 2: `φ_i'` at `w`
  have h2 : ∀ t ∈ Set.range (obsAt arithEv1 𝔭 (N i).φ' (F.l i) (constArg w)),
      IsAlgebraic P t := by
    rintro _ ⟨j, rfl⟩
    have := (isog_obs hQ' hQ'ne 𝔭 (F.l i) (constArg w)).1 j
    rw [constArg_smul] at this
    exact pf4_isAlgebraic_tower_adjoin P _ h3 this
  -- level 1: `φ_i^♮` at `w^m = Q_0 ω`
  have h1 : ∀ t ∈ Set.range (obsAt arithEv1 𝔭 (N i).φnat (cd.b i) (constArg (Q 0 * ω))),
      IsAlgebraic P t := by
    rintro _ ⟨j, rfl⟩
    have := (reshape_obs_nat (N i) 𝔭 (F.l i) (constArg w)).2 j
    rw [constArg_pow, ← hw0eq] at this
    exact pf4_isAlgebraic_tower_adjoin P _ h2 this
  have := (isog_obs hQ hQne 𝔭 (cd.b i) (constArg ω)).1 idx
  rw [constArg_smul] at this
  exact pf4_isAlgebraic_tower_adjoin P _ h1 this

end

end DenisAxSchanuel
