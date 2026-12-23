module

public import UnifiedDrinfeldSchanuel.Foundations.GaussNorm
public import UnifiedDrinfeldSchanuel.Carlitz.Field.Leaves

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Gauss fields and interpolation (tasks A2, A3)

Preprint `body.tex`, §`sec:gauss`: Definition `def:gauss`, Lemma `lem:gaussbasic`,
Lemma `lem:interpolation`.

Frozen definition (owner): `GaussField 𝔽 L h`, a norm-based restatement of `def:gauss`.
`𝔽` is the finite field `𝔽_Q`, `L` a complete discretely valued field with `𝔽 → L`, `θ ∈ L`
with `‖θ‖ = q > 1`, and `ζ_1,…,ζ_h` of norm one. "Residues algebraically independent over `𝔽`"
is `‖P(ζ)‖ = 1` for nonzero `P ∈ 𝔽[z]` (coefficients have norm one). "Residue field finite over
`𝔽(ζ̄)`" is: finitely many `w_j` in the unit ball span the residue field over `𝔽(ζ̄)`.
-/

namespace DenisAxSchanuel

open MvPolynomial
open scoped NormedField Valued

/-- A Gauss field of dimension `h` (`def:gauss`). -/
structure GaussField (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] (L : Type*) [NormedField L]
    [Algebra 𝔽 L] (h : ℕ) where
  θ : L
  ζ : Fin h → L
  ultrametric : IsUltrametricDist L
  complete : CompleteSpace L
  one_lt_norm_theta : 1 < ‖θ‖
  norm_const : ∀ c : 𝔽, c ≠ 0 → ‖algebraMap 𝔽 L c‖ = 1
  /-- discrete value group `‖θ‖^{ℤ/e}` -/
  discrete : ∃ e : ℕ, 1 ≤ e ∧ ∀ x : L, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖θ‖ ^ ((n : ℝ) / e)
  norm_zeta : ∀ i, ‖ζ i‖ = 1
  /-- residues of the `ζ_i` are algebraically independent over `𝔽` -/
  residue_indep : ∀ P : MvPolynomial (Fin h) 𝔽, P ≠ 0 → ‖aeval ζ P‖ = 1
  /-- residue field finite over `𝔽(ζ̄)` -/
  residue_finite : ∃ (d : ℕ) (w : Fin d → L), (∀ j, ‖w j‖ ≤ 1) ∧
    ∀ x : L, ‖x‖ ≤ 1 → ∃ (D : MvPolynomial (Fin h) 𝔽) (P : Fin d → MvPolynomial (Fin h) 𝔽),
      D ≠ 0 ∧ ‖aeval ζ D * x - ∑ j, aeval ζ (P j) * w j‖ < 1

namespace GaussField

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {L : Type*} [NormedField L] [Algebra 𝔽 L] {h : ℕ}

/-- The marking `δ₀ = (θ, ζ_1, …, ζ_h)`. -/
def marking (G : GaussField 𝔽 L h) : Fin (h + 1) → L := Fin.cons G.θ G.ζ

/-! ### Helper lemmas for A2b -/

section A2bResidueHelpers
variable {M : Type*} [NormedField M] [IsUltrametricDist M]

private lemma a2b_memO_iff (x : M) : x ∈ 𝒪[M] ↔ ‖x‖ ≤ 1 := by
  change x ∈ (NormedField.valuation (K := M)).integer ↔ _
  rw [Valuation.mem_integer_iff, NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]

private lemma a2b_residue_zero_iff {x : M} (hx : x ∈ 𝒪[M]) :
    IsLocalRing.residue 𝒪[M] (⟨x, hx⟩ : 𝒪[M]) = 0 ↔ ‖x‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  change ¬ IsUnit (⟨x, hx⟩ : 𝒪[M]) ↔ ‖x‖ < 1
  rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  change NormedField.valuation (K := M) x < 1 ↔ ‖x‖ < 1
  rw [NormedField.valuation_apply, ← NNReal.coe_lt_one, coe_nnNorm]

private lemma a2b_residue_ne_zero_of_norm_eq_one {x : M} (hx : x ∈ 𝒪[M]) (hn : ‖x‖ = 1) :
    IsLocalRing.residue 𝒪[M] (⟨x, hx⟩ : 𝒪[M]) ≠ 0 := by
  intro h0
  have h := a2b_residue_zero_iff (x := x) hx
  linarith [h.mp h0]

end A2bResidueHelpers

section A2bMoreHelpers
variable {F : Type*} [NormedField F]

private lemma a2b_norm_eq_one_of_pow_eq_one {x : F} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) :
    ‖x‖ = 1 := by
  have h : ‖x‖ ^ n = 1 := by rw [← norm_pow, hx, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) (Nat.pos_iff_ne_zero.mp hn)).mp h

private lemma a2b_norm_sum_le {ι : Type*} [IsUltrametricDist F]
    (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a t))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

private lemma a2b_norm_sum_lt {ι : Type*} [IsUltrametricDist F]
    (s : Finset ι) (f : ι → F) {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a t))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

private lemma a2b_norm_sum_eq_of_unique_max {ι : Type*} [IsUltrametricDist F]
    {s : Finset ι} {f : ι → F} {i0 : ι} (hi0 : i0 ∈ s)
    (h : ∀ i ∈ s, i ≠ i0 → ‖f i‖ < ‖f i0‖) (hpos : 0 < ‖f i0‖) :
    ‖∑ i ∈ s, f i‖ = ‖f i0‖ := by
  classical
  have hsum : ∑ i ∈ s, f i = f i0 + ∑ i ∈ s.erase i0, f i := by
    rw [← Finset.add_sum_erase _ _ hi0]
  rw [hsum]
  have hsmall : ‖∑ i ∈ s.erase i0, f i‖ < ‖f i0‖ :=
    a2b_norm_sum_lt _ _ hpos (fun i hi =>
      h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
  have hle : ‖f i0 + ∑ i ∈ s.erase i0, f i‖ ≤ ‖f i0‖ := by
    calc ‖f i0 + ∑ i ∈ s.erase i0, f i‖
        ≤ max ‖f i0‖ ‖∑ i ∈ s.erase i0, f i‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = ‖f i0‖ := max_eq_left (le_of_lt hsmall)
  have hrev : ‖f i0‖ ≤ max ‖f i0 + ∑ i ∈ s.erase i0, f i‖
      ‖∑ i ∈ s.erase i0, f i‖ := by
    have : f i0 = (f i0 + ∑ i ∈ s.erase i0, f i) + (-∑ i ∈ s.erase i0, f i) := by ring
    conv_lhs => rw [this]
    simpa using IsUltrametricDist.norm_add_le_max (f i0 + ∑ i ∈ s.erase i0, f i)
      (-∑ i ∈ s.erase i0, f i)
  by_cases h1 : ‖f i0‖ ≤ ‖f i0 + ∑ i ∈ s.erase i0, f i‖
  · exact le_antisymm hle h1
  · exfalso
    have h2 : ‖f i0‖ ≤ ‖∑ i ∈ s.erase i0, f i‖ := by
      rcases le_max_iff.mp hrev with h3 | h3
      · exact absurd h3 h1
      · exact h3
    linarith

private lemma a2b_eval₂_finSuccEquiv {R T : Type*} [CommRing R] [CommRing T] (h : ℕ) (g : R →+* T)
    (δ : Fin (h + 1) → T) (p : MvPolynomial (Fin (h + 1)) R) :
    MvPolynomial.eval₂ g δ p =
      Polynomial.eval₂ (MvPolynomial.eval₂Hom g (fun j : Fin h => δ j.succ)) (δ 0)
        (MvPolynomial.finSuccEquiv R h p) := by
  let L : MvPolynomial (Fin (h + 1)) R →+* T := MvPolynomial.eval₂Hom g δ
  let Q : MvPolynomial (Fin (h + 1)) R →+* T :=
    (Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom g (fun j : Fin h => δ j.succ)) (δ 0)).comp
      (MvPolynomial.finSuccEquiv R h).toRingHom
  change L p = Q p
  suffices L = Q by rw [this]
  apply MvPolynomial.ringHom_ext
  · intro a
    dsimp only [L, Q]
    simp [Polynomial.eval₂RingHom, MvPolynomial.finSuccEquiv_apply]
  · intro i
    dsimp only [L, Q]
    cases i using Fin.cases with
    | zero =>
      simp [MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval₂RingHom]
    | succ j =>
      simp [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval₂RingHom]

end A2bMoreHelpers

/-- A2b (`lem:gaussbasic`(b)). In any ultrametric normed field `M` receiving `L` isometrically,
for every finite field `𝔽'` mapping to `M` and nonzero `P ∈ 𝔽'[x_0,…,x_h]`, `‖P(δ₀)‖ ≥ 1`
(more precisely `= ‖θ‖^{deg_{x_0}}`); here `𝔽 → M` and `𝔽' → M` are arbitrary. -/
theorem one_le_norm_aeval_marking (G : GaussField 𝔽 L h) {M : Type*} [NormedField M]
    [IsUltrametricDist M] (ι : L →+* M) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    {𝔽' : Type*} [Field 𝔽'] [Finite 𝔽'] [Algebra 𝔽' M]
    (P : MvPolynomial (Fin (h + 1)) 𝔽') (hP : P ≠ 0) :
    1 ≤ ‖aeval (fun i => ι (G.marking i)) P‖ := by
  classical
  haveI : Fintype 𝔽' := Fintype.ofFinite 𝔽'
  have hN : 1 < Fintype.card 𝔽' := Fintype.one_lt_card
  let eL : 𝔽 →+* M := ι.comp (algebraMap 𝔽 L)
  let eF : 𝔽' →+* M := algebraMap 𝔽' M
  have heL_norm : ∀ c : 𝔽, c ≠ 0 → ‖eL c‖ = 1 := by
    intro c hc
    simp only [eL, RingHom.comp_apply]
    rw [hι, G.norm_const c hc]
  have heF_norm : ∀ c : 𝔽', c ≠ 0 → ‖eF c‖ = 1 := by
    intro c hc
    have h1 : c ^ (Fintype.card 𝔽' - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc
    have h2 : (eF c) ^ (Fintype.card 𝔽' - 1) = 1 := by
      rw [show eF c = algebraMap 𝔽' M c from rfl, ← map_pow, h1, map_one]
    exact a2b_norm_eq_one_of_pow_eq_one (by omega : 0 < Fintype.card 𝔽' - 1) h2
  have heL_mem : ∀ c : 𝔽, eL c ∈ 𝒪[M] := by
    intro c
    rw [a2b_memO_iff]
    by_cases hc : c = 0
    · simp [hc, eL]
    · rw [heL_norm c hc]
  have heF_mem : ∀ c : 𝔽', eF c ∈ 𝒪[M] := by
    intro c
    rw [a2b_memO_iff]
    by_cases hc : c = 0
    · simp [hc, eF]
    · rw [heF_norm c hc]
  let ζM : Fin h → M := fun j => ι (G.ζ j)
  have hζM_norm : ∀ j, ‖ζM j‖ = 1 := by
    intro j
    simp only [ζM]
    rw [hι, G.norm_zeta j]
  have hζM_mem : ∀ j, ζM j ∈ 𝒪[M] := fun j => by
    rw [a2b_memO_iff]; exact le_of_eq (hζM_norm j)
  let iO : 𝔽 →+* 𝒪[M] := eL.codRestrict 𝒪[M] heL_mem
  let iF : 𝔽' →+* 𝒪[M] := eF.codRestrict 𝒪[M] heF_mem
  let ζO : Fin h → 𝒪[M] := fun j => ⟨ζM j, hζM_mem j⟩
  let π : 𝒪[M] →+* 𝓀[M] := IsLocalRing.residue 𝒪[M]
  let ρ : 𝔽 →+* 𝓀[M] := π.comp iO
  let ρ' : 𝔽' →+* 𝓀[M] := π.comp iF
  let ζbar : Fin h → 𝓀[M] := fun j => π (ζO j)
  letI : Algebra 𝔽 (𝓀[M]) := ρ.toAlgebra
  have eval_res_O : ∀ (q : MvPolynomial (Fin h) 𝔽'),
      π (MvPolynomial.aeval ζO (q.map iF)) = MvPolynomial.eval₂ ρ' ζbar q := by
    intro q
    have h := MvPolynomial.map_aeval (R := 𝒪[M]) ζO π (q.map iF)
    rw [h]
    change MvPolynomial.eval₂ π ζbar (q.map iF) = MvPolynomial.eval₂ ρ' ζbar q
    rw [MvPolynomial.eval₂_map]
  have eval_res_F : ∀ (q : MvPolynomial (Fin h) 𝔽),
      π (MvPolynomial.aeval ζO (q.map iO)) = MvPolynomial.eval₂ ρ ζbar q := by
    intro q
    have h := MvPolynomial.map_aeval (R := 𝒪[M]) ζO π (q.map iO)
    rw [h]
    change MvPolynomial.eval₂ π ζbar (q.map iO) = MvPolynomial.eval₂ ρ ζbar q
    rw [MvPolynomial.eval₂_map]
  have coe_aeval_ζM : ∀ (q : MvPolynomial (Fin h) 𝔽'),
      ((MvPolynomial.aeval ζO (q.map iF) : 𝒪[M]) : M) = MvPolynomial.eval₂ eF ζM q := by
    intro q
    have h := MvPolynomial.map_aeval (R := 𝒪[M]) ζO (Subring.subtype 𝒪[M]) (q.map iF)
    change Subring.subtype 𝒪[M] (MvPolynomial.aeval ζO (q.map iF)) = _
    rw [h]
    change MvPolynomial.eval₂ (Subring.subtype 𝒪[M]) ζM (q.map iF) =
      MvPolynomial.eval₂ eF ζM q
    rw [MvPolynomial.eval₂_map]
    rfl
  have hA : AlgebraicIndependent 𝔽 ζbar := by
    rw [algebraicIndependent_iff]
    intro p hp0
    by_contra hp
    let qO : 𝒪[M] := MvPolynomial.aeval ζO (p.map iO)
    have hqO_res : π qO = MvPolynomial.eval₂ ρ ζbar p := eval_res_F p
    have hqO_val : ((qO : 𝒪[M]) : M) = MvPolynomial.eval₂ eL ζM p := by
      have h := MvPolynomial.map_aeval (R := 𝒪[M]) ζO (Subring.subtype 𝒪[M]) (p.map iO)
      change Subring.subtype 𝒪[M] (MvPolynomial.aeval ζO (p.map iO)) = _
      rw [h]
      change MvPolynomial.eval₂ (Subring.subtype 𝒪[M])
        (fun j => ((ζO j : 𝒪[M]) : M)) (p.map iO) =
        MvPolynomial.eval₂ eL ζM p
      rw [MvPolynomial.eval₂_map]
      rfl
    have hqO_eqL : MvPolynomial.eval₂ eL ζM p =
        ι (MvPolynomial.aeval (G.ζ) p) := by
      have h := MvPolynomial.map_aeval (R := 𝔽) (G.ζ) ι p
      rw [h]
      rfl
    have hqO_norm1 : ‖((qO : 𝒪[M]) : M)‖ = 1 := by
      rw [hqO_val, hqO_eqL, hι, G.residue_indep p hp]
    have hres_ne : π qO ≠ 0 := by
      have := a2b_residue_ne_zero_of_norm_eq_one (x := ((qO : 𝒪[M]) : M)) qO.2
        (by simpa using hqO_norm1)
      simpa [π] using this
    apply hres_ne
    rw [hqO_res]
    have halg : algebraMap 𝔽 (𝓀[M]) = ρ := RingHom.algebraMap_toAlgebra ρ
    have h := MvPolynomial.aeval_def (f := ζbar) p
    rw [halg] at h
    rw [← h]
    exact hp0
  let S : Subalgebra 𝔽 (𝓀[M]) := Subalgebra.algebraicClosure 𝔽 (𝓀[M])
  haveI hS_alg : Algebra.IsAlgebraic 𝔽 S :=
    ⟨fun s => (isAlgebraic_algebraMap_iff (Subtype.val_injective)).mp
      (by simpa using (Subalgebra.mem_algebraicClosure 𝔽 (𝓀[M])).mp s.2)⟩
  have hAS : AlgebraicIndependent S ζbar := hA.extendScalars S
  have hρ'_mem : ∀ c : 𝔽', ρ' c ∈ S := by
    intro c
    rw [Subalgebra.mem_algebraicClosure]
    refine ⟨Polynomial.X ^ Fintype.card 𝔽' - Polynomial.X, ?_, ?_⟩
    · intro hzero
      have hcoeff1 := congrArg (fun f : Polynomial 𝔽 => f.coeff 1) hzero
      have hN1 : Fintype.card 𝔽' ≠ 1 := by omega
      have h1N : (1 : ℕ) ≠ Fintype.card 𝔽' := fun h => hN1 h.symm
      simp [Polynomial.coeff_X, h1N] at hcoeff1
    · have hiFpow : (iF c) ^ Fintype.card 𝔽' = iF c := by
        apply Subtype.ext
        change (eF c) ^ Fintype.card 𝔽' = eF c
        rw [← map_pow]
        simp [eF, FiniteField.pow_card c]
      have hpow : (ρ' c) ^ Fintype.card 𝔽' = ρ' c := by
        change (π (iF c)) ^ Fintype.card 𝔽' = π (iF c)
        rw [← map_pow, hiFpow]
      rw [Polynomial.aeval_def]
      simp [hpow]
  let ρS : 𝔽' →+* S :=
    { toFun := fun c => ⟨ρ' c, hρ'_mem c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  have hρ'_inj : Function.Injective ρ' := by
    intro a b hab
    by_contra hne
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hπ0 : π (iF (a - b)) = 0 := by
      rw [map_sub, map_sub, show π (iF a) = π (iF b) from hab, sub_self]
    have hnorm : ‖((iF (a - b) : 𝒪[M]) : M)‖ = 1 := by
      change ‖eF (a - b)‖ = 1
      exact heF_norm _ hsub
    have hne0 := a2b_residue_ne_zero_of_norm_eq_one (x := ((iF (a - b) : 𝒪[M]) : M))
      (iF (a - b)).2 hnorm
    apply hne0
    change π (iF (a - b)) = 0
    exact hπ0
  have hρS_inj : Function.Injective ρS := by
    intro a b hab
    apply hρ'_inj
    have := congrArg (fun x : S => (x : 𝓀[M])) hab
    exact this
  have norm_eval₂_eq_one (q : MvPolynomial (Fin h) 𝔽') (hq : q ≠ 0) :
      ‖MvPolynomial.eval₂ eF ζM q‖ = 1 := by
    apply le_antisymm
    · rw [MvPolynomial.eval₂_eq]
      refine a2b_norm_sum_le _ _ zero_le_one fun d hd => ?_
      rw [norm_mul]
      have hcoeff : ‖eF (q.coeff d)‖ ≤ 1 := by
        by_cases hc : q.coeff d = 0
        · simp [hc, eF]
        · rw [heF_norm _ hc]
      have hprod : ‖∏ i ∈ d.support, ζM i ^ d i‖ = 1 := by
        rw [norm_prod]
        refine Finset.prod_eq_one fun i hi => ?_
        rw [norm_pow, hζM_norm i, one_pow]
      rw [hprod, mul_one]
      exact hcoeff
    · by_contra hlt
      have hlt1 : ‖MvPolynomial.eval₂ eF ζM q‖ < 1 := lt_of_not_ge hlt
      let qO : 𝒪[M] := MvPolynomial.aeval ζO (q.map iF)
      have hres0 : π qO = 0 := by
        have h := (a2b_residue_zero_iff (x := ((qO : 𝒪[M]) : M)) qO.2).mpr
          (by rw [coe_aeval_ζM q]; exact hlt1)
        simpa [π] using h
      have hnonzero : MvPolynomial.eval₂ ρ' ζbar q ≠ 0 := by
        let qS : MvPolynomial (Fin h) S := q.map ρS
        have hqS : qS ≠ 0 := by
          intro h0
          apply hq
          exact MvPolynomial.map_injective ρS hρS_inj (by rw [map_zero]; exact h0)
        have h1 : MvPolynomial.aeval ζbar qS ≠ 0 := by
          intro h0
          exact hqS (AlgebraicIndependent.eq_zero_of_aeval_eq_zero hAS qS h0)
        have hrel : MvPolynomial.aeval ζbar qS = MvPolynomial.eval₂ ρ' ζbar q := by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
          congr 1
        rw [← hrel]
        exact h1
      exact hnonzero (by rw [← eval_res_O q]; exact hres0)
  -- main decomposition
  set δ : Fin (h + 1) → M := fun i => ι (G.marking i) with hδdef
  have hδ0 : δ 0 = ι G.θ := by
    simp [δ, GaussField.marking]
  have hδsucc : ∀ j : Fin h, δ j.succ = ζM j := by
    intro j
    simp [δ, ζM, GaussField.marking]
  let Qp : Polynomial (MvPolynomial (Fin h) 𝔽') := MvPolynomial.finSuccEquiv 𝔽' h P
  have hQp_ne : Qp ≠ 0 := by
    intro h0
    apply hP
    exact (MvPolynomial.finSuccEquiv 𝔽' h).injective (h0.trans (map_zero _).symm)
  let F : MvPolynomial (Fin h) 𝔽' →+* M := MvPolynomial.eval₂Hom eF ζM
  have heval : aeval δ P = Polynomial.eval₂ F (ι G.θ) Qp := by
    rw [MvPolynomial.aeval_def, a2b_eval₂_finSuccEquiv h eF δ P]
    have hF : MvPolynomial.eval₂Hom eF (fun j : Fin h => δ j.succ) = F := by
      congr 1
    rw [hF, hδ0]
  have hqθ : 1 < ‖ι G.θ‖ := by
    rw [hι]
    exact G.one_lt_norm_theta
  have hnormF : ∀ (q : MvPolynomial (Fin h) 𝔽'), q ≠ 0 → ‖F q‖ = 1 := by
    intro q hq
    have := norm_eval₂_eq_one q hq
    simpa [F] using this
  have hqθ_nonneg : 0 ≤ ‖ι G.θ‖ := le_of_lt (lt_trans zero_lt_one hqθ)
  have hterm_D : ‖F (Qp.coeff Qp.natDegree) * (ι G.θ) ^ Qp.natDegree‖ =
      ‖ι G.θ‖ ^ Qp.natDegree := by
    have hcoeff : Qp.coeff Qp.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hQp_ne
    rw [norm_mul, norm_pow, hnormF _ hcoeff, one_mul]
  have hsum : ‖Polynomial.eval₂ F (ι G.θ) Qp‖ = ‖ι G.θ‖ ^ Qp.natDegree := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
    have hmem_D : Qp.natDegree ∈ Qp.support := by
      rw [Polynomial.mem_support_iff]
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hQp_ne
    rw [← hterm_D]
    refine a2b_norm_sum_eq_of_unique_max (f := fun d => F (Qp.coeff d) * (ι G.θ) ^ d) hmem_D ?_ ?_
    · intro d hd hne
      rw [norm_mul, norm_pow]
      have hcd : Qp.coeff d ≠ 0 := Polynomial.mem_support_iff.mp hd
      rw [hnormF _ hcd, one_mul]
      have hlt : d < Qp.natDegree := by
        have hle := Polynomial.le_natDegree_of_mem_supp d hd
        exact lt_of_le_of_ne hle hne
      rw [hterm_D]
      exact pow_lt_pow_right₀ hqθ hlt
    · have hpos : 0 < ‖ι G.θ‖ := lt_trans zero_lt_one hqθ
      rw [hterm_D]
      exact pow_pos hpos _
  have hfinal : ‖aeval δ P‖ = ‖ι G.θ‖ ^ Qp.natDegree := by
    rw [heval, hsum]
  rw [hfinal]
  exact one_le_pow₀ (le_of_lt hqθ)

section A2cHelpers

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {L : Type*} [NormedField L] [Algebra 𝔽 L] {h : ℕ}
variable {L' : Type*} [NormedField L'] [Algebra 𝔽 L'] [Algebra L L'] [IsScalarTower 𝔽 L L']

private lemma a2c_memO_iff {M : Type*} [NormedField M] [IsUltrametricDist M] (x : M) :
    x ∈ 𝒪[M] ↔ ‖x‖ ≤ 1 := by
  change x ∈ (NormedField.valuation (K := M)).integer ↔ _
  rw [Valuation.mem_integer_iff, NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]

private lemma a2c_residue_zero_iff {M : Type*} [NormedField M] [IsUltrametricDist M] {x : M}
    (hx : x ∈ 𝒪[M]) :
    IsLocalRing.residue 𝒪[M] (⟨x, hx⟩ : 𝒪[M]) = 0 ↔ ‖x‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  change ¬ IsUnit (⟨x, hx⟩ : 𝒪[M]) ↔ ‖x‖ < 1
  rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  change NormedField.valuation (K := M) x < 1 ↔ ‖x‖ < 1
  rw [NormedField.valuation_apply, ← NNReal.coe_lt_one, coe_nnNorm]

private lemma a2c_isUnit_iff_norm_eq_one {M : Type*} [NormedField M] [IsUltrametricDist M]
    {x : M} (hx : x ∈ 𝒪[M]) :
    IsUnit (⟨x, hx⟩ : 𝒪[M]) ↔ ‖x‖ = 1 := by
  have hle : ‖x‖ ≤ 1 := (a2c_memO_iff x).mp hx
  constructor
  · intro hu
    apply le_antisymm hle
    by_contra hlt
    push Not at hlt
    have hnu : ¬ IsUnit (⟨x, hx⟩ : 𝒪[M]) := by
      rw [show ¬ IsUnit (⟨x, hx⟩ : 𝒪[M]) ↔ ‖x‖ < 1 from by
        rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
        change NormedField.valuation (K := M) x < 1 ↔ ‖x‖ < 1
        rw [NormedField.valuation_apply, ← NNReal.coe_lt_one, coe_nnNorm]]
      exact hlt
    exact hnu hu
  · intro hnorm
    have hxne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hinv_mem : x⁻¹ ∈ 𝒪[M] := by
      rw [a2c_memO_iff, norm_inv, hnorm, inv_one]
    refine ⟨Units.mkOfMulEqOne (⟨x, hx⟩ : 𝒪[M]) ⟨x⁻¹, hinv_mem⟩ ?_, rfl⟩
    exact Subtype.ext (by simp [hxne])

private lemma a2c_aeval_zeta_eq {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {L : Type*} [NormedField L]
    [Algebra 𝔽 L] {h : ℕ} (G : GaussField 𝔽 L h) {L' : Type*} [NormedField L'] [Algebra 𝔽 L']
    [Algebra L L'] [IsScalarTower 𝔽 L L'] (P : MvPolynomial (Fin h) 𝔽) :
    aeval (fun i => algebraMap L L' (G.ζ i)) P = algebraMap L L' (aeval G.ζ P) := by
  have h := MvPolynomial.eval₂_comp_left (algebraMap L L' : L →+* L')
    (algebraMap 𝔽 L) (fun i => G.ζ i) P
  rw [← IsScalarTower.algebraMap_eq 𝔽 L L'] at h
  simpa [MvPolynomial.aeval_def, Function.comp_def] using h.symm

private lemma a2c_norm_sum_lt {M : Type*} [NormedField M] [IsUltrametricDist M]
    {ι : Type*} (s : Finset ι) (f : ι → M) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a t))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

private theorem a2c_residue_finite (G : GaussField 𝔽 L h)
    [FiniteDimensional L L'] [CompleteSpace L'] [IsUltrametricDist L']
    (hnorm : ∀ x : L, ‖algebraMap L L' x‖ = ‖x‖) :
    ∃ (d : ℕ) (w : Fin d → L'), (∀ j, ‖w j‖ ≤ 1) ∧
    ∀ x : L', ‖x‖ ≤ 1 → ∃ (D : MvPolynomial (Fin h) 𝔽) (P : Fin d → MvPolynomial (Fin h) 𝔽),
      D ≠ 0 ∧ ‖aeval (fun i => algebraMap L L' (G.ζ i)) D * x -
        ∑ j, aeval (fun i => algebraMap L L' (G.ζ i)) (P j) * w j‖ < 1 := by
  classical
  letI : IsUltrametricDist L := G.ultrametric
  letI : CompleteSpace L := G.complete
  let O := 𝒪[L]
  let O' := 𝒪[L']
  let Omap : O →+* O' :=
    { toFun := fun a => ⟨algebraMap L L' a.1, by
        rw [a2c_memO_iff, hnorm]
        exact (a2c_memO_iff a.1).mp a.2⟩
      map_zero' := Subtype.ext (by simp)
      map_one' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  haveI : IsLocalHom Omap :=
    ⟨fun a ha => by
      rw [a2c_isUnit_iff_norm_eq_one (M := L) a.2]
      have hval := (a2c_isUnit_iff_norm_eq_one (M := L') (Omap a).2).mp ha
      change ‖algebraMap L L' a.1‖ = 1 at hval
      rwa [hnorm] at hval⟩
  let resMap : 𝓀[L] →+* 𝓀[L'] := IsLocalRing.ResidueField.map Omap
  letI : Algebra 𝓀[L] 𝓀[L'] := resMap.toAlgebra
  have hres_compat : ∀ a : O, resMap (IsLocalRing.residue O a) =
      IsLocalRing.residue O' (Omap a) := fun a =>
    IsLocalRing.ResidueField.map_residue Omap a
  obtain ⟨s, hs⟩ := Module.Basis.exists_basis 𝓀[L] 𝓀[L']
  cases hs with
  | intro b =>
    let yO : s → O' := fun β => Classical.choose (IsLocalRing.residue_surjective (b β))
    have hyO : ∀ β, IsLocalRing.residue O' (yO β) = b β := fun β =>
      Classical.choose_spec (IsLocalRing.residue_surjective (b β))
    have hli : LinearIndependent L (fun β : s => (yO β : L')) := by
      rw [linearIndependent_iff']
      intro T g hsum β hβ
      by_contra hgβ
      have hTne : T.Nonempty := ⟨β, hβ⟩
      obtain ⟨j, hjT, hjmax⟩ := Finset.exists_max_image T (fun i => ‖g i‖) hTne
      have hgj_ne : g j ≠ 0 := by
        intro h0
        have hle0 := hjmax β hβ
        rw [h0, norm_zero] at hle0
        exact hgβ (norm_le_zero_iff.mp hle0)
      have hgj_pos : 0 < ‖g j‖ := norm_pos_iff.mpr hgj_ne
      let d : s → L := fun i => g i / g j
      have hdle : ∀ i ∈ T, ‖d i‖ ≤ 1 := by
        intro i hi
        rw [norm_div, div_le_one hgj_pos]
        exact hjmax i hi
      let o : s → O := fun i =>
        if hi : i ∈ T then ⟨d i, (a2c_memO_iff (d i)).mpr (hdle i hi)⟩
        else ⟨0, by rw [a2c_memO_iff, norm_zero]; norm_num⟩
      have hsum' : ∑ i ∈ T, d i • (yO i : L') = 0 := by
        have h := congrArg (fun z : L' => (g j)⁻¹ • z) hsum
        rw [smul_zero] at h
        rw [← h, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [smul_smul]
        congr 1
        dsimp [d]
        field_simp [hgj_ne]
      have hsumO : ∑ i ∈ T, Omap (o i) * yO i = 0 := by
        apply Subtype.ext
        push_cast
        rw [← hsum']
        refine Finset.sum_congr rfl fun i hi => ?_
        have hoi : o i = ⟨d i, (a2c_memO_iff (d i)).mpr (hdle i hi)⟩ := by
          dsimp [o]; rw [dif_pos hi]
        rw [hoi]
        simp [Algebra.smul_def, Omap]
      have hresrel : ∑ i ∈ T, resMap (IsLocalRing.residue O (o i)) • b i = 0 := by
        have hres := congrArg (IsLocalRing.residue O') hsumO
        rw [map_sum, map_zero] at hres
        rw [← hres]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_mul, hres_compat, hyO]
        simp [Algebra.smul_def]
      have hcoeffj := (linearIndependent_iff'.mp b.linearIndependent) T
        (fun i => IsLocalRing.residue O (o i)) hresrel j hjT
      have hoj : o j = 1 := by
        apply Subtype.ext
        dsimp [o]
        rw [dif_pos hjT]
        dsimp [d]
        exact div_self hgj_ne
      rw [hoj, map_one] at hcoeffj
      exact one_ne_zero hcoeffj
    have hcard_le := hli.cardinalMk_le_finrank
    have hsfin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.mp
      (lt_of_le_of_lt hcard_le Cardinal.natCast_lt_aleph0)
    letI : Fintype s := hsfin.fintype
    let d : ℕ := Fintype.card s
    let e : s ≃ Fin d := Fintype.equivFin s
    let bFin : Module.Basis (Fin d) 𝓀[L] 𝓀[L'] := b.reindex e
    let wb : Fin d → L' := fun i => (yO (e.symm i) : L')
    have hwb_norm : ∀ i, ‖wb i‖ ≤ 1 := fun i => (a2c_memO_iff (wb i)).mp (yO (e.symm i)).2
    obtain ⟨d0, w0, hw0_norm, hw0⟩ := G.residue_finite
    let eprod : Fin d × Fin d0 ≃ Fin (d * d0) := finProdFinEquiv
    let w' : Fin (d * d0) → L' := fun k =>
      let ij := eprod.symm k
      algebraMap L L' (w0 ij.2) * wb ij.1
    have hw'_norm : ∀ k, ‖w' k‖ ≤ 1 := fun k => by
      dsimp [w']
      rw [norm_mul, hnorm]
      exact mul_le_one₀ (hw0_norm _) (norm_nonneg _) (hwb_norm _)
    refine ⟨d * d0, w', hw'_norm, ?_⟩
    intro x hxnorm
    let xO : O' := ⟨x, (a2c_memO_iff x).mpr hxnorm⟩
    let βx : 𝓀[L'] := IsLocalRing.residue O' xO
    have hrepr : ∑ i : Fin d, bFin.repr βx i • bFin i = βx := by
      have := bFin.linearCombination_repr βx
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using this
    let cO : Fin d → O := fun i =>
      Classical.choose (IsLocalRing.residue_surjective (bFin.repr βx i))
    have hcO_res : ∀ i, IsLocalRing.residue O (cO i) = bFin.repr βx i := fun i =>
      Classical.choose_spec (IsLocalRing.residue_surjective (bFin.repr βx i))
    let cL : Fin d → L := fun i => (cO i : L)
    have hcL_norm : ∀ i, ‖cL i‖ ≤ 1 := fun i => (a2c_memO_iff (cL i)).mp (cO i).2
    have hcL_map : ∀ i, Omap (cO i) = ⟨algebraMap L L' (cL i), by
        rw [a2c_memO_iff, hnorm]
        exact (a2c_memO_iff (cL i)).mp (cO i).2⟩ := fun i =>
      Subtype.ext rfl
    let S : L' := ∑ i : Fin d, algebraMap L L' (cL i) * wb i
    let SO : O' := ∑ i : Fin d, Omap (cO i) * yO (e.symm i)
    have hSO_val : (SO : L') = S := by
      dsimp [SO, S, wb, cL, Omap]
      push_cast
      rfl
    have hβ : ∑ i : Fin d, resMap (bFin.repr βx i) * bFin i = βx := by
      conv_rhs => rw [← hrepr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hres_S : IsLocalRing.residue O' SO = βx := by
      calc IsLocalRing.residue O' SO
          = ∑ i : Fin d, IsLocalRing.residue O' (Omap (cO i) * yO (e.symm i)) := by
            dsimp [SO]
            rw [map_sum]
        _ = ∑ i : Fin d, resMap (IsLocalRing.residue O (cO i)) *
              IsLocalRing.residue O' (yO (e.symm i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, hres_compat]
        _ = ∑ i : Fin d, resMap (bFin.repr βx i) * bFin i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hcO_res i, hyO (e.symm i)]
            simp [bFin, Module.Basis.reindex_apply]
        _ = βx := hβ
    have hdiff1 : ‖x - S‖ < 1 := by
      have h0 : IsLocalRing.residue O' (xO - SO) = 0 := by
        rw [map_sub, hres_S]
        change βx - βx = 0
        exact sub_self _
      have hlt := (a2c_residue_zero_iff (xO - SO).2).mp h0
      simpa [xO, hSO_val] using hlt
    let Di : Fin d → MvPolynomial (Fin h) 𝔽 := fun i =>
      Classical.choose (hw0 (cL i) (hcL_norm i))
    have hDi_spec : ∀ i, ∃ P : Fin d0 → MvPolynomial (Fin h) 𝔽,
        Di i ≠ 0 ∧ ‖aeval G.ζ (Di i) * cL i - ∑ j, aeval G.ζ (P j) * w0 j‖ < 1 :=
      fun i => Classical.choose_spec (hw0 (cL i) (hcL_norm i))
    let Pi : Fin d → Fin d0 → MvPolynomial (Fin h) 𝔽 := fun i =>
      Classical.choose (hDi_spec i)
    have hDi_ne : ∀ i, Di i ≠ 0 := fun i => (Classical.choose_spec (hDi_spec i)).1
    have hPi_ineq : ∀ i, ‖aeval G.ζ (Di i) * cL i -
        ∑ j, aeval G.ζ (Pi i j) * w0 j‖ < 1 := fun i =>
      (Classical.choose_spec (hDi_spec i)).2
    let D : MvPolynomial (Fin h) 𝔽 := ∏ i : Fin d, Di i
    let Drest : Fin d → MvPolynomial (Fin h) 𝔽 := fun i =>
      ∏ l ∈ Finset.univ.erase i, Di l
    have hD_ne : D ≠ 0 := by
      dsimp [D]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hDi_ne i)
    let ζ' : Fin h → L' := fun i => algebraMap L L' (G.ζ i)
    let P : Fin (d * d0) → MvPolynomial (Fin h) 𝔽 := fun k =>
      let ij := eprod.symm k
      Pi ij.1 ij.2 * Drest ij.1
    refine ⟨D, P, hD_ne, ?_⟩
    have hDval_norm : ‖aeval ζ' D‖ = 1 := by
      rw [show aeval ζ' D = algebraMap L L' (aeval G.ζ D) from a2c_aeval_zeta_eq G D, hnorm]
      exact G.residue_indep D hD_ne
    have hDi_norm : ∀ i, ‖aeval ζ' (Di i)‖ = 1 := fun i => by
      rw [show aeval ζ' (Di i) = algebraMap L L' (aeval G.ζ (Di i)) from a2c_aeval_zeta_eq G (Di i), hnorm]
      exact G.residue_indep (Di i) (hDi_ne i)
    have hDrest_norm : ∀ i, ‖aeval ζ' (Drest i)‖ = 1 := fun i => by
      dsimp [Drest]
      rw [map_prod, norm_prod]
      refine Finset.prod_eq_one fun l _ => ?_
      rw [show aeval ζ' (Di l) = algebraMap L L' (aeval G.ζ (Di l)) from a2c_aeval_zeta_eq G (Di l), hnorm]
      exact G.residue_indep (Di l) (hDi_ne l)
    have himg : ∀ i, ‖aeval ζ' (Di i) * algebraMap L L' (cL i) -
        ∑ j : Fin d0, aeval ζ' (Pi i j) * algebraMap L L' (w0 j)‖ < 1 := by
      intro i
      let t : L := aeval G.ζ (Di i) * cL i - ∑ j : Fin d0, aeval G.ζ (Pi i j) * w0 j
      have ht : ‖t‖ < 1 := hPi_ineq i
      have heq : aeval ζ' (Di i) * algebraMap L L' (cL i) -
          ∑ j : Fin d0, aeval ζ' (Pi i j) * algebraMap L L' (w0 j) =
          algebraMap L L' t := by
        dsimp [t]
        simp only [map_sub, map_sum, map_mul]
        rw [show aeval ζ' (Di i) = algebraMap L L' (aeval G.ζ (Di i)) from a2c_aeval_zeta_eq G (Di i)]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show aeval ζ' (Pi i j) = algebraMap L L' (aeval G.ζ (Pi i j)) from a2c_aeval_zeta_eq G (Pi i j)]
      rw [heq, hnorm]
      exact ht
    have hterm : ∀ i, ‖aeval ζ' (Drest i) *
        ((aeval ζ' (Di i) * algebraMap L L' (cL i) -
          ∑ j : Fin d0, aeval ζ' (Pi i j) * algebraMap L L' (w0 j)) * wb i)‖ < 1 := by
      intro i
      rw [norm_mul, hDrest_norm i, one_mul]
      have hi := himg i
      have hwi := hwb_norm i
      calc ‖(aeval ζ' (Di i) * algebraMap L L' (cL i) -
            ∑ j : Fin d0, aeval ζ' (Pi i j) * algebraMap L L' (w0 j)) * wb i‖
          ≤ ‖(aeval ζ' (Di i) * algebraMap L L' (cL i) -
            ∑ j : Fin d0, aeval ζ' (Pi i j) * algebraMap L L' (w0 j))‖ * 1 := by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left hwi (norm_nonneg _)
        _ = _ := mul_one _
        _ < 1 := hi
    have hsum_zero : aeval ζ' D * S -
        ∑ k : Fin (d * d0), aeval ζ' (P k) * w' k =
        ∑ i : Fin d, aeval ζ' (Drest i) *
          ((aeval ζ' (Di i) * algebraMap L L' (cL i) -
            ∑ j : Fin d0, aeval ζ' (Pi i j) * algebraMap L L' (w0 j)) * wb i) := by
      have hD_split : ∀ i, D = Di i * Drest i := fun i => by
        dsimp [D, Drest]
        exact (Finset.mul_prod_erase Finset.univ (fun l => Di l) (Finset.mem_univ i)).symm
      rw [← Equiv.sum_comp eprod (fun k : Fin (d * d0) => aeval ζ' (P k) * w' k)]
      rw [Fintype.sum_prod_type]
      have h1 : aeval ζ' D * S =
          ∑ i : Fin d, aeval ζ' (Di i) * aeval ζ' (Drest i) *
            (algebraMap L L' (cL i) * wb i) := by
        dsimp [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hD_split i, map_mul]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hPa : ∀ j, aeval ζ' (P (eprod (i, j))) =
          aeval ζ' (Pi i j) * aeval ζ' (Drest i) := by
        intro j
        dsimp [P]
        simp only [Equiv.symm_apply_apply]
        rw [map_mul]
      have hw' : ∀ j, w' (eprod (i, j)) = algebraMap L L' (w0 j) * wb i := by
        intro j
        dsimp [w']
        simp
      simp only [hPa, hw', map_sub, map_sum, map_mul, Finset.mul_sum,
        Finset.sum_mul, Finset.mul_sum]
      rw [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        ring
    have hdiff2 : ‖aeval ζ' D * S -
        ∑ k : Fin (d * d0), aeval ζ' (P k) * w' k‖ < 1 := by
      rw [hsum_zero]
      exact a2c_norm_sum_lt Finset.univ _ zero_lt_one (fun i _ => hterm i)
    have hfirst : ‖aeval ζ' D * (x - S)‖ < 1 := by
      rw [norm_mul, hDval_norm, one_mul]
      exact hdiff1
    have hfinal : ‖aeval ζ' D * x - ∑ k : Fin (d * d0), aeval ζ' (P k) * w' k‖ < 1 := by
      have heq : aeval ζ' D * x -
          ∑ k : Fin (d * d0), aeval ζ' (P k) * w' k =
          aeval ζ' D * (x - S) + (aeval ζ' D * S -
            ∑ k : Fin (d * d0), aeval ζ' (P k) * w' k) := by ring
      rw [heq]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hfirst hdiff2)
    exact hfinal

end A2cHelpers

/-- A2c-1 (`lem:gaussbasic`(c)). A finite normed extension of a Gauss field, with the same
`θ, ζ`, is a Gauss field of the same dimension. -/
theorem ofFiniteExtension (G : GaussField 𝔽 L h) {L' : Type*} [NormedField L'] [Algebra 𝔽 L']
    [Algebra L L'] [IsScalarTower 𝔽 L L'] [FiniteDimensional L L'] [CompleteSpace L']
    [IsUltrametricDist L'] (hnorm : ∀ x : L, ‖algebraMap L L' x‖ = ‖x‖) :
    ∃ G' : GaussField 𝔽 L' h, G'.θ = algebraMap L L' G.θ ∧ G'.ζ = fun i => algebraMap L L' (G.ζ i) := by
  let ζ' : Fin h → L' := fun i => algebraMap L L' (G.ζ i)
  let θ' : L' := algebraMap L L' G.θ
  have hθ' : ‖θ'‖ = ‖G.θ‖ := by dsimp [θ']; rw [hnorm]
  have hdisc : ∃ e' : ℕ, 1 ≤ e' ∧ ∀ x : L', x ≠ 0 → ∃ n : ℤ,
      ‖x‖ = ‖θ'‖ ^ ((n : ℝ) / e') := by
    letI : IsUltrametricDist L := G.ultrametric
    letI : CompleteSpace L := G.complete
    letI : NontriviallyNormedField L :=
      { toNormedField := (inferInstance : NormedField L)
        non_trivial := ⟨G.θ, G.one_lt_norm_theta⟩ }
    letI : Algebra.IsAlgebraic L L' := Algebra.IsAlgebraic.of_finite L L'
    letI : Module.Free L L' := inferInstance
    let f : AbsoluteValue L' ℝ :=
      { toFun := fun x => ‖x‖
        map_mul' := norm_mul
        nonneg' := norm_nonneg
        eq_zero' := fun x => norm_eq_zero
        add_le' := norm_add_le }
    have hfext : ∀ a : L, f (algebraMap L L' a) = ‖a‖ := fun a => by
      simpa [f] using hnorm a
    obtain ⟨e, he, hdisc⟩ := G.discrete
    let d : ℕ := Module.finrank L L'
    have hd_pos : 0 < d := Module.finrank_pos (R := L) (M := L')
    let D : ℕ := d.factorial
    have hD_pos : 0 < D := Nat.factorial_pos d
    refine ⟨e * D, Nat.mul_pos he hD_pos, ?_⟩
    intro x hx
    have hx_alg : IsAlgebraic L x := Algebra.IsAlgebraic.isAlgebraic x
    let p : Polynomial L := minpoly L x
    let n : ℕ := p.natDegree
    have hn_pos : 0 < n := minpoly.natDegree_pos (x := x) hx_alg.isIntegral
    have hn_le : n ≤ d := by
      simpa [n, p, d] using (minpoly.natDegree_le (A := L) (B := L') x)
    have hdiv : n ∣ D := Nat.dvd_factorial hn_pos hn_le
    have hcoeff0 : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hx_alg.isIntegral hx
    obtain ⟨n0, hn0⟩ := hdisc (p.coeff 0) hcoeff0
    have hR1 : 1 < ‖G.θ‖ := G.one_lt_norm_theta
    have hRpos : 0 < ‖G.θ‖ := lt_trans zero_lt_one hR1
    have hnorm_eq : ‖x‖ = spectralNorm L L' x := by
      have h := spectralNorm_unique_field_norm_ext (K := L) (L := L') (f := f) hfext x
      simpa [f] using h
    have hsp : spectralNorm L L' x = ‖p.coeff 0‖ ^ (1 / (n : ℝ)) := by
      simpa [p, n] using spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := L) (L := L') x
    have hcalc : ‖x‖ = ‖G.θ‖ ^ (((n0 : ℝ) / e) * (1 / (n : ℝ))) := by
      rw [hnorm_eq, hsp, hn0, ← Real.rpow_mul (le_of_lt hRpos)]
    let m : ℕ := D / n
    have hm : n * m = D := Nat.mul_div_cancel' hdiv
    refine ⟨n0 * (m : ℤ), ?_⟩
    rw [hθ', hcalc]
    congr 1
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have hene : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp he)
    have hm_cast : (m : ℝ) * (n : ℝ) = (D : ℝ) := by
      rw [mul_comm]
      exact_mod_cast hm
    have hDcast : (D : ℝ) = (n : ℝ) * (m : ℝ) := by
      rw [← hm_cast, mul_comm]
    have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hD_pos)
    rw [Int.cast_mul, Int.cast_natCast]
    field_simp [hnne, hene, hDne]
    rw [Nat.cast_mul, hDcast]
    ring
  have hnorm_const : ∀ c : 𝔽, c ≠ 0 → ‖algebraMap 𝔽 L' c‖ = 1 := by
    intro c hc
    rw [IsScalarTower.algebraMap_apply 𝔽 L L' c, hnorm, G.norm_const c hc]
  have hres_indep : ∀ P : MvPolynomial (Fin h) 𝔽, P ≠ 0 → ‖aeval ζ' P‖ = 1 := by
    intro P hP
    have h : aeval ζ' P = algebraMap L L' (aeval G.ζ P) := by
      simpa [ζ'] using a2c_aeval_zeta_eq G P
    rw [h, hnorm, G.residue_indep P hP]
  have hres_finite := a2c_residue_finite G hnorm
  refine ⟨{
    θ := θ'
    ζ := ζ'
    ultrametric := ‹IsUltrametricDist L'›
    complete := ‹CompleteSpace L'›
    one_lt_norm_theta := by rw [hθ']; exact G.one_lt_norm_theta
    norm_const := hnorm_const
    discrete := hdisc
    norm_zeta := fun i => by
      change ‖algebraMap L L' (G.ζ i)‖ = 1
      rw [hnorm]
      exact G.norm_zeta i
    residue_indep := hres_indep
    residue_finite := hres_finite }, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- A2c-2 (`lem:gaussbasic`(c)). The Gauss completion of `L(ζ_{h+1},…,ζ_{h+h'})` is a Gauss
field of dimension `h + h'`, marked by the images of `θ, ζ` and the new variables. -/
theorem gaussCompletion (G : GaussField 𝔽 L h) (h' : ℕ) :
    letI := G.ultrametric
    letI : Algebra 𝔽 (GaussCompletion L h') := ((gaussC L h').comp (algebraMap 𝔽 L)).toAlgebra
    ∃ G' : GaussField 𝔽 (GaussCompletion L h') (h + h'),
      G'.θ = gaussC L h' G.θ ∧
      G'.ζ = Fin.append (fun i => gaussC L h' (G.ζ i)) (gaussVar L h') := by
  letI : IsUltrametricDist L := G.ultrametric
  letI : IsUltrametricDist (GaussCompletion L h') := isUltrametricDist_gaussCompletion
  letI : Algebra 𝔽 (GaussCompletion L h') := ((gaussC L h').comp (algebraMap 𝔽 L)).toAlgebra
  let K := GaussCompletion L h'
  let ζ' : Fin (h + h') → K := Fin.append (fun i => gaussC L h' (G.ζ i)) (gaussVar L h')
  let θ' : K := gaussC L h' G.θ
  have hθ' : ‖θ'‖ = ‖G.θ‖ := by
    simpa [θ'] using norm_gaussC (L := L) (m := h') G.θ
  have hdisc : ∃ e' : ℕ, 1 ≤ e' ∧ ∀ x : K, x ≠ 0 → ∃ n : ℤ,
      ‖x‖ = ‖θ'‖ ^ ((n : ℝ) / e') := by
    obtain ⟨e, he, hdisc⟩ := G.discrete
    refine ⟨e, he, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := exists_norm_eq_gaussCompletion (L := L) (m := h') hx
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hy
      exact hx (norm_eq_zero.mp hy)
    obtain ⟨n, hn⟩ := hdisc y hy_ne
    refine ⟨n, ?_⟩
    rw [hy, hn, hθ']
  have hnorm_const : ∀ c : 𝔽, c ≠ 0 → ‖algebraMap 𝔽 K c‖ = 1 := by
    intro c hc
    have h1 : algebraMap 𝔽 K c = gaussC L h' (algebraMap 𝔽 L c) := rfl
    rw [h1, norm_gaussC (L := L) (m := h')]
    exact G.norm_const c hc
  have hres_indep : ∀ P : MvPolynomial (Fin (h + h')) 𝔽, P ≠ 0 → ‖aeval ζ' P‖ = 1 := by
    intro P hP
    let e : Fin (h + h') ≃ Fin h' ⊕ Fin h :=
      finSumFinEquiv.symm.trans (Equiv.sumComm (Fin h) (Fin h'))
    let P' : MvPolynomial (Fin h' ⊕ Fin h) 𝔽 := MvPolynomial.renameEquiv 𝔽 e P
    let Q : MvPolynomial (Fin h') (MvPolynomial (Fin h) 𝔽) :=
      MvPolynomial.sumAlgEquiv 𝔽 (Fin h') (Fin h) P'
    let QL : MvPolynomial (Fin h') L :=
      MvPolynomial.map (MvPolynomial.aeval G.ζ).toRingHom Q
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hP'0 : P' = 0 := by
        have hmap := (MvPolynomial.sumAlgEquiv 𝔽 (Fin h') (Fin h)).map_eq_zero_iff.mp hQ0
        simpa [P'] using hmap
      have hP0 : P = 0 := (MvPolynomial.renameEquiv 𝔽 e).injective (by simpa [P'] using hP'0)
      exact hP hP0
    have hevC : ∀ c : 𝔽, (MvPolynomial.aeval G.ζ) (MvPolynomial.C c) =
        algebraMap 𝔽 L c := fun c => MvPolynomial.aeval_C (R := 𝔽) (S₁ := L) (σ := Fin h) G.ζ c
    have hevX : ∀ i : Fin h, (MvPolynomial.aeval G.ζ) (MvPolynomial.X i) =
        G.ζ i := fun i => MvPolynomial.aeval_X (R := 𝔽) (S₁ := L) (σ := Fin h) G.ζ i
    have haeq : aeval ζ' P = gaussPoly L h' QL := by
      let T : MvPolynomial (Fin (h + h')) 𝔽 →+* K :=
        (gaussPoly L h').comp
          ((MvPolynomial.map (MvPolynomial.aeval G.ζ).toRingHom).comp
            ((MvPolynomial.sumAlgEquiv 𝔽 (Fin h') (Fin h)).toRingHom.comp
              (MvPolynomial.renameEquiv 𝔽 e).toRingHom))
      have hTR : (MvPolynomial.aeval ζ').toRingHom = T := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change aeval ζ' (MvPolynomial.C c) = T (MvPolynomial.C c)
          simp only [MvPolynomial.aeval_C]
          dsimp [T]
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
          simp only [MvPolynomial.sumAlgEquiv_C_inl, MvPolynomial.map_C, AlgHom.coe_toRingHom]
          rw [MvPolynomial.aeval_C (R := 𝔽) (S₁ := L) (σ := Fin h) G.ζ c]
          change algebraMap 𝔽 K c = gaussC L h' (algebraMap 𝔽 L c)
          rfl
        · intro j
          change aeval ζ' (MvPolynomial.X j) = T (MvPolynomial.X j)
          simp only [MvPolynomial.aeval_X]
          refine Fin.addCases (fun i => ?_) (fun k => ?_) j
          · dsimp [T, ζ', e]
            rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
            have he : (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin h) (Fin h'))) (Fin.castAdd h' i) = Sum.inr i := by
              simp [finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply]
            rw [he]
            simp only [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C, map_C,
              AlgHom.coe_toRingHom]
            rw [MvPolynomial.aeval_X (R := 𝔽) (S₁ := L) (σ := Fin h) G.ζ i]
            rw [Fin.append_left]
            rfl
          · dsimp [T, ζ', e]
            rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
            have he : (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin h) (Fin h'))) (Fin.natAdd h k) = Sum.inl k := by
              simp [finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply]
            rw [he]
            simp only [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X]
            rw [Fin.append_right]
            rfl
      have := congrArg (fun f => f P) hTR
      simpa [T, QL, Q, P'] using this
    rw [haeq, norm_gaussPoly (L := L) (m := h')]
    -- show gaussNormMv QL = 1
    have hcoeff_norm : ∀ μ, ‖QL.coeff μ‖ = 0 ∨ ‖QL.coeff μ‖ = 1 := by
      intro μ
      have hcoef : QL.coeff μ = (MvPolynomial.aeval G.ζ) (Q.coeff μ) := by
        dsimp [QL]
        simpa [AlgHom.coe_toRingHom] using
          MvPolynomial.coeff_map (f := (MvPolynomial.aeval G.ζ).toRingHom) Q μ
      rw [hcoef]
      by_cases hq : Q.coeff μ = 0
      · left; rw [hq]; simp
      · right; exact G.residue_indep (Q.coeff μ) hq
    have hupper : gaussNormMv QL ≤ 1 := by
      rw [gaussNormMv]
      have hsup : QL.support.sup (fun m => ‖QL.coeff m‖₊) ≤ (1 : NNReal) := by
        refine Finset.sup_le fun m _ => ?_
        rw [← NNReal.coe_le_coe]
        have hm := hcoeff_norm m
        rcases hm with h0 | h1
        · rw [coe_nnNorm, h0]; simp
        · rw [coe_nnNorm, h1]; simp
      exact_mod_cast hsup
    have hlower : 1 ≤ gaussNormMv QL := by
      obtain ⟨μ, hμ⟩ := MvPolynomial.exists_coeff_ne_zero hQ_ne
      have hcoef : QL.coeff μ = (MvPolynomial.aeval G.ζ) (Q.coeff μ) := by
        dsimp [QL]
        simpa [AlgHom.coe_toRingHom] using
          MvPolynomial.coeff_map (f := (MvPolynomial.aeval G.ζ).toRingHom) Q μ
      have h1 : ‖QL.coeff μ‖ = 1 := by
        rw [hcoef]
        exact G.residue_indep _ hμ
      have := norm_coeff_le_gaussNormMv QL μ
      rwa [h1] at this
    exact le_antisymm hupper hlower
  -- Residue field of L and its finiteness over K0 = Frac(F[zeta]).
  let O := 𝒪[L]
  let O' := 𝒪[K]
  let kL := 𝓀[L]
  let kK := 𝓀[K]
  let R0 := MvPolynomial (Fin h) 𝔽
  let constO : 𝔽 →+* O :=
    { toFun := fun c => ⟨algebraMap 𝔽 L c, by
        rw [a2c_memO_iff]
        by_cases hc : c = 0
        · subst hc; simp
        · rw [G.norm_const c hc]
      ⟩
      map_zero' := Subtype.ext (by simp)
      map_one' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  let zO : Fin h → O := fun i =>
    ⟨G.ζ i, (a2c_memO_iff _).mpr (by rw [G.norm_zeta i])⟩
  let R0toO : R0 →+* O := MvPolynomial.eval₂Hom constO zO
  have hR0toO_val : ∀ P : R0, ((R0toO P : O) : L) = aeval G.ζ P := by
    let ψL : R0 →+* L := (Subring.subtype O).comp R0toO
    have hψ : ψL = (MvPolynomial.aeval G.ζ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        dsimp [ψL, R0toO, constO]
        simp [MvPolynomial.aeval_C]
      · intro i
        dsimp [ψL, R0toO, zO]
        simp [MvPolynomial.aeval_X]
    intro P
    change ψL P = aeval G.ζ P
    rw [hψ]
    rfl
  let φ0 : R0 →+* kL := (IsLocalRing.residue O).comp R0toO
  have hφ0_inj : Function.Injective φ0 := by
    intro P Q hPQ
    by_contra hne
    have hD : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hdiff : φ0 (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
    have hres0 : IsLocalRing.residue O (R0toO (P - Q)) = 0 := hdiff
    have hval : ((R0toO (P - Q) : O) : L) ∈ 𝒪[L] := (R0toO (P - Q)).2
    have hlt : ‖((R0toO (P - Q) : O) : L)‖ < 1 :=
      (a2c_residue_zero_iff (R0toO (P - Q)).2).mp hres0
    rw [hR0toO_val (P - Q), G.residue_indep (P - Q) hD] at hlt
    exact lt_irrefl 1 hlt
  let K0 := FractionRing R0
  let K0toK : K0 →+* kL := IsFractionRing.lift hφ0_inj
  letI : Algebra K0 kL := K0toK.toAlgebra
  have hK0_alg (P : R0) : K0toK (algebraMap R0 K0 P) = φ0 P :=
    IsFractionRing.lift_algebraMap hφ0_inj P
  obtain ⟨d0, w0, hw0_norm, hw0⟩ := G.residue_finite
  let resW : Fin d0 → kL := fun j =>
    IsLocalRing.residue O ⟨w0 j, (a2c_memO_iff _).mpr (hw0_norm j)⟩
  have hspan : ⊤ ≤ Submodule.span K0 (Set.range resW) := by
    intro a _
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective a
    have hy_norm : ‖(y : L)‖ ≤ 1 := (a2c_memO_iff _).mp y.2
    obtain ⟨D, P, hDne, hineq⟩ := hw0 (y : L) hy_norm
    have hDval : ‖aeval G.ζ D‖ = 1 := G.residue_indep D hDne
    have hD_mem : aeval G.ζ D ∈ O := (a2c_memO_iff _).mpr hDval.le
    let DO : O := ⟨aeval G.ζ D, hD_mem⟩
    have hDres_ne : IsLocalRing.residue O DO ≠ 0 := by
      intro h0
      have hlt := (a2c_residue_zero_iff DO.2).mp h0
      change ‖aeval G.ζ D‖ < 1 at hlt
      rw [hDval] at hlt
      exact lt_irrefl 1 hlt
    let evalO : R0 →+* O := R0toO
    let SO : O := ∑ j : Fin d0, evalO (P j) * ⟨w0 j, (a2c_memO_iff _).mpr (hw0_norm j)⟩
    let DOy : O := DO * y
    have hSO_val : (SO : L) = ∑ j : Fin d0, aeval G.ζ (P j) * w0 j := by
      dsimp [SO, evalO, R0toO]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      -- eval₂Hom val is aeval; use hR0toO_val
      congr 1
      exact hR0toO_val (P j)
    have hdiff_lt : ‖((DOy - SO : O) : L)‖ < 1 := by
      have hv : ((DOy - SO : O) : L) = aeval G.ζ D * (y : L) -
          ∑ j : Fin d0, aeval G.ζ (P j) * w0 j := by
        change (DOy : L) - (SO : L) = _
        rw [hSO_val]
        have hDOy : (DOy : L) = aeval G.ζ D * (y : L) := by
          dsimp [DOy, DO]
        rw [hDOy]
      rw [hv]
      exact hineq
    have hdiff_res : IsLocalRing.residue O (DOy - SO) = 0 :=
      (a2c_residue_zero_iff (DOy - SO).2).mpr hdiff_lt
    have hres_eq : IsLocalRing.residue O DO * a =
        ∑ j : Fin d0, φ0 (P j) * resW j := by
      have h1 : IsLocalRing.residue O (DOy - SO) =
          IsLocalRing.residue O DOy - IsLocalRing.residue O SO := map_sub (IsLocalRing.residue O) DOy SO
      rw [hdiff_res] at h1
      have h2 : IsLocalRing.residue O DOy = IsLocalRing.residue O SO := by
        have := eq_of_sub_eq_zero h1.symm
        simpa using this
      rw [← hy]
      change IsLocalRing.residue O DO * IsLocalRing.residue O y = _
      have h2' : IsLocalRing.residue O DO * IsLocalRing.residue O y =
          IsLocalRing.residue O SO := by
        rw [← map_mul]
        exact h2
      rw [h2']
      dsimp [SO, resW]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      rfl
    let invK0 : K0 := (algebraMap R0 K0 D)⁻¹
    have hφD : φ0 D = IsLocalRing.residue O DO := by
      apply congrArg (IsLocalRing.residue O)
      apply Subtype.ext
      exact hR0toO_val D
    have hinv_alg : K0toK invK0 = (IsLocalRing.residue O DO)⁻¹ := by
      dsimp [invK0]
      rw [map_inv₀, hK0_alg D, hφD]
    have hcomb : a = ∑ j : Fin d0,
        (algebraMap R0 K0 (P j) * invK0) • resW j := by
      calc a = (IsLocalRing.residue O DO)⁻¹ *
            ∑ j : Fin d0, φ0 (P j) * resW j := by
            rw [← hres_eq]
            field_simp [hDres_ne]
        _ = ∑ j : Fin d0, (algebraMap R0 K0 (P j) * invK0) • resW j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Algebra.smul_def]
            change (IsLocalRing.residue O DO)⁻¹ * (φ0 (P j) * resW j) =
              K0toK (algebraMap R0 K0 (P j) * invK0) * resW j
            rw [map_mul, hK0_alg (P j), hinv_alg]
            ring
    rw [hcomb]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hspan_eq : Submodule.span K0 (Set.range resW) = ⊤ := le_antisymm le_top hspan
  have hfg : (⊤ : Submodule K0 kL).FG := by
    rw [← hspan_eq]
    exact Submodule.fg_span (Set.finite_range resW)
  haveI : Module.Finite K0 kL := ⟨hfg⟩
  let m : ℕ := Module.finrank K0 kL
  let b0 : Module.Basis (Fin m) K0 kL := Module.finBasis K0 kL
  let R := MvPolynomial (Fin h') K0
  let S := MvPolynomial (Fin h') kL
  letI : Algebra R S := (MvPolynomial.map (algebraMap K0 kL)).toAlgebra
  let v : Fin m → S := fun i => MvPolynomial.C (b0 i)
  have hrepr0 : ∀ y : kL, ∑ i : Fin m, b0.repr y i • b0 i = y := by
    intro y
    have := b0.linearCombination_repr y
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using this
  have hli : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro r hr i
    apply MvPolynomial.ext
    intro ν
    have hcoeff : (∑ i : Fin m, r i • v i).coeff ν = 0 := by rw [hr]; simp
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hterm : ∀ i : Fin m, (r i • v i).coeff ν =
        algebraMap K0 kL ((r i).coeff ν) * b0 i := by
      intro i
      dsimp [v]
      rw [Algebra.smul_def]
      change (MvPolynomial.map (algebraMap K0 kL) (r i) *
        MvPolynomial.C (b0 i)).coeff ν = _
      rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      ring
    have hcoeff' : ∑ i : Fin m, algebraMap K0 kL ((r i).coeff ν) * b0 i = 0 := by
      simpa [hterm] using hcoeff
    have hsum0 : ∑ i : Fin m, (r i).coeff ν • b0 i = 0 := by
      simpa [Algebra.smul_def] using hcoeff'
    have hz := Fintype.linearIndependent_iff.mp b0.linearIndependent
      (fun i => (r i).coeff ν) hsum0 i
    exact hz
  let q : S → Fin m → R := fun x i =>
    ∑ ν ∈ x.support, MvPolynomial.monomial ν (b0.repr (x.coeff ν) i)
  have hspan_data : ∀ x : S, x = ∑ i : Fin m, q x i • v i := by
    intro x
    apply MvPolynomial.ext
    intro ν
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ i : Fin m, (q x i • v i).coeff ν =
        algebraMap K0 kL (b0.repr (x.coeff ν) i) * b0 i := by
      intro i
      dsimp [q, v]
      rw [Algebra.smul_def]
      change (MvPolynomial.map (algebraMap K0 kL)
        (∑ ν' ∈ x.support, MvPolynomial.monomial ν' (b0.repr (x.coeff ν') i)) *
          MvPolynomial.C (b0 i)).coeff ν = _
      rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      have hqcoeff : (∑ ν' ∈ x.support,
          MvPolynomial.monomial ν' (b0.repr (x.coeff ν') i)).coeff ν =
          if ν ∈ x.support then b0.repr (x.coeff ν) i else 0 := by
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        by_cases hν : ν ∈ x.support
        · rw [Finset.sum_eq_single ν]
          · simp [hν]
          · intro b _ hne; simp [hne]
          · intro hnot; exact absurd hν hnot
        · rw [Finset.sum_eq_zero]
          · simp [hν]
          · intro b hb
            have hne : b ≠ ν := fun h => hν (h ▸ hb)
            simp [hne]
      rw [hqcoeff]
      by_cases hν : ν ∈ x.support
      · simp [hν]; ring
      · have hx0 : x.coeff ν = 0 := by
          rw [MvPolynomial.notMem_support_iff] at hν; exact hν
        simp [hν, hx0]
    have hcoeff' : ∑ i : Fin m, algebraMap K0 kL (b0.repr (x.coeff ν) i) * b0 i =
        x.coeff ν := by
      conv_rhs => rw [← hrepr0 (x.coeff ν)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    exact hcoeff'.symm
  have hspan : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro x _
    rw [hspan_data x]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bK : Module.Basis (Fin m) R S := Module.Basis.mk hli hspan
  haveI : Module.Free R S := Module.Free.of_basis bK
  haveI : Module.Finite R S := Module.Finite.of_basis bK
  have hres_finite : ∃ (d : ℕ) (w : Fin d → K), (∀ j, ‖w j‖ ≤ 1) ∧
      ∀ x : K, ‖x‖ ≤ 1 → ∃ (D : MvPolynomial (Fin (h + h')) 𝔽)
        (P : Fin d → MvPolynomial (Fin (h + h')) 𝔽),
        D ≠ 0 ∧ ‖aeval ζ' D * x - ∑ j, aeval ζ' (P j) * w j‖ < 1 := by
    refine ⟨d0, fun j => gaussC L h' (w0 j), ?_, ?_⟩
    · intro j
      rw [norm_gaussC (L := L) (m := h')]
      exact hw0_norm j
    intro x hxnorm
    obtain ⟨p, s, hsnorm, hpnorm, hnear⟩ :=
      exists_frac_near (L := L) (m := h') x hxnorm
    let redPoly : (f : MvPolynomial (Fin h') L) → gaussNormMv f ≤ 1 → S :=
      fun f hf => ∑ ν ∈ f.support, MvPolynomial.monomial ν
        (IsLocalRing.residue O ⟨f.coeff ν,
          (a2c_memO_iff _).mpr ((norm_coeff_le_gaussNormMv f ν).trans hf)⟩)
    have hred_coeff : ∀ (f : MvPolynomial (Fin h') L) (hf : gaussNormMv f ≤ 1) (ν),
        (redPoly f hf).coeff ν = IsLocalRing.residue O
          ⟨f.coeff ν, (a2c_memO_iff _).mpr ((norm_coeff_le_gaussNormMv f ν).trans hf)⟩ := by
      intro f hf ν
      dsimp [redPoly]
      rw [MvPolynomial.coeff_sum]
      by_cases hν : ν ∈ f.support
      · rw [Finset.sum_eq_single ν]
        · simp
        · intro b _ hne; simp [hne]
        · intro hnot; exact absurd hν hnot
      · rw [Finset.sum_eq_zero]
        · have hf0 : f.coeff ν = 0 := MvPolynomial.notMem_support_iff.mp hν
          have hres0 : IsLocalRing.residue O
              ⟨f.coeff ν, (a2c_memO_iff _).mpr ((norm_coeff_le_gaussNormMv f ν).trans hf)⟩ = 0 := by
            rw [a2c_residue_zero_iff]
            change ‖f.coeff ν‖ < 1
            rw [hf0]; simp
          exact hres0.symm
        · intro b hb
          have hne : b ≠ ν := fun h => hν (h ▸ hb)
          simp [hne]
    let sK : S := redPoly s (le_of_eq hsnorm)
    let pK : S := redPoly p hpnorm
    have hs_ne : s ≠ 0 := by
      intro h0
      rw [h0] at hsnorm
      simp [gaussNormMv] at hsnorm
    have hsK_ne : sK ≠ 0 := by
      have hsup := hsnorm
      dsimp [gaussNormMv] at hsup
      have hsupp_ne : s.support.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply hs_ne
        ext ν
        by_cases h : ν ∈ s.support
        · rw [hne] at h; exact absurd h (by simp)
        · exact MvPolynomial.notMem_support_iff.mp h
      obtain ⟨ν0, hν0, hmax⟩ := Finset.exists_mem_eq_sup s.support hsupp_ne
        (fun m => ‖s.coeff m‖₊)
      have h1 : ‖s.coeff ν0‖ = 1 := by
        have hco : (‖s.coeff ν0‖₊ : ℝ) = 1 := by
          rw [← hmax]; exact hsup
        simpa [coe_nnNorm] using hco
      have hres_ne : IsLocalRing.residue O
          ⟨s.coeff ν0, (a2c_memO_iff _).mpr ((norm_coeff_le_gaussNormMv s ν0).trans
            (le_of_eq hsnorm))⟩ ≠ 0 := by
        intro h0
        have hlt := (a2c_residue_zero_iff _).mp h0
        have : ‖s.coeff ν0‖ < 1 := by simpa using hlt
        linarith
      have hcoeff_ne : sK.coeff ν0 ≠ 0 := by
        rw [hred_coeff s (le_of_eq hsnorm) ν0]
        exact hres_ne
      intro hsK0
      apply hcoeff_ne
      rw [hsK0]; simp
    let Qpoly : Polynomial R := LinearMap.charpoly ((Algebra.lmul R S) sK)
    have hDk_ne : Qpoly.coeff 0 ≠ 0 := by
      intro h0
      have hnorm0 : Algebra.norm R sK = 0 := by
        rw [Algebra.norm_apply]
        have hdet : LinearMap.det (Algebra.lmul R S sK) = 0 := by
          rw [LinearMap.det_eq_sign_charpoly_coeff]
          change (-1) ^ Module.finrank R S * Qpoly.coeff 0 = 0
          rw [h0, mul_zero]
        rw [hdet]
      have hsK0 : sK = 0 := (Algebra.norm_eq_zero_iff (R := R) (S := S)).mp hnorm0
      exact hsK_ne hsK0
    have hpolyeval : Polynomial.aeval sK Qpoly = 0 :=
      Algebra.aeval_self_charpoly_lmul (R := R) (M := S) sK
    have hdecomp : Polynomial.X * Qpoly.divX + Polynomial.C (Qpoly.coeff 0) = Qpoly :=
      Polynomial.X_mul_divX_add Qpoly
    have hae2 : sK * Polynomial.aeval sK Qpoly.divX +
        algebraMap R S (Qpoly.coeff 0) = 0 := by
      have h := congrArg (Polynomial.aeval sK) hdecomp
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hpolyeval] at h
      exact h
    let Dk : R := Qpoly.coeff 0
    let C0 : S := -(Polynomial.aeval sK Qpoly.divX)
    have hDk_rel : algebraMap R S Dk = sK * C0 := by
      dsimp [Dk, C0]
      have h := hae2
      linear_combination h
    let Cpoly : S := C0 * pK
    have hrel_S : algebraMap R S Dk * pK = Cpoly * sK := by
      have h1 : algebraMap R S Dk * pK = (sK * C0) * pK := by rw [hDk_rel]
      have h2 : (sK * C0) * pK = (C0 * pK) * sK := by ring
      rw [h1, h2]
    have hmem_coeff : ∀ ν, Cpoly.coeff ν ∈ Submodule.span K0 (Set.range resW) := fun ν => by
      rw [hspan_eq]; exact Submodule.mem_top
    let ccoef : (Fin h' →₀ ℕ) → Fin d0 → K0 := fun ν =>
      Classical.choose ((Submodule.mem_span_range_iff_exists_fun K0).mp (hmem_coeff ν))
    have hccoef_spec : ∀ ν, ∑ j : Fin d0, ccoef ν j • resW j = Cpoly.coeff ν :=
      fun ν => Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun K0).mp (hmem_coeff ν))
    let Csplit : Fin d0 → R := fun j =>
      ∑ ν ∈ Cpoly.support, MvPolynomial.monomial ν (ccoef ν j)
    have hCsplit : ∑ j : Fin d0, Csplit j • (MvPolynomial.C (resW j) : S) = Cpoly := by
      apply MvPolynomial.ext
      intro ν
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ j : Fin d0, (Csplit j • (MvPolynomial.C (resW j) : S)).coeff ν =
          if ν ∈ Cpoly.support then algebraMap K0 kL (ccoef ν j) * resW j else 0 := by
        intro j
        dsimp [Csplit]
        rw [Algebra.smul_def]
        change (MvPolynomial.map (algebraMap K0 kL)
          (∑ ν' ∈ Cpoly.support, MvPolynomial.monomial ν' (ccoef ν' j)) *
            MvPolynomial.C (resW j)).coeff ν = _
        rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
        have hqcoeff : (∑ ν' ∈ Cpoly.support,
            MvPolynomial.monomial ν' (ccoef ν' j)).coeff ν =
            if ν ∈ Cpoly.support then ccoef ν j else 0 := by
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          by_cases hν : ν ∈ Cpoly.support
          · rw [Finset.sum_eq_single ν]
            · simp [hν]
            · intro b _ hne; simp [hne]
            · intro hnot; exact absurd hν hnot
          · rw [Finset.sum_eq_zero]
            · simp [hν]
            · intro b hb
              have hne : b ≠ ν := fun h => hν (h ▸ hb)
              simp [hne]
        rw [hqcoeff]
        by_cases hν : ν ∈ Cpoly.support
        · simp [hν]; ring
        · simp [hν]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      by_cases hν : ν ∈ Cpoly.support
      · simp only [if_pos hν]
        have hsum : ∑ j : Fin d0, algebraMap K0 kL (ccoef ν j) * resW j =
            ∑ j : Fin d0, ccoef ν j • resW j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def]
        rw [hsum, hccoef_spec ν]
      · simp only [if_neg hν, Finset.sum_const_zero]
        exact (MvPolynomial.notMem_support_iff.mp hν).symm
    classical
    let T : Finset K0 := insert 0 ((Dk.support.image fun ν => Dk.coeff ν) ∪
      (Finset.univ.biUnion fun j : Fin d0 =>
        (Csplit j).support.image fun ν => (Csplit j).coeff ν))
    obtain ⟨bden, hbden⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (M := nonZeroDivisors R0) (S := K0) T
    have hbden_ne : (bden : R0) ≠ 0 := by
      intro h0
      have hmem := bden.2
      rw [mem_nonZeroDivisors_iff] at hmem
      exact one_ne_zero (hmem.2 1 (by simp [h0]))
    let num (a : K0) (ha : a ∈ T) : R0 := Classical.choose (hbden a ha)
    have hnum_spec : ∀ a (ha : a ∈ T),
        algebraMap R0 K0 (num a ha) = (bden : R0) • a :=
      fun a ha => Classical.choose_spec (hbden a ha)
    let liftPoly (F : R) (hF : ∀ ν ∈ F.support, F.coeff ν ∈ T) :
        MvPolynomial (Fin h') R0 :=
      ∑ t ∈ F.support.attach, MvPolynomial.monomial t.1 (num (F.coeff t.1) (hF t.1 t.2))
    have hlift_map : ∀ (F : R) (hF : ∀ ν ∈ F.support, F.coeff ν ∈ T),
        MvPolynomial.map (algebraMap R0 K0) (liftPoly F hF) =
          MvPolynomial.C (algebraMap R0 K0 (bden : R0)) * F := by
      intro F hF
      apply MvPolynomial.ext
      intro ν
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
      by_cases hν : ν ∈ F.support
      · have hcoeff_lift : (liftPoly F hF).coeff ν =
            num (F.coeff ν) (hF ν hν) := by
          dsimp [liftPoly]
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single ⟨ν, hν⟩]
          · simp
          · intro b _ hne
            have hbn : b.1 ≠ ν := fun h => hne (Subtype.ext h)
            simp [hbn]
          · intro hnot; exact absurd (Finset.mem_attach _ ⟨ν, hν⟩) hnot
        rw [hcoeff_lift, hnum_spec (F.coeff ν) (hF ν hν)]
        simp [Algebra.smul_def]
      · have hF0 : F.coeff ν = 0 := MvPolynomial.notMem_support_iff.mp hν
        have hcoeff_lift : (liftPoly F hF).coeff ν = 0 := by
          dsimp [liftPoly]
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbn : b.1 ≠ ν := fun h => hν (h ▸ b.2)
          simp [hbn]
        simp [hcoeff_lift, hF0]
    have hDk_mem : ∀ ν ∈ Dk.support, Dk.coeff ν ∈ T := by
      intro ν hν
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ν, hν, rfl⟩))
    have hCsplit_mem : ∀ j, ∀ ν ∈ (Csplit j).support, (Csplit j).coeff ν ∈ T := by
      intro j ν hν
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨ν, hν, rfl⟩⟩
    let e : Fin (h + h') ≃ Fin h' ⊕ Fin h :=
      finSumFinEquiv.symm.trans (Equiv.sumComm (Fin h) (Fin h'))
    let toFull (F : MvPolynomial (Fin h') R0) : MvPolynomial (Fin (h + h')) 𝔽 :=
      (MvPolynomial.renameEquiv 𝔽 e).symm
        ((MvPolynomial.sumAlgEquiv 𝔽 (Fin h') (Fin h)).symm F)
    have htoFull_inj : Function.Injective toFull := by
      intro A B hh
      have h1 : (MvPolynomial.sumAlgEquiv 𝔽 (Fin h') (Fin h)).symm A =
          (MvPolynomial.sumAlgEquiv 𝔽 (Fin h') (Fin h)).symm B := by
        dsimp [toFull] at hh
        exact (MvPolynomial.renameEquiv 𝔽 e).symm.injective hh
      exact (MvPolynomial.sumAlgEquiv 𝔽 (Fin h') (Fin h)).symm.injective h1
    have hEvalFull : ∀ F : MvPolynomial (Fin h') R0,
        aeval ζ' (toFull F) = gaussPoly L h' (MvPolynomial.map
          (MvPolynomial.aeval G.ζ).toRingHom F) := by
      intro F
      let T2 : MvPolynomial (Fin (h + h')) 𝔽 →+* K :=
        (gaussPoly L h').comp
          ((MvPolynomial.map (MvPolynomial.aeval G.ζ).toRingHom).comp
            ((MvPolynomial.sumAlgEquiv 𝔽 (Fin h') (Fin h)).toRingHom.comp
              (MvPolynomial.renameEquiv 𝔽 e).toRingHom))
      have hTR : (MvPolynomial.aeval ζ').toRingHom = T2 := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change aeval ζ' (MvPolynomial.C c) = T2 (MvPolynomial.C c)
          simp only [MvPolynomial.aeval_C]
          dsimp [T2]
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
          simp only [MvPolynomial.sumAlgEquiv_C_inl, MvPolynomial.map_C, AlgHom.coe_toRingHom]
          rw [MvPolynomial.aeval_C (R := 𝔽) (S₁ := L) (σ := Fin h) G.ζ c]
          change algebraMap 𝔽 K c = gaussC L h' (algebraMap 𝔽 L c)
          rfl
        · intro j
          change aeval ζ' (MvPolynomial.X j) = T2 (MvPolynomial.X j)
          simp only [MvPolynomial.aeval_X]
          refine Fin.addCases (fun i => ?_) (fun k => ?_) j
          · dsimp [T2, ζ', e]
            rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
            have he : (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin h) (Fin h'))) (Fin.castAdd h' i) = Sum.inr i := by
              simp [finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply]
            rw [he]
            simp only [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C, map_C,
              AlgHom.coe_toRingHom]
            rw [MvPolynomial.aeval_X (R := 𝔽) (S₁ := L) (σ := Fin h) G.ζ i]
            rw [Fin.append_left]
            rfl
          · dsimp [T2, ζ', e]
            rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
            have he : (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin h) (Fin h'))) (Fin.natAdd h k) = Sum.inl k := by
              simp [finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply]
            rw [he]
            simp only [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X]
            rw [Fin.append_right]
            rfl
      have hP := toFull F
      have hQ : MvPolynomial.sumAlgEquiv 𝔽 (Fin h') (Fin h)
          (MvPolynomial.renameEquiv 𝔽 e (toFull F)) = F := by
        dsimp [toFull]
        simp
      have h1 := congrArg (fun f => f (toFull F)) hTR
      dsimp [T2] at h1
      rw [hQ] at h1
      simpa using h1
    let QD : MvPolynomial (Fin h') R0 := liftPoly Dk hDk_mem
    let DL : MvPolynomial (Fin h') L :=
      MvPolynomial.map (MvPolynomial.aeval G.ζ).toRingHom QD
    let Dfull : MvPolynomial (Fin (h + h')) 𝔽 := toFull QD
    have hQD_map : MvPolynomial.map (algebraMap R0 K0) QD =
        MvPolynomial.C (algebraMap R0 K0 (bden : R0)) * Dk :=
      hlift_map Dk hDk_mem
    have hC_alg_ne : algebraMap R0 K0 (bden : R0) ≠ 0 := by
      intro h0
      exact hbden_ne ((IsFractionRing.injective R0 K0) (by simpa using h0))
    have hCpoly_ne : MvPolynomial.C (algebraMap R0 K0 (bden : R0)) * Dk ≠ 0 := by
      apply mul_ne_zero
      · intro hC; apply hC_alg_ne
        have := congrArg (fun p => p.coeff 0) hC
        simpa using this
      · exact hDk_ne
    have hQD_ne : QD ≠ 0 := by
      intro h0
      apply hCpoly_ne
      rw [← hQD_map, h0]; simp
    have hDfull_ne : Dfull ≠ 0 := by
      intro h0
      apply hQD_ne
      have hzero : toFull (0 : MvPolynomial (Fin h') R0) = 0 := by simp [toFull]
      exact htoFull_inj (by simpa [Dfull] using h0.trans hzero.symm)
    have hcoeff_le_one : ∀ f : MvPolynomial (Fin h') L,
        (∀ ν, ‖f.coeff ν‖ ≤ 1) → gaussNormMv f ≤ 1 := by
      intro f hfc
      rw [gaussNormMv]
      have hsup : f.support.sup (fun m => ‖f.coeff m‖₊) ≤ (1 : NNReal) := by
        refine Finset.sup_le fun m _ => ?_
        rw [← NNReal.coe_le_coe]
        have := hfc m
        rw [coe_nnNorm]
        simpa using this
      exact_mod_cast hsup
    have hmap_aeval_coeff_le : ∀ Q : MvPolynomial (Fin h') R0,
        gaussNormMv (MvPolynomial.map (MvPolynomial.aeval G.ζ).toRingHom Q) ≤ 1 := by
      intro Q
      apply hcoeff_le_one
      intro ν
      have hcoef : (MvPolynomial.map (MvPolynomial.aeval G.ζ).toRingHom Q).coeff ν =
          (MvPolynomial.aeval G.ζ) (Q.coeff ν) := by
        simpa [AlgHom.coe_toRingHom] using
          MvPolynomial.coeff_map (f := (MvPolynomial.aeval G.ζ).toRingHom) Q ν
      rw [hcoef]
      by_cases hq : Q.coeff ν = 0
      · rw [hq]; simp
      · rw [G.residue_indep _ hq]
    have hDL_le : gaussNormMv DL ≤ 1 := hmap_aeval_coeff_le QD
    let QP : Fin d0 → MvPolynomial (Fin h') R0 := fun j =>
      liftPoly (Csplit j) (hCsplit_mem j)
    let PL : Fin d0 → MvPolynomial (Fin h') L := fun j =>
      MvPolynomial.map (MvPolynomial.aeval G.ζ).toRingHom (QP j)
    have hPL_le : ∀ j, gaussNormMv (PL j) ≤ 1 := fun j => hmap_aeval_coeff_le (QP j)
    let Pfull : Fin d0 → MvPolynomial (Fin (h + h')) 𝔽 := fun j => toFull (QP j)
    have hP_eval : ∀ j, aeval ζ' (Pfull j) = gaussPoly L h' (PL j) :=
      fun j => hEvalFull (QP j)
    have hD_eval : aeval ζ' Dfull = gaussPoly L h' DL := hEvalFull QD
    have hred_map_aeval : ∀ Q : MvPolynomial (Fin h') R0,
        redPoly (MvPolynomial.map (MvPolynomial.aeval G.ζ).toRingHom Q)
          (hmap_aeval_coeff_le Q) =
        MvPolynomial.map (algebraMap K0 kL) (MvPolynomial.map (algebraMap R0 K0) Q) := by
      intro Q
      apply MvPolynomial.ext
      intro ν
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
      have hcoef : (MvPolynomial.map (MvPolynomial.aeval G.ζ).toRingHom Q).coeff ν =
          (MvPolynomial.aeval G.ζ) (Q.coeff ν) := by
        simpa [AlgHom.coe_toRingHom] using
          MvPolynomial.coeff_map (f := (MvPolynomial.aeval G.ζ).toRingHom) Q ν
      have hsub : (⟨(MvPolynomial.map (MvPolynomial.aeval G.ζ).toRingHom Q).coeff ν,
          (a2c_memO_iff _).mpr ((norm_coeff_le_gaussNormMv _ ν).trans (hmap_aeval_coeff_le Q))⟩ : O) =
          ⟨(MvPolynomial.aeval G.ζ) (Q.coeff ν), by
            rw [a2c_memO_iff]
            by_cases hq : Q.coeff ν = 0
            · rw [hq]; simp
            · rw [G.residue_indep _ hq]⟩ := Subtype.ext hcoef
      rw [hred_coeff (MvPolynomial.map (MvPolynomial.aeval G.ζ).toRingHom Q) (hmap_aeval_coeff_le Q) ν, hsub]
      change IsLocalRing.residue O ⟨(MvPolynomial.aeval G.ζ) (Q.coeff ν), _⟩ =
        K0toK (algebraMap R0 K0 (Q.coeff ν))
      rw [hK0_alg (Q.coeff ν)]
      change IsLocalRing.residue O _ = φ0 (Q.coeff ν)
      dsimp [φ0]
      congr 1
      apply Subtype.ext
      exact (hR0toO_val (Q.coeff ν)).symm
    have hred_DL : redPoly DL hDL_le =
        MvPolynomial.C (algebraMap K0 kL (algebraMap R0 K0 (bden : R0))) *
          (algebraMap R S Dk) := by
      have h := hred_map_aeval QD
      rw [hQD_map] at h
      simp only [map_mul, map_C] at h
      rw [RingHom.algebraMap_toAlgebra (MvPolynomial.map (algebraMap K0 kL))]
      simpa [DL] using h
    have hred_PL : ∀ j, redPoly (PL j) (hPL_le j) =
        MvPolynomial.C (algebraMap K0 kL (algebraMap R0 K0 (bden : R0))) *
          (algebraMap R S (Csplit j)) := by
      intro j
      have h := hred_map_aeval (QP j)
      rw [hlift_map (Csplit j) (hCsplit_mem j)] at h
      simp only [map_mul, map_C] at h
      rw [RingHom.algebraMap_toAlgebra (MvPolynomial.map (algebraMap K0 kL))]
      simpa [PL, QP] using h
    let toO : (f : MvPolynomial (Fin h') L) → gaussNormMv f ≤ 1 →
        MvPolynomial (Fin h') O := fun f hf =>
      ∑ ν ∈ f.support, MvPolynomial.monomial ν
        ⟨f.coeff ν, (a2c_memO_iff _).mpr ((norm_coeff_le_gaussNormMv f ν).trans hf)⟩
    have htoO_map : ∀ (f : MvPolynomial (Fin h') L) (hf : gaussNormMv f ≤ 1),
        MvPolynomial.map (Subring.subtype O) (toO f hf) = f := by
      intro f hf
      apply MvPolynomial.ext
      intro ν
      rw [MvPolynomial.coeff_map]
      by_cases hν : ν ∈ f.support
      · have hc : (toO f hf).coeff ν =
            ⟨f.coeff ν, (a2c_memO_iff _).mpr ((norm_coeff_le_gaussNormMv f ν).trans hf)⟩ := by
          dsimp [toO]
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single ν]
          · simp
          · intro b _ hne; simp [hne]
          · intro hnot; exact absurd hν hnot
        rw [hc]
        rfl
      · have hf0 : f.coeff ν = 0 := MvPolynomial.notMem_support_iff.mp hν
        have hc : (toO f hf).coeff ν = 0 := by
          dsimp [toO]
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : b ≠ ν := fun h => hν (h ▸ hb)
          simp [hne]
        rw [hc, hf0]
        simp
    have htoO_red : ∀ (f : MvPolynomial (Fin h') L) (hf : gaussNormMv f ≤ 1),
        redPoly f hf = MvPolynomial.map (IsLocalRing.residue O) (toO f hf) := by
      intro f hf
      apply MvPolynomial.ext
      intro ν
      rw [MvPolynomial.coeff_map]
      by_cases hν : ν ∈ f.support
      · have hc : (toO f hf).coeff ν =
            ⟨f.coeff ν, (a2c_memO_iff _).mpr ((norm_coeff_le_gaussNormMv f ν).trans hf)⟩ := by
          dsimp [toO]
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single ν]
          · simp
          · intro b _ hne; simp [hne]
          · intro hnot; exact absurd hν hnot
        rw [hc]
        exact (hred_coeff f hf ν)
      · have hf0 : f.coeff ν = 0 := MvPolynomial.notMem_support_iff.mp hν
        have hc : (toO f hf).coeff ν = 0 := by
          dsimp [toO]
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : b ≠ ν := fun h => hν (h ▸ hb)
          simp [hne]
        have hred0 : (redPoly f hf).coeff ν = 0 := by
          dsimp [redPoly]
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : b ≠ ν := fun h => hν (h ▸ hb)
          simp [hne]
        rw [hc, hred0]
        simp
    have htoO_mul : ∀ (f g : MvPolynomial (Fin h') L) (hf : gaussNormMv f ≤ 1)
        (hg : gaussNormMv g ≤ 1) (hfg : gaussNormMv (f * g) ≤ 1),
        toO (f * g) hfg = toO f hf * toO g hg := by
      intro f g hf hg hfg
      apply MvPolynomial.map_injective (Subring.subtype O) Subtype.val_injective
      rw [htoO_map (f * g) hfg, map_mul, htoO_map f hf, htoO_map g hg]
    have htoO_add : ∀ (f g : MvPolynomial (Fin h') L) (hf : gaussNormMv f ≤ 1)
        (hg : gaussNormMv g ≤ 1) (hfg : gaussNormMv (f + g) ≤ 1),
        toO (f + g) hfg = toO f hf + toO g hg := by
      intro f g hf hg hfg
      apply MvPolynomial.map_injective (Subring.subtype O) Subtype.val_injective
      rw [htoO_map (f + g) hfg, map_add, htoO_map f hf, htoO_map g hg]
    have htoO_neg : ∀ (f : MvPolynomial (Fin h') L) (hf : gaussNormMv f ≤ 1)
        (hneg : gaussNormMv (-f) ≤ 1), toO (-f) hneg = -toO f hf := by
      intro f hf hneg
      apply MvPolynomial.map_injective (Subring.subtype O) Subtype.val_injective
      rw [htoO_map (-f) hneg, map_neg, htoO_map f hf]
    have htoO_C : ∀ (a : L) (hga : gaussNormMv (MvPolynomial.C a) ≤ 1)
        (ha : ‖a‖ ≤ 1), toO (MvPolynomial.C a) hga =
        MvPolynomial.C (⟨a, (a2c_memO_iff _).mpr ha⟩ : O) := by
      intro a hga ha
      apply MvPolynomial.map_injective (Subring.subtype O) Subtype.val_injective
      rw [htoO_map (MvPolynomial.C a) hga, map_C]
      congr 1
    have hmul_le : ∀ f g : MvPolynomial (Fin h') L,
        gaussNormMv f ≤ 1 → gaussNormMv g ≤ 1 → gaussNormMv (f * g) ≤ 1 := by
      intro f g hf hg
      rw [gaussNormMv_mul]
      nlinarith [gaussNormMv_nonneg f, gaussNormMv_nonneg g]
    have hadd_le : ∀ f g : MvPolynomial (Fin h') L,
        gaussNormMv f ≤ 1 → gaussNormMv g ≤ 1 → gaussNormMv (f + g) ≤ 1 := by
      intro f g hf hg
      exact (gaussNormMv_add_le f g).trans (max_le hf hg)
    have hneg_le : ∀ f : MvPolynomial (Fin h') L,
        gaussNormMv f ≤ 1 → gaussNormMv (-f) ≤ 1 := by
      intro f hf
      apply hcoeff_le_one
      intro ν
      rw [MvPolynomial.coeff_neg, norm_neg]
      exact le_trans (norm_coeff_le_gaussNormMv f ν) hf
    have hred_mul : ∀ (f g : MvPolynomial (Fin h') L) (hf : gaussNormMv f ≤ 1)
        (hg : gaussNormMv g ≤ 1) (hfg : gaussNormMv (f * g) ≤ 1),
        redPoly (f * g) hfg = redPoly f hf * redPoly g hg := by
      intro f g hf hg hfg
      rw [htoO_red (f * g) hfg, htoO_red f hf, htoO_red g hg,
        ← map_mul, ← htoO_mul f g hf hg hfg]
    have hred_C : ∀ (a : L) (ha : ‖a‖ ≤ 1) (hga : gaussNormMv (MvPolynomial.C a) ≤ 1),
        redPoly (MvPolynomial.C a) hga =
          MvPolynomial.C (IsLocalRing.residue O ⟨a, (a2c_memO_iff _).mpr ha⟩) := by
      intro a ha hga
      rw [htoO_red (MvPolynomial.C a) hga, htoO_C a hga ha, map_C]
    have hCw_le : ∀ j : Fin d0,
        gaussNormMv (MvPolynomial.C (w0 j) : MvPolynomial (Fin h') L) ≤ 1 := by
      intro j
      rw [gaussNormMv_C]
      exact hw0_norm j
    let Cw : Fin d0 → MvPolynomial (Fin h') L := fun j => MvPolynomial.C (w0 j)
    let T : Fin d0 → MvPolynomial (Fin h') L := fun j => PL j * Cw j * s
    have hT_le : ∀ j, gaussNormMv (T j) ≤ 1 := fun j =>
      hmul_le _ _ (hmul_le _ _ (hPL_le j) (hCw_le j)) (le_of_eq hsnorm)
    have hsum_le_finset : ∀ (S : Finset (Fin d0))
        (f : Fin d0 → MvPolynomial (Fin h') L),
        (∀ j ∈ S, gaussNormMv (f j) ≤ 1) → gaussNormMv (∑ j ∈ S, f j) ≤ 1 := by
      intro S f hf
      classical
      induction S using Finset.induction_on with
      | empty => simp [gaussNormMv]
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        exact hadd_le _ _ (hf a (Finset.mem_insert_self a S))
          (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hsumT_le : gaussNormMv (∑ j : Fin d0, T j) ≤ 1 := by
      simpa using hsum_le_finset Finset.univ T fun j _ => hT_le j
    let Fpoly : MvPolynomial (Fin h') L := DL * p - ∑ j : Fin d0, T j
    have hDLp_le : gaussNormMv (DL * p) ≤ 1 := hmul_le DL p hDL_le hpnorm
    have hF_le : gaussNormMv Fpoly ≤ 1 := by
      have hsplit : Fpoly = DL * p + -(∑ j : Fin d0, T j) := by
        dsimp [Fpoly]; abel
      rw [hsplit]
      exact hadd_le _ _ hDLp_le (hneg_le _ hsumT_le)
    have hsG_norm : ‖gaussPoly L h' s‖ = 1 := by
      rw [norm_gaussPoly (L := L) (m := h')]
      exact hsnorm
    have hsG_ne : gaussPoly L h' s ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hsG_norm
      norm_num at hsG_norm
    let sc : kL := algebraMap K0 kL (algebraMap R0 K0 (bden : R0))
    have hred_DL' : redPoly DL hDL_le = MvPolynomial.C sc * (algebraMap R S Dk) := by
      simpa [sc] using hred_DL
    have hred_PL' : ∀ j, redPoly (PL j) (hPL_le j) =
        MvPolynomial.C sc * (algebraMap R S (Csplit j)) := fun j => by
      simpa [sc] using hred_PL j
    let termsO : MvPolynomial (Fin h') O :=
      toO (DL * p) hDLp_le - ∑ j : Fin d0, toO (T j) (hT_le j)
    have hO_F : toO Fpoly hF_le = termsO := by
      apply MvPolynomial.map_injective (Subring.subtype O) Subtype.val_injective
      rw [htoO_map Fpoly hF_le]
      change Fpoly = MvPolynomial.map (Subring.subtype O)
        (toO (DL * p) hDLp_le - ∑ j : Fin d0, toO (T j) (hT_le j))
      rw [show MvPolynomial.map (Subring.subtype O)
          (toO (DL * p) hDLp_le - ∑ j : Fin d0, toO (T j) (hT_le j)) =
          MvPolynomial.map (Subring.subtype O) (toO (DL * p) hDLp_le) -
            MvPolynomial.map (Subring.subtype O) (∑ j : Fin d0, toO (T j) (hT_le j))
          from map_sub (MvPolynomial.map (Subring.subtype O)) _ _]
      rw [htoO_map (DL * p) hDLp_le]
      rw [show MvPolynomial.map (Subring.subtype O) (∑ j : Fin d0, toO (T j) (hT_le j)) =
          ∑ j : Fin d0, MvPolynomial.map (Subring.subtype O) (toO (T j) (hT_le j))
          from map_sum (MvPolynomial.map (Subring.subtype O)) _ _]
      have hsum_eq : ∑ j : Fin d0, MvPolynomial.map (Subring.subtype O)
          (toO (T j) (hT_le j)) = ∑ j : Fin d0, T j := by
        refine Finset.sum_congr rfl fun j _ => htoO_map (T j) (hT_le j)
      rw [hsum_eq]
    have hred_DLp : redPoly (DL * p) hDLp_le =
        MvPolynomial.C sc * (algebraMap R S Dk * pK) := by
      rw [hred_mul DL p hDL_le hpnorm hDLp_le, hred_DL']
      ring
    have hred_T : ∀ j : Fin d0, redPoly (T j) (hT_le j) =
        MvPolynomial.C sc * ((algebraMap R S (Csplit j) *
          MvPolynomial.C (resW j)) * sK) := by
      intro j
      have h1 : gaussNormMv (PL j * Cw j) ≤ 1 := hmul_le _ _ (hPL_le j) (hCw_le j)
      have hred1 : redPoly (PL j * Cw j) h1 =
          MvPolynomial.C sc * algebraMap R S (Csplit j) * MvPolynomial.C (resW j) := by
        rw [hred_mul (PL j) (Cw j) (hPL_le j) (hCw_le j) h1, hred_PL' j]
        have hCw_val : redPoly (Cw j) (hCw_le j) = MvPolynomial.C (resW j) := by
          dsimp [Cw]
          exact hred_C (w0 j) (hw0_norm j) (hCw_le j)
        rw [hCw_val]
      have h2 : gaussNormMv ((PL j * Cw j) * s) ≤ 1 := by simpa [T] using hT_le j
      change redPoly ((PL j * Cw j) * s) h2 = _
      rw [hred_mul (PL j * Cw j) s h1 (le_of_eq hsnorm) h2, hred1]
      have hsred : redPoly s (le_of_eq hsnorm) = sK := rfl
      rw [hsred]
      ring
    have hred_Fpoly : redPoly Fpoly hF_le = 0 := by
      rw [htoO_red Fpoly hF_le, hO_F]
      change MvPolynomial.map (IsLocalRing.residue O)
        (toO (DL * p) hDLp_le - ∑ j : Fin d0, toO (T j) (hT_le j)) = 0
      rw [show MvPolynomial.map (IsLocalRing.residue O)
          (toO (DL * p) hDLp_le - ∑ j : Fin d0, toO (T j) (hT_le j)) =
          MvPolynomial.map (IsLocalRing.residue O) (toO (DL * p) hDLp_le) -
            MvPolynomial.map (IsLocalRing.residue O) (∑ j : Fin d0, toO (T j) (hT_le j))
          from map_sub (MvPolynomial.map (IsLocalRing.residue O)) _ _]
      rw [show MvPolynomial.map (IsLocalRing.residue O)
          (∑ j : Fin d0, toO (T j) (hT_le j)) =
          ∑ j : Fin d0, MvPolynomial.map (IsLocalRing.residue O) (toO (T j) (hT_le j))
          from map_sum (MvPolynomial.map (IsLocalRing.residue O)) _ _]
      rw [← htoO_red (DL * p) hDLp_le]
      have hsum_map : (∑ j : Fin d0, MvPolynomial.map (IsLocalRing.residue O)
          (toO (T j) (hT_le j))) = ∑ j : Fin d0, redPoly (T j) (hT_le j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (htoO_red (T j) (hT_le j)).symm
      rw [hsum_map]
      rw [hred_DLp]
      have hsumred : ∑ j : Fin d0, redPoly (T j) (hT_le j) =
          ∑ j : Fin d0, MvPolynomial.C sc * ((algebraMap R S (Csplit j) *
            MvPolynomial.C (resW j)) * sK) := by
        refine Finset.sum_congr rfl fun j _ => hred_T j
      rw [hsumred]
      have hsmul : ∀ j : Fin d0, Csplit j • (MvPolynomial.C (resW j) : S) =
          algebraMap R S (Csplit j) * MvPolynomial.C (resW j) := fun j =>
        Algebra.smul_def (Csplit j) (MvPolynomial.C (resW j))
      have hsplit : ∑ j : Fin d0, algebraMap R S (Csplit j) *
          MvPolynomial.C (resW j) = Cpoly := by
        rw [← hCsplit]
        refine Finset.sum_congr rfl fun j _ => (hsmul j).symm
      have hrel : algebraMap R S Dk * pK - Cpoly * sK = 0 := by
        rw [← hrel_S]; exact sub_self _
      calc MvPolynomial.C sc * (algebraMap R S Dk * pK) -
            ∑ j : Fin d0, MvPolynomial.C sc * ((algebraMap R S (Csplit j) *
              MvPolynomial.C (resW j)) * sK)
          = MvPolynomial.C sc * (algebraMap R S Dk * pK -
              (∑ j : Fin d0, algebraMap R S (Csplit j) *
                MvPolynomial.C (resW j)) * sK) := by
            have hsumfactor : ∑ j : Fin d0, MvPolynomial.C sc *
                ((algebraMap R S (Csplit j) * MvPolynomial.C (resW j)) * sK) =
                MvPolynomial.C sc * ((∑ j : Fin d0, algebraMap R S (Csplit j) *
                  MvPolynomial.C (resW j)) * sK) := by
              rw [Finset.sum_mul, Finset.mul_sum]
            rw [hsumfactor]
            ring
        _ = 0 := by rw [hsplit, hrel, mul_zero]
    have hcoeff_lt : ∀ ν, ‖Fpoly.coeff ν‖ < 1 := by
      intro ν
      have h0 : (redPoly Fpoly hF_le).coeff ν = 0 := by rw [hred_Fpoly]; simp
      rw [hred_coeff Fpoly hF_le ν] at h0
      exact (a2c_residue_zero_iff _).mp h0
    have hF_lt : gaussNormMv Fpoly < 1 := by
      by_cases hzero : Fpoly = 0
      · rw [hzero]; simp [gaussNormMv]
      · have hsupp_ne : Fpoly.support.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          apply hzero
          ext ν
          by_cases hh : ν ∈ Fpoly.support
          · rw [hne] at hh; exact absurd hh (by simp)
          · exact MvPolynomial.notMem_support_iff.mp hh
        obtain ⟨ν0, hν0, hmax⟩ := Finset.exists_mem_eq_sup Fpoly.support hsupp_ne
          (fun m => ‖Fpoly.coeff m‖₊)
        have hnn : ‖Fpoly.coeff ν0‖₊ < (1 : NNReal) := by exact_mod_cast hcoeff_lt ν0
        have hNN : Fpoly.support.sup (fun m => ‖Fpoly.coeff m‖₊) < (1 : NNReal) := by
          rw [hmax]; exact hnn
        rw [gaussNormMv]
        exact_mod_cast hNN
    have hFpoly_norm_lt : ‖gaussPoly L h' Fpoly‖ < 1 := by
      rw [norm_gaussPoly (L := L) (m := h')]
      exact hF_lt
    have hDval_norm : ‖aeval ζ' Dfull‖ = 1 := hres_indep Dfull hDfull_ne
    let sG := gaussPoly L h' s
    let pG := gaussPoly L h' p
    have hsG_norm : ‖sG‖ = 1 := by
      dsimp [sG]
      rw [norm_gaussPoly (L := L) (m := h')]
      exact hsnorm
    have hsG_ne : sG ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hsG_norm
      norm_num at hsG_norm
    have hFp_eval : gaussPoly L h' Fpoly =
        aeval ζ' Dfull * pG -
          (∑ j : Fin d0, aeval ζ' (Pfull j) * gaussC L h' (w0 j)) * sG := by
      dsimp [Fpoly, T, Cw, pG, sG]
      rw [show gaussPoly L h' (DL * p - ∑ j : Fin d0, PL j * MvPolynomial.C (w0 j) * s) =
          gaussPoly L h' (DL * p) - gaussPoly L h' (∑ j : Fin d0, PL j * MvPolynomial.C (w0 j) * s)
          from map_sub (gaussPoly L h') _ _]
      rw [show gaussPoly L h' (∑ j : Fin d0, PL j * MvPolynomial.C (w0 j) * s) =
          ∑ j : Fin d0, gaussPoly L h' (PL j * MvPolynomial.C (w0 j) * s)
          from map_sum (gaussPoly L h') _ _]
      congr 1
      · rw [map_mul (gaussPoly L h'), ← hD_eval]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show gaussPoly L h' (PL j * MvPolynomial.C (w0 j) * s) =
            gaussPoly L h' (PL j * MvPolynomial.C (w0 j)) * gaussPoly L h' s
            from map_mul (gaussPoly L h') _ _]
        rw [show gaussPoly L h' (PL j * MvPolynomial.C (w0 j)) =
            gaussPoly L h' (PL j) * gaussPoly L h' (MvPolynomial.C (w0 j))
            from map_mul (gaussPoly L h') _ _]
        rw [← hP_eval j]
        rfl
    have hdiff_lt : ‖x * sG - pG‖ < 1 := by
      have heq : x * sG - pG = (x - pG / sG) * sG := by
        field_simp [hsG_ne]
      rw [heq, norm_mul, hsG_norm, mul_one]
      exact hnear
    have hfirst_lt : ‖aeval ζ' Dfull * (x * sG - pG)‖ < 1 := by
      rw [norm_mul, hDval_norm, one_mul]
      exact hdiff_lt
    have hsecond_lt : ‖aeval ζ' Dfull * pG -
        (∑ j : Fin d0, aeval ζ' (Pfull j) * gaussC L h' (w0 j)) * sG‖ < 1 := by
      rw [← hFp_eval]
      exact hFpoly_norm_lt
    have hmul_lt : ‖(aeval ζ' Dfull * x -
        ∑ j : Fin d0, aeval ζ' (Pfull j) * gaussC L h' (w0 j)) * sG‖ < 1 := by
      have heq : (aeval ζ' Dfull * x -
          ∑ j : Fin d0, aeval ζ' (Pfull j) * gaussC L h' (w0 j)) * sG =
          aeval ζ' Dfull * (x * sG - pG) +
            (aeval ζ' Dfull * pG -
              (∑ j : Fin d0, aeval ζ' (Pfull j) * gaussC L h' (w0 j)) * sG) := by ring
      rw [heq]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hfirst_lt hsecond_lt)
    have hgoal_lt : ‖aeval ζ' Dfull * x -
        ∑ j : Fin d0, aeval ζ' (Pfull j) * gaussC L h' (w0 j)‖ < 1 := by
      have hnormeq : ‖(aeval ζ' Dfull * x -
          ∑ j : Fin d0, aeval ζ' (Pfull j) * gaussC L h' (w0 j)) * sG‖ =
          ‖aeval ζ' Dfull * x -
          ∑ j : Fin d0, aeval ζ' (Pfull j) * gaussC L h' (w0 j)‖ := by
        rw [norm_mul, hsG_norm, mul_one]
      rwa [← hnormeq]
    exact ⟨Dfull, Pfull, hDfull_ne, hgoal_lt⟩

  refine ⟨{
    θ := θ'
    ζ := ζ'
    ultrametric := isUltrametricDist_gaussCompletion
    complete := inferInstance
    one_lt_norm_theta := by
      rw [hθ']
      exact G.one_lt_norm_theta
    norm_const := hnorm_const
    discrete := hdisc
    norm_zeta := fun i => by
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · dsimp [ζ']
        rw [Fin.append_left]
        change ‖gaussC L h' (G.ζ j)‖ = 1
        rw [norm_gaussC (L := L) (m := h')]
        exact G.norm_zeta j
      · dsimp [ζ']
        rw [Fin.append_right]
        dsimp [gaussVar]
        rw [norm_gaussPoly (L := L) (m := h'), gaussNormMv_X]
    residue_indep := hres_indep
    residue_finite := hres_finite }, rfl, rfl⟩

/-- A root of a residue marking has unit norm, as used in the proof of
`lem:interpolation`. -/
private lemma interpolation_root_zeta_norm (G : GaussField 𝔽 L h)
    {M : Type*} [NormedField M] [IsUltrametricDist M] (ι : L →+* M)
    (hι : ∀ x, ‖ι x‖ = ‖x‖) {B : ℕ} (hB : 0 < B)
    (δB : Fin (h + 1) → M)
    (hroot : ∀ i, δB i ^ B = ι (G.marking i)) (i : Fin h) :
    ‖δB i.succ‖ = 1 := by
  have hpow : ‖δB i.succ‖ ^ B = 1 := by
    have h := congrArg norm (hroot i.succ)
    rw [norm_pow] at h
    change ‖δB i.succ‖ ^ B = ‖ι (G.ζ i)‖ at h
    rw [hι, G.norm_zeta] at h
    exact h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hB.ne').mp hpow

/-- In the interpolation setting, the norm of the chosen `B`-th root of `θ` is
`‖θ‖^(1/B)`; this supplies the weight of the `t` variable in the upper bound of
`lem:interpolation`. -/
private lemma interpolation_root_theta_norm (G : GaussField 𝔽 L h)
    {M : Type*} [NormedField M] [IsUltrametricDist M] (ι : L →+* M)
    (hι : ∀ x, ‖ι x‖ = ‖x‖) {B : ℕ} (hB : 0 < B)
    (δB : Fin (h + 1) → M)
    (hroot : ∀ i, δB i ^ B = ι (G.marking i)) :
    ‖δB 0‖ = ‖G.θ‖ ^ (1 / (B : ℝ)) := by
  have hpow : ‖δB 0‖ ^ B = ‖G.θ‖ := by
    have h := congrArg norm (hroot 0)
    rw [norm_pow] at h
    change ‖δB 0‖ ^ B = ‖ι G.θ‖ at h
    rw [hι] at h
    exact h
  calc
    ‖δB 0‖ = (‖δB 0‖ ^ B) ^ (1 / (B : ℝ)) := by
      symm
      simpa [one_div] using Real.pow_rpow_inv_natCast (norm_nonneg _) hB.ne'
    _ = ‖G.θ‖ ^ (1 / (B : ℝ)) := by rw [hpow]

/-- A3-3 (`lem:interpolation`): discrete value-group levels stay distinct after
the `B`-th root scaling whenever `e_L * D < B`. -/
private lemma interpolation_scaled_levels_distinct
    {M : Type*} [NormedField M] {q : ℝ} (hq : 1 < q)
    (eL B D : ℕ) (heL : 0 < eL) (hB : 0 < B) (hsep : eL * D < B)
    (S : Fin (D + 1) → M) (v : Fin (D + 1) → ℤ)
    (hS : ∀ i, S i ≠ 0 → ‖S i‖ = q ^ ((v i : ℝ) / eL)) :
    ∀ i j, i ≠ j → S i ≠ 0 → S j ≠ 0 →
      q ^ ((i : ℝ) / B) * ‖S i‖ ≠ q ^ ((j : ℝ) / B) * ‖S j‖ := by
  intro i j hij hi hj heq
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hexp : (i : ℝ) / B + (v i : ℝ) / eL =
      (j : ℝ) / B + (v j : ℝ) / eL := by
    apply (Real.rpow_right_inj hqpos (ne_of_gt hq)).mp
    calc
      q ^ ((i : ℝ) / B + (v i : ℝ) / eL) =
          q ^ ((i : ℝ) / B) * ‖S i‖ := by
            rw [hS i hi, ← Real.rpow_add hqpos]
      _ = q ^ ((j : ℝ) / B) * ‖S j‖ := heq
      _ = q ^ ((j : ℝ) / B + (v j : ℝ) / eL) := by
            rw [hS j hj, ← Real.rpow_add hqpos]
  have hcross : (i : ℝ) * eL + (v i : ℝ) * B =
      (j : ℝ) * eL + (v j : ℝ) * B := by
    have hmul := congrArg (fun x : ℝ => x * (eL : ℝ) * B) hexp
    have heL0 : (eL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr heL.ne'
    have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    field_simp at hmul
    nlinarith [hmul]
  have hi_le_nat : i.val ≤ D := by omega
  have hj_le_nat : j.val ≤ D := by omega
  have hi_le : (i : ℝ) ≤ D := by exact_mod_cast hi_le_nat
  have hj_le : (j : ℝ) ≤ D := by exact_mod_cast hj_le_nat
  have hi_nonneg : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  have hj_nonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have heLpos : 0 < (eL : ℝ) := Nat.cast_pos.mpr heL
  have hsepR : (eL : ℝ) * D < B := by exact_mod_cast hsep
  have hdiff_small : - (B : ℝ) < ((i : ℝ) - j) * eL ∧
      ((i : ℝ) - j) * eL < B := by
    constructor <;> nlinarith
  have hcross' : ((i : ℝ) - j) * eL = (v j - v i : ℝ) * B := by
    nlinarith [hcross]
  by_cases hv : v j - v i = 0
  · have hvR : (v j - v i : ℝ) = 0 := by exact_mod_cast hv
    have hmul0 : ((i : ℝ) - j) * eL = 0 := by rw [hcross', hvR, zero_mul]
    have hijR : (i : ℝ) = j := by
      have hdiff0 := (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt heLpos)
      linarith
    apply hij
    exact Fin.ext (by exact_mod_cast hijR)
  · rcases lt_or_gt_of_ne hv with hvneg | hvpos
    · have hlow : (v j - v i : ℝ) * B ≤ -B := by
        have : (v j - v i : ℝ) ≤ -1 := by exact_mod_cast (by omega : v j - v i ≤ -1)
        nlinarith [this, hB]
      linarith [hcross', hdiff_small.1]
    · have hupp : (B : ℝ) ≤ (v j - v i : ℝ) * B := by
        have : (v j - v i : ℝ) ≥ 1 := by exact_mod_cast (by omega : v j - v i ≥ 1)
        nlinarith [this, hB]
      linarith [hcross', hdiff_small.2]



/-- Digit split `Fin d → Fin (p^(k+1)) ≃ (Fin d → Fin p) × (Fin d → Fin (p^k))`, `e = a + p b`. -/
private def pBasisSplitEquiv (p k d : ℕ) [Fact p.Prime] :
    ((Fin d → Fin p) × (Fin d → Fin (p ^ k))) ≃ (Fin d → Fin (p ^ (k + 1))) where
  toFun ab := fun i => ⟨(ab.1 i : ℕ) + p * (ab.2 i : ℕ), by
    have h1 := (ab.1 i).isLt
    have h2 := (ab.2 i).isLt
    rw [pow_succ, Nat.mul_comm]
    nlinarith [(Fact.out : p.Prime).pos]⟩
  invFun e := (fun i => ⟨(e i : ℕ) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩,
    fun i => ⟨(e i : ℕ) / p, by
      have h : (e i : ℕ) < p ^ k * p := (e i).isLt.trans_eq (pow_succ p k)
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩)
  left_inv ab := by
    obtain ⟨a, b⟩ := ab
    have hp : 0 < p := (Fact.out : p.Prime).pos
    apply Prod.ext
    · funext i
      apply Fin.ext
      show ((a i : ℕ) + p * (b i : ℕ)) % p = (a i : ℕ)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a i).isLt]
    · funext i
      apply Fin.ext
      show ((a i : ℕ) + p * (b i : ℕ)) / p = (b i : ℕ)
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (a i).isLt, zero_add]
  right_inv e := by
    funext i
    apply Fin.ext
    show (((e i : ℕ) % p) + p * ((e i : ℕ) / p)) = (e i : ℕ)
    exact Nat.mod_add_div _ _


private theorem pBasis_iter_key {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ} (t : Fin d → K)
    (ht : CarlitzAxSchanuel.Field.IsPBasis K p t) (k : ℕ) :
    ∀ g : (Fin d → Fin (p ^ k)) → K, (∀ e, ∃ y : K, y ^ (p ^ k) = g e) →
      ∑ e, g e * ∏ i, t i ^ (e i : ℕ) = 0 → ∀ e, g e = 0 := by
  induction k with
  | zero =>
    intro g _ hsum e
    have hz : ∀ e' : Fin d → Fin (p ^ 0), ∀ i, (e' i : ℕ) = 0 := by
      intro e' i
      have h : (e' i : ℕ) < 1 := (e' i).isLt.trans_eq (pow_zero p)
      omega
    rw [Finset.sum_eq_single e] at hsum
    · simpa [hz e] using hsum
    · intro b _ hb
      exact absurd (funext fun i => Fin.ext (by rw [hz b i, hz e i])) hb
    · intro h; exact absurd (Finset.mem_univ e) h
  | succ k ih =>
    intro g hg hsum
    choose y hy using hg
    let σ := pBasisSplitEquiv p k d
    let mon : (Fin d → Fin (p ^ (k + 1))) → K := fun e => ∏ i, t i ^ (e i : ℕ)
    let ma : (Fin d → Fin p) → K := fun a => ∏ i, t i ^ (a i : ℕ)
    let mb : (Fin d → Fin (p ^ k)) → K := fun b => ∏ i, t i ^ (b i : ℕ)
    have hmon : ∀ a b, mon (σ (a, b)) = ma a * (mb b) ^ p := by
      intro a b
      simp only [mon, ma, mb, σ, pBasisSplitEquiv, Equiv.coe_fn_mk]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_mul, ← pow_add, Nat.mul_comm]
    have hsum' : ∑ ab : (Fin d → Fin p) × (Fin d → Fin (p ^ k)),
        g (σ ab) * mon (σ ab) = 0 := by
      rw [← hsum]
      exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
    rw [Fintype.sum_prod_type] at hsum'
    let T : (Fin d → Fin p) → K := fun a => ∑ b, y (σ (a, b)) ^ (p ^ k) * mb b
    have hT : ∀ a, T a ^ p = ∑ b, g (σ (a, b)) * (mb b) ^ p := by
      intro a
      simp only [T]
      rw [← frobenius_def, map_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [frobenius_def, mul_pow, ← pow_mul, ← pow_succ, hy]
    have hrel : ∑ a, T a ^ p * ma a = 0 := by
      rw [← hsum']
      apply Finset.sum_congr rfl
      intro a _
      rw [hT a, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      rw [hmon a b]
      ring
    have hTzero : ∀ a, T a ^ p = 0 := by
      intro a
      have := Fintype.linearIndependent_iff.mp ht.1
        (fun a => (⟨T a ^ p, ⟨T a, by rw [frobenius_def]⟩⟩ : (frobenius K p).fieldRange))
        (by
          simp only [Subfield.smul_def, smul_eq_mul]
          exact hrel)
      exact congrArg Subtype.val (this a)
    have hTb : ∀ a, T a = 0 := fun a => pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp (hTzero a)
    have hgzero : ∀ a b, g (σ (a, b)) = 0 := by
      intro a b
      have hIH := ih (fun b' => y (σ (a, b')) ^ (p ^ k)) (fun b' => ⟨y (σ (a, b')), rfl⟩) (hTb a)
      have h1 : y (σ (a, b)) ^ (p ^ k) = 0 := hIH b
      rw [← hy (σ (a, b))]
      generalize y (σ (a, b)) = z at h1 ⊢
      rw [pow_succ, pow_mul, h1, zero_pow (Fact.out : p.Prime).ne_zero]
    intro e
    obtain ⟨⟨a, b⟩, rfl⟩ := σ.surjective e
    exact hgzero a b

/-- A3-2a (iterated p-basis). If `t` is a `p`-basis of `K`, then the monomials `t^e` with
`0 ≤ e_i < p^k` are linearly independent over `K^{p^k}`. Route: induction on `k`; apply Frobenius
(an isomorphism `K ≅ K^p` sending a `p`-basis of `K` over `K^p` to one of `K^p` over `K^{p^2}`) and
write `e = e₀ + p e₁` with `e₀ < p`. -/
theorem pBasis_iterate_linearIndependent {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {d : ℕ} (t : Fin d → K) (ht : CarlitzAxSchanuel.Field.IsPBasis K p t) (k : ℕ) :
    LinearIndependent (iterateFrobenius K p k).fieldRange
      (fun e : Fin d → Fin (p ^ k) => ∏ i, t i ^ (e i : ℕ)) := by

  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hg : ∀ e, ∃ y : K, y ^ (p ^ k) = (c e : K) := fun e => by
    obtain ⟨x, hx⟩ := (c e).2
    exact ⟨x, by rw [iterateFrobenius_def] at hx; exact hx⟩
  have hsum : ∑ e, (c e : K) * ∏ i, t i ^ (e i : ℕ) = 0 := by
    simpa [Subfield.smul_def, smul_eq_mul] using hc
  have := pBasis_iter_key p t ht k (fun e => (c e : K)) hg hsum i
  exact Subtype.ext (by simpa using this)



/-- Spanning half of A3-2b. If `t` is a `p`-basis of `F` and `K/F` is finite separable, the monomials
of `t` (viewed in `K`) span `K` over `K^p`. Route: `F(K^p) = K` (the extension `K/F(K^p)` is both
purely inseparable and separable), then `K = K^p[t]` and `span_monomials_of_field_generators`. -/
theorem pBasis_span_monomials_of_separable {F K : Type*} [Field F] [Field K] [Algebra F K] (p : ℕ) [Fact p.Prime]
    [CharP F p] [CharP K p] [Algebra.IsSeparable F K] [FiniteDimensional F K]
    {d : ℕ} (t : Fin d → F) (ht : CarlitzAxSchanuel.Field.IsPBasis F p t) :
    Submodule.span (frobenius K p).fieldRange
      (Set.range (fun e : Fin d → Fin p => ∏ i, algebraMap F K (t i) ^ (e i : ℕ))) = ⊤ := by
  classical
  let R : Subfield K := (frobenius K p).fieldRange
  let g : Fin d → K := fun i => algebraMap F K (t i)
  have hRmem : ∀ x : F, algebraMap F K (x ^ p) ∈ R := fun x =>
    ⟨algebraMap F K x, by rw [frobenius_def, ← map_pow]⟩
  -- F(K^p) = K: K is purely inseparable and separable over F(K^p).
  let M : IntermediateField F K := IntermediateField.adjoin F (R : Set K)
  have hRM : ∀ z ∈ R, z ∈ M := fun z hz => IntermediateField.subset_adjoin F _ hz
  let B : IntermediateField R K := IntermediateField.adjoin R (Set.range g)
  have hgR : ∀ f : F, algebraMap F K f ∈ B := by
    intro f
    have hf : f ∈ Submodule.span (frobenius F p).fieldRange
        (Set.range (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) := by
      rw [ht.2]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hf
    rw [← hc]
    simp only [map_sum, Subfield.smul_def, smul_eq_mul, map_mul, map_prod, map_pow]
    apply B.sum_mem
    intro e _
    apply B.mul_mem
    · obtain ⟨x, hx⟩ := (c e).2
      have hx' : x ^ p = (c e : F) := by rw [← frobenius_def]; exact hx
      have hmem : algebraMap F K (c e : F) ∈ R := by rw [← hx']; exact hRmem x
      exact B.algebraMap_mem (⟨_, hmem⟩ : R)
    · apply B.prod_mem
      intro i _
      exact pow_mem (IntermediateField.subset_adjoin R (Set.range g) ⟨i, rfl⟩) _
  let B' : IntermediateField F K := B.toSubfield.toIntermediateField hgR
  have hMB : M ≤ B' := IntermediateField.adjoin_le_iff.mpr
    (fun z hz => B.algebraMap_mem (⟨z, hz⟩ : R))
  have hMtop : M = ⊤ := by
    have hpure : IsPurelyInseparable M K := by
      refine (isPurelyInseparable_iff_pow_mem M p).mpr ?_
      intro x
      refine ⟨1, ?_⟩
      have hx : x ^ p ∈ R := ⟨x, by rw [frobenius_def]⟩
      exact ⟨⟨x ^ p, hRM _ hx⟩, by simp⟩
    apply top_unique
    intro x _
    obtain ⟨y, hy⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable M K x
    rw [← hy]
    exact y.2
  have hgen : IntermediateField.adjoin R (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hB' : B' = ⊤ := by
      apply top_le_iff.mp
      rw [← hMtop]
      exact hMB
    have : x ∈ B' := by rw [hB']; trivial
    exact this
  have hgpow : ∀ i, ∃ a : R, algebraMap R K a = g i ^ p := fun i =>
    ⟨⟨g i ^ p, ⟨g i, by rw [frobenius_def]⟩⟩, rfl⟩
  exact CarlitzAxSchanuel.Field.span_monomials_of_field_generators (F := R) p g hgpow hgen

/-- A3-2b (a `p`-basis survives finite separable extensions). Route: `K = K^p F` (`K` is both
separable and purely inseparable over `K^p F`), and the Frobenius isomorphisms give
`[K^p : F^p] = [K : F]`, so `[K : K^p] = [F : F^p]` and the spanning family `t` of `K` over `K^p`
(from `K = K^p F` and the span over `F^p`) has the right cardinality, hence is independent. -/
theorem isPBasis_of_separable {F K : Type*} [Field F] [Field K] [Algebra F K] (p : ℕ)
    [Fact p.Prime] [CharP F p] [CharP K p] [Algebra.IsSeparable F K] [FiniteDimensional F K]
    {d : ℕ} (t : Fin d → F) (ht : CarlitzAxSchanuel.Field.IsPBasis F p t) :
    CarlitzAxSchanuel.Field.IsPBasis K p (fun i => algebraMap F K (t i)) := by
  classical
  let RF : Subfield F := (frobenius F p).fieldRange
  let RK : Subfield K := (frobenius K p).fieldRange
  let tbar : Fin d → K := fun i => algebraMap F K (t i)
  haveI hcharRF : CharP RF p := (RingHom.charP_iff (Subfield.subtype RF)
    (Subfield.subtype_injective RF) p).mpr ‹CharP F p›
  haveI hcharRK : CharP RK p := (RingHom.charP_iff (Subfield.subtype RK)
    (Subfield.subtype_injective RK) p).mpr ‹CharP K p›
  -- (1) Pure inseparability `RF → F`.
  haveI hPurely : IsPurelyInseparable RF F := by
    rw [isPurelyInseparable_iff_pow_mem RF p]
    intro x
    refine ⟨1, ⟨⟨x ^ p, ?_⟩, ?_⟩⟩
    · exact RingHom.mem_fieldRange.mpr ⟨x, by rw [frobenius_def]⟩
    · rw [pow_one]
      change (x ^ p : F) = x ^ p
      rfl
  -- (2) `K = F · K^p`, i.e. the intermediate field generated by F and RK is top.
  let E : IntermediateField F K := IntermediateField.adjoin F (Set.range (frobenius K p))
  have hEtop : E = ⊤ := by
    haveI hPurelyEK : IsPurelyInseparable E K := by
      rw [isPurelyInseparable_iff_pow_mem E p]
      intro x
      refine ⟨1, ?_⟩
      have hx : frobenius K p x ∈ E := by
        apply IntermediateField.subset_adjoin
        exact Set.mem_range_self x
      refine ⟨⟨frobenius K p x, hx⟩, ?_⟩
      simp [frobenius_def]
    haveI hSepEK : Algebra.IsSeparable E K := inferInstance
    rw [eq_top_iff]
    intro x _
    have hsurj := IsPurelyInseparable.surjective_algebraMap_of_isSeparable E K
    obtain ⟨y, hy⟩ := hsurj x
    rw [← hy]
    exact y.2
  -- (3) The monomials in `tbar` generate `K` over `RK`, i.e. span the whole space.
  let A' : IntermediateField RK K := IntermediateField.adjoin RK (Set.range tbar)
  have hFmap_mem : ∀ y ∈ Submodule.span RF
      (Set.range fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ)), algebraMap F K y ∈ A' := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨e, rfl⟩
      have hmap : algebraMap F K (∏ i, t i ^ (e i : ℕ)) =
          ∏ i, tbar i ^ (e i : ℕ) := by
        simp [tbar, map_prod, map_pow]
      rw [hmap]
      apply A'.prod_mem
      intro i _
      have hti : tbar i ∈ A' := IntermediateField.subset_adjoin RK (Set.range tbar)
        (Set.mem_range_self i)
      have hpow : tbar i ^ (e i : ℕ) ∈ A' := by
        simpa using A'.pow_mem hti (Int.ofNat (e i : ℕ))
      exact hpow
    · simp
    · intro x z hx hz hx' hz'
      rw [map_add]
      exact A'.add_mem hx' hz'
    · intro r x hx hx'
      change algebraMap F K (algebraMap RF F r * x) ∈ A'
      rw [map_mul]
      rcases RingHom.mem_fieldRange.mp r.2 with ⟨a, ha⟩
      have hrK : algebraMap F K (algebraMap RF F r) = (algebraMap F K a) ^ p := by
        have h := congrArg (algebraMap F K) ha
        rw [frobenius_def, map_pow] at h
        exact h.symm
      rw [hrK]
      let powa : RK := ⟨(algebraMap F K a) ^ p, by
        apply RingHom.mem_fieldRange.mpr
        exact ⟨algebraMap F K a, by rw [frobenius_def]⟩⟩
      have hpowa : algebraMap RK K powa = (algebraMap F K a) ^ p := rfl
      rw [← hpowa]
      exact A'.mul_mem (A'.algebraMap_mem powa) hx'
  have hF_le_A' : ∀ y : F, algebraMap F K y ∈ A' := by
    intro y
    apply hFmap_mem y
    rw [ht.2]
    trivial
  let A'F : IntermediateField F K :=
    A'.toSubfield.toIntermediateField (fun f => hF_le_A' f)
  have hE_le_A'F : E ≤ A'F := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    have hxK : frobenius K p x ∈ RK := RingHom.mem_fieldRange_self _ x
    have hmemA' : frobenius K p x ∈ A' := by
      have h := IntermediateField.algebraMap_mem A' (⟨frobenius K p x, hxK⟩ : RK)
      change frobenius K p x ∈ A' at h
      exact h
    simpa [A'F] using hmemA'
  have hA'F_top : A'F = ⊤ := by
    rw [eq_top_iff]
    calc (⊤ : IntermediateField F K) = E := hEtop.symm
      _ ≤ A'F := hE_le_A'F
  have hA'top : A' = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ A'F := by rw [hA'F_top]; trivial
    change x ∈ A'.toSubfield
    have hxF : x ∈ (A'F : Set K) := hx
    simpa [A'F, Subfield.coe_toIntermediateField] using hxF
  have hspanK : Submodule.span RK
      (Set.range fun e : Fin d → Fin p => ∏ i, tbar i ^ (e i : ℕ)) = ⊤ := by
    refine CarlitzAxSchanuel.Field.span_monomials_of_field_generators (F := RK) (K := K) p tbar ?_ ?_
    · intro i
      refine ⟨⟨tbar i ^ p, ?_⟩, rfl⟩
      exact RingHom.mem_fieldRange.mpr ⟨tbar i, by rw [frobenius_def]⟩
    · exact hA'top
  -- (4) Linear independence: `S ⊗ F` linear disjointness over `RF`.
  have hRF_mem_RK : ∀ r : RF, algebraMap RF K r ∈ RK := by
    intro r
    rcases RingHom.mem_fieldRange.mp r.2 with ⟨a, ha⟩
    apply RingHom.mem_fieldRange.mpr
    refine ⟨algebraMap F K a, ?_⟩
    change frobenius K p (algebraMap F K a) = algebraMap RF K r
    rw [frobenius_def]
    have h2 : algebraMap RF K r = algebraMap F K (algebraMap RF F r) := rfl
    rw [h2]
    change (algebraMap F K a) ^ p = algebraMap F K r
    rw [← ha, frobenius_def, map_pow]
  let S : IntermediateField RF K := RK.toIntermediateField hRF_mem_RK
  have hsepRS : Algebra.IsSeparable RF S := by
    let e1 : F ≃+* RF := (frobenius F p).rangeRestrictFieldEquiv
    let e2K : K ≃+* RK := (frobenius K p).rangeRestrictFieldEquiv
    let eRKS : RK ≃+* S :=
      { toFun := fun x => ⟨x.1, by
          have hx : x.1 ∈ (RK.toIntermediateField hRF_mem_RK : IntermediateField RF K) := by
            change x.1 ∈ (RK.toIntermediateField hRF_mem_RK).toSubfield
            simpa using x.2
          exact hx⟩
        invFun := fun y => ⟨y.1, by
          have hy : y.1 ∈ (RK.toIntermediateField hRF_mem_RK).toSubfield := y.2
          simpa using hy⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl
        map_mul' := fun x y => rfl
        map_add' := fun x y => rfl }
    let e2 : K ≃+* S := e2K.trans eRKS
    have hcompat : RingHom.comp (algebraMap RF S) e1.toRingHom =
        RingHom.comp e2.toRingHom (algebraMap F K) := by
      ext a
      change algebraMap F K (e1 a : F) = (e2 (algebraMap F K a) : K)
      have h1 : (e1 a : F) = frobenius F p a := RingHom.rangeRestrictFieldEquiv_apply_coe _ a
      have h2 : (e2 (algebraMap F K a) : K) = frobenius K p (algebraMap F K a) := by
        dsimp [e2, e2K, eRKS]
        exact RingHom.rangeRestrictFieldEquiv_apply_coe _ _
      rw [h1, h2, frobenius_def, frobenius_def, map_pow]
    exact Algebra.IsSeparable.of_equiv_equiv e1 e2 hcompat
  have hLD : S.LinearDisjoint F :=
    IntermediateField.linearDisjoint_of_isPurelyInseparable_of_isSeparable (F := RF) (E := F) (K := K) S
  have hLinS : LinearIndependent S (algebraMap F K ∘
      (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) :=
    hLD.linearIndependent_right' ht.1
  have hLin : LinearIndependent RK
      (fun e : Fin d → Fin p => ∏ i, tbar i ^ (e i : ℕ)) := by
    have hfun : (fun e : Fin d → Fin p => ∏ i, tbar i ^ (e i : ℕ)) =
        (algebraMap F K ∘ (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) := by
      funext e
      simp [tbar, map_prod, map_pow]
    rw [hfun]
    -- S and RK have the same underlying field
    exact hLinS
  exact ⟨hLin, by simpa [tbar, RK] using hspanK⟩

/-- Upper half of A3-2 (ultrametric triangle inequality, no residue input needed): if
the `ζB` have norm at most one, evaluation at `ζB` does not increase the Gauss norm. -/
private lemma residue_monomial_eval_norm_le {M : Type*} [NormedField M] [IsUltrametricDist M]
    {σ : Type*} [Fintype σ] (ι : L →+* M) (hι : ∀ x, ‖ι x‖ = ‖x‖) (ζB : σ → M)
    (hζ : ∀ j, ‖ζB j‖ ≤ 1) (P : MvPolynomial σ L) :
    ‖MvPolynomial.eval₂ ι ζB P‖ ≤ gaussNormMv P := by
  rw [MvPolynomial.eval₂_eq]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (gaussNormMv_nonneg P)
  intro d _
  rw [norm_mul, hι]
  have h1 : ‖P.coeff d‖ ≤ gaussNormMv P := norm_coeff_le_gaussNormMv P d
  have h2 : ‖∏ i ∈ d.support, ζB i ^ d i‖ ≤ 1 := by
    have key := Finset.prod_induction (s := d.support) (f := fun i => ζB i ^ d i)
      (fun x : M => ‖x‖ ≤ 1)
      (fun a b ha hb => by
        rw [norm_mul]
        exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (by simp)
      (fun i _ => by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hζ i))
    exact key
  calc ‖P.coeff d‖ * ‖∏ i ∈ d.support, ζB i ^ d i‖ ≤ gaussNormMv P * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) (gaussNormMv_nonneg P)
    _ = gaussNormMv P := mul_one _

private lemma a32d_coeff_pow_eq_zero_of_not_dvd {σ R : Type*} [CommSemiring R] (p : ℕ)
    [ExpChar R p] (q : MvPolynomial σ R) (m : σ →₀ ℕ) {i : σ} (h : ¬ p ∣ m i) :
    (q ^ p).coeff m = 0 := by
  classical
  have hmap : q ^ p = (MvPolynomial.expand p q).map (frobenius R p) :=
    (MvPolynomial.map_frobenius_expand (R := R) (σ := σ) p).symm
  rw [hmap, MvPolynomial.coeff_map]
  rw [MvPolynomial.coeff_expand_of_not_dvd (p := p) (φ := q) h]
  simp

private lemma a32d_coeff_mul_monomial_mod_eq {σ R : Type*} [Field R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (q : MvPolynomial σ R) (s : σ →₀ ℕ) (hs : ∀ j, s j < p) (ν : σ →₀ ℕ)
    (hν : (q ^ p * MvPolynomial.monomial s 1).coeff ν ≠ 0)
    (i : σ) : ν i % p = s i := by
  classical
  rw [MvPolynomial.coeff_mul_monomial'] at hν
  by_cases hle : s ≤ ν
  · rw [if_pos hle] at hν
    have hprod : (q ^ p).coeff (ν - s) ≠ 0 := by
      simpa using hν
    have hdiv : p ∣ (ν - s) i := by
      by_contra hnd
      exact hprod (a32d_coeff_pow_eq_zero_of_not_dvd (R := R) p q (ν - s) hnd)
    have hle_i : s i ≤ ν i := (Finsupp.le_def.mp hle) i
    have hsub : (ν - s) i = ν i - s i := by simp
    rw [hsub] at hdiv
    rw [← Nat.sub_add_cancel hle_i, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add]
    simpa [Nat.mod_eq_of_lt (hs i)]
  · simp [hle] at hν

/-- A3-2d (`p`-basis of a purely transcendental extension). If `z` is algebraically independent over
a perfect field `𝔽` of characteristic `p`, then `z` is a `p`-basis of `𝔽(z)`. Route: `𝔽(z)^p = 𝔽(z^p)`
(`𝔽` perfect), and `𝔽(z)` is free over `𝔽(z^p)` on the monomials `z^e`, `e < p`: spanning by
splitting exponents mod `p` in numerators after clearing denominators by `p`-th powers, independence
by a degree count `[𝔽(z) : 𝔽(z^p)] = p^h` (tower of the simple extensions `z_i` over `𝔽(z^p, z_{<i})`,
each of degree `p` since `X^p - z_i^p` is irreducible by independence). -/
theorem isPBasis_adjoin_of_algebraicIndependent {K : Type*} [Field K] [Algebra 𝔽 K] (p : ℕ)
    [Fact p.Prime] [CharP 𝔽 p] [PerfectRing 𝔽 p] [CharP K p] {n : ℕ} (z : Fin n → K)
    (hz : AlgebraicIndependent 𝔽 z) [CharP (IntermediateField.adjoin 𝔽 (Set.range z)) p] :
    CarlitzAxSchanuel.Field.IsPBasis (IntermediateField.adjoin 𝔽 (Set.range z)) p
      (fun i => ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩) := by
  classical
  let E := IntermediateField.adjoin 𝔽 (Set.range z)
  let zE : Fin n → E := fun i => ⟨z i, IntermediateField.subset_adjoin 𝔽 _ ⟨i, rfl⟩⟩
  have hgen : IntermediateField.adjoin 𝔽 (Set.range zE) = ⊤ := by
    let T := IntermediateField.adjoin 𝔽 (Set.range zE)
    have hmap_le : E ≤ T.map E.val := by
      change IntermediateField.adjoin 𝔽 (Set.range z) ≤ _
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨zE i, IntermediateField.subset_adjoin 𝔽 (Set.range zE) ⟨i, rfl⟩, rfl⟩
    apply top_unique
    intro x _
    have hx : E.val x ∈ T.map E.val := hmap_le x.2
    obtain ⟨t, ht, htx⟩ := hx
    have : t = x := Subtype.ext htx
    simpa [this] using ht
  have hspan : Submodule.span (frobenius E p).fieldRange
      (Set.range fun e : Fin n → Fin p => ∏ i, zE i ^ (e i : ℕ)) = ⊤ :=
    CarlitzAxSchanuel.Field.span_monomials_eq_top (C := 𝔽) (K := E) p zE hgen
  refine ⟨?_, hspan⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let mon : (Fin n → Fin p) → E := fun e => ∏ i, zE i ^ (e i : ℕ)
  have hsum : (∑ e, (c e : E) * mon e) = 0 := by
    simpa [Subfield.smul_def, smul_eq_mul, mon, zE] using hc
  have hzE : AlgebraicIndependent 𝔽 zE := by
    have hiff := AlgHom.algebraicIndependent_iff (f := E.val) (x := zE)
      (fun x y h => Subtype.ext h)
    apply hiff.mp
    simpa [Function.comp_def, zE] using hz
  have haeval_inj : Function.Injective (MvPolynomial.aeval zE : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] E) :=
    algebraicIndependent_iff_injective_aeval.mp hzE
  have hroot : ∀ e : Fin n → Fin p, ∃ b : E, b ^ p = (c e : E) := by
    intro e
    have hm : (c e : E) ∈ (frobenius E p).fieldRange := (c e).2
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.mp hm
    refine ⟨b, ?_⟩
    rw [← hb, frobenius_def]
  choose b hb using hroot
  have hrep : ∀ e, ∃ R S : MvPolynomial (Fin n) 𝔽,
      b e = MvPolynomial.aeval zE R / MvPolynomial.aeval zE S := fun e => by
    have hmem : b e ∈ IntermediateField.adjoin 𝔽 (Set.range zE) := by rw [hgen]; trivial
    exact (IntermediateField.mem_adjoin_range_iff (F := 𝔽) zE (b e)).mp hmem
  choose R S hRS using hrep
  let R' : (Fin n → Fin p) → MvPolynomial (Fin n) 𝔽 :=
    fun e => if b e = 0 then 0 else R e
  let S' : (Fin n → Fin p) → MvPolynomial (Fin n) 𝔽 :=
    fun e => if b e = 0 then 1 else S e
  have hRS' : ∀ e, b e = MvPolynomial.aeval zE (R' e) / MvPolynomial.aeval zE (S' e) := by
    intro e
    by_cases hb0 : b e = 0
    · simp [R', S', hb0]
    · simpa [R', S', hb0] using hRS e
  have hS'ne : ∀ e, MvPolynomial.aeval zE (S' e) ≠ 0 := by
    intro e
    by_cases hb0 : b e = 0
    · simp [S', hb0]
    · intro hzero
      apply hb0
      have hS_eq : S' e = S e := by simp [S', hb0]
      rw [hS_eq] at hzero
      simpa [hzero] using hRS e
  let eF : (Fin n → Fin p) → (Fin n →₀ ℕ) := fun e =>
    Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))
  have heF : ∀ e i, eF e i = (e i : ℕ) := fun e i => by simp [eF]
  let monPoly : (Fin n → Fin p) → MvPolynomial (Fin n) 𝔽 :=
    fun e => MvPolynomial.monomial (eF e) 1
  have hmonPoly : ∀ e, MvPolynomial.aeval zE (monPoly e) = mon e := by
    intro e
    dsimp only [monPoly, mon]
    rw [MvPolynomial.aeval_monomial]
    simp only [map_one, one_mul]
    rw [Finsupp.prod]
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro i _ hi
    have hzero : eF e i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [hzero]
  intro i0
  by_contra hci0
  let q : (Fin n → Fin p) → MvPolynomial (Fin n) 𝔽 := fun e =>
    R' e * ∏ f ∈ Finset.univ.erase e, S' f
  let T : (Fin n → Fin p) → MvPolynomial (Fin n) 𝔽 := fun e =>
    (q e) ^ p * MvPolynomial.monomial (eF e) 1
  have haeval_q : ∀ e, MvPolynomial.aeval zE (q e) =
      b e * ∏ f : Fin n → Fin p, MvPolynomial.aeval zE (S' f) := by
    intro e
    dsimp only [q]
    rw [map_mul, map_prod]
    have hsplit : (∏ f : Fin n → Fin p, MvPolynomial.aeval zE (S' f)) =
        MvPolynomial.aeval zE (S' e) *
          ∏ f ∈ Finset.univ.erase e, MvPolynomial.aeval zE (S' f) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun f => MvPolynomial.aeval zE (S' f))
        (Finset.mem_univ e)]
    have hmul : b e * MvPolynomial.aeval zE (S' e) = MvPolynomial.aeval zE (R' e) := by
      rw [hRS' e, div_mul_cancel₀ _ (hS'ne e)]
    rw [hsplit, ← hmul]
    ring
  let D : E := ∏ f : Fin n → Fin p, MvPolynomial.aeval zE (S' f)
  have hD_ne : D ≠ 0 := by
    dsimp [D]
    exact Finset.prod_ne_zero_iff.mpr fun f _ => hS'ne f
  have hsumD : (∑ e, (b e) ^ p * mon e) * D ^ p = 0 := by
    have hb_sum : (∑ e, (b e) ^ p * mon e) = 0 := by
      simpa [hb] using hsum
    rw [hb_sum, zero_mul]
  have hsumT : (∑ e, T e) = 0 := by
    apply haeval_inj
    rw [map_sum, map_zero]
    have hterm : ∀ e, MvPolynomial.aeval zE (T e) =
        (b e) ^ p * mon e * D ^ p := by
      intro e
      dsimp only [T]
      rw [map_mul, map_pow, hmonPoly e, haeval_q e]
      dsimp only [D]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    exact hsumD
  have hTzero : ∀ e, T e = 0 := by
    intro e
    ext ν
    have hsumcoeff : (∑ f, T f).coeff ν = 0 := by
      rw [hsumT]
      simp
    rw [MvPolynomial.coeff_sum] at hsumcoeff
    let eν : Fin n → Fin p := fun i => ⟨ν i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
    have hother : ∀ f, f ≠ eν → (T f).coeff ν = 0 := by
      intro f hf
      by_contra hcoeff
      apply hf
      funext i
      apply Fin.ext
      have hcoeff' : (q f ^ p * MvPolynomial.monomial (eF f) 1).coeff ν ≠ 0 := by
        simpa [T] using hcoeff
      have hmod := a32d_coeff_mul_monomial_mod_eq (R := 𝔽) p (q f) (eF f)
        (fun j => by rw [heF f j]; exact (f j).isLt) ν hcoeff' i
      rw [heF f i] at hmod
      change (f i : ℕ) = ν i % p
      exact hmod.symm
    have hthis : (T eν).coeff ν = 0 := by
      have hs := Finset.sum_eq_single (s := Finset.univ)
        (f := fun f => (T f).coeff ν) eν (fun f _ hf => hother f hf)
        (fun h => absurd (Finset.mem_univ eν) h)
      rw [← hs, hsumcoeff]
    by_cases he : e = eν
    · subst he; exact hthis
    · exact hother e he
  have hbi0_ne : b i0 ≠ 0 := by
    intro hb0
    apply hci0
    apply Subtype.ext
    rw [← hb i0]
    change b i0 ^ p = 0
    rw [hb0, zero_pow (Fact.out : p.Prime).ne_zero]
  have hRne : MvPolynomial.aeval zE (R' i0) ≠ 0 := by
    intro h0
    apply hbi0_ne
    rw [hRS' i0, h0, zero_div]
  have hRpoly : R' i0 ≠ 0 := fun h0 => hRne (by simp [h0])
  have hSpoly : ∀ f, S' f ≠ 0 := fun f h0 => hS'ne f (by simp [h0])
  have hq_ne : q i0 ≠ 0 := by
    dsimp only [q]
    exact mul_ne_zero hRpoly (Finset.prod_ne_zero_iff.mpr fun f _ => hSpoly f)
  have hT_ne : T i0 ≠ 0 := by
    dsimp only [T]
    refine mul_ne_zero (pow_ne_zero p hq_ne) ?_
    intro hmon0
    have hcoeff := congrArg (fun P : MvPolynomial (Fin n) 𝔽 => P.coeff (eF i0)) hmon0
    simp at hcoeff
  exact hT_ne (hTzero i0)

/-- A3-2c (box monomials over high Frobenius powers). If `z` is algebraically independent over a
perfect `𝔽` of characteristic `p` and `K` is finite over `𝔽(z)`, there is `k` such that for every
`n` the monomials `z^e` with `e_i < p^n` are linearly independent over `K^{p^{n+k}}`. Route: let
`K_s` be the separable closure of `𝔽(z)` in `K`; `K/K_s` is finite purely inseparable, so
`K^{p^k} ⊆ K_s` for some `k`; `z` is a `p`-basis of `𝔽(z)` (A3-2d), hence of `K_s` (A3-2b), so
A3-2a gives independence over `K_s^{p^n} ⊇ K^{p^{n+k}}`. -/
theorem monomial_linearIndependent_of_finite {K : Type*} [Field K] [Algebra 𝔽 K] (p : ℕ)
    [Fact p.Prime] [CharP 𝔽 p] [PerfectRing 𝔽 p] [CharP K p] {n : ℕ} (z : Fin n → K)
    (hz : AlgebraicIndependent 𝔽 z)
    (hfin : FiniteDimensional (IntermediateField.adjoin 𝔽 (Set.range z)) K) :
    ∃ k : ℕ, ∀ N : ℕ, LinearIndependent (iterateFrobenius K p (N + k)).fieldRange
      (fun e : Fin n → Fin (p ^ N) => ∏ i, z i ^ (e i : ℕ)) := by
  classical
  let L : IntermediateField 𝔽 K := IntermediateField.adjoin 𝔽 (Set.range z)
  let zL : Fin n → L := fun i =>
    ⟨z i, IntermediateField.subset_adjoin 𝔽 (Set.range z) (Set.mem_range_self i)⟩
  haveI : CharP L p := inferInstance
  have hzL : CarlitzAxSchanuel.Field.IsPBasis L p zL := by
    simpa [L, zL] using
      isPBasis_adjoin_of_algebraicIndependent (𝔽 := 𝔽) (K := K) p z hz
  let Ks : IntermediateField L K := separableClosure L K
  haveI hfinLK : FiniteDimensional L K := hfin
  haveI hfinKsK : FiniteDimensional Ks K :=
    Module.Finite.of_restrictScalars_finite L Ks K
  haveI halgLK : Algebra.IsAlgebraic L K := inferInstance
  haveI hpureKsK : IsPurelyInseparable Ks K :=
    separableClosure.isPurelyInseparable L K
  let b : Module.Basis (Fin (Module.finrank Ks K)) Ks K := Module.finBasis Ks K
  have hex : ∀ i, ∃ (m : ℕ) (y : Ks), algebraMap Ks K y = b i ^ p ^ m := by
    intro i
    obtain ⟨m, hm⟩ := (isPurelyInseparable_iff_pow_mem Ks p).1 hpureKsK (b i)
    obtain ⟨y, hy⟩ := hm
    exact ⟨m, y, hy⟩
  choose m y hy using hex
  let k : ℕ := Finset.univ.sup m
  have hbk : ∀ i, b i ^ p ^ k = algebraMap Ks K (y i ^ p ^ (k - m i)) := by
    intro i
    have hle : m i ≤ k := Finset.le_sup (f := m) (Finset.mem_univ i)
    rw [map_pow, hy i, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
  have hpow_mem : ∀ x : K, x ^ p ^ k ∈ Set.range (algebraMap Ks K) := by
    intro x
    have hxsum : x = ∑ i : Fin (Module.finrank Ks K),
        (algebraMap Ks K (b.repr x i)) * b i := by
      conv_lhs => rw [← b.sum_repr x]
      simp [Algebra.smul_def]
    have hterm : ∀ i, ((algebraMap Ks K (b.repr x i)) * b i) ^ p ^ k =
        algebraMap Ks K ((b.repr x i) ^ p ^ k * y i ^ p ^ (k - m i)) := by
      intro i
      rw [mul_pow, map_mul, hbk i, map_pow, map_pow]
    refine ⟨∑ i : Fin (Module.finrank Ks K),
      (b.repr x i) ^ p ^ k * y i ^ p ^ (k - m i), ?_⟩
    have hpow_sum : (∑ i : Fin (Module.finrank Ks K),
        (algebraMap Ks K (b.repr x i)) * b i) ^ p ^ k =
        ∑ i : Fin (Module.finrank Ks K),
          ((algebraMap Ks K (b.repr x i)) * b i) ^ p ^ k := by
      simpa using (sum_pow_char_pow (R := K) (p := p) (n := k)
        (Finset.univ : Finset (Fin (Module.finrank Ks K)))
        (fun i => (algebraMap Ks K (b.repr x i)) * b i))
    conv_rhs => rw [hxsum]
    rw [hpow_sum]
    change Subfield.subtype Ks.toSubfield (∑ i : Fin (Module.finrank Ks K),
      (b.repr x i) ^ p ^ k * y i ^ p ^ (k - m i)) =
      ∑ i : Fin (Module.finrank Ks K),
        ((algebraMap Ks K (b.repr x i)) * b i) ^ p ^ k
    rw [map_sum (M := Ks) (N := K) (Subfield.subtype Ks.toSubfield)]
    exact Finset.sum_congr rfl fun i _ => (hterm i).symm
  haveI hsepLKs : Algebra.IsSeparable L Ks := inferInstance
  haveI hfinLKs : FiniteDimensional L Ks := by
    change FiniteDimensional L (Ks.toSubalgebra)
    exact FiniteDimensional.finiteDimensional_subalgebra (S := Ks.toSubalgebra)
  let tKs : Fin n → Ks := fun i => algebraMap L Ks (zL i)
  haveI : CharP Ks p := inferInstance
  have hKs : CarlitzAxSchanuel.Field.IsPBasis Ks p tKs := by
    simpa [tKs] using isPBasis_of_separable (F := L) (K := Ks) p zL hzL
  refine ⟨k, ?_⟩
  intro N
  have hA := pBasis_iterate_linearIndependent (K := Ks) p tKs hKs N
  let ι := Fin n → Fin (p ^ N)
  rw [Fintype.linearIndependent_iff] at hA ⊢
  intro c hc e
  let R1 := (iterateFrobenius Ks p N).fieldRange
  let R2 := (iterateFrobenius K p (N + k)).fieldRange
  have hce : ∀ j : ι, ∃ d : R1, algebraMap Ks K (d : Ks) = (c j : K) := by
    intro j
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp (c j).2
    obtain ⟨ystr, hyy⟩ := hpow_mem x
    refine ⟨⟨ystr ^ p ^ N, ?_⟩, ?_⟩
    · exact RingHom.mem_fieldRange.mpr ⟨ystr, rfl⟩
    · rw [map_pow]
      calc (algebraMap Ks K ystr) ^ p ^ N = (x ^ p ^ k) ^ p ^ N := by rw [hyy]
        _ = x ^ p ^ (N + k) := by rw [← pow_mul, ← pow_add, Nat.add_comm]
        _ = iterateFrobenius K p (N + k) x := by rw [iterateFrobenius_def]
        _ = (c j : K) := hx
  choose d hd using hce
  let famKs : ι → Ks := fun j => ∏ i, tKs i ^ (j i : ℕ)
  have hfam_map : ∀ j : ι, algebraMap Ks K (famKs j) =
      ∏ i, z i ^ (j i : ℕ) := by
    intro j
    dsimp [famKs]
    change Subfield.subtype Ks.toSubfield (∏ i, tKs i ^ (j i : ℕ)) = ∏ i, z i ^ (j i : ℕ)
    rw [map_prod (M := Ks) (N := K) (Subfield.subtype Ks.toSubfield)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    congr 1
  have hsumK : ∑ j : ι, (c j : K) * (∏ i, z i ^ (j i : ℕ)) = 0 := by
    have h := hc
    simp only [Algebra.smul_def] at h
    convert h using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Subfield.algebraMap_ofSubfield]
  have hsumKs : ∑ j : ι, (d j : Ks) * famKs j = 0 := by
    apply (Subfield.subtype_injective Ks.toSubfield)
    change Subfield.subtype Ks.toSubfield (∑ j : ι, (d j : Ks) * famKs j) = 0
    rw [map_sum (M := Ks) (N := K) (Subfield.subtype Ks.toSubfield)]
    have hlhs : ∀ j : ι, Subfield.subtype Ks.toSubfield ((d j : Ks) * famKs j) =
        (c j : K) * (∏ i, z i ^ (j i : ℕ)) := by
      intro j
      change algebraMap Ks K ((d j : Ks) * famKs j) =
        (c j : K) * (∏ i, z i ^ (j i : ℕ))
      rw [map_mul, hd j, hfam_map j]
    simp_rw [hlhs]
    exact hsumK
  have hrelation : ∑ j : ι, d j • famKs j = 0 := by
    simpa [Subfield.smul_def, smul_eq_mul] using hsumKs
  have hd0 := hA d hrelation e
  apply Subtype.ext
  have h := hd e
  rw [hd0] at h
  simpa using h.symm

/-- A3-2e (ultrametric norm of a sum with independent leading terms). If the `v i` have norm `1`
and their residues are independent, in the norm form `hind`, then every `‖c i‖` is bounded by
`‖∑ c i * v i‖`. Route: normalize by a coefficient of maximal norm and apply `hind`. -/
theorem norm_le_norm_sum_of_residue_indep {M : Type*} [NormedField M] [IsUltrametricDist M]
    {ι : Type*} [Fintype ι] (v : ι → M)
    (hind : ∀ a : ι → M, (∀ i, ‖a i‖ ≤ 1) → ‖∑ i, a i * v i‖ < 1 → ∀ i, ‖a i‖ < 1)
    (c : ι → M) (i : ι) : ‖c i‖ ≤ ‖∑ j, c j * v j‖ := by
  classical
  haveI : Nonempty ι := ⟨i⟩
  by_contra hle
  push Not at hle
  obtain ⟨j, -, hjmax⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset ι))
    Finset.univ_nonempty (fun k => ‖c k‖₊)
  have hmax : ∀ k, ‖c k‖ ≤ ‖c j‖ := by
    intro k
    have h := Finset.le_sup (s := (Finset.univ : Finset ι))
      (f := fun k => ‖c k‖₊) (Finset.mem_univ k)
    rw [hjmax] at h
    exact_mod_cast h
  have hRlt : ‖∑ k, c k * v k‖ < ‖c j‖ := lt_of_lt_of_le hle (hmax i)
  have hcj_ne : c j ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hRlt
    exact not_lt_of_ge (norm_nonneg _) hRlt
  let a : ι → M := fun k => (c j)⁻¹ * c k
  have ha_le : ∀ k, ‖a k‖ ≤ 1 := by
    intro k
    dsimp [a]
    rw [norm_mul, norm_inv]
    have hpos : 0 < ‖c j‖ := norm_pos_iff.mpr hcj_ne
    rw [inv_mul_le_iff₀ hpos]
    simpa using hmax k
  have hsum_eq : ∑ k, a k * v k = (c j)⁻¹ * ∑ k, c k * v k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [a]
    ring
  have hsum_lt : ‖∑ k, a k * v k‖ < 1 := by
    rw [hsum_eq, norm_mul, norm_inv]
    have hpos : 0 < ‖c j‖ := norm_pos_iff.mpr hcj_ne
    have hdiv : ‖∑ k, c k * v k‖ / ‖c j‖ < 1 := by
      rw [div_lt_one hpos]
      exact hRlt
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  have hall := hind a ha_le hsum_lt j
  have haj : a j = 1 := by
    dsimp [a]
    field_simp [hcj_ne]
  rw [haj, norm_one] at hall
  exact lt_irrefl _ hall

private lemma a32_charP_residueField {M : Type*} [NormedField M] [IsUltrametricDist M]
    (p : ℕ) [Fact p.Prime] [CharP M p] : CharP (𝓀[M]) p := by
  have hp0 : (p : 𝓀[M]) = 0 := by
    change IsLocalRing.residue 𝒪[M] (p : 𝒪[M]) = 0
    rw [CharP.cast_eq_zero (R := 𝒪[M]) p, map_zero]
  have hdvd : ringChar (𝓀[M]) ∣ p := ringChar.dvd hp0
  rcases (Nat.dvd_prime Fact.out).mp hdvd with h1 | hp
  · exfalso
    haveI : CharP (𝓀[M]) 1 := ringChar.of_eq h1
    have h1z : (1 : 𝓀[M]) = 0 := by
      simpa only [Nat.cast_one] using CharP.cast_eq_zero (R := 𝓀[M]) 1
    exact one_ne_zero h1z
  · exact ringChar.of_eq hp

/-- A3-2 (`lem:interpolation`). If `B` is a sufficiently large power of `p`, the monomials
in the residue roots `ζ_B` of the marking have distinct residues over the residue field of `L`.
Consequently, for a polynomial whose exponent in each `ζ` coordinate is at most `E`, evaluation
at `ζ_B` preserves the Gauss norm. This is the norm form of the residue monomial independence
step in the proof of `lem:interpolation`. -/
theorem residue_monomial_norm_eq_max (G : GaussField 𝔽 L h) (p : ℕ)
    [Fact p.Prime] [CharP L p] :
    ∃ lL : ℕ, (∃ k, lL = p ^ k) ∧
      ∀ E B, (∃ k, B = p ^ k) → lL * (E + 1) ≤ B →
        ∀ {M : Type*} [NormedField M] [IsUltrametricDist M]
          (ι : L →+* M) (hι : ∀ x, ‖ι x‖ = ‖x‖)
          (ζB : Fin h → M) (hroot : ∀ j, ζB j ^ B = ι (G.ζ j))
          (P : MvPolynomial (Fin h) L)
          (hP : ∀ μ ∈ P.support, ∀ j : Fin h, μ j ≤ E),
          ‖eval₂ ι ζB P‖ = gaussNormMv P := by
  classical
  let _ : IsUltrametricDist L := G.ultrametric
  let O := 𝒪[L]
  let K := 𝓀[L]
  let π : O →+* K := IsLocalRing.residue O
  have memO_iff : ∀ x : L, x ∈ O ↔ ‖x‖ ≤ 1 := fun x => a2c_memO_iff x
  have hconst_mem : ∀ c : 𝔽, algebraMap 𝔽 L c ∈ O := by
    intro c
    by_cases hc : c = 0
    · rw [hc, map_zero]; exact O.zero_mem
    · rw [memO_iff, G.norm_const c hc]
  let iO : 𝔽 →+* O := (algebraMap 𝔽 L).codRestrict O hconst_mem
  have hζ_mem : ∀ j : Fin h, G.ζ j ∈ O := fun j => by
    rw [memO_iff, G.norm_zeta j]
  let ζO : Fin h → O := fun j => ⟨G.ζ j, hζ_mem j⟩
  let ρ : 𝔽 →+* K := π.comp iO
  letI : Algebra 𝔽 K := ρ.toAlgebra
  let ζbar : Fin h → K := fun j => π (ζO j)
  have eval_res_F : ∀ q : MvPolynomial (Fin h) 𝔽,
      π (MvPolynomial.aeval ζO (q.map iO)) = MvPolynomial.eval₂ ρ ζbar q := by
    intro q
    have h := MvPolynomial.map_aeval (R := O) ζO π (q.map iO)
    rw [h]
    change MvPolynomial.eval₂ π ζbar (q.map iO) = MvPolynomial.eval₂ ρ ζbar q
    rw [MvPolynomial.eval₂_map]
  have eval_val_F : ∀ q : MvPolynomial (Fin h) 𝔽,
      ((MvPolynomial.aeval ζO (q.map iO) : O) : L) = MvPolynomial.aeval G.ζ q := by
    intro q
    have h := MvPolynomial.map_aeval (R := O) ζO (Subring.subtype O) (q.map iO)
    change Subring.subtype O (MvPolynomial.aeval ζO (q.map iO)) = _
    rw [h]
    change MvPolynomial.eval₂ (Subring.subtype O)
      (fun j => ((ζO j : O) : L)) (q.map iO) = _
    rw [MvPolynomial.eval₂_map]
    rfl
  have hA : AlgebraicIndependent 𝔽 ζbar := by
    rw [algebraicIndependent_iff]
    intro q hq0
    by_contra hqne
    let qO : O := MvPolynomial.aeval ζO (q.map iO)
    have hqO_res : π qO = MvPolynomial.eval₂ ρ ζbar q := eval_res_F q
    have hqO_val : ((qO : O) : L) = MvPolynomial.aeval G.ζ q := eval_val_F q
    have hqO_norm1 : ‖((qO : O) : L)‖ = 1 := by
      rw [hqO_val, G.residue_indep q hqne]
    have hres_ne : π qO ≠ 0 := by
      have := a2b_residue_ne_zero_of_norm_eq_one (x := ((qO : O) : L)) qO.2
        (by simpa using hqO_norm1)
      exact this
    apply hres_ne
    rw [hqO_res]
    have halg : algebraMap 𝔽 K = ρ := RingHom.algebraMap_toAlgebra ρ
    have h := MvPolynomial.aeval_def (f := ζbar) q
    rw [halg] at h
    rw [← h]
    exact hq0
  obtain ⟨d, w, hw_norm, hw_span⟩ := G.residue_finite
  have hw_mem : ∀ j : Fin d, w j ∈ O := fun j => (memO_iff (w j)).mpr (hw_norm j)
  let wO : Fin d → O := fun j => ⟨w j, hw_mem j⟩
  let wbar : Fin d → K := fun j => π (wO j)
  let F : IntermediateField 𝔽 K := IntermediateField.adjoin 𝔽 (Set.range ζbar)
  have eval_aeval : ∀ Q : MvPolynomial (Fin h) 𝔽,
      MvPolynomial.eval₂ ρ ζbar Q = MvPolynomial.aeval ζbar Q := by
    intro Q
    have halg : algebraMap 𝔽 K = ρ := RingHom.algebraMap_toAlgebra ρ
    rw [MvPolynomial.aeval_def, halg]
  have poly_memF : ∀ Q : MvPolynomial (Fin h) 𝔽,
      MvPolynomial.eval₂ ρ ζbar Q ∈ F := by
    intro Q
    rw [eval_aeval Q]
    exact (IntermediateField.mem_adjoin_range_iff 𝔽 ζbar _).mpr ⟨Q, 1, by simp⟩
  have hspan_top : Submodule.span F (Set.range wbar) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨xO, hxres⟩ := IsLocalRing.residue_surjective y
    have hxnorm : ‖(xO : L)‖ ≤ 1 := (memO_iff (xO : L)).mp xO.2
    obtain ⟨D, P, hDne, hineq⟩ := hw_span (xO : L) hxnorm
    let qOf : MvPolynomial (Fin h) 𝔽 → O := fun Q =>
      MvPolynomial.aeval ζO (Q.map iO)
    have hDbar_ne : MvPolynomial.eval₂ ρ ζbar D ≠ 0 := by
      rw [← eval_res_F D]
      have hnormD : ‖((qOf D : O) : L)‖ = 1 := by
        change ‖((MvPolynomial.aeval ζO (D.map iO) : O) : L)‖ = 1
        rw [eval_val_F D, G.residue_indep D hDne]
      have hresD : π (qOf D) ≠ 0 := by
        have := a2b_residue_ne_zero_of_norm_eq_one (x := ((qOf D : O) : L))
          (qOf D).2 (by simpa using hnormD)
        exact this
      exact hresD
    let q : O := qOf D * xO - ∑ j : Fin d, qOf (P j) * wO j
    have hq_val : ((q : O) : L) = MvPolynomial.aeval G.ζ D * (xO : L) -
        ∑ j : Fin d, MvPolynomial.aeval G.ζ (P j) * w j := by
      simp only [q, qOf, wO]
      change Subring.subtype O (MvPolynomial.aeval ζO (D.map iO) * xO -
        ∑ j : Fin d, MvPolynomial.aeval ζO ((P j).map iO) * wO j) = _
      rw [map_sub, map_mul, map_sum]
      simp only [map_mul]
      change ((MvPolynomial.aeval ζO (D.map iO) : O) : L) * (xO : L) -
        ∑ j : Fin d, ((MvPolynomial.aeval ζO ((P j).map iO) : O) : L) * (wO j : L) = _
      rw [eval_val_F D]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_val_F (P j)]
    have hq_norm_lt : ‖((q : O) : L)‖ < 1 := by
      rw [hq_val]; exact hineq
    have hq_zero : π q = 0 := by
      have := (a2b_residue_zero_iff q.2).mpr hq_norm_lt
      exact this
    have hqmap : π q = MvPolynomial.eval₂ ρ ζbar D * y -
        ∑ j : Fin d, MvPolynomial.eval₂ ρ ζbar (P j) * wbar j := by
      change π (qOf D * xO - ∑ j : Fin d, qOf (P j) * wO j) = _
      have hxres' : π xO = y := hxres
      rw [map_sub, map_mul, map_sum, hxres']
      have h1 : π (qOf D) = MvPolynomial.eval₂ ρ ζbar D := eval_res_F D
      have h2 : ∀ j : Fin d, π (qOf (P j) * wO j) =
          MvPolynomial.eval₂ ρ ζbar (P j) * wbar j := by
        intro j
        rw [map_mul]
        exact congrArg (fun t => t * wbar j) (eval_res_F (P j))
      rw [h1]
      simp_rw [h2]
    rw [hq_zero] at hqmap
    have hrel : MvPolynomial.eval₂ ρ ζbar D * y =
        ∑ j : Fin d, MvPolynomial.eval₂ ρ ζbar (P j) * wbar j := by
      have := hqmap.symm
      exact sub_eq_zero.mp this
    let dF : F := ⟨MvPolynomial.eval₂ ρ ζbar D, poly_memF D⟩
    have hdF_ne : dF ≠ 0 := by
      intro h0
      apply hDbar_ne
      have := congrArg (fun x : F => (x : K)) h0
      simpa [dF] using this
    let pF : Fin d → F := fun j => ⟨MvPolynomial.eval₂ ρ ζbar (P j), poly_memF (P j)⟩
    let coeff : Fin d → F := fun j => dF⁻¹ * pF j
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨coeff, ?_⟩
    have hcoeff_coe : ∀ j : Fin d, ((coeff j : F) : K) =
        (MvPolynomial.eval₂ ρ ζbar D)⁻¹ * MvPolynomial.eval₂ ρ ζbar (P j) := by
      intro j
      rfl
    change ∑ j : Fin d, (coeff j : K) * wbar j = y
    calc ∑ j : Fin d, (coeff j : K) * wbar j
        = ∑ j : Fin d, (MvPolynomial.eval₂ ρ ζbar D)⁻¹ *
            (MvPolynomial.eval₂ ρ ζbar (P j) * wbar j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcoeff_coe j]; ring
      _ = (MvPolynomial.eval₂ ρ ζbar D)⁻¹ *
            ∑ j : Fin d, MvPolynomial.eval₂ ρ ζbar (P j) * wbar j := by
          rw [Finset.mul_sum]
      _ = (MvPolynomial.eval₂ ρ ζbar D)⁻¹ *
            (MvPolynomial.eval₂ ρ ζbar D * y) := by rw [hrel]
      _ = y := by field_simp [hDbar_ne]
  have hfin : FiniteDimensional F K := by
    haveI hS : Module.Finite F (Submodule.span F (Set.range wbar)) :=
      Module.Finite.span_of_finite F (Set.finite_range wbar)
    haveI htopfin : Module.Finite F (⊤ : Submodule F K) := by
      rw [← hspan_top]
      exact hS
    exact Module.Finite.equiv (Submodule.topEquiv (R := F) (M := K))
  haveI hcharF : CharP 𝔽 p :=
    (RingHom.charP_iff_charP (algebraMap 𝔽 L) p).mpr inferInstance
  haveI hperfF : PerfectRing 𝔽 p := inferInstance
  haveI hcharK : CharP K p := a32_charP_residueField p
  obtain ⟨k0, hk0⟩ := monomial_linearIndependent_of_finite (𝔽 := 𝔽) (K := K) p ζbar hA hfin
  refine ⟨p ^ k0, ⟨k0, rfl⟩, ?_⟩
  intro E B hBpow hle
  intro M _ _ ι hι ζB hroot P hP
  obtain ⟨s, rfl⟩ := hBpow
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
  have hpowle : p ^ k0 ≤ p ^ s := by
    have h1le : 1 ≤ E + 1 := Nat.succ_pos E
    have hmul : p ^ k0 * 1 ≤ p ^ k0 * (E + 1) := Nat.mul_le_mul_left (p ^ k0) h1le
    exact le_trans (by simpa using hmul) hle
  have hk0s : k0 ≤ s := (Nat.pow_le_pow_iff_right hp1).mp hpowle
  have hpow_split : p ^ s = p ^ k0 * p ^ (s - k0) := by
    rw [← pow_add, Nat.add_sub_cancel' hk0s]
  have hle' : p ^ k0 * (E + 1) ≤ p ^ k0 * p ^ (s - k0) := by
    rwa [hpow_split] at hle
  have hE1 : E + 1 ≤ p ^ (s - k0) :=
    Nat.le_of_mul_le_mul_left hle' (pow_pos hp0 k0)
  have hElt : E < p ^ (s - k0) := Nat.lt_of_succ_le hE1
  have hind := hk0 (s - k0)
  rw [Nat.sub_add_cancel hk0s] at hind
  have hζ_unit : ∀ j : Fin h, ‖ζB j‖ = 1 := by
    intro j
    have hpow : ‖ζB j‖ ^ p ^ s = 1 := by
      have h := congrArg norm (hroot j)
      rw [norm_pow] at h
      change ‖ζB j‖ ^ p ^ s = ‖ι (G.ζ j)‖ at h
      rw [hι, G.norm_zeta j] at h
      exact h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_pos hp0 s).ne').mp hpow
  have hupper : ‖MvPolynomial.eval₂ ι ζB P‖ ≤ gaussNormMv P :=
    residue_monomial_eval_norm_le ι hι ζB (fun j => (hζ_unit j).le) P
  have hlower : gaussNormMv P ≤ ‖MvPolynomial.eval₂ ι ζB P‖ := by
    by_cases hPzero : P = 0
    · subst P
      simp [gaussNormMv]
    obtain ⟨μ0, hμ0supp, hμ0max⟩ := Finset.exists_mem_eq_sup
      (s := P.support) (MvPolynomial.support_nonempty.mpr hPzero)
      (fun μ => ‖P.coeff μ‖₊)
    let c0 : L := P.coeff μ0
    have hc0norm : ‖c0‖ = gaussNormMv P := by
      dsimp [c0]
      rw [gaussNormMv, hμ0max]
      rfl
    have hgauss_ne : gaussNormMv P ≠ 0 := by
      intro h0
      exact hPzero ((gaussNormMv_eq_zero_iff P).mp h0)
    have hc0ne : c0 ≠ 0 := by
      intro h0
      apply hgauss_ne
      rw [← hc0norm, h0, norm_zero]
    have hc0pos : 0 < ‖c0‖ := norm_pos_iff.mpr hc0ne
    let Q : MvPolynomial (Fin h) L := MvPolynomial.C c0⁻¹ * P
    have hQcoeff : ∀ μ, Q.coeff μ = c0⁻¹ * P.coeff μ := fun μ =>
      MvPolynomial.coeff_C_mul μ c0⁻¹ P
    have hQcoeff_mem : ∀ μ, Q.coeff μ ∈ O := by
      intro μ
      rw [memO_iff, hQcoeff μ, norm_mul, norm_inv, inv_mul_le_iff₀ hc0pos]
      have hlecoeff : ‖P.coeff μ‖ ≤ ‖c0‖ := by
        have h := norm_coeff_le_gaussNormMv P μ
        rwa [← hc0norm] at h
      simpa using hlecoeff
    have hQcoeff_norm : ∀ μ, ‖Q.coeff μ‖ ≤ 1 := fun μ =>
      (memO_iff (Q.coeff μ)).mp (hQcoeff_mem μ)
    have hQmu0 : Q.coeff μ0 = 1 := by
      rw [hQcoeff μ0]
      dsimp [c0]
      exact inv_mul_cancel₀ hc0ne
    have hμ0Qsupp : μ0 ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff, hQmu0]
      exact one_ne_zero
    have hQsupp : ∀ μ ∈ Q.support, μ ∈ P.support := by
      intro μ hμ
      rw [MvPolynomial.mem_support_iff] at hμ ⊢
      intro hPcoeff0
      apply hμ
      rw [hQcoeff μ, hPcoeff0, mul_zero]
    have hQdegree : ∀ μ ∈ Q.support, ∀ j : Fin h, μ j ≤ E := by
      intro μ hμ
      exact hP μ (hQsupp μ hμ)
    have hQeval_ne : ¬ ‖MvPolynomial.eval₂ ι ζB Q‖ < 1 := by
      intro hQlt
      let OM := 𝒪[M]
      have memOM_iff : ∀ x : M, x ∈ OM ↔ ‖x‖ ≤ 1 := fun x => a2c_memO_iff x
      let πM : OM →+* 𝓀[M] := IsLocalRing.residue OM
      let Omap : O →+* OM :=
        { toFun := fun a => ⟨ι (a : L), by
            rw [memOM_iff, hι]; exact (memO_iff (a : L)).mp a.2⟩
          map_zero' := Subtype.ext (by simp)
          map_one' := Subtype.ext (by simp)
          map_add' := fun a b => Subtype.ext (by simp)
          map_mul' := fun a b => Subtype.ext (by simp) }
      haveI : IsLocalHom Omap :=
        ⟨fun a ha => by
          rw [a2c_isUnit_iff_norm_eq_one (M := L) a.2]
          have hval := (a2c_isUnit_iff_norm_eq_one (M := M) (Omap a).2).mp ha
          change ‖ι (a : L)‖ = 1 at hval
          rwa [hι] at hval⟩
      let resMap : K →+* 𝓀[M] := IsLocalRing.ResidueField.map Omap
      have hresMap_inj : Function.Injective resMap := RingHom.injective resMap
      have hι_inj : Function.Injective ι := by
        intro x y hxy
        have hnorm : ‖x - y‖ = 0 := by
          rw [← hι (x - y), map_sub, hxy, sub_self, norm_zero]
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
      haveI hcharM : CharP M p := charP_of_injective_ringHom hι_inj p
      haveI hcharKM : CharP (𝓀[M]) p := a32_charP_residueField p
      let qcoefO : (Fin h →₀ ℕ) → O := fun μ => ⟨Q.coeff μ, hQcoeff_mem μ⟩
      let barcoef : (Fin h →₀ ℕ) → K := fun μ => π (qcoefO μ)
      have hζB_mem : ∀ j : Fin h, ζB j ∈ OM := fun j =>
        (memOM_iff (ζB j)).mpr (hζ_unit j).le
      let ζBO : Fin h → OM := fun j => ⟨ζB j, hζB_mem j⟩
      let t : Fin h → 𝓀[M] := fun j => πM (ζBO j)
      let sumO : OM := ∑ μ ∈ Q.support, Omap (qcoefO μ) * ∏ i ∈ μ.support, ζBO i ^ μ i
      have hsumO_val : ((sumO : OM) : M) = MvPolynomial.eval₂ ι ζB Q := by
        rw [MvPolynomial.eval₂_eq]
        simp only [sumO]
        push_cast
        refine Finset.sum_congr rfl fun μ hμ => ?_
        simp only [Omap, qcoefO, ζBO]
        rfl
      have hsumO_lt : ‖((sumO : OM) : M)‖ < 1 := by
        rw [hsumO_val]; exact hQlt
      have hsumO_zero : πM sumO = 0 := by
        have := (a2b_residue_zero_iff (M := M) (x := ((sumO : OM) : M)) sumO.2).mpr hsumO_lt
        exact this
      have hrelM : ∑ μ ∈ Q.support, resMap (barcoef μ) *
          ∏ i ∈ μ.support, t i ^ μ i = 0 := by
        have h0 : πM sumO = ∑ μ ∈ Q.support, resMap (barcoef μ) *
            ∏ i ∈ μ.support, t i ^ μ i := by
          dsimp [sumO, t, barcoef]
          rw [map_sum]
          refine Finset.sum_congr rfl fun μ hμ => ?_
          rw [map_mul, map_prod]
          congr 1
        rw [h0] at hsumO_zero
        exact hsumO_zero
      have htpow : ∀ i : Fin h, t i ^ p ^ s = resMap (ζbar i) := by
        intro i
        have hsub : ζBO i ^ p ^ s = Omap (ζO i) :=
          Subtype.ext (by simpa [ζBO, Omap] using hroot i)
        have hmap : πM (ζBO i ^ p ^ s) = πM (Omap (ζO i)) := congrArg πM hsub
        rw [map_pow] at hmap
        change t i ^ p ^ s = resMap (ζbar i)
        rw [show t i = πM (ζBO i) from rfl, hmap]
        exact (IsLocalRing.ResidueField.map_residue Omap (ζO i)).symm
      have hraise : ∑ μ ∈ Q.support,
          (resMap (barcoef μ) * ∏ i ∈ μ.support, t i ^ μ i) ^ p ^ s = 0 := by
        have h := congrArg (fun z : 𝓀[M] => z ^ p ^ s) hrelM
        rw [zero_pow (pow_pos hp0 s).ne'] at h
        have hsum := sum_pow_char_pow (R := 𝓀[M]) (p := p) (n := s) Q.support
          (fun μ => resMap (barcoef μ) * ∏ i ∈ μ.support, t i ^ μ i)
        rw [hsum] at h
        exact h
      have hterm_eq : ∀ μ : Fin h →₀ ℕ,
          (resMap (barcoef μ) * ∏ i ∈ μ.support, t i ^ μ i) ^ p ^ s =
          (resMap (barcoef μ)) ^ p ^ s *
            ∏ i ∈ μ.support, (resMap (ζbar i)) ^ μ i := by
        intro μ
        rw [mul_pow]
        congr 1
        rw [← Finset.prod_pow]
        trans ∏ i ∈ μ.support, (t i ^ p ^ s) ^ μ i
        · refine Finset.prod_congr rfl fun i hi => ?_
          calc (t i ^ μ i) ^ p ^ s = t i ^ (μ i * p ^ s) := by rw [← pow_mul]
            _ = t i ^ (p ^ s * μ i) := by rw [mul_comm]
            _ = (t i ^ p ^ s) ^ μ i := by rw [pow_mul]
        · simp_rw [htpow]
      have hraise' : ∑ μ ∈ Q.support, (resMap (barcoef μ)) ^ p ^ s *
            ∏ i ∈ μ.support, (resMap (ζbar i)) ^ μ i = 0 := by
        rw [← hraise]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        exact (hterm_eq μ).symm
      have hraise_K : resMap (∑ μ ∈ Q.support, (barcoef μ) ^ p ^ s *
          ∏ i ∈ μ.support, ζbar i ^ μ i) = 0 := by
        rw [map_sum]
        have hterm : ∀ μ, resMap ((barcoef μ) ^ p ^ s *
            ∏ i ∈ μ.support, ζbar i ^ μ i) =
            (resMap (barcoef μ)) ^ p ^ s *
              ∏ i ∈ μ.support, (resMap (ζbar i)) ^ μ i := by
          intro μ
          rw [map_mul, map_pow, map_prod]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [map_pow]
        simp_rw [hterm]
        exact hraise'
      have hinner_zero : ∑ μ ∈ Q.support, (barcoef μ) ^ p ^ s *
          ∏ i ∈ μ.support, ζbar i ^ μ i = 0 := by
        apply hresMap_inj
        rw [hraise_K, map_zero]
      let modIdx : (Fin h →₀ ℕ) → (Fin h → Fin (p ^ (s - k0))) := fun μ i =>
        ⟨μ i % p ^ (s - k0), Nat.mod_lt _ (pow_pos hp0 (s - k0))⟩
      let μOf : (Fin h → Fin (p ^ (s - k0))) → (Fin h →₀ ℕ) :=
        fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))
      have hμOf_mod : ∀ μ ∈ Q.support, μOf (modIdx μ) = μ := by
        intro μ hμ
        ext i
        change (μ i % p ^ (s - k0)) = μ i
        exact Nat.mod_eq_of_lt (lt_of_le_of_lt (hQdegree μ hμ i) hElt)
      let coef : (Fin h → Fin (p ^ (s - k0))) → (iterateFrobenius K p s).fieldRange :=
        fun e => ⟨(barcoef (μOf e)) ^ p ^ s, by
          rw [RingHom.mem_fieldRange]
          exact ⟨barcoef (μOf e), by rw [iterateFrobenius_def]⟩⟩
      rw [Fintype.linearIndependent_iff] at hind
      have hsum_zero : ∑ e : (Fin h → Fin (p ^ (s - k0))),
          coef e • (fun e => ∏ i, ζbar i ^ (e i : ℕ)) e = 0 := by
        have hsmul : ∀ e : Fin h → Fin (p ^ (s - k0)),
            coef e • (fun e => ∏ i, ζbar i ^ (e i : ℕ)) e =
            (coef e : K) * ∏ i, ζbar i ^ (e i : ℕ) := by
          intro e
          simp [Subfield.smul_def, smul_eq_mul]
        simp_rw [hsmul]
        let S : Finset (Fin h → Fin (p ^ (s - k0))) := Q.support.image modIdx
        have hinj : Set.InjOn modIdx (Q.support : Set (Fin h →₀ ℕ)) := by
          intro μ1 hμ1 μ2 hμ2 heq
          ext i
          have hi : (modIdx μ1 i : ℕ) = (modIdx μ2 i : ℕ) := by
            exact congrArg (fun f : Fin h → Fin (p ^ (s - k0)) => (f i : ℕ)) heq
          have h1lt : μ1 i < p ^ (s - k0) :=
            lt_of_le_of_lt (hQdegree μ1 hμ1 i) hElt
          have h2lt : μ2 i < p ^ (s - k0) :=
            lt_of_le_of_lt (hQdegree μ2 hμ2 i) hElt
          dsimp [modIdx] at hi
          simpa [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] using hi
        have hzero_out : ∀ e ∈ (Finset.univ : Finset (Fin h → Fin (p ^ (s - k0)))),
            e ∉ S → (coef e : K) * ∏ i, ζbar i ^ (e i : ℕ) = 0 := by
          intro e _ heS
          have hnot : μOf e ∉ Q.support := by
            intro hmem
            apply heS
            refine Finset.mem_image.mpr ⟨μOf e, hmem, ?_⟩
            funext i
            apply Fin.ext
            change (μOf e) i % p ^ (s - k0) = (e i : ℕ)
            rw [show (μOf e) i = (e i : ℕ) from rfl, Nat.mod_eq_of_lt (e i).isLt]
          have hcoef0 : (coef e : K) = 0 := by
            change (barcoef (μOf e)) ^ p ^ s = 0
            have hbar0 : barcoef (μOf e) = 0 := by
              have hzero_coeff : Q.coeff (μOf e) = 0 :=
                (MvPolynomial.notMem_support_iff).mp hnot
              have hqzero : qcoefO (μOf e) = 0 := by
                apply Subtype.ext
                change Q.coeff (μOf e) = (0 : L)
                exact hzero_coeff
              change π (qcoefO (μOf e)) = 0
              rw [hqzero, map_zero]
            rw [hbar0, zero_pow (pow_pos hp0 s).ne']
          rw [hcoef0, zero_mul]
        have hsum_sub : ∑ e ∈ S, (coef e : K) * ∏ i, ζbar i ^ (e i : ℕ) =
            ∑ e : (Fin h → Fin (p ^ (s - k0))), (coef e : K) * ∏ i, ζbar i ^ (e i : ℕ) :=
          Finset.sum_subset (Finset.subset_univ S)
            (fun e _ heS => hzero_out e (Finset.mem_univ e) heS)
        rw [← hsum_sub]
        rw [show S = Q.support.image modIdx from rfl, Finset.sum_image hinj]
        have hcongr : ∑ μ ∈ Q.support, (coef (modIdx μ) : K) *
            ∏ i, ζbar i ^ ((modIdx μ i : Fin (p ^ (s - k0))) : ℕ) =
            ∑ μ ∈ Q.support, (barcoef μ) ^ p ^ s *
              ∏ i ∈ μ.support, ζbar i ^ μ i := by
          refine Finset.sum_congr rfl fun μ hμ => ?_
          have hμeq := hμOf_mod μ hμ
          have hcoefv : (coef (modIdx μ) : K) = (barcoef μ) ^ p ^ s := by
            change (barcoef (μOf (modIdx μ))) ^ p ^ s = (barcoef μ) ^ p ^ s
            rw [hμeq]
          have hmodval : ∀ i : Fin h,
              ((modIdx μ i : Fin (p ^ (s - k0))) : ℕ) = μ i := fun i => by
            change μ i % p ^ (s - k0) = μ i
            exact Nat.mod_eq_of_lt (lt_of_le_of_lt (hQdegree μ hμ i) hElt)
          have hprod : (∏ i : Fin h, ζbar i ^ ((modIdx μ i : Fin (p ^ (s - k0))) : ℕ)) =
              ∏ i ∈ μ.support, ζbar i ^ μ i := by
            simp_rw [hmodval]
            rw [← Finset.prod_subset (Finset.subset_univ μ.support) (fun i _ hi => by
              rw [Finsupp.notMem_support_iff.mp hi, pow_zero])]
          rw [hcoefv, hprod]
        rw [hcongr]
        exact hinner_zero
      have hcoef_zero := hind coef hsum_zero
      have hcoef_e0 := hcoef_zero (modIdx μ0)
      have hzeroK : (barcoef μ0) ^ p ^ s = 0 := by
        have hval : (barcoef (μOf (modIdx μ0))) ^ p ^ s = 0 := by
          simpa [coef] using congrArg Subtype.val hcoef_e0
        rwa [hμOf_mod μ0 hμ0Qsupp] at hval
      have hbar0 : barcoef μ0 = 0 := by
        by_contra hne
        exact pow_ne_zero (p ^ s) hne hzeroK
      have hbar_mu0 : barcoef μ0 = 1 := by
        have hq : qcoefO μ0 = 1 := by
          apply Subtype.ext
          change Q.coeff μ0 = (1 : L)
          rw [hQmu0]
        change π (qcoefO μ0) = 1
        rw [hq, map_one]
      rw [hbar_mu0] at hbar0
      exact one_ne_zero hbar0
    have hQeval_ge : 1 ≤ ‖MvPolynomial.eval₂ ι ζB Q‖ := not_lt.mp hQeval_ne
    have hQgauss_le : gaussNormMv Q ≤ 1 := by
      rw [gaussNormMv]
      have hsup : Q.support.sup (fun μ => ‖Q.coeff μ‖₊) ≤ 1 := by
        rw [Finset.sup_le_iff]
        intro μ hμ
        exact_mod_cast hQcoeff_norm μ
      exact_mod_cast hsup
    have hQeval_le : ‖MvPolynomial.eval₂ ι ζB Q‖ ≤ 1 :=
      (residue_monomial_eval_norm_le ι hι ζB (fun j => (hζ_unit j).le) Q).trans hQgauss_le
    have hQeval_eq : ‖MvPolynomial.eval₂ ι ζB Q‖ = 1 :=
      le_antisymm hQeval_le hQeval_ge
    have hP_eq : MvPolynomial.C c0 * Q = P := by
      dsimp [Q]
      rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc0ne,
        MvPolynomial.C_1, one_mul]
    have hevalP : MvPolynomial.eval₂ ι ζB P =
        ι c0 * MvPolynomial.eval₂ ι ζB Q := by
      rw [← hP_eq]
      simp [MvPolynomial.eval₂_mul]
    have hnormeq : ‖MvPolynomial.eval₂ ι ζB P‖ = gaussNormMv P := by
      rw [hevalP, norm_mul, hι c0, hc0norm, hQeval_eq, mul_one]
    exact hnormeq.ge
  exact le_antisymm hupper hlower

private lemma a3_gaussNormMv_eq_sup' {σ L : Type*} [NormedField L]
    {p : MvPolynomial σ L} (hp : p.support.Nonempty) :
    gaussNormMv p = p.support.sup' hp (fun m => ‖p.coeff m‖) := by
  classical
  have hnn : (p.support.sup (fun m => ‖p.coeff m‖₊) : NNReal) =
      p.support.sup' hp (fun m => ‖p.coeff m‖₊) := by
    rw [Finset.sup'_eq_sup]
  rw [gaussNormMv, hnn]
  apply le_antisymm
  · obtain ⟨b, hb, hbval⟩ := Finset.exists_mem_eq_sup' hp (fun m => ‖p.coeff m‖₊)
    refine (Finset.le_sup'_iff hp).mpr ⟨b, hb, ?_⟩
    rw [hbval, coe_nnNorm]
  · refine (Finset.sup'_le_iff hp (fun m => ‖p.coeff m‖)).mpr ?_
    intro m hm
    rw [← coe_nnNorm (p.coeff m)]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup' (fun m => ‖p.coeff m‖₊) hm)

private lemma a3_exists_norm_eq_gaussNormMv {σ L : Type*} [NormedField L]
    {p : MvPolynomial σ L} (hp : p ≠ 0) :
    ∃ m ∈ p.support, ‖p.coeff m‖ = gaussNormMv p := by
  classical
  have hpsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  rw [a3_gaussNormMv_eq_sup' hpsupp]
  obtain ⟨b, hb, hbval⟩ := Finset.exists_mem_eq_sup' hpsupp (fun m => ‖p.coeff m‖)
  exact ⟨b, hb, hbval.symm⟩

private lemma a3_gaussNormMv_finSucc {L : Type*} [NormedField L] (h : ℕ)
    (p : MvPolynomial (Fin (h + 1)) L) (hp : p ≠ 0)
    (hQ : (MvPolynomial.finSuccEquiv L h p).support.Nonempty) :
    gaussNormMv p = (MvPolynomial.finSuccEquiv L h p).support.sup' hQ
      (fun i => gaussNormMv ((MvPolynomial.finSuccEquiv L h p).coeff i)) := by
  classical
  let Q := MvPolynomial.finSuccEquiv L h p
  have hpsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  have hQne : Q ≠ 0 := by
    intro h0
    apply hp
    exact (MvPolynomial.finSuccEquiv L h).injective (by simpa [Q] using h0)
  rw [a3_gaussNormMv_eq_sup' hpsupp]
  apply le_antisymm
  · refine (Finset.sup'_le_iff hpsupp (fun m => ‖p.coeff m‖)).mpr ?_
    intro m hm
    have hcoeff : (Q.coeff (m 0)).coeff m.tail = p.coeff m := by
      rw [show Q = MvPolynomial.finSuccEquiv L h p from rfl,
        MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    have hne : (Q.coeff (m 0)).coeff m.tail ≠ 0 := by
      rw [hcoeff]
      exact MvPolynomial.mem_support_iff.mp hm
    have hi : m 0 ∈ Q.support := by
      rw [Polynomial.mem_support_iff]
      intro hzero
      rw [hzero] at hne
      simp at hne
    calc ‖p.coeff m‖ = ‖(Q.coeff (m 0)).coeff m.tail‖ := by rw [hcoeff]
      _ ≤ gaussNormMv (Q.coeff (m 0)) := norm_coeff_le_gaussNormMv _ _
      _ ≤ Q.support.sup' hQ (fun i => gaussNormMv (Q.coeff i)) :=
          Finset.le_sup' (fun i => gaussNormMv (Q.coeff i)) hi
  · refine (Finset.sup'_le_iff hQ (fun i => gaussNormMv (Q.coeff i))).mpr ?_
    intro i hi
    have hPi : Q.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hsupp := MvPolynomial.support_nonempty.mpr hPi
    rw [a3_gaussNormMv_eq_sup' hsupp]
    refine (Finset.sup'_le_iff hsupp (fun m => ‖(Q.coeff i).coeff m‖)).mpr ?_
    intro m hm
    have hcoeff : (Q.coeff i).coeff m = p.coeff (Finsupp.cons i m) := by
      rw [show Q = MvPolynomial.finSuccEquiv L h p from rfl,
        MvPolynomial.finSuccEquiv_coeff_coeff]
    have hmem : Finsupp.cons i m ∈ p.support := by
      rw [MvPolynomial.mem_support_iff]
      rw [hcoeff.symm]
      exact MvPolynomial.mem_support_iff.mp hm
    rw [hcoeff]
    exact Finset.le_sup' (fun m => ‖p.coeff m‖) hmem

/-- A3 (`lem:interpolation`). There are `e_L ≥ 1` and a power `l_L` of `p` such that for every
`P = ∑ c_{i,J} t^i z^J ∈ L[t, z_1..z_h]` with `deg_t ≤ D`, `deg_{z_j} ≤ E`, and every power `B`
of `p` with `B > e_L D` and `B ≥ l_L (E+1)`:
`‖P‖ ≤ ‖P(δ₀^{1/B})‖ ≤ q^{D/B} ‖P‖` (Gauss norm), evaluated in any complete algebraically
closed `M ⊇ L` at the `B`-th roots `δ_B` of the marking. Variables: index `0` is `t`. -/
theorem interpolation (G : GaussField 𝔽 L h) (p : ℕ) [Fact p.Prime] [CharP L p] :
    ∃ eL lL : ℕ, 1 ≤ eL ∧ (∃ k, lL = p ^ k) ∧
      ∀ (M : Type*) [NormedField M] [IsUltrametricDist M] (ι : L →+* M) (_ : ∀ x, ‖ι x‖ = ‖x‖)
        (P : MvPolynomial (Fin (h + 1)) L) (D E B : ℕ),
        (∀ μ ∈ P.support, μ 0 ≤ D ∧ ∀ j : Fin h, μ j.succ ≤ E) →
        (∃ k, B = p ^ k) → eL * D < B → lL * (E + 1) ≤ B →
        ∀ δB : Fin (h + 1) → M, (∀ i, δB i ^ B = ι (G.marking i)) →
          gaussNormMv P ≤ ‖eval₂ ι δB P‖ ∧
            ‖eval₂ ι δB P‖ ≤ ‖G.θ‖ ^ ((D : ℝ) / B) * gaussNormMv P := by
  classical
  obtain ⟨lL, hlLpow, hres⟩ := residue_monomial_norm_eq_max G p
  obtain ⟨eL, heLpos, hdisc⟩ := G.discrete
  refine ⟨eL, lL, heLpos, hlLpow, ?_⟩
  intro M _ _ ι hι P D E B hPdeg hBpow hsep hBE δB hroot
  have hq1 : 1 < ‖G.θ‖ := G.one_lt_norm_theta
  have hqpos : (0 : ℝ) < ‖G.θ‖ := lt_trans zero_lt_one hq1
  obtain ⟨kB, hBk⟩ := hBpow
  have hBpos : 0 < B := by
    rw [hBk]
    exact pow_pos (Fact.out : p.Prime).pos kB
  have hδ0norm : ‖δB 0‖ = ‖G.θ‖ ^ (1 / (B : ℝ)) :=
    interpolation_root_theta_norm G ι hι hBpos δB hroot
  let δs : Fin h → M := fun j => δB j.succ
  have hroot_s : ∀ j, δs j ^ B = ι (G.ζ j) := fun j => by
    simpa [δs, GaussField.marking] using hroot j.succ
  have hresE : ∀ R : MvPolynomial (Fin h) L,
      (∀ μ ∈ R.support, ∀ j, μ j ≤ E) →
      ‖MvPolynomial.eval₂ ι δs R‖ = gaussNormMv R := fun R hR =>
    (hres E B ⟨kB, hBk⟩ hBE) ι hι δs hroot_s R hR
  by_cases hP0 : P = 0
  · subst P
    constructor <;> simp [MvPolynomial.eval₂_zero, gaussNormMv]
  let Q : Polynomial (MvPolynomial (Fin h) L) := MvPolynomial.finSuccEquiv L h P
  have hQne : Q ≠ 0 := by
    intro h0
    apply hP0
    exact (MvPolynomial.finSuccEquiv L h).injective (by simpa [Q] using h0)
  have hcoeff_eq : ∀ i μ, (Q.coeff i).coeff μ = P.coeff (Finsupp.cons i μ) := by
    intro i μ
    change ((MvPolynomial.finSuccEquiv L h P).coeff i).coeff μ = _
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
  have hQsupp : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQne
  have hdegQ_supp : ∀ i ∈ Q.support, i ≤ D := by
    intro i hi
    have hci : Q.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hci
    have hPne : P.coeff (Finsupp.cons i μ) ≠ 0 := by
      rw [← hcoeff_eq i μ]
      exact MvPolynomial.mem_support_iff.mp hμ
    have hmem : Finsupp.cons i μ ∈ P.support := MvPolynomial.mem_support_iff.mpr hPne
    have hle := (hPdeg _ hmem).1
    simpa using hle
  have hdegQ : Q.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    by_contra hne
    exact (not_lt_of_ge (hdegQ_supp m (Polynomial.mem_support_iff.mpr hne))) (by omega)
  have hsuppE : ∀ i, ∀ μ ∈ (Q.coeff i).support, ∀ j, μ j ≤ E := by
    intro i μ hμ j
    have hPne : P.coeff (Finsupp.cons i μ) ≠ 0 := by
      rw [← hcoeff_eq i μ]
      exact MvPolynomial.mem_support_iff.mp hμ
    have hmem : Finsupp.cons i μ ∈ P.support := MvPolynomial.mem_support_iff.mpr hPne
    have hle := (hPdeg _ hmem).2 j
    simpa using hle
  let f0 : MvPolynomial (Fin h) L →+* M := MvPolynomial.eval₂Hom ι δs
  have hQcoeff_norm : ∀ i : Fin (D + 1),
      ‖MvPolynomial.eval₂ ι δs (Q.coeff (i : ℕ))‖ = gaussNormMv (Q.coeff (i : ℕ)) :=
    fun i => hresE (Q.coeff (i : ℕ)) (hsuppE (i : ℕ))
  have hδpow_norm : ∀ i : ℕ, ‖(δB 0) ^ i‖ = ‖G.θ‖ ^ ((i : ℝ) / (B : ℝ)) := by
    intro i
    rw [norm_pow, hδ0norm]
    rw [← Real.rpow_natCast (‖G.θ‖ ^ (1 / (B : ℝ))) i,
      ← Real.rpow_mul (le_of_lt hqpos)]
    congr 1
    field_simp
  have heval_eq : MvPolynomial.eval₂ ι δB P =
      ∑ i ∈ Finset.range (D + 1),
        MvPolynomial.eval₂ ι δs (Q.coeff i) * (δB 0) ^ i := by
    have h1 := a2b_eval₂_finSuccEquiv h ι δB P
    rw [h1]
    change Polynomial.eval₂ (MvPolynomial.eval₂Hom ι δs) (δB 0) Q = _
    rw [Polynomial.eval₂_eq_sum]
    change (∑ i ∈ Q.support, (MvPolynomial.eval₂Hom ι δs) (Q.coeff i) * (δB 0) ^ i) = _
    have hsum : (Finset.range (D + 1)).filter (fun i => Q.coeff i ≠ 0) = Q.support := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Polynomial.mem_support_iff]
      constructor
      · rintro ⟨hi, hne⟩; exact hne
      · intro hne
        exact ⟨Nat.lt_succ_of_le (hdegQ_supp i (Polynomial.mem_support_iff.mpr hne)), hne⟩
    rw [← hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hne : Q.coeff i ≠ 0
    · simp [hne]
    · have hzero : Q.coeff i = 0 := not_not.mp hne
      simp [hzero]
  have hgn_eq : gaussNormMv P = Q.support.sup' hQsupp (fun i => gaussNormMv (Q.coeff i)) := by
    simpa [Q] using a3_gaussNormMv_finSucc h P hP0 hQsupp
  let S : Fin (D + 1) → M := fun i => MvPolynomial.eval₂ ι δs (Q.coeff (i : ℕ))
  have hS_iff : ∀ i : Fin (D + 1), S i ≠ 0 ↔ Q.coeff (i : ℕ) ≠ 0 := by
    intro i
    constructor
    · intro hS_i hQ0
      apply hS_i
      dsimp only [S]
      rw [hQ0]
      simp
    · intro hQne_i hS0
      have hnorm := hQcoeff_norm i
      have hS0' : MvPolynomial.eval₂ ι δs (Q.coeff (i : ℕ)) = 0 := hS0
      rw [hS0', norm_zero] at hnorm
      exact hQne_i ((gaussNormMv_eq_zero_iff _).mp hnorm.symm)
  have hval_exists : ∀ i : Fin (D + 1), S i ≠ 0 →
      ∃ v : ℤ, ‖S i‖ = ‖G.θ‖ ^ ((v : ℝ) / eL) := by
    intro i hi
    have hQne_i : Q.coeff (i : ℕ) ≠ 0 := (hS_iff i).mp hi
    obtain ⟨m, hm, hmnorm⟩ := a3_exists_norm_eq_gaussNormMv hQne_i
    have hcne : (Q.coeff (i : ℕ)).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    obtain ⟨v0, hv0⟩ := hdisc _ hcne
    refine ⟨v0, ?_⟩
    rw [hQcoeff_norm i, ← hmnorm, hv0]
  let v : Fin (D + 1) → ℤ := fun i =>
    if h : S i = 0 then 0 else Classical.choose (hval_exists i h)
  have hS_val : ∀ i : Fin (D + 1), S i ≠ 0 →
      ‖S i‖ = ‖G.θ‖ ^ ((v i : ℝ) / eL) := by
    intro i hi
    dsimp only [v]
    rw [dif_neg hi]
    exact Classical.choose_spec (hval_exists i hi)
  have hsep_levels := interpolation_scaled_levels_distinct hq1 eL B D heLpos hBpos hsep
    S v hS_val
  have hterm_norm : ∀ i : Fin (D + 1),
      ‖S i * (δB 0) ^ (i : ℕ)‖ = ‖G.θ‖ ^ ((i : ℝ) / (B : ℝ)) * ‖S i‖ := by
    intro i
    rw [norm_mul, hδpow_norm (i : ℕ), mul_comm]
  let NZ := Finset.univ.filter (fun i : Fin (D + 1) => S i ≠ 0)
  have hNZ_nonempty : NZ.Nonempty := by
    by_contra hne
    apply hQne
    apply Polynomial.ext
    intro m
    by_cases hm : m ≤ D
    · let mF : Fin (D + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      have hnot : mF ∉ NZ := fun hmem => hne ⟨mF, hmem⟩
      simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hS0 : S mF = 0 := not_not.mp hnot
      by_contra hQ0
      exact hnot ((hS_iff mF).mpr (by simpa [mF] using hQ0))
    · have hgt : D < m := Nat.lt_of_not_le hm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m)
  obtain ⟨i0, hi0mem, hi0max⟩ := Finset.exists_max_image NZ
    (fun i : Fin (D + 1) => ‖G.θ‖ ^ ((i : ℝ) / (B : ℝ)) * ‖S i‖) hNZ_nonempty
  have hi0_ne : S i0 ≠ 0 := by
    simpa [NZ] using hi0mem
  have hi0_univ : i0 ∈ (Finset.univ : Finset (Fin (D + 1))) := Finset.mem_univ _
  have hδ0pos : 0 < ‖δB 0‖ := by
    rw [hδ0norm]
    exact Real.rpow_pos_of_pos hqpos _
  have hterm_pos : 0 < ‖S i0 * (δB 0) ^ (i0 : ℕ)‖ := by
    rw [norm_mul, norm_pow]
    exact mul_pos (norm_pos_iff.mpr hi0_ne) (pow_pos hδ0pos _)
  have hstrict : ∀ i ∈ (Finset.univ : Finset (Fin (D + 1))), i ≠ i0 →
      ‖S i * (δB 0) ^ (i : ℕ)‖ < ‖S i0 * (δB 0) ^ (i0 : ℕ)‖ := by
    intro i _ hii0
    rw [hterm_norm i, hterm_norm i0]
    by_cases hi : S i = 0
    · rw [hi, norm_zero, mul_zero]
      exact mul_pos (Real.rpow_pos_of_pos hqpos _) (norm_pos_iff.mpr hi0_ne)
    · have hmem_i : i ∈ NZ := by simp [NZ, hi]
      have hle := hi0max i hmem_i
      have hneval := hsep_levels i i0 hii0 hi hi0_ne
      exact lt_of_le_of_ne hle hneval
  have hnorm_eval : ‖MvPolynomial.eval₂ ι δB P‖ =
      ‖S i0 * (δB 0) ^ (i0 : ℕ)‖ := by
    rw [heval_eq, ← Fin.sum_univ_eq_sum_range]
    have hsumfun : (∑ i : Fin (D + 1), MvPolynomial.eval₂ ι δs (Q.coeff (i : ℕ)) *
        (δB 0) ^ (i : ℕ)) =
        ∑ i : Fin (D + 1), S i * (δB 0) ^ (i : ℕ) := rfl
    rw [hsumfun]
    exact a2b_norm_sum_eq_of_unique_max (s := Finset.univ)
      (f := fun i : Fin (D + 1) => S i * (δB 0) ^ (i : ℕ)) (i0 := i0)
      hi0_univ hstrict hterm_pos
  have hi0_norm : ‖S i0 * (δB 0) ^ (i0 : ℕ)‖ =
      ‖G.θ‖ ^ ((i0 : ℝ) / (B : ℝ)) * gaussNormMv (Q.coeff (i0 : ℕ)) := by
    rw [hterm_norm i0, hQcoeff_norm i0]
  have hlow : gaussNormMv P ≤ ‖S i0 * (δB 0) ^ (i0 : ℕ)‖ := by
    rw [hi0_norm, hgn_eq]
    refine (Finset.sup'_le_iff hQsupp _).mpr ?_
    intro i hi
    have hQi : Q.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hi_lt : i < D + 1 := by
      have := hdegQ_supp i hi
      omega
    let iF : Fin (D + 1) := ⟨i, hi_lt⟩
    have hSi : S iF ≠ 0 := (hS_iff iF).mpr (by simpa [iF] using hQi)
    have hmem_i : iF ∈ NZ := by simp [NZ, hSi]
    have hle := hi0max iF hmem_i
    have hlevel_i : 1 ≤ ‖G.θ‖ ^ ((i : ℝ) / (B : ℝ)) :=
      Real.one_le_rpow (le_of_lt hq1) (by positivity)
    have hterm_i : ‖G.θ‖ ^ ((i : ℝ) / (B : ℝ)) * ‖S iF‖ =
        ‖G.θ‖ ^ ((i : ℝ) / (B : ℝ)) * gaussNormMv (Q.coeff i) := by
      rw [hQcoeff_norm iF]
    calc gaussNormMv (Q.coeff i) ≤ ‖G.θ‖ ^ ((i : ℝ) / (B : ℝ)) * gaussNormMv (Q.coeff i) := by
          simpa using mul_le_mul_of_nonneg_right hlevel_i (gaussNormMv_nonneg _)
      _ = ‖G.θ‖ ^ ((i : ℝ) / (B : ℝ)) * ‖S iF‖ := hterm_i.symm
      _ = ‖S iF * (δB 0) ^ (i : ℕ)‖ := by rw [hterm_norm iF]
      _ ≤ ‖S i0 * (δB 0) ^ (i0 : ℕ)‖ := by
          rw [hterm_norm iF, hterm_norm i0]
          exact hle
      _ = ‖G.θ‖ ^ ((i0 : ℝ) / (B : ℝ)) * gaussNormMv (Q.coeff (i0 : ℕ)) := hi0_norm
  have hi0_supp : (i0 : ℕ) ∈ Q.support := by
    rw [Polynomial.mem_support_iff]
    exact (hS_iff i0).mp hi0_ne
  have hcoeff_le : gaussNormMv (Q.coeff (i0 : ℕ)) ≤ gaussNormMv P := by
    rw [hgn_eq]
    exact Finset.le_sup' (fun i => gaussNormMv (Q.coeff i)) hi0_supp
  have hi0_le_D : (i0 : ℕ) ≤ D := Nat.lt_succ_iff.mp i0.2
  have hlevel_le : ‖G.θ‖ ^ ((i0 : ℝ) / (B : ℝ)) ≤ ‖G.θ‖ ^ ((D : ℝ) / (B : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hq1.le
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi0_le_D) (by positivity)
  constructor
  · calc gaussNormMv P ≤ ‖S i0 * (δB 0) ^ (i0 : ℕ)‖ := hlow
      _ = ‖MvPolynomial.eval₂ ι δB P‖ := hnorm_eval.symm
  · calc ‖MvPolynomial.eval₂ ι δB P‖ = ‖S i0 * (δB 0) ^ (i0 : ℕ)‖ := hnorm_eval
      _ = ‖G.θ‖ ^ ((i0 : ℝ) / (B : ℝ)) * gaussNormMv (Q.coeff (i0 : ℕ)) := hi0_norm
      _ ≤ ‖G.θ‖ ^ ((D : ℝ) / (B : ℝ)) * gaussNormMv P := by
          exact mul_le_mul hlevel_le hcoeff_le (gaussNormMv_nonneg _)
            (le_of_lt (Real.rpow_pos_of_pos hqpos _))

end GaussField

end DenisAxSchanuel
