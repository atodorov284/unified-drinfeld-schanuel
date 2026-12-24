module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCMain
public import UnifiedDrinfeldSchanuel.Consequences.PeriodGalois

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase E: split of PE-S3 (`gPeriod_ge_single`)

Preprint §`sec:consequences`, line 1369: "the period assertion of Proposition `columns` gives
`g = n_λ ∑_j dim_{E_λ} C_{λj}` by using an adapted basis". Only `≥` is needed. Split:

* PE-S3a (M) `exists_adapted_periods`: an `E_λ`-independent list of rational periods `ω_k ∈ C_{λ,len_k}`
  (`len_k ≥ 1`) with `∑_k len_k = ∑_j dim C_{λj}` (basis adapted to the filtration
  `C_{λ1} ⊇ C_{λ2} ⊇ ⋯`). Pure linear algebra. Proved (opus-e5).
* PE-S3b (L, open) `periods_obs_algIndep`: for one module with separable endomorphism field, the
  `r ∑_k len_k` column observations of an `E`-independent list of rational periods are
  algebraically independent over `k` (period assertion of Proposition `columns` plus the
  constant case of `thm:transfer`). Carries `H_Pink`, `H_Tate`. Proved (opus-pf) from
  `periods_cols_algIndep` by `theoremA_arithmetic_proof` for the family of the periods with
  `𝔭 = ker(constantCoeff)` (so `S = K`, `h = 0`), then `obsConst_isAlgebraic_cols` (eq. `tel`,
  torsion endpoints) to exchange all observations for the columns.
* PE-S3b1 (L, open) `periods_cols_algIndep`: the functional period assertion of Proposition
  `columns` (Taylor columns of `E`-independent rational periods are independent over `L(t)`).
* `gPeriod_ge_of_algIndep` (proved): independent elements of the period field bound `g` below.

The assembly `gPeriod_ge_single` is in `Consequences/Single.lean`.
-/

universe w

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Helper for PE-S3a: an antitone filtration is antitone on all pairs. -/
theorem filtration_antitone {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (C : ℕ → Submodule E V) (hanti : ∀ j, 1 ≤ j → C (j + 1) ≤ C j) :
    ∀ i j, 1 ≤ i → i ≤ j → C j ≤ C i := by
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (hanti j (by omega)).trans ih

/-- Helper for PE-S3a: top-down construction of an adapted basis. After `m` steps there is an
independent set `b` with lengths in `[B + 1 - m, B]`, `x ∈ C (len x)`, whose members of length
`≥ j` span `C j` for `B + 1 - m ≤ j ≤ B`. -/
theorem adapted_basis_step {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (C : ℕ → Submodule E V) (B : ℕ) (hanti : ∀ j, 1 ≤ j → C (j + 1) ≤ C j) :
    ∀ m ≤ B, ∃ (b : Set V) (len : V → ℕ), LinearIndepOn E id b ∧
      (∀ x ∈ b, B + 1 - m ≤ len x ∧ len x ≤ B ∧ x ∈ C (len x)) ∧
      ∀ j, B + 1 - m ≤ j → j ≤ B →
        (C j : Set V) ⊆ Submodule.span E {x | x ∈ b ∧ j ≤ len x} := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨∅, fun _ => 0, linearIndepOn_empty E id, fun x hx => absurd hx (Set.notMem_empty x),
      fun j hj hjB => absurd hjB (by omega)⟩
  | succ m ih =>
    intro hm
    obtain ⟨b, len, hli, hb, hspan⟩ := ih (by omega)
    set j0 := B - m with hj0
    have hbC : b ⊆ (C j0 : Set V) := fun x hx =>
      filtration_antitone C hanti j0 (len x) (by omega) (by have := (hb x hx).1; omega) (hb x hx).2.2
    obtain ⟨b', hb'C, hbb', hCb', hli'⟩ := exists_linearIndepOn_id_extension hli hbC
    let len' : V → ℕ := fun x => if x ∈ b then len x else j0
    refine ⟨b', len', hli', fun x hx => ?_, fun j hj hjB => ?_⟩
    · by_cases hxb : x ∈ b
      · simp only [len', if_pos hxb]
        obtain ⟨h1, h2, h3⟩ := hb x hxb
        exact ⟨by omega, h2, h3⟩
      · simp only [len', if_neg hxb]
        exact ⟨by omega, by omega, hb'C hx⟩
    · rcases Nat.lt_or_ge j0 j with hlt | hle
      · refine (hspan j (by omega) hjB).trans (Submodule.span_mono ?_)
        rintro x ⟨hx, hjx⟩
        refine ⟨hbb' hx, ?_⟩
        simp only [len', if_pos hx]
        exact hjx
      · have hj : j = j0 := by omega
        subst hj
        refine hCb'.trans (Submodule.span_mono fun x hx => ⟨hx, ?_⟩)
        by_cases hxb : x ∈ b
        · simp only [len', if_pos hxb]
          have := (hb x hxb).1
          omega
        · simp only [len', if_neg hxb]
          exact le_rfl

/-- Helper for PE-S3a: adapted basis of an antitone filtration `C 1 ⊇ C 2 ⊇ ⋯` with `C 1`
finite-dimensional: `∑_k len_k = ∑_{j=1}^B dim C j`. -/
theorem exists_adapted_basis {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (C : ℕ → Submodule E V) (B : ℕ) (hanti : ∀ j, 1 ≤ j → C (j + 1) ≤ C j)
    [FiniteDimensional E (C 1)] :
    ∃ (d : ℕ) (ω : Fin d → V) (len : Fin d → ℕ),
      (∀ k, 1 ≤ len k ∧ len k ≤ B ∧ ω k ∈ C (len k)) ∧ LinearIndependent E ω ∧
      ∑ k, len k = ∑ j ∈ Finset.Icc 1 B, Module.finrank E (C j) := by
  obtain ⟨b, len, hli, hb, hspan⟩ := adapted_basis_step C B hanti B le_rfl
  have hb1 : ∀ x ∈ b, x ∈ C 1 := fun x hx =>
    filtration_antitone C hanti 1 (len x) le_rfl (by have := (hb x hx).1; omega) (hb x hx).2.2
  have hfin : b.Finite := by
    let v : b → C 1 := fun x => ⟨x, hb1 x x.2⟩
    have : LinearIndependent E v := LinearIndependent.of_comp (C 1).subtype hli
    exact Set.finite_coe_iff.1 this.finite
  have : Fintype b := hfin.fintype
  -- dimensions of the levels
  have hdim : ∀ j ∈ Finset.Icc 1 B, Module.finrank E (C j) =
      (hfin.toFinset.filter fun x => j ≤ len x).card := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    set bj : Set V := {x | x ∈ b ∧ j ≤ len x}
    have hbj : Submodule.span E bj = C j := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro x ⟨hx, hjx⟩
        exact filtration_antitone C hanti j (len x) hj.1 hjx (hb x hx).2.2
      · exact hspan j (by omega) hj.2
    have hlij : LinearIndepOn E id bj := hli.mono (fun x hx => (show x ∈ b ∧ j ≤ len x from hx).1)
    have : Fintype bj := (hfin.subset (fun x (hx : x ∈ bj) => hx.1)).fintype
    rw [← hbj, finrank_span_set_eq_card hlij]
    congr 1
    ext x
    simp [bj]
  let σ := (Fintype.equivFin b).symm
  refine ⟨Fintype.card b, fun k => (σ k : V), fun k => len (σ k), fun k => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hb _ (σ k).2
    refine ⟨?_, h2, h3⟩
    show 1 ≤ len (σ k : V)
    omega
  · exact hli.comp σ σ.injective
  · rw [Finset.sum_congr rfl hdim]
    have h1 : ∑ k, len (σ k : V) = ∑ x ∈ hfin.toFinset, len x := by
      rw [Equiv.sum_comp σ (fun x : b => len x)]
      rw [← Finset.sum_coe_sort hfin.toFinset]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun x => by simp)) _ _ (fun _ => rfl)
    rw [h1]
    have h2 : ∀ x ∈ hfin.toFinset, len x = ∑ j ∈ Finset.Icc 1 B, if j ≤ len x then 1 else 0 := by
      intro x hx
      have := hb x (hfin.mem_toFinset.1 hx)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        mul_one]
      have : (Finset.Icc 1 B).filter (fun j => j ≤ len x) = Finset.Icc 1 (len x) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [this, Nat.card_Icc]
      omega
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]

/-- Helper for PE-S3a: the adapted basis pulled back along an injective linear map `g`, for the
filtration `C j = g⁻¹(W j) ∩ V` (so `g(C j) = W j ∩ g(V)`). -/
theorem exists_adapted_basis_comap {E V S : Type*} [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup S] [Module E S] (g : V →ₗ[E] S) (hg : Function.Injective g)
    (W : ℕ → Submodule E S) (U : Submodule E V) (hanti : ∀ j, 1 ≤ j → W (j + 1) ≤ W j)
    (hfin : ∀ j, FiniteDimensional E (W j)) (B : ℕ) :
    ∃ (d : ℕ) (ω : Fin d → V) (len : Fin d → ℕ),
      (∀ k, 1 ≤ len k ∧ ω k ∈ U ∧ g (ω k) ∈ W (len k)) ∧ LinearIndependent E ω ∧
      ∑ k, len k = ∑ j ∈ Finset.Icc 1 B, Module.finrank E ↥(W j ⊓ U.map g) := by
  let C : ℕ → Submodule E V := fun j => (W j).comap g ⊓ U
  have hantiC : ∀ j, 1 ≤ j → C (j + 1) ≤ C j := fun j hj =>
    inf_le_inf_right _ (Submodule.comap_mono (hanti j hj))
  have hfd : FiniteDimensional E (C 1) := by
    have := hfin 1
    let f : C 1 →ₗ[E] W 1 := (g.comp (C 1).subtype).codRestrict (W 1) (fun x => x.2.1)
    refine FiniteDimensional.of_injective f fun x y hxy => ?_
    have := congrArg Subtype.val hxy
    exact Subtype.ext (hg this)
  have hdim : ∀ j, Module.finrank E (C j) = Module.finrank E ↥(W j ⊓ U.map g) := by
    intro j
    have hmap : (C j).map g = W j ⊓ U.map g := by
      have hle : U.map g ≤ LinearMap.range g := LinearMap.map_le_range
      rw [Submodule.map_inf g hg, Submodule.map_comap_eq, inf_assoc,
        inf_eq_right.2 (le_trans inf_le_right hle)]
    rw [← hmap]
    exact (Submodule.equivMapOfInjective g hg (C j)).finrank_eq
  obtain ⟨d, ω, len, h, hli, hsum⟩ := exists_adapted_basis C B hantiC
  refine ⟨d, ω, len, fun k => ⟨(h k).1, (h k).2.2.2, (h k).2.2.1⟩, hli, ?_⟩
  rw [hsum]
  exact Finset.sum_congr rfl fun j _ => hdim j

/-- Helper: `W_{λj}` is finite-dimensional (spanned by finitely many `u_i`). -/
theorem ClassData.W_finiteDimensional {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N) (c : Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (lam : Fin cd.ℓ) (j : ℕ) :
    FiniteDimensional (endField (cd.ψ lam)) (cd.W c 𝔭 lam j) :=
  FiniteDimensional.span_of_finite _ ((Set.finite_range (cd.u c 𝔭)).subset
    (by rintro _ ⟨i, -, -, rfl⟩; exact ⟨i, rfl⟩))

/-- **PE-S3a (M). Adapted basis.** For each class there are `E_λ`-linearly independent rational
periods `ω_k ∈ C_{λ, len_k}` (`1 ≤ len_k`) with `∑_k len_k = ∑_{j ≥ 1} dim_{E_λ} (W_{λj} ∩ P_λ)`.
Route: `C_{λj} ≅ W_{λj} ⊓ P_λ` (`algebraMap K S` is injective and `E_λ`-linear, and `P_λ` is its
image of `span_{E_λ} Λ_{ψ_λ}`); the filtration is decreasing (`W_{λj}` decreases in `j`) and
vanishes for `j > max b`; start at the top level and extend a basis of `C_{λ,j+1}` to one of
`C_{λj}`, giving the new vectors length `j` (preprint, proof of Theorem `joint`). Then
`#{k : len_k ≥ j} = dim C_{λj}` and `∑_k len_k = ∑_j #{k : len_k ≥ j}`. -/
theorem exists_adapted_periods {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] {F : Family Fq K} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] (lam : Fin cd.ℓ) :
    ∃ (d : ℕ) (ω : Fin d → K) (len : Fin d → ℕ),
      (∀ k, 1 ≤ len k ∧ ω k ∈ cd.periodConsts c 𝔭 lam (len k)) ∧
      LinearIndependent (endField (cd.ψ lam)) ω ∧
      ∑ k, len k = ∑ j ∈ Finset.Icc 1 (Finset.univ.sup cd.b),
        Module.finrank (endField (cd.ψ lam)) ↥(cd.W c 𝔭 lam j ⊓ cd.periodSpace 𝔭 lam) := by
  let g : K →ₗ[endField (cd.ψ lam)] F.S 𝔭 :=
    (IsScalarTower.toAlgHom (endField (cd.ψ lam)) K (F.S 𝔭)).toLinearMap
  have hP : cd.periodSpace 𝔭 lam =
      (Submodule.span (endField (cd.ψ lam)) (cd.ψ lam).kerExp).map g := by
    rw [Submodule.map_span]
    rfl
  obtain ⟨d, ω, len, h, hli, hsum⟩ := exists_adapted_basis_comap g
    (algebraMap K (F.S 𝔭)).injective (fun j => cd.W c 𝔭 lam j)
    (Submodule.span (endField (cd.ψ lam)) (cd.ψ lam).kerExp)
    (fun j _ => Submodule.span_mono
      (by rintro _ ⟨i, h1, h2, rfl⟩; exact ⟨i, h1, by omega, rfl⟩))
    (fun j => cd.W_finiteDimensional c 𝔭 lam j) (Finset.univ.sup cd.b)
  refine ⟨d, ω, len, fun k => ⟨(h k).1, (h k).2.1, (h k).2.2⟩, hli, ?_⟩
  rw [hsum, hP]

/-! ### Split of PE-S3b1 (opus-s3b)

The period assertion is *not* formalized in Phase C: `columns_core` / `translate_core` treat the
translation part (division towers above non-torsion points, with all Tate columns adjoined to the
base field), and `exists_tateTowers_ratPer_arith` only gives algebraicity of rational-period
columns over the Tate columns. The linear part (Zariski density of the Taylor expansions of the
Galois matrices `ρ_ψ(σ)` in the commutant of `End(ψ)`) is new. Split:

* PE-S3b1-G (L) `period_galois_core`: over `Ω = AlgebraicClosure K₀`, Tate towers `y_k` that are
  independent over `End(ψ) ⊗ 𝔽_q⟦T⟧` have algebraically independent column series over `Ω(t)`.
* PE-S3b1-I (M, proved) `lattice_towers_indep`: towers of `E`-independent actual periods are independent
  over `End(ψ) ⊗ 𝔽_q⟦T⟧` (`T`-adic completion of an injective map of free `A`-modules).
* PE-S3b1-D (M, proved) `periods_cols_algIndep_lattice`: descent from `K` to a finitely generated `K₀`
  (`descent_data_rel`) and transport through `algebraicClosure K₀ K → Ω`, then S3b1-G, S3b1-I.
* PE-S3b1-S (M, proved) `periods_cols_algIndep_K`: rational periods reduce to actual ones (multiply
  by `a_k ∈ A ∖ 0`, `exists_poly_mul_mem_kerExp_rp`; `a(t) f_ω = f_{aω} - P(t)`,
  `tower_polyRel_rp`, so both column families are algebraic over each other, `HasIndep`).
* `periods_cols_algIndep` (proved here from S3b1-S): `colsL_constArg` and
  `algebraicIndependent_laurent_extend`. -/

/-- **PE-S3b1-G (L). Galois core of the period assertion** (preprint §`sec:galois`, last
paragraph of the proof of Proposition `columns`). Over `Ω = AlgebraicClosure K₀` (`K₀` finitely
generated, all geometric endomorphisms of `ψ` defined over `K₀`), let `y_k` be Tate towers that
are independent over `End(ψ) ⊗ 𝔽_q⟦T⟧`: a relation `∑_k ∑_i f_{ki} · e_{ki}(y_k) = 0` forces every
coefficient `∑_i f_{ki} e_{ki}` to act as `0` on `T_T ψ`. Then the column series of the `y_k`
(any lengths) are algebraically independent over `Ω(t)`.
Route: write `y_k = ∑_j C_{jk} ω_j` in a Tate basis (`exists_tateBasis`, `tate_repr`), so the
columns are `J(U)·J(C)` (`twistSer_tateComb`); a relation `Φ` over `Ω(t)` is descended to a
finite extension `K₁` (as in `rtg_relation`, `relation_to_galois` with `nL = 0`); for `σ` fixing
`K₁`, `σ J(U) = J(U) J(ρ(σ))` (`rtg_galois_per`), so `Ψ(A) = Φ(t, J(U)·J(A)·J(C))` vanishes at
the Galois points; `H_Pink` (over `K₁`) gives all `1 + t^b B`, `B` in the `𝔽_q⟦T⟧`-commutant of
`End(ψ)` in `M_r(𝔽_q⟦T⟧)`; `taylor_density` and `zariski_extend` make `Ψ` vanish at
`J(1) + ∑ v_i J(B_i)` for all `v_i`; independence of the `y_k` over `E_T` makes `A ↦ A C` onto
`V_ψ^d` on the commutant, and its Taylor version is onto modulo `ε` hence onto; `J(U)` is
invertible (`moore_det_ne_zero`), so `Φ = 0` (`affine_subst_ne_zero`). No separability or
`H_Tate` is needed.
Suggested split (opus-s3b): (G-a, M) `relation_to_galois` with `nL = 0` and argument towers
`y_k = tateComb ω C_k`: a relation gives `K₁`, `l` and `Ψ` over `L̄((t))` in the linear Taylor
coordinates vanishing at `galPt σ` (σ fixing `K₁`) and nonzero at some `J(A)` with `A` in the
commutant (this is where `hind` enters: `A ↦ A C` is onto `V_ψ^d` on the commutant, and onto modulo
`ε` implies onto over the Taylor algebra). (G-b, M) for `A` in the `𝔽_q⟦T⟧`-commutant with
`A ≡ 1 mod T^b`, the tower map `tateComb ω α ↦ tateComb ω (A α)` is `IsTowerAut`, so `H_Pink`
(applied over `K₁`, transported along `AlgebraicClosure K₁ ≃ₐ[K₁] AlgebraicClosure K₀`) realizes it
by some `σ`, and `rhoG σ = A` (uniqueness of Tate coordinates); no Zariski closure or Hensel
lifting is needed for this linear statement. (G-c, S) `taylor_density` in the coordinates of an
`𝔽_q⟦T⟧`-basis of the commutant lattice plus `zariski_extend` turns (G-b) into vanishing at all
`J(1) + ∑ v_i J(B_i)`, contradicting (G-a). -/
theorem period_galois_core (hP : H_Pink.{w} Fq) (K₀ : Type w) [Field K₀]
    [Algebra (RatFunc Fq) K₀] (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (hHom : ∀ e : ℕ → AlgebraicClosure K₀,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    {d : ℕ} (y : Fin d → ℕ → AlgebraicClosure K₀)
    (hy : ∀ k, y k ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hind : ∀ (m : ℕ) (e : Fin d → Fin m → ℕ → K₀) (f : Fin d → Fin m → PowerSeries Fq),
      (∀ k i, IsMorphG ψ ψ (e k i)) →
      ∑ k, ∑ i, actPS (AlgebraicClosure K₀) ψ (f k i)
        (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e k i) (y k)) = 0 →
      ∀ k, ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ,
        ∑ i, actPS (AlgebraicClosure K₀) ψ (f k i)
          (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e k i) z) = 0)
    (len : Fin d → ℕ) :
    AlgebraicIndependent (RatFunc (AlgebraicClosure K₀))
      (fun p : (Σ k : Fin d, Fin (len k) × Fin ψ.r) =>
        (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
          (colSeq (Fintype.card Fq) (len p.1) ψ.r (y p.1) p.2) :
          LaurentSeries (AlgebraicClosure K₀))) :=
  PeriodGalois.period_galois_core_proof hP K₀ hfg ψ hs hHom y hy hind len

/-- Helper for PE-S3b1-I: the polynomial `f_{≤b}(θ)` of a truncated power series. -/
def truncTheta {K : Type*} [Field K] [Algebra (RatFunc Fq) K] (f : PowerSeries Fq) (b : ℕ) : K :=
  algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) (PowerSeries.trunc (b + 1) f))

/-- **PE-S3b1-I1 (S). Value of `∑_i f_i · e_i` at a torsion level.** If `z_b = e_ψ(u/θ^{b+1})`
then `(∑_i f_i · e_i(z))_b = e_ψ(c u/θ^{b+1})` with `c = ∑_i f_{i,≤b}(θ) dε_i`. Route:
`actPS` at level `b` is `∑_{j ≤ b} f_j ψ_T^j(·)` (only `z_b` enters, `mapPoly` is componentwise),
`e(e_ψ(x)) = e_ψ(dε x)` (`eval_expVal_finite`), `ψ_T^j e_ψ(x) = e_ψ(θ^j x)`, and `e_ψ` is additive
and `𝔽_q`-linear (`expVal_finsetSum_rp`, `expVal_fq_mul_rp`). -/
theorem actPS_mapPoly_expVal {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) {m : ℕ} (e : Fin m → ℕ → K)
    (he : ∀ i, IsMorphG ψ ψ (e i)) (f : Fin m → PowerSeries Fq) (z : ℕ → K) (b : ℕ) (u : K)
    (hz : z b = ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * u)) :
    (∑ i, actPS K ψ (f i) (mapPoly (Fq := Fq) K (e i) z)) b =
      ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * ((∑ i, truncTheta (f i) b * e i 0) * u)) := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  set θ := theta Fq K
  set τ : Fq → K := fun c => algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) with hτ
  have hTθ : ∀ x, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (ψ.expVal x) = ψ.expVal (θ * x) := by
    intro x
    rw [evalAdd_phiCoeffsG_eq_sum]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [eval_expVal_finite (isMorphG_phi ψ hs) (phiCoeffsG_support ψ) x]
    simp [DrinfeldData.phiCoeffsG, θ]
  have hit : ∀ j x, (fun y : K => evalAdd (Fintype.card Fq) ψ.phiCoeffsG y)^[j] (ψ.expVal x) =
      ψ.expVal (θ ^ j * x) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, hTθ, pow_succ]
      congr 1
      ring
  have hev : ∀ i x, evalAdd (Fintype.card Fq) (e i) (ψ.expVal x) = ψ.expVal (e i 0 * x) := by
    intro i x
    obtain ⟨-, -, ⟨N, hN⟩, -⟩ := he i
    rw [evalAdd_eq_sum hN]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    exact eval_expVal_finite (he i) hN x
  have htr : ∀ g : PowerSeries Fq, truncTheta (K := K) g b =
      ∑ j ∈ Finset.range (b + 1), τ (PowerSeries.coeff j g) * θ ^ j := by
    intro g
    simp only [truncTheta]
    rw [Polynomial.as_sum_range' (PowerSeries.trunc (b + 1) g) (b + 1)
      (PowerSeries.natDegree_trunc_lt g b)]
    simp only [map_sum, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hj)]
    rfl
  rw [Finset.sum_apply]
  have hterm : ∀ i, actPS K ψ (f i) (mapPoly (Fq := Fq) K (e i) z) b =
      ∑ j ∈ Finset.range (b + 1),
        ψ.expVal (τ (PowerSeries.coeff j (f i)) * (θ ^ j * (e i 0 * (θ⁻¹ ^ (b + 1) * u)))) := by
    intro i
    simp only [actPS, mapPoly, hz, hev, hit]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [expVal_fq_mul_rp ψ hs]
  simp only [hterm, ← expVal_finsetSum_rp ψ hs]
  congr 1
  simp only [htr, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **PE-S3b1-I2 (M, proved). Artin-Rees bound for independent periods.** For `E`-independent
periods `ω_k` there is `N` such that `∑_k c_k ω_k ∈ θ^{m+N} Λ` with `c_k ∈ R_ψ` forces
`c_k Λ ⊆ θ^m Λ`. Route: a `k`-linear left inverse `π` of the injective map `E^d → K`,
`c ↦ ∑ c_k ω_k`; the coordinates `π(λ_j)_k` of a lattice basis have denominators
`θ^i (θ^n - 1)` (`endField_eq_div`); with `P = ∏ (X^n - 1)` and `N = ∑ i` one gets
`P(θ) c_k ∈ θ^m R`, and `P` is coprime to `X^m` (`P(0) ≠ 0`), so `c_k ∈ θ^m R`;
`R Λ ⊆ Λ` (`endDiffs_mul_kerExp`). -/
theorem periods_artinRees {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (ψ : DrinfeldData Fq K) (hs : ψ.s = 1)
    {d : ℕ} (ω : Fin d → K) (hω : ∀ k, ω k ∈ ψ.kerExp)
    (hind : LinearIndependent (endField ψ) ω) :
    ∃ N : ℕ, ∀ (m : ℕ) (c : Fin d → K), (∀ k, c k ∈ endDiffSubring ψ hs) →
      (∃ v ∈ ψ.kerExp, ∑ k, c k * ω k = theta Fq K ^ (m + N) * v) →
      ∀ k, ∀ u ∈ ψ.kerExp, ∃ v ∈ ψ.kerExp, c k * u = theta Fq K ^ m * v := by
  classical
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  set k := RatFunc Fq
  set θ := theta Fq K with hθdef
  have hθ : θ ≠ 0 := theta_ne_zero_rsh
  set R := endDiffSubring ψ hs
  set E := endField ψ
  let ev : Polynomial Fq →+* K := (algebraMap k K).comp (algebraMap (Polynomial Fq) k)
  have hevX : ev Polynomial.X = θ := by
    rw [RingHom.comp_apply, RatFunc.algebraMap_X]; rfl
  have hevinj : Function.Injective ev :=
    (algebraMap k K).injective.comp (IsFractionRing.injective (Polynomial Fq) k)
  have hevR : ∀ p, ev p ∈ R := fun p => polyDiff_mem ψ hs p
  have hRE : ∀ x ∈ R, x ∈ E := fun x hx => IntermediateField.subset_adjoin _ _ hx
  -- the injective map `Ψ : E^d → K` and a left inverse
  let Ψ : (Fin d → E) →ₗ[k] K := ∑ kk, (LinearMap.mulRight k (ω kk)).comp
    ((E.val.toLinearMap).comp (LinearMap.proj kk))
  have hΨ : ∀ c : Fin d → E, Ψ c = ∑ kk, (c kk : K) * ω kk := by
    intro c
    simp [Ψ, LinearMap.sum_apply]
  have hker : LinearMap.ker Ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [hΨ] at hc
    funext kk
    exact Fintype.linearIndependent_iff.1 hind c (by simpa [Algebra.smul_def] using hc) kk
  obtain ⟨π, hπ⟩ := Ψ.exists_leftInverse_of_injective hker
  have hπΨ : ∀ c, π (Ψ c) = c := fun c => by
    simpa using congrArg (fun F => F c) hπ
  -- a lattice basis and the denominators of `π(λ_j)`
  obtain ⟨lam, -, hΛ⟩ := exists_basis_kerExp ψ hs
  have hden : ∀ j kk, ∃ n i : ℕ, ∃ dd ∈ R,
      ev (Polynomial.X ^ n - 1) * θ ^ i * ((π (lam j) kk : E) : K) = dd ∧
        (Polynomial.X ^ n - 1 : Polynomial Fq).eval 0 ≠ 0 := by
    intro j kk
    obtain ⟨dd, hdd, i, i', hii', hval⟩ := endField_eq_div hs (π (lam j) kk).2
    refine ⟨i' - i, i, dd, hdd, ?_, ?_⟩
    · have hpoly : (Polynomial.X ^ i' - Polynomial.X ^ i : Polynomial Fq) ≠ 0 := by
        intro h0
        have := congrArg (fun p : Polynomial Fq => p.coeff i') h0
        simp [Polynomial.coeff_X_pow, hii'.ne'] at this
      have hne : θ ^ i' - θ ^ i ≠ 0 := by
        intro h0
        apply hpoly
        apply hevinj
        rw [map_sub, map_pow, map_pow, hevX, map_zero, h0]
      have hfac : ev (Polynomial.X ^ (i' - i) - 1) * θ ^ i = θ ^ i' - θ ^ i := by
        rw [map_sub, map_pow, map_one, hevX, sub_mul, one_mul, ← pow_add,
          Nat.sub_add_cancel hii'.le]
      rw [hfac, hval]
      exact mul_div_cancel₀ dd hne
    · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        zero_pow (Nat.sub_pos_of_lt hii').ne']
      simp
  choose n i dd hdd hrel hev0 using hden
  let P : Polynomial Fq := ∏ j, ∏ kk, (Polynomial.X ^ n j kk - 1)
  let ν : ℕ := ∑ j, ∑ kk, i j kk
  have hH : ∀ j kk, θ ^ ν * ev P * ((π (lam j) kk : E) : K) ∈ R := by
    intro j kk
    obtain ⟨Q, hQ⟩ : (Polynomial.X ^ n j kk - 1 : Polynomial Fq) ∣ P :=
      dvd_trans (Finset.dvd_prod_of_mem (fun kk => (Polynomial.X ^ n j kk - 1 : Polynomial Fq))
        (Finset.mem_univ kk)) (Finset.dvd_prod_of_mem
          (fun j => ∏ kk, (Polynomial.X ^ n j kk - 1 : Polynomial Fq)) (Finset.mem_univ j))
    have hle : i j kk ≤ ν :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ kk)).trans
        (Finset.single_le_sum (f := fun j => ∑ kk, i j kk) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j))
    have : θ ^ ν * ev P * ((π (lam j) kk : E) : K) =
        θ ^ (ν - i j kk) * ev Q * dd j kk := by
      rw [← hrel j kk, hQ, map_mul, ← Nat.sub_add_cancel hle, pow_add, Nat.add_sub_cancel]
      ring
    rw [this]
    refine mul_mem (mul_mem (pow_mem ?_ _) (hevR Q)) (hdd j kk)
    rw [← hevX]; exact hevR _
  have hP0 : P.eval 0 ≠ 0 := by
    simp only [P, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun kk _ => hev0 j kk
  refine ⟨ν, fun m c hc hsum kk u hu => ?_⟩
  obtain ⟨v, hv, hsum⟩ := hsum
  rw [hΛ] at hv
  obtain ⟨p, rfl⟩ := hv
  let cE : Fin d → E := fun kk => ⟨c kk, hRE _ (hc kk)⟩
  have hsmul : ∀ (a : k) (x : K), a • x = algebraMap k K a * x := fun a x => Algebra.smul_def a x
  have hevX' : algebraMap k K (algebraMap (Polynomial Fq) k Polynomial.X) = θ := hevX
  have hΨc : Ψ cE = algebraMap (Polynomial Fq) k (Polynomial.X ^ (m + ν)) • ∑ j,
      (algebraMap (Polynomial Fq) k (p j)) • lam j := by
    rw [hΨ]
    simp only [cE, hsmul, Finset.mul_sum]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, hevX']
    ring
  have hc_eq : c kk = θ ^ (m + ν) * ∑ j, ev (p j) * ((π (lam j) kk : E) : K) := by
    have h1 := congrArg (fun F => ((F kk : E) : K)) (hπΨ cE)
    simp only [cE] at h1
    rw [← h1, hΨc, map_smul, map_sum]
    simp only [map_smul, Pi.smul_apply, Finset.sum_apply, IntermediateField.coe_sum,
      IntermediateField.coe_smul, hsmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ev, RingHom.comp_apply, map_pow, hevX', ← hθdef]
    rw [← hsmul, map_smul, Pi.smul_apply, IntermediateField.coe_smul, hsmul]
  set r0 : K := ∑ j, ev (p j) * (θ ^ ν * ev P * ((π (lam j) kk : E) : K)) with hr0
  have hr0R : r0 ∈ R := sum_mem fun j _ => mul_mem (hevR _) (hH j kk)
  have hPc : ev P * c kk = θ ^ m * r0 := by
    rw [hc_eq, hr0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  have hcop : IsCoprime P (Polynomial.X ^ m) := by
    have h1 : IsCoprime (Polynomial.X : Polynomial Fq) P := by
      rw [Polynomial.irreducible_X.coprime_iff_not_dvd, Polynomial.X_dvd_iff,
        Polynomial.coeff_zero_eq_eval_zero]
      exact hP0
    exact h1.symm.pow_right
  obtain ⟨B, B', hBB⟩ := hcop
  have hone : ev B * ev P + ev B' * θ ^ m = 1 := by
    rw [← hevX, ← map_pow, ← map_mul, ← map_mul, ← map_add, hBB, map_one]
  set r' : K := ev B * r0 + ev B' * c kk
  have hr'R : r' ∈ R := add_mem (mul_mem (hevR B) hr0R) (mul_mem (hevR B') (hc kk))
  have hck : c kk = θ ^ m * r' := by
    calc c kk = (ev B * ev P + ev B' * θ ^ m) * c kk := by rw [hone, one_mul]
      _ = ev B * (ev P * c kk) + θ ^ m * (ev B' * c kk) := by ring
      _ = θ ^ m * r' := by rw [hPc]; ring
  refine ⟨r' * u, endDiffs_mul_kerExp hr'R hu, ?_⟩
  rw [hck, mul_assoc]

/-- **PE-S3b1-I3 (S). Levels of Tate towers are torsion values of lattice points.** Route:
`expVal_surjective`; `ψ_T^{b+1}(z_b) = 0` and `ψ_T e_ψ(x) = e_ψ(θ x)`. -/
theorem tateTower_level_expVal {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) {z : ℕ → K}
    (hz : z ∈ TateTower K ψ) (b : ℕ) :
    ∃ u ∈ ψ.kerExp, z b = ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * u) := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  set θ := theta Fq K
  have hθ : θ ≠ 0 := theta_ne_zero_rsh
  have hTθ : ∀ u, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (ψ.expVal u) = ψ.expVal (θ * u) := by
    intro u
    rw [evalAdd_phiCoeffsG_eq_sum]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [eval_expVal_finite (isMorphG_phi ψ hs) (phiCoeffsG_support ψ) u]
    simp [DrinfeldData.phiCoeffsG, θ]
  have key : ∀ b v, z b = ψ.expVal v → ψ.expVal (θ ^ (b + 1) * v) = 0 := by
    intro b
    induction b with
    | zero =>
      intro v hv
      rw [zero_add, pow_one, ← hTθ, ← hv]
      exact hz.1
    | succ b ih =>
      intro v hv
      have h1 : z b = ψ.expVal (θ * v) := by rw [← hz.2 b, hv, hTθ]
      have := ih _ h1
      rw [← this]
      congr 1
      ring
  obtain ⟨v, hv⟩ := expVal_surjective ψ (z b)
  refine ⟨θ ^ (b + 1) * v, key b v hv.symm, ?_⟩
  rw [← hv, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hθ), one_mul]

/-- **PE-S3b1-I4 (S).** `f_{≤B}(θ) - f_{≤b}(θ) ∈ θ^{b+1} A` for `b ≤ B`. -/
theorem truncTheta_sub {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) (f : PowerSeries Fq) {b B : ℕ}
    (hbB : b ≤ B) :
    ∃ r ∈ endDiffSubring ψ hs, truncTheta f B - truncTheta f b = theta Fq K ^ (b + 1) * r := by
  have hdvd : (Polynomial.X : Polynomial Fq) ^ (b + 1) ∣
      PowerSeries.trunc (B + 1) f - PowerSeries.trunc (b + 1) f := by
    rw [Polynomial.X_pow_dvd_iff]
    intro m hm
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
      if_pos (by omega), if_pos hm, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨_, polyDiff_mem ψ hs Q, ?_⟩
  simp only [truncTheta]
  rw [← map_sub, ← map_sub, hQ, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
  rfl

/-- **PE-S3b1-I (M). Towers of independent periods are independent over `End(ψ) ⊗ 𝔽_q⟦T⟧`.**
For `E`-linearly independent actual periods `ω_k ∈ Λ_ψ`, the Tate towers
`y_k = (e_ψ(ω_k/θ^{b+1}))_b` satisfy the hypothesis `hind` of `period_galois_core` (with
endomorphisms over `K`). Route: `(f · y_ω)_b = e_ψ(f_{≤b}(θ) ω / θ^{b+1})` (`actPS_eq_sum_range`)
and `e(y_ω) = y_{dε · ω}` (`eval_expVal_finite`), so a relation says
`Φ(c_b) = ∑_k c_{k,b} ω_k ∈ θ^{b+1} Λ` with `c_{k,b} = ∑_i f_{ki,≤b}(θ) dε_{ki} ∈ R_ψ`; `Φ` is an
injective map of finitely generated free `A`-modules (`E`-independence), so its `T`-adic
completion is injective (`𝔽_q⟦T⟧` is flat over `A`) and the limit coefficient vanishes in
`R ⊗ 𝔽_q⟦T⟧`, which acts faithfully on `T_T ψ`. -/
theorem lattice_towers_indep {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (ψ : DrinfeldData Fq K) (hs : ψ.s = 1)
    {d : ℕ} (ω : Fin d → K) (hω : ∀ k, ω k ∈ ψ.kerExp)
    (hind : LinearIndependent (endField ψ) ω)
    (m : ℕ) (e : Fin d → Fin m → ℕ → K) (f : Fin d → Fin m → PowerSeries Fq)
    (he : ∀ k i, IsMorphG ψ ψ (e k i))
    (hrel : ∑ k, ∑ i, actPS K ψ (f k i)
      (mapPoly (Fq := Fq) K (e k i) (fun b => ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * ω k))) = 0) :
    ∀ k, ∀ z ∈ TateTower K ψ, ∑ i, actPS K ψ (f k i) (mapPoly (Fq := Fq) K (e k i) z) = 0 := by
  classical
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  set θ := theta Fq K with hθdef
  have hθ : θ ≠ 0 := theta_ne_zero_rsh
  set R := endDiffSubring ψ hs
  have hRΛ : ∀ r ∈ R, ∀ u ∈ ψ.kerExp, r * u ∈ ψ.kerExp := fun r hr u hu =>
    endDiffs_mul_kerExp hr hu
  have hΛsub : ∀ u ∈ ψ.kerExp, ∀ v ∈ ψ.kerExp, u - v ∈ ψ.kerExp := by
    intro u hu v hv
    have h1 := hRΛ (-1) (neg_mem (one_mem R)) v hv
    rw [sub_eq_add_neg, show -v = -1 * v by ring]
    exact add_mem_kerExp_rp ψ hs hu h1
  have he0 : ∀ k i, e k i 0 ∈ R := fun k i => ⟨e k i, he k i, rfl⟩
  have htr : ∀ g b, truncTheta (K := K) g b ∈ R := fun g b => polyDiff_mem ψ hs _
  let C : Fin d → ℕ → K := fun k b => ∑ i, truncTheta (f k i) b * e k i 0
  have hCR : ∀ k b, C k b ∈ R := fun k b =>
    sum_mem fun i _ => mul_mem (htr _ _) (he0 k i)
  -- Step A: the relation at level `B`
  have hA : ∀ B, ∃ v ∈ ψ.kerExp, ∑ k, C k B * ω k = θ ^ (B + 1) * v := by
    intro B
    have h := congrFun hrel B
    simp only [Finset.sum_apply, Pi.zero_apply] at h
    have h2 : ∀ k, (∑ i, actPS K ψ (f k i) (mapPoly (Fq := Fq) K (e k i)
        (fun b => ψ.expVal (θ⁻¹ ^ (b + 1) * ω k)))) B =
          ψ.expVal (θ⁻¹ ^ (B + 1) * (C k B * ω k)) := fun k =>
      actPS_mapPoly_expVal ψ hs (e k) (he k) (f k) _ B (ω k) rfl
    simp only [← Finset.sum_apply, h2] at h
    rw [← expVal_finsetSum_rp ψ hs, ← Finset.mul_sum] at h
    refine ⟨_, h, ?_⟩
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hθ), one_mul]
  obtain ⟨N, hN⟩ := periods_artinRees ψ hs ω hω hind
  intro k z hz
  funext b
  obtain ⟨u, hu, hzb⟩ := tateTower_level_expVal ψ hs hz b
  rw [actPS_mapPoly_expVal ψ hs (e k) (he k) (f k) z b u hzb]
  -- Step B: Artin-Rees at level `B = b + N`
  obtain ⟨v, hv, hCv⟩ := hN (b + 1) (fun k => C k (b + N)) (fun k => hCR k _)
    (by obtain ⟨v, hv, h⟩ := hA (b + N); exact ⟨v, hv, by rw [h, hθdef]; ring⟩) k u hu
  -- Step C: compare levels `b` and `B`
  have hdiff : ∃ r ∈ R, C k (b + N) - C k b = θ ^ (b + 1) * r := by
    choose r hr hrdef using fun i => truncTheta_sub ψ hs (f k i) (Nat.le_add_right b N)
    refine ⟨∑ i, r i * e k i 0, sum_mem fun i _ => mul_mem (hr i) (he0 k i), ?_⟩
    simp only [C, ← Finset.sum_sub_distrib, ← sub_mul, hrdef, Finset.mul_sum, mul_assoc]
    rfl
  obtain ⟨r, hr, hrdef⟩ := hdiff
  have hCb : C k b * u = θ ^ (b + 1) * (v - r * u) := by
    have : C k b = C k (b + N) - θ ^ (b + 1) * r := by rw [← hrdef]; ring
    rw [this, sub_mul, hCv]
    ring
  show ψ.expVal (θ⁻¹ ^ (b + 1) * (C k b * u)) = 0
  rw [hCb, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hθ), one_mul]
  exact hΛsub v hv _ (hRΛ r hr u hu)

/-- Helper for PE-S3b1-D: ring homomorphisms compatible with the coefficients commute with
`actPS`. -/
theorem actPS_ringHom {K₁ K₂ E₁ E₂ : Type*} [Field K₁] [Field K₂] [Algebra (RatFunc Fq) K₁]
    [Algebra (RatFunc Fq) K₂] [Field E₁] [Field E₂] [Algebra K₁ E₁] [Algebra K₂ E₂]
    [Algebra (RatFunc Fq) E₁] [Algebra (RatFunc Fq) E₂]
    (ψ₁ : DrinfeldData Fq K₁) (ψ₂ : DrinfeldData Fq K₂) (g : E₁ →+* E₂)
    (hphi : ∀ i, g (algebraMap K₁ E₁ (ψ₁.phiCoeffsG i)) = algebraMap K₂ E₂ (ψ₂.phiCoeffsG i))
    (hk : ∀ c : RatFunc Fq, g (algebraMap (RatFunc Fq) E₁ c) = algebraMap (RatFunc Fq) E₂ c)
    (α : PowerSeries Fq) (y : ℕ → E₁) (b : ℕ) :
    g (actPS E₁ ψ₁ α y b) = actPS E₂ ψ₂ α (fun b => g (y b)) b := by
  have hsc : Function.Semiconj g (fun z => evalAdd (Fintype.card Fq) ψ₁.phiCoeffsG z)
      (fun z => evalAdd (Fintype.card Fq) ψ₂.phiCoeffsG z) := fun z =>
    evalAdd_ringHom g _ _ _ hphi z
  simp only [actPS, map_sum, map_mul, hk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hsc.iterate_right j) (y b)]

/-- Helper for PE-S3b1-D: a morphism over a subfield maps to a morphism over the big field. -/
theorem isMorphG_descendTo_map {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (ψ : DrinfeldData Fq C) (K₀ : IntermediateField (RatFunc Fq) C)
    (hκ : ∀ j, algebraMap C C (ψ.κ j) ∈ K₀) {e : ℕ → K₀}
    (he : IsMorphG (ψ.descendTo K₀ hκ) (ψ.descendTo K₀ hκ) e) :
    IsMorphG ψ ψ (fun i => (e i : C)) := by
  obtain ⟨h1, h2, ⟨N, hN⟩, hc⟩ := he
  have hφ : ∀ j, (((ψ.descendTo K₀ hκ).phiCoeffsG j : K₀) : C) = ψ.phiCoeffsG j := fun j =>
    DrinfeldData.descendTo_phiCoeffsG ψ K₀ hκ j
  refine ⟨h1, h2, ⟨N, fun i hi => by simp [hN i hi]⟩, ?_⟩
  funext n
  have := congrArg (fun z : K₀ => (z : C)) (congrFun hc n)
  have e1 := addCompG_ringHom K₀.val.toRingHom (Fintype.card Fq) e
    (ψ.descendTo K₀ hκ).phiCoeffsG n
  have e2 := addCompG_ringHom K₀.val.toRingHom (Fintype.card Fq)
    (ψ.descendTo K₀ hκ).phiCoeffsG e n
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1 e2
  simp only [IntermediateField.coe_val] at e1 e2
  simp only [hφ] at e1 e2
  rw [e1, e2]
  exact this

/-- **PE-S3b1-D (M). Period assertion over `K(t)` for actual periods.** Route:
`descent_data_rel` (`ℓ = 1`, `nL = 0`, `L = K`) gives a finitely generated `K₀ ⊆ K` carrying `ψ`
with all geometric endomorphisms; the towers `e_ψ(ω_k/θ^{b+1})` are torsion, so lie in
`algebraicClosure K₀ K`, which embeds in `Ω = AlgebraicClosure K₀` (as in
`columns_descent_generic`); `lattice_towers_indep` transported along the embedding gives `hind`;
`period_galois_core` gives independence over `Ω(t)`, and `algebraicIndependent_laurent_map_iff`
moves it to `K(t)`. The columns are `colSeq` of the towers (`hasseT_Gcol_eq_colSeq`). -/
theorem periods_cols_algIndep_lattice {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (hP : H_Pink.{w} Fq) (ψ : DrinfeldData Fq K) (hs : ψ.s = 1)
    (hsep : Algebra.IsSeparable (RatFunc Fq) (endField ψ))
    {d : ℕ} (ω : Fin d → K) (len : Fin d → ℕ) (hω : ∀ k, ω k ∈ ψ.kerExp)
    (hind : LinearIndependent (endField ψ) ω) :
    AlgebraicIndependent (RatFunc K) (fun p : (Σ k : Fin d, Fin (len k) × Fin ψ.r) =>
      (HahnSeries.ofPowerSeries ℤ K (hasseT p.2.1.1 (ψ.Gcol (ω p.1) p.2.2)) : LaurentSeries K)) := by
  classical
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  set q := Fintype.card Fq
  have hQ : ψ.Q0 = q := by rw [DrinfeldData.Q0, hs, pow_one]
  -- descent to a finitely generated field of definition
  obtain ⟨K₀, hκ, -, hfg, hHom, -, -, -⟩ := descent_data_rel (C := K) (L := K)
    (fun _ : Fin 1 => ψ) (fun _ => hs) (fun _ => hsep)
    (fun lam lam' h => absurd (Subsingleton.elim lam lam') h) (fun _ => 0)
    (fun _ k => Fin.elim0 k) (fun _ _ _ _ k => Fin.elim0 k)
  set ψ₀ := ψ.descendTo K₀ (hκ 0)
  have hs₀ : ψ₀.s = 1 := hs
  have hφ : ∀ j, algebraMap K₀ K (ψ₀.phiCoeffsG j) = ψ.phiCoeffsG j := fun j =>
    DrinfeldData.descendTo_phiCoeffsG ψ K₀ (hκ 0) j
  have hev : ∀ z : K, evalAdd q ψ₀.phiCoeffsG z = evalAdd q ψ.phiCoeffsG z := fun z =>
    evalAdd_ringHom (RingHom.id K) q _ _ (fun i => by simp [hφ]) z
  -- the towers
  set θ := theta Fq K
  have hθ : θ ≠ 0 := theta_ne_zero_rsh
  have hTθ : ∀ u, evalAdd q ψ.phiCoeffsG (ψ.expVal u) = ψ.expVal (θ * u) := by
    intro u
    rw [evalAdd_phiCoeffsG_eq_sum]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [eval_expVal_finite (isMorphG_phi ψ hs) (phiCoeffsG_support ψ) u]
    simp [DrinfeldData.phiCoeffsG, θ]
  let y : Fin d → ℕ → K := fun k b => ψ.expVal (θ⁻¹ ^ (b + 1) * ω k)
  have hy0 : ∀ k, evalAdd q ψ.phiCoeffsG (y k 0) = 0 := by
    intro k
    show evalAdd q _ (ψ.expVal (θ⁻¹ ^ (0 + 1) * ω k)) = 0
    rw [hTθ, ← mul_assoc, zero_add, pow_one, mul_inv_cancel₀ hθ, one_mul]
    exact hω k
  have hy1 : ∀ k b, evalAdd q ψ.phiCoeffsG (y k (b + 1)) = y k b := by
    intro k b
    show evalAdd q _ (ψ.expVal (θ⁻¹ ^ (b + 1 + 1) * ω k)) = ψ.expVal (θ⁻¹ ^ (b + 1) * ω k)
    rw [hTθ, ← mul_assoc, pow_succ' _ (b + 1), ← mul_assoc, mul_inv_cancel₀ hθ, one_mul]
  have halg : ∀ k b, IsAlgebraic K₀ (y k b) := by
    intro k b
    induction b with
    | zero => exact isAlgebraic_of_evalAdd_phiCoeffsG ψ₀ (by rw [hev, hy0]; exact isAlgebraic_zero)
    | succ b ih => exact isAlgebraic_of_evalAdd_phiCoeffsG ψ₀ (by rw [hev, hy1]; exact ih)
  -- transport to `Ω = AlgebraicClosure K₀`
  set Ω := AlgebraicClosure K₀
  set A : IntermediateField K₀ K := algebraicClosure K₀ K
  have : Module.IsTorsionFree K₀ A := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree K₀ Ω := DivisionSemiring.to_moduleIsTorsionFree
  let eA : A ≃ₐ[K₀] Ω := IsAlgClosure.equiv K₀ A Ω
  let g : Ω →+* K := (A.val.comp eA.symm.toAlgHom).toRingHom
  have hginj : Function.Injective g := g.injective
  have hgK₀ : ∀ a : K₀, g (algebraMap K₀ Ω a) = algebraMap K₀ K a := fun a =>
    (A.val.comp eA.symm.toAlgHom).commutes a
  have hgk : ∀ c : RatFunc Fq, g (algebraMap (RatFunc Fq) Ω c) = algebraMap (RatFunc Fq) K c := by
    intro c
    rw [IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ Ω, hgK₀,
      ← IsScalarTower.algebraMap_apply]
  have hgev : ∀ z : Ω, g (evalAdd q ψ₀.phiCoeffsG z) = evalAdd q ψ.phiCoeffsG (g z) := fun z =>
    evalAdd_ringHom g q _ _ (fun i => by rw [hgK₀, hφ]; rfl) z
  let y' : Fin d → ℕ → Ω := fun k b => eA ⟨y k b, mem_algebraicClosure_iff.2 (halg k b)⟩
  have hgy : ∀ k b, g (y' k b) = y k b := fun k b => by
    simp [g, y']
  have hy' : ∀ k, y' k ∈ TateTower Ω ψ₀ := by
    intro k
    refine ⟨hginj ?_, fun b => hginj ?_⟩
    · rw [hgev, hgy, hy0, map_zero]
    · rw [hgev, hgy, hgy, hy1]
  have hcore := period_galois_core hP K₀ hfg ψ₀ hs₀ (hHom 0 0) y' hy' (by
    intro m e f he hrel k z hz
    let eK : Fin d → Fin m → ℕ → K := fun k i j => (e k i j : K)
    have heK : ∀ k i, IsMorphG ψ ψ (eK k i) := fun k i => isMorphG_descendTo_map ψ K₀ (hκ 0) (he k i)
    have hmap : ∀ (k : Fin d) (i : Fin m) (x : ℕ → Ω) (b : ℕ),
        g (actPS Ω ψ₀ (f k i) (mapPoly (Fq := Fq) Ω (e k i) x) b) =
          actPS K ψ (f k i) (mapPoly (Fq := Fq) K (eK k i) (fun b => g (x b))) b := by
      intro k i x b
      rw [actPS_ringHom ψ₀ ψ g (fun i => by rw [hgK₀, hφ]; rfl) hgk]
      congr 1
      funext b'
      exact evalAdd_ringHom g q _ _ (fun j => hgK₀ _) _
    have hrelK : ∑ k, ∑ i, actPS K ψ (f k i) (mapPoly (Fq := Fq) K (eK k i) (y k)) = 0 := by
      funext b
      have := congrArg (fun F => g (F b)) hrel
      simp only [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero] at this
      rw [Finset.sum_apply, Pi.zero_apply, ← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmap]
      congr 2
      funext b'
      exact (hgy k b').symm
    have hzK : (fun b => g (z b)) ∈ TateTower K ψ := by
      refine ⟨?_, fun b => ?_⟩
      · rw [← hgev, hz.1, map_zero]
      · rw [← hgev, hz.2 b]
    have h := lattice_towers_indep ψ hs ω hω hind m eK f heK hrelK k _ hzK
    funext b
    apply hginj
    have := congrFun h b
    simp only [Finset.sum_apply, Pi.zero_apply] at this ⊢
    rw [map_sum, map_zero, ← this]
    exact Finset.sum_congr rfl fun i _ => hmap k i z b) len
  -- back to `K(t)`
  let _ : Algebra Ω K := g.toAlgebra
  have hext := algebraicIndependent_laurent_extend (L := K)
    (fun p : (Σ k : Fin d, Fin (len k) × Fin ψ.r) => colSeq q (len p.1) ψ.r (y' p.1) p.2) hcore
  convert hext using 1
  funext ⟨k, a, j⟩
  congr 1
  rw [colSeq_map]
  ext b
  simp only [coeff_hasseT, DrinfeldData.Gcol, coeffPow, DrinfeldData.fSeries, PowerSeries.coeff_mk,
    colSeq, hQ]
  show _ = _ * (g (y' k (b + a))) ^ _
  rw [hgy]
  have h1 := addConst_funCoeff_rsh ψ hs (b + a) (ω k)
  exact congrArg (fun z => _ * z ^ _) h1

/-- Helper for PE-S3b1-S: bounded version of `isAlgebraic_hasseT_of_polyRel` (orders `≤ c₀`
of `h` need only the orders `≤ c₀` of the `g_i`). -/
theorem isAlgebraic_hasseT_of_polyRel_le {L : Type*} [Field L]
    (F : IntermediateField (RatFunc L) (LaurentSeries L)) {ι : Type*} [Fintype ι]
    (A : Polynomial L) (hA : A ≠ 0) (p : ι → Polynomial L) (P : Polynomial L)
    (g : ι → PowerSeries L) (h : PowerSeries L)
    (hrel : (A : PowerSeries L) * h = ∑ i, (p i : PowerSeries L) * g i + (P : PowerSeries L))
    (c₀ : ℕ) (hg : ∀ c ≤ c₀, ∀ i, IsAlgebraic F (HahnSeries.ofPowerSeries ℤ L (hasseT c (g i)))) :
    ∀ c ≤ c₀, IsAlgebraic F (HahnSeries.ofPowerSeries ℤ L (hasseT c h)) := by
  set E := algebraicClosure F (LaurentSeries L)
  set ι' := HahnSeries.ofPowerSeries ℤ L
  have hpoly : ∀ Q : Polynomial L, ι' (Q : PowerSeries L) ∈ E := by
    intro Q
    rw [RatFunc.coe_coe]
    exact mem_algebraicClosure_iff.2
      (isAlgebraic_algebraMap (⟨_, F.algebraMap_mem (Q : RatFunc L)⟩ : F))
  have hpolyD : ∀ u (Q : Polynomial L), ι' (hasseT u (Q : PowerSeries L)) ∈ E := by
    intro u Q
    rw [hasseT_coe_poly_rp]
    exact hpoly _
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro hc
  rw [← mem_algebraicClosure_iff]
  have hmul := congrArg (hasseT c) hrel
  rw [hasseT_mul, Finset.sum_range_succ', hasseT_add_rp, hasseT_finsetSum_rp] at hmul
  simp only [hasseT_mul, hasseT_zero_rp, Nat.sub_zero] at hmul
  have key := congrArg ι' (eq_sub_of_add_eq' hmul)
  have hAz : ι' (A : PowerSeries L) * ι' (hasseT c h) ∈ E := by
    rw [← map_mul, key, map_sub]
    refine sub_mem ?_ ?_
    · rw [map_add, map_sum]
      refine add_mem (sum_mem fun i _ => ?_) (hpolyD _ _)
      rw [map_sum]
      refine sum_mem fun u _ => ?_
      rw [map_mul]
      exact mul_mem (hpolyD _ _) (mem_algebraicClosure_iff.2 (hg _ (by omega) _))
    · rw [map_sum]
      refine sum_mem fun u hu => ?_
      rw [map_mul]
      have := Finset.mem_range.1 hu
      exact mul_mem (hpolyD _ _) (mem_algebraicClosure_iff.2 (ih _ (by omega) (by omega)))
  have hA0 : ι' (A : PowerSeries L) ≠ 0 := by
    intro h0
    apply hA
    have : (A : PowerSeries L) = 0 :=
      HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
    exact_mod_cast this
  have : ι' (hasseT c h) =
      (ι' (A : PowerSeries L))⁻¹ * (ι' (A : PowerSeries L) * ι' (hasseT c h)) := by
    rw [← mul_assoc, inv_mul_cancel₀ hA0, one_mul]
  rw [this]
  exact mul_mem (inv_mem (hpoly A)) hAz

/-- **PE-S3b1-S (M, proved). Period assertion over `K(t)` for rational periods.** Route: choose
`a_k ∈ A ∖ 0` with `ω'_k = a_k(θ) ω_k ∈ Λ_ψ` (`exists_poly_mul_mem_kerExp_rp`); `ω'` is still
`E`-independent (`LinearIndependent.units_smul`); `periods_cols_algIndep_lattice` for `ω'`; by
`tower_polyRel_rp` (`a_k(t) f_{ω_k} = f_{ω'_k} + P_k(t)`) and Leibniz
(`isAlgebraic_hasseT_of_polyRel_le`), each column entry of order `c` at `ω'_k` is algebraic over
`K(t)` adjoined the entries of order `≤ c` at `ω_k`; the families have the same size
(`HasIndep.of_isAlgebraic`). -/
theorem periods_cols_algIndep_K {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (hP : H_Pink.{w} Fq) (ψ : DrinfeldData Fq K) (hs : ψ.s = 1)
    (hsep : Algebra.IsSeparable (RatFunc Fq) (endField ψ))
    {d : ℕ} (ω : Fin d → K) (len : Fin d → ℕ)
    (hω : ∀ k, ω k ∈ Submodule.span (endField ψ) ψ.kerExp)
    (hind : LinearIndependent (endField ψ) ω) :
    AlgebraicIndependent (RatFunc K) (fun p : (Σ k : Fin d, Fin (len k) × Fin ψ.r) =>
      (HahnSeries.ofPowerSeries ℤ K (hasseT p.2.1.1 (ψ.Gcol (ω p.1) p.2.2)) : LaurentSeries K)) := by
  classical
  set q := Fintype.card Fq
  have hQ : ψ.Q0 = q := by rw [DrinfeldData.Q0, hs, pow_one]
  choose a ha0 hamem using fun k => exists_poly_mul_mem_kerExp_rp ψ hs (hω k)
  set c : Fin d → K := fun k => algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq)
    (a k)) with hc
  have hc0 : ∀ k, c k ≠ 0 := fun k => by
    simp only [hc, ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc Fq) K).injective]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2 (ha0 k)
  have hcE : ∀ k, c k ∈ endField ψ := fun k => IntermediateField.algebraMap_mem _ _
  let ω' : Fin d → K := fun k => c k * ω k
  have hind' : LinearIndependent (endField ψ) ω' := by
    let u : Fin d → (endField ψ)ˣ := fun k =>
      Units.mk0 ⟨c k, hcE k⟩ (fun h => hc0 k (congrArg Subtype.val h))
    have := hind.units_smul u
    convert this using 1
    funext k
    rfl
  have hlat := periods_cols_algIndep_lattice hP ψ hs hsep ω' len hamem hind'
  -- the columns at `ω'` are algebraic over the columns at `ω`
  set Z : (Σ k : Fin d, Fin (len k) × Fin ψ.r) → LaurentSeries K := fun p =>
    HahnSeries.ofPowerSeries ℤ K (hasseT p.2.1.1 (ψ.Gcol (ω p.1) p.2.2))
  set Y : (Σ k : Fin d, Fin (len k) × Fin ψ.r) → LaurentSeries K := fun p =>
    HahnSeries.ofPowerSeries ℤ K (hasseT p.2.1.1 (ψ.Gcol (ω' p.1) p.2.2))
  have hGcol : ∀ (x : K) (j : Fin ψ.r), ψ.Gcol x j = PowerSeries.mk
      (fun b => frobPowRP (Fq := Fq) K (j.1 + 1) (ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * x))) := by
    intro x j
    ext b
    simp only [DrinfeldData.Gcol, coeffPow, DrinfeldData.fSeries, PowerSeries.coeff_mk, hQ]
    have h1 := addConst_funCoeff_rsh ψ hs b x
    exact congrArg (fun z => z ^ (Fintype.card Fq ^ (j.1 + 1))) h1
  have hYZ : ∀ p, IsAlgebraic (IntermediateField.adjoin (RatFunc K) (Set.range Z)) (Y p) := by
    rintro ⟨k, ⟨c0, j⟩⟩
    set σ : K →+* K := frobPowRP (Fq := Fq) K (j.1 + 1)
    obtain ⟨P, hP'⟩ := tower_polyRel_rp ψ hs (fun _ : Unit => ω' k) (fun _ => hamem k)
      (a k) (fun _ => 1) (ω k)
      (by simp only [Finset.univ_unique, Finset.sum_singleton, map_one, one_mul]; rfl) σ
    have hG : ∀ x, PowerSeries.mk (fun b => σ (ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * x))) =
        ψ.Gcol x j := fun x => (hGcol x j).symm
    set τ : Fq →+* K := σ.comp ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq)))
    have hrel : ((1 : Polynomial K) : PowerSeries K) * PowerSeries.mk
          (fun b => σ (ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * ω' k))) =
        ∑ _i : Unit, (((a k).map τ : Polynomial K) : PowerSeries K) * PowerSeries.mk
          (fun b => σ (ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * ω k))) + ((-P : Polynomial K) :
            PowerSeries K) := by
      simp only [Finset.univ_unique, Finset.sum_singleton, Polynomial.coe_one, one_mul,
        Polynomial.coe_neg] at hP' ⊢
      rw [hP', Polynomial.map_one, Polynomial.coe_one, one_mul]
      ring
    have h := isAlgebraic_hasseT_of_polyRel_le _ 1 one_ne_zero (fun _ => (a k).map τ) (-P)
      (fun _ => PowerSeries.mk (fun b => σ (ψ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * ω k))))
      _ hrel c0.1 (fun c hc _ => by
        have hcl : c < len k := lt_of_le_of_lt hc c0.2
        have hmem : Z ⟨k, (⟨c, hcl⟩, j)⟩ ∈ IntermediateField.adjoin (RatFunc K) (Set.range Z) :=
          IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
        rw [hG]
        exact isAlgebraic_algebraMap (⟨Z ⟨k, (⟨c, hcl⟩, j)⟩, hmem⟩ :
          IntermediateField.adjoin (RatFunc K) (Set.range Z))) c0.1 le_rfl
    rw [hG] at h
    exact h
  have hY : HasIndep (RatFunc K) Y (Fintype.card (Σ k : Fin d, Fin (len k) × Fin ψ.r)) := by
    refine ⟨Finset.univ, Finset.card_univ, ?_⟩
    have h2 := hlat.comp (Subtype.val : ↥(Finset.univ : Finset (Σ k : Fin d, Fin (len k) × Fin ψ.r)) →
      (Σ k : Fin d, Fin (len k) × Fin ψ.r)) Subtype.val_injective
    exact h2
  have hZ := HasIndep.of_isAlgebraic Y Z hYZ hY
  obtain ⟨t, htcard, htind⟩ := hZ
  have ht : t = Finset.univ := Finset.eq_univ_of_card t htcard
  subst ht
  exact htind.comp (fun p => ⟨p, Finset.mem_univ p⟩) (fun p p' h => congrArg Subtype.val h)

/-- **PE-S3b1 (L). Period assertion of Proposition `columns` (functional).** For a module `ψ`
over `𝔽_q[T]` with separable endomorphism field `E` and `E`-linearly independent rational periods
`ω_k ∈ span_E Λ_ψ`, the functional Taylor columns `𝒢_{ψ,len_k}(ω_k + 0)` (`r ∑_k len_k` entries)
are algebraically independent over `L(t)`. Preprint, Proposition `columns`, second assertion
(main.tex l.1145) and the last paragraph of its proof: write actual periods in a lattice basis as
the columns of `C(t)`; the generating columns are `U_ψ C(t)` (torsion endpoints, shift identity);
the columns of `C` are part of an `E_T`-basis of `V_ψ`, so evaluation of `End_{E_T}(V_ψ)` on them
is onto, and open image (`H_Pink`) plus Taylor density (`taylor_density`) make the images of
`J(ρ_ψ) J(C)` Zariski dense; multiplication by the invertible `J(U_ψ)` keeps density and the
coefficient descent of `columns_descent_generic` rules out a relation. Rational periods reduce to
actual ones by Lemma `isog` (multiplication by `a ∈ A ∖ 0`). -/
theorem periods_cols_algIndep {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) (hsep : Algebra.IsSeparable (RatFunc Fq) (endField ψ))
    {d : ℕ} (ω : Fin d → K) (len : Fin d → ℕ)
    (hω : ∀ k, ω k ∈ Submodule.span (endField ψ) ψ.kerExp)
    (hind : LinearIndependent (endField ψ) ω)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] :
    AlgebraicIndependent (RatFunc (LL K n 𝔭)) (fun p : (Σ k : Fin d, Fin (len k) × Fin ψ.r) =>
      colsL arithEv1 𝔭 ψ (len p.1) (constArg (ω p.1)) p.2) := by
  have h := algebraicIndependent_laurent_extend (L := LL K n 𝔭)
    (fun p : (Σ k : Fin d, Fin (len k) × Fin ψ.r) => hasseT p.2.1.1 (ψ.Gcol (ω p.1) p.2.2))
    (periods_cols_algIndep_K hP ψ hs hsep ω len hω hind)
  convert h using 1
  funext p
  exact colsL_constArg 𝔭 ψ (len p.1) (ω p.1) p.2

/-- Helper for PE-S3b: modulo the maximal ideal `𝔪 = ker(constantCoeff)` the formal part of an
argument vanishes, so values are images of the constant parts. -/
theorem valAt_of_le_ker {K : Type*} [Field K] {n : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime]
    (h𝔭 : ∀ f : MvPowerSeries (Fin n) K, MvPowerSeries.constantCoeff f = 0 → f ∈ 𝔭)
    (ev1 : ℕ → (ℕ → K) → K → K) (Q : ℕ) (a : ℕ → K) (x : FormalArg K n) :
    valAt ev1 𝔭 Q a x = ιL 𝔭 (MvPowerSeries.C (ev1 Q a x.c)) := by
  have hmem : addSubst Q a x.f ∈ 𝔭 := by
    refine h𝔭 _ ?_
    show (∑ m ∈ Finset.range ((0 : Fin n →₀ ℕ).degree + 1),
      a m * MvPowerSeries.coeff 0 (x.f ^ (Q ^ m))) = 0
    simp [x.f_zero]
  simp only [valAt, ιL, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hmem, add_zero]
  congr 1

/-- **PE-S3b (L). Period assertion.** For a module `ψ` over `𝔽_q[T]` with separable endomorphism
field `E`, and `E`-linearly independent rational periods `ω_k ∈ span_E Λ_ψ` with lengths `len_k`,
the column observations `γ_{ψ,j+1,a}(ω_k)` (`a < len_k`, `j < r`), `r ∑_k len_k` numbers, are
algebraically independent over `k`. Route: scale to actual periods (`endField_eq_div`,
`endDiffs_mul_kerExp`; the observations change algebraically by Lemma `isog`); the period
assertion of Proposition `columns` (preprint line 1145: the Taylor columns of length `l` of an
`E`-independent list of actual periods are algebraically independent over `L(t)`, via open image
`H_Pink` and Taylor density) gives functional degree `r ∑_k len_k`; the constant case of
`thm:transfer` (endpoints `e_ψ(ω) = 0`, eq. `tel` recovers `ω`) transfers it to the evaluated
observations (preprint, first paragraph of the proof of Theorem `joint`). Consistency checks:
Carlitz (`r = 1`, `ω = π̃`): `π̃, π̃^{(1)}, …, π̃^{(l-1)}` (Maurischat); `l = 1`, full basis:
`r²/[E:k]` (Chang-Papanikolas); separable `E`, all `l`: Namoijam-Papanikolas. -/
theorem periods_obs_algIndep {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) (hsep : Algebra.IsSeparable (RatFunc Fq) (endField ψ))
    {d : ℕ} (ω : Fin d → K) (len : Fin d → ℕ)
    (hω : ∀ k, ω k ∈ Submodule.span (endField ψ) ψ.kerExp)
    (hind : LinearIndependent (endField ψ) ω) :
    AlgebraicIndependent (RatFunc Fq) (fun p : (Σ k : Fin d, Fin (len k) × Fin ψ.r) =>
      obsConst ψ (len p.1) (ω p.1) (Sum.inr (Sum.inr p.2))) := by
  classical
  set len' : Fin d → ℕ := fun k => max (len k) 1 with hlen'
  have hpos : ∀ k, 0 < len' k := fun k => lt_of_lt_of_le one_pos (le_max_right _ _)
  let F : Family Fq K := ⟨d, fun _ => ψ, len', hpos⟩
  let 𝔭 : Ideal (MvPowerSeries (Fin F.n) K) := RingHom.ker MvPowerSeries.constantCoeff
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have h𝔭 : ∀ f : MvPowerSeries (Fin F.n) K, MvPowerSeries.constantCoeff f = 0 → f ∈ 𝔭 :=
    fun f hf => RingHom.mem_ker.2 hf
  -- functional input (period assertion of Proposition `columns`)
  have hfun := periods_cols_algIndep hP hT ψ hs hsep ω len' hω hind 𝔭
  have hcol : ∀ j : F.FunIdx, F.funCol (arithEv ω) 𝔭 j =
      funColAt arithEv1 𝔭 ψ (len' j.1) (constArg (ω j.1)) j.2 := by
    rintro ⟨k, aj⟩
    rw [F.funCol_eq_funColAt (arithEv ω) arithEv1 ω (fun _ _ _ => rfl)]
    obtain ⟨a, j⟩ := aj
    simp only [funColAt, valAt_of_le_ker 𝔭 h𝔭]
    rfl
  have hD : ∃ s : Finset F.FunIdx, s.card = Fintype.card F.FunIdx ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv ω) 𝔭 j.1) :
          LaurentSeries (F.L 𝔭))) := by
    refine ⟨Finset.univ, Finset.card_univ, ?_⟩
    have h2 := hfun.comp (fun j : (Finset.univ : Finset F.FunIdx) => j.1) Subtype.val_injective
    convert h2 using 1
    funext j
    simp only [Function.comp, colsL, hcol]
  have hh : ((0 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭) := by
    simpa using ringKrullDim_nonneg_of_nontrivial
  obtain ⟨s, hscard, hsind⟩ := theoremA_arithmetic_proof F ω 𝔭 0 hh _ hD
  -- transfer to `K`
  let f : K →ₐ[RatFunc Fq] F.L 𝔭 :=
    { (ιL 𝔭).comp MvPowerSeries.C with commutes' := fun r => ιL_C_algebraMap 𝔭 r }
  let Y : F.ObsIdx → K := fun o => obsConst ψ (len' o.1) (ω o.1) o.2
  have hobs : ∀ o, F.obs (arithEv ω) 𝔭 o = f (Y o) := by
    rintro ⟨k, idx⟩
    rw [F.obs_eq_obsAt (arithEv ω) arithEv1 ω (fun _ _ _ => rfl)]
    rcases idx with _ | _ | ⟨a, j⟩ <;>
      simp only [obsAt, valAt_of_le_ker 𝔭 h𝔭] <;> rfl
  have hY : HasIndep (RatFunc Fq) Y (Fintype.card F.FunIdx) := by
    refine ⟨s, by rw [hscard, zero_add], ?_⟩
    refine AlgebraicIndependent.of_comp f ?_
    convert hsind using 1
    funext j
    exact (hobs j.1).symm
  let Z : (Σ k : Fin d, Fin (len' k) × Fin ψ.r) → K := fun p =>
    obsConst ψ (len' p.1) (ω p.1) (Sum.inr (Sum.inr p.2))
  have hZ : HasIndep (RatFunc Fq) Z (Fintype.card F.FunIdx) := by
    refine HasIndep.of_isAlgebraic Y Z (fun o => ?_) hY
    obtain ⟨k, idx⟩ := o
    have h1 := obsConst_isAlgebraic_cols ψ (hpos k) (ω k)
      (expVal_isAlgebraic_of_mem_span ψ hs (hω k)) idx
    refine isAlgebraic_of_le (IntermediateField.adjoin.mono _ _ _ ?_) h1
    rintro _ ⟨aj, rfl⟩
    exact ⟨⟨k, aj⟩, rfl⟩
  obtain ⟨t, htcard, htind⟩ := hZ
  have ht : t = Finset.univ := Finset.eq_univ_of_card t htcard
  subst ht
  have hZind : AlgebraicIndependent (RatFunc Fq) Z :=
    htind.comp (fun p => ⟨p, Finset.mem_univ p⟩) (fun p q h => congrArg Subtype.val h)
  let g : (Σ k : Fin d, Fin (len k) × Fin ψ.r) → (Σ k : Fin d, Fin (len' k) × Fin ψ.r) :=
    fun p => ⟨p.1, (Fin.castLE (le_max_left _ _) p.2.1, p.2.2)⟩
  have hg : Function.Injective g := by
    rintro ⟨k, a, j⟩ ⟨k', a', j'⟩ h
    simp only [g, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨ha, rfl⟩ := h
    rw [Fin.castLE_inj] at ha
    rw [ha]
  exact hZind.comp g hg

/-- Independent elements of the period field bound `g` from below (`g` is finite,
`gPeriod_finite`). -/
theorem gPeriod_ge_of_algIndep {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] {F : Family Fq K} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    {ι : Type} [Fintype ι] (y : ι → K) (hy : ∀ i, y i ∈ cd.periodField c 𝔭)
    (hind : AlgebraicIndependent (RatFunc Fq) y) : Fintype.card ι ≤ cd.gPeriod c 𝔭 := by
  let y' : ι → cd.periodField c 𝔭 := fun i => ⟨y i, hy i⟩
  have h' : AlgebraicIndependent (RatFunc Fq) y' :=
    AlgebraicIndependent.of_comp (cd.periodField c 𝔭).val hind
  have h1 := h'.lift_cardinalMk_le_trdeg
  have hfin := gPeriod_finite cd c 𝔭
  have h2 : ((Fintype.card ι : ℕ) : Cardinal) ≤ Algebra.trdeg (RatFunc Fq) (cd.periodField c 𝔭) := by
    simpa using h1
  unfold ClassData.gPeriod
  have := Cardinal.toNat_le_toNat h2 hfin
  simpa using this

end

end DenisAxSchanuel
