module

public import UnifiedDrinfeldSchanuel.Consequences.Single
public import UnifiedDrinfeldSchanuel.Consequences.ConsequencesBasic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Phase E: trees of values (`cor:trees`), from eq. `one` (`single_rank_arith`)

Preprint §`sec:consequences`, "Trees of values". Parent: `single_rank_arith_assembly`
(eq. `one`, setting (N), `S = K`). Carries `H_Pink`, `H_Tate`.

Split:
* PE-T1 (M) `algExpSet_endField_stable`: `H` is an `E`-subspace.
* PE-T2 (M) `algExpSet_inter_algebraic`: `H ∩ k̄ = {0}` (projected length-one inequality).
* PE-T3 (L) `treeBaseField_finite_reduction`: finitely many elements of `B_φ` lie, up to algebraic
  extension, in `k̄(𝒴_{φ,b}(w_1..w_s))` with `w` an `E`-independent list in `H` (Lemma `isog`),
  a field of transcendence degree `≤ r s b`.
* PE-T4 (L) `outputs_algIndep_step`: one-step independence (first paragraph of the proof).
* PE-T5 (M) `tree_values_assembly`: induction on depth (second paragraph).
-/

universe w

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- `e_φ(d u)` is algebraic when `e_φ(u)` is and `d` is an endomorphism differential
(`P(e_φ(u)) = e_φ((dP) u)` with `P` having algebraic coefficients). -/
theorem expVal_endDiffs_mul_isAlgebraic (φ : DrinfeldData Fq K) {d u : K} (hd : d ∈ endDiffs φ)
    (hu : IsAlgebraic (RatFunc Fq) (φ.expVal u)) : IsAlgebraic (RatFunc Fq) (φ.expVal (d * u)) := by
  obtain ⟨b, hb, rfl⟩ := hd
  obtain ⟨A, hA⟩ := hb.2.2.1
  rw [← eval_expVal_finite hb hA u, ← mem_algebraicClosure_iff]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · exact morph_coeff_mem_algebraicClosure φ hb i
  · exact mem_algebraicClosure_iff.2 hu

/-- Division by a nonzero `a ∈ A`: if `e_φ(a x)` is algebraic then so is `e_φ(x)`. -/
theorem expVal_isAlgebraic_of_aeval_mul (φ : DrinfeldData Fq K) (hs : φ.s = 1) {p : Polynomial Fq}
    (hp : p ≠ 0) {x : K}
    (hx : IsAlgebraic (RatFunc Fq)
      (φ.expVal (algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) p) * x))) :
    IsAlgebraic (RatFunc Fq) (φ.expVal x) := by
  obtain ⟨b, hb, hb0⟩ := endDiffs_aeval (φ := φ) hs p
  obtain ⟨A, hA⟩ := hb.2.2.1
  have heval := eval_expVal_finite hb hA x
  rw [hb0] at heval
  rw [← mem_algebraicClosure_iff]
  refine mem_algClosure_of_addRoot b A (fun i => morph_coeff_mem_algebraicClosure φ hb i) ?_
    (Fintype.one_lt_card (α := Fq)) (mem_algebraicClosure_iff.2 hx) heval
  rw [hb0]
  intro h
  apply hp
  have h1 := (algebraMap (RatFunc Fq) K).injective (h.trans (map_zero _).symm)
  exact RatFunc.algebraMap_injective Fq (h1.trans (map_zero _).symm)

/-- **PE-T1 (M).** `H = {u : e_φ(u) ∈ k̄}` is stable under addition and multiplication by `E_φ`
("an `E`-vector space by additivity, the endomorphism identity and division by `φ_a`").
Route: `expVal` additive (`IsMorphism`-identity `P(e_φ(u)) = e_φ((dP) u)`, Drinfeld/Basic);
for `d = dP/da ∈ E`, `φ_a(e_φ(d u)) = P(e_φ(u))` algebraic, and roots of a nonzero polynomial with
algebraic coefficients are algebraic. -/
theorem algExpSet_endField_stable (φ : DrinfeldData Fq K) (hs : φ.s = 1) :
    (∀ u ∈ φ.algExpSet, ∀ v ∈ φ.algExpSet, u + v ∈ φ.algExpSet) ∧
      ∀ d ∈ endField φ, ∀ u ∈ φ.algExpSet, d * u ∈ φ.algExpSet := by
  have : KinfAlg Fq K := CinfField.toKinfAlg
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  refine ⟨fun u hu v hv => ?_, fun d hd u hu => ?_⟩
  · change IsAlgebraic (RatFunc Fq) (φ.expVal (u + v))
    rw [u3_expVal_add φ hs]
    exact (hu : IsAlgebraic _ _).add hv
  · obtain ⟨d', hd', i, j, hij, rfl⟩ := endField_eq_div hs hd
    change IsAlgebraic (RatFunc Fq) (φ.expVal (d' / (theta Fq K ^ j - theta Fq K ^ i) * u))
    have hne : theta Fq K ^ j - theta Fq K ^ i ≠ 0 := theta_pow_sub_ne_zero_G hij
    have hpne : (Polynomial.X ^ j - Polynomial.X ^ i : Polynomial Fq) ≠ 0 := by
      intro h
      have := congrArg (fun p : Polynomial Fq => p.coeff j) h
      simp [Polynomial.coeff_X_pow, hij.ne'] at this
    refine expVal_isAlgebraic_of_aeval_mul φ hs hpne ?_
    have hθ : algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq)
        (Polynomial.X ^ j - Polynomial.X ^ i)) = theta Fq K ^ j - theta Fq K ^ i := by
      simp [theta, RatFunc.algebraMap_X]
    rw [hθ, ← mul_assoc, mul_div_cancel₀ _ hne]
    exact expVal_endDiffs_mul_isAlgebraic φ hd' hu

/-- **PE-T2 (M).** `H ∩ k̄ = {0}`: a nonzero algebraic `u` with `e_φ(u)` algebraic contradicts the
projected length-one inequality (`single_exp_arith` with `S = K`, one input, `ρ_1 = 1`). -/
theorem algExpSet_inter_algebraic (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (φ : DrinfeldData Fq K) (hs : φ.s = 1) (u : K) (hu : u ∈ φ.algExpSet)
    (halg : IsAlgebraic (RatFunc Fq) u) : u = 0 := by
  by_contra hu0
  let F : Family Fq K := ⟨1, fun _ => φ, fun _ => 1, fun _ => one_pos⟩
  let 𝔭 : Ideal (MvPowerSeries (Fin F.n) K) :=
    RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin F.n) K →+* K)
  haveI : 𝔭.IsPrime := RingHom.ker_isPrime _
  have hmk : ∀ f : MvPowerSeries (Fin F.n) K, MvPowerSeries.constantCoeff f = 0 →
      Ideal.Quotient.mk 𝔭 f = 0 := fun f hf =>
    Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 hf)
  have hinj : Function.Injective (algebraMap K (F.S 𝔭)) := (algebraMap K (F.S 𝔭)).injective
  let c : Fin F.n → K := fun _ => u
  have hh : ((0 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭) := by
    simpa using (ringKrullDim_nonneg_of_nontrivial (R := F.S 𝔭))
  obtain ⟨s, hs', hind⟩ := single_exp_arith_assembly hP hT F φ hs (fun _ => rfl) c 𝔭 0 hh
  have hxi : ∀ i, F.xi c 𝔭 i = algebraMap K (F.S 𝔭) u := by
    intro i
    simp only [Family.xi, FormalArg.toS, Family.arg]
    rw [hmk _ (by simp), add_zero]
  have hset : {y : F.S 𝔭 | ∃ i, 1 ≤ F.l i ∧ y = F.xi c 𝔭 i} = {algebraMap K (F.S 𝔭) u} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hxi]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, le_rfl, h⟩⟩
  have hrank : F.argSpanRank (endField φ) c 𝔭 1 = 1 := by
    rw [Family.argSpanRank, hset]
    refine finrank_span_singleton ?_
    intro h
    exact hu0 (hinj (h.trans (map_zero _).symm))
  rw [hrank] at hs'
  obtain ⟨j, hj⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
  have htr := hind.transcendental ⟨j, hj⟩
  apply htr
  have hval : ∀ a : ℕ → K, F.addVal (arithEv c) 𝔭 φ.Q0 a 0 =
      IsScalarTower.toAlgHom (RatFunc Fq) K (F.L 𝔭) (addConst φ.Q0 a u) := by
    intro a
    simp only [Family.addVal, arithEv]
    rw [hmk _ ?_, add_zero, IsScalarTower.toAlgHom_apply,
      IsScalarTower.algebraMap_apply K (F.S 𝔭) (F.L 𝔭)]
    change addX φ.Q0 a 0 0 = 0
    unfold addX
    rw [dif_neg]
    rintro ⟨k, hk⟩
    have h0 := congrArg (fun f : Fin F.n →₀ ℕ => f 0) hk
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at h0
    exact pow_ne_zero _ (pow_ne_zero _ Fintype.card_ne_zero) h0.symm
  rcases j with i | i <;> obtain rfl : i = 0 := Subsingleton.elim _ _
  · change IsAlgebraic _ (F.addVal (arithEv c) 𝔭 φ.Q0 DrinfeldData.inputCoeff 0)
    rw [hval]
    refine IsAlgebraic.algHom _ ?_
    have : addConst φ.Q0 DrinfeldData.inputCoeff u = u := by
      unfold addConst
      rw [tsum_eq_single 0 (fun m hm => by simp [DrinfeldData.inputCoeff, hm])]
      simp [DrinfeldData.inputCoeff]
    rw [this]; exact halg
  · change IsAlgebraic _ (F.addVal (arithEv c) 𝔭 φ.Q0 φ.expCoeff 0)
    rw [hval]
    exact IsAlgebraic.algHom _ hu

/-! ### Split of PE-T3 -/

/-- **PE-T3b (M). Transcendence bound.** For `w_1..w_s ∈ H` and `b ≥ 1`, at most `r s b` elements
of `k(𝒴_{φ,b}(w_i) : i)` are algebraically independent: the generators are algebraic over the
`r s b` column entries (`obsConst_isAlgebraic_cols`, eq. `tel`), then PE-C1. -/
theorem obsConst_algIndep_card_le (φ : DrinfeldData Fq K) {s b : ℕ} (hb : 0 < b)
    (w : Fin s → K) (hwH : ∀ i, w i ∈ φ.algExpSet) (t : Finset K)
    (ht : ∀ z ∈ t, z ∈ IntermediateField.adjoin (RatFunc Fq)
      {z | ∃ i idx, z = obsConst φ b (w i) idx})
    (hind : AlgebraicIndependent (RatFunc Fq) (fun z : t => (z : K))) :
    t.card ≤ φ.r * s * b := by
  classical
  let x : Fin s × (Fin b × Fin φ.r) → K := fun p => obsConst φ b (w p.1) (Sum.inr (Sum.inr p.2))
  set Z := IntermediateField.adjoin (RatFunc Fq) (Set.range x ∪ ((∅ : Finset K) : Set K))
  have hgen : ∀ i idx, IsAlgebraic Z (obsConst φ b (w i) idx) := by
    intro i idx
    have h := obsConst_isAlgebraic_cols φ hb (w i) (hwH i) idx
    refine isAlgebraic_of_le (IntermediateField.adjoin.mono _ _ _ ?_) h
    rintro _ ⟨aj, rfl⟩
    exact Or.inl ⟨(i, aj), rfl⟩
  obtain ⟨t', ht', -⟩ := exists_algIndep_of_isAlgebraic (fun z : K => z) t hind x ∅ 0
    (by simp) (fun z hz => by
      refine isAlgebraic_adjoin_set_trans {z | ∃ i idx, z = obsConst φ b (w i) idx} ?_
        (isAlgebraic_algebraMap (⟨z, ht z hz⟩ : IntermediateField.adjoin (RatFunc Fq) _))
      rintro _ ⟨i, idx, rfl⟩
      exact hgen i idx) t.card (by simp)
  have := Finset.card_le_univ t'
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  rw [← ht']
  calc t'.card ≤ s * (b * φ.r) := this
    _ = φ.r * s * b := by ring

/-- **PE-T3 (L). Finite reduction of `B_φ`.** Every finite subset of `B_φ` is algebraic over
`k(𝒴_{φ,b}(w_i) : i)` for some `E`-independent `w_1, …, w_s ∈ H` and length `b`, and that field has
transcendence degree at most `r s b` over `k` (stated as: no `r s b + 1` elements of it are
algebraically independent). Route: Lemma `isog` (`isog_lincomb_obs`), eq. `tel` (the endpoints
`e_φ(w_i)` are algebraic and the inputs are recovered), observations of length `l ≤ b` are among
those of length `b`. -/
theorem treeBaseField_finite_reduction (φ : DrinfeldData Fq K) (hs : φ.s = 1)
    (T : Finset K) (hT : ∀ y ∈ T, y ∈ φ.treeBaseField) :
    ∃ (s b : ℕ) (w : Fin s → K), (∀ i, w i ∈ φ.algExpSet) ∧
      LinearIndependent (endField φ) w ∧
      (∀ y ∈ T, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq)
        {z | ∃ i idx, z = obsConst φ b (w i) idx}) y) ∧
      ∀ t : Finset K, (∀ z ∈ t, z ∈ IntermediateField.adjoin (RatFunc Fq)
          {z | ∃ i idx, z = obsConst φ b (w i) idx}) →
        AlgebraicIndependent (RatFunc Fq) (fun z : t => (z : K)) → t.card ≤ φ.r * s * b := by
  classical
  set O : Set K := {y | ∃ w ∈ φ.algExpSet, ∃ l : ℕ, 1 ≤ l ∧ ∃ idx, y = obsConst φ l w idx}
  choose U hU hyU using fun y : T => IntermediateField.exists_finset_of_mem_adjoin (hT y y.2)
  let UO := (Finset.univ.biUnion U).filter (· ∈ O)
  have hO : ∀ u : UO, ∃ w ∈ φ.algExpSet, ∃ l : ℕ, 1 ≤ l ∧ ∃ idx : ObsIdxAt φ l,
      u.1 = obsConst φ l w idx := fun u => (Finset.mem_filter.1 u.2).2
  choose wf hwfH lf hlf idxf hu using hO
  set b := max 1 (Finset.univ.sup lf) with hbdef
  have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨Bs, hBsW, -, hWspan, hBind⟩ := exists_linearIndepOn_id_extension (K := endField φ)
    (linearIndepOn_empty (endField φ) id) (Set.empty_subset (Set.range wf))
  have hBfin : Bs.Finite := (Set.finite_range wf).subset hBsW
  let BF := hBfin.toFinset
  let w : Fin BF.card → K := fun i => (BF.equivFin.symm i).1
  have hwBs : ∀ i, w i ∈ Bs := fun i => hBfin.mem_toFinset.1 (BF.equivFin.symm i).2
  have hwH : ∀ i, w i ∈ φ.algExpSet := by
    intro i
    obtain ⟨u, hu'⟩ := hBsW (hwBs i)
    rw [← hu']
    exact hwfH u
  have hrange : Set.range w = Bs := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩; exact hwBs i
    · intro hz
      exact ⟨BF.equivFin ⟨z, hBfin.mem_toFinset.2 hz⟩, by simp [w]⟩
  refine ⟨BF.card, b, w, hwH, ?_, ?_, fun t ht hind => obsConst_algIndep_card_le φ hb w hwH t ht hind⟩
  · have h1 : LinearIndependent (endField φ) (fun z : Bs => (z : K)) := hBind
    refine h1.comp (fun i => ⟨w i, hwBs i⟩) ?_
    intro i j h
    have h' : w i = w j := congrArg (fun z : Bs => (z : K)) h
    exact BF.equivFin.symm.injective (Subtype.ext h')
  · intro y hy
    have hUO : ∀ u : UO, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq)
        {z | ∃ i idx, z = obsConst φ b (w i) idx}) u.1 := by
      intro u
      have h1 : wf u ∈ Submodule.span (endField φ) (Set.range w) := by
        rw [hrange]; exact hWspan ⟨u, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
      have h := obsConst_lincomb_isAlgebraic φ hs (fun i => (c i : K)) (fun i => (c i).2) w b
        (lf u) (le_trans (Finset.le_sup (f := lf) (Finset.mem_univ u)) (le_max_right _ _))
        (idxf u)
      have hc' : ∑ i, (c i : K) * w i = wf u := by
        simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hc
      rw [hc', ← hu u] at h
      exact h
    refine isAlgebraic_adjoin_set_trans (U ⟨y, hy⟩ : Set K) ?_
      (isAlgebraic_algebraMap (⟨y, hyU ⟨y, hy⟩⟩ :
        IntermediateField.adjoin (RatFunc Fq) (U ⟨y, hy⟩ : Set K)))
    intro u hu'
    rcases hU ⟨y, hy⟩ hu' with hk | hO'
    · exact (mem_algebraicClosure_iff.1 hk).tower_top _
    · exact hUO ⟨u, Finset.mem_filter.2
        ⟨Finset.mem_biUnion.2 ⟨⟨y, hy⟩, Finset.mem_univ _, hu'⟩, hO'⟩⟩

/-! ### Split of PE-T4 (statement-first helpers) -/

/-- **PE-T4a (M). Finite descent of algebraic independence.** A polynomial relation over `B` has
finitely many coefficients, so independence over every `k(T)`, `T ⊆ B` finite, gives independence
over `B`. -/
theorem algIndep_of_finite_subfields {k L ι : Type*} [Field k] [Field L] [Algebra k L]
    (B : IntermediateField k L) (x : ι → L)
    (h : ∀ T : Finset L, (∀ y ∈ T, y ∈ B) →
      AlgebraicIndependent (IntermediateField.adjoin k (T : Set L)) x) :
    AlgebraicIndependent B x := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  set T : Finset L := p.coeffs.image (fun b : B => (b : L))
  have hTB : ∀ y ∈ T, y ∈ B := by
    intro y hy; obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy; exact b.2
  set E := IntermediateField.adjoin k (T : Set L)
  have hEB : E ≤ B := IntermediateField.adjoin_le_iff.2 fun y hy => hTB y hy
  letI : Algebra E B := (IntermediateField.inclusion hEB).toAlgebra
  haveI : IsScalarTower E B L := .of_algebraMap_eq fun _ => rfl
  have hmem : ∀ m ∈ p.support, ((p.coeff m : B) : L) ∈ E := fun m hm =>
    IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (MvPolynomial.coeff_mem_coeffs m (MvPolynomial.mem_support_iff.1 hm))))
  let q : MvPolynomial ι E :=
    ∑ m ∈ p.support.attach, MvPolynomial.monomial m.1 ⟨_, hmem m.1 m.2⟩
  have hq : MvPolynomial.map (algebraMap E B) q = p := by
    simp only [q, map_sum, MvPolynomial.map_monomial]
    conv_rhs => rw [p.as_sum]
    rw [← Finset.sum_attach p.support]
    rfl
  have h0 : q = 0 := (algebraicIndependent_iff.1 (h T hTB)) q (by
    rw [← MvPolynomial.aeval_map_algebraMap B, hq]; exact hp)
  rw [← hq, h0, map_zero]

/-- Algebraic independence descends to a smaller intermediate field. -/
theorem algIndep_of_le_field {k L ι : Type*} [Field k] [Field L] [Algebra k L]
    {E E' : IntermediateField k L} (h : E ≤ E') {x : ι → L}
    (hx : AlgebraicIndependent E' x) : AlgebraicIndependent E x := by
  letI : Algebra E E' := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower E E' L := .of_algebraMap_eq fun _ => rfl
  exact hx.restrictScalars (IntermediateField.inclusion_injective h)

/-- **PE-T4b (M). Finitely many coefficients of an algebraicity equation.** If `y` is algebraic
over `B(S)` then it is algebraic over `k(T ∪ S)` for a finite `T ⊆ B`. -/
theorem exists_finset_isAlgebraic_adjoin {k L : Type*} [Field k] [Field L] [Algebra k L]
    (B : IntermediateField k L) (S : Set L) {y : L}
    (hy : IsAlgebraic (IntermediateField.adjoin B S) y) :
    ∃ T : Finset L, (∀ z ∈ T, z ∈ B) ∧
      IsAlgebraic (IntermediateField.adjoin k ((T : Set L) ∪ S)) y := by
  classical
  obtain ⟨P, hP0, hPy⟩ := hy
  have hc : ∀ n, ((P.coeff n : IntermediateField.adjoin B S) : L) ∈
      IntermediateField.adjoin k ((B : Set L) ∪ S) := by
    intro n
    rw [← IntermediateField.restrictScalars_adjoin]
    exact (P.coeff n).2
  choose U hU hcU using fun n => IntermediateField.exists_finset_of_mem_adjoin (hc n)
  set T : Finset L := P.support.biUnion fun n => (U n).filter (· ∈ B)
  refine ⟨T, fun z hz => ?_, ?_⟩
  · obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.1 hz
    exact (Finset.mem_filter.1 hn).2
  set E := IntermediateField.adjoin k ((T : Set L) ∪ S)
  have hcE : ∀ n ∈ P.support, ((P.coeff n : IntermediateField.adjoin B S) : L) ∈ E := by
    intro n hn
    refine IntermediateField.adjoin.mono _ _ _ ?_ (hcU n)
    intro z hz
    rcases hU n hz with hzB | hzS
    · exact Or.inl (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨n, hn, Finset.mem_filter.2 ⟨hz, hzB⟩⟩))
    · exact Or.inr hzS
  let Q : Polynomial E :=
    ∑ n ∈ P.support.attach, Polynomial.monomial n.1 ⟨_, hcE n.1 n.2⟩
  have hQP : Q.map (algebraMap E L) = P.map (algebraMap (IntermediateField.adjoin B S) L) := by
    conv_rhs => rw [P.as_sum_support]
    simp only [Q, Polynomial.map_sum, Polynomial.map_monomial]
    rw [← Finset.sum_attach P.support]
    rfl
  refine ⟨Q, fun hQ => hP0 ?_, ?_⟩
  · have h1 := hQP
    rw [hQ, Polynomial.map_zero] at h1
    exact Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective _ L)
      (h1.symm.trans (Polynomial.map_zero _).symm)
  · rw [← Polynomial.aeval_map_algebraMap L, hQP, Polynomial.aeval_map_algebraMap]
    exact hPy

/-- Additive series have zero constant term. -/
theorem constantCoeff_addX {n : ℕ} (Q : ℕ) (hQ : Q ≠ 0) (a : ℕ → K) (i : Fin n) :
    MvPowerSeries.constantCoeff (addX Q a i) = 0 := by
  change addX Q a i 0 = 0
  unfold addX
  rw [dif_neg]
  rintro ⟨k, hk⟩
  have h0 := congrArg (fun f : Fin n →₀ ℕ => f i) hk
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at h0
  exact pow_ne_zero _ hQ h0.symm

/-- **PE-T4c (M). Eq. `one` at constant arguments (`S = K`).** For an `E`-independent list
`v_1, …, v_N ∈ K` with lengths `l_i ≥ 1` there are `r ∑ l_i` algebraically independent
observations `𝒴_{φ,l_i}(v_i)`. Route: `single_rank_arith_assembly` for the family with the
prime `𝔭 = ker(constantCoeff)` (so `S = K`, `h = 0`, observations are the images of `obsConst`);
`ρ_j = #{i : l_i ≥ j}` by independence, so `∑_j ρ_j = ∑_i l_i`. -/
theorem obsConst_algIndep_of_linIndep (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (φ : DrinfeldData Fq K) (hs : φ.s = 1) {N : ℕ} (v : Fin N → K) (l : Fin N → ℕ)
    (hl : ∀ i, 0 < l i) (hv : LinearIndependent (endField φ) v) :
    ∃ s : Finset (Σ i : Fin N, ObsIdxAt φ (l i)), s.card = φ.r * ∑ i, l i ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => obsConst φ (l j.1.1) (v j.1.1) j.1.2) := by
  classical
  let F : Family Fq K := ⟨N, fun _ => φ, l, hl⟩
  let 𝔭 : Ideal (MvPowerSeries (Fin F.n) K) :=
    RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin F.n) K →+* K)
  haveI : 𝔭.IsPrime := RingHom.ker_isPrime _
  have hmk : ∀ f : MvPowerSeries (Fin F.n) K, MvPowerSeries.constantCoeff f = 0 →
      Ideal.Quotient.mk 𝔭 f = 0 := fun f hf =>
    Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 hf)
  have hinj : Function.Injective (algebraMap K (F.S 𝔭)) := (algebraMap K (F.S 𝔭)).injective
  have hh : ((0 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭) := by
    simpa using (ringKrullDim_nonneg_of_nontrivial (R := F.S 𝔭))
  obtain ⟨s, hs', hind⟩ := single_rank_arith_assembly hP hT F φ hs (fun _ => rfl) v 𝔭 0 hh
  have hxi : ∀ i, F.xi v 𝔭 i = algebraMap K (F.S 𝔭) (v i) := by
    intro i
    simp only [Family.xi, FormalArg.toS, Family.arg]
    rw [hmk _ (by simp), add_zero]
  have hrank : ∀ j, F.argSpanRank (endField φ) v 𝔭 j =
      (Finset.univ.filter fun i => j ≤ l i).card := by
    intro j
    have hset : {y : F.S 𝔭 | ∃ i, j ≤ F.l i ∧ y = F.xi v 𝔭 i} =
        Set.range (fun i : {i : Fin N // j ≤ l i} => algebraMap K (F.S 𝔭) (v i)) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_range, hxi]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    rw [Family.argSpanRank, hset, finrank_span_eq_card, Fintype.card_subtype]
    have hli : LinearIndependent (endField φ) (fun i : {i : Fin N // j ≤ l i} => v i) :=
      hv.comp _ Subtype.val_injective
    exact hli.map' ((Algebra.linearMap K (F.S 𝔭)).restrictScalars (endField φ))
      (LinearMap.ker_eq_bot.2 hinj)
  have hsum : F.singleSum φ v 𝔭 = ∑ i, l i := by
    simp only [Family.singleSum, hrank, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : l i ≤ Finset.univ.sup l := Finset.le_sup (f := l) (Finset.mem_univ i)
    rw [← Finset.card_filter]
    have : (Finset.Icc 1 (Finset.univ.sup l)).filter (fun j => j ≤ l i) = Finset.Icc 1 (l i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
  refine ⟨s, by rw [hs', hsum, zero_add], ?_⟩
  let f : K →ₐ[RatFunc Fq] F.L 𝔭 := IsScalarTower.toAlgHom (RatFunc Fq) K (F.L 𝔭)
  have hval : ∀ j : F.ObsIdx, F.obs (arithEv v) 𝔭 j = f (obsConst φ (l j.1) (v j.1) j.2) := by
    rintro ⟨i, _ | _ | ⟨a, b⟩⟩ <;>
    · simp only [Family.obs, Family.addVal, obsConst, arithEv]
      rw [hmk _ (constantCoeff_addX _
          (show (F.φ i).Q0 ≠ 0 from pow_ne_zero _ Fintype.card_ne_zero) _ _), add_zero,
        IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply K (F.S 𝔭) (F.L 𝔭)]
  refine AlgebraicIndependent.of_comp f ?_
  convert hind using 1
  funext j
  exact (hval j.1).symm

/-! ### Split of PE-T4d -/

/-- **PE-T4d1 (M).** The list `(w, u)` is `E`-independent when `w ⊆ H` is `E`-independent and `u`
is independent modulo `H`. -/
theorem linIndep_append_of_mod_algExpSet (φ : DrinfeldData Fq K) (hs : φ.s = 1) {s N : ℕ}
    (w : Fin s → K) (hwH : ∀ i, w i ∈ φ.algExpSet) (hw : LinearIndependent (endField φ) w)
    (u : Fin N → K)
    (hu : ∀ e : Fin N → K, (∀ i, e i ∈ endField φ) → ∑ i, e i * u i ∈ φ.algExpSet → e = 0) :
    LinearIndependent (endField φ) (Fin.append w u) := by
  classical
  obtain ⟨hadd, hmul⟩ := algExpSet_endField_stable φ hs
  have h0 : (0 : K) ∈ φ.algExpSet := by
    change IsAlgebraic _ (φ.expVal 0)
    rw [expVal_zero_N]
    exact isAlgebraic_zero
  have hsumH : ∀ (t : Finset (Fin s)) (a : Fin s → K), (∀ i, a i ∈ endField φ) →
      ∑ i ∈ t, a i * w i ∈ φ.algExpSet := by
    intro t a ha
    induction t using Finset.induction_on with
    | empty => simpa using h0
    | insert j t hj ih =>
      rw [Finset.sum_insert hj]
      exact hadd _ (hmul _ (ha j) _ (hwH j)) _ ih
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right] at hg
  have hg' : ∑ i, (g (Fin.castAdd N i) : K) * w i + ∑ j, (g (Fin.natAdd s j) : K) * u j = 0 := by
    simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
  have hu0 := hu (fun j => (g (Fin.natAdd s j) : K)) (fun j => (g _).2) (by
    rw [eq_neg_of_add_eq_zero_right hg', ← Finset.sum_neg_distrib]
    have := hsumH Finset.univ (fun i => -(g (Fin.castAdd N i) : K))
      (fun i => neg_mem (g _).2)
    simpa [neg_mul] using this)
  have hu0' : ∀ j, g (Fin.natAdd s j) = 0 := fun j => by
    have := congrFun hu0 j
    exact Subtype.ext this
  have hw0 := Fintype.linearIndependent_iff.1 hw (fun i => g (Fin.castAdd N i)) (by
    have h2 : ∑ j, (g (Fin.natAdd s j) : K) * u j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hu0' j]; simp
    rw [h2, add_zero] at hg'
    simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg')
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact hw0 j
  · exact hu0' j

/-- **PE-T4d2 (M).** Eq. `tel`: given `u`, the `r l` outputs recover `𝒴_{φ,l}(u)` up to algebraic
extension. -/
theorem obsConst_isAlgebraic_outputs (φ : DrinfeldData Fq K) {l : ℕ} (hl : 0 < l) (u : K)
    (idx : ObsIdxAt φ l) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc Fq)
      (insert u {z | ∃ c, c < φ.r * l ∧ z = φ.treeOutput u c})) (obsConst φ l u idx) := by
  have hKA : KinfAlg Fq K := CinfField.toKinfAlg
  set E := IntermediateField.adjoin (RatFunc Fq)
    (insert u {z | ∃ c, c < φ.r * l ∧ z = φ.treeOutput u c})
  let M := algebraicClosure E K
  suffices h : obsConst φ l u idx ∈ M from mem_algebraicClosure_iff.1 h
  have hE : ∀ x ∈ E, x ∈ M := fun x hx =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E))
  have hk : ∀ x : K, IsAlgebraic (RatFunc Fq) x → x ∈ M := fun x hx =>
    mem_algebraicClosure_iff.2 (hx.tower_top E)
  have hr := φ.r_pos
  have hout : ∀ c, c < φ.r * l → φ.treeOutput u c ∈ M := fun c hc =>
    hE _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨c, hc, rfl⟩))
  have hu : u ∈ M := hE _ (IntermediateField.subset_adjoin _ _ (Or.inl rfl))
  have hrl : φ.r ≤ φ.r * l := Nat.le_mul_of_pos_right _ hl
  -- `F_j(u)` for `j + 1 < r` are outputs
  have hF : ∀ j : ℕ, j + 1 < φ.r → addConst φ.Q0 (φ.colCoeff 0 j) u ∈ M := by
    intro j hj
    have := hout (j + 1) (by omega)
    simpa [DrinfeldData.treeOutput, hj] using this
  have hexp : φ.expVal u ∈ M := by
    have := hout 0 (Nat.mul_pos hr hl)
    simpa [DrinfeldData.treeOutput] using this
  rcases idx with _ | _ | ⟨a, j⟩
  · have : obsConst φ l u (Sum.inl ()) = u := by
      change addConst φ.Q0 DrinfeldData.inputCoeff u = u
      unfold addConst
      rw [tsum_eq_single 0 (fun m hm => by simp [DrinfeldData.inputCoeff, hm])]
      simp [DrinfeldData.inputCoeff]
    rw [this]; exact hu
  · exact hexp
  · change addConst φ.Q0 (φ.colCoeff a.1 j.1) u ∈ M
    rcases Nat.eq_zero_or_pos a.1 with ha | ha
    · rw [ha]
      by_cases hj : j.1 + 1 < φ.r
      · exact hF j.1 hj
      · -- the last entry, from eq. `tel`
        have hjr : j.1 = φ.r - 1 := by omega
        have htel := φ.tel_values u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at htel
        have hrest : ∑ x ∈ Finset.univ.erase j, φ.κ (x.1 + 1) * φ.Fval u x ∈ M := by
          refine M.sum_mem fun x hx => M.mul_mem (hk _ (φ.κ_alg _)) ?_
          have hxj : x ≠ j := Finset.ne_of_mem_erase hx
          have : x.1 ≠ j.1 := fun h => hxj (Fin.ext h)
          exact hF x.1 (by omega)
        have hκ : φ.κ (j.1 + 1) ≠ 0 := by
          rw [show j.1 + 1 = φ.r by omega]; exact φ.κ_top
        have hFj : φ.Fval u j = (φ.κ (j.1 + 1))⁻¹ *
            (φ.expVal u - u - ∑ x ∈ Finset.univ.erase j, φ.κ (x.1 + 1) * φ.Fval u x) := by
          rw [← htel]; field_simp; ring
        change φ.Fval u j ∈ M
        rw [hFj]
        exact M.mul_mem (M.inv_mem (hk _ (φ.κ_alg _))) (M.sub_mem (M.sub_mem hexp hu) hrest)
    · obtain ⟨a', ha'⟩ : ∃ a', a.1 = a' + 1 := ⟨a.1 - 1, by omega⟩
      have hal : a' + 2 ≤ l := by have := a.2; omega
      set c := φ.r + (j.1 + φ.r * a') with hc
      have hc1 : c ≠ 0 := by omega
      have hc2 : ¬ c < φ.r := by omega
      have hdiv : (c - φ.r) / φ.r = a' := by
        rw [hc, Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ hr,
          Nat.div_eq_of_lt j.2, zero_add]
      have hmod : (c - φ.r) % φ.r = j.1 := by
        rw [hc, Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
      have hclt : c < φ.r * l := by
        have : φ.r * (a' + 2) ≤ φ.r * l := Nat.mul_le_mul_left _ hal
        have hj := j.2
        nlinarith
      have := hout c hclt
      rw [DrinfeldData.treeOutput, if_neg hc1, if_neg hc2, hdiv, hmod,
        show 1 + a' = a.1 by omega] at this
      exact this

/-- **PE-T4d3 (M).** A finite set contains an algebraically independent subset over which it is
algebraic. -/
theorem exists_algIndep_subset_spanning (k : Type*) {L : Type*} [Field k] [Field L] [Algebra k L]
    (G : Finset L) :
    ∃ G' ⊆ G, AlgebraicIndependent k (fun z : G' => (z : L)) ∧
      ∀ z ∈ G, IsAlgebraic (IntermediateField.adjoin k (G' : Set L)) z := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_rfl, ?_, by simp⟩
    exact algebraicIndependent_empty_type
  | insert a G ha ih =>
    obtain ⟨G', hsub, hind, hspan⟩ := ih
    by_cases halg : IsAlgebraic (IntermediateField.adjoin k (G' : Set L)) a
    · refine ⟨G', hsub.trans (Finset.subset_insert _ _), hind, ?_⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact halg
      · exact hspan z hz
    · refine ⟨insert a G', Finset.insert_subset_insert _ hsub, ?_, ?_⟩
      · have h1 : AlgebraicIndepOn k id (insert a (G' : Set L)) := by
          refine AlgebraicIndepOn.insert hind ?_
          rw [Set.image_id]
          exact IntermediateField.transcendental_adjoin_iff.1 halg
        exact (algebraicIndependent_equiv'
          (f := fun i : ↥(insert a (G' : Set L)) => id (i : L))
          (Equiv.subtypeEquivRight (fun x => by simp)) rfl).2 h1
      · have hle : IntermediateField.adjoin k (G' : Set L) ≤
            IntermediateField.adjoin k ((insert a G' : Finset L) : Set L) :=
          IntermediateField.adjoin.mono _ _ _ (by simp [Set.subset_insert])
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact isAlgebraic_algebraMap (⟨z, IntermediateField.subset_adjoin _ _ (by simp)⟩ :
            IntermediateField.adjoin k ((insert z G' : Finset L) : Set L))
        · exact isAlgebraic_of_le hle (hspan z hz)

/-- **PE-T4d4. Core count.** -/
theorem outputs_algIndep_core (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (φ : DrinfeldData Fq K) (hs : φ.s = 1) {N : ℕ} (u : Fin N → K) (l : Fin N → ℕ)
    (hl : ∀ i, 0 < l i)
    (hu : ∀ e : Fin N → K, (∀ i, e i ∈ endField φ) → ∑ i, e i * u i ∈ φ.algExpSet → e = 0)
    {s b : ℕ} (hb : 0 < b) (w : Fin s → K) (hwH : ∀ i, w i ∈ φ.algExpSet)
    (hw : LinearIndependent (endField φ) w) (G : Finset K) (hGcard : G.card ≤ φ.r * s * b)
    (hwalg : ∀ i idx, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) (G : Set K))
      (obsConst φ b (w i) idx))
    (T : Finset K)
    (hTalg : ∀ y ∈ T, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) (G : Set K)) y)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) ((T : Set K) ∪
      {z | ∃ i' c, c < φ.r * l i' ∧ z = φ.treeOutput (u i') c})) (u i)) :
    AlgebraicIndependent (IntermediateField.adjoin (RatFunc Fq) (T : Set K))
      (fun p : Σ i : Fin N, Fin (φ.r * l i) => φ.treeOutput (u p.1) p.2.1) := by
  classical
  set y := fun p : Σ i : Fin N, Fin (φ.r * l i) => φ.treeOutput (u p.1) p.2.1 with hy
  let z : (Σ i : Fin N, Fin (φ.r * l i)) ⊕ G → K := Sum.elim y (fun g => (g : K))
  set Z := IntermediateField.adjoin (RatFunc Fq) (Set.range z)
  have hZmem : ∀ t ∈ Set.range z, IsAlgebraic Z t := fun t ht =>
    isAlgebraic_algebraMap (⟨t, IntermediateField.subset_adjoin _ _ ht⟩ : Z)
  have hGZ : ∀ t ∈ (G : Set K), IsAlgebraic Z t := fun t ht =>
    hZmem t ⟨Sum.inr ⟨t, ht⟩, rfl⟩
  have hyZ : ∀ i c, c < φ.r * l i → IsAlgebraic Z (φ.treeOutput (u i) c) := fun i c hc =>
    hZmem _ ⟨Sum.inl ⟨i, ⟨c, hc⟩⟩, rfl⟩
  have huZ : ∀ i, IsAlgebraic Z (u i) := by
    intro i
    refine isAlgebraic_adjoin_set_trans _ ?_ (halg i)
    rintro t (ht | ⟨i', c, hc, rfl⟩)
    · exact isAlgebraic_adjoin_set_trans _ hGZ (hTalg t ht)
    · exact hyZ i' c hc
  let v := Fin.append w u
  let len := Fin.append (fun _ : Fin s => b) l
  have hlen : ∀ i, 0 < len i := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [len, hb]
    · simp [len, hl]
  obtain ⟨s0, hs0, hind⟩ := obsConst_algIndep_of_linIndep hP hT φ hs v len hlen
    (linIndep_append_of_mod_algExpSet φ hs w hwH hw u hu)
  have hobs : ∀ i (idx : ObsIdxAt φ (len i)), IsAlgebraic Z (obsConst φ (len i) (v i) idx) := by
    intro i
    refine Fin.addCases (motive := fun i => ∀ idx : ObsIdxAt φ (len i),
      IsAlgebraic Z (obsConst φ (len i) (v i) idx)) (fun j => ?_) (fun j => ?_) i
    · have key : ∀ (n : ℕ) (x : K) (idx : ObsIdxAt φ n), n = b → x = w j →
          IsAlgebraic Z (obsConst φ n x idx) := by
        rintro n x idx rfl rfl
        exact isAlgebraic_adjoin_set_trans _ hGZ (hwalg j idx)
      exact fun idx => key _ _ idx (by simp [len]) (by simp [v])
    · have key : ∀ (n : ℕ) (x : K) (idx : ObsIdxAt φ n), n = l j → x = u j →
          IsAlgebraic Z (obsConst φ n x idx) := by
        rintro n x idx rfl rfl
        refine isAlgebraic_adjoin_set_trans _ ?_ (obsConst_isAlgebraic_outputs φ (hl j) (u j) idx)
        rintro t (rfl | ⟨c, hc, rfl⟩)
        · exact huZ j
        · exact hyZ j c hc
      exact fun idx => key _ _ idx (by simp [len]) (by simp [v])
  have hsumlen : ∑ i, len i = s * b + ∑ i, l i := by
    simp [len, Fin.sum_univ_add]
  have hcard : Fintype.card ((Σ i : Fin N, Fin (φ.r * l i)) ⊕ G) ≤ s0.card := by
    rw [hs0, hsumlen, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe]
    simp only [Fintype.card_fin, ← Finset.mul_sum]
    nlinarith [hGcard]
  have hz := algIndep_of_isAlgebraic_card
    (fun j : Σ i : Fin (s + N), ObsIdxAt φ (len i) => obsConst φ (len j.1) (v j.1) j.2) s0 hind z
    hcard (fun j _ => hobs j.1 j.2)
  obtain ⟨-, hy'⟩ := AlgebraicIndependent.sumElim_iff.1 hz
  have hrange : Set.range (fun g : G => (g : K)) = (G : Set K) := Subtype.range_coe_subtype
  rw [hrange] at hy'
  have hyG : AlgebraicIndependent (IntermediateField.adjoin (RatFunc Fq) (G : Set K)) y := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    exact hy'.extendScalars _
  exact AlgebraicIndependent.of_isAlgebraic_base _ _ y hyG hTalg

/-- **PE-T4d (L). One step over a finitely generated part of `B_φ`.** With the hypotheses of PE-T4,
for a finite `T ⊆ B_φ` such that every `u_i` is algebraic over `k(T, outputs)`, the outputs are
algebraically independent over `k(T)`. Route: PE-T3 for `T` gives `w_1..w_s ∈ H`, `b` with `T`
algebraic over `k(𝒴_{φ,b}(w))` of transcendence degree `≤ r s b`; the combined list `(w, u)` is
`E`-independent (`hu`); PE-T4c with lengths `(b, l)` gives `r s b + r ∑ l_i` independent
observations, all algebraic over `k(𝒴_{φ,b}(w), outputs)` (eq. `tel`: outputs and `u_i` recover
`𝒴_{φ,l_i}(u_i)`); count (`exists_algIndep_of_isAlgebraic`). -/
theorem outputs_algIndep_finite (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (φ : DrinfeldData Fq K) (hs : φ.s = 1) {N : ℕ} (u : Fin N → K) (l : Fin N → ℕ)
    (hl : ∀ i, 0 < l i)
    (hu : ∀ e : Fin N → K, (∀ i, e i ∈ endField φ) → ∑ i, e i * u i ∈ φ.algExpSet → e = 0)
    (T : Finset K) (hTB : ∀ y ∈ T, y ∈ φ.treeBaseField)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) ((T : Set K) ∪
      {z | ∃ i' c, c < φ.r * l i' ∧ z = φ.treeOutput (u i') c})) (u i)) :
    AlgebraicIndependent (IntermediateField.adjoin (RatFunc Fq) (T : Set K))
      (fun p : Σ i : Fin N, Fin (φ.r * l i) => φ.treeOutput (u p.1) p.2.1) := by
  classical
  obtain ⟨s, b, w, hwH, hw, hTalgY, hbound⟩ := treeBaseField_finite_reduction φ hs T hTB
  let Gb : Finset K :=
    Finset.univ.image (fun p : Fin s × ObsIdxAt φ b => obsConst φ b (w p.1) p.2)
  obtain ⟨G, hGsub, hGind, hGspan⟩ := exists_algIndep_subset_spanning (RatFunc Fq) Gb
  have hGY : ∀ z ∈ G, z ∈ IntermediateField.adjoin (RatFunc Fq)
      {z | ∃ i idx, z = obsConst φ b (w i) idx} := fun z hz => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (hGsub hz)
    exact IntermediateField.subset_adjoin _ _ ⟨p.1, p.2, rfl⟩
  have hGcard : G.card ≤ φ.r * s * b := hbound G hGY hGind
  have hwalg : ∀ i idx, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) (G : Set K))
      (obsConst φ b (w i) idx) := fun i idx =>
    hGspan _ (Finset.mem_image.2 ⟨(i, idx), Finset.mem_univ _, rfl⟩)
  have hTalg : ∀ y ∈ T, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) (G : Set K)) y := by
    intro y hy
    refine isAlgebraic_adjoin_set_trans _ ?_ (hTalgY y hy)
    rintro t ⟨i, idx, rfl⟩
    exact hwalg i idx
  rcases Nat.eq_zero_or_pos b with hb0 | hb
  · have hG0 : G.card = 0 := by simpa [hb0] using hGcard
    exact outputs_algIndep_core hP hT φ hs u l hl hu (s := 0) (b := 1) one_pos Fin.elim0
      (fun i => i.elim0) (linearIndependent_empty_type) G (by simp [hG0])
      (fun i => i.elim0) T hTalg halg
  · exact outputs_algIndep_core hP hT φ hs u l hl hu hb w hwH hw G hGcard hwalg T hTalg halg

/-- **PE-T4 (L). One step.** Let `u_1, …, u_N` be linearly independent over `E` modulo `H`, with
lengths `l_i ≥ 1`, and let every `u_i` be algebraic over `B_φ(outputs)`. Then the outputs
`treeOutput φ (u i) c`, `c < r l_i`, are algebraically independent over `B_φ`. Route (first
paragraph of the proof of `cor:trees`): it suffices to treat a finite set of coefficients from
`B_φ` (`algebraicIndependent_of_finite_type` / polynomial relations have finitely many
coefficients); PE-T3 gives `w_1..w_s`, `b`; eq. `one` (`single_rank_arith_assembly`, `S = K`) for
the combined `E`-independent list `w, u` with lengths `b, l` gives `≥ r s b + r ∑ l_i`; the outputs
recover `𝒴_{φ,l_i}(u_i)` given `u_i` (eq. `tel`); count. -/
theorem outputs_algIndep_step (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (φ : DrinfeldData Fq K) (hs : φ.s = 1) {N : ℕ} (u : Fin N → K) (l : Fin N → ℕ)
    (hl : ∀ i, 0 < l i)
    (hu : ∀ e : Fin N → K, (∀ i, e i ∈ endField φ) → ∑ i, e i * u i ∈ φ.algExpSet → e = 0)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin φ.treeBaseField
      {z | ∃ i' c, c < φ.r * l i' ∧ z = φ.treeOutput (u i') c}) (u i)) :
    AlgebraicIndependent φ.treeBaseField
      (fun p : Σ i : Fin N, Fin (φ.r * l i) => φ.treeOutput (u p.1) p.2.1) := by
  classical
  refine algIndep_of_finite_subfields φ.treeBaseField _ fun T0 hT0 => ?_
  choose Ti hTiB hTialg using fun i => exists_finset_isAlgebraic_adjoin φ.treeBaseField _ (halg i)
  set T := T0 ∪ Finset.univ.biUnion Ti with hTdef
  have hTB : ∀ y ∈ T, y ∈ φ.treeBaseField := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact hT0 y h
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
      exact hTiB i y hi
  have h := outputs_algIndep_finite hP hT φ hs u l hl hu T hTB (fun i => by
    refine isAlgebraic_of_le (IntermediateField.adjoin.mono _ _ _ ?_) (hTialg i)
    refine Set.union_subset_union_left _ fun y hy => ?_
    exact Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩)))
  exact algIndep_of_le_field (IntermediateField.adjoin.mono _ _ _
    (Finset.coe_subset.2 Finset.subset_union_left)) h

/-! ### Tree combinatorics (helpers for PE-T5) -/

theorem treeValAux_append (φ : DrinfeldData Fq K) (u : K) (cs : List ℕ) (c : ℕ) :
    φ.treeValAux u (cs ++ [c]) = φ.treeOutput (φ.treeValAux u cs) c := by
  induction cs generalizing u with
  | nil => simp [DrinfeldData.treeValAux]
  | cons d cs ih => simp only [List.cons_append, DrinfeldData.treeValAux]; exact ih _

theorem isTreeVertex_ne_nil {m r : ℕ} {len : List ℕ → ℕ} {p : List ℕ}
    (hp : IsTreeVertex m r len p) : p ≠ [] := by
  rintro rfl; exact hp

theorem treeVal_append (φ : DrinfeldData Fq K) {m : ℕ} (α : Fin m → K) {len : List ℕ → ℕ}
    {v : List ℕ} (hv : IsTreeVertex m φ.r len v) (c : ℕ) :
    φ.treeVal α (v ++ [c]) = φ.treeOutput (φ.treeVal α v) c := by
  obtain ⟨i, cs, rfl⟩ := List.exists_cons_of_ne_nil (isTreeVertex_ne_nil hv)
  have hi : i < m := hv.1
  simp [DrinfeldData.treeVal, hi, treeValAux_append]

theorem isTreeVertex_append {m r : ℕ} {len : List ℕ → ℕ} {v : List ℕ} (hv : v ≠ []) (c : ℕ) :
    IsTreeVertex m r len (v ++ [c]) ↔ IsTreeVertex m r len v ∧ c < r * len v := by
  obtain ⟨i, cs, rfl⟩ := List.exists_cons_of_ne_nil hv
  simp only [List.cons_append, IsTreeVertex]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨⟨hi, fun k hk => ?_⟩, ?_⟩
    · have := h k (by simp; omega)
      rw [List.getElem_append_left hk, List.take_succ_cons,
        List.take_append_of_le_length hk.le] at this
      rwa [List.take_succ_cons]
    · have := h cs.length (by simp)
      simpa [List.take_succ_cons] using this
  · rintro ⟨⟨hi, h⟩, hc⟩
    refine ⟨hi, fun k hk => ?_⟩
    have hk' : k ≤ cs.length := by simp at hk; omega
    rcases lt_or_eq_of_le hk' with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_succ_cons, List.take_append_of_le_length hk'.le]
      have := h k hk'
      rwa [List.take_succ_cons] at this
    · simpa [List.take_succ_cons] using hc

theorem isTreeVertex_dropLast {m r : ℕ} {len : List ℕ → ℕ} {p : List ℕ}
    (hp : IsTreeVertex m r len p) (h2 : 2 ≤ p.length) :
    p.dropLast ≠ [] ∧ IsTreeVertex m r len p.dropLast ∧
      p.getLast (isTreeVertex_ne_nil hp) < r * len p.dropLast := by
  have hne : p.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hp' := hp
  rw [← List.dropLast_append_getLast (isTreeVertex_ne_nil hp)] at hp'
  exact ⟨hne, (isTreeVertex_append hne _).1 hp'⟩

/-- Vertices of length at most `a + 1` form a finite set. -/
theorem treeVertex_finite (m r : ℕ) (len : List ℕ → ℕ) (a : ℕ) :
    {p : List ℕ | IsTreeVertex m r len p ∧ p.length ≤ a + 1}.Finite := by
  induction a with
  | zero =>
    refine ((Finset.range m).finite_toSet.image (fun i => [i])).subset ?_
    rintro p ⟨hp, hl⟩
    obtain ⟨i, cs, rfl⟩ := List.exists_cons_of_ne_nil (isTreeVertex_ne_nil hp)
    have : cs = [] := by simpa using hl
    subst this
    exact ⟨i, by simpa using hp.1, rfl⟩
  | succ a ih =>
    refine (ih.union (ih.biUnion fun v _ =>
      (Set.finite_Iio (r * len v)).image (fun c => v ++ [c]))).subset ?_
    rintro p ⟨hp, hl⟩
    by_cases h2 : 2 ≤ p.length
    · obtain ⟨hne, hv, hc⟩ := isTreeVertex_dropLast hp h2
      refine Or.inr (Set.mem_biUnion (x := p.dropLast) ⟨hv, by simp; omega⟩
        ⟨_, hc, List.dropLast_append_getLast _⟩)
    · exact Or.inl ⟨hp, by omega⟩

/-- PE-T4 for an arbitrary finite index type. -/
theorem outputs_algIndep_step_fintype (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (φ : DrinfeldData Fq K) (hs : φ.s = 1) {ι : Type*} [Fintype ι] (u : ι → K) (l : ι → ℕ)
    (hl : ∀ i, 0 < l i)
    (hu : ∀ e : ι → K, (∀ i, e i ∈ endField φ) → ∑ i, e i * u i ∈ φ.algExpSet → e = 0)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin φ.treeBaseField
      {z | ∃ i' c, c < φ.r * l i' ∧ z = φ.treeOutput (u i') c}) (u i)) :
    AlgebraicIndependent φ.treeBaseField
      (fun p : Σ i : ι, Fin (φ.r * l i) => φ.treeOutput (u p.1) p.2.1) := by
  set eq := Fintype.equivFin ι
  have hset : {z | ∃ i' c, c < φ.r * l (eq.symm i') ∧ z = φ.treeOutput (u (eq.symm i')) c} =
      {z | ∃ i' c, c < φ.r * l i' ∧ z = φ.treeOutput (u i') c} := by
    ext z
    exact ⟨fun ⟨i', c, h⟩ => ⟨_, c, h⟩, fun ⟨i', c, h⟩ => ⟨eq i', c, by simpa using h⟩⟩
  have h := outputs_algIndep_step hP hT φ hs (u ∘ eq.symm) (l ∘ eq.symm) (fun i => hl _)
    (fun e he hsum => by
      have h0 := hu (e ∘ eq) (fun i => he _) (by
        rw [← Equiv.sum_comp eq.symm]; simpa using hsum)
      funext j
      simpa using congrFun h0 (eq.symm j))
    (fun i => by have := halg (eq.symm i); rw [← hset] at this; exact this)
  exact (algebraicIndependent_equiv' (Equiv.sigmaCongrLeft eq.symm) rfl).1 h

/-- **PE-T5 (M). Assembly of `tree_values`.** Route (second paragraph): roots are independent
modulo `H` (PE-T1, PE-T2, `hα`); induction on depth `a`: if the values through depth `a` are
independent over `B_φ`, the vertices of depth `≤ a` are independent modulo `H` (PE-T1), each is
algebraic or an output of a shallower vertex, so PE-T4 gives independence through depth `a + 1`;
finite subfamilies occur at finite depth (`algebraicIndependent_of_finite_type`). -/
theorem tree_values_assembly (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (φ : DrinfeldData Fq K) (hs : φ.s = 1)
    {m : ℕ} (α : Fin m → K) (hα_alg : ∀ i, IsAlgebraic (RatFunc Fq) (α i))
    (hα : LinearIndependent (endField φ) α)
    (len : List ℕ → ℕ) (hlen : ∀ p, IsTreeVertex m φ.r len p → 0 < len p) :
    AlgebraicIndependent φ.treeBaseField
      (fun p : {p : List ℕ // IsTreeVertex m φ.r len p ∧ 2 ≤ p.length} => φ.treeVal α p.1) := by
  classical
  set B := φ.treeBaseField with hBdef
  have hkB : ∀ x : K, IsAlgebraic (RatFunc Fq) x → x ∈ B := fun x hx =>
    IntermediateField.subset_adjoin _ _ (Or.inl (mem_algebraicClosure_iff.2 hx))
  have hHB : ∀ x ∈ φ.algExpSet, x ∈ B := fun x hx =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, hx, 1, le_rfl, Sum.inl (), by
      change x = addConst φ.Q0 DrinfeldData.inputCoeff x
      unfold addConst
      rw [tsum_eq_single 0 (fun m hm => by simp [DrinfeldData.inputCoeff, hm])]
      simp [DrinfeldData.inputCoeff]⟩)
  have hEalg : ∀ e ∈ endField φ, IsAlgebraic (RatFunc Fq) e := by
    have := endField_finiteDimensional φ hs
    intro e he
    exact IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨e, he⟩ : endField φ))
  have hroot : ∀ j : Fin m, φ.treeVal α [j.1] = α j := fun j => by
    simp [DrinfeldData.treeVal, DrinfeldData.treeValAux]
  have hvroot : ∀ j : Fin m, IsTreeVertex m φ.r len [j.1] :=
    fun j => ⟨j.2, fun k hk => absurd hk (by simp)⟩
  have hlen1 : ∀ p, IsTreeVertex m φ.r len p → ¬ p.length = 1 → 2 ≤ p.length := by
    intro p hp h
    have : p.length ≠ 0 := by simpa using isTreeVertex_ne_nil hp
    omega
  have key : ∀ a : ℕ, AlgebraicIndependent B (fun p : {p : List ℕ //
      IsTreeVertex m φ.r len p ∧ 2 ≤ p.length ∧ p.length ≤ a + 1} => φ.treeVal α p.1) := by
    intro a
    induction a with
    | zero =>
      haveI : IsEmpty {p : List ℕ //
          IsTreeVertex m φ.r len p ∧ 2 ≤ p.length ∧ p.length ≤ 0 + 1} :=
        ⟨fun p => by have := p.2.2.1; have := p.2.2.2; omega⟩
      exact algebraicIndependent_empty_type
    | succ a ih =>
      let V := {p : List ℕ // IsTreeVertex m φ.r len p ∧ p.length ≤ a + 1}
      haveI : Fintype V := (treeVertex_finite m φ.r len a).fintype
      let W := {p : List ℕ // IsTreeVertex m φ.r len p ∧ 2 ≤ p.length ∧ p.length ≤ a + 1}
      have hu : ∀ e : V → K, (∀ v, e v ∈ endField φ) →
          ∑ v, e v * φ.treeVal α v.1 ∈ φ.algExpSet → e = 0 := by
        intro e he hsum
        let eNR : {v : V // ¬ v.1.length = 1} ≃ W :=
          { toFun := fun v => ⟨v.1.1, v.1.2.1, hlen1 _ v.1.2.1 v.2, v.1.2.2⟩
            invFun := fun w => ⟨⟨w.1, w.2.1, w.2.2.2⟩, by show ¬ w.1.length = 1; have := w.2.2.1; omega⟩
            left_inv := fun v => rfl
            right_inv := fun w => rfl }
        haveI : Fintype W := Fintype.ofEquiv _ eNR
        let eR : {v : V // v.1.length = 1} ≃ Fin m :=
          { toFun := fun v => ⟨v.1.1.head (isTreeVertex_ne_nil v.1.2.1), by
              obtain ⟨j, hj⟩ := List.length_eq_one_iff.1 v.2
              have h := v.1.2.1
              simp only [hj] at h ⊢
              exact h.1⟩
            invFun := fun j => ⟨⟨[j.1], hvroot j, by simp⟩, rfl⟩
            left_inv := fun v => by
              obtain ⟨j, hj⟩ := List.length_eq_one_iff.1 v.2
              apply Subtype.ext; apply Subtype.ext
              simp [hj]
            right_inv := fun j => rfl }
        have hRval : ∀ v : {v : V // v.1.length = 1}, v.1.1 = [(eR v).1] := by
          intro v
          conv_lhs => rw [← eR.symm_apply_apply v]
          rfl
        rw [← Fintype.sum_subtype_add_sum_subtype (fun v : V => v.1.length = 1)] at hsum
        set SR := ∑ v : {v : V // v.1.length = 1}, e v.1 * φ.treeVal α v.1.1 with hSR
        set SN := ∑ v : {v : V // ¬ v.1.length = 1}, e v.1 * φ.treeVal α v.1.1 with hSN
        have hSRalg : IsAlgebraic (RatFunc Fq) SR := by
          rw [← mem_algebraicClosure_iff]
          refine Subalgebra.sum_mem _ fun v _ => Subalgebra.mul_mem _
            (mem_algebraicClosure_iff.2 (hEalg _ (he _))) ?_
          rw [hRval v, hroot]
          exact mem_algebraicClosure_iff.2 (hα_alg _)
        have hSNB : SN ∈ B := by
          have : SN = (SR + SN) - SR := by ring
          rw [this]
          exact B.sub_mem (hHB _ hsum) (hkB _ hSRalg)
        -- nonroot coefficients vanish
        let e' : W → B := fun w => ⟨e (eNR.symm w).1, hkB _ (hEalg _ (he _))⟩
        let P : MvPolynomial W B :=
          ∑ w, MvPolynomial.C (e' w) * MvPolynomial.X w - MvPolynomial.C ⟨SN, hSNB⟩
        have haeval : MvPolynomial.aeval (fun w : W => φ.treeVal α w.1) P = 0 := by
          simp only [P, map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
          rw [sub_eq_zero]
          exact Fintype.sum_equiv eNR.symm _ _ (fun w => rfl)
        have hP0 : P = 0 := ih (haeval.trans (map_zero _).symm)
        have hNR : ∀ v : {v : V // ¬ v.1.length = 1}, e v.1 = 0 := by
          intro v
          have h := congrArg (fun p : MvPolynomial W B => p.coeff (Finsupp.single (eNR v) 1)) hP0
          simp only [P, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_X', MvPolynomial.coeff_C, MvPolynomial.coeff_zero] at h
          simp [Finsupp.single_left_inj one_ne_zero, e'] at h
          rw [if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, sub_zero] at h
          simpa using congrArg Subtype.val h
        have hSN0 : SN = 0 := Finset.sum_eq_zero fun v _ => by rw [hNR v, zero_mul]
        rw [hSN0, add_zero] at hsum
        have hSR0 : SR = 0 := algExpSet_inter_algebraic hP hT φ hs SR hsum hSRalg
        have hR : ∀ j : Fin m, e (eR.symm j).1 = 0 := by
          have := (Fintype.linearIndependent_iff.1 hα)
            (fun j => ⟨e (eR.symm j).1, he _⟩) (by
              rw [← hSR0, hSR, ← Equiv.sum_comp eR.symm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hRval, eR.apply_symm_apply, hroot]
              rfl)
          intro j
          simpa using congrArg Subtype.val (this j)
        funext v
        by_cases h1 : v.1.length = 1
        · have := hR (eR ⟨v, h1⟩)
          rwa [eR.symm_apply_apply] at this
        · exact hNR ⟨v, h1⟩
      have halg : ∀ v : V, IsAlgebraic (IntermediateField.adjoin B
          {z | ∃ (i' : V) (c : ℕ), c < φ.r * len i'.1 ∧ z = φ.treeOutput (φ.treeVal α i'.1) c})
          (φ.treeVal α v.1) := by
        intro v
        by_cases h1 : v.1.length = 1
        · obtain ⟨j, hj⟩ := List.length_eq_one_iff.1 h1
          have hjm : j < m := by have := v.2.1; rw [hj] at this; exact this.1
          have : φ.treeVal α v.1 = α ⟨j, hjm⟩ := by rw [hj]; exact hroot ⟨j, hjm⟩
          rw [this]
          exact (isAlgebraic_algebraMap (⟨α ⟨j, hjm⟩, hkB _ (hα_alg _)⟩ : B)).tower_top _
        · obtain ⟨hne, hv, hc⟩ := isTreeVertex_dropLast v.2.1 (hlen1 _ v.2.1 h1)
          have hmem : φ.treeVal α v.1 ∈ {z | ∃ (i' : V) (c : ℕ), c < φ.r * len i'.1 ∧
              z = φ.treeOutput (φ.treeVal α i'.1) c} :=
            ⟨⟨v.1.dropLast, hv, by have := v.2.2; simp; omega⟩, _, hc, by
              rw [← treeVal_append φ α hv, List.dropLast_append_getLast]⟩
          exact isAlgebraic_algebraMap
            (⟨_, IntermediateField.subset_adjoin _ _ hmem⟩ : IntermediateField.adjoin B _)
      have hind := outputs_algIndep_step_fintype hP hT φ hs (fun v : V => φ.treeVal α v.1)
        (fun v => len v.1) (fun v => hlen _ v.2.1) hu halg
      let g : {p : List ℕ // IsTreeVertex m φ.r len p ∧ 2 ≤ p.length ∧ p.length ≤ a + 1 + 1} →
          Σ v : V, Fin (φ.r * len v.1) := fun p =>
        ⟨⟨p.1.dropLast, (isTreeVertex_dropLast p.2.1 p.2.2.1).2.1, by
            have := p.2.2.2; simp; omega⟩,
          ⟨p.1.getLast (isTreeVertex_ne_nil p.2.1), (isTreeVertex_dropLast p.2.1 p.2.2.1).2.2⟩⟩
      have hgk : ∀ q, (g q).1.1 ++ [(g q).2.1] = q.1 := fun q => List.dropLast_append_getLast _
      have hg : Function.Injective g := by
        intro p p' hpp
        have := congrArg (fun q : Σ v : V, Fin (φ.r * len v.1) => q.1.1 ++ [q.2.1]) hpp
        simp only [hgk] at this
        exact Subtype.ext this
      convert hind.comp g hg using 1
      funext p
      simp only [Function.comp_apply, g]
      rw [← treeVal_append φ α (isTreeVertex_dropLast p.2.1 p.2.2.1).2.1,
        List.dropLast_append_getLast]
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  obtain ⟨a, ha⟩ : ∃ a, ∀ p ∈ t, p.1.length ≤ a + 1 :=
    ⟨ht.toFinset.sup fun p => p.1.length, fun p hp => by
      have := Finset.le_sup (f := fun p : {p : List ℕ // IsTreeVertex m φ.r len p ∧
        2 ≤ p.length} => p.1.length) (ht.mem_toFinset.2 hp)
      omega⟩
  let f : t → {p : List ℕ // IsTreeVertex m φ.r len p ∧ 2 ≤ p.length ∧ p.length ≤ a + 1} :=
    fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, ha _ p.2⟩
  exact (key a).comp f (fun p q h => by
    have h' : (f p).1 = (f q).1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h'))

end

end DenisAxSchanuel
