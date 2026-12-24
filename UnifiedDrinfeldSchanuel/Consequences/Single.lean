module

public import UnifiedDrinfeldSchanuel.Consequences.Counting
public import UnifiedDrinfeldSchanuel.Consequences.SingleAux
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCMain
public import UnifiedDrinfeldSchanuel.Consequences.HyperDerivExistence
public import UnifiedDrinfeldSchanuel.Consequences.IsogRel
public import UnifiedDrinfeldSchanuel.Consequences.SingleTri
public import UnifiedDrinfeldSchanuel.Consequences.ConsequencesBasic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Phase E: Drinfeld modules of every rank (`cor:single`), from `thm:main`(a)

Preprint §`sec:consequences`, "Drinfeld modules of every rank". Parent:
`mainA_drinfeld_{arith,rel}_assembly` (`Drinfeld/PhaseC.lean`, the proofs of the frozen
`mainA_drinfeld_*`). Carries `H_Pink`, `H_Tate`.

Split:
* PE-S1 (M) `normData_rank`: `r(φ^♮) · m = r(φ)`.
* PE-S2 (M) `endField_normData`: `E_{φ^♮} = E_φ^m`.
* PE-S3 (L) `gPeriod_ge_single`: one class, `g ≥ n_λ ∑_j dim C_{λj}` (period assertion of
  Proposition `columns`), carries `H_Pink`, `H_Tate`.
* PE-S4 (L) `single_DeltaN_ge`, PE-S5 (M) `single_DeltaF_ge`: `r ∑ ρ_j ≤ Δ` for the one-class
  choice (from PE-S1, PE-S2, PE-S3 and dimension bookkeeping, routes below).
* `single_rank_{arith,rel}_assembly`: proved here from the above and `mainA_*_assembly`.
* PE-S6 (L) `obs_one_isAlgebraic_exp`: at lengths one, all observations are algebraic over
  `k(ξ_i, e_φ(ξ_i))` plus `(r-1) ρ_1` quasi-logarithms (eq. `tel`, Lemma `isog`).
  Proved (opus-s67) via `obs_one_isAlgebraic_core`; setting (F) uses `Consequences/IsogRel.lean`.
* PE-S7 (L) `obs_isAlgebraic_hyperExp`: same with `e_φ^{[a]}` and `(r-1) ∑ ρ_j` coefficients
  (Lemma `tri` in rank `r`, separable coefficients). Reduced (opus-s67, `obs_isAlgebraic_hyper_core`:
  selection by decreasing length, Lemma `isog`, counting) to the open leaves
  `obsAt_tri_sep_{arith,rel}` (Lemma `tri` in rank `r` at one formal argument).
* PE-S8 (M each) `single_{exp,sep}_{arith,rel}_assembly`: PE-C1 plus PE-S6/PE-S7 plus
  `single_rank_*` (applied to the family with all lengths one for `exp`).
* PE-S9 (M, optional) `exists_hyperDeriv_sep`: non-vacuity of the third inequality.
-/

universe w

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Helper for PE-S1: `m > 0` for every `NormData` (`D_0^m = θ ≠ 1`). -/
theorem NormData.m_pos_G {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {φ : DrinfeldData Fq C}
    (N : NormData φ) : 0 < N.m := by
  rcases Nat.eq_zero_or_pos N.m with h | h
  · exfalso
    have := N.D0_pow
    rw [h, pow_zero] at this
    exact theta_ne_one_rsh (Fq := Fq) (C := C) this.symm
  · exact h

/-- **PE-S1 (M).** The normalization has rank `r/m`: `r(φ^♮) · m = r(φ)`. Route: `φ'` is
isogenous to `φ`, so has rank `r(φ)` (degrees of `P ∘ φ_T = φ'_T ∘ P`); `D^{∘m} = φ'_T`
(`D_pow`) gives `m · deg D = r(φ')` (`addCompPowG_support_top`); `φ^♮` has coefficients
`D_j^m` (`φnat_coeff`), so its top index is `deg D` (`phiCoeffsG_support`, `phiCoeffsG_top`). -/
theorem normData_rank {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (φ : DrinfeldData Fq C)
    (hs : φ.s = 1) (N : NormData φ) : N.φnat.r * N.m = φ.r := by
  have hPne : N.P ≠ 0 := fun h => by simpa [h] using N.P_zero
  rw [mul_comm, ← N.rank_eq (NormData.m_pos_G N), isMorphG_rank_eq N.P_morph hPne]

/-- **PE-S2 (M).** `E_{φ^♮} = E_φ^m = {x^m : x ∈ E_φ}` (introduction, "a Drinfeld module `φ^♮` of
rank `r/m` with separable endomorphism field `E_φ^{m}`"). Route: `sec:norm`; an endomorphism
`b` of `φ'` commuting with `D` gives `b^{(m)}` of `φ^♮`, and conversely (`midentity`); isogeny
invariance of `E` (`P` has differential one). -/
theorem endField_normData {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (hs : φ.s = 1) (N : NormData φ) :
    (endField N.φnat : Set C) = (fun x => x ^ N.m) '' (endField φ : Set C) := by
  have hE := endField_finiteDimensional_rel φ hs
  obtain ⟨k, hk⟩ := finInsepDegree_eq_ringChar_pow (endField φ) hE
  have hm : ∃ k, N.m = ringChar Fq ^ k := ⟨k, N.m_eq.trans hk⟩
  have hPne : N.P ≠ 0 := fun h => by simpa [h] using N.P_zero
  have hEq : endField N.φ' = endField φ := (endField_eq_of_isog N.P_morph hPne).symm
  obtain ⟨fr, hfr⟩ := exists_frob (C := C) N.m hm
  have h1 : endField N.φnat = IntermediateField.adjoin (RatFunc Fq)
      {y | ∃ x ∈ endField N.φ', y = x ^ N.m} := by
    show IntermediateField.adjoin (RatFunc Fq) (endDiffs N.φnat) = _
    rw [endDiffs_nat N hm]
    exact adjoin_pow_eq N.m hm _
  rw [← hEq]
  ext y
  constructor
  · intro hy
    obtain ⟨d, hd, i, j, -, rfl⟩ := endField_eq_div N.φnat_s hy
    rw [endDiffs_nat N hm] at hd
    obtain ⟨x, hx, rfl⟩ := hd
    have hD0 : N.D 0 ∈ endField N.φ' :=
      IntermediateField.subset_adjoin _ _ ⟨N.D, N.D_morph, rfl⟩
    refine ⟨x / (N.D 0 ^ j - N.D 0 ^ i),
      div_mem (IntermediateField.subset_adjoin _ _ hx) (sub_mem (pow_mem hD0 _) (pow_mem hD0 _)),
      ?_⟩
    simp only
    rw [← hfr, map_div₀, map_sub, map_pow, map_pow, hfr x, hfr (N.D 0), N.D0_pow]
  · rintro ⟨x, hx, rfl⟩
    show x ^ N.m ∈ endField N.φnat
    rw [h1]
    exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩

/-- **PE-S3 (L).** For one isogeny class the period term is at least `n_λ ∑_j dim_{E_λ} C_{λj}`
(preprint §`sec:consequences`: "the period assertion of Proposition `columns` gives
`g = n_λ ∑_j dim_{E_λ} C_{λj}` by using an adapted basis"). Route: adapted `E_λ`-basis of the
filtration `C_{λ,1} ⊇ C_{λ,2} ⊇ ⋯`; Proposition `columns` (period part) for the observations of
`ψ_λ` at the basis periods; `gPeriod` is `trdeg` of the field they generate (`g_finite`). -/
theorem gPeriod_ge_single {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (lam : Fin cd.ℓ) (hℓ : cd.ℓ = 1) :
    (cd.ψ lam).r * ∑ j ∈ Finset.Icc 1 (Finset.univ.sup cd.b),
        Module.finrank (endField (cd.ψ lam)) ↥(cd.W c 𝔭 lam j ⊓ cd.periodSpace 𝔭 lam) ≤
      cd.gPeriod c 𝔭 := by
  obtain ⟨d, ω, len, hωmem, hind, hsum⟩ := exists_adapted_periods cd c 𝔭 lam
  have hI := periods_obs_algIndep hP hT (cd.ψ lam) (cd.ψ_s lam) (classData_endField_sep cd lam)
    ω len (fun k => (hωmem k).2.1) hind
  have hmem : ∀ p : (Σ k : Fin d, Fin (len k) × Fin (cd.ψ lam).r),
      obsConst (cd.ψ lam) (len p.1) (ω p.1) (Sum.inr (Sum.inr p.2)) ∈ cd.periodField c 𝔭 :=
    fun p => IntermediateField.subset_adjoin (RatFunc Fq) _
      ⟨lam, len p.1, ω p.1, (hωmem p.1).1, (hωmem p.1).2, Sum.inr (Sum.inr p.2), rfl⟩
  have hle := gPeriod_ge_of_algIndep cd c 𝔭 _ hmem hI
  have hcard : Fintype.card (Σ k : Fin d, Fin (len k) × Fin (cd.ψ lam).r) =
      (cd.ψ lam).r * ∑ k, len k := by
    rw [Fintype.card_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  rw [← hsum, ← hcard]
  exact hle

/-- Helper for PE-S4/PE-S5: an injective `m`-th power map transports `E`-independence to
`E'`-independence when every element of `E'` is an `m`-th power of an element of `E`. -/
theorem finrank_span_le_finrank_span_frob {C R : Type*} [Field C] [Algebra (RatFunc Fq) C]
    [CommRing R] [IsDomain R] [Algebra C R]
    (E E' : IntermediateField (RatFunc Fq) C) (m : ℕ) (hm : 0 < m) (fr : R →+* R)
    (hfr : ∀ x, fr x = x ^ m) (hE' : ∀ e ∈ E', ∃ x ∈ E, x ^ m = e) (s : Set R) (hs : s.Finite) :
    Module.finrank E (Submodule.span E s) ≤ Module.finrank E' (Submodule.span E' (fr '' s)) := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent E s
  have hbfin : b.Finite := hs.subset hbs
  have : Fintype b := hbfin.fintype
  rw [← hspan, finrank_span_set_eq_card hli]
  have hinj : Function.Injective fr := by
    intro x y hxy
    have h0 : (x - y) ^ m = 0 := by rw [← hfr, map_sub, hxy, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff hm.ne' |>.1 h0)
  have hsm : ∀ (F' : IntermediateField (RatFunc Fq) C) (a : F') (x : R),
      a • x = algebraMap C R (a : C) * x := fun _ a x => Algebra.smul_def (a : C) x
  have hli' : LinearIndependent E' (fun i : b => fr (i : R)) := by
    rw [linearIndependent_iff']
    intro t g hg i hi
    choose e he using fun i : b => hE' (g i) (g i).2
    let g' : b → E := fun i => ⟨e i, (he i).1⟩
    have h1 : ∑ i ∈ t, g' i • (i : R) = 0 := by
      apply hinj
      rw [map_zero, map_sum, ← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsm, hsm, hfr, hfr, mul_pow, ← map_pow]
      congr 2
      exact (he j).2
    have h2 := (linearIndependent_iff'.1 hli) t g' h1 i hi
    apply Subtype.ext
    rw [← (he i).2]
    have : e i = 0 := congrArg Subtype.val h2
    rw [this, zero_pow hm.ne']
    rfl
  rw [Set.toFinset_card, ← finrank_span_eq_card hli']
  haveI : FiniteDimensional E' (Submodule.span E' (fr '' s)) :=
    FiniteDimensional.span_of_finite E' (hs.image fr)
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i, hbs i.2, rfl⟩

/-- Helper for PE-S4/PE-S5: `dCount W ⊥ = dim W`. -/
theorem dCount_bot {E M : Type*} [Field E] [AddCommGroup M] [Module E M] (W : Submodule E M) :
    dCount W ⊥ = Module.finrank E W := by
  unfold dCount
  exact (Submodule.quotEquivOfEqBot _ (by simp)).finrank_eq

/-- Helper: `∑_{j=1}^N f j = ∑_{j<N} f (j+1)`. -/
theorem sum_Icc_one_eq_sum_range (f : ℕ → ℕ) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ j ∈ Finset.range N, f (j + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- Helper: block counting, `m ∑_{k<L} a_k ≤ ∑_{j<mL} g_j` if `a_k ≤ g_{mk+t}` for `t < m`. -/
theorem mul_sum_le_sum_blocks (a g : ℕ → ℕ) (m L : ℕ)
    (h : ∀ k < L, ∀ t < m, a k ≤ g (m * k + t)) :
    m * ∑ k ∈ Finset.range L, a k ≤ ∑ j ∈ Finset.range (m * L), g j := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, Nat.mul_succ, Finset.sum_range_add]
    refine Nat.add_le_add (ih fun k hk t ht => h k (by omega) t ht) ?_
    have := Finset.card_nsmul_le_sum (Finset.range m) (fun t => g (m * L + t)) (a L)
      (fun t ht => h L (by omega) t (Finset.mem_range.1 ht))
    simpa [mul_comm] using this

/-- Helper for PE-S4/PE-S5 (shared bookkeeping). For a single module there are normalizations and
at most one class with `r ∑_j ρ_j ≤ ∑_λ n_λ ∑_j dim W_{λj}`. Route: one class `ψ = φ^♮`, isogenies
the identity, so `u_i = ξ_i^m`; the `m`-th power map transports `E`-independence to
`E^m = E_λ`-independence (PE-S2), each level is repeated `m` times, `n_λ m = r` (PE-S1). -/
theorem single_classData_le {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    ∃ (N : ∀ i, NormData (F.φ i)) (cd : ClassData F N),
      φ.r * F.singleSum φ c 𝔭 ≤ ∑ lam, (cd.ψ lam).r * ∑ j ∈ Finset.Icc 1 (Finset.univ.sup cd.b),
        Module.finrank (endField (cd.ψ lam)) (cd.W c 𝔭 lam j) ∧ cd.ℓ ≤ 1 := by
  obtain ⟨n, φF, l, lpos⟩ := F
  have : φF = fun _ => φ := funext hφ
  subst this
  obtain ⟨N0⟩ := exists_normData φ hs
  refine ⟨fun _ => N0, ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨⟨0, Fin.elim0, fun b => b.elim0, Fin.elim0, fun b => b.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun b => b.elim0⟩, ?_⟩
    exact ⟨by simp [Family.singleSum], by simp⟩
  let cd : ClassData (⟨n, fun _ => φ, l, lpos⟩ : Family Fq C) (fun _ => N0) :=
    { ℓ := 1, cls := fun _ => 0, cls_surj := fun b => ⟨⟨0, hn⟩, Subsingleton.elim _ _⟩,
      ψ := fun _ => N0.φnat, ψ_s := fun _ => N0.φnat_s, iso := fun _ => addIdG,
      iso_morph := fun _ => (isMorphG_id _ N0.φnat_s).1,
      iso_ne := fun _ => (isMorphG_id _ N0.φnat_s).2,
      sep := fun a b h => absurd (Subsingleton.elim a b) h }
  refine ⟨cd, ?_⟩
  let F : Family Fq C := ⟨n, fun _ => φ, l, lpos⟩
  have hm := NormData.m_pos_G N0
  -- `m` is a power of `p`, so `x ↦ x^m` is a ring endomorphism of `S`
  obtain ⟨k, hk⟩ := finInsepDegree_eq_ringChar_pow (endField φ) (endField_finiteDimensional_rel φ hs)
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have : IsDomain (F.S 𝔭) := Ideal.Quotient.isDomain 𝔭
  have : CharP (F.S 𝔭) (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap C (F.S 𝔭)).injective (ringChar Fq)
  have : ExpChar (F.S 𝔭) (ringChar Fq) := ExpChar.prime hp
  let fr : F.S 𝔭 →+* F.S 𝔭 := iterateFrobenius (F.S 𝔭) (ringChar Fq) k
  have hfr : ∀ x, fr x = x ^ N0.m := fun x => by
    rw [iterateFrobenius_def, N0.m_eq, hk]
  have hE' : ∀ e ∈ endField N0.φnat, ∃ x ∈ endField φ, x ^ N0.m = e := by
    intro e he
    have : e ∈ (endField N0.φnat : Set C) := he
    rw [endField_normData φ hs N0] at this
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x, hx, rfl⟩
  -- the bookkeeping
  have hbsup : N0.m * Finset.univ.sup F.l ≤ Finset.univ.sup cd.b := by
    obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ F.l
    rw [hi0]
    exact Finset.le_sup (f := cd.b) (Finset.mem_univ i0)
  have hkey : ∀ kk t, t < N0.m → F.argSpanRank (endField φ) c 𝔭 (kk + 1) ≤
      Module.finrank (endField N0.φnat) (cd.W c 𝔭 0 (N0.m * kk + t + 1)) := by
    intro kk t ht
    set s : Set (F.S 𝔭) := {y | ∃ i, kk + 1 ≤ F.l i ∧ y = F.xi c 𝔭 i}
    have hsfin : s.Finite :=
      (Set.finite_range (F.xi c 𝔭)).subset (by rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩)
    refine (finrank_span_le_finrank_span_frob (endField φ) (endField N0.φnat) N0.m hm fr hfr
      hE' s hsfin).trans ?_
    have hWfin : ({y | ∃ i, cd.cls i = 0 ∧ N0.m * kk + t + 1 ≤ cd.b i ∧
        y = cd.u c 𝔭 i} : Set (F.S 𝔭)).Finite :=
      (Set.finite_range (cd.u c 𝔭)).subset (by rintro _ ⟨i, -, -, rfl⟩; exact ⟨i, rfl⟩)
    have : FiniteDimensional (endField N0.φnat) (cd.W c 𝔭 0 (N0.m * kk + t + 1)) :=
      FiniteDimensional.span_of_finite _ hWfin
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨i, Subsingleton.elim _ _, ?_, ?_⟩
    · show N0.m * kk + t + 1 ≤ N0.m * F.l i
      have := Nat.mul_le_mul_left N0.m hi
      rw [Nat.mul_succ] at this
      omega
    · show fr _ = algebraMap C (F.S 𝔭) (addIdG 0) * _
      rw [hfr]
      simp [addIdG]
      rfl
  have hsum : N0.m * F.singleSum φ c 𝔭 ≤
      ∑ j ∈ Finset.Icc 1 (Finset.univ.sup cd.b), Module.finrank (endField N0.φnat) (cd.W c 𝔭 0 j) := by
    unfold Family.singleSum
    rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]
    refine (mul_sum_le_sum_blocks _ (fun j => Module.finrank (endField N0.φnat) (cd.W c 𝔭 0 (j + 1))) _ _
      fun kk _ t ht => hkey kk t ht).trans ?_
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hbsup)
  have hr := normData_rank φ hs N0
  refine ⟨?_, le_rfl⟩
  show φ.r * _ ≤ ∑ lam : Fin 1, _
  rw [Fin.sum_univ_one, ← hr, mul_assoc]
  exact Nat.mul_le_mul_left _ hsum

/-- Helper for PE-S4: `dim W = dim (W ∩ P) + d(W, P)` for finite-dimensional `W`. -/
theorem finrank_eq_inf_add_dCount {E M : Type*} [Field E] [AddCommGroup M] [Module E M]
    (W P : Submodule E M) [FiniteDimensional E W] :
    Module.finrank E W = Module.finrank E ↥(W ⊓ P) + dCount W P := by
  unfold dCount
  rw [← Submodule.finrank_quotient_add_finrank (P.comap W.subtype), add_comm,
    (Submodule.equivMapOfInjective W.subtype W.injective_subtype (P.comap W.subtype)).finrank_eq,
    Submodule.map_comap_subtype]

/-- **PE-S4 (L).** For a single module there is a choice of normalizations and classes with
`r ∑_j ρ_j ≤ Δ` (setting (N)). Route: `exists_normData` for `φ` (one `N₀`, transported along `hφ`);
one class `ψ = φ^♮`, isogenies the identity (`isMorphG_id`), so `u_i = ξ_i^m`; the `m`-th power
map `S → S` is an injective ring map, semilinear for `E → E^m = E_λ` (PE-S2), so
`dim_{E_λ} W_{λj} = ρ_{⌈j/m⌉}` and `∑_{j ≤ m max l} dim W_{λj} = m ∑_j ρ_j`;
`dim W = dim (W ∩ P) + d` (`dCount`, finite-dimensional quotients); PE-S3; `n_λ m = r` (PE-S1). -/
theorem single_DeltaN_ge {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (φ : DrinfeldData Fq K) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    ∃ (N : ∀ i, NormData (F.φ i)) (cd : ClassData F N),
      φ.r * F.singleSum φ c 𝔭 ≤ cd.DeltaN c 𝔭 := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  obtain ⟨N, cd, hle, hℓ⟩ := single_classData_le F φ hs hφ c 𝔭
  refine ⟨N, cd, hle.trans ?_⟩
  have hdec : ∀ lam j, Module.finrank (endField (cd.ψ lam)) (cd.W c 𝔭 lam j) =
      Module.finrank (endField (cd.ψ lam)) ↥(cd.W c 𝔭 lam j ⊓ cd.periodSpace 𝔭 lam) +
        dCount (cd.W c 𝔭 lam j) (cd.periodSpace 𝔭 lam) := fun lam j => by
    have := cd.W_finiteDimensional c 𝔭 lam j
    exact finrank_eq_inf_add_dCount _ _
  have hg : ∑ lam, (cd.ψ lam).r * ∑ j ∈ Finset.Icc 1 (Finset.univ.sup cd.b),
      Module.finrank (endField (cd.ψ lam)) ↥(cd.W c 𝔭 lam j ⊓ cd.periodSpace 𝔭 lam) ≤
      cd.gPeriod c 𝔭 := by
    rcases Nat.lt_or_ge cd.ℓ 1 with h | h
    · rw [Finset.sum_eq_zero fun lam _ => absurd lam.2 (by omega)]
      exact Nat.zero_le _
    · have h1 : cd.ℓ = 1 := by omega
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun lam _ hne => absurd (Fin.ext (by omega)) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      exact gPeriod_ge_single hP hT F (fun i => (hφ i).symm ▸ hs) N cd c 𝔭 _ h1
  unfold ClassData.DeltaN sumD
  simp only [hdec, Finset.sum_add_distrib, mul_add]
  exact Nat.add_le_add_right hg _

/-- **PE-S5 (M).** Setting (F) analogue of PE-S4 (`P_λ = 0`, `g = 0`, so `d_{λj} = dim W_{λj}`;
no `H_Pink`/`H_Tate` needed for this bookkeeping). -/
theorem single_DeltaF_ge {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    ∃ (N : ∀ i, NormData (F.φ i)) (cd : ClassData F N),
      φ.r * F.singleSum φ (fun _ => 0) 𝔭 ≤ cd.DeltaF (fun _ => (0 : C)) 𝔭 := by
  obtain ⟨N, cd, hle, -⟩ := single_classData_le F φ hs hφ (fun _ => 0) 𝔭
  refine ⟨N, cd, hle.trans (le_of_eq ?_)⟩
  simp only [ClassData.DeltaF, sumD, dCount_bot]

/-- Assembly of `single_rank_arith` (`cor:single`, first inequality, (N)). -/
theorem single_rank_arith_assembly {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (φ : DrinfeldData Fq K) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx, s.card = h + φ.r * F.singleSum φ c 𝔭 ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  obtain ⟨N, cd, hle⟩ := single_DeltaN_ge hP hT F φ hs hφ c 𝔭
  obtain ⟨s, hs', hind⟩ := mainA_drinfeld_arith_assembly hP hT F
    (fun i => (hφ i).symm ▸ hs) N cd c 𝔭 h hh
  exact exists_algIndep_subfamily_card _ s hind _ (by omega)

/-- Assembly of `single_rank_rel` (`cor:single`, first inequality, (F)). -/
theorem single_rank_rel_assembly {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx, s.card = h + φ.r * F.singleSum φ (fun _ => 0) 𝔭 ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  obtain ⟨N, cd, hle⟩ := single_DeltaF_ge F φ hs hφ 𝔭
  obtain ⟨s, hs', hind⟩ := mainA_drinfeld_rel_assembly hP hT F
    (fun i => (hφ i).symm ▸ hs) N cd 𝔭 h hh
  exact exists_algIndep_subfamily_card _ s hind _ (by omega)

/-- The family `F` with all lengths replaced by `1` (same inputs and modules, same `S`, `L`). -/
def Family.lenOne {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C) :
    Family Fq C := ⟨F.n, F.φ, fun _ => 1, fun _ => Nat.one_pos⟩

/-- Helper for PE-S6/PE-S7 (eq. `tel`, coefficientwise, any field):
`∑_{j<r} κ_{j+1} · colCoeff 0 j = expCoeff - input`. -/
theorem colCoeff_tel_coeff {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (m : ℕ) :
    ∑ j : Fin φ.r, φ.κ (j.1 + 1) * φ.colCoeff 0 j.1 m =
      φ.expCoeff m - (DrinfeldData.inputCoeff m : C) := by
  classical
  cases m with
  | zero =>
    simp [DrinfeldData.colCoeff, DrinfeldData.expCoeff, DrinfeldData.inputCoeff]
  | succ n =>
    have hin : (DrinfeldData.inputCoeff (n + 1) : C) = 0 := by
      simp [DrinfeldData.inputCoeff]
    have hfilt : (Finset.range φ.r).filter (fun j => j + 1 ≤ n + 1) =
        Finset.range (min (n + 1) φ.r) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    refine (Finset.sum_range (fun j => φ.κ (j + 1) * φ.colCoeff 0 j (n + 1))).symm.trans ?_
    rw [hin, sub_zero, DrinfeldData.expCoeff, ← hfilt, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [DrinfeldData.colCoeff, zero_add, pow_one]
    split_ifs with h
    · rw [show n + 1 - (j + 1) = n - j by omega, div_eq_mul_inv]
      ring
    · simp

/-- Helper for PE-S6a (proved, opus-s67; eq. `tel` for the observations of length one at a formal
argument, setting (N)): `∑_j κ_{j+1} F_j(ξ) = e_φ(ξ) - ξ` in `L`. Route: `valAt_arith_eq`
(`obsAt = ιL (Tot a x)`), `Tot_const_mul`, `Tot_sum` and `Tot_add'` (summability from
`EntG_colCoeff`, `EntG_expCoeff`, `EntG_inputCoeff`; pass `(Fq := Fq)` explicitly), then
`colCoeff_tel_coeff`. (The summability side conditions are stated as explicit `have`s: leaving
the implicit coefficient sequence of `EntG.sum` to unification times out in `whnf`.) -/
theorem obsAt_tel_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] (φ : DrinfeldData Fq K)
    (hs : φ.s = 1) (x : FormalArg K n) :
    ∑ j : Fin φ.r, algebraMap K (LL K n 𝔭) (φ.κ (j.1 + 1)) *
        obsAt arithEv1 𝔭 φ 1 x (Sum.inr (Sum.inr (⟨0, Nat.one_pos⟩, j))) =
      obsAt arithEv1 𝔭 φ 1 x (Sum.inr (Sum.inl ())) - obsAt arithEv1 𝔭 φ 1 x (Sum.inl ()) := by
  simp only [obsAt, valAt_arith_eq 𝔭 φ hs, algebraMap_LL_eq_ιL, ← map_mul, ← map_sum,
    ← map_sub]
  congr 1
  have h1 : ∑ j : Fin φ.r, MvPowerSeries.C (φ.κ (j.1 + 1)) * Tot Fq (φ.colCoeff 0 j.1) x =
      Tot Fq (fun m => ∑ j : Fin φ.r, φ.κ (j.1 + 1) * φ.colCoeff 0 j.1 m) x := by
    have hsum : ∀ j ∈ (Finset.univ : Finset (Fin φ.r)),
        Summable fun m => φ.κ (j.1 + 1) * φ.colCoeff 0 j.1 m * x.c ^ (Fintype.card Fq ^ m) :=
      fun j _ => (EntG_colCoeff φ hs 0 j.1).const_mul (Fq := Fq) _ x.c
    rw [Tot_sum (Fq := Fq) Finset.univ (fun (j : Fin φ.r) m => φ.κ (j.1 + 1) * φ.colCoeff 0 j.1 m) x
      hsum]
    exact Finset.sum_congr rfl fun j _ => (Tot_const_mul (Fq := Fq) _ _ x).symm
  have h2 : Tot Fq φ.expCoeff x =
      Tot Fq (fun m => ∑ j : Fin φ.r, φ.κ (j.1 + 1) * φ.colCoeff 0 j.1 m) x +
        Tot Fq DrinfeldData.inputCoeff x := by
    have hA : Summable fun m => (∑ j : Fin φ.r, φ.κ (j.1 + 1) * φ.colCoeff 0 j.1 m) *
        x.c ^ (Fintype.card Fq ^ m) := by
      simp only [Finset.sum_mul]
      exact summable_sum fun j _ => (EntG_colCoeff φ hs 0 j.1).const_mul (Fq := Fq) _ x.c
    have hB : Summable fun m => (DrinfeldData.inputCoeff m : K) * x.c ^ (Fintype.card Fq ^ m) :=
      EntG_inputCoeff (Fq := Fq) x.c
    rw [← Tot_add' (Fq := Fq) x hA hB]
    congr 1
    funext m
    rw [colCoeff_tel_coeff, sub_add_cancel]
  rw [h1, h2, add_sub_cancel_right]

/-- Helper for PE-S6/PE-S7: if every element of `S` is algebraic over `k(G)`, then so is every
element algebraic over `k(S)` (transitivity of algebraicity, set form). -/
theorem mem_acl_of_isAlgebraic_adjoin {k L : Type*} [Field k] [Field L] [Algebra k L]
    {G S : Set L} (hS : S ⊆ algebraicClosure (IntermediateField.adjoin k G) L) {z : L}
    (hz : IsAlgebraic (IntermediateField.adjoin k S) z) :
    z ∈ algebraicClosure (IntermediateField.adjoin k G) L := by
  obtain ⟨p, hp0, hpz⟩ := hz
  have hle : IntermediateField.adjoin k S ≤
      (algebraicClosure (IntermediateField.adjoin k G) L).restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 hS
  refine mem_algClosure_of_root (p := p.map (algebraMap _ L)) ?_ (fun i => ?_) ?_
  · exact (Polynomial.map_ne_zero_iff (algebraMap (IntermediateField.adjoin k S) L).injective).2 hp0
  · rw [Polynomial.coeff_map]
    exact hle (p.coeff i).2
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hpz

/-- Helper for PE-S6/PE-S7: values at two formal arguments with the same image in `S` agree, for
any choice `ev1` of constant parts (`𝔭` prime). The proof of `valAt_congr_arith` uses no norm. -/
theorem valAt_congr_toS {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (ev1 : ℕ → (ℕ → C) → C → C) {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    (ψ : DrinfeldData Fq C) (x y : FormalArg C n) (hxy : x.toS 𝔭 = y.toS 𝔭) (a : ℕ → C) :
    valAt ev1 𝔭 ψ.Q0 a x = valAt ev1 𝔭 ψ.Q0 a y := by
  have hz : MvPowerSeries.C x.c + x.f - (MvPowerSeries.C y.c + y.f) ∈ 𝔭 := by
    apply Ideal.Quotient.eq.1
    rw [map_add, map_add]
    exact hxy
  have hc : x.c = y.c := by
    by_contra hne
    apply Ideal.IsPrime.ne_top ‹_›
    apply Ideal.eq_top_of_isUnit_mem _ hz
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simpa [x.f_zero, y.f_zero, sub_eq_zero] using hne
  refine valAt_congr_core _ 𝔭 ψ x y hc ?_ a
  rw [hc] at hz
  simpa using hz

/-- Helper for PE-S6/PE-S7: observations at two formal arguments with the same image in `S`
agree. -/
theorem obsAt_congr_toS {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (ev1 : ℕ → (ℕ → C) → C → C) {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    (ψ : DrinfeldData Fq C) (len : ℕ) (x y : FormalArg C n) (hxy : x.toS 𝔭 = y.toS 𝔭)
    (idx : ObsIdxAt ψ len) : obsAt ev1 𝔭 ψ len x idx = obsAt ev1 𝔭 ψ len y idx := by
  rcases idx with _ | _ | ⟨a, j⟩ <;> exact valAt_congr_toS ev1 𝔭 ψ x y hxy _

/-- Helper for PE-S6a/b (core, any setting): the projection argument of `cor:single` at length
one, from eq. `tel` (`htel`) and Lemma `isog` for `E`-linear combinations (`hisog`). -/
theorem obs_one_isAlgebraic_core {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hφ : ∀ i, F.φ i = φ)
    (ev : ℕ → (ℕ → C) → Fin F.n → C) (ev1 : ℕ → (ℕ → C) → C → C) (c : Fin F.n → C)
    (hev : ∀ Q a i, ev Q a i = ev1 Q a (c i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (htel : ∀ x : FormalArg C F.n, ∑ j : Fin φ.r, algebraMap C (LL C F.n 𝔭) (φ.κ (j.1 + 1)) *
        obsAt ev1 𝔭 φ 1 x (Sum.inr (Sum.inr (⟨0, Nat.one_pos⟩, j))) =
      obsAt ev1 𝔭 φ 1 x (Sum.inr (Sum.inl ())) - obsAt ev1 𝔭 φ 1 x (Sum.inl ()))
    (hisog : ∀ (k : ℕ) (e : Fin k → C), (∀ t, e t ∈ endField φ) →
      ∀ (x : Fin k → FormalArg C F.n) (idx : ObsIdxAt φ 1),
      IsAlgebraic (IntermediateField.adjoin (RatFunc Fq)
        {y | ∃ (t : Fin k) (j : ObsIdxAt φ 1), y = obsAt ev1 𝔭 φ 1 (x t) j})
        (obsAt ev1 𝔭 φ 1 (FormalArg.lin e x) idx))
    (G0 : Set (F.L 𝔭)) (hG0in : ∀ i, F.obs ev 𝔭 ⟨i, Sum.inl ()⟩ ∈ G0)
    (hG0ex : ∀ i, F.obs ev 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩ ∈ G0) :
    ∃ T : Finset (F.L 𝔭), T.card ≤ (φ.r - 1) * F.argSpanRank (endField φ) c 𝔭 1 ∧
      ∀ j : F.lenOne.ObsIdx, IsAlgebraic
        (IntermediateField.adjoin (RatFunc Fq) (G0 ∪ (T : Set (F.L 𝔭))))
        (show F.L 𝔭 from F.lenOne.obs ev 𝔭 j) := by
  classical
  set E := endField φ
  -- basis selection
  have hspan : Submodule.span E {y : F.S 𝔭 | ∃ i, 1 ≤ F.l i ∧ y = F.xi c 𝔭 i} =
      Submodule.span E (Set.range (F.xi c 𝔭)) := by
    congr 1; ext y; constructor
    · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, F.l_pos i, rfl⟩
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent E (Set.range (F.xi c 𝔭))
  obtain ⟨u, hu, huinj⟩ := Set.exists_image_eq_injOn_of_subset_range hbsub
  set J : Finset (Fin F.n) := (Set.toFinite u).toFinset
  have hJu : (J : Set (Fin F.n)) = u := (Set.toFinite u).coe_toFinset
  have : Fintype b := ((Set.finite_range _).subset hbsub).fintype
  have hJcard : J.card = F.argSpanRank E c 𝔭 1 := by
    have h1 : Module.finrank E (Submodule.span E b) = b.toFinset.card :=
      finrank_span_set_eq_card hbli
    have h2 : J.image (F.xi c 𝔭) = b.toFinset := by
      ext y; simp [J, ← hu]
    rw [Family.argSpanRank, hspan, ← hbspan, h1, ← h2,
      Finset.card_image_of_injOn (by rw [hJu]; exact huinj)]
  have hmemJ : ∀ i, F.xi c 𝔭 i ∈ Submodule.span E (F.xi c 𝔭 '' (J : Set (Fin F.n))) := by
    intro i
    rw [hJu, hu, hbspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  -- the adjoined set
  have hr : φ.r - 1 < φ.r := Nat.sub_lt φ.r_pos Nat.one_pos
  let col : FormalArg C F.n → Fin φ.r → LL C F.n 𝔭 := fun x j =>
    obsAt ev1 𝔭 φ 1 x (Sum.inr (Sum.inr (⟨0, Nat.one_pos⟩, j)))
  let T : Finset (F.L 𝔭) := (J ×ˢ (Finset.univ : Finset (Fin (φ.r - 1)))).image
    (fun p => col (F.arg c p.1) ⟨p.2.1, lt_of_lt_of_le p.2.2 (Nat.sub_le _ _)⟩)
  refine ⟨T, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hJcard, Nat.mul_comm]
  set G : Set (F.L 𝔭) := G0 ∪ (T : Set (F.L 𝔭)) with hG
  set M := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) G) (F.L 𝔭)
  have hgen : ∀ z ∈ G, z ∈ M := fun z hz =>
    acl_of_mem_adjoin (IntermediateField.subset_adjoin _ _ hz)
  have halgM : ∀ z : F.L 𝔭, IsAlgebraic (RatFunc Fq) z → z ∈ M := fun z hz =>
    mem_algebraicClosure_iff.2 (hz.tower_top _)
  -- generators at the inputs
  have hin : ∀ i, obsAt ev1 𝔭 φ 1 (F.arg c i) (Sum.inl ()) ∈ M := by
    intro i
    have h := hG0in i
    rw [F.obs_eq_obsAt ev ev1 c hev 𝔭 i (Sum.inl ())] at h
    refine hgen _ (Or.inl ?_)
    convert h using 1
    simp only [obsAt, hφ i]
  have hex : ∀ i, obsAt ev1 𝔭 φ 1 (F.arg c i) (Sum.inr (Sum.inl ())) ∈ M := by
    intro i
    have h := hG0ex i
    rw [F.obs_eq_obsAt ev ev1 c hev 𝔭 i (Sum.inr (Sum.inl ()))] at h
    refine hgen _ (Or.inl ?_)
    convert h using 1
    simp only [obsAt, hφ i]
  have hcolT : ∀ i ∈ J, ∀ j : Fin φ.r, j.1 < φ.r - 1 → col (F.arg c i) j ∈ M := by
    intro i hi j hj
    refine hgen _ (Or.inr ?_)
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨(i, ⟨j.1, hj⟩), Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩, rfl⟩
  -- Claim A: all observations at retained inputs
  have hA : ∀ i ∈ J, ∀ idx : ObsIdxAt φ 1, obsAt ev1 𝔭 φ 1 (F.arg c i) idx ∈ M := by
    intro i hi idx
    rcases idx with ⟨⟩ | ⟨⟩ | ⟨a, j⟩
    · exact hin i
    · exact hex i
    obtain rfl : a = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
    show col (F.arg c i) j ∈ M
    by_cases hj : j.1 < φ.r - 1
    · exact hcolT i hi j hj
    have hjl : j = ⟨φ.r - 1, hr⟩ := by
      have h4 := j.2
      exact Fin.ext (by simp only; omega)
    subst hjl
    set jl : Fin φ.r := ⟨φ.r - 1, hr⟩
    set κ' : Fin φ.r → F.L 𝔭 := fun j => algebraMap C (LL C F.n 𝔭) (φ.κ (j.1 + 1))
    have htel' := htel (F.arg c i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jl)] at htel'
    have hκ0 : κ' jl ≠ 0 := by
      simp only [κ', jl, Nat.sub_add_cancel φ.r_pos]
      exact (map_ne_zero _).2 φ.κ_top
    have hκM : ∀ j, κ' j ∈ M := fun j => halgM _ ((φ.κ_alg _).algebraMap)
    have heq : col (F.arg c i) jl = (κ' jl)⁻¹ * ((obsAt ev1 𝔭 φ 1 (F.arg c i) (Sum.inr (Sum.inl ())) -
        obsAt ev1 𝔭 φ 1 (F.arg c i) (Sum.inl ())) -
        ∑ j ∈ Finset.univ.erase jl, κ' j * col (F.arg c i) j) := by
      rw [← htel']
      field_simp
      ring
    rw [heq]
    refine mul_mem (inv_mem (hκM _)) (sub_mem (sub_mem (hex i) (hin i)) (sum_mem fun j hj => ?_))
    refine mul_mem (hκM _) (hcolT i hi j ?_)
    have := Finset.ne_of_mem_erase hj
    have h3 : j.1 ≠ φ.r - 1 := fun h => this (Fin.ext h)
    have h4 := j.2
    omega
  -- Claim B: all inputs
  have hB : ∀ i, ∀ idx : ObsIdxAt φ 1, obsAt ev1 𝔭 φ 1 (F.arg c i) idx ∈ M := by
    intro i idx
    obtain ⟨t, htJ, cf, hcf⟩ := (Submodule.mem_span_image_iff_exists_fun E).1 (hmemJ i)
    let σ := t.equivFin.symm
    let e : Fin t.card → C := fun s => (cf (σ s) : C)
    let x : Fin t.card → FormalArg C F.n := fun s => F.arg c (σ s)
    have hlin : (FormalArg.lin e x).toS 𝔭 = (F.arg c i).toS 𝔭 := by
      rw [FormalArg.toS_lin]
      change _ = F.xi c 𝔭 i
      rw [← hcf, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun s _ => ?_
      show algebraMap C _ (e s) * (x s).toS 𝔭 = (cf (σ s) : C) • F.xi c 𝔭 (σ s)
      exact (Algebra.smul_def (cf (σ s) : C) (F.xi c 𝔭 (σ s))).symm
    rw [obsAt_congr_toS ev1 𝔭 φ 1 (F.arg c i) (FormalArg.lin e x) hlin.symm]
    refine mem_acl_of_isAlgebraic_adjoin ?_ (hisog t.card e (fun s => (cf (σ s)).2) x idx)
    rintro _ ⟨s, j, rfl⟩
    exact hA _ (htJ (σ s).2) j
  -- conclusion
  rintro ⟨i, idx⟩
  apply mem_algebraicClosure_iff.1
  show F.lenOne.obs ev 𝔭 ⟨i, idx⟩ ∈ M
  rw [F.lenOne.obs_eq_obsAt ev ev1 c hev 𝔭 i idx]
  have key : ∀ (ψ : DrinfeldData Fq C) (_ : ψ = φ) (idx : ObsIdxAt ψ 1),
      obsAt ev1 𝔭 ψ 1 (F.arg c i) idx ∈ M := by
    rintro ψ rfl idx
    exact hB i idx
  exact key (F.φ i) (hφ i) idx

/-- Helper for PE-S6b (eq. `tel` for the observations of length one at a formal argument,
setting (F)): `∑_j κ_{j+1} F_j(ξ) = e_φ(ξ) - ξ` in `L`. Route: constant parts vanish, `addSubst`
is linear in the coefficients (`addSubst_const_mul`, `addSubst_sum_coeff`, `addSubst_add_coeff`),
then `colCoeff_tel_coeff`. -/
theorem obsAt_tel_rel {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (φ : DrinfeldData Fq C)
    (hs : φ.s = 1) (x : FormalArg C n) :
    ∑ j : Fin φ.r, algebraMap C (LL C n 𝔭) (φ.κ (j.1 + 1)) *
        obsAt relEv1 𝔭 φ 1 x (Sum.inr (Sum.inr (⟨0, Nat.one_pos⟩, j))) =
      obsAt relEv1 𝔭 φ 1 x (Sum.inr (Sum.inl ())) - obsAt relEv1 𝔭 φ 1 x (Sum.inl ()) := by
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  simp only [obsAt, valAt, relEv1, map_zero, zero_add, hQ, algebraMap_LL_eq_ιL]
  change ∑ j : Fin φ.r, ιL 𝔭 (MvPowerSeries.C (φ.κ (j.1 + 1))) *
      ιL 𝔭 (addSubst (Fintype.card Fq) (φ.colCoeff 0 j.1) x.f) =
    ιL 𝔭 (addSubst (Fintype.card Fq) φ.expCoeff x.f) -
      ιL 𝔭 (addSubst (Fintype.card Fq) DrinfeldData.inputCoeff x.f)
  simp only [← map_mul, ← map_sum, ← map_sub]
  congr 1
  have h1 : ∑ j : Fin φ.r, MvPowerSeries.C (φ.κ (j.1 + 1)) *
      addSubst (Fintype.card Fq) (φ.colCoeff 0 j.1) x.f =
      addSubst (Fintype.card Fq) (fun m => ∑ j : Fin φ.r, φ.κ (j.1 + 1) * φ.colCoeff 0 j.1 m) x.f := by
    rw [addSubst_sum_coeff (Fq := Fq)]
    exact Finset.sum_congr rfl fun j _ => (addSubst_const_mul (Fq := Fq) _ _ _).symm
  have h2 : φ.expCoeff = (fun m => ∑ j : Fin φ.r, φ.κ (j.1 + 1) * φ.colCoeff 0 j.1 m) +
      DrinfeldData.inputCoeff := by
    funext m
    rw [Pi.add_apply, colCoeff_tel_coeff, sub_add_cancel]
  rw [h1, h2, addSubst_add_coeff (Fq := Fq), add_sub_cancel_right]

/-- Helper for PE-S6b (Lemma `isog`, last assertion, setting (F)): the setting (F) analogue
of `isog_lincomb_obs`. Proof: `isog_lincomb_obs_rel_proof` (`Consequences/IsogRel.lean`, a port of
the setting (N) chain with formal parts only). -/
theorem isog_lincomb_obs_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {φ : DrinfeldData Fq C} (hs : φ.s = 1)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    {k : ℕ} (e : Fin k → C) (he : ∀ i, e i ∈ endField φ) (x : Fin k → FormalArg C n)
    (l : Fin k → ℕ) (len : ℕ) (hl : ∀ i, len ≤ l i) (idx : ObsIdxAt φ len) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc Fq)
      {y | ∃ (i : Fin k) (j : ObsIdxAt φ (l i)), y = obsAt relEv1 𝔭 φ (l i) (x i) j})
      (obsAt relEv1 𝔭 φ len (FormalArg.lin e x) idx) :=
  isog_lincomb_obs_rel_proof 𝔭 hs e he x l len hl idx

/-- **PE-S6a (L). Projection to `(ξ, e_φ(ξ))` at length one.** All observations of
length one (`F.lenOne`) are algebraic over `k(ξ_i, e_φ(ξ_i) : i)` with at most `(r - 1) ρ_1`
further elements adjoined. Route (proof of `cor:single`): choose `J` with `{ξ_i : i ∈ J}` an
`E`-basis of the span (`#J = ρ_1`); adjoin `F_1(ξ_i), …, F_{r-1}(ξ_i)` for `i ∈ J`; `F_r(ξ_i)` by
eq. `tel` (`∑_j κ_j F_j = e_φ - id`, `κ_r ≠ 0`); for `i ∉ J`, `ξ_i = ∑ e_{i'} ξ_{i'}` with `e ∈ E`,
and Lemma `isog` (`isog_lincomb_obs`) gives `𝒴_{φ,1}(ξ_i)` algebraic over
`k̄(𝒴_{φ,1}(ξ_{i'}) : i' ∈ J)`; `k̄/k` is algebraic. -/
theorem obs_one_isAlgebraic_exp_arith {C : Type w} [NormedField C] [Algebra (RatFunc Fq) C] [CinfField Fq C]
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    ∃ T : Finset (F.L 𝔭), T.card ≤ (φ.r - 1) * F.argSpanRank (endField φ) c 𝔭 1 ∧
      ∀ j : F.lenOne.ObsIdx, IsAlgebraic
        (IntermediateField.adjoin (RatFunc Fq)
          (Set.range (fun j : Fin F.n ⊕ Fin F.n => match j with
            | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
            | Sum.inr i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩) ∪ (T : Set (F.L 𝔭))))
        (show F.L 𝔭 from F.lenOne.obs (arithEv c) 𝔭 j) := by
  refine obs_one_isAlgebraic_core F φ hφ (arithEv c) arithEv1 c (fun _ _ _ => rfl) 𝔭
    (obsAt_tel_arith 𝔭 φ hs)
    (fun _ e he x idx => isog_lincomb_obs hs 𝔭 e he x (fun _ => 1) 1 (fun _ => le_rfl) idx)
    _ (fun i => ⟨Sum.inl i, rfl⟩) (fun i => ⟨Sum.inr i, rfl⟩)

/-- **PE-S6b (L). Projection to `(ξ, e_φ(ξ))` at length one.** All observations of
length one (`F.lenOne`) are algebraic over `k(ξ_i, e_φ(ξ_i) : i)` with at most `(r - 1) ρ_1`
further elements adjoined. Route (proof of `cor:single`): choose `J` with `{ξ_i : i ∈ J}` an
`E`-basis of the span (`#J = ρ_1`); adjoin `F_1(ξ_i), …, F_{r-1}(ξ_i)` for `i ∈ J`; `F_r(ξ_i)` by
eq. `tel` (`∑_j κ_j F_j = e_φ - id`, `κ_r ≠ 0`); for `i ∉ J`, `ξ_i = ∑ e_{i'} ξ_{i'}` with `e ∈ E`,
and Lemma `isog` (`isog_lincomb_obs`) gives `𝒴_{φ,1}(ξ_i)` algebraic over
`k̄(𝒴_{φ,1}(ξ_{i'}) : i' ∈ J)`; `k̄/k` is algebraic. -/
theorem obs_one_isAlgebraic_exp_rel {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    ∃ T : Finset (F.L 𝔭), T.card ≤ (φ.r - 1) * F.argSpanRank (endField φ) (fun _ => 0) 𝔭 1 ∧
      ∀ j : F.lenOne.ObsIdx, IsAlgebraic
        (IntermediateField.adjoin (RatFunc Fq)
          (Set.range (fun j : Fin F.n ⊕ Fin F.n => match j with
            | Sum.inl i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩
            | Sum.inr i => F.obs relEv 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩) ∪ (T : Set (F.L 𝔭))))
        (show F.L 𝔭 from F.lenOne.obs relEv 𝔭 j) :=
  obs_one_isAlgebraic_core F φ hφ relEv relEv1 (fun _ => 0) (fun _ _ _ => rfl) 𝔭
    (obsAt_tel_rel 𝔭 φ hs)
    (fun _ e he x idx => isog_lincomb_obs_rel hs 𝔭 e he x (fun _ => 1) 1 (fun _ => le_rfl) idx)
    _ (fun i => ⟨Sum.inl i, rfl⟩) (fun i => ⟨Sum.inr i, rfl⟩)

/-- Helper for PE-S7a/b (linear algebra): top-down selection step. For every threshold
`t = B + 1 - m` there is an independent set `J` of indices of length `≥ t` such that every `v i`
with `l i ≥ t` is a combination of the `v i'`, `i' ∈ J`, with `l i ≤ l i'`. -/
theorem adapted_subfamily_step {E V ι : Type*} [Field E] [AddCommGroup V] [Module E V]
    (v : ι → V) (l : ι → ℕ) (B : ℕ) (hB : ∀ i, l i ≤ B) :
    ∀ m, m ≤ B + 1 → ∃ J : Set ι, J ⊆ {i | B + 1 - m ≤ l i} ∧ LinearIndepOn E v J ∧
      ∀ i, B + 1 - m ≤ l i → v i ∈ Submodule.span E (v '' {i' | i' ∈ J ∧ l i ≤ l i'}) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨∅, Set.empty_subset _, linearIndepOn_empty E v, fun i hi => ?_⟩
    have := hB i; omega
  | succ m ih =>
    intro hm
    obtain ⟨J, hJsub, hJli, hJspan⟩ := ih (by omega)
    set t := B + 1 - (m + 1) with ht
    obtain ⟨b, hbsub, hJb, hspan, hbli⟩ := exists_linearIndepOn_extension hJli
      (Set.subset_union_left (s := J) (t := {i | l i = t}))
    refine ⟨b, fun i hi => ?_, hbli, fun i hi => ?_⟩
    · rcases hbsub hi with h | h
      · have := hJsub h; simp only [Set.mem_ofPred_eq] at this ⊢; omega
      · simp only [Set.mem_ofPred_eq] at h ⊢; omega
    · by_cases hit : l i = t
      · have h1 : v i ∈ Submodule.span E (v '' b) := hspan ⟨i, Or.inr hit, rfl⟩
        refine Submodule.span_mono (Set.image_mono
          (show b ⊆ {i' | i' ∈ b ∧ l i ≤ l i'} from fun i' hi' => ⟨hi', ?_⟩)) h1
        rcases hbsub hi' with h | h
        · have := hJsub h; simp only [Set.mem_ofPred_eq] at this; omega
        · simp only [Set.mem_ofPred_eq] at h; omega
      · refine Submodule.span_mono (Set.image_mono
          (show {i' | i' ∈ J ∧ l i ≤ l i'} ⊆ {i' | i' ∈ b ∧ l i ≤ l i'} from
            fun i' hi' => ⟨hJb hi'.1, hi'.2⟩)) (hJspan i (by omega))

/-- Helper for PE-S7a/b: selection of arguments by decreasing length. -/
theorem exists_adapted_subfamily {E V ι : Type*} [Field E] [AddCommGroup V] [Module E V]
    [Fintype ι] (v : ι → V) (l : ι → ℕ) :
    ∃ J : Finset ι, LinearIndepOn E v (J : Set ι) ∧
      ∀ i, v i ∈ Submodule.span E (v '' {i' | i' ∈ J ∧ l i ≤ l i'}) := by
  set B := Finset.univ.sup l
  have hB : ∀ i, l i ≤ B := fun i => Finset.le_sup (Finset.mem_univ i)
  obtain ⟨J, -, hli, hspan⟩ := adapted_subfamily_step (E := E) v l B hB (B + 1) le_rfl
  refine ⟨(Set.toFinite J).toFinset, by simpa using hli, fun i => ?_⟩
  simpa using hspan i (by omega)

/-- Helper for PE-S7a/b: the lengths of an independent subfamily are bounded by
`∑_{j ≥ 1} dim span {v i : l i ≥ j}`. -/
theorem sum_len_le_of_linearIndepOn {E V ι : Type*} [Field E] [AddCommGroup V] [Module E V]
    [Fintype ι] (v : ι → V) (l : ι → ℕ) (J : Finset ι) (hJ : LinearIndepOn E v (J : Set ι)) :
    ∑ i ∈ J, l i ≤ ∑ j ∈ Finset.Icc 1 (Finset.univ.sup l),
      Module.finrank E (Submodule.span E (v '' {i | j ≤ l i})) := by
  set B := Finset.univ.sup l
  have hB : ∀ i, l i ≤ B := fun i => Finset.le_sup (Finset.mem_univ i)
  have h2 : ∀ i ∈ J, l i = ∑ j ∈ Finset.Icc 1 B, if j ≤ l i then 1 else 0 := by
    intro i _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    have : (Finset.Icc 1 B).filter (fun j => j ≤ l i) = Finset.Icc 1 (l i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; have := hB i; omega
    rw [this, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.card_filter (p := fun i => j ≤ l i)]
  set Jj := J.filter (fun i => j ≤ l i)
  have hli' : LinearIndepOn E v (Jj : Set ι) :=
    hJ.mono (fun i hi => (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1)
  have hli : LinearIndependent E (fun i : Jj => v i) := hli' 
  have hfin : FiniteDimensional E (Submodule.span E (v '' {i | j ≤ l i})) :=
    FiniteDimensional.span_of_finite E (Set.toFinite _)
  have hle : Submodule.span E (Set.range (fun i : Jj => v i)) ≤
      Submodule.span E (v '' {i | j ≤ l i}) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli] at this
  simpa using this

/-- Coefficients of `F_{j+1}^{[a]}(Z)`: the coefficient of `w^a` in `D` applied to the
coefficients `colCoeff 0 j m` of `F_{j+1} = σ^{j+1} f(θ)` (these lie in `k(κ)`). -/
def DrinfeldData.hyperColCoeff {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (a j : ℕ) : ℕ → C :=
  fun m => if h : φ.colCoeff 0 j m ∈ φ.coeffField then
    PowerSeries.coeff a (D.toHom ⟨φ.colCoeff 0 j m, h⟩) else 0

/-- The generators of Lemma `tri` at one formal argument `x` and length `len`: `x`,
`e_φ^{[a]}(x)` and `F_{j+1}^{[a]}(x)` for `a < len`, `j + 1 < r`. -/
def triGen {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (ev1 : ℕ → (ℕ → C) → C → C) {n : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (φ : DrinfeldData Fq C)
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (len : ℕ) (x : FormalArg C n) :
    Set (LL C n 𝔭) :=
  {valAt ev1 𝔭 φ.Q0 DrinfeldData.inputCoeff x} ∪
    {y | ∃ a, a < len ∧ y = valAt ev1 𝔭 φ.Q0 (φ.hyperExpCoeff D a) x} ∪
    {y | ∃ a j, a < len ∧ j + 1 < φ.r ∧ y = valAt ev1 𝔭 φ.Q0 (φ.hyperColCoeff D a j) x}

/-- Helper for PE-S7a/b (core, any setting): the projection argument of `cor:single` for
separable coefficients, from Lemma `tri` (`htri`) and Lemma `isog` (`hisog`). -/
theorem obs_isAlgebraic_hyper_core {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hφ : ∀ i, F.φ i = φ)
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (ev : ℕ → (ℕ → C) → Fin F.n → C) (ev1 : ℕ → (ℕ → C) → C → C) (c : Fin F.n → C)
    (hev : ∀ Q a i, ev Q a i = ev1 Q a (c i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (htri : ∀ (len : ℕ) (_ : 0 < len) (x : FormalArg C F.n) (idx : ObsIdxAt φ len),
      IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) (triGen ev1 𝔭 φ D len x))
        (obsAt ev1 𝔭 φ len x idx))
    (hisog : ∀ (k : ℕ) (e : Fin k → C), (∀ t, e t ∈ endField φ) →
      ∀ (x : Fin k → FormalArg C F.n) (l : Fin k → ℕ) (len : ℕ), (∀ t, len ≤ l t) →
      ∀ idx : ObsIdxAt φ len,
      IsAlgebraic (IntermediateField.adjoin (RatFunc Fq)
        {y | ∃ (t : Fin k) (j : ObsIdxAt φ (l t)), y = obsAt ev1 𝔭 φ (l t) (x t) j})
        (obsAt ev1 𝔭 φ len (FormalArg.lin e x) idx))
    (G0 : Set (F.L 𝔭)) (hG0in : ∀ i, F.obs ev 𝔭 ⟨i, Sum.inl ()⟩ ∈ G0)
    (hG0ex : ∀ i a, a < F.l i → F.addVal ev 𝔭 φ.Q0 (φ.hyperExpCoeff D a) i ∈ G0) :
    ∃ T : Finset (F.L 𝔭), T.card ≤ (φ.r - 1) * F.singleSum φ c 𝔭 ∧
      ∀ j : F.ObsIdx, IsAlgebraic
        (IntermediateField.adjoin (RatFunc Fq) (G0 ∪ (T : Set (F.L 𝔭)))) (F.obs ev 𝔭 j) := by
  classical
  set E := endField φ
  obtain ⟨J, hJli, hJspan⟩ := exists_adapted_subfamily (E := E) (F.xi c 𝔭) F.l
  have hsum : ∑ i ∈ J, F.l i ≤ F.singleSum φ c 𝔭 := by
    refine (sum_len_le_of_linearIndepOn (F.xi c 𝔭) F.l J hJli).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    have hset : F.xi c 𝔭 '' {i | j ≤ F.l i} = {y | ∃ i, j ≤ F.l i ∧ y = F.xi c 𝔭 i} := by
      ext y; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    rw [Family.argSpanRank, hset]
  let hc : (Σ _ : Fin F.n, ℕ × ℕ) → LL C F.n 𝔭 := fun p =>
    valAt ev1 𝔭 φ.Q0 (φ.hyperColCoeff D p.2.1 p.2.2) (F.arg c p.1)
  let T : Finset (F.L 𝔭) :=
    (J.sigma fun i => Finset.range (F.l i) ×ˢ Finset.range (φ.r - 1)).image hc
  refine ⟨T, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_sigma]
    simp only [Finset.card_product, Finset.card_range]
    rw [← Finset.sum_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hsum
  set G : Set (F.L 𝔭) := G0 ∪ (T : Set (F.L 𝔭)) with hG
  set M := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) G) (F.L 𝔭)
  have hgen : ∀ z ∈ G, z ∈ M := fun z hz =>
    acl_of_mem_adjoin (IntermediateField.subset_adjoin _ _ hz)
  have hQ : 2 ≤ φ.Q0 := φ.two_le_Q0G
  -- Claim A: retained inputs
  have hA : ∀ i ∈ J, ∀ idx : ObsIdxAt φ (F.l i), obsAt ev1 𝔭 φ (F.l i) (F.arg c i) idx ∈ M := by
    intro i hi idx
    refine mem_acl_of_isAlgebraic_adjoin ?_ (htri (F.l i) (F.l_pos i) (F.arg c i) idx)
    rintro z ((rfl | ⟨a, ha, rfl⟩) | ⟨a, j, ha, hj, rfl⟩)
    · have h := hG0in i
      rw [F.obs_eq_obsAt ev ev1 c hev 𝔭 i (Sum.inl ())] at h
      refine hgen _ (Or.inl ?_)
      convert h using 1
      simp only [obsAt, hφ i]
    · have h := hG0ex i a ha
      rw [F.addVal_eq_valAt ev ev1 c hev 𝔭 _ hQ] at h
      exact hgen _ (Or.inl h)
    · refine hgen _ (Or.inr ?_)
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨⟨i, (a, j)⟩, Finset.mem_sigma.2 ⟨hi, Finset.mem_product.2
        ⟨Finset.mem_range.2 ha, Finset.mem_range.2 (Nat.lt_sub_of_add_lt hj)⟩⟩, rfl⟩
  -- Claim B: all inputs
  have hB : ∀ i, ∀ idx : ObsIdxAt φ (F.l i), obsAt ev1 𝔭 φ (F.l i) (F.arg c i) idx ∈ M := by
    intro i idx
    obtain ⟨t, htJ, cf, hcf⟩ := (Submodule.mem_span_image_iff_exists_fun E).1 (hJspan i)
    let σ := t.equivFin.symm
    let e : Fin t.card → C := fun s => (cf (σ s) : C)
    let x : Fin t.card → FormalArg C F.n := fun s => F.arg c (σ s)
    have hlin : (FormalArg.lin e x).toS 𝔭 = (F.arg c i).toS 𝔭 := by
      rw [FormalArg.toS_lin]
      change _ = F.xi c 𝔭 i
      rw [← hcf, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact (Algebra.smul_def (cf (σ s) : C) (F.xi c 𝔭 (σ s))).symm
    rw [obsAt_congr_toS ev1 𝔭 φ (F.l i) (F.arg c i) (FormalArg.lin e x) hlin.symm]
    refine mem_acl_of_isAlgebraic_adjoin ?_ (hisog t.card e (fun s => (cf (σ s)).2) x
      (fun s => F.l (σ s)) (F.l i) (fun s => (htJ (σ s).2).2) idx)
    rintro _ ⟨s, j, rfl⟩
    exact hA _ (htJ (σ s).2).1 j
  rintro ⟨i, idx⟩
  apply mem_algebraicClosure_iff.1
  rw [F.obs_eq_obsAt ev ev1 c hev 𝔭 i idx]
  have key : ∀ (ψ : DrinfeldData Fq C) (_ : ψ = φ) (idx : ObsIdxAt ψ (F.l i)),
      obsAt ev1 𝔭 ψ (F.l i) (F.arg c i) idx ∈ M := by
    rintro ψ rfl idx
    exact hB i idx
  exact key (F.φ i) (hφ i) idx

/-- Helper for PE-S7a (open, L; Lemma `tri` in rank `r`, setting (N)): for separable
coefficients, the observations of length `len` at a formal argument `x` are algebraic over
`k(x, e_φ^{[a]}(x), F_{j+1}^{[a]}(x) : a < len, j + 1 < r)`. Preprint Lemma `tri` (proof: the
shifted form of eq. `comp` solved for the `w`-coefficients `H_a` of the shifted column, the
coefficient of `w^a` in `G(w, θ + w)` is `𝒟_t^{[a]} G_u(θ)` plus earlier orders, and the shifted
eq. `tel` eliminates the last entry since `κ_r(w)` is invertible). The analogous statement for
the Carlitz modules `C^{(r)}` is `tri_formal_arith` (`Denis/PhaseBTri.lean`). -/
theorem obsAt_tri_sep_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (φ : DrinfeldData Fq K) (hs : φ.s = 1) (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j))
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] (len : ℕ) (hlen : 0 < len) (x : FormalArg K n)
    (idx : ObsIdxAt φ len) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) (triGen arithEv1 𝔭 φ D len x))
      (obsAt arithEv1 𝔭 φ len x idx) := by
  classical
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  set S := triGen arithEv1 𝔭 φ D len x with hS
  have hgen : ∀ y ∈ S, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) S) y := fun y hy =>
    isAlgebraic_algebraMap (⟨y, IntermediateField.subset_adjoin _ _ hy⟩ :
      IntermediateField.adjoin (RatFunc Fq) S)
  have hG : ∀ a < len, ∀ g ∈ triGenSeq φ D a, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) S)
      (valAt arithEv1 𝔭 (Fintype.card Fq) g x) := by
    rintro a ha g ((hg | ⟨b, hb, rfl⟩) | ⟨b, j, hb, hj, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hg]
      exact hgen _ (Or.inl (Or.inl (by rw [hQ]; rfl)))
    · exact hgen _ (Or.inl (Or.inr ⟨b, by omega, by rw [hQ]⟩))
    · exact hgen _ (Or.inr ⟨b, j, by omega, hj, by rw [hQ]; rfl⟩)
  have hGE : ∀ a, ∀ g ∈ triGenSeq φ D a, EntG Fq g := by
    rintro a g ((hg | ⟨b, hb, rfl⟩) | ⟨b, j, hb, hj, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hg]; exact EntG_inputCoeff
    · exact EntG_hyperExpCoeff φ hs hsep D b
    · exact EntG_hyperColSeq φ hs hsep D b j
  rcases idx with _ | _ | ⟨a, j⟩
  · exact hgen _ (Or.inl (Or.inl rfl))
  · show IsAlgebraic _ (valAt arithEv1 𝔭 φ.Q0 φ.expCoeff x)
    rw [← hyperExpCoeff_zero φ D]
    exact hgen _ (Or.inl (Or.inr ⟨0, hlen, rfl⟩))
  · show IsAlgebraic _ (valAt arithEv1 𝔭 φ.Q0 (φ.colCoeff a.1 j.1) x)
    rw [hQ]
    exact valAt_isAlgebraic_of_mem_triSpan_arith 𝔭 x S _ (hGE a.1) (hG a.1 a.2)
      (colCoeff_mem_triSpan φ hs hsep D a.1 j.1 j.2)

/-- Helper for PE-S7b (open, L; Lemma `tri` in rank `r`, setting (F)): as `obsAt_tri_sep_arith`
with constant parts `0` (the triangular identities are formal identities of additive series with
algebraic coefficients; compare `tri_formal_rel` in `Denis/PhaseBTri.lean`). -/
theorem obsAt_tri_sep_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j))
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (len : ℕ) (hlen : 0 < len) (x : FormalArg C n)
    (idx : ObsIdxAt φ len) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) (triGen relEv1 𝔭 φ D len x))
      (obsAt relEv1 𝔭 φ len x idx) := by
  classical
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  set S := triGen relEv1 𝔭 φ D len x with hS
  have hgen : ∀ y ∈ S, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) S) y := fun y hy =>
    isAlgebraic_algebraMap (⟨y, IntermediateField.subset_adjoin _ _ hy⟩ :
      IntermediateField.adjoin (RatFunc Fq) S)
  have hG : ∀ a < len, ∀ g ∈ triGenSeq φ D a, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) S)
      (valAt relEv1 𝔭 (Fintype.card Fq) g x) := by
    rintro a ha g ((hg | ⟨b, hb, rfl⟩) | ⟨b, j, hb, hj, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hg]
      exact hgen _ (Or.inl (Or.inl (by rw [hQ]; rfl)))
    · exact hgen _ (Or.inl (Or.inr ⟨b, by omega, by rw [hQ]⟩))
    · exact hgen _ (Or.inr ⟨b, j, by omega, hj, by rw [hQ]; rfl⟩)
  rcases idx with _ | _ | ⟨a, j⟩
  · exact hgen _ (Or.inl (Or.inl rfl))
  · show IsAlgebraic _ (valAt relEv1 𝔭 φ.Q0 φ.expCoeff x)
    rw [← hyperExpCoeff_zero φ D]
    exact hgen _ (Or.inl (Or.inr ⟨0, hlen, rfl⟩))
  · show IsAlgebraic _ (valAt relEv1 𝔭 φ.Q0 (φ.colCoeff a.1 j.1) x)
    rw [hQ]
    exact valAt_isAlgebraic_of_mem_triSpan_rel 𝔭 x S _ (hG a.1 a.2)
      (colCoeff_mem_triSpan φ hs hsep D a.1 j.1 j.2)

/-- **PE-S7a (L). Projection to `(ξ, e_φ^{[a]}(ξ))`.** For separable coefficients, all
observations `𝒴_{φ,l_i}(ξ_i)` are algebraic over `k(ξ_i, e_φ^{[a]}(ξ_i) : i, a < l_i)` with at most
`(r - 1) ∑_j ρ_j` further elements adjoined. Route: Lemma `tri` in rank `r` (separable
coefficients: the observation of length `l` at `u` generates over `k̄` the same field as `u`,
the `e_φ^{[a]}(u)` and the coefficient hyperderivatives of the quasi-periodic functions,
`a < l`); retain an `E`-basis by decreasing length (`ρ_j` elements at level `j`) and adjoin the
`r - 1` quasi-periodic coefficients per retained level; other indices by Lemma `isog`. -/
theorem obs_isAlgebraic_hyperExp_arith {C : Type w} [NormedField C] [Algebra (RatFunc Fq) C] [CinfField Fq C]
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    ∃ T : Finset (F.L 𝔭), T.card ≤ (φ.r - 1) * F.singleSum φ c 𝔭 ∧
      ∀ j : F.ObsIdx, IsAlgebraic
        (IntermediateField.adjoin (RatFunc Fq)
          (Set.range (fun j : Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i)) => match j with
            | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
            | Sum.inr ⟨i, a⟩ => F.addVal (arithEv c) 𝔭 φ.Q0 (φ.hyperExpCoeff D a.1) i) ∪
            (T : Set (F.L 𝔭))))
        (F.obs (arithEv c) 𝔭 j) := by
  refine obs_isAlgebraic_hyper_core F φ hφ D (arithEv c) arithEv1 c (fun _ _ _ => rfl) 𝔭
    (fun len hlen x idx => obsAt_tri_sep_arith φ hs hsep D 𝔭 len hlen x idx)
    (fun _ e he x l len hl idx => isog_lincomb_obs hs 𝔭 e he x l len hl idx)
    _ (fun i => ⟨Sum.inl i, rfl⟩) (fun i a ha => ⟨Sum.inr ⟨i, ⟨a, ha⟩⟩, rfl⟩)

/-- **PE-S7b (L). Projection to `(ξ, e_φ^{[a]}(ξ))`.** For separable coefficients, all
observations `𝒴_{φ,l_i}(ξ_i)` are algebraic over `k(ξ_i, e_φ^{[a]}(ξ_i) : i, a < l_i)` with at most
`(r - 1) ∑_j ρ_j` further elements adjoined. Route: Lemma `tri` in rank `r` (separable
coefficients: the observation of length `l` at `u` generates over `k̄` the same field as `u`,
the `e_φ^{[a]}(u)` and the coefficient hyperderivatives of the quasi-periodic functions,
`a < l`); retain an `E`-basis by decreasing length (`ρ_j` elements at level `j`) and adjoin the
`r - 1` quasi-periodic coefficients per retained level; other indices by Lemma `isog`. -/
theorem obs_isAlgebraic_hyperExp_rel {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    ∃ T : Finset (F.L 𝔭), T.card ≤ (φ.r - 1) * F.singleSum φ (fun _ => 0) 𝔭 ∧
      ∀ j : F.ObsIdx, IsAlgebraic
        (IntermediateField.adjoin (RatFunc Fq)
          (Set.range (fun j : Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i)) => match j with
            | Sum.inl i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩
            | Sum.inr ⟨i, a⟩ => F.addVal relEv 𝔭 φ.Q0 (φ.hyperExpCoeff D a.1) i) ∪
            (T : Set (F.L 𝔭))))
        (F.obs relEv 𝔭 j) := by
  refine obs_isAlgebraic_hyper_core F φ hφ D relEv relEv1 (fun _ => 0) (fun _ _ _ => rfl) 𝔭
    (fun len hlen x idx => obsAt_tri_sep_rel φ hs hsep D 𝔭 len hlen x idx)
    (fun _ e he x l len hl idx => isog_lincomb_obs_rel hs 𝔭 e he x l len hl idx)
    _ (fun i => ⟨Sum.inl i, rfl⟩) (fun i a ha => ⟨Sum.inr ⟨i, ⟨a, ha⟩⟩, rfl⟩)

/-- Helper for PE-S8a/b: at lengths one, `∑_j ρ_j = ρ_1` (and `ρ_1` is the same for `F` and
`F.lenOne`, since all `l_i ≥ 1`). -/
theorem lenOne_singleSum {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)
    (φ : DrinfeldData Fq C) (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) :
    F.lenOne.singleSum φ c 𝔭 = F.argSpanRank (endField φ) c 𝔭 1 := by
  have hset : {y : F.S 𝔭 | ∃ i, 1 ≤ F.lenOne.l i ∧ y = F.lenOne.xi c 𝔭 i} =
      {y : F.S 𝔭 | ∃ i, 1 ≤ F.l i ∧ y = F.xi c 𝔭 i} := by
    ext y; constructor
    · rintro ⟨i, -, rfl⟩; exact ⟨i, F.l_pos i, rfl⟩
    · rintro ⟨i, -, rfl⟩; exact ⟨i, le_rfl, rfl⟩
  rcases Nat.eq_zero_or_pos F.n with hn | hn
  · have h1 : F.lenOne.singleSum φ c 𝔭 = 0 := by
      have : (Finset.univ : Finset (Fin F.lenOne.n)).sup F.lenOne.l = 0 := by
        have : IsEmpty (Fin F.lenOne.n) := by
          show IsEmpty (Fin F.n); rw [hn]; infer_instance
        simp
      unfold Family.singleSum
      rw [this]; rfl
    have h2 : F.argSpanRank (endField φ) c 𝔭 1 = 0 := by
      have : {y : F.S 𝔭 | ∃ i, 1 ≤ F.l i ∧ y = F.xi c 𝔭 i} = ∅ := by
        ext y; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, -⟩; exact absurd i.2 (by omega)
      rw [Family.argSpanRank, this, Submodule.span_empty, finrank_bot]
    rw [h1, h2]
  · have hsup : (Finset.univ : Finset (Fin F.lenOne.n)).sup F.lenOne.l = 1 := by
      apply le_antisymm
      · exact Finset.sup_le fun i _ => le_rfl
      · exact Finset.le_sup (f := F.lenOne.l) (Finset.mem_univ ⟨0, hn⟩)
    unfold Family.singleSum
    rw [hsup, Finset.Icc_self, Finset.sum_singleton]
    unfold Family.argSpanRank
    exact congrArg (fun S : Set (F.S 𝔭) => Module.finrank (endField φ) (Submodule.span (endField φ) S)) hset

/-- **PE-S8a (M).** Assembly of `single_exp_arith`. Route: `single_rank_arith_assembly` for
`F.lenOne` (its `singleSum` is `ρ_1`: `max l = 1`, and `argSpanRank 1` is the same span for `F` and
`F.lenOne` since all `l_i ≥ 1`) gives `h + r ρ_1` independent observations of length one; PE-S6a
and PE-C1 (`exists_algIndep_of_isAlgebraic`, `M = (r-1) ρ_1`, `N = h + ρ_1`). -/
theorem single_exp_arith_assembly {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (φ : DrinfeldData Fq K) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ Fin F.n), s.card = h + F.argSpanRank (endField φ) c 𝔭 1 ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => match j.1 with
        | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩) := by
  obtain ⟨s, hscard, hind⟩ := @single_rank_arith_assembly Fq _ _ K _ _ _ hP hT F.lenOne φ hs hφ c 𝔭
    ‹𝔭.IsPrime› h hh
  obtain ⟨T, hTcard, halg⟩ := obs_one_isAlgebraic_exp_arith F φ hs hφ c 𝔭
  rw [lenOne_singleSum] at hscard
  have hr := φ.r_pos
  set ρ := F.argSpanRank (endField φ) c 𝔭 1
  have hN : h + ρ + (φ.r - 1) * ρ ≤ s.card := by
    rw [hscard]
    obtain ⟨r', hr'⟩ : ∃ r', φ.r = r' + 1 := ⟨φ.r - 1, by omega⟩
    rw [hr', Nat.add_sub_cancel, Nat.succ_mul]; omega
  have hind' : AlgebraicIndependent (RatFunc Fq)
      (fun j : s => (show F.L 𝔭 from F.lenOne.obs (arithEv c) 𝔭 j.1)) := hind
  obtain ⟨t, htcard, htind⟩ := exists_algIndep_of_isAlgebraic (B := RatFunc Fq) (L := F.L 𝔭)
    (fun j => (show F.L 𝔭 from F.lenOne.obs (arithEv c) 𝔭 j)) s hind' 
    (fun j : Fin F.n ⊕ Fin F.n => match j with
      | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
      | Sum.inr i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩)
    T _ hTcard (fun j _ => halg j) _ hN
  exact ⟨t, htcard, htind⟩

/-- Helper for PE-S8b/d: algebraicity over `k(S)` implies algebraicity over `C(S)`. -/
theorem isAlgebraic_adjoin_base_change {k C L : Type*} [Field k] [Field C] [Field L] [Algebra k C]
    [Algebra C L] [Algebra k L] [IsScalarTower k C L] {S : Set L} {z : L}
    (hz : IsAlgebraic (IntermediateField.adjoin k S) z) :
    IsAlgebraic (IntermediateField.adjoin C S) z := by
  have hle : IntermediateField.adjoin k S ≤ (IntermediateField.adjoin C S).restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin C S)
  exact isAlgebraic_of_le hle hz

/-- **PE-S8b (M).** Assembly of `single_exp_rel`: as PE-S8a with PE-S6b; PE-C1 over the base
`C` (algebraicity over the `k`-adjoin implies algebraicity over the `C`-adjoin,
`IsAlgebraic.tower_top`-type lemma). -/
theorem single_exp_rel_assembly {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (φ : DrinfeldData Fq C) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ Fin F.n), s.card = h + F.argSpanRank (endField φ) (fun _ => 0) 𝔭 1 ∧
      AlgebraicIndependent C (fun j : s => match j.1 with
        | Sum.inl i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr i => F.obs relEv 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩) := by
  obtain ⟨s, hscard, hind⟩ := @single_rank_rel_assembly Fq _ _ C _ _ _ hP hT F.lenOne φ hs hφ 𝔭
    ‹𝔭.IsPrime› h hh
  obtain ⟨T, hTcard, halg⟩ := obs_one_isAlgebraic_exp_rel F φ hs hφ 𝔭
  have hss : s.card = h + φ.r * F.argSpanRank (endField φ) (fun _ => 0) 𝔭 1 :=
    hscard.trans (by rw [← lenOne_singleSum F φ (fun _ => 0) 𝔭]; rfl)
  have hr := φ.r_pos
  set ρ := F.argSpanRank (endField φ) (fun _ => 0) 𝔭 1
  have hN : h + ρ + (φ.r - 1) * ρ ≤ s.card := by
    rw [hss]
    obtain ⟨r', hr'⟩ : ∃ r', φ.r = r' + 1 := ⟨φ.r - 1, by omega⟩
    rw [hr', Nat.add_sub_cancel, Nat.succ_mul]; omega
  have hind' : AlgebraicIndependent C
      (fun j : s => (show F.L 𝔭 from F.lenOne.obs relEv 𝔭 j.1)) := hind
  obtain ⟨t, htcard, htind⟩ := exists_algIndep_of_isAlgebraic (B := C) (L := F.L 𝔭)
    (fun j => (show F.L 𝔭 from F.lenOne.obs relEv 𝔭 j)) s hind'
    (fun j : Fin F.n ⊕ Fin F.n => match j with
      | Sum.inl i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩
      | Sum.inr i => F.obs relEv 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩)
    T _ hTcard (fun j _ => isAlgebraic_adjoin_base_change (halg j)) _ hN
  exact ⟨t, htcard, htind⟩

/-- **PE-S8c (M).** Assembly of `single_sep_arith`: `single_rank_arith_assembly`
(`h + r ∑ ρ_j`), PE-S7a, PE-C1 with `M = (r-1) ∑ ρ_j`, `N = h + ∑ ρ_j`. -/
theorem single_sep_arith_assembly {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (φ : DrinfeldData Fq K) (hs : φ.s = 1) (hφ : ∀ i, F.φ i = φ)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i))), s.card = h + F.singleSum φ c 𝔭 ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => match j.1 with
        | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr ⟨i, a⟩ => F.addVal (arithEv c) 𝔭 φ.Q0 (φ.hyperExpCoeff D a.1) i) := by
  obtain ⟨s, hscard, hind⟩ := single_rank_arith_assembly hP hT F φ hs hφ c 𝔭 h hh
  obtain ⟨T, hTcard, halg⟩ := obs_isAlgebraic_hyperExp_arith F φ hs hφ hsep D c 𝔭
  have hr := φ.r_pos
  set ρ := F.singleSum φ c 𝔭
  have hN : h + ρ + (φ.r - 1) * ρ ≤ s.card := by
    rw [hscard]
    obtain ⟨r', hr'⟩ : ∃ r', φ.r = r' + 1 := ⟨φ.r - 1, by omega⟩
    rw [hr', Nat.add_sub_cancel, Nat.succ_mul]; omega
  obtain ⟨t, htcard, htind⟩ := exists_algIndep_of_isAlgebraic (B := RatFunc Fq) (L := F.L 𝔭)
    (fun j => F.obs (arithEv c) 𝔭 j) s hind
    (fun j : Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i)) => match j with
      | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
      | Sum.inr ⟨i, a⟩ => F.addVal (arithEv c) 𝔭 φ.Q0 (φ.hyperExpCoeff D a.1) i)
    T _ hTcard (fun j _ => halg j) _ hN
  exact ⟨t, htcard, htind⟩

/-- **PE-S8d (M).** Assembly of `single_sep_rel` (PE-S7b). -/
theorem single_sep_rel_assembly {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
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
  obtain ⟨s, hscard, hind⟩ := single_rank_rel_assembly hP hT F φ hs hφ 𝔭 h hh
  obtain ⟨T, hTcard, halg⟩ := obs_isAlgebraic_hyperExp_rel F φ hs hφ hsep D 𝔭
  have hr := φ.r_pos
  set ρ := F.singleSum φ (fun _ => 0) 𝔭
  have hN : h + ρ + (φ.r - 1) * ρ ≤ s.card := by
    rw [hscard]
    obtain ⟨r', hr'⟩ : ∃ r', φ.r = r' + 1 := ⟨φ.r - 1, by omega⟩
    rw [hr', Nat.add_sub_cancel, Nat.succ_mul]; omega
  obtain ⟨t, htcard, htind⟩ := exists_algIndep_of_isAlgebraic (B := C) (L := F.L 𝔭)
    (fun j => F.obs relEv 𝔭 j) s hind
    (fun j : Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i)) => match j with
      | Sum.inl i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩
      | Sum.inr ⟨i, a⟩ => F.addVal relEv 𝔭 φ.Q0 (φ.hyperExpCoeff D a.1) i)
    T _ hTcard (fun j _ => isAlgebraic_adjoin_base_change (halg j)) _ hN
  exact ⟨t, htcard, htind⟩

/-- **PE-S9 (M, optional). Existence of the hyperderivative extension on `k(κ)`** for separable
coefficients (non-vacuity of `single_sep_*`; uniqueness also holds). Route: `k(κ) = k(β)` with
`β` separable (primitive element); the minimal polynomial `μ` has `μ'(β) ≠ 0`, so Hensel's lemma
in `C⟦w⟧` gives a unique root `β(w) ≡ β` of `μ^{θ ↦ θ + w}`; define `D` on `k[β]` by
`β ↦ β(w)` and `k`-coefficients by the Taylor map (`CarlitzAxSchanuelB.taylorHom`). -/
theorem exists_hyperDeriv_sep {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) :
    Nonempty (HyperDeriv Fq φ.coeffField.toSubalgebra) :=
  exists_hyperDeriv_sep_proof φ hsep

end

end DenisAxSchanuel
