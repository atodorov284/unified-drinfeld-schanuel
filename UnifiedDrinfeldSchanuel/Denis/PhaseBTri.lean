module

public import UnifiedDrinfeldSchanuel.Foundations.DefsB
public import UnifiedDrinfeldSchanuel.Foundations.Cinf
public import UnifiedDrinfeldSchanuel.MixedRank.RankFactorial

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Lemma `tri` at the generic point of a family (helpers for PB-L1, PB-L2)

Preprint `main.tex`, §`sec:consequences` (proof of `cor:carlitz`, Lemma `tri`). The rank-one
Lemma `tri` (`tri_carlitz_rank_core`, `Denis/MultiRank.lean`) is a pointwise identity between
entire functions of `u ∈ K`. At the generic point `ξ_i = c_i + x_i` of a family it is used in the
following formal shape.

* `addSeries Q a = ∑_m a_m W^{Q^m} ∈ C⟦W⟧` is the one-variable additive series, and
  `aSer κ Q a = κ a + addSeries Q a` the same series shifted by a constant (the constant part
  `ev Q a i` of `Family.addVal`).
* `substHom 𝔭 i : C⟦W⟧ → L` is the `k`-algebra map `W ↦ x_i`, followed by the class mod `𝔭`; it
  sends `aSer (ev · · i) Q a` to `Family.addVal ev 𝔭 Q a i` (`addVal_eq_substHom`).
* `tri_mem_of_formal`: a formal identity `aSer(e^{[a]}) = aSer(γ_a) + P_a(…)` in `C⟦W⟧` gives the
  membership statement of PB-L1/PB-L2 (strong induction on `a`, as in `tri_carlitz_rank`).
* `tri_formal_arith` (analytic): the formal identity in `K⟦W⟧` at a centre
  `c ∈ K`, from `tri_carlitz_rank_core` at `u = c + w` and the identity theorem.
* `tri_formal_rel`: the formal identity with zero constants over any field `C ⊇ k`, deduced from
  `tri_formal_arith` at `K = C_∞`, `c = 0` (all coefficients lie in `k`).
-/

namespace DenisAxSchanuel

open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]

open Classical in
/-- The one-variable additive series `∑_m a_m W^{Q^m}`. -/
noncomputable def addSeries {C : Type*} [Field C] (Q : ℕ) (a : ℕ → C) : PowerSeries C :=
  PowerSeries.mk fun m => if h : ∃ k, m = Q ^ k then a (Nat.find h) else 0

/-- The additive series shifted by its constant part `κ a`. -/
noncomputable def aSer {C : Type*} [Field C] (κ : (ℕ → C) → C) (Q : ℕ) (a : ℕ → C) :
    PowerSeries C :=
  PowerSeries.C (κ a) + addSeries Q a

theorem subst_X_addSeries {C : Type*} [Field C] {n : ℕ} (Q : ℕ) (a : ℕ → C) (i : Fin n) :
    PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin n) C) (addSeries Q a) =
      addX Q a i := by
  classical
  ext e
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X i)]
  simp only [MvPowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases he : e = Finsupp.single i (e i)
  · rw [finsum_eq_single _ (e i) (fun d hd => if_neg (fun h => hd (by rw [h]; simp)))]
    rw [if_pos he]
    generalize hv : e i = v at he
    subst he
    rw [addSeries, PowerSeries.coeff_mk]
    show (if h : ∃ k, v = Q ^ k then a (Nat.find h) else 0) =
      (if h : ∃ k, Finsupp.single i v = Finsupp.single i (Q ^ k) then a (Nat.find h) else 0)
    simp_rw [(Finsupp.single_injective i).eq_iff]
  · rw [finsum_eq_zero_of_forall_eq_zero (fun d => if_neg (fun h => he (by rw [h]; simp)))]
    show (0 : C) = if h : ∃ k, e = Finsupp.single i (Q ^ k) then a (Nat.find h) else 0
    rw [dif_neg]
    rintro ⟨k, hk⟩
    exact he (by rw [hk]; simp)

/-- The `k`-algebra map `C⟦W⟧ → L = Frac(C⟦X⟧/𝔭)`, `W ↦ x_i`. -/
noncomputable def substHom {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (i : Fin n) :
    PowerSeries C →ₐ[RatFunc Fq] FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭) :=
  (IsScalarTower.toAlgHom (RatFunc Fq) (MvPowerSeries (Fin n) C ⧸ 𝔭)
      (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭))).comp
    ((Ideal.Quotient.mkₐ (RatFunc Fq) 𝔭).comp
      ((PowerSeries.substAlgHom (R := C) (PowerSeries.HasSubst.X (S := C) i)).restrictScalars
        (RatFunc Fq)))

theorem addVal_eq_substHom {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)
    (ev : ℕ → (ℕ → C) → Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (Q : ℕ) (a : ℕ → C) (i : Fin F.n) :
    F.addVal ev 𝔭 Q a i = substHom (Fq := Fq) 𝔭 i (aSer (fun s => ev Q s i) Q a) := by
  unfold Family.addVal substHom aSer
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, PowerSeries.coe_substAlgHom,
    map_add, PowerSeries.subst_C, subst_X_addSeries, Ideal.Quotient.mkₐ_eq_mk,
    IsScalarTower.coe_toAlgHom']
  rfl

/-- An element `aeval g P` lies in a subalgebra containing all `g x`. -/
private lemma aeval_mem_of_forall {R A σ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (S : Subalgebra R A) (g : σ → A) (hg : ∀ x, g x ∈ S) (P : MvPolynomial σ R) :
    MvPolynomial.aeval g P ∈ S := by
  have h := congrArg (fun f => f P)
    (MvPolynomial.comp_aeval (fun x => (⟨g x, hg x⟩ : S)) S.val)
  simp only [AlgHom.comp_apply, Subalgebra.coe_val] at h
  rw [← h]
  exact (MvPolynomial.aeval (fun x => (⟨g x, hg x⟩ : S)) P).2

/-- The formal Lemma `tri` with constant parts `κ`: for every `a`, a polynomial `P_a` over `k`
with `aSer(e^{[a]}) = aSer(γ_a) + P_a(aSer(γ_c) (c < a), aSer(e^{[b]}) (b < a), aSer(Z), aSer(e^{[0]}))`. -/
def TriFormal {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (κ : (ℕ → C) → C) (Q : ℕ)
    (hyper col : ℕ → ℕ → C) : Prop :=
  ∀ a : ℕ, ∃ P : MvPolynomial (Fin a ⊕ Fin a ⊕ Fin 2) (RatFunc Fq),
    aSer κ Q (hyper a) = aSer κ Q (col a) +
      MvPolynomial.aeval (Sum.elim (fun c : Fin a => aSer κ Q (col c.1))
        (Sum.elim (fun b : Fin a => aSer κ Q (hyper b.1))
          (fun j : Fin 2 => if j.1 = 0 then aSer κ Q DrinfeldData.inputCoeff
            else aSer κ Q (hyper 0)))) P

/-- PB-L1/PB-L2 from the formal identity (strong induction on `a`). -/
theorem tri_mem_of_formal {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)
    (ev : ℕ → (ℕ → C) → Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (r : Fin F.n → ℕ) (i : Fin F.n) (hQ : (F.φ i).Q0 = Fintype.card Fq ^ r i)
    (col : ℕ → ℕ → C) (hcol : ∀ (a : ℕ) (j : Fin (F.φ i).r), (F.φ i).colCoeff a j.1 = col a)
    (hexp : (F.φ i).expCoeff = carlitzRankHyperCoeff (Fq := Fq) C (r i) 0)
    (hform : TriFormal (Fq := Fq) (fun s => ev (Fintype.card Fq ^ r i) s i)
      (Fintype.card Fq ^ r i) (carlitzRankHyperCoeff (Fq := Fq) C (r i)) col) :
    F.obs ev 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩ ∈
        Algebra.adjoin (RatFunc Fq) (insert (F.obs ev 𝔭 ⟨i, Sum.inl ()⟩)
          (Set.range fun b : Fin (F.l i) => F.hyperObs r ev 𝔭 i b.1)) ∧
      ∀ (a : Fin (F.l i)) (j : Fin (F.φ i).r),
        F.obs ev 𝔭 ⟨i, Sum.inr (Sum.inr (a, j))⟩ ∈
          Algebra.adjoin (RatFunc Fq) (insert (F.obs ev 𝔭 ⟨i, Sum.inl ()⟩)
            (Set.range fun b : Fin (F.l i) => F.hyperObs r ev 𝔭 i b.1)) := by
  classical
  set Q := Fintype.card Fq ^ r i with hQdef
  set κ : (ℕ → C) → C := fun s => ev Q s i with hκ
  set Adj := Algebra.adjoin (RatFunc Fq) (insert (F.obs ev 𝔭 ⟨i, Sum.inl ()⟩)
    (Set.range fun b : Fin (F.l i) => F.hyperObs r ev 𝔭 i b.1)) with hAdj
  let Φ := substHom (Fq := Fq) 𝔭 i
  have hobs_val : ∀ s : ℕ → C, F.addVal ev 𝔭 Q s i = Φ (aSer κ Q s) := fun s =>
    addVal_eq_substHom F ev 𝔭 Q s i
  have hinp : F.obs ev 𝔭 ⟨i, Sum.inl ()⟩ = Φ (aSer κ Q DrinfeldData.inputCoeff) := by
    rw [← hobs_val]; show F.addVal ev 𝔭 (F.φ i).Q0 _ i = _; rw [hQ]
  have hhyp : ∀ b, F.hyperObs r ev 𝔭 i b = Φ (aSer κ Q (carlitzRankHyperCoeff (Fq := Fq) C (r i) b)) :=
    fun b => hobs_val _
  have hinpA : Φ (aSer κ Q DrinfeldData.inputCoeff) ∈ Adj := by
    rw [← hinp]; exact Algebra.subset_adjoin (Set.mem_insert _ _)
  have hhypA : ∀ b < F.l i, Φ (aSer κ Q (carlitzRankHyperCoeff (Fq := Fq) C (r i) b)) ∈ Adj := by
    intro b hb
    rw [← hhyp]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨⟨b, hb⟩, rfl⟩)
  have hcolA : ∀ a < F.l i, Φ (aSer κ Q (col a)) ∈ Adj := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha
      obtain ⟨P, hP⟩ := hform a
      have hP' := congrArg Φ hP
      rw [map_add, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at hP'
      have hcol_eq : Φ (aSer κ Q (col a)) = Φ (aSer κ Q (carlitzRankHyperCoeff (Fq := Fq) C (r i) a)) -
          MvPolynomial.aeval _ P := eq_sub_of_add_eq hP'.symm
      rw [hcol_eq]
      refine Subalgebra.sub_mem _ (hhypA a ha) (aeval_mem_of_forall _ _ ?_ P)
      rintro (c | b | j)
      · exact ih c.1 c.2 (lt_trans c.2 ha)
      · exact hhypA b.1 (lt_trans b.2 ha)
      · simp only [Sum.elim_inr]
        split_ifs
        · exact hinpA
        · exact hhypA 0 (F.l_pos i)
  refine ⟨?_, fun a j => ?_⟩
  · show F.addVal ev 𝔭 (F.φ i).Q0 (F.φ i).expCoeff i ∈ Adj
    rw [hQ, hexp, hobs_val]
    exact hhypA 0 (F.l_pos i)
  · show F.addVal ev 𝔭 (F.φ i).Q0 ((F.φ i).colCoeff a.1 j.1) i ∈ Adj
    rw [hQ, hcol, hobs_val]
    exact hcolA a.1 a.2

/-! ### The formal identity -/

/-! ### Evaluation of convergent power series and the identity theorem -/

section EvalAt

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

lemma tri_cauchyAt [IsUltrametricDist K] (w : K) (F G : PowerSeries K)
    (hF : Summable (fun b : ℕ => PowerSeries.coeff b F * w ^ b))
    (hG : Summable (fun b : ℕ => PowerSeries.coeff b G * w ^ b)) :
    Summable (fun b : ℕ => PowerSeries.coeff b (F * G) * w ^ b) ∧
    ∑' b : ℕ, PowerSeries.coeff b (F * G) * w ^ b =
      (∑' b : ℕ, PowerSeries.coeff b F * w ^ b) *
        (∑' b : ℕ, PowerSeries.coeff b G * w ^ b) := by
  letI : NonarchimedeanRing K :=
    { toIsTopologicalRing := inferInstance
      is_nonarchimedean := (IsUltrametricDist.nonarchimedeanAddGroup (M := K)).is_nonarchimedean }
  have hprod := hF.mul_of_nonarchimedean hG
  have hkey : ∀ n : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (PowerSeries.coeff kl.1 F * w ^ kl.1) * (PowerSeries.coeff kl.2 G * w ^ kl.2) =
      PowerSeries.coeff n (F * G) * w ^ n := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [← h, pow_add]
    ring
  have hsum : Summable (fun n : ℕ => PowerSeries.coeff n (F * G) * w ^ n) := by
    have h := summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun b : ℕ => PowerSeries.coeff b F * w ^ b)
      (g := fun b : ℕ => PowerSeries.coeff b G * w ^ b) hprod
    exact (summable_congr hkey).mp h
  refine ⟨hsum, ?_⟩
  rw [Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hF hG hprod]
  exact tsum_congr fun n => (hkey n).symm

lemma tri_summable_C (w a : K) :
    Summable (fun b : ℕ => PowerSeries.coeff b (PowerSeries.C a) * w ^ b) ∧
    ∑' b : ℕ, PowerSeries.coeff b (PowerSeries.C a) * w ^ b = a := by
  have h : ∀ b ∉ ({0} : Finset ℕ), PowerSeries.coeff b (PowerSeries.C a) * w ^ b = 0 := by
    intro b hb
    rw [PowerSeries.coeff_C, if_neg (by simpa using hb), zero_mul]
  refine ⟨summable_of_ne_finset_zero h, ?_⟩
  rw [tsum_eq_sum h]
  simp

variable (Fq) in
/-- The `k`-subalgebra of power series that converge at `w`. -/
noncomputable def triConvAt (w : K) : Subalgebra (RatFunc Fq) (PowerSeries K) where
  carrier := {F | Summable fun n => PowerSeries.coeff n F * w ^ n}
  mul_mem' {F G} hF hG := by
    haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
    exact (tri_cauchyAt w F G hF hG).1
  add_mem' {F G} hF hG := by
    simp only [Set.mem_setOf_eq, map_add, add_mul]
    exact hF.add hG
  algebraMap_mem' a := by
    have h : algebraMap (RatFunc Fq) (PowerSeries K) a =
        PowerSeries.C (algebraMap (RatFunc Fq) K a) := by
      exact MvPowerSeries.algebraMap_apply
    show Summable fun n => PowerSeries.coeff n (algebraMap (RatFunc Fq) (PowerSeries K) a) * w ^ n
    rw [h]
    exact (tri_summable_C w _).1

variable (Fq) in
/-- Evaluation at `w` of convergent power series, a `k`-algebra map. -/
noncomputable def triEvalAt (w : K) : triConvAt Fq w →ₐ[RatFunc Fq] K where
  toFun F := ∑' n, PowerSeries.coeff n F.1 * w ^ n
  map_one' := by
    show ∑' n, PowerSeries.coeff n (PowerSeries.C (1 : K)) * w ^ n = 1
    exact (tri_summable_C w 1).2
  map_mul' F G := by
    haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
    exact (tri_cauchyAt w F.1 G.1 F.2 G.2).2
  map_zero' := by simp
  map_add' F G := by
    show ∑' n, PowerSeries.coeff n (F.1 + G.1) * w ^ n = _
    simp only [map_add, add_mul]
    exact Summable.tsum_add F.2 G.2
  commutes' a := by
    have h : algebraMap (RatFunc Fq) (PowerSeries K) a =
        PowerSeries.C (algebraMap (RatFunc Fq) K a) := by
      exact MvPowerSeries.algebraMap_apply
    show ∑' n, PowerSeries.coeff n (algebraMap (RatFunc Fq) (PowerSeries K) a) * w ^ n = _
    rw [h]
    exact (tri_summable_C w _).2

theorem triEvalAt_apply (w : K) (F : triConvAt Fq w) :
    triEvalAt Fq w F = ∑' n, PowerSeries.coeff n F.1 * w ^ n := rfl

theorem tri_coeff_addSeries_pow {C : Type*} [Field C] {Q : ℕ} (hQ : 2 ≤ Q) (s : ℕ → C) (m : ℕ) :
    PowerSeries.coeff (Q ^ m) (addSeries Q s) = s m := by
  have h : ∃ k, Q ^ m = Q ^ k := ⟨m, rfl⟩
  rw [addSeries, PowerSeries.coeff_mk, dif_pos h]
  congr 1
  exact (Nat.pow_right_injective hQ (Nat.find_spec h)).symm

theorem tri_coeff_addSeries_of_not {C : Type*} [Field C] {Q : ℕ} (s : ℕ → C) (n : ℕ)
    (hn : n ∉ Set.range (fun m : ℕ => Q ^ m)) : PowerSeries.coeff n (addSeries Q s) = 0 := by
  rw [addSeries, PowerSeries.coeff_mk, dif_neg]
  rintro ⟨k, hk⟩
  exact hn ⟨k, hk.symm⟩

/-- Evaluation of an additive series at `w` is `addConst`. -/
theorem tri_addSeries_eval {Q : ℕ} (hQ : 2 ≤ Q) (s : ℕ → K) (w : K)
    (hs : Summable fun m => s m * w ^ (Q ^ m)) :
    ∃ h : addSeries Q s ∈ triConvAt Fq w, triEvalAt Fq w ⟨_, h⟩ = addConst Q s w := by
  set f : ℕ → K := fun n => PowerSeries.coeff n (addSeries Q s) * w ^ n with hf
  have hinj : Function.Injective (fun m : ℕ => Q ^ m) := Nat.pow_right_injective hQ
  have hcomp : (f ∘ fun m => Q ^ m) = fun m => s m * w ^ (Q ^ m) := by
    funext m
    simp only [Function.comp_apply, hf, tri_coeff_addSeries_pow hQ]
  have hzero : ∀ x ∉ Set.range (fun m : ℕ => Q ^ m), f x = 0 := fun x hx => by
    simp only [hf, tri_coeff_addSeries_of_not s x hx, zero_mul]
  have hsum : Summable f := (hinj.summable_iff hzero).mp (hcomp ▸ hs)
  refine ⟨hsum, ?_⟩
  rw [triEvalAt_apply]
  change ∑' n, f n = _
  rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr hzero)]
  unfold addConst
  exact congrArg tsum hcomp

theorem tri_C_mem (w a : K) : PowerSeries.C a ∈ triConvAt Fq w := (tri_summable_C w a).1

theorem tri_C_eval (w a : K) : triEvalAt Fq w ⟨_, tri_C_mem w a⟩ = a := (tri_summable_C w a).2

/-- Identity theorem: a power series converging and vanishing at every point is zero. -/
theorem tri_eq_zero_of_eval (F : PowerSeries K)
    (hF : ∀ w : K, ∃ h : F ∈ triConvAt Fq w, triEvalAt Fq w ⟨F, h⟩ = 0) : F = 0 := by
  classical
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  by_contra hne
  have hex : ∃ n, PowerSeries.coeff n F ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (PowerSeries.ext fun n => by simpa using h n)
  set N := Nat.find hex with hNdef
  have hN : PowerSeries.coeff N F ≠ 0 := Nat.find_spec hex
  have hlow : ∀ n < N, PowerSeries.coeff n F = 0 := fun n hn => by
    have := Nat.find_min hex hn
    push_neg at this
    exact this
  set R : ℝ := (Fintype.card Fq : ℝ) with hRdef
  have hR1 : 1 < R := by rw [hRdef]; exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hR0 : 0 < R := lt_trans zero_lt_one hR1
  have hθ : ‖theta Fq K‖ = R := CinfField.norm_theta
  obtain ⟨hθs, -⟩ := hF (theta Fq K)
  have hθs' : Summable fun n => PowerSeries.coeff n F * theta Fq K ^ n := hθs
  obtain ⟨B0, hB0⟩ := (hθs'.tendsto_atTop_zero.norm).bddAbove_range
  set B : ℝ := max B0 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hB : ∀ n, ‖PowerSeries.coeff n F‖ * R ^ n ≤ B := by
    intro n
    have h := hB0 ⟨n, rfl⟩
    simp only [norm_mul, norm_pow, hθ] at h
    exact le_trans h (le_max_left _ _)
  set a : ℝ := ‖PowerSeries.coeff N F‖ with hadef
  have ha : 0 < a := norm_pos_iff.mpr hN
  have hε : 0 < a * R ^ (N + 1) / B := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hR1)
  set ρ : ℝ := R⁻¹ ^ k with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hR0.le) (inv_le_one_of_one_le₀ hR1.le)
  set w : K := (theta Fq K ^ k)⁻¹ with hwdef
  have hw : ‖w‖ = ρ := by rw [hwdef, norm_inv, norm_pow, hθ, hρdef, inv_pow]
  obtain ⟨hws, hw0⟩ := hF w
  have hws' : Summable fun n => PowerSeries.coeff n F * w ^ n := hws
  have hev : ∑' n, PowerSeries.coeff n F * w ^ n = 0 := hw0
  rw [hws'.tsum_eq_add_tsum_ite N] at hev
  set C : ℝ := B * (ρ / R) ^ (N + 1) with hCdef
  have hC0 : 0 ≤ C := by positivity
  have htail : ‖∑' n, (if n = N then 0 else PowerSeries.coeff n F * w ^ n)‖ ≤ C := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC0 fun n => ?_
    split_ifs with hn
    · simpa using hC0
    · rcases lt_or_gt_of_ne hn with hlt | hgt
      · rw [hlow n hlt, zero_mul, norm_zero]
        exact hC0
      · rw [norm_mul, norm_pow, hw]
        have hρR : 0 ≤ ρ / R := by positivity
        have hρR1 : ρ / R ≤ 1 := (div_le_one hR0).mpr (le_trans hρ1 hR1.le)
        calc ‖PowerSeries.coeff n F‖ * ρ ^ n
            = (‖PowerSeries.coeff n F‖ * R ^ n) * (ρ / R) ^ n := by
              rw [div_pow]; field_simp
          _ ≤ B * (ρ / R) ^ (N + 1) := by
              refine mul_le_mul (hB n) (pow_le_pow_of_le_one hρR hρR1 hgt) (by positivity) hBpos.le
  have hlead : ‖PowerSeries.coeff N F * w ^ N‖ = a * ρ ^ N := by
    rw [norm_mul, norm_pow, hw]
  have heq : PowerSeries.coeff N F * w ^ N =
      -∑' n, (if n = N then 0 else PowerSeries.coeff n F * w ^ n) := eq_neg_of_add_eq_zero_left hev
  have hlt : C < a * ρ ^ N := by
    have h1 : B * ρ < a * R ^ (N + 1) := by
      rw [lt_div_iff₀ hBpos] at hk
      linarith
    have hRN : 0 < R ^ (N + 1) := by positivity
    rw [hCdef, div_pow, pow_succ ρ N, mul_div_assoc', div_lt_iff₀ hRN]
    have hρN : 0 < ρ ^ N := by positivity
    nlinarith
  have := hlead ▸ congrArg norm heq
  rw [norm_neg] at this
  linarith

theorem tri_two_le_pow {r : ℕ} (hr : 0 < r) : 2 ≤ Fintype.card Fq ^ r := by
  have hcard2 : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  exact le_trans hcard2 (Nat.le_self_pow (Nat.ne_of_gt hr) (Fintype.card Fq))

/-- Evaluation of `aSer` with arithmetic constant parts at the centre `c`: `s(c + w)`. -/
theorem tri_aSer_eval {r : ℕ} (hr : 0 < r) (s : ℕ → K) (c w : K)
    (hs : ∀ z : K, Summable fun m => s m * z ^ ((Fintype.card Fq ^ r) ^ m)) :
    ∃ h : aSer (fun s => addConst (Fintype.card Fq ^ r) s c) (Fintype.card Fq ^ r) s ∈
        triConvAt Fq w,
      triEvalAt Fq w ⟨_, h⟩ = addConst (Fintype.card Fq ^ r) s (c + w) := by
  have hQ := tri_two_le_pow (Fq := Fq) hr
  obtain ⟨h1, e1⟩ := tri_addSeries_eval (Fq := Fq) hQ s w (hs w)
  have hC := tri_C_mem (Fq := Fq) w (addConst (Fintype.card Fq ^ r) s c)
  refine ⟨(triConvAt Fq w).add_mem hC h1, ?_⟩
  have hsplit : (⟨aSer (fun s => addConst (Fintype.card Fq ^ r) s c) (Fintype.card Fq ^ r) s,
      (triConvAt Fq w).add_mem hC h1⟩ : triConvAt Fq w) = ⟨_, hC⟩ + ⟨_, h1⟩ := rfl
  rw [hsplit, map_add, tri_C_eval, e1]
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card Fq (ringChar Fq)
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  haveI : CharP K (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
  exact (DrinfeldData.addConst_add (Fq := Fq) ⟨(n : ℕ) * r, by rw [hn, ← pow_mul]⟩
    (hs c) (hs w)).symm

theorem tri_summable_hyper {r : ℕ} (hr : 0 < r) (a : ℕ) (z : K) :
    Summable fun m => carlitzRankHyperCoeff (Fq := Fq) K r a m * z ^ ((Fintype.card Fq ^ r) ^ m) :=
  d9e_summable_expRank_powers (Fq := Fq) (K := K) r hr a z

theorem tri_summable_col {r : ℕ} (hr : 0 < r) (a : ℕ) (z : K) :
    Summable fun m => (carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff a 0 m *
      z ^ ((Fintype.card Fq ^ r) ^ m) := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  obtain ⟨C, hC⟩ := DrinfeldData.exists_growth_colCoeff (carlitzRankData (Fq := Fq) (K := K) r hr) a 0
  exact DrinfeldData.summable_addConst_of_growth (tri_two_le_pow (Fq := Fq) hr)
    (carlitzRankData (Fq := Fq) (K := K) r hr).r_pos hC z

theorem tri_summable_input (Q : ℕ) (z : K) :
    Summable fun m => (DrinfeldData.inputCoeff : ℕ → K) m * z ^ (Q ^ m) := by
  refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
  simp only [Finset.mem_singleton] at hm
  simp [DrinfeldData.inputCoeff, hm]

theorem tri_addConst_input (Q : ℕ) (u : K) :
    addConst Q (DrinfeldData.inputCoeff : ℕ → K) u = u := by
  unfold addConst
  rw [tsum_eq_single 0 fun m hm => by simp [DrinfeldData.inputCoeff, hm]]
  simp [DrinfeldData.inputCoeff]

/-- The reindexing bridge `e_r^{[a]}(u) = addConst (q^r) (hyper coefficients) u`. -/
theorem tri_addConst_hyper {r : ℕ} (hr : 0 < r) (a : ℕ) (u : K) :
    addConst (Fintype.card Fq ^ r) (carlitzRankHyperCoeff (Fq := Fq) K r a) u =
      carlitzRankHyperExp (Fq := Fq) r a u := by
  classical
  have hQ := tri_two_le_pow (Fq := Fq) hr
  obtain ⟨h, e⟩ := tri_addSeries_eval (Fq := Fq) hQ _ u (tri_summable_hyper hr a u)
  rw [← e, triEvalAt_apply]
  unfold carlitzRankHyperExp
  refine tsum_congr fun n => ?_
  congr 1
  by_cases hn : ∃ k, n = (Fintype.card Fq ^ r) ^ k
  · obtain ⟨k, rfl⟩ := hn
    rw [tri_coeff_addSeries_pow hQ]
    rfl
  · rw [tri_coeff_addSeries_of_not _ n (fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩),
      CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow r a n hn, map_zero]

theorem tri_addConst_hyper_zero {r : ℕ} (hr : 0 < r) (u : K) :
    addConst (Fintype.card Fq ^ r) (carlitzRankHyperCoeff (Fq := Fq) K r 0) u =
      (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u := by
  rw [tri_addConst_hyper hr, carlitzRankHyperExp_zero_eq_expVal r hr u]

end EvalAt

/-- **Analytic step of Lemma `tri` at a centre**. For the
Carlitz module `C^{(r)}` over a `C_∞`-like field `K` and a centre `c ∈ K`, the formal Lemma `tri`
holds in `K⟦W⟧` with constant parts `addConst (q^r) · c`, i.e. for the series
`s(c + W) = s(c) + s(W)` of the additive series `s = e_r^{[a]}, γ_a, Z, e_r`.
Proof route: `tri_carlitz_rank_core` at `u = c + w` gives, for every `w ∈ K`,
`e_r^{[a]}(c+w) = γ_a(c+w) + P_a(…(c+w))`; by `addConst_add` every term is `s(c) + s(w)`. The
series `addSeries (q^r) s` of the four families are entire (coefficient bounds of
`carlitzRank_expCoeff_norm`, `d9e_summable_expRank_powers`, private in `Denis/MultiRank.lean`),
evaluation of entire series is a ring homomorphism (absolutely summable Cauchy products), and the
bridge `addConst (q^r) (carlitzRankHyperCoeff K r a) u = carlitzRankHyperExp r a u` is the
reindexing `tsum_range` of `carlitzRankHyperExp_zero_eq_expVal`. So the difference of the two
sides is an entire series in `W` vanishing at every `w ∈ K`; the identity theorem (lowest nonzero
coefficient dominates on a small disc `‖w‖ = q^{-N}`) shows that it is zero. For `a = 0` take
`P = X (inr (inr 0))`: `e_r^{[0]} = e_r = γ_0 + Z` (`carlitzRank_colCoeff_zero_zero_addConst`). -/
theorem tri_formal_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (r : ℕ) (hr : 0 < r) (c : K) :
    TriFormal (Fq := Fq) (fun s => addConst (Fintype.card Fq ^ r) s c) (Fintype.card Fq ^ r)
      (carlitzRankHyperCoeff (Fq := Fq) K r)
      (fun a => (carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff a 0) := by
  classical
  set Q := Fintype.card Fq ^ r with hQdef
  set κ : (ℕ → K) → K := fun s => addConst Q s c with hκ
  set hyp := carlitzRankHyperCoeff (Fq := Fq) K r with hhyp
  set col : ℕ → ℕ → K := fun a => (carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff a 0
    with hcol
  intro a
  -- the pointwise identity, every term written as `addConst`
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin a ⊕ Fin a ⊕ Fin 2) (RatFunc Fq), ∀ u : K,
      addConst Q (hyp a) u = addConst Q (col a) u +
        MvPolynomial.aeval (Sum.elim (fun c' : Fin a => addConst Q (col c'.1) u)
          (Sum.elim (fun b : Fin a => addConst Q (hyp b.1) u)
            (fun j : Fin 2 => if j.1 = 0 then addConst Q DrinfeldData.inputCoeff u
              else addConst Q (hyp 0) u))) P := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      refine ⟨MvPolynomial.X (Sum.inr (Sum.inr 0)), fun u => ?_⟩
      simp only [MvPolynomial.aeval_X, Sum.elim_inr, Fin.val_zero, if_true]
      rw [tri_addConst_input, hhyp, tri_addConst_hyper_zero hr, hcol,
        carlitzRank_colCoeff_zero_zero_addConst r hr u]
      ring
    · obtain ⟨P, hP⟩ := tri_carlitz_rank_core (Fq := Fq) (K := K) r hr a ha
      refine ⟨P, fun u => ?_⟩
      rw [hhyp, tri_addConst_hyper hr, hP u]
      congr 1
      refine congrArg (fun g => MvPolynomial.aeval (R := RatFunc Fq) g P) (funext fun x => ?_)
      rcases x with c' | b | j
      · rfl
      · exact (tri_addConst_hyper hr b.1 u).symm
      · fin_cases j
        · simp [tri_addConst_input]
        · simp only [Sum.elim_inr, Fin.isValue, Fin.val_one, one_ne_zero, if_false]
          exact (tri_addConst_hyper_zero hr u).symm
  refine ⟨P, ?_⟩
  -- summability of the four families
  let sx : Fin a ⊕ Fin a ⊕ Fin 2 → ℕ → K := Sum.elim (fun c' => col c'.1)
    (Sum.elim (fun b => hyp b.1) (fun j => if j.1 = 0 then DrinfeldData.inputCoeff else hyp 0))
  have hS_hyp : ∀ b z, Summable fun m => hyp b m * z ^ (Q ^ m) :=
    fun b z => tri_summable_hyper hr b z
  have hS_col : ∀ b z, Summable fun m => col b m * z ^ (Q ^ m) :=
    fun b z => tri_summable_col hr b z
  have hS_x : ∀ x z, Summable fun m => sx x m * z ^ (Q ^ m) := by
    intro x z
    rcases x with c' | b | j
    · exact hS_col _ z
    · exact hS_hyp _ z
    · simp only [sx, Sum.elim_inr]
      split_ifs
      · exact tri_summable_input Q z
      · exact hS_hyp 0 z
  have hfam : (Sum.elim (fun c' : Fin a => aSer κ Q (col c'.1))
      (Sum.elim (fun b : Fin a => aSer κ Q (hyp b.1))
        (fun j : Fin 2 => if j.1 = 0 then aSer κ Q DrinfeldData.inputCoeff
          else aSer κ Q (hyp 0)))) = fun x => aSer κ Q (sx x) := by
    funext x
    rcases x with c' | b | j
    · rfl
    · rfl
    · simp only [sx, Sum.elim_inr]
      split_ifs <;> rfl
  change aSer κ Q (hyp a) = aSer κ Q (col a) + MvPolynomial.aeval (Sum.elim
    (fun c' : Fin a => aSer κ Q (col c'.1)) (Sum.elim (fun b : Fin a => aSer κ Q (hyp b.1))
      (fun j : Fin 2 => if j.1 = 0 then aSer κ Q DrinfeldData.inputCoeff
        else aSer κ Q (hyp 0)))) P
  rw [hfam, ← sub_eq_zero]
  apply tri_eq_zero_of_eval (Fq := Fq)
  intro w
  have hev := fun s hs => tri_aSer_eval (Fq := Fq) hr s c w hs
  choose hmem heval using fun x => hev (sx x) (hS_x x)
  let G : Fin a ⊕ Fin a ⊕ Fin 2 → triConvAt Fq w := fun x => ⟨_, hmem x⟩
  obtain ⟨h1, e1⟩ := hev (hyp a) (hS_hyp a)
  obtain ⟨h2, e2⟩ := hev (col a) (hS_col a)
  have hG : (triConvAt Fq w).val (MvPolynomial.aeval G P) =
      MvPolynomial.aeval (fun x => aSer κ Q (sx x)) P := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hval : aSer κ Q (hyp a) - (aSer κ Q (col a) +
      MvPolynomial.aeval (fun x => aSer κ Q (sx x)) P) =
      (((⟨_, h1⟩ : triConvAt Fq w) - (⟨_, h2⟩ + MvPolynomial.aeval G P)) : triConvAt Fq w).1 := by
    rw [← hG]
    rfl
  refine ⟨hval ▸ Subtype.property _, ?_⟩
  have hsub : (⟨_, hval ▸ Subtype.property _⟩ : triConvAt Fq w) =
      (⟨_, h1⟩ : triConvAt Fq w) - (⟨_, h2⟩ + MvPolynomial.aeval G P) := Subtype.ext hval
  rw [hsub, map_sub, map_add, e1, e2, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hGe : (fun x => triEvalAt Fq w (G x)) = Sum.elim (fun c' : Fin a => addConst Q (col c'.1) (c + w))
          (Sum.elim (fun b : Fin a => addConst Q (hyp b.1) (c + w))
            (fun j : Fin 2 => if j.1 = 0 then addConst Q DrinfeldData.inputCoeff (c + w)
              else addConst Q (hyp 0) (c + w))) := by
    funext x
    rw [heval x]
    rcases x with c' | b | j
    · rfl
    · rfl
    · simp only [sx, Sum.elim_inr]
      split_ifs <;> rfl
  rw [hGe, hP (c + w), sub_self]

private lemma addSeries_map {A B : Type*} [Field A] [Field B] (f : A →+* B) (Q : ℕ)
    (s : ℕ → A) : PowerSeries.map f (addSeries Q s) = addSeries Q (fun m => f (s m)) := by
  ext m
  simp only [addSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> simp

private lemma mapAlgHom_aSer_zero {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) (Q : ℕ) (s : ℕ → A) :
    PowerSeries.mapAlgHom f (aSer (fun _ => 0) Q s) = aSer (fun _ => 0) Q (fun m => f (s m)) := by
  simp only [aSer, map_zero, zero_add]
  exact addSeries_map f.toRingHom Q s

/-- Both sides of the formal identity commute with a coefficient map. -/
private lemma triFormal_sides_map {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) (Q : ℕ) (hyper col : ℕ → ℕ → A) (a : ℕ)
    (P : MvPolynomial (Fin a ⊕ Fin a ⊕ Fin 2) (RatFunc Fq)) :
    PowerSeries.mapAlgHom f (aSer (fun _ => 0) Q (col a) +
      MvPolynomial.aeval (Sum.elim (fun c : Fin a => aSer (fun _ => 0) Q (col c.1))
        (Sum.elim (fun b : Fin a => aSer (fun _ => 0) Q (hyper b.1))
          (fun j : Fin 2 => if j.1 = 0 then aSer (fun _ => 0) Q DrinfeldData.inputCoeff
            else aSer (fun _ => 0) Q (hyper 0)))) P) =
    aSer (fun _ => 0) Q (fun m => f (col a m)) +
      MvPolynomial.aeval (Sum.elim (fun c : Fin a => aSer (fun _ => 0) Q (fun m => f (col c.1 m)))
        (Sum.elim (fun b : Fin a => aSer (fun _ => 0) Q (fun m => f (hyper b.1 m)))
          (fun j : Fin 2 => if j.1 = 0 then aSer (fun _ => 0) Q DrinfeldData.inputCoeff
            else aSer (fun _ => 0) Q (fun m => f (hyper 0 m))))) P := by
  rw [map_add, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, mapAlgHom_aSer_zero]
  congr 1
  refine congrArg (fun g => MvPolynomial.aeval g P) (funext fun x => ?_)
  rcases x with c | b | j
  · exact mapAlgHom_aSer_zero f Q _
  · exact mapAlgHom_aSer_zero f Q _
  · simp only [Sum.elim_inr]
    split_ifs
    · rw [mapAlgHom_aSer_zero]
      congr 1
      funext m
      simp only [DrinfeldData.inputCoeff]
      split_ifs <;> simp
    · exact mapAlgHom_aSer_zero f Q _

theorem triFormal_map {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) (Q : ℕ) (hyper col : ℕ → ℕ → A)
    (h : TriFormal (Fq := Fq) (fun _ => 0) Q hyper col) :
    TriFormal (Fq := Fq) (fun _ => 0) Q (fun a m => f (hyper a m)) (fun a m => f (col a m)) := by
  intro a
  obtain ⟨P, hP⟩ := h a
  refine ⟨P, ?_⟩
  have h1 := congrArg (PowerSeries.mapAlgHom f) hP
  rw [mapAlgHom_aSer_zero, triFormal_sides_map] at h1
  exact h1

theorem triFormal_of_map {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) (Q : ℕ) (hyper col : ℕ → ℕ → A)
    (h : TriFormal (Fq := Fq) (fun _ => 0) Q (fun a m => f (hyper a m)) (fun a m => f (col a m))) :
    TriFormal (Fq := Fq) (fun _ => 0) Q hyper col := by
  intro a
  obtain ⟨P, hP⟩ := h a
  refine ⟨P, ?_⟩
  have hinj : Function.Injective (PowerSeries.mapAlgHom f) :=
    PowerSeries.map_injective f.toRingHom f.toRingHom.injective
  apply hinj
  rw [mapAlgHom_aSer_zero, triFormal_sides_map]
  exact hP

theorem theta_map {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) : f (theta Fq A) = theta Fq B := by
  simp [theta]

theorem expCoeffF_map {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) (r : ℕ) (hr : 0 < r) (m : ℕ) :
    (carlitzRankDataF (Fq := Fq) (C := B) r hr).expCoeff m =
      f ((carlitzRankDataF (Fq := Fq) (C := A) r hr).expCoeff m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [DrinfeldData.expCoeff]
    | succ n =>
      rw [DrinfeldData.expCoeff, DrinfeldData.expCoeff]
      simp only [map_mul, map_inv₀, map_sub, map_pow, map_sum, theta_map]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [ih (n - j) (by omega)]
      congr 1
      simp only [carlitzRankDataF]
      split_ifs <;> simp

private lemma colCoeffF_map {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) (r : ℕ) (hr : 0 < r) (a j m : ℕ) :
    (carlitzRankDataF (Fq := Fq) (C := B) r hr).colCoeff a j m =
      f ((carlitzRankDataF (Fq := Fq) (C := A) r hr).colCoeff a j m) := by
  unfold DrinfeldData.colCoeff
  split_ifs
  · rw [map_div₀, map_pow, map_pow, map_sub, map_pow, theta_map, expCoeffF_map f]
    rfl
  · simp

/-- Over `k` the exponential coefficients are `D_{r,m}^{-1}`. -/
private lemma expCoeffF_rat (r : ℕ) (hr : 0 < r) (m : ℕ) :
    (carlitzRankDataF (Fq := Fq) (C := RatFunc Fq) r hr).expCoeff m =
      (CarlitzAxSchanuelB.DrankRat (Fq := Fq) r m)⁻¹ := by
  let φ := carlitzRankDataF (Fq := Fq) (C := RatFunc Fq) r hr
  have hQ0 : φ.Q0 = CarlitzAxSchanuelB.qRank (Fq := Fq) r := by
    simp [φ, carlitzRankDataF, DrinfeldData.Q0, CarlitzAxSchanuelB.qRank]
  induction m with
  | zero =>
      simp [DrinfeldData.expCoeff, CarlitzAxSchanuelB.DrankRat, CarlitzAxSchanuelB.Drank]
  | succ m ih =>
      rw [show φ.expCoeff (m + 1) =
          (theta Fq (RatFunc Fq) ^ (φ.Q0 ^ (m + 1)) - theta Fq (RatFunc Fq))⁻¹ *
            φ.expCoeff m ^ φ.Q0 by
        simp [DrinfeldData.expCoeff, φ, carlitzRankDataF, DrinfeldData.Q0]]
      rw [ih, hQ0]
      have hDrank_succ : CarlitzAxSchanuelB.Drank (Fq := Fq) r (m + 1) =
          (Polynomial.X ^ (CarlitzAxSchanuelB.qRank (Fq := Fq) r ^ (m + 1)) -
              Polynomial.X) *
            (CarlitzAxSchanuelB.Drank (Fq := Fq) r m) ^
              CarlitzAxSchanuelB.qRank (Fq := Fq) r := rfl
      have hDinv : (CarlitzAxSchanuelB.DrankRat (Fq := Fq) r (m + 1))⁻¹ =
          (algebraMap (Polynomial Fq) (RatFunc Fq)
              (Polynomial.X ^ (CarlitzAxSchanuelB.qRank (Fq := Fq) r ^ (m + 1)) -
                Polynomial.X))⁻¹ *
            (CarlitzAxSchanuelB.DrankRat (Fq := Fq) r m)⁻¹ ^
              CarlitzAxSchanuelB.qRank (Fq := Fq) r := by
        unfold CarlitzAxSchanuelB.DrankRat
        rw [hDrank_succ, map_mul, map_pow, mul_inv, inv_pow, mul_comm]
      rw [hDinv]
      congr 1
      simp [theta, map_sub, map_pow, RatFunc.algebraMap_X]

/-- `e_r^{[0]}` and `e_r` have the same additive coefficients. -/
theorem expCoeffF_eq_hyperCoeff_zero {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (r : ℕ) (hr : 0 < r) :
    (carlitzRankDataF (Fq := Fq) (C := C) r hr).expCoeff =
      carlitzRankHyperCoeff (Fq := Fq) C r 0 := by
  funext m
  rw [expCoeffF_map (Algebra.ofId (RatFunc Fq) C), expCoeffF_rat]
  unfold carlitzRankHyperCoeff
  rw [CarlitzAxSchanuelB.expRankCoeff_eq_of_pow r hr 0 m, CarlitzAxSchanuelB.hasseDerivRat_zero]
  rfl

private lemma addConst_zero_right (Q : ℕ) (hQ : 0 < Q) {K : Type*} [NormedField K]
    (s : ℕ → K) : addConst Q s 0 = 0 := by
  unfold addConst
  simp [zero_pow (pow_ne_zero _ hQ.ne')]

/-- PB-L2 core: the formal Lemma `tri` with zero constants over any field `C ⊇ k`. -/
theorem tri_formal_rel {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (r : ℕ) (hr : 0 < r) :
    TriFormal (Fq := Fq) (fun _ => 0) (Fintype.card Fq ^ r) (carlitzRankHyperCoeff (Fq := Fq) C r)
      (fun a => (carlitzRankDataF (Fq := Fq) (C := C) r hr).colCoeff a 0) := by
  have hK := tri_formal_arith (Fq := Fq) (K := Cinf Fq) r hr 0
  have h0 : (fun s => addConst (Fintype.card Fq ^ r) s (0 : Cinf Fq)) = fun _ => 0 :=
    funext fun s => addConst_zero_right _ (pow_pos Fintype.card_pos r) s
  rw [h0] at hK
  have hk : TriFormal (Fq := Fq) (fun _ => 0) (Fintype.card Fq ^ r)
      (carlitzRankHyperCoeff (Fq := Fq) (RatFunc Fq) r)
      (fun a => (carlitzRankDataF (Fq := Fq) (C := RatFunc Fq) r hr).colCoeff a 0) := by
    refine triFormal_of_map (Algebra.ofId (RatFunc Fq) (Cinf Fq)) _ _ _ ?_
    convert hK using 2
    · rfl
    · funext m
      rw [carlitzRankData_eq_F, colCoeffF_map (Algebra.ofId (RatFunc Fq) (Cinf Fq))]
  have hC := triFormal_map (Algebra.ofId (RatFunc Fq) C) _ _ _ hk
  convert hC using 2
  · rfl
  · funext m
    rw [colCoeffF_map (Algebra.ofId (RatFunc Fq) C)]

end DenisAxSchanuel
