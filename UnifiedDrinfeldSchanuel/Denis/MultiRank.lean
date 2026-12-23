module

public import UnifiedDrinfeldSchanuel.Denis.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Several Carlitz ranks: wave 1 of Phase B (`thm:main`(b), `cor:carlitz`)

Preprint `body.tex`, §`sec:scalar` for a general finite set `𝓡` of ranks: `s = lcm 𝓡`,
`Q = q^s`, `m_r = s / r`, `a_r(t) = ∏_{j < m_r} (t - θ^{q_r^j})` with `q_r = q^r`.
`C^{(r)}` is `carlitzRankData r` (`Q₀ = q^r`, rank one, `κ_1 = 1`), with exponential `e_r`.
Frozen definitions (owner): `carlitzRankData`, `aPoly`, `carlitzRankHyperExp`.
-/

namespace DenisAxSchanuel

open PowerSeries
open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

/-- The Carlitz module `C^{(r)}` of `𝔽_{q^r}`: `φ_T(Z) = θ Z + Z^{q^r}` (`s = r`, rank one). -/
noncomputable def carlitzRankData (r : ℕ) (hr : 0 < r) : DrinfeldData Fq K where
  s := r
  s_pos := hr
  r := 1
  r_pos := Nat.one_pos
  κ := fun j => if j = 1 then 1 else 0
  κ_alg := fun j => by
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  κ_top := by simp
  κ_supp := fun j hj => by
    rcases hj with h | h
    · simp [h]
    · have : j ≠ 1 := by omega
      simp [this]

/-- `a_r(t) = ∏_{j < m} (t - θ^{(q^r)^j})` (here `m = m_r` is passed explicitly). -/
noncomputable def aPoly (r m : ℕ) : Polynomial K :=
  ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ j)))

/-- `e_r^{[a]}(u) = ∑_m (∂^{[a]} D_{r,m}^{-1}) u^{q_r^m}` (Phase B `expRankCoeff r a`). -/
noncomputable def carlitzRankHyperExp {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (r a : ℕ) (u : K) : K :=
  ∑' m, algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a m) * u ^ m

variable [CinfField Fq K]

/-- Helper: the `q`-power Frobenius endomorphism of `K` (same as in `Denis/Basic.lean`). -/
noncomputable def qPowRingHom_Denis_MultiRank (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] : K →+* K where
  toFun x := x ^ Fintype.card Fq
  map_one' := one_pow _
  map_mul' _ _ := mul_pow _ _ _
  map_zero' := zero_pow Fintype.card_ne_zero
  map_add' a b := by
    have : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
    obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
    have hch : CharP (RatFunc Fq) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
    have : CharP K (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
    rw [hk, add_pow_char_pow]

/-- Helper: `k`-fold iterate of `qPowRingHom_Denis_MultiRank Fq K` (`x ↦ x^{q^k}`). -/
private noncomputable def qPowIterHom (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] (k : ℕ) : K →+* K :=
  Nat.recOn k (RingHom.id K) fun _ ih => (qPowRingHom_Denis_MultiRank Fq K).comp ih

private lemma qPowIterHom_apply (k : ℕ) (x : K) :
    qPowIterHom Fq K k x = x ^ (Fintype.card Fq ^ k) := by
  induction k with
  | zero => simp [qPowIterHom]
  | succ k ih =>
    have hstep : qPowIterHom Fq K (k + 1) x = qPowRingHom_Denis_MultiRank Fq K (qPowIterHom Fq K k x) := rfl
    rw [hstep, ih]
    change (x ^ (Fintype.card Fq ^ k)) ^ Fintype.card Fq = _
    rw [← pow_mul, ← pow_succ]

private lemma coeffPow_pow_eq_map (k : ℕ) (f : PowerSeries K) :
    coeffPow (Fintype.card Fq ^ k) f = PowerSeries.map (qPowIterHom Fq K k) f := by
  ext n
  rw [coeffPow, PowerSeries.coeff_mk, PowerSeries.coeff_map, qPowIterHom_apply]

private lemma coeffPow_pow_coe_polynomial (k : ℕ) (P : Polynomial K) :
    coeffPow (Fintype.card Fq ^ k) (P : PowerSeries K) =
      ((P.map (qPowIterHom Fq K k) : Polynomial K) : PowerSeries K) := by
  ext n
  rw [coeffPow, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_map, qPowIterHom_apply]

omit [Field Fq] [Algebra (RatFunc Fq) K] [CinfField Fq K] in
private lemma coeffPow_pow_comp (a b : ℕ) (f : PowerSeries K) :
    coeffPow (Fintype.card Fq ^ a) (coeffPow (Fintype.card Fq ^ b) f) =
      coeffPow (Fintype.card Fq ^ (b + a)) f := by
  ext n
  simp only [coeffPow, PowerSeries.coeff_mk, ← pow_mul, ← pow_add]


/-! ### Helpers for B1: Frobenius orbits and root multiplicities -/

private lemma theta_pow_pow_injective (a b : ℕ)
    (h : theta Fq K ^ (Fintype.card Fq ^ a) = theta Fq K ^ (Fintype.card Fq ^ b)) : a = b := by
  by_contra hne
  have hqR : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hqN : 1 < Fintype.card Fq := Fintype.one_lt_card
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hNorm := congrArg norm h
    rw [norm_pow, norm_pow, CinfField.norm_theta] at hNorm
    have hpow : Fintype.card Fq ^ a < Fintype.card Fq ^ b :=
      pow_lt_pow_right₀ hqN hlt
    have hltR := pow_lt_pow_right₀ hqR hpow
    exact (ne_of_lt hltR) hNorm
  · have hNorm := congrArg norm h.symm
    rw [norm_pow, norm_pow, CinfField.norm_theta] at hNorm
    have hpow : Fintype.card Fq ^ b < Fintype.card Fq ^ a :=
      pow_lt_pow_right₀ hqN hgt
    have hltR := pow_lt_pow_right₀ hqR hpow
    exact (ne_of_lt hltR) hNorm

private lemma coe_finset_prod {ι : Type*} (t : Finset ι) (f : ι → Polynomial K) :
    (∏ i ∈ t, (f i : PowerSeries K)) =
      ((∏ i ∈ t, f i : Polynomial K) : PowerSeries K) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]

private lemma aPoly_ne_zero (r m : ℕ) : aPoly (Fq := Fq) (K := K) r m ≠ 0 := by
  unfold aPoly
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact Polynomial.X_sub_C_ne_zero _

private lemma rootMultiplicity_finset_prod {ι : Type*} (t : Finset ι)
    (f : ι → Polynomial K) (hf : ∀ i ∈ t, f i ≠ 0) (x : K) :
    (∏ i ∈ t, f i).rootMultiplicity x = ∑ i ∈ t, (f i).rootMultiplicity x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Polynomial.rootMultiplicity_mul
          (mul_ne_zero (hf a (Finset.mem_insert_self a t))
            (Finset.prod_ne_zero_iff.mpr fun i hi =>
              hf i (Finset.mem_insert_of_mem hi))),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma rootMultiplicity_pow (x : K) (p : Polynomial K) (hp : p ≠ 0) (n : ℕ) :
    (p ^ n).rootMultiplicity x = n * p.rootMultiplicity x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp),
        ih, Nat.succ_mul]

private lemma rootMultiplicity_mul3 (x : K) {a b c : Polynomial K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * b * c).rootMultiplicity x =
      a.rootMultiplicity x + b.rootMultiplicity x + c.rootMultiplicity x := by
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero ha hb) hc),
    Polynomial.rootMultiplicity_mul (mul_ne_zero ha hb)]

private lemma sum_range_indicator_mul {s r i : ℕ} (hr0 : 0 < r) (hr : r ∣ s) (hi : i < s) :
    (∑ j ∈ Finset.range (s / r), if i = r * j then (1 : ℕ) else 0) =
      if r ∣ i then 1 else 0 := by
  by_cases hd : r ∣ i
  · rw [if_pos hd]
    let j0 : ℕ := i / r
    have hj0_eq : r * j0 = i := Nat.mul_div_cancel' hd
    have hsr : r * (s / r) = s := Nat.mul_div_cancel' hr
    have hj0_lt : j0 < s / r := by
      have : r * j0 < r * (s / r) := by rw [hj0_eq, hsr]; exact hi
      exact Nat.lt_of_mul_lt_mul_left this
    rw [Finset.sum_eq_single j0]
    · rw [if_pos hj0_eq.symm]
    · intro j hj hne
      rw [if_neg]
      intro hEq
      apply hne
      apply Nat.mul_left_cancel hr0
      omega
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj0_lt) hnot
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro hEq
    exact hd ⟨j, hEq⟩

private lemma rootMultiplicity_aPoly {s i r : ℕ} (hi : i < s) (hr : r ∣ s) (hr0 : 0 < r) :
    (aPoly (Fq := Fq) (K := K) r (s / r)).rootMultiplicity
        (theta Fq K ^ (Fintype.card Fq ^ i)) =
      if r ∣ i then 1 else 0 := by
  classical
  unfold aPoly
  rw [rootMultiplicity_finset_prod (Finset.range (s / r))
    (fun j => Polynomial.X - Polynomial.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ j)))
    (fun j _ => Polynomial.X_sub_C_ne_zero _)]
  have hcond : ∀ j : ℕ,
      (theta Fq K ^ (Fintype.card Fq ^ i) =
        theta Fq K ^ ((Fintype.card Fq ^ r) ^ j)) ↔ i = r * j := by
    intro j
    rw [← pow_mul]
    constructor
    · intro h
      exact theta_pow_pow_injective i (r * j) h
    · intro h
      rw [h]
  simp_rw [Polynomial.rootMultiplicity_X_sub_C, hcond]
  exact sum_range_indicator_mul hr0 hr hi

private lemma qPowIterHom_injective (s : ℕ) :
    Function.Injective (qPowIterHom Fq K s) :=
  (qPowIterHom Fq K s).injective

private noncomputable def qRootQ (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] (s : ℕ) (x : K) : K := by
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have hpos : 0 < Fintype.card Fq ^ s :=
    pow_pos (Nat.pos_of_ne_zero Fintype.card_ne_zero) s
  exact Classical.choose (IsAlgClosed.exists_pow_nat_eq (k := K) x hpos)

private lemma qRootQ_pow (s : ℕ) (x : K) :
    (qRootQ Fq K s x) ^ (Fintype.card Fq ^ s) = x := by
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have hpos : 0 < Fintype.card Fq ^ s :=
    pow_pos (Nat.pos_of_ne_zero Fintype.card_ne_zero) s
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (k := K) x hpos)

private noncomputable def orbitPoint (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (s i : ℕ) (n : ℤ) : K :=
  if 0 ≤ n then
    (theta Fq K ^ (Fintype.card Fq ^ i)) ^ ((Fintype.card Fq ^ s) ^ n.toNat)
  else
    (qRootQ Fq K s)^[(-n).toNat] (theta Fq K ^ (Fintype.card Fq ^ i))

private lemma orbitPoint_zero (s i : ℕ) :
    orbitPoint Fq K s i 0 = theta Fq K ^ (Fintype.card Fq ^ i) := by
  simp [orbitPoint]

private lemma orbitPoint_of_nonneg {s i : ℕ} {n : ℤ} (hn : 0 ≤ n) :
    orbitPoint Fq K s i n =
      theta Fq K ^ (Fintype.card Fq ^ (i + s * n.toNat)) := by
  rw [orbitPoint, if_pos hn]
  change (theta Fq K ^ (Fintype.card Fq ^ i)) ^ ((Fintype.card Fq ^ s) ^ n.toNat) = _
  rw [← pow_mul, ← pow_mul, ← pow_add]

private lemma orbitPoint_succ_pow (s i : ℕ) (n : ℤ) :
    (orbitPoint Fq K s i n) ^ (Fintype.card Fq ^ s) = orbitPoint Fq K s i (n + 1) := by
  by_cases hn : 0 ≤ n
  · rw [orbitPoint_of_nonneg hn, orbitPoint_of_nonneg (by omega)]
    rw [← pow_mul, ← pow_add]
    congr 1
    congr 1
    have hto : (n + 1).toNat = n.toNat + 1 := by omega
    rw [hto]; ring
  · have h1 : ¬ 0 ≤ n := by omega
    rw [orbitPoint, if_neg h1]
    have hk : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
    have hright : orbitPoint Fq K s i (n + 1) =
        (qRootQ Fq K s)^[(-(n + 1)).toNat] (theta Fq K ^ (Fintype.card Fq ^ i)) := by
      by_cases hq : 0 ≤ n + 1
      · have hn1 : n = -1 := by omega
        subst hn1
        simp [orbitPoint]
      · rw [orbitPoint, if_neg (by omega)]
    rw [hright, hk, Function.iterate_succ_apply']
    exact qRootQ_pow s _

private lemma orbitPoint_pow_iter (s i : ℕ) (n : ℤ) (k : ℕ) :
    (orbitPoint Fq K s i n) ^ ((Fintype.card Fq ^ s) ^ k) =
      orbitPoint Fq K s i (n + (k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_mul, ih, orbitPoint_succ_pow]
      congr 1
      push_cast; ring

private lemma orbitPoint_injective (s i : ℕ) (hs : 0 < s) :
    Function.Injective (orbitPoint Fq K s i) := by
  intro n m hnm
  let K0 : ℕ := max (-n).toNat (-m).toNat
  have hn0 : 0 ≤ n + (K0 : ℤ) := by omega
  have hm0 : 0 ≤ m + (K0 : ℤ) := by omega
  have hEq := congrArg (fun x : K => x ^ ((Fintype.card Fq ^ s) ^ K0)) hnm
  rw [orbitPoint_pow_iter, orbitPoint_pow_iter] at hEq
  rw [orbitPoint_of_nonneg hn0, orbitPoint_of_nonneg hm0] at hEq
  have hexp := theta_pow_pow_injective _ _ hEq
  have hcancel : (n + (K0 : ℤ)).toNat = (m + (K0 : ℤ)).toNat := by
    have := Nat.add_left_cancel hexp
    exact Nat.mul_left_cancel hs this
  have hn_eq : ((n + (K0 : ℤ)).toNat : ℤ) = n + (K0 : ℤ) :=
    Int.toNat_of_nonneg hn0
  have hm_eq : ((m + (K0 : ℤ)).toNat : ℤ) = m + (K0 : ℤ) :=
    Int.toNat_of_nonneg hm0
  have : n + (K0 : ℤ) = m + (K0 : ℤ) := by
    rw [← hn_eq, ← hm_eq, hcancel]
  omega

private lemma theta_pow_Q_pow (s e k : ℕ) :
    (theta Fq K ^ (Fintype.card Fq ^ e)) ^ ((Fintype.card Fq ^ s) ^ k) =
      theta Fq K ^ (Fintype.card Fq ^ (e + s * k)) := by
  rw [← pow_mul, ← pow_mul, ← pow_add]

private lemma orbitPoint_ne_theta_pow {s i e : ℕ} (hs : 0 < s) (hi : i < s) (he : e < s)
    {n : ℤ} (hn : n ≠ 0) :
    orbitPoint Fq K s i n ≠ theta Fq K ^ (Fintype.card Fq ^ e) := by
  intro hEq
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · let k : ℕ := (-n).toNat
    have hk1 : 1 ≤ k := by omega
    have hnk : n + (k : ℤ) = 0 := by omega
    have h1 := congrArg (fun x : K => x ^ ((Fintype.card Fq ^ s) ^ k)) hEq
    rw [orbitPoint_pow_iter, hnk, orbitPoint_zero, theta_pow_Q_pow] at h1
    have hexp := theta_pow_pow_injective i (e + s * k) h1
    have hge : s ≤ s * k := by
      calc s = s * 1 := (mul_one s).symm
        _ ≤ s * k := Nat.mul_le_mul_left s hk1
    omega
  · rw [orbitPoint_of_nonneg (le_of_lt hpos)] at hEq
    have hexp := theta_pow_pow_injective _ _ hEq
    have hn1 : 1 ≤ n.toNat := by omega
    have hge : s ≤ s * n.toNat := by
      calc s = s * 1 := (mul_one s).symm
        _ ≤ s * n.toNat := Nat.mul_le_mul_left s hn1
    omega

/-- B1 (`lem:weights`, general `𝓡`). Let `𝓡` be a finite set of positive ranks with
`r ∣ s` for all `r ∈ 𝓡`, `Q = q^s`, and `d : 𝓡 → ℤ`. If `h = P/R ∈ K(t)^×` satisfies
`σ_Q(h)/h = ∏ a_r^{d_r}` (written without denominators), then all `d_r = 0`. -/
theorem weights_multi_eq_zero (𝓡 : Finset ℕ) (h𝓡 : ∀ r ∈ 𝓡, 0 < r) (s : ℕ) (hs_pos : 0 < s)
    (hs : ∀ r ∈ 𝓡, r ∣ s) (d : ℕ → ℤ) (P R : Polynomial K) (hP : P ≠ 0) (hR : R ≠ 0)
    (h : coeffPow (Fintype.card Fq ^ s) (P : PowerSeries K) * (R : PowerSeries K) *
        ∏ r ∈ 𝓡, ((aPoly (Fq := Fq) r (s / r) ^ (-d r).toNat : Polynomial K) : PowerSeries K) =
      (P : PowerSeries K) * coeffPow (Fintype.card Fq ^ s) (R : PowerSeries K) *
        ∏ r ∈ 𝓡, ((aPoly (Fq := Fq) r (s / r) ^ (d r).toNat : Polynomial K) : PowerSeries K)) :
    ∀ r ∈ 𝓡, d r = 0 := by
  classical
  let f : K →+* K := qPowIterHom Fq K s
  have hf_inj : Function.Injective f := qPowIterHom_injective s
  have hf_apply : ∀ x : K, f x = x ^ (Fintype.card Fq ^ s) := fun x =>
    qPowIterHom_apply s x
  let σP : Polynomial K := P.map f
  let σR : Polynomial K := R.map f
  let Aplus : Polynomial K :=
    ∏ r ∈ 𝓡, (aPoly (Fq := Fq) (K := K) r (s / r)) ^ (d r).toNat
  let Aminus : Polynomial K :=
    ∏ r ∈ 𝓡, (aPoly (Fq := Fq) (K := K) r (s / r)) ^ (-(d r)).toNat
  have hpoly : σP * R * Aminus = P * σR * Aplus := by
    apply Polynomial.coe_injective
    have h1 := h
    rw [coeffPow_pow_coe_polynomial s P, coeffPow_pow_coe_polynomial s R] at h1
    have hPA : (∏ r ∈ 𝓡,
        ((aPoly (Fq := Fq) (K := K) r (s / r) ^ (d r).toNat : Polynomial K) :
          PowerSeries K)) = ((Aplus : Polynomial K) : PowerSeries K) := by
      dsimp [Aplus]
      exact coe_finset_prod 𝓡
        (fun r => aPoly (Fq := Fq) (K := K) r (s / r) ^ (d r).toNat)
    have hPM : (∏ r ∈ 𝓡,
        ((aPoly (Fq := Fq) (K := K) r (s / r) ^ (-(d r)).toNat : Polynomial K) :
          PowerSeries K)) = ((Aminus : Polynomial K) : PowerSeries K) := by
      dsimp [Aminus]
      exact coe_finset_prod 𝓡
        (fun r => aPoly (Fq := Fq) (K := K) r (s / r) ^ (-(d r)).toNat)
    rw [hPA, hPM] at h1
    simpa [σP, σR, f, Polynomial.coe_mul] using h1
  have hσP : σP ≠ 0 := (Polynomial.map_ne_zero_iff hf_inj).mpr hP
  have hσR : σR ≠ 0 := (Polynomial.map_ne_zero_iff hf_inj).mpr hR
  have hAplus : Aplus ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
    exact pow_ne_zero _ (aPoly_ne_zero r _)
  have hAminus : Aminus ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
    exact pow_ne_zero _ (aPoly_ne_zero r _)
  -- For each `i < s`, the order relation on the Frobenius orbit of `θ^{q^i}`.
  have hrel : ∀ i : ℕ, i < s → (∑ r ∈ 𝓡, if r ∣ i then d r else 0) = 0 := by
    intro i hi
    let β : ℤ → K := orbitPoint Fq K s i
    have hβ0 : β 0 = theta Fq K ^ (Fintype.card Fq ^ i) := orbitPoint_zero s i
    let D : ℤ → ℤ := fun n =>
      ((P.rootMultiplicity (β n) : ℤ) - (R.rootMultiplicity (β n) : ℤ))
    have hstepf : ∀ m : ℤ, f (β (m - 1)) = β m := by
      intro m
      rw [hf_apply]
      have hsp := orbitPoint_succ_pow (Fq := Fq) (K := K) s i (m - 1)
      have h1 : (m - 1) + 1 = m := by ring
      rw [h1] at hsp
      exact hsp
    have hσP_mult : ∀ m : ℤ, σP.rootMultiplicity (β m) =
        P.rootMultiplicity (β (m - 1)) := by
      intro m
      have h := (Polynomial.eq_rootMultiplicity_map hf_inj (p := P) (a := β (m - 1))).symm
      change (P.map f).rootMultiplicity (β m) = P.rootMultiplicity (β (m - 1))
      rw [← hstepf m]
      exact h
    have hσR_mult : ∀ m : ℤ, σR.rootMultiplicity (β m) =
        R.rootMultiplicity (β (m - 1)) := by
      intro m
      have h := (Polynomial.eq_rootMultiplicity_map hf_inj (p := R) (a := β (m - 1))).symm
      change (R.map f).rootMultiplicity (β m) = R.rootMultiplicity (β (m - 1))
      rw [← hstepf m]
      exact h
    have hrec : ∀ m : ℤ, D (m - 1) = D m +
        ((Aplus.rootMultiplicity (β m) : ℤ) -
          (Aminus.rootMultiplicity (β m) : ℤ)) := by
      intro m
      have hm := congr_arg (fun F : Polynomial K => ((F.rootMultiplicity (β m) : ℤ))) hpoly
      have hL : ((σP * R * Aminus).rootMultiplicity (β m) : ℤ) =
          (σP.rootMultiplicity (β m) : ℤ) + (R.rootMultiplicity (β m) : ℤ) +
            (Aminus.rootMultiplicity (β m) : ℤ) := by
        rw [rootMultiplicity_mul3 (β m) hσP hR hAminus]; push_cast; ring
      have hR' : ((P * σR * Aplus).rootMultiplicity (β m) : ℤ) =
          (P.rootMultiplicity (β m) : ℤ) + (σR.rootMultiplicity (β m) : ℤ) +
            (Aplus.rootMultiplicity (β m) : ℤ) := by
        rw [rootMultiplicity_mul3 (β m) hP hσR hAplus]; push_cast; ring
      have hmZ : (σP.rootMultiplicity (β m) : ℤ) + (R.rootMultiplicity (β m) : ℤ) +
            (Aminus.rootMultiplicity (β m) : ℤ) =
          (P.rootMultiplicity (β m) : ℤ) + (σR.rootMultiplicity (β m) : ℤ) +
            (Aplus.rootMultiplicity (β m) : ℤ) := by
        rw [← hL, ← hR']
        exact hm
      rw [hσP_mult m, hσR_mult m] at hmZ
      unfold D
      linarith
    have haPoly_zero : ∀ m : ℤ, m ≠ 0 → ∀ r : ℕ, 0 < r → r ∣ s →
        (aPoly (Fq := Fq) (K := K) r (s / r)).rootMultiplicity (β m) = 0 := by
      intro m hm r hr0 hr
      unfold aPoly
      rw [rootMultiplicity_finset_prod (Finset.range (s / r))
        (fun j => Polynomial.X - Polynomial.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ j)))
        (fun j _ => Polynomial.X_sub_C_ne_zero _) (β m)]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Polynomial.rootMultiplicity_X_sub_C, if_neg]
      intro hEq
      have hjlt : j < s / r := Finset.mem_range.mp hj
      have hlt : r * j < s := by
        have h1 : r * j < r * (s / r) := Nat.mul_lt_mul_of_pos_left hjlt hr0
        rwa [Nat.mul_div_cancel' hr] at h1
      have hEq' : β m = theta Fq K ^ (Fintype.card Fq ^ (r * j)) := by
        rw [hEq, ← pow_mul]
      exact orbitPoint_ne_theta_pow hs_pos hi hlt hm hEq'
    have hAplus_zero : ∀ m : ℤ, m ≠ 0 → Aplus.rootMultiplicity (β m) = 0 := by
      intro m hm
      unfold Aplus
      rw [rootMultiplicity_finset_prod 𝓡
        (fun r => (aPoly (Fq := Fq) (K := K) r (s / r)) ^ (d r).toNat)
        (fun r _ => pow_ne_zero _ (aPoly_ne_zero r _)) (β m)]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [rootMultiplicity_pow (β m) (aPoly (Fq := Fq) (K := K) r (s / r))
        (aPoly_ne_zero r _) (d r).toNat,
        haPoly_zero m hm r (h𝓡 r hr) (hs r hr)]
      simp
    have hAminus_zero : ∀ m : ℤ, m ≠ 0 → Aminus.rootMultiplicity (β m) = 0 := by
      intro m hm
      unfold Aminus
      rw [rootMultiplicity_finset_prod 𝓡
        (fun r => (aPoly (Fq := Fq) (K := K) r (s / r)) ^ (-(d r)).toNat)
        (fun r _ => pow_ne_zero _ (aPoly_ne_zero r _)) (β m)]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [rootMultiplicity_pow (β m) (aPoly (Fq := Fq) (K := K) r (s / r))
        (aPoly_ne_zero r _) (-(d r)).toNat,
        haPoly_zero m hm r (h𝓡 r hr) (hs r hr)]
      simp
    have hinjβ : Function.Injective β := orbitPoint_injective s i hs_pos
    have hfinP : Set.Finite {n : ℤ | P.IsRoot (β n)} := by
      refine Set.Finite.preimage (f := β) ?_ (Polynomial.finite_setOfPred_isRoot hP)
      intro a _ b _ hab
      exact hinjβ hab
    have hfinR : Set.Finite {n : ℤ | R.IsRoot (β n)} := by
      refine Set.Finite.preimage (f := β) ?_ (Polynomial.finite_setOfPred_isRoot hR)
      intro a _ b _ hab
      exact hinjβ hab
    have hfin : Set.Finite {n : ℤ | P.IsRoot (β n) ∨ R.IsRoot (β n)} :=
      hfinP.union hfinR
    obtain ⟨A, hA⟩ := hfin.bddAbove
    obtain ⟨B, hB⟩ := hfin.bddBelow
    have hD_hi : ∀ n : ℤ, A < n → D n = 0 := by
      intro n hn
      have hnot : n ∉ {m : ℤ | P.IsRoot (β m) ∨ R.IsRoot (β m)} := by
        intro hmem
        have hnA : n ≤ A := hA hmem
        omega
      have hp : ¬ P.IsRoot (β n) := fun h' => hnot (Or.inl h')
      have hr : ¬ R.IsRoot (β n) := fun h' => hnot (Or.inr h')
      simp [D, Polynomial.rootMultiplicity_eq_zero hp,
        Polynomial.rootMultiplicity_eq_zero hr]
    have hD_lo : ∀ n : ℤ, n < B → D n = 0 := by
      intro n hn
      have hnot : n ∉ {m : ℤ | P.IsRoot (β m) ∨ R.IsRoot (β m)} := by
        intro hmem
        have hBn : B ≤ n := hB hmem
        omega
      have hp : ¬ P.IsRoot (β n) := fun h' => hnot (Or.inl h')
      have hr : ¬ R.IsRoot (β n) := fun h' => hnot (Or.inr h')
      simp [D, Polynomial.rootMultiplicity_eq_zero hp,
        Polynomial.rootMultiplicity_eq_zero hr]
    have hD_pos : ∀ n : ℤ, 0 ≤ n → D n = D 0 := by
      intro n hn
      have hnat : ∀ k : ℕ, D (k : ℤ) = D 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            have h := hrec ((k : ℤ) + 1)
            have hm0 : ((k : ℤ) + 1) ≠ 0 := by omega
            rw [hAplus_zero _ hm0, hAminus_zero _ hm0] at h
            have h1 : ((k : ℤ) + 1) - 1 = (k : ℤ) := by ring
            rw [h1] at h
            have hsucc : D ((k + 1 : ℕ) : ℤ) = D (k : ℤ) := by
              rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring]
              linarith
            rw [hsucc, ih]
      have hncast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
      simpa [hncast] using hnat n.toNat
    have hD_neg : ∀ n : ℤ, n ≤ -1 → D n = D (-1) := by
      intro n hn
      have hnat : ∀ k : ℕ, D (-(k : ℤ) - 1) = D (-1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            have h := hrec (-(k : ℤ) - 1)
            have hm0 : (-(k : ℤ) - 1) ≠ 0 := by omega
            rw [hAplus_zero _ hm0, hAminus_zero _ hm0] at h
            have h1 : (-(k : ℤ) - 1) - 1 = -((k + 1 : ℕ) : ℤ) - 1 := by
              push_cast; ring
            rw [h1] at h
            have hsucc : D (-((k + 1 : ℕ) : ℤ) - 1) = D (-(k : ℤ) - 1) := by
              linarith
            rw [hsucc, ih]
      let k : ℕ := (-n - 1).toNat
      have hk : (k : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
      have hn_eq : n = -(k : ℤ) - 1 := by omega
      rw [hn_eq]
      exact hnat k
    have hD0 : D 0 = 0 := by
      let N : ℤ := max A 0 + 1
      have hAN : A < N := by dsimp [N]; omega
      have hN0 : 0 ≤ N := by dsimp [N]; omega
      have h1 := hD_hi N hAN
      have h2 := hD_pos N hN0
      rw [← h2]
      exact h1
    have hDm1 : D (-1) = 0 := by
      let L : ℤ := min B 0 - 1
      have hLB : L < B := by dsimp [L]; omega
      have hL1 : L ≤ -1 := by dsimp [L]; omega
      have h1 := hD_lo L hLB
      have h2 := hD_neg L hL1
      rw [← h2]
      exact h1
    have hrec0 := hrec 0
    rw [show (0 : ℤ) - 1 = -1 by ring, hDm1, hD0] at hrec0
    have hApAm : (Aplus.rootMultiplicity (β 0) : ℤ) =
        (Aminus.rootMultiplicity (β 0) : ℤ) := by linarith
    have hAp_formula : Aplus.rootMultiplicity (β 0) =
        ∑ r ∈ 𝓡, if r ∣ i then (d r).toNat else 0 := by
      unfold Aplus
      rw [rootMultiplicity_finset_prod 𝓡
        (fun r => (aPoly (Fq := Fq) (K := K) r (s / r)) ^ (d r).toNat)
        (fun r _ => pow_ne_zero _ (aPoly_ne_zero r _)) (β 0)]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [rootMultiplicity_pow (β 0) (aPoly (Fq := Fq) (K := K) r (s / r))
        (aPoly_ne_zero r _) (d r).toNat, hβ0, rootMultiplicity_aPoly hi (hs r hr) (h𝓡 r hr)]
      by_cases hd : r ∣ i <;> simp [hd]
    have hAm_formula : Aminus.rootMultiplicity (β 0) =
        ∑ r ∈ 𝓡, if r ∣ i then (-(d r)).toNat else 0 := by
      unfold Aminus
      rw [rootMultiplicity_finset_prod 𝓡
        (fun r => (aPoly (Fq := Fq) (K := K) r (s / r)) ^ (-(d r)).toNat)
        (fun r _ => pow_ne_zero _ (aPoly_ne_zero r _)) (β 0)]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [rootMultiplicity_pow (β 0) (aPoly (Fq := Fq) (K := K) r (s / r))
        (aPoly_ne_zero r _) (-(d r)).toNat, hβ0, rootMultiplicity_aPoly hi (hs r hr) (h𝓡 r hr)]
      by_cases hd : r ∣ i <;> simp [hd]
    have hcastAp : ((Aplus.rootMultiplicity (β 0) : ℤ)) =
        ((∑ r ∈ 𝓡, if r ∣ i then (d r).toNat else 0 : ℕ) : ℤ) := by
      exact_mod_cast hAp_formula
    have hcastAm : ((Aminus.rootMultiplicity (β 0) : ℤ)) =
        ((∑ r ∈ 𝓡, if r ∣ i then (-(d r)).toNat else 0 : ℕ) : ℤ) := by
      exact_mod_cast hAm_formula
    have hsumcast : ∀ g : ℕ → ℕ,
        ((∑ r ∈ 𝓡, g r : ℕ) : ℤ) = ∑ r ∈ 𝓡, (g r : ℤ) := fun g => by
      push_cast; rfl
    have h1 : ((∑ r ∈ 𝓡, if r ∣ i then (d r).toNat else 0 : ℕ) : ℤ) =
        ((∑ r ∈ 𝓡, if r ∣ i then (-(d r)).toNat else 0 : ℕ) : ℤ) := by
      rw [← hcastAp, ← hcastAm]
      exact hApAm
    rw [hsumcast, hsumcast] at h1
    have hterm : ∀ r : ℕ,
        ((if r ∣ i then (d r).toNat else 0 : ℕ) : ℤ) -
          ((if r ∣ i then (-(d r)).toNat else 0 : ℕ) : ℤ) =
        (if r ∣ i then d r else 0) := by
      intro r
      by_cases hd : r ∣ i
      · rw [if_pos hd, if_pos hd, if_pos hd]
        set z : ℤ := d r
        by_cases hz : 0 ≤ z
        · rw [Int.toNat_of_nonneg hz, Int.toNat_of_nonpos (by omega : -z ≤ 0)]
          simp
        · have hzneg : z < 0 := lt_of_not_ge hz
          rw [Int.toNat_of_nonpos (le_of_lt hzneg),
            Int.toNat_of_nonneg (by omega : 0 ≤ -z)]
          omega
      · rw [if_neg hd, if_neg hd, if_neg hd]
        simp
    calc (∑ r ∈ 𝓡, if r ∣ i then d r else 0)
        = ∑ r ∈ 𝓡, (((if r ∣ i then (d r).toNat else 0 : ℕ) : ℤ) -
            ((if r ∣ i then (-(d r)).toNat else 0 : ℕ) : ℤ)) := by
            refine Finset.sum_congr rfl fun r _ => (hterm r).symm
      _ = (∑ r ∈ 𝓡, ((if r ∣ i then (d r).toNat else 0 : ℕ) : ℤ)) -
            ∑ r ∈ 𝓡, ((if r ∣ i then (-(d r)).toNat else 0 : ℕ) : ℤ) :=
            by rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [h1]; ring
  -- Combinatorial conclusion from the relations at `i = 0, ..., s - 1`.
  intro r0 hr0
  by_contra hdr0
  let T : Finset ℕ := 𝓡.filter (fun r => d r ≠ 0)
  have hTne : T.Nonempty := ⟨r0, Finset.mem_filter.mpr ⟨hr0, hdr0⟩⟩
  let rmin : ℕ := T.min' hTne
  have hminmem : rmin ∈ T := Finset.min'_mem T hTne
  have hminR : rmin ∈ 𝓡 := (Finset.mem_filter.mp hminmem).1
  have hdmin : d rmin ≠ 0 := (Finset.mem_filter.mp hminmem).2
  have hminle : ∀ r ∈ T, rmin ≤ r := fun r hr => Finset.min'_le T r hr
  have hrminpos : 0 < rmin := h𝓡 rmin hminR
  have hrminle_s : rmin ≤ s := Nat.le_of_dvd hs_pos (hs rmin hminR)
  let i0 : ℕ := if rmin < s then rmin else 0
  have hi0 : i0 < s := by
    unfold i0
    split_ifs with hlt
    · exact hlt
    · exact hs_pos
  have hrel_i := hrel i0 hi0
  have hsum_eq : (∑ r ∈ 𝓡, if r ∣ i0 then d r else 0) = d rmin := by
    rw [Finset.sum_eq_single rmin]
    · have hdiv : rmin ∣ i0 := by
        unfold i0
        split_ifs with hlt
        · exact dvd_rfl
        · exact dvd_zero rmin
      rw [if_pos hdiv]
    · intro r hr hne
      by_cases hdiv : r ∣ i0
      · rw [if_pos hdiv]
        by_contra hdr
        have hrT : r ∈ T := Finset.mem_filter.mpr ⟨hr, hdr⟩
        have hle1 : rmin ≤ r := hminle r hrT
        have hle2 : r ≤ rmin := by
          unfold i0 at hdiv
          split_ifs at hdiv with hlt
          · exact Nat.le_of_dvd hrminpos hdiv
          · have heq : rmin = s := by omega
            have : r ≤ s := Nat.le_of_dvd hs_pos (hs r hr)
            omega
        exact hne (le_antisymm hle2 hle1)
      · rw [if_neg hdiv]
    · intro hnot
      exact absurd hminR hnot
  rw [hsum_eq] at hrel_i
  exact hdmin hrel_i

omit [Algebra (RatFunc Fq) K] [CinfField Fq K] in
/-- Helper: any solution of `x^{q^r} = x` (`r > 0`) in `K` has norm `≤ 1`. -/
private lemma norm_le_one_of_const_pow {r : ℕ} (hr : 0 < r) {x : K}
    (hx : x ^ (Fintype.card Fq ^ r) = x) : ‖x‖ ≤ 1 := by
  by_contra h
  push Not at h
  have h1 : 1 < Fintype.card Fq ^ r := by
    have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
    calc 1 < Fintype.card Fq := hq
      _ = Fintype.card Fq ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card Fq ^ r := Nat.pow_le_pow_right (by omega) hr
  have hlt : ‖x‖ < ‖x‖ ^ (Fintype.card Fq ^ r) := by
    calc ‖x‖ = ‖x‖ ^ 1 := (pow_one _).symm
      _ < ‖x‖ ^ (Fintype.card Fq ^ r) := pow_lt_pow_right₀ h h1
  have heq : ‖x‖ ^ (Fintype.card Fq ^ r) = ‖x‖ := by rw [← norm_pow, hx]
  linarith

/-- B2 (`lem:norat`, rank `r`). If `f_{r,w} ∈ K(t)` then `w = 0`. -/
theorem eq_zero_of_fSeries_rat_rank (r : ℕ) (hr : 0 < r) (w : K) (P R : Polynomial K)
    (hR : R ≠ 0)
    (h : (R : PowerSeries K) * (carlitzRankData (Fq := Fq) (K := K) r hr).fSeries w =
      (P : PowerSeries K)) : w = 0 := by
  classical
  have : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  let : KinfAlg Fq K :=
    { ultrametric := CinfField.ultrametric (Fq := Fq)
      complete := CinfField.complete (Fq := Fq)
      norm_theta := CinfField.norm_theta (Fq := Fq)
      norm_const := CinfField.norm_const (Fq := Fq) }
  let φ := carlitzRankData (Fq := Fq) (K := K) r hr
  let f := φ.fSeries w
  let σr : K →+* K := qPowIterHom Fq K r
  -- Step 1: reduce to coprime `P₀, R₀` with `R₀` monic.
  let g := EuclideanDomain.gcd P R
  have hg_ne : g ≠ 0 := fun h0 => hR (by
    have hdvd := EuclideanDomain.gcd_dvd_right P R
    change g ∣ R at hdvd
    rw [h0, zero_dvd_iff] at hdvd; exact hdvd)
  obtain ⟨P₁, hP₁⟩ := EuclideanDomain.gcd_dvd_left P R
  obtain ⟨R₁, hR₁⟩ := EuclideanDomain.gcd_dvd_right P R
  have hR₁_ne : R₁ ≠ 0 := fun h0 => hR (by rw [hR₁, h0, mul_zero])
  have hcop₁ : IsCoprime P₁ R₁ := by
    refine ⟨EuclideanDomain.gcdA P R, EuclideanDomain.gcdB P R, ?_⟩
    apply mul_left_cancel₀ hg_ne
    have hbez := (EuclideanDomain.gcd_eq_gcd_ab P R).symm
    calc g * (EuclideanDomain.gcdA P R * P₁ + EuclideanDomain.gcdB P R * R₁)
        = (g * P₁) * EuclideanDomain.gcdA P R + (g * R₁) * EuclideanDomain.gcdB P R := by ring
      _ = P * EuclideanDomain.gcdA P R + R * EuclideanDomain.gcdB P R := by rw [← hP₁, ← hR₁]
      _ = g := hbez
      _ = g * 1 := (mul_one g).symm
  let lc := R₁.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR₁_ne
  let P₀ : Polynomial K := Polynomial.C lc⁻¹ * P₁
  let R₀ : Polynomial K := Polynomial.C lc⁻¹ * R₁
  have hR₀_monic : R₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hR₀_ne : R₀ ≠ 0 := hR₀_monic.ne_zero
  have hcop₀ : IsCoprime P₀ R₀ := by
    have hu : IsUnit (Polynomial.C lc⁻¹ : Polynomial K) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
    exact (isCoprime_mul_unit_left_left hu P₁ R₀).mpr
      ((isCoprime_mul_unit_left_right hu P₁ R₁).mpr hcop₁)
  have h0_eq : (R₀ : PowerSeries K) * f = (P₀ : PowerSeries K) := by
    have h1 : (g : PowerSeries K) * ((R₁ : PowerSeries K) * f) =
        (g : PowerSeries K) * (P₁ : PowerSeries K) := by
      calc (g : PowerSeries K) * ((R₁ : PowerSeries K) * f)
          = ((g * R₁ : Polynomial K) : PowerSeries K) * f := by rw [Polynomial.coe_mul]; ring
        _ = (P : PowerSeries K) := by rw [← hR₁]; exact h
        _ = ((g * P₁ : Polynomial K) : PowerSeries K) := by rw [hP₁]
        _ = (g : PowerSeries K) * (P₁ : PowerSeries K) := Polynomial.coe_mul _ _
    have hg_ps_ne : (g : PowerSeries K) ≠ 0 := by
      intro h0
      apply hg_ne
      ext n
      have := congr_arg (PowerSeries.coeff n) h0
      simpa [Polynomial.coeff_coe] using this
    have h2 : (R₁ : PowerSeries K) * f = (P₁ : PowerSeries K) :=
      mul_left_cancel₀ hg_ps_ne h1
    calc (R₀ : PowerSeries K) * f
        = PowerSeries.C lc⁻¹ * ((R₁ : PowerSeries K) * f) := by
          simp only [R₀, Polynomial.coe_mul, Polynomial.coe_C]; ring
      _ = PowerSeries.C lc⁻¹ * (P₁ : PowerSeries K) := by rw [h2]
      _ = (P₀ : PowerSeries K) := by
          simp only [P₀, Polynomial.coe_mul, Polynomial.coe_C]
  -- Step 2: apply `σ_r = coeffPow (q^r)` and use (tel) `σ_r f = (t - θ) f + e_r(w)`.
  have htel : coeffPow (Fintype.card Fq ^ r) f =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) * f + PowerSeries.C (φ.expVal w) := by
    have ht := DrinfeldData.tel_series (Fq := Fq) (K := K) φ w
    have hsum : ∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol w j =
        coeffPow (Fintype.card Fq ^ r) f := by
      change ∑ j : Fin 1, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol w j = _
      rw [Fin.sum_univ_one]
      have hκ1 : φ.κ 1 = 1 := by simp [φ, carlitzRankData]
      have hQ0 : φ.Q0 = Fintype.card Fq ^ r := by simp [φ, carlitzRankData, DrinfeldData.Q0]
      simp [DrinfeldData.Gcol, hκ1, hQ0, f]
    rw [hsum] at ht
    exact eq_add_of_sub_eq ht.symm
  have hpoly_frob : R₀.map σr *
      ((Polynomial.X - Polynomial.C (theta Fq K)) * P₀ + Polynomial.C (φ.expVal w) * R₀) =
      R₀ * P₀.map σr := by
    apply Polynomial.coe_injective
    have hsig : coeffPow (Fintype.card Fq ^ r) ((R₀ : PowerSeries K) * f) =
        coeffPow (Fintype.card Fq ^ r) (P₀ : PowerSeries K) := by rw [h0_eq]
    rw [coeffPow_pow_eq_map, map_mul, ← coeffPow_pow_eq_map, ← coeffPow_pow_eq_map,
      coeffPow_pow_coe_polynomial, coeffPow_pow_coe_polynomial, htel] at hsig
    have hmul := congr_arg (fun z : PowerSeries K => (R₀ : PowerSeries K) * z) hsig
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub,
      Polynomial.coe_X, Polynomial.coe_C]
    calc ((R₀.map σr : Polynomial K) : PowerSeries K) *
          ((PowerSeries.X - PowerSeries.C (theta Fq K)) * (P₀ : PowerSeries K) +
            PowerSeries.C (φ.expVal w) * (R₀ : PowerSeries K))
        = (R₀ : PowerSeries K) * (((R₀.map σr : Polynomial K) : PowerSeries K) *
            ((PowerSeries.X - PowerSeries.C (theta Fq K)) * f + PowerSeries.C (φ.expVal w))) := by
          rw [← h0_eq]; ring
      _ = (R₀ : PowerSeries K) * ((P₀.map σr : Polynomial K) : PowerSeries K) :=
          hmul
  -- Step 3: `σ_r(R₀) = R₀` since `σ_r(P₀), σ_r(R₀)` are coprime and both monic of the same degree.
  have hcop_sig : IsCoprime (P₀.map σr) (R₀.map σr) := by
    obtain ⟨u, v, huv⟩ := hcop₀
    refine ⟨u.map σr, v.map σr, ?_⟩
    rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv, Polynomial.map_one]
  have hdvd : R₀.map σr ∣ R₀ := by
    have hd1 : R₀.map σr ∣ R₀ * P₀.map σr := ⟨_, hpoly_frob.symm⟩
    exact hcop_sig.symm.dvd_of_dvd_mul_right hd1
  have hR₀_map_monic : (R₀.map σr).Monic := hR₀_monic.map _
  have hR₀_fixed : R₀.map σr = R₀ := by
    have hdeg_eq : (R₀.map σr).natDegree = R₀.natDegree :=
      Polynomial.natDegree_map_eq_of_injective σr.injective R₀
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun h0 => hR₀_ne (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have := congr_arg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hR₀_map_monic.ne_zero hq_ne, hdeg_eq] at this
      omega
    have hq_eq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hq_lc : q.coeff 0 = 1 := by
      have hlc := congr_arg Polynomial.leadingCoeff hq
      rw [hR₀_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hR₀_map_monic.leadingCoeff,
        one_mul, hq_eq_C, Polynomial.leadingCoeff_C] at hlc
      exact hlc.symm
    rw [hq_eq_C, hq_lc, map_one, mul_one] at hq
    exact hq.symm
  have hR₀_const : ∀ j, R₀.coeff j ^ (Fintype.card Fq ^ r) = R₀.coeff j := by
    intro j
    have := congr_arg (Polynomial.lcoeff K j) hR₀_fixed
    simpa [Polynomial.coeff_map, σr, qPowIterHom_apply] using this
  -- Step 4: if `w ≠ 0`, use local isometry (E3) and strict ultrametric inequality.
  by_contra hw
  obtain ⟨ρ, hρ_pos, hiso, _⟩ := φ.exists_local_isometry
  have hq_gt : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hnorm_theta : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta
  have hnorm_w_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have htend : Filter.Tendsto (fun i : ℕ => ‖w‖ / (Fintype.card Fq : ℝ) ^ (i + 1))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun i : ℕ => ((Fintype.card Fq : ℝ)⁻¹) ^ (i + 1))
        Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hq_gt)).comp (Filter.tendsto_add_atTop_nat 1)
    simpa [div_eq_mul_inv, inv_pow] using hinv.const_mul ‖w‖
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hρ_pos))
  let D : ℕ := R₀.natDegree
  let N : ℕ := max (max (P₀.natDegree + 1) D) (N₀ + D)
  have hND : D ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNP : P₀.natDegree < N :=
    lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (le_max_left _ _) (le_max_left (max (P₀.natDegree + 1) D) (N₀ + D)))
  have hNN₀ : N₀ ≤ N - D := by
    have := le_max_right (max (P₀.natDegree + 1) D) (N₀ + D)
    omega
  have hcoeff_P : PowerSeries.coeff N (P₀ : PowerSeries K) = 0 := by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hNP
  have hcoeff_Rf : PowerSeries.coeff N ((R₀ : PowerSeries K) * f) =
      ∑ j ∈ Finset.range (D + 1), R₀.coeff j * PowerSeries.coeff (N - j) f := by
    rw [PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (R₀ : PowerSeries K) * PowerSeries.coeff j f)]
    have hsub : Finset.range (D + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (Nat.succ_le_succ hND)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_coe]
    · intro j _ hj_not
      have hgt : D < j := by simp only [Finset.mem_range] at hj_not; omega
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hnorm_f : ∀ i : ℕ, N₀ ≤ i →
      ‖PowerSeries.coeff i f‖ = ‖w‖ / (Fintype.card Fq : ℝ) ^ (i + 1) := by
    intro i hi
    have harg : ‖w / theta Fq K ^ (i + 1)‖ = ‖w‖ / (Fintype.card Fq : ℝ) ^ (i + 1) := by
      rw [norm_div, norm_pow, hnorm_theta]
    have hleρ : ‖w / theta Fq K ^ (i + 1)‖ ≤ ρ := harg.symm ▸ (hN₀ i hi).le
    have hiso_i := hiso (w / theta Fq K ^ (i + 1)) 0 hleρ (by simp [hρ_pos.le])
    have he0 : φ.expVal 0 = 0 := by
      have hQ0 : φ.Q0 ≠ 0 := by
        dsimp [DrinfeldData.Q0, φ, carlitzRankData]
        exact pow_ne_zero r Fintype.card_ne_zero
      unfold DrinfeldData.expVal addConst
      have hterm : ∀ m : ℕ, φ.expCoeff m * (0 : K) ^ φ.Q0 ^ m = 0 := fun m => by
        rw [zero_pow (pow_ne_zero m hQ0), mul_zero]
      simp [hterm]
    rw [he0, sub_zero, sub_zero] at hiso_i
    rw [show PowerSeries.coeff i f = φ.expVal (w / theta Fq K ^ (i + 1)) by
      unfold f DrinfeldData.fSeries DrinfeldData.expVal addConst
      rw [PowerSeries.coeff_mk]
      congr 1; funext m
      dsimp [DrinfeldData.funCoeff]
      rw [div_pow, ← pow_mul, mul_comm (i + 1), pow_mul]
      ring]
    rw [hiso_i, harg]
  have hdom : ∀ j ∈ Finset.range (D + 1), j ≠ D →
      ‖R₀.coeff j * PowerSeries.coeff (N - j) f‖ <
        ‖R₀.coeff D * PowerSeries.coeff (N - D) f‖ := by
    intro j hj hne
    have hj_lt : j < D := by simp only [Finset.mem_range] at hj; omega
    have hD_norm : ‖R₀.coeff D‖ = 1 := by
      change ‖R₀.leadingCoeff‖ = 1
      rw [hR₀_monic.leadingCoeff, norm_one]
    have hNj_ge : N₀ ≤ N - j := by omega
    rw [norm_mul, norm_mul, hD_norm, one_mul,
      hnorm_f (N - j) hNj_ge, hnorm_f (N - D) hNN₀]
    have hpow_lt : (Fintype.card Fq : ℝ) ^ (N - D + 1) < (Fintype.card Fq : ℝ) ^ (N - j + 1) :=
      pow_lt_pow_right₀ hq_gt (by omega)
    have hfrac_lt : ‖w‖ / (Fintype.card Fq : ℝ) ^ (N - j + 1) <
        ‖w‖ / (Fintype.card Fq : ℝ) ^ (N - D + 1) :=
      div_lt_div_of_pos_left hnorm_w_pos (pow_pos (by linarith) _) hpow_lt
    calc ‖R₀.coeff j‖ * (‖w‖ / (Fintype.card Fq : ℝ) ^ (N - j + 1))
        ≤ 1 * (‖w‖ / (Fintype.card Fq : ℝ) ^ (N - j + 1)) :=
          mul_le_mul_of_nonneg_right (norm_le_one_of_const_pow hr (hR₀_const j)) (by positivity)
      _ = ‖w‖ / (Fintype.card Fq : ℝ) ^ (N - j + 1) := one_mul _
      _ < ‖w‖ / (Fintype.card Fq : ℝ) ^ (N - D + 1) := hfrac_lt
  have hna : IsNonarchimedean (fun x : K => ‖x‖) := IsUltrametricDist.norm_add_le_max
  have hnorm_sum : ‖PowerSeries.coeff N ((R₀ : PowerSeries K) * f)‖ =
      ‖R₀.coeff D * PowerSeries.coeff (N - D) f‖ := by
    rw [hcoeff_Rf]
    exact hna.apply_sum_eq_of_lt (fun j => R₀.coeff j * PowerSeries.coeff (N - j) f)
      (s := Finset.range (D + 1)) (k := D)
      (by simp) (Finset.mem_range.mpr (Nat.lt_succ_self D)) hdom
  have hpos_sum : 0 < ‖PowerSeries.coeff N ((R₀ : PowerSeries K) * f)‖ := by
    rw [hnorm_sum, norm_mul,
      show ‖R₀.coeff D‖ = 1 by change ‖R₀.leadingCoeff‖ = 1; rw [hR₀_monic.leadingCoeff, norm_one],
      one_mul, hnorm_f (N - D) hNN₀]
    exact div_pos hnorm_w_pos (pow_pos (by linarith) _)
  rw [h0_eq, hcoeff_P, norm_zero] at hpos_sum
  exact lt_irrefl 0 hpos_sum

/-- B3 (difference equation, eq. `sigmaf`). `σ_Q f_{r,u} = a_r f_{r,u} + b_{r,u}` with
`b_{r,u} = ∑_{j<m} e_r(u)^{q_r^j} ∏_{l=j+1}^{m-1} (t - θ^{q_r^l})`, for `Q = q^{r m}`. -/
theorem fSeries_rank_frob (r m : ℕ) (hr : 0 < r) (u : K) :
    coeffPow (Fintype.card Fq ^ (r * m)) ((carlitzRankData (Fq := Fq) (K := K) r hr).fSeries u) =
      ((aPoly (Fq := Fq) r m : Polynomial K) : PowerSeries K) *
          (carlitzRankData (Fq := Fq) (K := K) r hr).fSeries u +
        ∑ j ∈ Finset.range m, PowerSeries.C
            ((carlitzRankData (Fq := Fq) (K := K) r hr).expVal u ^ ((Fintype.card Fq ^ r) ^ j)) *
          ((∏ l ∈ Finset.Ico (j + 1) m,
            (Polynomial.X - Polynomial.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ l))) : Polynomial K) :
              PowerSeries K) := by
  let : KinfAlg Fq K :=
    { ultrametric := CinfField.ultrametric (Fq := Fq)
      complete := CinfField.complete (Fq := Fq)
      norm_theta := CinfField.norm_theta (Fq := Fq)
      norm_const := CinfField.norm_const (Fq := Fq) }
  let φ := carlitzRankData (Fq := Fq) (K := K) r hr
  let q := Fintype.card Fq
  -- Base step `m = 1` from `tel_series` (E5b).
  have hbase : coeffPow (q ^ r) (φ.fSeries u) =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) * φ.fSeries u + PowerSeries.C (φ.expVal u) := by
    have htel := DrinfeldData.tel_series (Fq := Fq) (K := K) φ u
    have hsum : ∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol u j =
        coeffPow (q ^ r) (φ.fSeries u) := by
      change ∑ j : Fin 1, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol u j = _
      rw [Fin.sum_univ_one]
      have hκ1 : φ.κ 1 = 1 := by simp [φ, carlitzRankData]
      have hQ0 : φ.Q0 = q ^ r := by simp [φ, carlitzRankData, DrinfeldData.Q0, q]
      simp [DrinfeldData.Gcol, hκ1, hQ0]
    rw [hsum] at htel
    linear_combination -htel
  induction m with
  | zero =>
    ext b; simp [coeffPow, aPoly]
  | succ m ih =>
    have hstep : coeffPow (q ^ (r * (m + 1))) (φ.fSeries u) =
        (PowerSeries.X - PowerSeries.C (theta Fq K ^ (q ^ (r * m)))) *
          coeffPow (q ^ (r * m)) (φ.fSeries u) +
        PowerSeries.C (φ.expVal u ^ (q ^ (r * m))) := by
      have h1 : coeffPow (q ^ (r * m)) (coeffPow (q ^ r) (φ.fSeries u)) =
          coeffPow (q ^ (r * (m + 1))) (φ.fSeries u) := by
        rw [coeffPow_pow_comp, show r + r * m = r * (m + 1) by ring]
      rw [← h1, hbase, coeffPow_pow_eq_map (Fq := Fq) (K := K), map_add, map_mul, map_sub,
          PowerSeries.map_X, PowerSeries.map_C, PowerSeries.map_C,
          qPowIterHom_apply, qPowIterHom_apply, ← coeffPow_pow_eq_map (Fq := Fq) (K := K)]
    rw [hstep, ih]
    set fac : PowerSeries K :=
      ((Polynomial.X - Polynomial.C (theta Fq K ^ ((q ^ r) ^ m)) : Polynomial K) : PowerSeries K)
    have hfac_eq : PowerSeries.X - PowerSeries.C (theta Fq K ^ (q ^ (r * m))) = fac := by
      simp [fac, pow_mul]
    rw [hfac_eq]
    have ha_succ : ((aPoly (Fq := Fq) r (m + 1) : Polynomial K) : PowerSeries K) =
        fac * ((aPoly (Fq := Fq) r m : Polynomial K) : PowerSeries K) := by
      simp [aPoly, Finset.prod_range_succ, fac, q, mul_comm]
    rw [ha_succ, Finset.sum_range_succ]
    have hIco_last : Finset.Ico (m + 1) (m + 1) = ∅ := Finset.Ico_self _
    rw [hIco_last, Finset.prod_empty, Polynomial.coe_one, mul_one, ← pow_mul]
    have hsum_shift :
        fac * ∑ j ∈ Finset.range m, PowerSeries.C (φ.expVal u ^ ((q ^ r) ^ j)) *
            ((∏ l ∈ Finset.Ico (j + 1) m,
              (Polynomial.X - Polynomial.C (theta Fq K ^ ((q ^ r) ^ l))) : Polynomial K) : PowerSeries K) =
        ∑ j ∈ Finset.range m, PowerSeries.C (φ.expVal u ^ ((q ^ r) ^ j)) *
            ((∏ l ∈ Finset.Ico (j + 1) (m + 1),
              (Polynomial.X - Polynomial.C (theta Fq K ^ ((q ^ r) ^ l))) : Polynomial K) : PowerSeries K) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
      rw [Finset.prod_Ico_succ_top hjm, Polynomial.coe_mul]
      change fac * _ = _
      ring
    rw [mul_add, ← mul_assoc, hsum_shift, add_assoc]


/-! ### Helpers for B4: contraction to a Carlitz period of `C^{(r)}` -/

private lemma carlitzRank_Q0_eq (r : ℕ) (hr : 0 < r) :
    (carlitzRankData (Fq := Fq) (K := K) r hr).Q0 = Fintype.card Fq ^ r := rfl

private lemma carlitzRank_two_le_Q0 (r : ℕ) (hr : 0 < r) :
    2 ≤ (carlitzRankData (Fq := Fq) (K := K) r hr).Q0 := by
  rw [carlitzRank_Q0_eq]
  have hq : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    _ ≤ Fintype.card Fq ^ r := Nat.pow_le_pow_left hq r

private lemma carlitzRank_norm_theta_pow_Q0_sub {r : ℕ} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m) :
    ‖theta Fq K ^ ((carlitzRankData (Fq := Fq) (K := K) r hr).Q0 ^ m) - theta Fq K‖ =
      (Fintype.card Fq : ℝ) ^ ((carlitzRankData (Fq := Fq) (K := K) r hr).Q0 ^ m) := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  set q : ℕ := Fintype.card Fq with hqdef
  set Q0 : ℕ := (carlitzRankData (Fq := Fq) (K := K) r hr).Q0 with hQdef
  have hq1 : 1 < q := Fintype.one_lt_card
  have hQ2 : 2 ≤ Q0 := carlitzRank_two_le_Q0 r hr
  have hQm2 : 2 ≤ Q0 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      _ ≤ Q0 ^ m := Nat.pow_le_pow_left hQ2 m
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hpow_gt : (q : ℝ) < (q : ℝ) ^ (Q0 ^ m) := by
    simpa using pow_lt_pow_right₀ hqR (by omega : 1 < Q0 ^ m)
  have hna : ‖theta Fq K ^ (Q0 ^ m)‖ = (q : ℝ) ^ (Q0 ^ m) := by
    rw [norm_pow, CinfField.norm_theta]
  have hnb : ‖theta Fq K‖ = (q : ℝ) := CinfField.norm_theta
  have hne : ‖theta Fq K ^ (Q0 ^ m)‖ ≠ ‖-theta Fq K‖ := by
    rw [norm_neg, hna, hnb]
    exact ne_of_gt hpow_gt
  have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (x := theta Fq K ^ (Q0 ^ m)) (y := -theta Fq K) hne
  have hsub : theta Fq K ^ (Q0 ^ m) - theta Fq K =
      theta Fq K ^ (Q0 ^ m) + (-theta Fq K) := by ring
  rw [hsub, hmax, max_eq_left]
  · rw [hna]
  · rw [norm_neg, hna, hnb]
    exact le_of_lt hpow_gt

private lemma carlitzRank_expCoeff_norm (r : ℕ) (hr : 0 < r) (m : ℕ) :
    ‖(carlitzRankData (Fq := Fq) (K := K) r hr).expCoeff m‖ =
      ((Fintype.card Fq : ℝ) ^ (m * (carlitzRankData (Fq := Fq) (K := K) r hr).Q0 ^ m))⁻¹ := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  set φ := carlitzRankData (Fq := Fq) (K := K) r hr with hφ
  set q : ℕ := Fintype.card Fq with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | k
    · simp [hφ, DrinfeldData.expCoeff]
    · have hrec : φ.expCoeff (k + 1) =
          (theta Fq K ^ (φ.Q0 ^ (k + 1)) - theta Fq K)⁻¹ * (φ.expCoeff k) ^ φ.Q0 := by
        simp [hφ, DrinfeldData.expCoeff, carlitzRankData, Finset.sum_range_one]
      rw [hrec, norm_mul, norm_inv, norm_pow,
        carlitzRank_norm_theta_pow_Q0_sub (Fq := Fq) (K := K) (r := r) hr (m := k + 1) (by omega),
        ih k (by omega)]
      have hQpos : 0 < φ.Q0 :=
        lt_of_lt_of_le (by norm_num : 0 < 2) (carlitzRank_two_le_Q0 (Fq := Fq) (K := K) r hr)
      -- target arithmetic
      have h1 : ((q : ℝ) ^ (k * φ.Q0 ^ k))⁻¹ ^ φ.Q0 =
          ((q : ℝ) ^ (k * φ.Q0 ^ k * φ.Q0))⁻¹ := by
        rw [inv_pow, ← pow_mul]
      rw [h1, ← mul_inv, ← pow_add]
      congr 1
      have hpow : φ.Q0 ^ (k + 1) = φ.Q0 ^ k * φ.Q0 := pow_succ _ _
      rw [hpow]
      ring


private lemma norm_sum_le_of_forall_le_aux {ι : Type*} [DecidableEq ι] [IsUltrametricDist K]
    (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      exact max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma norm_pow_sub_pow_le_aux [IsUltrametricDist K] {x y : K} {R : ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hR : 0 ≤ R) (N : ℕ) :
    ‖x ^ N - y ^ N‖ ≤ ‖x - y‖ * R ^ (N - 1) := by
  have hfactor : x ^ N - y ^ N =
      (x - y) * ∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i) :=
    ((Commute.all x y).mul_geom_sum₂ N).symm
  rw [hfactor, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hN : N = 0
  · subst hN
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    exact pow_nonneg hR 0
  · have hsum_bound :
        ‖∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i)‖ ≤ R ^ (N - 1) := by
      refine norm_sum_le_of_forall_le_aux _ _ (pow_nonneg hR _) ?_
      intro i hi
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow, norm_pow]
      have hxi : ‖x‖ ^ i ≤ R ^ i := pow_le_pow_left₀ (norm_nonneg _) hx i
      have hyi : ‖y‖ ^ (N - 1 - i) ≤ R ^ (N - 1 - i) :=
        pow_le_pow_left₀ (norm_nonneg _) hy (N - 1 - i)
      have hprod :
          ‖x‖ ^ i * ‖y‖ ^ (N - 1 - i) ≤ R ^ i * R ^ (N - 1 - i) :=
        mul_le_mul hxi hyi (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR _)
      refine hprod.trans ?_
      have hexp : i + (N - 1 - i) = N - 1 := by omega
      rw [← pow_add, hexp]
    exact hsum_bound

private lemma geom_sum_Q0_mul {Q0 m : ℕ} (hQ : 1 ≤ Q0) :
    (Q0 - 1) * (∑ j ∈ Finset.range m, Q0 ^ j) = Q0 ^ m - 1 := by
  have hZ : ((Q0 : ℤ) - 1) * (∑ j ∈ Finset.range m, ((Q0 : ℤ) ^ j)) =
      (Q0 : ℤ) ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpowpos : 1 ≤ Q0 ^ m := Nat.one_le_pow m Q0 (by omega)
  have hcast : (((Q0 - 1) * (∑ j ∈ Finset.range m, Q0 ^ j) : ℕ) : ℤ) =
      ((Q0 ^ m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hQ, Nat.cast_sum, Nat.cast_sub hpowpos]
    simp only [Nat.cast_pow] at hZ ⊢
    exact hZ
  exact_mod_cast hcast

private lemma two_mul_sub_one_le (m : ℕ) (hm : 2 ≤ m) :
    2 * m - 1 ≤ (m - 1) * 2 ^ m + 1 := by
  have hpow : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : (m - 1) * 2 ≤ (m - 1) * 2 ^ m := Nat.mul_le_mul_left _ hpow
  have h2 : (m - 1) * 2 = 2 * m - 2 := by omega
  omega


private lemma carlitzRank_expCoeff_succ_step (r : ℕ) (hr : 0 < r) (k : ℕ) :
    (carlitzRankData (Fq := Fq) (K := K) r hr).expCoeff (k + 1) =
      (theta Fq K ^ ((carlitzRankData (Fq := Fq) (K := K) r hr).Q0 ^ (k + 1)) -
          theta Fq K)⁻¹ *
        ((carlitzRankData (Fq := Fq) (K := K) r hr).expCoeff k) ^
          (carlitzRankData (Fq := Fq) (K := K) r hr).Q0 := by
  simp [DrinfeldData.expCoeff, carlitzRankData]

private lemma carlitzRank_expCoeff_succ_mul (r : ℕ) (hr : 0 < r) (k : ℕ) :
    (theta Fq K ^ ((carlitzRankData (Fq := Fq) (K := K) r hr).Q0 ^ (k + 1)) -
        theta Fq K) *
      (carlitzRankData (Fq := Fq) (K := K) r hr).expCoeff (k + 1) =
      ((carlitzRankData (Fq := Fq) (K := K) r hr).expCoeff k) ^
        (carlitzRankData (Fq := Fq) (K := K) r hr).Q0 := by
  rw [carlitzRank_expCoeff_succ_step r hr k]
  have hden_ne : theta Fq K ^ ((carlitzRankData (Fq := Fq) (K := K) r hr).Q0 ^ (k + 1)) -
      theta Fq K ≠ 0 := by
    intro h0
    have hn := carlitzRank_norm_theta_pow_Q0_sub (Fq := Fq) (K := K) (r := r) hr
      (m := k + 1) (by omega)
    rw [h0, norm_zero] at hn
    have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
      have := Fintype.one_lt_card (α := Fq)
      exact_mod_cast (by omega : 0 < Fintype.card Fq)
    have hpos : (0 : ℝ) < ((Fintype.card Fq : ℝ) ^
        ((carlitzRankData (Fq := Fq) (K := K) r hr).Q0 ^ (k + 1))) := pow_pos hq _
    linarith
  rw [← mul_assoc, mul_inv_cancel₀ hden_ne, one_mul]

private lemma finset_sum_pow_char {ι : Type*} (p k : ℕ) [CharP K p] [Fact (Nat.Prime p)]
    (s : Finset ι) (f : ι → K) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
      simp [zero_pow (pow_pos hp0 k).ne']
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow _ _ p k, ih]

private lemma carlitzRank_expVal_theta_mul (r : ℕ) (hr : 0 < r) (u : K) :
    (carlitzRankData (Fq := Fq) (K := K) r hr).expVal (theta Fq K * u) =
      theta Fq K * (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u +
        ((carlitzRankData (Fq := Fq) (K := K) r hr).expVal u) ^ (Fintype.card Fq ^ r) := by
  set φ := carlitzRankData (Fq := Fq) (K := K) r hr with hφ
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  have hQ2 : 2 ≤ φ.Q0 := by
    simpa [φ] using carlitzRank_two_le_Q0 (Fq := Fq) (K := K) r hr
  have hQ0eq : φ.Q0 = Fintype.card Fq ^ r := carlitzRank_Q0_eq r hr
  obtain ⟨C₂, hC₂⟩ := DrinfeldData.exists_norm_expCoeff_le (φ := φ)
  let f : ℕ → K := fun n => φ.expCoeff n * u ^ (φ.Q0 ^ n)
  let g : ℕ → K := fun n => (f n) ^ φ.Q0
  have hsum_f : Summable f :=
    DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hC₂ u
  have hsum_ftu : Summable (fun n => φ.expCoeff n * (theta Fq K * u) ^ (φ.Q0 ^ n)) :=
    DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hC₂ (theta Fq K * u)
  have hsum_g : Summable g := by
    have hshift1 : Summable (fun n => φ.expCoeff (n + 1) * (theta Fq K * u) ^ (φ.Q0 ^ (n + 1))) :=
      (summable_nat_add_iff 1).mpr hsum_ftu
    have hshift2 : Summable (fun n => theta Fq K * (φ.expCoeff (n + 1) * u ^ (φ.Q0 ^ (n + 1)))) :=
      ((summable_nat_add_iff 1).mpr hsum_f).mul_left (theta Fq K)
    have hsub := hshift1.sub hshift2
    refine hsub.congr fun n => ?_
    have hrec := carlitzRank_expCoeff_succ_mul (Fq := Fq) (K := K) (r := r) hr n
    have hpow_split : (theta Fq K * u) ^ (φ.Q0 ^ (n + 1)) =
        theta Fq K ^ (φ.Q0 ^ (n + 1)) * u ^ (φ.Q0 ^ (n + 1)) := mul_pow _ _ _
    change φ.expCoeff (n + 1) * (theta Fq K * u) ^ (φ.Q0 ^ (n + 1)) -
        theta Fq K * (φ.expCoeff (n + 1) * u ^ (φ.Q0 ^ (n + 1))) = (f n) ^ φ.Q0
    rw [hpow_split]
    have hcalc : (f n) ^ φ.Q0 =
        ((theta Fq K ^ (φ.Q0 ^ (n + 1)) - theta Fq K) * φ.expCoeff (n + 1)) *
            u ^ (φ.Q0 ^ (n + 1)) := by
      simp only [f, g]
      rw [mul_pow, ← pow_mul, ← pow_succ, hrec]
    rw [hcalc]
    ring
  have hpow_tsum : (∑' n, f n) ^ φ.Q0 = ∑' n, g n := by
    haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
    obtain ⟨k0, _, hk0⟩ := FiniteField.card Fq (ringChar Fq)
    have hch : CharP (RatFunc Fq) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
    haveI : CharP K (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
    have hQ0pk : φ.Q0 = ringChar Fq ^ (k0 * r) := by
      rw [hQ0eq, hk0, ← pow_mul]
    have hcont : Continuous fun x : K => x ^ φ.Q0 := continuous_id.pow φ.Q0
    have h1 : Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f n) ^ φ.Q0)
        Filter.atTop (nhds ((∑' n, f n) ^ φ.Q0)) :=
      (hcont.tendsto (∑' n, f n)).comp hsum_f.hasSum.tendsto_sum_nat
    have h2 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, g n)
        Filter.atTop (nhds (∑' n, g n)) := hsum_g.hasSum.tendsto_sum_nat
    have hfun : (fun N : ℕ => (∑ n ∈ Finset.range N, f n) ^ φ.Q0) =
        fun N : ℕ => ∑ n ∈ Finset.range N, g n := by
      funext N
      simp only [g]
      rw [hQ0pk]
      exact finset_sum_pow_char (ringChar Fq) (k0 * r) (Finset.range N) f
    rw [hfun] at h1
    exact tendsto_nhds_unique h1 h2
  have hθ : theta Fq K ≠ 0 := by
    intro h0
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h0, norm_zero] at hn
    have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
      have := Fintype.one_lt_card (α := Fq)
      exact_mod_cast (by omega : 0 < Fintype.card Fq)
    linarith
  let k : ℕ → K := fun n => if n = 0 then 0 else g (n - 1)
  have hterm : ∀ n : ℕ,
      φ.expCoeff n * (theta Fq K * u) ^ (φ.Q0 ^ n) = theta Fq K * f n + k n := by
    intro n
    rcases n with _ | n
    · simp [f, k, DrinfeldData.expCoeff]
    · simp only [k, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      have hrec := carlitzRank_expCoeff_succ_mul (Fq := Fq) (K := K) (r := r) hr n
      have hpow_split : (theta Fq K * u) ^ (φ.Q0 ^ (n + 1)) =
          theta Fq K ^ (φ.Q0 ^ (n + 1)) * u ^ (φ.Q0 ^ (n + 1)) := mul_pow _ _ _
      rw [hpow_split]
      calc φ.expCoeff (n + 1) * (theta Fq K ^ (φ.Q0 ^ (n + 1)) * u ^ (φ.Q0 ^ (n + 1)))
          = ((theta Fq K ^ (φ.Q0 ^ (n + 1)) - theta Fq K) * φ.expCoeff (n + 1) +
              theta Fq K * φ.expCoeff (n + 1)) * u ^ (φ.Q0 ^ (n + 1)) := by ring
        _ = ((φ.expCoeff n) ^ φ.Q0 + theta Fq K * φ.expCoeff (n + 1)) *
              u ^ (φ.Q0 ^ (n + 1)) := by rw [hrec]
        _ = theta Fq K * (φ.expCoeff (n + 1) * u ^ (φ.Q0 ^ (n + 1))) +
              (φ.expCoeff n * u ^ (φ.Q0 ^ n)) ^ φ.Q0 := by
              rw [mul_pow, ← pow_mul, pow_succ]
              ring
  have hsum_k : Summable k := by
    have hshift : Summable (fun n : ℕ => k (n + 1)) := by
      have : (fun n : ℕ => k (n + 1)) = g := by
        funext n; simp [k]
      rw [this]; exact hsum_g
    exact (summable_nat_add_iff 1).mp hshift
  have htsum_k : (∑' n, k n) = ∑' n, g n := by
    rw [hsum_k.tsum_eq_zero_add]
    have : (fun n : ℕ => k (n + 1)) = g := by funext n; simp [k]
    simp [k, this]
  change (∑' n, φ.expCoeff n * (theta Fq K * u) ^ (φ.Q0 ^ n)) =
    theta Fq K * (∑' n, f n) + (∑' n, f n) ^ φ.Q0
  rw [hpow_tsum]
  calc (∑' n, φ.expCoeff n * (theta Fq K * u) ^ (φ.Q0 ^ n))
      = ∑' n, (theta Fq K * f n + k n) := tsum_congr fun n => hterm n
    _ = (∑' n, theta Fq K * f n) + ∑' n, k n :=
        Summable.tsum_add (hsum_f.mul_left _) hsum_k
    _ = theta Fq K * (∑' n, f n) + ∑' n, g n := by rw [tsum_mul_left, htsum_k]

/-- B4 (Carlitz periods of `C^{(r)}`). There is `π_r ≠ 0` with `e_r(π_r) = 0` (contraction to a
root of `λ^{q_r - 1} = -θ`). Generalizes D2. -/
theorem exists_carlitz_rank_period (r : ℕ) (hr : 0 < r) :
    ∃ π : K, π ≠ 0 ∧ (carlitzRankData (Fq := Fq) (K := K) r hr).expVal π = 0 := by
  classical
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  set φ := carlitzRankData (Fq := Fq) (K := K) r hr with hφ
  have hQ2 : 2 ≤ φ.Q0 := by
    simpa [φ] using carlitzRank_two_le_Q0 (Fq := Fq) (K := K) r hr
  have hQ0eq : φ.Q0 = Fintype.card Fq ^ r := carlitzRank_Q0_eq r hr
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := lt_trans zero_lt_one hq1
  have hθ_ne : theta Fq K ≠ 0 := by
    intro h0
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h0, norm_zero] at hn
    linarith
  have hQ1pos : 0 < φ.Q0 - 1 := by omega
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq (-theta Fq K) hQ1pos
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hneg : -theta Fq K = 0 := by
      rw [← hlam, h0, zero_pow hQ1pos.ne']
    exact hθ_ne (neg_eq_zero.mp hneg)
  have hRpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  set R : ℝ := ‖lam‖ with hRdef
  have hRpow : R ^ (φ.Q0 - 1) = (Fintype.card Fq : ℝ) := by
    have h := congrArg norm hlam
    rw [norm_pow, norm_neg, CinfField.norm_theta] at h
    change ‖lam‖ ^ (φ.Q0 - 1) = (Fintype.card Fq : ℝ) at h
    simpa [hRdef] using h
  -- Tail coefficients `c` of the exponential: `e_r(u) = u + addConst Q0 c u`.
  let c : ℕ → K := fun m => if m = 0 then 0 else φ.expCoeff m
  obtain ⟨C₂, hC₂⟩ := DrinfeldData.exists_norm_expCoeff_le (φ := φ)
  have hc_bound : ∀ m, ‖c m‖ ≤ (Fintype.card Fq : ℝ) ^
      ((φ.Q0 : ℝ) ^ m * (C₂ - m / φ.r)) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      simp [c]
      exact (Real.rpow_pos_of_pos hqpos _).le
    · simp [c, hm]
      exact hC₂ m
  have h_expVal_eq : ∀ x : K, φ.expVal x = x + addConst φ.Q0 c x := by
    intro x
    have hsum_f := DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hC₂ x
    have hsum_h : Summable (fun m : ℕ => if m = 0 then x else (0 : K)) := by
      refine summable_of_ne_finset_zero (s := {0}) ?_
      intro m hm
      have : m ≠ 0 := by simpa using hm
      simp [this]
    have hsum_g : Summable (fun m => c m * x ^ (φ.Q0 ^ m)) := by
      refine (hsum_f.sub hsum_h).congr ?_
      intro m
      by_cases hm : m = 0
      · subst hm
        have hc0 : φ.expCoeff 0 = 1 := by rw [DrinfeldData.expCoeff]
        simp [c, hc0]
      · simp [c, hm]
    have hpoint : ∀ m : ℕ, φ.expCoeff m * x ^ (φ.Q0 ^ m) =
        c m * x ^ (φ.Q0 ^ m) + (if m = 0 then x else (0 : K)) := by
      intro m
      by_cases hm : m = 0
      · subst hm
        have hc0 : φ.expCoeff 0 = 1 := by rw [DrinfeldData.expCoeff]
        simp [c, hc0]
      · simp [c, hm]
    have htsum_h : (∑' m : ℕ, (if m = 0 then x else (0 : K))) = x := by
      rw [tsum_eq_single 0]
      · simp
      · intro b hb
        simp [hb]
    rw [DrinfeldData.expVal]
    unfold addConst
    calc ∑' m, φ.expCoeff m * x ^ (φ.Q0 ^ m)
        = ∑' m, (c m * x ^ (φ.Q0 ^ m) + (if m = 0 then x else (0 : K))) :=
            tsum_congr hpoint
      _ = (∑' m, c m * x ^ (φ.Q0 ^ m)) + ∑' m, (if m = 0 then x else (0 : K)) :=
            Summable.tsum_add hsum_g hsum_h
      _ = x + ∑' m, c m * x ^ (φ.Q0 ^ m) := by rw [htsum_h, add_comm]
  have h_c_sub : ∀ x y : K, addConst φ.Q0 c x - addConst φ.Q0 c y =
      ∑' m, c m * (x ^ (φ.Q0 ^ m) - y ^ (φ.Q0 ^ m)) := by
    intro x y
    have hx := DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hc_bound x
    have hy := DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hc_bound y
    unfold addConst
    rw [← hx.tsum_sub hy]
    refine tsum_congr fun m => ?_
    ring
  have h_c_zero : addConst φ.Q0 c 0 = 0 := by
    unfold addConst
    have hzero : (fun m => c m * (0 : K) ^ (φ.Q0 ^ m)) = fun _ => 0 := by
      funext m
      have hQpos : 0 < φ.Q0 := by omega
      by_cases hm : m = 0
      · subst hm
        simp [c]
      · have h1 : 0 < φ.Q0 ^ m := pow_pos hQpos m
        simp [c, hm, zero_pow h1.ne']
    rw [hzero, tsum_zero]
  -- Bound for the contraction factor at radius `R = ‖λ‖`.
  have hcoef : ∀ m : ℕ, 1 ≤ m →
      ((Fintype.card Fq : ℝ) ^ (m * φ.Q0 ^ m))⁻¹ * R ^ (φ.Q0 ^ m - 1) ≤
        2 * (1 / 4 : ℝ) ^ m := by
    intro m hm
    set qR : ℝ := (Fintype.card Fq : ℝ) with hqRdef
    have hqR2 : (2 : ℝ) ≤ qR := by
      have h : 2 ≤ Fintype.card Fq := by
        have := Fintype.one_lt_card (α := Fq)
        omega
      rw [hqRdef]; exact_mod_cast h
    have hqRpos : 0 < qR := lt_of_lt_of_le (by norm_num) hqR2
    let t : ℕ := ∑ j ∈ Finset.range m, φ.Q0 ^ j
    have hgeom := geom_sum_Q0_mul (Q0 := φ.Q0) (m := m) (by omega : 1 ≤ φ.Q0)
    have hRpow_m : R ^ (φ.Q0 ^ m - 1) = qR ^ t := by
      have hexp : φ.Q0 ^ m - 1 = (φ.Q0 - 1) * t := hgeom.symm
      rw [hexp, pow_mul]
      have hR : R ^ (φ.Q0 - 1) = qR := by simpa [qR] using hRpow
      rw [hR]
    have hQm1 : 1 ≤ φ.Q0 - 1 := by omega
    have ht_le_Qm : t ≤ φ.Q0 ^ m - 1 := by
      have hle1 : t ≤ (φ.Q0 - 1) * t := by
        calc t = 1 * t := (one_mul t).symm
          _ ≤ (φ.Q0 - 1) * t := Nat.mul_le_mul_right t hQm1
      exact hle1.trans_eq hgeom
    have ht_le_m : t ≤ m * φ.Q0 ^ m := by
      have hpow_le : φ.Q0 ^ m - 1 ≤ φ.Q0 ^ m := Nat.sub_le _ _
      have hmul : φ.Q0 ^ m ≤ m * φ.Q0 ^ m := by
        calc φ.Q0 ^ m = 1 * φ.Q0 ^ m := (one_mul _).symm
          _ ≤ m * φ.Q0 ^ m := Nat.mul_le_mul_right _ hm
      exact ht_le_Qm.trans (hpow_le.trans hmul)
    let d : ℕ := m * φ.Q0 ^ m - t
    have htd : t + d = m * φ.Q0 ^ m := Nat.add_sub_of_le ht_le_m
    have hd_ge : 2 * m - 1 ≤ d := by
      have hmA : m * φ.Q0 ^ m = (m - 1) * φ.Q0 ^ m + φ.Q0 ^ m := by
        have hm1 : m = (m - 1) + 1 := by omega
        calc m * φ.Q0 ^ m = ((m - 1) + 1) * φ.Q0 ^ m := by nth_rewrite 1 [hm1]; rfl
          _ = (m - 1) * φ.Q0 ^ m + φ.Q0 ^ m := by ring
      have htA : t ≤ φ.Q0 ^ m := ht_le_Qm.trans (Nat.sub_le _ _)
      have hQm_ge2 : 2 ≤ φ.Q0 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          _ ≤ φ.Q0 ^ m := Nat.pow_le_pow_left hQ2 m
      have hd_form : d = (m - 1) * φ.Q0 ^ m + (φ.Q0 ^ m - t) := by
        unfold d
        rw [hmA]
        omega
      have hpos : 1 ≤ φ.Q0 ^ m - t := by omega
      have hd_ge1 : (m - 1) * φ.Q0 ^ m + 1 ≤ d := by
        rw [hd_form]
        omega
      by_cases hm1 : m = 1
      · subst m
        simpa using hd_ge1
      · have hm2' : 2 ≤ m := by omega
        have hA_ge : 2 ^ m ≤ φ.Q0 ^ m := Nat.pow_le_pow_left hQ2 m
        have h3 : (m - 1) * 2 ^ m + 1 ≤ (m - 1) * φ.Q0 ^ m + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (m - 1) hA_ge) 1
        exact (two_mul_sub_one_le m hm2').trans (h3.trans hd_ge1)
    have hqpow_eq : qR ^ (m * φ.Q0 ^ m) = qR ^ t * qR ^ d := by
      rw [← pow_add, htd]
    have hstep : ((qR) ^ (m * φ.Q0 ^ m))⁻¹ * qR ^ t = (qR ^ d)⁻¹ := by
      rw [hqpow_eq, mul_inv]
      have hne : qR ^ t ≠ 0 := pow_ne_zero _ (ne_of_gt hqRpos)
      field_simp
    rw [hRpow_m, hstep]
    have hpow2 : (2 : ℝ) ^ (2 * m - 1) = 2 * (4 : ℝ) ^ (m - 1) := by
      have h : 2 * m - 1 = 1 + 2 * (m - 1) := by omega
      rw [h, pow_add, pow_one, pow_mul]
      norm_num
    have h4eq : ((4 : ℝ) ^ (m - 1))⁻¹ = 4 * ((1 / 4 : ℝ) ^ m) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      calc ((4 : ℝ) ^ (m - 1))⁻¹ = ((4 : ℝ)⁻¹) ^ (m - 1) := by rw [inv_pow]
        _ = (1 / 4 : ℝ) ^ (m - 1) := by norm_num
        _ = 4 * ((1 / 4 : ℝ) ^ m) := by
            conv_rhs => rw [hm_eq]
            rw [pow_succ]
            ring
    have hpow2inv : ((2 : ℝ) ^ (2 * m - 1))⁻¹ = 2 * (1 / 4 : ℝ) ^ m := by
      rw [hpow2, mul_inv, h4eq]
      norm_num
      ring
    have hqd : (2 : ℝ) ^ (2 * m - 1) ≤ qR ^ d := by
      calc (2 : ℝ) ^ (2 * m - 1) ≤ (2 : ℝ) ^ d :=
            pow_le_pow_right₀ (by norm_num) hd_ge
        _ ≤ qR ^ d := pow_le_pow_left₀ (by norm_num) hqR2 d
    calc (qR ^ d)⁻¹ ≤ ((2 : ℝ) ^ (2 * m - 1))⁻¹ :=
          (inv_le_inv₀ (pow_pos hqRpos d) (pow_pos (by norm_num) _)).mpr hqd
      _ = 2 * (1 / 4 : ℝ) ^ m := hpow2inv
  -- Lipschitz bound for the tail series on the disc of radius `R`.
  have h_lip : ∀ x y : K, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖addConst φ.Q0 c x - addConst φ.Q0 c y‖ ≤ (2 / 3 : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    rw [h_c_sub x y]
    have hgeo : HasSum (fun m : ℕ => (2 : ℝ) * (1 / 4 : ℝ) ^ m) (8 / 3) := by
      have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).mul_left (2 : ℝ)
      convert h using 1
      norm_num
    have hdelta : HasSum (fun m : ℕ => if m = 0 then (2 : ℝ) else 0) 2 := by
      simpa using (hasSum_ite_eq (b := (0 : ℕ)) (a := (2 : ℝ)))
    have hG : HasSum (fun m : ℕ => if m = 0 then (0 : ℝ) else 2 * (1 / 4 : ℝ) ^ m)
        (2 / 3) := by
      have hsub := hgeo.sub hdelta
      convert hsub using 1
      · ext m
        by_cases hm : m = 0
        · simp [hm]
        · simp [hm]
      · norm_num
    have hbound : ∀ m : ℕ, ‖c m * (x ^ (φ.Q0 ^ m) - y ^ (φ.Q0 ^ m))‖ ≤
        (if m = 0 then (0 : ℝ) else 2 * (1 / 4 : ℝ) ^ m) * ‖x - y‖ := by
      intro m
      by_cases hm : m = 0
      · subst hm
        simp [c]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        simp only [if_neg hm]
        rw [norm_mul]
        have hcval : ‖c m‖ = ((Fintype.card Fq : ℝ) ^ (m * φ.Q0 ^ m))⁻¹ := by
          have := carlitzRank_expCoeff_norm (Fq := Fq) (K := K) r hr m
          simpa [c, hm, φ] using this
        have hpow_sub := norm_pow_sub_pow_le_aux hx hy hRpos.le (φ.Q0 ^ m)
        calc ‖c m‖ * ‖x ^ (φ.Q0 ^ m) - y ^ (φ.Q0 ^ m)‖
            ≤ ‖c m‖ * (‖x - y‖ * R ^ (φ.Q0 ^ m - 1)) :=
              mul_le_mul_of_nonneg_left hpow_sub (norm_nonneg _)
          _ = (‖c m‖ * R ^ (φ.Q0 ^ m - 1)) * ‖x - y‖ := by ring
          _ ≤ (2 * (1 / 4 : ℝ) ^ m) * ‖x - y‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [hcval]
              exact hcoef m hm1
    have hG' := hG.mul_right ‖x - y‖
    exact tsum_of_norm_bounded hG' hbound
  -- Fixed point on the closed ball of radius `R`.
  let s : Set K := Metric.closedBall (0 : K) R
  have hmem_iff : ∀ x : K, x ∈ s ↔ ‖x‖ ≤ R := by
    intro x
    simp [s, Metric.mem_closedBall, dist_zero_right]
  have h0mem : (0 : K) ∈ s := by
    rw [hmem_iff]
    simpa using hRpos.le
  have hFmem : Set.MapsTo (fun x => lam - addConst φ.Q0 c x) s s := by
    intro x hx
    rw [hmem_iff] at hx ⊢
    have hlip := h_lip x 0 hx (by simpa using hRpos.le)
    simp only [h_c_zero, sub_zero] at hlip
    have hgx_le : ‖addConst φ.Q0 c x‖ ≤ R := by
      calc ‖addConst φ.Q0 c x‖ ≤ (2 / 3 : ℝ) * ‖x‖ := hlip
        _ ≤ (2 / 3 : ℝ) * R := mul_le_mul_of_nonneg_left hx (by norm_num)
        _ ≤ R := by nlinarith [hRpos]
    calc ‖lam - addConst φ.Q0 c x‖
        = ‖lam + (-(addConst φ.Q0 c x))‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖lam‖ ‖-(addConst φ.Q0 c x)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max R ‖addConst φ.Q0 c x‖ := by
          rw [norm_neg]
      _ ≤ R := max_le le_rfl hgx_le
  let Knn : NNReal := ⟨2 / 3, by norm_num⟩
  have hKnn_lt : Knn < 1 := by
    rw [← NNReal.coe_lt_coe]
    show (2 / 3 : ℝ) < 1
    norm_num
  let Fs : s → s := fun a => ⟨lam - addConst φ.Q0 c a.1, hFmem a.2⟩
  have hFs_lip : LipschitzWith Knn Fs := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have ha := (hmem_iff a.1).mp a.2
    have hb := (hmem_iff b.1).mp b.2
    have hlip := h_lip a.1 b.1 ha hb
    have hdist : dist (Fs a) (Fs b) =
        ‖addConst φ.Q0 c a.1 - addConst φ.Q0 c b.1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have hneg : (Fs a).1 - (Fs b).1 =
          -(addConst φ.Q0 c a.1 - addConst φ.Q0 c b.1) := by
        simp only [Fs]
        ring
      rw [hneg, norm_neg]
    have hdistab : dist a b = ‖a.1 - b.1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
    rw [hdist, hdistab]
    have hKcoe : (Knn : ℝ) = 2 / 3 := rfl
    rw [hKcoe]
    exact hlip
  have hcontr : ContractingWith Knn Fs := ⟨hKnn_lt, hFs_lip⟩
  haveI : CompleteSpace s :=
    (Metric.isClosed_closedBall (x := (0 : K)) (ε := R)).isComplete.completeSpace_coe
  obtain ⟨a, hafix, _⟩ := hcontr.exists_fixedPoint ⟨0, h0mem⟩ (by
    rw [edist_dist]
    exact ENNReal.ofReal_ne_top)
  have hval : lam - addConst φ.Q0 c a.1 = a.1 := by
    simpa [Fs] using congrArg Subtype.val hafix
  have hexp : φ.expVal a.1 = lam := by
    rw [h_expVal_eq a.1]
    have hsum : a.1 + addConst φ.Q0 c a.1 = lam := by
      have h2 : (lam - addConst φ.Q0 c a.1) + addConst φ.Q0 c a.1 = lam := by ring
      rw [hval] at h2
      exact h2
    exact hsum
  have ha_ne : a.1 ≠ 0 := by
    intro h0
    have h0exp : φ.expVal 0 = 0 := by
      rw [h_expVal_eq 0, h_c_zero, add_zero]
    rw [h0, h0exp] at hexp
    exact hlam_ne hexp.symm
  refine ⟨theta Fq K * a.1, mul_ne_zero hθ_ne ha_ne, ?_⟩
  rw [carlitzRank_expVal_theta_mul r hr a.1]
  rw [hexp, ← hQ0eq]
  have hpow : lam ^ φ.Q0 = (-theta Fq K) * lam := by
    conv_lhs => rw [show φ.Q0 = (φ.Q0 - 1) + 1 by omega, pow_succ]
    rw [hlam]
  rw [hpow]
  ring

private lemma carlitzRankData_expCoeff_eq (r : ℕ) (hr : 0 < r) (m : ℕ) :
    (carlitzRankData (Fq := Fq) (K := K) r hr).expCoeff m =
      algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.DrankRat (Fq := Fq) r m)⁻¹ := by
  let φ := carlitzRankData (Fq := Fq) (K := K) r hr
  have hQ0 : φ.Q0 = CarlitzAxSchanuelB.qRank (Fq := Fq) r := by
    simp [φ, carlitzRankData, DrinfeldData.Q0, CarlitzAxSchanuelB.qRank]
  induction m with
  | zero =>
      simp [DrinfeldData.expCoeff, CarlitzAxSchanuelB.DrankRat,
        CarlitzAxSchanuelB.Drank, φ]
  | succ m ih =>
      rw [show φ.expCoeff (m + 1) =
          (theta Fq K ^ (φ.Q0 ^ (m + 1)) - theta Fq K)⁻¹ *
            φ.expCoeff m ^ φ.Q0 by
        simp [DrinfeldData.expCoeff, φ, carlitzRankData, DrinfeldData.Q0,
          CarlitzAxSchanuelB.qRank]]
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
      rw [hDinv, map_mul, map_pow]
      simp only [map_inv₀, map_pow]
      congr 1
      simp [theta, map_sub, map_pow, RatFunc.algebraMap_X]

lemma carlitzRankHyperExp_zero_eq_expVal (r : ℕ) (hr : 0 < r) (u : K) :
    carlitzRankHyperExp (Fq := Fq) r 0 u =
      (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u := by
  classical
  let φ := carlitzRankData (Fq := Fq) (K := K) r hr
  have hcard2 : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  have hq : 2 ≤ CarlitzAxSchanuelB.qRank (Fq := Fq) r := by
    dsimp [CarlitzAxSchanuelB.qRank]
    exact le_trans hcard2 (Nat.le_self_pow (Nat.ne_of_gt hr) (Fintype.card Fq))
  have hQ0 : φ.Q0 = CarlitzAxSchanuelB.qRank (Fq := Fq) r := by
    simp [φ, carlitzRankData, DrinfeldData.Q0, CarlitzAxSchanuelB.qRank]
  let f : ℕ → K := fun m => algebraMap (RatFunc Fq) K
    (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r 0 m) * u ^ m
  have hsupp : Function.support f ⊆
      Set.range (fun a : ℕ => CarlitzAxSchanuelB.qRank (Fq := Fq) r ^ a) := by
    intro m hm
    by_contra hnot
    have hnot' : ¬ ∃ a : ℕ, m = CarlitzAxSchanuelB.qRank (Fq := Fq) r ^ a := by
      rintro ⟨a, rfl⟩
      exact hnot ⟨a, rfl⟩
    have hzero : CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r 0 m = 0 :=
      CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow r 0 m hnot' 
    exact hm (by simp [f, hzero])
  change (∑' m, f m) = _
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  rw [tsum_range f (fun a b h => Nat.pow_right_injective hq h)]
  unfold DrinfeldData.expVal addConst
  change (∑' a, f (CarlitzAxSchanuelB.qRank (Fq := Fq) r ^ a)) = _
  rw [hQ0]
  apply tsum_congr
  intro a
  dsimp [f]
  rw [CarlitzAxSchanuelB.expRankCoeff_eq_of_pow r hr 0 a,
    CarlitzAxSchanuelB.hasseDerivRat_zero]
  rw [carlitzRankData_expCoeff_eq (K := K) r hr a]

lemma carlitzRank_colCoeff_zero_zero_addConst (r : ℕ) (hr : 0 < r) (u : K) :
    addConst (Fintype.card Fq ^ r)
        ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff 0 0) u =
      (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u - u := by
  classical
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  let φ := carlitzRankData (Fq := Fq) (K := K) r hr
  have hQeq : φ.Q0 = Fintype.card Fq ^ r := by
    simp [φ, carlitzRankData, DrinfeldData.Q0]
  have hQ2 : 2 ≤ φ.Q0 := by
    rw [hQeq]
    have hcard2 : 2 ≤ Fintype.card Fq := by
      have := Fintype.one_lt_card (α := Fq)
      omega
    exact le_trans hcard2 (Nat.le_self_pow (Nat.ne_of_gt hr) (Fintype.card Fq))
  have hsumExp : Summable (fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m)) := by
    obtain ⟨C, hC⟩ := DrinfeldData.exists_norm_expCoeff_le (φ := φ)
    exact DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hC u
  let g : ℕ → K := fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m)
  let f : ℕ → K := fun m => φ.colCoeff 0 0 m * u ^ ((Fintype.card Fq ^ r) ^ m)
  have hf_succ : ∀ m : ℕ, f (m + 1) = g (m + 1) := by
    intro m
    dsimp [f, g]
    have hcol : φ.colCoeff 0 0 (m + 1) = φ.expCoeff (m + 1) := by
      dsimp [φ]
      rw [show (carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff 0 0 (m + 1) =
          (carlitzRankData (Fq := Fq) (K := K) r hr).expCoeff m ^
              (Fintype.card Fq ^ r) /
            (theta Fq K ^ ((Fintype.card Fq ^ r) ^ (m + 1)) - theta Fq K) by
        simp [DrinfeldData.colCoeff, carlitzRankData, DrinfeldData.Q0]]
      rw [show (carlitzRankData (Fq := Fq) (K := K) r hr).expCoeff (m + 1) =
          (theta Fq K ^ ((Fintype.card Fq ^ r) ^ (m + 1)) - theta Fq K)⁻¹ *
            (carlitzRankData (Fq := Fq) (K := K) r hr).expCoeff m ^
              (Fintype.card Fq ^ r) by
        simp [DrinfeldData.expCoeff, carlitzRankData, DrinfeldData.Q0]]
      ring
    rw [hcol, hQeq]
  have hf_zero : f 0 = 0 := by
    simp [f, DrinfeldData.colCoeff, φ, carlitzRankData]
  have hshift : Summable (fun m => g (m + 1)) := (summable_nat_add_iff 1).mpr hsumExp
  have hf_sum : Summable f := by
    apply (summable_nat_add_iff 1).mp
    simpa [hf_succ] using hshift
  have hf_tsum : ∑' m, f m = ∑' m, g (m + 1) := by
    rw [hf_sum.tsum_eq_zero_add]
    simp [hf_zero, hf_succ]
  have hexp_tsum : φ.expVal u = u + ∑' m, g (m + 1) := by
    unfold DrinfeldData.expVal addConst
    change (∑' m, g m) = _
    rw [hsumExp.tsum_eq_zero_add]
    have hcoeff0 : φ.expCoeff 0 = 1 := by simp [φ, carlitzRankData, DrinfeldData.expCoeff]
    simp only [hcoeff0, pow_zero, one_mul, pow_one]
    congr 1
  have hLHS : addConst (Fintype.card Fq ^ r)
      ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff 0 0) u = ∑' m, f m := by
    unfold addConst
    apply tsum_congr
    intro m
    rfl
  rw [hLHS, hf_tsum, hexp_tsum]
  ring

private lemma isAlgebraic_aeval_of_forall_rank {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (A : Subalgebra (RatFunc Fq) K)
    {σ : Type*} (P : MvPolynomial σ (RatFunc Fq)) (y : σ → K)
    (hy : ∀ i, IsAlgebraic A (y i)) :
    IsAlgebraic A (MvPolynomial.aeval (R := RatFunc Fq) y P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have hmem : algebraMap (RatFunc Fq) K c ∈ A := A.algebraMap_mem c
      have h := isAlgebraic_algebraMap (R := A) (A := K)
        (⟨algebraMap (RatFunc Fq) K c, hmem⟩ : A)
      simpa using h
  | add P Q hP hQ =>
      have h := IsAlgebraic.add hP hQ
      simpa [map_add] using h
  | mul_X P i hP =>
      have h := IsAlgebraic.mul hP (hy i)
      simpa [map_mul] using h

/-! ### B7-core helpers: rank-`r` copies of the D9-core steps (`Q = q^r`) -/

/-- B7-core generic step (copy of `d9_adjoin_pointwise`, private to `Denis/Basic.lean`):
an element of the `RatFunc Fq`-algebra of functions `K → K` generated by a family `x` is one
polynomial in the family, uniformly in the point. -/
private lemma b7_adjoin_pointwise {ι : Type*} (x : ι → (K → K)) {f : K → K}
    (hf : f ∈ Algebra.adjoin (RatFunc Fq) (Set.range x)) :
    ∃ P : MvPolynomial ι (RatFunc Fq), ∀ u : K, f u = MvPolynomial.aeval (fun i => x i u) P := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨P, rfl⟩ := hf
  refine ⟨P, fun u => ?_⟩
  have h := DFunLike.congr_fun
    (MvPolynomial.comp_aeval (f := x) (Pi.evalAlgHom (RatFunc Fq) (fun _ : K => K) u)) P
  simpa using h

/-- B7-core helper T4 (copy of `d9_hasse_H0`, with `Q0 = q^r`): the value at `θ` of the Hasse
derivatives of the order-zero shifted column of `C^{(r)}` is `γ_a(u)`. -/
private lemma b7_hasse_H0 (r : ℕ) (hr : 0 < r) (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)
    (u : K) (a : ℕ) :
    ∑' b, PowerSeries.coeff b (hasseT a (H u 0)) * theta Fq K ^ b =
      addConst (Fintype.card Fq ^ r)
        ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff a 0) u := by
  let _ : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  rw [hH0]
  have hQ : (carlitzRankData (Fq := Fq) (K := K) r hr).Q0 = Fintype.card Fq ^ r := rfl
  have h := DrinfeldData.eval_hasseT_Gcol
    (φ := carlitzRankData (Fq := Fq) (K := K) r hr) u a ⟨0, Nat.one_pos⟩
  rw [hQ] at h
  exact h

/-- The constant coefficient of the rank-`r` shift denominator is nonzero. -/
private lemma b7_shift_den_const_ne_zero (r : ℕ) (hr : 0 < r) :
    PowerSeries.constantCoeff (PowerSeries.X - PowerSeries.C
      (theta Fq K ^ Fintype.card Fq ^ r) : PowerSeries K) ≠ 0 := by
  have hθne : theta Fq K ≠ 0 := by
    intro h
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h, norm_zero] at hn
    have hqpos : 0 < Fintype.card Fq := Fintype.card_pos
    have hqreal : (0 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast hqpos
    linarith
  simp [PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
    pow_ne_zero _ hθne]

/-- Coefficientwise shift solution for the rank-`r` Drinfeld recurrence. -/
noncomputable def b7_shift_H (r : ℕ) (hr : 0 < r) (u : K) :
    ℕ → PowerSeries K :=
  WellFounded.fix (wellFounded_lt (α := ℕ)) (C := fun _ => PowerSeries K)
    (fun n g =>
      if hn : n = 0 then
        (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩
      else
        (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r) : PowerSeries K)⁻¹ *
          ((if Fintype.card Fq ^ r ≤ n then
              g (n - Fintype.card Fq ^ r) (by
                have hqpos : 0 < Fintype.card Fq ^ r := Nat.pow_pos Fintype.card_pos
                omega) else 0) +
            (if hp : Fintype.card Fq ^ r ∣ n then
              coeffPow (Fintype.card Fq ^ r)
                  (g (n / Fintype.card Fq ^ r) (by
                    apply Nat.div_lt_self (Nat.pos_of_ne_zero hn)
                    have hq : 2 ≤ Fintype.card Fq := by
                      have := Fintype.one_lt_card (α := Fq)
                      omega
                    have hr' : 0 < r := hr
                    have hQ : 1 < Fintype.card Fq ^ r := by
                      have hpow : Fintype.card Fq ≤ Fintype.card Fq ^ r :=
                        Nat.le_self_pow hr'.ne' _
                      omega
                    omega))
                - PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r
                    (n / Fintype.card Fq ^ r) u ^ Fintype.card Fq ^ r)
             else 0)))

/-- The initial coefficient of `b7_shift_H` is the order-zero rank-`r` Goss column. -/
private lemma b7_shift_H_zero (r : ℕ) (hr : 0 < r) (u : K) :
    b7_shift_H (Fq := Fq) (K := K) r hr u 0 =
      (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩ := by
  rw [b7_shift_H, WellFounded.fix_eq]
  simp

/-- The zero-index recurrence follows from the rank-one row of the rank-`r` Carlitz module's
Drinfeld compatibility identity. -/
private lemma b7_shift_hrec_zero (r : ℕ) (hr : 0 < r) (u : K) :
    (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) *
        (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩ =
      coeffPow (Fintype.card Fq ^ r)
          ((carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩) -
        PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r 0 u ^ Fintype.card Fq ^ r) := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  let φ := carlitzRankData (Fq := Fq) (K := K) r hr
  have hQ : φ.Q0 = Fintype.card Fq ^ r := by
    simp [φ, carlitzRankData, DrinfeldData.Q0]
  have h := DrinfeldData.comp_series (φ := φ) u ⟨0, Nat.one_pos⟩
  rw [hQ] at h
  have hr1 : φ.r = 1 := rfl
  have hA : φ.Amat ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ =
      Polynomial.X - Polynomial.C (theta Fq K ^ Fintype.card Fq ^ r) := by
    unfold DrinfeldData.Amat
    simp [φ, carlitzRankData, DrinfeldData.Q0]
  have hsum : ∑ k : Fin φ.r, (φ.Amat ⟨0, Nat.one_pos⟩ k : PowerSeries K) * φ.Gcol u k =
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) *
        φ.Gcol u ⟨0, Nat.one_pos⟩ := by
    rw [Finset.sum_eq_single ⟨0, Nat.one_pos⟩]
    · simp [hA]
    · intro k _ hk
      have hk0 : k.1 = 0 := by
        have := k.2
        have := hr1
        omega
      exact absurd (Fin.ext hk0) hk
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hb : φ.bvec (φ.expVal u) ⟨0, Nat.one_pos⟩ =
      (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u ^ Fintype.card Fq ^ r := by
    unfold DrinfeldData.bvec
    simp [φ, carlitzRankData, DrinfeldData.Q0]
  rw [hsum, hb] at h
  rw [carlitzRankHyperExp_zero_eq_expVal (Fq := Fq) (K := K) r hr u]
  linear_combination -h

/-- At every positive index, `b7_shift_H` satisfies the coefficient recursion obtained from the
rank-`r` Carlitz difference equation. -/
private lemma b7_shift_H_nonzero (r : ℕ) (hr : 0 < r) (u : K) (n : ℕ) (hn : n ≠ 0) :
    (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r) : PowerSeries K) *
        b7_shift_H (Fq := Fq) (K := K) r hr u n =
      (if Fintype.card Fq ^ r ≤ n then
          b7_shift_H (Fq := Fq) (K := K) r hr u (n - Fintype.card Fq ^ r) else 0) +
        (if Fintype.card Fq ^ r ∣ n then
          coeffPow (Fintype.card Fq ^ r)
              (b7_shift_H (Fq := Fq) (K := K) r hr u (n / Fintype.card Fq ^ r)) -
            PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r
              (n / Fintype.card Fq ^ r) u ^ Fintype.card Fq ^ r)
         else 0) := by
  rw [b7_shift_H, WellFounded.fix_eq]
  simp only [dif_neg hn, dite_eq_ite]
  rw [← mul_assoc, PowerSeries.mul_inv_cancel _
    (b7_shift_den_const_ne_zero (Fq := Fq) (K := K) r hr), one_mul]

/-- D9-E helper: a sequence satisfying the rank-`r` shifted recursion vanishes in every degree
not divisible by `Q = q^r`. -/
private lemma d9_H_zero_of_not_dvd (r : ℕ) (hr : 0 < r) (H : K → ℕ → PowerSeries K)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) * H u n =
          (if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^
                Fintype.card Fq ^ r)
           else 0))
    (u : K) :
    ∀ n : ℕ, ¬ Fintype.card Fq ^ r ∣ n → H u n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hndvd
    have hQpos : 0 < Fintype.card Fq ^ r := Nat.pow_pos Fintype.card_pos
    have hrecn := hrec u n
    simp only [if_neg hndvd, add_zero] at hrecn
    have hL : (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r) :
        PowerSeries K) ≠ 0 := by
      intro h0
      exact b7_shift_den_const_ne_zero (Fq := Fq) (K := K) r hr (by rw [h0]; simp)
    by_cases hQn : Fintype.card Fq ^ r ≤ n
    · rw [if_pos hQn] at hrecn
      have hndvd' : ¬ Fintype.card Fq ^ r ∣ n - Fintype.card Fq ^ r := by
        intro hd
        apply hndvd
        have hEq : n = (n - Fintype.card Fq ^ r) + Fintype.card Fq ^ r := by omega
        rw [hEq]
        exact dvd_add hd (dvd_refl _)
      rw [ih (n - Fintype.card Fq ^ r) (by omega) hndvd'] at hrecn
      rcases mul_eq_zero.mp hrecn with h | h
      · exact absurd h hL
      · exact h
    · rw [if_neg hQn] at hrecn
      rcases mul_eq_zero.mp hrecn with h | h
      · exact absurd h hL
      · exact h

/-- D9-E helper: `c_M = D_{r,M}^{-1}` in `k = RatFunc Fq`. -/
noncomputable def d9e_c (r M : ℕ) : RatFunc Fq :=
  (CarlitzAxSchanuelB.DrankRat (Fq := Fq) r M)⁻¹

/-- D9-E helper: coefficient of `w^n` in `(map (taylorHom c_{M-1}))^q^r`, i.e. the numerator
coefficient `d_{n,M}`. -/
noncomputable def d9e_d (r M n : ℕ) : K :=
  if Fintype.card Fq ^ r ∣ n then
    (algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
        (n / (Fintype.card Fq ^ r)) (d9e_c (Fq := Fq) r (M - 1)))) ^
      (Fintype.card Fq ^ r)
  else 0

/-- D9-E helper: `(q^r)^M` is a power of the characteristic. -/
private lemma d9e_Q_pow_eq_charPow (r M : ℕ) :
    ∃ m : ℕ, (Fintype.card Fq ^ r) ^ M = (ringChar Fq) ^ m := by
  let p := ringChar Fq
  obtain ⟨f, hf, hcard⟩ := FiniteField.card Fq p
  refine ⟨(f : ℕ) * r * M, ?_⟩
  calc (Fintype.card Fq ^ r) ^ M = Fintype.card Fq ^ (r * M) :=
        (pow_mul (Fintype.card Fq) r M).symm
    _ = (p ^ (f : ℕ)) ^ (r * M) := by rw [hcard]
    _ = p ^ ((f : ℕ) * (r * M)) := (pow_mul p (f : ℕ) (r * M)).symm
    _ = p ^ ((f : ℕ) * r * M) := by congr 1; ring

private lemma d9e_cast_eq_zero_of_ringChar_dvd (m : ℕ) (hm : ringChar Fq ∣ m) :
    (m : Fq) = 0 := by
  let p := ringChar Fq
  haveI : CharP Fq p := ringChar.charP Fq
  obtain ⟨d, rfl⟩ := hm
  rw [Nat.cast_mul]
  simp

private lemma d9e_choose_pow_eq_zero (N b : ℕ) (hN : ∃ m : ℕ, N = ringChar Fq ^ m)
    (hNge2 : 2 ≤ N) (hb0 : b ≠ 0) (hbN : b ≠ N) :
    (N.choose b : Fq) = 0 := by
  let p := ringChar Fq
  obtain ⟨m, hm⟩ := hN
  have hp : Nat.Prime p := by
    rcases CharP.char_is_prime_or_zero Fq p with h | h
    · exact h
    · exact absurd h (CharP.char_ne_zero_of_finite Fq p)
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP Fq p := ringChar.charP Fq
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    simp at hm
    omega
  have hdiv : p ∣ N.choose b := by
    rw [hm]
    exact Nat.Prime.dvd_choose_pow hp hb0 (by rw [hm] at hbN; exact hbN)
  simpa [p] using d9e_cast_eq_zero_of_ringChar_dvd (N.choose b) hdiv

private lemma d9e_sum_rev {α : Type*} [AddCommMonoid α] (a : ℕ) (f : ℕ → α) :
    (∑ i ∈ Finset.range (a + 1), f (a - i)) = ∑ i ∈ Finset.range (a + 1), f i := by
  refine Finset.sum_bij' (fun i _ => a - i) (fun j _ => a - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    omega
  · intro i _
    rfl

private lemma d9e_sum_P_terms {α : Type*} [CommRing α] (a N : ℕ) (hN : 2 ≤ N)
    (P : α) (f : ℕ → α) :
    (∑ b ∈ Finset.range (a + 1),
      f (a - b) * (if b = 0 then P else if b = 1 then -1 else if b = N then 1 else 0)) =
    f a * P - (if a = 0 then 0 else f (a - 1)) + (if N ≤ a then f (a - N) else 0) := by
  have hterm : ∀ b : ℕ,
      f (a - b) * (if b = 0 then P else if b = 1 then -1 else if b = N then 1 else 0) =
      (if b = 0 then f a * P else 0) - (if b = 1 then f (a - 1) else 0) +
        (if b = N then f (a - N) else 0) := by
    intro b
    by_cases h0 : b = 0
    · subst b
      have hN0' : (0 : ℕ) ≠ N := by omega
      have hN1' : (0 : ℕ) ≠ 1 := by omega
      simp [hN0', hN1']
    · by_cases h1 : b = 1
      · subst b
        have hN1' : (1 : ℕ) ≠ N := by omega
        simp [h0, hN1']
      · by_cases hN : b = N
        · subst b
          simp [h0, h1]
        · simp [h0, h1, hN]
  rw [Finset.sum_congr rfl (fun b _ => hterm b)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h0sum : (∑ b ∈ Finset.range (a + 1), if b = 0 then f a * P else 0) = f a * P := by
    rw [Finset.sum_ite_eq']
    simp
  have h1sum : (∑ b ∈ Finset.range (a + 1), if b = 1 then f (a - 1) else 0) =
      if a = 0 then 0 else f (a - 1) := by
    rw [Finset.sum_ite_eq']
    by_cases ha : a = 0
    · subst a; simp
    · have hmem : 1 ∈ Finset.range (a + 1) := by
        rw [Finset.mem_range]; omega
      simp [hmem, ha]
  have hNsum : (∑ b ∈ Finset.range (a + 1), if b = N then f (a - N) else 0) =
      if N ≤ a then f (a - N) else 0 := by
    rw [Finset.sum_ite_eq']
    by_cases hle : N ≤ a
    · have hmem : N ∈ Finset.range (a + 1) := by
        rw [Finset.mem_range]; omega
      simp [hmem, hle]
    · have hnot : N ∉ Finset.range (a + 1) := by
        rw [Finset.mem_range]; omega
      simp [hnot, hle]
  rw [h0sum, h1sum, hNsum]

private lemma d9e_hasseDerivRat_P (r M b : ℕ) (hr : 0 < r) (hM : 1 ≤ M) :
    CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) b
      (algebraMap (Polynomial Fq) (RatFunc Fq)
        ((Polynomial.X : Polynomial Fq) ^ ((Fintype.card Fq ^ r) ^ M) - Polynomial.X)) =
      if b = 0 then
        algebraMap (Polynomial Fq) (RatFunc Fq)
          ((Polynomial.X : Polynomial Fq) ^ ((Fintype.card Fq ^ r) ^ M) - Polynomial.X)
      else if b = 1 then -1
      else if b = ((Fintype.card Fq ^ r) ^ M) then 1 else 0 := by
  classical
  let N : ℕ := (Fintype.card Fq ^ r) ^ M
  let P : Polynomial Fq := (Polynomial.X : Polynomial Fq) ^ N - Polynomial.X
  have hNpow : ∃ m : ℕ, N = ringChar Fq ^ m :=
    d9e_Q_pow_eq_charPow (Fq := Fq) r M
  have hNge2 : 2 ≤ N := by
    have hq2 : 2 ≤ Fintype.card Fq := by
      have := Fintype.one_lt_card (α := Fq)
      omega
    have hQ2 : 2 ≤ Fintype.card Fq ^ r := by
      calc 2 ≤ Fintype.card Fq := hq2
        _ = Fintype.card Fq ^ 1 := (pow_one _).symm
        _ ≤ Fintype.card Fq ^ r := pow_le_pow_right₀ (by omega) hr
    calc 2 ≤ Fintype.card Fq ^ r := hQ2
      _ = (Fintype.card Fq ^ r) ^ 1 := (pow_one _).symm
      _ ≤ (Fintype.card Fq ^ r) ^ M := pow_le_pow_right₀ (by omega) hM
  have hNcast : (N : Fq) = 0 := by
    obtain ⟨m, hm⟩ := hNpow
    have hm0 : m ≠ 0 := by
      intro h0
      subst h0
      simp at hm
      omega
    have hdiv : ringChar Fq ∣ N := by
      rw [hm]
      exact dvd_pow_self _ hm0
    exact d9e_cast_eq_zero_of_ringChar_dvd N hdiv
  have hXpow : (Polynomial.X : Polynomial Fq) ^ N = Polynomial.monomial N 1 :=
    Polynomial.X_pow_eq_monomial N
  have hpoly : Polynomial.hasseDeriv b P =
      if b = 0 then P else if b = 1 then -1 else if b = N then 1 else 0 := by
    by_cases hb0 : b = 0
    · subst b
      simp [P, Polynomial.hasseDeriv_zero]
    · by_cases hb1 : b = 1
      · subst b
        rw [if_neg (by omega : (1 : ℕ) ≠ 0), if_pos rfl]
        rw [Polynomial.hasseDeriv_one]
        dsimp [P]
        have hder : Polynomial.derivative ((Polynomial.X : Polynomial Fq) ^ N - Polynomial.X) = -1 := by
          rw [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X]
          have hCN : (Polynomial.C (N : Fq) : Polynomial Fq) = 0 := by
            rw [hNcast, map_zero]
          rw [hCN]
          simp
        rw [hder]
      · by_cases hbN : b = N
        · subst b
          rw [show P = Polynomial.monomial N 1 - Polynomial.X by simp [P, hXpow]]
          rw [map_sub]
          have h1 : Polynomial.hasseDeriv N (Polynomial.monomial (R := Fq) N 1) = 1 := by
            rw [Polynomial.hasseDeriv_monomial]
            simp
          have h2 : Polynomial.hasseDeriv N (Polynomial.X : Polynomial Fq) = 0 :=
            Polynomial.hasseDeriv_X (k := N) (by omega)
          rw [h1, h2, sub_zero]
          simpa [hb0, hb1]
        · have hchoose : (N.choose b : Fq) = 0 :=
            d9e_choose_pow_eq_zero (Fq := Fq) N b hNpow hNge2 hb0 hbN
          rw [show P = Polynomial.monomial N 1 - Polynomial.X by simp [P, hXpow]]
          rw [map_sub]
          have h1 : Polynomial.hasseDeriv b (Polynomial.monomial (R := Fq) N 1) = 0 := by
            rw [Polynomial.hasseDeriv_monomial]
            simp [hchoose]
          have h2 : Polynomial.hasseDeriv b (Polynomial.X : Polynomial Fq) = 0 := by
            have hb2 : 1 < b := by omega
            exact Polynomial.hasseDeriv_X (k := b) hb2
          rw [h1, h2, sub_zero]
          simp [hb0, hb1, hbN]
  rw [CarlitzAxSchanuelB.hasseDerivRat_algebraMap_poly, hpoly]
  by_cases hb0 : b = 0
  · subst b
    simp [P, N]
  · by_cases hb1 : b = 1
    · subst b
      simp [hb0, N]
    · by_cases hbN : b = N
      · subst b
        split_ifs <;> simp
      · have hbN' : b ≠ ((Fintype.card Fq ^ r) ^ M) := by simpa [N] using hbN
        simp [hb0, hb1, hbN, hbN']

private lemma d9e_c_mul_P (r M : ℕ) (hr : 0 < r) (hM : 1 ≤ M) :
    d9e_c (Fq := Fq) r M * algebraMap (Polynomial Fq) (RatFunc Fq)
        ((Polynomial.X : Polynomial Fq) ^ ((Fintype.card Fq ^ r) ^ M) - Polynomial.X) =
      (d9e_c (Fq := Fq) r (M - 1)) ^ (Fintype.card Fq ^ r) := by
  classical
  let N : ℕ := (Fintype.card Fq ^ r) ^ M
  let Q : ℕ := Fintype.card Fq ^ r
  let P : Polynomial Fq := (Polynomial.X : Polynomial Fq) ^ N - Polynomial.X
  let A : RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq) P
  let B : RatFunc Fq := CarlitzAxSchanuelB.DrankRat (Fq := Fq) r (M - 1)
  have hM' : M = (M - 1) + 1 := by omega
  have hD : CarlitzAxSchanuelB.DrankRat (Fq := Fq) r M = A * B ^ Q := by
    dsimp [A, B, P, N, Q]
    rw [hM']
    simp [CarlitzAxSchanuelB.DrankRat, CarlitzAxSchanuelB.Drank, CarlitzAxSchanuelB.qRank]
  have hBne : B ≠ 0 := by
    dsimp [B, CarlitzAxSchanuelB.DrankRat]
    exact (map_ne_zero_iff (algebraMap (Polynomial Fq) (RatFunc Fq))
      (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr
      (CarlitzAxSchanuelB.Drank_ne_zero (Fq := Fq) r hr (M - 1))
  have hDRne : CarlitzAxSchanuelB.DrankRat (Fq := Fq) r M ≠ 0 := by
    dsimp [CarlitzAxSchanuelB.DrankRat]
    exact (map_ne_zero_iff (algebraMap (Polynomial Fq) (RatFunc Fq))
      (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr
      (CarlitzAxSchanuelB.Drank_ne_zero (Fq := Fq) r hr M)
  have hAne : A ≠ 0 := by
    intro h0
    apply hDRne
    rw [hD, h0, zero_mul]
  change (CarlitzAxSchanuelB.DrankRat (Fq := Fq) r M)⁻¹ *
      algebraMap (Polynomial Fq) (RatFunc Fq)
        ((Polynomial.X : Polynomial Fq) ^ N - Polynomial.X) = _
  rw [hD]
  unfold d9e_c
  change (A * B ^ Q)⁻¹ * A = (B⁻¹) ^ Q
  rw [mul_inv_rev, inv_pow]
  calc (B ^ Q)⁻¹ * A⁻¹ * A = (B ^ Q)⁻¹ * (A⁻¹ * A) := by ring
    _ = (B ^ Q)⁻¹ := by rw [inv_mul_cancel₀ hAne, mul_one]

private lemma d9e_cM_rec (r M a : ℕ) (hr : 0 < r) (hM : 1 ≤ M) :
    (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M) - theta Fq K) *
        algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a (d9e_c (Fq := Fq) r M)) -
      (if a = 0 then 0 else
        algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a - 1) (d9e_c (Fq := Fq) r M))) +
      (if ((Fintype.card Fq ^ r) ^ M) ≤ a then
        algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
            (a - (Fintype.card Fq ^ r) ^ M) (d9e_c (Fq := Fq) r M))
      else 0) =
      d9e_d (Fq := Fq) (K := K) r M a := by
  classical
  let N : ℕ := (Fintype.card Fq ^ r) ^ M
  let Q : ℕ := Fintype.card Fq ^ r
  let c : RatFunc Fq := d9e_c (Fq := Fq) r M
  let P : RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq)
    ((Polynomial.X : Polynomial Fq) ^ N - Polynomial.X)
  have hNge2 : 2 ≤ N := by
    have hq2 : 2 ≤ Fintype.card Fq := by
      have := Fintype.one_lt_card (α := Fq)
      omega
    have hQ2 : 2 ≤ Fintype.card Fq ^ r := by
      calc 2 ≤ Fintype.card Fq := hq2
        _ = Fintype.card Fq ^ 1 := (pow_one _).symm
        _ ≤ Fintype.card Fq ^ r := pow_le_pow_right₀ (by omega) hr
    calc 2 ≤ Fintype.card Fq ^ r := hQ2
      _ = (Fintype.card Fq ^ r) ^ 1 := (pow_one _).symm
      _ ≤ (Fintype.card Fq ^ r) ^ M := pow_le_pow_right₀ (by omega) hM
  have hrel : c * P = (d9e_c (Fq := Fq) r (M - 1)) ^ Q := by
    dsimp [c, P, N, Q]
    exact d9e_c_mul_P (Fq := Fq) r M hr hM
  have hder := congrArg (fun f => CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a f) hrel
  rw [CarlitzAxSchanuelB.hasseDerivRat_mul (Fq := Fq) a c P] at hder
  -- rewrite the Hasse derivatives of P in the sum
  let g : ℕ → RatFunc Fq := fun b =>
    if b = 0 then P else if b = 1 then -1 else if b = N then 1 else 0
  have hsum_g : (∑ i ∈ Finset.range (a + 1),
      CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) i c *
        CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a - i) P) =
      ∑ b ∈ Finset.range (a + 1),
        CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a - b) c * g b := by
    have h1 : ∀ i ∈ Finset.range (a + 1),
        CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) i c *
          CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a - i) P =
        CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) i c * g (a - i) := by
      intro i _
      congr 1
      dsimp [g]
      have hP := d9e_hasseDerivRat_P (Fq := Fq) r M (a - i) hr hM
      dsimp [N, P] at hP ⊢
      rw [hP]
    rw [Finset.sum_congr rfl h1]
    have hrefl := d9e_sum_rev (a := a)
      (f := fun x => CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a - x) c * g x)
    rw [← hrefl]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i < a + 1 := Finset.mem_range.mp hi
    rw [show a - (a - i) = i by omega]
  rw [hsum_g] at hder
  have hsum_terms := d9e_sum_P_terms (α := RatFunc Fq) a N hNge2 P
    (fun j => CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) j c)
  change (∑ b ∈ Finset.range (a + 1),
      CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a - b) c *
        (if b = 0 then P else if b = 1 then -1 else if b = N then 1 else 0)) = _ at hder
  rw [hsum_terms] at hder
  -- rewrite the RHS by the Frobenius Hasse-derivative formula
  obtain ⟨m, hm⟩ := d9e_Q_pow_eq_charPow (Fq := Fq) r 1
  have hQp : Q = ringChar Fq ^ m := by simpa [Q] using hm
  have hp : Nat.Prime (ringChar Fq) := by
    rcases CharP.char_is_prime_or_zero Fq (ringChar Fq) with h | h
    · exact h
    · exact absurd h (CharP.char_ne_zero_of_finite Fq (ringChar Fq))
  haveI : Fact (ringChar Fq).Prime := ⟨hp⟩
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  have hR : CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a
      ((d9e_c (Fq := Fq) r (M - 1)) ^ Q) =
      if Q ∣ a then
        (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a / Q)
          (d9e_c (Fq := Fq) r (M - 1))) ^ Q
      else 0 := by
    rw [hQp]
    have h := CarlitzAxSchanuelB.hasseDerivRat_frobenius_pow (Fq := Fq)
      (ringChar Fq) m a (d9e_c (Fq := Fq) r (M - 1))
    rw [h]
  rw [hR] at hder
  -- apply the evaluation at theta
  have heval := congrArg (algebraMap (RatFunc Fq) K) hder
  have hPeval : algebraMap (RatFunc Fq) K P = theta Fq K ^ N - theta Fq K := by
    dsimp [P]
    have hX : algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X : Polynomial Fq) =
        RatFunc.X := RatFunc.algebraMap_X
    rw [map_sub]
    have hpow : algebraMap (Polynomial Fq) (RatFunc Fq)
        ((Polynomial.X : Polynomial Fq) ^ N) = (RatFunc.X : RatFunc Fq) ^ N := by
      rw [map_pow, hX]
    rw [hpow, hX, map_sub, map_pow]
    rfl
  have hmap1 : algebraMap (RatFunc Fq) K
      (if a = 0 then (0 : RatFunc Fq) else
        CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a - 1) c) =
      if a = 0 then (0 : K) else
        algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a - 1) c) := by
    split_ifs <;> simp
  have hmap2 : algebraMap (RatFunc Fq) K
      (if N ≤ a then
        CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a - N) c else 0) =
      if N ≤ a then
        algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a - N) c) else 0 := by
    split_ifs <;> simp
  have hRmap : algebraMap (RatFunc Fq) K
      (if Q ∣ a then
        (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (a / Q)
          (d9e_c (Fq := Fq) r (M - 1))) ^ Q else 0) =
      d9e_d (Fq := Fq) (K := K) r M a := by
    unfold d9e_d
    dsimp [Q]
    split_ifs <;> simp [map_pow]
  rw [map_add, map_sub, map_mul, hPeval, hmap1, hmap2, hRmap] at heval
  dsimp [c] at heval
  dsimp [N] at heval ⊢
  linear_combination heval

/-- D9-E helper: the `t`-power-series coefficient `h_{n,M}(t)` (the `u^{q^{rM}}` coefficient of
`H_n(t)`) given explicitly by expanding `c_{M-1}(θ^Q + w^Q)/(θ^{Q^M} + w^{Q^M} - t)` in `w`. -/
noncomputable def d9e_h (r : ℕ) (hr : 0 < r) (n M : ℕ) : PowerSeries K :=
  if M = 0 then 0
  else if Fintype.card Fq ^ r ∣ n then
    let Q : ℕ := Fintype.card Fq ^ r
    let m : ℕ := n / Q
    let D : ℕ := Q ^ (M - 1)
    let g : PowerSeries K := PowerSeries.C (theta Fq K ^ (Q ^ M)) - PowerSeries.X
    ∑ j ∈ Finset.range (m / D + 1),
      PowerSeries.C (((-1 : K) ^ j) *
        ((algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (m - j * D)
            (d9e_c (Fq := Fq) r (M - 1)))) ^ Q)) *
        (g⁻¹) ^ (j + 1)
  else 0

/-- D9-E1 auxiliary: the `θ`-evaluated Hasse derivative of the inverse power
`((C (θ^N) - X)⁻¹)^(j+1)` for `N = q^{rM} ≥ 2` is the Taylor coefficient of
`(θ^N - t)^(-(j+1))` at `θ`. -/
private lemma d9e_L_inv_pow (r M j k : ℕ) (hr : 0 < r) (hM : 1 ≤ M) :
    Summable (fun b : ℕ => PowerSeries.coeff b
        (hasseT k (((PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) -
          PowerSeries.X)⁻¹) ^ (j + 1))) * theta Fq K ^ b) ∧
    ∑' b : ℕ, PowerSeries.coeff b
        (hasseT k (((PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) -
          PowerSeries.X)⁻¹) ^ (j + 1))) * theta Fq K ^ b =
      (Nat.choose (j + k) j : K) *
        ((theta Fq K ^ ((Fintype.card Fq ^ r) ^ M) - theta Fq K) ^ (j + k + 1))⁻¹ := by
  classical
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
  let N : ℕ := (Fintype.card Fq ^ r) ^ M
  let c : K := theta Fq K ^ N
  let u : K := c⁻¹
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := lt_trans zero_lt_one hq1
  have hθpos : 0 < ‖theta Fq K‖ := by rw [CinfField.norm_theta]; exact hqpos
  have hθne : theta Fq K ≠ 0 := norm_pos_iff.mp hθpos
  have hQ2 : 2 ≤ Fintype.card Fq ^ r := by
    have hq2 : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
    exact le_trans hq2 (Nat.le_self_pow hr.ne' _)
  have hN2 : 2 ≤ N := by
    have h := Nat.pow_le_pow_right (by omega : 0 < Fintype.card Fq ^ r) hM
    calc 2 ≤ Fintype.card Fq ^ r := hQ2
      _ = (Fintype.card Fq ^ r) ^ 1 := (pow_one _).symm
      _ ≤ N := h
  have hNpos : 0 < N := by omega
  have hcne : c ≠ 0 := pow_ne_zero _ hθne
  have hc_norm : ‖c‖ = (Fintype.card Fq : ℝ) ^ N := by
    rw [norm_pow, CinfField.norm_theta]
  have hθ_lt_c : ‖theta Fq K‖ < ‖c‖ := by
    rw [hc_norm, CinfField.norm_theta]
    calc (Fintype.card Fq : ℝ) = (Fintype.card Fq : ℝ) ^ 1 := (pow_one _).symm
      _ < (Fintype.card Fq : ℝ) ^ N := pow_lt_pow_right₀ hq1 (by omega)
  have hcθ_ne : c - theta Fq K ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have hnorm := congrArg norm h
    linarith
  -- Expression of the inverse power via `rescale` and `invOneSubPow`.
  have hstep : PowerSeries.C c - PowerSeries.X =
      PowerSeries.C c * PowerSeries.rescale u (1 - PowerSeries.X) := by
    have hcu : c * u = 1 := mul_inv_cancel₀ hcne
    calc
      PowerSeries.C c - PowerSeries.X =
          PowerSeries.C c * (1 - PowerSeries.C u * PowerSeries.X) := by
        rw [mul_sub, mul_one, ← mul_assoc, ← map_mul (PowerSeries.C : K →+* PowerSeries K),
          hcu, map_one, one_mul]
      _ = PowerSeries.C c * PowerSeries.rescale u (1 - PowerSeries.X) := by
        rw [map_sub, map_one, PowerSeries.rescale_X]
  have hval : (PowerSeries.invOneSubPow K (j + 1)).val * (1 - PowerSeries.X) ^ (j + 1) = 1 := by
    have h := (PowerSeries.invOneSubPow K (j + 1)).val_inv
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
    exact h
  have hconst : PowerSeries.constantCoeff
      ((PowerSeries.C c - PowerSeries.X) ^ (j + 1)) ≠ 0 := by
    rw [map_pow]
    have hcc : PowerSeries.constantCoeff (PowerSeries.C c - PowerSeries.X) = c := by simp
    rw [hcc]
    exact pow_ne_zero _ hcne
  have hinvpow : ((PowerSeries.C c - PowerSeries.X)⁻¹) ^ (j + 1) =
      PowerSeries.C (u ^ (j + 1)) *
        PowerSeries.rescale u (PowerSeries.invOneSubPow K (j + 1)).val := by
    rw [PowerSeries.inv_pow, PowerSeries.inv_eq_iff_mul_eq_one hconst]
    rw [hstep, mul_pow]
    have hC : (PowerSeries.C c : PowerSeries K) ^ (j + 1) =
        PowerSeries.C (c ^ (j + 1)) := by
      rw [← map_pow]
    have hres : (PowerSeries.rescale u (1 - PowerSeries.X)) ^ (j + 1) =
        PowerSeries.rescale u ((1 - PowerSeries.X) ^ (j + 1)) := by
      rw [← map_pow]
    rw [hC, hres]
    have hrearr :
        PowerSeries.C (u ^ (j + 1)) *
            PowerSeries.rescale u (PowerSeries.invOneSubPow K (j + 1)).val *
            (PowerSeries.C (c ^ (j + 1)) *
              PowerSeries.rescale u ((1 - PowerSeries.X) ^ (j + 1))) =
          (PowerSeries.C (u ^ (j + 1)) * PowerSeries.C (c ^ (j + 1))) *
            (PowerSeries.rescale u (PowerSeries.invOneSubPow K (j + 1)).val *
              PowerSeries.rescale u ((1 - PowerSeries.X) ^ (j + 1))) := by ring
    rw [hrearr]
    rw [← map_mul (PowerSeries.C : K →+* PowerSeries K),
      ← map_mul (PowerSeries.rescale u)]
    rw [hval, map_one]
    have hu1 : u ^ (j + 1) * c ^ (j + 1) = 1 := by
      rw [← mul_pow, mul_comm u c, mul_inv_cancel₀ hcne, one_pow]
    rw [hu1, map_one, one_mul]
  -- coefficient formula
  have hcoeff : ∀ m : ℕ,
      PowerSeries.coeff m (((PowerSeries.C c - PowerSeries.X)⁻¹) ^ (j + 1)) =
        ((Nat.choose (j + m) j : ℕ) : K) * (c⁻¹) ^ (j + 1 + m) := by
    intro m
    rw [hinvpow]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose (S := K) (d := j)]
    simp only [PowerSeries.coeff_mk]
    rw [← mul_assoc, ← pow_add]
    ring
  set r0 : K := theta Fq K * c⁻¹ with hr0
  have hr0_norm : ‖r0‖ < 1 := by
    rw [hr0, norm_mul, norm_inv, hc_norm, CinfField.norm_theta, ← div_eq_mul_inv]
    refine (div_lt_one (pow_pos hqpos N)).mpr ?_
    calc (Fintype.card Fq : ℝ) = (Fintype.card Fq : ℝ) ^ 1 := (pow_one _).symm
      _ < (Fintype.card Fq : ℝ) ^ N := pow_lt_pow_right₀ hq1 (by omega)
  have hchoose : ∀ b : ℕ, (b + k).choose k * (j + (b + k)).choose j =
      (j + k).choose j * (b + (j + k)).choose (j + k) := by
    intro b
    have h1 := Nat.choose_mul (n := b + k + j) (k := j + k) (s := j) (by omega)
    have hsub : (b + k + j) - j = b + k := by omega
    have hsub2 : (j + k) - j = k := by omega
    rw [hsub, hsub2] at h1
    have hleft : (b + k).choose k * (j + (b + k)).choose j =
        (b + k).choose k * (b + k + j).choose j := by
      rw [show j + (b + k) = b + k + j by omega]
    rw [hleft]
    calc (b + k).choose k * (b + k + j).choose j
        = (b + k + j).choose j * (b + k).choose k := Nat.mul_comm _ _
      _ = (b + k + j).choose (j + k) * (j + k).choose j := h1.symm
      _ = (j + k).choose j * (b + (j + k)).choose (j + k) := by
          rw [Nat.mul_comm]
          congr 2
          omega
  have hterm : ∀ b : ℕ,
      PowerSeries.coeff b
          (hasseT k (((PowerSeries.C c - PowerSeries.X)⁻¹) ^ (j + 1))) * theta Fq K ^ b =
        ((Nat.choose (j + k) j : ℕ) : K) * (c⁻¹) ^ (j + k + 1) *
          (((Nat.choose (b + (j + k)) (j + k) : ℕ) : K) * r0 ^ b) := by
    intro b
    rw [coeff_hasseT, hcoeff (b + k)]
    have hpow : (c⁻¹) ^ (j + 1 + (b + k)) * theta Fq K ^ b =
        (c⁻¹) ^ (j + k + 1) * (theta Fq K * c⁻¹) ^ b := by
      rw [mul_pow]
      rw [show j + 1 + (b + k) = (j + k + 1) + b by omega, pow_add]
      ring
    have hcast : (((b + k).choose k : ℕ) : K) *
        (((j + (b + k)).choose j : ℕ) : K) =
        (((j + k).choose j : ℕ) : K) *
          (((b + (j + k)).choose (j + k) : ℕ) : K) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hchoose b]
    have hθc : theta Fq K * c⁻¹ = r0 := rfl
    calc
      (((b + k).choose k : K) *
          (((j + (b + k)).choose j : K) * (c⁻¹) ^ (j + 1 + (b + k)))) *
          theta Fq K ^ b
          = (((b + k).choose k : K) * ((j + (b + k)).choose j : K)) *
              ((c⁻¹) ^ (j + 1 + (b + k)) * theta Fq K ^ b) := by ring
      _ = (((j + k).choose j : K) * ((b + (j + k)).choose (j + k) : K)) *
              ((c⁻¹) ^ (j + k + 1) * r0 ^ b) := by
            rw [hcast, hpow, hθc]
      _ = ((Nat.choose (j + k) j : ℕ) : K) * (c⁻¹) ^ (j + k + 1) *
            (((Nat.choose (b + (j + k)) (j + k) : ℕ) : K) * r0 ^ b) := by ring
  have hgeom : HasSum (fun b : ℕ =>
      (((Nat.choose (b + (j + k)) (j + k) : ℕ) : K) * r0 ^ b))
      (1 / (1 - r0) ^ (j + k + 1)) :=
    hasSum_choose_mul_geometric_of_norm_lt_one (j + k) hr0_norm
  have hsumm : Summable (fun b : ℕ => PowerSeries.coeff b
      (hasseT k (((PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) -
        PowerSeries.X)⁻¹) ^ (j + 1))) * theta Fq K ^ b) := by
    rw [summable_congr hterm]
    exact hgeom.summable.mul_left _
  refine ⟨hsumm, ?_⟩
  rw [tsum_congr hterm, tsum_mul_left, hgeom.tsum_eq]
  have hr_eq : 1 - r0 = (c - theta Fq K) * c⁻¹ := by
    rw [hr0, sub_mul, show (1 : K) = c * c⁻¹ from (mul_inv_cancel₀ hcne).symm]
  have hpow1r : (1 - r0) ^ (j + k + 1) = (c - theta Fq K) ^ (j + k + 1) *
      (c⁻¹) ^ (j + k + 1) := by
    rw [hr_eq, mul_pow]
  have hAne : (c⁻¹) ^ (j + k + 1) ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero hcne)
  have hmulA : (c⁻¹) ^ (j + k + 1) * (1 / (1 - r0) ^ (j + k + 1)) =
      ((c - theta Fq K) ^ (j + k + 1))⁻¹ := by
    rw [one_div, hpow1r, mul_inv_rev]
    calc (c⁻¹) ^ (j + k + 1) *
          (((c⁻¹) ^ (j + k + 1))⁻¹ * ((c - theta Fq K) ^ (j + k + 1))⁻¹)
        = ((c⁻¹) ^ (j + k + 1) * ((c⁻¹) ^ (j + k + 1))⁻¹) *
            ((c - theta Fq K) ^ (j + k + 1))⁻¹ := by ring
      _ = ((c - theta Fq K) ^ (j + k + 1))⁻¹ := by
          rw [mul_inv_cancel₀ hAne, one_mul]
  change ((Nat.choose (j + k) j : K) * (c⁻¹) ^ (j + k + 1)) *
      (1 / (1 - r0) ^ (j + k + 1)) =
    (Nat.choose (j + k) j : K) * ((c - theta Fq K) ^ (j + k + 1))⁻¹
  rw [mul_assoc, hmulA]

/-- D9-E helper: evaluated Hasse derivative at `θ`. -/
private noncomputable def d9e_L (f : PowerSeries K) (k : ℕ) : K :=
  ∑' b : ℕ, PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b

private lemma d9e_hasseT_zero (f : PowerSeries K) : hasseT 0 f = f := by
  ext b
  simp [coeff_hasseT]

private lemma d9e_hasseT_add (k : ℕ) (f g : PowerSeries K) :
    hasseT k (f + g) = hasseT k f + hasseT k g := by
  ext b
  simp only [coeff_hasseT, map_add, mul_add]

private lemma d9e_hasseT_C_mul (a : K) (k : ℕ) (f : PowerSeries K) :
    hasseT k (PowerSeries.C a * f) = PowerSeries.C a * hasseT k f := by
  ext b
  simp only [coeff_hasseT, PowerSeries.coeff_C_mul]
  ring

private lemma d9e_L_add (k : ℕ) (f g : PowerSeries K)
    (hf : Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b))
    (hg : Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k g) * theta Fq K ^ b)) :
    d9e_L (Fq := Fq) (K := K) (f + g) k =
      d9e_L (Fq := Fq) (K := K) f k + d9e_L (Fq := Fq) (K := K) g k := by
  unfold d9e_L
  have hsplit : (fun b : ℕ => PowerSeries.coeff b (hasseT k (f + g)) * theta Fq K ^ b) =
      fun b : ℕ => PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b +
        PowerSeries.coeff b (hasseT k g) * theta Fq K ^ b := by
    funext b
    rw [d9e_hasseT_add, map_add, add_mul]
  rw [hsplit, Summable.tsum_add hf hg]

private lemma d9e_summable_C_mul (a : K) (k : ℕ) (f : PowerSeries K)
    (hf : Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b)) :
    Summable (fun b : ℕ => PowerSeries.coeff b
      (hasseT k (PowerSeries.C a * f)) * theta Fq K ^ b) := by
  have hfun : (fun b : ℕ => PowerSeries.coeff b
      (hasseT k (PowerSeries.C a * f)) * theta Fq K ^ b) =
      fun b : ℕ => a * (PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b) := by
    funext b
    rw [d9e_hasseT_C_mul, PowerSeries.coeff_C_mul]
    ring
  rw [hfun]
  exact hf.mul_left a

private lemma d9e_L_C_mul (a : K) (k : ℕ) (f : PowerSeries K)
    (hf : Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b)) :
    d9e_L (Fq := Fq) (K := K) (PowerSeries.C a * f) k =
      a * d9e_L (Fq := Fq) (K := K) f k := by
  unfold d9e_L
  have hfun : (fun b : ℕ => PowerSeries.coeff b
      (hasseT k (PowerSeries.C a * f)) * theta Fq K ^ b) =
      fun b : ℕ => a * (PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b) := by
    funext b
    rw [d9e_hasseT_C_mul, PowerSeries.coeff_C_mul]
    ring
  rw [hfun, tsum_mul_left]

private lemma d9e_hasseT_X (i : ℕ) :
    hasseT i (PowerSeries.X : PowerSeries K) =
      if i = 0 then PowerSeries.X else if i = 1 then 1 else 0 := by
  ext b
  rw [coeff_hasseT]
  by_cases h0 : i = 0
  · subst i
    simp [PowerSeries.coeff_X]
  · by_cases h1 : i = 1
    · subst i
      by_cases hb : b = 0
      · subst b; simp [PowerSeries.coeff_X]
      · have hb1 : b + 1 ≠ 1 := by omega
        simp [PowerSeries.coeff_X, hb, hb1]
    · have hb1 : b + i ≠ 1 := by omega
      simp [PowerSeries.coeff_X, h0, h1, hb1]

private lemma d9e_summable_X_hasseT (k : ℕ) (g : PowerSeries K)
    (hg : Summable (fun b : ℕ => PowerSeries.coeff b g * theta Fq K ^ b)) :
    Summable (fun b : ℕ => PowerSeries.coeff b
      (PowerSeries.X * g) * theta Fq K ^ b) := by
  let f : ℕ → K := fun b => PowerSeries.coeff b (PowerSeries.X * g) * theta Fq K ^ b
  have hf : (fun b : ℕ => f (b + 1)) =
      fun b : ℕ => theta Fq K * (PowerSeries.coeff b g * theta Fq K ^ b) := by
    funext b
    dsimp [f]
    rw [PowerSeries.coeff_succ_X_mul]
    ring
  have hshift : Summable (fun b : ℕ => f (b + 1)) := by
    rw [hf]
    exact hg.mul_left (theta Fq K)
  exact (summable_nat_add_iff 1).mp (by simpa [f] using hshift)

private lemma d9e_L_X_of (k : ℕ) (g : PowerSeries K)
    (hg : Summable (fun b : ℕ => PowerSeries.coeff b g * theta Fq K ^ b)) :
    ∑' b : ℕ, PowerSeries.coeff b (PowerSeries.X * g) * theta Fq K ^ b =
      theta Fq K * ∑' b : ℕ, PowerSeries.coeff b g * theta Fq K ^ b := by
  have hsum := d9e_summable_X_hasseT (K := K) k g hg
  rw [hsum.tsum_eq_zero_add]
  have hzero : PowerSeries.coeff 0 (PowerSeries.X * g) * theta Fq K ^ 0 = 0 := by
    simp [PowerSeries.coeff_zero_X_mul]
  rw [hzero, zero_add]
  have hterm : ∀ b : ℕ, PowerSeries.coeff (b + 1) (PowerSeries.X * g) *
      theta Fq K ^ (b + 1) =
      theta Fq K * (PowerSeries.coeff b g * theta Fq K ^ b) := by
    intro b
    rw [PowerSeries.coeff_succ_X_mul]
    ring
  rw [tsum_congr hterm, tsum_mul_left]

private lemma d9e_hasseT_X_mul (k : ℕ) (f : PowerSeries K) :
    hasseT k (PowerSeries.X * f) =
      PowerSeries.X * hasseT k f + (if k = 0 then 0 else hasseT (k - 1) f) := by
  cases k with
  | zero =>
    rw [d9e_hasseT_zero, d9e_hasseT_zero]
    simp [hasseT_mul, d9e_hasseT_zero, d9e_hasseT_X]
  | succ k =>
    rw [hasseT_mul]
    have hsum := Finset.sum_range_succ'
      (fun i => hasseT i (PowerSeries.X : PowerSeries K) * hasseT (k + 1 - i) f) (k + 1)
    rw [hsum]
    have h0 : hasseT 0 (PowerSeries.X : PowerSeries K) * hasseT (k + 1 - 0) f =
        PowerSeries.X * hasseT (k + 1) f := by
      rw [d9e_hasseT_X, if_pos rfl]
      simp
    have hrest : ∑ i ∈ Finset.range (k + 1),
        hasseT (i + 1) (PowerSeries.X : PowerSeries K) * hasseT (k + 1 - (i + 1)) f =
        hasseT k f := by
      rw [Finset.sum_eq_single 0]
      · rw [zero_add, d9e_hasseT_X, if_neg one_ne_zero, if_pos rfl]
        have hsub : k + 1 - (0 + 1) = k := by omega
        rw [hsub]
        simp
      · intro i _ hi
        have hpos : 1 ≤ i := Nat.pos_of_ne_zero hi
        rw [d9e_hasseT_X, if_neg (by omega), if_neg (by omega)]
        simp
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot
    rw [h0, hrest]
    exact add_comm _ _

private lemma d9e_L_X_mul (k : ℕ) (f : PowerSeries K)
    (hf : Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b))
    (hprev : Summable (fun b : ℕ => PowerSeries.coeff b
      (hasseT (k - 1) f) * theta Fq K ^ b)) :
    d9e_L (Fq := Fq) (K := K) (PowerSeries.X * f) k =
      theta Fq K * d9e_L (Fq := Fq) (K := K) f k +
        if k = 0 then 0 else d9e_L (Fq := Fq) (K := K) f (k - 1) := by
  unfold d9e_L
  by_cases hk : k = 0
  · subst k
    have hzero : hasseT 0 (PowerSeries.X * f) = PowerSeries.X * hasseT 0 f := by
      rw [d9e_hasseT_X_mul]
      simp [d9e_hasseT_zero]
    rw [hzero, if_pos rfl, add_zero]
    exact d9e_L_X_of 0 (hasseT 0 f) hf
  · have hk' : hasseT k (PowerSeries.X * f) =
        PowerSeries.X * hasseT k f + hasseT (k - 1) f := by
      rw [d9e_hasseT_X_mul, if_neg hk]
    have hprev' : Summable (fun b : ℕ => PowerSeries.coeff b
        (hasseT (k - 1) f) * theta Fq K ^ b) := hprev
    have hsum1 := d9e_summable_X_hasseT (K := K) k (hasseT k f) hf
    have hsplit : (fun b : ℕ => PowerSeries.coeff b
        (hasseT k (PowerSeries.X * f)) * theta Fq K ^ b) =
        fun b : ℕ => PowerSeries.coeff b (PowerSeries.X * hasseT k f) * theta Fq K ^ b +
          PowerSeries.coeff b (hasseT (k - 1) f) * theta Fq K ^ b := by
      funext b
      rw [hk', map_add, add_mul]
    rw [hsplit, Summable.tsum_add hsum1 hprev', d9e_L_X_of k (hasseT k f) hf]
    rw [if_neg hk]

private lemma d9e_hasseT_sub (k : ℕ) (f g : PowerSeries K) :
    hasseT k (f - g) = hasseT k f - hasseT k g := by
  ext b
  simp only [coeff_hasseT, map_sub, mul_sub]

private lemma d9e_L_sub (k : ℕ) (f g : PowerSeries K)
    (hf : Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b))
    (hg : Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k g) * theta Fq K ^ b)) :
    d9e_L (Fq := Fq) (K := K) (f - g) k =
      d9e_L (Fq := Fq) (K := K) f k - d9e_L (Fq := Fq) (K := K) g k := by
  unfold d9e_L
  have hsplit : (fun b : ℕ => PowerSeries.coeff b (hasseT k (f - g)) * theta Fq K ^ b) =
      fun b : ℕ => PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b -
        PowerSeries.coeff b (hasseT k g) * theta Fq K ^ b := by
    funext b
    rw [d9e_hasseT_sub, map_sub, sub_mul]
  rw [hsplit, Summable.tsum_sub hf hg]

private lemma d9e_L_const (a : K) (k : ℕ) :
    d9e_L (Fq := Fq) (K := K) (PowerSeries.C a) k = if k = 0 then a else 0 := by
  unfold d9e_L
  by_cases hk : k = 0
  · subst k
    have hterm : ∀ b : ℕ, PowerSeries.coeff b (hasseT 0 (PowerSeries.C a)) * theta Fq K ^ b =
        if b = 0 then a else 0 := by
      intro b
      rw [coeff_hasseT, PowerSeries.coeff_C]
      by_cases hb : b = 0 <;> simp [hb]
    have htsum_h : (∑' b : ℕ, (if b = 0 then a else (0 : K))) = a := by
      rw [tsum_eq_single 0]
      · simp
      · intro b hb
        simp [hb]
    rw [tsum_congr hterm, htsum_h]
    simp
  · have hzero : hasseT k (PowerSeries.C a) = 0 := by
      ext b
      have hne : b + k ≠ 0 := by omega
      rw [coeff_hasseT, PowerSeries.coeff_C, if_neg hne, mul_zero]
      rfl
    rw [hzero, if_neg hk]
    simp

private lemma d9e_hasseT_sum {ι : Type*} (k : ℕ) (s : Finset ι)
    (f : ι → PowerSeries K) :
    hasseT k (∑ i ∈ s, f i) = ∑ i ∈ s, hasseT k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext b
    simp [coeff_hasseT]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, d9e_hasseT_add, ih]

private lemma d9e_summable_finset_sum {ι : Type*} (k : ℕ) (s : Finset ι)
    (f : ι → PowerSeries K)
    (hf : ∀ i ∈ s, Summable (fun b : ℕ => PowerSeries.coeff b
      (hasseT k (f i)) * theta Fq K ^ b)) :
    Summable (fun b : ℕ => PowerSeries.coeff b
      (hasseT k (∑ i ∈ s, f i)) * theta Fq K ^ b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : hasseT k (∑ i ∈ (∅ : Finset ι), f i) = 0 := by
      rw [Finset.sum_empty]
      ext b
      simp [coeff_hasseT]
    rw [hzero]
    simpa using (summable_zero : Summable (fun _ : ℕ => (0 : K)))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, d9e_hasseT_add]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun b : ℕ => PowerSeries.coeff b
        (hasseT k (f a) + hasseT k (∑ i ∈ s, f i)) * theta Fq K ^ b) =
        fun b : ℕ => PowerSeries.coeff b (hasseT k (f a)) * theta Fq K ^ b +
          PowerSeries.coeff b (hasseT k (∑ i ∈ s, f i)) * theta Fq K ^ b := by
      funext b
      rw [map_add, add_mul]
    rw [hsum]
    exact hfa.add hfs

private lemma d9e_L_finset_sum {ι : Type*} (k : ℕ) (s : Finset ι)
    (f : ι → PowerSeries K)
    (hf : ∀ i ∈ s, Summable (fun b : ℕ => PowerSeries.coeff b
      (hasseT k (f i)) * theta Fq K ^ b)) :
    d9e_L (Fq := Fq) (K := K) (∑ i ∈ s, f i) k =
      ∑ i ∈ s, d9e_L (Fq := Fq) (K := K) (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold d9e_L
    have hzero : hasseT k (0 : PowerSeries K) = 0 := by ext b; simp [coeff_hasseT]
    rw [hzero]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := d9e_summable_finset_sum (Fq := Fq) (K := K) k s f
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [d9e_L_add k _ _ hfa hfs]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma d9e_d_sub (r : ℕ) (M n j : ℕ) (hM : 1 ≤ M) (hQn : Fintype.card Fq ^ r ∣ n)
    (hj : j * (Fintype.card Fq ^ r) ^ (M - 1) ≤ n / (Fintype.card Fq ^ r)) :
    d9e_d (Fq := Fq) (K := K) r M (n - j * (Fintype.card Fq ^ r) ^ M) =
      (algebraMap (RatFunc Fq) K
        (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
          (n / (Fintype.card Fq ^ r) - j * (Fintype.card Fq ^ r) ^ (M - 1))
          (d9e_c (Fq := Fq) r (M - 1)))) ^ (Fintype.card Fq ^ r) := by
  set Q : ℕ := Fintype.card Fq ^ r with hQ
  set D : ℕ := Q ^ (M - 1) with hD
  have hQpos : 0 < Q := pow_pos Fintype.card_pos r
  have hpowM : Q ^ M = Q * D := by
    have hM' : M = (M - 1) + 1 := by omega
    rw [hM', pow_succ']
  have hmul : Q * (n / Q) = n := by
    simpa [hQ] using Nat.mul_div_cancel' hQn
  have hsub : n - j * Q ^ M = Q * (n / Q - j * D) := by
    rw [hpowM]
    have hj' : j * (Q * D) = Q * (j * D) := by ac_rfl
    rw [hj']
    conv_lhs => rw [← hmul]
    rw [← Nat.mul_sub_left_distrib]
  have hdvd : Q ∣ n - j * Q ^ M := by
    rw [hsub]
    exact dvd_mul_right Q _
  unfold d9e_d
  rw [if_pos hdvd]
  have hdiv : (n - j * Q ^ M) / Q = n / Q - j * D := by
    rw [hsub, Nat.mul_div_cancel_left _ hQpos]
  rw [hdiv]

private lemma d9e_h_zero_of_not_dvd (r : ℕ) (hr : 0 < r) (n M : ℕ)
    (hndvd : ¬ Fintype.card Fq ^ r ∣ n) :
    d9e_h (Fq := Fq) (K := K) r hr n M = 0 := by
  unfold d9e_h
  by_cases hM : M = 0
  · simp [hM]
  · simp [hM, hndvd]

private lemma d9e_telescope (g : PowerSeries K) (s : ℕ → K) (K : ℕ)
    (hg : g * g⁻¹ = 1) :
    g * (∑ j ∈ Finset.range (K + 1), PowerSeries.C (s j) * (g⁻¹) ^ (j + 1)) -
      (∑ j ∈ Finset.range K, PowerSeries.C (s (j + 1)) * (g⁻¹) ^ (j + 1)) =
      PowerSeries.C (s 0) := by
  rw [Finset.mul_sum]
  have hterm : ∀ j : ℕ, g * (PowerSeries.C (s j) * (g⁻¹) ^ (j + 1)) =
      PowerSeries.C (s j) * (g⁻¹) ^ j := by
    intro j
    have hpow : (g⁻¹) ^ (j + 1) = g⁻¹ * (g⁻¹) ^ j := by rw [pow_succ']
    calc g * (PowerSeries.C (s j) * ((g⁻¹) ^ (j + 1)))
        = (g * g⁻¹) * (PowerSeries.C (s j) * (g⁻¹) ^ j) := by
          rw [hpow]; ring
      _ = PowerSeries.C (s j) * (g⁻¹) ^ j := by rw [hg, one_mul]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  rw [Finset.sum_range_succ' (fun j => PowerSeries.C (s j) * (g⁻¹) ^ j) K]
  simp

private lemma d9e_h_eq_sum (r : ℕ) (hr : 0 < r) (M m : ℕ) (hM : 1 ≤ M) :
    d9e_h (Fq := Fq) (K := K) r hr (Fintype.card Fq ^ r * m) M =
      ∑ j ∈ Finset.range (m / (Fintype.card Fq ^ r) ^ (M - 1) + 1),
        PowerSeries.C (((-1 : K) ^ j) *
          ((algebraMap (RatFunc Fq) K
            (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
              (m - j * (Fintype.card Fq ^ r) ^ (M - 1))
              (d9e_c (Fq := Fq) r (M - 1)))) ^ (Fintype.card Fq ^ r))) *
        (((PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) -
            PowerSeries.X)⁻¹) ^ (j + 1)) := by
  have hM0 : M ≠ 0 := by omega
  have hdvd : Fintype.card Fq ^ r ∣ Fintype.card Fq ^ r * m :=
    dvd_mul_right _ _
  have hdiv : (Fintype.card Fq ^ r * m) / (Fintype.card Fq ^ r) = m := by
    rw [Nat.mul_div_cancel_left _ (pow_pos Fintype.card_pos r)]
  unfold d9e_h
  rw [if_neg hM0, if_pos hdvd]
  simp only [hdiv]

private lemma d9e_h_den (r : ℕ) (hr : 0 < r) (M n : ℕ) (hM : 1 ≤ M) :
    (PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) - PowerSeries.X) *
        d9e_h (Fq := Fq) (K := K) r hr n M +
      (if ((Fintype.card Fq ^ r) ^ M) ≤ n then
        d9e_h (Fq := Fq) (K := K) r hr (n - (Fintype.card Fq ^ r) ^ M) M else 0) =
    PowerSeries.C (d9e_d (Fq := Fq) (K := K) r M n) := by
  classical
  let Q : ℕ := Fintype.card Fq ^ r
  let D : ℕ := Q ^ (M - 1)
  let g : PowerSeries K := PowerSeries.C (theta Fq K ^ (Q ^ M)) - PowerSeries.X
  have hQpos : 0 < Q := pow_pos Fintype.card_pos r
  have hDpos : 0 < D := by
    dsimp [D, Q]
    have hqpos : 0 < Fintype.card Fq ^ r :=
      pow_pos (Fintype.card_pos (α := Fq)) r
    exact pow_pos hqpos (M - 1)
  have hpowM : Q ^ M = Q * D := by
    have hM' : M = (M - 1) + 1 := by omega
    rw [hM', pow_succ']
  have hginv : g * g⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    have hcc : PowerSeries.constantCoeff g = theta Fq K ^ (Q ^ M) := by
      simp [g]
    rw [hcc]
    exact pow_ne_zero _ (by
      intro h0
      have hn := CinfField.norm_theta (Fq := Fq) (K := K)
      rw [h0, norm_zero] at hn
      have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
        exact_mod_cast Fintype.card_pos
      linarith)
  by_cases hQn : Q ∣ n
  · obtain ⟨m, hm⟩ := hQn
    subst n
    have hdiv : (Q * m) / Q = m := Nat.mul_div_cancel_left m hQpos
    have hQpowdvd : Q ∣ Q ^ M := by
      refine ⟨D, ?_⟩
      rw [hpowM]
    have hDle : (Q ^ M ≤ Q * m) ↔ D ≤ m := by
      constructor
      · intro h
        have := Nat.le_of_mul_le_mul_left (by simpa [hpowM] using h) hQpos
        exact this
      · intro h
        calc Q ^ M = Q * D := hpowM
          _ ≤ Q * m := Nat.mul_le_mul_left Q h
    have hs0 : d9e_d (Fq := Fq) (K := K) r M (Q * m) =
        (algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) m
            (d9e_c (Fq := Fq) r (M - 1)))) ^ Q := by
      unfold d9e_d
      rw [if_pos (dvd_mul_right Q m), hdiv]
    -- sequence `s` of coefficients
    let s : ℕ → K := fun j => ((-1 : K) ^ j) *
      ((algebraMap (RatFunc Fq) K
        (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (m - j * D)
          (d9e_c (Fq := Fq) r (M - 1)))) ^ Q)
    have hh : d9e_h (Fq := Fq) (K := K) r hr (Q * m) M =
        ∑ j ∈ Finset.range (m / D + 1),
          PowerSeries.C (s j) * ((g⁻¹) ^ (j + 1)) := by
      have h := d9e_h_eq_sum (Fq := Fq) (K := K) r hr M m hM
      simpa [Q, D, g, s] using h
    have hQpow_ineq : (Q ^ M ≤ Q * m) ↔ (D ≤ m) := hDle
    rw [hh]
    by_cases hDm : D ≤ m
    · have hcond : Q ^ M ≤ Q * m := hQpow_ineq.mpr hDm
      rw [if_pos hcond]
      have hnsub : Q * m - Q ^ M = Q * (m - D) := by
        rw [hpowM]
        rw [← Nat.mul_sub_left_distrib]
      rw [hnsub]
      have hh2 := d9e_h_eq_sum (Fq := Fq) (K := K) r hr M (m - D) hM
      have hh2' : d9e_h (Fq := Fq) (K := K) r hr (Q * (m - D)) M =
          ∑ j ∈ Finset.range ((m - D) / D + 1),
            PowerSeries.C (((-1 : K) ^ j) *
              ((algebraMap (RatFunc Fq) K
                (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
                  ((m - D) - j * D) (d9e_c (Fq := Fq) r (M - 1)))) ^ Q)) *
              ((g⁻¹) ^ (j + 1)) := by
        simpa [Q, D, g] using hh2
      have hK : (m - D) / D + 1 = m / D := by
        conv_rhs => rw [show m = (m - D) + 1 * D by omega]
        rw [Nat.add_mul_div_right _ _ hDpos]
      rw [hh2', hK]
      have hneg : (∑ j ∈ Finset.range (m / D),
            PowerSeries.C (((-1 : K) ^ j) *
              ((algebraMap (RatFunc Fq) K
                (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
                  ((m - D) - j * D) (d9e_c (Fq := Fq) r (M - 1)))) ^ Q)) *
              ((g⁻¹) ^ (j + 1))) =
          -∑ j ∈ Finset.range (m / D),
            PowerSeries.C (s (j + 1)) * ((g⁻¹) ^ (j + 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have harg : (m - D) - j * D = m - (j + 1) * D := by
          rw [show (j + 1) * D = j * D + D by ring]
          omega
        have hs : ((-1 : K) ^ j) *
            ((algebraMap (RatFunc Fq) K
              (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (m - (j + 1) * D)
                (d9e_c (Fq := Fq) r (M - 1)))) ^ Q) =
            - ((-1 : K) ^ (j + 1) *
              ((algebraMap (RatFunc Fq) K
                (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (m - (j + 1) * D)
                  (d9e_c (Fq := Fq) r (M - 1)))) ^ Q)) := by
          rw [show ((-1 : K) ^ (j + 1)) = (-1 : K) ^ j * (-1) by rw [pow_succ]]
          ring
        rw [harg]
        dsimp [s]
        rw [hs, map_neg]
        ring
      rw [hneg]
      -- reassociate and telescope
      have htel := d9e_telescope (K := K) g s (m / D) hginv
      calc g * (∑ j ∈ Finset.range (m / D + 1),
            PowerSeries.C (s j) * ((g⁻¹) ^ (j + 1))) +
            -∑ j ∈ Finset.range (m / D),
              PowerSeries.C (s (j + 1)) * ((g⁻¹) ^ (j + 1))
          = g * (∑ j ∈ Finset.range (m / D + 1),
              PowerSeries.C (s j) * ((g⁻¹) ^ (j + 1))) -
            (∑ j ∈ Finset.range (m / D),
              PowerSeries.C (s (j + 1)) * ((g⁻¹) ^ (j + 1))) := by ring
        _ = PowerSeries.C (s 0) := htel
        _ = PowerSeries.C (d9e_d (Fq := Fq) (K := K) r M (Q * m)) := by
            rw [hs0]; dsimp [s]; simp
    · have hcond : ¬ (Q ^ M ≤ Q * m) := by
        intro h; exact hDm (hQpow_ineq.mp h)
      rw [if_neg hcond]
      have hK0 : m / D = 0 := Nat.div_eq_of_lt (lt_of_not_ge hDm)
      rw [hK0]
      rw [zero_add, Finset.range_one, Finset.sum_singleton]
      have hgs : g * (PowerSeries.C (s 0) * ((g⁻¹) ^ (0 + 1))) =
          PowerSeries.C (s 0) := by
        simp only [zero_add, pow_one]
        calc g * (PowerSeries.C (s 0) * g⁻¹)
            = PowerSeries.C (s 0) * (g * g⁻¹) := by ring
          _ = PowerSeries.C (s 0) := by rw [hginv, mul_one]
      rw [hgs]
      have hd0 : d9e_d (Fq := Fq) (K := K) r M (Q * m) = s 0 := by
        rw [hs0]; dsimp [s]; simp
      rw [hd0]
      simp
  · have hnot : ¬ Fintype.card Fq ^ r ∣ n := hQn
    have hh0 : d9e_h (Fq := Fq) (K := K) r hr n M = 0 :=
      d9e_h_zero_of_not_dvd (Fq := Fq) (K := K) r hr n M hnot
    have hd0 : d9e_d (Fq := Fq) (K := K) r M n = 0 := by
      unfold d9e_d
      rw [if_neg hnot]
    rw [hh0, hd0]
    simp only [mul_zero, map_zero, zero_add]
    have hQpowdvd : Q ∣ Q ^ M := ⟨D, hpowM⟩
    by_cases hle : Q ^ M ≤ n
    · rw [if_pos hle]
      have hnotsub : ¬ Q ∣ n - Q ^ M := by
        intro hd
        apply hnot
        have heq : n = (n - Q ^ M) + Q ^ M := (Nat.sub_add_cancel hle).symm
        rw [heq]
        exact dvd_add hd hQpowdvd
      have hz := d9e_h_zero_of_not_dvd (Fq := Fq) (K := K) r hr (n - Q ^ M) M
        (by simpa [Q] using hnotsub)
      rw [hz]
    · rw [if_neg hle]

private lemma d9e_summable_h (r : ℕ) (hr : 0 < r) (M : ℕ) (hM : 1 ≤ M) (n k : ℕ) :
    Summable (fun b : ℕ => PowerSeries.coeff b
      (hasseT k (d9e_h (Fq := Fq) (K := K) r hr n M)) * theta Fq K ^ b) := by
  classical
  have hM0 : M ≠ 0 := by omega
  by_cases hQn : Fintype.card Fq ^ r ∣ n
  · unfold d9e_h
    rw [if_neg hM0, if_pos hQn]
    set Q : ℕ := Fintype.card Fq ^ r with hQ
    set m : ℕ := n / Q with hm
    set D : ℕ := Q ^ (M - 1) with hD
    let g : PowerSeries K := PowerSeries.C (theta Fq K ^ (Q ^ M)) - PowerSeries.X
    let cand : ℕ → PowerSeries K := fun j =>
      PowerSeries.C (((-1 : K) ^ j) *
        ((algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (m - j * D)
            (d9e_c (Fq := Fq) r (M - 1)))) ^ Q)) * (g⁻¹) ^ (j + 1)
    have hf : ∀ j ∈ Finset.range (m / D + 1),
        Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k (cand j)) * theta Fq K ^ b) := by
      intro j _
      have hinv : Summable (fun b : ℕ => PowerSeries.coeff b
          (hasseT k ((g⁻¹) ^ (j + 1))) * theta Fq K ^ b) := by
        have h := (d9e_L_inv_pow (Fq := Fq) (K := K) r M j k hr hM).1
        have hg : PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) -
            PowerSeries.X = g := rfl
        simpa [g] using h
      exact d9e_summable_C_mul (Fq := Fq) (K := K) _ k _ hinv
    simpa [cand, g] using d9e_summable_finset_sum (Fq := Fq) (K := K) k
      (Finset.range (m / D + 1)) cand hf
  · unfold d9e_h
    rw [if_neg hM0, if_neg hQn]
    have hzero : hasseT k (0 : PowerSeries K) = 0 := by ext b; simp [coeff_hasseT]
    rw [hzero]
    simpa using (summable_zero : Summable (fun _ : ℕ => (0 : K)))

private lemma d9e_summable_X_h (r : ℕ) (hr : 0 < r) (M : ℕ) (hM : 1 ≤ M) (n k : ℕ) :
    Summable (fun b : ℕ => PowerSeries.coeff b
      (hasseT k (PowerSeries.X * d9e_h (Fq := Fq) (K := K) r hr n M)) *
        theta Fq K ^ b) := by
  have hh := d9e_summable_h (Fq := Fq) (K := K) r hr M hM n k
  by_cases hk : k = 0
  · subst k
    have heq : hasseT 0 (PowerSeries.X * d9e_h (Fq := Fq) (K := K) r hr n M) =
        PowerSeries.X * hasseT 0 (d9e_h (Fq := Fq) (K := K) r hr n M) := by
      rw [d9e_hasseT_X_mul]
      simp
    rw [heq]
    exact d9e_summable_X_hasseT 0 _ hh
  · have heq : hasseT k (PowerSeries.X * d9e_h (Fq := Fq) (K := K) r hr n M) =
        PowerSeries.X * hasseT k (d9e_h (Fq := Fq) (K := K) r hr n M) +
          hasseT (k - 1) (d9e_h (Fq := Fq) (K := K) r hr n M) := by
      rw [d9e_hasseT_X_mul, if_neg hk]
    rw [heq]
    have h1 := d9e_summable_X_hasseT 0
      (hasseT k (d9e_h (Fq := Fq) (K := K) r hr n M)) hh
    have h2 := d9e_summable_h (Fq := Fq) (K := K) r hr M hM n (k - 1)
    have hsplit : (fun b : ℕ => PowerSeries.coeff b
        (PowerSeries.X * hasseT k (d9e_h (Fq := Fq) (K := K) r hr n M) +
          hasseT (k - 1) (d9e_h (Fq := Fq) (K := K) r hr n M)) * theta Fq K ^ b) =
        fun b : ℕ => PowerSeries.coeff b
            (PowerSeries.X * hasseT k (d9e_h (Fq := Fq) (K := K) r hr n M)) * theta Fq K ^ b +
          PowerSeries.coeff b
            (hasseT (k - 1) (d9e_h (Fq := Fq) (K := K) r hr n M)) * theta Fq K ^ b := by
      funext b
      rw [map_add, add_mul]
    rw [hsplit]
    exact h1.add h2

private lemma d9e_L_h_rec (r : ℕ) (hr : 0 < r) (M : ℕ) (hM : 1 ≤ M) (n k : ℕ) :
    (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M) - theta Fq K) *
        d9e_L (Fq := Fq) (K := K) (d9e_h (Fq := Fq) (K := K) r hr n M) k -
      (if k = 0 then 0 else
        d9e_L (Fq := Fq) (K := K) (d9e_h (Fq := Fq) (K := K) r hr n M) (k - 1)) +
      (if ((Fintype.card Fq ^ r) ^ M) ≤ n then
        d9e_L (Fq := Fq) (K := K)
          (d9e_h (Fq := Fq) (K := K) r hr (n - (Fintype.card Fq ^ r) ^ M) M) k else 0) =
      if k = 0 then d9e_d (Fq := Fq) (K := K) r M n else 0 := by
  classical
  let c : K := theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)
  let h : PowerSeries K := d9e_h (Fq := Fq) (K := K) r hr n M
  let h' : PowerSeries K :=
    if ((Fintype.card Fq ^ r) ^ M) ≤ n then
      d9e_h (Fq := Fq) (K := K) r hr (n - (Fintype.card Fq ^ r) ^ M) M else 0
  have hden := d9e_h_den (Fq := Fq) (K := K) r hr M n hM
  have hden' : PowerSeries.C c * h - PowerSeries.X * h + h' =
      PowerSeries.C (d9e_d (Fq := Fq) (K := K) r M n) := by
    dsimp [c, h, h']
    rw [← hden]
    ring
  have hsum_h := d9e_summable_h (Fq := Fq) (K := K) r hr M hM n k
  have hsum_hprev := d9e_summable_h (Fq := Fq) (K := K) r hr M hM n (k - 1)
  have hsum_C := d9e_summable_C_mul (Fq := Fq) (K := K) c k h hsum_h
  have hsum_X := d9e_summable_X_h (Fq := Fq) (K := K) r hr M hM n k
  have hsum_diff : Summable (fun b : ℕ => PowerSeries.coeff b
      (hasseT k (PowerSeries.C c * h - PowerSeries.X * h)) * theta Fq K ^ b) := by
    have hsplit : (fun b : ℕ => PowerSeries.coeff b
        (hasseT k (PowerSeries.C c * h - PowerSeries.X * h)) * theta Fq K ^ b) =
        fun b : ℕ => PowerSeries.coeff b (hasseT k (PowerSeries.C c * h)) * theta Fq K ^ b -
          PowerSeries.coeff b (hasseT k (PowerSeries.X * h)) * theta Fq K ^ b := by
      funext b
      rw [d9e_hasseT_sub, map_sub, sub_mul]
    rw [hsplit]
    exact hsum_C.sub hsum_X
  have hsum_h' : Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k h') * theta Fq K ^ b) := by
    dsimp [h']
    by_cases hle : ((Fintype.card Fq ^ r) ^ M) ≤ n
    · rw [if_pos hle]
      exact d9e_summable_h (Fq := Fq) (K := K) r hr M hM
        (n - (Fintype.card Fq ^ r) ^ M) k
    · rw [if_neg hle]
      have hzero : hasseT k (0 : PowerSeries K) = 0 := by ext b; simp [coeff_hasseT]
      rw [hzero]
      simpa using (summable_zero : Summable (fun _ : ℕ => (0 : K)))
  have hEq := congrArg (fun f : PowerSeries K => d9e_L (Fq := Fq) (K := K) f k) hden'
  have hLleft : d9e_L (Fq := Fq) (K := K)
      (PowerSeries.C c * h - PowerSeries.X * h + h') k =
      d9e_L (Fq := Fq) (K := K) (PowerSeries.C c * h - PowerSeries.X * h) k +
        d9e_L (Fq := Fq) (K := K) h' k :=
    d9e_L_add k _ _ hsum_diff hsum_h'
  have hLdiff : d9e_L (Fq := Fq) (K := K) (PowerSeries.C c * h - PowerSeries.X * h) k =
      d9e_L (Fq := Fq) (K := K) (PowerSeries.C c * h) k -
        d9e_L (Fq := Fq) (K := K) (PowerSeries.X * h) k :=
    d9e_L_sub k _ _ hsum_C hsum_X
  have hLC : d9e_L (Fq := Fq) (K := K) (PowerSeries.C c * h) k =
      c * d9e_L (Fq := Fq) (K := K) h k := d9e_L_C_mul c k h hsum_h
  have hLX : d9e_L (Fq := Fq) (K := K) (PowerSeries.X * h) k =
      theta Fq K * d9e_L (Fq := Fq) (K := K) h k +
        if k = 0 then 0 else d9e_L (Fq := Fq) (K := K) h (k - 1) :=
    d9e_L_X_mul k h hsum_h hsum_hprev
  have hLconst : d9e_L (Fq := Fq) (K := K)
      (PowerSeries.C (d9e_d (Fq := Fq) (K := K) r M n)) k =
      if k = 0 then d9e_d (Fq := Fq) (K := K) r M n else 0 :=
    d9e_L_const _ k
  have hLh' : d9e_L (Fq := Fq) (K := K) h' k =
      if ((Fintype.card Fq ^ r) ^ M) ≤ n then
        d9e_L (Fq := Fq) (K := K)
          (d9e_h (Fq := Fq) (K := K) r hr (n - (Fintype.card Fq ^ r) ^ M) M) k else 0 := by
    dsimp [h']
    by_cases hle : ((Fintype.card Fq ^ r) ^ M) ≤ n
    · simp only [hle, if_true]
    · simp only [hle, if_false]
      unfold d9e_L
      have hzero : hasseT k (0 : PowerSeries K) = 0 := by ext b; simp [coeff_hasseT]
      rw [hzero]
      simp
  rw [hLleft, hLdiff, hLC, hLX, hLconst, hLh'] at hEq
  dsimp [c, h] at hEq ⊢
  linear_combination hEq

/-- D9-E helper: the left side `S_a = ∑_{i≤a} L_{a-i}(h_{i,M})` of the closed-form identity. -/
private noncomputable def d9e_S (r : ℕ) (hr : 0 < r) (M a : ℕ) : K :=
  ∑ i ∈ Finset.range (a + 1),
    d9e_L (Fq := Fq) (K := K) (d9e_h (Fq := Fq) (K := K) r hr i M) (a - i)

private lemma d9e_S_rec (r : ℕ) (hr : 0 < r) (M a : ℕ) (hM : 1 ≤ M) :
    (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M) - theta Fq K) * d9e_S (Fq := Fq) (K := K) r hr M a -
      (if a = 0 then 0 else d9e_S (Fq := Fq) (K := K) r hr M (a - 1)) +
      (if ((Fintype.card Fq ^ r) ^ M) ≤ a then
        d9e_S (Fq := Fq) (K := K) r hr M (a - (Fintype.card Fq ^ r) ^ M) else 0) =
      d9e_d (Fq := Fq) (K := K) r M a := by
  classical
  let QM : ℕ := (Fintype.card Fq ^ r) ^ M
  let A : K := theta Fq K ^ QM - theta Fq K
  have hrec_each := fun i => d9e_L_h_rec (Fq := Fq) (K := K) r hr M hM i (a - i)
  -- rewrite sums of the three pieces
  have hsum1 : (∑ i ∈ Finset.range (a + 1),
      A * d9e_L (Fq := Fq) (K := K) (d9e_h (Fq := Fq) (K := K) r hr i M) (a - i)) =
      A * d9e_S (Fq := Fq) (K := K) r hr M a := by
    rw [d9e_S, Finset.mul_sum]
  have hsum2 : (∑ i ∈ Finset.range (a + 1),
      (if a - i = 0 then 0 else
        d9e_L (Fq := Fq) (K := K) (d9e_h (Fq := Fq) (K := K) r hr i M) (a - i - 1))) =
      if a = 0 then 0 else d9e_S (Fq := Fq) (K := K) r hr M (a - 1) := by
    by_cases ha : a = 0
    · subst a
      simp [d9e_S]
    · rw [if_neg ha, Finset.sum_range_succ]
      have hlast : (if a - a = 0 then (0 : K) else
          d9e_L (Fq := Fq) (K := K) (d9e_h (Fq := Fq) (K := K) r hr a M) (a - a - 1)) = 0 := by
        simp
      rw [hlast, add_zero]
      conv_rhs => rw [d9e_S, show a - 1 + 1 = a by omega]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i < a := Finset.mem_range.mp hi
      rw [if_neg (by omega)]
      congr 1
      omega
  have hsum3 : (∑ i ∈ Finset.range (a + 1),
      (if QM ≤ i then
        d9e_L (Fq := Fq) (K := K) (d9e_h (Fq := Fq) (K := K) r hr (i - QM) M) (a - i)
      else 0)) =
      if QM ≤ a then d9e_S (Fq := Fq) (K := K) r hr M (a - QM) else 0 := by
    by_cases hle : QM ≤ a
    · rw [if_pos hle]
      rw [← Finset.sum_filter]
      have hS : d9e_S (Fq := Fq) (K := K) r hr M (a - QM) =
          ∑ j ∈ Finset.range (a - QM + 1),
            d9e_L (Fq := Fq) (K := K) (d9e_h (Fq := Fq) (K := K) r hr j M) (a - QM - j) := rfl
      rw [hS]
      refine Finset.sum_bij' (fun i _ => i - QM) (fun j _ => j + QM) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨hilt, hge⟩ := hi
        rw [Finset.mem_range]
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        have hge : QM ≤ j + QM := Nat.le_add_left QM j
        have hjle : j ≤ a - QM := by omega
        have hlt : j + QM < a + 1 := by
          calc j + QM ≤ (a - QM) + QM := Nat.add_le_add_right hjle QM
            _ = a := Nat.sub_add_cancel hle
            _ < a + 1 := Nat.lt_succ_self a
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hge⟩
      · intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨_, hge⟩ := hi
        omega
      · intro j _
        omega
      · intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨_, hge⟩ := hi
        have hsub : a - i = a - QM - (i - QM) := by omega
        rw [hsub]
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]
  -- rearrange the sum of the recurrence identities into the goal
  have hrecsum' :
      (∑ i ∈ Finset.range (a + 1),
        (A * d9e_L (Fq := Fq) (K := K) (d9e_h (Fq := Fq) (K := K) r hr i M) (a - i))) -
        (∑ i ∈ Finset.range (a + 1),
          (if a - i = 0 then 0 else
            d9e_L (Fq := Fq) (K := K) (d9e_h (Fq := Fq) (K := K) r hr i M) (a - i - 1))) +
        (∑ i ∈ Finset.range (a + 1),
          (if QM ≤ i then
            d9e_L (Fq := Fq) (K := K) (d9e_h (Fq := Fq) (K := K) r hr (i - QM) M) (a - i)
          else 0)) =
        ∑ i ∈ Finset.range (a + 1),
          (if a - i = 0 then d9e_d (Fq := Fq) (K := K) r M i else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr := hrec_each i
    dsimp [A, QM] at hr ⊢
    linear_combination hr
  rw [hsum1, hsum2, hsum3] at hrecsum'
  have hrhs : (∑ i ∈ Finset.range (a + 1),
      (if a - i = 0 then d9e_d (Fq := Fq) (K := K) r M i else 0)) =
      d9e_d (Fq := Fq) (K := K) r M a := by
    rw [Finset.sum_range_succ]
    have hlast : (if a - a = 0 then d9e_d (Fq := Fq) (K := K) r M a else 0) =
        d9e_d (Fq := Fq) (K := K) r M a := by simp
    rw [hlast]
    have hzero : (∑ i ∈ Finset.range a,
        (if a - i = 0 then d9e_d (Fq := Fq) (K := K) r M i else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hia : i < a := Finset.mem_range.mp hi
      rw [if_neg (by omega)]
    rw [hzero, zero_add]
  rw [hrhs] at hrecsum'
  dsimp [A, QM] at hrecsum' ⊢
  exact hrecsum'

/-- D9-E1 (closed form). For `M ≥ 1`, the coefficient family `h_{n,M}` satisfies the per-order
evaluated Hasse identity: the `θ`-evaluated Hasse derivatives of its coefficients at order `a`
sum to `∂^{[a]} c_M(θ)`. -/
private lemma d9e_h_eval (r : ℕ) (hr : 0 < r) (M a : ℕ) (hM : 1 ≤ M) :
    ∑ i ∈ Finset.range (a + 1),
        ∑' b, PowerSeries.coeff b
            (hasseT (a - i) (d9e_h (Fq := Fq) (K := K) r hr i M)) * theta Fq K ^ b =
      algebraMap (RatFunc Fq) K
        (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a (d9e_c (Fq := Fq) r M)) := by
  classical
  let N : ℕ := (Fintype.card Fq ^ r) ^ M
  let V : ℕ → K := fun k =>
    algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) k (d9e_c (Fq := Fq) r M))
  have hNge2 : 2 ≤ N := by
    have hq2 : 2 ≤ Fintype.card Fq := by
      have := Fintype.one_lt_card (α := Fq)
      omega
    have hQ2 : 2 ≤ Fintype.card Fq ^ r := by
      calc 2 ≤ Fintype.card Fq := hq2
        _ = Fintype.card Fq ^ 1 := (pow_one _).symm
        _ ≤ Fintype.card Fq ^ r := pow_le_pow_right₀ (by omega) hr
    calc 2 ≤ Fintype.card Fq ^ r := hQ2
      _ = (Fintype.card Fq ^ r) ^ 1 := (pow_one _).symm
      _ ≤ (Fintype.card Fq ^ r) ^ M := pow_le_pow_right₀ (by omega) hM
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := lt_trans zero_lt_one hq1
  have hAne : theta Fq K ^ N - theta Fq K ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have hn := congrArg norm h
    rw [norm_pow, CinfField.norm_theta] at hn
    have hlt : (Fintype.card Fq : ℝ) < (Fintype.card Fq : ℝ) ^ N := by
      calc (Fintype.card Fq : ℝ) = (Fintype.card Fq : ℝ) ^ 1 := (pow_one _).symm
        _ < (Fintype.card Fq : ℝ) ^ N := pow_lt_pow_right₀ hq1 (by omega)
    linarith
  have hmain : ∀ a : ℕ, d9e_S (Fq := Fq) (K := K) r hr M a = V a := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      have hs := d9e_S_rec (Fq := Fq) (K := K) r hr M a hM
      have hv := d9e_cM_rec (Fq := Fq) (K := K) r M a hr hM
      by_cases ha : a = 0
      · subst a
        have hs0 : (theta Fq K ^ N - theta Fq K) * d9e_S (Fq := Fq) (K := K) r hr M 0 =
            d9e_d (Fq := Fq) (K := K) r M 0 := by
          simpa [N] using hs
        have hv0 : (theta Fq K ^ N - theta Fq K) * V 0 =
            d9e_d (Fq := Fq) (K := K) r M 0 := by
          dsimp [V]
          simpa [N] using hv
        exact mul_left_cancel₀ hAne (hs0.trans hv0.symm)
      · rw [if_neg ha] at hs hv
        have hprev : d9e_S (Fq := Fq) (K := K) r hr M (a - 1) = V (a - 1) :=
          ih (a - 1) (by omega)
        let E : ℕ := (Fintype.card Fq ^ r) ^ M
        have hEpos : 0 < E := by
          dsimp [E]
          exact pow_pos (pow_pos (Fintype.card_pos (α := Fq)) r) M
        have hsE : (theta Fq K ^ E - theta Fq K) * d9e_S (Fq := Fq) (K := K) r hr M a -
            d9e_S (Fq := Fq) (K := K) r hr M (a - 1) +
            (if E ≤ a then d9e_S (Fq := Fq) (K := K) r hr M (a - E) else 0) =
            d9e_d (Fq := Fq) (K := K) r M a := by
          simpa [E] using hs
        have hvE : (theta Fq K ^ E - theta Fq K) * V a -
            V (a - 1) + (if E ≤ a then V (a - E) else 0) =
            d9e_d (Fq := Fq) (K := K) r M a := by
          dsimp [V]
          simpa [E] using hv
        have hprevN : (if E ≤ a then
            d9e_S (Fq := Fq) (K := K) r hr M (a - E) else 0) =
            if E ≤ a then V (a - E) else 0 := by
          by_cases hle : E ≤ a
          · rw [if_pos hle, if_pos hle, ih (a - E) (by omega)]
          · rw [if_neg hle, if_neg hle]
        rw [hprevN] at hsE
        have hs' : (theta Fq K ^ E - theta Fq K) * d9e_S (Fq := Fq) (K := K) r hr M a -
            V (a - 1) + (if E ≤ a then V (a - E) else 0) =
            d9e_d (Fq := Fq) (K := K) r M a := by
          simpa [hprev] using hsE
        have hAneE : theta Fq K ^ E - theta Fq K ≠ 0 := by simpa [E] using hAne
        have hmul : (theta Fq K ^ E - theta Fq K) * d9e_S (Fq := Fq) (K := K) r hr M a =
            (theta Fq K ^ E - theta Fq K) * V a := by
          linear_combination hs' - hvE
        exact mul_left_cancel₀ hAneE hmul
  have h := hmain a
  dsimp [d9e_S, d9e_L, V] at h
  exact h

-- D9-E2a helper: indicator form of a `range (m / D + 1)` sum.
open Finset in
private lemma d9e_sum_range_div_eq_ite {R : Type*} [CommRing R] (D m : ℕ) (hD : 0 < D)
    (f : ℕ → R) :
    ∑ j ∈ range (m / D + 1), f j =
      ∑ j ∈ range (m + 1), if j * D ≤ m then f j else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_range, Finset.mem_filter]
  constructor
  · intro h
    have h2 : j * D ≤ m := (Nat.le_div_iff_mul_le hD).mp (by omega)
    have h3 : j ≤ j * D := Nat.le_mul_of_pos_right j hD
    exact ⟨by omega, h2⟩
  · rintro ⟨_, h2⟩
    have : j ≤ m / D := (Nat.le_div_iff_mul_le hD).mpr h2
    omega

-- D9-E2a helper: abstract M-recursion of a truncated Hasse-type sum (pure algebra).
open Finset in
private lemma d9e_abs_key {R : Type*} [CommRing R] (D : ℕ) (hD : 0 < D) (a s T G : R)
    (hG : (a - T) * G = 1) (A B : ℕ → R)
    (hyp : ∀ k, (a - s) * A k - (if k = 0 then 0 else A (k - 1)) +
        (if D ≤ k then A (k - D) else 0) = B k) (m : ℕ) :
    (T - s) * (∑ j ∈ range (m / D + 1), ((-1 : R) ^ j * A (m - j * D)) * G ^ (j + 1)) =
      (if m = 0 then 0 else
        ∑ j ∈ range ((m - 1) / D + 1), ((-1 : R) ^ j * A (m - 1 - j * D)) * G ^ (j + 1)) +
      ∑ j ∈ range (m / D + 1), ((-1 : R) ^ j * B (m - j * D)) * G ^ (j + 1) - A m := by
  set α : ℕ → R := fun j => if j * D ≤ m then A (m - j * D) else 0 with hα
  set β : ℕ → R := fun j => if j * D ≤ m then B (m - j * D) else 0 with hβ
  set γ : ℕ → R := fun j => if j * D + 1 ≤ m then A (m - 1 - j * D) else 0 with hγ
  have hpt : ∀ j, (a - s) * α j + α (j + 1) = β j + γ j := by
    intro j
    obtain ⟨P, hP⟩ : ∃ P, P = j * D := ⟨_, rfl⟩
    have hj1 : (j + 1) * D = P + D := by rw [hP]; ring
    have hk := hyp (m - P)
    simp only [hα, hβ, hγ, ← hP, hj1]
    by_cases hPm : P ≤ m
    · rw [if_pos hPm, if_pos hPm]
      have e1 : (if m - P = 0 then (0 : R) else A (m - P - 1)) =
          (if P + 1 ≤ m then A (m - 1 - P) else 0) := by
        by_cases h0 : P + 1 ≤ m
        · rw [if_pos h0, if_neg (by omega)]
          congr 1
          omega
        · rw [if_neg h0, if_pos (by omega)]
      have e2 : (if D ≤ m - P then A (m - P - D) else 0) =
          (if P + D ≤ m then A (m - (P + D)) else 0) := by
        by_cases h0 : P + D ≤ m
        · rw [if_pos h0, if_pos (by omega)]
          congr 1
          omega
        · rw [if_neg h0, if_neg (by omega)]
      rw [e1, e2] at hk
      rw [← hk]
      ring
    · rw [if_neg hPm, if_neg hPm]
      rw [if_neg (show ¬ (P + D ≤ m) by omega), if_neg (show ¬ (P + 1 ≤ m) by omega)]
      simp
  have hsumL : ∑ j ∈ range (m / D + 1), ((-1 : R) ^ j * A (m - j * D)) * G ^ (j + 1) =
      ∑ j ∈ range (m + 1), ((-1 : R) ^ j * α j) * G ^ (j + 1) := by
    rw [d9e_sum_range_div_eq_ite D m hD]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j * D ≤ m
    · simp [hα, h]
    · simp [hα, h]
  have hsumB : ∑ j ∈ range (m / D + 1), ((-1 : R) ^ j * B (m - j * D)) * G ^ (j + 1) =
      ∑ j ∈ range (m + 1), ((-1 : R) ^ j * β j) * G ^ (j + 1) := by
    rw [d9e_sum_range_div_eq_ite D m hD]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j * D ≤ m
    · simp [hβ, h]
    · simp [hβ, h]
  have hsumG : (if m = 0 then (0 : R) else
      ∑ j ∈ range ((m - 1) / D + 1), ((-1 : R) ^ j * A (m - 1 - j * D)) * G ^ (j + 1)) =
      ∑ j ∈ range (m + 1), ((-1 : R) ^ j * γ j) * G ^ (j + 1) := by
    by_cases hm : m = 0
    · subst hm
      simp [hγ]
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [if_neg (by omega), Nat.add_sub_cancel, d9e_sum_range_div_eq_ite D m' hD,
        Finset.sum_range_succ (fun j => ((-1 : R) ^ j * γ j) * G ^ (j + 1)) (m' + 1)]
      have hz : γ (m' + 1) = 0 := by
        simp only [hγ]
        rw [if_neg]
        have := Nat.le_mul_of_pos_right (m' + 1) hD
        omega
      rw [hz]
      simp only [mul_zero, zero_mul, add_zero]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : j * D ≤ m'
      · simp [hγ, h]
      · simp [hγ, h]
  have hYX : ∀ j : ℕ, (T - s) * (((-1 : R) ^ j * α j) * G ^ (j + 1)) =
      ((-1 : R) ^ j * ((a - s) * α j)) * G ^ (j + 1) - (-1 : R) ^ j * α j * G ^ j := by
    intro j
    have hpow : (a - T) * G ^ (j + 1) = G ^ j := by linear_combination G ^ j * hG
    linear_combination (-((-1 : R) ^ j * α j)) * hpow
  have hY : ∑ j ∈ range (m + 1), (-1 : R) ^ j * α j * G ^ j =
      A m - ∑ j ∈ range (m + 1), (-1 : R) ^ j * α (j + 1) * G ^ (j + 1) := by
    have hαm : α (m + 1) = 0 := by
      simp only [hα]
      rw [if_neg]
      have := Nat.le_mul_of_pos_right (m + 1) hD
      omega
    have hα0 : α 0 = A m := by simp [hα]
    rw [Finset.sum_range_succ' (fun j => (-1 : R) ^ j * α j * G ^ j),
      Finset.sum_range_succ (fun j => (-1 : R) ^ j * α (j + 1) * G ^ (j + 1)) m, hαm, hα0]
    have hneg : ∑ j ∈ range m, (-1 : R) ^ (j + 1) * α (j + 1) * G ^ (j + 1) =
        -∑ j ∈ range m, (-1 : R) ^ j * α (j + 1) * G ^ (j + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [hneg]
    simp only [pow_zero, one_mul, mul_zero, zero_mul, add_zero]
    ring
  have hcomb : ∑ j ∈ range (m + 1), ((-1 : R) ^ j * ((a - s) * α j)) * G ^ (j + 1) +
      ∑ j ∈ range (m + 1), (-1 : R) ^ j * α (j + 1) * G ^ (j + 1) =
      ∑ j ∈ range (m + 1), ((-1 : R) ^ j * γ j) * G ^ (j + 1) +
      ∑ j ∈ range (m + 1), ((-1 : R) ^ j * β j) * G ^ (j + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := hpt j
    linear_combination ((-1 : R) ^ j * G ^ (j + 1)) * this
  rw [hsumL, hsumB, hsumG, Finset.mul_sum, Finset.sum_congr rfl (fun j _ => hYX j),
    Finset.sum_sub_distrib]
  linear_combination hcomb - hY

-- D9-E2a helper: theta is nonzero.
private lemma d9e_theta_ne_zero : theta Fq K ≠ 0 := by
  intro h0
  have hn := CinfField.norm_theta (Fq := Fq) (K := K)
  rw [h0, norm_zero] at hn
  have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith

-- D9-E2a helper: inverse of `C a - X` for nonzero `a`.
private lemma d9e_Cmx_mul_inv (a : K) (ha : a ≠ 0) :
    (PowerSeries.C a - PowerSeries.X) * (PowerSeries.C a - PowerSeries.X)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simpa using ha

private lemma d9e_Cmx_ne_zero (a : K) (ha : a ≠ 0) :
    (PowerSeries.C a - PowerSeries.X : PowerSeries K) ≠ 0 := by
  intro h
  have h1 := d9e_Cmx_mul_inv (K := K) a ha
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

-- D9-E2a helper: the scalar Frobenius form of `d9e_cM_rec` (M ≥ 2).
private lemma d9e_hK (r : ℕ) (hr : 0 < r) (M k : ℕ) (hM : 2 ≤ M) :
    (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M) - theta Fq K ^ (Fintype.card Fq ^ r)) *
        (algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) k
          (d9e_c (Fq := Fq) r (M - 1)))) ^ (Fintype.card Fq ^ r) -
      (if k = 0 then 0 else
        (algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (k - 1)
          (d9e_c (Fq := Fq) r (M - 1)))) ^ (Fintype.card Fq ^ r)) +
      (if (Fintype.card Fq ^ r) ^ (M - 1) ≤ k then
        (algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
          (k - (Fintype.card Fq ^ r) ^ (M - 1)) (d9e_c (Fq := Fq) r (M - 1)))) ^
          (Fintype.card Fq ^ r)
      else 0) =
      (d9e_d (Fq := Fq) (K := K) r (M - 1) k) ^ (Fintype.card Fq ^ r) := by
  have h := d9e_cM_rec (Fq := Fq) (K := K) r (M - 1) k hr (by omega)
  have hpowQ : (Fintype.card Fq ^ r) ^ (M - 1) * (Fintype.card Fq ^ r) =
      (Fintype.card Fq ^ r) ^ M := by
    rw [← pow_succ]; congr 1; omega
  have hth : ∀ x : K, (x ^ ((Fintype.card Fq ^ r) ^ (M - 1))) ^ (Fintype.card Fq ^ r) =
      x ^ ((Fintype.card Fq ^ r) ^ M) := fun x => by rw [← pow_mul, hpowQ]
  have h2 := congrArg (qPowIterHom Fq K r) h
  simp only [map_add, map_sub, map_mul, map_zero, apply_ite (qPowIterHom Fq K r),
    qPowIterHom_apply, hth] at h2
  linear_combination h2

-- D9-E2a helper: Frobenius of the inverse of `C (θ^{q^{rM'}}) - X`.
private lemma d9e_map_inv (r : ℕ) (M' : ℕ) :
    PowerSeries.map (qPowIterHom Fq K r)
        ((PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M')) - PowerSeries.X)⁻¹) =
      (PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ (M' + 1))) - PowerSeries.X)⁻¹ := by
  have hth : qPowIterHom Fq K r (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M')) =
      theta Fq K ^ ((Fintype.card Fq ^ r) ^ (M' + 1)) := by
    rw [qPowIterHom_apply, ← pow_mul, pow_succ]
  have hmapg : PowerSeries.map (qPowIterHom Fq K r)
      (PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M')) - PowerSeries.X) =
      PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ (M' + 1))) - PowerSeries.X := by
    rw [map_sub, PowerSeries.map_C, PowerSeries.map_X, hth]
  have hg0 : theta Fq K ^ ((Fintype.card Fq ^ r) ^ (M' + 1)) ≠ 0 :=
    pow_ne_zero _ d9e_theta_ne_zero
  have hinv1 := d9e_Cmx_mul_inv (K := K)
    (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M')) (pow_ne_zero _ d9e_theta_ne_zero)
  have hinv2 := d9e_Cmx_mul_inv (K := K)
    (theta Fq K ^ ((Fintype.card Fq ^ r) ^ (M' + 1))) hg0
  have hne := d9e_Cmx_ne_zero (K := K)
    (theta Fq K ^ ((Fintype.card Fq ^ r) ^ (M' + 1))) hg0
  have hmul : (PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ (M' + 1))) -
      PowerSeries.X) * PowerSeries.map (qPowIterHom Fq K r)
        ((PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M')) - PowerSeries.X)⁻¹) = 1 := by
    rw [← hmapg, ← map_mul, hinv1, map_one]
  exact mul_left_cancel₀ hne (hmul.trans hinv2.symm)

-- D9-E2a helper: `h_{n,M}` for `n = q^r m` as the explicit sum over `j`.
private lemma d9e_h_eq_sumA (r : ℕ) (hr : 0 < r) (M m : ℕ) (hM : 1 ≤ M) :
    d9e_h (Fq := Fq) (K := K) r hr ((Fintype.card Fq ^ r) * m) M =
      ∑ j ∈ Finset.range (m / (Fintype.card Fq ^ r) ^ (M - 1) + 1),
        ((-1 : PowerSeries K) ^ j * PowerSeries.C ((algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
            (m - j * (Fintype.card Fq ^ r) ^ (M - 1)) (d9e_c (Fq := Fq) r (M - 1)))) ^
            (Fintype.card Fq ^ r))) *
          ((PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) - PowerSeries.X)⁻¹) ^
            (j + 1) := by
  rw [d9e_h_eq_sum (Fq := Fq) (K := K) r hr M m hM]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, map_neg, map_one]

-- D9-E2a helper: Frobenius of the `M`-th `h`-coefficient (M ≥ 2) as a sum.
private lemma d9e_map_h (r : ℕ) (hr : 0 < r) (M m0 : ℕ) (hM : 2 ≤ M) :
    PowerSeries.map (qPowIterHom Fq K r) (d9e_h (Fq := Fq) (K := K) r hr m0 (M - 1)) =
      ∑ j ∈ Finset.range (m0 / (Fintype.card Fq ^ r) ^ (M - 1) + 1),
        ((-1 : PowerSeries K) ^ j * PowerSeries.C
          ((d9e_d (Fq := Fq) (K := K) r (M - 1)
            (m0 - j * (Fintype.card Fq ^ r) ^ (M - 1))) ^ (Fintype.card Fq ^ r))) *
          ((PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) -
            PowerSeries.X)⁻¹) ^ (j + 1) := by
  have hM1 : 1 ≤ M - 1 := by omega
  have hQpos : 0 < Fintype.card Fq ^ r := pow_pos Fintype.card_pos r
  have hD : 0 < (Fintype.card Fq ^ r) ^ (M - 1) := pow_pos hQpos _
  have hGm := d9e_map_inv (Fq := Fq) (K := K) r (M - 1)
  have hMM : M - 1 + 1 = M := by omega
  rw [hMM] at hGm
  by_cases hdvd : Fintype.card Fq ^ r ∣ m0
  · have hs := d9e_h_eq_sumA (Fq := Fq) (K := K) r hr (M - 1) (m0 / Fintype.card Fq ^ r) hM1
    rw [Nat.mul_div_cancel' hdvd] at hs
    rw [hs, map_sum]
    have hdiv : m0 / (Fintype.card Fq ^ r) ^ (M - 1) =
        m0 / Fintype.card Fq ^ r / (Fintype.card Fq ^ r) ^ (M - 1 - 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', Nat.sub_add_cancel hM1]
    rw [hdiv]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j * (Fintype.card Fq ^ r) ^ (M - 1 - 1) ≤ m0 / Fintype.card Fq ^ r :=
      (Nat.le_div_iff_mul_le (pow_pos hQpos _)).mp
        (by have := Finset.mem_range.mp hj; omega)
    have hd := d9e_d_sub (Fq := Fq) (K := K) r (M - 1) m0 j hM1 hdvd hj'
    rw [hd, map_mul, map_mul, map_pow (PowerSeries.map (qPowIterHom Fq K r)) _ (j + 1), hGm,
      map_pow (PowerSeries.map (qPowIterHom Fq K r)) _ j, map_neg, map_one, PowerSeries.map_C,
      qPowIterHom_apply]
    all_goals ring
  · have h0 : d9e_h (Fq := Fq) (K := K) r hr m0 (M - 1) = 0 :=
      d9e_h_zero_of_not_dvd (Fq := Fq) (K := K) r hr m0 (M - 1) hdvd
    rw [h0, map_zero]
    symm
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hjm : j * (Fintype.card Fq ^ r) ^ (M - 1) ≤ m0 :=
      (Nat.le_div_iff_mul_le hD).mp (by have := Finset.mem_range.mp hj; omega)
    have hnd : ¬ Fintype.card Fq ^ r ∣ (m0 - j * (Fintype.card Fq ^ r) ^ (M - 1)) := by
      intro h
      apply hdvd
      have hQD : Fintype.card Fq ^ r ∣ j * (Fintype.card Fq ^ r) ^ (M - 1) :=
        Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) j
      have := Nat.dvd_add h hQD
      rwa [Nat.sub_add_cancel hjm] at this
    have hz : d9e_d (Fq := Fq) (K := K) r (M - 1)
        (m0 - j * (Fintype.card Fq ^ r) ^ (M - 1)) = 0 := by
      unfold d9e_d
      rw [if_neg hnd]
    rw [hz, zero_pow hQpos.ne', map_zero, mul_zero, zero_mul]

-- D9-E2a core: the `Q ∣ n` case of the M-recursion, from the abstract lemma.
private lemma d9e_Mrec_core (r : ℕ) (hr : 0 < r) (M : ℕ) (hM : 1 ≤ M)
    (B : ℕ → PowerSeries K)
    (hyp : ∀ k : ℕ,
      (PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) -
          PowerSeries.C (theta Fq K ^ (Fintype.card Fq ^ r))) *
        PowerSeries.C ((algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) k
          (d9e_c (Fq := Fq) r (M - 1)))) ^ (Fintype.card Fq ^ r)) -
      (if k = 0 then 0 else
        PowerSeries.C ((algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
          (k - 1) (d9e_c (Fq := Fq) r (M - 1)))) ^ (Fintype.card Fq ^ r))) +
      (if (Fintype.card Fq ^ r) ^ (M - 1) ≤ k then
        PowerSeries.C ((algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
          (k - (Fintype.card Fq ^ r) ^ (M - 1)) (d9e_c (Fq := Fq) r (M - 1)))) ^
          (Fintype.card Fq ^ r))
      else 0) = B k)
    (m0 : ℕ)
    (hmap : PowerSeries.map (qPowIterHom Fq K r) (d9e_h (Fq := Fq) (K := K) r hr m0 (M - 1)) =
      ∑ j ∈ Finset.range (m0 / (Fintype.card Fq ^ r) ^ (M - 1) + 1),
        ((-1 : PowerSeries K) ^ j * B (m0 - j * (Fintype.card Fq ^ r) ^ (M - 1))) *
          ((PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) -
            PowerSeries.X)⁻¹) ^ (j + 1)) :
    (PowerSeries.X - PowerSeries.C (theta Fq K ^ (Fintype.card Fq ^ r))) *
        d9e_h (Fq := Fq) (K := K) r hr (Fintype.card Fq ^ r * m0) M =
      (if Fintype.card Fq ^ r ≤ Fintype.card Fq ^ r * m0 then
        d9e_h (Fq := Fq) (K := K) r hr (Fintype.card Fq ^ r * m0 - Fintype.card Fq ^ r) M
      else 0) +
      (PowerSeries.map (qPowIterHom Fq K r) (d9e_h (Fq := Fq) (K := K) r hr m0 (M - 1)) -
        PowerSeries.C (d9e_d (Fq := Fq) (K := K) r M (Fintype.card Fq ^ r * m0))) := by
  classical
  have hQpos : 0 < Fintype.card Fq ^ r := pow_pos Fintype.card_pos r
  have hD : 0 < (Fintype.card Fq ^ r) ^ (M - 1) := pow_pos hQpos _
  have hG := d9e_Cmx_mul_inv (K := K) (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M))
    (pow_ne_zero _ d9e_theta_ne_zero)
  have key := d9e_abs_key (R := PowerSeries K) ((Fintype.card Fq ^ r) ^ (M - 1)) hD
    (PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)))
    (PowerSeries.C (theta Fq K ^ (Fintype.card Fq ^ r))) PowerSeries.X
    ((PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) - PowerSeries.X)⁻¹) hG
    (fun k => PowerSeries.C ((algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat
      (Fq := Fq) k (d9e_c (Fq := Fq) r (M - 1)))) ^ (Fintype.card Fq ^ r)))
    B hyp m0
  beta_reduce at key
  have hite : (if Fintype.card Fq ^ r ≤ Fintype.card Fq ^ r * m0 then
        d9e_h (Fq := Fq) (K := K) r hr (Fintype.card Fq ^ r * m0 - Fintype.card Fq ^ r) M
      else 0) = if m0 = 0 then 0 else
        ∑ j ∈ Finset.range ((m0 - 1) / (Fintype.card Fq ^ r) ^ (M - 1) + 1),
          ((-1 : PowerSeries K) ^ j * PowerSeries.C ((algebraMap (RatFunc Fq) K
            (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
              (m0 - 1 - j * (Fintype.card Fq ^ r) ^ (M - 1)) (d9e_c (Fq := Fq) r (M - 1)))) ^
              (Fintype.card Fq ^ r))) *
            ((PowerSeries.C (theta Fq K ^ ((Fintype.card Fq ^ r) ^ M)) -
              PowerSeries.X)⁻¹) ^ (j + 1) := by
    rcases Nat.eq_zero_or_pos m0 with h0 | hpos
    · subst h0
      rw [if_neg (show ¬ (Fintype.card Fq ^ r ≤ Fintype.card Fq ^ r * 0) by
        rw [Nat.mul_zero]; exact Nat.not_le.mpr hQpos), if_pos rfl]
    · obtain ⟨m1, rfl⟩ : ∃ m1, m0 = m1 + 1 := ⟨m0 - 1, by omega⟩
      have hle : Fintype.card Fq ^ r ≤ Fintype.card Fq ^ r * (m1 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos m1)
      have hsub : Fintype.card Fq ^ r * (m1 + 1) - Fintype.card Fq ^ r =
          Fintype.card Fq ^ r * m1 := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      rw [if_pos hle, hsub, d9e_h_eq_sumA (Fq := Fq) (K := K) r hr M m1 hM,
        if_neg (Nat.succ_ne_zero m1), Nat.add_sub_cancel]
  have hdd : d9e_d (Fq := Fq) (K := K) r M (Fintype.card Fq ^ r * m0) =
      (algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) m0
        (d9e_c (Fq := Fq) r (M - 1)))) ^ (Fintype.card Fq ^ r) := by
    unfold d9e_d
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hQpos]
  rw [hite, hmap, hdd, d9e_h_eq_sumA (Fq := Fq) (K := K) r hr M m0 hM]
  linear_combination key


/-- D9-E2a (M-recursion of the rational coefficients). The explicit coefficients `h_{n,M}`
satisfy the coefficient-`u^{q^{rM}}` form of the shifted recursion. -/
private lemma d9e_h_Mrec (r : ℕ) (hr : 0 < r) (M n : ℕ) (hM : 1 ≤ M) :
    (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) *
        d9e_h (Fq := Fq) (K := K) r hr n M =
      (if Fintype.card Fq ^ r ≤ n then
        d9e_h (Fq := Fq) (K := K) r hr (n - Fintype.card Fq ^ r) M else 0) +
      (if Fintype.card Fq ^ r ∣ n then
        PowerSeries.map (qPowIterHom Fq K r)
            (d9e_h (Fq := Fq) (K := K) r hr (n / (Fintype.card Fq ^ r)) (M - 1)) -
          PowerSeries.C (d9e_d (Fq := Fq) (K := K) r M n)
       else 0) := by
  classical
  by_cases hQn : Fintype.card Fq ^ r ∣ n
  · obtain ⟨m0, rfl⟩ := hQn
    have hQpos : 0 < Fintype.card Fq ^ r := pow_pos Fintype.card_pos r
    have hdiv : Fintype.card Fq ^ r * m0 / Fintype.card Fq ^ r = m0 :=
      Nat.mul_div_cancel_left _ hQpos
    rw [hdiv, if_pos (dvd_mul_right _ _)]
    rcases (show M = 1 ∨ 2 ≤ M by omega) with rfl | hM2
    · have hz : d9e_h (Fq := Fq) (K := K) r hr m0 (1 - 1) = 0 := by
        unfold d9e_h
        simp
      refine d9e_Mrec_core (Fq := Fq) (K := K) r hr 1 hM (fun _ => 0) ?_ m0 ?_
      · intro k
        by_cases hk : k = 0
        · subst hk
          simp
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
          simp [hk, hk1]
      · rw [hz]
        simp
    · refine d9e_Mrec_core (Fq := Fq) (K := K) r hr M hM
        (fun k => PowerSeries.C ((d9e_d (Fq := Fq) (K := K) r (M - 1) k) ^
          (Fintype.card Fq ^ r))) ?_ m0 (d9e_map_h (Fq := Fq) (K := K) r hr M m0 hM2)
      intro k
      have h := congrArg (fun x : K => (PowerSeries.C x : PowerSeries K))
        (d9e_hK (Fq := Fq) (K := K) r hr M k hM2)
      split_ifs at h ⊢ <;> simp only [map_zero, map_sub, map_add, map_mul] at h <;>
        linear_combination h
  · have h0 : d9e_h (Fq := Fq) (K := K) r hr n M = 0 :=
      d9e_h_zero_of_not_dvd (Fq := Fq) (K := K) r hr n M hQn
    have h1 : (if Fintype.card Fq ^ r ≤ n then
        d9e_h (Fq := Fq) (K := K) r hr (n - Fintype.card Fq ^ r) M else 0) = 0 := by
      split_ifs with hle
      · apply d9e_h_zero_of_not_dvd (Fq := Fq) (K := K) r hr
        intro hd
        apply hQn
        have hn : n = (n - Fintype.card Fq ^ r) + Fintype.card Fq ^ r :=
          (Nat.sub_add_cancel hle).symm
        rw [hn]
        exact dvd_add hd (dvd_refl _)
      · rfl
    rw [h0, h1, if_neg hQn]
    simp

/-- D9-E3 helper: coefficient bounds `‖coeff n F‖ ≤ A ρ^n` are stable under products (ultrametric,
so no factor `n + 1` appears). -/
private lemma d9e_bd_mul [IsUltrametricDist K] {F G : PowerSeries K} {A B ρ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hF : ∀ n, ‖PowerSeries.coeff n F‖ ≤ A * ρ ^ n)
    (hG : ∀ n, ‖PowerSeries.coeff n G‖ ≤ B * ρ ^ n) (n : ℕ) :
    ‖PowerSeries.coeff n (F * G)‖ ≤ A * B * ρ ^ n := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_le_of_forall_le_aux _ _ (mul_nonneg (mul_nonneg hA hB) (pow_nonneg hρ n))
    fun p hp => ?_
  have hpn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  show ‖PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G‖ ≤ A * B * ρ ^ n
  rw [norm_mul]
  calc ‖PowerSeries.coeff p.1 F‖ * ‖PowerSeries.coeff p.2 G‖
      ≤ (A * ρ ^ p.1) * (B * ρ ^ p.2) :=
        mul_le_mul (hF p.1) (hG p.2) (norm_nonneg _) (mul_nonneg hA (pow_nonneg hρ _))
    _ = A * B * ρ ^ n := by rw [← hpn]; ring

/-- D9-E3 helper: `(θ^{Q^M} - X)⁻¹ = ∑_n (c⁻¹)^{n+1} X^n` in `K⟦X⟧` for `c ≠ 0`. -/
private lemma d9e_inv_shift_eq (c : K) (hc : c ≠ 0) :
    (PowerSeries.C c - PowerSeries.X : PowerSeries K)⁻¹ =
      PowerSeries.mk fun n => (c⁻¹) ^ (n + 1) := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.C c - PowerSeries.X : PowerSeries K) ≠ 0 := by
    simpa using hc
  refine (PowerSeries.inv_eq_iff_mul_eq_one hconst).2 ?_
  ext n
  rcases n with _ | m
  · simp [mul_sub, hc]
  · have hcc : (c⁻¹) ^ (m + 1 + 1) * c = (c⁻¹) ^ (m + 1) := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    simp only [mul_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.add_one_ne_zero, if_false, map_sub,
      map_zero, sub_zero]
    rw [hcc, sub_self]

/-- D9-E3 helper: geometric coefficient bound for a power of `(θ^{Q^M} - X)⁻¹`, ratio `‖c⁻¹‖`. -/
private lemma d9e_inv_pow_bd [IsUltrametricDist K] (c : K) (hc : c ≠ 0) (hc1 : ‖c⁻¹‖ ≤ 1)
    (j : ℕ) : ∀ n : ℕ,
      ‖PowerSeries.coeff n (((PowerSeries.C c - PowerSeries.X : PowerSeries K))⁻¹ ^ (j + 1))‖
        ≤ 1 * ‖c⁻¹‖ ^ n := by
  have hs : ∀ n : ℕ, ‖PowerSeries.coeff n ((PowerSeries.C c - PowerSeries.X : PowerSeries K))⁻¹‖
      ≤ 1 * ‖c⁻¹‖ ^ n := by
    intro n
    rw [d9e_inv_shift_eq c hc, PowerSeries.coeff_mk, norm_pow, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hc1 (Nat.le_succ n)
  induction j with
  | zero => intro n; simpa using hs n
  | succ j ih =>
    intro n
    rw [pow_succ]
    have := d9e_bd_mul (F := ((PowerSeries.C c - PowerSeries.X : PowerSeries K))⁻¹ ^ (j + 1))
      (G := ((PowerSeries.C c - PowerSeries.X : PowerSeries K))⁻¹) (A := 1) (B := 1)
      zero_le_one zero_le_one (norm_nonneg _) (fun m => ih m) hs n
    simpa using this

/-- D9-E3 helper: the finite sum `∑_j C(α_j) (θ^{Q^M} - X)⁻¹^{j+1}` has coefficients of geometric
type with ratio `‖c⁻¹‖`. -/
lemma d9e_geom_sum_bd [IsUltrametricDist K] (c : K) (hc : c ≠ 0) (hc1 : ‖c⁻¹‖ ≤ 1)
    (N : ℕ) (α : ℕ → K) (n : ℕ) :
    ‖PowerSeries.coeff n (∑ j ∈ Finset.range N,
        PowerSeries.C (α j) * ((PowerSeries.C c - PowerSeries.X : PowerSeries K))⁻¹ ^ (j + 1))‖
      ≤ (∑ j ∈ Finset.range N, ‖α j‖) * ‖c⁻¹‖ ^ n := by
  classical
  rw [map_sum]
  refine norm_sum_le_of_forall_le_aux _ _
    (mul_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _) (pow_nonneg (norm_nonneg _) n))
    fun j hj => ?_
  rw [PowerSeries.coeff_C_mul, norm_mul]
  calc ‖α j‖ * ‖PowerSeries.coeff n (((PowerSeries.C c - PowerSeries.X : PowerSeries K))⁻¹ ^ (j + 1))‖
      ≤ ‖α j‖ * (1 * ‖c⁻¹‖ ^ n) :=
        mul_le_mul_of_nonneg_left (d9e_inv_pow_bd c hc hc1 j n) (norm_nonneg _)
    _ = ‖α j‖ * ‖c⁻¹‖ ^ n := by ring
    _ ≤ (∑ j ∈ Finset.range N, ‖α j‖) * ‖c⁻¹‖ ^ n :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j => ‖α j‖) (fun j _ => norm_nonneg _) hj)
          (pow_nonneg (norm_nonneg _) n)

/-- D9-E3 helper: existential form of `d9e_geom_sum_bd`. -/
private lemma d9e_geom_sum_exists [IsUltrametricDist K] (c : K) (hc : c ≠ 0) (hc1 : ‖c⁻¹‖ ≤ 1)
    (N : ℕ) (α : ℕ → K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      ‖PowerSeries.coeff n (∑ j ∈ Finset.range N,
        PowerSeries.C (α j) * ((PowerSeries.C c - PowerSeries.X : PowerSeries K))⁻¹ ^ (j + 1))‖
        ≤ A * ‖c⁻¹‖ ^ n :=
  ⟨∑ j ∈ Finset.range N, ‖α j‖, Finset.sum_nonneg fun j _ => norm_nonneg _,
    fun n => d9e_geom_sum_bd c hc hc1 N α n⟩

/-- D9-E3 helper: `h_{i,M}` has coefficients bounded geometrically with ratio `‖θ^{Q^M}‖⁻¹`. -/
private lemma d9e_h_bd [IsUltrametricDist K] (r : ℕ) (hr : 0 < r) (i M : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      ‖PowerSeries.coeff n (d9e_h (Fq := Fq) (K := K) r hr i M)‖ ≤
        A * ‖(theta Fq K ^ ((Fintype.card Fq ^ r) ^ M))⁻¹‖ ^ n := by
  have hθne : theta Fq K ≠ 0 := by
    intro h
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h, norm_zero] at hn
    have hqpos : 0 < Fintype.card Fq := Fintype.card_pos
    have hqreal : (0 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast hqpos
    linarith
  have hc : theta Fq K ^ ((Fintype.card Fq ^ r) ^ M) ≠ 0 := pow_ne_zero _ hθne
  have hc1 : ‖(theta Fq K ^ ((Fintype.card Fq ^ r) ^ M))⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow, CinfField.norm_theta (Fq := Fq) (K := K)]
    have hq1 : (1 : ℝ) ≤ (Fintype.card Fq : ℝ) := by
      exact_mod_cast (Fintype.one_lt_card (α := Fq)).le
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1)
  by_cases hM : M = 0
  · exact ⟨0, le_rfl, fun n => by simp [d9e_h, hM]⟩
  by_cases hd : Fintype.card Fq ^ r ∣ i
  · simp only [d9e_h, if_neg hM, if_pos hd]
    exact d9e_geom_sum_exists _ hc hc1 _ _
  · exact ⟨0, le_rfl, fun n => by simp [d9e_h, hM, hd]⟩

/-- D9-E3 helper (slice summability). For each `M`, the `θ`-evaluated Hasse derivatives of the
rational coefficient `h_{i,M}` are summable in `b`: `h_{i,M}` is a finite sum of `C(α) (g⁻¹)^{j+1}`
with `g = θ^{Q^M} - X`, so its `X^b`-coefficients decay like `|θ|^{-Q^M b}`. -/
private lemma d9e_slice_summable (r : ℕ) (hr : 0 < r) (i k M : ℕ) :
    Summable (fun b : ℕ => PowerSeries.coeff b
        (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M)) * theta Fq K ^ b) := by
  classical
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
  by_cases hM : M = 0
  · subst hM
    simp [d9e_h]
  obtain ⟨A, hA, hbd⟩ := d9e_h_bd (Fq := Fq) (K := K) r hr i M
  have hθ : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta (Fq := Fq)
  have hN2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hE2 : 2 ≤ Fintype.card Fq ^ r := le_trans hN2 (Nat.le_self_pow hr.ne' _)
  have hQ2 : 2 ≤ (Fintype.card Fq ^ r) ^ M := le_trans hE2 (Nat.le_self_pow hM _)
  have hq2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast hN2
  set ρ := ‖(theta Fq K ^ ((Fintype.card Fq ^ r) ^ M))⁻¹‖ with hρdef
  have hρq : ρ * ‖theta Fq K‖ ≤ 1 / 2 := by
    rw [hρdef, norm_inv, norm_pow, hθ]
    have hpow : 2 * (Fintype.card Fq : ℝ) ≤ (Fintype.card Fq : ℝ) ^ ((Fintype.card Fq ^ r) ^ M) := by
      calc 2 * (Fintype.card Fq : ℝ) ≤ (Fintype.card Fq : ℝ) * (Fintype.card Fq : ℝ) := by nlinarith
        _ = (Fintype.card Fq : ℝ) ^ 2 := by ring
        _ ≤ (Fintype.card Fq : ℝ) ^ ((Fintype.card Fq ^ r) ^ M) :=
          pow_le_pow_right₀ (by linarith) hQ2
    have hpos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ ((Fintype.card Fq ^ r) ^ M) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    linarith
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ ≤ 1 := by
    have hθ2 : (1 : ℝ) ≤ ‖theta Fq K‖ := by rw [hθ]; linarith
    nlinarith [mul_nonneg hρ0 (sub_nonneg.2 hθ2)]
  have hterm : ∀ b : ℕ, ‖PowerSeries.coeff b (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M)) *
      theta Fq K ^ b‖ ≤ A * (1 / 2) ^ b := by
    intro b
    rw [norm_mul, norm_pow, coeff_hasseT, norm_mul]
    have hb : ‖(((b + k).choose k : ℕ) : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
    have h1 : ‖PowerSeries.coeff (b + k) (d9e_h (Fq := Fq) (K := K) r hr i M)‖ ≤ A * ρ ^ b :=
      (hbd (b + k)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (Nat.le_add_right b k)) hA)
    calc ‖(((b + k).choose k : ℕ) : K)‖ * ‖PowerSeries.coeff (b + k) (d9e_h (Fq := Fq) (K := K) r hr i M)‖ *
          ‖theta Fq K‖ ^ b
        ≤ 1 * (A * ρ ^ b) * ‖theta Fq K‖ ^ b :=
          mul_le_mul (mul_le_mul hb h1 (norm_nonneg _) zero_le_one) le_rfl
            (pow_nonneg (norm_nonneg _) _) (mul_nonneg zero_le_one (mul_nonneg hA (pow_nonneg hρ0 _)))
      _ = A * (ρ * ‖theta Fq K‖) ^ b := by rw [mul_pow]; ring
      _ ≤ A * (1 / 2) ^ b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hρ0 (norm_nonneg _)) hρq b) hA
  have hgeom : Summable (fun b : ℕ => A * (1 / 2 : ℝ) ^ b) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A
  exact Summable.of_norm (Summable.of_nonneg_of_le (fun b => norm_nonneg _) hterm hgeom)

/-- D9-E3 helper: `Drank r a` is monic of natDegree `a * Q^a` with `Q = q^r` (`r ≥ 1`). -/
private lemma d9e_drank_monic_deg (r : ℕ) (hr : 0 < r) (a : ℕ) :
    (CarlitzAxSchanuelB.Drank (Fq := Fq) r a).Monic ∧
    (CarlitzAxSchanuelB.Drank (Fq := Fq) r a).natDegree = a * (Fintype.card Fq ^ r) ^ a := by
  have hQ : 2 ≤ Fintype.card Fq ^ r :=
    le_trans Fintype.one_lt_card (Nat.le_self_pow hr.ne' _)
  induction a with
  | zero => simp [CarlitzAxSchanuelB.Drank]
  | succ a ih =>
    obtain ⟨hm, hd⟩ := ih
    have hN : 2 ≤ (Fintype.card Fq ^ r) ^ (a + 1) :=
      le_trans hQ (Nat.le_self_pow (Nat.succ_ne_zero a) _)
    have hXm : (Polynomial.X ^ ((Fintype.card Fq ^ r) ^ (a + 1)) - Polynomial.X :
        Polynomial Fq).Monic :=
      (Polynomial.monic_X_pow _).sub_of_left (by
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        exact_mod_cast (by omega : 1 < (Fintype.card Fq ^ r) ^ (a + 1)))
    have hXd : (Polynomial.X ^ ((Fintype.card Fq ^ r) ^ (a + 1)) - Polynomial.X :
        Polynomial Fq).natDegree = (Fintype.card Fq ^ r) ^ (a + 1) := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega),
        Polynomial.natDegree_X_pow]
    have hdef : CarlitzAxSchanuelB.Drank (Fq := Fq) r (a + 1) =
        (Polynomial.X ^ ((Fintype.card Fq ^ r) ^ (a + 1)) - Polynomial.X) *
          (CarlitzAxSchanuelB.Drank (Fq := Fq) r a) ^ (Fintype.card Fq ^ r) := rfl
    rw [hdef]
    refine ⟨hXm.mul (hm.pow _), ?_⟩
    rw [Polynomial.natDegree_mul hXm.ne_zero (pow_ne_zero _ hm.ne_zero),
      Polynomial.natDegree_pow, hXd, hd]
    ring

/-- D9-E3 helper: ultrametric sum bound (no multiplicity factor). -/
private lemma d9e_sum_le_aux {ι : Type*} [DecidableEq ι] [IsUltrametricDist K]
    (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      exact max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- D9-E3 helper: `‖P(θ)‖ ≤ q^{deg P}` for a polynomial `P` over `Fq`. -/
private lemma d9e_norm_ev_poly_le [IsUltrametricDist K] (E : Polynomial Fq) :
    ‖algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) E)‖ ≤
      (Fintype.card Fq : ℝ) ^ E.natDegree := by
  classical
  have hq1 : (1 : ℝ) ≤ (Fintype.card Fq : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := Fq)).le
  have hC : ∀ c : Fq, ‖algebraMap (RatFunc Fq) K
      (algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.C c))‖ ≤ 1 := by
    intro c
    have h : algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.C c) =
        algebraMap Fq (RatFunc Fq) c := by
      rw [IsScalarTower.algebraMap_apply Fq (Polynomial Fq) (RatFunc Fq) c,
        Polynomial.algebraMap_eq]
    rw [h]
    by_cases hc : c = 0
    · simp [hc]
    · exact (CinfField.norm_const (Fq := Fq) (K := K) c hc).le
  have hX : algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) =
      theta Fq K := rfl
  have hθ : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow E]
  simp only [map_sum, map_mul, map_pow, hX]
  refine d9e_sum_le_aux _ _ (pow_nonneg (by linarith) _) fun i hi => ?_
  rw [norm_mul, norm_pow, hθ]
  have hi' : i ≤ E.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc ‖algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq)
          (Polynomial.C (E.coeff i)))‖ * (Fintype.card Fq : ℝ) ^ i
      ≤ 1 * (Fintype.card Fq : ℝ) ^ i := mul_le_mul_of_nonneg_right (hC _) (by positivity)
    _ ≤ (Fintype.card Fq : ℝ) ^ E.natDegree := by
      rw [one_mul]; exact pow_le_pow_right₀ hq1 hi'

/-- D9-E3 helper: a monic polynomial `D` has `‖D(θ)‖ = q^{deg D}`. -/
private lemma d9e_norm_ev_monic [IsUltrametricDist K] (D : Polynomial Fq) (hD : D.Monic) :
    ‖algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) D)‖ =
      (Fintype.card Fq : ℝ) ^ D.natDegree := by
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := Fq))
  have hθ : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta
  set n := D.natDegree with hn
  have hdec : algebraMap (Polynomial Fq) (RatFunc Fq) D =
      algebraMap (Polynomial Fq) (RatFunc Fq) (D.eraseLead) + RatFunc.X ^ n := by
    conv_lhs => rw [← Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff D]
    rw [hD.leadingCoeff, map_add, ← Polynomial.X_pow_eq_monomial, map_pow]
    rfl
  have hlow : ‖algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) D.eraseLead)‖
      < (Fintype.card Fq : ℝ) ^ n := by
    rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero D with h | h
    · exact (d9e_norm_ev_poly_le (K := K) D.eraseLead).trans_lt
        (pow_lt_pow_right₀ hq1 h)
    · rw [h, map_zero, map_zero, norm_zero]
      positivity
  have hθn : ‖theta Fq K ^ n‖ = (Fintype.card Fq : ℝ) ^ n := by
    rw [norm_pow, hθ]
  rw [hdec, map_add, map_pow]
  have hX : algebraMap (RatFunc Fq) K (RatFunc.X) = theta Fq K := rfl
  rw [hX]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt (hlow.trans_eq hθn.symm)), hθn]
  exact max_eq_right hlow.le

/-- D9-E3 helper: `‖∂^{[b]}(D^{-1})(θ)‖ ≤ q^{-deg D}` for a monic `D ∈ Fq[t]`, from the
numerator form `∂^{[b]}(D^{-1}) = N_b / D^{b+1}` with `deg N_b ≤ b deg D`. -/
lemma d9e_norm_hasse_inv_le [IsUltrametricDist K] (D : Polynomial Fq) (hD : D.Monic)
    (b : ℕ) :
    ‖algebraMap (RatFunc Fq) K
        (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) b
          (algebraMap (Polynomial Fq) (RatFunc Fq) D)⁻¹)‖ ≤
      ((Fintype.card Fq : ℝ)⁻¹) ^ D.natDegree := by
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := Fq))
  have hq0 : (0 : ℝ) < (Fintype.card Fq : ℝ) := by linarith
  have hA0 : algebraMap (Polynomial Fq) (RatFunc Fq) D ≠ 0 :=
    (map_ne_zero_iff (algebraMap (Polynomial Fq) (RatFunc Fq))
      (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hD.ne_zero
  obtain ⟨N, hN, hdeg⟩ := CarlitzAxSchanuelB.exists_poly_hasseNumerator (Fq := Fq) b D
  rw [CarlitzAxSchanuelB.hasseDerivRat_inv_eq_numerator_div b _ hA0, hN, map_div₀, map_pow,
    norm_div, norm_pow, d9e_norm_ev_monic D hD]
  have hnum : ‖algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) N)‖ ≤
      (Fintype.card Fq : ℝ) ^ (b * D.natDegree) :=
    (d9e_norm_ev_poly_le (K := K) N).trans (pow_le_pow_right₀ hq1.le hdeg)
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (Fintype.card Fq : ℝ) ^ (b * D.natDegree) := hnum
    _ = ((Fintype.card Fq : ℝ)⁻¹) ^ D.natDegree *
        ((Fintype.card Fq : ℝ) ^ D.natDegree) ^ (b + 1) := by
      have hqn : (Fintype.card Fq : ℝ) ≠ 0 := ne_of_gt hq0
      have e1 : ((Fintype.card Fq : ℝ) ^ D.natDegree) ^ (b + 1) =
          (Fintype.card Fq : ℝ) ^ (b * D.natDegree) * (Fintype.card Fq : ℝ) ^ D.natDegree := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e1, inv_pow]
      field_simp

/-- D9-E3 helper: ultrametric geometric bound, where all constants are bounded by `β`
(no multiplicity factor, as the sum is ultrametric). -/
lemma d9e_geom_sum_max [IsUltrametricDist K] (c : K) (hc : c ≠ 0) (hc1 : ‖c⁻¹‖ ≤ 1)
    (N : ℕ) (α : ℕ → K) (β : ℝ) (hβ : 0 ≤ β) (hα : ∀ j ∈ Finset.range N, ‖α j‖ ≤ β) (n : ℕ) :
    ‖PowerSeries.coeff n (∑ j ∈ Finset.range N,
        PowerSeries.C (α j) * ((PowerSeries.C c - PowerSeries.X : PowerSeries K))⁻¹ ^ (j + 1))‖
      ≤ β * ‖c⁻¹‖ ^ n := by
  classical
  rw [map_sum]
  refine norm_sum_le_of_forall_le_aux _ _ (mul_nonneg hβ (pow_nonneg (norm_nonneg _) n))
    fun j hj => ?_
  rw [PowerSeries.coeff_C_mul, norm_mul]
  calc ‖α j‖ * ‖PowerSeries.coeff n (((PowerSeries.C c - PowerSeries.X : PowerSeries K))⁻¹ ^ (j + 1))‖
      ≤ β * (1 * ‖c⁻¹‖ ^ n) :=
        mul_le_mul (hα j hj) (d9e_inv_pow_bd c hc hc1 j n) (norm_nonneg _) hβ
    _ = β * ‖c⁻¹‖ ^ n := by ring

/-- D9-E3 helper (sorried analytic input, the superexponential decay in `M`). For `M ≥ 1` the
constants of `h_{i,M}` are `(∂^{[a]} D_{r,M-1}^{-1})^{Q}` with `Q = q^r` and `a ≤ m = i/Q`. Since
`∂^{[a]} c(θ)` for `c = D^{-1}` is bounded by `|D(θ)|^{-1}` (the Hasse derivatives of `D(θ+Z)` have
norms `≤ |D(θ)|`) and `deg D_{r,M-1} = (M-1) Q^{M-1}`, these constants have norm
`≤ q^{-(M-1) Q^M}`; the factors `(θ^{Q^M} - X)^{-(j+1)}` contribute `q^{-Q^M n}` at `X^n`, and
`hasseT k` only multiplies by binomials of norm `≤ 1`. The ultrametric sum over `j` costs nothing.
Proved from the helpers above (`d9e_norm_hasse_inv_le`, `d9e_geom_sum_max`). -/
lemma d9e_hM_norm_bound (r : ℕ) (hr : 0 < r) (i k M b : ℕ) :
    ‖PowerSeries.coeff b (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M))‖ ≤
      ((Fintype.card Fq : ℝ)⁻¹) ^ ((M - 1) * (Fintype.card Fq ^ r) ^ M +
        (Fintype.card Fq ^ r) ^ M * b)
  := by
  classical
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := Fq))
  have hq0 : (0 : ℝ) < (Fintype.card Fq : ℝ) := by linarith
  have hθne : theta Fq K ≠ 0 := by
    intro h
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h, norm_zero] at hn
    linarith
  have hc : theta Fq K ^ ((Fintype.card Fq ^ r) ^ M) ≠ 0 := pow_ne_zero _ hθne
  have hc1 : ‖(theta Fq K ^ ((Fintype.card Fq ^ r) ^ M))⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow, CinfField.norm_theta (Fq := Fq) (K := K)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1.le)
  have hρ : ‖(theta Fq K ^ ((Fintype.card Fq ^ r) ^ M))⁻¹‖ =
      ((Fintype.card Fq : ℝ)⁻¹) ^ ((Fintype.card Fq ^ r) ^ M) := by
    rw [norm_inv, norm_pow, CinfField.norm_theta (Fq := Fq) (K := K), inv_pow]
  have hρ0 : 0 ≤ ‖(theta Fq K ^ ((Fintype.card Fq ^ r) ^ M))⁻¹‖ := norm_nonneg _
  by_cases hM : M = 0
  · simp [d9e_h, hM] <;> positivity
  by_cases hd : Fintype.card Fq ^ r ∣ i
  swap
  · simp [d9e_h, hM, hd] <;> positivity
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ,
      β = ((Fintype.card Fq : ℝ)⁻¹) ^ ((M - 1) * (Fintype.card Fq ^ r) ^ M) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβdef]; positivity
  have hdeg := d9e_drank_monic_deg (Fq := Fq) r hr (M - 1)
  have hQM : (Fintype.card Fq ^ r) ^ M = (Fintype.card Fq ^ r) ^ (M - 1) * (Fintype.card Fq ^ r) := by
    rw [← pow_succ]
    congr 1
    omega
  have hconst : ∀ a : ℕ,
      ‖algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a
        (d9e_c (Fq := Fq) r (M - 1)))‖ ≤
        ((Fintype.card Fq : ℝ)⁻¹) ^ ((M - 1) * (Fintype.card Fq ^ r) ^ (M - 1)) := by
    intro a
    have hcM : d9e_c (Fq := Fq) r (M - 1) =
        (algebraMap (Polynomial Fq) (RatFunc Fq)
          (CarlitzAxSchanuelB.Drank (Fq := Fq) r (M - 1)))⁻¹ := rfl
    rw [hcM]
    have := d9e_norm_hasse_inv_le (K := K) _ hdeg.1 a
    rwa [hdeg.2] at this
  have hpowb : ∀ a : ℕ,
      ‖algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a
        (d9e_c (Fq := Fq) r (M - 1))) ^ (Fintype.card Fq ^ r)‖ ≤ β := by
    intro a
    rw [norm_pow, hβdef]
    calc _ ≤ (((Fintype.card Fq : ℝ)⁻¹) ^ ((M - 1) * (Fintype.card Fq ^ r) ^ (M - 1))) ^
          (Fintype.card Fq ^ r) := pow_le_pow_left₀ (norm_nonneg _) (hconst a) _
      _ = ((Fintype.card Fq : ℝ)⁻¹) ^ ((M - 1) * (Fintype.card Fq ^ r) ^ M) := by
        rw [← pow_mul, hQM, mul_assoc]
  have hsb : ∀ (j a : ℕ),
      ‖(-1 : K) ^ j * (algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a
        (d9e_c (Fq := Fq) r (M - 1))) ^ (Fintype.card Fq ^ r))‖ ≤ β := by
    intro j a
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hpowb a
  have hcoef : ∀ n : ℕ, ‖PowerSeries.coeff n (d9e_h (Fq := Fq) (K := K) r hr i M)‖ ≤
      β * ‖(theta Fq K ^ ((Fintype.card Fq ^ r) ^ M))⁻¹‖ ^ n := by
    intro n
    simp only [d9e_h, if_neg hM, if_pos hd]
    exact d9e_geom_sum_max _ hc hc1 _ _ β hβ0 (fun j _ => hsb j _) n
  rw [coeff_hasseT, norm_mul]
  have hch : ‖(((b + k).choose k : ℕ) : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
  calc ‖(((b + k).choose k : ℕ) : K)‖ *
        ‖PowerSeries.coeff (b + k) (d9e_h (Fq := Fq) (K := K) r hr i M)‖
      ≤ 1 * (β * ‖(theta Fq K ^ ((Fintype.card Fq ^ r) ^ M))⁻¹‖ ^ (b + k)) :=
        mul_le_mul hch (hcoef _) (norm_nonneg _) zero_le_one
    _ ≤ β * ‖(theta Fq K ^ ((Fintype.card Fq ^ r) ^ M))⁻¹‖ ^ b := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hc1 (Nat.le_add_right b k)) hβ0
    _ = _ := by rw [hβdef, hρ, ← pow_mul ((Fintype.card Fq : ℝ)⁻¹), ← pow_add]

/-- D9-E3 helper: the sequence `M ↦ x^{(M-1) Q^M} U^{Q^M}` is summable when `x ≤ 1/2`, `Q ≥ 2`. -/
private lemma d9e_a_summable {x U : ℝ} (hx0 : 0 ≤ x) (hxh : x ≤ 1 / 2) (hU : 0 ≤ U)
    (Q : ℕ) (hQ : 2 ≤ Q) :
    Summable (fun M : ℕ => x ^ ((M - 1) * Q ^ M) * U ^ (Q ^ M)) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt U (by norm_num : (1 : ℝ) < 2)
  have hMQ : ∀ M : ℕ, M ≤ Q ^ M := fun M =>
    le_trans (M.lt_two_pow_self).le (Nat.pow_le_pow_left hQ M)
  have hbound : ∀ M : ℕ, n + 2 ≤ M → x ^ ((M - 1) * Q ^ M) * U ^ (Q ^ M) ≤ (1 / 2) ^ M := by
    intro M hM
    have hy : x ^ (M - 1) * U ≤ 1 / 2 := by
      calc x ^ (M - 1) * U ≤ (1 / 2) ^ (M - 1) * U :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxh _) hU
        _ ≤ (1 / 2) ^ (n + 1) * U :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hU
        _ ≤ (1 / 2) ^ (n + 1) * 2 ^ n := mul_le_mul_of_nonneg_left hn.le (by positivity)
        _ = 1 / 2 := by
          rw [pow_succ, mul_assoc, mul_comm (1 / 2 : ℝ) (2 ^ n), ← mul_assoc, ← mul_pow]; norm_num
    have hpow : (x ^ (M - 1) * U) ^ (Q ^ M) ≤ (1 / 2) ^ (Q ^ M) :=
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg hx0 _) hU) hy _
    calc x ^ ((M - 1) * Q ^ M) * U ^ (Q ^ M) = (x ^ (M - 1) * U) ^ (Q ^ M) := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (1 / 2) ^ (Q ^ M) := hpow
      _ ≤ (1 / 2) ^ M := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hMQ M)
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + (n + 2))) :=
    (summable_nat_add_iff (n + 2)).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine (summable_nat_add_iff (n + 2)).mp
    (Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hU _))
      (fun k => hbound _ (by omega)) hgeo)

set_option maxHeartbeats 1000000 in
/-- D9-E3 helper (joint summability of the `(M, b)` family). For fixed `u ∈ K`, the family
`(M, b) ↦ coeff_b(hasseT k h_{i,M}) θ^b u^{Q^M}` is summable on `ℕ × ℕ`: the norm of the term is
bounded by `x^{(M-1)Q^M} |u|^{Q^M} · x^b` with `x = q^{-1}` (from `d9e_hM_norm_bound`, and
`x^{Q^M b} q^b ≤ x^b` since `Q^M ≥ 2`), a product of two summable families. -/
lemma d9e_joint_summable (r : ℕ) (hr : 0 < r) (i k : ℕ) (u : K) :
    Summable (fun p : ℕ × ℕ => PowerSeries.coeff p.2
        (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i p.1)) * theta Fq K ^ p.2 *
          u ^ ((Fintype.card Fq ^ r) ^ p.1)) := by
  classical
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
  have hθ : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta (Fq := Fq)
  have hN2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hE2 : 2 ≤ Fintype.card Fq ^ r := le_trans hN2 (Nat.le_self_pow hr.ne' _)
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hq0 : (0 : ℝ) < (Fintype.card Fq : ℝ) := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (Fintype.card Fq : ℝ)⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hq2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hxh : x ≤ 1 / 2 := by
    rw [hx, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hq2
  have hxq : x * (Fintype.card Fq : ℝ) = 1 := by rw [hx]; exact inv_mul_cancel₀ hq0.ne'
  have hU : 0 ≤ ‖u‖ := norm_nonneg _
  have hA := d9e_a_summable hx0 hxh hU (Fintype.card Fq ^ r) hE2
  have hbound : ∀ p : ℕ × ℕ,
      ‖PowerSeries.coeff p.2 (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i p.1)) * theta Fq K ^ p.2 *
          u ^ ((Fintype.card Fq ^ r) ^ p.1)‖ ≤
        (x ^ ((p.1 - 1) * (Fintype.card Fq ^ r) ^ p.1) * ‖u‖ ^ ((Fintype.card Fq ^ r) ^ p.1)) *
          x ^ p.2 := by
    rintro ⟨M, b⟩
    by_cases hM : M = 0
    · subst hM
      have h0 : d9e_h (Fq := Fq) (K := K) r hr i 0 = 0 := by simp [d9e_h]
      simp only [h0, coeff_hasseT, map_zero, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hU _)) (pow_nonneg hx0 _)
    · have h1 := d9e_hM_norm_bound (Fq := Fq) (K := K) r hr i k M b
      rw [← hx] at h1
      rw [norm_mul, norm_mul, norm_pow, norm_pow, hθ]
      have hQ2 : 2 ≤ (Fintype.card Fq ^ r) ^ M := le_trans hE2 (Nat.le_self_pow hM _)
      have hkey : x ^ ((Fintype.card Fq ^ r) ^ M * b) * (Fintype.card Fq : ℝ) ^ b ≤ x ^ b := by
        have h2 : x ^ ((Fintype.card Fq ^ r) ^ M * b) ≤ x ^ (2 * b) :=
          pow_le_pow_of_le_one hx0 (by linarith) (Nat.mul_le_mul_right b hQ2)
        have h3 : x ^ (2 * b) * (Fintype.card Fq : ℝ) ^ b = x ^ b := by
          rw [two_mul, pow_add, mul_assoc, ← mul_pow, hxq, one_pow, mul_one]
        calc x ^ ((Fintype.card Fq ^ r) ^ M * b) * (Fintype.card Fq : ℝ) ^ b
            ≤ x ^ (2 * b) * (Fintype.card Fq : ℝ) ^ b :=
              mul_le_mul_of_nonneg_right h2 (pow_nonneg hq0.le _)
          _ = x ^ b := h3
      calc ‖PowerSeries.coeff b (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M))‖ *
            (Fintype.card Fq : ℝ) ^ b * ‖u‖ ^ ((Fintype.card Fq ^ r) ^ M)
          ≤ x ^ ((M - 1) * (Fintype.card Fq ^ r) ^ M + (Fintype.card Fq ^ r) ^ M * b) *
              (Fintype.card Fq : ℝ) ^ b * ‖u‖ ^ ((Fintype.card Fq ^ r) ^ M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0.le _))
              (pow_nonneg hU _)
        _ = x ^ ((M - 1) * (Fintype.card Fq ^ r) ^ M) *
              (x ^ ((Fintype.card Fq ^ r) ^ M * b) * (Fintype.card Fq : ℝ) ^ b) *
              ‖u‖ ^ ((Fintype.card Fq ^ r) ^ M) := by rw [pow_add]; ring
        _ ≤ x ^ ((M - 1) * (Fintype.card Fq ^ r) ^ M) * x ^ b * ‖u‖ ^ ((Fintype.card Fq ^ r) ^ M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey (pow_nonneg hx0 _))
              (pow_nonneg hU _)
        _ = _ := by ring
  have hS : Summable (fun p : ℕ × ℕ =>
      (x ^ ((p.1 - 1) * (Fintype.card Fq ^ r) ^ p.1) * ‖u‖ ^ ((Fintype.card Fq ^ r) ^ p.1)) *
        x ^ p.2) :=
    Summable.mul_of_nonneg hA (summable_geometric_of_lt_one hx0 (by linarith))
      (fun M => mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hU _))
      (fun b => pow_nonneg hx0 _)
  exact Summable.of_norm (Summable.of_nonneg_of_le (fun p => norm_nonneg _) hbound hS)

/-- Helper for E2: the `q^r`-power Frobenius commutes with `tsum` on a summable sequence in `K`. -/
private lemma d9e_tsum_pow_Q (r : ℕ) (f : ℕ → K) (hf : Summable f) :
    Summable (fun m : ℕ => (f m) ^ (Fintype.card Fq ^ r)) ∧
      (∑' m, f m) ^ (Fintype.card Fq ^ r) = ∑' m, (f m) ^ (Fintype.card Fq ^ r) := by
  classical
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
  obtain ⟨k, hk⟩ := d9e_Q_pow_eq_charPow (Fq := Fq) r 1
  have hQ : Fintype.card Fq ^ r = ringChar Fq ^ k := by simpa using hk
  haveI : Fact (Nat.Prime (ringChar Fq)) :=
    ⟨Or.resolve_right (CharP.char_is_prime_or_zero Fq (ringChar Fq))
      (CharP.char_ne_zero_of_finite Fq (ringChar Fq))⟩
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  haveI : CharP K (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
  let g : K →+ K :=
    { toFun := fun x => x ^ (ringChar Fq ^ k)
      map_zero' := by
        have hpos : 0 < ringChar Fq ^ k := pow_pos (Fact.out : Nat.Prime (ringChar Fq)).pos k
        rw [zero_pow hpos.ne']
      map_add' := fun x y => add_pow_char_pow x y (ringChar Fq) k }
  have hcont : Continuous g := by
    change Continuous (fun x : K => x ^ (ringChar Fq ^ k))
    exact continuous_pow _
  have hmap := hf.hasSum.map g hcont
  rw [hQ]
  constructor
  · simpa [g, Function.comp_def] using hmap.summable
  · have hts := hmap.tsum_eq
    simpa [g, Function.comp_def] using hts.symm

/-- Helper for E2: summability of the `M`-sequence `coeff_b(h_{n,M}) u^{Q^M}`, obtained as a
slice of `d9e_joint_summable`. -/
private lemma d9e_h_summable_v (r : ℕ) (hr : 0 < r) (n b : ℕ) (u : K) :
    Summable (fun M : ℕ => PowerSeries.coeff b
      (d9e_h (Fq := Fq) (K := K) r hr n M) * u ^ ((Fintype.card Fq ^ r) ^ M)) := by
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
  have hjoint := d9e_joint_summable (Fq := Fq) (K := K) r hr n 0 u
  have hslice : Summable (fun M : ℕ => PowerSeries.coeff b
      (hasseT 0 (d9e_h (Fq := Fq) (K := K) r hr n M)) * theta Fq K ^ b *
        u ^ ((Fintype.card Fq ^ r) ^ M)) :=
    hjoint.comp_injective (i := fun M : ℕ => (M, b))
      (by intro x y h; exact (Prod.mk.inj h).1)
  have hθne : theta Fq K ≠ 0 := by
    intro h
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h, norm_zero] at hn
    have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
      exact_mod_cast Fintype.card_pos
    linarith
  have hθpow : (theta Fq K ^ b) ≠ 0 := pow_ne_zero b hθne
  have hscaled := hslice.mul_left ((theta Fq K ^ b)⁻¹)
  refine hscaled.congr ?_
  intro M
  rw [d9e_hasseT_zero]
  field_simp [hθpow]

/-- Helper for E2: the rank-`r` exponential series indexed by powers `Q^M` is summable. -/
lemma d9e_summable_expRank_powers (r : ℕ) (hr : 0 < r) (a : ℕ) (z : K) :
    Summable (fun M : ℕ => algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a
        ((Fintype.card Fq ^ r) ^ M)) *
        z ^ ((Fintype.card Fq ^ r) ^ M)) := by
  classical
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hQ2 : 2 ≤ Fintype.card Fq ^ r :=
    le_trans Fintype.one_lt_card (Nat.le_self_pow hr.ne' _)
  let x : ℝ := (Fintype.card Fq : ℝ)⁻¹
  have hx0 : 0 ≤ x := by positivity
  have hqreal2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hxh : x ≤ 1 / 2 := by
    dsimp [x]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hqreal2
  have hU : 0 ≤ x * ‖z‖ := mul_nonneg hx0 (norm_nonneg _)
  have hA := d9e_a_summable hx0 hxh hU (Fintype.card Fq ^ r) hQ2
  refine Summable.of_norm_bounded_eventually_nat hA (Filter.eventually_atTop.mpr ⟨1, ?_⟩)
  intro M hM
  rw [norm_mul, norm_pow]
  have hD := d9e_drank_monic_deg (Fq := Fq) r hr M
  have hcoef : algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a
        ((Fintype.card Fq ^ r) ^ M)) =
      algebraMap (RatFunc Fq) K
        (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a (d9e_c (Fq := Fq) r M)) := by
    have h := congrArg (algebraMap (RatFunc Fq) K)
      (CarlitzAxSchanuelB.expRankCoeff_eq_of_pow (Fq := Fq) r hr a M)
    simpa [CarlitzAxSchanuelB.qRank, d9e_c] using h
  have hC : ‖algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a
        ((Fintype.card Fq ^ r) ^ M))‖ ≤
      x ^ (M * (Fintype.card Fq ^ r) ^ M) := by
    rw [hcoef]
    have hcM : d9e_c (Fq := Fq) r M =
        (algebraMap (Polynomial Fq) (RatFunc Fq)
          (CarlitzAxSchanuelB.Drank (Fq := Fq) r M))⁻¹ := rfl
    rw [hcM]
    have := d9e_norm_hasse_inv_le (K := K)
      (CarlitzAxSchanuelB.Drank (Fq := Fq) r M) hD.1 a
    dsimp [x]
    rwa [hD.2] at this
  calc ‖algebraMap (RatFunc Fq) K
        (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a
          ((Fintype.card Fq ^ r) ^ M))‖ * ‖z‖ ^ ((Fintype.card Fq ^ r) ^ M)
      ≤ x ^ (M * (Fintype.card Fq ^ r) ^ M) *
          ‖z‖ ^ ((Fintype.card Fq ^ r) ^ M) :=
        mul_le_mul_of_nonneg_right hC (pow_nonneg (norm_nonneg _) _)
    _ = x ^ ((M - 1) * (Fintype.card Fq ^ r) ^ M) *
          (x * ‖z‖) ^ ((Fintype.card Fq ^ r) ^ M) := by
        have hexp : M * (Fintype.card Fq ^ r) ^ M =
            (M - 1) * (Fintype.card Fq ^ r) ^ M + (Fintype.card Fq ^ r) ^ M := by
          nth_rewrite 1 [← Nat.sub_add_cancel hM]
          rw [add_mul, one_mul]
        rw [hexp, pow_add, mul_pow]
        ring

/-- Helper for E2: rewrite `carlitzRankHyperExp` as a sum over the relevant powers `Q^M`. -/
private lemma d9e_hyperExp_pow_eq (r : ℕ) (hr : 0 < r) (a : ℕ) (z : K) :
    carlitzRankHyperExp (Fq := Fq) r a z =
      ∑' M : ℕ, algebraMap (RatFunc Fq) K
        (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a
          ((Fintype.card Fq ^ r) ^ M)) *
        z ^ ((Fintype.card Fq ^ r) ^ M) := by
  classical
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
  let Q : ℕ := Fintype.card Fq ^ r
  have hq : 2 ≤ CarlitzAxSchanuelB.qRank (Fq := Fq) r := by
    dsimp [CarlitzAxSchanuelB.qRank, Q]
    exact le_trans Fintype.one_lt_card (Nat.le_self_pow hr.ne' _)
  let f : ℕ → K := fun m => algebraMap (RatFunc Fq) K
    (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a m) * z ^ m
  have hsupp : Function.support f ⊆
      Set.range (fun M : ℕ => CarlitzAxSchanuelB.qRank (Fq := Fq) r ^ M) := by
    intro m hm
    by_contra hnot
    have hnot' : ¬ ∃ M : ℕ, m = CarlitzAxSchanuelB.qRank (Fq := Fq) r ^ M := by
      rintro ⟨M, rfl⟩
      exact hnot ⟨M, rfl⟩
    have hzero : CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a m = 0 :=
      CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow r a m hnot'
    exact hm (by simp [f, hzero])
  unfold carlitzRankHyperExp
  change (∑' m, f m) = _
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  rw [tsum_range f (fun x y h => Nat.pow_right_injective hq h)]
  apply tsum_congr
  intro M
  dsimp [f, Q, CarlitzAxSchanuelB.qRank]

/-- Helper for E2: coefficient extraction commutes with `if` on power series. -/
private lemma d9e_coeff_ite {b : ℕ} {P : Prop} [Decidable P]
    (f g : PowerSeries K) :
    PowerSeries.coeff b (if P then f else g) =
      if P then PowerSeries.coeff b f else PowerSeries.coeff b g := by
  split_ifs <;> rfl

/-- Helper for E2: coefficient of `(X - C c) * f`. -/
private lemma d9e_coeff_X_sub_C_mul (c : K) (b : ℕ) (f : PowerSeries K) :
    PowerSeries.coeff b ((PowerSeries.X - PowerSeries.C c) * f) =
      (if b = 0 then 0 else PowerSeries.coeff (b - 1) f) -
        c * PowerSeries.coeff b f := by
  rw [sub_mul, map_sub, PowerSeries.coeff_C_mul]
  by_cases hb : b = 0
  · subst b
    simp [PowerSeries.coeff_zero_X_mul]
  · obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    simp [PowerSeries.coeff_succ_X_mul]

/-- Helper for E2: Frobenius power of the `M`-sum, shifted in the exponent. -/
private lemma d9e_pow_tsum_shift (r : ℕ) (hr : 0 < r) (i b : ℕ) (u : K) :
    Summable (fun M : ℕ => (PowerSeries.coeff b
        (d9e_h (Fq := Fq) (K := K) r hr i M)) ^ (Fintype.card Fq ^ r) *
          u ^ ((Fintype.card Fq ^ r) ^ (M + 1))) ∧
      (∑' M : ℕ, PowerSeries.coeff b
          (d9e_h (Fq := Fq) (K := K) r hr i M) *
            u ^ ((Fintype.card Fq ^ r) ^ M)) ^ (Fintype.card Fq ^ r) =
        ∑' M : ℕ, (PowerSeries.coeff b
          (d9e_h (Fq := Fq) (K := K) r hr i M)) ^ (Fintype.card Fq ^ r) *
            u ^ ((Fintype.card Fq ^ r) ^ (M + 1)) := by
  classical
  let Q : ℕ := Fintype.card Fq ^ r
  have hsum := d9e_h_summable_v (Fq := Fq) (K := K) r hr i b u
  have hpow := d9e_tsum_pow_Q (Fq := Fq) (K := K) r
    (fun M : ℕ => PowerSeries.coeff b
      (d9e_h (Fq := Fq) (K := K) r hr i M) * u ^ (Q ^ M)) hsum
  have hterm : ∀ M : ℕ, (PowerSeries.coeff b
      (d9e_h (Fq := Fq) (K := K) r hr i M) * u ^ (Q ^ M)) ^ Q =
      (PowerSeries.coeff b (d9e_h (Fq := Fq) (K := K) r hr i M)) ^ Q *
        u ^ (Q ^ (M + 1)) := by
    intro M
    rw [mul_pow]
    congr 1
    change (u ^ (Q ^ M)) ^ Q = u ^ (Q ^ (M + 1))
    rw [← pow_mul, pow_succ]
  refine ⟨?_, ?_⟩
  · exact hpow.1.congr hterm
  · rw [hpow.2]
    exact tsum_congr hterm

/-- Helper for E2: summability and `tsum` of the scalar `d9e_d` series. -/
private lemma d9e_d_tsum_eq (r : ℕ) (hr : 0 < r) (n : ℕ) (u : K)
    (hQn : Fintype.card Fq ^ r ∣ n) :
    Summable (fun M : ℕ => d9e_d (Fq := Fq) (K := K) r (M + 1) n *
        u ^ ((Fintype.card Fq ^ r) ^ (M + 1))) ∧
      ∑' M : ℕ, d9e_d (Fq := Fq) (K := K) r (M + 1) n *
        u ^ ((Fintype.card Fq ^ r) ^ (M + 1)) =
      (carlitzRankHyperExp (Fq := Fq) r (n / (Fintype.card Fq ^ r)) u) ^
        (Fintype.card Fq ^ r) := by
  classical
  let Q : ℕ := Fintype.card Fq ^ r
  have hsum := d9e_summable_expRank_powers (Fq := Fq) (K := K) r hr
    (n / Q) u
  have hpow := d9e_tsum_pow_Q (Fq := Fq) (K := K) r
    (fun M : ℕ => algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r (n / Q) (Q ^ M)) *
        u ^ (Q ^ M)) hsum
  have hterm : ∀ M : ℕ, (algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r (n / Q) (Q ^ M)) *
        u ^ (Q ^ M)) ^ Q =
      d9e_d (Fq := Fq) (K := K) r (M + 1) n * u ^ (Q ^ (M + 1)) := by
    intro M
    rw [mul_pow]
    have hexp : algebraMap (RatFunc Fq) K
        (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r (n / Q) (Q ^ M)) =
        algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (n / Q)
            (d9e_c (Fq := Fq) r M)) := by
      have h := congrArg (algebraMap (RatFunc Fq) K)
        (CarlitzAxSchanuelB.expRankCoeff_eq_of_pow (Fq := Fq) r hr (n / Q) M)
      simpa [Q, CarlitzAxSchanuelB.qRank, d9e_c] using h
    rw [hexp]
    have hd : d9e_d (Fq := Fq) (K := K) r (M + 1) n =
        (algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) (n / Q)
            (d9e_c (Fq := Fq) r M))) ^ Q := by
      simp [d9e_d, Q, hQn, Nat.add_sub_cancel]
    rw [hd]
    congr 1
    change (u ^ (Q ^ M)) ^ Q = u ^ (Q ^ (M + 1))
    rw [← pow_mul, pow_succ]
  refine ⟨?_, ?_⟩
  · exact hpow.1.congr hterm
  · rw [d9e_hyperExp_pow_eq (Fq := Fq) (K := K) r hr (n / Q) u]
    rw [hpow.2]
    exact tsum_congr (fun M => (hterm M).symm)

/-- Helper for E2: coefficient formula at `n = 0`. -/
private lemma d9e_h_zero_coeff (r : ℕ) (hr : 0 < r) (k b : ℕ) :
    PowerSeries.coeff b (d9e_h (Fq := Fq) (K := K) r hr 0 (k + 1)) =
      d9e_d (Fq := Fq) (K := K) r (k + 1) 0 *
        ((theta Fq K ^ ((Fintype.card Fq ^ r) ^ (k + 1)))⁻¹) ^ (b + 1) := by
  classical
  let Q : ℕ := Fintype.card Fq ^ r
  have hθne : theta Fq K ≠ 0 := by
    intro h
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h, norm_zero] at hn
    have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
      exact_mod_cast Fintype.card_pos
    linarith
  have hsum := d9e_h_eq_sum (Fq := Fq) (K := K) r hr (k + 1) 0 (by omega)
  have hmul0 : Q * 0 = 0 := by simp
  have hEq : d9e_h (Fq := Fq) (K := K) r hr 0 (k + 1) =
      PowerSeries.C (d9e_d (Fq := Fq) (K := K) r (k + 1) 0) *
        ((PowerSeries.C (theta Fq K ^ (Q ^ (k + 1))) - PowerSeries.X)⁻¹) := by
    rw [← hmul0, hsum]
    -- simplify the single term j = 0
    have hterm : (∑ j ∈ Finset.range (0 / Q ^ (k + 1 - 1) + 1),
        PowerSeries.C (((-1 : K) ^ j) *
          ((algebraMap (RatFunc Fq) K
            (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq)
              (0 - j * Q ^ (k + 1 - 1))
              (d9e_c (Fq := Fq) r (k + 1 - 1)))) ^ Q)) *
        (((PowerSeries.C (theta Fq K ^ (Q ^ (k + 1))) -
            PowerSeries.X)⁻¹) ^ (j + 1))) =
        PowerSeries.C (d9e_d (Fq := Fq) (K := K) r (k + 1) 0) *
          ((PowerSeries.C (theta Fq K ^ (Q ^ (k + 1))) - PowerSeries.X)⁻¹) := by
      rw [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton]
      have hsub : k + 1 - 1 = k := by omega
      have hd : d9e_d (Fq := Fq) (K := K) r (k + 1) 0 =
          (algebraMap (RatFunc Fq) K
            (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) 0
              (d9e_c (Fq := Fq) r k))) ^ Q := by
        unfold d9e_d
        rw [if_pos (dvd_zero Q)]
        rw [Nat.zero_div]
        have hsub' : k + 1 - 1 = k := by omega
        rw [hsub']
      rw [hd]
      simp [hsub]
    exact hterm
  rw [hEq, PowerSeries.coeff_C_mul]
  have hA : theta Fq K ^ (Q ^ (k + 1)) ≠ 0 := pow_ne_zero _ hθne
  rw [d9e_inv_shift_eq (theta Fq K ^ (Q ^ (k + 1))) hA, PowerSeries.coeff_mk]

/-- Helper for E2: decomposition of the initial column at `n = 0`. -/
private lemma d9e_H_zero_decomp (r : ℕ) (hr : 0 < r)
    (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)
    (u : K) (b : ℕ) :
    PowerSeries.coeff b (H u 0) =
      ∑' M : ℕ, PowerSeries.coeff b
        (d9e_h (Fq := Fq) (K := K) r hr 0 M) * u ^ ((Fintype.card Fq ^ r) ^ M) := by
  classical
  let Q : ℕ := Fintype.card Fq ^ r
  let φ := carlitzRankData (Fq := Fq) (K := K) r hr
  have hθne : theta Fq K ≠ 0 := by
    intro h
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h, norm_zero] at hn
    have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
      exact_mod_cast Fintype.card_pos
    linarith
  have hsummM := d9e_h_summable_v (Fq := Fq) (K := K) r hr 0 b u
  rw [hsummM.tsum_eq_zero_add]
  have hzero : PowerSeries.coeff b
      (d9e_h (Fq := Fq) (K := K) r hr 0 0) *
        u ^ ((Fintype.card Fq ^ r) ^ 0) = 0 := by
    simp [d9e_h]
  rw [hzero, zero_add]
  -- left side
  have hG : H u 0 = coeffPow Q (φ.fSeries u) := by
    rw [hH0 u]
    simp [DrinfeldData.Gcol, φ, carlitzRankData, DrinfeldData.Q0, Q]
  rw [hG]
  unfold coeffPow
  rw [PowerSeries.coeff_mk]
  have hfcoeff : PowerSeries.coeff b (φ.fSeries u) =
      φ.expVal (u / theta Fq K ^ (b + 1)) := by
    unfold DrinfeldData.fSeries DrinfeldData.expVal addConst
    rw [PowerSeries.coeff_mk]
    congr 1
    funext m
    dsimp [DrinfeldData.funCoeff]
    rw [div_pow, ← pow_mul, mul_comm (b + 1), pow_mul]
    ring
  rw [hfcoeff]
  rw [← carlitzRankHyperExp_zero_eq_expVal (Fq := Fq) (K := K) r hr
    (u / theta Fq K ^ (b + 1))]
  rw [d9e_hyperExp_pow_eq (Fq := Fq) (K := K) r hr 0 (u / theta Fq K ^ (b + 1))]
  have hsumW := d9e_summable_expRank_powers (Fq := Fq) (K := K) r hr 0
    (u / theta Fq K ^ (b + 1))
  have hpowW := d9e_tsum_pow_Q (Fq := Fq) (K := K) r
    (fun M : ℕ => algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r 0 (Q ^ M)) *
        (u / theta Fq K ^ (b + 1)) ^ (Q ^ M)) hsumW
  rw [hpowW.2]
  apply tsum_congr
  intro M
  rw [mul_pow, d9e_h_zero_coeff (Fq := Fq) (K := K) r hr M b]
  have hA : algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r 0 (Q ^ M)) =
      algebraMap (RatFunc Fq) K (d9e_c (Fq := Fq) r M) := by
    have h := congrArg (algebraMap (RatFunc Fq) K)
      (CarlitzAxSchanuelB.expRankCoeff_eq_of_pow (Fq := Fq) r hr 0 M)
    simpa [Q, CarlitzAxSchanuelB.qRank, d9e_c,
      CarlitzAxSchanuelB.hasseDerivRat_zero] using h
  have hd0 : d9e_d (Fq := Fq) (K := K) r (M + 1) 0 =
      (algebraMap (RatFunc Fq) K (d9e_c (Fq := Fq) r M)) ^ Q := by
    simp [d9e_d, Q, CarlitzAxSchanuelB.hasseDerivRat_zero, Nat.add_sub_cancel]
  rw [hA, hd0]
  have hbase : ((theta Fq K ^ (b + 1))⁻¹) ^ (Q ^ (M + 1)) =
      ((theta Fq K ^ (Q ^ (M + 1)))⁻¹) ^ (b + 1) := by
    rw [inv_pow, inv_pow]
    congr 1
    rw [← pow_mul]
    conv_rhs => rw [← pow_mul]
    rw [mul_comm]
  have hpart : ((u / theta Fq K ^ (b + 1)) ^ (Q ^ M)) ^ Q =
      ((theta Fq K ^ (Q ^ (M + 1)))⁻¹) ^ (b + 1) * u ^ (Q ^ (M + 1)) := by
    rw [← pow_mul, (pow_succ Q M).symm, div_eq_mul_inv, mul_pow, hbase]
    ring
  rw [hpart]
  ring

/-- Helper for E2: shifting the `M`-tsum at `n = 0` (the `M = 0` term vanishes). -/
private lemma d9e_h_tsum_shift (r : ℕ) (hr : 0 < r) (i b : ℕ) (u : K) :
    ∑' M : ℕ, PowerSeries.coeff b
        (d9e_h (Fq := Fq) (K := K) r hr i (M + 1)) *
          u ^ ((Fintype.card Fq ^ r) ^ (M + 1)) =
      ∑' M : ℕ, PowerSeries.coeff b
        (d9e_h (Fq := Fq) (K := K) r hr i M) *
          u ^ ((Fintype.card Fq ^ r) ^ M) := by
  have hs := d9e_h_summable_v (Fq := Fq) (K := K) r hr i b u
  have hz : PowerSeries.coeff b
      (d9e_h (Fq := Fq) (K := K) r hr i 0) *
        u ^ ((Fintype.card Fq ^ r) ^ 0) = 0 := by
    simp [d9e_h]
  have hh := hs.tsum_eq_zero_add
  rw [hz, zero_add] at hh
  exact hh.symm

/-- Helper for E2: the `M`-sum of `d9e_h` coefficients satisfies the coefficient recurrence
obtained from the shifted recursion. -/
private lemma d9e_F_rec_coeff (r : ℕ) (hr : 0 < r) (n b : ℕ) (hn : n ≠ 0) (u : K) :
    (if b = 0 then (0 : K) else
        ∑' M : ℕ, PowerSeries.coeff (b - 1)
          (d9e_h (Fq := Fq) (K := K) r hr n M) *
            u ^ ((Fintype.card Fq ^ r) ^ M)) -
      theta Fq K ^ (Fintype.card Fq ^ r) *
        (∑' M : ℕ, PowerSeries.coeff b
          (d9e_h (Fq := Fq) (K := K) r hr n M) *
            u ^ ((Fintype.card Fq ^ r) ^ M)) =
    (if Fintype.card Fq ^ r ≤ n then
        ∑' M : ℕ, PowerSeries.coeff b
          (d9e_h (Fq := Fq) (K := K) r hr (n - Fintype.card Fq ^ r) M) *
            u ^ ((Fintype.card Fq ^ r) ^ M) else 0) +
    (if Fintype.card Fq ^ r ∣ n then
        ((∑' M : ℕ, PowerSeries.coeff b
          (d9e_h (Fq := Fq) (K := K) r hr (n / Fintype.card Fq ^ r) M) *
            u ^ ((Fintype.card Fq ^ r) ^ M)) ^ (Fintype.card Fq ^ r) -
          (if b = 0 then
            (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u) ^
              (Fintype.card Fq ^ r) else 0))
      else 0) := by
  classical
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
  let Q : ℕ := Fintype.card Fq ^ r
  let F : ℕ → ℕ → K := fun i j =>
    ∑' M : ℕ, PowerSeries.coeff j
      (d9e_h (Fq := Fq) (K := K) r hr i M) * u ^ (Q ^ M)
  have hθne : theta Fq K ≠ 0 := by
    intro h
    have hn0 := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h, norm_zero] at hn0
    have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
      exact_mod_cast Fintype.card_pos
    linarith
  change (if b = 0 then (0 : K) else F n (b - 1)) - theta Fq K ^ Q * F n b =
    (if Q ≤ n then F (n - Q) b else 0) +
      (if Q ∣ n then F (n / Q) b ^ Q -
        (if b = 0 then
          (carlitzRankHyperExp (Fq := Fq) r (n / Q) u) ^ Q else 0) else 0)
  have hstep : ∀ M : ℕ,
      (if b = 0 then (0 : K) else PowerSeries.coeff (b - 1)
          (d9e_h (Fq := Fq) (K := K) r hr n (M + 1))) *
            u ^ (Q ^ (M + 1)) -
        theta Fq K ^ Q * (PowerSeries.coeff b
          (d9e_h (Fq := Fq) (K := K) r hr n (M + 1)) *
            u ^ (Q ^ (M + 1))) =
      (if Q ≤ n then PowerSeries.coeff b
          (d9e_h (Fq := Fq) (K := K) r hr (n - Q) (M + 1)) *
            u ^ (Q ^ (M + 1)) else 0) +
      (if Q ∣ n then
        ((PowerSeries.coeff b
            (d9e_h (Fq := Fq) (K := K) r hr (n / Q) M)) ^ Q *
            u ^ (Q ^ (M + 1)) -
          (if b = 0 then d9e_d (Fq := Fq) (K := K) r (M + 1) n *
            u ^ (Q ^ (M + 1)) else 0))
       else 0) := by
    intro M
    have hm := d9e_h_Mrec (Fq := Fq) (K := K) r hr (M + 1) n (by omega)
    have hc := congrArg (fun f : PowerSeries K => PowerSeries.coeff b f) hm
    rw [d9e_coeff_X_sub_C_mul] at hc
    simp only [map_add, map_sub, map_zero,
      PowerSeries.coeff_C, PowerSeries.coeff_map, qPowIterHom_apply,
      d9e_coeff_ite, Nat.add_sub_cancel] at hc
    calc
      (if b = 0 then (0 : K) else PowerSeries.coeff (b - 1)
          (d9e_h (Fq := Fq) (K := K) r hr n (M + 1))) *
            u ^ (Q ^ (M + 1)) -
        theta Fq K ^ Q * (PowerSeries.coeff b
          (d9e_h (Fq := Fq) (K := K) r hr n (M + 1)) *
            u ^ (Q ^ (M + 1)))
        = ((if b = 0 then (0 : K) else PowerSeries.coeff (b - 1)
            (d9e_h (Fq := Fq) (K := K) r hr n (M + 1))) -
              theta Fq K ^ Q * PowerSeries.coeff b
                (d9e_h (Fq := Fq) (K := K) r hr n (M + 1))) *
              u ^ (Q ^ (M + 1)) := by ring
      _ = _ := by
        rw [hc]
        split_ifs <;> ring
  -- summabilities
  have hAsummand : Summable (fun M : ℕ =>
      (if b = 0 then (0 : K) else PowerSeries.coeff (b - 1)
        (d9e_h (Fq := Fq) (K := K) r hr n (M + 1))) *
          u ^ (Q ^ (M + 1))) := by
    by_cases hb : b = 0
    · simpa [hb] using (summable_zero : Summable fun _ : ℕ => (0 : K))
    · have h0 := (d9e_h_summable_v (Fq := Fq) (K := K) r hr n (b - 1) u).comp_injective
          (i := Nat.succ) (by intro x y h; exact Nat.succ.inj h)
      simpa [hb, Q, Function.comp_def] using h0
  have hBsummand : Summable (fun M : ℕ =>
      PowerSeries.coeff b (d9e_h (Fq := Fq) (K := K) r hr n (M + 1)) *
        u ^ (Q ^ (M + 1))) := by
    have h0 := (d9e_h_summable_v (Fq := Fq) (K := K) r hr n b u).comp_injective
      (i := Nat.succ) (by intro x y h; exact Nat.succ.inj h)
    simpa [Q, Function.comp_def] using h0
  have hAsum : (∑' M : ℕ,
      (if b = 0 then (0 : K) else PowerSeries.coeff (b - 1)
        (d9e_h (Fq := Fq) (K := K) r hr n (M + 1))) *
          u ^ (Q ^ (M + 1))) =
      if b = 0 then (0 : K) else F n (b - 1) := by
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, if_false]
      have hz := d9e_h_tsum_shift (Fq := Fq) (K := K) r hr n (b - 1) u
      simpa [F, Q] using hz
  have hBsum : (∑' M : ℕ, PowerSeries.coeff b
      (d9e_h (Fq := Fq) (K := K) r hr n (M + 1)) *
        u ^ (Q ^ (M + 1))) = F n b := by
    have hz := d9e_h_tsum_shift (Fq := Fq) (K := K) r hr n b u
    simpa [F, Q] using hz
  have hL : (if b = 0 then (0 : K) else F n (b - 1)) - theta Fq K ^ Q * F n b =
      ∑' M : ℕ,
        ((if b = 0 then (0 : K) else PowerSeries.coeff (b - 1)
            (d9e_h (Fq := Fq) (K := K) r hr n (M + 1))) *
              u ^ (Q ^ (M + 1)) -
          theta Fq K ^ Q * (PowerSeries.coeff b
            (d9e_h (Fq := Fq) (K := K) r hr n (M + 1)) *
              u ^ (Q ^ (M + 1)))) := by
    rw [← hAsum, ← hBsum]
    have hsub := Summable.tsum_sub hAsummand (hBsummand.mul_left (theta Fq K ^ Q))
    rw [hsub, ← tsum_mul_left]
  -- RHS summands
  have hR1 : (∑' M : ℕ,
      (if Q ≤ n then PowerSeries.coeff b
          (d9e_h (Fq := Fq) (K := K) r hr (n - Q) (M + 1)) *
            u ^ (Q ^ (M + 1)) else 0)) =
      if Q ≤ n then F (n - Q) b else 0 := by
    by_cases hle : Q ≤ n
    · simp only [hle, if_true]
      have hz := d9e_h_tsum_shift (Fq := Fq) (K := K) r hr (n - Q) b u
      simpa [F, Q] using hz
    · simp [hle]
  have hR2 : (∑' M : ℕ,
      (if Q ∣ n then
        ((PowerSeries.coeff b
            (d9e_h (Fq := Fq) (K := K) r hr (n / Q) M)) ^ Q *
            u ^ (Q ^ (M + 1)) -
          (if b = 0 then d9e_d (Fq := Fq) (K := K) r (M + 1) n *
            u ^ (Q ^ (M + 1)) else 0))
       else 0)) =
      if Q ∣ n then F (n / Q) b ^ Q -
        (if b = 0 then
          (carlitzRankHyperExp (Fq := Fq) r (n / Q) u) ^ Q else 0) else 0 := by
    by_cases hd : Q ∣ n
    · simp only [hd, if_true]
      have hsum1 := (d9e_pow_tsum_shift (Fq := Fq) (K := K) r hr (n / Q) b u).1
      have hsum2 : Summable (fun M : ℕ =>
          if b = 0 then d9e_d (Fq := Fq) (K := K) r (M + 1) n *
            u ^ (Q ^ (M + 1)) else 0) := by
        by_cases hb : b = 0
        · simp [hb]
          exact (d9e_d_tsum_eq (Fq := Fq) (K := K) r hr n u hd).1
        · simp [hb]
      have hsub := Summable.tsum_sub hsum1 hsum2
      rw [hsub]
      have h1 := (d9e_pow_tsum_shift (Fq := Fq) (K := K) r hr (n / Q) b u).2
      have h2 : (∑' M : ℕ, if b = 0 then d9e_d (Fq := Fq) (K := K) r (M + 1) n *
          u ^ (Q ^ (M + 1)) else 0) =
          if b = 0 then (carlitzRankHyperExp (Fq := Fq) r (n / Q) u) ^ Q else 0 := by
        by_cases hb : b = 0
        · simp only [hb, if_true]
          exact (d9e_d_tsum_eq (Fq := Fq) (K := K) r hr n u hd).2
        · simp [hb]
      rw [h1, h2]
    · have hfun : (fun M : ℕ => if Q ∣ n then
          (PowerSeries.coeff b (d9e_h (Fq := Fq) (K := K) r hr (n / Q) M)) ^ Q *
            u ^ (Q ^ (M + 1)) -
          (if b = 0 then d9e_d (Fq := Fq) (K := K) r (M + 1) n *
            u ^ (Q ^ (M + 1)) else 0) else 0) = fun _ : ℕ => (0 : K) := by
        funext M; rw [if_neg hd]
      rw [hfun]
      rw [if_neg hd]
      simp
  rw [hL, tsum_congr hstep]
  have hSumA : Summable (fun M : ℕ => if Q ≤ n then PowerSeries.coeff b
      (d9e_h (Fq := Fq) (K := K) r hr (n - Q) (M + 1)) *
        u ^ (Q ^ (M + 1)) else 0) := by
    by_cases hle : Q ≤ n
    · have hfun : (fun M : ℕ => if Q ≤ n then PowerSeries.coeff b
          (d9e_h (Fq := Fq) (K := K) r hr (n - Q) (M + 1)) *
            u ^ (Q ^ (M + 1)) else 0) =
          fun M : ℕ => PowerSeries.coeff b
            (d9e_h (Fq := Fq) (K := K) r hr (n - Q) (M + 1)) *
              u ^ (Q ^ (M + 1)) := by
        funext M; rw [if_pos hle]
      rw [hfun]
      have h0 := (d9e_h_summable_v (Fq := Fq) (K := K) r hr (n - Q) b u).comp_injective
        (i := Nat.succ) (by intro x y h; exact Nat.succ.inj h)
      simpa [Q, Function.comp_def] using h0
    · have hfun : (fun M : ℕ => if Q ≤ n then PowerSeries.coeff b
          (d9e_h (Fq := Fq) (K := K) r hr (n - Q) (M + 1)) *
            u ^ (Q ^ (M + 1)) else 0) = fun _ : ℕ => (0 : K) := by
        funext M; rw [if_neg hle]
      rw [hfun]
      exact summable_zero
  have hSumB : Summable (fun M : ℕ => if Q ∣ n then
      ((PowerSeries.coeff b (d9e_h (Fq := Fq) (K := K) r hr (n / Q) M)) ^ Q *
          u ^ (Q ^ (M + 1)) -
        (if b = 0 then d9e_d (Fq := Fq) (K := K) r (M + 1) n *
          u ^ (Q ^ (M + 1)) else 0)) else 0) := by
    by_cases hd : Q ∣ n
    · have hfun : (fun M : ℕ => if Q ∣ n then
          ((PowerSeries.coeff b (d9e_h (Fq := Fq) (K := K) r hr (n / Q) M)) ^ Q *
              u ^ (Q ^ (M + 1)) -
            (if b = 0 then d9e_d (Fq := Fq) (K := K) r (M + 1) n *
              u ^ (Q ^ (M + 1)) else 0)) else 0) =
          fun M : ℕ => (PowerSeries.coeff b
              (d9e_h (Fq := Fq) (K := K) r hr (n / Q) M)) ^ Q *
                u ^ (Q ^ (M + 1)) -
              (if b = 0 then d9e_d (Fq := Fq) (K := K) r (M + 1) n *
                u ^ (Q ^ (M + 1)) else 0) := by
        funext M; rw [if_pos hd]
      rw [hfun]
      have hsum1 := (d9e_pow_tsum_shift (Fq := Fq) (K := K) r hr (n / Q) b u).1
      have hsum2 : Summable (fun M : ℕ =>
          if b = 0 then d9e_d (Fq := Fq) (K := K) r (M + 1) n *
            u ^ (Q ^ (M + 1)) else 0) := by
        by_cases hb : b = 0
        · simpa [hb] using (d9e_d_tsum_eq (Fq := Fq) (K := K) r hr n u hd).1
        · have hfun2 : (fun M : ℕ => if b = 0 then d9e_d (Fq := Fq) (K := K) r (M + 1) n *
              u ^ (Q ^ (M + 1)) else 0) = fun _ : ℕ => (0 : K) := by
            funext M; rw [if_neg hb]
          rw [hfun2]; exact summable_zero
      exact hsum1.sub hsum2
    · have hfun : (fun M : ℕ => if Q ∣ n then
          ((PowerSeries.coeff b (d9e_h (Fq := Fq) (K := K) r hr (n / Q) M)) ^ Q *
              u ^ (Q ^ (M + 1)) -
            (if b = 0 then d9e_d (Fq := Fq) (K := K) r (M + 1) n *
              u ^ (Q ^ (M + 1)) else 0)) else 0) = fun _ : ℕ => (0 : K) := by
        funext M; rw [if_neg hd]
      rw [hfun]
      exact summable_zero
  have hadd := Summable.tsum_add hSumA hSumB
  rw [hadd, hR1, hR2]

/-- Helper for E2: coefficient recurrence of a sequence satisfying the rank-`r` recursion. -/
private lemma d9e_H_rec_coeff (r : ℕ) (hr : 0 < r)
    (H : K → ℕ → PowerSeries K)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) * H u n =
          (if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^
                Fintype.card Fq ^ r)
           else 0))
    (u : K) (n b : ℕ) :
    (if b = 0 then (0 : K) else PowerSeries.coeff (b - 1) (H u n)) -
      theta Fq K ^ (Fintype.card Fq ^ r) * PowerSeries.coeff b (H u n) =
    (if Fintype.card Fq ^ r ≤ n then
        PowerSeries.coeff b (H u (n - Fintype.card Fq ^ r)) else 0) +
    (if Fintype.card Fq ^ r ∣ n then
        (PowerSeries.coeff b (H u (n / Fintype.card Fq ^ r))) ^ (Fintype.card Fq ^ r) -
          (if b = 0 then
            (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u) ^
              (Fintype.card Fq ^ r) else 0)
      else 0) := by
  classical
  let Q : ℕ := Fintype.card Fq ^ r
  have h := congrArg (fun f : PowerSeries K => PowerSeries.coeff b f) (hrec u n)
  rw [d9e_coeff_X_sub_C_mul] at h
  simp only [map_add, map_sub, map_zero, PowerSeries.coeff_C, coeffPow,
    PowerSeries.coeff_mk, d9e_coeff_ite] at h
  simpa [Q] using h


/-- D9-E2 (`u`-decomposition with summability). For any sequence `H` satisfying the rank-`r`
shifted recursion and initial condition, every `t`-coefficient of `H u n` is the
`u^{q^{rM}}`-sum of the rational coefficients `h_{n,M}`. -/
private lemma d9e_H_decomp (r : ℕ) (hr : 0 < r) (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) * H u n =
          (if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^
                Fintype.card Fq ^ r)
           else 0))
    (u : K) (n b : ℕ) :
    Summable (fun M : ℕ => PowerSeries.coeff b
        (d9e_h (Fq := Fq) (K := K) r hr n M) * u ^ ((Fintype.card Fq ^ r) ^ M)) ∧
    PowerSeries.coeff b (H u n) =
      ∑' M : ℕ, PowerSeries.coeff b
        (d9e_h (Fq := Fq) (K := K) r hr n M) * u ^ ((Fintype.card Fq ^ r) ^ M) := by
  classical
  let Q : ℕ := Fintype.card Fq ^ r
  have hθne : theta Fq K ≠ 0 := by
    intro h
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h, norm_zero] at hn
    have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
      exact_mod_cast Fintype.card_pos
    linarith
  have hQ2 : 2 ≤ Q := by
    dsimp [Q]
    exact le_trans Fintype.one_lt_card (Nat.le_self_pow hr.ne' _)
  have hsumm : Summable (fun M : ℕ => PowerSeries.coeff b
      (d9e_h (Fq := Fq) (K := K) r hr n M) * u ^ (Q ^ M)) := by
    simpa [Q] using d9e_h_summable_v (Fq := Fq) (K := K) r hr n b u
  refine ⟨hsumm, ?_⟩
  let F : ℕ → ℕ → K := fun i j =>
    ∑' M : ℕ, PowerSeries.coeff j
      (d9e_h (Fq := Fq) (K := K) r hr i M) * u ^ (Q ^ M)
  have hmain : ∀ i : ℕ, ∀ j : ℕ, PowerSeries.coeff j (H u i) = F i j := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hi0 : i = 0
      · subst i
        intro j
        have hz := d9e_H_zero_decomp (Fq := Fq) (K := K) r hr H hH0 u j
        simpa [F, Q] using hz
      · have hsmall1 : ∀ j : ℕ,
            (if Q ≤ i then PowerSeries.coeff j (H u (i - Q)) else 0) =
              (if Q ≤ i then F (i - Q) j else 0) := by
          intro j
          by_cases hle : Q ≤ i
          · simp only [if_pos hle]
            have hlt : i - Q < i := by omega
            rw [ih (i - Q) hlt j]
          · simp only [if_neg hle]
        have hsmall2 : ∀ j : ℕ,
            (if Q ∣ i then
                (PowerSeries.coeff j (H u (i / Q))) ^ Q -
                  (if j = 0 then
                    (carlitzRankHyperExp (Fq := Fq) r (i / Q) u) ^ Q else 0)
               else 0) =
            (if Q ∣ i then
                (F (i / Q) j) ^ Q -
                  (if j = 0 then
                    (carlitzRankHyperExp (Fq := Fq) r (i / Q) u) ^ Q else 0)
               else 0) := by
          intro j
          by_cases hd : Q ∣ i
          · simp only [if_pos hd]
            have hlt : i / Q < i := Nat.div_lt_self (Nat.pos_of_ne_zero hi0) (by omega)
            rw [ih (i / Q) hlt j]
          · simp only [if_neg hd]
        have hHred : ∀ j : ℕ,
            (if j = 0 then (0 : K) else
                PowerSeries.coeff (j - 1) (H u i)) -
              theta Fq K ^ Q * PowerSeries.coeff j (H u i) =
            (if Q ≤ i then F (i - Q) j else 0) +
            (if Q ∣ i then
                (F (i / Q) j) ^ Q -
                  (if j = 0 then
                    (carlitzRankHyperExp (Fq := Fq) r (i / Q) u) ^ Q else 0)
               else 0) := by
          intro j
          rw [d9e_H_rec_coeff (Fq := Fq) (K := K) r hr H hrec u i j,
            hsmall1 j, hsmall2 j]
        intro j
        induction j with
        | zero =>
            have hH0eq := hHred 0
            have hF0 := d9e_F_rec_coeff (Fq := Fq) (K := K) r hr i 0 hi0 u
            rw [if_pos rfl] at hH0eq hF0
            rw [zero_sub] at hH0eq hF0
            have hneg : -(theta Fq K ^ Q * PowerSeries.coeff 0 (H u i)) =
                -(theta Fq K ^ Q * F i 0) := hH0eq.trans hF0.symm
            exact mul_left_cancel₀ (pow_ne_zero Q hθne) (neg_injective hneg)
        | succ j ihj =>
            have hHj := hHred (j + 1)
            have hFj := d9e_F_rec_coeff (Fq := Fq) (K := K) r hr i (j + 1) hi0 u
            have hsub : j + 1 - 1 = j := by omega
            rw [if_neg (Nat.succ_ne_zero j)] at hHj hFj
            rw [hsub] at hHj hFj
            rw [ihj] at hHj
            have hsubEq := hHj.trans hFj.symm
            have hEq : theta Fq K ^ Q * PowerSeries.coeff (j + 1) (H u i) =
                theta Fq K ^ Q * F i (j + 1) := by
              linear_combination -hsubEq
            exact mul_left_cancel₀ (pow_ne_zero Q hθne) hEq
  have := hmain n b
  simpa [F, Q] using this


/-- D9-E3 (assembly, `M`/`b` swap). The `θ`-evaluated Hasse derivative of `H u i` is the
`u^{q^{rM}}`-sum of the same evaluations of the rational coefficients `h_{i,M}`. -/
private lemma d9e_L_decomp (r : ℕ) (hr : 0 < r) (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) * H u n =
          (if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^
                Fintype.card Fq ^ r)
           else 0))
    (u : K) (i k : ℕ) :
    (∀ M : ℕ, Summable (fun b : ℕ => PowerSeries.coeff b
        (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M)) * theta Fq K ^ b)) ∧
    Summable (fun M : ℕ =>
        (∑' b : ℕ, PowerSeries.coeff b
            (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M)) * theta Fq K ^ b) *
          u ^ ((Fintype.card Fq ^ r) ^ M)) ∧
    ∑' b : ℕ, PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b =
      ∑' M : ℕ,
        (∑' b : ℕ, PowerSeries.coeff b
            (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M)) * theta Fq K ^ b) *
          u ^ ((Fintype.card Fq ^ r) ^ M) := by
  classical
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
  -- coefficientwise `u`-decomposition of `hasseT k (H u i)` (from `d9e_H_decomp`)
  have hcoef : ∀ b : ℕ, PowerSeries.coeff b (hasseT k (H u i)) =
      ∑' M : ℕ, PowerSeries.coeff b (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M)) *
        u ^ ((Fintype.card Fq ^ r) ^ M) := by
    intro b
    rw [coeff_hasseT, (d9e_H_decomp (Fq := Fq) (K := K) r hr H hH0 hrec u i (b + k)).2,
      ← tsum_mul_left]
    refine tsum_congr fun M => ?_
    rw [coeff_hasseT]
    ring
  have hjoint := d9e_joint_summable (Fq := Fq) (K := K) r hr i k u
  refine ⟨fun M => d9e_slice_summable (Fq := Fq) (K := K) r hr i k M, ?_, ?_⟩
  · -- the `M`-marginal of the joint family
    have hm := hjoint.prod
    refine hm.congr fun M => ?_
    dsimp only
    rw [tsum_mul_right]
  · have hL : ∑' b : ℕ, PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b =
        ∑' b : ℕ, ∑' M : ℕ, PowerSeries.coeff b
          (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M)) * theta Fq K ^ b *
            u ^ ((Fintype.card Fq ^ r) ^ M) := by
      refine tsum_congr fun b => ?_
      rw [hcoef b, ← tsum_mul_right]
      refine tsum_congr fun M => ?_
      ring
    rw [hL]
    calc ∑' b : ℕ, ∑' M : ℕ, PowerSeries.coeff b
          (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M)) * theta Fq K ^ b *
            u ^ ((Fintype.card Fq ^ r) ^ M)
        = ∑' M : ℕ, ∑' b : ℕ, PowerSeries.coeff b
          (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M)) * theta Fq K ^ b *
            u ^ ((Fintype.card Fq ^ r) ^ M) :=
          Summable.tsum_comm (f := fun M b : ℕ => PowerSeries.coeff b
            (hasseT k (d9e_h (Fq := Fq) (K := K) r hr i M)) * theta Fq K ^ b *
              u ^ ((Fintype.card Fq ^ r) ^ M)) hjoint
      _ = _ := tsum_congr fun M => by rw [tsum_mul_right]

/-- D9-E helper E0 (base case of the rank-`r` evaluation identity). The `a = 0` evaluation
`∑' b, coeff_b(H u 0) θ^b = e^{[0]}(u) - u` of the initial column `H u 0 = Gcol u 0`. SORRIED:
needs the evaluation of the rank-`r` `Gcol` column at `θ` (`carlitzRankHyperExp_zero_eq_expVal`
plus the `expVal` telescoping), not yet written. -/
lemma d9e_base (r : ℕ) (hr : 0 < r) (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)
    (u : K) :
    ∑' b, PowerSeries.coeff b (H u 0) * theta Fq K ^ b =
      carlitzRankHyperExp (Fq := Fq) r 0 u - u := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have hz : hasseT 0 ((carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩) =
      (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩ := by
    ext b
    simp [coeff_hasseT]
  have h1 := DrinfeldData.eval_hasseT_Gcol (φ := carlitzRankData (Fq := Fq) (K := K) r hr)
    u 0 ⟨0, Nat.one_pos⟩
  rw [hz] at h1
  rw [hH0 u, carlitzRankHyperExp_zero_eq_expVal (Fq := Fq) (K := K) r hr u]
  exact h1.trans (carlitzRank_colCoeff_zero_zero_addConst (Fq := Fq) (K := K) r hr u)

/-- Rank-`r` evaluation identity (the `(tel)` content of the shifted column; `d9t1_eval` of
`Denis/Basic.lean` with `q` replaced by `Q = q^r`). For any `H` satisfying the rank-`r` shifted
recursion and the initial value condition, the Hasse-derivative sums of its coefficients at `θ`
equal `e^{[a]}(u) - [a=0]·u`. The case `a = 0` reduces to `d9e_base`; the case `a ≥ 1` (the
induction, same obstacle as `d9t1_eval` at `r = 1`) is SORRIED, open. -/
lemma d9_eval_general (r : ℕ) (hr : 0 < r) (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) * H u n =
          (if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^
                Fintype.card Fq ^ r)
           else 0))
    (u : K) (a : ℕ) :
    ∑ i ∈ Finset.range (a + 1),
        ∑' b, PowerSeries.coeff b (hasseT (a - i) (H u i)) * theta Fq K ^ b =
      carlitzRankHyperExp (Fq := Fq) r a u - if a = 0 then u else 0 := by
  have hid : ∀ f : PowerSeries K, hasseT 0 f = f := by
    intro f
    ext b
    simp [coeff_hasseT]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [hid] using d9e_base (Fq := Fq) (K := K) r hr H hH0 u
  · classical
    haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
    haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
    let Q : ℕ := Fintype.card Fq ^ r
    let S : Finset ℕ := Finset.range (a + 1)
    let G : ℕ → ℕ → K := fun i M =>
      ∑' b : ℕ, PowerSeries.coeff b
        (hasseT (a - i) (d9e_h (Fq := Fq) (K := K) r hr i M)) * theta Fq K ^ b
    have hterm : ∀ i ∈ S,
        (∑' b, PowerSeries.coeff b (hasseT (a - i) (H u i)) * theta Fq K ^ b) =
          ∑' M : ℕ, G i M * u ^ (Q ^ M) := by
      intro i hi
      simpa [G, Q] using
        (d9e_L_decomp (Fq := Fq) (K := K) r hr H hH0 hrec u i (a - i)).2.2
    have hsumm : ∀ i ∈ S,
        Summable (fun M : ℕ => G i M * u ^ (Q ^ M)) := by
      intro i hi
      simpa [G, Q] using
        (d9e_L_decomp (Fq := Fq) (K := K) r hr H hH0 hrec u i (a - i)).2.1
    have hcombSumm : Summable (fun M : ℕ => (∑ i ∈ S, G i M) * u ^ (Q ^ M)) := by
      have h0 : Summable (fun M : ℕ => ∑ i ∈ S, G i M * u ^ (Q ^ M)) :=
        summable_sum (s := S) (fun i hi => hsumm i hi)
      refine h0.congr ?_
      intro M
      rw [Finset.sum_mul]
    have hGsum : ∀ M : ℕ,
        (∑ i ∈ S, G i M) =
          if M = 0 then 0 else algebraMap (RatFunc Fq) K
            (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a
              (d9e_c (Fq := Fq) r M)) := by
      intro M
      by_cases hM : M = 0
      · subst M
        simp [G, d9e_h]
      · rw [if_neg hM]
        simpa [S, G] using
          d9e_h_eval (Fq := Fq) (K := K) r hr M a (Nat.pos_of_ne_zero hM)
    have hL1 : (∑ i ∈ S,
        ∑' b, PowerSeries.coeff b (hasseT (a - i) (H u i)) * theta Fq K ^ b) =
        ∑' M : ℕ, ∑ i ∈ S, G i M * u ^ (Q ^ M) := by
      rw [Finset.sum_congr rfl hterm]
      exact (Summable.tsum_finsetSum (fun i hi => hsumm i hi)).symm
    have hL2 : (∑' M : ℕ, ∑ i ∈ S, G i M * u ^ (Q ^ M)) =
        ∑' M : ℕ, (∑ i ∈ S, G i M) * u ^ (Q ^ M) := by
      exact tsum_congr (fun M => by rw [Finset.sum_mul])
    have hL3 : (∑' M : ℕ, (∑ i ∈ S, G i M) * u ^ (Q ^ M)) =
        ∑' M : ℕ, algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a
            (d9e_c (Fq := Fq) r (M + 1))) * u ^ (Q ^ (M + 1)) := by
      rw [hcombSumm.tsum_eq_zero_add]
      have hzero : (∑ i ∈ S, G i 0) * u ^ (Q ^ 0) = 0 := by
        rw [hGsum 0]
        simp
      rw [hzero, zero_add]
      apply tsum_congr
      intro M
      rw [hGsum (M + 1), if_neg (Nat.succ_ne_zero M)]
    have hR : carlitzRankHyperExp (Fq := Fq) r a u =
        ∑' M : ℕ, algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a
            (d9e_c (Fq := Fq) r (M + 1))) * u ^ (Q ^ (M + 1)) := by
      rw [d9e_hyperExp_pow_eq (Fq := Fq) (K := K) r hr a u]
      have hs := d9e_summable_expRank_powers (Fq := Fq) (K := K) r hr a u
      rw [hs.tsum_eq_zero_add]
      have hzero : algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a (Q ^ 0)) *
            u ^ (Q ^ 0) = 0 := by
        have hcoeff0 : algebraMap (RatFunc Fq) K
            (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a (Q ^ 0)) =
            algebraMap (RatFunc Fq) K
              (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a
                (d9e_c (Fq := Fq) r 0)) := by
          have h := congrArg (algebraMap (RatFunc Fq) K)
            (CarlitzAxSchanuelB.expRankCoeff_eq_of_pow (Fq := Fq) r hr a 0)
          simpa [Q, CarlitzAxSchanuelB.qRank, d9e_c] using h
        have hc0 : d9e_c (Fq := Fq) r 0 = 1 := by
          simp [d9e_c, CarlitzAxSchanuelB.DrankRat, CarlitzAxSchanuelB.Drank]
        rw [hcoeff0, hc0, CarlitzAxSchanuelB.hasseDerivRat_one_of_pos ha,
          map_zero, zero_mul]
      rw [hzero, zero_add]
      apply tsum_congr
      intro M
      have hcoeff : algebraMap (RatFunc Fq) K
          (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a (Q ^ (M + 1))) =
          algebraMap (RatFunc Fq) K
            (CarlitzAxSchanuelB.hasseDerivRat (Fq := Fq) a
              (d9e_c (Fq := Fq) r (M + 1))) := by
        have h := congrArg (algebraMap (RatFunc Fq) K)
          (CarlitzAxSchanuelB.expRankCoeff_eq_of_pow (Fq := Fq) r hr a (M + 1))
        simpa [Q, CarlitzAxSchanuelB.qRank, d9e_c] using h
      rw [hcoeff]
    rw [hL1, hL2, hL3, if_neg (Nat.pos_iff_ne_zero.mp ha), sub_zero, ← hR]

/-- B7-core helper T1 (rank-`r` shifted column, existence; `d9_shift_exists` with `q` replaced
by `Q = q^r`). The evaluation clause is `d9_eval_general` (SORRIED, open). -/
private lemma b7_shift_exists (r : ℕ) (hr : 0 < r) :
    ∃ H : K → ℕ → PowerSeries K, ∀ u : K,
      H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩ ∧
      (∀ n : ℕ, (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) * H u n =
          (if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^
                Fintype.card Fq ^ r)
           else 0)) ∧
      (∀ a : ℕ, ∑ i ∈ Finset.range (a + 1),
          ∑' b, PowerSeries.coeff b (hasseT (a - i) (H u i)) * theta Fq K ^ b =
        carlitzRankHyperExp (Fq := Fq) r a u - if a = 0 then u else 0) := by
  let H : K → ℕ → PowerSeries K := fun u => b7_shift_H (Fq := Fq) (K := K) r hr u
  have hH0 : ∀ u : K, H u 0 =
      (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩ :=
    fun u => b7_shift_H_zero (Fq := Fq) (K := K) r hr u
  have hrecH : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) * H u n =
          (if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^
                Fintype.card Fq ^ r)
           else 0) := by
    intro u n
    by_cases hn : n = 0
    · subst n
      have hQpos : 0 < Fintype.card Fq ^ r := Nat.pow_pos Fintype.card_pos
      have hQnot : ¬ Fintype.card Fq ^ r ≤ 0 := by omega
      simp only [if_neg hQnot, dvd_zero, if_true, Nat.zero_div, zero_add]
      simp only [H]
      rw [b7_shift_H_zero (Fq := Fq) (K := K) r hr u]
      exact b7_shift_hrec_zero (Fq := Fq) (K := K) r hr u
    · simpa [H] using b7_shift_H_nonzero (Fq := Fq) (K := K) r hr u n hn
  refine ⟨H, fun u => ⟨hH0 u, hrecH u, fun a => ?_⟩⟩
  exact d9_eval_general (Fq := Fq) (K := K) r hr H hH0 hrecH u a

/-- B7-T2 helper (rank-`r` copy of D9-T2): evaluate a polynomial whose coefficients are polynomials over `k` in the
`e^{[b]}(u)`, `b < i`, at the point `u` (the coefficients `P_u` of the structure relation). -/
noncomputable def b7t2_evalPoly (r : ℕ) (i : ℕ) (u : K)
    (Pm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq))) : Polynomial K :=
  Pm.map (MvPolynomial.aeval (R := RatFunc Fq)
    (fun b : Fin i => carlitzRankHyperExp (Fq := Fq) r b.1 u)).toRingHom

private lemma b7t2_natCast_pow_card (r : ℕ) (n : ℕ) :
    (n : K) ^ (Fintype.card Fq ^ r) = (n : K) := by
  let f : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  have hf : (n : K) = f (n : Fq) := by simp [f]
  rw [hf, ← map_pow, FiniteField.pow_card_pow, ← hf]

/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): the Hasse coefficients of the coefficient-Frobenius `coeffPow q F` are the
`q`-th powers of those of `F` (the binomial coefficients lie in the prime field). -/
private lemma b7t2_coeff_hasse_frob (E : ℕ) (hE : ∀ n : ℕ, (n : K) ^ E = (n : K))
    (F : PowerSeries K) (k m : ℕ) :
    PowerSeries.coeff m (hasseT k (coeffPow E F)) =
      (PowerSeries.coeff m (hasseT k F)) ^ E := by
  simp only [coeff_hasseT, coeffPow, PowerSeries.coeff_mk, mul_pow, hE]

/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): additivity of the coefficients of Hasse derivatives. -/
private lemma b7t2_coeff_hasse_add (A B : PowerSeries K) (k m : ℕ) :
    PowerSeries.coeff m (hasseT k (A + B)) =
      PowerSeries.coeff m (hasseT k A) + PowerSeries.coeff m (hasseT k B) := by
  simp only [coeff_hasseT, map_add, mul_add]


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): subtractivity of the coefficients of Hasse derivatives. -/
private lemma b7t2_coeff_hasse_sub (A B : PowerSeries K) (k m : ℕ) :
    PowerSeries.coeff m (hasseT k (A - B)) =
      PowerSeries.coeff m (hasseT k A) - PowerSeries.coeff m (hasseT k B) := by
  simp only [coeff_hasseT, map_sub, mul_sub]


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): a constant series has vanishing Hasse coefficients beyond degree `0`. -/
private lemma b7t2_coeff_hasse_C_pos (e : K) (k m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff m (hasseT k (PowerSeries.C e)) = 0 := by
  rw [coeff_hasseT, PowerSeries.coeff_C, if_neg (by omega), mul_zero]


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): Hasse recursion at order `0` for `(X - c) F`. -/
private lemma b7t2_hasse_rel_zero (F : PowerSeries K) (c : K) (m : ℕ) :
    PowerSeries.coeff (m + 1) (hasseT 0 ((PowerSeries.X - PowerSeries.C c) * F)) =
      PowerSeries.coeff m (hasseT 0 F) - c * PowerSeries.coeff (m + 1) (hasseT 0 F) := by
  simp only [coeff_hasseT, sub_mul, map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): Leibniz/Pascal identity for the Hasse derivatives of `(X - c) F` at order
`k + 1` (`𝒟^{[k+1]}(X F) = X 𝒟^{[k+1]} F + 𝒟^{[k]} F`). -/
private lemma b7t2_hasse_rel_succ (F : PowerSeries K) (c : K) (k m : ℕ) :
    PowerSeries.coeff (m + 1) (hasseT (k + 1) ((PowerSeries.X - PowerSeries.C c) * F)) =
      PowerSeries.coeff m (hasseT (k + 1) F) + PowerSeries.coeff (m + 1) (hasseT k F) -
        c * PowerSeries.coeff (m + 1) (hasseT (k + 1) F) := by
  have e1 : m + 1 + (k + 1) = (m + k + 1) + 1 := by omega
  have e2 : m + (k + 1) = m + k + 1 := by omega
  have e3 : m + 1 + k = m + k + 1 := by omega
  have pas : ((m + k + 1 + 1).choose (k + 1) : K) =
      ((m + k + 1).choose k : K) + ((m + k + 1).choose (k + 1) : K) := by
    rw [← Nat.cast_add, Nat.choose_succ_succ]
  simp only [coeff_hasseT, sub_mul, map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C_mul, e1, e2, e3]
  rw [pas]
  ring


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): a real contraction. If `m (b+1) ≤ max (ρ m b) (E (b+1))` with `0 ≤ ρ < 1`
and `E → 0`, then `m → 0` (ultrametric bookkeeping, no summability input). -/
private lemma b7t2_contract_real (m E : ℕ → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hm0 : ∀ b, 0 ≤ m b) (hE : Filter.Tendsto E Filter.atTop (nhds 0))
    (h : ∀ b, m (b + 1) ≤ max (ρ * m b) (E (b + 1))) :
    Filter.Tendsto m Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hE (ε / 2) (by linarith)
  have hEsmall : ∀ b, N1 ≤ b → E b ≤ ε / 2 := fun b hb => by
    have := hN1 b hb
    rw [Real.dist_eq, sub_zero] at this
    exact le_trans (le_abs_self _) this.le
  have hpos : (0 : ℝ) < ε / (2 * (m N1 + 1)) := by
    have := hm0 N1
    positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos hρ1
  have hind : ∀ d : ℕ, m (N1 + d) ≤ max (ρ ^ d * m N1) (ε / 2) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : ρ * m (N1 + d) ≤ max (ρ ^ (d + 1) * m N1) (ε / 2) := by
        calc ρ * m (N1 + d) ≤ ρ * max (ρ ^ d * m N1) (ε / 2) :=
              mul_le_mul_of_nonneg_left ih hρ0
          _ = max (ρ * (ρ ^ d * m N1)) (ρ * (ε / 2)) := mul_max_of_nonneg _ _ hρ0
          _ ≤ max (ρ ^ (d + 1) * m N1) (ε / 2) := by
              apply max_le_max
              · exact le_of_eq (by ring)
              · exact mul_le_of_le_one_left (by linarith) hρ1.le
      have h2 : E (N1 + d + 1) ≤ ε / 2 := hEsmall _ (by omega)
      have e : N1 + (d + 1) = N1 + d + 1 := by ring
      rw [e]
      exact (h (N1 + d)).trans (max_le h1 (h2.trans (le_max_right _ _)))
  refine ⟨N1 + j, fun b hb => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = N1 + d := ⟨b - N1, by omega⟩
  have hdj : j ≤ d := by omega
  have hρd : ρ ^ d ≤ ρ ^ j := pow_le_pow_of_le_one hρ0 hρ1.le hdj
  have hA : ρ ^ j * (m N1 + 1) < ε / 2 := by
    rw [lt_div_iff₀ (by linarith [hm0 N1])] at hj
    linarith
  have hB : ρ ^ j * m N1 ≤ ρ ^ j * (m N1 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [hm0 N1]) (pow_nonneg hρ0 j)
  have hC : ρ ^ d * m N1 ≤ ρ ^ j * m N1 := mul_le_mul_of_nonneg_right hρd (hm0 N1)
  have hmb : m (N1 + d) ≤ ε / 2 := (hind d).trans (max_le (by linarith) (le_refl _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm0 _)]
  linarith


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): the `θ`-scaled contraction in `K`. If `c = t^q`, `‖t‖ = q` and
`c s_{b+1} = t s_b + e_{b+1}` with `e → 0`, then `‖s_b‖ → 0`. -/
private lemma b7t2_contract_K (E : ℕ) (hE2 : 2 ≤ E) (t c : K) (s e : ℕ → K) (hc : c = t ^ E)
    (ht : ‖t‖ = (Fintype.card Fq : ℝ))
    (hrel : ∀ b : ℕ, c * s (b + 1) = t * s b + e (b + 1))
    (he : Filter.Tendsto (fun b => ‖e b‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun b => ‖s b‖) Filter.atTop (nhds 0) := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  set Q : ℝ := (Fintype.card Fq : ℝ) with hQ
  have hQ1 : 1 < Q := by rw [hQ]; exact_mod_cast Fintype.one_lt_card
  have hN2 : 2 ≤ E := hE2
  have hCnorm : ‖c‖ = Q ^ E := by rw [hc, norm_pow, ht]
  have hCpos : 0 < Q ^ E := pow_pos (by linarith) _
  have hρ1 : Q / Q ^ E < 1 := by
    rw [div_lt_one hCpos]
    have : Q ^ 2 ≤ Q ^ E := pow_le_pow_right₀ hQ1.le hN2
    nlinarith
  have hm : ∀ b, ‖s (b + 1)‖ * Q ^ E ≤ max (Q * ‖s b‖) (‖e (b + 1)‖) := by
    intro b
    have h1 : ‖c * s (b + 1)‖ ≤ max (‖t * s b‖) (‖e (b + 1)‖) := by
      rw [hrel b]
      exact IsUltrametricDist.norm_add_le_max _ _
    rw [norm_mul, norm_mul, hCnorm, ht] at h1
    linarith [h1, mul_comm (‖s (b + 1)‖) (Q ^ E)]
  have hm' : ∀ b, ‖s (b + 1)‖ ≤ max (Q / Q ^ E * ‖s b‖)
      (‖e (b + 1)‖ / Q ^ E) := by
    intro b
    calc ‖s (b + 1)‖ = (‖s (b + 1)‖ * Q ^ E) / Q ^ E := by
          field_simp
      _ ≤ max (Q * ‖s b‖) (‖e (b + 1)‖) / Q ^ E :=
          div_le_div_of_nonneg_right (hm b) hCpos.le
      _ = max (Q * ‖s b‖ / Q ^ E) (‖e (b + 1)‖ / Q ^ E) :=
          (max_div_div_right hCpos.le _ _).symm
      _ = max (Q / Q ^ E * ‖s b‖) (‖e (b + 1)‖ / Q ^ E) := by
          congr 1
          ring
  have hE : Filter.Tendsto (fun b => ‖e b‖ / Q ^ E) Filter.atTop (nhds 0) := by
    have := he.div_const (Q ^ E)
    rwa [zero_div] at this
  exact b7t2_contract_real (fun b => ‖s b‖) (fun b => ‖e b‖ / Q ^ E)
    (Q / Q ^ E) (by positivity) hρ1 (fun b => norm_nonneg _) hE hm'


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): the level induction. If `R = (X - c) F`, `c = t^q`, `‖t‖ = q`, and the
scaled Hasse evaluations of `R` tend to `0` at every order, then so do those of `F`. -/
private lemma b7t2_level (E : ℕ) (hE2 : 2 ≤ E) (F R : PowerSeries K) (c t : K) (hc : c = t ^ E)
    (ht : ‖t‖ = (Fintype.card Fq : ℝ))
    (hRF : R = (PowerSeries.X - PowerSeries.C c) * F)
    (hR : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k R) * t ^ m‖)
      Filter.atTop (nhds 0)) (k : ℕ) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k F) * t ^ m‖) Filter.atTop (nhds 0) := by
  induction k with
  | zero =>
    refine b7t2_contract_K E hE2 t c (fun b => PowerSeries.coeff b (hasseT 0 F) * t ^ b)
      (fun b => -(PowerSeries.coeff b (hasseT 0 R) * t ^ b)) hc ht (fun b => ?_) ?_
    · show c * (PowerSeries.coeff (b + 1) (hasseT 0 F) * t ^ (b + 1)) =
        t * (PowerSeries.coeff b (hasseT 0 F) * t ^ b) +
          -(PowerSeries.coeff (b + 1) (hasseT 0 R) * t ^ (b + 1))
      rw [hRF, b7t2_hasse_rel_zero]
      ring
    · have hfun : (fun b => ‖-(PowerSeries.coeff b (hasseT 0 R) * t ^ b)‖) =
          fun b => ‖PowerSeries.coeff b (hasseT 0 R) * t ^ b‖ :=
        funext fun b => norm_neg _
      rw [hfun]
      exact hR 0
  | succ k ih =>
    refine b7t2_contract_K E hE2 t c (fun b => PowerSeries.coeff b (hasseT (k + 1) F) * t ^ b)
      (fun b => PowerSeries.coeff b (hasseT k F) * t ^ b -
        PowerSeries.coeff b (hasseT (k + 1) R) * t ^ b) hc ht (fun b => ?_) ?_
    · show c * (PowerSeries.coeff (b + 1) (hasseT (k + 1) F) * t ^ (b + 1)) =
        t * (PowerSeries.coeff b (hasseT (k + 1) F) * t ^ b) +
          (PowerSeries.coeff (b + 1) (hasseT k F) * t ^ (b + 1) -
            PowerSeries.coeff (b + 1) (hasseT (k + 1) R) * t ^ (b + 1))
      rw [hRF, b7t2_hasse_rel_succ]
      ring
    · have h0 := ih.add (hR (k + 1))
      rw [add_zero] at h0
      refine squeeze_zero (fun b => norm_nonneg _) (fun b => ?_) h0
      exact norm_sub_le _ _


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): the coefficient-Frobenius twist keeps the decay of the scaled Hasse
evaluations (`‖c‖^q ‖t‖^m ≤ (‖c‖ ‖t‖^m)^q` since `‖t‖ ≥ 1`). -/
private lemma b7t2_frob_tendsto (E : ℕ) (hE2 : 2 ≤ E) (hE : ∀ n : ℕ, (n : K) ^ E = (n : K))
    (F : PowerSeries K) (k : ℕ) (t : K) (ht1 : 1 ≤ ‖t‖)
    (h : Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k F) * t ^ m‖)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k (coeffPow E F)) * t ^ m‖)
      Filter.atTop (nhds 0) := by
  have hN0 : E ≠ 0 := by omega
  have key : ∀ m, ‖PowerSeries.coeff m (hasseT k (coeffPow E F)) * t ^ m‖ ≤
      ‖PowerSeries.coeff m (hasseT k F) * t ^ m‖ ^ E := by
    intro m
    rw [b7t2_coeff_hasse_frob E hE]
    simp only [norm_mul, norm_pow]
    have hle : ‖t‖ ^ m ≤ (‖t‖ ^ m) ^ E :=
      le_self_pow₀ (one_le_pow₀ ht1) hN0
    calc ‖PowerSeries.coeff m (hasseT k F)‖ ^ E * ‖t‖ ^ m
        ≤ ‖PowerSeries.coeff m (hasseT k F)‖ ^ E * (‖t‖ ^ m) ^ E :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)
      _ = (‖PowerSeries.coeff m (hasseT k F)‖ * ‖t‖ ^ m) ^ E := by rw [mul_pow]
  have hpow := h.pow E
  rw [zero_pow hN0] at hpow
  exact squeeze_zero (fun m => norm_nonneg _) key hpow

/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): the scaled Hasse evaluations of a constant series vanish eventually. -/
private lemma b7t2_C_tendsto (e : K) (k : ℕ) (t : K) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k (PowerSeries.C e)) * t ^ m‖)
      Filter.atTop (nhds 0) := by
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  rw [b7t2_coeff_hasse_C_pos e k m hm, zero_mul, norm_zero]


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): sums and differences preserve the decay of the scaled Hasse evaluations. -/
private lemma b7t2_add_tail (A B : PowerSeries K) (t : K)
    (hA : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k A) * t ^ m‖)
      Filter.atTop (nhds 0))
    (hB : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k B) * t ^ m‖)
      Filter.atTop (nhds 0)) (k : ℕ) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k (A + B)) * t ^ m‖)
      Filter.atTop (nhds 0) := by
  have h := (hA k).add (hB k)
  rw [add_zero] at h
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) h
  rw [b7t2_coeff_hasse_add, add_mul]
  exact norm_add_le _ _


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): differences of two series with decaying scaled Hasse evaluations. -/
private lemma b7t2_sub_tail (A B : PowerSeries K) (t : K)
    (hA : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k A) * t ^ m‖)
      Filter.atTop (nhds 0))
    (hB : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k B) * t ^ m‖)
      Filter.atTop (nhds 0)) (k : ℕ) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k (A - B)) * t ^ m‖)
      Filter.atTop (nhds 0) := by
  have h := (hA k).add (hB k)
  rw [add_zero] at h
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) h
  rw [b7t2_coeff_hasse_sub, sub_mul]
  exact norm_sub_le _ _


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2, base case): the Hasse evaluations of the column `G_u` (the `n = 0` term)
decay, by the coefficient bound `E4b` (`isDisc_Gcol`) and `‖binom‖ ≤ 1`. -/
private lemma b7t2_base (r : ℕ) (hr : 0 < r) (u : K) (k : ℕ) :
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m
      (hasseT k ((carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)) * theta Fq K ^ m‖)
      Filter.atTop (nhds 0) := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  let _ : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have hd : PowerSeries.IsRestricted ((Fintype.card Fq : ℕ) : ℝ)
      ((carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩) :=
    DrinfeldData.isDisc_Gcol (φ := carlitzRankData (Fq := Fq) (K := K) r hr) u ⟨0, Nat.one_pos⟩
  rw [PowerSeries.isRestricted_iff'] at hd
  have hT := (Filter.tendsto_add_atTop_iff_nat k).2 hd
  have hθ : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta (Fq := Fq)
  have hQ1 : (1 : ℝ) ≤ (Fintype.card Fq : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := Fq)).le
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hT
  rw [coeff_hasseT, norm_mul, norm_mul, norm_pow, hθ]
  have hb : ‖(((m + k).choose k : ℕ) : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
  have hQm : (Fintype.card Fq : ℝ) ^ m ≤ (Fintype.card Fq : ℝ) ^ (m + k) :=
    pow_le_pow_right₀ hQ1 (by omega)
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hQm
    (by positivity) (by positivity)) (by simp)


/-- B7-T2 helper (rank-`r` copy of D9-T2) (S2): decay of the scaled Hasse evaluations of every `H_n`, by strong induction
on `n` (the recursion `hrec` expresses `(X - θ^q) H_n` through `H_{n-q}`, `σH_{n/q}` and a constant,
all of smaller index). -/
private lemma b7t2_pdef (r : ℕ) (hr : 0 < r) (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) * H u n =
          (if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^ Fintype.card Fq ^ r)
           else 0)) :
    ∀ n : ℕ, ∀ (u : K) (k : ℕ), Filter.Tendsto (fun b => ‖PowerSeries.coeff b
      (hasseT k (H u n)) * theta Fq K ^ b‖) Filter.atTop (nhds 0) := by
  have hθ : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta (Fq := Fq)
  have hθ1 : 1 ≤ ‖theta Fq K‖ := by
    rw [hθ]
    exact_mod_cast (Fintype.one_lt_card (α := Fq)).le
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u k
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hH0 u]
      exact b7t2_base r hr u k
    · have hN2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
      have hE2 : 2 ≤ Fintype.card Fq ^ r := le_trans hN2 (Nat.le_self_pow hr.ne' _)
      have hR : ∀ k : ℕ, Filter.Tendsto (fun m => ‖PowerSeries.coeff m (hasseT k
          ((if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^
                Fintype.card Fq ^ r)
           else 0))) * theta Fq K ^ m‖) Filter.atTop (nhds 0) := by
        intro k
        refine b7t2_add_tail _ _ (theta Fq K) (fun k => ?_) (fun k => ?_) k
        · by_cases h1 : Fintype.card Fq ^ r ≤ n
          · simp only [if_pos h1]
            exact ih (n - Fintype.card Fq ^ r) (by omega) u k
          · simp only [if_neg h1]
            exact (tendsto_const_nhds (x := (0 : ℝ))).congr
              (fun m => by simp [coeff_hasseT])
        · by_cases h2 : Fintype.card Fq ^ r ∣ n
          · simp only [if_pos h2]
            refine b7t2_sub_tail _ _ (theta Fq K) (fun k => ?_) (fun k => ?_) k
            · exact b7t2_frob_tendsto (Fintype.card Fq ^ r) hE2 (b7t2_natCast_pow_card r) (H u (n / Fintype.card Fq ^ r)) k (theta Fq K) hθ1
                (ih (n / Fintype.card Fq ^ r) (Nat.div_lt_self hn (by omega)) u k)
            · exact b7t2_C_tendsto _ k (theta Fq K)
          · simp only [if_neg h2]
            exact (tendsto_const_nhds (x := (0 : ℝ))).congr
              (fun m => by simp [coeff_hasseT])
      have hRF := (hrec u n).symm
      exact b7t2_level (Fintype.card Fq ^ r) hE2 (H u n) _ (theta Fq K ^ Fintype.card Fq ^ r) (theta Fq K) rfl hθ hRF hR k


/-- B7-T2 sub-helper S2 (summability of the Hasse evaluations). The Hasse derivatives of `H_i` are summable
at `θ`; this is the convergence input for all evaluations below (for `i = 0` it is the
summability inside `DrinfeldData.eval_hasseT_Gcol`). -/

lemma b7t2_summable (r : ℕ) (hr : 0 < r) (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) * H u n =
          (if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^ Fintype.card Fq ^ r)
           else 0))
    (i k : ℕ) (u : K) :
    Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b) := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq) (K := K)
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (b7t2_pdef (Fq := Fq) (K := K) r hr H hH0 hrec i u k)

private lemma b7t2_rf_alg_eq_mk {L : Type*} [Field L] (P : Polynomial L) :
    algebraMap (Polynomial L) (RatFunc L) P =
      RatFunc.ofFractionRing (Localization.mk P (1 : nonZeroDivisors (Polynomial L))) := by
  simp

private noncomputable def b7t2_qFrobR (Fq : Type*) [Field Fq] [Fintype Fq] (rk : ℕ) :
    RatFunc Fq →+* RatFunc Fq :=
  let q := (Fintype.card Fq ^ rk)
  let φ : Polynomial Fq →+* Polynomial Fq := (Polynomial.expand Fq q).toRingHom
  have hinj : Function.Injective φ := Polynomial.expand_injective (Nat.pow_pos (Fintype.card_pos (α := Fq)))
  let hφ : nonZeroDivisors (Polynomial Fq) ≤
      Submonoid.comap φ (nonZeroDivisors (Polynomial Fq)) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero
      (fun h0 => nonZeroDivisors.ne_zero hx (hinj (by rw [map_zero]; exact h0)))
  RatFunc.mapRingHom φ hφ

private lemma b7t2_qFrobR_poly (rk : ℕ) (hrk : 0 < rk) (P : Polynomial Fq) :
    b7t2_qFrobR Fq rk (algebraMap (Polynomial Fq) (RatFunc Fq) P) =
      algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.expand Fq ((Fintype.card Fq ^ rk)) P) := by
  let q := (Fintype.card Fq ^ rk)
  let φ : Polynomial Fq →+* Polynomial Fq := (Polynomial.expand Fq q).toRingHom
  have hinj : Function.Injective φ := Polynomial.expand_injective (Nat.pow_pos (Fintype.card_pos (α := Fq)))
  let hφ : nonZeroDivisors (Polynomial Fq) ≤
      Submonoid.comap φ (nonZeroDivisors (Polynomial Fq)) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero
      (fun h0 => nonZeroDivisors.ne_zero hx (hinj (by rw [map_zero]; exact h0)))
  change RatFunc.map φ hφ (algebraMap (Polynomial Fq) (RatFunc Fq) P) = _
  rw [b7t2_rf_alg_eq_mk, RatFunc.map_apply_ofFractionRing_mk]
  have h1 : (⟨φ (1 : Polynomial Fq), hφ (x := (1 : Polynomial Fq)) (by simp)⟩ :
      nonZeroDivisors (Polynomial Fq)) = 1 := by
    apply Subtype.ext
    simp [φ]
  have hr := (congr_arg (fun d => RatFunc.ofFractionRing (Localization.mk (φ P) d)) h1).trans
    (b7t2_rf_alg_eq_mk (φ P)).symm
  exact hr

private lemma b7t2_qFrobR_X (rk : ℕ) (hrk : 0 < rk) : b7t2_qFrobR Fq rk (RatFunc.X : RatFunc Fq) =
    (RatFunc.X : RatFunc Fq) ^ (Fintype.card Fq ^ rk) := by
  change b7t2_qFrobR Fq rk (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) =
    (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) ^ (Fintype.card Fq ^ rk)
  rw [b7t2_qFrobR_poly rk hrk, Polynomial.expand_X]
  simp

private lemma b7t2_qFrobR_injective (rk : ℕ) (hrk : 0 < rk) : Function.Injective (b7t2_qFrobR Fq rk) := by
  let q := (Fintype.card Fq ^ rk)
  let φ : Polynomial Fq →+* Polynomial Fq := (Polynomial.expand Fq q).toRingHom
  have hinj : Function.Injective φ := Polynomial.expand_injective (Nat.pow_pos (Fintype.card_pos (α := Fq)))
  let hφ : nonZeroDivisors (Polynomial Fq) ≤
      Submonoid.comap φ (nonZeroDivisors (Polynomial Fq)) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero
      (fun h0 => nonZeroDivisors.ne_zero hx (hinj (by rw [map_zero]; exact h0)))
  exact RatFunc.map_injective φ hφ hinj

private lemma b7t2_qPowRingHom_emb_expand (rk : ℕ) (hrk : 0 < rk) (P : Polynomial Fq) :
    qPowIterHom Fq K rk ((algebraMap (RatFunc Fq) K) (algebraMap (Polynomial Fq) (RatFunc Fq) P)) =
      (algebraMap (RatFunc Fq) K) (algebraMap (Polynomial Fq) (RatFunc Fq)
        (Polynomial.expand Fq ((Fintype.card Fq ^ rk)) P)) := by
  let q := (Fintype.card Fq ^ rk)
  let emb : Polynomial Fq →+* K :=
    (algebraMap (RatFunc Fq) K).comp (algebraMap (Polynomial Fq) (RatFunc Fq))
  let embFq : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  have hC : ∀ (c : Fq), (emb (Polynomial.C c)) ^ (Fintype.card Fq ^ rk) = emb (Polynomial.C c) := by
    intro c
    have hc : emb (Polynomial.C c) = embFq c := by simp [emb, embFq]
    rw [hc, ← map_pow, FiniteField.pow_card_pow]
  change qPowIterHom Fq K rk (emb P) = emb (Polynomial.expand Fq q P)
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      rw [map_add, map_add, map_add, hP, hQ]
      exact (map_add emb _ _).symm
  | monomial n c =>
      rw [Polynomial.expand_monomial]
      rw [show Polynomial.monomial n c = Polynomial.C c * Polynomial.X ^ n from
        (Polynomial.C_mul_X_pow_eq_monomial).symm]
      rw [show Polynomial.monomial (n * q) c = Polynomial.C c * Polynomial.X ^ (n * q) from
        (Polynomial.C_mul_X_pow_eq_monomial).symm]
      rw [qPowIterHom_apply]
      change (emb (Polynomial.C c * Polynomial.X ^ n) : K) ^ q =
        emb (Polynomial.C c * Polynomial.X ^ (n * q))
      rw [map_mul, map_mul, map_pow, map_pow]
      rw [mul_pow]
      rw [hC c]
      congr 1
      ring

private lemma b7t2_qFrobR_alg (rk : ℕ) (hrk : 0 < rk) (r : RatFunc Fq) :
    algebraMap (RatFunc Fq) K (b7t2_qFrobR Fq rk r) =
      (algebraMap (RatFunc Fq) K r) ^ (Fintype.card Fq ^ rk) := by
  let f : RatFunc Fq →+* K := (algebraMap (RatFunc Fq) K).comp (b7t2_qFrobR Fq rk)
  let g : RatFunc Fq →+* K := (qPowIterHom Fq K rk).comp (algebraMap (RatFunc Fq) K)
  have hfg : f = g := by
    apply IsFractionRing.ringHom_ext (A := Polynomial Fq)
    intro P
    change algebraMap (RatFunc Fq) K (b7t2_qFrobR Fq rk
      (algebraMap (Polynomial Fq) (RatFunc Fq) P)) =
      qPowIterHom Fq K rk (algebraMap (RatFunc Fq) K
        (algebraMap (Polynomial Fq) (RatFunc Fq) P))
    rw [b7t2_qFrobR_poly rk hrk, b7t2_qPowRingHom_emb_expand rk hrk]
  have h := DFunLike.congr_fun hfg r
  have h2 : g r = (algebraMap (RatFunc Fq) K r) ^ (Fintype.card Fq ^ rk) := by
    simp only [g, RingHom.comp_apply, qPowIterHom_apply]
  exact h.trans h2

private noncomputable def b7t2_twistMV (rk : ℕ) (hrk : 0 < rk) {m i : ℕ} (h : m ≤ i) :
    MvPolynomial (Fin m) (RatFunc Fq) →+* MvPolynomial (Fin i) (RatFunc Fq) :=
  (MvPolynomial.rename (Fin.castLE h)).toRingHom.comp
    ((MvPolynomial.expand ((Fintype.card Fq ^ rk)) (σ := Fin m) (R := RatFunc Fq)).toRingHom.comp
      (MvPolynomial.map (b7t2_qFrobR Fq rk)))

private noncomputable def b7t2_twistPM (rk : ℕ) (hrk : 0 < rk) {m i : ℕ} (h : m ≤ i)
    (Pm : Polynomial (MvPolynomial (Fin m) (RatFunc Fq))) :
    Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
  Pm.map (b7t2_twistMV rk hrk h)

private noncomputable def b7t2_liftPM (rk : ℕ) (hrk : 0 < rk) {m i : ℕ} (h : m ≤ i)
    (Pm : Polynomial (MvPolynomial (Fin m) (RatFunc Fq))) :
    Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
  Pm.map (MvPolynomial.rename (Fin.castLE h)).toRingHom

private noncomputable def b7t2_coeffPM (rk : ℕ) (hrk : 0 < rk) (i : ℕ)
    (D : Polynomial (RatFunc Fq)) :
    Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
  D.map (MvPolynomial.C (σ := Fin i) (R := RatFunc Fq))

private noncomputable def b7t2_constVarPow (rk : ℕ) (hrk : 0 < rk) (i : ℕ) (b : Fin i) :
    Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
  Polynomial.C (MvPolynomial.X b ^ (Fintype.card Fq ^ rk))

private lemma b7t2_aeval_map_qFrobR (rk : ℕ) (hrk : 0 < rk) {m : ℕ} (E : Fin m → K)
    (P : MvPolynomial (Fin m) (RatFunc Fq)) :
    MvPolynomial.aeval (R := RatFunc Fq) (fun b => E b ^ (Fintype.card Fq ^ rk))
        (MvPolynomial.map (b7t2_qFrobR Fq rk) P) =
      (MvPolynomial.aeval (R := RatFunc Fq) E P) ^ (Fintype.card Fq ^ rk) := by
  let f : MvPolynomial (Fin m) (RatFunc Fq) →+* K :=
    (MvPolynomial.aeval (R := RatFunc Fq)
      (fun b => E b ^ (Fintype.card Fq ^ rk))).toRingHom.comp
      (MvPolynomial.map (b7t2_qFrobR Fq rk))
  let g : MvPolynomial (Fin m) (RatFunc Fq) →+* K :=
    (qPowIterHom Fq K rk).comp (MvPolynomial.aeval (R := RatFunc Fq) E).toRingHom
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [f, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_C, MvPolynomial.aeval_C]
      simpa [qPowIterHom_apply] using b7t2_qFrobR_alg rk hrk (Fq := Fq) (K := K) r
    · intro b
      simp [f, g, qPowIterHom_apply]
  have h := DFunLike.congr_fun hfg P
  have h2 : g P = (MvPolynomial.aeval (R := RatFunc Fq) E P) ^ (Fintype.card Fq ^ rk) := by
    simp only [g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, qPowIterHom_apply]
  exact h.trans h2

private lemma b7t2_aeval_qFrobMV (rk : ℕ) (hrk : 0 < rk) {m i : ℕ} (h : m ≤ i) (u : K)
    (P : MvPolynomial (Fin m) (RatFunc Fq)) :
    MvPolynomial.aeval (R := RatFunc Fq)
        (fun b : Fin i => carlitzRankHyperExp (Fq := Fq) rk b.1 u)
        (b7t2_twistMV rk hrk (Fq := Fq) h P) =
      (MvPolynomial.aeval (R := RatFunc Fq)
        (fun b : Fin m => carlitzRankHyperExp (Fq := Fq) rk b.1 u) P) ^
        (Fintype.card Fq ^ rk) := by
  dsimp [b7t2_twistMV]
  rw [MvPolynomial.aeval_rename]
  rw [MvPolynomial.aeval_expand]
  have hcomp : ((fun b : Fin i => carlitzRankHyperExp (Fq := Fq) rk b.1 u) ∘
      (Fin.castLE h : Fin m → Fin i)) ^ (Fintype.card Fq ^ rk) =
      (fun b : Fin m => carlitzRankHyperExp (Fq := Fq) rk b.1 u ^ (Fintype.card Fq ^ rk)) := by
    funext b
    rfl
  rw [hcomp]
  exact b7t2_aeval_map_qFrobR rk hrk (Fq := Fq) (K := K)
    (fun b : Fin m => carlitzRankHyperExp (Fq := Fq) rk b.1 u) P

private lemma b7t2_evalPoly_lift (rk : ℕ) (hrk : 0 < rk) {m i : ℕ} (h : m ≤ i) (u : K)
    (Pm : Polynomial (MvPolynomial (Fin m) (RatFunc Fq))) :
    b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_liftPM rk hrk (Fq := Fq) h Pm) =
      b7t2_evalPoly rk (Fq := Fq) (K := K) m u Pm := by
  let f : MvPolynomial (Fin i) (RatFunc Fq) →+* K :=
    (MvPolynomial.aeval (R := RatFunc Fq)
      (fun b : Fin i => carlitzRankHyperExp (Fq := Fq) rk b.1 u)).toRingHom
  let g : MvPolynomial (Fin m) (RatFunc Fq) →+* K :=
    (MvPolynomial.aeval (R := RatFunc Fq)
      (fun b : Fin m => carlitzRankHyperExp (Fq := Fq) rk b.1 u)).toRingHom
  have hfg : f.comp (MvPolynomial.rename (Fin.castLE h)).toRingHom = g := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [f, g]
    · intro b
      simp [f, g]
  unfold b7t2_evalPoly b7t2_liftPM
  rw [Polynomial.map_map]
  exact congrArg (fun hh : MvPolynomial (Fin m) (RatFunc Fq) →+* K =>
    Pm.map hh) hfg

private lemma b7t2_evalPoly_twist (rk : ℕ) (hrk : 0 < rk) {m i : ℕ} (h : m ≤ i) (u : K)
    (Pm : Polynomial (MvPolynomial (Fin m) (RatFunc Fq))) :
    b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk (Fq := Fq) h Pm) =
      (b7t2_evalPoly rk (Fq := Fq) (K := K) m u Pm).map (qPowIterHom Fq K rk) := by
  unfold b7t2_evalPoly b7t2_twistPM
  ext n
  simp only [Polynomial.coeff_map]
  change MvPolynomial.aeval (R := RatFunc Fq)
      (fun b : Fin i => carlitzRankHyperExp (Fq := Fq) rk b.1 u)
      (b7t2_twistMV rk hrk (Fq := Fq) h (Pm.coeff n)) =
    qPowIterHom Fq K rk (MvPolynomial.aeval (R := RatFunc Fq)
      (fun b : Fin m => carlitzRankHyperExp (Fq := Fq) rk b.1 u) (Pm.coeff n))
  rw [b7t2_aeval_qFrobMV rk hrk, qPowIterHom_apply]

private lemma b7t2_evalPoly_coeffPM (rk : ℕ) (hrk : 0 < rk) (i : ℕ) (u : K) (D : Polynomial (RatFunc Fq)) :
    b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_coeffPM rk hrk (Fq := Fq) i D) =
      D.map (algebraMap (RatFunc Fq) K) := by
  unfold b7t2_evalPoly b7t2_coeffPM
  rw [Polynomial.map_map]
  congr 1
  ext r
  simp

private lemma b7t2_evalPoly_constVarPow (rk : ℕ) (hrk : 0 < rk) (i : ℕ) (u : K) (b : Fin i) :
    b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_constVarPow rk hrk (Fq := Fq) i b) =
      Polynomial.C (carlitzRankHyperExp (Fq := Fq) rk b.1 u ^ (Fintype.card Fq ^ rk)) := by
  simp [b7t2_evalPoly, b7t2_constVarPow]

private lemma b7t2_map_alg_twist (rk : ℕ) (hrk : 0 < rk) (D : Polynomial (RatFunc Fq)) :
    PowerSeries.map (qPowIterHom Fq K rk)
        (((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) =
      ((((D.map (b7t2_qFrobR Fq rk)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
        PowerSeries K)) := by
  ext n
  simp only [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map]
  rw [qPowIterHom_apply]
  exact (b7t2_qFrobR_alg rk hrk (Fq := Fq) (K := K) (D.coeff n)).symm

private noncomputable def b7t2_factor (rk : ℕ) (hrk : 0 < rk) (j : ℕ) : Polynomial (RatFunc Fq) :=
  Polynomial.X - Polynomial.C (RatFunc.X ^ ((Fintype.card Fq ^ rk) ^ j))

private lemma b7t2_factor_map_coe (rk : ℕ) (hrk : 0 < rk) (j : ℕ) :
    (((b7t2_factor rk hrk (Fq := Fq) j).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
        PowerSeries K) =
      PowerSeries.X - PowerSeries.C
        (theta Fq K ^ ((Fintype.card Fq ^ rk) ^ j)) := by
  simp [b7t2_factor, theta, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]

private lemma b7t2_factor_eval_ne_zero (rk : ℕ) (hrk : 0 < rk) (j : ℕ) (hj : 1 ≤ j) :
    Polynomial.aeval (theta Fq K) (b7t2_factor rk hrk (Fq := Fq) j) ≠ 0 := by
  have hq2 : 2 ≤ (Fintype.card Fq ^ rk) :=
    le_trans (Fintype.one_lt_card (α := Fq)) (Nat.le_self_pow hrk.ne' _)
  have hpow2 : 2 ≤ (Fintype.card Fq ^ rk) ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ ((Fintype.card Fq ^ rk)) ^ j := Nat.pow_le_pow_left hq2 j
  have hne1 : (Fintype.card Fq ^ rk) ^ j ≠ 1 := by omega
  have hXne : (RatFunc.X : RatFunc Fq) ≠
      (RatFunc.X : RatFunc Fq) ^ ((Fintype.card Fq ^ rk) ^ j) := by
    intro h
    change algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X =
      (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) ^
        ((Fintype.card Fq ^ rk) ^ j) at h
    rw [← map_pow] at h
    have hp := IsFractionRing.injective (Polynomial Fq) (RatFunc Fq) h
    have hc := congrArg (fun P : Polynomial Fq => P.coeff 1) hp
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc
    exact hne1 hc.symm
  have haev : Polynomial.aeval (theta Fq K) (b7t2_factor rk hrk (Fq := Fq) j) =
      theta Fq K - theta Fq K ^ ((Fintype.card Fq ^ rk) ^ j) := by
    simp [b7t2_factor, theta, map_pow]
  intro h0
  rw [haev] at h0
  have hθeq : theta Fq K = theta Fq K ^ ((Fintype.card Fq ^ rk) ^ j) := sub_eq_zero.mp h0
  have hrat : (RatFunc.X : RatFunc Fq) =
      (RatFunc.X : RatFunc Fq) ^ ((Fintype.card Fq ^ rk) ^ j) := by
    apply (algebraMap (RatFunc Fq) K).injective
    simpa [theta, map_pow] using hθeq
  exact hXne hrat

private def b7t2_DGood (rk : ℕ) (hrk : 0 < rk) (D : Polynomial (RatFunc Fq)) : Prop :=
  ∃ (c : RatFunc Fq) (l : List ℕ), c ≠ 0 ∧ (∀ j ∈ l, 1 ≤ j) ∧
    D = Polynomial.C c * (l.map (fun j => b7t2_factor rk hrk (Fq := Fq) j)).prod

private lemma b7t2_DGood_one (rk : ℕ) (hrk : 0 < rk) : b7t2_DGood rk hrk (Fq := Fq) (1 : Polynomial (RatFunc Fq)) := by
  refine ⟨1, [], one_ne_zero, by simp, ?_⟩
  simp

private lemma b7t2_DGood_factor_one (rk : ℕ) (hrk : 0 < rk) :
    b7t2_DGood rk hrk (Fq := Fq) (b7t2_factor rk hrk (Fq := Fq) 1) := by
  refine ⟨1, [1], one_ne_zero, by simp, ?_⟩
  simp [b7t2_factor]

private lemma b7t2_DGood_mul (rk : ℕ) (hrk : 0 < rk) {D1 D2 : Polynomial (RatFunc Fq)}
    (h1 : b7t2_DGood rk hrk (Fq := Fq) D1) (h2 : b7t2_DGood rk hrk (Fq := Fq) D2) :
    b7t2_DGood rk hrk (Fq := Fq) (D1 * D2) := by
  rcases h1 with ⟨c1, l1, hc1, hl1, rfl⟩
  rcases h2 with ⟨c2, l2, hc2, hl2, rfl⟩
  refine ⟨c1 * c2, l1 ++ l2, mul_ne_zero hc1 hc2, ?_, ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact hl1 j h
    · exact hl2 j h
  · simp [List.map_append, List.prod_append, Polynomial.C_mul]
    ring

private lemma b7t2_factor_map_qFrobR (rk : ℕ) (hrk : 0 < rk) (j : ℕ) :
    (b7t2_factor rk hrk (Fq := Fq) j).map (b7t2_qFrobR Fq rk) =
      b7t2_factor rk hrk (Fq := Fq) (j + 1) := by
  unfold b7t2_factor
  have hp : b7t2_qFrobR Fq rk ((RatFunc.X : RatFunc Fq) ^ ((Fintype.card Fq ^ rk) ^ j)) =
      (RatFunc.X : RatFunc Fq) ^ ((Fintype.card Fq ^ rk) ^ (j + 1)) := by
    rw [map_pow, b7t2_qFrobR_X rk hrk, ← pow_mul]
    congr 1
    rw [pow_succ']
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hp]

private lemma b7t2_DGood_twist (rk : ℕ) (hrk : 0 < rk) {D : Polynomial (RatFunc Fq)}
    (hD : b7t2_DGood rk hrk (Fq := Fq) D) :
    b7t2_DGood rk hrk (Fq := Fq) (D.map (b7t2_qFrobR Fq rk)) := by
  rcases hD with ⟨c, l, hc, hl, rfl⟩
  refine ⟨b7t2_qFrobR Fq rk c, l.map (· + 1), ?_, ?_, ?_⟩
  · intro h0
    apply hc
    apply b7t2_qFrobR_injective rk hrk
    simpa using h0
  · intro k hk
    rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
    have := hl j hj
    omega
  · have hprod : ∀ (l : List ℕ),
        (Polynomial.map (b7t2_qFrobR Fq rk) (l.map (fun j => b7t2_factor rk hrk (Fq := Fq) j)).prod) =
          (l.map (fun j => b7t2_factor rk hrk (Fq := Fq) (j + 1))).prod := by
      intro l
      induction l with
      | nil => simp
      | cons j t ih =>
          simp only [List.map_cons, List.prod_cons, Polynomial.map_mul, ih,
            b7t2_factor_map_qFrobR rk hrk]
    rw [Polynomial.map_mul, Polynomial.map_C, hprod, List.map_map]
    rfl

private lemma b7t2_DGood_eval_ne_zero (rk : ℕ) (hrk : 0 < rk)
    (D : Polynomial (RatFunc Fq)) (hD : b7t2_DGood rk hrk (Fq := Fq) D) :
    Polynomial.aeval (theta Fq K) D ≠ 0 := by
  rcases hD with ⟨c, l, hc, hl, rfl⟩
  have hcK : algebraMap (RatFunc Fq) K c ≠ 0 := by
    intro h0
    exact hc ((algebraMap (RatFunc Fq) K).injective (by simpa using h0))
  have hprod : ∀ (l : List ℕ), (∀ j ∈ l, 1 ≤ j) →
      Polynomial.aeval (theta Fq K)
        (l.map (fun j => b7t2_factor rk hrk (Fq := Fq) j)).prod ≠ 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons j t ih =>
        intro hl
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_ne_zero (b7t2_factor_eval_ne_zero rk hrk j (hl j (by simp)))
          (ih fun k hk => hl k (by simp [hk]))
  rw [map_mul]
  have hC : Polynomial.aeval (theta Fq K) (Polynomial.C c) =
      algebraMap (RatFunc Fq) K c := by
    simp
  rw [hC]
  exact mul_ne_zero hcK (hprod l hl)

private lemma b7t2_poly_map_qPowRingHom_coe (rk : ℕ) (hrk : 0 < rk) (P : Polynomial K) :
    (((P.map (qPowIterHom Fq K rk) : Polynomial K) : PowerSeries K)) =
      PowerSeries.map (qPowIterHom Fq K rk) (P : PowerSeries K) := by
  ext n
  simp [PowerSeries.coeff_map, Polynomial.coeff_coe]

private lemma b7t2_structure_core (rk : ℕ) (hrk : 0 < rk) (H : K → ℕ → PowerSeries K)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ (Fintype.card Fq ^ rk))) * H u n =
          (if (Fintype.card Fq ^ rk) ≤ n then H u (n - (Fintype.card Fq ^ rk)) else 0) +
          (if (Fintype.card Fq ^ rk) ∣ n then
            coeffPow ((Fintype.card Fq ^ rk)) (H u (n / (Fintype.card Fq ^ rk))) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) rk (n / (Fintype.card Fq ^ rk)) u ^ (Fintype.card Fq ^ rk))
           else 0))
    (i : ℕ) :
    ∃ (D : Polynomial (RatFunc Fq)) (Pm Qm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq))),
      Polynomial.aeval (theta Fq K) D ≠ 0 ∧
      ∀ u : K, ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i =
        ((b7t2_evalPoly rk i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
          ((b7t2_evalPoly rk i u Qm : Polynomial K) : PowerSeries K) := by
  let q := (Fintype.card Fq ^ rk)
  have hqpos : 0 < q := Nat.pow_pos Fintype.card_pos
  have hq2 : 2 ≤ q :=
    le_trans (Fintype.one_lt_card (α := Fq)) (Nat.le_self_pow hrk.ne' _)
  have hθne : theta Fq K ≠ 0 := by
    intro h
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h, norm_zero] at hn
    have hqreal : (0 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.card_pos
    linarith
  have hmain : ∀ i : ℕ, ∃ (D : Polynomial (RatFunc Fq))
      (Pm Qm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq))),
      b7t2_DGood rk hrk (Fq := Fq) D ∧
      ∀ u : K, ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i =
        ((b7t2_evalPoly rk (Fq := Fq) (K := K) i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
          ((b7t2_evalPoly rk (Fq := Fq) (K := K) i u Qm : Polynomial K) : PowerSeries K) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi0 : i = 0
      · subst i
        refine ⟨1, 1, 0, b7t2_DGood_one rk hrk, ?_⟩
        intro u
        simp [b7t2_evalPoly]
      · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
        by_cases hiq : i < q
        · have hqle : ¬ q ≤ i := by omega
          have hndvd : ¬ q ∣ i := by
            intro hd
            have := Nat.le_of_dvd hi_pos hd
            omega
          have hLne : (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) ≠ 0 := by
            intro h0
            have hc := congrArg PowerSeries.constantCoeff h0
            simp [PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C] at hc
            exact pow_ne_zero q hθne (by simpa using hc)
          have hHiu : ∀ u : K, H u i = 0 := by
            intro u
            have hLu := hrec u i
            change (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u i =
              (if q ≤ i then H u (i - q) else 0) +
              (if q ∣ i then coeffPow q (H u (i / q)) -
                PowerSeries.C (carlitzRankHyperExp (Fq := Fq) rk (i / q) u ^ q) else 0) at hLu
            simp only [if_neg hqle, if_neg hndvd, add_zero] at hLu
            rcases mul_eq_zero.mp hLu with h | h
            · exact absurd h hLne
            · exact h
          refine ⟨1, 0, 0, b7t2_DGood_one rk hrk, ?_⟩
          intro u
          rw [hHiu u]
          simp [b7t2_evalPoly]
        · have hiq_le : q ≤ i := by omega
          by_cases hdvd : q ∣ i
          · -- divisible case
            let m := i / q
            have hqm : q * m = i := by
              simpa [m] using Nat.mul_div_cancel' hdvd
            have hm_pos : 0 < m := by
              have : 0 < i / q := Nat.div_pos hiq_le hqpos
              simpa [m] using this
            have hm_lt : m < i := by
              have hlt : m < q * m := by
                calc m = 1 * m := (one_mul m).symm
                  _ < q * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
              omega
            have hsub_lt : i - q < i := by omega
            have hle : i - q ≤ i := Nat.sub_le i q
            have hm_le_i : m ≤ i := by
              simpa [m] using Nat.div_le_self i q
            obtain ⟨D2, P2, Q2, hg2, hid2⟩ := ih m hm_lt
            obtain ⟨D1, P1, Q1, hg1, hid1⟩ := ih (i - q) hsub_lt
            -- algebra abbreviations
            let TP2 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := b7t2_twistPM rk hrk hm_le_i P2
            let TQ2 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := b7t2_twistPM rk hrk hm_le_i Q2
            let LP1 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := b7t2_liftPM rk hrk hle P1
            let LQ1 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := b7t2_liftPM rk hrk hle Q1
            let CD1 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := b7t2_coeffPM rk hrk (Fq := Fq) i D1
            let CTD : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
              b7t2_coeffPM rk hrk (Fq := Fq) i (D2.map (b7t2_qFrobR Fq rk))
            let CL : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
              b7t2_coeffPM rk hrk (Fq := Fq) i (b7t2_factor rk hrk (Fq := Fq) 1)
            let Pm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
              CD1 * TP2 * CL + LP1 * CTD
            let Qm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) :=
              CD1 * TP2 * b7t2_constVarPow rk hrk (Fq := Fq) i ⟨0, hi_pos⟩ +
              CD1 * TQ2 + LQ1 * CTD -
              CD1 * CTD * b7t2_constVarPow rk hrk (Fq := Fq) i ⟨m, hm_lt⟩
            let D : Polynomial (RatFunc Fq) := D1 * (D2.map (b7t2_qFrobR Fq rk)) * b7t2_factor rk hrk (Fq := Fq) 1
            have hgD : b7t2_DGood rk hrk (Fq := Fq) D :=
              b7t2_DGood_mul rk hrk (b7t2_DGood_mul rk hrk hg1 (b7t2_DGood_twist rk hrk hg2))
                (b7t2_DGood_factor_one rk hrk)
            refine ⟨D, Pm, Qm, hgD, ?_⟩
            intro u
            -- abbreviations for power series polynomials
            have hP1i : (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u LP1 : Polynomial K) :
                PowerSeries K)) =
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) (i - q) u P1 : Polynomial K) :
                  PowerSeries K)) := by
              simp [LP1, b7t2_evalPoly_lift rk hrk]
            have hQ1i : (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u LQ1 : Polynomial K) :
                PowerSeries K)) =
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) (i - q) u Q1 : Polynomial K) :
                  PowerSeries K)) := by
              simp [LQ1, b7t2_evalPoly_lift rk hrk]
            have hD1e : (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u CD1 : Polynomial K) :
                PowerSeries K)) =
                (((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) := by
              simp [CD1, b7t2_evalPoly_coeffPM rk hrk]
            have hTDe : (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u CTD : Polynomial K) :
                PowerSeries K)) =
                ((((D2.map (b7t2_qFrobR Fq rk)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                  PowerSeries K)) := by
              simp [CTD, b7t2_evalPoly_coeffPM rk hrk]
            have hLe : (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u CL : Polynomial K) :
                PowerSeries K)) =
                ((((b7t2_factor rk hrk (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                  PowerSeries K)) := by
              simp [CL, b7t2_evalPoly_coeffPM rk hrk]
            have hLfac : ((((b7t2_factor rk hrk (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) :
                Polynomial K) : PowerSeries K)) =
                PowerSeries.X - PowerSeries.C (theta Fq K ^ q) := by
              simpa using b7t2_factor_map_coe rk hrk (Fq := Fq) (K := K) 1
            have hPe : (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u TP2 : Polynomial K) :
                PowerSeries K)) =
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i P2) : Polynomial K) :
                  PowerSeries K)) := rfl
            have hQe : (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u TQ2 : Polynomial K) :
                PowerSeries K)) =
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i Q2) : Polynomial K) :
                  PowerSeries K)) := rfl
            -- hrec at 0 and i
            have hq0 : ¬ q ≤ 0 := by omega
            have hsig0 : PowerSeries.map (qPowIterHom Fq K rk) (H u 0) =
                (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u 0 +
                  PowerSeries.C (carlitzRankHyperExp (Fq := Fq) rk 0 u ^ q) := by
              have h0 := hrec u 0
              change (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u 0 =
                (if q ≤ 0 then H u (0 - q) else 0) +
                (if q ∣ 0 then coeffPow q (H u (0 / q)) -
                  PowerSeries.C (carlitzRankHyperExp (Fq := Fq) rk (0 / q) u ^ q) else 0) at h0
              simp only [if_neg hq0, if_pos (dvd_zero q), Nat.zero_div, zero_add] at h0
              rw [eq_sub_iff_add_eq] at h0
              rw [← coeffPow_pow_eq_map rk]
              exact h0.symm
            have hrecu := hrec u i
            have hsig_m : PowerSeries.map (qPowIterHom Fq K rk) (H u m) =
                (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u i -
                  H u (i - q) + PowerSeries.C (carlitzRankHyperExp (Fq := Fq) rk m u ^ q) := by
              have hqle' : q ≤ i := hiq_le
              have hdvd' : q ∣ i := hdvd
              change (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u i =
                (if q ≤ i then H u (i - q) else 0) +
                (if q ∣ i then coeffPow q (H u (i / q)) -
                  PowerSeries.C (carlitzRankHyperExp (Fq := Fq) rk (i / q) u ^ q) else 0) at hrecu
              have hdiv_eq : i / q = m := rfl
              simp only [if_pos hqle', if_pos hdvd', hdiv_eq] at hrecu
              rw [coeffPow_pow_eq_map rk] at hrecu
              linear_combination -hrecu
            -- apply Frobenius to IH2
            have hσ2 := congrArg (PowerSeries.map (qPowIterHom Fq K rk)) (hid2 u)
            simp only [map_mul, map_add] at hσ2
            have hm_twP : PowerSeries.map (qPowIterHom Fq K rk)
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) m u P2 : Polynomial K) :
                  PowerSeries K)) =
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i P2) :
                  Polynomial K) : PowerSeries K)) := by
              rw [← b7t2_poly_map_qPowRingHom_coe rk hrk]
              rw [show (((b7t2_evalPoly rk (Fq := Fq) (K := K) m u P2).map (qPowIterHom Fq K rk) :
                    Polynomial K)) =
                  b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i P2) from
                (b7t2_evalPoly_twist rk hrk (Fq := Fq) (K := K) hm_le_i u P2).symm]
            have hm_twQ : PowerSeries.map (qPowIterHom Fq K rk)
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) m u Q2 : Polynomial K) :
                  PowerSeries K)) =
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i Q2) :
                  Polynomial K) : PowerSeries K)) := by
              rw [← b7t2_poly_map_qPowRingHom_coe rk hrk]
              rw [show (((b7t2_evalPoly rk (Fq := Fq) (K := K) m u Q2).map (qPowIterHom Fq K rk) :
                    Polynomial K)) =
                  b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i Q2) from
                (b7t2_evalPoly_twist rk hrk (Fq := Fq) (K := K) hm_le_i u Q2).symm]
            rw [b7t2_map_alg_twist rk hrk (D := D2), hm_twP, hm_twQ] at hσ2
            rw [hsig0, hsig_m] at hσ2
            -- hσ2 is the Frobenius relation; isolate H_i
            have hkey :
                ((((D2.map (b7t2_qFrobR Fq rk)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u i =
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i P2) :
                    Polynomial K) : PowerSeries K)) *
                  (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u 0 +
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i P2) :
                    Polynomial K) : PowerSeries K)) *
                  PowerSeries.C (carlitzRankHyperExp (Fq := Fq) rk 0 u ^ q) +
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i Q2) :
                    Polynomial K) : PowerSeries K)) +
                ((((D2.map (b7t2_qFrobR Fq rk)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) * H u (i - q) -
                ((((D2.map (b7t2_qFrobR Fq rk)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  PowerSeries.C (carlitzRankHyperExp (Fq := Fq) rk m u ^ q) := by
              linear_combination hσ2
            -- multiply by D1 and use IH1
            have h1iu := hid1 u
            rw [← hP1i, ← hQ1i] at h1iu
            have hsubst := congrArg (fun x : PowerSeries K =>
              ((((D2.map (b7t2_qFrobR Fq rk)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                  PowerSeries K)) * x) h1iu
            simp only [mul_add] at hsubst
            have hkey2 :
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  ((((D2.map (b7t2_qFrobR Fq rk)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  (PowerSeries.X - PowerSeries.C (theta Fq K ^ q))) * H u i =
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i P2) :
                    Polynomial K) : PowerSeries K)) *
                  (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u 0) +
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i P2) :
                    Polynomial K) : PowerSeries K)) *
                  PowerSeries.C (carlitzRankHyperExp (Fq := Fq) rk 0 u ^ q)) +
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u (b7t2_twistPM rk hrk hm_le_i Q2) :
                    Polynomial K) : PowerSeries K))) +
                ((((D2.map (b7t2_qFrobR Fq rk)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  ((((b7t2_evalPoly rk (Fq := Fq) (K := K) i u LP1 : Polynomial K) :
                    PowerSeries K)) * H u 0 +
                   (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u LQ1 : Polynomial K) :
                    PowerSeries K))) -
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  ((((D2.map (b7t2_qFrobR Fq rk)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  PowerSeries.C (carlitzRankHyperExp (Fq := Fq) rk m u ^ q)) := by
              have hmul := congrArg (fun x : PowerSeries K =>
                (((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) * x) hkey
              simp only [mul_add, mul_sub] at hmul
              -- commutations for the Hsub term
              linear_combination hmul + hsubst
            -- final equality
            have hfinal :
                ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                  ((((D2.map (b7t2_qFrobR Fq rk)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K)) *
                  ((((b7t2_factor rk hrk (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                    PowerSeries K))) * H u i =
                ((((b7t2_evalPoly rk (Fq := Fq) (K := K) i u CD1 : Polynomial K) :
                    PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u TP2 : Polynomial K) :
                    PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u CL : Polynomial K) :
                    PowerSeries K)) +
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u LP1 : Polynomial K) :
                    PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u CTD : Polynomial K) :
                    PowerSeries K))) * H u 0 +
                ((((b7t2_evalPoly rk (Fq := Fq) (K := K) i u CD1 : Polynomial K) :
                    PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u TP2 : Polynomial K) :
                    PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u
                    (b7t2_constVarPow rk hrk (Fq := Fq) i ⟨0, hi_pos⟩) : Polynomial K) :
                    PowerSeries K)) +
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u CD1 : Polynomial K) :
                    PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u TQ2 : Polynomial K) :
                    PowerSeries K)) +
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u LQ1 : Polynomial K) :
                    PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u CTD : Polynomial K) :
                    PowerSeries K)) -
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u CD1 : Polynomial K) :
                    PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u CTD : Polynomial K) :
                    PowerSeries K)) *
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u
                    (b7t2_constVarPow rk hrk (Fq := Fq) i ⟨m, hm_lt⟩) : Polynomial K) :
                    PowerSeries K))) := by
              rw [hD1e, hTDe, hLe, hLfac, hPe, hQe]
              rw [b7t2_evalPoly_constVarPow rk hrk, b7t2_evalPoly_constVarPow rk hrk]
              simp only [Polynomial.coe_C]
              linear_combination hkey2
            -- close final goal
            calc
              ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i
                = ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                    ((((D2.map (b7t2_qFrobR Fq rk)).map (algebraMap (RatFunc Fq) K) : Polynomial K) :
                      PowerSeries K)) *
                    ((((b7t2_factor rk hrk (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) :
                      Polynomial K) : PowerSeries K))) * H u i := by
                      simp [D, Polynomial.map_mul, Polynomial.coe_mul, mul_assoc]
              _ = _ := hfinal
              _ = (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u Pm : Polynomial K) :
                    PowerSeries K)) * H u 0 +
                  (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u Qm : Polynomial K) :
                    PowerSeries K)) := by
                      simp [Pm, Qm, b7t2_evalPoly, Polynomial.map_add, Polynomial.map_mul,
                        Polynomial.map_sub, Polynomial.coe_add, Polynomial.coe_mul,
                        Polynomial.coe_sub]
          · -- not divisible case
            have hqle : q ≤ i := hiq_le
            have hsub_lt : i - q < i := by omega
            have hle : i - q ≤ i := Nat.sub_le i q
            obtain ⟨D1, P1, Q1, hg1, hid1⟩ := ih (i - q) hsub_lt
            let LP1 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := b7t2_liftPM rk hrk hle P1
            let LQ1 : Polynomial (MvPolynomial (Fin i) (RatFunc Fq)) := b7t2_liftPM rk hrk hle Q1
            refine ⟨D1 * b7t2_factor rk hrk (Fq := Fq) 1, LP1, LQ1,
              b7t2_DGood_mul rk hrk hg1 (b7t2_DGood_factor_one rk hrk), ?_⟩
            intro u
            have hP1i : (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u LP1 : Polynomial K) :
                PowerSeries K)) =
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) (i - q) u P1 : Polynomial K) :
                  PowerSeries K)) := by
              simp [LP1, b7t2_evalPoly_lift rk hrk]
            have hQ1i : (((b7t2_evalPoly rk (Fq := Fq) (K := K) i u LQ1 : Polynomial K) :
                PowerSeries K)) =
                (((b7t2_evalPoly rk (Fq := Fq) (K := K) (i - q) u Q1 : Polynomial K) :
                  PowerSeries K)) := by
              simp [LQ1, b7t2_evalPoly_lift rk hrk]
            have hrecu := hrec u i
            change (PowerSeries.X - PowerSeries.C (theta Fq K ^ q)) * H u i =
              (if q ≤ i then H u (i - q) else 0) +
              (if q ∣ i then coeffPow q (H u (i / q)) -
                PowerSeries.C (carlitzRankHyperExp (Fq := Fq) rk (i / q) u ^ q) else 0) at hrecu
            simp only [if_pos hqle, if_neg hdvd, add_zero] at hrecu
            have hL' : ((((b7t2_factor rk hrk (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) :
                Polynomial K) : PowerSeries K)) =
                PowerSeries.X - PowerSeries.C (theta Fq K ^ q) := by
              simpa using b7t2_factor_map_coe rk hrk (Fq := Fq) (K := K) 1
            have hIH := hid1 u
            rw [← hP1i, ← hQ1i] at hIH
            calc
              (((D1 * b7t2_factor rk hrk (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) :
                  Polynomial K) : PowerSeries K) * H u i
                = ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
                    ((((b7t2_factor rk hrk (Fq := Fq) 1).map (algebraMap (RatFunc Fq) K) :
                      Polynomial K) : PowerSeries K))) * H u i := by
                      simp [Polynomial.map_mul, Polynomial.coe_mul]
              _ = ((((D1.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K))) *
                    H u (i - q) := by
                      rw [mul_assoc, hL', hrecu]
              _ = _ := hIH
  obtain ⟨D, Pm, Qm, hg, hid⟩ := hmain i
  exact ⟨D, Pm, Qm, b7t2_DGood_eval_ne_zero rk hrk D hg, hid⟩


/-- B7-T2 sub-helper S1 (structure, algebraic). For each `i` there are `D` over `k`
(a nonzero constant times a product of factors `X - θ^{q^j}`, `j ≥ 1`, so `D(θ) ≠ 0`) and
polynomials `P, Q` over `k` in the `e^{[b]}(u)`, `b < i`, with
`D · H_i = P · H_0 + Q` for every `u`. Proof by strong induction on `i` from `hrec`: for
`q ∣ n`, multiply `(X - θ^q) H_n = H_{n-q} + σH_{n/q} - E^q` through by `σ(D_{n/q})`, and use
`σH_0 = (X - θ^q) H_0 + E_0^q` (from `hrec` at `n = 0`) and `σ(D P H_0 + …)` for the twist. -/

lemma b7t2_structure (r : ℕ) (hr : 0 < r) (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) * H u n =
          (if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^ Fintype.card Fq ^ r)
           else 0))
    (i : ℕ) :
    ∃ (D : Polynomial (RatFunc Fq)) (Pm Qm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq))),
      Polynomial.aeval (theta Fq K) D ≠ 0 ∧
      ∀ u : K, ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i =
        ((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
          ((b7t2_evalPoly r i u Qm : Polynomial K) : PowerSeries K) := by
  exact b7t2_structure_core r hr H hrec i

/-- B7-T2 helper (rank-`r` copy of D9-T2): Cauchy product of two `θ`-evaluations in the ultrametric field `K`. The
nonarchimedean Cauchy product (`Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal`) needs only
summability of the two families and of the product family, which holds since `K` is
nonarchimedean (`NonarchimedeanRing` instance built from `IsUltrametricDist`). -/
private lemma b7t2_cauchy (F G : PowerSeries K)
    (hF : Summable (fun b : ℕ => PowerSeries.coeff b F * theta Fq K ^ b))
    (hG : Summable (fun b : ℕ => PowerSeries.coeff b G * theta Fq K ^ b)) :
    Summable (fun b : ℕ => PowerSeries.coeff b (F * G) * theta Fq K ^ b) ∧
    ∑' b : ℕ, PowerSeries.coeff b (F * G) * theta Fq K ^ b =
      (∑' b : ℕ, PowerSeries.coeff b F * theta Fq K ^ b) *
        (∑' b : ℕ, PowerSeries.coeff b G * theta Fq K ^ b) := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  letI : NonarchimedeanRing K :=
    { toIsTopologicalRing := inferInstance
      is_nonarchimedean := (IsUltrametricDist.nonarchimedeanAddGroup (M := K)).is_nonarchimedean }
  have hprod := hF.mul_of_nonarchimedean hG
  have hkey : ∀ n : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (PowerSeries.coeff kl.1 F * theta Fq K ^ kl.1) *
        (PowerSeries.coeff kl.2 G * theta Fq K ^ kl.2) =
      PowerSeries.coeff n (F * G) * theta Fq K ^ n := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
    rw [← h, pow_add]
    ring
  have hsum : Summable (fun n : ℕ => PowerSeries.coeff n (F * G) * theta Fq K ^ n) := by
    have h := summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun b : ℕ => PowerSeries.coeff b F * theta Fq K ^ b)
      (g := fun b : ℕ => PowerSeries.coeff b G * theta Fq K ^ b) hprod
    exact (summable_congr hkey).mp h
  refine ⟨hsum, ?_⟩
  have h := Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hF hG hprod
  rw [h]
  exact tsum_congr fun n => (hkey n).symm

/-- B7-T2 sub-helper S3 (Cauchy product for Hasse evaluations). If the Hasse
evaluations of `f` and `g` at `θ` are summable, so are those of `f * g`, and the evaluation of
`𝒟^{[k]}(f g)` is the finite Cauchy sum `∑_j (𝒟^{[j]} f)(θ) (𝒟^{[k-j]} g)(θ)`
(Leibniz `hasseT_mul` plus the non-archimedean Cauchy product of convergent series). -/
private lemma b7t2_ev_mul (f g : PowerSeries K)
    (hf : ∀ k : ℕ, Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k f) * theta Fq K ^ b))
    (hg : ∀ k : ℕ, Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k g) * theta Fq K ^ b))
    (k : ℕ) :
    Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k (f * g)) * theta Fq K ^ b) ∧
    ∑' b : ℕ, PowerSeries.coeff b (hasseT k (f * g)) * theta Fq K ^ b =
      ∑ j ∈ Finset.range (k + 1), (∑' b : ℕ, PowerSeries.coeff b (hasseT j f) * theta Fq K ^ b) *
        (∑' b : ℕ, PowerSeries.coeff b (hasseT (k - j) g) * theta Fq K ^ b) := by
  have hLeib : ∀ b : ℕ, PowerSeries.coeff b (hasseT k (f * g)) * theta Fq K ^ b =
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff b (hasseT i f * hasseT (k - i) g) * theta Fq K ^ b := by
    intro b
    rw [hasseT_mul, map_sum, Finset.sum_mul]
  have hcs := fun i : ℕ => b7t2_cauchy (Fq := Fq) (K := K) (hasseT i f) (hasseT (k - i) g)
    (hf i) (hg (k - i))
  have hfun : (fun b : ℕ => PowerSeries.coeff b (hasseT k (f * g)) * theta Fq K ^ b) =
      fun b : ℕ => ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff b (hasseT i f * hasseT (k - i) g) * theta Fq K ^ b :=
    funext hLeib
  have hsumm : Summable (fun b : ℕ => PowerSeries.coeff b (hasseT k (f * g)) * theta Fq K ^ b) := by
    rw [hfun]
    exact summable_sum fun i _ => (hcs i).1
  refine ⟨hsumm, ?_⟩
  rw [tsum_congr hLeib, Summable.tsum_finsetSum fun i _ => (hcs i).1]
  exact Finset.sum_congr rfl fun i _ => (hcs i).2

/-- B7-T2 helper (rank-`r` copy of D9-T2): the `θ`-evaluation of the Hasse derivatives of a polynomial `Q` over `K` is the
finite sum `(𝒟^{[j]} Q)(θ)`, so it has `HasSum` (the terms vanish beyond `deg Q`). -/
private lemma b7t2_hasse_polyK (Q : Polynomial K) (j : ℕ) :
    HasSum (fun b : ℕ => PowerSeries.coeff b (hasseT j ((Q : Polynomial K) : PowerSeries K)) *
        theta Fq K ^ b)
      ((Polynomial.hasseDeriv j Q).eval (theta Fq K)) := by
  have hterm : ∀ b : ℕ, PowerSeries.coeff b (hasseT j ((Q : Polynomial K) : PowerSeries K)) *
      theta Fq K ^ b = (Polynomial.hasseDeriv j Q).coeff b * theta Fq K ^ b := by
    intro b
    rw [coeff_hasseT, Polynomial.coeff_coe, Polynomial.hasseDeriv_coeff]
  have hdeg : (Polynomial.hasseDeriv j Q).natDegree < Q.natDegree + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_hasseDeriv_le Q j) (by omega)
  simp_rw [hterm]
  have hzero : ∀ b ∉ Finset.range (Q.natDegree + 1),
      (Polynomial.hasseDeriv j Q).coeff b * theta Fq K ^ b = 0 := by
    intro b hb
    rw [Finset.mem_range, not_lt] at hb
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hb)]
    simp
  have hfin : HasSum (fun b : ℕ => (Polynomial.hasseDeriv j Q).coeff b * theta Fq K ^ b)
      (∑ b ∈ Finset.range (Q.natDegree + 1), (Polynomial.hasseDeriv j Q).coeff b * theta Fq K ^ b) :=
    hasSum_sum_of_ne_finset_zero hzero
  rw [Polynomial.eval_eq_sum_range' hdeg]
  exact hfin

/-- B7-T2 sub-helper S4 (polynomial coefficients). For a polynomial `P` over `k` in the
`e^{[b]}`, `b < i`, the Hasse evaluations of `P_u` at `θ` are summable and, as functions of `u`,
lie in the algebra generated over `k` by the `e^{[b]}`, `b < i`. -/
private lemma b7t2_poly_mem (r : ℕ) (i : ℕ) (Pm : Polynomial (MvPolynomial (Fin i) (RatFunc Fq))) :
    (∀ (u : K) (j : ℕ), Summable (fun b : ℕ => PowerSeries.coeff b
        (hasseT j ((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b)) ∧
    ∀ j : ℕ, (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
        (hasseT j ((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) ∈
      Algebra.adjoin (RatFunc Fq)
        {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u} := by
  refine ⟨fun u j => (b7t2_hasse_polyK (Fq := Fq) (K := K) _ j).summable, fun j => ?_⟩
  have hG : ∀ b : Fin i, (fun u : K => carlitzRankHyperExp (Fq := Fq) r (b : ℕ) u) ∈
      Algebra.adjoin (RatFunc Fq) {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u} :=
    fun b => Algebra.subset_adjoin ⟨b.1, b.2, rfl⟩
  have hAeval : ∀ c : MvPolynomial (Fin i) (RatFunc Fq),
      MvPolynomial.aeval (R := RatFunc Fq) (fun b : Fin i => fun u : K => carlitzRankHyperExp (Fq := Fq) r (b : ℕ) u) c ∈
        Algebra.adjoin (RatFunc Fq)
          {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u} := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C]
      exact Subalgebra.algebraMap_mem _ r
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p b hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact Subalgebra.mul_mem _ hp (hG b)
  have hev : ∀ (c : MvPolynomial (Fin i) (RatFunc Fq)) (u : K),
      MvPolynomial.aeval (R := RatFunc Fq)
          (fun b : Fin i => fun u : K => carlitzRankHyperExp (Fq := Fq) r (b : ℕ) u) c u =
        MvPolynomial.aeval (R := RatFunc Fq) (fun b : Fin i => carlitzRankHyperExp (Fq := Fq) r (b : ℕ) u) c :=
    fun c u => MvPolynomial.comp_aeval_apply
      (fun b : Fin i => fun u : K => carlitzRankHyperExp (Fq := Fq) r (b : ℕ) u)
      (Pi.evalAlgHom (RatFunc Fq) (fun _ : K => K) u) c
  have hfun : (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
        (hasseT j ((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) =
      ∑ n ∈ Finset.range ((Polynomial.hasseDeriv j Pm).natDegree + 1),
        algebraMap (RatFunc Fq) (K → K) (RatFunc.X ^ n) *
          MvPolynomial.aeval (R := RatFunc Fq)
            (fun b : Fin i => fun u : K => carlitzRankHyperExp (Fq := Fq) r (b : ℕ) u)
            ((Polynomial.hasseDeriv j Pm).coeff n) := by
    funext u
    rw [(b7t2_hasse_polyK (Fq := Fq) (K := K) _ j).tsum_eq, b7t2_evalPoly,
      Polynomial.hasseDeriv_map, Finset.sum_apply]
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
      (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Pi.mul_apply,
      Pi.algebraMap_apply, Pi.pow_apply, hev, theta, map_pow]
    ring
  rw [hfun]
  exact Subalgebra.sum_mem _ fun n _ =>
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hAeval _)

/-- B7-T2 sub-helper S5 (polynomial Hasse derivatives at `θ`). For `D` over `k`, the
`θ`-evaluation of `𝒟^{[j]} D` is `(hasseDeriv j D)(θ)`; it is a finite sum, so `HasSum`. -/
private lemma b7t2_hasse_ratpoly (D : Polynomial (RatFunc Fq)) (j : ℕ) :
    HasSum (fun b : ℕ => PowerSeries.coeff b
        (hasseT j ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
          theta Fq K ^ b)
      (Polynomial.aeval (theta Fq K) (Polynomial.hasseDeriv j D)) := by
  have hterm : ∀ b : ℕ, PowerSeries.coeff b
        (hasseT j ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
          theta Fq K ^ b =
        algebraMap (RatFunc Fq) K ((Polynomial.hasseDeriv j D).coeff b) * theta Fq K ^ b := by
    intro b
    rw [coeff_hasseT, Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.hasseDeriv_coeff,
      map_mul, map_natCast]
  have hdeg : (Polynomial.hasseDeriv j D).natDegree < D.natDegree + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_hasseDeriv_le D j) (by omega)
  simp_rw [hterm]
  have hzero : ∀ b ∉ Finset.range (D.natDegree + 1),
      algebraMap (RatFunc Fq) K ((Polynomial.hasseDeriv j D).coeff b) * theta Fq K ^ b = 0 := by
    intro b hb
    rw [Finset.mem_range, not_lt] at hb
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hb)]
    simp
  have hfin : HasSum (fun b : ℕ => algebraMap (RatFunc Fq) K ((Polynomial.hasseDeriv j D).coeff b) *
      theta Fq K ^ b) (∑ b ∈ Finset.range (D.natDegree + 1),
        algebraMap (RatFunc Fq) K ((Polynomial.hasseDeriv j D).coeff b) * theta Fq K ^ b) :=
    hasSum_sum_of_ne_finset_zero hzero
  rw [Polynomial.aeval_eq_sum_range' hdeg]
  simp only [Algebra.smul_def]
  exact hfin

/-- B7-core helper T2 (rank-`r` copy of `d9_hasse_affine`, `Q = q^r`). Proved from the rank-`r`
copies of the D9-T2 machinery: `b7t2_structure` (the Frobenius-twisted structure relation) and
`b7t2_summable` (Hasse summability), with the Leibniz/triangular argument of `d9_hasse_affine`. -/
private lemma b7_hasse_affine (r : ℕ) (hr : 0 < r) (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)
    (hrec : ∀ (u : K) (n : ℕ),
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ Fintype.card Fq ^ r)) * H u n =
          (if Fintype.card Fq ^ r ≤ n then H u (n - Fintype.card Fq ^ r) else 0) +
          (if Fintype.card Fq ^ r ∣ n then
            coeffPow (Fintype.card Fq ^ r) (H u (n / Fintype.card Fq ^ r)) -
              PowerSeries.C (carlitzRankHyperExp (Fq := Fq) r (n / Fintype.card Fq ^ r) u ^
                Fintype.card Fq ^ r)
           else 0))
    (i k : ℕ) :
    (fun u : K => ∑' b, PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b) ∈
      Algebra.adjoin (RatFunc Fq)
        ({f | ∃ j ≤ k, f = fun u : K =>
            addConst (Fintype.card Fq ^ r)
              ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff j 0) u} ∪
         {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u}) := by
  classical
  obtain ⟨D, Pm, Qm, hD, hid⟩ := b7t2_structure (Fq := Fq) (K := K) r hr H hH0 hrec i
  obtain ⟨hPsum, hPmem⟩ := b7t2_poly_mem (Fq := Fq) (K := K) r i Pm
  obtain ⟨hQsum, hQmem⟩ := b7t2_poly_mem (Fq := Fq) (K := K) r i Qm
  have hDsum : ∀ j : ℕ, Summable (fun b : ℕ => PowerSeries.coeff b
      (hasseT j ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
        theta Fq K ^ b) :=
    fun j => (b7t2_hasse_ratpoly (Fq := Fq) (K := K) D j).summable
  have hDval : ∀ j : ℕ, ∑' b : ℕ, PowerSeries.coeff b
      (hasseT j ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)) *
        theta Fq K ^ b = Polynomial.aeval (theta Fq K) (Polynomial.hasseDeriv j D) :=
    fun j => (b7t2_hasse_ratpoly (Fq := Fq) (K := K) D j).tsum_eq
  have hcrat : ∀ j : ℕ, ∃ r : RatFunc Fq,
      Polynomial.aeval (theta Fq K) (Polynomial.hasseDeriv j D) =
        algebraMap (RatFunc Fq) K r := by
    intro j
    refine ⟨Polynomial.aeval (RatFunc.X : RatFunc Fq) (Polynomial.hasseDeriv j D), ?_⟩
    exact Polynomial.aeval_algebraMap_apply (R := RatFunc Fq) (A := RatFunc Fq) (B := K) _ _
  choose ρ hρ using hcrat
  have hD0 : Polynomial.aeval (theta Fq K) D ≠ 0 := hD
  have hr0 : ρ 0 ≠ 0 := by
    intro h
    apply hD0
    have h0 := hρ 0
    rw [Polynomial.hasseDeriv_zero'] at h0
    rw [h0, h, map_zero]
  have hne : algebraMap (RatFunc Fq) K (ρ 0) ≠ 0 := (map_ne_zero _).mpr hr0
  have hadd : ∀ (k : ℕ) (f g : PowerSeries K), hasseT k (f + g) = hasseT k f + hasseT k g := by
    intro k f g
    ext b
    simp [coeff_hasseT, mul_add]
  -- pointwise triangular identity: `𝒟^{[k]}` at `θ` of `D H_i = P H_0 + Q`
  have hEq : ∀ (u : K) (k : ℕ),
      algebraMap (RatFunc Fq) K (ρ 0) *
          (∑' b : ℕ, PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b) +
        ∑ j ∈ Finset.range k, algebraMap (RatFunc Fq) K (ρ (j + 1)) *
          (∑' b : ℕ, PowerSeries.coeff b (hasseT (k - (j + 1)) (H u i)) * theta Fq K ^ b) =
      ∑ j ∈ Finset.range (k + 1),
          (∑' b : ℕ, PowerSeries.coeff b
            (hasseT j ((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) *
            addConst (Fintype.card Fq ^ r)
              ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff (k - j) 0) u +
        ∑' b : ℕ, PowerSeries.coeff b
          (hasseT k ((b7t2_evalPoly r i u Qm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b := by
    intro u k
    have hL := b7t2_ev_mul ((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K)
      (H u i) (fun j => hDsum j) (fun j => b7t2_summable r hr H hH0 hrec i j u) k
    have hR := b7t2_ev_mul ((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K) (H u 0)
      (fun j => hPsum u j) (fun j => b7t2_summable r hr H hH0 hrec 0 j u) k
    have hLHS : ∑' b : ℕ, PowerSeries.coeff b (hasseT k
          (((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i)) *
            theta Fq K ^ b =
        algebraMap (RatFunc Fq) K (ρ 0) *
          (∑' b : ℕ, PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b) +
        ∑ j ∈ Finset.range k, algebraMap (RatFunc Fq) K (ρ (j + 1)) *
          (∑' b : ℕ, PowerSeries.coeff b (hasseT (k - (j + 1)) (H u i)) * theta Fq K ^ b) := by
      rw [hL.2]
      simp only [hDval, hρ]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      ring
    have hsplit : ∀ b : ℕ, PowerSeries.coeff b (hasseT k
          (((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
            ((b7t2_evalPoly r i u Qm : Polynomial K) : PowerSeries K))) * theta Fq K ^ b =
        PowerSeries.coeff b (hasseT k (((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K) *
          H u 0)) * theta Fq K ^ b +
        PowerSeries.coeff b (hasseT k ((b7t2_evalPoly r i u Qm : Polynomial K) : PowerSeries K)) *
          theta Fq K ^ b := by
      intro b
      rw [hadd, map_add, add_mul]
    have hRHS : ∑' b : ℕ, PowerSeries.coeff b (hasseT k
          (((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
            ((b7t2_evalPoly r i u Qm : Polynomial K) : PowerSeries K))) * theta Fq K ^ b =
        ∑ j ∈ Finset.range (k + 1),
          (∑' b : ℕ, PowerSeries.coeff b
            (hasseT j ((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) *
            addConst (Fintype.card Fq ^ r)
              ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff (k - j) 0) u +
        ∑' b : ℕ, PowerSeries.coeff b
          (hasseT k ((b7t2_evalPoly r i u Qm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b := by
      simp only [hsplit]
      rw [Summable.tsum_add hR.1 (hQsum u k), hR.2]
      simp only [b7_hasse_H0 r hr H hH0 u]
    have hE : ∑' b : ℕ, PowerSeries.coeff b (hasseT k
          (((D.map (algebraMap (RatFunc Fq) K) : Polynomial K) : PowerSeries K) * H u i)) *
            theta Fq K ^ b =
        ∑' b : ℕ, PowerSeries.coeff b (hasseT k
          (((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K) * H u 0 +
            ((b7t2_evalPoly r i u Qm : Polynomial K) : PowerSeries K))) * theta Fq K ^ b := by
      rw [hid u]
    exact hLHS.symm.trans (hE.trans hRHS)
  have hsubE : ∀ k : ℕ, {f : K → K | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u} ⊆
      ({f | ∃ j ≤ k, f = fun u : K =>
            addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff j 0) u} ∪
         {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u}) :=
    fun k f hf => Or.inr hf
  have hmain : ∀ k : ℕ, (fun u : K => ∑' b : ℕ, PowerSeries.coeff b (hasseT k (H u i)) *
      theta Fq K ^ b) ∈ Algebra.adjoin (RatFunc Fq)
        ({f | ∃ j ≤ k, f = fun u : K =>
            addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff j 0) u} ∪
         {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u}) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hlift : ∀ m, m ≤ k → ∀ x : K → K,
          x ∈ Algebra.adjoin (RatFunc Fq) (
            {f | ∃ j ≤ m, f = fun u : K =>
              addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff j 0) u} ∪
            {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u}) →
          x ∈ Algebra.adjoin (RatFunc Fq) (
            {f | ∃ j ≤ k, f = fun u : K =>
              addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff j 0) u} ∪
            {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u}) := by
        intro m hm x hx
        refine Algebra.adjoin_mono ?_ hx
        rintro f (⟨j, hj, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact Or.inl ⟨j, le_trans hj hm, rfl⟩
        · exact Or.inr ⟨b, hb, rfl⟩
      have hgam : ∀ j, j ≤ k → (fun u : K =>
          addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff j 0) u) ∈
          Algebra.adjoin (RatFunc Fq) ({f | ∃ j ≤ k, f = fun u : K =>
              addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff j 0) u} ∪
            {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u}) :=
        fun j hj => Algebra.subset_adjoin (Or.inl ⟨j, hj, rfl⟩)
      have hPm : ∀ j, (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
          (hasseT j ((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) ∈
          Algebra.adjoin (RatFunc Fq) ({f | ∃ j ≤ k, f = fun u : K =>
              addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff j 0) u} ∪
            {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u}) :=
        fun j => Algebra.adjoin_mono (hsubE k) (hPmem j)
      have hQm : ∀ j, (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
          (hasseT j ((b7t2_evalPoly r i u Qm : Polynomial K) : PowerSeries K)) * theta Fq K ^ b) ∈
          Algebra.adjoin (RatFunc Fq) ({f | ∃ j ≤ k, f = fun u : K =>
              addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff j 0) u} ∪
            {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u}) :=
        fun j => Algebra.adjoin_mono (hsubE k) (hQmem j)
      have hfun : (fun u : K => ∑' b : ℕ, PowerSeries.coeff b (hasseT k (H u i)) *
          theta Fq K ^ b) =
          algebraMap (RatFunc Fq) (K → K) (ρ 0)⁻¹ *
            ((∑ j ∈ Finset.range (k + 1), (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
                (hasseT j ((b7t2_evalPoly r i u Pm : Polynomial K) : PowerSeries K)) *
                  theta Fq K ^ b) * (fun u : K =>
                addConst (Fintype.card Fq ^ r)
                  ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff (k - j) 0) u)) +
              (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
                (hasseT k ((b7t2_evalPoly r i u Qm : Polynomial K) : PowerSeries K)) *
                  theta Fq K ^ b) -
              ∑ j ∈ Finset.range k, algebraMap (RatFunc Fq) (K → K) (ρ (j + 1)) *
                (fun u : K => ∑' b : ℕ, PowerSeries.coeff b
                  (hasseT (k - (j + 1)) (H u i)) * theta Fq K ^ b)) := by
        funext u
        simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
          Pi.algebraMap_apply, map_inv₀]
        rw [eq_inv_mul_iff_mul_eq₀ hne]
        linear_combination hEq u k
      rw [hfun]
      refine mul_mem (Subalgebra.algebraMap_mem _ _) ?_
      refine sub_mem (add_mem (sum_mem (fun j hj => mul_mem (hPm j)
        (hgam (k - j) (Nat.sub_le k j)))) (hQm k)) (sum_mem (fun j hj => ?_))
      have hjk : j < k := Finset.mem_range.mp hj
      exact mul_mem (Subalgebra.algebraMap_mem _ _)
        (hlift (k - (j + 1)) (Nat.sub_le _ _) _ (ih (k - (j + 1)) (by omega)))
  exact hmain k

/-- B7-core helper T3 (rank-`r` copy of `d9_tri_mem`, pure algebra). For `a ≥ 1`, `e_r^{[a]} - γ_a`
lies in the algebra generated by `(γ_c)_{c<a}`, `(e_r^{[b]})_{b<a}`, `u`, `e_r`. -/
private lemma b7_tri_mem (r : ℕ) (hr : 0 < r) (H : K → ℕ → PowerSeries K)
    (hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩)
    (hc : ∀ (u : K) (a : ℕ), ∑ i ∈ Finset.range (a + 1),
        ∑' b, PowerSeries.coeff b (hasseT (a - i) (H u i)) * theta Fq K ^ b =
          carlitzRankHyperExp (Fq := Fq) r a u - if a = 0 then u else 0)
    (hT2 : ∀ i k : ℕ, (fun u : K => ∑' b, PowerSeries.coeff b (hasseT k (H u i)) * theta Fq K ^ b) ∈
      Algebra.adjoin (RatFunc Fq)
        ({f | ∃ j ≤ k, f = fun u : K =>
            addConst (Fintype.card Fq ^ r)
              ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff j 0) u} ∪
         {f | ∃ b < i, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u}))
    (a : ℕ) (ha : 1 ≤ a) :
    (fun u : K => carlitzRankHyperExp (Fq := Fq) r a u -
        addConst (Fintype.card Fq ^ r)
          ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff a 0) u) ∈
      Algebra.adjoin (RatFunc Fq) (Set.range (Sum.elim
        (fun c : Fin a => fun u : K =>
          addConst (Fintype.card Fq ^ r)
            ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff c.1 0) u)
        (Sum.elim (fun b : Fin a => fun u : K => carlitzRankHyperExp (Fq := Fq) r b.1 u)
          (fun i : Fin 2 => fun u : K =>
            if i.1 = 0 then u else (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u)))) := by
  have hpt : (fun u : K => carlitzRankHyperExp (Fq := Fq) r a u -
        addConst (Fintype.card Fq ^ r)
          ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff a 0) u) =
      ∑ i ∈ Finset.range a, (fun u : K =>
        ∑' b, PowerSeries.coeff b (hasseT (a - (i + 1)) (H u (i + 1))) * theta Fq K ^ b) := by
    funext u
    have h := hc u a
    rw [Finset.sum_range_succ'] at h
    have h0 := b7_hasse_H0 r hr H hH0 u a
    simp only [Nat.sub_zero] at h
    rw [h0, if_neg (by omega)] at h
    rw [Finset.sum_apply]
    linear_combination -h
  rw [hpt]
  refine Subalgebra.sum_mem _ (fun i hi => ?_)
  have hia : i < a := Finset.mem_range.mp hi
  have hsub : ({f | ∃ j ≤ a - (i + 1), f = fun u : K =>
            addConst (Fintype.card Fq ^ r)
              ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff j 0) u} ∪
         {f | ∃ b < i + 1, f = fun u : K => carlitzRankHyperExp (Fq := Fq) r b u}) ⊆
      Set.range (Sum.elim
        (fun c : Fin a => fun u : K =>
          addConst (Fintype.card Fq ^ r)
            ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff c.1 0) u)
        (Sum.elim (fun b : Fin a => fun u : K => carlitzRankHyperExp (Fq := Fq) r b.1 u)
          (fun i : Fin 2 => fun u : K =>
            if i.1 = 0 then u else (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u))) := by
    rintro f (⟨j, hj, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨Sum.inl ⟨j, by omega⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨b, by omega⟩), rfl⟩
  exact Algebra.adjoin_mono hsub (hT2 (i + 1) (a - (i + 1)))

/-- B7-core (triangular expansion for `C^{(r)}`; same route as D9-core with `q` replaced by
`q^r`). For `a ≥ 1` there is a polynomial `P_a` over `k`, independent of `u`, with
`e_r^{[a]}(u) = γ_a(u) + P_a(γ_c(u) (c < a), e_r^{[b]}(u) (b < a), u, e_r(u))`. -/
theorem tri_carlitz_rank_core (r : ℕ) (hr : 0 < r) (a : ℕ) (ha : 1 ≤ a) :
    ∃ P : MvPolynomial (Fin a ⊕ Fin a ⊕ Fin 2) (RatFunc Fq), ∀ u : K,
      carlitzRankHyperExp (Fq := Fq) r a u =
        addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff a 0) u +
          MvPolynomial.aeval (Sum.elim
            (fun c : Fin a => addConst (Fintype.card Fq ^ r)
              ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff c 0) u)
            (Sum.elim (fun b : Fin a => carlitzRankHyperExp (Fq := Fq) r b u)
              (fun i : Fin 2 => if i.1 = 0 then u else (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u))) P := by
  obtain ⟨H, hH⟩ := b7_shift_exists (Fq := Fq) (K := K) r hr
  have hH0 : ∀ u : K, H u 0 = (carlitzRankData (Fq := Fq) (K := K) r hr).Gcol u ⟨0, Nat.one_pos⟩ :=
    fun u => (hH u).1
  have hmem := b7_tri_mem r hr H hH0 (fun u a => (hH u).2.2 a)
    (b7_hasse_affine r hr H hH0 (fun u n => (hH u).2.1 n)) a ha
  obtain ⟨P, hP⟩ := b7_adjoin_pointwise _ hmem
  refine ⟨P, fun u => ?_⟩
  have h := hP u
  have hfun : (fun i => (Sum.elim
        (fun c : Fin a => fun u : K =>
          addConst (Fintype.card Fq ^ r)
            ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff c.1 0) u)
        (Sum.elim (fun b : Fin a => fun u : K => carlitzRankHyperExp (Fq := Fq) r b.1 u)
          (fun i : Fin 2 => fun u : K =>
            if i.1 = 0 then u else (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u)) i) u) =
      Sum.elim
        (fun c : Fin a => addConst (Fintype.card Fq ^ r)
          ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff c 0) u)
        (Sum.elim (fun b : Fin a => carlitzRankHyperExp (Fq := Fq) r b u)
          (fun i : Fin 2 => if i.1 = 0 then u else
            (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u)) := by
    funext i
    rcases i with c | c | c <;> rfl
  rw [hfun] at h
  linear_combination h

/-- B7 (Lemma `tri`, rank one, `C^{(r)}`). Up to algebraic extension over `k`, the observation
`(u, e_r(u), γ_{1,a}(u) : a < l)` and `(u, e_r^{[a]}(u) : a < l)` generate the same field.
Generalizes D9 (`r = 1`). -/
theorem tri_carlitz_rank (r : ℕ) (hr : 0 < r) (u : K) (l : ℕ) (hl : 0 < l) :
    (∀ a < l, IsAlgebraic (Algebra.adjoin (RatFunc Fq)
        (insert u (Set.range fun b : Fin l => carlitzRankHyperExp (Fq := Fq) r b.1 u)))
      (addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff a 0) u)) ∧
    IsAlgebraic (Algebra.adjoin (RatFunc Fq)
        (insert u (Set.range fun b : Fin l => carlitzRankHyperExp (Fq := Fq) r b.1 u)))
      ((carlitzRankData (Fq := Fq) (K := K) r hr).expVal u) ∧
    (∀ a < l, IsAlgebraic (Algebra.adjoin (RatFunc Fq)
        (insert u (insert ((carlitzRankData (Fq := Fq) (K := K) r hr).expVal u)
          (Set.range fun b : Fin l =>
            addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff b.1 0) u))))
      (carlitzRankHyperExp (Fq := Fq) r a u)) := by
  classical
  let A0 : Subalgebra (RatFunc Fq) K := Algebra.adjoin (RatFunc Fq)
    (insert u (Set.range fun b : Fin l => carlitzRankHyperExp (Fq := Fq) r b.1 u))
  let A1 : Subalgebra (RatFunc Fq) K := Algebra.adjoin (RatFunc Fq)
    (insert u (insert ((carlitzRankData (Fq := Fq) (K := K) r hr).expVal u)
      (Set.range fun b : Fin l =>
        addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff b.1 0) u)))
  have isAlg_mem : ∀ (A : Subalgebra (RatFunc Fq) K) {x : K}, x ∈ A → IsAlgebraic A x := by
    intro A x hx
    have h := isAlgebraic_algebraMap (R := A) (A := K) (⟨x, hx⟩ : A)
    simpa using h
  have hu_mem_A0 : u ∈ A0 := Algebra.subset_adjoin (Set.mem_insert u _)
  have hA0_hyper_mem : ∀ b : Fin l, carlitzRankHyperExp (Fq := Fq) r b.1 u ∈ A0 := by
    intro b
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem u ⟨b, rfl⟩)
  have hgamma0 : ∀ a < l, IsAlgebraic A0
      (addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff a 0) u) := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro ha
      by_cases ha0 : a = 0
      · subst a
        rw [carlitzRank_colCoeff_zero_zero_addConst r hr u]
        rw [← carlitzRankHyperExp_zero_eq_expVal r hr u]
        exact (isAlg_mem A0 (hA0_hyper_mem ⟨0, hl⟩)).sub (isAlg_mem A0 hu_mem_A0)
      · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
        obtain ⟨P, hP⟩ := tri_carlitz_rank_core (Fq := Fq) (K := K) r hr a ha1
        let y : Fin a ⊕ Fin a ⊕ Fin 2 → K := Sum.elim
          (fun c : Fin a => addConst (Fintype.card Fq ^ r)
            ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff c.1 0) u)
          (Sum.elim (fun b : Fin a => carlitzRankHyperExp (Fq := Fq) r b.1 u)
            (fun i : Fin 2 => if i.1 = 0 then u else
              (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u))
        have hy_alg : ∀ i, IsAlgebraic A0 (y i) := by
          intro i
          rcases i with c | b | i
          · exact ih c.1 c.isLt (lt_trans c.isLt ha)
          · exact isAlg_mem A0 (hA0_hyper_mem ⟨b.1, lt_trans b.isLt ha⟩)
          · fin_cases i
            · simp [y, hu_mem_A0, isAlg_mem, hu_mem_A0]
            · simp only [y, Sum.elim_inr, Fin.val_one, one_ne_zero, if_false]
              rw [← carlitzRankHyperExp_zero_eq_expVal r hr u]
              exact isAlg_mem A0 (hA0_hyper_mem ⟨0, hl⟩)
        have hpoly : IsAlgebraic A0
            (MvPolynomial.aeval (R := RatFunc Fq) y P) :=
          isAlgebraic_aeval_of_forall_rank (Fq := Fq) (K := K) A0 P y hy_alg
        have hγeq : addConst (Fintype.card Fq ^ r)
            ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff a 0) u =
            carlitzRankHyperExp (Fq := Fq) r a u -
              MvPolynomial.aeval (R := RatFunc Fq) y P := by
          rw [hP u]
          ring
        rw [hγeq]
        exact (isAlg_mem A0 (hA0_hyper_mem ⟨a, ha⟩)).sub hpoly
  have hpart2 : IsAlgebraic A0 ((carlitzRankData (Fq := Fq) (K := K) r hr).expVal u) := by
    rw [← carlitzRankHyperExp_zero_eq_expVal r hr u]
    exact isAlg_mem A0 (hA0_hyper_mem ⟨0, hl⟩)
  have hA1_gamma_mem : ∀ b : Fin l,
      addConst (Fintype.card Fq ^ r) ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff b.1 0) u ∈ A1 := by
    intro b
    apply Algebra.subset_adjoin
    exact Set.mem_insert_of_mem u (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have hu_mem_A1 : u ∈ A1 := Algebra.subset_adjoin (Set.mem_insert u _)
  have hexp_mem_A1 : ((carlitzRankData (Fq := Fq) (K := K) r hr).expVal u) ∈ A1 := by
    apply Algebra.subset_adjoin
    exact Set.mem_insert_of_mem u (Set.mem_insert _ _)
  have hhyper1 : ∀ a < l, IsAlgebraic A1 (carlitzRankHyperExp (Fq := Fq) r a u) := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro ha
      by_cases ha0 : a = 0
      · subst a
        rw [carlitzRankHyperExp_zero_eq_expVal r hr u]
        exact isAlg_mem A1 hexp_mem_A1
      · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
        obtain ⟨P, hP⟩ := tri_carlitz_rank_core (Fq := Fq) (K := K) r hr a ha1
        let y : Fin a ⊕ Fin a ⊕ Fin 2 → K := Sum.elim
          (fun c : Fin a => addConst (Fintype.card Fq ^ r)
            ((carlitzRankData (Fq := Fq) (K := K) r hr).colCoeff c.1 0) u)
          (Sum.elim (fun b : Fin a => carlitzRankHyperExp (Fq := Fq) r b.1 u)
            (fun i : Fin 2 => if i.1 = 0 then u else
              (carlitzRankData (Fq := Fq) (K := K) r hr).expVal u))
        have hy_alg : ∀ i, IsAlgebraic A1 (y i) := by
          intro i
          rcases i with c | b | i
          · exact isAlg_mem A1 (hA1_gamma_mem ⟨c.1, lt_trans c.isLt ha⟩)
          · exact ih b.1 b.isLt (lt_trans b.isLt ha)
          · fin_cases i
            · simp [y, hu_mem_A1, isAlg_mem, hu_mem_A1]
            · simp only [y, Sum.elim_inr, Fin.val_one, one_ne_zero, if_false]
              exact isAlg_mem A1 hexp_mem_A1
        have hpoly : IsAlgebraic A1
            (MvPolynomial.aeval (R := RatFunc Fq) y P) :=
          isAlgebraic_aeval_of_forall_rank (Fq := Fq) (K := K) A1 P y hy_alg
        rw [hP u]
        exact (isAlg_mem A1 (hA1_gamma_mem ⟨a, ha⟩)).add hpoly
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact hgamma0 a ha
  · exact hpart2
  · intro a ha
    exact hhyper1 a ha

end DenisAxSchanuel
