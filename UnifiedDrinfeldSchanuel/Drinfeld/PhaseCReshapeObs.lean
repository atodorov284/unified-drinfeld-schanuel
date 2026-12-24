module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseC

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Lemma `reshape` at the level of observations (opus-f4)

Preprint `main.tex`, §`sec:norm`, Lemma `reshape`, evaluated version (setting (N)). Used by
PE-F4a2 (`periodField_obs_isAlgebraic_of_span`, `Consequences/PeriodFields.lean`).

The functional version `reshape_func` compares Hasse-derivative columns as power series in `t`.
Here we compare the evaluated observations directly. With `Θ = θ^{q^n}`, the coefficients of the
column observations of `φ^♮` satisfy
`c^♮_{a,j,n} = (Θ - θ)^{m-1-i'} c^♮_{mb+m-1,j,n}` for `a = m b + i'`, `i' < m`, and
`c^♮_{mb+m-1,j,n} = (c'_{b,j,n})^m` (eq. `midentity`), so by the binomial theorem
`γ^♮_{j,a}(ξ^m) = ∑_{k ≤ m-1-i'} binom(m-1-i',k) (-θ)^{m-1-i'-k} (γ'_{j,b}(D_0^k ξ))^m`
and `γ'_{j,b}(D_0^k ξ) = ∑_i (d_{k,i})^{q^{j+1}} γ'_{i+j,b}(ξ)` (Lemma `isog` for `D^{∘k}`).
This system is unitriangular (`reshape_obs_core`).
-/

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### The algebraic core -/

section Core

variable {L : Type*} [Field L] (p : ℕ) [hp : Fact p.Prime] [CharP L p]

/-- **Lemma `reshape`, evaluated algebraic core.** `Y b s` (`b < len`, `s < m ρ`) are the column
observations of `φ'`, `V a j` (`a < m len`, `j < ρ`) those of `φ^♮`. If `V` is given by the
unitriangular system `hV`, then a subfield containing the constants contains all `V` as soon as
it contains all `Y`, and, if it is closed under `m`-th roots, conversely. -/
theorem reshape_obs_core {m q ρ len κ : ℕ} (hm : m = p ^ κ)
    (Y V d : ℕ → ℕ → L) (θ : L) (hd_top : ∀ k < m, d k (k * ρ) ≠ 0)
    (hV : ∀ b i' j, i' < m → V (m * b + i') j =
      ∑ k ∈ Finset.range (m - i'), ((m - 1 - i').choose k : L) * (-θ) ^ (m - 1 - i' - k) *
        (∑ i ∈ Finset.range (k * ρ + 1), d k i ^ q ^ (j + 1) * Y b (i + j)) ^ m)
    (M : Subfield L) (hθ : θ ∈ M) (hd : ∀ k i, d k i ∈ M) :
    ((∀ a < m * len, ∀ j < ρ, V a j ∈ M) → (∀ y, y ^ m ∈ M → y ∈ M) →
      ∀ b < len, ∀ s < m * ρ, Y b s ∈ M) ∧
    ((∀ b < len, ∀ s < m * ρ, Y b s ∈ M) → ∀ a < m * len, ∀ j < ρ, V a j ∈ M) := by
  have hp0 : 0 < p := hp.out.pos
  have hm0 : 0 < m := hm ▸ pow_pos hp0 κ
  constructor
  · intro hVM hroot
    -- the `m`-th powers of the `H`-sums
    have hH : ∀ b < len, ∀ j < ρ, ∀ k, k < m →
        (∑ i ∈ Finset.range (k * ρ + 1), d k i ^ q ^ (j + 1) * Y b (i + j)) ^ m ∈ M := by
      intro b hb j hj k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have hlt : m * b + (m - 1 - k) < m * len := by
          have : m * (b + 1) ≤ m * len := Nat.mul_le_mul_left m hb
          rw [mul_add, mul_one] at this
          omega
        have h := hV b (m - 1 - k) j (by omega)
        rw [show m - (m - 1 - k) = k + 1 by omega, show m - 1 - (m - 1 - k) = k by omega,
          Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
          one_mul, one_mul] at h
        have : (∑ i ∈ Finset.range (k * ρ + 1), d k i ^ q ^ (j + 1) * Y b (i + j)) ^ m =
            V (m * b + (m - 1 - k)) j - ∑ k' ∈ Finset.range k, (k.choose k' : L) *
              (-θ) ^ (k - k') *
              (∑ i ∈ Finset.range (k' * ρ + 1), d k' i ^ q ^ (j + 1) * Y b (i + j)) ^ m := by
          rw [h]; ring
        rw [this]
        refine M.sub_mem (hVM _ hlt j hj) (M.sum_mem fun k' hk' => ?_)
        rw [Finset.mem_range] at hk'
        exact M.mul_mem (M.mul_mem (natCast_mem M _) (M.pow_mem (M.neg_mem hθ) _))
          (ih k' hk' (by omega))
    -- the `m`-th powers of the `Y`
    have hYm : ∀ b < len, ∀ s, s < m * ρ → Y b s ^ m ∈ M := by
      intro b hb s
      induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro hs
        have hρ : 0 < ρ := by
          rcases Nat.eq_zero_or_pos ρ with h | h
          · rw [h, mul_zero] at hs; omega
          · exact h
        obtain ⟨k, j, hsj, hk, hj⟩ : ∃ k j, s = k * ρ + j ∧ k < m ∧ j < ρ :=
          ⟨s / ρ, s % ρ, by have := Nat.mod_add_div' s ρ; omega,
            by rw [Nat.div_lt_iff_lt_mul hρ]; exact hs, Nat.mod_lt _ hρ⟩
        have h1 := hH b hb j hj k hk
        rw [hm, sum_pow_char_pow, ← hm, Finset.sum_range_succ] at h1
        set c := (d k (k * ρ) ^ q ^ (j + 1)) ^ m
        have hc : c ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (hd_top k hk))
        have hcM : c ∈ M := M.pow_mem (M.pow_mem (hd k _) _) _
        have hrest : ∑ i ∈ Finset.range (k * ρ), (d k i ^ q ^ (j + 1) * Y b (i + j)) ^ m ∈ M := by
          refine M.sum_mem fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [mul_pow]
          exact M.mul_mem (M.pow_mem (M.pow_mem (hd k i) _) _) (ih _ (by omega) (by omega))
        have : Y b s ^ m = c⁻¹ * ((∑ i ∈ Finset.range (k * ρ),
            (d k i ^ q ^ (j + 1) * Y b (i + j)) ^ m +
            (d k (k * ρ) ^ q ^ (j + 1) * Y b (k * ρ + j)) ^ m) -
            ∑ i ∈ Finset.range (k * ρ), (d k i ^ q ^ (j + 1) * Y b (i + j)) ^ m) := by
          rw [add_sub_cancel_left, mul_pow, ← hsj, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        rw [this]
        exact M.mul_mem (M.inv_mem hcM) (M.sub_mem h1 hrest)
    intro b hb s hs
    exact hroot _ (hYm b hb s hs)
  · intro hYM a ha j hj
    have hb : a / m < len := by rw [Nat.div_lt_iff_lt_mul hm0]; rw [mul_comm]; exact ha
    have hi' : a % m < m := Nat.mod_lt _ hm0
    rw [← Nat.div_add_mod a m, hV _ _ j hi']
    refine M.sum_mem fun k hk => ?_
    rw [Finset.mem_range] at hk
    refine M.mul_mem (M.mul_mem (natCast_mem M _) (M.pow_mem (M.neg_mem hθ) _))
      (M.pow_mem (M.sum_mem fun i hi => ?_) _)
    rw [Finset.mem_range] at hi
    refine M.mul_mem (M.pow_mem (hd k i) _) (hYM _ hb _ ?_)
    have : k * ρ + ρ ≤ m * ρ := by
      have := Nat.mul_le_mul_right ρ (show k + 1 ≤ m by omega)
      rwa [add_mul, one_mul] at this
    omega

end Core

/-! ### Coefficient identities -/

section Coeff

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- `c^♮_{mb+m-1,j,n} = (c'_{b,j,n})^m` (eq. `midentity` on the column coefficients). -/
theorem colCoeff_nat_top {φ : DrinfeldData Fq C} (N : NormData φ) {κ : ℕ}
    (hmk : N.m = ringChar Fq ^ κ) (b j n : ℕ) :
    N.φnat.colCoeff (N.m * b + (N.m - 1)) j n = N.φ'.colCoeff b j n ^ N.m := by
  have hm0 : N.m ≠ 0 := N.m_ne_zero
  have hs' : N.φ'.s = 1 := N.D_morph.1
  have hQ' : N.φ'.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs', pow_one]
  have hQn : N.φnat.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, N.φnat_s, pow_one]
  simp only [DrinfeldData.colCoeff, hQ', hQn]
  split_ifs with h
  · rw [midentity_expCoeff_of_pow N hmk, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm N.m,
      show N.m * b + (N.m - 1) + 1 = (b + 1) * N.m by
        rw [add_mul, one_mul, mul_comm]; omega]
  · rw [zero_pow hm0]

/-- Binomial splitting of the column coefficients: for `a = m b + i'`, `i' < m`,
`c_{a,j,n} = ∑_{k ≤ m-1-i'} binom(m-1-i',k) (-θ)^{m-1-i'-k} c_{mb+m-1,j,n} (θ^k)^{q^n}`. -/
theorem colCoeff_split (χ : DrinfeldData Fq C) (hs : χ.s = 1) (m b i' j n : ℕ) (hi : i' < m) :
    χ.colCoeff (m * b + i') j n = ∑ k ∈ Finset.range (m - i'),
      ((m - 1 - i').choose k : C) * (-theta Fq C) ^ (m - 1 - i' - k) *
        (χ.colCoeff (m * b + (m - 1)) j n * (theta Fq C ^ k) ^ (Fintype.card Fq ^ n)) := by
  have hQ : χ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  simp only [DrinfeldData.colCoeff, hQ]
  split_ifs with h
  · set Θ := theta Fq C ^ (Fintype.card Fq ^ n)
    have hΘ : Θ - theta Fq C ≠ 0 := sub_ne_zero.2 (theta_pow_ne (Fq := Fq) (by omega))
    have hsum : ∑ k ∈ Finset.range (m - i'),
        ((m - 1 - i').choose k : C) * (-theta Fq C) ^ (m - 1 - i' - k) *
          (theta Fq C ^ k) ^ (Fintype.card Fq ^ n) = (Θ - theta Fq C) ^ (m - 1 - i') := by
      rw [sub_eq_add_neg, add_pow, show m - 1 - i' + 1 = m - i' by omega]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, mul_comm k, pow_mul]
      ring
    have : ∀ k, ((m - 1 - i').choose k : C) * (-theta Fq C) ^ (m - 1 - i' - k) *
        (χ.expCoeff (n - (j + 1)) ^ Fintype.card Fq ^ (j + 1) / (Θ - theta Fq C) ^ (m * b + (m - 1) + 1) *
          (theta Fq C ^ k) ^ (Fintype.card Fq ^ n)) =
        χ.expCoeff (n - (j + 1)) ^ Fintype.card Fq ^ (j + 1) / (Θ - theta Fq C) ^ (m * b + (m - 1) + 1) *
          (((m - 1 - i').choose k : C) * (-theta Fq C) ^ (m - 1 - i' - k) *
            (theta Fq C ^ k) ^ (Fintype.card Fq ^ n)) := fun k => by ring
    simp only [this]
    rw [← Finset.mul_sum, hsum, show m * b + (m - 1) + 1 = (m * b + i' + 1) + (m - 1 - i') by omega,
      pow_add (Θ - theta Fq C)]
    field_simp
    ring
  · simp

end Coeff

/-! ### The evaluated block identity (setting (N)) -/

section TotN

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] {n : ℕ}

omit [CinfField Fq K] in
/-- `Tot` commutes with `x ↦ x^m` (`m` a power of `p`): `∑ a_j^m (ξ^m)^{q^j} = (∑ a_j ξ^{q^j})^m`. -/
theorem Tot_pow_char {a : ℕ → K} {m κ : ℕ} (hmk : m = ringChar Fq ^ κ) (hm : m ≠ 0)
    (x : FormalArg K n) (ha : Summable fun j => a j * x.c ^ (Fintype.card Fq ^ j)) :
    Tot Fq (fun j => a j ^ m) (x.pow m hm) = Tot Fq a x ^ m := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : CharP K (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have : ExpChar K (ringChar Fq) := ExpChar.prime hp
  have := charP_mvPowerSeries (C := K) (n := n) Fq
  let fr := iterateFrobenius K (ringChar Fq) κ
  have hfr : ∀ z : K, fr z = z ^ m := fun z => by rw [hmk]; exact iterateFrobenius_def _ _ _
  have hcont : Continuous fr := by
    have : (fr : K → K) = fun z => z ^ m := funext hfr
    rw [this]; exact continuous_pow _
  have hc : addConst (Fintype.card Fq) (fun j => a j ^ m) (x.c ^ m) =
      addConst (Fintype.card Fq) a x.c ^ m := by
    simp only [addConst]
    conv_rhs => rw [← hfr]
    rw [Summable.map_tsum ha fr hcont]
    refine tsum_congr fun j => ?_
    rw [map_mul, hfr, hfr, ← pow_mul, ← pow_mul, mul_comm m]
  simp only [Tot]
  rw [show (x.pow m hm).c = x.c ^ m from rfl, show (x.pow m hm).f = x.f ^ m from rfl, hc, hmk,
    addSubst_pow_char κ a x.f_zero, add_pow_char_pow, map_pow]

omit [CinfField Fq K] in
/-- `(ξ^m)·θ^k = (D_0^k ξ)^m`. -/
theorem FormalArg.pow_smul_theta {φ : DrinfeldData Fq K} (N : NormData φ) (x : FormalArg K n)
    (k : ℕ) :
    (x.pow N.m N.m_ne_zero).smul (theta Fq K ^ k) = (x.smul (N.D 0 ^ k)).pow N.m N.m_ne_zero := by
  have hθ : theta Fq K ^ k = (N.D 0 ^ k) ^ N.m := by
    rw [← pow_mul, mul_comm, pow_mul, N.D0_pow]
  simp only [FormalArg.smul, FormalArg.pow, hθ, mul_pow, map_pow]

/-- **The evaluated block identity.** For `a = m b + i'`, `i' < m`:
`γ^♮_{j,a}(ξ^m) = ∑_k binom(m-1-i',k) (-θ)^{m-1-i'-k} (∑_i (d_{k,i})^{q^{j+1}} γ'_{i+j,b}(ξ))^m`
with `d_{k,·}` the coefficients of `D^{∘k}`. -/
theorem Tot_colCoeff_nat {φ : DrinfeldData Fq K} (N : NormData φ) (x : FormalArg K n)
    (b i' j : ℕ) (hi : i' < N.m) :
    Tot Fq (N.φnat.colCoeff (N.m * b + i') j) (x.pow N.m N.m_ne_zero) =
      ∑ k ∈ Finset.range (N.m - i'),
        MvPowerSeries.C (((N.m - 1 - i').choose k : K) * (-theta Fq K) ^ (N.m - 1 - i' - k)) *
          (∑ i ∈ Finset.range (k * N.φnat.r + 1),
            MvPowerSeries.C (addCompPowG (Fintype.card Fq) N.D k i ^ (Fintype.card Fq ^ (j + 1))) *
              Tot Fq (N.φ'.colCoeff b (i + j)) x) ^ N.m := by
  have hE := endField_finiteDimensional φ N.P_morph.1
  obtain ⟨κ, hk⟩ := finInsepDegree_eq_ringChar_pow (endField φ) hE
  have hmk : N.m = ringChar Fq ^ κ := N.m_eq.trans hk
  have hm0 : N.m ≠ 0 := N.m_ne_zero
  have hs' : N.φ'.s = 1 := N.D_morph.1
  obtain ⟨hD, hDt⟩ := N.D_supp hm0
  set X := x.pow N.m hm0
  have hent : ∀ k, EntG Fq (fun t => N.φnat.colCoeff (N.m * b + (N.m - 1)) j t *
      (theta Fq K ^ k) ^ (Fintype.card Fq ^ t)) :=
    fun k => (EntG_colCoeff N.φnat N.φnat_s _ j).mul_pow _
  rw [show N.φnat.colCoeff (N.m * b + i') j = fun t => ∑ k ∈ Finset.range (N.m - i'),
      ((N.m - 1 - i').choose k : K) * (-theta Fq K) ^ (N.m - 1 - i' - k) *
        (N.φnat.colCoeff (N.m * b + (N.m - 1)) j t * (theta Fq K ^ k) ^ (Fintype.card Fq ^ t)) from
      funext fun t => colCoeff_split N.φnat N.φnat_s N.m b i' j t hi,
    Tot_sum _ _ _ (fun k _ => ((hent k).const_mul _) X.c)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Tot_const_mul]
  congr 1
  rw [← Tot_smul_arg, FormalArg.pow_smul_theta N x k,
    show N.φnat.colCoeff (N.m * b + (N.m - 1)) j = fun t => N.φ'.colCoeff b j t ^ N.m from
      funext fun t => colCoeff_nat_top N hmk b j t,
    Tot_pow_char hmk hm0 _ (EntG_colCoeff N.φ' hs' b j _)]
  congr 1
  have hsupp := (addCompPowG_support_top (Fq := Fq) N.D hD hDt k).1
  have h := Tot_colCoeff_isog (isMorphG_addCompPowG N k)
    (A := k * N.φnat.r) (fun i hi => hsupp i (by rw [mul_comm]; exact hi)) x b j
  rw [addCompPowG_zero] at h
  exact h

end TotN

/-! ### Lemma `reshape`, observations -/

section ReshapeObs

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] {n : ℕ}

/-- **Lemma `reshape`, observations, `φ'` and `φ^♮` (setting (N)).** The observations of length
`len` of `φ'` at `ξ` and those of length `m len` of `φ^♮` at `ξ^m` generate algebraically
equivalent fields over `k`. -/
theorem reshape_obs_nat {φ : DrinfeldData Fq K} (N : NormData φ)
    (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] (len : ℕ) (x : FormalArg K n) :
    AlgEquivalent (RatFunc Fq) (obsAt arithEv1 𝔭 N.φ' len x)
      (obsAt arithEv1 𝔭 N.φnat (N.m * len) (x.pow N.m N.m_ne_zero)) := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have hE := endField_finiteDimensional φ N.P_morph.1
  obtain ⟨κ, hk⟩ := finInsepDegree_eq_ringChar_pow (endField φ) hE
  have hmk : N.m = ringChar Fq ^ κ := N.m_eq.trans hk
  have hm0 : N.m ≠ 0 := N.m_ne_zero
  have hs' : N.φ'.s = 1 := N.D_morph.1
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have := charP_LL (C := K) Fq 𝔭
  obtain ⟨hD, hDt⟩ := N.D_supp hm0
  have hr : N.φ'.r = N.m * N.φnat.r := N.rank_eq (Nat.pos_of_ne_zero hm0)
  set X := x.pow N.m hm0 with hX
  set Y : ℕ → ℕ → LL K n 𝔭 := fun b s => ιL 𝔭 (Tot Fq (N.φ'.colCoeff b s) x) with hY
  set V : ℕ → ℕ → LL K n 𝔭 := fun a j => ιL 𝔭 (Tot Fq (N.φnat.colCoeff a j) X) with hVdef
  set d : ℕ → ℕ → LL K n 𝔭 := fun k i =>
    ιL 𝔭 (MvPowerSeries.C (addCompPowG (Fintype.card Fq) N.D k i)) with hd
  set θL : LL K n 𝔭 := ιL 𝔭 (MvPowerSeries.C (theta Fq K)) with hθL
  have hV : ∀ b i' j, i' < N.m → V (N.m * b + i') j =
      ∑ k ∈ Finset.range (N.m - i'), ((N.m - 1 - i').choose k : LL K n 𝔭) *
        (-θL) ^ (N.m - 1 - i' - k) *
        (∑ i ∈ Finset.range (k * N.φnat.r + 1),
          d k i ^ (Fintype.card Fq) ^ (j + 1) * Y b (i + j)) ^ N.m := by
    intro b i' j hi
    simp only [hVdef, hY, hd, hθL]
    rw [Tot_colCoeff_nat N x b i' j hi]
    simp only [map_sum, map_mul, map_pow, map_neg, map_natCast]
  have hdtop : ∀ k < N.m, d k (k * N.φnat.r) ≠ 0 := by
    intro k _ h
    apply (addCompPowG_support_top (Fq := Fq) N.D hD hDt k).2
    have hinj : Function.Injective ((ιL 𝔭).comp (MvPowerSeries.C (σ := Fin n) (R := K))) :=
      RingHom.injective _
    apply hinj
    simp only [hd] at h
    simpa [mul_comm] using h
  have core := fun (M : Subfield (LL K n 𝔭)) (hθ : θL ∈ M) (hdM : ∀ k i, d k i ∈ M) =>
    reshape_obs_core (ringChar Fq) (len := len) hmk Y V d θL hdtop hV M hθ hdM
  -- constants are algebraic
  have hθalg : IsAlgebraic (RatFunc Fq) θL :=
    isAlgebraic_ιL_C 𝔭 (isAlgebraic_algebraMap (R := RatFunc Fq) (A := K) RatFunc.X)
  have hdalg : ∀ k i, IsAlgebraic (RatFunc Fq) (d k i) := fun k i =>
    isAlgebraic_ιL_C 𝔭 (isMorphG_coeff_isAlgebraic (isMorphG_addCompPowG N k) i)
  have hin : (fun j => (DrinfeldData.inputCoeff j : K) ^ N.m) = DrinfeldData.inputCoeff := by
    funext j; by_cases hj : j = 0 <;> simp [DrinfeldData.inputCoeff, hj, hm0]
  have hinput : ιL 𝔭 (Tot Fq DrinfeldData.inputCoeff X) =
      ιL 𝔭 (Tot Fq DrinfeldData.inputCoeff x) ^ N.m := by
    rw [← map_pow, ← Tot_pow_char hmk hm0 x (EntG_inputCoeff x.c), hin]
  have hexp : ιL 𝔭 (Tot Fq N.φnat.expCoeff X) = ιL 𝔭 (Tot Fq N.φ'.expCoeff x) ^ N.m := by
    rw [← map_pow, ← Tot_pow_char hmk hm0 x (EntG_expCoeff N.φ' hs' x.c)]
    congr 2
    funext j; exact midentity_expCoeff_of_pow N hmk j
  constructor
  · intro idx
    set T := Set.range (obsAt arithEv1 𝔭 N.φnat (N.m * len) X)
    set Mi := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭)
    refine mem_algebraicClosure_iff.1 (?_ : _ ∈ Mi)
    have hroot : ∀ y : LL K n 𝔭, y ^ N.m ∈ Mi → y ∈ Mi := fun y h =>
      mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 h).of_pow (Nat.pos_of_ne_zero hm0))
    have hT : ∀ idx', obsAt arithEv1 𝔭 N.φnat (N.m * len) X idx' ∈ Mi :=
      fun idx' => acl_of_mem 𝔭 T ⟨idx', rfl⟩
    rcases idx with _ | _ | ⟨a, j⟩
    · apply hroot
      have := hT (Sum.inl ())
      simp only [obsAt, valAt_arith_eq 𝔭 _ N.φnat_s, hinput] at this
      simpa only [obsAt, valAt_arith_eq 𝔭 _ hs'] using this
    · apply hroot
      have := hT (Sum.inr (Sum.inl ()))
      simp only [obsAt, valAt_arith_eq 𝔭 _ N.φnat_s, hexp] at this
      simpa only [obsAt, valAt_arith_eq 𝔭 _ hs'] using this
    · have hVM : ∀ a < N.m * len, ∀ j < N.φnat.r, V a j ∈ Mi := by
        intro a ha j hj
        have := hT (Sum.inr (Sum.inr (⟨a, ha⟩, ⟨j, hj⟩)))
        simpa only [obsAt, valAt_arith_eq 𝔭 _ N.φnat_s] using this
      have h := (core Mi.toSubfield (acl_of_isAlgebraic 𝔭 T hθalg)
        (fun k i => acl_of_isAlgebraic 𝔭 T (hdalg k i))).1 hVM hroot a.1 a.2 j.1
        (by rw [← hr]; exact j.2)
      simp only [obsAt, valAt_arith_eq 𝔭 _ hs']
      exact h
  · intro idx
    set T := Set.range (obsAt arithEv1 𝔭 N.φ' len x)
    set Mi := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭)
    refine mem_algebraicClosure_iff.1 (?_ : _ ∈ Mi)
    have hT : ∀ idx', obsAt arithEv1 𝔭 N.φ' len x idx' ∈ Mi :=
      fun idx' => acl_of_mem 𝔭 T ⟨idx', rfl⟩
    rcases idx with _ | _ | ⟨a, j⟩
    · have := hT (Sum.inl ())
      simp only [obsAt, valAt_arith_eq 𝔭 _ hs'] at this
      simp only [obsAt, valAt_arith_eq 𝔭 _ N.φnat_s, hinput]
      exact pow_mem this N.m
    · have := hT (Sum.inr (Sum.inl ()))
      simp only [obsAt, valAt_arith_eq 𝔭 _ hs'] at this
      simp only [obsAt, valAt_arith_eq 𝔭 _ N.φnat_s, hexp]
      exact pow_mem this N.m
    · have hYM : ∀ b < len, ∀ s < N.m * N.φnat.r, Y b s ∈ Mi := by
        intro b hb s hs
        have := hT (Sum.inr (Sum.inr (⟨b, hb⟩, ⟨s, by rw [hr]; exact hs⟩)))
        simpa only [obsAt, valAt_arith_eq 𝔭 _ hs'] using this
      have h := (core Mi.toSubfield (acl_of_isAlgebraic 𝔭 T hθalg)
        (fun k i => acl_of_isAlgebraic 𝔭 T (hdalg k i))).2 hYM a.1 a.2 j.1 j.2
      simp only [obsAt, valAt_arith_eq 𝔭 _ N.φnat_s]
      exact h

/-- **Lemma `reshape`, observations (setting (N)).** The observations of length `len` of `φ` at
`ξ` and those of length `m len` of `φ^♮` at `ξ^m` generate algebraically equivalent fields over
`k`. Route: `isog_obs` for `P : φ → φ'` (differential one) and `reshape_obs_nat`. -/
theorem reshape_obs {φ : DrinfeldData Fq K} (N : NormData φ)
    (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] (len : ℕ) (x : FormalArg K n) :
    AlgEquivalent (RatFunc Fq) (obsAt arithEv1 𝔭 φ len x)
      (obsAt arithEv1 𝔭 N.φnat (N.m * len) (x.pow N.m N.m_ne_zero)) := by
  have hPne : N.P ≠ 0 := fun h => by simpa [h] using N.P_zero
  have h1 := isog_obs N.P_morph hPne 𝔭 len x
  rw [N.P_zero, FormalArg.smul_one_rsh] at h1
  exact h1.trans (reshape_obs_nat N 𝔭 len x)

end ReshapeObs

end

end DenisAxSchanuel
