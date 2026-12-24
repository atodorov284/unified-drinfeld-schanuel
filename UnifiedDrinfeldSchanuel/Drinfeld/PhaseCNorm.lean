module

public import UnifiedDrinfeldSchanuel.Foundations.DefsC
@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Phase C helpers for Lemma `reshape` and the normalization (opus-pc3)

Generic algebra used by `reshape_func`, `reshape_func_rel` and `exists_normData` in
`Drinfeld/PhaseC.lean` (preprint `main.tex`, §`sec:norm`, Lemma `reshape`).

* `reshape_core`: the purely algebraic heart of Lemma `reshape`. Over a field `L` of
  characteristic `p`, with `m = p^κ`, `q = p^ν`, a sequence `y` (the coefficients `e_{φ'}(ξ/θ^{b+1})`
  of `f_{φ',ξ}`), coefficient vectors `d k` (those of `D^{∘k}`, of degree `kρ` with nonzero top
  coefficient) and a sequence `v` with
  `v (m B + (m-1-k)) = (∑_i d k i y_B^{q^i})^m` (the coefficients of `f_{φ^♮, ξ^m}`),
  the Hasse-derivative columns of length `len` of `y` (twists `1..mρ`) and of length `m len` of `v`
  (twists `1..ρ`) generate algebraically equivalent fields over `L(t)` inside `L((t))`.
  This is the manuscript's block decomposition `split` together with the substitution
  `s = t + w` and the basis `(t+w)^{m-1-a}`, carried out on coefficients: with `a = m b + i'`,
  `𝒟^{[a]} σ^e G = ∑_{k'} binom(k', i') t^{k'-i'} (𝒟^{[b]} σ^e H_{m-1-k'})^m` (Lucas), a unitriangular
  system.
-/

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

section Reshape

variable {L : Type*} [Field L] (p : ℕ) [hp : Fact p.Prime] [CharP L p]

theorem charP_powerSeries_L : CharP (PowerSeries L) p :=
  charP_of_injective_algebraMap (R := L)
    (fun a b h => by simpa using congrArg (PowerSeries.coeff 0) h) p

/-- Coefficients of `g^{p^κ}` in characteristic `p`. -/
theorem coeff_pow_char_pow_PS (κ : ℕ) (g : PowerSeries L) (N : ℕ) :
    PowerSeries.coeff N (g ^ p ^ κ) =
      if p ^ κ ∣ N then PowerSeries.coeff (N / p ^ κ) g ^ p ^ κ else 0 := by
  have : ExpChar L p := inferInstance
  rw [← PowerSeries.map_iterateFrobenius_expand p hp.out.ne_zero g κ, PowerSeries.coeff_map,
    PowerSeries.coeff_expand, iterateFrobenius_def]
  split_ifs
  · rfl
  · exact zero_pow (pow_ne_zero _ hp.out.ne_zero)

/-- One Lucas step: `binom(pX + k₀, pY + i₀) ≡ binom(k₀, i₀) binom(X, Y)` for `k₀, i₀ < p`. -/
theorem choose_lucas_step (X Y k₀ i₀ : ℕ) (hk : k₀ < p) (hi : i₀ < p) :
    ((p * X + k₀).choose (p * Y + i₀) : L) = (k₀.choose i₀ : L) * (X.choose Y : L) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div (n := p * X + k₀) (k := p * Y + i₀)
    (p := p)
  have hp0 : 0 < p := hp.out.pos
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt hi, Nat.mul_add_div hp0, Nat.div_eq_of_lt hk, Nat.mul_add_div hp0,
    Nat.div_eq_of_lt hi, add_zero, add_zero] at h
  have := (CharP.intCast_eq_intCast L p).2 h
  push_cast at this
  exact this

/-- Lucas for `m = p^κ`: `binom(m B + k, m b + i) ≡ binom(B, b) binom(k, i)` for `k, i < m`. -/
theorem choose_lucas_pow (κ : ℕ) : ∀ (B b k i : ℕ), k < p ^ κ → i < p ^ κ →
    ((p ^ κ * B + k).choose (p ^ κ * b + i) : L) = (B.choose b : L) * (k.choose i : L) := by
  have hp0 : 0 < p := hp.out.pos
  induction κ with
  | zero =>
    intro B b k i hk hi
    simp only [pow_zero] at hk hi
    obtain rfl : k = 0 := by omega
    obtain rfl : i = 0 := by omega
    simp
  | succ κ ih =>
    intro B b k i hk hi
    have hk1 : k / p < p ^ κ := by
      rw [Nat.div_lt_iff_lt_mul hp0]; rw [pow_succ] at hk; exact hk
    have hi1 : i / p < p ^ κ := by
      rw [Nat.div_lt_iff_lt_mul hp0]; rw [pow_succ] at hi; exact hi
    have ek : p ^ (κ + 1) * B + k = p * (p ^ κ * B + k / p) + k % p := by
      conv_lhs => rw [← Nat.div_add_mod k p]
      ring
    have ei : p ^ (κ + 1) * b + i = p * (p ^ κ * b + i / p) + i % p := by
      conv_lhs => rw [← Nat.div_add_mod i p]
      ring
    rw [ek, ei, choose_lucas_step p _ _ _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0),
      ih B b _ _ hk1 hi1]
    conv_rhs => rw [← Nat.div_add_mod k p, ← Nat.div_add_mod i p,
      choose_lucas_step p _ _ _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)]
    ring

theorem natCast_pow_char_pow (κ n : ℕ) : (n : L) ^ p ^ κ = n := by
  have : ExpChar L p := inferInstance
  rw [← iterateFrobenius_def, map_natCast]

/-- `𝒟_t^{[a]}` of the series `∑_b y_b^Q t^b` (the shape of `funColAt`). -/
def colOf (y : ℕ → L) (Q a : ℕ) : PowerSeries L :=
  PowerSeries.mk fun b => ((b + a).choose a : L) * y (b + a) ^ Q

/-- `𝒟_t^{[a]} σ^e H` for `H = ∑_{i ≤ D} d_i σ^i F`, `F = ∑ y_b t^b`. -/
def colH (y : ℕ → L) (d : ℕ → L) (D q e a : ℕ) : PowerSeries L :=
  ∑ i ∈ Finset.range (D + 1), PowerSeries.C (d i ^ q ^ e) * colOf y (q ^ (i + e)) a

theorem coeff_colOf (y : ℕ → L) (Q a b : ℕ) :
    PowerSeries.coeff b (colOf y Q a) = ((b + a).choose a : L) * y (b + a) ^ Q :=
  PowerSeries.coeff_mk _ _

theorem coeff_colH (y : ℕ → L) (d : ℕ → L) (D q e a b : ℕ) :
    PowerSeries.coeff b (colH y d D q e a) = ((b + a).choose a : L) *
      ∑ i ∈ Finset.range (D + 1), d i ^ q ^ e * y (b + a) ^ q ^ (i + e) := by
  simp only [colH, map_sum, PowerSeries.coeff_C_mul, coeff_colOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **The block decomposition (`split`) on Hasse derivatives.** With `a = m b + i'`:
`𝒟^{[a]} σ^e G = ∑_{k' < m} binom(k', i') t^{k'-i'} (𝒟^{[b]} σ^e H_{m-1-k'})^m`. -/
theorem colOf_v_eq {m q ρ κ ν : ℕ} (hm : m = p ^ κ) (hq : q = p ^ ν) (y v : ℕ → L)
    (d : ℕ → ℕ → L)
    (hv : ∀ B, ∀ k < m, v (m * B + (m - 1 - k)) =
      (∑ i ∈ Finset.range (k * ρ + 1), d k i * y B ^ q ^ i) ^ m) (e a : ℕ) :
    colOf v (q ^ e) a = ∑ k' ∈ Finset.range m,
      PowerSeries.C ((k'.choose (a % m) : ℕ) : L) * (PowerSeries.X ^ (k' - a % m) *
        colH y (d (m - 1 - k')) ((m - 1 - k') * ρ) q e (a / m) ^ m) := by
  have hp0 : 0 < p := hp.out.pos
  have hm0 : 0 < m := hm ▸ pow_pos hp0 κ
  have : ExpChar L p := inferInstance
  ext N
  rw [coeff_colOf, map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  set i' := a % m
  set b := a / m
  set k'' := (N + a) % m
  set B := (N + a) / m
  have ha : a = m * b + i' := (Nat.div_add_mod a m).symm
  have hNa : N + a = m * B + k'' := (Nat.div_add_mod (N + a) m).symm
  have hi' : i' < m := Nat.mod_lt _ hm0
  have hk'' : k'' < m := Nat.mod_lt _ hm0
  have hBb : b ≤ B := by
    by_contra hlt
    push_neg at hlt
    have : m * (B + 1) ≤ m * b := Nat.mul_le_mul_left m hlt
    rw [mul_add, mul_one] at this
    omega
  have hmBb : m * b ≤ m * B := Nat.mul_le_mul_left m hBb
  have hmsub : m * (B - b) = m * B - m * b := Nat.mul_sub m B b
  -- the LHS
  have hLucas : ((N + a).choose a : L) = (B.choose b : L) * (k''.choose i' : L) := by
    rw [hNa, ha, hm]
    rw [hm] at hi' hk''
    exact choose_lucas_pow p κ B b k'' i' hk'' hi'
  have hvN : v (N + a) ^ q ^ e = (∑ i ∈ Finset.range ((m - 1 - k'') * ρ + 1),
      d (m - 1 - k'') i ^ q ^ e * y B ^ q ^ (i + e)) ^ m := by
    have h1 := hv B (m - 1 - k'') (by omega)
    rw [show m - 1 - (m - 1 - k'') = k'' by omega, ← hNa] at h1
    rw [h1, ← pow_mul, mul_comm m (q ^ e), pow_mul]
    congr 1
    rw [hq, ← pow_mul, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, pow_mul p ν e, ← pow_mul (y B), ← pow_add]
  rw [Finset.sum_eq_single k'']
  · -- the main term
    rw [hLucas, hvN]
    by_cases hki : i' ≤ k''
    · rw [if_pos (by omega), hm, coeff_pow_char_pow_PS p κ, ← hm,
        if_pos ⟨B - b, by
          have : m * (B - b) = m * B - m * b := Nat.mul_sub m B b
          omega⟩]
      have hdiv : (N - (k'' - i')) / m = B - b := by
        have : N - (k'' - i') = m * (B - b) := by
          have : m * (B - b) = m * B - m * b := Nat.mul_sub m B b
          omega
        rw [this, Nat.mul_div_cancel_left _ hm0]
      rw [hdiv, coeff_colH, show B - b + b = B by omega, mul_pow, hm,
        natCast_pow_char_pow p κ, ← hm]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : k'' < i')]
      simp
  · intro k' hk' hne
    rw [Finset.mem_range] at hk'
    by_cases hki : i' ≤ k'
    · split_ifs with hs
      · rw [hm, coeff_pow_char_pow_PS p κ, ← hm, if_neg, mul_zero]
        rintro ⟨c, hc⟩
        apply hne
        have h1 : m * (c + b) + k' = m * B + k'' := by rw [mul_add]; omega
        have h2 := congrArg (· % m) h1
        simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hk''] at h2
        exact h2
      · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : k' < i')]
      simp
  · intro h
    exact absurd (Finset.mem_range.2 hk'') h

theorem rsh_ofPS_C_mem (K : IntermediateField (RatFunc L) (LaurentSeries L)) (l : L) :
    HahnSeries.ofPowerSeries ℤ L (PowerSeries.C l) ∈ K := by
  have : algebraMap (RatFunc L) (LaurentSeries L) (RatFunc.C l) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.C l) := by
    rw [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply]; simp
  rw [← this]; exact K.algebraMap_mem _

theorem rsh_ofPS_X_mem (K : IntermediateField (RatFunc L) (LaurentSeries L)) :
    HahnSeries.ofPowerSeries ℤ L PowerSeries.X ∈ K := by
  have : algebraMap (RatFunc L) (LaurentSeries L) RatFunc.X =
      HahnSeries.ofPowerSeries ℤ L PowerSeries.X := by simp
  rw [← this]; exact K.algebraMap_mem _

theorem isAlgebraic_of_mem_IF {K : IntermediateField (RatFunc L) (LaurentSeries L)}
    {z : LaurentSeries L} (h : z ∈ K) : IsAlgebraic K z :=
  isAlgebraic_algebraMap (R := K) (A := LaurentSeries L) ⟨z, h⟩

/-- **Lemma `reshape`, algebraic core.** See the module docstring. -/
theorem reshape_core {m q r ρ len κ ν : ℕ} (hm : m = p ^ κ) (hq : q = p ^ ν) (hr : r = m * ρ)
    (y v : ℕ → L) (d : ℕ → ℕ → L) (hd_top : ∀ k < m, d k (k * ρ) ≠ 0)
    (hv : ∀ B, ∀ k < m, v (m * B + (m - 1 - k)) =
      (∑ i ∈ Finset.range (k * ρ + 1), d k i * y B ^ q ^ i) ^ m) :
    AlgEquivalent (RatFunc L)
      (fun ij : Fin len × Fin r =>
        (HahnSeries.ofPowerSeries ℤ L (colOf y (q ^ (ij.2.1 + 1)) ij.1.1) : LaurentSeries L))
      (fun ij : Fin (m * len) × Fin ρ =>
        (HahnSeries.ofPowerSeries ℤ L (colOf v (q ^ (ij.2.1 + 1)) ij.1.1) : LaurentSeries L)) := by
  have hp0 : 0 < p := hp.out.pos
  have hm0 : 0 < m := hm ▸ pow_pos hp0 κ
  have := charP_powerSeries_L (L := L) p
  have : ExpChar (PowerSeries L) p := inferInstance
  subst hr
  set ι := HahnSeries.ofPowerSeries ℤ L
  -- the decomposition at `a = m b + i'`
  have hdec : ∀ b i' e, i' < m → colOf v (q ^ e) (m * b + i') = ∑ k' ∈ Finset.range m,
      PowerSeries.C ((k'.choose i' : ℕ) : L) * (PowerSeries.X ^ (k' - i') *
        colH y (d (m - 1 - k')) ((m - 1 - k') * ρ) q e b ^ m) := by
    intro b i' e hi'
    have h := colOf_v_eq p hm hq y v d hv e (m * b + i')
    rwa [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi', Nat.mul_add_div hm0,
      Nat.div_eq_of_lt hi', add_zero] at h
  constructor
  · set KB := IntermediateField.adjoin (RatFunc L) (Set.range (fun ij : Fin (m * len) × Fin ρ =>
        (ι (colOf v (q ^ (ij.2.1 + 1)) ij.1.1) : LaurentSeries L)))
    have hB : ∀ a < m * len, ∀ e, 1 ≤ e → e ≤ ρ → ι (colOf v (q ^ e) a) ∈ KB := by
      intro a ha e he1 he2
      apply IntermediateField.subset_adjoin
      refine ⟨(⟨a, ha⟩, ⟨e - 1, by omega⟩), ?_⟩
      simp only [Nat.sub_add_cancel he1]
    -- step 2a: the `m`-th powers of the `H`-columns lie in `KB`
    have h2a : ∀ b < len, ∀ e, 1 ≤ e → e ≤ ρ → ∀ k, k < m →
        ι (colH y (d k) (k * ρ) q e b ^ m) ∈ KB := by
      intro b hb e he1 he2 k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have hi' : m - 1 - k < m := by omega
        have hlt : m * b + (m - 1 - k) < m * len := by
          have : m * (b + 1) ≤ m * len := Nat.mul_le_mul_left m hb
          rw [mul_add, mul_one] at this
          omega
        have h := hdec b (m - 1 - k) e hi'
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi'), Nat.choose_self, Nat.sub_self,
          pow_zero, show m - 1 - (m - 1 - k) = k by omega, Nat.cast_one, map_one, one_mul,
          one_mul] at h
        have hrest : ι (∑ k' ∈ (Finset.range m).erase (m - 1 - k),
            PowerSeries.C ((k'.choose (m - 1 - k) : ℕ) : L) * (PowerSeries.X ^ (k' - (m - 1 - k)) *
              colH y (d (m - 1 - k')) ((m - 1 - k') * ρ) q e b ^ m)) ∈ KB := by
          rw [map_sum]
          refine sum_mem fun k' hk' => ?_
          rw [Finset.mem_erase, Finset.mem_range] at hk'
          by_cases hkk : k' < m - 1 - k
          · rw [Nat.choose_eq_zero_of_lt hkk]; simp
          · rw [map_mul, map_mul, map_pow]
            refine mul_mem (rsh_ofPS_C_mem _ _) (mul_mem (pow_mem (rsh_ofPS_X_mem _) _) ?_)
            exact ih (m - 1 - k') (by omega) (by omega)
        have : colH y (d k) (k * ρ) q e b ^ m = colOf v (q ^ e) (m * b + (m - 1 - k)) -
            ∑ k' ∈ (Finset.range m).erase (m - 1 - k),
              PowerSeries.C ((k'.choose (m - 1 - k) : ℕ) : L) *
                (PowerSeries.X ^ (k' - (m - 1 - k)) *
                  colH y (d (m - 1 - k')) ((m - 1 - k') * ρ) q e b ^ m) := by
          rw [h]; ring
        rw [this, map_sub]
        exact sub_mem (hB _ hlt e he1 he2) hrest
    -- step 2b: the `m`-th powers of the `y`-columns lie in `KB`
    have h2b : ∀ b < len, ∀ e, 1 ≤ e → e ≤ m * ρ → ι (colOf y (q ^ e) b ^ m) ∈ KB := by
      intro b hb e
      induction e using Nat.strong_induction_on with
      | _ e ih =>
        intro he1 he2
        have hρ : 0 < ρ := by
          rcases Nat.eq_zero_or_pos ρ with h | h
          · rw [h, mul_zero] at he2; omega
          · exact h
        set k := (e - 1) / ρ
        set j := (e - 1) % ρ
        have hej : e = k * ρ + (j + 1) := by
          have : j + k * ρ = e - 1 := Nat.mod_add_div' (e - 1) ρ
          omega
        have hk : k < m := by
          rw [Nat.div_lt_iff_lt_mul hρ]; omega
        have hj : j < ρ := Nat.mod_lt _ hρ
        have hH := h2a b hb (j + 1) (by omega) (by omega) k hk
        have hsum : colH y (d k) (k * ρ) q (j + 1) b ^ m =
            ∑ i ∈ Finset.range (k * ρ), PowerSeries.C (d k i ^ q ^ (j + 1)) ^ m *
              colOf y (q ^ (i + (j + 1))) b ^ m +
            PowerSeries.C (d k (k * ρ) ^ q ^ (j + 1)) ^ m * colOf y (q ^ e) b ^ m := by
          rw [colH, hm, sum_pow_char_pow, ← hm, Finset.sum_range_succ, hej]
          simp only [mul_pow]
        set c := (d k (k * ρ) ^ q ^ (j + 1)) ^ m
        have hc : c ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (hd_top k hk))
        have : colOf y (q ^ e) b ^ m = PowerSeries.C c⁻¹ * (colH y (d k) (k * ρ) q (j + 1) b ^ m -
            ∑ i ∈ Finset.range (k * ρ), PowerSeries.C (d k i ^ q ^ (j + 1)) ^ m *
              colOf y (q ^ (i + (j + 1))) b ^ m) := by
          rw [hsum, add_sub_cancel_left, ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ hc,
            map_one, one_mul]
        rw [this, map_mul, map_sub, map_sum]
        refine mul_mem (rsh_ofPS_C_mem _ _) (sub_mem hH (sum_mem fun i hi => ?_))
        rw [Finset.mem_range] at hi
        rw [map_mul, ← map_pow]
        exact mul_mem (rsh_ofPS_C_mem _ _) (ih _ (by omega) (by omega) (by omega))
    rintro ⟨⟨b, hb⟩, ⟨j, hj⟩⟩
    refine IsAlgebraic.of_pow hm0 (isAlgebraic_of_mem_IF ?_)
    rw [← map_pow]
    exact h2b b hb (j + 1) (by omega) (by omega)
  · set KA := IntermediateField.adjoin (RatFunc L) (Set.range (fun ij : Fin len × Fin (m * ρ) =>
        (ι (colOf y (q ^ (ij.2.1 + 1)) ij.1.1) : LaurentSeries L)))
    have hA : ∀ b < len, ∀ e, 1 ≤ e → e ≤ m * ρ → ι (colOf y (q ^ e) b) ∈ KA := by
      intro b hb e he1 he2
      apply IntermediateField.subset_adjoin
      refine ⟨(⟨b, hb⟩, ⟨e - 1, by omega⟩), ?_⟩
      simp only [Nat.sub_add_cancel he1]
    rintro ⟨⟨a, ha⟩, ⟨j, hj⟩⟩
    refine isAlgebraic_of_mem_IF ?_
    simp only
    have hb : a / m < len := by rw [Nat.div_lt_iff_lt_mul hm0]; rw [mul_comm]; exact ha
    rw [← Nat.div_add_mod a m, hdec _ _ _ (Nat.mod_lt _ hm0), map_sum]
    refine sum_mem fun k' hk' => ?_
    rw [Finset.mem_range] at hk'
    rw [map_mul, map_mul, map_pow, map_pow]
    refine mul_mem (rsh_ofPS_C_mem _ _) (mul_mem (pow_mem (rsh_ofPS_X_mem _) _) (pow_mem ?_ _))
    rw [colH, map_sum]
    refine sum_mem fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [map_mul]
    refine mul_mem (rsh_ofPS_C_mem _ _) (hA _ hb _ (by omega) ?_)
    have : (m - 1 - k') * ρ + ρ ≤ m * ρ := by
      have := Nat.mul_le_mul_right ρ (show m - 1 - k' + 1 ≤ m by omega)
      rwa [add_mul, one_mul] at this
    omega

end Reshape


section Generic

/-- Transitivity of algebraicity through a generated field. -/
theorem pcN_isAlgebraic_adjoin_trans {F E : Type*} [Field F] [Field E] [Algebra F E] {S T : Set E}
    {a : E} (ha : IsAlgebraic (IntermediateField.adjoin F S) a)
    (hS : ∀ s ∈ S, IsAlgebraic (IntermediateField.adjoin F T) s) :
    IsAlgebraic (IntermediateField.adjoin F T) a := by
  set KT := IntermediateField.adjoin F T
  set ACl := algebraicClosure KT E
  have hle : IntermediateField.adjoin F S ≤ ACl.restrictScalars F := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    exact mem_algebraicClosure_iff.2 (hS s hs)
  letI : Algebra (IntermediateField.adjoin F S) ACl :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin F S) ACl E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : IsAlgebraic ACl a := ha.extendScalars (IntermediateField.inclusion_injective hle)
  exact h2.restrictScalars KT

theorem AlgEquivalent.trans {F E ι κ μ : Type*} [Field F] [Field E] [Algebra F E]
    {A : ι → E} {B : κ → E} {D : μ → E} (h1 : AlgEquivalent F A B) (h2 : AlgEquivalent F B D) :
    AlgEquivalent F A D := by
  refine ⟨fun i => pcN_isAlgebraic_adjoin_trans (h1.1 i) ?_, fun k => pcN_isAlgebraic_adjoin_trans (h2.2 k) ?_⟩
  · rintro _ ⟨k, rfl⟩; exact h2.1 k
  · rintro _ ⟨k, rfl⟩; exact h1.2 k

/-- A nonzero inseparable degree is a power of the characteristic (no finiteness hypothesis:
`[E : E_sep] < ∞` forces `E/F` algebraic). -/
theorem finInsepDegree_pow_of_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E] (q : ℕ)
    [ExpChar F q] (h : Field.finInsepDegree F E ≠ 0) :
    ∃ n, Field.finInsepDegree F E = q ^ n := by
  have hfin : FiniteDimensional (separableClosure F E) E :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  haveI : Algebra.IsAlgebraic (separableClosure F E) E := Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.trans F (separableClosure F E) E
  haveI : ExpChar (separableClosure F E) q := expChar_of_injective_algebraMap
    (algebraMap F (separableClosure F E)).injective q
  exact IsPurelyInseparable.finrank_eq_pow (separableClosure F E) E q

end Generic

end

end DenisAxSchanuel
