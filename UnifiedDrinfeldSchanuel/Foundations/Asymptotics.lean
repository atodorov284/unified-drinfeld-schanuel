module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Ultrafilter asymptotics (task F6)

Manuscript `Schanuel.tex`, §4.2 (`ssec:asymptotic`, lines 293–294). `𝒰` is an ultrafilter on `ℕ`;
"for `𝒰`-most `ℓ`" is `∀ᶠ ℓ in (𝒰 : Filter ℕ)`. Free means `𝒰 ≤ cofinite`.
The base `b > 1` plays the role of `q`.

Frozen definitions (owner); the lemmas are worker task **F6** (replace each `sorry`).
-/

namespace DenisAxSchanuel

open Filter

variable (𝒰 : Ultrafilter ℕ) (b : ℝ)

/-- A nonnegative sequence is negligible if for every `C`, `c ℓ ≤ b^{-ℓ^C}` for `𝒰`-most `ℓ`. -/
def Negligible (c : ℕ → ℝ) : Prop :=
  ∀ C : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), c ℓ ≤ b ^ (-((ℓ : ℝ) ^ C))

/-- A sequence is moderate if `c ℓ ≤ b^{ℓ^C}` for some `C` and `𝒰`-most `ℓ`. -/
def Moderate (c : ℕ → ℝ) : Prop :=
  ∃ C : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), c ℓ ≤ b ^ ((ℓ : ℝ) ^ C)

/-- A sequence of positive numbers has moderate inverse. -/
def ModerateInv (c : ℕ → ℝ) : Prop :=
  (∀ᶠ ℓ in (𝒰 : Filter ℕ), 0 < c ℓ) ∧ Moderate 𝒰 b (fun ℓ => (c ℓ)⁻¹)

/-- A sequence of naturals is polynomially bounded if `n ℓ ≤ ℓ^C` for `𝒰`-most `ℓ`. -/
def PolyBounded (n : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), n ℓ ≤ ℓ ^ C

variable {𝒰 b}

/-- F6 helper: a free ultrafilter on `ℕ` concentrates on `[N, ∞)`. -/
private lemma eventually_ge_of_free (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (N : ℕ) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), N ≤ ℓ := by
  have : ∀ᶠ ℓ in cofinite, N ≤ ℓ := by
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop N
  exact h𝒰 this

/-- F6a. Negligible times moderate is negligible (for nonnegative sequences, `𝒰` free). -/
theorem Negligible.mul_moderate (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (hb : 1 < b)
    {c d : ℕ → ℝ} (hc : Negligible 𝒰 b c) (hd : Moderate 𝒰 b d)
    (hc0 : ∀ ℓ, 0 ≤ c ℓ) (hd0 : ∀ ℓ, 0 ≤ d ℓ) :
    Negligible 𝒰 b (fun ℓ => c ℓ * d ℓ) := by
  obtain ⟨Cd, hCd⟩ := hd
  intro C
  have h1 := hc (max C Cd + 1)
  have hge := eventually_ge_of_free h𝒰 2
  filter_upwards [h1, hCd, hge] with ℓ hℓc hℓd hℓ2
  have hℓr : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have hpow : (ℓ : ℝ) ^ C + (ℓ : ℝ) ^ Cd ≤ (ℓ : ℝ) ^ (max C Cd + 1) := by
    have hA : (ℓ : ℝ) ^ C ≤ (ℓ : ℝ) ^ max C Cd := pow_le_pow_right₀ hℓ1 (le_max_left _ _)
    have hB : (ℓ : ℝ) ^ Cd ≤ (ℓ : ℝ) ^ max C Cd := pow_le_pow_right₀ hℓ1 (le_max_right _ _)
    rw [pow_succ]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ ℓ) (max C Cd)]
  calc c ℓ * d ℓ
      ≤ b ^ (-((ℓ : ℝ) ^ (max C Cd + 1))) * b ^ ((ℓ : ℝ) ^ Cd) :=
        mul_le_mul hℓc hℓd (hd0 ℓ) (Real.rpow_nonneg (by linarith) _)
    _ = b ^ (-((ℓ : ℝ) ^ (max C Cd + 1)) + (ℓ : ℝ) ^ Cd) :=
        (Real.rpow_add (by linarith) _ _).symm
    _ ≤ b ^ (-((ℓ : ℝ) ^ C)) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (by linarith)

/-- F6b. The `e ℓ`-th root of a negligible sequence is negligible when `1 ≤ e ℓ` is polynomially
bounded. -/
theorem Negligible.rpow_inv (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (hb : 1 < b)
    {c : ℕ → ℝ} {e : ℕ → ℕ} (hc : Negligible 𝒰 b c) (hc0 : ∀ ℓ, 0 ≤ c ℓ)
    (he : PolyBounded 𝒰 e) (he1 : ∀ ℓ, 1 ≤ e ℓ) :
    Negligible 𝒰 b (fun ℓ => c ℓ ^ ((e ℓ : ℝ)⁻¹)) := by
  obtain ⟨Ce, hCe⟩ := he
  intro C
  have h1 := hc (C + Ce)
  have hge := eventually_ge_of_free h𝒰 1
  filter_upwards [h1, hCe, hge] with ℓ hℓc hℓe hℓ1
  have hepos : (0 : ℝ) < (e ℓ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (he1 ℓ))
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hbound : (ℓ : ℝ) ^ C ≤ (ℓ : ℝ) ^ (C + Ce) * (e ℓ : ℝ)⁻¹ := by
    have he_le : (e ℓ : ℝ) ≤ (ℓ : ℝ) ^ Ce := by exact_mod_cast hℓe
    rw [pow_add, le_mul_inv_iff₀ hepos]
    exact mul_le_mul_of_nonneg_left he_le (pow_nonneg hℓpos.le C)
  calc c ℓ ^ ((e ℓ : ℝ)⁻¹)
      ≤ (b ^ (-((ℓ : ℝ) ^ (C + Ce)))) ^ ((e ℓ : ℝ)⁻¹) :=
        Real.rpow_le_rpow (hc0 ℓ) hℓc (inv_nonneg.mpr hepos.le)
    _ = b ^ (-((ℓ : ℝ) ^ (C + Ce)) * (e ℓ : ℝ)⁻¹) :=
        (Real.rpow_mul (by linarith) _ _).symm
    _ ≤ b ^ (-((ℓ : ℝ) ^ C)) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (by linarith)

/-- F6c. Products, sums and maxima of moderate sequences are moderate; constants are moderate
(`𝒰` free). -/
theorem Moderate.mul (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (hb : 1 < b) {c d : ℕ → ℝ}
    (hc : Moderate 𝒰 b c) (hd : Moderate 𝒰 b d) (hc0 : ∀ ℓ, 0 ≤ c ℓ) (hd0 : ∀ ℓ, 0 ≤ d ℓ) :
    Moderate 𝒰 b (fun ℓ => c ℓ * d ℓ) := by
  obtain ⟨Cc, hCc⟩ := hc
  obtain ⟨Cd, hCd⟩ := hd
  refine ⟨max Cc Cd + 1, ?_⟩
  have hge := eventually_ge_of_free h𝒰 2
  filter_upwards [hCc, hCd, hge] with ℓ hℓc hℓd hℓ2
  have hℓr : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have hpow : (ℓ : ℝ) ^ Cc + (ℓ : ℝ) ^ Cd ≤ (ℓ : ℝ) ^ (max Cc Cd + 1) := by
    have hA : (ℓ : ℝ) ^ Cc ≤ (ℓ : ℝ) ^ max Cc Cd := pow_le_pow_right₀ hℓ1 (le_max_left _ _)
    have hB : (ℓ : ℝ) ^ Cd ≤ (ℓ : ℝ) ^ max Cc Cd := pow_le_pow_right₀ hℓ1 (le_max_right _ _)
    rw [pow_succ]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ ℓ) (max Cc Cd)]
  calc c ℓ * d ℓ
      ≤ b ^ ((ℓ : ℝ) ^ Cc) * b ^ ((ℓ : ℝ) ^ Cd) :=
        mul_le_mul hℓc hℓd (hd0 ℓ) (Real.rpow_nonneg (by linarith) _)
    _ = b ^ ((ℓ : ℝ) ^ Cc + (ℓ : ℝ) ^ Cd) := (Real.rpow_add (by linarith) _ _).symm
    _ ≤ b ^ ((ℓ : ℝ) ^ (max Cc Cd + 1)) := Real.rpow_le_rpow_of_exponent_le hb.le hpow

theorem Moderate.add (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (hb : 1 < b) {c d : ℕ → ℝ}
    (hc : Moderate 𝒰 b c) (hd : Moderate 𝒰 b d) (hc0 : ∀ ℓ, 0 ≤ c ℓ) (hd0 : ∀ ℓ, 0 ≤ d ℓ) :
    Moderate 𝒰 b (fun ℓ => c ℓ + d ℓ) := by
  obtain ⟨Cc, hCc⟩ := hc
  obtain ⟨Cd, hCd⟩ := hd
  refine ⟨max Cc Cd + 2, ?_⟩
  have hlog : 0 < Real.log b := Real.log_pos hb
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (2 / Real.log b))
  have hge := eventually_ge_of_free h𝒰 N
  filter_upwards [hCc, hCd, hge] with ℓ hℓc hℓd hℓN
  have hℓr : max 2 (2 / Real.log b) ≤ (ℓ : ℝ) :=
    hN.le.trans (by exact_mod_cast hℓN)
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := le_trans (le_max_left _ _) hℓr
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have h2_le_b' : (2 : ℝ) * b ^ ((ℓ : ℝ) ^ max Cc Cd) ≤ b ^ ((ℓ : ℝ) ^ (max Cc Cd + 2)) := by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) * Real.log b := by
      have := le_trans (le_max_right _ _) hℓr
      rwa [div_le_iff₀ hlog] at this
    have hexp : (2 : ℝ) ≤ b ^ ((ℓ : ℝ) ^ (max Cc Cd + 2) - (ℓ : ℝ) ^ max Cc Cd) := by
      calc (2 : ℝ) ≤ 1 + (ℓ : ℝ) * Real.log b := by linarith
        _ ≤ Real.exp ((ℓ : ℝ) * Real.log b) := by
          linarith [Real.add_one_le_exp ((ℓ : ℝ) * Real.log b)]
        _ = b ^ (ℓ : ℝ) := by rw [mul_comm, Real.rpow_def_of_pos (by linarith : 0 < b)]
        _ ≤ b ^ ((ℓ : ℝ) ^ (max Cc Cd + 2) - (ℓ : ℝ) ^ max Cc Cd) := by
          refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
          rw [pow_add]
          have hpow1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ max Cc Cd := one_le_pow₀ hℓ1
          have hsq : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 - 1 := by nlinarith
          nlinarith
    calc (2 : ℝ) * b ^ ((ℓ : ℝ) ^ max Cc Cd)
        ≤ b ^ ((ℓ : ℝ) ^ (max Cc Cd + 2) - (ℓ : ℝ) ^ max Cc Cd) * b ^ ((ℓ : ℝ) ^ max Cc Cd) :=
          mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg (by linarith) _)
      _ = b ^ ((ℓ : ℝ) ^ (max Cc Cd + 2)) := by
          rw [← Real.rpow_add (by linarith), sub_add_cancel]
  have hA : c ℓ ≤ b ^ ((ℓ : ℝ) ^ max Cc Cd) :=
    hℓc.trans (Real.rpow_le_rpow_of_exponent_le hb.le (pow_le_pow_right₀ hℓ1 (le_max_left _ _)))
  have hB : d ℓ ≤ b ^ ((ℓ : ℝ) ^ max Cc Cd) :=
    hℓd.trans (Real.rpow_le_rpow_of_exponent_le hb.le (pow_le_pow_right₀ hℓ1 (le_max_right _ _)))
  linarith

theorem moderate_const (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (hb : 1 < b) (a : ℝ) :
    Moderate 𝒰 b (fun _ => a) := by
  refine ⟨1, ?_⟩
  have hlog : 0 < Real.log b := Real.log_pos hb
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (a / Real.log b))
  have hge := eventually_ge_of_free h𝒰 N
  filter_upwards [hge] with ℓ hℓN
  have hℓr : max 0 (a / Real.log b) ≤ (ℓ : ℝ) := hN.le.trans (by exact_mod_cast hℓN)
  have h1 : a ≤ (ℓ : ℝ) * Real.log b := by
    have := le_trans (le_max_right _ _) hℓr
    rwa [div_le_iff₀ hlog] at this
  calc a ≤ 1 + (ℓ : ℝ) * Real.log b := by linarith
    _ ≤ Real.exp ((ℓ : ℝ) * Real.log b) := by linarith [Real.add_one_le_exp ((ℓ : ℝ) * Real.log b)]
    _ = b ^ (ℓ : ℝ) := by rw [mul_comm, Real.rpow_def_of_pos (by linarith : 0 < b)]
    _ = b ^ ((ℓ : ℝ) ^ 1) := by rw [pow_one]

/-- F6d. A moderate power of a polynomially bounded sequence: `b^{n ℓ}` is moderate. -/
theorem moderate_pow_of_polyBounded (hb : 1 < b) {n : ℕ → ℕ} (hn : PolyBounded 𝒰 n) :
    Moderate 𝒰 b (fun ℓ => b ^ (n ℓ : ℝ)) := by
  obtain ⟨C, hC⟩ := hn
  refine ⟨C, ?_⟩
  filter_upwards [hC] with ℓ hℓ
  refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
  exact_mod_cast hℓ

/-- F6e. A negligible sequence is eventually below any moderate-inverse sequence. -/
theorem Negligible.eventually_lt (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (hb : 1 < b)
    {c d : ℕ → ℝ} (hc : Negligible 𝒰 b c) (hd : ModerateInv 𝒰 b d) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), c ℓ < d ℓ := by
  obtain ⟨hdpos, C, hC⟩ := hd
  have h1 := hc (C + 1)
  have hge := eventually_ge_of_free h𝒰 2
  filter_upwards [h1, hC, hdpos, hge] with ℓ hℓc hℓd hpos hℓ2
  have hℓr : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hlt_exp : -((ℓ : ℝ) ^ (C + 1)) < -((ℓ : ℝ) ^ C) := by
    rw [pow_succ]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < ℓ) C]
  have hd_ge : b ^ (-((ℓ : ℝ) ^ C)) ≤ d ℓ := by
    have hinv : b ^ (-((ℓ : ℝ) ^ C)) = (b ^ ((ℓ : ℝ) ^ C))⁻¹ :=
      Real.rpow_neg (by linarith) _
    rw [hinv]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos (by linarith) _) hpos).mpr hℓd
  calc c ℓ ≤ b ^ (-((ℓ : ℝ) ^ (C + 1))) := hℓc
    _ < b ^ (-((ℓ : ℝ) ^ C)) := Real.rpow_lt_rpow_of_exponent_lt hb hlt_exp
    _ ≤ d ℓ := hd_ge

/-- F6f. A sequence with values in a finite type is eventually constant. -/
theorem exists_eventually_eq_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ a : α, ∀ᶠ ℓ in (𝒰 : Filter ℕ), f ℓ = a := by
  by_contra h
  push Not at h
  have hfin : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ a : α, f ℓ ≠ a :=
    Filter.eventually_all.mpr h
  obtain ⟨ℓ, hℓ⟩ := hfin.exists
  exact hℓ (f ℓ) rfl

/-- F6g. Polynomially bounded sequences are closed under sums, products and `ℓ ↦ ℓ^C`. -/
theorem PolyBounded.add (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) {m n : ℕ → ℕ} (hm : PolyBounded 𝒰 m) (hn : PolyBounded 𝒰 n) :
    PolyBounded 𝒰 (fun ℓ => m ℓ + n ℓ) := by
  obtain ⟨Cm, hCm⟩ := hm
  obtain ⟨Cn, hCn⟩ := hn
  refine ⟨max Cm Cn + 1, ?_⟩
  have hge := eventually_ge_of_free h𝒰 2
  filter_upwards [hCm, hCn, hge] with ℓ hℓm hℓn hℓ2
  have hℓ : 1 ≤ ℓ := by omega
  have hm' : m ℓ ≤ ℓ ^ max Cm Cn := by
    exact hℓm.trans (by gcongr <;> omega)
  have hn' : n ℓ ≤ ℓ ^ max Cm Cn := by
    exact hℓn.trans (by gcongr <;> omega)
  calc
    m ℓ + n ℓ ≤ ℓ ^ max Cm Cn + ℓ ^ max Cm Cn := Nat.add_le_add hm' hn'
    _ ≤ ℓ ^ (max Cm Cn + 1) := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (ℓ ^ max Cm Cn) hℓ]

theorem PolyBounded.mul {m n : ℕ → ℕ} (hm : PolyBounded 𝒰 m) (hn : PolyBounded 𝒰 n) :
    PolyBounded 𝒰 (fun ℓ => m ℓ * n ℓ) := by
  obtain ⟨Cm, hCm⟩ := hm
  obtain ⟨Cn, hCn⟩ := hn
  refine ⟨Cm + Cn, ?_⟩
  filter_upwards [hCm, hCn] with ℓ hℓm hℓn
  rw [pow_add]
  exact Nat.mul_le_mul hℓm hℓn

theorem polyBounded_pow (C : ℕ) : PolyBounded 𝒰 (fun ℓ => ℓ ^ C) :=
  ⟨C, Filter.Eventually.of_forall fun _ => le_rfl⟩

/-- F6h. A free ultrafilter on `ℕ` exists. -/
theorem exists_free_ultrafilter : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ cofinite :=
  ⟨Ultrafilter.of (cofinite : Filter ℕ), Ultrafilter.of_le _⟩

end DenisAxSchanuel
