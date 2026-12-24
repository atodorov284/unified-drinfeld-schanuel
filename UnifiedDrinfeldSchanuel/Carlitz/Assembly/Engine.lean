module

public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Denominator

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The cancellation engine of Note 15, §§6–10

No affine Frobenius-linear relation `∑_{b ∈ I} S_b(e) H^b = 0` can have
`k`-linearly independent positive-degree terms `S_b(e) H^b`, provided either `H` is
transcendental or the relation has no exponential part. The proof fixes the cutoff
`L` so that the first surviving period index beats the quadratic denominator count,
then compares the exact valuation (11) of the auxiliary value with its denominator (12).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

local instance engineFractionAlgebra : Algebra (k F) (KInf F) := fractionAlgebra

namespace AffineData

variable (R : AffineData F)

/-- Note 15, (11). -/
theorem eventually_w_aux (L ν g : ℕ) (h0 : 0 ∉ R.Iplus) (hν : ν ≠ 0) (hg : ν + 1 ≤ q F ^ g)
    (hlow : ∀ l < ν, ∀ b ∈ R.Iplus, (periodCoeff F b l).natDegree ≤ L)
    (hlowI : ∀ l < ν, ∀ b ∈ R.I, (periodCoeff F b l).natDegree ≤ L)
    (hrel : ∑ b ∈ R.I, R.value b * H ^ b = 0)
    {c : KInf F} (hc : c ≠ 0)
    (hlim : Tendsto (fun n => ∑ r : Fin (R.dim L g + 1),
      R.entry L ν g n (Sum.inl none) r.val * R.coeffVec L ν g n r) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, w (R.aux L ν g n) = exp ((w c).log - (scale F n * ν : ℕ)) := by
  filter_upwards [R.eventually_w_auxPer L ν g h0 hν hlow hc hlim,
    R.eventually_w_auxExp_lt L ν g hg hlowI (w c).log,
    eventually_ge_atTop (R.dim L g)] with n h1 h2 h3
  have h2' : w (R.auxExp L ν g n) < w (R.auxPer L ν g n) := by rw [h1]; exact h2
  rw [R.aux_eq L ν g n h3 hrel, w.map_add_eq_of_lt_left h2', h1]

/-- Note 15, §10: the valuation and the denominator are incompatible. -/
theorem false_of_aux (L ν g : ℕ) (cl : ℤ)
    (hbig : (R.dim L g + 1) * (R.maxDeg + 1) < ν)
    (hval : ∀ᶠ n in atTop, w (R.aux L ν g n) = exp (cl - (scale F n * ν : ℕ))) : False := by
  obtain ⟨n, hn, hnJ, hnbig⟩ := (hval.and ((eventually_ge_atTop (R.dim L g + R.J)).and
    (eventually_ge_atTop (R.normExp L g + cl.natAbs + 1)))).exists
  obtain ⟨P, hP⟩ := R.hasDenom_aux L ν g n hnJ
  have hQ : (X ^ (q F ^ n * R.normExp L g) * R.rowDenom n ^ (R.dim L g + 1) : A F) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (R.rowDenom_ne_zero n))
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hP
    rw [hP, map_zero] at hn
    exact exp_ne_zero hn.symm
  have hge := w_div_polynomial_ge P _ hP0 hQ
  rw [← hP, hn, exp_le_exp, R.natDegree_auxDenom] at hge
  have hscale := (scale_bounds' (F := F) (n := n) (by omega)).1
  have hq : 1 ≤ q F ^ n := Nat.one_le_pow _ _ Fintype.card_pos
  -- Pass to integers.
  have hge' : ((scale F n * ν : ℕ) : ℤ) - cl ≤
      ((q F ^ n * R.normExp L g + (R.dim L g + 1) * (n * q F ^ n + R.maxDeg * scale F n) : ℕ) :
        ℤ) := by linarith
  have hscale' : ((n * q F ^ n : ℕ) : ℤ) < (scale F n : ℤ) := by exact_mod_cast hscale
  have hbig' : (((R.dim L g + 1) * (R.maxDeg + 1) : ℕ) : ℤ) + 1 ≤ (ν : ℤ) := by
    exact_mod_cast hbig
  have hnbig' : (R.normExp L g : ℤ) + |cl| + 1 ≤ n := by
    have : ((R.normExp L g + cl.natAbs + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hnbig
    push_cast at this
    simpa using this
  have hq' : (1 : ℤ) ≤ (q F ^ n : ℕ) := by exact_mod_cast hq
  push_cast at hge' hscale' hbig' hq'
  set Qn : ℤ := (q F : ℤ) ^ n
  set Mi : ℤ := (scale F n : ℤ)
  have hMi : 0 ≤ Mi := by positivity
  have hd : (0 : ℤ) ≤ (R.dim L g : ℤ) + 1 := by positivity
  have hB : (0 : ℤ) ≤ (R.maxDeg : ℤ) := by positivity
  have h1 : ((R.dim L g : ℤ) + 1) * (n * Qn) ≤ ((R.dim L g : ℤ) + 1) * Mi :=
    mul_le_mul_of_nonneg_left hscale'.le hd
  have h2 : 0 ≤ ((ν : ℤ) - (((R.dim L g : ℤ) + 1) * ((R.maxDeg : ℤ) + 1) + 1)) * Mi :=
    mul_nonneg (by linarith) hMi
  have h3 : 0 ≤ ((n : ℤ) - ((R.normExp L g : ℤ) + |cl| + 1)) * Qn :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (|cl| + 1) * (Qn - 1) := mul_nonneg (by positivity) (by linarith)
  have h5 : cl ≤ |cl| := le_abs_self cl
  nlinarith

/-- Bound on the number of rows: `d ≤ B L + g (B + 1)(J + 1)(L + 1)`. -/
theorem dim_le (L g Bp : ℕ) (hIplus : ∀ b ∈ R.Iplus, 1 ≤ b ∧ b ≤ Bp) :
    R.dim L g ≤ Bp * L + g * ((Bp + 1) * ((R.J + 1) * (L + 1))) := by
  classical
  have hcardP : R.Iplus.card ≤ Bp := by
    calc
      R.Iplus.card ≤ (Finset.Icc 1 Bp).card :=
        Finset.card_le_card fun b hb => Finset.mem_Icc.mpr (hIplus b hb)
      _ = Bp := by simp
  have hcardI : R.I.card ≤ Bp + 1 := by
    calc
      R.I.card ≤ (Finset.range (Bp + 1)).card := by
        apply Finset.card_le_card
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · simp
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hIplus b hb).2)
      _ = Bp + 1 := by simp
  have hE : Fintype.card (R.ERow L) ≤ (Bp + 1) * ((R.J + 1) * (L + 1)) := by
    rw [Fintype.card_sigma]
    calc
      ∑ b : {b // b ∈ R.I}, Fintype.card (Fin (R.rowRank L b)) ≤
          ∑ _b : {b // b ∈ R.I}, (R.J + 1) * (L + 1) :=
        Finset.sum_le_sum fun b _ => by simpa using R.rowRank_le L b
      _ = R.I.card * ((R.J + 1) * (L + 1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcardI
  rw [dim, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hcardP) (Nat.mul_le_mul_left _ hE)

/-- The cancellation engine: Note 15, §§5–10 for a given affine relation. -/
theorem false_of_relation (h0 : 0 ∉ R.Iplus) (hne : R.Iplus.Nonempty)
    (hrel : ∑ b ∈ R.I, R.value b * H ^ b = 0)
    (hind : LinearIndependent (k F) (fun b : {b // b ∈ R.Iplus} => R.value b * H ^ (b : ℕ)))
    (hT : Transcendental (k F) (H (F := F)) ∨ ∀ b j, R.s b j = 0) : False := by
  classical
  have hq : 2 ≤ q F := Fintype.one_lt_card
  set Bp := R.Iplus.max' hne
  have hBmem : Bp ∈ R.Iplus := R.Iplus.max'_mem hne
  have hBpos : 0 < Bp := Nat.pos_of_ne_zero fun h => h0 (h ▸ hBmem)
  have hIplus : ∀ b ∈ R.Iplus, 1 ≤ b ∧ b ≤ Bp := fun b hb =>
    ⟨Nat.pos_of_ne_zero fun h => h0 (h ▸ hb), R.Iplus.le_max' b hb⟩
  have hmaxDeg : R.maxDeg ≤ Bp := by
    apply Finset.sup_le
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Nat.zero_le _
    · exact (hIplus b hb).2
  -- The cutoff `L = Bp t`, with `t` from exponential-versus-quadratic growth.
  set c0 := Bp * Bp + (2 * Bp + 1) * ((Bp + 1) * (Bp + 1) * (R.J + 1)) + 1
  obtain ⟨t, ht⟩ := exists_quadratic_lt_two_pow ((Bp + 1) * c0)
  obtain ⟨L, hLdef⟩ : ∃ L, L = Bp * t := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g, g = Bp + 2 * L + 1 := ⟨_, rfl⟩
  obtain ⟨ν, hν1, hν2, hlow, hsurv⟩ :=
    exists_first_period_survivor (F := F) R.Iplus Bp L hBmem hBpos (fun b hb => (hIplus b hb).2)
  have hLt : L / Bp = t := by rw [hLdef]; exact Nat.mul_div_cancel_left t hBpos
  rw [hLt] at hν1
  have hqt : 2 ^ t ≤ q F ^ t := Nat.pow_le_pow_left hq t
  have hνpos : ν ≠ 0 := by
    have : 1 ≤ q F ^ t := Nat.one_le_pow _ _ (by omega)
    omega
  -- `ν + 1 ≤ q^g`.
  have hg : ν + 1 ≤ q F ^ g := by
    have hsum : ∑ i ∈ Finset.range (L + 1), q F ^ i ≤ (L + 1) * q F ^ L := by
      calc
        _ ≤ ∑ _i ∈ Finset.range (L + 1), q F ^ L :=
          Finset.sum_le_sum fun i hi => Nat.pow_le_pow_right (by omega)
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        _ = _ := by simp
    have h1 : Bp + 1 ≤ q F ^ Bp := (Nat.lt_pow_self (by omega)).trans_le' le_rfl
    have h2 : L + 1 ≤ q F ^ (L + 1) := (Nat.lt_pow_self (by omega)).le
    have h3 : 1 ≤ (L + 1) * q F ^ L := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
    calc
      ν + 1 ≤ Bp * ((L + 1) * q F ^ L) + (L + 1) * q F ^ L :=
        Nat.add_le_add (hν2.trans (Nat.mul_le_mul_left _ hsum)) h3
      _ = (Bp + 1) * ((L + 1) * q F ^ L) := by ring
      _ ≤ q F ^ Bp * (q F ^ (L + 1) * q F ^ L) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
      _ = q F ^ g := by rw [← pow_add, ← pow_add, hgdef]; congr 1; omega
  have hlowI : ∀ l < ν, ∀ b ∈ R.I, (periodCoeff F b l).natDegree ≤ L := by
    intro l hl b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · by_cases hl0 : l = 0
      · subst hl0; simp
      · simp [periodCoeff_zero_power l hl0]
    · exact hlow l hl b hb
  -- The size of the matrix is quadratic in `t`.
  have hbig : (R.dim L g + 1) * (R.maxDeg + 1) < ν := by
    have hd := R.dim_le L g Bp hIplus
    have ht2 : t ≤ (t + 1) ^ 2 := by nlinarith
    have e1 : Bp * L ≤ Bp * Bp * (t + 1) ^ 2 := by
      rw [hLdef, ← mul_assoc]; exact Nat.mul_le_mul_left _ ht2
    have e2 : g ≤ (2 * Bp + 1) * (t + 1) := by
      rw [hgdef, hLdef]
      have : (2 * Bp + 1) * (t + 1) = Bp + 2 * (Bp * t) + 1 + (Bp + t) := by ring
      omega
    have e3 : L + 1 ≤ (Bp + 1) * (t + 1) := by
      rw [hLdef]
      have : (Bp + 1) * (t + 1) = Bp * t + 1 + (Bp + t) := by ring
      omega
    have e4 : g * ((Bp + 1) * ((R.J + 1) * (L + 1))) ≤
        (2 * Bp + 1) * ((Bp + 1) * (Bp + 1) * (R.J + 1)) * (t + 1) ^ 2 := by
      calc
        g * ((Bp + 1) * ((R.J + 1) * (L + 1))) ≤
            ((2 * Bp + 1) * (t + 1)) * ((Bp + 1) * ((R.J + 1) * ((Bp + 1) * (t + 1)))) :=
          Nat.mul_le_mul e2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e3))
        _ = _ := by ring
    have e5 : R.dim L g + 1 ≤ c0 * (t + 1) ^ 2 := by
      have : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc
        R.dim L g + 1 ≤ Bp * Bp * (t + 1) ^ 2 +
            (2 * Bp + 1) * ((Bp + 1) * (Bp + 1) * (R.J + 1)) * (t + 1) ^ 2 + (t + 1) ^ 2 := by
          omega
        _ = c0 * (t + 1) ^ 2 := by simp only [c0]; ring
    calc
      (R.dim L g + 1) * (R.maxDeg + 1) ≤ c0 * (t + 1) ^ 2 * (Bp + 1) :=
        Nat.mul_le_mul e5 (by omega)
      _ = (Bp + 1) * c0 * (t + 1) ^ 2 := by ring
      _ < 2 ^ t := ht
      _ ≤ ν := hqt.trans hν1
  -- Lemma 2 and the contradiction.
  obtain ⟨c, hc, hlim⟩ := R.exists_target_limit L ν g
    (R.linearIndependent_periodBlock L ν g hind hsurv) (R.linearIndependent_expBlock L hT)
  exact R.false_of_aux L ν g (w c).log hbig
    (R.eventually_w_aux L ν g h0 hνpos hg hlow hlowI hrel hc hlim)

end AffineData

end

end Carlitz
