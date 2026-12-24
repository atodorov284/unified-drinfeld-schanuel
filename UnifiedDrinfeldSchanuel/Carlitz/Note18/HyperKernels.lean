module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.CorollaryExp

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The hyperderivative kernels `R_s` and Lemma 6.6 of [P] (H2–H4)

With `L_j = T - θ^{q^j}` and the common denominator `Q_N = ∏_{j ≤ N} L_j^N`, the kernels of
[P, (6.2)] for `s ≤ N` are `R_s = N_s / Q_N` with
`N_s = ∑_{m : ∑_j m_j q^j = s} ∏_{j ≤ N} L_j^{N - m_j}` (`hyperNum`). Twisting shifts
`L_j ↦ L_{j+r}` (`twist_L`).

Lemma 6.6 (the `K_r(T) R_s^{(r)}(T)` are linearly independent over `k`) is proved through
orders of vanishing at the points `θ^{q^ρ}` (`HasOrd`), following [P]: the term with maximal
`s` and a chosen `r = ρ` has a pole of order exactly `s` at `θ^{q^ρ}`, the others smaller.
-/

namespace Carlitz

open Polynomial Filter

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `L_j = T - θ^{q^j}`. -/
def Lfac (j : ℕ) : Polynomial (A F) := X - C (Tpow F j)

/-- The exponent vectors of [P, (6.2)]: `m : {0..N} → ℕ` with `∑_j m_j q^j = s`. -/
def hyperExps (N s : ℕ) : Finset (Fin (N + 1) → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (N + 1)).filter
    (fun m => ∑ j, m j * q F ^ (j : ℕ) = s)

/-- The numerator `N_s = Q_N R_s`. -/
def hyperNum (N s : ℕ) : Polynomial (A F) :=
  ∑ m ∈ hyperExps (F := F) N s, ∏ j : Fin (N + 1), Lfac (F := F) j ^ (N - m j)

/-- The common denominator `Q_N = ∏_{j ≤ N} L_j^N`. -/
def hyperDen (N : ℕ) : Polynomial (A F) := ∏ j : Fin (N + 1), Lfac (F := F) j ^ N

theorem K_eq_prod_Lfac (r : ℕ) : K F r = ∏ i ∈ Finset.range r, Lfac (F := F) i := rfl

theorem twist_Lfac (r j : ℕ) : twist (F := F) r (Lfac j) = Lfac (j + r) := by
  rw [twist, Lfac, Polynomial.map_sub, map_X, map_C, Lfac]
  congr 2
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyFrobenius_apply, Tpow, ← pow_mul,
    ← pow_add]

/-- `p = (T - a)^e u` with `u(a) ≠ 0`: `p` vanishes to order exactly `e` at `a`. -/
def HasOrd (a : A F) (e : ℕ) (p : Polynomial (A F)) : Prop :=
  ∃ u : Polynomial (A F), p = (X - C a) ^ e * u ∧ u.eval a ≠ 0

omit [Fintype F] in
theorem HasOrd.mul {a : A F} {e₁ e₂ : ℕ} {p₁ p₂ : Polynomial (A F)} (h₁ : HasOrd a e₁ p₁)
    (h₂ : HasOrd a e₂ p₂) : HasOrd a (e₁ + e₂) (p₁ * p₂) := by
  obtain ⟨u₁, rfl, hu₁⟩ := h₁
  obtain ⟨u₂, rfl, hu₂⟩ := h₂
  exact ⟨u₁ * u₂, by ring, by rw [eval_mul]; exact mul_ne_zero hu₁ hu₂⟩

omit [Fintype F] in
theorem HasOrd.pow {a : A F} {e : ℕ} {p : Polynomial (A F)} (h : HasOrd a e p) (k : ℕ) :
    HasOrd a (e * k) (p ^ k) := by
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

omit [Fintype F] in
theorem HasOrd.prod {ι : Type*} (s : Finset ι) {a : A F} {e : ι → ℕ}
    {p : ι → Polynomial (A F)} (h : ∀ i ∈ s, HasOrd a (e i) (p i)) :
    HasOrd a (∑ i ∈ s, e i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fintype F] in
theorem HasOrd.of_eval_ne_zero {a : A F} {p : Polynomial (A F)} (h : p.eval a ≠ 0) :
    HasOrd a 0 p := ⟨p, by simp, h⟩

omit [Fintype F] in
theorem HasOrd.not_dvd {a : A F} {e : ℕ} {p : Polynomial (A F)} (h : HasOrd a e p) :
    ¬ (X - C a) ^ (e + 1) ∣ p := by
  obtain ⟨u, rfl, hu⟩ := h
  rintro ⟨v, hv⟩
  have hne : (X - C a : Polynomial (A F)) ^ e ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero a)
  rw [pow_succ, mul_assoc] at hv
  have huv := mul_left_cancel₀ hne hv
  apply hu
  rw [huv, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

theorem Tpow_ne_of_ne {i j : ℕ} (h : i ≠ j) : Tpow F i ≠ Tpow F j :=
  fun he => h (Tpow_injective he)

theorem eval_Lfac_ne_zero {i j : ℕ} (h : i ≠ j) : (Lfac (F := F) i).eval (Tpow F j) ≠ 0 := by
  rw [Lfac, eval_sub, eval_X, eval_C, sub_ne_zero]
  exact Tpow_ne_of_ne (Ne.symm h)

theorem hasOrd_Lfac_self (j : ℕ) : HasOrd (Tpow F j) 1 (Lfac (F := F) j) :=
  ⟨1, by simp [Lfac], by simp⟩

/-! ### Orders at `θ^{q^ρ}` -/

theorem hasOrd_K_of_le {r ρ : ℕ} (h : r ≤ ρ) : HasOrd (Tpow F ρ) 0 (K F r) :=
  HasOrd.of_eval_ne_zero (by
    rw [K_eq_prod_Lfac, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi =>
      eval_Lfac_ne_zero (by have := Finset.mem_range.mp hi; omega))

theorem Lfac_dvd_K_of_lt {r ρ : ℕ} (h : ρ < r) : Lfac (F := F) ρ ∣ K F r := by
  rw [K_eq_prod_Lfac]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr h)

theorem twist_hyperDen (N r : ℕ) :
    twist (F := F) r (hyperDen N) = ∏ j : Fin (N + 1), Lfac (F := F) (j + r) ^ N := by
  simp only [hyperDen, twist, Polynomial.map_prod, Polynomial.map_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← twist, twist_Lfac]

theorem twist_hyperNum (N s r : ℕ) :
    twist (F := F) r (hyperNum N s) =
      ∑ m ∈ hyperExps (F := F) N s, ∏ j : Fin (N + 1), Lfac (F := F) (j + r) ^ (N - m j) := by
  simp only [hyperNum, twist, Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_pow]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.prod_congr rfl
  intro j _
  rw [← twist, twist_Lfac]

/-- The twisted denominator vanishes to order `N [r ≤ ρ ≤ r + N]` at `θ^{q^ρ}`. -/
theorem hasOrd_twist_hyperDen (N r ρ : ℕ) :
    HasOrd (Tpow F ρ) (if r ≤ ρ ∧ ρ ≤ r + N then N else 0) (twist (F := F) r (hyperDen N)) := by
  classical
  rw [twist_hyperDen]
  have h : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      HasOrd (Tpow F ρ) ((if (j : ℕ) + r = ρ then 1 else 0) * N) (Lfac (F := F) (j + r) ^ N) := by
    intro j _
    split_ifs with hj
    · rw [hj]; exact (hasOrd_Lfac_self ρ).pow N
    · rw [zero_mul]; exact HasOrd.of_eval_ne_zero (by
        rw [eval_pow]; exact pow_ne_zero _ (eval_Lfac_ne_zero hj))
  have hp := HasOrd.prod _ h
  convert hp using 1
  rw [← Finset.sum_mul]
  split_ifs with hρ
  · rw [Finset.sum_eq_single ⟨ρ - r, by omega⟩]
    · simp only [show ρ - r + r = ρ by omega, ↓reduceIte, one_mul]
    · intro j _ hj
      have : (j : ℕ) + r ≠ ρ := fun h' => hj (Fin.ext (by simp only; omega))
      simp [this]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [Finset.sum_eq_zero, zero_mul]
    intro j _
    have : (j : ℕ) + r ≠ ρ := fun h' => hρ ⟨by omega, by have := j.isLt; omega⟩
    simp [this]

/-- Lower bound for the twisted numerator: `L_ρ^{N - ⌊s/q^{ρ-r}⌋}` divides it. -/
theorem dvd_twist_hyperNum (N s r ρ : ℕ) (hr : r ≤ ρ) (hρ : ρ ≤ r + N) :
    Lfac (F := F) ρ ^ (N - s / q F ^ (ρ - r)) ∣ twist (F := F) r (hyperNum N s) := by
  rw [twist_hyperNum]
  apply Finset.dvd_sum
  intro m hm
  have hmj : m ⟨ρ - r, by omega⟩ * q F ^ (ρ - r) ≤ s := by
    have hsum := (Finset.mem_filter.mp hm).2
    rw [← hsum]
    exact Finset.single_le_sum (f := fun j : Fin (N + 1) => m j * q F ^ (j : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hle : m ⟨ρ - r, by omega⟩ ≤ s / q F ^ (ρ - r) :=
    (Nat.le_div_iff_mul_le (pow_pos Fintype.card_pos _)).mpr hmj
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨ρ - r, by omega⟩))
  simp only [show ρ - r + r = ρ by omega]
  exact pow_dvd_pow _ (by omega)

/-- The twisted numerator at its own point vanishes to order exactly `N - s`. -/
theorem hasOrd_twist_hyperNum_self (N s ρ : ℕ) (hs : s ≤ N) :
    HasOrd (Tpow F ρ) (N - s) (twist (F := F) ρ (hyperNum N s)) := by
  classical
  rw [twist_hyperNum]
  set mstar : Fin (N + 1) → ℕ := fun j => if (j : ℕ) = 0 then s else 0
  have hmstar : mstar ∈ hyperExps (F := F) N s := by
    simp only [hyperExps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun j => by simp only [mstar]; split_ifs <;> omega, ?_⟩
    rw [Finset.sum_eq_single (0 : Fin (N + 1))]
    · simp [mstar]
    · intro j _ hj
      simp [mstar, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- each term is `L_ρ^{N - s} * u_m`
  have hm0 : ∀ m ∈ hyperExps (F := F) N s, m 0 ≤ s := by
    intro m hm
    have hsum := (Finset.mem_filter.mp hm).2
    rw [← hsum]
    calc m 0 = m 0 * q F ^ ((0 : Fin (N + 1)) : ℕ) := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun j : Fin (N + 1) => m j * q F ^ (j : ℕ))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  let u : (Fin (N + 1) → ℕ) → Polynomial (A F) := fun m =>
    Lfac (F := F) ρ ^ (s - m 0) * ∏ j : Fin N, Lfac (F := F) ((j.succ : ℕ) + ρ) ^ (N - m j.succ)
  have hterm : ∀ m ∈ hyperExps (F := F) N s,
      ∏ j : Fin (N + 1), Lfac (F := F) ((j : ℕ) + ρ) ^ (N - m j) =
        (X - C (Tpow F ρ)) ^ (N - s) * u m := by
    intro m hm
    have h0 := hm0 m hm
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, zero_add, u]
    rw [show N - m 0 = (N - s) + (s - m 0) by omega, pow_add, Lfac]
    ring
  refine ⟨∑ m ∈ hyperExps (F := F) N s, u m, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  · rw [eval_finsetSum, Finset.sum_eq_single mstar]
    · simp only [u, mstar, Fin.val_zero, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, eval_prod,
        eval_pow, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_zero]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (eval_Lfac_ne_zero (by omega))
    · intro m hm hne
      have hlt : m 0 < s := by
        rcases lt_or_eq_of_le (hm0 m hm) with h | h
        · exact h
        · exfalso
          apply hne
          funext j
          by_cases hj : (j : ℕ) = 0
          · have : j = 0 := Fin.ext hj
            subst this; simp [mstar, h]
          · simp only [mstar, hj, ↓reduceIte]
            have hsum := (Finset.mem_filter.mp hm).2
            rw [Fin.sum_univ_succ] at hsum
            simp only [Fin.val_zero, pow_zero, mul_one] at hsum
            have hrest : ∑ i : Fin N, m i.succ * q F ^ (i.succ : ℕ) = 0 := by omega
            obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (fun h' : j = 0 => hj (by rw [h']; rfl))
            have := (Finset.sum_eq_zero_iff.mp hrest) i (Finset.mem_univ _)
            have hq : q F ^ ((i.succ : Fin (N + 1)) : ℕ) ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
            exact (mul_eq_zero.mp this).resolve_right hq
      simp only [u, eval_mul, eval_pow]
      rw [Lfac, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega), zero_mul]
    · intro h; exact absurd hmstar h

omit [Fintype F] in
theorem HasOrd.dvd {a : A F} {e : ℕ} {p : Polynomial (A F)} (h : HasOrd a e p) :
    (X - C a) ^ e ∣ p := by
  obtain ⟨u, rfl, -⟩ := h
  exact dvd_mul_right _ _

theorem hyperNum_zero (N : ℕ) : hyperNum (F := F) N 0 = hyperDen N := by
  classical
  have h : hyperExps (F := F) N 0 = {fun _ => 0} := by
    ext m
    simp only [hyperExps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨-, hm⟩
      funext j
      have := (Finset.sum_eq_zero_iff.mp hm) j (Finset.mem_univ _)
      exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ Fintype.card_ne_zero)
    · rintro rfl
      exact ⟨fun _ => by simp, by simp⟩
  simp [hyperNum, hyperDen, h]

/-- **[P, Lemma 6.6]**, in polynomial form with the common denominators cleared. -/
theorem lemma66 (N : ℕ) (S : Finset (ℕ × ℕ)) (hS : ∀ x ∈ S, x.1 ≤ N) (d : ℕ × ℕ → A F)
    (h : ∑ x ∈ S, C (d x) * K F x.2 * twist (F := F) x.2 (hyperNum N x.1) *
      ∏ r' ∈ (S.image Prod.snd).erase x.2, twist (F := F) r' (hyperDen N) = 0) :
    ∀ x ∈ S, d x = 0 := by
  classical
  set Rs := S.image Prod.snd
  set term : ℕ × ℕ → Polynomial (A F) := fun x => C (d x) * K F x.2 *
    twist (F := F) x.2 (hyperNum N x.1) * ∏ r' ∈ Rs.erase x.2, twist (F := F) r' (hyperDen N)
  by_contra hne
  push Not at hne
  set S' := S.filter (fun x => d x ≠ 0)
  have hS' : S'.Nonempty := by
    obtain ⟨x, hx, hd⟩ := hne
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hd⟩⟩
  obtain ⟨xs, hxsS', hxsmax⟩ := S'.exists_max_image Prod.fst hS'
  obtain ⟨hxsS, hdxs⟩ := Finset.mem_filter.mp hxsS'
  set sst := xs.1
  set ρ := xs.2
  have hsN : sst ≤ N := hS xs hxsS
  have hmax : ∀ x ∈ S, d x ≠ 0 → x.1 ≤ sst := fun x hx hdx =>
    hxsmax x (Finset.mem_filter.mpr ⟨hx, hdx⟩)
  have hρR : ρ ∈ Rs := Finset.mem_image_of_mem _ hxsS
  rcases Nat.eq_zero_or_pos sst with hs0 | hs0
  · -- all terms have `s = 0`: the relation is `(∏ Q^{(r')}) ∑ d_x K_{r_x} = 0`
    set PP := ∏ r' ∈ Rs, twist (F := F) r' (hyperDen N)
    have hPP : PP ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun r' _ => ?_
      rw [twist_hyperDen]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (X_sub_C_ne_zero _)
    have hterm : ∀ x ∈ S, term x = C (d x) * K F x.2 * PP := by
      intro x hx
      by_cases hdx : d x = 0
      · simp [term, hdx]
      · have hx0 : x.1 = 0 := by have := hmax x hx hdx; omega
        simp only [term, PP, hx0, hyperNum_zero]
        rw [mul_assoc (C (d x) * K F x.2), Finset.mul_prod_erase Rs
          (fun r' => twist (F := F) r' (hyperDen N)) (Finset.mem_image_of_mem Prod.snd hx)]
    have hsum : (∑ x ∈ S, C (d x) * K F x.2) * PP = 0 := by
      rw [Finset.sum_mul, ← h]
      exact Finset.sum_congr rfl fun x hx => (hterm x hx).symm
    have hsum' := (mul_eq_zero.mp hsum).resolve_right hPP
    have hfib : ∑ r ∈ Rs, C (∑ x ∈ S.filter (fun x => x.2 = r), d x) * K F r = 0 := by
      rw [← hsum', ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
        (fun x hx => Finset.mem_image_of_mem _ hx)]
      apply Finset.sum_congr rfl
      intro r _
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    have := eq_zero_of_sum_K _ _ hfib ρ hρR
    rw [Finset.sum_eq_single xs] at this
    · exact hdxs this
    · intro x hx hxne
      obtain ⟨hxS, hxr⟩ := Finset.mem_filter.mp hx
      by_contra hdx
      have hx0 : x.1 = 0 := by have := hmax x hxS hdx; omega
      exact hxne (Prod.ext (by rw [hx0]; exact hs0.symm) hxr)
    · intro h'; exact absurd (Finset.mem_filter.mpr ⟨hxsS, (rfl : xs.2 = ρ)⟩) h'
  · -- `s* ≥ 1`: orders of vanishing at `θ^{q^ρ}`
    set a := Tpow F ρ
    set ord : ℕ → ℕ := fun r' => if r' ≤ ρ ∧ ρ ≤ r' + N then N else 0
    set Base := ∑ r' ∈ Rs, ord r'
    have hBase : ∀ r ∈ Rs, Base = ord r + ∑ r' ∈ Rs.erase r, ord r' := fun r hr =>
      (Finset.add_sum_erase _ _ hr).symm
    have hprod : ∀ r, HasOrd a (∑ r' ∈ Rs.erase r, ord r')
        (∏ r' ∈ Rs.erase r, twist (F := F) r' (hyperDen N)) := fun r =>
      HasOrd.prod _ fun r' _ => hasOrd_twist_hyperDen N r' ρ
    -- the selected term
    have hsel : HasOrd a (Base - sst) (term xs) := by
      have h1 := ((HasOrd.of_eval_ne_zero (a := a) (p := C (d xs)) (by rw [eval_C]; exact hdxs)).mul
        (hasOrd_K_of_le (F := F) (r := ρ) (ρ := ρ) le_rfl)).mul
        (hasOrd_twist_hyperNum_self (F := F) N sst ρ hsN) |>.mul (hprod ρ)
      have hord : ord ρ = N := by simp [ord]
      convert h1 using 1
      rw [hBase ρ hρR, hord]
      omega
    have hBN : N ≤ Base := by
      rw [hBase ρ hρR]
      have : ord ρ = N := by simp [ord]
      omega
    -- every other term vanishes to higher order
    have hoth : ∀ x ∈ S.erase xs, (X - C a) ^ (Base - sst + 1) ∣ term x := by
      intro x hx
      obtain ⟨hxne, hxS⟩ := Finset.mem_erase.mp hx
      by_cases hdx : d x = 0
      · simp [term, hdx]
      have hsx : x.1 ≤ sst := hmax x hxS hdx
      have hxR : x.2 ∈ Rs := Finset.mem_image_of_mem _ hxS
      have hP := (hprod x.2).dvd
      have hB := hBase x.2 hxR
      have hfac : ∀ e₁ e₂ : ℕ, (X - C a) ^ e₁ ∣ K F x.2 →
          (X - C a) ^ e₂ ∣ twist (F := F) x.2 (hyperNum N x.1) →
          Base - sst + 1 ≤ e₁ + e₂ + ∑ r' ∈ Rs.erase x.2, ord r' →
          (X - C a) ^ (Base - sst + 1) ∣ term x := by
        intro e₁ e₂ h₁ h₂ hle
        refine dvd_trans (pow_dvd_pow _ hle) ?_
        rw [pow_add, pow_add]
        exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) h₂) hP
      by_cases hr : x.2 = ρ
      · -- same column: `s < s*`
        have hslt : x.1 < sst := by
          rcases lt_or_eq_of_le hsx with h' | h'
          · exact h'
          · exact absurd (Prod.ext h' hr) hxne
        have hN := (hasOrd_twist_hyperNum_self (F := F) N x.1 ρ ((hS x hxS))).dvd
        have hord : ord x.2 = N := by rw [hr]; simp [ord]
        have hxN := hS x hxS
        refine hfac 0 (N - x.1) (by simp) (by rw [hr]; exact hN) ?_
        rw [hB, hord]
        omega
      · rcases lt_or_gt_of_ne hr with hlt | hgt
        · by_cases hwin : ρ ≤ x.2 + N
          · have hN := dvd_twist_hyperNum (F := F) N x.1 x.2 ρ hlt.le hwin
            have hord : ord x.2 = N := by simp [ord, hlt.le, hwin]
            have hdiv : x.1 / q F ^ (ρ - x.2) ≤ sst - 1 := by
              have hq2 : 2 ≤ q F ^ (ρ - x.2) :=
                le_trans Fintype.one_lt_card (Nat.le_self_pow (by omega) _)
              have : x.1 / q F ^ (ρ - x.2) ≤ x.1 / 2 := Nat.div_le_div_left hq2 (by omega)
              omega
            exact hfac 0 (N - x.1 / q F ^ (ρ - x.2)) (by simp) hN (by rw [hB, hord]; omega)
          · have hord : ord x.2 = 0 := by simp [ord]; omega
            exact hfac 0 0 (by simp) (by simp) (by rw [hB, hord]; omega)
        · have hK : (X - C a) ^ 1 ∣ K F x.2 := by
            rw [pow_one]; exact Lfac_dvd_K_of_lt hgt
          have hord : ord x.2 = 0 := by simp [ord]; omega
          exact hfac 1 0 hK (by simp) (by rw [hB, hord]; omega)
    -- contradiction
    have hsplit := Finset.add_sum_erase S term hxsS
    rw [show (∑ x ∈ S, term x) = 0 from h] at hsplit
    have hdvd : (X - C a) ^ (Base - sst + 1) ∣ term xs := by
      have : term xs = -∑ x ∈ S.erase xs, term x := by linear_combination hsplit
      rw [this]
      exact (Finset.dvd_sum hoth).neg_right
    exact hsel.not_dvd hdvd

end

end Carlitz
