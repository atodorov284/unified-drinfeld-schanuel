module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Expansion

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The weight set `Γ_g` and supports of error products (E5, [P, (3.8)])

`lev k` is the set of sums of exactly `k` powers `q^j`, `1 ≤ j ≤ g`; `Γ_g = ⋃_{1 ≤ k ≤ D} lev k`
(`wts`). Products of polynomials in `S` supported in levels `k₁`, `k₂` are supported in level
`k₁ + k₂`, and the early-error polynomials are supported in level `1`. Hence every polynomial
of degree between `1` and `D` in the early errors is supported in `Γ_g`
(`suppIn_eval₂_errPoly`), and `|Γ_g| ≤ D (g + 1)^D` (`card_wts_le`).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- Sums of exactly `k` powers `q^j` with `1 ≤ j ≤ g`. -/
def lev (F : Type*) [Fintype F] (g k : ℕ) : Finset ℕ :=
  (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 g).image fun j => ∑ i, q F ^ j i

/-- The weight set `Γ_g` of [P, (3.8)]. -/
def wts (F : Type*) [Fintype F] (D g : ℕ) : Finset ℕ := (Finset.Icc 1 D).biUnion (lev F g)

omit [Field F] in
theorem lev_zero (g : ℕ) : lev F g 0 = {0} := by
  ext W
  simp [lev]

omit [Field F] in
theorem add_mem_lev {g k₁ k₂ a b : ℕ} (ha : a ∈ lev F g k₁) (hb : b ∈ lev F g k₂) :
    a + b ∈ lev F g (k₁ + k₂) := by
  simp only [lev, Finset.mem_image, Fintype.mem_piFinset] at ha hb ⊢
  obtain ⟨j₁, hj₁, rfl⟩ := ha
  obtain ⟨j₂, hj₂, rfl⟩ := hb
  refine ⟨Fin.append j₁ j₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hj₁ i
    · simpa using hj₂ i
  · rw [Fin.sum_univ_add]
    simp

omit [Field F] in
theorem card_lev_le (g k : ℕ) : (lev F g k).card ≤ g ^ k := by
  refine Finset.card_image_le.trans ?_
  simp

omit [Field F] in
theorem card_wts_le (D g : ℕ) : (wts F D g).card ≤ D * (g + 1) ^ D := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ k ∈ Finset.Icc 1 D, (lev F g k).card
      ≤ ∑ _k ∈ Finset.Icc 1 D, (g + 1) ^ D := by
        apply Finset.sum_le_sum
        intro k hk
        have hkD := (Finset.mem_Icc.mp hk).2
        exact (card_lev_le g k).trans ((Nat.pow_le_pow_left (Nat.le_succ g) k).trans
          (Nat.pow_le_pow_right (Nat.succ_pos g) hkD))
    _ = D * (g + 1) ^ D := by simp

theorem zero_notMem_wts (D g : ℕ) : 0 ∉ wts F D g := by
  simp only [wts, lev, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Fintype.mem_piFinset, not_exists, not_and]
  intro k hk j _ hsum
  have hk0 : 0 < k := hk.1
  have : 0 < ∑ i, q F ^ j i :=
    Finset.sum_pos (fun i _ => pow_pos Fintype.card_pos _)
      ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
  omega

theorem le_of_mem_lev {g k W : ℕ} (h : W ∈ lev F g k) : W ≤ k * q F ^ g := by
  simp only [lev, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc] at h
  obtain ⟨j, hj, rfl⟩ := h
  calc ∑ i, q F ^ j i ≤ ∑ _i : Fin k, q F ^ g :=
        Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right Fintype.card_pos (hj i).2
    _ = k * q F ^ g := by simp

theorem le_of_mem_wts {D g W : ℕ} (h : W ∈ wts F D g) : W ≤ D * q F ^ g := by
  simp only [wts, Finset.mem_biUnion, Finset.mem_Icc] at h
  obtain ⟨k, hk, hW⟩ := h
  exact (le_of_mem_lev hW).trans (Nat.mul_le_mul_right _ hk.2)

/-! ### Supports -/

/-- All nonzero coefficients of `p` lie in `s`. -/
def SuppIn (s : Finset ℕ) (p : Polynomial (KInf F)) : Prop := ∀ W, p.coeff W ≠ 0 → W ∈ s

omit [Fintype F] in
theorem SuppIn.mono {s s' : Finset ℕ} {p : Polynomial (KInf F)} (h : SuppIn s p) (hs : s ⊆ s') :
    SuppIn s' p := fun W hW => hs (h W hW)

theorem SuppIn.mul_lev {g k₁ k₂ : ℕ} {p p' : Polynomial (KInf F)} (h : SuppIn (lev F g k₁) p)
    (h' : SuppIn (lev F g k₂) p') : SuppIn (lev F g (k₁ + k₂)) (p * p') := by
  intro W hW
  rw [coeff_mul] at hW
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]
  exact add_mem_lev (h _ (left_ne_zero_of_mul hne)) (h' _ (right_ne_zero_of_mul hne))

omit [Fintype F] in
theorem SuppIn.C_mul {s : Finset ℕ} {p : Polynomial (KInf F)} (h : SuppIn s p) (c : KInf F) :
    SuppIn s (Polynomial.C c * p) := by
  intro W hW
  rw [coeff_C_mul] at hW
  exact h W (right_ne_zero_of_mul hW)

omit [Fintype F] in
theorem SuppIn.sum {ι : Type*} (t : Finset ι) {s : Finset ℕ} {p : ι → Polynomial (KInf F)}
    (h : ∀ i ∈ t, SuppIn s (p i)) : SuppIn s (∑ i ∈ t, p i) := by
  intro W hW
  rw [finsetSum_coeff] at hW
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
  exact h i hi W hne

theorem suppIn_one (g : ℕ) : SuppIn (lev F g 0) (1 : Polynomial (KInf F)) := by
  intro W hW
  rw [lev_zero, Finset.mem_singleton]
  by_contra h
  exact hW (by simp [coeff_one, h])

theorem SuppIn.pow {g k : ℕ} {p : Polynomial (KInf F)} (h : SuppIn (lev F g k) p) (e : ℕ) :
    SuppIn (lev F g (e * k)) (p ^ e) := by
  induction e with
  | zero => simpa using suppIn_one (F := F) g
  | succ e ih =>
    rw [pow_succ, show (e + 1) * k = e * k + k by ring]
    exact ih.mul_lev h

theorem SuppIn.prod {ι : Type*} (t : Finset ι) {g : ℕ} {k : ι → ℕ} {p : ι → Polynomial (KInf F)}
    (h : ∀ i ∈ t, SuppIn (lev F g (k i)) (p i)) :
    SuppIn (lev F g (∑ i ∈ t, k i)) (∏ i ∈ t, p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using suppIn_one (F := F) g
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).mul_lev
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The early-error polynomials are supported in level `1`. -/
theorem suppIn_errPoly (N Q : Polynomial (A F)) (n g r : ℕ) :
    SuppIn (lev F g 1) (errPoly N Q n g r) := by
  rw [errPoly]
  apply SuppIn.sum
  intro j hj
  apply SuppIn.C_mul
  intro W hW
  rw [coeff_X_pow] at hW
  have hWj : W = q F ^ j := by
    by_contra h
    exact hW (by simp [h])
  simp only [lev, Finset.mem_image, Fintype.mem_piFinset]
  exact ⟨fun _ => j, fun _ => hj, by simp [hWj]⟩

/-- A polynomial without constant term and of total degree `≤ D` in the early errors is
supported in `Γ_g`. -/
theorem suppIn_eval₂_errPoly {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F))
    (n g r D : ℕ) (P : MvPolynomial (Fin t) (A F)) (hP : P.totalDegree ≤ D)
    (h0 : MvPolynomial.constantCoeff P = 0) :
    SuppIn (wts F D g) (MvPolynomial.eval₂ (twistCoeff r) (fun i => errPoly (N i) Q n g r) P) := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply SuppIn.sum
  intro m hm
  rw [twistCoeff_apply]
  apply SuppIn.C_mul
  have hprod := SuppIn.prod m.support (k := fun i => m i * 1)
    (fun i _ => (suppIn_errPoly (N i) Q n g r).pow (m i))
  refine hprod.mono ?_
  have hdeg : ∑ i ∈ m.support, m i * 1 = m.sum (fun _ e => e) := by
    simp [Finsupp.sum]
  rw [hdeg]
  intro W hW
  simp only [wts, Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨_, ⟨?_, (MvPolynomial.le_totalDegree hm).trans hP⟩, hW⟩
  -- `m ≠ 0`, since `P` has no constant term
  by_contra hlt
  push Not at hlt
  have hm0 : m = 0 := by
    ext i
    have : m i ≤ m.sum (fun _ e => e) := Finsupp.le_degree i m
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  rw [MvPolynomial.mem_support_iff, hm0, ← MvPolynomial.constantCoeff_eq, h0] at hm
  exact hm rfl

end

end Carlitz
