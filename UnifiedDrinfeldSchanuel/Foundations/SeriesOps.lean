module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Shared series operations (tasks F4a, F4b, F4c)

Manuscript lines 152–168. Shared infrastructure for all layers:
* `hasseT a`: the Hasse derivative `𝒟_t^{[a]}` on `R⟦t⟧`, `coeff b (𝒟^{[a]} f) = binom(b+a,a) coeff (b+a) f`
  (this is the convention of `Family.funCol`).
* `TruncRing R N = R[ε]/(ε^{N+1})` and the truncated Taylor map `taylorJ N : R⟦t⟧ → R⟦t⟧[ε]/(ε^{N+1})`.
* `coeffFrob p n`: coefficient Frobenius `σ_B`, `B = p^n`, on `R⟦t⟧` and on Laurent series.
* `discNorm ρ f`: the norm `‖f‖_ρ = sup ‖c_i‖ ρ^i`; `IsDisc ρ f`: `f ∈ 𝒜_ρ` (coefficients
  `‖c_i‖ρ^i → 0`, Mathlib's `PowerSeries.IsRestricted`).

Definitions are frozen (owner). Lemmas: F4a (disc norms), F4b (Hasse/Taylor), F4c (Frobenius).
-/

namespace DenisAxSchanuel

open PowerSeries Polynomial

section Hasse

variable {R : Type*} [CommRing R]

/-- The Hasse derivative `𝒟_t^{[a]}` on power series. -/
noncomputable def hasseT (a : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun b => ((b + a).choose a : R) * PowerSeries.coeff (b + a) f

@[simp] theorem coeff_hasseT (a b : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff b (hasseT a f) = ((b + a).choose a : R) * PowerSeries.coeff (b + a) f := by
  simp [hasseT]

/-- `R[ε]/(ε^{N+1})`. -/
abbrev TruncRing (R : Type*) [CommRing R] (N : ℕ) :=
  Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ (N + 1)}

/-- The truncated Taylor map `J_N(f) = ∑_{a ≤ N} 𝒟^{[a]} f · ε^a`. -/
noncomputable def taylorJFun (N : ℕ) (f : PowerSeries R) : TruncRing (PowerSeries R) N :=
  Ideal.Quotient.mk _ (∑ a ∈ Finset.range (N + 1), Polynomial.C (hasseT a f) * Polynomial.X ^ a)

/-- F4b helper: `hasseT a` is additive. -/
private lemma hasseT_add (a : ℕ) (f g : PowerSeries R) :
    hasseT a (f + g) = hasseT a f + hasseT a g := by
  ext b
  simp [mul_add]

/-- F4b helper: `hasseT 0` is the identity. -/
private lemma hasseT_zero (f : PowerSeries R) : hasseT 0 f = f := by
  ext b
  simp

/-- F4b helper: `hasseT a 1 = 0` for `a ≥ 1`. -/
private lemma hasseT_one_of_pos {a : ℕ} (ha : 0 < a) : hasseT a (1 : PowerSeries R) = 0 := by
  ext b
  rw [coeff_hasseT, PowerSeries.coeff_one, if_neg (by omega), mul_zero, map_zero]

/-- F4b-3. Hasse derivatives of a product (Leibniz), coefficientwise form. -/
theorem hasseT_mul (a : ℕ) (f g : PowerSeries R) :
    hasseT a (f * g) = ∑ i ∈ Finset.range (a + 1), hasseT i f * hasseT (a - i) g := by
  ext b
  rw [coeff_hasseT, PowerSeries.coeff_mul, map_sum, Finset.mul_sum]
  -- Expand RHS into a double sum over `i ∈ range (a+1)` and `p ∈ antidiagonal b`.
  have hRHS : ∑ i ∈ Finset.range (a + 1),
      PowerSeries.coeff b (hasseT i f * hasseT (a - i) g) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (b + a),
        (∑ i ∈ Finset.range (a + 1),
          ((p.1.choose i * p.2.choose (a - i) : ℕ) : R)) *
          (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) := by
    simp_rw [PowerSeries.coeff_mul, coeff_hasseT]
    rw [Finset.sum_comm]
    -- Reindex both sides as sums over `((i, u), (j, v))` with `i + j = a`, `u + v = b`.
    have hL : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal b,
        ∑ i ∈ Finset.range (a + 1),
          ((q.1 + i).choose i : R) * PowerSeries.coeff (q.1 + i) f *
            (((q.2 + (a - i)).choose (a - i) : R) * PowerSeries.coeff (q.2 + (a - i)) g) =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (b + a)) ×ˢ (Finset.range (a + 1)),
          if x.2 ≤ x.1.1 ∧ a - x.2 ≤ x.1.2 then
            ((x.1.1.choose x.2 : R) * (x.1.2.choose (a - x.2) : R)) *
              (PowerSeries.coeff x.1.1 f * PowerSeries.coeff x.1.2 g)
          else 0 := by
      rw [← Finset.sum_product', ← Finset.sum_filter]
      refine Finset.sum_bij'
        (fun x _ => ((x.1.1 + x.2, x.1.2 + (a - x.2)), x.2))
        (fun y _ => ((y.1.1 - y.2, y.1.2 - (a - y.2)), y.2))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_range] at hx ⊢
        exact ⟨⟨by omega, hx.2⟩, by omega, by omega⟩
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_range] at hy ⊢
        exact ⟨by omega, hy.1.2⟩
      · intro x hx
        simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_range] at hx
        ext <;> dsimp <;> omega
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_range] at hy
        ext <;> dsimp <;> omega
      · intro x _
        ring
    rw [hL, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hcond : i ≤ p.1 ∧ a - i ≤ p.2
    · rw [if_pos hcond]; push_cast; ring
    · rw [if_neg hcond]
      rcases not_and_or.mp hcond with h1 | h2
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp h1)]; simp
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp h2)]; simp
  rw [hRHS]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = b + a := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hvand : ∑ i ∈ Finset.range (a + 1), p.1.choose i * p.2.choose (a - i) =
      (b + a).choose a := by
    rw [← hsum, Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.1.choose i * p.2.choose j)]
  rw [← Nat.cast_sum, hvand]

/-- F4b-1. Leibniz rule: `J_N` is multiplicative. -/
theorem taylorJFun_mul (N : ℕ) (f g : PowerSeries R) :
    taylorJFun N (f * g) = taylorJFun N f * taylorJFun N g := by
  unfold taylorJFun
  rw [← map_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let q := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (PowerSeries R)) ^ (N + 1)})
  change q _ = q _
  have hX_zero : ∀ k : ℕ, N < k →
      q (Polynomial.X ^ k) = 0 := by
    intro k hk
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow _ (Nat.succ_le_of_lt hk)
  rw [map_sum]
  simp_rw [map_sum]
  have hterm : ∀ i j : ℕ,
      q (Polynomial.C (hasseT i f) * Polynomial.X ^ i *
        (Polynomial.C (hasseT j g) * Polynomial.X ^ j)) =
      q (Polynomial.C (hasseT i f * hasseT j g) * Polynomial.X ^ (i + j)) := by
    intro i j
    congr 1
    rw [mul_mul_mul_comm, ← map_mul, ← pow_add]
  simp_rw [hterm]
  have hsplit : ∀ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N + 1),
        q (Polynomial.C (hasseT i f * hasseT j g) * Polynomial.X ^ (i + j)) =
      ∑ j ∈ Finset.range (N + 1 - i),
        q (Polynomial.C (hasseT i f * hasseT j g) * Polynomial.X ^ (i + j)) := by
    intro i hi
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
    intro j hj hj_not
    simp only [Finset.mem_range] at hj hj_not
    rw [map_mul, hX_zero (i + j) (by omega)]
    rw [show (0 : TruncRing (PowerSeries R) N) = q 0 from (map_zero q).symm,
      ← map_mul, mul_zero, map_zero]
  rw [Finset.sum_congr rfl hsplit]
  have hreindex : ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N + 1 - i),
        q (Polynomial.C (hasseT i f * hasseT j g) * Polynomial.X ^ (i + j)) =
      ∑ a ∈ Finset.range (N + 1),
        ∑ i ∈ Finset.range (a + 1),
          q (Polynomial.C (hasseT i f * hasseT (a - i) g) * Polynomial.X ^ a) := by
    have hL : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i),
        q (Polynomial.C (hasseT i f * hasseT j g) * Polynomial.X ^ (i + j)) =
      ∑ p ∈ (Finset.range (N + 1)).sigma (fun i => Finset.range (N + 1 - i)),
        q (Polynomial.C (hasseT p.1 f * hasseT p.2 g) * Polynomial.X ^ (p.1 + p.2)) := by
      rw [Finset.sum_sigma]
    have hR : ∑ a ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (a + 1),
        q (Polynomial.C (hasseT i f * hasseT (a - i) g) * Polynomial.X ^ a) =
      ∑ p ∈ (Finset.range (N + 1)).sigma (fun a => Finset.range (a + 1)),
        q (Polynomial.C (hasseT p.2 f * hasseT (p.1 - p.2) g) * Polynomial.X ^ p.1) := by
      rw [Finset.sum_sigma]
    rw [hL, hR]
    refine Finset.sum_bij'
      (fun p _ => ⟨p.1 + p.2, p.1⟩)
      (fun p _ => ⟨p.2, p.1 - p.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      cases p with | mk p1 p2 =>
        exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      cases p with | mk p1 p2 =>
        dsimp at hp
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · intro p hp
      cases p; simp
  rw [hreindex]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hasseT_mul, map_sum, Finset.sum_mul, map_sum]

/-- F4b-2. `J_N` is additive and unital. -/
theorem taylorJFun_add (N : ℕ) (f g : PowerSeries R) :
    taylorJFun N (f + g) = taylorJFun N f + taylorJFun N g := by
  unfold taylorJFun
  rw [← map_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hasseT_add, map_add, add_mul]

theorem taylorJFun_one (N : ℕ) : taylorJFun N (1 : PowerSeries R) = 1 := by
  unfold taylorJFun
  have hsum : ∑ a ∈ Finset.range (N + 1),
      Polynomial.C (hasseT a (1 : PowerSeries R)) * Polynomial.X ^ a = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [hasseT_zero]
    · intro a _ ha
      simp [hasseT_one_of_pos (Nat.pos_of_ne_zero ha)]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h
  rw [hsum, map_one]

/-- The truncated Taylor map as a ring homomorphism. -/
noncomputable def taylorJ (N : ℕ) : PowerSeries R →+* TruncRing (PowerSeries R) N where
  toFun := taylorJFun N
  map_one' := taylorJFun_one N
  map_mul' := taylorJFun_mul N
  map_zero' := by
    have h0 : ∀ a, hasseT a (0 : PowerSeries R) = 0 := fun a => by ext; simp
    simp [taylorJFun, h0]
  map_add' := taylorJFun_add N

/-- F4b-4. Composition: `𝒟^{[a]} ∘ 𝒟^{[b]} = binom(a+b,a) 𝒟^{[a+b]}`. -/
theorem hasseT_hasseT (a b : ℕ) (f : PowerSeries R) :
    hasseT a (hasseT b f) = ((a + b).choose a : R) • hasseT (a + b) f := by
  ext c
  simp only [coeff_hasseT, PowerSeries.coeff_smul, smul_eq_mul]
  have h1 : (c + a + b).choose b * (c + a).choose a =
      (c + a + b).choose (a + b) * (a + b).choose a := by
    have hA : (c + a + b).choose (a + b) * (a + b).choose a =
        (c + a + b).choose a * (c + a + b - a).choose (a + b - a) :=
      Nat.choose_mul (n := c + a + b) (k := a + b) (s := a) (by omega)
    have hB : (c + a + b).choose (c + a) * (c + a).choose a =
        (c + a + b).choose a * (c + a + b - a).choose (c + a - a) :=
      Nat.choose_mul (n := c + a + b) (k := c + a) (s := a) (by omega)
    have hsym1 : (c + a + b).choose (c + a) = (c + a + b).choose b := by
      rw [← Nat.choose_symm (by omega : c + a ≤ c + a + b)]
      congr 1; omega
    have hsym2 : (c + a + b - a).choose (a + b - a) = (c + a + b - a).choose (c + a - a) := by
      have heq1 : c + a + b - a = c + b := by omega
      have heq2 : a + b - a = b := by omega
      have heq3 : c + a - a = c := by omega
      rw [heq1, heq2, heq3, ← Nat.choose_symm (by omega : b ≤ c + b)]
      congr 1; omega
    rw [hsym1] at hB
    rw [hsym2] at hA
    linarith
  have hcast : (((c + a).choose a : ℕ) : R) * (((c + a + b).choose b : ℕ) : R) =
      (((a + b).choose a : ℕ) : R) * (((c + (a + b)).choose (a + b) : ℕ) : R) := by
    have : (c + a).choose a * (c + a + b).choose b =
        (a + b).choose a * (c + (a + b)).choose (a + b) := by
      rw [show c + (a + b) = c + a + b by omega]
      linarith
    rw [← Nat.cast_mul, ← Nat.cast_mul, this]
  calc ((c + a).choose a : R) * (((c + a + b).choose b : R) * PowerSeries.coeff (c + a + b) f)
      = (((c + a).choose a : R) * ((c + a + b).choose b : R)) * PowerSeries.coeff (c + a + b) f :=
        by ring
    _ = (((a + b).choose a : R) * ((c + (a + b)).choose (a + b) : R)) *
          PowerSeries.coeff (c + a + b) f := by rw [hcast]
    _ = ((a + b).choose a : R) * (((c + (a + b)).choose (a + b) : R) *
          PowerSeries.coeff (c + (a + b)) f) := by
        rw [show c + a + b = c + (a + b) by omega]; ring

end Hasse

section Frobenius

variable {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]

/-- The coefficient Frobenius `σ_B`, `B = p^n`, on power series. -/
noncomputable def coeffFrob (n : ℕ) : PowerSeries R →+* PowerSeries R :=
  PowerSeries.map (iterateFrobenius R p n)

@[simp] theorem coeff_coeffFrob (n b : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff b (coeffFrob p n f) = PowerSeries.coeff b f ^ p ^ n := by
  simp [coeffFrob, iterateFrobenius_def]

/-- F4c-1. `σ_B` commutes with Hasse derivatives (binomial coefficients lie in `𝔽_p`). -/
theorem coeffFrob_hasseT (n a : ℕ) (f : PowerSeries R) :
    coeffFrob p n (hasseT a f) = hasseT a (coeffFrob p n f) := by
  ext b
  simp only [coeff_coeffFrob, coeff_hasseT, ← iterateFrobenius_def]
  rw [map_mul, map_natCast]

/-- The coefficient Frobenius on Laurent series, as a function (coefficientwise `x ↦ x^{p^n}`). -/
noncomputable def coeffFrobLaurentFun (n : ℕ) (f : LaurentSeries R) : LaurentSeries R :=
  f.map (iterateFrobenius R p n)

/-- F4c-3. The Laurent coefficient Frobenius is multiplicative and additive. -/
theorem coeffFrobLaurentFun_mul (n : ℕ) (f g : LaurentSeries R) :
    coeffFrobLaurentFun p n (f * g) = coeffFrobLaurentFun p n f * coeffFrobLaurentFun p n g :=
  HahnSeries.map_mul (iterateFrobenius R p n).toNonUnitalRingHom

theorem coeffFrobLaurentFun_add (n : ℕ) (f g : LaurentSeries R) :
    coeffFrobLaurentFun p n (f + g) = coeffFrobLaurentFun p n f + coeffFrobLaurentFun p n g := by
  ext k
  change (iterateFrobenius R p n) ((f + g).coeff k) =
    (iterateFrobenius R p n) (f.coeff k) + (iterateFrobenius R p n) (g.coeff k)
  rw [HahnSeries.coeff_add, map_add]

theorem coeffFrobLaurentFun_one (n : ℕ) : coeffFrobLaurentFun p n (1 : LaurentSeries R) = 1 := by
  ext k
  change (iterateFrobenius R p n) ((1 : LaurentSeries R).coeff k) = (1 : LaurentSeries R).coeff k
  by_cases hk : k = 0
  · subst hk; simp [HahnSeries.coeff_one]
  · simp [HahnSeries.coeff_one, hk]

/-- The coefficient Frobenius on Laurent series. -/
noncomputable def coeffFrobLaurent (n : ℕ) : LaurentSeries R →+* LaurentSeries R where
  toFun := coeffFrobLaurentFun p n
  map_one' := coeffFrobLaurentFun_one p n
  map_mul' := coeffFrobLaurentFun_mul p n
  map_zero' := by ext; simp [coeffFrobLaurentFun]
  map_add' := coeffFrobLaurentFun_add p n

/-- F4c-4. `σ_B` commutes with the inclusion `R⟦t⟧ → R((t))`. -/
theorem coeffFrobLaurent_ofPowerSeries (n : ℕ) (f : PowerSeries R) :
    coeffFrobLaurent p n (HahnSeries.ofPowerSeries ℤ R f) =
      HahnSeries.ofPowerSeries ℤ R (coeffFrob p n f) := by
  ext k
  change (iterateFrobenius R p n) ((HahnSeries.ofPowerSeries ℤ R f).coeff k) =
    (HahnSeries.ofPowerSeries ℤ R (coeffFrob p n f)).coeff k
  cases k with
  | ofNat m =>
    change (iterateFrobenius R p n) ((HahnSeries.ofPowerSeries ℤ R f).coeff (m : ℤ)) =
      (HahnSeries.ofPowerSeries ℤ R (coeffFrob p n f)).coeff (m : ℤ)
    simp [HahnSeries.ofPowerSeries_apply_coeff, coeff_coeffFrob, iterateFrobenius_def]
  | negSucc m =>
    have hnotin : Int.negSucc m ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
      rintro ⟨j, hj⟩
      change (j : ℤ) = Int.negSucc m at hj
      omega
    have h1 : (HahnSeries.ofPowerSeries ℤ R f).coeff (Int.negSucc m) = 0 := by
      rw [HahnSeries.ofPowerSeries_apply]
      exact HahnSeries.embDomain_of_notMem_range hnotin
    have h2 : (HahnSeries.ofPowerSeries ℤ R (coeffFrob p n f)).coeff (Int.negSucc m) = 0 := by
      rw [HahnSeries.ofPowerSeries_apply]
      exact HahnSeries.embDomain_of_notMem_range hnotin
    rw [h1, h2, map_zero]

end Frobenius

section Disc

variable {M : Type*} [NormedField M]

/-- `‖f‖_ρ = sup_i ‖c_i‖ ρ^i` (Mathlib's power-series Gauss norm). -/
noncomputable def discNorm (ρ : ℝ) (f : PowerSeries M) : ℝ :=
  f.gaussNorm (fun x => ‖x‖) ρ

/-- `f ∈ 𝒜_ρ(M)`: `‖c_i‖ ρ^i → 0`. -/
def IsDisc (ρ : ℝ) (f : PowerSeries M) : Prop := PowerSeries.IsRestricted ρ f

variable [IsUltrametricDist M]

omit [IsUltrametricDist M] in
/-- F4a helper: every series in `𝒜_ρ` has a bounded sequence of weighted norms. -/
private lemma hasGaussNorm_of_isDisc {ρ : ℝ} {f : PowerSeries M} (hf : IsDisc ρ f) :
    PowerSeries.HasGaussNorm (fun x => ‖x‖) ρ f :=
  ((PowerSeries.isRestricted_iff' ρ f).mp hf).bddAbove_range

omit [IsUltrametricDist M] in
/-- F4a helper: a nonzero series in `𝒜_ρ` (`ρ > 0`) achieves its `ρ`-norm at a least index. -/
private lemma exists_min_achieves_discNorm {ρ : ℝ} (hρ : 0 < ρ) {f : PowerSeries M}
    (hf : IsDisc ρ f) (hf0 : f ≠ 0) :
    ∃ i₀ : ℕ, ‖PowerSeries.coeff i₀ f‖ * ρ ^ i₀ = discNorm ρ f ∧
      ∀ i < i₀, ‖PowerSeries.coeff i f‖ * ρ ^ i < discNorm ρ f := by
  have hbd : PowerSeries.HasGaussNorm (fun x => ‖x‖) ρ f := hasGaussNorm_of_isDisc hf
  have hpos : 0 < discNorm ρ f := by
    have hnn : 0 ≤ discNorm ρ f := PowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _)
    have hne : discNorm ρ f ≠ 0 := fun h0 =>
      hf0 ((PowerSeries.gaussNorm_eq_zero_iff _ _ _ norm_zero (fun _ => norm_nonneg _)
        (fun _ => norm_eq_zero.mp) hρ hbd).mp h0)
    exact lt_of_le_of_ne hnn hne.symm
  have htend : Filter.Tendsto (fun i => ‖PowerSeries.coeff i f‖ * ρ ^ i) Filter.atTop (nhds 0) :=
    (PowerSeries.isRestricted_iff' ρ f).mp hf
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (half_pos hpos)))
  have hNpos : 0 < N := by
    by_contra h
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h)
    have hle : discNorm ρ f ≤ discNorm ρ f / 2 := by
      have : discNorm ρ f = ⨆ i : ℕ, ‖PowerSeries.coeff i f‖ * ρ ^ i := PowerSeries.gaussNorm_eq _ _ _
      rw [this]
      exact Real.iSup_le (fun i => by rw [← this]; exact (hN i (by omega)).le)
        (by rw [← this]; exact (half_pos hpos).le)
    linarith
  have hS : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨k, hk, hmax⟩ := (Finset.range N).exists_mem_eq_sup' hS
    (fun i => ‖PowerSeries.coeff i f‖ * ρ ^ i)
  have hsup : discNorm ρ f ≤ (Finset.range N).sup' hS
      (fun i => ‖PowerSeries.coeff i f‖ * ρ ^ i) := by
    have hdn : discNorm ρ f = ⨆ i : ℕ, ‖PowerSeries.coeff i f‖ * ρ ^ i :=
      PowerSeries.gaussNorm_eq _ _ _
    rw [hdn]
    refine Real.iSup_le (fun i => ?_) ?_
    · by_cases hi : i < N
      · exact Finset.le_sup' (f := fun j => ‖PowerSeries.coeff j f‖ * ρ ^ j)
          (Finset.mem_range.mpr hi)
      · have h1 : ‖PowerSeries.coeff i f‖ * ρ ^ i < discNorm ρ f / 2 :=
          hN i (not_lt.mp hi)
        by_contra hgt
        push Not at hgt
        exact absurd (calc
          discNorm ρ f ≤ discNorm ρ f / 2 := by
            rw [hdn]
            refine Real.iSup_le (fun j => ?_) (by rw [← hdn]; exact (half_pos hpos).le)
            by_cases hj : j < N
            · exact (Finset.le_sup' (f := fun j => ‖PowerSeries.coeff j f‖ * ρ ^ j)
                (Finset.mem_range.mpr hj)).trans (hgt.le.trans (by rw [← hdn]; exact h1.le))
            · rw [← hdn]; exact (hN j (not_lt.mp hj)).le
          _ < discNorm ρ f := half_lt_self hpos) (lt_irrefl _)
    · exact le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le 0))
        (Finset.le_sup' (f := fun j => ‖PowerSeries.coeff j f‖ * ρ ^ j)
          (Finset.mem_range.mpr hNpos))
  have hach : ∃ i, ‖PowerSeries.coeff i f‖ * ρ ^ i = discNorm ρ f :=
    ⟨k, le_antisymm (PowerSeries.le_gaussNorm _ _ _ hbd k) (by rw [← hmax]; exact hsup)⟩
  classical
  refine ⟨Nat.find hach, Nat.find_spec hach, fun i hi => ?_⟩
  exact lt_of_le_of_ne (PowerSeries.le_gaussNorm _ _ _ hbd i) (Nat.find_min hach hi)

/-- F4a helper: in an ultrametric normed field, natural casts have norm at most `1`. -/
private lemma norm_natCast_le_one (n : ℕ) : ‖(n : M)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

/-- F4a-1. `‖·‖_ρ` is multiplicative on `𝒜_ρ` (`ρ > 0`). -/
theorem discNorm_mul {ρ : ℝ} (hρ : 0 < ρ) {f g : PowerSeries M} (hf : IsDisc ρ f)
    (hg : IsDisc ρ g) : discNorm ρ (f * g) = discNorm ρ f * discNorm ρ g := by
  by_cases hf0 : f = 0
  · simp [hf0, discNorm]
  by_cases hg0 : g = 0
  · simp [hg0, discNorm]
  have hbf : PowerSeries.HasGaussNorm (fun x => ‖x‖) ρ f := hasGaussNorm_of_isDisc hf
  have hbg : PowerSeries.HasGaussNorm (fun x => ‖x‖) ρ g := hasGaussNorm_of_isDisc hg
  have hbfg : PowerSeries.HasGaussNorm (fun x => ‖x‖) ρ (f * g) :=
    hasGaussNorm_of_isDisc (hf.mul hg)
  have hle : discNorm ρ (f * g) ≤ discNorm ρ f * discNorm ρ g :=
    MvPowerSeries.gaussNorm_mul_le (fun x => ‖x‖) (fun _ => ρ) f g
      (fun _ => hρ.le) (fun _ => norm_nonneg _) (fun _ _ => norm_mul_le _ _)
      IsUltrametricDist.norm_add_le_max norm_zero hbf.hasMvGaussNorm hbg.hasMvGaussNorm
  obtain ⟨i₀, hi₀, hmin_f⟩ := exists_min_achieves_discNorm hρ hf hf0
  obtain ⟨j₀, hj₀, hmin_g⟩ := exists_min_achieves_discNorm hρ hg hg0
  have hdom : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (i₀ + j₀), p ≠ (i₀, j₀) →
      ‖PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ <
        ‖PowerSeries.coeff i₀ f * PowerSeries.coeff j₀ g‖ := by
    intro p hp hne
    have hsum : p.1 + p.2 = i₀ + j₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hρpow : 0 < ρ ^ (i₀ + j₀) := pow_pos hρ _
    have hlt_mul : (‖PowerSeries.coeff p.1 f‖ * ρ ^ p.1) *
        (‖PowerSeries.coeff p.2 g‖ * ρ ^ p.2) <
        (‖PowerSeries.coeff i₀ f‖ * ρ ^ i₀) * (‖PowerSeries.coeff j₀ g‖ * ρ ^ j₀) := by
      have hcases : p.1 < i₀ ∨ p.2 < j₀ := by
        by_contra h
        push Not at h
        exact hne (Prod.ext (by omega) (by omega))
      have hfi_pos : 0 < ‖PowerSeries.coeff i₀ f‖ * ρ ^ i₀ := by
        rw [hi₀]
        have hnn := PowerSeries.gaussNorm_nonneg (fun x => ‖x‖) ρ f (fun _ => norm_nonneg _)
        exact lt_of_le_of_ne hnn fun h0 =>
          hf0 ((PowerSeries.gaussNorm_eq_zero_iff _ _ _ norm_zero (fun _ => norm_nonneg _)
            (fun _ => norm_eq_zero.mp) hρ hbf).mp h0.symm)
      have hgj_pos : 0 < ‖PowerSeries.coeff j₀ g‖ * ρ ^ j₀ := by
        rw [hj₀]
        have hnn := PowerSeries.gaussNorm_nonneg (fun x => ‖x‖) ρ g (fun _ => norm_nonneg _)
        exact lt_of_le_of_ne hnn fun h0 =>
          hg0 ((PowerSeries.gaussNorm_eq_zero_iff _ _ _ norm_zero (fun _ => norm_nonneg _)
            (fun _ => norm_eq_zero.mp) hρ hbg).mp h0.symm)
      rcases hcases with h1 | h2
      · calc (‖PowerSeries.coeff p.1 f‖ * ρ ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * ρ ^ p.2)
            ≤ (‖PowerSeries.coeff p.1 f‖ * ρ ^ p.1) * (‖PowerSeries.coeff j₀ g‖ * ρ ^ j₀) :=
              mul_le_mul_of_nonneg_left
                (hj₀.symm ▸ PowerSeries.le_gaussNorm _ _ _ hbg p.2) (by positivity)
          _ < (‖PowerSeries.coeff i₀ f‖ * ρ ^ i₀) * (‖PowerSeries.coeff j₀ g‖ * ρ ^ j₀) :=
              mul_lt_mul_of_pos_right (hi₀.symm ▸ hmin_f p.1 h1) hgj_pos
      · calc (‖PowerSeries.coeff p.1 f‖ * ρ ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * ρ ^ p.2)
            ≤ (‖PowerSeries.coeff i₀ f‖ * ρ ^ i₀) * (‖PowerSeries.coeff p.2 g‖ * ρ ^ p.2) :=
              mul_le_mul_of_nonneg_right
                (hi₀.symm ▸ PowerSeries.le_gaussNorm _ _ _ hbf p.1) (by positivity)
          _ < (‖PowerSeries.coeff i₀ f‖ * ρ ^ i₀) * (‖PowerSeries.coeff j₀ g‖ * ρ ^ j₀) :=
              mul_lt_mul_of_pos_left (hj₀.symm ▸ hmin_g p.2 h2) hfi_pos
    have hL : (‖PowerSeries.coeff p.1 f‖ * ρ ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * ρ ^ p.2) =
        ‖PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * ρ ^ (i₀ + j₀) := by
      rw [norm_mul, ← hsum, pow_add]; ring
    have hR : (‖PowerSeries.coeff i₀ f‖ * ρ ^ i₀) * (‖PowerSeries.coeff j₀ g‖ * ρ ^ j₀) =
        ‖PowerSeries.coeff i₀ f * PowerSeries.coeff j₀ g‖ * ρ ^ (i₀ + j₀) := by
      rw [norm_mul, pow_add]; ring
    rw [hL, hR] at hlt_mul
    exact lt_of_mul_lt_mul_right hlt_mul hρpow.le
  have hcoeff : ‖PowerSeries.coeff (i₀ + j₀) (f * g)‖ =
      ‖PowerSeries.coeff i₀ f * PowerSeries.coeff j₀ g‖ := by
    rw [PowerSeries.coeff_mul]
    have hna : IsNonarchimedean (fun x : M => ‖x‖) := IsUltrametricDist.norm_add_le_max
    exact hna.apply_sum_eq_of_lt (fun p => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g)
      (s := Finset.HasAntidiagonal.antidiagonal (i₀ + j₀)) (k := (i₀, j₀))
      (by simp) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) hdom
  have hge : discNorm ρ f * discNorm ρ g ≤ discNorm ρ (f * g) := by
    calc discNorm ρ f * discNorm ρ g
        = (‖PowerSeries.coeff i₀ f‖ * ρ ^ i₀) * (‖PowerSeries.coeff j₀ g‖ * ρ ^ j₀) := by
          rw [hi₀, hj₀]
      _ = ‖PowerSeries.coeff i₀ f * PowerSeries.coeff j₀ g‖ * ρ ^ (i₀ + j₀) := by
          rw [norm_mul, pow_add]; ring
      _ = ‖PowerSeries.coeff (i₀ + j₀) (f * g)‖ * ρ ^ (i₀ + j₀) := by
          rw [hcoeff]
      _ ≤ discNorm ρ (f * g) := PowerSeries.le_gaussNorm _ _ _ hbfg (i₀ + j₀)
  exact le_antisymm hle hge

/-- F4a-2. Ultrametric inequality for `‖·‖_ρ`. -/
theorem discNorm_add_le {ρ : ℝ} (hρ : 0 < ρ) {f g : PowerSeries M} (hf : IsDisc ρ f)
    (hg : IsDisc ρ g) : discNorm ρ (f + g) ≤ max (discNorm ρ f) (discNorm ρ g) :=
  PowerSeries.gaussNorm_add_le_max (fun x => ‖x‖) ρ f g hρ.le (fun _ => norm_nonneg _)
    IsUltrametricDist.norm_add_le_max (hasGaussNorm_of_isDisc hf) (hasGaussNorm_of_isDisc hg)

/-- F4a-3. Evaluation bound: for `‖τ‖ ≤ ρ` the series `∑ c_i τ^i` converges and
`‖f(τ)‖ ≤ ‖f‖_ρ`. -/
theorem summable_eval_of_isDisc [CompleteSpace M] {ρ : ℝ} (hρ : 0 < ρ) {f : PowerSeries M}
    (hf : IsDisc ρ f) {τ : M} (hτ : ‖τ‖ ≤ ρ) :
    Summable (fun i => PowerSeries.coeff i f * τ ^ i) ∧
      ‖∑' i, PowerSeries.coeff i f * τ ^ i‖ ≤ discNorm ρ f := by
  have hbd : PowerSeries.HasGaussNorm (fun x => ‖x‖) ρ f := hasGaussNorm_of_isDisc hf
  have hterm_le : ∀ i : ℕ, ‖PowerSeries.coeff i f * τ ^ i‖ ≤
      ‖PowerSeries.coeff i f‖ * ρ ^ i := fun i => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hτ i) (norm_nonneg _)
  have htend : Filter.Tendsto (fun i => PowerSeries.coeff i f * τ ^ i)
      Filter.cofinite (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact Filter.Tendsto.squeeze tendsto_const_nhds
      ((PowerSeries.isRestricted_iff ρ f).mp hf) (fun _ => norm_nonneg _) hterm_le
  have hsum : Summable (fun i => PowerSeries.coeff i f * τ ^ i) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero htend
  refine ⟨hsum, ?_⟩
  have hpartial : ∀ s : Finset ℕ, ‖∑ i ∈ s, PowerSeries.coeff i f * τ ^ i‖ ≤ discNorm ρ f := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.sum_empty, norm_zero]
      exact PowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _)
    · exact (hs.norm_sum_le_sup'_norm _).trans
        (Finset.sup'_le hs _ fun i _ =>
          (hterm_le i).trans (PowerSeries.le_gaussNorm _ _ _ hbd i))
  exact le_of_tendsto (continuous_norm.tendsto _ |>.comp hsum.hasSum)
    (Filter.Eventually.of_forall hpartial)

omit [IsUltrametricDist M] in
/-- F4a-4. `𝒜_ρ ⊆ 𝒜_{ρ'}` with `‖f‖_{ρ'} ≤ ‖f‖_ρ` for `0 < ρ' ≤ ρ`; in particular
`𝒜_q ⊆ M⟨t⟩`. -/
theorem isDisc_mono {ρ ρ' : ℝ} (hρ' : 0 < ρ') (h : ρ' ≤ ρ) {f : PowerSeries M}
    (hf : IsDisc ρ f) : IsDisc ρ' f ∧ discNorm ρ' f ≤ discNorm ρ f := by
  have hbd : PowerSeries.HasGaussNorm (fun x => ‖x‖) ρ f := hasGaussNorm_of_isDisc hf
  have hle : ∀ i : ℕ, ‖PowerSeries.coeff i f‖ * ρ' ^ i ≤ ‖PowerSeries.coeff i f‖ * ρ ^ i :=
    fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ'.le h i) (norm_nonneg _)
  have hdisc : IsDisc ρ' f := by
    rw [IsDisc, PowerSeries.isRestricted_iff']
    exact Filter.Tendsto.squeeze tendsto_const_nhds
      ((PowerSeries.isRestricted_iff' ρ f).mp hf)
      (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hρ'.le i)) hle
  refine ⟨hdisc, ?_⟩
  rw [discNorm, PowerSeries.gaussNorm_eq]
  exact Real.iSup_le (fun i => (hle i).trans (PowerSeries.le_gaussNorm _ _ _ hbd i))
    (PowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _))

/-- F4a-5. Hasse derivative bound: `‖𝒟^{[a]} f‖_ρ ≤ ρ^{-a} ‖f‖_ρ`. -/
theorem discNorm_hasseT_le {ρ : ℝ} (hρ : 0 < ρ) {f : PowerSeries M} (hf : IsDisc ρ f)
    (a : ℕ) : IsDisc ρ (hasseT a f) ∧ discNorm ρ (hasseT a f) ≤ ρ⁻¹ ^ a * discNorm ρ f := by
  have hbd : PowerSeries.HasGaussNorm (fun x => ‖x‖) ρ f := hasGaussNorm_of_isDisc hf
  have hle : ∀ b : ℕ, ‖PowerSeries.coeff b (hasseT a f)‖ * ρ ^ b ≤
      ρ⁻¹ ^ a * (‖PowerSeries.coeff (b + a) f‖ * ρ ^ (b + a)) := by
    intro b
    rw [coeff_hasseT, norm_mul]
    have hpow : ρ⁻¹ ^ a * ρ ^ (b + a) = ρ ^ b := by
      rw [pow_add, inv_pow]
      field_simp [hρ.ne']
    calc ‖((b + a).choose a : M)‖ * ‖PowerSeries.coeff (b + a) f‖ * ρ ^ b
        ≤ 1 * ‖PowerSeries.coeff (b + a) f‖ * ρ ^ b :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_natCast_le_one _) (norm_nonneg _))
            (pow_nonneg hρ.le b)
      _ = ‖PowerSeries.coeff (b + a) f‖ * (ρ⁻¹ ^ a * ρ ^ (b + a)) := by rw [one_mul, hpow]
      _ = ρ⁻¹ ^ a * (‖PowerSeries.coeff (b + a) f‖ * ρ ^ (b + a)) := by ring
  have hdisc : IsDisc ρ (hasseT a f) := by
    rw [IsDisc, PowerSeries.isRestricted_iff']
    have htend : Filter.Tendsto
        (fun b => ρ⁻¹ ^ a * (‖PowerSeries.coeff (b + a) f‖ * ρ ^ (b + a)))
        Filter.atTop (nhds (ρ⁻¹ ^ a * 0)) :=
      (((PowerSeries.isRestricted_iff' ρ f).mp hf).comp (Filter.tendsto_add_atTop_nat a)).const_mul _
    rw [mul_zero] at htend
    exact Filter.Tendsto.squeeze tendsto_const_nhds htend
      (fun b => mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le b)) hle
  refine ⟨hdisc, ?_⟩
  rw [discNorm, PowerSeries.gaussNorm_eq]
  exact Real.iSup_le
    (fun b => (hle b).trans
      (mul_le_mul_of_nonneg_left (PowerSeries.le_gaussNorm _ _ _ hbd (b + a))
        (pow_nonneg (inv_nonneg.mpr hρ.le) a)))
    (mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) a)
      (PowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _)))

omit [IsUltrametricDist M] in
/-- F4c-2. For `ρ ≥ 1`, `σ_B` maps `𝒜_ρ` to itself, and `‖σ_B f‖_1 = ‖f‖_1^B`. -/
theorem isDisc_coeffFrob (p : ℕ) [ExpChar M p] (n : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {f : PowerSeries M} (hf : IsDisc ρ f) : IsDisc ρ (coeffFrob p n f) := by
  have hB : 1 ≤ p ^ n := Nat.one_le_pow n p (expChar_pos M p)
  rw [IsDisc, PowerSeries.isRestricted_iff'] at hf ⊢
  have htend : Filter.Tendsto (fun b => (‖PowerSeries.coeff b f‖ * ρ ^ b) ^ p ^ n)
      Filter.atTop (nhds (0 ^ p ^ n)) := hf.pow (p ^ n)
  rw [zero_pow (by omega)] at htend
  refine Filter.Tendsto.squeeze tendsto_const_nhds htend
    (fun b => mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) b)) (fun b => ?_)
  rw [coeff_coeffFrob, norm_pow, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
  have h1 : 1 ≤ ρ ^ b := one_le_pow₀ hρ
  calc ρ ^ b = (ρ ^ b) ^ 1 := (pow_one _).symm
    _ ≤ (ρ ^ b) ^ p ^ n := pow_le_pow_right₀ h1 hB

omit [IsUltrametricDist M] in
theorem discNorm_one_coeffFrob (p : ℕ) [ExpChar M p] (n : ℕ) {f : PowerSeries M}
    (hf : IsDisc 1 f) : discNorm 1 (coeffFrob p n f) = discNorm 1 f ^ p ^ n := by
  have hB : 1 ≤ p ^ n := Nat.one_le_pow n p (expChar_pos M p)
  have hbf : PowerSeries.HasGaussNorm (fun x => ‖x‖) 1 f := hasGaussNorm_of_isDisc hf
  have hbfrob : PowerSeries.HasGaussNorm (fun x => ‖x‖) 1 (coeffFrob p n f) :=
    hasGaussNorm_of_isDisc (isDisc_coeffFrob p n le_rfl hf)
  have hle : discNorm 1 (coeffFrob p n f) ≤ discNorm 1 f ^ p ^ n := by
    have hdn : discNorm 1 (coeffFrob p n f) =
        ⨆ b : ℕ, ‖PowerSeries.coeff b (coeffFrob p n f)‖ * (1 : ℝ) ^ b :=
      PowerSeries.gaussNorm_eq _ _ _
    rw [hdn]
    refine Real.iSup_le (fun b => ?_)
      (pow_nonneg (PowerSeries.gaussNorm_nonneg (fun x => ‖x‖) 1 f (fun _ => norm_nonneg _)) _)
    rw [coeff_coeffFrob, norm_pow, one_pow, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [discNorm] using PowerSeries.le_gaussNorm (fun x => ‖x‖) 1 f hbf b) (p ^ n)
  have hge : discNorm 1 f ^ p ^ n ≤ discNorm 1 (coeffFrob p n f) := by
    by_cases hf0 : f = 0
    · simp [hf0, discNorm, zero_pow (by omega : p ^ n ≠ 0)]
    · obtain ⟨i₀, hi₀, _⟩ := exists_min_achieves_discNorm one_pos hf hf0
      rw [← hi₀, one_pow, mul_one]
      have := PowerSeries.le_gaussNorm (fun x => ‖x‖) 1 (coeffFrob p n f) hbfrob i₀
      simpa [coeff_coeffFrob, norm_pow, discNorm] using this
  exact le_antisymm hle hge

end Disc

end DenisAxSchanuel
