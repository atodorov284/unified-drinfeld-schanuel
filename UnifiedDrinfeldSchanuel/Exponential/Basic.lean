module

public import UnifiedDrinfeldSchanuel.Foundations.KinfAlg
public import UnifiedDrinfeldSchanuel.Foundations.SeriesOps

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# The Drinfeld exponential and its generating functions (tasks E1–E8)

Manuscript §3, lines 206–232, and §8, lines 711–716. Fix `φ : DrinfeldData Fq K` over a
`KinfAlg` `K`, `Q₀ = φ.Q0`, `c_n = φ.expCoeff n`, `e = e_φ`.

Frozen definitions (owner): `expVal` (`e_φ(u)`), `fSeries` (`f_{φ,u}(t)`), `Gcol` (the column
`G_u = (σf, …, σ^r f)`), `Fval` (`F_j(u) = σ^j f_u(θ)`), `Amat`, `bvec` (the matrix `A_φ` and
column `b_φ(v)` of (comp)). Every `sorry` is a worker task named in its docstring.
-/

namespace DenisAxSchanuel

open PowerSeries

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

namespace DrinfeldData

variable (φ : DrinfeldData Fq K)

/-- `e_φ(u) = ∑' c_n u^{Q₀^n}`. -/
noncomputable def expVal (u : K) : K := addConst φ.Q0 φ.expCoeff u

/-- `f_{φ,u}(t) = ∑_b e_φ(u/θ^{b+1}) t^b`. -/
noncomputable def fSeries (u : K) : PowerSeries K :=
  PowerSeries.mk fun b => addConst φ.Q0 (φ.funCoeff b) u

/-- `G_u = (σ f_u, …, σ^r f_u)`, entry `j : Fin r` is `σ^{j+1} f_u`. -/
noncomputable def Gcol (u : K) (j : Fin φ.r) : PowerSeries K :=
  coeffPow (φ.Q0 ^ (j.1 + 1)) (φ.fSeries u)

/-- `F_j(u) = σ^j f_u(θ)` (`j : Fin r` stands for `j+1`), via the explicit additive series. -/
noncomputable def Fval (u : K) (j : Fin φ.r) : K := addConst φ.Q0 (φ.colCoeff 0 j.1) u

/-- The matrix `A_φ(t)` of (comp): rows `0..r-2` shift up, last row
`κ_r^{-Q₀}(t - θ^{Q₀}, -κ_1^{Q₀}, …, -κ_{r-1}^{Q₀})`. -/
noncomputable def Amat : Matrix (Fin φ.r) (Fin φ.r) (Polynomial K) := fun i k =>
  if i.1 + 1 < φ.r then (if k.1 = i.1 + 1 then 1 else 0)
  else Polynomial.C ((φ.κ φ.r)⁻¹ ^ φ.Q0) *
    (if k.1 = 0 then Polynomial.X - Polynomial.C (theta Fq K ^ φ.Q0)
     else -Polynomial.C (φ.κ k.1 ^ φ.Q0))

/-- The column `b_φ(v)`: only the last entry `κ_r^{-Q₀} v^{Q₀}` is nonzero. -/
noncomputable def bvec (v : K) (i : Fin φ.r) : K :=
  if i.1 + 1 = φ.r then (φ.κ φ.r)⁻¹ ^ φ.Q0 * v ^ φ.Q0 else 0

variable [KinfAlg Fq K]

/-- Helper for E1a: `θ` is algebraic over `k`. -/
private lemma isAlgebraic_theta :
    IsAlgebraic (RatFunc Fq) (theta Fq K) := by
  unfold theta
  exact isAlgebraic_algebraMap RatFunc.X

/-- Helper for E1a: algebraic elements are closed under finite sums. -/
private lemma isAlgebraic_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, IsAlgebraic (RatFunc Fq) (f i)) :
    IsAlgebraic (RatFunc Fq) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact isAlgebraic_zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact IsAlgebraic.add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- E1a. The coefficients `c_n` are algebraic over `k`. -/
theorem expCoeff_isAlgebraic (n : ℕ) : IsAlgebraic (RatFunc Fq) (φ.expCoeff n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [DrinfeldData.expCoeff]
      exact isAlgebraic_one
    · rw [DrinfeldData.expCoeff]
      refine IsAlgebraic.mul (IsAlgebraic.inv ?_) ?_
      · exact ((isAlgebraic_theta (Fq := Fq) (K := K)).pow _).sub
          (isAlgebraic_theta (Fq := Fq) (K := K))
      · refine isAlgebraic_finset_sum _ _ (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        exact IsAlgebraic.mul (φ.κ_alg (j + 1))
          ((ih (m - j) (by omega)).pow _)

/-- Helper for E1b: an ultrametric finite sum is bounded by any common bound. -/
private lemma norm_sum_le_of_forall_le {ι : Type*} [DecidableEq ι] [IsUltrametricDist K]
    (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, norm_zero]
      exact hM
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      exact max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Helper for E1b: `Q₀ = q^s ≥ 2`. -/
private lemma two_le_Q0 : 2 ≤ φ.Q0 := by
  unfold DrinfeldData.Q0
  have hq : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ φ.s := Nat.pow_le_pow_right (by norm_num) φ.s_pos
    _ ≤ Fintype.card Fq ^ φ.s := Nat.pow_le_pow_left hq φ.s

/-- Helper for E1b: `‖θ^{Q₀^n} - θ‖ = q^{Q₀^n}` for `n ≥ 1`. -/
private lemma norm_theta_pow_sub_theta {n : ℕ} (hn : 1 ≤ n) :
    ‖theta Fq K ^ (φ.Q0 ^ n) - theta Fq K‖ =
      (Fintype.card Fq : ℝ) ^ ((φ.Q0 ^ n : ℕ) : ℝ) := by
  haveI : IsUltrametricDist K := ‹KinfAlg Fq K›.ultrametric
  have hB : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hQ2 : 2 ≤ φ.Q0 := two_le_Q0 (φ := φ)
  have hQn2 : 2 ≤ φ.Q0 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      _ ≤ φ.Q0 ^ n := Nat.pow_le_pow_left hQ2 n
  have hQn1 : 1 < φ.Q0 ^ n := by omega
  have hpow_gt : (Fintype.card Fq : ℝ) <
      (Fintype.card Fq : ℝ) ^ ((φ.Q0 ^ n : ℕ) : ℝ) := by
    have hcast : (1 : ℝ) < ((φ.Q0 ^ n : ℕ) : ℝ) := by exact_mod_cast hQn1
    have hlt := (Real.rpow_lt_rpow_left_iff hB).mpr hcast
    simpa only [Real.rpow_one] using hlt
  have hnorm_a : ‖theta Fq K ^ (φ.Q0 ^ n)‖ =
      (Fintype.card Fq : ℝ) ^ ((φ.Q0 ^ n : ℕ) : ℝ) := by
    rw [norm_pow, (‹KinfAlg Fq K›).norm_theta]
    exact (Real.rpow_natCast _ _).symm
  have hnorm_b : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) :=
    (‹KinfAlg Fq K›).norm_theta
  have hne : ‖theta Fq K ^ (φ.Q0 ^ n)‖ ≠ ‖theta Fq K‖ := by
    rw [hnorm_a, hnorm_b]
    exact ne_of_gt hpow_gt
  have hne' : ‖theta Fq K ^ (φ.Q0 ^ n)‖ ≠ ‖-theta Fq K‖ := by
    rwa [norm_neg]
  have hsub : ‖theta Fq K ^ (φ.Q0 ^ n) - theta Fq K‖ =
      max ‖theta Fq K ^ (φ.Q0 ^ n)‖ ‖-theta Fq K‖ := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := theta Fq K ^ (φ.Q0 ^ n))
      (y := -theta Fq K) hne'
    simpa [sub_eq_add_neg] using this
  rw [hsub, max_eq_left]
  · exact hnorm_a
  · rw [norm_neg, hnorm_a, hnorm_b]
    exact le_of_lt hpow_gt

/-- E1b. Growth bound (lines 208–211): `‖c_n‖ ≤ q^{Q₀^n (C₂ - n/r)}`. -/
theorem exists_norm_expCoeff_le :
    ∃ C₂ : ℝ, ∀ n, ‖φ.expCoeff n‖ ≤
      (Fintype.card Fq : ℝ) ^ ((φ.Q0 : ℝ) ^ n * (C₂ - n / φ.r)) := by
  haveI : IsUltrametricDist K := ‹KinfAlg Fq K›.ultrametric
  set B : ℝ := (Fintype.card Fq : ℝ) with hBdef
  have hB : 1 < B := by
    rw [hBdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hBpos : 0 < B := lt_trans zero_lt_one hB
  have hB0 : 0 ≤ B := le_of_lt hBpos
  have hQ0_ge2 : (2 : ℝ) ≤ (φ.Q0 : ℝ) := by exact_mod_cast two_le_Q0 (φ := φ)
  have hQ0_pos : 0 < (φ.Q0 : ℝ) := by linarith
  -- constant `K` dominating the norms of all `κ_j`
  set Mκ : ℝ := ∑ j ∈ Finset.range φ.r, ‖φ.κ (j + 1)‖ with hMκdef
  have hMκ_nonneg : 0 ≤ Mκ := by
    rw [hMκdef]
    exact Finset.sum_nonneg fun j _ => norm_nonneg _
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((φ.r : ℝ) * Mκ) hB
  set Kc : ℝ := (k : ℝ) with hKcdef
  have hKc_nonneg : 0 ≤ Kc := Nat.cast_nonneg k
  have hKκ : ∀ j, j < φ.r → ‖φ.κ (j + 1)‖ ≤ B ^ Kc := by
    intro j hj
    have hmem : j ∈ Finset.range φ.r := Finset.mem_range.mpr hj
    have hle : ‖φ.κ (j + 1)‖ ≤ Mκ := by
      rw [hMκdef]
      exact Finset.single_le_sum (fun i _ => norm_nonneg (φ.κ (i + 1))) hmem
    have hr1 : (1 : ℝ) ≤ (φ.r : ℝ) := by exact_mod_cast φ.r_pos
    have hle2 : Mκ ≤ (φ.r : ℝ) * Mκ := by nlinarith
    have hle3 : (φ.r : ℝ) * Mκ ≤ B ^ k := le_of_lt hk
    calc ‖φ.κ (j + 1)‖ ≤ Mκ := hle
      _ ≤ (φ.r : ℝ) * Mκ := hle2
      _ ≤ B ^ k := hle3
      _ = B ^ Kc := by
          rw [hKcdef]
          exact (Real.rpow_natCast B k).symm
  -- `x = Q₀⁻¹ ∈ (0, 1)` and the accumulated error `D n`
  set x : ℝ := ((φ.Q0 : ℝ))⁻¹ with hxdef
  have hx_pos : 0 < x := by
    rw [hxdef]
    positivity
  have hx_lt_one : x < 1 := by
    rw [hxdef]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  let D : ℕ → ℝ := fun n => Kc * ∑ m ∈ Finset.range (n + 1), x ^ m
  have hD_succ : ∀ n : ℕ, D (n + 1) = D n + Kc * x ^ (n + 1) := by
    intro n
    simp only [D, Finset.sum_range_succ, mul_add]
  have hD_mono : Monotone D := by
    intro a b hab
    simp only [D]
    refine mul_le_mul_of_nonneg_left ?_ hKc_nonneg
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · exact Finset.range_subset_range.mpr (by omega)
    · intro i _ _
      exact pow_nonneg hx_pos.le i
  have hD_nonneg : ∀ n, 0 ≤ D n := by
    intro n
    simp only [D]
    exact mul_nonneg hKc_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg hx_pos.le i)
  -- the inductive bound with `D`
  have hP : ∀ N : ℕ,
      ‖φ.expCoeff N‖ ≤ B ^ ((φ.Q0 : ℝ) ^ N * (D N - (N : ℝ) / (φ.r : ℝ))) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      rcases N with _ | n
      · rw [DrinfeldData.expCoeff]
        have hD0 : D 0 = Kc := by
          simp [D]
        have h0 : B ^ ((φ.Q0 : ℝ) ^ 0 * (D 0 - ((0 : ℕ) : ℝ) / (φ.r : ℝ))) = B ^ Kc := by
          rw [pow_zero, one_mul, hD0]
          norm_num
        rw [norm_one, h0]
        rw [← Real.rpow_zero B]
        exact (Real.rpow_le_rpow_left_iff hB).mpr hKc_nonneg
      · -- N = n + 1
        have hNpos : 1 ≤ n + 1 := by omega
        have hexp_eq : φ.expCoeff (n + 1) =
            (theta Fq K ^ (φ.Q0 ^ (n + 1)) - theta Fq K)⁻¹ *
              ∑ j ∈ Finset.range (min (n + 1) φ.r),
                φ.κ (j + 1) * φ.expCoeff (n - j) ^ (φ.Q0 ^ (j + 1)) := by
          rw [DrinfeldData.expCoeff]
        rw [hexp_eq, norm_mul]
        have hden := norm_theta_pow_sub_theta (φ := φ) (n := n + 1) hNpos
        have hinvnorm :
            ‖(theta Fq K ^ (φ.Q0 ^ (n + 1)) - theta Fq K)⁻¹‖ =
              B ^ (-((φ.Q0 ^ (n + 1) : ℕ) : ℝ)) := by
          rw [norm_inv, hden, ← hBdef]
          exact (Real.rpow_neg hB0 _).symm
        rw [hinvnorm]
        -- bound the sum
        have hsum_le :
            ‖∑ j ∈ Finset.range (min (n + 1) φ.r),
                φ.κ (j + 1) * φ.expCoeff (n - j) ^ (φ.Q0 ^ (j + 1))‖ ≤
              B ^ ((φ.Q0 : ℝ) ^ (n + 1) *
                  (D (n + 1) - ((n + 1 : ℕ) : ℝ) / (φ.r : ℝ)) +
                (φ.Q0 : ℝ) ^ (n + 1)) := by
          refine norm_sum_le_of_forall_le _ _ (Real.rpow_pos_of_pos hBpos _).le ?_
          intro j hj
          rw [Finset.mem_range] at hj
          have hjr : j < φ.r := lt_of_lt_of_le hj (min_le_right _ _)
          have hjn : j ≤ n := by omega
          have hlt : n - j < n + 1 := by omega
          have hκ := hKκ j hjr
          have hih := ih (n - j) hlt
          have hpow_le :
              ‖φ.expCoeff (n - j)‖ ^ (φ.Q0 ^ (j + 1)) ≤
                (B ^ ((φ.Q0 : ℝ) ^ (n - j) *
                    (D (n - j) - ((n - j : ℕ) : ℝ) / (φ.r : ℝ)))) ^
                  (φ.Q0 ^ (j + 1)) :=
            pow_le_pow_left₀ (norm_nonneg _) hih _
          have hterm_le :
              ‖φ.κ (j + 1)‖ * ‖φ.expCoeff (n - j)‖ ^ (φ.Q0 ^ (j + 1)) ≤
                (B ^ Kc) * (B ^ ((φ.Q0 : ℝ) ^ (n - j) *
                    (D (n - j) - ((n - j : ℕ) : ℝ) / (φ.r : ℝ)))) ^
                  (φ.Q0 ^ (j + 1)) :=
            mul_le_mul hκ hpow_le (pow_nonneg (norm_nonneg _) _)
              (Real.rpow_pos_of_pos hBpos _).le
          rw [norm_mul, norm_pow]
          refine hterm_le.trans ?_
          -- rewrite the right side as a single `B`-power
          have hbasis : (B ^ Kc) *
              (B ^ ((φ.Q0 : ℝ) ^ (n - j) *
                (D (n - j) - ((n - j : ℕ) : ℝ) / (φ.r : ℝ)))) ^
                (φ.Q0 ^ (j + 1)) =
              B ^ (Kc + ((φ.Q0 : ℝ) ^ (n - j) *
                (D (n - j) - ((n - j : ℕ) : ℝ) / (φ.r : ℝ))) *
                ((φ.Q0 ^ (j + 1) : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast (B ^ ((φ.Q0 : ℝ) ^ (n - j) *
              (D (n - j) - ((n - j : ℕ) : ℝ) / (φ.r : ℝ)))) (φ.Q0 ^ (j + 1))]
            rw [← Real.rpow_mul hB0]
            rw [← Real.rpow_add hBpos]
          rw [hbasis]
          -- compare exponents, using `B > 1`
          apply (Real.rpow_le_rpow_left_iff hB).mpr
          -- now a real inequality
          have hcast_pow :
              ((φ.Q0 : ℝ) ^ (n - j) *
                (D (n - j) - ((n - j : ℕ) : ℝ) / (φ.r : ℝ))) *
                ((φ.Q0 ^ (j + 1) : ℕ) : ℝ) =
              (φ.Q0 : ℝ) ^ (n + 1) *
                (D (n - j) - ((n - j : ℕ) : ℝ) / (φ.r : ℝ)) := by
            have hcastj : ((φ.Q0 ^ (j + 1) : ℕ) : ℝ) = (φ.Q0 : ℝ) ^ (j + 1) :=
              Nat.cast_pow (φ.Q0) (j + 1)
            rw [hcastj]
            have h1 : ((φ.Q0 : ℝ) ^ (n - j)) * ((φ.Q0 : ℝ) ^ (j + 1)) =
                (φ.Q0 : ℝ) ^ (n + 1) := by
              rw [← pow_add]
              congr 1
              omega
            calc ((φ.Q0 : ℝ) ^ (n - j) *
                  (D (n - j) - ((n - j : ℕ) : ℝ) / (φ.r : ℝ))) *
                  ((φ.Q0 : ℝ) ^ (j + 1)) =
                ((φ.Q0 : ℝ) ^ (n - j) * (φ.Q0 : ℝ) ^ (j + 1)) *
                  (D (n - j) - ((n - j : ℕ) : ℝ) / (φ.r : ℝ)) := by ring
              _ = _ := by rw [h1]
          rw [hcast_pow]
          -- D (n-j) ≤ D n, and (n+1)/r - (n-j)/r = (j+1)/r ≤ 1
          have hDle : D (n - j) ≤ D n := hD_mono (by omega)
          have hfrac : ((n + 1 : ℕ) : ℝ) / (φ.r : ℝ) -
              ((n - j : ℕ) : ℝ) / (φ.r : ℝ) ≤ 1 := by
            have h1 : ((n + 1 : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) := by
              have : n + 1 = (n - j) + (j + 1) := by omega
              exact_mod_cast this
            have hrpos : (0 : ℝ) < (φ.r : ℝ) := by exact_mod_cast φ.r_pos
            rw [h1, add_div]
            have : ((j + 1 : ℕ) : ℝ) / (φ.r : ℝ) ≤ 1 := by
              rw [div_le_one hrpos]
              exact_mod_cast Nat.succ_le_of_lt hjr
            linarith
          have hDnext : D (n + 1) = D n + Kc * x ^ (n + 1) := hD_succ n
          have hprod : (φ.Q0 : ℝ) ^ (n + 1) * x ^ (n + 1) = 1 := by
            rw [hxdef, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hQ0_pos), one_pow]
          have hkey :
              Kc + (φ.Q0 : ℝ) ^ (n + 1) *
                  (D (n - j) - ((n - j : ℕ) : ℝ) / (φ.r : ℝ)) ≤
                (φ.Q0 : ℝ) ^ (n + 1) *
                  (D (n + 1) - ((n + 1 : ℕ) : ℝ) / (φ.r : ℝ)) +
                (φ.Q0 : ℝ) ^ (n + 1) := by
            have hpow_pos : (0 : ℝ) < (φ.Q0 : ℝ) ^ (n + 1) := pow_pos hQ0_pos _
            have hstep1 :
                (φ.Q0 : ℝ) ^ (n + 1) * (D (n - j) - ((n - j : ℕ) : ℝ) / (φ.r : ℝ)) ≤
                  (φ.Q0 : ℝ) ^ (n + 1) * (D n - ((n + 1 : ℕ) : ℝ) / (φ.r : ℝ) + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ hpow_pos.le
              linarith
            have hstep2 :
                (φ.Q0 : ℝ) ^ (n + 1) * (D n - ((n + 1 : ℕ) : ℝ) / (φ.r : ℝ) + 1) =
                  (φ.Q0 : ℝ) ^ (n + 1) *
                    (D (n + 1) - ((n + 1 : ℕ) : ℝ) / (φ.r : ℝ)) +
                  (φ.Q0 : ℝ) ^ (n + 1) - Kc := by
              rw [hDnext]
              nlinarith [hprod]
            linarith
          linarith
        -- combine inverse factor and sum
        calc B ^ (-((φ.Q0 ^ (n + 1) : ℕ) : ℝ)) *
              ‖∑ j ∈ Finset.range (min (n + 1) φ.r),
                φ.κ (j + 1) * φ.expCoeff (n - j) ^ (φ.Q0 ^ (j + 1))‖
            ≤ B ^ (-((φ.Q0 ^ (n + 1) : ℕ) : ℝ)) *
                B ^ ((φ.Q0 : ℝ) ^ (n + 1) *
                    (D (n + 1) - ((n + 1 : ℕ) : ℝ) / (φ.r : ℝ)) +
                  (φ.Q0 : ℝ) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left hsum_le (Real.rpow_pos_of_pos hBpos _).le
          _ = B ^ ((φ.Q0 : ℝ) ^ (n + 1) *
                (D (n + 1) - ((n + 1 : ℕ) : ℝ) / (φ.r : ℝ))) := by
              rw [← Real.rpow_add hBpos]
              congr 1
              rw [← Nat.cast_pow]
              ring
  -- final constant
  refine ⟨Kc * (1 - x)⁻¹, fun n => ?_⟩
  refine (hP n).trans ?_
  apply (Real.rpow_le_rpow_left_iff hB).mpr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hgeom : ∑ m ∈ Finset.range (n + 1), x ^ m ≤ (1 - x)⁻¹ := by
    have hx1 : 0 < 1 - x := by linarith
    have hmul := geom_sum_mul_neg x (n + 1)
    have hpow_nonneg : 0 ≤ x ^ (n + 1) := pow_nonneg hx_pos.le _
    have hle : (∑ m ∈ Finset.range (n + 1), x ^ m) * (1 - x) ≤ 1 := by
      rw [hmul]
      linarith
    have hle' : (∑ m ∈ Finset.range (n + 1), x ^ m) ≤ 1 / (1 - x) :=
      (le_div_iff₀ hx1).mpr hle
    simpa only [one_div] using hle'
  have hDle : D n ≤ Kc * (1 - x)⁻¹ := by
    simp only [D]
    exact mul_le_mul_of_nonneg_left hgeom hKc_nonneg
  linarith

/-- Helper for E2a: `m ≤ Q^m` when `2 ≤ Q`. -/
private lemma le_pow_of_two_le (Q : ℕ) (hQ : 2 ≤ Q) : ∀ m : ℕ, m ≤ Q ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
      have hQ0 : 0 < Q := by omega
      have hpos : 0 < Q ^ k := Nat.pow_pos hQ0
      have hstep : Q ^ k + 1 ≤ Q ^ k * Q := by nlinarith
      calc k + 1 ≤ Q ^ k + 1 := Nat.add_le_add_right ih 1
        _ ≤ Q ^ k * Q := hstep
        _ = Q ^ (k + 1) := by rw [pow_succ]

/-- Helper for E2a: for `B > 1` and `S ≥ 1`, `B^{C - m/r} S ≤ 1/2` eventually. -/
private lemma exists_M_rpow_mul_le_half {B C S : ℝ} {r : ℕ} (hB : 1 < B) (hr : 0 < r)
    (hS : 1 ≤ S) :
    ∃ M : ℕ, ∀ m ≥ M, B ^ (C - (m : ℝ) / (r : ℝ)) * S ≤ (1 / 2 : ℝ) := by
  have hB0 : 0 ≤ B := le_of_lt (lt_trans zero_lt_one hB)
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * S) hB
  obtain ⟨M, hM⟩ := exists_nat_ge ((r : ℝ) * (C + (k : ℝ) + 1))
  refine ⟨M, fun m hm => ?_⟩
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hm_ge : (r : ℝ) * (C + (k : ℝ) + 1) ≤ (m : ℝ) :=
    hM.trans (by exact_mod_cast hm)
  have hexp : C - (m : ℝ) / (r : ℝ) ≤ -((k : ℝ) + 1) := by
    have hdiv : C + (k : ℝ) + 1 ≤ (m : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hrpos]
      linarith
    linarith
  have hstep1 : B ^ (C - (m : ℝ) / (r : ℝ)) ≤ B ^ (-((k : ℝ) + 1)) :=
    (Real.rpow_le_rpow_left_iff hB).mpr hexp
  have hk1 : 2 * S ≤ B ^ (k + 1) := by
    calc 2 * S ≤ B ^ k := le_of_lt hk
      _ ≤ B ^ k * B := by
          have h1 : (1 : ℝ) ≤ B := le_of_lt hB
          have hpos : 0 < B ^ k := pow_pos (lt_trans zero_lt_one hB) k
          nlinarith
      _ = B ^ (k + 1) := by rw [pow_succ]
  have hinv : B ^ (-((k : ℝ) + 1)) = (B ^ (k + 1))⁻¹ := by
    have hcast : -((k : ℝ) + 1) = -(((k + 1 : ℕ)) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_neg hB0, Real.rpow_natCast]
  have hle_inv : B ^ (-((k : ℝ) + 1)) ≤ (2 * S)⁻¹ := by
    rw [hinv]
    exact (inv_le_inv₀ (pow_pos (lt_trans zero_lt_one hB) (k + 1))
      (by linarith)).mpr hk1
  calc B ^ (C - (m : ℝ) / (r : ℝ)) * S ≤ (2 * S)⁻¹ * S :=
        mul_le_mul_of_nonneg_right (hstep1.trans hle_inv) hSpos.le
    _ = (1 / 2 : ℝ) := by field_simp

/-- Helper for E2a: a nonnegative sequence eventually bounded by `(1/2)^{Q^m}` is summable. -/
private lemma summable_of_eventually_le_half_pow {Q : ℕ} (hQ : 2 ≤ Q) {f : ℕ → ℝ}
    (hf : ∀ m, 0 ≤ f m) {M : ℕ} (hle : ∀ m ≥ M, f m ≤ (1 / 2 : ℝ) ^ (Q ^ m)) :
    Summable f := by
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htail : Summable (fun k : ℕ => f (k + M)) := by
    refine Summable.of_nonneg_of_le (fun k => hf (k + M)) ?_ hgeom
    intro k
    calc f (k + M) ≤ (1 / 2 : ℝ) ^ (Q ^ (k + M)) := hle (k + M) (by omega)
      _ ≤ (1 / 2 : ℝ) ^ (k + M) := by
          refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
          exact le_pow_of_two_le Q hQ (k + M)
      _ ≤ (1 / 2 : ℝ) ^ k := by
          refine pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact (summable_nat_add_iff M).mp htail

/-- Helper for E2a: move a natural exponent into the exponent of a real power. -/
private lemma rpow_mul_natCast_eq (B C : ℝ) (hB : 0 ≤ B) (Q m : ℕ) :
    B ^ ((Q : ℝ) ^ m * C) = (B ^ C) ^ (Q ^ m) := by
  rw [← Real.rpow_natCast (B ^ C) (Q ^ m), ← Real.rpow_mul hB]
  congr 1
  rw [← Nat.cast_pow]
  ring

/-- Helper for E2a: the norm sequence `m ↦ ‖a m‖ S^{Q^m}` is summable (`S ≥ 1`). -/
private lemma summable_norm_mul_pow_of_growth {Q r : ℕ} (hQ : 2 ≤ Q) (hr : 0 < r)
    {a : ℕ → K} {C : ℝ}
    (ha : ∀ m, ‖a m‖ ≤ (Fintype.card Fq : ℝ) ^ ((Q : ℝ) ^ m * (C - m / r)))
    {S : ℝ} (hS : 1 ≤ S) :
    Summable (fun m => ‖a m‖ * S ^ (Q ^ m)) := by
  set B : ℝ := (Fintype.card Fq : ℝ) with hBdef
  have hB : 1 < B := by
    rw [hBdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hB0 : 0 ≤ B := le_of_lt (lt_trans zero_lt_one hB)
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  obtain ⟨M, hM⟩ := exists_M_rpow_mul_le_half (B := B) (C := C) (S := S) hB hr hS
  refine summable_of_eventually_le_half_pow (Q := Q) hQ (M := M)
    (f := fun m => ‖a m‖ * S ^ (Q ^ m))
    (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hSpos.le _)) ?_
  intro m hm
  have h1 : ‖a m‖ ≤ B ^ ((Q : ℝ) ^ m * (C - (m : ℝ) / (r : ℝ))) := by
    rw [hBdef]
    exact ha m
  have hpow : B ^ ((Q : ℝ) ^ m * (C - (m : ℝ) / (r : ℝ))) =
      (B ^ (C - (m : ℝ) / (r : ℝ))) ^ (Q ^ m) :=
    rpow_mul_natCast_eq B (C - (m : ℝ) / (r : ℝ)) hB0 Q m
  have hbase : B ^ (C - (m : ℝ) / (r : ℝ)) * S ≤ (1 / 2 : ℝ) := hM m hm
  calc ‖a m‖ * S ^ (Q ^ m)
      ≤ B ^ ((Q : ℝ) ^ m * (C - (m : ℝ) / (r : ℝ))) * S ^ (Q ^ m) :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hSpos.le _)
    _ = (B ^ (C - (m : ℝ) / (r : ℝ)) * S) ^ (Q ^ m) := by
        rw [hpow, ← mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ (Q ^ m) := by
        refine pow_le_pow_left₀ ?_ hbase (Q ^ m)
        exact mul_nonneg (Real.rpow_nonneg hB0 _) hSpos.le

/-- Helper for E2a: `K` has prime characteristic from `CharP K p`. -/
private lemma natPrime_of_charP {Fq : Type*} [Field Fq] [Fintype Fq] {K : Type*} [NormedField K]
    [Algebra (RatFunc Fq) K] {p : ℕ} [CharP K p] : Nat.Prime p := by
  have hKR : CharP (RatFunc Fq) p := (Algebra.charP_iff (RatFunc Fq) K p).mpr ‹CharP K p›
  have hFp : CharP Fq p := (Algebra.charP_iff Fq (RatFunc Fq) p).mpr hKR
  have heq : p = ringChar Fq := CharP.eq Fq hFp (ringChar.charP Fq)
  rw [heq]
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  exact Or.resolve_right (CharP.char_is_prime_or_zero Fq (ringChar Fq))
    (CharP.char_ne_zero_of_finite Fq (ringChar Fq))

/-- E2a. Generic entireness: a coefficient sequence with `‖a_m‖ ≤ q^{Q^m(C - m/r)}` gives a
summable additive series at every point. -/
theorem summable_addConst_of_growth {Q r : ℕ} (hQ : 2 ≤ Q) (hr : 0 < r) {a : ℕ → K} {C : ℝ}
    (ha : ∀ m, ‖a m‖ ≤ (Fintype.card Fq : ℝ) ^ ((Q : ℝ) ^ m * (C - m / r))) (z : K) :
    Summable (fun m => a m * z ^ (Q ^ m)) := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  set B : ℝ := (Fintype.card Fq : ℝ) with hBdef
  have hB : 1 < B := by
    rw [hBdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hB0 : 0 ≤ B := le_of_lt (lt_trans zero_lt_one hB)
  have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
  set S : ℝ := max ‖z‖ 1 with hSdef
  have hS : 1 ≤ S := le_max_right _ _
  obtain ⟨M, hM⟩ := exists_M_rpow_mul_le_half (B := B) (C := C) (S := S) hB hr hS
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      ‖a m * z ^ (Q ^ m)‖ ≤ (1 / 2 : ℝ) ^ (Q ^ m) := by
    filter_upwards [Filter.eventually_ge_atTop M] with m hm
    rw [norm_mul, norm_pow]
    have h1 : ‖a m‖ ≤ B ^ ((Q : ℝ) ^ m * (C - (m : ℝ) / (r : ℝ))) := by
      rw [hBdef]
      exact ha m
    have hpow : B ^ ((Q : ℝ) ^ m * (C - (m : ℝ) / (r : ℝ))) =
        (B ^ (C - (m : ℝ) / (r : ℝ))) ^ (Q ^ m) :=
      rpow_mul_natCast_eq B (C - (m : ℝ) / (r : ℝ)) hB0 Q m
    have hbase : B ^ (C - (m : ℝ) / (r : ℝ)) * ‖z‖ ≤ (1 / 2 : ℝ) := by
      have hle_max : ‖z‖ ≤ S := le_max_left _ _
      calc B ^ (C - (m : ℝ) / (r : ℝ)) * ‖z‖
          ≤ B ^ (C - (m : ℝ) / (r : ℝ)) * S :=
            mul_le_mul_of_nonneg_left hle_max (Real.rpow_nonneg hB0 _)
        _ ≤ 1 / 2 := hM m hm
    calc ‖a m‖ * ‖z‖ ^ (Q ^ m)
        ≤ B ^ ((Q : ℝ) ^ m * (C - (m : ℝ) / (r : ℝ))) * ‖z‖ ^ (Q ^ m) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hz_nonneg _)
      _ = (B ^ (C - (m : ℝ) / (r : ℝ)) * ‖z‖) ^ (Q ^ m) := by
          rw [hpow, ← mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ (Q ^ m) := by
          refine pow_le_pow_left₀ ?_ hbase (Q ^ m)
          exact mul_nonneg (Real.rpow_nonneg hB0 _) hz_nonneg
  have hhalf : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (Q ^ m)) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (f := fun m : ℕ => (1 / 2 : ℝ) ^ (Q ^ m))
      (g := fun m : ℕ => (1 / 2 : ℝ) ^ m)
      (Filter.Eventually.of_forall fun m => pow_nonneg (by norm_num) _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    filter_upwards with m
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    exact le_pow_of_two_le Q hQ m
  exact squeeze_zero' (f := fun m : ℕ => ‖a m * z ^ (Q ^ m)‖)
    (g := fun m : ℕ => (1 / 2 : ℝ) ^ (Q ^ m))
    (Filter.Eventually.of_forall fun m => norm_nonneg _) hev hhalf

/-- E2b. Growth bounds for the frozen coefficient sequences (so all observations are entire). -/
theorem exists_growth_colCoeff (a j : ℕ) :
    ∃ C : ℝ, ∀ m, ‖φ.colCoeff a j m‖ ≤
      (Fintype.card Fq : ℝ) ^ ((φ.Q0 : ℝ) ^ m * (C - m / φ.r)) := by
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  refine ⟨C₂ - ((a + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) / (φ.r : ℝ), fun m => ?_⟩
  have hK := ‹KinfAlg Fq K›
  set B : ℝ := (Fintype.card Fq : ℝ) with hBdef
  have hB : 1 < B := by
    rw [hBdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hBpos : 0 < B := lt_trans zero_lt_one hB
  have hB0 : 0 ≤ B := le_of_lt hBpos
  unfold DrinfeldData.colCoeff
  by_cases hm : j + 1 ≤ m
  · rw [if_pos hm]
    have hmpos : 1 ≤ m := by omega
    set n : ℕ := m - (j + 1) with hndef
    have hnm : n + (j + 1) = m := by omega
    rw [norm_div, norm_pow, norm_pow]
    have hdennorm : ‖theta Fq K ^ (φ.Q0 ^ m) - theta Fq K‖ = B ^ ((φ.Q0 : ℝ) ^ m) := by
      rw [norm_theta_pow_sub_theta (φ := φ) (n := m) hmpos, ← hBdef, Nat.cast_pow]
    rw [hdennorm]
    set Xe : ℝ := (φ.Q0 : ℝ) ^ m with hXdef
    have hdenpos : 0 < (B ^ Xe) ^ (a + 1) :=
      pow_pos (Real.rpow_pos_of_pos hBpos _) _
    refine (div_le_iff₀ hdenpos).mpr ?_
    have hnum : ‖φ.expCoeff n‖ ^ (φ.Q0 ^ (j + 1)) ≤
        B ^ (Xe * (C₂ - (n : ℝ) / (φ.r : ℝ))) := by
      have h1 : ‖φ.expCoeff n‖ ≤
          B ^ ((φ.Q0 : ℝ) ^ n * (C₂ - (n : ℝ) / (φ.r : ℝ))) := by
        rw [hBdef]
        exact hC₂ n
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 (φ.Q0 ^ (j + 1))
      refine h2.trans_eq ?_
      rw [← Real.rpow_natCast (B ^ ((φ.Q0 : ℝ) ^ n * (C₂ - (n : ℝ) / (φ.r : ℝ))))
        (φ.Q0 ^ (j + 1))]
      rw [← Real.rpow_mul hB0]
      congr 1
      have hcastj : ((φ.Q0 ^ (j + 1) : ℕ) : ℝ) = (φ.Q0 : ℝ) ^ (j + 1) :=
        Nat.cast_pow (φ.Q0) (j + 1)
      rw [hcastj]
      have hpow : ((φ.Q0 : ℝ) ^ n) * ((φ.Q0 : ℝ) ^ (j + 1)) = Xe := by
        rw [hXdef, ← pow_add, hnm]
      calc ((φ.Q0 : ℝ) ^ n * (C₂ - (n : ℝ) / (φ.r : ℝ))) * ((φ.Q0 : ℝ) ^ (j + 1)) =
          ((φ.Q0 : ℝ) ^ n * (φ.Q0 : ℝ) ^ (j + 1)) * (C₂ - (n : ℝ) / (φ.r : ℝ)) := by ring
        _ = _ := by rw [hpow]
    refine hnum.trans ?_
    have hRHS : B ^ (Xe * (C₂ - (n : ℝ) / (φ.r : ℝ))) =
        B ^ (Xe * ((C₂ - ((a + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) / (φ.r : ℝ)) -
            (m : ℝ) / (φ.r : ℝ))) * (B ^ Xe) ^ (a + 1) := by
      rw [← Real.rpow_natCast (B ^ Xe) (a + 1), ← Real.rpow_mul hB0, ← Real.rpow_add hBpos]
      congr 1
      have hmcast : (m : ℝ) = (n : ℝ) + ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnm.symm
      have hrne : (φ.r : ℝ) ≠ 0 := by exact_mod_cast φ.r_pos.ne'
      rw [hmcast]
      field_simp
      ring
    rw [← hRHS]
  · rw [if_neg hm]
    simp only [norm_zero]
    exact (Real.rpow_pos_of_pos hBpos _).le

/-- Helper for E2b: `‖θ⁻¹‖ = q⁻¹`. -/
private lemma norm_theta_inv : ‖(theta Fq K)⁻¹‖ = ((Fintype.card Fq : ℝ))⁻¹ := by
  rw [norm_inv, (‹KinfAlg Fq K›).norm_theta]

theorem exists_growth_funCoeff (b : ℕ) :
    ∃ C : ℝ, ∀ m, ‖φ.funCoeff b m‖ ≤
      (Fintype.card Fq : ℝ) ^ ((φ.Q0 : ℝ) ^ m * (C - m / φ.r)) := by
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  refine ⟨C₂ - ((b + 1 : ℕ) : ℝ), fun m => ?_⟩
  have hK := ‹KinfAlg Fq K›
  set B : ℝ := (Fintype.card Fq : ℝ) with hBdef
  have hB : 1 < B := by
    rw [hBdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hBpos : 0 < B := lt_trans zero_lt_one hB
  have hB0 : 0 ≤ B := le_of_lt hBpos
  unfold DrinfeldData.funCoeff
  rw [norm_mul, norm_pow, norm_inv, hK.norm_theta]
  rw [← hBdef]
  have hinvpow : (B⁻¹) ^ ((b + 1) * φ.Q0 ^ m) =
      B ^ (-(((b + 1) * φ.Q0 ^ m : ℕ) : ℝ)) := by
    rw [inv_pow]
    have := Real.rpow_neg hB0 ((((b + 1) * φ.Q0 ^ m : ℕ)) : ℝ)
    rw [Real.rpow_natCast] at this
    exact this.symm
  rw [hinvpow]
  have h1 : ‖φ.expCoeff m‖ ≤
      B ^ ((φ.Q0 : ℝ) ^ m * (C₂ - (m : ℝ) / (φ.r : ℝ))) := by
    rw [hBdef]
    exact hC₂ m
  calc ‖φ.expCoeff m‖ * B ^ (-(((b + 1) * φ.Q0 ^ m : ℕ) : ℝ))
      ≤ B ^ ((φ.Q0 : ℝ) ^ m * (C₂ - (m : ℝ) / (φ.r : ℝ))) *
          B ^ (-(((b + 1) * φ.Q0 ^ m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hB0 _)
    _ = B ^ ((φ.Q0 : ℝ) ^ m * (C₂ - (m : ℝ) / (φ.r : ℝ)) +
          (-(((b + 1) * φ.Q0 ^ m : ℕ) : ℝ))) := by
        rw [← Real.rpow_add hBpos]
    _ = B ^ ((φ.Q0 : ℝ) ^ m *
          ((C₂ - ((b + 1 : ℕ) : ℝ)) - (m : ℝ) / (φ.r : ℝ))) := by
        congr 1
        push_cast
        ring

include Fq in
/-- E2c. Additivity of additive series (`Q` a power of the characteristic, summable inputs).
(Fixed 2026-12-22 after pyxis's report: `include Fq` so that `KinfAlg Fq K` forces positive
characteristic; the earlier elaboration dropped it and was false in characteristic 0.) -/
theorem addConst_add {p : ℕ} [CharP K p] {Q : ℕ} (hQ : ∃ k, Q = p ^ k) {a : ℕ → K} {x y : K}
    (hx : Summable (fun m => a m * x ^ (Q ^ m))) (hy : Summable (fun m => a m * y ^ (Q ^ m))) :
    addConst Q a (x + y) = addConst Q a x + addConst Q a y := by
  haveI : Fact (Nat.Prime p) := ⟨natPrime_of_charP (Fq := Fq) (K := K)⟩
  obtain ⟨k, rfl⟩ := hQ
  unfold addConst
  calc ∑' m, a m * (x + y) ^ ((p ^ k) ^ m)
      = ∑' m, (a m * x ^ ((p ^ k) ^ m) + a m * y ^ ((p ^ k) ^ m)) := by
        refine tsum_congr fun m => ?_
        have hpow : (x + y) ^ ((p ^ k) ^ m) = x ^ ((p ^ k) ^ m) + y ^ ((p ^ k) ^ m) := by
          rw [← pow_mul, add_pow_char_pow x y p (k * m), pow_mul]
        rw [hpow, mul_add]
    _ = (∑' m, a m * x ^ ((p ^ k) ^ m)) + ∑' m, a m * y ^ ((p ^ k) ^ m) :=
        Summable.tsum_add hx hy

/-- Helper for E2d: `‖x^N - y^N‖ ≤ ‖x - y‖ R^{N-1}` on the disc `‖·‖ ≤ R`. -/
private lemma norm_pow_sub_pow_le {Fq : Type*} [Field Fq] [Fintype Fq] {K : Type*} [NormedField K]
    [Algebra (RatFunc Fq) K] [KinfAlg Fq K] {x y : K} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hR : 0 ≤ R) (N : ℕ) :
    ‖x ^ N - y ^ N‖ ≤ ‖x - y‖ * R ^ (N - 1) := by
  haveI : IsUltrametricDist K := ‹KinfAlg Fq K›.ultrametric
  have hfactor : x ^ N - y ^ N =
      (x - y) * ∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i) :=
    ((Commute.all x y).mul_geom_sum₂ N).symm
  rw [hfactor, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hN : N = 0
  · subst hN
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    exact pow_nonneg hR 0
  · have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    have hsum_bound :
        ‖∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i)‖ ≤ R ^ (N - 1) := by
      refine norm_sum_le_of_forall_le _ _ (pow_nonneg hR _) ?_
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

/-- E2d. Lipschitz bound on discs for entire additive series. -/
theorem exists_lipschitz_addConst {Q r : ℕ} (hQ : 2 ≤ Q) (hr : 0 < r) {a : ℕ → K} {C : ℝ}
    (ha : ∀ m, ‖a m‖ ≤ (Fintype.card Fq : ℝ) ^ ((Q : ℝ) ^ m * (C - m / r))) (R : ℝ) :
    ∃ Λ : ℝ, ∀ x y : K, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖addConst Q a x - addConst Q a y‖ ≤ Λ * ‖x - y‖ := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  by_cases hR : 0 ≤ R
  swap
  · refine ⟨0, fun x y hx _ => ?_⟩
    exfalso
    have := norm_nonneg x
    linarith
  set S : ℝ := max R 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hRleS : R ≤ S := le_max_left _ _
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hsumm : Summable (fun m => ‖a m‖ * S ^ (Q ^ m)) :=
    summable_norm_mul_pow_of_growth hQ hr ha hS1
  refine ⟨∑' m, ‖a m‖ * S ^ (Q ^ m), fun x y hx hy => ?_⟩
  have hxsum := summable_addConst_of_growth hQ hr ha x
  have hysum := summable_addConst_of_growth hQ hr ha y
  have hdiff : addConst Q a x - addConst Q a y =
      ∑' m, a m * (x ^ (Q ^ m) - y ^ (Q ^ m)) := by
    unfold addConst
    rw [← hxsum.tsum_sub hysum]
    refine tsum_congr fun m => ?_
    ring
  rw [hdiff]
  have hgbound : ∀ m : ℕ, ‖a m * (x ^ (Q ^ m) - y ^ (Q ^ m))‖ ≤
      (‖a m‖ * S ^ (Q ^ m)) * ‖x - y‖ := by
    intro m
    set N : ℕ := Q ^ m with hNdef
    have hNpos : 1 ≤ N := by
      have : 0 < Q := by omega
      exact Nat.one_le_pow m Q this
    rw [norm_mul]
    have hp := norm_pow_sub_pow_le (Fq := Fq) (K := K) (R := R) hx hy hR N
    have hSR : R ^ (N - 1) ≤ S ^ N := by
      rcases le_or_gt R 1 with hle1 | hgt1
      · have hSone : S = 1 := max_eq_right hle1
        rw [hSone, one_pow]
        exact pow_le_one₀ hR hle1
      · have hS' : S = R := max_eq_left (le_of_lt hgt1)
        rw [hS']
        exact pow_le_pow_right₀ (le_of_lt hgt1) (Nat.sub_le N 1)
    calc ‖a m‖ * ‖x ^ N - y ^ N‖
        ≤ ‖a m‖ * (‖x - y‖ * R ^ (N - 1)) :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ ‖a m‖ * (‖x - y‖ * S ^ N) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hSR (norm_nonneg _)
      _ = (‖a m‖ * S ^ N) * ‖x - y‖ := by ring
  have hHasSum : HasSum (fun m : ℕ => (‖a m‖ * S ^ (Q ^ m)) * ‖x - y‖)
      ((∑' m, ‖a m‖ * S ^ (Q ^ m)) * ‖x - y‖) :=
    HasSum.mul_right _ hsumm.hasSum
  exact tsum_of_norm_bounded hHasSum hgbound

/-- Helper for E3: the tail coefficients of `e_φ(u) - u`. -/
noncomputable def tailCoeff (ψ : DrinfeldData Fq K) : ℕ → K :=
  fun m => if m = 0 then 0 else ψ.expCoeff m

/-- Helper for E3: growth bound for `tailCoeff`. -/
private lemma exists_growth_tailCoeff :
    ∃ C : ℝ, ∀ m, ‖tailCoeff φ m‖ ≤
      (Fintype.card Fq : ℝ) ^ ((φ.Q0 : ℝ) ^ m * (C - m / φ.r)) := by
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  refine ⟨C₂, fun m => ?_⟩
  have hB0 : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
    have := Fintype.one_lt_card (α := Fq)
    exact_mod_cast (by omega : 0 < Fintype.card Fq)
  unfold tailCoeff
  by_cases hm : m = 0
  · simp only [hm, if_true, norm_zero]
    exact (Real.rpow_pos_of_pos hB0 _).le
  · simp only [hm, if_false]
    exact hC₂ m

/-- Helper for E3: the norms of `expCoeff` are summable. -/
private lemma summable_norm_expCoeff : Summable (fun m => ‖φ.expCoeff m‖) := by
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  have h := summable_norm_mul_pow_of_growth (Q := φ.Q0) (r := φ.r)
    (two_le_Q0 (φ := φ)) φ.r_pos (a := φ.expCoeff) (C := C₂) hC₂ (S := 1) le_rfl
  simpa using h

/-- Helper for E3: `e_φ(u) = u + ∑' m, tailCoeff m u^{Q₀^m}`. -/
private lemma expVal_eq (u : K) :
    φ.expVal u = u + addConst φ.Q0 (tailCoeff φ) u := by
  have hQ : 2 ≤ φ.Q0 := two_le_Q0 (φ := φ)
  have hr : 0 < φ.r := φ.r_pos
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  have hsum_f : Summable (fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m)) :=
    summable_addConst_of_growth hQ hr hC₂ u
  have hsum_h : Summable (fun m : ℕ => if m = 0 then u else (0 : K)) := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro m hm
    have : m ≠ 0 := by simpa using hm
    simp [this]
  have hsum_g : Summable (fun m => tailCoeff φ m * u ^ (φ.Q0 ^ m)) := by
    refine (hsum_f.sub hsum_h).congr ?_
    intro m
    unfold tailCoeff
    by_cases hm : m = 0
    · subst hm
      have hc0 : φ.expCoeff 0 = 1 := by rw [DrinfeldData.expCoeff]
      simp [hc0]
    · simp [hm]
  have hpoint : ∀ m : ℕ, φ.expCoeff m * u ^ (φ.Q0 ^ m) =
      tailCoeff φ m * u ^ (φ.Q0 ^ m) + (if m = 0 then u else (0 : K)) := by
    intro m
    unfold tailCoeff
    by_cases hm : m = 0
    · subst hm
      have hc0 : φ.expCoeff 0 = 1 := by rw [DrinfeldData.expCoeff]
      simp [hc0]
    · simp [hm]
  have htsum_h : ∑' m : ℕ, (if m = 0 then u else (0 : K)) = u := by
    rw [tsum_eq_single 0]
    · simp
    · intro b hb
      simp [hb]
  rw [DrinfeldData.expVal]
  unfold addConst
  calc ∑' m, φ.expCoeff m * u ^ (φ.Q0 ^ m)
      = ∑' m, (tailCoeff φ m * u ^ (φ.Q0 ^ m) + (if m = 0 then u else (0 : K))) :=
        tsum_congr hpoint
    _ = (∑' m, tailCoeff φ m * u ^ (φ.Q0 ^ m)) +
          ∑' m, (if m = 0 then u else (0 : K)) :=
        Summable.tsum_add hsum_g hsum_h
    _ = u + ∑' m, tailCoeff φ m * u ^ (φ.Q0 ^ m) := by rw [htsum_h, add_comm]

/-- Helper for E3: `g(x) - g(y) = ∑' m, tailCoeff m (x^{Q₀^m} - y^{Q₀^m})`. -/
private lemma addConst_tail_sub (x y : K) :
    addConst φ.Q0 (tailCoeff φ) x - addConst φ.Q0 (tailCoeff φ) y =
      ∑' m, tailCoeff φ m * (x ^ (φ.Q0 ^ m) - y ^ (φ.Q0 ^ m)) := by
  obtain ⟨C, hC⟩ := exists_growth_tailCoeff (φ := φ)
  have hx := summable_addConst_of_growth (two_le_Q0 (φ := φ)) φ.r_pos hC x
  have hy := summable_addConst_of_growth (two_le_Q0 (φ := φ)) φ.r_pos hC y
  unfold addConst
  rw [← hx.tsum_sub hy]
  refine tsum_congr fun m => ?_
  ring

/-- Helper for E3: Lipschitz bound for `g(x) = e_φ(x) - x` on the disc `‖·‖ ≤ ρ`, `ρ ≤ 1`. -/
private lemma tail_lipschitz (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∀ x y : K, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
      ‖addConst φ.Q0 (tailCoeff φ) x - addConst φ.Q0 (tailCoeff φ) y‖ ≤
        ((∑' m, ‖φ.expCoeff m‖) * ρ ^ (φ.Q0 - 1)) * ‖x - y‖ := by
  intro x y hx hy
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  rw [addConst_tail_sub]
  set C : ℝ := ∑' m, ‖φ.expCoeff m‖ with hCdef
  have hsum_norm : Summable (fun m => ‖φ.expCoeff m‖) := summable_norm_expCoeff (φ := φ)
  have hHasSum_base : HasSum (fun m => ‖φ.expCoeff m‖ * ρ ^ (φ.Q0 - 1))
      (C * ρ ^ (φ.Q0 - 1)) := hsum_norm.hasSum.mul_right _
  have hHasSum := hHasSum_base.mul_right ‖x - y‖
  have hgbound : ∀ m : ℕ,
      ‖tailCoeff φ m * (x ^ (φ.Q0 ^ m) - y ^ (φ.Q0 ^ m))‖ ≤
        (‖φ.expCoeff m‖ * ρ ^ (φ.Q0 - 1)) * ‖x - y‖ := by
    intro m
    by_cases hm : m = 0
    · subst hm
      have htail0 : tailCoeff φ 0 = 0 := by simp [tailCoeff]
      rw [htail0, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le _)) (norm_nonneg _)
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [norm_mul]
      have htail : ‖tailCoeff φ m‖ ≤ ‖φ.expCoeff m‖ := by
        unfold tailCoeff
        simp [hm]
      have hpow : ‖x ^ (φ.Q0 ^ m) - y ^ (φ.Q0 ^ m)‖ ≤
          ‖x - y‖ * ρ ^ (φ.Q0 ^ m - 1) :=
        norm_pow_sub_pow_le (Fq := Fq) (K := K) (R := ρ) hx hy hρ0.le (φ.Q0 ^ m)
      have hpowN_ge : φ.Q0 - 1 ≤ φ.Q0 ^ m - 1 := by
        have hQge : φ.Q0 ≤ φ.Q0 ^ m := by
          calc φ.Q0 = φ.Q0 ^ 1 := (pow_one _).symm
            _ ≤ φ.Q0 ^ m := Nat.pow_le_pow_right (by have := two_le_Q0 (φ := φ); omega) hm1
        omega
      have hstep : ρ ^ (φ.Q0 ^ m - 1) ≤ ρ ^ (φ.Q0 - 1) :=
        pow_le_pow_of_le_one hρ0.le hρ1 hpowN_ge
      calc ‖tailCoeff φ m‖ * ‖x ^ (φ.Q0 ^ m) - y ^ (φ.Q0 ^ m)‖
          ≤ ‖φ.expCoeff m‖ * (‖x - y‖ * ρ ^ (φ.Q0 ^ m - 1)) :=
            mul_le_mul htail hpow (norm_nonneg _) (norm_nonneg _)
        _ = (‖φ.expCoeff m‖ * ρ ^ (φ.Q0 ^ m - 1)) * ‖x - y‖ := by ring
        _ ≤ (‖φ.expCoeff m‖ * ρ ^ (φ.Q0 - 1)) * ‖x - y‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
  exact tsum_of_norm_bounded hHasSum hgbound

/-- E3. Local inverse (lines 211–212): on a small disc `e_φ` is an isometric bijection. -/
theorem exists_local_isometry :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ x y : K, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖φ.expVal x - φ.expVal y‖ = ‖x - y‖) ∧
      (∀ v : K, ‖v‖ ≤ ρ → ∃ x : K, ‖x‖ ≤ ρ ∧ φ.expVal x = v) := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  set C : ℝ := ∑' m, ‖φ.expCoeff m‖ with hCdef
  have hC0 : 0 ≤ C := tsum_nonneg fun m => norm_nonneg _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  set ρ : ℝ := (1 / 2 : ℝ) ^ n with hρdef
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hQ2 : 2 ≤ φ.Q0 := two_le_Q0 (φ := φ)
  have hρpow_le : ρ ^ (φ.Q0 - 1) ≤ ρ := by
    rw [hρdef, ← pow_mul]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have hQ1 : 1 ≤ φ.Q0 - 1 := by omega
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * (φ.Q0 - 1) := Nat.mul_le_mul_left n hQ1
  have hc_lt : C * ρ ^ (φ.Q0 - 1) < 1 := by
    calc C * ρ ^ (φ.Q0 - 1) ≤ C * ρ := mul_le_mul_of_nonneg_left hρpow_le hC0
      _ < 2 ^ n * ρ := mul_lt_mul_of_pos_right hn hρ0
      _ = 2 ^ n * (1 / 2 : ℝ) ^ n := by rw [hρdef]
      _ = (2 * (1 / 2 : ℝ)) ^ n := by rw [mul_pow]
      _ = 1 := by norm_num
  have hc_nonneg : 0 ≤ C * ρ ^ (φ.Q0 - 1) :=
    mul_nonneg hC0 (pow_nonneg hρ0.le _)
  have hiso : ∀ x y : K, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
      ‖φ.expVal x - φ.expVal y‖ = ‖x - y‖ := by
    intro x y hx hy
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hdist_pos : 0 < ‖x - y‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hlip := tail_lipschitz (φ := φ) ρ hρ0 hρ1 x y hx hy
      have hlt :
          ‖addConst φ.Q0 (tailCoeff φ) x - addConst φ.Q0 (tailCoeff φ) y‖ < ‖x - y‖ := by
        calc ‖addConst φ.Q0 (tailCoeff φ) x - addConst φ.Q0 (tailCoeff φ) y‖
            ≤ (C * ρ ^ (φ.Q0 - 1)) * ‖x - y‖ := hlip
          _ < 1 * ‖x - y‖ := mul_lt_mul_of_pos_right hc_lt hdist_pos
          _ = ‖x - y‖ := one_mul _
      have hneq : ‖x - y‖ ≠
          ‖addConst φ.Q0 (tailCoeff φ) x - addConst φ.Q0 (tailCoeff φ) y‖ := ne_of_gt hlt
      have heq : φ.expVal x - φ.expVal y =
          (x - y) + (addConst φ.Q0 (tailCoeff φ) x - addConst φ.Q0 (tailCoeff φ) y) := by
        rw [expVal_eq (φ := φ) x, expVal_eq (φ := φ) y]
        ring
      rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hneq,
        max_eq_left hlt.le]
  have hg0 : addConst φ.Q0 (tailCoeff φ) 0 = 0 := by
    unfold addConst
    have hzero : (fun m => tailCoeff φ m * (0 : K) ^ (φ.Q0 ^ m)) = fun _ => 0 := by
      funext m
      have hQpos : 0 < φ.Q0 := by omega
      have hpowpos : 0 < φ.Q0 ^ m := Nat.pow_pos hQpos
      unfold tailCoeff
      by_cases hm : m = 0
      · subst hm
        simp
      · simp [hm, zero_pow hpowpos.ne']
    rw [hzero, tsum_zero]
  have hsurj : ∀ v : K, ‖v‖ ≤ ρ → ∃ x : K, ‖x‖ ≤ ρ ∧ φ.expVal x = v := by
    intro v hv
    let s : Set K := Metric.closedBall (0 : K) ρ
    have hmem_iff : ∀ x : K, x ∈ s ↔ ‖x‖ ≤ ρ := by
      intro x
      simp only [s, Metric.mem_closedBall, dist_zero_right]
    have h0mem : (0 : K) ∈ s := by
      rw [hmem_iff]
      simpa using hρ0.le
    have hFmem : Set.MapsTo (fun x => v - addConst φ.Q0 (tailCoeff φ) x) s s := by
      intro x hx
      rw [hmem_iff] at hx ⊢
      have hlip := tail_lipschitz (φ := φ) ρ hρ0 hρ1 x 0 hx (by simpa using hρ0.le)
      rw [← hCdef, hg0] at hlip
      have hgx_le : ‖addConst φ.Q0 (tailCoeff φ) x‖ ≤ ρ := by
        calc ‖addConst φ.Q0 (tailCoeff φ) x‖
            ≤ (C * ρ ^ (φ.Q0 - 1)) * ‖x‖ := by simpa using hlip
          _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg x) hc_lt.le
          _ ≤ ρ := hx
      calc ‖v - addConst φ.Q0 (tailCoeff φ) x‖
          = ‖v + (-(addConst φ.Q0 (tailCoeff φ) x))‖ := by rw [sub_eq_add_neg]
        _ ≤ max ‖v‖ ‖-(addConst φ.Q0 (tailCoeff φ) x)‖ :=
            IsUltrametricDist.norm_add_le_max _ _
        _ = max ‖v‖ ‖addConst φ.Q0 (tailCoeff φ) x‖ := by rw [norm_neg]
        _ ≤ ρ := max_le hv hgx_le
    let Knn : NNReal := ⟨C * ρ ^ (φ.Q0 - 1), hc_nonneg⟩
    have hKnn_lt : Knn < 1 := by
      rw [← NNReal.coe_lt_coe]
      show C * ρ ^ (φ.Q0 - 1) < 1
      exact hc_lt
    let Fs : s → s := fun a => ⟨v - addConst φ.Q0 (tailCoeff φ) a.1, hFmem a.2⟩
    have hFs_lip : LipschitzWith Knn Fs := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      have ha : ‖a.1‖ ≤ ρ := (hmem_iff a.1).mp a.2
      have hb : ‖b.1‖ ≤ ρ := (hmem_iff b.1).mp b.2
      have hlip := tail_lipschitz (φ := φ) ρ hρ0 hρ1 a.1 b.1 ha hb
      have hdist : dist (Fs a) (Fs b) =
          ‖addConst φ.Q0 (tailCoeff φ) a.1 - addConst φ.Q0 (tailCoeff φ) b.1‖ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        have hneg : (Fs a).1 - (Fs b).1 =
            -(addConst φ.Q0 (tailCoeff φ) a.1 - addConst φ.Q0 (tailCoeff φ) b.1) := by
          simp only [Fs]
          ring
        rw [hneg, norm_neg]
      have hdistab : dist a b = ‖a.1 - b.1‖ := by
        rw [Subtype.dist_eq, dist_eq_norm]
      rw [hdist, hdistab]
      rw [← hCdef] at hlip
      exact hlip
    have hcontr : ContractingWith Knn Fs := ⟨hKnn_lt, hFs_lip⟩
    haveI : CompleteSpace s :=
      (Metric.isClosed_closedBall (x := (0 : K)) (ε := ρ)).isComplete.completeSpace_coe
    obtain ⟨a, hafix, _⟩ := hcontr.exists_fixedPoint ⟨0, h0mem⟩ (by
      rw [edist_dist]
      exact ENNReal.ofReal_ne_top)
    refine ⟨a.1, (hmem_iff a.1).mp a.2, ?_⟩
    have hval : v - addConst φ.Q0 (tailCoeff φ) a.1 = a.1 := by
      have := congrArg Subtype.val hafix
      simpa [Fs] using this
    have hsum_eq : a.1 + addConst φ.Q0 (tailCoeff φ) a.1 = v := by
      have h := congrArg (fun z => z + addConst φ.Q0 (tailCoeff φ) a.1) hval
      simpa using h.symm
    rw [expVal_eq (φ := φ) a.1, hsum_eq]
  exact ⟨ρ, hρ0, hiso, hsurj⟩

/-- Helper for E4a: norm of the inverse of `θ^{Q₀^m}`. -/
private lemma norm_theta_pow_inv (m : ℕ) :
    ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ =
      ((Fintype.card Fq : ℝ) ^ (φ.Q0 ^ m))⁻¹ := by
  have hK := ‹KinfAlg Fq K›
  rw [norm_inv, norm_pow, hK.norm_theta]

/-- Helper for E4a: `‖τ (θ^{Q₀^m})⁻¹‖ < 1` when `‖τ‖ < q`. -/
private lemma norm_tau_mul_theta_inv_lt_one (τ : K) (hτ : ‖τ‖ < Fintype.card Fq) (m : ℕ) :
    ‖τ * (theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ < 1 := by
  have hK := ‹KinfAlg Fq K›
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  set N := φ.Q0 ^ m with hNdef
  have hNpos : 0 < N := by
    rw [hNdef]
    exact Nat.pow_pos (by have := two_le_Q0 (φ := φ); omega)
  have hτlt : ‖τ‖ < qR := by
    rw [hqdef]
    exact hτ
  have hθnorm : ‖theta Fq K ^ N‖ = qR ^ N := by
    rw [norm_pow, hK.norm_theta, ← hqdef]
  have hq_le : qR ≤ qR ^ N := by
    calc qR = qR ^ 1 := (pow_one qR).symm
      _ ≤ qR ^ N := pow_le_pow_right₀ hq1.le hNpos
  rw [norm_mul, norm_inv, hθnorm, ← div_eq_mul_inv]
  rw [div_lt_one (pow_pos hqpos N)]
  exact lt_of_lt_of_le hτlt hq_le

/-- Helper for E4a: coefficients of `f_u` as a series. -/
private lemma coeff_fSeries (u : K) (b : ℕ) :
    PowerSeries.coeff b (φ.fSeries u) =
      ∑' m, φ.expCoeff m * u ^ (φ.Q0 ^ m) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) := by
  rw [DrinfeldData.fSeries, PowerSeries.coeff_mk]
  unfold addConst
  refine tsum_congr fun m => ?_
  unfold DrinfeldData.funCoeff
  rw [Nat.mul_comm (b + 1) (φ.Q0 ^ m), pow_mul, inv_pow]
  ring

/-- Helper for E4a: geometric sum in `b` for a fixed `m`. -/
private lemma tsum_geom_div (u τ : K) (hτ : ‖τ‖ < Fintype.card Fq) (m : ℕ) :
    ∑' b : ℕ, (φ.expCoeff m * u ^ (φ.Q0 ^ m) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)) * τ ^ b =
      φ.expCoeff m * u ^ (φ.Q0 ^ m) / (theta Fq K ^ (φ.Q0 ^ m) - τ) := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  set N := φ.Q0 ^ m with hNdef
  have hNpos : 0 < N := by
    rw [hNdef]
    exact Nat.pow_pos (by have := two_le_Q0 (φ := φ); omega)
  have hθnorm : ‖theta Fq K ^ N‖ = qR ^ N := by
    rw [norm_pow, hK.norm_theta, ← hqdef]
  have hτlt : ‖τ‖ < qR := by
    rw [hqdef]
    exact hτ
  set inv := (theta Fq K ^ N)⁻¹ with hinvdef
  have hξnorm : ‖τ * inv‖ < 1 := by
    rw [hinvdef]
    exact norm_tau_mul_theta_inv_lt_one (φ := φ) τ hτ m
  have hgeom := tsum_geometric_of_norm_lt_one hξnorm
  have hterm : ∀ b : ℕ,
      (φ.expCoeff m * u ^ N * inv ^ (b + 1)) * τ ^ b =
        (φ.expCoeff m * u ^ N * inv) * (τ * inv) ^ b := by
    intro b
    rw [mul_pow, pow_succ]
    ring
  have hstep : ∑' b : ℕ, (φ.expCoeff m * u ^ N * inv ^ (b + 1)) * τ ^ b =
      (φ.expCoeff m * u ^ N * inv) * ∑' b : ℕ, (τ * inv) ^ b := by
    rw [← tsum_mul_left]
    exact tsum_congr hterm
  have hθN_ne : theta Fq K ^ N ≠ 0 := by
    intro h0
    have hz : qR ^ N = 0 := by
      rw [← hθnorm, h0, norm_zero]
    have hpos : (0 : ℝ) < qR ^ N := pow_pos hqpos N
    linarith
  have hden_ne : theta Fq K ^ N - τ ≠ 0 := by
    intro h0
    have hτeq : theta Fq K ^ N = τ := sub_eq_zero.mp h0
    have hnormeq : qR ^ N = ‖τ‖ := by rw [← hθnorm, hτeq]
    have hq_le : qR ≤ qR ^ N := by
      calc qR = qR ^ 1 := (pow_one qR).symm
        _ ≤ qR ^ N := pow_le_pow_right₀ hq1.le hNpos
    linarith
  have hξ1 : 1 - τ * inv = (theta Fq K ^ N - τ) * inv := by
    rw [hinvdef, sub_mul, mul_inv_cancel₀ hθN_ne]
  have hden_inv : (1 - τ * inv)⁻¹ = theta Fq K ^ N * (theta Fq K ^ N - τ)⁻¹ := by
    rw [hξ1, mul_inv_rev, inv_inv]
  have halg : (φ.expCoeff m * u ^ N * inv) * (1 - τ * inv)⁻¹ =
      φ.expCoeff m * u ^ N / (theta Fq K ^ N - τ) := by
    rw [hden_inv, div_eq_mul_inv]
    have hcancel : (theta Fq K ^ N)⁻¹ * theta Fq K ^ N = 1 :=
      inv_mul_cancel₀ hθN_ne
    rw [hinvdef]
    calc (φ.expCoeff m * u ^ N * (theta Fq K ^ N)⁻¹) *
          (theta Fq K ^ N * (theta Fq K ^ N - τ)⁻¹)
        = (φ.expCoeff m * u ^ N *
            ((theta Fq K ^ N)⁻¹ * theta Fq K ^ N)) *
            (theta Fq K ^ N - τ)⁻¹ := by ring
      _ = φ.expCoeff m * u ^ N * (theta Fq K ^ N - τ)⁻¹ := by
          rw [hcancel, mul_one]
  rw [hstep, hgeom]
  exact halg

/-- E4a. Partial fractions (lines 215–219): for `‖t‖ < q`,
`f_u(t) = ∑_n c_n u^{Q₀^n} / (θ^{Q₀^n} - t)`. -/
theorem fSeries_eval_eq (u τ : K) (hτ : ‖τ‖ < Fintype.card Fq) :
    ∑' b, PowerSeries.coeff b (φ.fSeries u) * τ ^ b =
      ∑' n, φ.expCoeff n * u ^ (φ.Q0 ^ n) / (theta Fq K ^ (φ.Q0 ^ n) - τ) := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  have hq0 : 0 ≤ qR := le_of_lt hqpos
  have hτlt : ‖τ‖ < qR := by
    rw [hqdef]
    exact hτ
  let f : ℕ → ℕ → K := fun b m =>
    (φ.expCoeff m * u ^ (φ.Q0 ^ m) *
      ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)) * τ ^ b
  -- summability of the double family
  have hFsum : Summable (Function.uncurry f) := by
    set S : ℝ := max ‖u‖ 1 with hSdef
    have hS1 : 1 ≤ S := le_max_right _ _
    have hS0 : 0 ≤ S := le_trans zero_le_one hS1
    obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
    have hsum_a : Summable (fun m => ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) :=
      summable_norm_mul_pow_of_growth (Q := φ.Q0) (r := φ.r)
        (two_le_Q0 (φ := φ)) φ.r_pos (a := φ.expCoeff) (C := C₂) hC₂ hS1
    set ρ : ℝ := ‖τ‖ / qR with hρdef
    have hρ0 : 0 ≤ ρ := div_nonneg (norm_nonneg _) hq0
    have hρ1 : ρ < 1 := (div_lt_one hqpos).mpr hτlt
    set Bfun : ℕ → ℝ := fun b => qR⁻¹ * ρ ^ b with hBfundef
    have hsum_B : Summable Bfun := by
      have hg : Summable (fun b : ℕ => ρ ^ b) :=
        summable_geometric_of_lt_one hρ0 hρ1
      simpa only [Bfun] using hg.mul_left qR⁻¹
    have hprod_summ : Summable (fun p : ℕ × ℕ =>
        (‖φ.expCoeff p.2‖ * S ^ (φ.Q0 ^ p.2)) * Bfun p.1) := by
      refine (summable_prod_of_nonneg (f := fun p : ℕ × ℕ =>
        (‖φ.expCoeff p.2‖ * S ^ (φ.Q0 ^ p.2)) * Bfun p.1) fun p => ?_).mpr ⟨?_, ?_⟩
      · exact mul_nonneg
          (mul_nonneg (norm_nonneg _) (pow_nonneg hS0 _))
          (mul_nonneg (inv_nonneg.mpr hq0) (pow_nonneg hρ0 _))
      · intro b
        exact (hsum_a.hasSum.mul_right (Bfun b)).summable
      · have heq : (fun b : ℕ => ∑' m : ℕ,
            (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) * Bfun b) =
            fun b : ℕ => (∑' m : ℕ, ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) * Bfun b := by
          funext b
          exact tsum_mul_right
        rw [heq]
        exact (hsum_B.hasSum.mul_left
          (∑' m : ℕ, ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m))).summable
    have hnorm_f : ∀ b m : ℕ, ‖f b m‖ ≤
        (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) * Bfun b := by
      intro b m
      have hQ0pos : 0 < φ.Q0 := by have := two_le_Q0 (φ := φ); omega
      have hNpos : 0 < φ.Q0 ^ m := Nat.pow_pos hQ0pos
      have hN1 : 1 ≤ φ.Q0 ^ m := Nat.one_le_iff_ne_zero.mpr (ne_of_gt hNpos)
      have hq_le : qR ≤ qR ^ (φ.Q0 ^ m) := by
        calc qR = qR ^ 1 := (pow_one qR).symm
          _ ≤ qR ^ (φ.Q0 ^ m) := pow_le_pow_right₀ hq1.le hN1
      have hpow_eq : ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ ^ (b + 1) =
          ((qR ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) := by
        rw [norm_theta_pow_inv (φ := φ) m, ← hqdef]
      have hinv_le : ((qR ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) ≤ (qR⁻¹) ^ (b + 1) := by
        refine pow_le_pow_left₀ (by positivity) ?_ (b + 1)
        exact (inv_le_inv₀ (pow_pos hqpos _) hqpos).mpr hq_le
      have huinv : ‖u‖ ≤ S := le_max_left _ _
      have hu_le : ‖u‖ ^ (φ.Q0 ^ m) ≤ S ^ (φ.Q0 ^ m) :=
        pow_le_pow_left₀ (norm_nonneg _) huinv _
      have hf_eq : ‖f b m‖ =
          ‖φ.expCoeff m‖ * ‖u‖ ^ (φ.Q0 ^ m) *
            ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ ^ (b + 1) * ‖τ‖ ^ b := by
        simp only [f, norm_mul, norm_pow]
      calc ‖f b m‖
          = ‖φ.expCoeff m‖ * ‖u‖ ^ (φ.Q0 ^ m) *
              ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ ^ (b + 1) * ‖τ‖ ^ b := hf_eq
        _ ≤ ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m) *
              ((qR ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) * ‖τ‖ ^ b := by
            rw [hpow_eq]
            gcongr
        _ ≤ ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m) * (qR⁻¹) ^ (b + 1) * ‖τ‖ ^ b := by
            gcongr
        _ = (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) * Bfun b := by
            have hρ : ρ = ‖τ‖ * qR⁻¹ := by rw [hρdef, div_eq_mul_inv]
            rw [hBfundef]
            dsimp only
            rw [hρ, mul_pow, pow_succ]
            ring
    refine Summable.of_norm_bounded hprod_summ ?_
    rintro ⟨b, m⟩
    simpa only [Function.uncurry] using hnorm_f b m
  calc ∑' b, PowerSeries.coeff b (φ.fSeries u) * τ ^ b
      = ∑' b, (∑' m, φ.expCoeff m * u ^ (φ.Q0 ^ m) *
            ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)) * τ ^ b := by
          refine tsum_congr fun b => ?_
          rw [coeff_fSeries]
    _ = ∑' b, ∑' m, f b m := by
          refine tsum_congr fun b => ?_
          exact tsum_mul_right.symm
    _ = ∑' m, ∑' b, f b m := (Summable.tsum_comm hFsum).symm
    _ = ∑' m, φ.expCoeff m * u ^ (φ.Q0 ^ m) /
          (theta Fq K ^ (φ.Q0 ^ m) - τ) := by
          refine tsum_congr fun m => ?_
          exact tsum_geom_div (φ := φ) u τ hτ m

/-- Helper for E4b: decay of the coefficients of `f_u`. -/
private lemma norm_coeff_fSeries_le (u : K) (b : ℕ) :
    ‖PowerSeries.coeff b (φ.fSeries u)‖ ≤
      (∑' m, ‖φ.expCoeff m‖ * (max ‖u‖ 1) ^ (φ.Q0 ^ m)) *
        ((Fintype.card Fq : ℝ) ^ (-(((b + 1 : ℕ)) : ℝ))) := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  have hq0 : 0 ≤ qR := le_of_lt hqpos
  set S : ℝ := max ‖u‖ 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 ≤ S := le_trans zero_le_one hS1
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  have hsum_a : Summable (fun m => ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) :=
    summable_norm_mul_pow_of_growth (Q := φ.Q0) (r := φ.r)
      (two_le_Q0 (φ := φ)) φ.r_pos (a := φ.expCoeff) (C := C₂) hC₂ hS1
  have hHasSum : HasSum
      (fun m => (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) * qR ^ (-(((b + 1 : ℕ)) : ℝ)))
      ((∑' m, ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) * qR ^ (-(((b + 1 : ℕ)) : ℝ))) :=
    hsum_a.hasSum.mul_right _
  rw [coeff_fSeries]
  refine tsum_of_norm_bounded hHasSum ?_
  intro m
  have hQ0pos : 0 < φ.Q0 := by have := two_le_Q0 (φ := φ); omega
  have hNpos : 0 < φ.Q0 ^ m := Nat.pow_pos hQ0pos
  have hN1 : 1 ≤ φ.Q0 ^ m := Nat.one_le_iff_ne_zero.mpr (ne_of_gt hNpos)
  have hq_le : qR ≤ qR ^ (φ.Q0 ^ m) := by
    calc qR = qR ^ 1 := (pow_one qR).symm
      _ ≤ qR ^ (φ.Q0 ^ m) := pow_le_pow_right₀ hq1.le hN1
  have hpow_eq : ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ ^ (b + 1) =
      ((qR ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) := by
    rw [norm_theta_pow_inv (φ := φ) m, ← hqdef]
  have hinv_le : ((qR ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) ≤ (qR⁻¹) ^ (b + 1) := by
    refine pow_le_pow_left₀ (by positivity) ?_ (b + 1)
    exact (inv_le_inv₀ (pow_pos hqpos _) hqpos).mpr hq_le
  have huinv : ‖u‖ ≤ S := le_max_left _ _
  have hu_le : ‖u‖ ^ (φ.Q0 ^ m) ≤ S ^ (φ.Q0 ^ m) :=
    pow_le_pow_left₀ (norm_nonneg _) huinv _
  have hf_eq : ‖φ.expCoeff m * u ^ (φ.Q0 ^ m) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)‖ =
      ‖φ.expCoeff m‖ * ‖u‖ ^ (φ.Q0 ^ m) *
        ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ ^ (b + 1) := by
    simp only [norm_mul, norm_pow]
  calc ‖φ.expCoeff m * u ^ (φ.Q0 ^ m) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)‖
      = ‖φ.expCoeff m‖ * ‖u‖ ^ (φ.Q0 ^ m) *
          ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ ^ (b + 1) := hf_eq
    _ ≤ ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m) *
          ((qR ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) := by
        rw [hpow_eq]
        gcongr
    _ ≤ ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m) * (qR⁻¹) ^ (b + 1) := by
        gcongr
    _ = (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) * qR ^ (-(((b + 1 : ℕ)) : ℝ)) := by
        rw [Real.rpow_neg hq0, Real.rpow_natCast, inv_pow]

/-- Helper for E4b: normalised coefficient bound for `Gcol`. -/
private lemma norm_coeff_Gcol_mul_pow_le (u : K) (j : Fin φ.r) (b : ℕ) :
    ‖PowerSeries.coeff b (φ.Gcol u j)‖ * (Fintype.card Fq : ℝ) ^ b ≤
      ((∑' m, ‖φ.expCoeff m‖ * (max ‖u‖ 1) ^ (φ.Q0 ^ m)) ^ (φ.Q0 ^ (j.1 + 1))) *
        ((Fintype.card Fq : ℝ)⁻¹) ^ b := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  have hq0 : 0 ≤ qR := le_of_lt hqpos
  set N := φ.Q0 ^ (j.1 + 1) with hNdef
  have hN2 : 2 ≤ N := by
    have hQ0 : 2 ≤ φ.Q0 := two_le_Q0 (φ := φ)
    calc 2 ≤ φ.Q0 := hQ0
      _ = φ.Q0 ^ 1 := (pow_one _).symm
      _ ≤ φ.Q0 ^ (j.1 + 1) := pow_le_pow_right₀ (by omega) (by omega)
  set C : ℝ := ∑' m, ‖φ.expCoeff m‖ * (max ‖u‖ 1) ^ (φ.Q0 ^ m) with hCdef
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact tsum_nonneg fun m => mul_nonneg (norm_nonneg _)
      (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
  have hcoeffG : PowerSeries.coeff b (φ.Gcol u j) =
      (PowerSeries.coeff b (φ.fSeries u)) ^ N := by
    rw [DrinfeldData.Gcol]
    unfold coeffPow
    rw [PowerSeries.coeff_mk]
  have hbase := norm_coeff_fSeries_le (φ := φ) u b
  rw [← hqdef, ← hCdef] at hbase
  rw [hcoeffG, norm_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbase N)
    (pow_nonneg hq0 b)).trans ?_
  have hpowN : (qR ^ (-(((b + 1 : ℕ)) : ℝ))) ^ N =
      qR ^ (-(((b + 1 : ℕ)) : ℝ) * (N : ℝ)) := by
    rw [← Real.rpow_natCast (qR ^ (-(((b + 1 : ℕ)) : ℝ))) N, ← Real.rpow_mul hq0]
  have hexp_le : -(((b + 1 : ℕ)) : ℝ) * (N : ℝ) + (b : ℝ) ≤ -(b : ℝ) := by
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hbr : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hNr (by linarith : (0 : ℝ) ≤ (b : ℝ) + 1)]
  calc (C * qR ^ (-(((b + 1 : ℕ)) : ℝ))) ^ N * qR ^ b
      = C ^ N * ((qR ^ (-(((b + 1 : ℕ)) : ℝ))) ^ N * qR ^ (b : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast qR b]
        ring
    _ = C ^ N * qR ^ (-(((b + 1 : ℕ)) : ℝ) * (N : ℝ) + (b : ℝ)) := by
        rw [hpowN, ← Real.rpow_add hqpos]
    _ ≤ C ^ N * qR ^ (-(b : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC0 N)
        exact (Real.rpow_le_rpow_left_iff hq1).mpr hexp_le
    _ = C ^ N * (qR⁻¹) ^ b := by
        congr 1
        rw [Real.rpow_neg hq0, Real.rpow_natCast, ← inv_pow]

/-- E4b. The positive twists lie in `𝒜_q(K)` (convergence on `‖t‖ ≤ q`), with norm bounded
locally uniformly in `u`. -/
theorem isDisc_Gcol (u : K) (j : Fin φ.r) : IsDisc (Fintype.card Fq) (φ.Gcol u j) := by
  unfold IsDisc
  rw [PowerSeries.isRestricted_iff']
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  have hq0 : 0 ≤ qR := le_of_lt hqpos
  set N := φ.Q0 ^ (j.1 + 1) with hNdef
  set C : ℝ := ∑' m, ‖φ.expCoeff m‖ * (max ‖u‖ 1) ^ (φ.Q0 ^ m) with hCdef
  have hpoint : ∀ b : ℕ, ‖PowerSeries.coeff b (φ.Gcol u j)‖ * qR ^ b ≤
      C ^ N * (qR⁻¹) ^ b := by
    intro b
    have h := norm_coeff_Gcol_mul_pow_le (φ := φ) u j b
    simpa only [← hqdef, ← hCdef, ← hNdef] using h
  have hqinv_lt : qR⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hqinv0 : 0 ≤ qR⁻¹ := inv_nonneg.mpr hq0
  have hg_tendsto : Filter.Tendsto (fun b : ℕ => C ^ N * (qR⁻¹) ^ b)
      Filter.atTop (nhds 0) := by
    have hb : Filter.Tendsto (fun b : ℕ => (qR⁻¹) ^ b) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hqinv0 hqinv_lt
    simpa using Filter.Tendsto.const_mul (C ^ N) hb
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun b => mul_nonneg (norm_nonneg _) (pow_nonneg hq0 b))
    (Filter.Eventually.of_forall hpoint) hg_tendsto

theorem exists_discNorm_Gcol_le (R : ℝ) :
    ∃ C : ℝ, ∀ u : K, ‖u‖ ≤ R → ∀ j, discNorm (Fintype.card Fq) (φ.Gcol u j) ≤ C := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  by_cases hR : 0 ≤ R
  swap
  · refine ⟨0, fun u hu j => ?_⟩
    exfalso
    have := norm_nonneg u
    linarith
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  have hq0 : 0 ≤ qR := le_of_lt hqpos
  have hqinv_lt : qR⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hqinv0 : 0 ≤ qR⁻¹ := inv_nonneg.mpr hq0
  set SR : ℝ := max R 1 with hSRdef
  have hSR1 : 1 ≤ SR := le_max_right _ _
  have hSR0 : 0 ≤ SR := le_trans zero_le_one hSR1
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  have hsum_R : Summable (fun m => ‖φ.expCoeff m‖ * SR ^ (φ.Q0 ^ m)) :=
    summable_norm_mul_pow_of_growth (Q := φ.Q0) (r := φ.r)
      (two_le_Q0 (φ := φ)) φ.r_pos (a := φ.expCoeff) (C := C₂) hC₂ hSR1
  set CR : ℝ := ∑' m, ‖φ.expCoeff m‖ * SR ^ (φ.Q0 ^ m) with hCRdef
  have hCR0 : 0 ≤ CR := by
    rw [hCRdef]
    exact tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hSR0 _)
  set M : ℝ := max 1 CR with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  refine ⟨M ^ (φ.Q0 ^ φ.r), fun u hu j => ?_⟩
  set SU : ℝ := max ‖u‖ 1 with hSUdef
  have hSU1 : 1 ≤ SU := le_max_right _ _
  have hSU0 : 0 ≤ SU := le_trans zero_le_one hSU1
  have hSU_le : SU ≤ SR := by
    rw [hSUdef, hSRdef]
    exact max_le (le_trans hu (le_max_left _ _)) (le_max_right _ _)
  have hsum_U : Summable (fun m => ‖φ.expCoeff m‖ * SU ^ (φ.Q0 ^ m)) :=
    summable_norm_mul_pow_of_growth (Q := φ.Q0) (r := φ.r)
      (two_le_Q0 (φ := φ)) φ.r_pos (a := φ.expCoeff) (C := C₂) hC₂ hSU1
  set CU : ℝ := ∑' m, ‖φ.expCoeff m‖ * SU ^ (φ.Q0 ^ m) with hCUdef
  have hCU0 : 0 ≤ CU := by
    rw [hCUdef]
    exact tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hSU0 _)
  have hCU_le_CR : CU ≤ CR := by
    rw [hCUdef, hCRdef]
    refine Summable.tsum_le_tsum (fun m => ?_) hsum_U hsum_R
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact pow_le_pow_left₀ hSU0 hSU_le _
  set N := φ.Q0 ^ (j.1 + 1) with hNdef
  have hQ0pos : 0 < φ.Q0 := by have := two_le_Q0 (φ := φ); omega
  have hNpos : 0 < N := by
    rw [hNdef]
    exact Nat.pow_pos hQ0pos
  have hn1 : 0 ≤ N := le_of_lt hNpos
  have hNle : N ≤ φ.Q0 ^ φ.r := by
    rw [hNdef]
    exact pow_le_pow_right₀ (by omega) (by omega)
  have hterm : ∀ b : ℕ, ‖PowerSeries.coeff b (φ.Gcol u j)‖ * qR ^ b ≤
      M ^ (φ.Q0 ^ φ.r) := by
    intro b
    have h1 := norm_coeff_Gcol_mul_pow_le (φ := φ) u j b
    rw [← hqdef, ← hCUdef, ← hNdef] at h1
    refine h1.trans ?_
    have hpow_inv : (qR⁻¹) ^ b ≤ 1 := pow_le_one₀ hqinv0 hqinv_lt.le
    have h2 : CU ^ N * (qR⁻¹) ^ b ≤ CU ^ N * 1 :=
      mul_le_mul_of_nonneg_left hpow_inv (pow_nonneg hCU0 N)
    rw [mul_one] at h2
    refine h2.trans ?_
    have h3 : CU ^ N ≤ CR ^ N := pow_le_pow_left₀ hCU0 hCU_le_CR N
    refine h3.trans ?_
    have h4 : CR ^ N ≤ M ^ N := pow_le_pow_left₀ hCR0 (le_max_right 1 CR) N
    refine h4.trans ?_
    exact pow_le_pow_right₀ hM1 hNle
  unfold discNorm
  rw [PowerSeries.gaussNorm_eq]
  exact ciSup_le fun b => hterm b

/-- Helper for E4b: summability of the coefficient terms of `f_z`. -/
private lemma summable_coeff_terms (z : K) (b : ℕ) :
    Summable (fun m => φ.expCoeff m * z ^ (φ.Q0 ^ m) *
      ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)) := by
  obtain ⟨C, hC⟩ := exists_growth_funCoeff (φ := φ) b
  have hsum := summable_addConst_of_growth (two_le_Q0 (φ := φ)) φ.r_pos hC z
  refine hsum.congr fun m => ?_
  unfold DrinfeldData.funCoeff
  rw [Nat.mul_comm (b + 1) (φ.Q0 ^ m), pow_mul, inv_pow]
  ring

/-- Helper for E4b: decay of differences of coefficients of `f_u`. -/
private lemma norm_coeff_fSeries_sub_le (u v : K) {R : ℝ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (hR : 0 ≤ R) (b : ℕ) :
    ‖PowerSeries.coeff b (φ.fSeries u) - PowerSeries.coeff b (φ.fSeries v)‖ ≤
      (∑' m, ‖φ.expCoeff m‖ * (max R 1) ^ (φ.Q0 ^ m)) * ‖u - v‖ *
        ((Fintype.card Fq : ℝ) ^ (-(((b + 1 : ℕ)) : ℝ))) := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  have hq0 : 0 ≤ qR := le_of_lt hqpos
  set S : ℝ := max R 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 ≤ S := le_trans zero_le_one hS1
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  have hsum_R : Summable (fun m => ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) :=
    summable_norm_mul_pow_of_growth (Q := φ.Q0) (r := φ.r)
      (two_le_Q0 (φ := φ)) φ.r_pos (a := φ.expCoeff) (C := C₂) hC₂ hS1
  have hu_terms := summable_coeff_terms (φ := φ) u b
  have hv_terms := summable_coeff_terms (φ := φ) v b
  rw [coeff_fSeries (φ := φ) u b, coeff_fSeries (φ := φ) v b,
    ← hu_terms.tsum_sub hv_terms]
  have hdiff_fun : (fun m => (φ.expCoeff m * u ^ (φ.Q0 ^ m) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)) -
      (φ.expCoeff m * v ^ (φ.Q0 ^ m) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1))) =
      fun m => φ.expCoeff m * (u ^ (φ.Q0 ^ m) - v ^ (φ.Q0 ^ m)) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) := by
    funext m
    ring
  rw [hdiff_fun]
  set CR : ℝ := ∑' m, ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m) with hCRdef
  have hHasSum : HasSum
      (fun m => ((‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) * ‖u - v‖) *
        qR ^ (-(((b + 1 : ℕ)) : ℝ)))
      ((CR * ‖u - v‖) * qR ^ (-(((b + 1 : ℕ)) : ℝ))) := by
    have h := (hsum_R.hasSum.mul_right ‖u - v‖).mul_right (qR ^ (-(((b + 1 : ℕ)) : ℝ)))
    simpa only [hCRdef] using h
  refine tsum_of_norm_bounded hHasSum ?_
  intro m
  have hQ0pos : 0 < φ.Q0 := by have := two_le_Q0 (φ := φ); omega
  have hNpos : 0 < φ.Q0 ^ m := Nat.pow_pos hQ0pos
  have hN1 : 1 ≤ φ.Q0 ^ m := Nat.one_le_iff_ne_zero.mpr (ne_of_gt hNpos)
  have hq_le : qR ≤ qR ^ (φ.Q0 ^ m) := by
    calc qR = qR ^ 1 := (pow_one qR).symm
      _ ≤ qR ^ (φ.Q0 ^ m) := pow_le_pow_right₀ hq1.le hN1
  have hinv_le : ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ ^ (b + 1) ≤
      qR ^ (-(((b + 1 : ℕ)) : ℝ)) := by
    have h1 : ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ = (qR ^ (φ.Q0 ^ m))⁻¹ := by
      rw [norm_theta_pow_inv (φ := φ) m, ← hqdef]
    rw [h1]
    have hbase : (qR ^ (φ.Q0 ^ m))⁻¹ ≤ qR⁻¹ :=
      (inv_le_inv₀ (pow_pos hqpos _) hqpos).mpr hq_le
    have hpow : ((qR ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) ≤ (qR⁻¹) ^ (b + 1) :=
      pow_le_pow_left₀ (by positivity) hbase (b + 1)
    refine hpow.trans_eq ?_
    rw [Real.rpow_neg hq0, Real.rpow_natCast, inv_pow]
  have hRpow_le : R ^ (φ.Q0 ^ m - 1) ≤ S ^ (φ.Q0 ^ m) := by
    rcases le_or_gt R 1 with hle1 | hgt1
    · have hSone : S = 1 := max_eq_right hle1
      rw [hSone, one_pow]
      exact pow_le_one₀ hR hle1
    · have hS' : S = R := max_eq_left (le_of_lt hgt1)
      rw [hS']
      exact pow_le_pow_right₀ (le_of_lt hgt1) (Nat.sub_le _ 1)
  have hpow_sub := norm_pow_sub_pow_le (Fq := Fq) (K := K) (R := R) hu hv hR (φ.Q0 ^ m)
  have hterm_eq : ‖φ.expCoeff m * (u ^ (φ.Q0 ^ m) - v ^ (φ.Q0 ^ m)) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)‖ =
      ‖φ.expCoeff m‖ * ‖u ^ (φ.Q0 ^ m) - v ^ (φ.Q0 ^ m)‖ *
        ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ ^ (b + 1) := by
    simp only [norm_mul, norm_pow]
  calc ‖φ.expCoeff m * (u ^ (φ.Q0 ^ m) - v ^ (φ.Q0 ^ m)) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)‖
      = ‖φ.expCoeff m‖ * ‖u ^ (φ.Q0 ^ m) - v ^ (φ.Q0 ^ m)‖ *
          ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ ^ (b + 1) := hterm_eq
    _ ≤ ‖φ.expCoeff m‖ * (‖u - v‖ * R ^ (φ.Q0 ^ m - 1)) *
          qR ^ (-(((b + 1 : ℕ)) : ℝ)) := by
        gcongr
    _ ≤ ‖φ.expCoeff m‖ * (‖u - v‖ * S ^ (φ.Q0 ^ m)) *
          qR ^ (-(((b + 1 : ℕ)) : ℝ)) := by
        gcongr
    _ = (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) * ‖u - v‖ *
          qR ^ (-(((b + 1 : ℕ)) : ℝ)) := by ring

/-- Helper for E4b: the exponential decay factor is ≤ 1 for `N ≥ 2`. -/
private lemma rpow_neg_mul_pow_le_one (qR : ℝ) (hq1 : 1 < qR) {b N : ℕ} (hN : 2 ≤ N) :
    (qR ^ (-(((b + 1 : ℕ)) : ℝ))) ^ N * qR ^ b ≤ 1 := by
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  have hq0 : 0 ≤ qR := le_of_lt hqpos
  have hpowN : (qR ^ (-(((b + 1 : ℕ)) : ℝ))) ^ N =
      qR ^ (-(((b + 1 : ℕ)) : ℝ) * (N : ℝ)) := by
    rw [← Real.rpow_natCast (qR ^ (-(((b + 1 : ℕ)) : ℝ))) N, ← Real.rpow_mul hq0]
  have hexp_le : -(((b + 1 : ℕ)) : ℝ) * (N : ℝ) + (b : ℝ) ≤ 0 := by
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hbr : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hNr (by linarith : (0 : ℝ) ≤ (b : ℝ) + 1)]
  calc (qR ^ (-(((b + 1 : ℕ)) : ℝ))) ^ N * qR ^ b
      = qR ^ (-(((b + 1 : ℕ)) : ℝ) * (N : ℝ) + (b : ℝ)) := by
        rw [hpowN, ← Real.rpow_natCast qR b, ← Real.rpow_add hqpos]
    _ ≤ qR ^ (0 : ℝ) := (Real.rpow_le_rpow_left_iff hq1).mpr hexp_le
    _ = 1 := Real.rpow_zero qR

/-- E4c. Lipschitz dependence of the columns on `u` in the `‖·‖_q` norm. -/
theorem exists_lipschitz_Gcol (R : ℝ) :
    ∃ Λ : ℝ, ∀ u v : K, ‖u‖ ≤ R → ‖v‖ ≤ R → ∀ j,
      discNorm (Fintype.card Fq) (φ.Gcol u j - φ.Gcol v j) ≤ Λ * ‖u - v‖ := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  by_cases hR : 0 ≤ R
  swap
  · refine ⟨0, fun u v hu hv j => ?_⟩
    exfalso
    have := norm_nonneg u
    linarith
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  have hq0 : 0 ≤ qR := le_of_lt hqpos
  set SR : ℝ := max R 1 with hSRdef
  have hSR1 : 1 ≤ SR := le_max_right _ _
  have hSR0 : 0 ≤ SR := le_trans zero_le_one hSR1
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  have hsum_R : Summable (fun m => ‖φ.expCoeff m‖ * SR ^ (φ.Q0 ^ m)) :=
    summable_norm_mul_pow_of_growth (Q := φ.Q0) (r := φ.r)
      (two_le_Q0 (φ := φ)) φ.r_pos (a := φ.expCoeff) (C := C₂) hC₂ hSR1
  set CR : ℝ := ∑' m, ‖φ.expCoeff m‖ * SR ^ (φ.Q0 ^ m) with hCRdef
  have hCR0 : 0 ≤ CR := by
    rw [hCRdef]
    exact tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hSR0 _)
  set M : ℝ := max 1 CR with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ (φ.Q0 ^ φ.r), fun u v hu hv j => ?_⟩
  set N := φ.Q0 ^ (j.1 + 1) with hNdef
  have hQ0pos : 0 < φ.Q0 := by have := two_le_Q0 (φ := φ); omega
  have hN2 : 2 ≤ N := by
    have hQ0 : 2 ≤ φ.Q0 := two_le_Q0 (φ := φ)
    calc 2 ≤ φ.Q0 := hQ0
      _ = φ.Q0 ^ 1 := (pow_one _).symm
      _ ≤ φ.Q0 ^ (j.1 + 1) := pow_le_pow_right₀ (by omega) (by omega)
  have hNpos : 0 < N := by omega
  have hNle : N ≤ φ.Q0 ^ φ.r := by
    rw [hNdef]
    exact pow_le_pow_right₀ (by omega) (by omega)
  -- pointwise coefficient bound
  have hterm : ∀ b : ℕ,
      ‖PowerSeries.coeff b (φ.Gcol u j - φ.Gcol v j)‖ * qR ^ b ≤
        M ^ (φ.Q0 ^ φ.r) * ‖u - v‖ := by
    intro b
    -- coefficient of the difference
    have hcu : PowerSeries.coeff b (φ.Gcol u j) =
        (PowerSeries.coeff b (φ.fSeries u)) ^ N := by
      rw [DrinfeldData.Gcol]
      unfold coeffPow
      rw [PowerSeries.coeff_mk]
    have hcv : PowerSeries.coeff b (φ.Gcol v j) =
        (PowerSeries.coeff b (φ.fSeries v)) ^ N := by
      rw [DrinfeldData.Gcol]
      unfold coeffPow
      rw [PowerSeries.coeff_mk]
    have hcoeff_sub : PowerSeries.coeff b (φ.Gcol u j - φ.Gcol v j) =
        (PowerSeries.coeff b (φ.fSeries u)) ^ N -
          (PowerSeries.coeff b (φ.fSeries v)) ^ N := by
      rw [map_sub, hcu, hcv]
    -- bounds on the coefficients of f_u and f_v
    have hcoeff_le : ∀ z : K, ‖z‖ ≤ R →
        ‖PowerSeries.coeff b (φ.fSeries z)‖ ≤ CR * qR ^ (-(((b + 1 : ℕ)) : ℝ)) := by
      intro z hz
      have h := norm_coeff_fSeries_le (φ := φ) z b
      rw [← hqdef] at h
      set SZ : ℝ := max ‖z‖ 1 with hSZdef
      have hSZ1 : 1 ≤ SZ := le_max_right _ _
      have hSZ0 : 0 ≤ SZ := le_trans zero_le_one hSZ1
      have hSZ_le : SZ ≤ SR := by
        rw [hSZdef, hSRdef]
        exact max_le (le_trans hz (le_max_left _ _)) (le_max_right _ _)
      have hsum_Z : Summable (fun m => ‖φ.expCoeff m‖ * SZ ^ (φ.Q0 ^ m)) :=
        summable_norm_mul_pow_of_growth (Q := φ.Q0) (r := φ.r)
          (two_le_Q0 (φ := φ)) φ.r_pos (a := φ.expCoeff) (C := C₂) hC₂ hSZ1
      have hCZ_le : (∑' m, ‖φ.expCoeff m‖ * SZ ^ (φ.Q0 ^ m)) ≤ CR := by
        rw [hCRdef]
        refine Summable.tsum_le_tsum (fun m => ?_) hsum_Z hsum_R
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact pow_le_pow_left₀ hSZ0 hSZ_le _
      exact h.trans (mul_le_mul_of_nonneg_right hCZ_le (Real.rpow_nonneg hq0 _))
    have hAu : ‖PowerSeries.coeff b (φ.fSeries u)‖ ≤
        CR * qR ^ (-(((b + 1 : ℕ)) : ℝ)) := hcoeff_le u hu
    have hAv : ‖PowerSeries.coeff b (φ.fSeries v)‖ ≤
        CR * qR ^ (-(((b + 1 : ℕ)) : ℝ)) := hcoeff_le v hv
    set E : ℝ := qR ^ (-(((b + 1 : ℕ)) : ℝ)) with hEdef
    have hE0 : 0 ≤ E := Real.rpow_nonneg hq0 _
    set T : ℝ := CR * E with hTdef
    have hT0 : 0 ≤ T := mul_nonneg hCR0 hE0
    have hAuT : ‖PowerSeries.coeff b (φ.fSeries u)‖ ≤ T := by simpa [T] using hAu
    have hAvT : ‖PowerSeries.coeff b (φ.fSeries v)‖ ≤ T := by simpa [T] using hAv
    have hdiff := norm_coeff_fSeries_sub_le (φ := φ) u v hu hv hR b
    rw [← hqdef, ← hSRdef] at hdiff
    have hAB : ‖PowerSeries.coeff b (φ.fSeries u) -
        PowerSeries.coeff b (φ.fSeries v)‖ ≤ CR * ‖u - v‖ * E := by
      simpa [hEdef] using hdiff
    rw [hcoeff_sub]
    have hpow_sub := norm_pow_sub_pow_le (Fq := Fq) (K := K) (R := T) hAuT hAvT hT0 N
    have hstep1 : ‖(PowerSeries.coeff b (φ.fSeries u)) ^ N -
        (PowerSeries.coeff b (φ.fSeries v)) ^ N‖ * qR ^ b ≤
        (CR * ‖u - v‖ * E) * T ^ (N - 1) * qR ^ b := by
      have h1 : ‖(PowerSeries.coeff b (φ.fSeries u)) ^ N -
          (PowerSeries.coeff b (φ.fSeries v)) ^ N‖ ≤
          ‖PowerSeries.coeff b (φ.fSeries u) -
            PowerSeries.coeff b (φ.fSeries v)‖ * T ^ (N - 1) := hpow_sub
      have h2 : ‖PowerSeries.coeff b (φ.fSeries u) -
            PowerSeries.coeff b (φ.fSeries v)‖ * T ^ (N - 1) ≤
          (CR * ‖u - v‖ * E) * T ^ (N - 1) :=
        mul_le_mul_of_nonneg_right hAB (pow_nonneg hT0 _)
      have h3 : (‖(PowerSeries.coeff b (φ.fSeries u)) ^ N -
          (PowerSeries.coeff b (φ.fSeries v)) ^ N‖) ≤
          (CR * ‖u - v‖ * E) * T ^ (N - 1) := h1.trans h2
      exact mul_le_mul_of_nonneg_right h3 (pow_nonneg hq0 b)
    have hsimpl : (CR * ‖u - v‖ * E) * T ^ (N - 1) * qR ^ b =
        (CR ^ N * ‖u - v‖) * (E ^ N * qR ^ b) := by
      have hCRpow : CR * CR ^ (N - 1) = CR ^ N := by
        rw [← pow_succ']
        congr 1
        omega
      have hEpow : E * E ^ (N - 1) = E ^ N := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hTdef, mul_pow]
      calc CR * ‖u - v‖ * E * (CR ^ (N - 1) * E ^ (N - 1)) * qR ^ b
          = (CR * CR ^ (N - 1)) * ‖u - v‖ * (E * E ^ (N - 1)) * qR ^ b := by ring
        _ = (CR ^ N * ‖u - v‖) * (E ^ N * qR ^ b) := by rw [hCRpow, hEpow]; ring
    have hEbound : E ^ N * qR ^ b ≤ 1 := by
      rw [hEdef]
      exact rpow_neg_mul_pow_le_one qR hq1 hN2
    calc ‖(PowerSeries.coeff b (φ.fSeries u)) ^ N -
          (PowerSeries.coeff b (φ.fSeries v)) ^ N‖ * qR ^ b
        ≤ (CR * ‖u - v‖ * E) * T ^ (N - 1) * qR ^ b := hstep1
      _ = (CR ^ N * ‖u - v‖) * (E ^ N * qR ^ b) := hsimpl
      _ ≤ (CR ^ N * ‖u - v‖) * 1 := by
          refine mul_le_mul_of_nonneg_left hEbound ?_
          exact mul_nonneg (pow_nonneg hCR0 N) (norm_nonneg _)
      _ = CR ^ N * ‖u - v‖ := by ring
      _ ≤ M ^ N * ‖u - v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact pow_le_pow_left₀ hCR0 (le_max_right 1 CR) N
      _ ≤ M ^ (φ.Q0 ^ φ.r) * ‖u - v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact pow_le_pow_right₀ hM1 hNle
  unfold discNorm
  rw [PowerSeries.gaussNorm_eq]
  exact ciSup_le fun b => hterm b

/-- Helper for E4c: `K` has the characteristic of `Fq`. -/
private lemma charP_K_ringChar {Fq : Type*} [Field Fq] [Fintype Fq] {K : Type*} [NormedField K]
    [Algebra (RatFunc Fq) K] : CharP K (ringChar Fq) := by
  have hR : CharP (RatFunc Fq) (ringChar Fq) :=
    (Algebra.charP_iff Fq (RatFunc Fq) (ringChar Fq)).mp (ringChar.charP Fq)
  exact (Algebra.charP_iff (RatFunc Fq) K (ringChar Fq)).mp hR

/-- Helper for E4c: `Q₀^{j+1}` is a power of the characteristic. -/
private lemma exists_Q0_pow_eq_char_pow (j : ℕ) :
    ∃ k : ℕ, φ.Q0 ^ (j + 1) = (ringChar Fq) ^ k := by
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n, -, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  refine ⟨(n : ℕ) * φ.s * (j + 1), ?_⟩
  rw [DrinfeldData.Q0, hcard]
  rw [← pow_mul (ringChar Fq) (n : ℕ) φ.s]
  rw [pow_mul (ringChar Fq) ((n : ℕ) * φ.s) (j + 1)]

/-- Helper for E4c: Frobenius commutes with `tsum` in characteristic `p`. -/
private lemma tsum_pow_charP {Fq : Type*} [Field Fq] [Fintype Fq] {K : Type*} [NormedField K]
    [Algebra (RatFunc Fq) K] [KinfAlg Fq K] {p : ℕ} [hp : Fact (Nat.Prime p)] [CharP K p]
    (k : ℕ) (f : ℕ → K) (hf : Summable f) :
    (∑' m, f m) ^ (p ^ k) = ∑' m, (f m) ^ (p ^ k) := by
  let g : K →+ K :=
    { toFun := fun x => x ^ (p ^ k)
      map_zero' := by
        have hpos : 0 < p ^ k := pow_pos hp.1.pos k
        rw [zero_pow hpos.ne']
      map_add' := fun x y => add_pow_char_pow x y p k }
  have hcont : Continuous g := by
    change Continuous (fun x : K => x ^ (p ^ k))
    exact continuous_pow (p ^ k)
  have h := hf.hasSum.map g hcont
  have := h.tsum_eq
  simpa [g, Function.comp_def] using this.symm

/-- Helper for E4c: explicit Frobenius-twisted coefficient series of `G_u`. -/
private lemma coeff_Gcol (u : K) (j : Fin φ.r) (b : ℕ) :
    PowerSeries.coeff b (φ.Gcol u j) =
      ∑' m, φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) *
        u ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ ((b + 1) * φ.Q0 ^ (j.1 + 1)) := by
  haveI : CharP K (ringChar Fq) := charP_K_ringChar (Fq := Fq) (K := K)
  haveI : Fact (Nat.Prime (ringChar Fq)) :=
    ⟨Or.resolve_right (CharP.char_is_prime_or_zero Fq (ringChar Fq))
      (CharP.char_ne_zero_of_finite Fq (ringChar Fq))⟩
  obtain ⟨k, hk⟩ := exists_Q0_pow_eq_char_pow (φ := φ) j.1
  have hsum : Summable (fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m) *
      ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)) :=
    summable_coeff_terms (φ := φ) u b
  rw [DrinfeldData.Gcol]
  unfold coeffPow
  rw [PowerSeries.coeff_mk, coeff_fSeries (φ := φ) u b]
  conv_lhs => rw [hk]
  rw [tsum_pow_charP (Fq := Fq) (K := K) (p := ringChar Fq) k _ hsum]
  refine tsum_congr fun m => ?_
  rw [← hk, mul_pow, mul_pow,
    ← pow_mul u (φ.Q0 ^ m) (φ.Q0 ^ (j.1 + 1)),
    ← pow_mul ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) (b + 1) (φ.Q0 ^ (j.1 + 1))]

/-- Helper for E4c: norms of natural-number coefficients are at most one. -/
private lemma norm_natCast_le_one {Fq : Type*} [Field Fq] [Fintype Fq] {K : Type*} [NormedField K]
    [Algebra (RatFunc Fq) K] [KinfAlg Fq K] (n : ℕ) : ‖(n : K)‖ ≤ 1 := by
  haveI : IsUltrametricDist K := ‹KinfAlg Fq K›.ultrametric
  induction n with
  | zero => simp
  | succ n ih =>
      have h : ((n + 1 : ℕ) : K) = (n : K) + 1 := by norm_num
      rw [h]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_one]
      exact max_le ih le_rfl

/-- Helper for E4c: Hasse-derivative binomial-geometric sum. -/
private lemma tsum_hasse_binom_div (a t : ℕ) (ht : 1 ≤ t) :
    ∑' b : ℕ, ((b + a).choose a : K) * theta Fq K ^ b *
      (((theta Fq K ^ (φ.Q0 ^ t))⁻¹) ^ (b + a + 1)) =
      ((theta Fq K ^ (φ.Q0 ^ t) - theta Fq K) ^ (a + 1))⁻¹ := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  set N := φ.Q0 ^ t with hNdef
  have hQ0pos : 0 < φ.Q0 := by have := two_le_Q0 (φ := φ); omega
  have hN2 : 2 ≤ N := by
    have hQ0 : 2 ≤ φ.Q0 := two_le_Q0 (φ := φ)
    calc 2 ≤ φ.Q0 := hQ0
      _ = φ.Q0 ^ 1 := (pow_one _).symm
      _ ≤ φ.Q0 ^ t := pow_le_pow_right₀ (by omega) ht
  have hNpos : 0 < N := by omega
  have hθnorm : ‖theta Fq K ^ N‖ = qR ^ N := by
    rw [norm_pow, hK.norm_theta, ← hqdef]
  have hθN_ne : theta Fq K ^ N ≠ 0 := by
    intro h0
    have hz : qR ^ N = 0 := by rw [← hθnorm, h0, norm_zero]
    have hpos : (0 : ℝ) < qR ^ N := pow_pos hqpos N
    linarith
  set inv := (theta Fq K ^ N)⁻¹ with hinvdef
  set r := theta Fq K * inv with hrdef
  have hrnorm : ‖r‖ < 1 := by
    rw [hrdef, norm_mul, hinvdef, norm_inv, hθnorm, hK.norm_theta, ← hqdef,
      ← div_eq_mul_inv, div_lt_one (pow_pos hqpos N)]
    calc qR = qR ^ 1 := (pow_one qR).symm
      _ < qR ^ N := pow_lt_pow_right₀ hq1 (by omega : 1 < N)
  have hsum_choose := tsum_choose_mul_geometric_of_norm_lt_one a hrnorm
  have hterm : ∀ b : ℕ,
      ((b + a).choose a : K) * theta Fq K ^ b * inv ^ (b + a + 1) =
        inv ^ (a + 1) * (((b + a).choose a : K) * r ^ b) := by
    intro b
    rw [hrdef, mul_pow]
    have hb : b + a + 1 = (a + 1) + b := by omega
    rw [hb, pow_add]
    ring
  have hstep : ∑' b : ℕ, ((b + a).choose a : K) * theta Fq K ^ b * inv ^ (b + a + 1) =
      inv ^ (a + 1) * ∑' b : ℕ, (((b + a).choose a : K) * r ^ b) := by
    rw [← tsum_mul_left]
    exact tsum_congr hterm
  rw [hstep, hsum_choose]
  have hr_ne_one : r ≠ 1 := by
    intro h
    rw [h, norm_one] at hrnorm
    exact lt_irrefl 1 hrnorm
  have hξ1 : 1 - r = (theta Fq K ^ N - theta Fq K) * inv := by
    rw [hrdef, hinvdef, sub_mul, mul_inv_cancel₀ hθN_ne]
  have hden_inv : inv * (1 - r)⁻¹ = (theta Fq K ^ N - theta Fq K)⁻¹ := by
    rw [hξ1, mul_inv_rev, hinvdef]
    have hinv_ne : (theta Fq K ^ N)⁻¹ ≠ 0 := inv_ne_zero hθN_ne
    calc (theta Fq K ^ N)⁻¹ *
          (((theta Fq K ^ N)⁻¹)⁻¹ * (theta Fq K ^ N - theta Fq K)⁻¹)
        = ((theta Fq K ^ N)⁻¹ * ((theta Fq K ^ N)⁻¹)⁻¹) *
            (theta Fq K ^ N - theta Fq K)⁻¹ := by ring
      _ = (theta Fq K ^ N - theta Fq K)⁻¹ := by
          rw [mul_inv_cancel₀ hinv_ne, one_mul]
  calc inv ^ (a + 1) * (1 / (1 - r) ^ (a + 1))
      = inv ^ (a + 1) * ((1 - r)⁻¹) ^ (a + 1) := by
          rw [one_div, ← inv_pow]
    _ = (inv * (1 - r)⁻¹) ^ (a + 1) := by rw [← mul_pow]
    _ = ((theta Fq K ^ N - theta Fq K) ^ (a + 1))⁻¹ := by
          rw [hden_inv]
          exact inv_pow _ _

/-- Helper for E4c: summability of the double family for `𝒟_t^{[a]} G_u(θ)`. -/
private lemma summable_hasse_Gcol_terms (u : K) (a : ℕ) (j : Fin φ.r) :
    Summable (Function.uncurry (fun b m : ℕ =>
      (((b + a).choose a : K) * theta Fq K ^ b) *
        (φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
          ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^
            ((b + a + 1) * φ.Q0 ^ (j.1 + 1))))) := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  have hq0 : 0 ≤ qR := le_of_lt hqpos
  have hqinv0 : 0 ≤ qR⁻¹ := inv_nonneg.mpr hq0
  have hqinv_lt : qR⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  set S : ℝ := max ‖u‖ 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 ≤ S := le_trans zero_le_one hS1
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  have hsum_bm : Summable (fun m => ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) :=
    summable_norm_mul_pow_of_growth (Q := φ.Q0) (r := φ.r)
      (two_le_Q0 (φ := φ)) φ.r_pos (a := φ.expCoeff) (C := C₂) hC₂ hS1
  let aR : ℕ → ℝ := fun m =>
    ‖φ.expCoeff m‖ ^ (φ.Q0 ^ (j.1 + 1)) * S ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
      (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)))⁻¹
  have haR_nonneg : ∀ m, 0 ≤ aR m := by
    intro m
    refine mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg hS0 _)) ?_
    exact inv_nonneg.mpr (pow_nonneg hq0 _)
  have hsum_aR : Summable aR := by
    have hb_tend : Filter.Tendsto (fun m => ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m))
        Filter.atTop (nhds 0) := hsum_bm.tendsto_atTop_zero
    have hb_le_one : ∀ᶠ m : ℕ in Filter.atTop, ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m) ≤ 1 := by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hb_tend 1 zero_lt_one
      filter_upwards [Filter.eventually_ge_atTop M] with m hm
      have hdist := hM m hm
      rw [Real.dist_eq, sub_zero] at hdist
      have hbm0 : 0 ≤ ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m) :=
        mul_nonneg (norm_nonneg _) (pow_nonneg hS0 _)
      rw [abs_of_nonneg hbm0] at hdist
      linarith
    refine Summable.of_norm_bounded_eventually (f := aR)
      (g := fun m => ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) hsum_bm ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hb_le_one] with m hm
    have hQ0pos : 0 < φ.Q0 := by have := two_le_Q0 (φ := φ); omega
    have hN1 : 1 ≤ φ.Q0 ^ (j.1 + 1) := Nat.one_le_pow (j.1 + 1) φ.Q0 hQ0pos
    have hbm0 : 0 ≤ ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m) :=
      mul_nonneg (norm_nonneg _) (pow_nonneg hS0 _)
    have hpow_eq : (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) ^ (φ.Q0 ^ (j.1 + 1)) =
        ‖φ.expCoeff m‖ ^ (φ.Q0 ^ (j.1 + 1)) *
          S ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) := by
      rw [mul_pow, ← pow_mul]
    have hbm_pow : (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) ^ (φ.Q0 ^ (j.1 + 1)) ≤
        ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m) := by
      have := pow_le_pow_of_le_one hbm0 hm hN1
      simpa using this
    have hinv_le1 : (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)))⁻¹ ≤ 1 := by
      have hge : 1 ≤ qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)) := by
        exact one_le_pow₀ (le_of_lt hq1)
      simpa using (inv_le_inv₀ (pow_pos hqpos _) one_pos).mpr (by simpa using hge)
    calc ‖aR m‖ = aR m := abs_of_nonneg (haR_nonneg m)
      _ = (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) ^ (φ.Q0 ^ (j.1 + 1)) *
            (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)))⁻¹ := by
          simp only [aR]
          rw [← hpow_eq]
      _ ≤ (‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m)) ^ (φ.Q0 ^ (j.1 + 1)) := by
          refine mul_le_of_le_one_right (pow_nonneg hbm0 _) hinv_le1
      _ ≤ ‖φ.expCoeff m‖ * S ^ (φ.Q0 ^ m) := hbm_pow
  have hsum_r : Summable (fun b : ℕ => (qR⁻¹) ^ b) :=
    summable_geometric_of_lt_one hqinv0 hqinv_lt
  have hprod_summ : Summable (fun p : ℕ × ℕ => (qR⁻¹) ^ p.1 * aR p.2) := by
    refine (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => (qR⁻¹) ^ p.1 * aR p.2)
      (by intro p; exact mul_nonneg (pow_nonneg hqinv0 _) (haR_nonneg _))).mpr ⟨?_, ?_⟩
    · intro b
      exact Summable.mul_left ((qR⁻¹) ^ b) hsum_aR
    · have heq : (fun b : ℕ => ∑' m : ℕ, (qR⁻¹) ^ b * aR m) =
          fun b : ℕ => (qR⁻¹) ^ b * (∑' m : ℕ, aR m) := by
        funext b
        exact tsum_mul_left
      rw [heq]
      exact (hsum_r.hasSum.mul_right (∑' m : ℕ, aR m)).summable
  refine Summable.of_norm_bounded hprod_summ ?_
  rintro ⟨b, m⟩
  have hQ0pos : 0 < φ.Q0 := by have := two_le_Q0 (φ := φ); omega
  have hApos : 0 < φ.Q0 ^ m := Nat.pow_pos hQ0pos
  have hA1 : 1 ≤ φ.Q0 ^ m := Nat.one_le_iff_ne_zero.mpr (ne_of_gt hApos)
  have hN2 : 2 ≤ φ.Q0 ^ (j.1 + 1) := by
    have hQ0 : 2 ≤ φ.Q0 := two_le_Q0 (φ := φ)
    calc 2 ≤ φ.Q0 := hQ0
      _ = φ.Q0 ^ 1 := (pow_one _).symm
      _ ≤ φ.Q0 ^ (j.1 + 1) := pow_le_pow_right₀ (by omega) (by omega)
  have hAN2 : 2 ≤ φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) := by
    calc 2 ≤ φ.Q0 ^ (j.1 + 1) := hN2
      _ = 1 * φ.Q0 ^ (j.1 + 1) := (one_mul _).symm
      _ ≤ φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) := Nat.mul_le_mul_right _ hA1
  have hinvnorm : ‖(theta Fq K ^ (φ.Q0 ^ m))⁻¹‖ = (qR ^ (φ.Q0 ^ m))⁻¹ := by
    rw [norm_theta_pow_inv (φ := φ) m, ← hqdef]
  have hnorm_formula : ‖((((b + a).choose a : K) * theta Fq K ^ b) *
        (φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) *
          u ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
          ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^
            ((b + a + 1) * φ.Q0 ^ (j.1 + 1))))‖ =
      ‖(((b + a).choose a : K))‖ * qR ^ b *
        ‖φ.expCoeff m‖ ^ (φ.Q0 ^ (j.1 + 1)) *
        ‖u‖ ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
        ((qR ^ (φ.Q0 ^ m))⁻¹) ^ ((b + a + 1) * φ.Q0 ^ (j.1 + 1)) := by
    simp only [norm_mul, norm_pow, hK.norm_theta, ← hqdef, hinvnorm]
    ring
  have hAK : φ.Q0 ^ m * ((b + a + 1) * φ.Q0 ^ (j.1 + 1)) =
      φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1) +
        φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * b := by ring
  have hpow_inv_eq : ((qR ^ (φ.Q0 ^ m))⁻¹) ^ ((b + a + 1) * φ.Q0 ^ (j.1 + 1)) =
      (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)))⁻¹ *
        ((qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)))⁻¹) ^ b := by
    calc ((qR ^ (φ.Q0 ^ m))⁻¹) ^ ((b + a + 1) * φ.Q0 ^ (j.1 + 1))
        = (qR ^ (φ.Q0 ^ m * ((b + a + 1) * φ.Q0 ^ (j.1 + 1))))⁻¹ := by
            rw [inv_pow, ← pow_mul]
      _ = (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1) +
            φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * b))⁻¹ := by rw [hAK]
      _ = (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)) *
            qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * b))⁻¹ := by rw [pow_add]
      _ = (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)))⁻¹ *
            (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * b))⁻¹ := by
            rw [mul_inv_rev, mul_comm]
      _ = (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)))⁻¹ *
            ((qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)))⁻¹) ^ b := by
            rw [pow_mul qR (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) b,
              ← inv_pow (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1))) b]
  have hqratio : qR * (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)))⁻¹ ≤ qR⁻¹ := by
    have hpow_ge : qR ^ 2 ≤ qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) :=
      pow_le_pow_right₀ hq1.le hAN2
    have hinv : (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)))⁻¹ ≤ (qR ^ 2)⁻¹ :=
      (inv_le_inv₀ (pow_pos hqpos _) (pow_pos hqpos 2)).mpr hpow_ge
    calc qR * (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)))⁻¹
        ≤ qR * (qR ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hq0
      _ = qR⁻¹ := by
          rw [pow_two, mul_inv_rev]
          calc qR * (qR⁻¹ * qR⁻¹) = (qR * qR⁻¹) * qR⁻¹ := by ring
            _ = qR⁻¹ := by rw [mul_inv_cancel₀ (ne_of_gt hqpos), one_mul]
  have hb_factor : qR ^ b * ((qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)))⁻¹) ^ b ≤
      (qR⁻¹) ^ b := by
    rw [← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg hq0 (inv_nonneg.mpr (pow_nonneg hq0 _))) hqratio b
  have hθ_inv_bound : qR ^ b * ((qR ^ (φ.Q0 ^ m))⁻¹) ^
        ((b + a + 1) * φ.Q0 ^ (j.1 + 1)) ≤
      (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)))⁻¹ * (qR⁻¹) ^ b := by
    rw [hpow_inv_eq]
    calc qR ^ b * ((qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)))⁻¹ *
          ((qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)))⁻¹) ^ b)
        = (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)))⁻¹ *
            (qR ^ b * ((qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)))⁻¹) ^ b) := by ring
      _ ≤ (qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)))⁻¹ * (qR⁻¹) ^ b := by
          refine mul_le_mul_of_nonneg_left hb_factor ?_
          exact inv_nonneg.mpr (pow_nonneg hq0 _)
  calc ‖Function.uncurry (fun b m : ℕ =>
        (((b + a).choose a : K) * theta Fq K ^ b) *
          (φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) *
            u ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
            ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^
              ((b + a + 1) * φ.Q0 ^ (j.1 + 1)))) (b, m)‖
      = ‖(((b + a).choose a : K) * theta Fq K ^ b) *
          (φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) *
            u ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
            ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^
              ((b + a + 1) * φ.Q0 ^ (j.1 + 1)))‖ := by rfl
    _ = ‖(((b + a).choose a : K))‖ * qR ^ b *
          ‖φ.expCoeff m‖ ^ (φ.Q0 ^ (j.1 + 1)) *
          ‖u‖ ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
          ((qR ^ (φ.Q0 ^ m))⁻¹) ^ ((b + a + 1) * φ.Q0 ^ (j.1 + 1)) := hnorm_formula
    _ ≤ 1 * qR ^ b * ‖φ.expCoeff m‖ ^ (φ.Q0 ^ (j.1 + 1)) *
          S ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
          ((qR ^ (φ.Q0 ^ m))⁻¹) ^ ((b + a + 1) * φ.Q0 ^ (j.1 + 1)) := by
        gcongr
        · exact norm_natCast_le_one (Fq := Fq) (K := K) (((b + a).choose a))
        · exact le_max_left _ _
    _ = (‖φ.expCoeff m‖ ^ (φ.Q0 ^ (j.1 + 1)) *
            S ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1))) *
          (qR ^ b * ((qR ^ (φ.Q0 ^ m))⁻¹) ^ ((b + a + 1) * φ.Q0 ^ (j.1 + 1))) := by
        ring
    _ ≤ (‖φ.expCoeff m‖ ^ (φ.Q0 ^ (j.1 + 1)) *
            S ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1))) *
          ((qR ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) * (a + 1)))⁻¹ * (qR⁻¹) ^ b) :=
        mul_le_mul_of_nonneg_left hθ_inv_bound
          (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg hS0 _))
    _ = (qR⁻¹) ^ b * aR m := by
        simp only [aR]
        ring

/-- E4d. Evaluation at `θ` of the twisted column entries is the frozen explicit series:
`(𝒟_t^{[a]} σ^{j+1} f_u)(θ) = addConst (colCoeff a j) u`. -/
theorem eval_hasseT_Gcol (u : K) (a : ℕ) (j : Fin φ.r) :
    ∑' b, PowerSeries.coeff b (hasseT a (φ.Gcol u j)) * theta Fq K ^ b =
      addConst φ.Q0 (φ.colCoeff a j.1) u := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  let Gfun : ℕ → ℕ → K := fun b m =>
    (((b + a).choose a : K) * theta Fq K ^ b) *
      (φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) *
        u ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ ((b + a + 1) * φ.Q0 ^ (j.1 + 1)))
  have hFsum : Summable (Function.uncurry Gfun) := by
    simpa only [Gfun] using summable_hasse_Gcol_terms (φ := φ) u a j
  have hu_pow : ∀ m : ℕ, u ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) =
      u ^ (φ.Q0 ^ (m + (j.1 + 1))) := by
    intro m
    rw [← pow_add]
  have hth_pow : ∀ (m k : ℕ),
      (((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (k * φ.Q0 ^ (j.1 + 1))) =
        ((theta Fq K ^ (φ.Q0 ^ (m + (j.1 + 1))))⁻¹) ^ k := by
    intro m k
    rw [Nat.mul_comm k (φ.Q0 ^ (j.1 + 1)), pow_mul, inv_pow, ← pow_mul,
      ← pow_add]
  have hinner : ∀ m : ℕ, ∑' b : ℕ, Gfun b m =
      φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (m + (j.1 + 1))) *
        ((theta Fq K ^ (φ.Q0 ^ (m + (j.1 + 1))) - theta Fq K) ^ (a + 1))⁻¹ := by
    intro m
    have hG : ∀ b : ℕ, Gfun b m =
        (φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (m + (j.1 + 1)))) *
          ((((b + a).choose a : K) * theta Fq K ^ b) *
            ((theta Fq K ^ (φ.Q0 ^ (m + (j.1 + 1))))⁻¹) ^ (b + a + 1)) := by
      intro b
      simp only [Gfun]
      rw [hu_pow m, hth_pow m (b + a + 1)]
      ring
    calc ∑' b : ℕ, Gfun b m
        = ∑' b : ℕ, (φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) *
              u ^ (φ.Q0 ^ (m + (j.1 + 1)))) *
            ((((b + a).choose a : K) * theta Fq K ^ b) *
              ((theta Fq K ^ (φ.Q0 ^ (m + (j.1 + 1))))⁻¹) ^ (b + a + 1)) :=
          tsum_congr hG
      _ = (φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) *
              u ^ (φ.Q0 ^ (m + (j.1 + 1)))) *
            ∑' b : ℕ, ((((b + a).choose a : K) * theta Fq K ^ b) *
              ((theta Fq K ^ (φ.Q0 ^ (m + (j.1 + 1))))⁻¹) ^ (b + a + 1)) := by
          rw [tsum_mul_left]
      _ = (φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) *
              u ^ (φ.Q0 ^ (m + (j.1 + 1)))) *
            ((theta Fq K ^ (φ.Q0 ^ (m + (j.1 + 1))) - theta Fq K) ^ (a + 1))⁻¹ := by
          rw [tsum_hasse_binom_div (φ := φ) a (m + (j.1 + 1)) (by omega)]
      _ = φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (m + (j.1 + 1))) *
            ((theta Fq K ^ (φ.Q0 ^ (m + (j.1 + 1))) - theta Fq K) ^ (a + 1))⁻¹ := by
          ring
  obtain ⟨Ccol, hCcol⟩ := exists_growth_colCoeff (φ := φ) a j.1
  have hsum_f : Summable (fun t => φ.colCoeff a j.1 t * u ^ (φ.Q0 ^ t)) :=
    summable_addConst_of_growth (two_le_Q0 (φ := φ)) φ.r_pos hCcol u
  have hzero : ∑ i ∈ Finset.range (j.1 + 1), φ.colCoeff a j.1 i * u ^ (φ.Q0 ^ i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    unfold DrinfeldData.colCoeff
    rw [if_neg (by omega)]
    simp
  have hshift := hsum_f.sum_add_tsum_nat_add (j.1 + 1)
  rw [hzero, zero_add] at hshift
  calc ∑' b, PowerSeries.coeff b (hasseT a (φ.Gcol u j)) * theta Fq K ^ b
      = ∑' b, (((b + a).choose a : K) * theta Fq K ^ b) *
          PowerSeries.coeff (b + a) (φ.Gcol u j) := by
        refine tsum_congr fun b => ?_
        rw [coeff_hasseT]
        ring
    _ = ∑' b, ∑' m, Gfun b m := by
        refine tsum_congr fun b => ?_
        rw [coeff_Gcol (φ := φ) u j (b + a)]
        rw [← tsum_mul_left]
    _ = ∑' m, ∑' b, Gfun b m := (Summable.tsum_comm (f := Gfun) hFsum).symm
    _ = ∑' m, φ.colCoeff a j.1 (m + (j.1 + 1)) * u ^ (φ.Q0 ^ (m + (j.1 + 1))) := by
        refine tsum_congr fun m => ?_
        rw [hinner m]
        unfold DrinfeldData.colCoeff
        rw [if_pos (by omega : j.1 + 1 ≤ m + (j.1 + 1))]
        have hsub : m + (j.1 + 1) - (j.1 + 1) = m := by omega
        rw [hsub, div_eq_mul_inv]
        ring
    _ = ∑' t, φ.colCoeff a j.1 t * u ^ (φ.Q0 ^ t) := hshift
    _ = addConst φ.Q0 (φ.colCoeff a j.1) u := rfl

/-- E5a. `f_{θu} = t f_u + e(u)`. -/
theorem fSeries_theta_mul (u : K) :
    φ.fSeries (theta Fq K * u) = PowerSeries.X * φ.fSeries u + PowerSeries.C (φ.expVal u) := by
  have hK := ‹KinfAlg Fq K›
  have hθ : theta Fq K ≠ 0 := by
    intro h
    have hn := hK.norm_theta
    rw [h, norm_zero] at hn
    have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
      have := Fintype.one_lt_card (α := Fq)
      exact_mod_cast (by omega : 0 < Fintype.card Fq)
    linarith
  refine PowerSeries.ext fun b => ?_
  rcases b with _ | b
  · rw [coeff_fSeries (φ := φ) (theta Fq K * u) 0]
    have hrhs : PowerSeries.coeff 0 (PowerSeries.X * φ.fSeries u +
        PowerSeries.C (φ.expVal u)) = φ.expVal u := by
      simp [PowerSeries.coeff_zero_X_mul]
    rw [hrhs, DrinfeldData.expVal]
    unfold addConst
    refine tsum_congr fun m => ?_
    rw [mul_pow]
    simp only [zero_add, pow_one]
    have hθN_ne : theta Fq K ^ (φ.Q0 ^ m) ≠ 0 := pow_ne_zero _ hθ
    calc φ.expCoeff m * (theta Fq K ^ (φ.Q0 ^ m) * u ^ (φ.Q0 ^ m)) *
          (theta Fq K ^ (φ.Q0 ^ m))⁻¹
        = φ.expCoeff m *
            ((theta Fq K ^ (φ.Q0 ^ m)) * (theta Fq K ^ (φ.Q0 ^ m))⁻¹) *
            u ^ (φ.Q0 ^ m) := by ring
      _ = φ.expCoeff m * u ^ (φ.Q0 ^ m) := by
          rw [mul_inv_cancel₀ hθN_ne]
          ring
  · rw [coeff_fSeries (φ := φ) (theta Fq K * u) (b + 1)]
    have hrhs : PowerSeries.coeff (b + 1) (PowerSeries.X * φ.fSeries u +
        PowerSeries.C (φ.expVal u)) = PowerSeries.coeff b (φ.fSeries u) := by
      simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_C]
    rw [hrhs, coeff_fSeries (φ := φ) u b]
    refine tsum_congr fun m => ?_
    rw [mul_pow, pow_succ]
    have hθN_ne : theta Fq K ^ (φ.Q0 ^ m) ≠ 0 := pow_ne_zero _ hθ
    calc φ.expCoeff m * (theta Fq K ^ (φ.Q0 ^ m) * u ^ (φ.Q0 ^ m)) *
          (((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) * (theta Fq K ^ (φ.Q0 ^ m))⁻¹)
        = φ.expCoeff m *
            ((theta Fq K ^ (φ.Q0 ^ m)) * (theta Fq K ^ (φ.Q0 ^ m))⁻¹) *
            u ^ (φ.Q0 ^ m) * ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) := by ring
      _ = φ.expCoeff m * u ^ (φ.Q0 ^ m) * ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) := by
          rw [mul_inv_cancel₀ hθN_ne]
          ring

/-- Helper for E5a: summability of a Frobenius power of a summable sequence. -/
private lemma summable_pow_charP {Fq : Type*} [Field Fq] [Fintype Fq] {K : Type*} [NormedField K]
    [Algebra (RatFunc Fq) K] [KinfAlg Fq K] {p : ℕ} [hp : Fact (Nat.Prime p)] [CharP K p]
    (k : ℕ) {f : ℕ → K} (hf : Summable f) :
    Summable (fun m => f m ^ (p ^ k)) := by
  let g : K →+ K :=
    { toFun := fun x => x ^ (p ^ k)
      map_zero' := by
        have hpos : 0 < p ^ k := pow_pos hp.1.pos k
        rw [zero_pow hpos.ne']
      map_add' := fun x y => add_pow_char_pow x y p k }
  have hcont : Continuous g := by
    change Continuous (fun x : K => x ^ (p ^ k))
    exact continuous_pow (p ^ k)
  simpa [g, Function.comp_def] using (hf.hasSum.map g hcont).summable

/-- Helper for E5a: reindex a summable sequence over `ℕ` by its tail. -/
private lemma tsum_eq_tsum_shift {F : ℕ → K} (s : ℕ) (hF : Summable F) :
    ∑' m, F m = ∑' t, if s ≤ t then F (t - s) else 0 := by
  let J : ℕ → K := fun t => if s ≤ t then F (t - s) else 0
  have hshift_fun : (fun n => J (n + s)) = F := by
    funext n
    simp only [J]
    rw [if_pos (Nat.le_add_left s n)]
    congr 1
    omega
  have hJ_shift : Summable (fun n => J (n + s)) := by
    rw [hshift_fun]
    exact hF
  have hJ : Summable J := (summable_nat_add_iff (f := J) s).mp hJ_shift
  have hsum := hJ.sum_add_tsum_nat_add s
  have hzero : ∑ i ∈ Finset.range s, J i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [J, if_neg (by omega : ¬ s ≤ i)]
  rw [hzero, zero_add, hshift_fun] at hsum
  simpa only [J] using hsum

/-- Helper for E5a: twist an inverse `θ`-power. -/
private lemma theta_inv_pow_nat (m s k : ℕ) :
    (((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (k * φ.Q0 ^ s)) =
      ((theta Fq K ^ (φ.Q0 ^ (m + s)))⁻¹) ^ k := by
  rw [Nat.mul_comm k (φ.Q0 ^ s), pow_mul, inv_pow,
    ← pow_mul (theta Fq K) (φ.Q0 ^ m) (φ.Q0 ^ s), ← pow_add (φ.Q0) m s]

/-- Helper for E5a: coefficient formula for `(X - θ) f_u`. -/
private lemma coeff_filter_fSeries (u : K) (b : ℕ) :
    PowerSeries.coeff b ((PowerSeries.X - PowerSeries.C (theta Fq K)) * φ.fSeries u) =
      (∑' m, φ.expCoeff m * u ^ (φ.Q0 ^ m) *
          ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1) *
          (theta Fq K ^ (φ.Q0 ^ m) - theta Fq K)) -
        (if b = 0 then φ.expVal u else 0) := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  have hθ : theta Fq K ≠ 0 := by
    intro h
    have hn := hK.norm_theta
    rw [h, norm_zero] at hn
    have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
      have := Fintype.one_lt_card (α := Fq)
      exact_mod_cast (by omega : 0 < Fintype.card Fq)
    linarith
  have hsumX : ∀ b, Summable (fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m) *
      ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)) := fun b =>
    summable_coeff_terms (φ := φ) u b
  rcases b with _ | s
  · rw [sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul,
      coeff_fSeries (φ := φ) u 0, if_pos rfl, zero_sub]
    obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
    have hsumE : Summable (fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m)) :=
      summable_addConst_of_growth (two_le_Q0 (φ := φ)) φ.r_pos hC₂ u
    have hYeq : (fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m) *
          ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (0 + 1) *
          (theta Fq K ^ (φ.Q0 ^ m) - theta Fq K)) =
        fun m => (φ.expCoeff m * u ^ (φ.Q0 ^ m)) -
          theta Fq K * (φ.expCoeff m * u ^ (φ.Q0 ^ m) *
            ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (0 + 1)) := by
      funext m
      have hθN_ne : theta Fq K ^ (φ.Q0 ^ m) ≠ 0 := pow_ne_zero _ hθ
      simp only [zero_add, pow_one]
      calc φ.expCoeff m * u ^ (φ.Q0 ^ m) *
            (theta Fq K ^ (φ.Q0 ^ m))⁻¹ *
            (theta Fq K ^ (φ.Q0 ^ m) - theta Fq K)
          = φ.expCoeff m * u ^ (φ.Q0 ^ m) *
              (theta Fq K ^ (φ.Q0 ^ m) * (theta Fq K ^ (φ.Q0 ^ m))⁻¹) -
              theta Fq K * (φ.expCoeff m * u ^ (φ.Q0 ^ m) *
                (theta Fq K ^ (φ.Q0 ^ m))⁻¹) := by ring
        _ = φ.expCoeff m * u ^ (φ.Q0 ^ m) -
              theta Fq K * (φ.expCoeff m * u ^ (φ.Q0 ^ m) *
                (theta Fq K ^ (φ.Q0 ^ m))⁻¹) := by
            rw [mul_inv_cancel₀ hθN_ne, mul_one]
    have hYsum : Summable (fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m) *
          ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (0 + 1) *
          (theta Fq K ^ (φ.Q0 ^ m) - theta Fq K)) := by
      rw [hYeq]
      exact hsumE.sub (Summable.mul_left (theta Fq K) (hsumX 0))
    have htsumY : ∑' m, φ.expCoeff m * u ^ (φ.Q0 ^ m) *
          ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (0 + 1) *
          (theta Fq K ^ (φ.Q0 ^ m) - theta Fq K) =
        (∑' m, φ.expCoeff m * u ^ (φ.Q0 ^ m)) -
          theta Fq K * ∑' m, φ.expCoeff m * u ^ (φ.Q0 ^ m) *
            ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (0 + 1) := by
      rw [hYeq, Summable.tsum_sub hsumE (Summable.mul_left (theta Fq K) (hsumX 0)),
        tsum_mul_left]
    unfold DrinfeldData.expVal addConst
    rw [htsumY]
    ring
  · rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      coeff_fSeries (φ := φ) u s, coeff_fSeries (φ := φ) u (s + 1)]
    simp only [Nat.succ_ne_zero, if_false, sub_zero]
    rw [← tsum_mul_left (f := fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (s + 2)) (a := theta Fq K)]
    rw [← Summable.tsum_sub (hsumX s) (Summable.mul_left (theta Fq K) (hsumX (s + 1)))]
    refine tsum_congr fun m => ?_
    have hθN_ne : theta Fq K ^ (φ.Q0 ^ m) ≠ 0 := pow_ne_zero _ hθ
    have hpow : ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (s + 1) =
        theta Fq K ^ (φ.Q0 ^ m) * ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (s + 2) := by
      set A := theta Fq K ^ (φ.Q0 ^ m) with hA
      set inv := A⁻¹ with hinv
      calc inv ^ (s + 1) = 1 * inv ^ (s + 1) := (one_mul _).symm
        _ = (A * inv) * inv ^ (s + 1) := by rw [mul_inv_cancel₀ hθN_ne]
        _ = A * (inv * inv ^ (s + 1)) := by ring
        _ = A * inv ^ (s + 2) := by
            have h2 : inv ^ (s + 2) = inv * inv ^ (s + 1) := by
              rw [show s + 2 = 1 + (s + 1) by omega, pow_add, pow_one]
            rw [h2]
    rw [hpow]
    ring

/-- Helper for E5a: summability of a shifted sequence padded with zeros. -/
private lemma summable_shift_if {F : ℕ → K} (hF : Summable F) (s : ℕ) :
    Summable (fun t => if s ≤ t then F (t - s) else 0) := by
  let J : ℕ → K := fun t => if s ≤ t then F (t - s) else 0
  have hfun : (fun n => J (n + s)) = F := by
    funext n
    simp only [J]
    rw [if_pos (Nat.le_add_left s n)]
    congr 1
    omega
  have hshift : Summable (fun n => J (n + s)) := by
    rw [hfun]
    exact hF
  exact (summable_nat_add_iff (f := J) s).mp hshift

/-- Helper for E5a: the recurrence (crec) summed over `Fin φ.r`. -/
private lemma expCoeff_recurrence_fin {t : ℕ} (ht : 1 ≤ t) :
    (∑ j : Fin φ.r, if j.1 + 1 ≤ t then
      φ.κ (j.1 + 1) * φ.expCoeff (t - (j.1 + 1)) ^ (φ.Q0 ^ (j.1 + 1)) else 0) =
      (theta Fq K ^ (φ.Q0 ^ t) - theta Fq K) * φ.expCoeff t := by
  rcases t with _ | n
  · omega
  · have hdef : φ.expCoeff (n + 1) =
        (theta Fq K ^ (φ.Q0 ^ (n + 1)) - theta Fq K)⁻¹ *
          ∑ j ∈ Finset.range (min (n + 1) φ.r),
            φ.κ (j + 1) * φ.expCoeff (n - j) ^ (φ.Q0 ^ (j + 1)) := by
      rw [DrinfeldData.expCoeff]
    have hden_ne : theta Fq K ^ (φ.Q0 ^ (n + 1)) - theta Fq K ≠ 0 := by
      intro h0
      have hn := norm_theta_pow_sub_theta (φ := φ) (n := n + 1) (by omega)
      rw [h0, norm_zero] at hn
      have hB : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
        have := Fintype.one_lt_card (α := Fq)
        exact_mod_cast (by omega : 0 < Fintype.card Fq)
      have hpos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ (((φ.Q0 ^ (n + 1)) : ℕ) : ℝ) :=
        Real.rpow_pos_of_pos hB _
      linarith
    have hrhs : (theta Fq K ^ (φ.Q0 ^ (n + 1)) - theta Fq K) * φ.expCoeff (n + 1) =
        ∑ j ∈ Finset.range (min (n + 1) φ.r),
          φ.κ (j + 1) * φ.expCoeff (n - j) ^ (φ.Q0 ^ (j + 1)) := by
      rw [hdef, ← mul_assoc, mul_inv_cancel₀ hden_ne, one_mul]
    rw [hrhs]
    have hstep : (∑ j : Fin φ.r, if j.1 + 1 ≤ n + 1 then
          φ.κ (j.1 + 1) * φ.expCoeff (n + 1 - (j.1 + 1)) ^ (φ.Q0 ^ (j.1 + 1)) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin φ.r => j.1 + 1 ≤ n + 1),
          φ.κ (j.1 + 1) * φ.expCoeff (n + 1 - (j.1 + 1)) ^ (φ.Q0 ^ (j.1 + 1)) := by
      rw [Finset.sum_filter]
    rw [hstep]
    have hsub : ∀ j : Fin φ.r, n + 1 - (j.1 + 1) = n - j.1 := by intro j; omega
    simp_rw [hsub]
    refine Finset.sum_bij (fun (j : Fin φ.r) _ => j.1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      rw [lt_min_iff]
      exact ⟨by omega, j.2⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro b hb
      rw [Finset.mem_range] at hb
      have hbr : b < φ.r := lt_of_lt_of_le hb (min_le_right _ _)
      have hbt : b + 1 ≤ n + 1 := by
        have := lt_of_lt_of_le hb (min_le_left _ _)
        omega
      refine ⟨⟨b, hbr⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hbt⟩
    · intro j _
      rfl

/-- E5b. (tel), first identity: `(t - θ) f_u = ∑_{j=1}^r κ_j σ^j f_u - e(u)`. -/
theorem tel_series (u : K) :
    (PowerSeries.X - PowerSeries.C (theta Fq K)) * φ.fSeries u =
      ∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol u j - PowerSeries.C (φ.expVal u) := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  haveI : CharP K (ringChar Fq) := charP_K_ringChar (Fq := Fq) (K := K)
  haveI : Fact (Nat.Prime (ringChar Fq)) :=
    ⟨Or.resolve_right (CharP.char_is_prime_or_zero Fq (ringChar Fq))
      (CharP.char_ne_zero_of_finite Fq (ringChar Fq))⟩
  refine PowerSeries.ext fun b => ?_
  let G : Fin φ.r → ℕ → K := fun j m =>
    φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) *
      u ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
      ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ ((b + 1) * φ.Q0 ^ (j.1 + 1))
  have hGsumm : ∀ j : Fin φ.r, Summable (G j) := by
    intro j
    obtain ⟨k, hk⟩ := exists_Q0_pow_eq_char_pow (φ := φ) j.1
    have hX : Summable (fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)) :=
      summable_coeff_terms (φ := φ) u b
    have hpow := summable_pow_charP (Fq := Fq) (K := K) (p := ringChar Fq) k hX
    have hfun : (fun m => (φ.expCoeff m * u ^ (φ.Q0 ^ m) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ (b + 1)) ^ ((ringChar Fq) ^ k)) = G j := by
      funext m
      simp only [G]
      rw [← hk, mul_pow, mul_pow,
        ← pow_mul u (φ.Q0 ^ m) (φ.Q0 ^ (j.1 + 1)),
        ← pow_mul ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) (b + 1) (φ.Q0 ^ (j.1 + 1))]
    rw [hfun] at hpow
    exact hpow
  let H : Fin φ.r → ℕ → K := fun j t =>
    if j.1 + 1 ≤ t then
      φ.expCoeff (t - (j.1 + 1)) ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ t) *
        ((theta Fq K ^ (φ.Q0 ^ t))⁻¹) ^ (b + 1)
    else 0
  have hGH : ∀ (j : Fin φ.r) (t : ℕ),
      (if j.1 + 1 ≤ t then G j (t - (j.1 + 1)) else 0) = H j t := by
    intro j t
    by_cases ht : j.1 + 1 ≤ t
    · rw [if_pos ht]
      simp only [G, H, if_pos ht]
      have hu_sub : φ.Q0 ^ (t - (j.1 + 1)) * φ.Q0 ^ (j.1 + 1) = φ.Q0 ^ t := by
        rw [← pow_add]
        congr 1
        omega
      have hinv_sub := theta_inv_pow_nat (φ := φ) (t - (j.1 + 1)) (j.1 + 1) (b + 1)
      have hidx : t - (j.1 + 1) + (j.1 + 1) = t := by omega
      rw [hidx] at hinv_sub
      rw [hu_sub, hinv_sub]
    · rw [if_neg ht]
      simp only [H, if_neg ht]
  have hcoeffGj : ∀ j : Fin φ.r,
      PowerSeries.coeff b (φ.Gcol u j) = ∑' t, H j t := by
    intro j
    rw [coeff_Gcol (φ := φ) u j b]
    rw [tsum_eq_tsum_shift (j.1 + 1) (hGsumm j)]
    exact tsum_congr (hGH j)
  have hHsumm : ∀ j : Fin φ.r, Summable (H j) := by
    intro j
    exact (summable_shift_if (F := G j) (hGsumm j) (j.1 + 1)).congr (hGH j)
  have hinner_sum : ∑' t, (∑ j : Fin φ.r, φ.κ (j.1 + 1) * H j t) =
      ∑' t, (theta Fq K ^ (φ.Q0 ^ t) - theta Fq K) * φ.expCoeff t *
        u ^ (φ.Q0 ^ t) * ((theta Fq K ^ (φ.Q0 ^ t))⁻¹) ^ (b + 1) := by
    refine tsum_congr fun t => ?_
    by_cases ht : t = 0
    · subst ht
      have hH0 : ∀ j : Fin φ.r, H j 0 = 0 := by
        intro j
        simp only [H]
        rw [if_neg (by omega : ¬ j.1 + 1 ≤ 0)]
      rw [Finset.sum_eq_zero (fun j _ => by rw [hH0 j, mul_zero])]
      simp
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
      have hKH : ∀ j : Fin φ.r, φ.κ (j.1 + 1) * H j t =
          (if j.1 + 1 ≤ t then
              φ.κ (j.1 + 1) * φ.expCoeff (t - (j.1 + 1)) ^ (φ.Q0 ^ (j.1 + 1))
            else 0) *
            (u ^ (φ.Q0 ^ t) * ((theta Fq K ^ (φ.Q0 ^ t))⁻¹) ^ (b + 1)) := by
        intro j
        simp only [H]
        by_cases hj : j.1 + 1 ≤ t
        · rw [if_pos hj, if_pos hj]
          ring
        · rw [if_neg hj, if_neg hj]
          ring
      calc ∑ j : Fin φ.r, φ.κ (j.1 + 1) * H j t
          = ∑ j : Fin φ.r, (if j.1 + 1 ≤ t then
                φ.κ (j.1 + 1) * φ.expCoeff (t - (j.1 + 1)) ^ (φ.Q0 ^ (j.1 + 1))
              else 0) *
                (u ^ (φ.Q0 ^ t) * ((theta Fq K ^ (φ.Q0 ^ t))⁻¹) ^ (b + 1)) :=
              Finset.sum_congr rfl fun j _ => hKH j
        _ = (∑ j : Fin φ.r, if j.1 + 1 ≤ t then
                φ.κ (j.1 + 1) * φ.expCoeff (t - (j.1 + 1)) ^ (φ.Q0 ^ (j.1 + 1))
              else 0) *
              (u ^ (φ.Q0 ^ t) * ((theta Fq K ^ (φ.Q0 ^ t))⁻¹) ^ (b + 1)) := by
              rw [Finset.sum_mul]
        _ = (theta Fq K ^ (φ.Q0 ^ t) - theta Fq K) * φ.expCoeff t *
              (u ^ (φ.Q0 ^ t) * ((theta Fq K ^ (φ.Q0 ^ t))⁻¹) ^ (b + 1)) := by
              rw [expCoeff_recurrence_fin (φ := φ) ht1]
        _ = (theta Fq K ^ (φ.Q0 ^ t) - theta Fq K) * φ.expCoeff t *
              u ^ (φ.Q0 ^ t) * ((theta Fq K ^ (φ.Q0 ^ t))⁻¹) ^ (b + 1) := by
              ring
  have hcoeff_sum : PowerSeries.coeff b (∑ j : Fin φ.r,
      PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol u j) =
      ∑ j : Fin φ.r, φ.κ (j.1 + 1) * PowerSeries.coeff b (φ.Gcol u j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_C_mul]
  have hRfinal : PowerSeries.coeff b (∑ j : Fin φ.r,
      PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol u j - PowerSeries.C (φ.expVal u)) =
      (∑' t, ∑ j : Fin φ.r, φ.κ (j.1 + 1) * H j t) -
        (if b = 0 then φ.expVal u else 0) := by
    rw [map_sub, hcoeff_sum, PowerSeries.coeff_C]
    congr 1
    calc ∑ j : Fin φ.r, φ.κ (j.1 + 1) * PowerSeries.coeff b (φ.Gcol u j)
        = ∑ j : Fin φ.r, ∑' t, φ.κ (j.1 + 1) * H j t := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hcoeffGj j, tsum_mul_left]
      _ = ∑' t, ∑ j : Fin φ.r, φ.κ (j.1 + 1) * H j t := by
            refine (Summable.tsum_finsetSum (s := Finset.univ)
              (f := fun j t => φ.κ (j.1 + 1) * H j t) ?_).symm
            intro j _
            exact Summable.mul_left _ (hHsumm j)
  rw [coeff_filter_fSeries (φ := φ) u b, hRfinal, hinner_sum]
  congr 1
  refine tsum_congr fun t => ?_
  ring

/-- Helper for E5a: `θ^{Q₀^m} - θ` is nonzero for `m ≥ 1`. -/
private lemma theta_pow_sub_theta_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    theta Fq K ^ (φ.Q0 ^ m) - theta Fq K ≠ 0 := by
  intro h0
  have hn := norm_theta_pow_sub_theta (φ := φ) (n := m) hm
  rw [h0, norm_zero] at hn
  have hB : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
    have := Fintype.one_lt_card (α := Fq)
    exact_mod_cast (by omega : 0 < Fintype.card Fq)
  have hpos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ (((φ.Q0 ^ m) : ℕ) : ℝ) :=
    Real.rpow_pos_of_pos hB _
  linarith

/-- E5c. (tel), second identity: `∑_{j=1}^r κ_j F_j(u) = e(u) - u`. -/
theorem tel_values (u : K) :
    ∑ j : Fin φ.r, φ.κ (j.1 + 1) * φ.Fval u j = φ.expVal u - u := by
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  let Cfun : Fin φ.r → ℕ → K := fun j m => φ.colCoeff 0 j.1 m * u ^ (φ.Q0 ^ m)
  have hFsumm : ∀ j : Fin φ.r, Summable (Cfun j) := by
    intro j
    obtain ⟨C, hC⟩ := exists_growth_colCoeff (φ := φ) 0 j.1
    simpa only [Cfun] using
      summable_addConst_of_growth (two_le_Q0 (φ := φ)) φ.r_pos hC u
  have hFval : ∀ j : Fin φ.r, φ.Fval u j = ∑' m, Cfun j m := by
    intro j
    simp only [DrinfeldData.Fval, addConst, Cfun]
  have hLHS : ∑ j : Fin φ.r, φ.κ (j.1 + 1) * φ.Fval u j =
      ∑' m, ∑ j : Fin φ.r, φ.κ (j.1 + 1) * Cfun j m := by
    calc ∑ j : Fin φ.r, φ.κ (j.1 + 1) * φ.Fval u j
        = ∑ j : Fin φ.r, ∑' m, φ.κ (j.1 + 1) * Cfun j m := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hFval j, tsum_mul_left]
      _ = ∑' m, ∑ j : Fin φ.r, φ.κ (j.1 + 1) * Cfun j m := by
          refine (Summable.tsum_finsetSum (s := Finset.univ)
            (f := fun j m => φ.κ (j.1 + 1) * Cfun j m) ?_).symm
          intro j _
          exact Summable.mul_left _ (hFsumm j)
  have hterm : ∀ m : ℕ, ∑ j : Fin φ.r, φ.κ (j.1 + 1) * Cfun j m =
      if m = 0 then 0 else φ.expCoeff m * u ^ (φ.Q0 ^ m) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Cfun, DrinfeldData.colCoeff, if_neg (by omega : ¬ j.1 + 1 ≤ 0),
        zero_mul, mul_zero]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hden_ne := theta_pow_sub_theta_ne_zero (φ := φ) hm1
      have hKH : ∀ j : Fin φ.r, φ.κ (j.1 + 1) * Cfun j m =
          (if j.1 + 1 ≤ m then
              φ.κ (j.1 + 1) * φ.expCoeff (m - (j.1 + 1)) ^ (φ.Q0 ^ (j.1 + 1))
            else 0) *
            ((theta Fq K ^ (φ.Q0 ^ m) - theta Fq K)⁻¹ * u ^ (φ.Q0 ^ m)) := by
        intro j
        simp only [Cfun, DrinfeldData.colCoeff]
        by_cases hj : j.1 + 1 ≤ m
        · rw [if_pos hj, if_pos hj]
          rw [div_eq_mul_inv]
          ring
        · rw [if_neg hj, if_neg hj]
          ring
      calc ∑ j : Fin φ.r, φ.κ (j.1 + 1) * Cfun j m
          = ∑ j : Fin φ.r, (if j.1 + 1 ≤ m then
                φ.κ (j.1 + 1) * φ.expCoeff (m - (j.1 + 1)) ^ (φ.Q0 ^ (j.1 + 1))
              else 0) *
              ((theta Fq K ^ (φ.Q0 ^ m) - theta Fq K)⁻¹ * u ^ (φ.Q0 ^ m)) :=
              Finset.sum_congr rfl fun j _ => hKH j
        _ = (∑ j : Fin φ.r, if j.1 + 1 ≤ m then
                φ.κ (j.1 + 1) * φ.expCoeff (m - (j.1 + 1)) ^ (φ.Q0 ^ (j.1 + 1))
              else 0) *
              ((theta Fq K ^ (φ.Q0 ^ m) - theta Fq K)⁻¹ * u ^ (φ.Q0 ^ m)) := by
              rw [Finset.sum_mul]
        _ = ((theta Fq K ^ (φ.Q0 ^ m) - theta Fq K) * φ.expCoeff m) *
              ((theta Fq K ^ (φ.Q0 ^ m) - theta Fq K)⁻¹ * u ^ (φ.Q0 ^ m)) := by
              rw [expCoeff_recurrence_fin (φ := φ) hm1]
        _ = φ.expCoeff m * u ^ (φ.Q0 ^ m) := by
              calc ((theta Fq K ^ (φ.Q0 ^ m) - theta Fq K) * φ.expCoeff m) *
                    ((theta Fq K ^ (φ.Q0 ^ m) - theta Fq K)⁻¹ * u ^ (φ.Q0 ^ m))
                  = ((theta Fq K ^ (φ.Q0 ^ m) - theta Fq K) *
                      (theta Fq K ^ (φ.Q0 ^ m) - theta Fq K)⁻¹) *
                      (φ.expCoeff m * u ^ (φ.Q0 ^ m)) := by ring
                _ = φ.expCoeff m * u ^ (φ.Q0 ^ m) := by
                    rw [mul_inv_cancel₀ hden_ne]
                    ring
        _ = (if m = 0 then 0 else φ.expCoeff m * u ^ (φ.Q0 ^ m)) := by
              rw [if_neg hm]
  let E : ℕ → K := fun m => φ.expCoeff m * u ^ (φ.Q0 ^ m)
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  have hsumE : Summable E :=
    summable_addConst_of_growth (two_le_Q0 (φ := φ)) φ.r_pos hC₂ u
  have hdelta : Summable (fun m : ℕ => if m = 0 then E 0 else (0 : K)) := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro m hm
    have hmn : m ≠ 0 := by simpa using hm
    simp [hmn]
  have hH : (fun m : ℕ => if m = 0 then (0 : K) else E m) =
      fun m : ℕ => E m - (if m = 0 then E 0 else (0 : K)) := by
    funext m
    by_cases hm : m = 0
    · subst hm
      simp
    · simp [hm]
  have htsum_delta : ∑' m : ℕ, (if m = 0 then E 0 else (0 : K)) = E 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro b hb
      simp [hb]
  have hE0 : E 0 = u := by
    simp [E, DrinfeldData.expCoeff]
  calc ∑ j : Fin φ.r, φ.κ (j.1 + 1) * φ.Fval u j
      = ∑' m, (if m = 0 then (0 : K) else E m) := by
        rw [hLHS]
        refine tsum_congr fun m => ?_
        exact hterm m
    _ = ∑' m, (E m - (if m = 0 then E 0 else (0 : K))) := by rw [hH]
    _ = (∑' m, E m) - ∑' m, (if m = 0 then E 0 else (0 : K)) :=
        Summable.tsum_sub hsumE hdelta
    _ = (∑' m, E m) - u := by rw [htsum_delta, hE0]
    _ = φ.expVal u - u := by
        unfold DrinfeldData.expVal addConst
        rfl

/-- Helper for E5b: coefficients of `coeffPow`. -/
private lemma coeff_coeffPow (B : ℕ) (f : PowerSeries K) (b : ℕ) :
    PowerSeries.coeff b (coeffPow B f) = (PowerSeries.coeff b f) ^ B := by
  unfold coeffPow
  exact PowerSeries.coeff_mk b _

/-- Helper for E5b: `coeffPow (p^k)` is the coefficient Frobenius `coeffFrob p k`. -/
private lemma coeffPow_eq_coeffFrob {p k : ℕ} [ExpChar K p] {B : ℕ} (hk : B = p ^ k)
    (f : PowerSeries K) : coeffPow B f = coeffFrob p k f := by
  ext b
  rw [coeff_coeffPow, coeff_coeffFrob, hk]

/-- Helper for E5b: additivity of `coeffPow φ.Q0`. -/
private lemma coeffPow_Q0_add {p k : ℕ} [ExpChar K p] (hk : φ.Q0 = p ^ k)
    (f g : PowerSeries K) :
    coeffPow φ.Q0 (f + g) = coeffPow φ.Q0 f + coeffPow φ.Q0 g := by
  rw [coeffPow_eq_coeffFrob hk, coeffPow_eq_coeffFrob hk, coeffPow_eq_coeffFrob hk]
  exact map_add (coeffFrob p k) f g

/-- Helper for E5b: subtractivity of `coeffPow φ.Q0`. -/
private lemma coeffPow_Q0_sub {p k : ℕ} [ExpChar K p] (hk : φ.Q0 = p ^ k)
    (f g : PowerSeries K) :
    coeffPow φ.Q0 (f - g) = coeffPow φ.Q0 f - coeffPow φ.Q0 g := by
  rw [coeffPow_eq_coeffFrob hk, coeffPow_eq_coeffFrob hk, coeffPow_eq_coeffFrob hk]
  exact map_sub (coeffFrob p k) f g

/-- Helper for E5b: multiplicativity of `coeffPow φ.Q0`. -/
private lemma coeffPow_Q0_mul {p k : ℕ} [ExpChar K p] (hk : φ.Q0 = p ^ k)
    (f g : PowerSeries K) :
    coeffPow φ.Q0 (f * g) = coeffPow φ.Q0 f * coeffPow φ.Q0 g := by
  rw [coeffPow_eq_coeffFrob hk, coeffPow_eq_coeffFrob hk, coeffPow_eq_coeffFrob hk]
  exact map_mul (coeffFrob p k) f g

/-- Helper for E5b: finite sums under `coeffPow φ.Q0`. -/
private lemma coeffPow_Q0_sum {p k : ℕ} [ExpChar K p] (hk : φ.Q0 = p ^ k)
    {ι : Type*} (s : Finset ι) (f : ι → PowerSeries K) :
    coeffPow φ.Q0 (∑ i ∈ s, f i) = ∑ i ∈ s, coeffPow φ.Q0 (f i) := by
  rw [coeffPow_eq_coeffFrob hk, map_sum]
  exact Finset.sum_congr rfl fun i _ => (coeffPow_eq_coeffFrob hk (f i)).symm

/-- Helper for E5b: `σ` fixes the constant `a` by raising it to `Q₀`. -/
private lemma coeffPow_Q0_C (a : K) :
    coeffPow φ.Q0 (PowerSeries.C a) = PowerSeries.C (a ^ φ.Q0) := by
  have hQ0pos : 0 < φ.Q0 := by have := two_le_Q0 (φ := φ); omega
  ext b
  rw [coeff_coeffPow, PowerSeries.coeff_C, PowerSeries.coeff_C]
  by_cases hb : b = 0
  · subst hb
    simp
  · simp [hb, zero_pow hQ0pos.ne']

/-- Helper for E5b: `σ` fixes `X`. -/
private lemma coeffPow_Q0_X :
    coeffPow φ.Q0 (PowerSeries.X : PowerSeries K) = (PowerSeries.X : PowerSeries K) := by
  have hQ0pos : 0 < φ.Q0 := by have := two_le_Q0 (φ := φ); omega
  ext b
  rw [coeff_coeffPow, PowerSeries.coeff_X]
  by_cases hb : b = 1
  · subst hb
    simp
  · simp [hb, zero_pow hQ0pos.ne']

/-- Helper for E5b: `σ G_{u,i} = G_{u,i+1}` away from the last entry. -/
private lemma coeffPow_Q0_Gcol_succ (u : K) (j : Fin φ.r) (hj : j.1 + 1 < φ.r) :
    coeffPow φ.Q0 (φ.Gcol u j) = φ.Gcol u (⟨j.1 + 1, hj⟩ : Fin φ.r) := by
  have hcomp : ∀ (A B : ℕ) (f : PowerSeries K),
      coeffPow A (coeffPow B f) = coeffPow (B * A) f := by
    intro A B f
    ext b
    rw [coeff_coeffPow, coeff_coeffPow, coeff_coeffPow, ← pow_mul]
  rw [DrinfeldData.Gcol, DrinfeldData.Gcol, hcomp]
  have hexp : φ.Q0 ^ (j.1 + 1) * φ.Q0 = φ.Q0 ^ ((⟨j.1 + 1, hj⟩ : Fin φ.r).1 + 1) :=
    (pow_succ (φ.Q0) (j.1 + 1)).symm
  rw [hexp]

/-- Helper for E5b: the Frobenius twist of the telescoping identity. -/
private lemma coeffPow_Q0_tel_series (u : K) :
    (PowerSeries.X - PowerSeries.C (theta Fq K ^ φ.Q0)) * φ.Gcol u ⟨0, φ.r_pos⟩ =
      ∑ j : Fin φ.r, PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) *
          coeffPow φ.Q0 (φ.Gcol u j) -
        PowerSeries.C ((φ.expVal u) ^ φ.Q0) := by
  haveI : CharP K (ringChar Fq) := charP_K_ringChar (Fq := Fq) (K := K)
  haveI : Fact (Nat.Prime (ringChar Fq)) :=
    ⟨Or.resolve_right (CharP.char_is_prime_or_zero Fq (ringChar Fq))
      (CharP.char_ne_zero_of_finite Fq (ringChar Fq))⟩
  obtain ⟨k, hk⟩ := exists_Q0_pow_eq_char_pow (φ := φ) 0
  have hk' : φ.Q0 = ringChar Fq ^ k := by simpa using hk
  have hL : coeffPow φ.Q0
        ((PowerSeries.X - PowerSeries.C (theta Fq K)) * φ.fSeries u) =
      (PowerSeries.X - PowerSeries.C (theta Fq K ^ φ.Q0)) *
        φ.Gcol u ⟨0, φ.r_pos⟩ := by
    rw [coeffPow_Q0_mul (φ := φ) hk', coeffPow_Q0_sub (φ := φ) hk',
      coeffPow_Q0_X (φ := φ), coeffPow_Q0_C (φ := φ)]
    congr 1
    unfold DrinfeldData.Gcol
    simp
  have hR : coeffPow φ.Q0
        (∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol u j -
          PowerSeries.C (φ.expVal u)) =
      ∑ j : Fin φ.r, PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) *
          coeffPow φ.Q0 (φ.Gcol u j) -
        PowerSeries.C ((φ.expVal u) ^ φ.Q0) := by
    rw [coeffPow_Q0_sub (φ := φ) hk']
    congr 1
    · rw [coeffPow_Q0_sum (φ := φ) hk']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeffPow_Q0_mul (φ := φ) hk', coeffPow_Q0_C (φ := φ)]
    · rw [coeffPow_Q0_C (φ := φ)]
  have ht := congrArg (coeffPow φ.Q0) (tel_series (φ := φ) u)
  rw [← hL, ht, hR]

/-- E5d. (comp): `σ G_u = A_φ(t) G_u + b_φ(e(u))`, entrywise. -/
theorem comp_series (u : K) (i : Fin φ.r) :
    coeffPow φ.Q0 (φ.Gcol u i) =
      ∑ k : Fin φ.r, (φ.Amat i k : PowerSeries K) * φ.Gcol u k +
        PowerSeries.C (φ.bvec (φ.expVal u) i) := by
  by_cases hi : i.1 + 1 < φ.r
  · rw [coeffPow_Q0_Gcol_succ (φ := φ) u i hi]
    have hAm : ∀ k : Fin φ.r, (φ.Amat i k : PowerSeries K) =
        ((if k.1 = i.1 + 1 then (1 : Polynomial K) else 0 : Polynomial K) :
          PowerSeries K) := by
      intro k
      unfold DrinfeldData.Amat
      rw [if_pos hi]
    have hbv : φ.bvec (φ.expVal u) i = 0 := by
      unfold DrinfeldData.bvec
      rw [if_neg (by omega)]
    rw [hbv]
    have hsum : ∑ k : Fin φ.r, (φ.Amat i k : PowerSeries K) * φ.Gcol u k =
        φ.Gcol u (⟨i.1 + 1, hi⟩ : Fin φ.r) := by
      rw [Finset.sum_eq_single (⟨i.1 + 1, hi⟩ : Fin φ.r)]
      · simp [hAm]
      · intro k _ hk
        have hne : k.1 ≠ i.1 + 1 := by intro h; exact hk (Fin.ext h)
        rw [hAm k]
        simp [hne]
      · intro hbad
        exact absurd (Finset.mem_univ _) hbad
    rw [hsum]
    simp
  · have hir : i.1 + 1 = φ.r := by
      have := i.isLt
      omega
    let j0 : Fin φ.r := ⟨0, φ.r_pos⟩
    let nxt : Fin φ.r → Fin φ.r := fun j =>
      if h : j.1 + 1 < φ.r then ⟨j.1 + 1, h⟩ else j0
    have hjlt : ∀ j : Fin φ.r, j ≠ i → j.1 + 1 < φ.r := by
      intro j hjne
      have hne : j.1 ≠ i.1 := fun h => hjne (Fin.ext h)
      have := j.isLt
      omega
    have hnxt_val : ∀ j : Fin φ.r, j ≠ i → (nxt j).1 = j.1 + 1 := by
      intro j hjne
      simp [nxt, hjlt j hjne]
    have hsplit : ∑ j : Fin φ.r, PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) *
        coeffPow φ.Q0 (φ.Gcol u j) =
      (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
          PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
        PowerSeries.C ((φ.κ (i.1 + 1)) ^ φ.Q0) * coeffPow φ.Q0 (φ.Gcol u i) := by
      let F : Fin φ.r → PowerSeries K := fun j =>
        PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * coeffPow φ.Q0 (φ.Gcol u j)
      let G : Fin φ.r → PowerSeries K := fun j =>
        PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)
      calc ∑ j : Fin φ.r, F j
          = F i + ∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i, F j :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        _ = F i + ∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i, G j := by
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
            have hlt := hjlt j hjne
            have h1 := coeffPow_Q0_Gcol_succ (φ := φ) u j hlt
            have h2 : (⟨j.1 + 1, hlt⟩ : Fin φ.r) = nxt j := by
              apply Fin.ext
              simp [nxt, hlt]
            dsimp only [F, G]
            rw [h1, h2]
        _ = (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
              PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
              PowerSeries.C ((φ.κ (i.1 + 1)) ^ φ.Q0) * coeffPow φ.Q0 (φ.Gcol u i) := by
            simp only [F, G]
            ring
    have htw2 : (PowerSeries.X - PowerSeries.C (theta Fq K ^ φ.Q0)) *
        φ.Gcol u ⟨0, φ.r_pos⟩ =
        (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
          PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
        PowerSeries.C ((φ.κ φ.r) ^ φ.Q0) * coeffPow φ.Q0 (φ.Gcol u i) -
        PowerSeries.C ((φ.expVal u) ^ φ.Q0) := by
      rw [coeffPow_Q0_tel_series (φ := φ) u, hsplit]
      have hir' : φ.κ (i.1 + 1) = φ.κ φ.r := by rw [hir]
      rw [hir']
    let cF : K := (φ.κ φ.r)⁻¹ ^ φ.Q0
    let c : PowerSeries K := PowerSeries.C cF
    have hcoef1 : cF * (φ.κ φ.r ^ φ.Q0) = 1 := by
      simp only [cF]
      rw [← mul_pow, inv_mul_cancel₀ φ.κ_top, one_pow]
    have hc_coeff : c * PowerSeries.C ((φ.κ φ.r) ^ φ.Q0) = 1 := by
      calc c * PowerSeries.C ((φ.κ φ.r) ^ φ.Q0)
          = PowerSeries.C cF * PowerSeries.C ((φ.κ φ.r) ^ φ.Q0) := rfl
        _ = PowerSeries.C (cF * (φ.κ φ.r ^ φ.Q0)) :=
            (map_mul PowerSeries.C cF ((φ.κ φ.r) ^ φ.Q0)).symm
        _ = 1 := by rw [hcoef1, map_one]
    have hAm_last : ∀ k : Fin φ.r, (φ.Amat i k : PowerSeries K) =
        PowerSeries.C cF *
          (if k.1 = 0 then (PowerSeries.X - PowerSeries.C (theta Fq K ^ φ.Q0))
           else -PowerSeries.C (φ.κ k.1 ^ φ.Q0)) := by
      intro k
      unfold DrinfeldData.Amat
      rw [if_neg (by omega : ¬ i.1 + 1 < φ.r)]
      by_cases hk : k.1 = 0
      · simp [hk, cF]
      · simp [hk, cF]
    have hAsum : ∑ k : Fin φ.r, (φ.Amat i k : PowerSeries K) * φ.Gcol u k =
        PowerSeries.C cF * (PowerSeries.X - PowerSeries.C (theta Fq K ^ φ.Q0)) *
          φ.Gcol u j0 -
        ∑ k ∈ (Finset.univ : Finset (Fin φ.r)).erase j0,
          PowerSeries.C cF * PowerSeries.C ((φ.κ k.1) ^ φ.Q0) * φ.Gcol u k := by
      let H : Fin φ.r → PowerSeries K := fun k =>
        (φ.Amat i k : PowerSeries K) * φ.Gcol u k
      let A0 : PowerSeries K := PowerSeries.C cF *
        (PowerSeries.X - PowerSeries.C (theta Fq K ^ φ.Q0)) * φ.Gcol u j0
      let B : Fin φ.r → PowerSeries K := fun k =>
        PowerSeries.C cF * PowerSeries.C ((φ.κ k.1) ^ φ.Q0) * φ.Gcol u k
      have hH : ∀ k, H k = if k = j0 then A0 else -B k := by
        intro k
        by_cases hk : k = j0
        · subst hk
          simp [H, A0, B, j0, hAm_last]
        · have hkval : k.1 ≠ 0 := by
            intro hval
            apply hk
            apply Fin.ext
            simpa [j0] using hval
          simp [H, A0, B, hAm_last, hk, hkval]
      calc ∑ k : Fin φ.r, H k
          = H j0 + ∑ k ∈ (Finset.univ : Finset (Fin φ.r)).erase j0, H k :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
        _ = A0 + ∑ k ∈ (Finset.univ : Finset (Fin φ.r)).erase j0, (-B k) := by
            congr 1
            · rw [hH j0]
              simp
            · refine Finset.sum_congr rfl fun k hk => ?_
              have hkne : k ≠ j0 := (Finset.mem_erase.mp hk).1
              rw [hH k]
              simp [hkne]
        _ = A0 - ∑ k ∈ (Finset.univ : Finset (Fin φ.r)).erase j0, B k := by
            rw [Finset.sum_neg_distrib]
            ring
    let prv : Fin φ.r → Fin φ.r := fun k =>
      if h : 0 < k.1 then ⟨k.1 - 1, by have := k.isLt; omega⟩ else j0
    have hreindex :
        PowerSeries.C cF *
          (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
            PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) =
        ∑ k ∈ (Finset.univ : Finset (Fin φ.r)).erase j0,
          PowerSeries.C cF * PowerSeries.C ((φ.κ k.1) ^ φ.Q0) * φ.Gcol u k := by
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc]
      refine Finset.sum_nbij' nxt prv ?_ ?_ ?_ ?_ ?_
      · intro a ha
        have hane : a ≠ i := (Finset.mem_erase.mp ha).1
        have hval : (nxt a).1 = a.1 + 1 := hnxt_val a hane
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h
        have hv : (nxt a).1 = 0 := by rw [h]
        omega
      · intro b hb
        have hbne : b ≠ j0 := (Finset.mem_erase.mp hb).1
        have hval0 : b.1 ≠ 0 := by
          intro h0
          apply hbne
          apply Fin.ext
          simpa [j0] using h0
        have hpos : 0 < b.1 := Nat.pos_of_ne_zero hval0
        have hprvval : (prv b).1 = b.1 - 1 := by simp [prv, hpos]
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hveq : (prv b).1 = i.1 := by rw [heq]
        have hir' : i.1 = φ.r - 1 := by omega
        have hb_lt := b.isLt
        omega
      · intro a ha
        have hane : a ≠ i := (Finset.mem_erase.mp ha).1
        have hval : (nxt a).1 = a.1 + 1 := hnxt_val a hane
        have hpos : 0 < (nxt a).1 := by rw [hval]; omega
        apply Fin.ext
        simp [prv, hpos, hval]
      · intro b hb
        have hbne : b ≠ j0 := (Finset.mem_erase.mp hb).1
        have hval0 : b.1 ≠ 0 := by
          intro h0
          apply hbne
          apply Fin.ext
          simpa [j0] using h0
        have hpos : 0 < b.1 := Nat.pos_of_ne_zero hval0
        have hprvval : (prv b).1 = b.1 - 1 := by simp [prv, hpos]
        have hlt : (prv b).1 + 1 < φ.r := by
          rw [hprvval]
          have := b.isLt
          omega
        apply Fin.ext
        dsimp only [nxt]
        rw [dif_pos hlt]
        simp [hprvval]
        omega
      · intro a ha
        have hane : a ≠ i := (Finset.mem_erase.mp ha).1
        have hval : (nxt a).1 = a.1 + 1 := hnxt_val a hane
        simp only [hval]
    have h2 : c * ((PowerSeries.X - PowerSeries.C (theta Fq K ^ φ.Q0)) *
          φ.Gcol u ⟨0, φ.r_pos⟩) =
        c * (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
          PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
        coeffPow φ.Q0 (φ.Gcol u i) -
        c * PowerSeries.C ((φ.expVal u) ^ φ.Q0) := by
      calc c * ((PowerSeries.X - PowerSeries.C (theta Fq K ^ φ.Q0)) *
            φ.Gcol u ⟨0, φ.r_pos⟩)
          = c * ((∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
              PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
              PowerSeries.C ((φ.κ φ.r) ^ φ.Q0) * coeffPow φ.Q0 (φ.Gcol u i) -
              PowerSeries.C ((φ.expVal u) ^ φ.Q0)) := by rw [htw2]
        _ = c * (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
              PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
              c * (PowerSeries.C ((φ.κ φ.r) ^ φ.Q0) * coeffPow φ.Q0 (φ.Gcol u i)) -
              c * PowerSeries.C ((φ.expVal u) ^ φ.Q0) := by ring
        _ = c * (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
              PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
              (c * PowerSeries.C ((φ.κ φ.r) ^ φ.Q0)) * coeffPow φ.Q0 (φ.Gcol u i) -
              c * PowerSeries.C ((φ.expVal u) ^ φ.Q0) := by ring
        _ = c * (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
              PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
              coeffPow φ.Q0 (φ.Gcol u i) -
              c * PowerSeries.C ((φ.expVal u) ^ φ.Q0) := by
            rw [hc_coeff, one_mul]
    have hT : coeffPow φ.Q0 (φ.Gcol u i) =
        c * ((PowerSeries.X - PowerSeries.C (theta Fq K ^ φ.Q0)) *
          φ.Gcol u ⟨0, φ.r_pos⟩) -
        c * (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
          PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
        c * PowerSeries.C ((φ.expVal u) ^ φ.Q0) := by
      calc coeffPow φ.Q0 (φ.Gcol u i)
          = (c * (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
              PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
              coeffPow φ.Q0 (φ.Gcol u i) -
              c * PowerSeries.C ((φ.expVal u) ^ φ.Q0)) -
            c * (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
              PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
            c * PowerSeries.C ((φ.expVal u) ^ φ.Q0) := by ring
        _ = c * ((PowerSeries.X - PowerSeries.C (theta Fq K ^ φ.Q0)) *
              φ.Gcol u ⟨0, φ.r_pos⟩) -
            c * (∑ j ∈ (Finset.univ : Finset (Fin φ.r)).erase i,
              PowerSeries.C ((φ.κ (j.1 + 1)) ^ φ.Q0) * φ.Gcol u (nxt j)) +
            c * PowerSeries.C ((φ.expVal u) ^ φ.Q0) := by rw [← h2]
    have hbv_last : φ.bvec (φ.expVal u) i = cF * (φ.expVal u) ^ φ.Q0 := by
      unfold DrinfeldData.bvec
      rw [if_pos hir]
    rw [hT, hAsum, ← hreindex]
    have hbvC : PowerSeries.C (φ.bvec (φ.expVal u) i) =
        c * PowerSeries.C ((φ.expVal u) ^ φ.Q0) := by
      rw [hbv_last]
      calc PowerSeries.C (cF * (φ.expVal u) ^ φ.Q0)
          = PowerSeries.C cF * PowerSeries.C ((φ.expVal u) ^ φ.Q0) :=
            map_mul PowerSeries.C cF ((φ.expVal u) ^ φ.Q0)
        _ = c * PowerSeries.C ((φ.expVal u) ^ φ.Q0) := rfl
    rw [hbvC]
    ring

/-- Helper for E5b: determinant of a shift matrix with arbitrary last row. -/
private lemma det_shift_last {R : Type*} [CommRing R] (N : ℕ) (hN : 0 < N)
    (a : Fin N → R) :
    (Matrix.of fun i j : Fin N =>
      if i.1 + 1 < N then (if j.1 = i.1 + 1 then (1 : R) else 0) else a j).det =
      (-1) ^ (N - 1) * a ⟨0, hN⟩ := by
  rcases N with _ | n
  · omega
  · let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j =>
      if i.1 + 1 < n + 1 then (if j.1 = i.1 + 1 then (1 : R) else 0) else a j
    change M.det = (-1) ^ (n + 1 - 1) * a ⟨0, Nat.succ_pos n⟩
    let Nmat : Matrix (Fin (n + 1)) (Fin (n + 1)) R := M.submatrix id (finRotate (n + 1))
    have hperm := Matrix.det_permute' (finRotate (n + 1)) M
    have hsign : (Equiv.Perm.sign (finRotate (n + 1)) : R) = (-1 : R) ^ (n + 1 - 1) := by
      have h := sign_finRotate (n + 1)
      have h' := congrArg (fun u : ℤˣ => ((u : ℤ) : R)) h
      simpa using h'
    have hsq : (Equiv.Perm.sign (finRotate (n + 1)) : R) *
        (Equiv.Perm.sign (finRotate (n + 1)) : R) = 1 := by
      rw [hsign, ← pow_add]
      rw [show (n + 1 - 1) + (n + 1 - 1) = 2 * (n + 1 - 1) by ring, pow_mul]
      norm_num
    have hdiag : ∀ i : Fin (n + 1), Nmat i i =
        if i = Fin.last n then a ⟨0, Nat.succ_pos n⟩ else 1 := by
      intro i
      by_cases hi : i = Fin.last n
      · subst hi
        simp [Nmat, M, finRotate_last]
      · have hilt : i.1 < n := Fin.val_lt_last hi
        have hadd : (i + 1 : Fin (n + 1)).1 = i.1 + 1 := Fin.val_add_one_of_lt hilt
        simp [Nmat, M, hi, hilt, hadd]
    have hlow : Nmat.IsLowerTriangular := by
      intro i j hij
      have hilt : i.1 < j.1 := hij
      have hilast : i ≠ Fin.last n := by
        intro h; subst h; exact not_lt_of_ge (Fin.le_last j) hij
      have hi_lt : i.1 + 1 < n + 1 := by
        have := Fin.val_lt_last hilast; omega
      simp only [Nmat, Matrix.submatrix_apply, id, M, Matrix.of_apply]
      rw [if_pos hi_lt]
      have hrot_ne : (finRotate (n + 1) j).1 ≠ i.1 + 1 := by
        by_cases hj : j = Fin.last n
        · subst hj
          rw [finRotate_last]
          simp only [Fin.val_zero]
          omega
        · rw [coe_finRotate_of_ne_last hj]
          omega
      rw [if_neg hrot_ne]
    have hdetN : Nmat.det = a ⟨0, Nat.succ_pos n⟩ := by
      rw [Matrix.det_of_lowerTriangular Nmat hlow]
      rw [Finset.prod_eq_single (Fin.last n)]
      · rw [hdiag (Fin.last n)]
        simp
      · intro b hb hbne
        rw [hdiag b]
        simp [hbne]
      · intro hbad
        exact absurd (Finset.mem_univ _) hbad
    calc M.det = 1 * M.det := (one_mul _).symm
      _ = ((Equiv.Perm.sign (finRotate (n + 1)) : R) *
            (Equiv.Perm.sign (finRotate (n + 1)) : R)) * M.det := by rw [hsq]
      _ = (Equiv.Perm.sign (finRotate (n + 1)) : R) * Nmat.det := by
          dsimp only [Nmat]
          rw [hperm]
          ring
      _ = (-1 : R) ^ (n + 1 - 1) * a ⟨0, Nat.succ_pos n⟩ := by
          rw [hdetN, hsign]

/-- E5e. `det A_φ = (-1)^{r-1} κ_r^{-Q₀} (t - θ^{Q₀})`. -/
theorem det_Amat :
    (φ.Amat).det = Polynomial.C ((-1) ^ (φ.r - 1) * (φ.κ φ.r)⁻¹ ^ φ.Q0) *
      (Polynomial.X - Polynomial.C (theta Fq K ^ φ.Q0)) := by
  let a : Fin φ.r → Polynomial K := fun j =>
    Polynomial.C ((φ.κ φ.r)⁻¹ ^ φ.Q0) *
      (if j.1 = 0 then Polynomial.X - Polynomial.C (theta Fq K ^ φ.Q0)
       else -Polynomial.C (φ.κ j.1 ^ φ.Q0))
  have hA : φ.Amat = Matrix.of fun i j : Fin φ.r =>
      if i.1 + 1 < φ.r then (if j.1 = i.1 + 1 then (1 : Polynomial K) else 0)
      else a j := rfl
  rw [hA, det_shift_last φ.r φ.r_pos a]
  have h0 : a ⟨0, φ.r_pos⟩ = Polynomial.C ((φ.κ φ.r)⁻¹ ^ φ.Q0) *
      (Polynomial.X - Polynomial.C (theta Fq K ^ φ.Q0)) := by
    simp [a]
  rw [h0]
  have hsign : ((-1 : Polynomial K) ^ (φ.r - 1)) =
      Polynomial.C ((-1 : K) ^ (φ.r - 1)) := by
    have hneg : (-1 : Polynomial K) = Polynomial.C (-1 : K) := by
      rw [show (-1 : Polynomial K) = -(1 : Polynomial K) by ring,
        Polynomial.C_neg, Polynomial.C_1]
    rw [hneg, ← Polynomial.C_pow]
  rw [hsign, ← mul_assoc, ← Polynomial.C_mul]

/-- The `n`-th partial-fraction term of `𝒟_t^{[a]} σ^{j+1} f_u`:
`c_n^{Q^{j+1}} u^{Q^{n+j+1}} / (θ^{Q^{n+j+1}} - t)^{a+1}` as a power series in `t`. -/
noncomputable def pfTerm (u : K) (a j n : ℕ) : PowerSeries K :=
  PowerSeries.mk fun b => φ.expCoeff n ^ (φ.Q0 ^ (j + 1)) * u ^ (φ.Q0 ^ (n + j + 1)) *
    ((b + a).choose a : K) * (theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j + 1) * (b + a + 1))

/-- E8-1 (tail bound, after `eq:crec`). There is `s₀` such that for every `s`,
`‖𝒟^{[a]} σ^{j+1} f_u - ∑_{n < s + s₀} pfTerm n‖_q ≤ q^{-q^s}`. -/
theorem exists_tail_bound (u : K) (a : ℕ) (j : Fin φ.r) :
    ∃ s₀ : ℕ, ∀ s : ℕ,
      discNorm (Fintype.card Fq) (hasseT a (φ.Gcol u j) - ∑ n ∈ Finset.range (s + s₀), φ.pfTerm u a j n) ≤
        (Fintype.card Fq : ℝ) ^ (-((Fintype.card Fq : ℝ) ^ s)) := by
  classical
  have hK := ‹KinfAlg Fq K›
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  set qR : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < qR := by
    rw [hqdef]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : 0 < qR := lt_trans zero_lt_one hq1
  have hq0 : 0 ≤ qR := le_of_lt hqpos
  have hqinv0 : 0 ≤ qR⁻¹ := inv_nonneg.mpr hq0
  have hqinv_lt : qR⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hqne : qR ≠ 0 := ne_of_gt hqpos
  set S : ℝ := max ‖u‖ 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 ≤ S := le_trans zero_le_one hS1
  obtain ⟨C₂, hC₂⟩ := exists_norm_expCoeff_le (φ := φ)
  have hpow_tend : Filter.Tendsto (fun k : ℕ => qR ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq1
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (hpow_tend.eventually_ge_atTop S)
  have hS_pow : S ≤ qR ^ k0 := hk0 k0 le_rfl
  let D : ℝ := C₂ + (k0 : ℝ) - ((a + 1 : ℕ) : ℝ)
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt (max (2 * (φ.r : ℝ) * D) (2 * (φ.r : ℝ)))
  have hs₀D : 2 * (φ.r : ℝ) * D < (s₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hs₀
  have hs₀r : 2 * (φ.r : ℝ) < (s₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hs₀
  have hθ_ne : theta Fq K ≠ 0 := by
    intro hzero
    have hnorm := hK.norm_theta
    rw [hzero, norm_zero, ← hqdef] at hnorm
    linarith
  let PCoeff : ℕ → ℕ → K := fun b n =>
    φ.expCoeff n ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (n + j.1 + 1)) *
      ((b + a).choose a : K) *
        (theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (b + a + 1))
  have hPCoeff_coeff : ∀ b n,
      PowerSeries.coeff b (φ.pfTerm u a j n) = PCoeff b n := by
    intro b n
    dsimp [PCoeff]
    rw [DrinfeldData.pfTerm, PowerSeries.coeff_mk]
  have hcoeff : ∀ b, PowerSeries.coeff b (hasseT a (φ.Gcol u j)) = ∑' n, PCoeff b n := by
    intro b
    rw [coeff_hasseT, coeff_Gcol]
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp [PCoeff]
    have hu : u ^ (φ.Q0 ^ n * φ.Q0 ^ (j.1 + 1)) =
        u ^ (φ.Q0 ^ (n + j.1 + 1)) := by
      congr 1
      calc
        φ.Q0 ^ n * φ.Q0 ^ (j.1 + 1) = φ.Q0 ^ (n + (j.1 + 1)) :=
          (pow_add _ _ _).symm
        _ = φ.Q0 ^ (n + j.1 + 1) := by
          rw [show n + (j.1 + 1) = n + j.1 + 1 by omega]
    have hth : ((theta Fq K ^ (φ.Q0 ^ n))⁻¹) ^ ((b + a + 1) * φ.Q0 ^ (j.1 + 1)) =
        (theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (b + a + 1)) := by
      rw [inv_pow, pow_mul]
      congr 1
      have hQadd : φ.Q0 ^ (n + j.1 + 1) =
          φ.Q0 ^ n * φ.Q0 ^ (j.1 + 1) := by
        rw [show n + j.1 + 1 = n + (j.1 + 1) by omega, pow_add]
      rw [hQadd]
      ring
    rw [hu, hth]
    ring
  let Gfun : ℕ → ℕ → K := fun b m =>
    (((b + a).choose a : K) * theta Fq K ^ b) *
      (φ.expCoeff m ^ (φ.Q0 ^ (j.1 + 1)) *
        u ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) *
        ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ ((b + a + 1) * φ.Q0 ^ (j.1 + 1)))
  have hGsum_joint : Summable (Function.uncurry Gfun) := by
    simpa only [Gfun] using summable_hasse_Gcol_terms (φ := φ) u a j
  have hGsum_fixed : ∀ b, Summable (fun m => Gfun b m) := by
    intro b
    exact hGsum_joint.comp_injective (i := fun m : ℕ => (b, m))
      (by intro x y h; exact (Prod.mk.inj h).2)
  have hG_eq : ∀ b m, Gfun b m = theta Fq K ^ b * PCoeff b m := by
    intro b m
    dsimp [Gfun, PCoeff]
    have hu : u ^ (φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1)) =
        u ^ (φ.Q0 ^ (m + j.1 + 1)) := by
      congr 1
      calc
        φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) = φ.Q0 ^ (m + (j.1 + 1)) :=
          (pow_add _ _ _).symm
        _ = φ.Q0 ^ (m + j.1 + 1) := by
          rw [show m + (j.1 + 1) = m + j.1 + 1 by omega]
    have hth : ((theta Fq K ^ (φ.Q0 ^ m))⁻¹) ^ ((b + a + 1) * φ.Q0 ^ (j.1 + 1)) =
        (theta Fq K)⁻¹ ^ (φ.Q0 ^ (m + j.1 + 1) * (b + a + 1)) := by
      rw [inv_pow, pow_mul]
      congr 1
      have hQadd : φ.Q0 ^ (m + j.1 + 1) =
          φ.Q0 ^ m * φ.Q0 ^ (j.1 + 1) := by
        rw [show m + j.1 + 1 = m + (j.1 + 1) by omega, pow_add]
      rw [hQadd]
      ring
    rw [hu, hth]
    ring
  have hPCsum : ∀ b, Summable (fun n => PCoeff b n) := by
    intro b
    have h := (hGsum_fixed b).mul_left ((theta Fq K ^ b)⁻¹)
    have hEqfun : (fun m => (theta Fq K ^ b)⁻¹ * Gfun b m) =
        fun m => PCoeff b m := by
      funext m
      rw [hG_eq b m, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero b hθ_ne), one_mul]
    simpa only [hEqfun] using h
  refine ⟨s₀, fun s => ?_⟩
  set M : ℕ := s + s₀ with hM
  have hqM : s ≤ M := by omega
  have hM_s0 : s₀ ≤ M := by omega
  have htail_n (n : ℕ) (hn : M ≤ n) : M ≤ n := hn
  have hterm_bound : ∀ (b : ℕ) (n : ℕ), M ≤ n →
      ‖PCoeff b n‖ * qR ^ b ≤ qR ^ (-(qR ^ s)) := by
    intro b n hn
    have hrpos : 0 < (φ.r : ℝ) := by exact_mod_cast φ.r_pos
    have hqcard : 0 < Fintype.card Fq := Fintype.card_pos
    have hQ0_ge2 : 1 ≤ φ.Q0 := by have := two_le_Q0 (φ := φ); omega
    have hMn_ge : qR ^ n ≤ ((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) := by
      have hQ0_ge_q : Fintype.card Fq ≤ φ.Q0 := by
        unfold DrinfeldData.Q0
        calc Fintype.card Fq = Fintype.card Fq ^ 1 := (pow_one _).symm
          _ ≤ Fintype.card Fq ^ φ.s :=
              Nat.pow_le_pow_right (by omega) (by exact φ.s_pos)
      have hnat : Fintype.card Fq ^ n ≤ φ.Q0 ^ (n + j.1 + 1) := by
        calc Fintype.card Fq ^ n ≤ φ.Q0 ^ n := Nat.pow_le_pow_left hQ0_ge_q n
          _ ≤ φ.Q0 ^ (n + j.1 + 1) :=
              Nat.pow_le_pow_right hQ0_ge2 (by omega)
      have := (Nat.cast_le (α := ℝ)).mpr hnat
      simpa [hqdef, Nat.cast_pow] using this
    have hdiv2 : (n : ℝ) / (φ.r : ℝ) = 2 * ((n : ℝ) / (2 * (φ.r : ℝ))) := by
      field_simp [hrpos.ne']
    have hn2r : 1 ≤ (n : ℝ) / (2 * (φ.r : ℝ)) := by
      have hnr : (2 * (φ.r : ℝ)) ≤ (n : ℝ) := by
        have : (s₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hM_s0.trans hn)
        linarith
      rw [le_div_iff₀ (mul_pos two_pos hrpos)]
      simpa using hnr
    have hnD : D ≤ (n : ℝ) / (2 * (φ.r : ℝ)) := by
      rw [le_div_iff₀ (mul_pos two_pos hrpos)]
      have hmem : (s₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hM_s0.trans hn)
      nlinarith [hs₀D, hmem]
    have hgr : 1 ≤ (n : ℝ) / (φ.r : ℝ) - D := by
      linarith [hnD, hn2r, hdiv2]
    have hndecay : ((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) * D ≤
        ((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) * ((n : ℝ) / (φ.r : ℝ) - 1) := by
      have hnn : (0 : ℝ) ≤ ((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hDn : D ≤ (n : ℝ) / (φ.r : ℝ) - 1 := by linarith
      exact mul_le_mul_of_nonneg_left hDn hnn
    have hMnorm : ‖PCoeff b n‖ =
        ‖φ.expCoeff n‖ ^ (φ.Q0 ^ (j.1 + 1)) * ‖u‖ ^ (φ.Q0 ^ (n + j.1 + 1)) *
          ‖((b + a).choose a : K)‖ *
          qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (b + a + 1)) := by
      dsimp [PCoeff]
      simp only [norm_mul, norm_pow, norm_inv]
      rw [hK.norm_theta, ← hqdef]
    have hb_factor : qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (b + a + 1)) * qR ^ b ≤
        qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (a + 1)) := by
      set Mn : ℕ := φ.Q0 ^ (n + j.1 + 1) with hMn
      have hsplit : Mn * (b + a + 1) = Mn * (a + 1) + Mn * b := by ring
      rw [hsplit, pow_add]
      have hMnpos : 0 < Mn := by
        dsimp [Mn]
        exact pow_pos (by have := two_le_Q0 (φ := φ); omega) _
      have hMinv_le : qR⁻¹ ^ Mn ≤ qR⁻¹ :=
        pow_le_of_le_one hqinv0 hqinv_lt.le hMnpos.ne'
      have hratio_le : qR⁻¹ ^ Mn * qR ≤ 1 := by
        calc qR⁻¹ ^ Mn * qR ≤ qR⁻¹ * qR := mul_le_mul_of_nonneg_right hMinv_le hq0
          _ = 1 := inv_mul_cancel₀ hqne
      have hpow_ratio : (qR⁻¹ ^ Mn) ^ b * qR ^ b ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg (pow_nonneg hqinv0 _) hq0) hratio_le
      calc qR⁻¹ ^ (Mn * (a + 1)) * qR⁻¹ ^ (Mn * b) * qR ^ b
          = qR⁻¹ ^ (Mn * (a + 1)) * ((qR⁻¹ ^ Mn) ^ b * qR ^ b) := by
              rw [← pow_mul]; ring
        _ ≤ qR⁻¹ ^ (Mn * (a + 1)) * 1 :=
              mul_le_mul_of_nonneg_left hpow_ratio (pow_nonneg hqinv0 _)
        _ = qR⁻¹ ^ (Mn * (a + 1)) := mul_one _
    have hb_le1 : ‖((b + a).choose a : K)‖ ≤ 1 :=
      norm_natCast_le_one (Fq := Fq) (K := K) _
    have hu_le : ‖u‖ ^ (φ.Q0 ^ (n + j.1 + 1)) ≤ S ^ (φ.Q0 ^ (n + j.1 + 1)) :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
    have hstep1 : ‖PCoeff b n‖ * qR ^ b ≤
        ‖φ.expCoeff n‖ ^ (φ.Q0 ^ (j.1 + 1)) * S ^ (φ.Q0 ^ (n + j.1 + 1)) *
          qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (a + 1)) := by
      rw [hMnorm]
      calc
        ‖φ.expCoeff n‖ ^ (φ.Q0 ^ (j.1 + 1)) * ‖u‖ ^ (φ.Q0 ^ (n + j.1 + 1)) *
            ‖((b + a).choose a : K)‖ *
            qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (b + a + 1)) * qR ^ b
            ≤ ‖φ.expCoeff n‖ ^ (φ.Q0 ^ (j.1 + 1)) * S ^ (φ.Q0 ^ (n + j.1 + 1)) *
                1 * qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (b + a + 1)) * qR ^ b := by
                gcongr
        _ = ‖φ.expCoeff n‖ ^ (φ.Q0 ^ (j.1 + 1)) * S ^ (φ.Q0 ^ (n + j.1 + 1)) *
              (qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (b + a + 1)) * qR ^ b) := by ring
        _ ≤ ‖φ.expCoeff n‖ ^ (φ.Q0 ^ (j.1 + 1)) * S ^ (φ.Q0 ^ (n + j.1 + 1)) *
              qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (a + 1)) := by
              refine mul_le_mul_of_nonneg_left (hb_factor)
                (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg hS0 _))
    have hNgrowth : ‖φ.expCoeff n‖ ^ (φ.Q0 ^ (j.1 + 1)) ≤
        qR ^ (((φ.Q0 : ℝ) ^ n * (C₂ - (n : ℝ) / (φ.r : ℝ)) *
          ((φ.Q0 ^ (j.1 + 1) : ℕ) : ℝ))) := by
      have hbase := pow_le_pow_left₀ (norm_nonneg _) (hC₂ n) (φ.Q0 ^ (j.1 + 1))
      have hpow_eval : (qR ^ ((φ.Q0 : ℝ) ^ n * (C₂ - (n : ℝ) / (φ.r : ℝ)))) ^
            (φ.Q0 ^ (j.1 + 1)) =
          qR ^ (((φ.Q0 : ℝ) ^ n * (C₂ - (n : ℝ) / (φ.r : ℝ)) *
            ((φ.Q0 ^ (j.1 + 1) : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast (qR ^ _) (φ.Q0 ^ (j.1 + 1)),
          ← Real.rpow_mul (le_of_lt hqpos)]
      simpa [← hqdef, hpow_eval] using hbase
    have hSbound : S ^ (φ.Q0 ^ (n + j.1 + 1)) ≤
        qR ^ ((φ.Q0 ^ (n + j.1 + 1) : ℕ) * (k0 : ℝ)) := by
      have hp := pow_le_pow_left₀ hS0 hS_pow (φ.Q0 ^ (n + j.1 + 1))
      have hpow_eval : (qR ^ k0) ^ (φ.Q0 ^ (n + j.1 + 1)) =
          qR ^ ((φ.Q0 ^ (n + j.1 + 1) : ℕ) * (k0 : ℝ)) := by
        rw [← Real.rpow_natCast qR k0,
          ← Real.rpow_natCast (qR ^ (k0 : ℝ)) (φ.Q0 ^ (n + j.1 + 1)),
          ← Real.rpow_mul (le_of_lt hqpos)]
        congr 1
        ring
      simpa [hpow_eval] using hp
    have hinv_rpow : qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (a + 1)) =
        qR ^ (-(((φ.Q0 ^ (n + j.1 + 1) * (a + 1) : ℕ) : ℝ))) := by
      rw [Real.rpow_neg hq0, Real.rpow_natCast, inv_pow]
    have hMcast : ((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) =
        (φ.Q0 : ℝ) ^ n * (φ.Q0 : ℝ) ^ (j.1 + 1) := by
      rw [show n + j.1 + 1 = n + (j.1 + 1) by omega, Nat.cast_pow, pow_add]
    have hKcast : ((φ.Q0 ^ (j.1 + 1) : ℕ) : ℝ) = (φ.Q0 : ℝ) ^ (j.1 + 1) := by
      push_cast
      ring
    have hcombine : ‖φ.expCoeff n‖ ^ (φ.Q0 ^ (j.1 + 1)) *
        S ^ (φ.Q0 ^ (n + j.1 + 1)) *
          qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (a + 1)) ≤
        qR ^ (((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) * (D - (n : ℝ) / (φ.r : ℝ))) := by
      calc
        ‖φ.expCoeff n‖ ^ (φ.Q0 ^ (j.1 + 1)) *
            S ^ (φ.Q0 ^ (n + j.1 + 1)) *
              qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (a + 1))
            ≤ qR ^ (((φ.Q0 : ℝ) ^ n * (C₂ - (n : ℝ) / (φ.r : ℝ)) *
                  ((φ.Q0 ^ (j.1 + 1) : ℕ) : ℝ))) *
                qR ^ ((φ.Q0 ^ (n + j.1 + 1) : ℕ) * (k0 : ℝ)) *
                qR ^ (-(((φ.Q0 ^ (n + j.1 + 1) * (a + 1) : ℕ) : ℝ))) := by
                rw [hinv_rpow]
                gcongr
        _ = qR ^ (((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) *
              (D - (n : ℝ) / (φ.r : ℝ))) := by
              rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
              congr 1
              rw [hMcast, hKcast]
              dsimp [D]
              push_cast
              ring
    have hexp_le : ((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) *
        (D - (n : ℝ) / (φ.r : ℝ)) ≤ -(qR ^ s) := by
      have hrpos : 0 < (φ.r : ℝ) := by exact_mod_cast φ.r_pos
      have hle1 : D - (n : ℝ) / (φ.r : ℝ) ≤ - ((n : ℝ) / (2 * (φ.r : ℝ))) := by
        linarith [hnD, hdiv2]
      have hle2 : ((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) *
          (D - (n : ℝ) / (φ.r : ℝ)) ≤
            - (((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) *
              ((n : ℝ) / (2 * (φ.r : ℝ)))) := by
        have hnn : (0 : ℝ) ≤ ((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_left hle1 hnn
        simpa using this
      have hprod_ge : qR ^ s ≤ ((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) *
          ((n : ℝ) / (2 * (φ.r : ℝ))) := by
        have hns : (s : ℝ) ≤ (n : ℝ) := by
          have : (s : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : s ≤ M)
          have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hpow_le : qR ^ s ≤ qR ^ n :=
          pow_le_pow_right₀ hq1.le (by exact_mod_cast hns)
        have hqnonneg : 0 ≤ qR ^ n := pow_nonneg hq0 n
        have hmul : qR ^ n ≤ qR ^ n * ((n : ℝ) / (2 * (φ.r : ℝ))) := by
          have := mul_le_mul_of_nonneg_left hn2r hqnonneg
          simpa [mul_one] using this
        have hmul2 : qR ^ n * ((n : ℝ) / (2 * (φ.r : ℝ))) ≤
            ((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) * ((n : ℝ) / (2 * (φ.r : ℝ))) := by
          refine mul_le_mul_of_nonneg_right hMn_ge ?_
          positivity
        linarith
      linarith
    calc ‖PCoeff b n‖ * qR ^ b
        ≤ ‖φ.expCoeff n‖ ^ (φ.Q0 ^ (j.1 + 1)) * S ^ (φ.Q0 ^ (n + j.1 + 1)) *
            qR⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (a + 1)) := hstep1
      _ ≤ qR ^ (((φ.Q0 ^ (n + j.1 + 1) : ℕ) : ℝ) *
            (D - (n : ℝ) / (φ.r : ℝ))) := hcombine
      _ ≤ qR ^ (-(qR ^ s)) := Real.rpow_le_rpow_of_exponent_le hq1.le hexp_le
  rw [discNorm, PowerSeries.gaussNorm_eq]
  refine Real.iSup_le (fun b => ?_) (by positivity)
  have hcoeff_diff : PowerSeries.coeff b (hasseT a (φ.Gcol u j) -
        ∑ n ∈ Finset.range M, φ.pfTerm u a j n) = ∑' k, PCoeff b (k + M) := by
    rw [map_sub]
    have hsum_coeff : PowerSeries.coeff b (∑ n ∈ Finset.range M, φ.pfTerm u a j n) =
        ∑ n ∈ Finset.range M, PCoeff b n := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun n hn => hPCoeff_coeff b n)
    rw [hsum_coeff, hcoeff b]
    have hshift := (hPCsum b).sum_add_tsum_nat_add M
    rw [← hshift]
    ring
  have htsum_sum : Summable (fun k => PCoeff b (k + M)) := by
    refine (hPCsum b).comp_injective (i := fun k : ℕ => k + M) ?_
    intro x y h
    exact Nat.add_right_cancel h
  have hCnonneg : 0 ≤ qR ^ (-(qR ^ s)) := le_of_lt (Real.rpow_pos_of_pos hqpos _)
  have hpart : ∀ K : ℕ,
      ‖∑ k ∈ Finset.range K, PCoeff b (k + M)‖ ≤ qR ^ (-(qR ^ s)) / qR ^ b := by
    intro K
    refine norm_sum_le_of_forall_le (Finset.range K) _ ?_ ?_
    · positivity
    · intro k hk
      have hkM : M ≤ k + M := by omega
      have hbound := hterm_bound b (k + M) hkM
      exact (le_div_iff₀ (pow_pos hqpos b)).mpr (by
        simpa [mul_comm] using hbound)
  have hlim : Filter.Tendsto (fun K => ‖∑ k ∈ Finset.range K, PCoeff b (k + M)‖)
      Filter.atTop (nhds ‖∑' k, PCoeff b (k + M)‖) :=
    (htsum_sum.hasSum.tendsto_sum_nat).norm
  have htsum_le : ‖∑' k, PCoeff b (k + M)‖ ≤ qR ^ (-(qR ^ s)) / qR ^ b :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hpart)
  rw [show PowerSeries.coeff b (hasseT a (φ.Gcol u j) -
        ∑ n ∈ Finset.range M, φ.pfTerm u a j n) = ∑' k, PCoeff b (k + M)
        from hcoeff_diff]
  calc ‖∑' k, PCoeff b (k + M)‖ * qR ^ b
      ≤ (qR ^ (-(qR ^ s)) / qR ^ b) * qR ^ b :=
        mul_le_mul_of_nonneg_right htsum_le (pow_nonneg hq0 b)
    _ = qR ^ (-(qR ^ s)) := by
        rw [div_mul_cancel₀ _ (pow_ne_zero b hqne)]

/-- E8-2 (rational form of a truncation). `∑_{n < N} pfTerm n = A · β⁻¹` with
`β = ∏_{n < N} (1 - t/θ^{Q^{n+j+1}})^{a+1}`, `deg A, deg β ≤ (a+1) N`, and `‖β(τ)‖ = 1` for
`‖τ‖ ≤ q` (each factor has `|τ / θ^{Q^{n+j+1}}| < 1`). -/
theorem truncation_rational (u : K) (a : ℕ) (j : Fin φ.r) (N : ℕ) :
    ∃ (A β : Polynomial K) (γ : PowerSeries K),
      (A.natDegree ≤ (a + 1) * N) ∧ (β.natDegree ≤ (a + 1) * N) ∧
      (∀ τ : K, ‖τ‖ ≤ Fintype.card Fq → ‖β.eval τ‖ = 1) ∧ (β : PowerSeries K) * γ = 1 ∧
      ∑ n ∈ Finset.range N, φ.pfTerm u a j n = (A : PowerSeries K) * γ := by
  classical
  haveI : IsUltrametricDist K := ‹KinfAlg Fq K›.ultrametric
  let c : ℕ → K := fun n => (theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))
  let fac : ℕ → Polynomial K := fun n => 1 - Polynomial.C (c n) * Polynomial.X
  let α : ℕ → K := fun n =>
    φ.expCoeff n ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (n + j.1 + 1))
  let F : ℕ → PowerSeries K := fun n =>
    (1 - PowerSeries.C (c n) * PowerSeries.X) ^ (a + 1)
  let β : Polynomial K := ∏ n ∈ Finset.range N, (fac n) ^ (a + 1)
  let An : ℕ → Polynomial K := fun n => Polynomial.C (α n * c n ^ (a + 1)) *
      ∏ m ∈ (Finset.range N).erase n, (fac m) ^ (a + 1)
  let A : Polynomial K := ∑ n ∈ Finset.range N, An n
  let term : ℕ → PowerSeries K := fun n => PowerSeries.C (α n * c n ^ (a + 1)) *
      PowerSeries.rescale (c n) (PowerSeries.invOneSubPow K (a + 1)).val
  have hpf_eq : ∀ n, φ.pfTerm u a j n = term n := by
    intro n
    ext b
    dsimp [term, α, c]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
    rw [show (PowerSeries.invOneSubPow K (a + 1)).val =
        PowerSeries.mk (fun m => (Nat.choose (a + m) a : K)) from
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose (S := K) (d := a)]
    rw [PowerSeries.coeff_mk]
    dsimp [DrinfeldData.pfTerm]
    rw [PowerSeries.coeff_mk]
    have hexp : (a + 1) + b = b + a + 1 := by omega
    calc
      φ.expCoeff n ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (n + j.1 + 1)) *
          ((b + a).choose a : K) *
          (theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1) * (b + a + 1))
          = φ.expCoeff n ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (n + j.1 + 1)) *
              ((b + a).choose a : K) *
              ((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ (b + a + 1) := by
                rw [← pow_mul]
      _ = (φ.expCoeff n ^ (φ.Q0 ^ (j.1 + 1)) * u ^ (φ.Q0 ^ (n + j.1 + 1)) *
              ((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ (a + 1)) *
            (((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ b *
              (Nat.choose (a + b) a : K)) := by
            have hc0 : ((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ (b + a + 1) =
                ((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ (a + 1) *
                  ((theta Fq K)⁻¹ ^ (φ.Q0 ^ (n + j.1 + 1))) ^ b := by
              rw [← pow_add]
              congr 1
              omega
            have hch : (Nat.choose (b + a) a : K) = (Nat.choose (a + b) a : K) := by
              rw [Nat.add_comm b a]
            rw [hc0, hch]
            ring
  have hfac_deg : ∀ n, (fac n).natDegree ≤ 1 := by
    intro n
    dsimp [fac]
    have h1 : (Polynomial.C (c n) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hC : (Polynomial.C (c n)).natDegree ≤ 0 := by
        rw [Polynomial.natDegree_C]
      have hX : (Polynomial.X : Polynomial K).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_X]
      exact (add_le_add hC hX).trans (by norm_num)
    have hone : (1 : Polynomial K).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_one]
      exact zero_le_one
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hone h1)
  have hprod_deg : ∀ s : Finset ℕ,
      ((∏ m ∈ s, (fac m) ^ (a + 1)).natDegree) ≤ (a + 1) * s.card := by
    intro s
    calc
      ((∏ m ∈ s, (fac m) ^ (a + 1)).natDegree)
          ≤ ∑ m ∈ s, ((fac m) ^ (a + 1)).natDegree :=
            Polynomial.natDegree_prod_le (s := s) (f := fun m => (fac m) ^ (a + 1))
      _ ≤ ∑ _m ∈ s, (a + 1) := by
            refine Finset.sum_le_sum ?_
            intro m hm
            have hle := Nat.mul_le_mul_left (a + 1) (hfac_deg m)
            simpa using (Polynomial.natDegree_pow_le (p := fac m) (n := a + 1)).trans hle
      _ = (a + 1) * s.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hfac_coe : ∀ n, ((fac n : Polynomial K) : PowerSeries K) =
      1 - PowerSeries.C (c n) * PowerSeries.X := by
    intro n
    dsimp [fac]
    simp
  have hprod_coe : ∀ s : Finset ℕ,
      ((∏ m ∈ s, (fac m) ^ (a + 1) : Polynomial K) : PowerSeries K) =
        ∏ m ∈ s, F m := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [F]
    | insert m s hm ih =>
        rw [Finset.prod_insert hm, Finset.prod_insert hm]
        rw [Polynomial.coe_mul]
        rw [Polynomial.coe_pow]
        have hfac_pow : ((fac m : Polynomial K) : PowerSeries K) ^ (a + 1) = F m := by
          rw [hfac_coe m]
        rw [hfac_pow, ih]
  have hβ_coe_F : (β : PowerSeries K) = ∏ n ∈ Finset.range N, F n := by
    dsimp [β]
    exact hprod_coe (Finset.range N)
  have hAn_coe : ∀ n, (An n : PowerSeries K) =
      PowerSeries.C (α n * c n ^ (a + 1)) *
        ∏ m ∈ (Finset.range N).erase n, F m := by
    intro n
    dsimp [An]
    rw [Polynomial.coe_mul, Polynomial.coe_C]
    rw [hprod_coe ((Finset.range N).erase n)]
  have hinv_pow : ∀ d : ℕ,
      (PowerSeries.invOneSubPow K d).val * (1 - PowerSeries.X) ^ d = 1 := by
    intro d
    cases d with
    | zero => simp [PowerSeries.invOneSubPow_zero]
    | succ d => exact (PowerSeries.invOneSubPow K (d + 1)).val_inv
  have hfac_inv : ∀ n,
      PowerSeries.rescale (c n) (PowerSeries.invOneSubPow K (a + 1)).val * F n = 1 := by
    intro n
    have h := congrArg (PowerSeries.rescale (c n)) (hinv_pow (a + 1))
    dsimp [F]
    simpa [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X] using h
  have hβ_term : ∀ n ∈ Finset.range N,
      (β : PowerSeries K) * φ.pfTerm u a j n = (An n : PowerSeries K) := by
    intro n hn
    rw [hpf_eq n, hAn_coe n, hβ_coe_F]
    dsimp [term]
    rw [← Finset.mul_prod_erase (Finset.range N) (fun m => F m) hn]
    calc
      (F n * ∏ m ∈ (Finset.range N).erase n, F m) *
          (PowerSeries.C (α n * c n ^ (a + 1)) *
            PowerSeries.rescale (c n) (PowerSeries.invOneSubPow K (a + 1)).val)
          = (F n * PowerSeries.rescale (c n) (PowerSeries.invOneSubPow K (a + 1)).val) *
              (PowerSeries.C (α n * c n ^ (a + 1)) *
                ∏ m ∈ (Finset.range N).erase n, F m) := by
                ring
      _ = 1 * (PowerSeries.C (α n * c n ^ (a + 1)) *
                ∏ m ∈ (Finset.range N).erase n, F m) := by
                have hv : F n *
                    PowerSeries.rescale (c n) (PowerSeries.invOneSubPow K (a + 1)).val = 1 :=
                  (mul_comm _ _).trans (hfac_inv n)
                rw [hv]
      _ = PowerSeries.C (α n * c n ^ (a + 1)) *
                ∏ m ∈ (Finset.range N).erase n, F m := one_mul _
  have hsum_coe (s : Finset ℕ) : ((∑ n ∈ s, An n : Polynomial K) : PowerSeries K) =
      ∑ n ∈ s, (An n : PowerSeries K) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ih =>
        rw [Finset.sum_insert hm, Finset.sum_insert hm, Polynomial.coe_add, ih]
  have hbetaS : (β : PowerSeries K) * (∑ n ∈ Finset.range N, φ.pfTerm u a j n) =
      (A : PowerSeries K) := by
    rw [Finset.mul_sum]
    have hsum : (∑ n ∈ Finset.range N, (β : PowerSeries K) * φ.pfTerm u a j n) =
        ∑ n ∈ Finset.range N, (An n : PowerSeries K) :=
      Finset.sum_congr rfl (fun n hn => hβ_term n hn)
    rw [hsum]
    dsimp [A]
    exact (hsum_coe (Finset.range N)).symm
  have hq_gt_one : 1 < (Fintype.card Fq : ℝ) := by
    have := Fintype.one_lt_card (α := Fq)
    exact_mod_cast this
  have hq_pos : 0 < (Fintype.card Fq : ℝ) := by linarith
  have hq_ne : (Fintype.card Fq : ℝ) ≠ 0 := by linarith
  have htheta_norm : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) :=
    ‹KinfAlg Fq K›.norm_theta
  have hc_lt : ∀ (n : ℕ) (τ : K), ‖τ‖ ≤ Fintype.card Fq → ‖c n * τ‖ < 1 := by
    intro n τ hτ
    have hM2 : 2 ≤ φ.Q0 ^ (n + j.1 + 1) := by
      have hbase : 2 ≤ φ.Q0 := two_le_Q0 (φ := φ)
      calc
        2 ≤ φ.Q0 := hbase
        _ = φ.Q0 ^ 1 := (pow_one _).symm
        _ ≤ φ.Q0 ^ (n + j.1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hqinv0 : 0 ≤ (Fintype.card Fq : ℝ)⁻¹ := inv_nonneg.mpr hq_pos.le
    have hqinv1 : (Fintype.card Fq : ℝ)⁻¹ ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      have hmul : (Fintype.card Fq : ℝ) * 1 <
          (Fintype.card Fq : ℝ) * (Fintype.card Fq : ℝ)⁻¹ :=
        mul_lt_mul_of_pos_left hgt hq_pos
      rw [mul_inv_cancel₀ hq_ne, mul_one] at hmul
      linarith
    have hpowle : ((Fintype.card Fq : ℝ)⁻¹) ^ (φ.Q0 ^ (n + j.1 + 1)) ≤
        ((Fintype.card Fq : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_of_le_one hqinv0 hqinv1 hM2
    calc
      ‖c n * τ‖ = ‖c n‖ * ‖τ‖ := norm_mul _ _
      _ = ((Fintype.card Fq : ℝ)⁻¹) ^ (φ.Q0 ^ (n + j.1 + 1)) * ‖τ‖ := by
            dsimp [c]
            rw [norm_pow, norm_inv, htheta_norm]
      _ ≤ ((Fintype.card Fq : ℝ)⁻¹) ^ (φ.Q0 ^ (n + j.1 + 1)) *
            (Fintype.card Fq : ℝ) :=
            mul_le_mul_of_nonneg_left hτ (pow_nonneg hqinv0 _)
      _ ≤ ((Fintype.card Fq : ℝ)⁻¹) ^ 2 * (Fintype.card Fq : ℝ) :=
            mul_le_mul_of_nonneg_right hpowle (by linarith)
      _ = (Fintype.card Fq : ℝ)⁻¹ := by
            rw [sq]
            field_simp
      _ < 1 := inv_lt_one_of_one_lt₀ hq_gt_one
  have hfac_eval_norm : ∀ (n : ℕ) (τ : K), ‖τ‖ ≤ Fintype.card Fq →
      ‖(fac n).eval τ‖ = 1 := by
    intro n τ hτ
    have hx := hc_lt n τ hτ
    dsimp [fac]
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    have hle : ‖(1 : K) - c n * τ‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max 1 (-(c n * τ))).trans ?_
      rw [norm_neg]
      exact max_le (by norm_num) hx.le
    have hge : 1 ≤ ‖(1 : K) - c n * τ‖ := by
      by_contra hlt
      push_neg at hlt
      have hadd := IsUltrametricDist.norm_add_le_max ((1 : K) - c n * τ) (c n * τ)
      have hnorm : ‖((1 : K) - c n * τ) + c n * τ‖ = 1 := by
        have h1 : ((1 : K) - c n * τ) + c n * τ = 1 := by ring
        rw [h1, norm_one]
      rw [hnorm] at hadd
      have hmax_lt : max ‖(1 : K) - c n * τ‖ ‖c n * τ‖ < 1 := max_lt hlt hx
      linarith
    exact le_antisymm hle hge
  have hβ_eval_norm : ∀ τ : K, ‖τ‖ ≤ Fintype.card Fq → ‖β.eval τ‖ = 1 := by
    intro τ hτ
    have hprod : (∏ n ∈ Finset.range N, ‖(fac n ^ (a + 1)).eval τ‖) = 1 := by
      rw [Finset.prod_eq_one]
      intro n hn
      rw [Polynomial.eval_pow, norm_pow, hfac_eval_norm n τ hτ, one_pow]
    dsimp [β]
    rw [Polynomial.eval_prod]
    calc
      ‖∏ n ∈ Finset.range N, (fac n ^ (a + 1)).eval τ‖
          = ∏ n ∈ Finset.range N, ‖(fac n ^ (a + 1)).eval τ‖ := norm_prod _ _
      _ = 1 := hprod
  have hconstβ : PowerSeries.constantCoeff (β : PowerSeries K) = 1 := by
    rw [hβ_coe_F]
    dsimp [F]
    simp
  have hβγ : (β : PowerSeries K) * (β : PowerSeries K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [hconstβ]; exact one_ne_zero)
  refine ⟨A, β, (β : PowerSeries K)⁻¹, ?_, ?_, hβ_eval_norm, hβγ, ?_⟩
  · dsimp [A]
    refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.range N) An ?_
    intro n hn
    dsimp [An]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (hprod_deg ((Finset.range N).erase n)).trans ?_
    have hcard : ((Finset.range N).erase n).card ≤ N := by
      simpa using (Finset.card_erase_le (s := Finset.range N) (a := n))
    exact Nat.mul_le_mul_left (a + 1) hcard
  · dsimp [β]
    simpa using hprod_deg (Finset.range N)
  · calc
      (∑ n ∈ Finset.range N, φ.pfTerm u a j n)
          = 1 * (∑ n ∈ Finset.range N, φ.pfTerm u a j n) := (one_mul _).symm
      _ = ((β : PowerSeries K)⁻¹ * (β : PowerSeries K)) *
            (∑ n ∈ Finset.range N, φ.pfTerm u a j n) := by
            rw [PowerSeries.inv_mul_cancel _ (by rw [hconstβ]; exact one_ne_zero)]
      _ = (β : PowerSeries K)⁻¹ *
            ((β : PowerSeries K) * (∑ n ∈ Finset.range N, φ.pfTerm u a j n)) := by
            rw [mul_assoc]
      _ = (β : PowerSeries K)⁻¹ * (A : PowerSeries K) := by rw [hbetaS]
      _ = (A : PowerSeries K) * (β : PowerSeries K)⁻¹ := mul_comm _ _

/-- E8. Truncation approximants (lines 711–716): for each twisted, Hasse-differentiated column
entry there are rational approximants `𝒜_j / β_j` of degree `O(j+1)` with `β_j` a unit of norm
one on the disc `‖t‖ ≤ q` and error `q^{-λ^j}` in `‖·‖_q`. Coefficients lie in any closed
subfield containing `θ`, the `κ`'s and `u`; here stated over `K` itself. -/
theorem exists_approximants (u : K) (a : ℕ) (j : Fin φ.r) :
    ∃ (lam cA : ℝ), 1 < lam ∧ 1 ≤ cA ∧ ∀ s : ℕ,
      ∃ (A β : Polynomial K) (γ : PowerSeries K),
        (A.natDegree : ℝ) ≤ cA * (s + 1) ∧ (β.natDegree : ℝ) ≤ cA * (s + 1) ∧
        (∀ τ : K, ‖τ‖ ≤ Fintype.card Fq → ‖β.eval τ‖ = 1) ∧
        (β : PowerSeries K) * γ = 1 ∧
        discNorm (Fintype.card Fq) (hasseT a (φ.Gcol u j) - (A : PowerSeries K) * γ) ≤
          (Fintype.card Fq : ℝ) ^ (-(lam ^ s)) := by
  classical
  obtain ⟨s0, hs0⟩ := exists_tail_bound (φ := φ) u a j
  let lam : ℝ := (Fintype.card Fq : ℝ)
  let cA : ℝ := ((a + 1 : ℕ) : ℝ) * ((s0 : ℝ) + 1)
  have hlam1 : 1 < lam := by
    dsimp [lam]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hcA1 : 1 ≤ cA := by
    dsimp [cA]
    have h1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (1 : ℕ) ≤ a + 1)
    have h2 : (1 : ℝ) ≤ (s0 : ℝ) + 1 := by
      have h0 : (0 : ℝ) ≤ (s0 : ℝ) := by positivity
      linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((a + 1 : ℕ) : ℝ) * ((s0 : ℝ) + 1) :=
          mul_le_mul h1 h2 (by norm_num) (by positivity)
  refine ⟨lam, cA, hlam1, hcA1, fun s => ?_⟩
  obtain ⟨A, β, γ, hAdeg, hβdeg, hβeval, hβγ, hsum⟩ :=
    truncation_rational (φ := φ) u a j (s + s0)
  have hcast_le : (((a + 1) * (s + s0) : ℕ) : ℝ) ≤ cA * (s + 1) := by
    have h1 : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by positivity
    have h2 : (s : ℝ) + (s0 : ℝ) ≤ ((s0 : ℝ) + 1) * ((s : ℝ) + 1) := by
      have hs0' : (0 : ℝ) ≤ (s : ℝ) := by positivity
      have hs00 : (0 : ℝ) ≤ (s0 : ℝ) := by positivity
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 h1
    calc (((a + 1) * (s + s0) : ℕ) : ℝ)
        = ((a + 1 : ℕ) : ℝ) * ((s : ℝ) + (s0 : ℝ)) := by
          push_cast
          ring
      _ ≤ ((a + 1 : ℕ) : ℝ) * (((s0 : ℝ) + 1) * ((s : ℝ) + 1)) := h3
      _ = cA * (s + 1) := by
          dsimp [cA]
          ring
  refine ⟨A, β, γ, ?_, ?_, hβeval, hβγ, ?_⟩
  · have hAn : (A.natDegree : ℝ) ≤ (((a + 1) * (s + s0) : ℕ) : ℝ) := by
      exact_mod_cast hAdeg
    exact hAn.trans hcast_le
  · have hβn : (β.natDegree : ℝ) ≤ (((a + 1) * (s + s0) : ℕ) : ℝ) := by
      exact_mod_cast hβdeg
    exact hβn.trans hcast_le
  · have htail := hs0 s
    rw [hsum] at htail
    exact htail

end DrinfeldData

end DenisAxSchanuel
