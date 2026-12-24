module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodDenom

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Assembling the Theorem 1.2 engine (R10 glue)

Uniform constants for the coefficient expansion over the finitely many pairs `(b, a)`
(`exists_uniform_expansion`), so that `early_low_eq_zero` applies for every large `n`.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- Trivial expansion of the zero family. -/
theorem IsKT.zero_family (n d ℓ T H M : ℕ) (Qt : Polynomial (A F)) :
    IsKT n d ℓ T H M Qt (fun _ => (0 : Polynomial (KInf F))) :=
  ⟨fun _ _ _ _ => by simp, fun _ _ => 0, fun _ _ => ⟨TwFrac.zero _ _, fun _ _ => by simp⟩⟩

namespace KernelRel

variable (R : KernelRel F)

/-- R3 for every translation coefficient, with constants uniform in `(b, a)`. -/
theorem exists_uniform_expansion (D g d : ℕ) (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) :
    ∃ T₃ c : ℕ, ∀ n ≥ R.h₀ + d, ∀ (b : ℕ) (a : R.LowMono D),
      IsKT n d D T₃ (c * q F ^ n) (D * q F ^ g) (Qtot R.Q n g) (fun r =>
        MvPolynomial.eval₂ (twistCoeff r) (fun i => errPoly (R.N i) R.Q n g r)
          (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))) := by
  classical
  have h (b : ℕ) (a : R.LowMono D) := exists_expansion (F := F) R.N R.Q R.h₀ g d D R.hQ
    (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))
    ((R.totalDegree_transCoeff_le _ _).trans (hPdeg b))
  choose T c hTc using h
  let S := R.P.support
  refine ⟨∑ b ∈ S, ∑ a, T b a, ∑ b ∈ S, ∑ a, c b a, fun n hn b a => ?_⟩
  by_cases hb : b ∈ S
  · have hT : T b a ≤ ∑ b ∈ S, ∑ a, T b a :=
      (Finset.single_le_sum (f := fun a => T b a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun b => ∑ a, T b a) (fun _ _ => Nat.zero_le _) hb)
    have hc : c b a ≤ ∑ b ∈ S, ∑ a, c b a :=
      (Finset.single_le_sum (f := fun a => c b a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun b => ∑ a, c b a) (fun _ _ => Nat.zero_le _) hb)
    exact (hTc b a n hn).mono hT (Nat.mul_le_mul_right _ hc) le_rfl
  · have h0 : R.P.coeff b = 0 := by
      simpa [S] using hb
    have hz : (fun r => MvPolynomial.eval₂ (twistCoeff r) (fun i => errPoly (R.N i) R.Q n g r)
        (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))) = fun _ => 0 := by
      funext r
      rw [h0]
      simp [transCoeff, above]
    rw [hz]
    exact IsKT.zero_family _ _ _ _ _ _ _

/-- Coefficients of a translation coefficient have degree at most that of `p`'s. -/
theorem natDegree_coeff_transCoeff_le (p : MvPolynomial (Fin R.t) (A F)) (f : Fin R.t → ℕ)
    {cdeg : ℕ} (h : ∀ m, (p.coeff m).natDegree ≤ cdeg) (m' : Fin R.t →₀ ℕ) :
    ((R.transCoeff p f).coeff m').natDegree ≤ cdeg := by
  classical
  rw [transCoeff, MvPolynomial.coeff_sum]
  apply natDegree_sum_le_of_forall_le
  intro m _
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · refine (natDegree_mul_le).trans ?_
    have : (∏ i, ((m i).choose (f i) : A F)).natDegree = 0 := by
      rw [← Nat.cast_prod]; exact natDegree_natCast _
    rw [this, zero_add]
    exact h m
  · simp

/-- R3 with explicit `U`-degree, uniform over all `(b, a)`. -/
theorem exists_uniform_expansion' (D g d : ℕ) (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D)
    {cdeg cbN : ℕ} (hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg)
    (hcbN : ∀ i, coeffBound (R.N i) ≤ cbN) :
    ∃ c : ℕ, ∀ n ≥ R.h₀ + d, ∀ (b : ℕ) (a : R.LowMono D),
      IsKT n d D (expDeg F D g cdeg cbN (coeffBound R.Q)) (c * q F ^ n) (D * q F ^ g)
        (Qtot R.Q n g) (fun r => MvPolynomial.eval₂ (twistCoeff r)
          (fun i => errPoly (R.N i) R.Q n g r) (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))) := by
  classical
  have h (b : ℕ) (a : R.LowMono D) := exists_expansion' (F := F) R.N R.Q R.h₀ g d D R.hQ
    (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))
    ((R.totalDegree_transCoeff_le _ _).trans (hPdeg b))
    (R.natDegree_coeff_transCoeff_le _ _ (hcdeg b)) hcbN
  choose c hc using h
  let S := R.P.support
  refine ⟨∑ b ∈ S, ∑ a, c b a, fun n hn b a => ?_⟩
  by_cases hb : b ∈ S
  · have hcb : c b a ≤ ∑ b ∈ S, ∑ a, c b a :=
      (Finset.single_le_sum (f := fun a => c b a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun b => ∑ a, c b a) (fun _ _ => Nat.zero_le _) hb)
    exact (hc b a n hn).mono le_rfl (Nat.mul_le_mul_right _ hcb) le_rfl
  · have h0 : R.P.coeff b = 0 := by simpa [S] using hb
    have hz : (fun r => MvPolynomial.eval₂ (twistCoeff r) (fun i => errPoly (R.N i) R.Q n g r)
        (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))) = fun _ => 0 := by
      funext r
      rw [h0]
      simp [transCoeff, above]
    rw [hz]
    exact IsKT.zero_family _ _ _ _ _ _ _

variable {R}

attribute [local instance] periodMatrixFractionAlgebra

/-- **The Theorem 1.2 engine, `α = 1`** ([P, §5]). For fixed parameters, a relation
`P(x, H) = 0` with the listed properties is impossible. The analytic inputs are hypotheses:
`hC` (E2), the bounds `hXb` (E8) and `hEarly`, `hLate` (E4′), and the independence `hexp` (E6). -/
theorem false_of_engine {L ν D g B T cdeg cbN : ℕ} (hrel : R.relValue R.x H = 0)
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) (hB : R.P.natDegree ≤ B)
    (hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg)
    (hcbN : ∀ i, coeffBound (R.N i) ≤ cbN)
    (hT : expDeg F D g cdeg cbN (coeffBound R.Q) + L ≤ T)
    (hν : ν ≠ 0) (hlow : ∀ l < ν, ∀ b ∈ R.P.support, (periodCoeff F b l).natDegree ≤ L)
    (hsurv : ∃ b ∈ R.Iplus, L < (periodCoeff F b ν).natDegree)
    (hg : ν + 1 ≤ q F ^ g)
    (hbig : (R.dim L D (wts F D g) B T + 1) * (D + B) < ν)
    (hu : LinearIndependent (k F) (fun b : {b // b ∈ R.Iplus} => R.relTerm b))
    (hexp : LinearIndependent F (fun y : R.LowMono D × Fin (B + 1) × Fin (T + 1) =>
      R.mono y.1 R.x * H ^ (y.2.1 : ℕ) * polynomialMap (X ^ (y.2.2 : ℕ))))
    {β : KInf F} (hβ : β ≠ 0)
    (hC : ∀ r, Tendsto (fun n => R.colMul D g n r) atTop (𝓝 (β ^ (q F ^ r))))
    {Y : ℤ} (hY : 0 ≤ Y)
    (hXb : ∀ᶠ n in atTop, ∀ r ≤ R.dim L D (wts F D g) B T, ∀ i,
      w (R.approx r n i) ≤ exp Y ∧ w (R.x i ^ (q F ^ r)) ≤ exp Y)
    {c₀ : ℕ}
    (hEarly : ∀ᶠ n in atTop, ∀ r ≤ R.dim L D (wts F D g) B T, ∀ i,
      w (R.early n g r i) ≤ exp (-(((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ)))
    (hLate : ∀ᶠ n in atTop, ∀ r ≤ R.dim L D (wts F D g) B T, ∀ i,
      w (R.late n g r i) ≤ exp (-(((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ) : ℤ))) :
    False := by
  classical
  set Γ := wts F D g
  set dd := R.dim L D Γ B T
  -- Lemma 3.1 for the matrix
  obtain ⟨⟨c, hc, hlim⟩, hcofr⟩ := cancellation (R := R) (L := L) (ν := ν) (D := D) (g := g)
    (Γ := Γ) (B := B) (T := T) hβ (zero_notMem_wts D g) hu hsurv hexp
    (fun W _ r => tendsto_normalized_Kcan W r) hC (approxConv R)
  obtain ⟨Cc, hCc⟩ := exists_eventually_w_le_all (F := F) hcofr
  -- the period part
  have happr : ∀ r b, ∃ C : ℤ, ∀ᶠ n in atTop, w (R.appr D g n r b) ≤ exp C := fun r b =>
    eventually_w_le_exp_of_tendsto ((hC r).mul (tendsto_pval (approxConv R) r b))
  have hPer := eventually_w_auxPer (R := R) (L := L) (ν := ν) (D := D) (g := g) (Γ := Γ)
    (B := B) (T := T) hν (fun l hl b hb => hlow l hl b (Finset.mem_filter.mp hb).1) hc hlim
    hcofr happr
  -- the early × low piece vanishes
  obtain ⟨cU, hU⟩ := R.exists_uniform_expansion' D g dd hPdeg hcdeg hcbN
  have hLow : ∀ᶠ n in atTop, R.expLow L ν D g Γ B T n = 0 := by
    filter_upwards [eventually_ge_atTop (R.h₀ + dd)] with n hn
    exact expLow_eq_zero (R := R) n hPdeg hB hlow hT (hU n hn)
  -- the remaining pieces
  obtain ⟨Cm, hCm⟩ := exists_eventually_w_le_all (F := F)
    (f := fun (r : Fin (dd + 1)) n => R.colMul D g n r.val)
    (fun r => eventually_w_le_exp_of_tendsto (hC r.val))
  set K : ℤ := ((cdeg * q F ^ dd : ℕ) : ℤ)
  set E₀ : ℤ := K + ((R.t + 1) * D : ℕ) * Y
  have hdE : ∀ᶠ n in atTop, ∀ r : Fin (dd + 1), ∀ b ∈ R.P.support,
      w (R.dEarly g n r.val b) ≤ exp (E₀ - ((n + 1 - c₀) * q F ^ (n + 1) : ℕ)) := by
    filter_upwards [hXb, hEarly] with n hX hE r b _
    have hr := Nat.lt_succ_iff.mp r.isLt
    refine (R.w_dEarly_le (d := dd) hr (hPdeg b) (hcdeg b) hY ?_ (fun i => (hX r hr i).1)
      (hE r hr)).trans (le_of_eq ?_)
    · have : (0 : ℤ) ≤ (((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ) := by positivity
      linarith
    · congr 1
  have hdL : ∀ᶠ n in atTop, ∀ r : Fin (dd + 1), ∀ b ∈ R.P.support,
      w (R.dLate g n r.val b) ≤ exp (E₀ - ((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ)) := by
    filter_upwards [hXb, hEarly, hLate] with n hX hE hL r b _
    have hr := Nat.lt_succ_iff.mp r.isLt
    refine (R.w_dLate_le (d := dd) hr (hPdeg b) (hcdeg b) hY ?_ (fun i => (hX r hr i).2)
      (fun i => (hX r hr i).1) (hE r hr) (hL r hr)).trans (le_of_eq ?_)
    · have : (0 : ℤ) ≤ (((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ) := by positivity
      linarith
    · congr 1
  have hRest := eventually_w_expRest_lt (R := R) (L := L) (ν := ν) (D := D) (g := g) (Γ := Γ)
    (B := B) (T := T) hg hCc hCm hdE hdL (w c).log
  have hval := eventually_w_aux (R := R) (L := L) (ν := ν) (D := D) (g := g) (Γ := Γ) (B := B)
    (T := T) hrel hPer hLow hRest
  exact R.false_of_aux L ν D g Γ B T hB hPdeg hbig (w c).log hval

end KernelRel

end

end Carlitz
