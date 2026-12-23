module

public import UnifiedDrinfeldSchanuel.Approx.ApproxLoci
public import UnifiedDrinfeldSchanuel.Varieties.DegreeFacts

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Split of A1 (`lem:approx`)

`IsAdmissibleSeq`: the "admissible sequences" of the proof of `lem:approx` (finite families of
polynomials over `𝔽` containing a fixed finite family `X₀` cutting out `X`, polynomially bounded
degrees, negligible maximal value at `a`). Steps: A1-2 uniform negligibility of polynomials
vanishing on the zero sets (uses V6 effective Nullstellensatz); A1-3 passing to an
`𝔽`-irreducible component (uses V5b, V5d); A1-4 the minimal-dimension choice and properties
(a), (c) (assembly of `exists_approxLoci`).
-/

namespace DenisAxSchanuel

open MvPolynomial Filter
open scoped TensorProduct

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra 𝔽 Ω]
variable {K : Type*} [NormedField K] [Algebra 𝔽 K] {m : ℕ}

/-- Admissible sequences of finite families of polynomials. -/
structure IsAdmissibleSeq (𝒰 : Ultrafilter ℕ) (b : ℝ) (a : Fin m → K)
    (X₀ : Finset (MvPolynomial (Fin m) 𝔽)) (G : ℕ → Finset (MvPolynomial (Fin m) 𝔽)) : Prop where
  contains : ∀ᶠ ℓ in (𝒰 : Filter ℕ), X₀ ⊆ G ℓ
  deg : ∃ C : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ f ∈ G ℓ, f.totalDegree ≤ ℓ ^ C
  small : Negligible 𝒰 b (fun ℓ => (((G ℓ).sup fun f => ‖aeval a f‖₊ : NNReal) : ℝ))

/-- A1-1. The constant family `X₀` is admissible when `a ∈ X = Z(X₀)`. -/
theorem isAdmissibleSeq_const (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) {b : ℝ}
    (hb : 1 < b) (a : Fin m → K) (X₀ : Finset (MvPolynomial (Fin m) 𝔽))
    (ha : ∀ f ∈ X₀, aeval a f = 0) : IsAdmissibleSeq 𝒰 b a X₀ (fun _ => X₀) := by
  refine ⟨Filter.Eventually.of_forall (fun _ => subset_rfl), ?_, ?_⟩
  · let d : ℕ := X₀.sup fun f => f.totalDegree
    have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), d ≤ ℓ := by
      apply h𝒰
      rw [Nat.cofinite_eq_atTop]
      exact Filter.eventually_ge_atTop d
    refine ⟨1, ?_⟩
    filter_upwards [hge] with ℓ hℓ
    intro f hf
    have hfd : f.totalDegree ≤ d :=
      Finset.le_sup (f := fun f : MvPolynomial (Fin m) 𝔽 => f.totalDegree) hf
    simpa using hfd.trans hℓ
  · have hsup : (X₀.sup fun f => ‖aeval a f‖₊) = 0 := by
      apply le_antisymm
      · exact Finset.sup_le fun f hf => by simp [ha f hf]
      · exact zero_le
    intro C
    filter_upwards with ℓ
    rw [hsup]
    simp only [NNReal.coe_zero]
    exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)

/-- Helper for A1-2: an ultrametric finite sum is bounded by any common bound. -/
private lemma norm_sum_le_of_forall_le' [IsUltrametricDist K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, norm_zero]
      exact hM
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)).trans ?_
      exact max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Helper for A1-2: a polynomial of degree `≤ D` over `𝔽` has value at `a` bounded by
`R^D` when `R ≥ 1` bounds the norms of the coordinates of `a`. -/
private lemma norm_aeval_le_of_totalDegree [IsUltrametricDist K]
    (h𝔽 : ∀ c : 𝔽, ‖algebraMap 𝔽 K c‖ ≤ 1) (a : Fin m → K) {R : ℝ} (hR : 1 ≤ R)
    (ha : ∀ i, ‖a i‖ ≤ R) (P : MvPolynomial (Fin m) 𝔽) :
    ‖aeval a P‖ ≤ R ^ P.totalDegree := by
  classical
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine norm_sum_le_of_forall_le' P.support _ (pow_nonneg hR0 _) fun μ hμ => ?_
  rw [norm_mul]
  have hcoeff : ‖algebraMap 𝔽 K (P.coeff μ)‖ ≤ 1 := h𝔽 (P.coeff μ)
  have hprod : ‖∏ i : Fin m, a i ^ μ i‖ ≤ R ^ (μ.sum fun _ e => e) := by
    rw [norm_prod]
    have hterm : ∀ i : Fin m, ‖a i ^ μ i‖ ≤ R ^ μ i := by
      intro i
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ha i) _
    calc
      (∏ i : Fin m, ‖a i ^ μ i‖)
          ≤ ∏ i : Fin m, R ^ μ i :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hterm i)
      _ = R ^ (∑ i : Fin m, μ i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = R ^ (μ.sum fun _ e => e) := by
            congr 1
            rw [Finsupp.sum_fintype]
            simp
  have hdeg : (μ.sum fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
  have hpow : R ^ (μ.sum fun _ e => e) ≤ R ^ P.totalDegree :=
    pow_le_pow_right₀ hR hdeg
  calc
    ‖algebraMap 𝔽 K (P.coeff μ)‖ * ‖∏ i : Fin m, a i ^ μ i‖
        ≤ 1 * R ^ P.totalDegree :=
          mul_le_mul hcoeff (hprod.trans hpow) (norm_nonneg _) (by norm_num)
    _ = R ^ P.totalDegree := one_mul _

/-- Helper for A1-2: `R^{ℓ^K}` is moderate when `R ≥ 0` and `b > 1`. -/
private lemma moderate_rpow_poly {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite)
    {b : ℝ} (hb : 1 < b) {R : ℝ} (hR0 : 0 ≤ R) (K : ℕ) :
    Moderate 𝒰 b (fun ℓ : ℕ => R ^ (ℓ ^ K)) := by
  by_cases hR1 : R ≤ 1
  · refine ⟨1, ?_⟩
    have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ ℓ := by
      apply h𝒰
      rw [Nat.cofinite_eq_atTop]
      exact Filter.eventually_ge_atTop 1
    filter_upwards [hge] with ℓ hℓ
    have hpow_le : R ^ (ℓ ^ K) ≤ 1 := pow_le_one₀ hR0 hR1
    have hℓr : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    have hb1 : (1 : ℝ) ≤ b ^ ((ℓ : ℝ) ^ 1) := by
      rw [pow_one]
      exact Real.one_le_rpow hb.le hℓr
    linarith
  · push Not at hR1
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R hb
    refine ⟨K + 1, ?_⟩
    have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), max N 1 ≤ ℓ := by
      apply h𝒰
      rw [Nat.cofinite_eq_atTop]
      exact Filter.eventually_ge_atTop _
    filter_upwards [hge] with ℓ hℓ
    have hℓN : N ≤ ℓ := le_trans (le_max_left _ _) hℓ
    have hℓ1 : 1 ≤ ℓ := le_trans (le_max_right _ _) hℓ
    have hbpos : (0 : ℝ) < b := by linarith
    have hRle : R ≤ b ^ (ℓ : ℝ) := by
      have h1 : R ≤ (b ^ N : ℝ) := le_of_lt hN
      have h2 : (b ^ N : ℝ) = b ^ (N : ℝ) := (Real.rpow_natCast b N).symm
      have h3 : b ^ (N : ℝ) ≤ b ^ (ℓ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (by exact_mod_cast hℓN)
      linarith
    calc
      R ^ (ℓ ^ K) = R ^ (((ℓ ^ K : ℕ) : ℝ)) := (Real.rpow_natCast R (ℓ ^ K)).symm
      _ ≤ (b ^ (ℓ : ℝ)) ^ (((ℓ ^ K : ℕ) : ℝ)) :=
          Real.rpow_le_rpow hR0 hRle (Nat.cast_nonneg _)
      _ = b ^ ((ℓ : ℝ) * (((ℓ ^ K : ℕ) : ℝ))) := (Real.rpow_mul hbpos.le _ _).symm
      _ = b ^ ((ℓ : ℝ) ^ (K + 1)) := by
          congr 1
          rw [Nat.cast_pow, pow_succ]
          ring

/-- Helper for A1-2: passage from `x^e ≤ c < 1` to `x ≤ c^{1/H}` for `1 ≤ e ≤ H`. -/
private lemma pow_le_rpow_inv_of_pow_le {x c : ℝ} {e H : ℕ} (hx0 : 0 ≤ x) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (he1 : 1 ≤ e) (heH : e ≤ H) (hxpow : x ^ e ≤ c) :
    x ≤ c ^ ((H : ℝ)⁻¹) := by
  have hHpos : 0 < H := lt_of_lt_of_le (by omega : 0 < e) heH
  have hHne : (H : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hHpos)
  have hx1 : x < 1 := by
    by_contra h
    push Not at h
    have h1 : (1 : ℝ) ≤ x ^ e := one_le_pow₀ h
    linarith
  have hxH : x ^ H ≤ c := by
    have hle := pow_le_pow_of_le_one hx0 (le_of_lt hx1) heH
    exact hle.trans hxpow
  have hx_eq : x = (x ^ H : ℝ) ^ ((H : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast x H, ← Real.rpow_mul hx0, mul_inv_cancel₀ hHne, Real.rpow_one]
  rw [hx_eq]
  refine Real.rpow_le_rpow (pow_nonneg hx0 H) hxH (inv_nonneg.mpr (Nat.cast_nonneg H))

/-- A1-2. Uniform negligibility: for an admissible sequence, polynomials over `𝔽` of degree
`≤ ℓ^C` vanishing on `Z(G ℓ) ⊆ Ω^m` have uniformly negligible values at `a` (effective
Nullstellensatz V6 with all coefficients of norm `≤ 1`). Requires `‖c‖ ≤ 1` on `𝔽`. -/
theorem IsAdmissibleSeq.uniform_small [IsUltrametricDist K] (h𝔽 : ∀ c : 𝔽, ‖algebraMap 𝔽 K c‖ ≤ 1)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) {b : ℝ} (hb : 1 < b)
    {a : Fin m → K} {X₀ : Finset (MvPolynomial (Fin m) 𝔽)} {G : ℕ → Finset (MvPolynomial (Fin m) 𝔽)}
    (hG : IsAdmissibleSeq 𝒰 b a X₀ G) (C : ℕ) :
    ∃ ε : ℕ → ℝ, Negligible 𝒰 b ε ∧ ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ∀ P ∈ vanishingIdeal 𝔽 (zeroLocus Ω (Ideal.span (G ℓ : Set (MvPolynomial (Fin m) 𝔽)))),
        P.totalDegree ≤ ℓ ^ C → ‖aeval a P‖ ≤ ε ℓ := by
  classical
  obtain ⟨Cg, hdeg⟩ := hG.deg
  obtain ⟨Cv, hEN⟩ := Var.effective_nullstellensatz m
  let Aexp : ℕ := max Cg C
  let D : ℕ → ℕ := fun ℓ => max 1 (ℓ ^ Aexp)
  let H : ℕ → ℕ := fun ℓ => D ℓ ^ Cv
  let R : ℝ := 1 + ∑ i : Fin m, ‖a i‖
  have hR1 : 1 ≤ R := by
    dsimp [R]
    have hsum : 0 ≤ ∑ i : Fin m, ‖a i‖ :=
      Finset.sum_nonneg fun i _ => norm_nonneg (a i)
    linarith
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have haR : ∀ i, ‖a i‖ ≤ R := by
    intro i
    have hmem := Finset.single_le_sum (f := fun j : Fin m => ‖a j‖)
      (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i)
    dsimp [R]
    linarith
  let N : ℕ → ℝ := fun ℓ => (((G ℓ).sup fun f => ‖aeval a f‖₊ : NNReal) : ℝ)
  have hsmall : Negligible 𝒰 b N := hG.small
  have hNnonneg : ∀ ℓ, 0 ≤ N ℓ := fun ℓ => by
    dsimp [N]
    exact NNReal.coe_nonneg _
  have hNle : ∀ ℓ f, f ∈ G ℓ → ‖aeval a f‖ ≤ N ℓ := by
    intro ℓ f hf
    dsimp [N]
    exact_mod_cast Finset.le_sup (f := fun f : MvPolynomial (Fin m) 𝔽 => ‖aeval a f‖₊) hf
  have hℓ1_ev : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ ℓ := by
    apply h𝒰
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 1
  have hH_eq : ∀ᶠ ℓ in (𝒰 : Filter ℕ), H ℓ = ℓ ^ (Aexp * Cv) := by
    filter_upwards [hℓ1_ev] with ℓ hℓ
    have hD : D ℓ = ℓ ^ Aexp := by
      dsimp [D]
      rw [max_eq_right]
      have hpos : 0 < ℓ ^ Aexp := pow_pos (by omega) _
      omega
    dsimp [H]
    rw [hD, pow_mul]
  have hHpoly : PolyBounded 𝒰 H := by
    refine ⟨Aexp * Cv, ?_⟩
    filter_upwards [hH_eq] with ℓ hℓ
    omega
  have hHone : ∀ ℓ, 1 ≤ H ℓ := by
    intro ℓ
    have hDpos : 0 < D ℓ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hHpos : 0 < H ℓ := pow_pos hDpos Cv
    omega
  let Rpow : ℕ → ℝ := fun ℓ => R ^ (H ℓ)
  have hmod_R : Moderate 𝒰 b Rpow := by
    obtain ⟨Cmod, hCmod⟩ :=
      moderate_rpow_poly (𝒰 := 𝒰) h𝒰 hb hR0 (Aexp * Cv)
    refine ⟨Cmod, ?_⟩
    filter_upwards [hCmod, hH_eq] with ℓ hℓ hHeq
    dsimp [Rpow]
    rw [hHeq]
    exact hℓ
  let Cfun : ℕ → ℝ := fun ℓ => N ℓ * Rpow ℓ
  have hCneg : Negligible 𝒰 b Cfun :=
    Negligible.mul_moderate h𝒰 hb hsmall hmod_R hNnonneg
      (fun ℓ => pow_nonneg hR0 _)
  have hC_lt_one : ∀ᶠ ℓ in (𝒰 : Filter ℕ), Cfun ℓ < 1 := by
    have h0 := hCneg 0
    filter_upwards [h0] with ℓ hℓ
    have hbpos : (0 : ℝ) < b := by linarith
    have hexp : b ^ (-((ℓ : ℝ) ^ 0)) < 1 := by
      rw [pow_zero, Real.rpow_neg hbpos.le, Real.rpow_one]
      exact inv_lt_one_of_one_lt₀ hb
    exact lt_of_le_of_lt hℓ hexp
  refine ⟨fun ℓ => Cfun ℓ ^ ((H ℓ : ℝ)⁻¹), ?_, ?_⟩
  · exact Negligible.rpow_inv h𝒰 hb hCneg
      (fun ℓ => mul_nonneg (hNnonneg ℓ) (pow_nonneg hR0 _)) hHpoly hHone
  · filter_upwards [hdeg, hℓ1_ev, hC_lt_one] with ℓ hdegℓ hℓ1 hClt
    intro P hPmem hPdeg
    let Dℓ : ℕ := D ℓ
    let s : ℕ := (G ℓ).card
    let f : Fin s → MvPolynomial (Fin m) 𝔽 := fun i => ((G ℓ).equivFin.symm i).val
    have hf_mem : ∀ i, f i ∈ G ℓ := fun i => ((G ℓ).equivFin.symm i).2
    have hf_surj : ∀ p ∈ G ℓ, ∃ i, f i = p := by
      intro p hp
      refine ⟨(G ℓ).equivFin ⟨p, hp⟩, ?_⟩
      change ((G ℓ).equivFin.symm ((G ℓ).equivFin ⟨p, hp⟩)).val = p
      rw [Equiv.symm_apply_apply]
    have hDℓ : 1 ≤ Dℓ := le_max_left _ _
    have hfdeg : ∀ i, (f i).totalDegree ≤ Dℓ := by
      intro i
      have hmem := hdegℓ (f i) (hf_mem i)
      have hCgA : ℓ ^ Cg ≤ ℓ ^ Aexp :=
        pow_le_pow_right₀ hℓ1 (le_max_left _ _)
      have hAle : ℓ ^ Aexp ≤ Dℓ := le_max_right _ _
      exact hmem.trans (hCgA.trans hAle)
    have hPdegD : P.totalDegree ≤ Dℓ := by
      have hCA : ℓ ^ C ≤ ℓ ^ Aexp :=
        pow_le_pow_right₀ hℓ1 (le_max_right _ _)
      exact hPdeg.trans (hCA.trans (le_max_right _ _))
    have hvan : ∀ x : Fin m → Ω, (∀ i, aeval x (f i) = 0) → aeval x P = 0 := by
      intro x hx
      have hxZ : x ∈ MvPolynomial.zeroLocus Ω
          (Ideal.span (G ℓ : Set (MvPolynomial (Fin m) 𝔽))) := by
        rw [MvPolynomial.zeroLocus_span]
        intro p hp
        obtain ⟨i, rfl⟩ := hf_surj p hp
        exact hx i
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hPmem) x hxZ
    obtain ⟨e, he1, heH, h, hhdeg, hpow⟩ :=
      hEN 𝔽 Ω s Dℓ hDℓ f P hfdeg hPdegD hvan
    have heval := congrArg (MvPolynomial.aeval a) hpow
    simp only [map_pow, map_sum, map_mul] at heval
    have hpow_norm : ‖aeval a P‖ ^ e ≤ Cfun ℓ := by
      rw [← norm_pow, heval]
      refine norm_sum_le_of_forall_le'
        (s := Finset.univ) (f := fun i => aeval a (h i) * aeval a (f i))
        (mul_nonneg (hNnonneg ℓ) (pow_nonneg hR0 _)) ?_
      intro i _
      rw [norm_mul]
      have hhi : ‖aeval a (h i)‖ ≤ R ^ (H ℓ) := by
        have hdegHi : (h i).totalDegree ≤ H ℓ := by
          have := hhdeg i
          simpa [H, Dℓ] using this
        exact (norm_aeval_le_of_totalDegree (m := m) (𝔽 := 𝔽) (K := K)
          h𝔽 a hR1 haR (h i)).trans (pow_le_pow_right₀ hR1 hdegHi)
      have hfi : ‖aeval a (f i)‖ ≤ N ℓ := hNle ℓ (f i) (hf_mem i)
      have hprod := mul_le_mul hhi hfi (norm_nonneg _) (pow_nonneg hR0 _)
      simpa [Cfun, Rpow, H, mul_comm] using hprod
    have hPnorm_nonneg : 0 ≤ ‖aeval a P‖ := norm_nonneg _
    have hCle : 0 ≤ Cfun ℓ := mul_nonneg (hNnonneg ℓ) (pow_nonneg hR0 _)
    have he_le_H : e ≤ H ℓ := by
      have := heH
      simpa [H, Dℓ] using this
    exact pow_le_rpow_inv_of_pow_le hPnorm_nonneg hCle hClt he1 he_le_H hpow_norm

/-- The polynomial ring map induced by a field extension is flat. -/
private lemma flat_mvPolynomial_map (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] (m : ℕ) :
    letI : Algebra (MvPolynomial (Fin m) F) (MvPolynomial (Fin m) Ω) :=
      (MvPolynomial.map (algebraMap F Ω)).toAlgebra
    Module.Flat (MvPolynomial (Fin m) F) (MvPolynomial (Fin m) Ω) := by
  letI : Algebra (MvPolynomial (Fin m) F) (MvPolynomial (Fin m) Ω) :=
    (MvPolynomial.map (algebraMap F Ω)).toAlgebra
  let R := MvPolynomial (Fin m) F
  let S := MvPolynomial (Fin m) Ω
  let φ : R →+* S := MvPolynomial.map (algebraMap F Ω)
  have hD : Module.Flat R (TensorProduct F R Ω) := Module.Flat.baseChange F R Ω
  let eR : TensorProduct F R Ω ≃ₐ[F] TensorProduct F Ω R := Algebra.TensorProduct.comm F R Ω
  let eT : TensorProduct F Ω R ≃ₐ[Ω] S := MvPolynomial.algebraTensorAlgEquiv F Ω
  let eRing : TensorProduct F R Ω ≃+* S := eR.toRingEquiv.trans eT.toRingEquiv
  let eLin : TensorProduct F R Ω ≃ₗ[R] S :=
    { toFun := eRing
      map_add' := eRing.map_add
      map_smul' := by
        intro r x
        induction x using TensorProduct.inductionOn with
        | tmul r' a =>
            rw [Algebra.smul_def]
            have hsmul : r • (r' ⊗ₜ[F] a) = (r * r') ⊗ₜ[F] a := by
              simp [TensorProduct.smul_tmul', smul_eq_mul]
            rw [hsmul]
            change (MvPolynomial.algebraTensorAlgEquiv F Ω)
                ((Algebra.TensorProduct.comm F R Ω) ((r * r') ⊗ₜ[F] a)) =
              algebraMap R S r * (MvPolynomial.algebraTensorAlgEquiv F Ω)
                ((Algebra.TensorProduct.comm F R Ω) (r' ⊗ₜ[F] a))
            rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul]
            rw [MvPolynomial.algebraTensorAlgEquiv_tmul F Ω a (r * r'),
              MvPolynomial.algebraTensorAlgEquiv_tmul F Ω a r']
            rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
            change MvPolynomial.C a * φ (r * r') =
              algebraMap R S r * (MvPolynomial.C a * φ r')
            rw [show algebraMap R S r = φ r from rfl, map_mul]
            ring
        | add x y hx hy =>
            simp [hx, hy, smul_add]
      invFun := eRing.symm
      left_inv := fun x => eRing.symm_apply_apply x
      right_inv := fun x => eRing.apply_symm_apply x }
  exact Module.Flat.of_linearEquiv eLin.symm

/-- For a flat extension `R → S` and a prime `P` minimal over `p S`, the contraction of `P` is
`p`, and `P` and `p` have the same height. -/
private lemma minimal_prime_contraction_height
    {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [Algebra.HasGoingDown R S]
    {p : Ideal R} {P : Ideal S} [p.IsPrime] [P.IsPrime]
    (hPmin : Minimal (fun q => q.IsPrime ∧ p.map (algebraMap R S) ≤ q) P) :
    P.comap (algebraMap R S) = p ∧ P.height = p.height := by
  classical
  let r : Ideal R := P.comap (algebraMap R S)
  have hrprime : r.IsPrime := Ideal.comap_isPrime (algebraMap R S) P
  have hpr : p ≤ r := by
    intro x hx
    exact hPmin.1.2 (Ideal.mem_map_of_mem (algebraMap R S) hx)
  have hPminR : Minimal (fun q => q.IsPrime ∧ r.map (algebraMap R S) ≤ q) P := by
    refine ⟨⟨‹P.IsPrime›, ?_⟩, ?_⟩
    · rw [Ideal.map_le_iff_le_comap]
    · intro Q hQ hQP
      obtain ⟨hQprime, hQle⟩ := hQ
      have hpQ : p.map (algebraMap R S) ≤ Q :=
        (Ideal.map_mono hpr).trans hQle
      exact hPmin.2 ⟨hQprime, hpQ⟩ hQP
  let I : Ideal S := r.map (algebraMap R S)
  have hPm : P ∈ I.minimalPrimes := hPminR
  rw [Ideal.minimalPrimes_eq_comap] at hPm
  obtain ⟨qbar, hqbar, hqcomap⟩ := hPm
  haveI : qbar.IsPrime := hqbar.isPrime
  have hqheight : qbar.height = 0 := Ideal.height_eq_zero_iff.mpr hqbar
  have hPmap : P.map (Ideal.Quotient.mk I) = qbar := by
    calc P.map (Ideal.Quotient.mk I)
        = (qbar.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) := by rw [hqcomap]
      _ = qbar := Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
          Ideal.Quotient.mk_surjective qbar
  have hLies : P.LiesOver r := ⟨rfl⟩
  have hheight' :=
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (R := R) (S := S) r P
  rw [show P.map (Ideal.Quotient.mk (r.map (algebraMap R S))) = qbar by
      change P.map (Ideal.Quotient.mk I) = qbar
      exact hPmap, hqheight, add_zero] at hheight'
  have hreq : r = p := by
    by_contra hne
    have hp_lt_r : p < r := lt_of_le_of_ne hpr (Ne.symm hne)
    have hhlt : p.height < r.height := by
      haveI : p.FiniteHeight := inferInstance
      exact Ideal.height_strict_mono_of_isPrime hp_lt_r
    rw [← hheight'] at hhlt
    haveI : P.LiesOver r := hLies
    obtain ⟨P', hP'lt, hP'prime, hP'over⟩ :=
      Ideal.exists_ideal_lt_liesOver_of_lt (p := p) (q := r) P hp_lt_r
    have hpP' : p.map (algebraMap R S) ≤ P' := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      have hcomap : P'.comap (algebraMap R S) = p := hP'over.over.symm
      rw [hcomap]
      exact hx
    have hle : P ≤ P' := hPmin.2 ⟨hP'prime, hpP'⟩ hP'lt.le
    exact (lt_irrefl P) (lt_of_le_of_lt hle hP'lt)
  have hheight : P.height = p.height := by
    rw [hreq] at hheight'
    exact hheight'
  exact ⟨hreq, hheight⟩

/-- Base change of a zero set: the zero set over `Ω` of an ideal over `𝔽` is the zero set of the
extended ideal over `Ω`. -/
lemma zeroLocus_baseChange_ideal (I : Ideal (MvPolynomial (Fin m) 𝔽)) :
    MvPolynomial.zeroLocus (k := 𝔽) Ω I =
      MvPolynomial.zeroLocus (k := Ω) Ω
        (I.map (MvPolynomial.map (algebraMap 𝔽 Ω))) := by
  let φ : MvPolynomial (Fin m) 𝔽 →+* MvPolynomial (Fin m) Ω :=
    MvPolynomial.map (algebraMap 𝔽 Ω)
  ext x
  change (∀ p ∈ I, (MvPolynomial.aeval (R := 𝔽) x) p = 0) ↔
    (∀ p ∈ I.map φ, (MvPolynomial.aeval (R := Ω) x) p = 0)
  have hcomap : Ideal.comap φ
      (RingHom.ker (MvPolynomial.aeval (R := Ω) x).toRingHom) =
      RingHom.ker (MvPolynomial.aeval (R := 𝔽) x).toRingHom := by
    ext q
    simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [show (MvPolynomial.aeval (R := Ω) x) (φ q) =
        (MvPolynomial.aeval (R := 𝔽) x) q from
      MvPolynomial.aeval_map_algebraMap (A := Ω) x q]
  constructor
  · intro h p hp
    have hI : I ≤ Ideal.comap φ
        (RingHom.ker (MvPolynomial.aeval (R := Ω) x).toRingHom) := by
      rw [hcomap]
      exact h
    have hle : I.map φ ≤ RingHom.ker
        (MvPolynomial.aeval (R := Ω) x).toRingHom :=
      (Ideal.map_le_iff_le_comap).mpr hI
    exact hle hp
  · intro h q hq
    have hmem : φ q ∈ I.map φ := Ideal.mem_map_of_mem _ hq
    have hz := h (φ q) hmem
    rwa [show (MvPolynomial.aeval (R := Ω) x) (φ q) =
        (MvPolynomial.aeval (R := 𝔽) x) q from
      MvPolynomial.aeval_map_algebraMap (A := Ω) x q] at hz

/-- A prime ideal over `𝔽` cuts out an `𝔽`-irreducible nonempty closed set in `Ω^m`. -/
private lemma prime_zeroLocus_isIrredOver {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) 𝔽)) [hp : p.IsPrime] :
    Var.IsIrredOver 𝔽 Ω (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p) := by
  classical
  refine ⟨⟨p, rfl⟩, ?_, ?_⟩
  · have hne : p ≠ ⊤ := hp.ne_top
    obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p hne
    obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hM
    refine ⟨x, ?_⟩
    intro f hf
    rw [hx] at hpM
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hpM hf)) x (by simp)
  · show (MvPolynomial.vanishingIdeal 𝔽
      (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p)).IsPrime
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := Ω) p]
    infer_instance

/-- Components of the zero set of an ideal over `Ω` are the zero sets of its minimal primes. -/
private lemma components_eq_image_minimalPrimes
    (J : Ideal (MvPolynomial (Fin m) Ω)) :
    Var.components (MvPolynomial.zeroLocus (k := Ω) (K := Ω) J) =
      (fun P : Ideal (MvPolynomial (Fin m) Ω) =>
        MvPolynomial.zeroLocus (k := Ω) (K := Ω) P) '' J.minimalPrimes := by
  classical
  ext D
  constructor
  · intro hD
    obtain ⟨DZ, hDirred, hmax⟩ := hD
    let ℘ : Ideal (MvPolynomial (Fin m) Ω) := MvPolynomial.vanishingIdeal Ω D
    have h℘prime : ℘.IsPrime := hDirred.2.2
    have hJ℘ : J ≤ ℘ := by
      intro f hf
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      exact (MvPolynomial.mem_zeroLocus_iff.mp (DZ hx)) f hf
    obtain ⟨P, hP, hP℘⟩ := Ideal.exists_minimalPrimes_le (I := J) hJ℘
    let CP : Set (Fin m → Ω) := MvPolynomial.zeroLocus (k := Ω) (K := Ω) P
    have hPprime : P.IsPrime := hP.isPrime
    have hCPZ : CP ⊆ MvPolynomial.zeroLocus (k := Ω) (K := Ω) J :=
      MvPolynomial.zeroLocus_anti_mono hP.le
    have hCPne : CP.Nonempty := by
      obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hPprime.ne_top
      obtain ⟨x, hxM⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hM
      refine ⟨x, ?_⟩
      intro f hf
      rw [hxM] at hPM
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hPM hf)) x (by simp)
    have hCPvan : MvPolynomial.vanishingIdeal Ω CP = P := by
      simp [CP]
    have hCPirred : Var.IsIrredOver Ω Ω CP := by
      refine ⟨⟨P, rfl⟩, hCPne, ?_⟩
      rw [hCPvan]
      exact hPprime
    have hDCP : D ⊆ CP := by
      have hDeq : D = MvPolynomial.zeroLocus (k := Ω) (K := Ω) ℘ := by
        obtain ⟨K, hK⟩ := hDirred.1
        calc D = MvPolynomial.zeroLocus Ω (MvPolynomial.vanishingIdeal Ω D) := by
              rw [hK]
              apply Set.Subset.antisymm
              · exact MvPolynomial.zeroLocus_vanishingIdeal_le _
              · exact MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus K)
          _ = MvPolynomial.zeroLocus Ω ℘ := rfl
      rw [hDeq]
      exact MvPolynomial.zeroLocus_anti_mono hP℘
    have hCPeq : CP = D := hmax CP hDCP hCPZ hCPirred
    exact ⟨P, hP, hCPeq⟩
  · rintro ⟨P, hP, rfl⟩
    have hPprime : P.IsPrime := hP.isPrime
    let CP : Set (Fin m → Ω) := MvPolynomial.zeroLocus (k := Ω) (K := Ω) P
    have hCPZ : CP ⊆ MvPolynomial.zeroLocus (k := Ω) (K := Ω) J :=
      MvPolynomial.zeroLocus_anti_mono hP.le
    have hCPne : CP.Nonempty := by
      obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hPprime.ne_top
      obtain ⟨x, hxM⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hM
      refine ⟨x, ?_⟩
      intro f hf
      rw [hxM] at hPM
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hPM hf)) x (by simp)
    have hCPvan : MvPolynomial.vanishingIdeal Ω CP = P := by
      simp [CP]
    have hCPirred : Var.IsIrredOver Ω Ω CP := by
      refine ⟨⟨P, rfl⟩, hCPne, ?_⟩
      rw [hCPvan]
      exact hPprime
    refine ⟨hCPZ, hCPirred, ?_⟩
    intro C' hCPC' hC'Z hC'irred
    let r : Ideal (MvPolynomial (Fin m) Ω) := MvPolynomial.vanishingIdeal Ω C'
    have hrprime : r.IsPrime := hC'irred.2.2
    have hC'eq : C' = MvPolynomial.zeroLocus (k := Ω) (K := Ω) r := by
      obtain ⟨K, hK⟩ := hC'irred.1
      have hKr : K ≤ r := by
        intro f hf
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro x hx
        rw [hK] at hx
        exact (MvPolynomial.mem_zeroLocus_iff.mp hx) f hf
      apply Set.Subset.antisymm
      · intro x hx
        rw [MvPolynomial.mem_zeroLocus_iff]
        intro f hf
        exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) x hx
      · intro x hx
        rw [hK]
        exact MvPolynomial.zeroLocus_anti_mono hKr hx
    have hJr : J ≤ r := by
      intro f hf
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      exact (MvPolynomial.mem_zeroLocus_iff.mp (hC'Z hx)) f hf
    have hrP : r ≤ P := by
      have hsub2 : (fun P : Ideal (MvPolynomial (Fin m) Ω) =>
          MvPolynomial.zeroLocus (k := Ω) (K := Ω) P) P ⊆
          MvPolynomial.zeroLocus (k := Ω) (K := Ω) r := by
        rw [← hC'eq]
        exact hCPC'
      have hv := MvPolynomial.vanishingIdeal_anti_mono (k := Ω) (K := Ω) hsub2
      have hvanr : MvPolynomial.vanishingIdeal Ω
          (MvPolynomial.zeroLocus (k := Ω) (K := Ω) r) = r :=
        MvPolynomial.IsPrime.vanishingIdeal_zeroLocus r
      rw [hvanr, hCPvan] at hv
      exact hv
    have hPr : P ≤ r := hP.2 ⟨hrprime, hJr⟩ hrP
    rw [hC'eq]
    exact Set.Subset.antisymm (MvPolynomial.zeroLocus_anti_mono hPr) (by
      rw [← hC'eq]
      exact hCPC')

/-- The zero set of an ideal over `𝔽` is the union of the zero sets of its minimal primes. -/
private lemma zeroLocus_eq_biUnion_minimalPrimes (I : Ideal (MvPolynomial (Fin m) 𝔽)) :
    MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) I =
      ⋃ p ∈ I.minimalPrimes, MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p := by
  ext x
  constructor
  · intro hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    let K : Ideal (MvPolynomial (Fin m) 𝔽) :=
      RingHom.ker (MvPolynomial.aeval (R := 𝔽) x).toRingHom
    have hIK : I ≤ K := by
      intro f hf
      exact hx f hf
    have hKprime : K.IsPrime := RingHom.ker_isPrime _
    obtain ⟨p, hp, hpK⟩ := Ideal.exists_minimalPrimes_le (I := I) hIK
    refine Set.mem_biUnion hp ?_
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    exact RingHom.mem_ker.mp (hpK hf)
  · intro hx
    rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
    exact MvPolynomial.zeroLocus_anti_mono (k := 𝔽) hp.le hxp

/-- Finiteness of the set of polynomials of bounded total degree. -/
lemma finite_mvPolynomial_totalDegree_le (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (δ : ℕ) :
    {f : MvPolynomial (Fin m) F | f.totalDegree ≤ δ}.Finite := by
  classical
  haveI : Finite {f : MvPolynomial (Fin m) F // f.totalDegree ≤ δ} :=
    Finite.of_injective
      (fun f (ν : Fin m → Fin (δ + 1)) =>
        f.1.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin m => (ν i : ℕ))))
      (by
        intro a b h
        apply Subtype.ext
        ext μ
        by_cases hμ : ∀ i, μ i ≤ δ
        · let ν : Fin m → Fin (δ + 1) := fun i => ⟨μ i, Nat.lt_succ_of_le (hμ i)⟩
          have := congrFun h ν
          have hμeq : Finsupp.equivFunOnFinite.symm
              (fun i : Fin m => ((ν i : Fin (δ + 1)) : ℕ)) = μ := by
            ext i
            simp [ν]
          simpa [hμeq] using this
        · push Not at hμ
          obtain ⟨i, hi⟩ := hμ
          have hzero : ∀ f : {f : MvPolynomial (Fin m) F // f.totalDegree ≤ δ},
              f.1.coeff μ = 0 := by
            intro f
            by_contra hne
            have hmem : μ ∈ f.1.support := Finsupp.mem_support_iff.mpr hne
            have hle := MvPolynomial.le_totalDegree hmem
            have hi_pos : 0 < μ i := by omega
            have hi_mem : i ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
            have hi_le : μ i ≤ μ.sum (fun _ e => e) := by
              rw [Finsupp.sum]
              exact Finset.single_le_sum (f := fun j : Fin m => μ j)
                (fun j _ => Nat.zero_le _) hi_mem
            omega
          rw [hzero a, hzero b])
  exact Set.toFinite _

private lemma map_totalDegree_le_aux {σ : Type*} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial σ R) :
    (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun μ hμ => ?_
  have hmem : μ ∈ f.support := by
    by_contra hnot
    have hzero : f.coeff μ = 0 := Finsupp.notMem_support_iff.mp hnot
    exact (Finsupp.mem_support_iff.mp hμ) (by rw [MvPolynomial.coeff_map, hzero, map_zero])
  exact Finset.le_sup (f := fun ν : σ →₀ ℕ => ν.sum fun _ e => e) hmem

/-- Degree bound for the zero set of polynomials of total degree at most `D`. -/
private lemma deg_zeroLocus_span_le (G : Finset (MvPolynomial (Fin m) 𝔽)) (D : ℕ)
    (hD : 1 ≤ D) (hG : ∀ f ∈ G, f.totalDegree ≤ D) :
    Var.deg (MvPolynomial.zeroLocus (k := 𝔽) Ω
      (Ideal.span (G : Set (MvPolynomial (Fin m) 𝔽)))) ≤ ((D ^ m : ℕ) : ℕ∞) := by
  classical
  let S : Set (MvPolynomial (Fin m) Ω) :=
    (MvPolynomial.map (algebraMap 𝔽 Ω)) '' (G : Set (MvPolynomial (Fin m) 𝔽))
  have hZeq : MvPolynomial.zeroLocus (k := 𝔽) Ω
      (Ideal.span (G : Set (MvPolynomial (Fin m) 𝔽))) =
      MvPolynomial.zeroLocus (k := Ω) Ω (Ideal.span S) := by
    rw [zeroLocus_baseChange_ideal]
    congr 1
    exact (Ideal.map_span (f := MvPolynomial.map (algebraMap 𝔽 Ω))
      (G : Set (MvPolynomial (Fin m) 𝔽))).trans rfl
  have hSdeg : ∀ f ∈ S, f.totalDegree ≤ D := by
    intro f hf
    rcases hf with ⟨g, hg, rfl⟩
    exact (map_totalDegree_le_aux (algebraMap 𝔽 Ω) g).trans (hG g hg)
  have hdegZ := Var.deg_le_pow (Z := MvPolynomial.zeroLocus (k := 𝔽) Ω
    (Ideal.span (G : Set (MvPolynomial (Fin m) 𝔽)))) (D := D) hD S hSdeg hZeq
  simpa using hdegZ

/-- If the components of a closed set are contained in those of another, its degree is at most
the other degree. -/
private lemma deg_le_of_components_subset {A B : Set (Fin m → Ω)}
    (hA : Var.IsClosedOver Ω Ω A) (hB : Var.IsClosedOver Ω Ω B)
    (hsub : Var.components A ⊆ Var.components B) :
    Var.deg A ≤ Var.deg B := by
  classical
  have hfinA := (Var.components_finite hA).1
  have hfinB := (Var.components_finite hB).1
  have hfinA' : ((Var.components A) ∩
      Function.support (fun C : Set (Fin m → Ω) => Var.degIrr C)).Finite :=
    hfinA.subset Set.inter_subset_left
  have hfinB' : ((Var.components B) ∩
      Function.support (fun C : Set (Fin m → Ω) => Var.degIrr C)).Finite :=
    hfinB.subset Set.inter_subset_left
  unfold Var.deg
  rw [finsum_mem_eq_sum (fun C : Set (Fin m → Ω) => Var.degIrr C) (hf := hfinA'),
    finsum_mem_eq_sum (fun C : Set (Fin m → Ω) => Var.degIrr C) (hf := hfinB')]
  refine Finset.sum_le_sum_of_subset ?_
  intro C hC
  have hCmem : C ∈ (Var.components A) ∩
      Function.support (fun C : Set (Fin m → Ω) => Var.degIrr C) :=
    (hfinA'.mem_toFinset).mp hC
  exact (hfinB'.mem_toFinset).mpr ⟨hsub hCmem.1, hCmem.2⟩

/-- The finite set of minimal primes of an ideal of `𝔽[x_1,..,x_m]`. -/
private noncomputable def minimalPrimesFinset (I : Ideal (MvPolynomial (Fin m) 𝔽)) :
    Finset (Ideal (MvPolynomial (Fin m) 𝔽)) :=
  ((Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin m) 𝔽) I)).toFinset

private lemma mem_minimalPrimesFinset_iff {I : Ideal (MvPolynomial (Fin m) 𝔽)}
    {p : Ideal (MvPolynomial (Fin m) 𝔽)} :
    p ∈ minimalPrimesFinset I ↔ p ∈ I.minimalPrimes := by
  classical
  simp [minimalPrimesFinset, Set.Finite.mem_toFinset]

/-- The degree of the `𝔽`-closure of the zero set of `p`. -/
noncomputable def componentDegree (p : Ideal (MvPolynomial (Fin m) 𝔽)) : ℕ :=
  Classical.choose (WithTop.ne_top_iff_exists.mp
    (Var.deg_ne_top (⟨p.map (MvPolynomial.map (algebraMap 𝔽 Ω)),
      zeroLocus_baseChange_ideal p⟩ : Var.IsClosedOver Ω Ω
        (MvPolynomial.zeroLocus (k := 𝔽) Ω p))))

private lemma componentDegree_spec (p : Ideal (MvPolynomial (Fin m) 𝔽)) :
    Var.deg (MvPolynomial.zeroLocus (k := 𝔽) Ω p) =
      (componentDegree (Ω := Ω) p : ℕ∞) := by
  classical
  unfold componentDegree
  exact (Classical.choose_spec (WithTop.ne_top_iff_exists.mp
    (Var.deg_ne_top (⟨p.map (MvPolynomial.map (algebraMap 𝔽 Ω)),
      zeroLocus_baseChange_ideal p⟩ : Var.IsClosedOver Ω Ω
        (MvPolynomial.zeroLocus (k := 𝔽) Ω p))))).symm

/-- The finite family of polynomials over `𝔽` of degree at most `deg Z(p)` vanishing on `Z(p)`. -/
noncomputable def componentEquations (p : Ideal (MvPolynomial (Fin m) 𝔽)) :
    Finset (MvPolynomial (Fin m) 𝔽) := by
  classical
  let C : Set (Fin m → Ω) := MvPolynomial.zeroLocus (k := 𝔽) Ω p
  let S : Set (MvPolynomial (Fin m) 𝔽) :=
    {f | f ∈ MvPolynomial.vanishingIdeal 𝔽 C ∧ f.totalDegree ≤ componentDegree (Ω := Ω) p}
  have hS : S.Finite :=
    (finite_mvPolynomial_totalDegree_le 𝔽 (componentDegree (Ω := Ω) p)).subset (fun f hf => hf.2)
  exact hS.toFinset

private lemma mem_componentEquations_iff (p : Ideal (MvPolynomial (Fin m) 𝔽))
    (f : MvPolynomial (Fin m) 𝔽) :
    f ∈ componentEquations (Ω := Ω) p ↔
      f ∈ MvPolynomial.vanishingIdeal 𝔽
        (MvPolynomial.zeroLocus (k := 𝔽) Ω p) ∧
        f.totalDegree ≤ componentDegree (Ω := Ω) p := by
  classical
  simp [componentEquations, Set.Finite.mem_toFinset]

private lemma componentEquations_nonempty (p : Ideal (MvPolynomial (Fin m) 𝔽)) :
    (componentEquations (Ω := Ω) p).Nonempty := by
  classical
  refine ⟨0, ?_⟩
  rw [mem_componentEquations_iff (Ω := Ω) p]
  exact ⟨Submodule.zero_mem _, Nat.zero_le _⟩

private lemma componentEquations_cuts (p : Ideal (MvPolynomial (Fin m) 𝔽)) [hp : p.IsPrime] :
    MvPolynomial.zeroLocus (k := 𝔽) Ω
        (Ideal.span (componentEquations (Ω := Ω) p : Set (MvPolynomial (Fin m) 𝔽))) =
      MvPolynomial.zeroLocus (k := 𝔽) Ω p := by
  classical
  haveI : Finite 𝔽 := Finite.of_fintype 𝔽
  haveI : PerfectField 𝔽 := PerfectField.ofFinite
  let C : Set (Fin m → Ω) := MvPolynomial.zeroLocus (k := 𝔽) Ω p
  have hclosed : Var.IsClosedOver 𝔽 Ω C := ⟨p, rfl⟩
  have hfin : Var.deg C ≠ ⊤ := by
    rw [componentDegree_spec (Ω := Ω) p]
    exact ENat.coe_ne_top _
  have hcut := Var.eq_zeroLocus_deg_le_over (F := 𝔽) (Ω := Ω) (m := m) hclosed hfin
  have hset : {f : MvPolynomial (Fin m) 𝔽 |
      f ∈ MvPolynomial.vanishingIdeal 𝔽 C ∧ (f.totalDegree : ℕ∞) ≤ Var.deg C} =
      (componentEquations (Ω := Ω) p : Set (MvPolynomial (Fin m) 𝔽)) := by
    ext f
    change (f ∈ MvPolynomial.vanishingIdeal 𝔽 C ∧
      (f.totalDegree : ℕ∞) ≤ Var.deg C) ↔ f ∈ componentEquations (Ω := Ω) p
    rw [mem_componentEquations_iff (Ω := Ω) p]
    constructor
    · rintro ⟨hf1, hf2⟩
      exact ⟨hf1, by
        rw [componentDegree_spec (Ω := Ω) p] at hf2
        exact_mod_cast hf2⟩
    · rintro ⟨hf1, hf2⟩
      exact ⟨hf1, by
        rw [componentDegree_spec (Ω := Ω) p]
        exact_mod_cast hf2⟩
  have hCeq : C = MvPolynomial.zeroLocus (k := 𝔽) Ω
      (Ideal.span (componentEquations (Ω := Ω) p : Set (MvPolynomial (Fin m) 𝔽))) := by
    rw [← hset]
    exact hcut
  exact hCeq.symm

/-- A polynomial in `componentEquations (Ω := Ω) p` of maximal absolute value at `a`. -/
private noncomputable def componentMaxPoly (a : Fin m → K)
    (p : Ideal (MvPolynomial (Fin m) 𝔽)) : MvPolynomial (Fin m) 𝔽 :=
  if h : (componentEquations (Ω := Ω) p).Nonempty then
    Classical.choose (Finset.exists_max_image (componentEquations (Ω := Ω) p)
      (fun f : MvPolynomial (Fin m) 𝔽 => ‖aeval a f‖) h)
  else 0

private lemma componentMaxPoly_spec (a : Fin m → K)
    (p : Ideal (MvPolynomial (Fin m) 𝔽)) :
    componentMaxPoly (Ω := Ω) a p ∈ componentEquations (Ω := Ω) p ∧
      ∀ f ∈ componentEquations (Ω := Ω) p,
        ‖aeval a f‖ ≤ ‖aeval a (componentMaxPoly (Ω := Ω) a p)‖ := by
  classical
  have hne : (componentEquations (Ω := Ω) p).Nonempty := componentEquations_nonempty (Ω := Ω) p
  simp only [componentMaxPoly, dif_pos hne]
  exact Classical.choose_spec (Finset.exists_max_image (componentEquations (Ω := Ω) p)
    (fun f : MvPolynomial (Fin m) 𝔽 => ‖aeval a f‖) hne)

private noncomputable def minComponentPrime (a : Fin m → K)
    (I : Ideal (MvPolynomial (Fin m) 𝔽)) : Ideal (MvPolynomial (Fin m) 𝔽) :=
  if h : (minimalPrimesFinset I).Nonempty then
    Classical.choose (Finset.exists_min_image (minimalPrimesFinset I)
      (fun p => ‖aeval a (componentMaxPoly (Ω := Ω) a p)‖) h)
  else ⊤

private lemma minComponentPrime_spec (a : Fin m → K)
    (I : Ideal (MvPolynomial (Fin m) 𝔽)) (hI : I ≠ ⊤) :
    minComponentPrime (Ω := Ω) a I ∈ minimalPrimesFinset I ∧
      ∀ p ∈ minimalPrimesFinset I,
        ‖aeval a (componentMaxPoly (Ω := Ω) a (minComponentPrime (Ω := Ω) a I))‖ ≤
          ‖aeval a (componentMaxPoly (Ω := Ω) a p)‖ := by
  classical
  have hne : (minimalPrimesFinset I).Nonempty := by
    obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hI
    refine ⟨p, ?_⟩
    rw [mem_minimalPrimesFinset_iff]
    exact hp
  simp only [minComponentPrime, dif_pos hne]
  exact Classical.choose_spec (Finset.exists_min_image (minimalPrimesFinset I)
    (fun p => ‖aeval a (componentMaxPoly (Ω := Ω) a p)‖) hne)

private noncomputable def productMaxPoly (a : Fin m → K)
    (I : Ideal (MvPolynomial (Fin m) 𝔽)) : MvPolynomial (Fin m) 𝔽 :=
  ∏ p ∈ minimalPrimesFinset I, componentMaxPoly (Ω := Ω) a p

private lemma norm_aeval_productMaxPoly (a : Fin m → K)
    (I : Ideal (MvPolynomial (Fin m) 𝔽)) :
    ‖aeval a (productMaxPoly (Ω := Ω) a I)‖ =
      ∏ p ∈ minimalPrimesFinset I, ‖aeval a (componentMaxPoly (Ω := Ω) a p)‖ := by
  classical
  simp [productMaxPoly, map_prod, norm_prod]

private noncomputable def minComponentValue (a : Fin m → K)
    (I : Ideal (MvPolynomial (Fin m) 𝔽)) : ℝ :=
  ‖aeval a (componentMaxPoly (Ω := Ω) a (minComponentPrime (Ω := Ω) a I))‖

private lemma minComponentValue_eq_norm (a : Fin m → K)
    (I : Ideal (MvPolynomial (Fin m) 𝔽)) :
    minComponentValue (Ω := Ω) a I =
      ‖aeval a (componentMaxPoly (Ω := Ω) a (minComponentPrime (Ω := Ω) a I))‖ := rfl

private lemma span_ne_top_of_zeroLocus_nonempty (G : Finset (MvPolynomial (Fin m) 𝔽))
    (hne : (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω)
      (Ideal.span (G : Set (MvPolynomial (Fin m) 𝔽)))).Nonempty) :
    Ideal.span (G : Set (MvPolynomial (Fin m) 𝔽)) ≠ ⊤ := by
  classical
  intro htop
  obtain ⟨x, hx⟩ := hne
  have h1 : (1 : MvPolynomial (Fin m) 𝔽) ∈
      Ideal.span (G : Set (MvPolynomial (Fin m) 𝔽)) := by
    rw [htop]
    exact Submodule.mem_top
  rw [MvPolynomial.mem_zeroLocus_iff] at hx
  have h := hx 1 h1
  simp at h

private lemma totalDegree_finset_prod_le {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) 𝔽) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma minComponentValue_le_prod_root (a : Fin m → K)
    (I : Ideal (MvPolynomial (Fin m) 𝔽)) (hk1 : 1 ≤ (minimalPrimesFinset I).card)
    (hmin : ∀ p ∈ minimalPrimesFinset I,
      minComponentValue (Ω := Ω) a I ≤
        ‖aeval a (componentMaxPoly (Ω := Ω) a p)‖) :
    minComponentValue (Ω := Ω) a I ≤
      (‖aeval a (productMaxPoly (Ω := Ω) a I)‖) ^
        (((minimalPrimesFinset I).card : ℝ)⁻¹) := by
  classical
  let k : ℕ := (minimalPrimesFinset I).card
  let mval : ℝ := minComponentValue (Ω := Ω) a I
  have hmnonneg : 0 ≤ mval := norm_nonneg _
  have hpow_le : mval ^ k ≤ ‖aeval a (productMaxPoly (Ω := Ω) a I)‖ := by
    rw [norm_aeval_productMaxPoly (Ω := Ω) a I]
    calc mval ^ k = ∏ _p ∈ minimalPrimesFinset I, mval := by
          rw [Finset.prod_const]
      _ ≤ ∏ p ∈ minimalPrimesFinset I, ‖aeval a (componentMaxPoly (Ω := Ω) a p)‖ := by
          exact Finset.prod_le_prod₀ (fun p hp => hmnonneg) (fun p hp => hmin p hp)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hm_eq : mval = (mval ^ (k : ℕ)) ^ ((k : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmnonneg, mul_inv_cancel₀ hkne,
      Real.rpow_one]
  change mval ≤ _
  rw [hm_eq]
  exact Real.rpow_le_rpow (pow_nonneg hmnonneg _) hpow_le (inv_nonneg.mpr hkpos.le)

/-- For an admissible sequence, its zero set is eventually nonempty. -/
private lemma admissible_eventually_nonempty [IsUltrametricDist K]
    (h𝔽 : ∀ c : 𝔽, ‖algebraMap 𝔽 K c‖ ≤ 1)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) {b : ℝ} (hb : 1 < b)
    {a : Fin m → K} {X₀ : Finset (MvPolynomial (Fin m) 𝔽)}
    {G : ℕ → Finset (MvPolynomial (Fin m) 𝔽)}
    (hG : IsAdmissibleSeq 𝒰 b a X₀ G) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      (MvPolynomial.zeroLocus (k := 𝔽) Ω
        (Ideal.span (G ℓ : Set (MvPolynomial (Fin m) 𝔽)))).Nonempty := by
  classical
  obtain ⟨ε, hεneg, hεbound⟩ := hG.uniform_small (Ω := Ω) h𝔽 h𝒰 hb 0
  have hεlt : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ε ℓ < 1 := by
    have h := hεneg 0
    filter_upwards [h] with ℓ hℓ
    have hbpos : (0 : ℝ) < b := by linarith
    have hexp : b ^ (-((ℓ : ℝ) ^ (0 : ℕ))) < 1 := by
      rw [pow_zero, Real.rpow_neg hbpos.le, Real.rpow_one]
      exact inv_lt_one_of_one_lt₀ hb
    linarith
  filter_upwards [hεbound, hεlt] with ℓ hbound hlt
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hmem : (1 : MvPolynomial (Fin m) 𝔽) ∈
      MvPolynomial.vanishingIdeal 𝔽
        (MvPolynomial.zeroLocus (k := 𝔽) Ω
          (Ideal.span (G ℓ : Set (MvPolynomial (Fin m) 𝔽)))) := by
    rw [hne, MvPolynomial.vanishingIdeal_empty]
    exact Submodule.mem_top
  have hdeg : (1 : MvPolynomial (Fin m) 𝔽).totalDegree ≤ ℓ ^ (0 : ℕ) := by
    rw [MvPolynomial.totalDegree_one, pow_zero]
    omega
  have h1 := hbound 1 hmem hdeg
  have h1' : (1 : ℝ) ≤ ε ℓ := by simpa using h1
  linarith

private lemma productMaxPoly_mem_vanishingIdeal (a : Fin m → K)
    (I : Ideal (MvPolynomial (Fin m) 𝔽)) :
    productMaxPoly (Ω := Ω) a I ∈ MvPolynomial.vanishingIdeal 𝔽
      (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) I) := by
  classical
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  rw [zeroLocus_eq_biUnion_minimalPrimes (Ω := Ω) (I := I)] at hx
  rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
  have hpmem : p ∈ minimalPrimesFinset I :=
    (mem_minimalPrimesFinset_iff (I := I)).mpr hp
  have hspec := componentMaxPoly_spec (Ω := Ω) a p
  have hmem : componentMaxPoly (Ω := Ω) a p ∈ MvPolynomial.vanishingIdeal 𝔽
      (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p) :=
    ((mem_componentEquations_iff (Ω := Ω) p _).mp hspec.1).1
  have hevalp : aeval x (componentMaxPoly (Ω := Ω) a p) = 0 :=
    (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) x hxp
  calc aeval x (productMaxPoly (Ω := Ω) a I)
      = ∏ q ∈ minimalPrimesFinset I, aeval x (componentMaxPoly (Ω := Ω) a q) := by
        simp [productMaxPoly, map_prod]
    _ = 0 := Finset.prod_eq_zero hpmem hevalp

/-- A1-3. Component selection: for an admissible `G` there is an admissible `G' ⊇ G` whose
zero set is eventually an `𝔽`-irreducible component of `Z(G ℓ)` (in particular `𝔽`-irreducible,
nonempty, contained in `Z(G ℓ)`, and of dimension at most that of `Z(G ℓ)`). -/
theorem IsAdmissibleSeq.exists_component [IsUltrametricDist K]
    (h𝔽 : ∀ c : 𝔽, ‖algebraMap 𝔽 K c‖ ≤ 1)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) {b : ℝ} (hb : 1 < b)
    {a : Fin m → K} {X₀ : Finset (MvPolynomial (Fin m) 𝔽)} {G : ℕ → Finset (MvPolynomial (Fin m) 𝔽)}
    (hG : IsAdmissibleSeq 𝒰 b a X₀ G) :
    ∃ G' : ℕ → Finset (MvPolynomial (Fin m) 𝔽), IsAdmissibleSeq 𝒰 b a X₀ G' ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), G ℓ ⊆ G' ℓ ∧
        Var.IsIrredOver 𝔽 Ω (zeroLocus Ω (Ideal.span (G' ℓ : Set (MvPolynomial (Fin m) 𝔽)))) := by
  classical
  let R := MvPolynomial (Fin m) 𝔽
  let S := MvPolynomial (Fin m) Ω
  let φ : R →+* S := MvPolynomial.map (algebraMap 𝔽 Ω)
  letI : Algebra R S := φ.toAlgebra
  haveI hFlat : Module.Flat R S := by
    simpa [R, S, φ] using flat_mvPolynomial_map 𝔽 Ω m
  haveI : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  let Iof : ℕ → Ideal R := fun ℓ => Ideal.span (G ℓ : Set R)
  let Zof : ℕ → Set (Fin m → Ω) := fun ℓ =>
    MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) (Iof ℓ)
  have hmin_map_meta : ∀ {I p : Ideal R} {P : Ideal S},
      I.IsMinimalPrime p → (p.map φ).IsMinimalPrime P → (I.map φ).IsMinimalPrime P := by
    intro I p P hpI hP
    haveI : p.IsPrime := hpI.isPrime
    haveI : P.IsPrime := hP.isPrime
    have hPmin_alg : Minimal (fun q => q.IsPrime ∧ p.map (algebraMap R S) ≤ q) P := by
      have h1 : Minimal (fun q => q.IsPrime ∧ p.map φ ≤ q) P := hP
      simpa [show (algebraMap R S : R →+* S) = φ from rfl] using h1
    have hcore := minimal_prime_contraction_height (R := R) (S := S)
      (p := p) (P := P) hPmin_alg
    obtain ⟨hPcont, -⟩ := hcore
    refine ⟨⟨‹P.IsPrime›, ?_⟩, ?_⟩
    · exact (Ideal.map_mono hpI.le).trans hP.1.2
    · intro Q hQ hQP
      have hQprime := hQ.1
      have hIQ : I ≤ Q.comap φ := (Ideal.map_le_iff_le_comap).mp hQ.2
      have hQp : Q.comap φ ≤ p := by
        rw [← hPcont]
        exact Ideal.comap_mono hQP
      have hcomapQprime : (Q.comap φ).IsPrime := Ideal.comap_isPrime φ Q
      have hpQ : p ≤ Q.comap φ := hpI.2 ⟨hcomapQprime, hIQ⟩ hQp
      have hp_mapQ : p.map φ ≤ Q := (Ideal.map_le_iff_le_comap).mpr hpQ
      exact hP.2 ⟨hQprime, hp_mapQ⟩ hQP
  have hcomp_subset : ∀ (I p : Ideal R), I.IsMinimalPrime p →
      Var.components (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p) ⊆
        Var.components (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) I) := by
    intro I p hpI
    have hCp : Var.components (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p) =
        (fun P : Ideal S => MvPolynomial.zeroLocus (k := Ω) (K := Ω) P) ''
          (p.map φ).minimalPrimes := by
      rw [zeroLocus_baseChange_ideal p]
      exact components_eq_image_minimalPrimes (J := p.map φ)
    have hCI : Var.components (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) I) =
        (fun P : Ideal S => MvPolynomial.zeroLocus (k := Ω) (K := Ω) P) ''
          (I.map φ).minimalPrimes := by
      rw [zeroLocus_baseChange_ideal I]
      exact components_eq_image_minimalPrimes (J := I.map φ)
    rw [hCp, hCI]
    rintro D ⟨P, hP, rfl⟩
    exact ⟨P, hmin_map_meta hpI hP, rfl⟩
  have hNonempty := admissible_eventually_nonempty (Ω := Ω) h𝔽 h𝒰 hb hG
  have hℓ1 : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ ℓ := by
    apply h𝒰
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 1
  have hIne : ∀ᶠ ℓ in (𝒰 : Filter ℕ), Iof ℓ ≠ ⊤ := by
    filter_upwards [hNonempty] with ℓ hℓ
    exact span_ne_top_of_zeroLocus_nonempty (Ω := Ω) (G ℓ) hℓ
  obtain ⟨Cg, hCg⟩ := hG.deg
  let G' : ℕ → Finset (MvPolynomial (Fin m) 𝔽) := fun ℓ =>
    G ℓ ∪ componentEquations (Ω := Ω)
      (minComponentPrime (Ω := Ω) a (Iof ℓ))
  have hIrred : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      Var.IsIrredOver 𝔽 Ω
        (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) (Ideal.span (G' ℓ : Set R))) := by
    filter_upwards [hIne] with ℓ hIneℓ
    let p0 : Ideal R := minComponentPrime (Ω := Ω) a (Iof ℓ)
    have hpspec := minComponentPrime_spec (Ω := Ω) a (Iof ℓ) hIneℓ
    obtain ⟨hp0mem, hminnorm⟩ := hpspec
    have hp0ideal : (Iof ℓ).IsMinimalPrime p0 :=
      (mem_minimalPrimesFinset_iff.mp hp0mem)
    haveI : p0.IsPrime := hp0ideal.isPrime
    have hIp0 : Iof ℓ ≤ p0 := hp0ideal.le
    have hZeq : MvPolynomial.zeroLocus (k := 𝔽) (K := Ω)
        (Ideal.span (G' ℓ : Set R)) =
        MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p0 := by
      apply Set.Subset.antisymm
      · intro x hx
        rw [← componentEquations_cuts (Ω := Ω) p0]
        rw [MvPolynomial.zeroLocus_span] at hx ⊢
        intro f hf
        exact hx f (Finset.mem_union_right (G ℓ) hf)
      · intro x hx
        rw [MvPolynomial.zeroLocus_span]
        intro f hf
        rcases Finset.mem_union.mp hf with hfG | hfT
        · have hfI : f ∈ Iof ℓ := Ideal.subset_span hfG
          have hvan : MvPolynomial.vanishingIdeal 𝔽
              (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p0) = p0 :=
            MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := Ω) p0
          have hmem : f ∈ MvPolynomial.vanishingIdeal 𝔽
              (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p0) := by
            rw [hvan]
            exact hIp0 hfI
          exact (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) x hx
        · have hxT : x ∈ MvPolynomial.zeroLocus (k := 𝔽) (K := Ω)
              (Ideal.span (componentEquations (Ω := Ω) p0 : Set (MvPolynomial (Fin m) 𝔽))) := by
            rw [componentEquations_cuts (Ω := Ω) p0]
            exact hx
          rw [MvPolynomial.zeroLocus_span] at hxT
          exact hxT f hfT
    rw [hZeq]
    exact prime_zeroLocus_isIrredOver (𝔽 := 𝔽) (Ω := Ω) p0
  -- Degree bound for the chosen component equations and for the product polynomial.
  have hCompDeg : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      componentDegree (Ω := Ω) (minComponentPrime (Ω := Ω) a (Iof ℓ)) ≤
        (ℓ ^ Cg) ^ m := by
    filter_upwards [hIne, hCg, hℓ1] with ℓ hIneℓ hdegℓ hℓ_one
    let p0 : Ideal R := minComponentPrime (Ω := Ω) a (Iof ℓ)
    have hpspec := minComponentPrime_spec (Ω := Ω) a (Iof ℓ) hIneℓ
    have hp0ideal : (Iof ℓ).IsMinimalPrime p0 :=
      (mem_minimalPrimesFinset_iff.mp hpspec.1)
    have hp0prime : p0.IsPrime := hp0ideal.isPrime
    have hCΩ : Var.IsClosedOver Ω Ω (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p0) :=
      ⟨p0.map φ, zeroLocus_baseChange_ideal p0⟩
    have hZΩ : Var.IsClosedOver Ω Ω (Zof ℓ) :=
      ⟨(Iof ℓ).map φ, zeroLocus_baseChange_ideal (Iof ℓ)⟩
    have hcompSub := hcomp_subset (Iof ℓ) p0 hp0ideal
    have hdegC_le := deg_le_of_components_subset hCΩ hZΩ hcompSub
    let D : ℕ := ℓ ^ Cg
    have hD : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero Cg (by omega))
    have hdegZ_le : Var.deg (Zof ℓ) ≤ ((D ^ m : ℕ) : ℕ∞) :=
      deg_zeroLocus_span_le (Ω := Ω) (G ℓ) D hD hdegℓ
    have htopZ : Var.deg (Zof ℓ) ≠ ⊤ := Var.deg_ne_top hZΩ
    obtain ⟨dZ, hdZ⟩ := WithTop.ne_top_iff_exists.mp htopZ
    have hdZle : dZ ≤ D ^ m := by
      have h1 : (dZ : ℕ∞) ≤ ((D ^ m : ℕ) : ℕ∞) :=
        hdZ.trans_le hdegZ_le
      exact_mod_cast h1
    have hcompA : Var.deg (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p0) =
        (componentDegree (Ω := Ω) p0 : ℕ∞) := componentDegree_spec (Ω := Ω) p0
    have hle : (componentDegree (Ω := Ω) p0 : ℕ∞) ≤ (dZ : ℕ∞) :=
      (hcompA.symm).le.trans (hdegC_le.trans (hdZ.symm).le)
    exact le_trans (by exact_mod_cast hle) hdZle
  -- placeholder
  have hdegG' : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ f ∈ G' ℓ, f.totalDegree ≤ ℓ ^ max Cg (Cg * m) := by
    filter_upwards [hIne, hCg, hℓ1, hCompDeg] with ℓ hIneℓ hdegGℓ hℓ_one hcompDeg
    intro f hf
    rcases Finset.mem_union.mp hf with hfG | hfT
    · have hfdeg := hdegGℓ f hfG
      exact hfdeg.trans (pow_le_pow_right₀ hℓ_one (le_max_left Cg (Cg * m)))
    · let p0 : Ideal R := minComponentPrime (Ω := Ω) a (Iof ℓ)
      have hpspec := minComponentPrime_spec (Ω := Ω) a (Iof ℓ) hIneℓ
      have hp0mem := hpspec.1
      have hp0prime : p0.IsPrime := (mem_minimalPrimesFinset_iff.mp hp0mem).isPrime
      have hmem := (mem_componentEquations_iff (Ω := Ω) p0 f).mp hfT
      have hdegf : f.totalDegree ≤ componentDegree (Ω := Ω) p0 := hmem.2
      have hpoweq : ((ℓ ^ Cg) ^ m : ℕ) = ℓ ^ (Cg * m) := by rw [← pow_mul]
      have hle1 : componentDegree (Ω := Ω) p0 ≤ ℓ ^ (Cg * m) := by
        rw [← hpoweq]
        exact hcompDeg
      exact hdegf.trans (hle1.trans (pow_le_pow_right₀ hℓ_one (le_max_right Cg (Cg * m))))
  -- Cardinality and degree bounds for the minimal primes of `Iof ℓ`.
  have hCardLe : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      (minimalPrimesFinset (Iof ℓ)).card ≤ (ℓ ^ Cg) ^ m := by
    filter_upwards [hIne, hCg, hℓ1] with ℓ hIneℓ hdegℓ hℓ_one
    let I : Ideal R := Iof ℓ
    let mins : Finset (Ideal R) := minimalPrimesFinset I
    let D : ℕ := ℓ ^ Cg
    have hZΩ : Var.IsClosedOver Ω Ω (Zof ℓ) :=
      ⟨I.map φ, zeroLocus_baseChange_ideal I⟩
    have hdegZ_le : Var.deg (Zof ℓ) ≤ ((D ^ m : ℕ) : ℕ∞) :=
      deg_zeroLocus_span_le (Ω := Ω) (G ℓ) D (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero Cg (by omega))) hdegℓ
    have htopZ : Var.deg (Zof ℓ) ≠ ⊤ := Var.deg_ne_top hZΩ
    obtain ⟨dZ, hdZ⟩ := WithTop.ne_top_iff_exists.mp htopZ
    let pick : Ideal R → Ideal S := fun p =>
      if h : p ∈ I.minimalPrimes then
        Classical.choose (by
          haveI hp : p.IsPrime := h.isPrime
          have hneC : (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p).Nonempty :=
            (prime_zeroLocus_isIrredOver (𝔽 := 𝔽) (Ω := Ω) p).2.1
          have hmaptop : p.map φ ≠ ⊤ := by
            intro htop
            obtain ⟨x, hx⟩ := hneC
            have hx' : x ∈ MvPolynomial.zeroLocus (k := Ω) (K := Ω) (p.map φ) := by
              rw [← zeroLocus_baseChange_ideal p]
              exact hx
            rw [htop] at hx'
            rw [MvPolynomial.mem_zeroLocus_iff] at hx'
            have h1 := hx' 1 Submodule.mem_top
            simp at h1
          obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (I := p.map φ) hmaptop
          exact ⟨P, hP⟩)
      else ⊤
    have pick_spec : ∀ p (hp : p ∈ I.minimalPrimes),
        pick p ∈ (p.map φ).minimalPrimes := by
      intro p hp
      simp only [pick, dif_pos hp]
      exact Classical.choose_spec _
    let f : Ideal R → Set (Fin m → Ω) := fun p =>
      MvPolynomial.zeroLocus (k := Ω) (K := Ω) (pick p)
    have hinj : Set.InjOn f (↑mins) := by
      intro p hp q hq hpq
      simp only [Finset.mem_coe] at hp hq
      have hpI : I.IsMinimalPrime p := mem_minimalPrimesFinset_iff.mp hp
      have hqI : I.IsMinimalPrime q := mem_minimalPrimesFinset_iff.mp hq
      have hpP : (p.map φ).IsMinimalPrime (pick p) := pick_spec p hpI
      have hqQ : (q.map φ).IsMinimalPrime (pick q) := pick_spec q hqI
      haveI : (pick p).IsPrime := hpP.isPrime
      haveI : (pick q).IsPrime := hqQ.isPrime
      have hPeq : pick p = pick q := by
        have hv1 : MvPolynomial.vanishingIdeal Ω
            (MvPolynomial.zeroLocus (k := Ω) (K := Ω) (pick p)) = pick p :=
          MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := Ω) (pick p)
        have hv2 : MvPolynomial.vanishingIdeal Ω
            (MvPolynomial.zeroLocus (k := Ω) (K := Ω) (pick q)) = pick q :=
          MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := Ω) (pick q)
        rw [← hv1, ← hv2]
        dsimp [f] at hpq
        rw [hpq]
      have hcontr : ∀ {r : Ideal R} {P : Ideal S}, r.IsPrime →
          (r.map φ).IsMinimalPrime P → P.comap φ = r := by
        intro r P hr hP
        haveI : r.IsPrime := hr
        haveI : P.IsPrime := hP.isPrime
        have hPmin_alg : Minimal (fun t => t.IsPrime ∧ r.map (algebraMap R S) ≤ t) P := by
          have h1 : Minimal (fun t => t.IsPrime ∧ r.map φ ≤ t) P := hP
          simpa [show (algebraMap R S : R →+* S) = φ from rfl] using h1
        exact (minimal_prime_contraction_height (R := R) (S := S)
          (p := r) (P := P) hPmin_alg).1
      calc p = (pick p).comap φ := (hcontr hpI.isPrime hpP).symm
        _ = (pick q).comap φ := by rw [hPeq]
        _ = q := hcontr hqI.isPrime hqQ
    let hZcompFin : (Var.components (Zof ℓ)).Finite := (Var.components_finite hZΩ).1
    have hcompZeq : Var.components (Zof ℓ) =
        (fun P : Ideal S => MvPolynomial.zeroLocus (k := Ω) (K := Ω) P) ''
          (I.map φ).minimalPrimes := by
      change Var.components (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) I) = _
      rw [zeroLocus_baseChange_ideal I]
      exact components_eq_image_minimalPrimes (J := I.map φ)
    have hsub_image : mins.image f ⊆ hZcompFin.toFinset := by
      intro D hD
      rw [Finset.mem_image] at hD
      obtain ⟨p, hp, rfl⟩ := hD
      have hpI : I.IsMinimalPrime p := mem_minimalPrimesFinset_iff.mp hp
      have hpP := pick_spec p hpI
      have hPminI := hmin_map_meta hpI hpP
      have hmemcomp : MvPolynomial.zeroLocus (k := Ω) (K := Ω) (pick p) ∈
          Var.components (Zof ℓ) := by
        rw [hcompZeq]
        exact ⟨pick p, hPminI, rfl⟩
      exact (hZcompFin.mem_toFinset).mpr hmemcomp
    have hcard_le_ncard : mins.card ≤ (Var.components (Zof ℓ)).ncard := by
      calc mins.card = (mins.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ hZcompFin.toFinset.card := Finset.card_le_card hsub_image
        _ = (Var.components (Zof ℓ)).ncard := (Set.ncard_eq_toFinset_card _ hZcompFin).symm
    have hcard_dZ : mins.card ≤ dZ := by
      have h1 : ((mins.card : ℕ) : ℕ∞) ≤ (dZ : ℕ∞) := by
        have hcast : ((mins.card : ℕ) : ℕ∞) ≤
            ((Var.components (Zof ℓ)).ncard : ℕ∞) := by exact_mod_cast hcard_le_ncard
        have hle := hcast.trans (Var.ncard_components_le hZΩ).1
        exact hle.trans (le_of_eq hdZ.symm)
      exact_mod_cast h1
    have hdZle : dZ ≤ D ^ m := by
      have h1 : (dZ : ℕ∞) ≤ ((D ^ m : ℕ) : ℕ∞) := hdZ.trans_le hdegZ_le
      exact_mod_cast h1
    exact hcard_dZ.trans hdZle
  have hCompAllDeg : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ∀ p ∈ minimalPrimesFinset (Iof ℓ),
        componentDegree (Ω := Ω) p ≤ (ℓ ^ Cg) ^ m := by
    filter_upwards [hIne, hCg, hℓ1] with ℓ hIneℓ hdegℓ hℓ_one
    let I : Ideal R := Iof ℓ
    let D : ℕ := ℓ ^ Cg
    have hZΩ : Var.IsClosedOver Ω Ω (Zof ℓ) :=
      ⟨I.map φ, zeroLocus_baseChange_ideal I⟩
    have hdegZ_le : Var.deg (Zof ℓ) ≤ ((D ^ m : ℕ) : ℕ∞) :=
      deg_zeroLocus_span_le (Ω := Ω) (G ℓ) D (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero Cg (by omega))) hdegℓ
    have htopZ : Var.deg (Zof ℓ) ≠ ⊤ := Var.deg_ne_top hZΩ
    obtain ⟨dZ, hdZ⟩ := WithTop.ne_top_iff_exists.mp htopZ
    have hdZle : dZ ≤ D ^ m := by
      have h1 : (dZ : ℕ∞) ≤ ((D ^ m : ℕ) : ℕ∞) := hdZ.trans_le hdegZ_le
      exact_mod_cast h1
    intro p hp
    have hpI : I.IsMinimalPrime p := mem_minimalPrimesFinset_iff.mp hp
    have hCΩ : Var.IsClosedOver Ω Ω (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p) :=
      ⟨p.map φ, zeroLocus_baseChange_ideal p⟩
    have hcompSub := hcomp_subset I p hpI
    have hdegC_le := deg_le_of_components_subset hCΩ hZΩ hcompSub
    have hcompA : Var.deg (MvPolynomial.zeroLocus (k := 𝔽) (K := Ω) p) =
        (componentDegree (Ω := Ω) p : ℕ∞) := componentDegree_spec (Ω := Ω) p
    have hle : (componentDegree (Ω := Ω) p : ℕ∞) ≤ (dZ : ℕ∞) :=
      (hcompA.symm).le.trans (hdegC_le.trans (hdZ.symm).le)
    exact (by exact_mod_cast hle : componentDegree (Ω := Ω) p ≤ dZ).trans hdZle
  have hProdDeg : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      (productMaxPoly (Ω := Ω) a (Iof ℓ)).totalDegree ≤ ℓ ^ (2 * Cg * m) := by
    filter_upwards [hIne, hCg, hℓ1, hCardLe, hCompAllDeg] with ℓ hIneℓ hdegℓ hℓ_one hcard hcompAll
    let I : Ideal R := Iof ℓ
    let mins : Finset (Ideal R) := minimalPrimesFinset I
    let D : ℕ := ℓ ^ Cg
    have hproddeg : (productMaxPoly (Ω := Ω) a I).totalDegree ≤
        ∑ p ∈ mins, (componentMaxPoly (Ω := Ω) a p).totalDegree := by
      exact totalDegree_finset_prod_le mins (fun p => componentMaxPoly (Ω := Ω) a p)
    have hsum_le : ∑ p ∈ mins, (componentMaxPoly (Ω := Ω) a p).totalDegree ≤
        ∑ _p ∈ mins, (D ^ m) := by
      refine Finset.sum_le_sum ?_
      intro p hp
      have hpI : I.IsMinimalPrime p := mem_minimalPrimesFinset_iff.mp hp
      have hpPrime : p.IsPrime := hpI.isPrime
      have hmem := (mem_componentEquations_iff (Ω := Ω) p _).mp
        (componentMaxPoly_spec (Ω := Ω) a p).1
      exact hmem.2.trans (hcompAll p hp)
    have hsum_const : ∑ _p ∈ mins, (D ^ m) = mins.card * (D ^ m) := by
      rw [Finset.sum_const, smul_eq_mul]
    have hcardD : mins.card ≤ D ^ m := by
      have hpoweq : D = ℓ ^ Cg := rfl
      -- hcard is mins.card ≤ (ℓ^Cg)^m = D^m
      exact hcard
    have hprod_bound : (productMaxPoly (Ω := Ω) a I).totalDegree ≤ (D ^ m) * (D ^ m) := by
      calc _ ≤ ∑ p ∈ mins, (componentMaxPoly (Ω := Ω) a p).totalDegree := hproddeg
        _ ≤ ∑ _p ∈ mins, (D ^ m) := hsum_le
        _ = mins.card * (D ^ m) := hsum_const
        _ ≤ (D ^ m) * (D ^ m) := Nat.mul_le_mul_right _ hcardD
    have hpow_eq : (D ^ m) * (D ^ m) = ℓ ^ (2 * Cg * m) := by
      dsimp [D]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    exact hprod_bound.trans (le_of_eq hpow_eq)
  have hProdNeg : Negligible (𝒰 := 𝒰) b
      (fun ℓ => ‖aeval a (productMaxPoly (Ω := Ω) a (Iof ℓ))‖) := by
    obtain ⟨ε, hεneg, hεbound⟩ := hG.uniform_small (Ω := Ω) h𝔽 h𝒰 hb (2 * Cg * m)
    intro C
    filter_upwards [hεbound, hProdDeg, hεneg C] with ℓ hbound hdegProd hεC
    have hmem := productMaxPoly_mem_vanishingIdeal (Ω := Ω) (K := K) a (Iof ℓ)
    have h1 := hbound (productMaxPoly (Ω := Ω) a (Iof ℓ)) hmem hdegProd
    exact h1.trans hεC
  have hk1event : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      1 ≤ (minimalPrimesFinset (Iof ℓ)).card := by
    filter_upwards [hIne] with ℓ hIneℓ
    have hmem := (minComponentPrime_spec (Ω := Ω) a (Iof ℓ) hIneℓ).1
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hkpoly : PolyBounded (𝒰 := 𝒰)
      (fun ℓ => max 1 (minimalPrimesFinset (Iof ℓ)).card) := by
    refine ⟨max 1 (Cg * m), ?_⟩
    filter_upwards [hCardLe, hℓ1] with ℓ hcard hℓ_one
    have hpow_le : (ℓ ^ Cg) ^ m ≤ ℓ ^ max 1 (Cg * m) := by
      rw [show (ℓ ^ Cg) ^ m = ℓ ^ (Cg * m) by rw [← pow_mul]]
      exact pow_le_pow_right₀ hℓ_one (le_max_right 1 (Cg * m))
    have h1le : 1 ≤ ℓ ^ max 1 (Cg * m) := by
      have hpos : 0 < ℓ ^ max 1 (Cg * m) := pow_pos (by omega) _
      omega
    exact max_le h1le (hcard.trans hpow_le)
  have hminNeg : Negligible (𝒰 := 𝒰) b
      (fun ℓ => minComponentValue (Ω := Ω) a (Iof ℓ)) := by
    have hroot := hProdNeg.rpow_inv h𝒰 hb (fun ℓ => norm_nonneg _)
      hkpoly (fun ℓ => le_max_left 1 _)
    intro C
    have hbound : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
        minComponentValue (Ω := Ω) a (Iof ℓ) ≤
          (‖aeval a (productMaxPoly (Ω := Ω) a (Iof ℓ))‖) ^
            (((max 1 (minimalPrimesFinset (Iof ℓ)).card : ℕ) : ℝ)⁻¹) := by
      filter_upwards [hIne, hk1event] with ℓ hIneℓ hk1
      have hpspec := minComponentPrime_spec (Ω := Ω) a (Iof ℓ) hIneℓ
      have hmin : ∀ p ∈ minimalPrimesFinset (Iof ℓ),
          minComponentValue (Ω := Ω) a (Iof ℓ) ≤
            ‖aeval a (componentMaxPoly (Ω := Ω) a p)‖ := by
        intro p hp
        exact hpspec.2 p hp
      have heq : max 1 (minimalPrimesFinset (Iof ℓ)).card =
          (minimalPrimesFinset (Iof ℓ)).card := max_eq_right hk1
      have hb := minComponentValue_le_prod_root (Ω := Ω) a (Iof ℓ) hk1 hmin
      simpa [heq] using hb
    filter_upwards [hroot C, hbound] with ℓ hrootℓ hle
    exact hle.trans hrootℓ

  have hG'adm : IsAdmissibleSeq (𝒰 := 𝒰) b a X₀ G' := by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hG.contains] with ℓ hℓ
      exact Finset.Subset.trans hℓ Finset.subset_union_left
    · exact ⟨max Cg (Cg * m), hdegG'⟩
    · intro C
      have hsmallG := hG.small C
      have hminC := hminNeg C
      filter_upwards [hsmallG, hminC] with ℓ hGle hminle
      let p0 : Ideal R := minComponentPrime (Ω := Ω) a (Iof ℓ)
      let T : Finset (MvPolynomial (Fin m) 𝔽) := componentEquations (Ω := Ω) p0
      let mval : ℝ := minComponentValue (Ω := Ω) a (Iof ℓ)
      have hmval_nonneg : 0 ≤ mval := by
        dsimp [mval, minComponentValue]
        exact norm_nonneg _
      have hTleReal : (((T.sup fun f => ‖aeval a f‖₊ : NNReal)) : ℝ) ≤ mval := by
        have hleNN : (T.sup fun f => ‖aeval a f‖₊) ≤ Real.toNNReal mval := by
          rw [Finset.sup_le_iff]
          intro f hf
          rw [← NNReal.coe_le_coe]
          rw [Real.coe_toNNReal _ hmval_nonneg]
          have hspec := (componentMaxPoly_spec (Ω := Ω) a p0).2 f hf
          simpa [mval, p0, minComponentValue] using hspec
        have h2 := NNReal.coe_le_coe.mpr hleNN
        rwa [Real.coe_toNNReal _ hmval_nonneg] at h2
      have hsupNN : (G' ℓ).sup (fun f => ‖aeval a f‖₊) =
          max ((G ℓ).sup (fun f => ‖aeval a f‖₊))
            (T.sup (fun f => ‖aeval a f‖₊)) := by
        change ((G ℓ ∪ T).sup fun f => ‖aeval a f‖₊) = _
        rw [Finset.sup_union]
      rw [hsupNN, NNReal.coe_max]
      exact max_le hGle (hTleReal.trans hminle)
  refine ⟨G', hG'adm, ?_⟩
  filter_upwards [hIrred] with ℓ hℓ
  exact ⟨Finset.subset_union_left, hℓ⟩

private lemma map_totalDegree_le' {σ : Type*} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial σ R) :
    (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun μ hμ => ?_
  have hmem : μ ∈ f.support := by
    by_contra hnot
    have hzero : f.coeff μ = 0 := Finsupp.notMem_support_iff.mp hnot
    exact (Finsupp.mem_support_iff.mp hμ) (by rw [MvPolynomial.coeff_map, hzero, map_zero])
  exact Finset.le_sup (f := fun ν : σ →₀ ℕ => ν.sum fun _ e => e) hmem

private lemma zeroLocus_map_finset_eq (G : Finset (MvPolynomial (Fin m) 𝔽)) :
    MvPolynomial.zeroLocus (k := 𝔽) Ω (Ideal.span (G : Set (MvPolynomial (Fin m) 𝔽))) =
      MvPolynomial.zeroLocus (k := Ω) Ω
        (Ideal.span ((MvPolynomial.map (algebraMap 𝔽 Ω)) ''
          (G : Set (MvPolynomial (Fin m) 𝔽)))) := by
  ext x
  simp only [MvPolynomial.zeroLocus_span, Set.mem_setOf_eq]
  constructor
  · intro h p hp
    rcases hp with ⟨f, hf, rfl⟩
    have hmap := MvPolynomial.aeval_map_algebraMap (A := Ω) x f
    rw [hmap]
    exact h f hf
  · intro h f hf
    have hmem : MvPolynomial.map (algebraMap 𝔽 Ω) f ∈
        (MvPolynomial.map (algebraMap 𝔽 Ω)) '' (G : Set (MvPolynomial (Fin m) 𝔽)) :=
      ⟨f, hf, rfl⟩
    have h1 := h _ hmem
    rwa [MvPolynomial.aeval_map_algebraMap (A := Ω) x f] at h1

private lemma zeroLocus_radical_eq (I : Ideal (MvPolynomial (Fin m) 𝔽)) :
    MvPolynomial.zeroLocus (k := 𝔽) Ω I.radical =
      MvPolynomial.zeroLocus (k := 𝔽) Ω I := by
  apply Set.Subset.antisymm
  · exact MvPolynomial.zeroLocus_anti_mono (Ideal.le_radical)
  · intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx ⊢
    intro p hp
    have hpow := hp
    rw [Ideal.mem_radical_iff] at hpow
    obtain ⟨n, hn⟩ := hpow
    have hxn : (MvPolynomial.aeval (R := 𝔽) x p) ^ n = 0 := by
      rw [← map_pow]
      exact hx _ hn
    exact eq_zero_of_pow_eq_zero hxn

private lemma dim_zeroLocus_eq_quotient (I : Ideal (MvPolynomial (Fin m) 𝔽)) :
    Var.dim (MvPolynomial.zeroLocus (k := 𝔽) Ω I) =
      ringKrullDim (MvPolynomial (Fin m) 𝔽 ⧸ I) := by
  let R := MvPolynomial (Fin m) 𝔽
  let B := MvPolynomial (Fin m) Ω
  let φ : R →+* B := MvPolynomial.map (algebraMap 𝔽 Ω)
  have hzero : MvPolynomial.zeroLocus (k := 𝔽) Ω I =
      MvPolynomial.zeroLocus (k := Ω) Ω (I.map φ) := by
    ext x
    change (∀ p ∈ I, (MvPolynomial.aeval (R := 𝔽) x) p = 0) ↔
      (∀ p ∈ I.map φ, (MvPolynomial.aeval (R := Ω) x) p = 0)
    have hcomap : Ideal.comap φ
        (RingHom.ker (MvPolynomial.aeval (R := Ω) x).toRingHom) =
        RingHom.ker (MvPolynomial.aeval (R := 𝔽) x).toRingHom := by
      ext q
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [show (MvPolynomial.aeval (R := Ω) x) (φ q) =
          (MvPolynomial.aeval (R := 𝔽) x) q from
        MvPolynomial.aeval_map_algebraMap (A := Ω) x q]
    constructor
    · intro h p hp
      have hI : I ≤ Ideal.comap φ
          (RingHom.ker (MvPolynomial.aeval (R := Ω) x).toRingHom) := by
        rw [hcomap]
        exact h
      have hle : I.map φ ≤ RingHom.ker
          (MvPolynomial.aeval (R := Ω) x).toRingHom :=
        (Ideal.map_le_iff_le_comap).mpr hI
      exact hle hp
    · intro h q hq
      have hmem : φ q ∈ I.map φ := Ideal.mem_map_of_mem _ hq
      have hz := h (φ q) hmem
      rwa [show (MvPolynomial.aeval (R := Ω) x) (φ q) =
          (MvPolynomial.aeval (R := 𝔽) x) q from
        MvPolynomial.aeval_map_algebraMap (A := Ω) x q] at hz
  have hrad : MvPolynomial.vanishingIdeal Ω (MvPolynomial.zeroLocus (k := 𝔽) Ω I) =
      (I.map φ).radical := by
    rw [hzero]
    exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Ω) (I := I.map φ)
  let e1 : (R ⧸ I) ⊗[𝔽] Ω ≃+* (R ⊗[𝔽] Ω) ⧸ I.map (algebraMap R (R ⊗[𝔽] Ω)) :=
    (Algebra.TensorProduct.quotientTensorEquiv (R := 𝔽) (S := 𝔽) (T := Ω) (A := R) I).toRingEquiv
  let ρ : R ⊗[𝔽] Ω ≃+* B :=
    (Algebra.TensorProduct.comm 𝔽 R Ω).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv 𝔽 Ω).toRingEquiv
  have hρ : ∀ q : R, ρ (algebraMap R (R ⊗[𝔽] Ω) q) = φ q := by
    intro q
    change (MvPolynomial.algebraTensorAlgEquiv 𝔽 Ω)
      ((Algebra.TensorProduct.comm 𝔽 R Ω) (algebraMap R (R ⊗[𝔽] Ω) q)) = φ q
    have h1 : algebraMap R (R ⊗[𝔽] Ω) q = q ⊗ₜ[𝔽] (1 : Ω) := rfl
    rw [h1, Algebra.TensorProduct.comm_tmul]
    rw [show (MvPolynomial.algebraTensorAlgEquiv (σ := Fin m) 𝔽 Ω) ((1 : Ω) ⊗ₜ[𝔽] q) =
        (1 : Ω) • MvPolynomial.map (algebraMap 𝔽 Ω) q from
      MvPolynomial.algebraTensorAlgEquiv_tmul (R := 𝔽) (A := Ω) (σ := Fin m) (1 : Ω) q]
    simp [φ]
  have hmap' : ρ.toRingHom.comp (algebraMap R (R ⊗[𝔽] Ω)) = φ := by
    apply RingHom.ext
    intro q
    exact hρ q
  have hmap : I.map φ = (I.map (algebraMap R (R ⊗[𝔽] Ω))).map ρ := by
    rw [← hmap']
    exact (Ideal.map_map (algebraMap R (R ⊗[𝔽] Ω)) ρ.toRingHom).symm
  let e2 : (R ⊗[𝔽] Ω ⧸ I.map (algebraMap R (R ⊗[𝔽] Ω))) ≃+* (B ⧸ I.map φ) :=
    Ideal.quotientEquiv (I.map (algebraMap R (R ⊗[𝔽] Ω))) (I.map φ) ρ hmap
  have hdim : ringKrullDim (B ⧸ I.map φ) = ringKrullDim (R ⧸ I) := by
    calc ringKrullDim (B ⧸ I.map φ)
        = ringKrullDim ((R ⊗[𝔽] Ω) ⧸ I.map (algebraMap R (R ⊗[𝔽] Ω))) :=
          (ringKrullDim_eq_of_ringEquiv e2).symm
      _ = ringKrullDim ((R ⧸ I) ⊗[𝔽] Ω) :=
          (ringKrullDim_eq_of_ringEquiv e1).symm
      _ = ringKrullDim (Ω ⊗[𝔽] (R ⧸ I)) :=
          ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm 𝔽 (R ⧸ I) Ω).toRingEquiv
      _ = ringKrullDim (R ⧸ I) :=
          TauCeti.ringKrullDim_tensorProduct_field_of_finiteType Ω (R ⧸ I)
  have hrad_dim : ringKrullDim (B ⧸ (I.map φ).radical) = ringKrullDim (B ⧸ I.map φ) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  unfold Var.dim
  rw [hrad, hrad_dim]
  exact hdim

/-- A proper `𝔽`-closed subset of an `𝔽`-irreducible closed set has strictly smaller dimension. -/
private lemma dim_lt_of_closed_proper_subset {V W : Set (Fin m → Ω)}
    (hV : Var.IsIrredOver 𝔽 Ω V) (hW : Var.IsClosedOver 𝔽 Ω W)
    (hWV : W ⊆ V) (hne : W ≠ V) : Var.dim W < Var.dim V := by
  classical
  let R := MvPolynomial (Fin m) 𝔽
  let p : Ideal R := MvPolynomial.vanishingIdeal 𝔽 V
  let q : Ideal R := MvPolynomial.vanishingIdeal 𝔽 W
  have hp : p.IsPrime := hV.2.2
  have hVeq : V = MvPolynomial.zeroLocus (k := 𝔽) Ω p := by
    obtain ⟨J, hJ⟩ := hV.1
    rw [hJ]
    have hv := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := 𝔽) (K := Ω) J
    have hprad : p = J.radical := by dsimp [p]; rw [hJ]; exact hv
    rw [hprad]
    exact (zeroLocus_radical_eq J).symm
  have hWeq : W = MvPolynomial.zeroLocus (k := 𝔽) Ω q := by
    obtain ⟨J, hJ⟩ := hW
    rw [hJ]
    have hv := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := 𝔽) (K := Ω) J
    have hqrad : q = J.radical := by dsimp [q]; rw [hJ]; exact hv
    rw [hqrad]
    exact (zeroLocus_radical_eq J).symm
  have hpq : p ≤ q := MvPolynomial.vanishingIdeal_anti_mono hWV
  have hpq_ne : p ≠ q := by
    intro heq
    apply hne
    rw [hVeq, hWeq, heq]
  have hp_lt_q : p < q := lt_of_le_of_ne hpq hpq_ne
  have hdimV : Var.dim V = ringKrullDim (R ⧸ p) := by
    rw [hVeq]
    exact dim_zeroLocus_eq_quotient p
  have hdimW : Var.dim W = ringKrullDim (R ⧸ q) := by
    rw [hWeq]
    exact dim_zeroLocus_eq_quotient q
  have hdimP : Order.krullDim (PrimeSpectrum.zeroLocus (R := R) (p : Set R)) =
      ringKrullDim (R ⧸ p) := (ringKrullDim_quotient p).symm
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, ringKrullDim (R ⧸ p) = (m0 : WithBot ℕ∞) := by
    refine ⟨Cardinal.toNat (Algebra.trdeg 𝔽 (R ⧸ p)), ?_⟩
    simpa using TauCeti.ringKrullDim_eq_toNat_trdeg 𝔽 (R ⧸ p)
  have hltSpec : Order.krullDim (PrimeSpectrum.zeroLocus (R := R) (q : Set R)) <
      (m0 : WithBot ℕ∞) := by
    rw [Order.krullDim_lt_coe_iff]
    intro l
    let P0 : PrimeSpectrum.zeroLocus (R := R) (p : Set R) :=
      ⟨⟨p, hp⟩, (PrimeSpectrum.mem_zeroLocus (⟨p, hp⟩ : PrimeSpectrum R) (p : Set R)).mpr
        (show (p : Set R) ⊆ p from le_rfl)⟩
    let ι : PrimeSpectrum.zeroLocus (R := R) (q : Set R) →
        PrimeSpectrum.zeroLocus (R := R) (p : Set R) := fun Q =>
      ⟨Q.1, (PrimeSpectrum.mem_zeroLocus Q.1 (p : Set R)).mpr (fun r hr =>
        (PrimeSpectrum.mem_zeroLocus Q.1 (q : Set R)).mp Q.2 (hpq hr))⟩
    have hιmono : StrictMono ι := by
      intro a b hab
      exact hab
    let lmap : LTSeries (PrimeSpectrum.zeroLocus (R := R) (p : Set R)) := l.map ι hιmono
    have hheadq : q ≤ l.head.1.asIdeal :=
      (PrimeSpectrum.mem_zeroLocus l.head.1 (q : Set R)).mp l.head.2
    have hp_le_head : p ≤ l.head.1.asIdeal := hp_lt_q.le.trans hheadq
    have hp_ne_head : p ≠ l.head.1.asIdeal := by
      intro heq
      have hqp : q ≤ p := by rw [heq]; exact hheadq
      exact hpq_ne (le_antisymm hpq hqp)
    have hprime_le : (⟨p, hp⟩ : PrimeSpectrum R) ≤ l.head.1 := by
      rw [← PrimeSpectrum.asIdeal_le_asIdeal]
      exact hp_le_head
    have hprime_ne : (⟨p, hp⟩ : PrimeSpectrum R) ≠ l.head.1 := by
      intro heq
      apply hp_ne_head
      exact congrArg PrimeSpectrum.asIdeal heq
    have hprime_lt : (⟨p, hp⟩ : PrimeSpectrum R) < l.head.1 :=
      lt_of_le_of_ne hprime_le hprime_ne
    have hrel : P0 < lmap.head := by
      change P0.1 < lmap.head.1
      change (⟨p, hp⟩ : PrimeSpectrum R) < l.head.1
      exact hprime_lt
    let l' : LTSeries (PrimeSpectrum.zeroLocus (R := R) (p : Set R)) :=
      RelSeries.cons lmap P0 hrel
    have hlen := Order.LTSeries.length_le_krullDim l'
    have hdimP0 : Order.krullDim (PrimeSpectrum.zeroLocus (R := R) (p : Set R)) =
        (m0 : WithBot ℕ∞) := by
      rw [hdimP, hm0]
    rw [hdimP0] at hlen
    have hlen' : ((l.length + 1 : ℕ) : WithBot ℕ∞) ≤ (m0 : WithBot ℕ∞) := by
      simpa [l', lmap, RelSeries.cons_length] using hlen
    have hlen'' : l.length + 1 ≤ m0 := by
      exact_mod_cast hlen'
    omega
  have hlt : ringKrullDim (R ⧸ q) < ringKrullDim (R ⧸ p) := by
    rw [ringKrullDim_quotient q, ringKrullDim_quotient p, hdimP, hm0]
    exact hltSpec
  rw [hdimW, hdimV]
  exact hlt

/-- For an admissible sequence, the dimension of its zero set is eventually a constant natural
number. -/
private lemma admissible_dim_eventually_const [IsUltrametricDist K]
    (h𝔽 : ∀ c : 𝔽, ‖algebraMap 𝔽 K c‖ ≤ 1)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) {b : ℝ} (hb : 1 < b)
    {a : Fin m → K} {X₀ : Finset (MvPolynomial (Fin m) 𝔽)}
    {G : ℕ → Finset (MvPolynomial (Fin m) 𝔽)}
    (hG : IsAdmissibleSeq 𝒰 b a X₀ G) :
    ∃ e : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      Var.dim (MvPolynomial.zeroLocus (k := 𝔽) Ω
        (Ideal.span (G ℓ : Set (MvPolynomial (Fin m) 𝔽)))) = (e : WithBot ℕ∞) := by
  classical
  let Zof : ℕ → Set (Fin m → Ω) := fun ℓ =>
    MvPolynomial.zeroLocus (k := 𝔽) Ω
      (Ideal.span (G ℓ : Set (MvPolynomial (Fin m) 𝔽)))
  let Sset : ℕ → Set ℕ := fun e => {ℓ | Var.dim (Zof ℓ) = (e : WithBot ℕ∞)}
  have hdim_bound : ∀ Z : Set (Fin m → Ω), Var.dim Z ≤ (m : WithBot ℕ∞) := by
    intro Z
    unfold Var.dim
    refine (ringKrullDim_quotient_le (MvPolynomial.vanishingIdeal Ω Z)).trans ?_
    have h := MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := Ω) (ι := Fin m)
    rw [h, ringKrullDim_eq_zero_of_field Ω]
    simp
  have hdim_ne_bot : ∀ Z : Set (Fin m → Ω), Z.Nonempty → Var.dim Z ≠ ⊥ := by
    intro Z hZ hbot
    unfold Var.dim at hbot
    have hsub : Subsingleton (MvPolynomial (Fin m) Ω ⧸ MvPolynomial.vanishingIdeal Ω Z) :=
      ringKrullDim_eq_bot_iff_subsingleton.mp hbot
    obtain ⟨x, hx⟩ := hZ
    have hq : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal Ω Z)
        (1 : MvPolynomial (Fin m) Ω) = 0 := by
      have := Subsingleton.elim
        (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal Ω Z) (1 : MvPolynomial (Fin m) Ω))
        (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal Ω Z) (0 : MvPolynomial (Fin m) Ω))
      simpa using this
    have hmem1 : (1 : MvPolynomial (Fin m) Ω) ∈ MvPolynomial.vanishingIdeal Ω Z :=
      Ideal.Quotient.eq_zero_iff_mem.mp hq
    have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem1) x hx
    simp at h0
  have hdim_cases : ∀ d : WithBot ℕ∞, d ≠ ⊥ → d ≤ (m : WithBot ℕ∞) →
      ∃ e : Fin (m + 1), d = (e.1 : WithBot ℕ∞) := by
    intro d hne hle
    cases d with
    | bot => exact absurd rfl hne
    | coe x =>
        have hxle : x ≤ (m : ℕ∞) := by exact WithBot.coe_le_coe.mp hle
        obtain ⟨e, hxe, hem⟩ := ENat.le_natCast_iff.mp hxle
        refine ⟨⟨e, Nat.lt_succ_of_le hem⟩, ?_⟩
        simp [hxe]
  have hcover_ev : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∃ e : Fin (m + 1), ℓ ∈ Sset e.1 := by
    filter_upwards [admissible_eventually_nonempty (Ω := Ω) h𝔽 h𝒰 hb hG] with ℓ hne
    exact hdim_cases (Var.dim (Zof ℓ)) (hdim_ne_bot _ hne) (hdim_bound _)
  have hcover_mem : (⋃ e ∈ (Set.univ : Set (Fin (m + 1))), Sset e.1) ∈ (𝒰 : Filter ℕ) := by
    refine Filter.mem_of_superset hcover_ev ?_
    intro ℓ hℓ
    rcases hℓ with ⟨e, he⟩
    exact Set.mem_biUnion (Set.mem_univ e) he
  have hex := (Ultrafilter.finite_biUnion_mem_iff (f := 𝒰)
    (is := (Set.univ : Set (Fin (m + 1)))) Set.finite_univ).mp hcover_mem
  rcases hex with ⟨e, -, he_mem⟩
  exact ⟨e.1, he_mem⟩

/-- A1-4. Minimal dimension: among admissible sequences with eventually `𝔽`-irreducible zero
sets, one with minimal eventual dimension yields approximate loci (`IsApproxLoci`), giving
`exists_approxLoci`. Stated as: such a minimal sequence satisfies `IsApproxLoci` for
`V ℓ = Z(G ℓ)`. -/
theorem IsAdmissibleSeq.isApproxLoci_of_minimal [IsUltrametricDist K]
    (h𝔽 : ∀ c : 𝔽, ‖algebraMap 𝔽 K c‖ ≤ 1)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) {b : ℝ} (hb : 1 < b)
    {a : Fin m → K} {X₀ : Finset (MvPolynomial (Fin m) 𝔽)} {G : ℕ → Finset (MvPolynomial (Fin m) 𝔽)}
    (hG : IsAdmissibleSeq 𝒰 b a X₀ G) {e : ℕ}
    (hirr : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      Var.IsIrredOver 𝔽 Ω (zeroLocus Ω (Ideal.span (G ℓ : Set (MvPolynomial (Fin m) 𝔽)))))
    (hdim : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      Var.dim (zeroLocus Ω (Ideal.span (G ℓ : Set (MvPolynomial (Fin m) 𝔽)))) = e)
    (hmin : ∀ G' : ℕ → Finset (MvPolynomial (Fin m) 𝔽), IsAdmissibleSeq 𝒰 b a X₀ G' →
      ∀ e' : ℕ, (∀ᶠ ℓ in (𝒰 : Filter ℕ),
        Var.dim (zeroLocus Ω (Ideal.span (G' ℓ : Set (MvPolynomial (Fin m) 𝔽)))) = e') → e ≤ e') :
    IsApproxLoci (𝔽 := 𝔽) 𝒰 b a (zeroLocus Ω (Ideal.span (X₀ : Set (MvPolynomial (Fin m) 𝔽))))
      (fun ℓ => zeroLocus Ω (Ideal.span (G ℓ : Set (MvPolynomial (Fin m) 𝔽)))) := by
  classical
  let Zof : (ℕ → Finset (MvPolynomial (Fin m) 𝔽)) → ℕ → Set (Fin m → Ω) :=
    fun G ℓ => zeroLocus Ω (Ideal.span (G ℓ : Set (MvPolynomial (Fin m) 𝔽)))
  refine { sub := ?_, irred := hirr, deg := ?_, dim := ⟨e, hdim⟩, small := ?_, large := ?_ }
  · filter_upwards [hG.contains] with ℓ hℓ
    exact MvPolynomial.zeroLocus_anti_mono (Ideal.span_mono (by
      intro x hx
      exact hℓ hx))
  · obtain ⟨Cg, hCg⟩ := hG.deg
    refine ⟨Cg * m, ?_⟩
    have hℓ1 : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ ℓ := by
      apply h𝒰
      rw [Nat.cofinite_eq_atTop]
      exact Filter.eventually_ge_atTop 1
    filter_upwards [hCg, hℓ1] with ℓ hdegℓ hℓ_one
    have hD : 1 ≤ ℓ ^ Cg := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero Cg (by omega))
    let S : Set (MvPolynomial (Fin m) Ω) :=
      (MvPolynomial.map (algebraMap 𝔽 Ω)) '' (G ℓ : Set (MvPolynomial (Fin m) 𝔽))
    have hZeq : Zof G ℓ = zeroLocus Ω (Ideal.span S) := by
      dsimp [Zof, S]
      ext x
      rw [MvPolynomial.zeroLocus_span, MvPolynomial.zeroLocus_span]
      constructor
      · intro h p hp
        rcases hp with ⟨f, hf, rfl⟩
        rw [MvPolynomial.aeval_map_algebraMap (A := Ω) x f]
        exact h f hf
      · intro h f hf
        have h1 := h (MvPolynomial.map (algebraMap 𝔽 Ω) f) ⟨f, hf, rfl⟩
        rwa [MvPolynomial.aeval_map_algebraMap (A := Ω) x f] at h1
    have hSdeg : ∀ f ∈ S, f.totalDegree ≤ ℓ ^ Cg := by
      intro f hf
      rcases hf with ⟨g, hg, rfl⟩
      exact (map_totalDegree_le' (algebraMap 𝔽 Ω) g).trans (hdegℓ g hg)
    have hdegZ := Var.deg_le_pow (Z := Zof G ℓ) (D := ℓ ^ Cg) hD S hSdeg hZeq
    have hpow : ((ℓ ^ Cg) ^ m : ℕ) = ℓ ^ (Cg * m) := by rw [← pow_mul]
    simpa [hpow] using hdegZ
  · intro C
    exact hG.uniform_small (Ω := Ω) h𝔽 h𝒰 hb C
  · intro C
    by_contra hfail
    let PropP : ℕ → ℕ → MvPolynomial (Fin m) 𝔽 → Prop := fun j ℓ P =>
      P.totalDegree ≤ ℓ ^ C ∧ P ∉ MvPolynomial.vanishingIdeal 𝔽 (Zof G ℓ) ∧
        ‖aeval a P‖ < b ^ (-((ℓ : ℝ) ^ j))
    have hfail' : ∀ j : ℕ, ¬ (∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ P : MvPolynomial (Fin m) 𝔽,
        P.totalDegree ≤ ℓ ^ C → P ∉ MvPolynomial.vanishingIdeal 𝔽 (Zof G ℓ) →
          b ^ (-((ℓ : ℝ) ^ j)) ≤ ‖aeval a P‖) := fun j hgood => hfail ⟨j, hgood⟩
    have hfreq : ∀ j : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∃ P, PropP j ℓ P := by
      intro j
      have hnot := hfail' j
      filter_upwards [(Ultrafilter.eventually_not).mpr hnot] with ℓ hℓ
      push Not at hℓ
      obtain ⟨P, hdegP, hnotmem, hltP⟩ := hℓ
      exact ⟨P, hdegP, hnotmem, hltP⟩
    let Jset : ℕ → Finset ℕ := fun ℓ =>
      (Finset.range (ℓ + 1)).filter (fun j => ∃ P, PropP j ℓ P)
    let jEll : ℕ → ℕ := fun ℓ =>
      if h : (Jset ℓ).Nonempty then (Jset ℓ).max' h else 0
    let PEll : ℕ → MvPolynomial (Fin m) 𝔽 := fun ℓ =>
      if h : ∃ P, PropP (jEll ℓ) ℓ P then Classical.choose h else 0
    have hℓ1 : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ ℓ := by
      apply h𝒰
      rw [Nat.cofinite_eq_atTop]
      exact Filter.eventually_ge_atTop 1
    have hJnonempty : ∀ j : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ),
        (Jset ℓ).Nonempty ∧ j ≤ jEll ℓ := by
      intro j
      have hev := hfreq j
      have hjle_ev : ∀ᶠ ℓ in (𝒰 : Filter ℕ), j ≤ ℓ := by
        apply h𝒰
        rw [Nat.cofinite_eq_atTop]
        exact Filter.eventually_ge_atTop j
      filter_upwards [hev, hℓ1, hjle_ev] with ℓ hℓ hℓ1 hjle
      have hmem : j ∈ Jset ℓ := by
        simp only [Jset, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hℓ⟩
      have hne : (Jset ℓ).Nonempty := ⟨j, hmem⟩
      have hmax : j ≤ jEll ℓ := by
        simp only [jEll, dif_pos hne]
        exact Finset.le_max' (Jset ℓ) j hmem
      exact ⟨hne, hmax⟩
    have hPprop : ∀ᶠ ℓ in (𝒰 : Filter ℕ), PropP (jEll ℓ) ℓ (PEll ℓ) := by
      have hsome := hfreq 0
      filter_upwards [hsome, hℓ1] with ℓ hℓ hℓ1
      have hmem : 0 ∈ Jset ℓ := by
        simp only [Jset, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hℓ⟩
      have hne : (Jset ℓ).Nonempty := ⟨0, hmem⟩
      have hjmem : jEll ℓ ∈ Jset ℓ := by
        simp only [jEll, dif_pos hne]
        exact Finset.max'_mem (Jset ℓ) hne
      have hex : ∃ P, PropP (jEll ℓ) ℓ P := (Finset.mem_filter.mp hjmem).2
      simp only [PEll, dif_pos hex]
      exact Classical.choose_spec hex
    have hPdeg : ∀ᶠ ℓ in (𝒰 : Filter ℕ), (PEll ℓ).totalDegree ≤ ℓ ^ C := by
      filter_upwards [hPprop] with ℓ hℓ; exact hℓ.1
    have hPnotmem : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
        PEll ℓ ∉ MvPolynomial.vanishingIdeal 𝔽 (Zof G ℓ) := by
      filter_upwards [hPprop] with ℓ hℓ; exact hℓ.2.1
    have hPneg : Negligible 𝒰 b (fun ℓ => ‖aeval a (PEll ℓ)‖) := by
      intro C'
      have hJ := hJnonempty C'
      filter_upwards [hPprop, hJ, hℓ1] with ℓ hℓ hJℓ hℓ1
      have hlt := hℓ.2.2
      have hle_exp : ((ℓ : ℝ) ^ C') ≤ ((ℓ : ℝ) ^ jEll ℓ) := by
        exact pow_le_pow_right₀ (by exact_mod_cast hℓ1) hJℓ.2
      have hineq : b ^ (-((ℓ : ℝ) ^ jEll ℓ)) ≤ b ^ (-((ℓ : ℝ) ^ C')) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (by linarith)
      exact le_of_lt (hlt.trans_le hineq)
    let G' : ℕ → Finset (MvPolynomial (Fin m) 𝔽) := fun ℓ => G ℓ ∪ {PEll ℓ}
    have hG' : IsAdmissibleSeq 𝒰 b a X₀ G' := by
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hG.contains] with ℓ hℓ
        exact Finset.Subset.trans hℓ Finset.subset_union_left
      · obtain ⟨Cg, hCg⟩ := hG.deg
        refine ⟨max Cg C, ?_⟩
        filter_upwards [hCg, hPdeg, hℓ1] with ℓ hdegG hdegP hℓ1
        intro f hf
        rcases Finset.mem_union.mp hf with hfG | hfP
        · have hfdeg := hdegG f hfG
          calc f.totalDegree ≤ ℓ ^ Cg := hfdeg
            _ ≤ ℓ ^ max Cg C := pow_le_pow_right₀ (by omega) (le_max_left _ _)
        · have hfeq : f = PEll ℓ := Finset.mem_singleton.mp hfP
          rw [hfeq]
          calc (PEll ℓ).totalDegree ≤ ℓ ^ C := hdegP
            _ ≤ ℓ ^ max Cg C := pow_le_pow_right₀ (by omega) (le_max_right _ _)
      · intro Csmall
        have hsmallG := hG.small Csmall
        have hsmallP := hPneg Csmall
        filter_upwards [hsmallG, hsmallP] with ℓ hGle hPle
        have hsup : ((G' ℓ).sup fun f => ‖aeval a f‖₊ : NNReal) =
            max ((G ℓ).sup fun f => ‖aeval a f‖₊) ‖aeval a (PEll ℓ)‖₊ := by
          change ((G ℓ ∪ {PEll ℓ}).sup fun f => ‖aeval a f‖₊) = _
          rw [Finset.sup_union, Finset.sup_singleton]
        rw [show (((G' ℓ).sup fun f => ‖aeval a f‖₊ : NNReal) : ℝ) =
            (((G' ℓ).sup fun f => ‖aeval a f‖₊ : NNReal) : NNReal) by rfl]
        rw [hsup, NNReal.coe_max]
        exact max_le hGle hPle
    have hdim' := admissible_dim_eventually_const (Ω := Ω) h𝔽 h𝒰 hb hG'
    obtain ⟨e', he'⟩ := hdim'
    have hmin' := hmin G' hG' e' he'
    -- On a large set, `Z(G' ℓ)` is a proper closed subset of the `𝔽`-irreducible `Z(G ℓ)`.
    have hproper : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
        Var.IsClosedOver 𝔽 Ω (Zof G' ℓ) ∧ Zof G' ℓ ⊆ Zof G ℓ ∧ Zof G' ℓ ≠ Zof G ℓ ∧
          Var.dim (Zof G' ℓ) < Var.dim (Zof G ℓ) := by
      filter_upwards [hirr, hPnotmem] with ℓ hirrℓ hnotmemℓ
      have hclosed' : Var.IsClosedOver 𝔽 Ω (Zof G' ℓ) :=
        ⟨Ideal.span (G' ℓ : Set (MvPolynomial (Fin m) 𝔽)), rfl⟩
      have hsubset : Zof G' ℓ ⊆ Zof G ℓ :=
        MvPolynomial.zeroLocus_anti_mono (Ideal.span_mono (by
          intro x hx
          exact Finset.mem_union_left _ hx))
      have hvan' : PEll ℓ ∈ MvPolynomial.vanishingIdeal 𝔽 (Zof G' ℓ) := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro x hx
        change x ∈ MvPolynomial.zeroLocus (k := 𝔽) Ω
          (Ideal.span (G' ℓ : Set (MvPolynomial (Fin m) 𝔽))) at hx
        rw [MvPolynomial.zeroLocus_span] at hx
        exact hx (PEll ℓ) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      have hne : Zof G' ℓ ≠ Zof G ℓ := by
        intro heq
        apply hnotmemℓ
        rw [← heq]
        exact hvan'
      exact ⟨hclosed', hsubset, hne,
        dim_lt_of_closed_proper_subset hirrℓ hclosed' hsubset hne⟩
    have hcontra : ∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.dim (Zof G' ℓ) < (e : WithBot ℕ∞) := by
      filter_upwards [hproper, hdim] with ℓ hp hdimℓ
      rw [← hdimℓ]
      exact hp.2.2.2
    have both : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
        Var.dim (Zof G' ℓ) = (e' : WithBot ℕ∞) ∧
          Var.dim (Zof G' ℓ) < (e : WithBot ℕ∞) := by
      filter_upwards [he', hcontra] with ℓ h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨ℓ, hℓe', hℓlt⟩ := both.exists
    have hltNat : e' < e := by
      have : (e' : WithBot ℕ∞) < (e : WithBot ℕ∞) := by rw [← hℓe']; exact hℓlt
      exact_mod_cast this
    omega

/-- A1 (`lem:approx`). Moved here from `Approx/ApproxLoci` so that the assembly can use
`IsAdmissibleSeq.exists_component` (A1-3) and `IsAdmissibleSeq.isApproxLoci_of_minimal` (A1-4). -/
theorem exists_approxLoci [IsUltrametricDist K] (h𝔽 : ∀ c : 𝔽, ‖algebraMap 𝔽 K c‖ ≤ 1)
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) {b : ℝ} (hb : 1 < b)
    (a : Fin m → K) (X : Set (Fin m → Ω)) (hX : Var.IsClosedOver 𝔽 Ω X)
    (haX : ∀ P ∈ vanishingIdeal 𝔽 X, aeval a P = 0) :
    ∃ V : ℕ → Set (Fin m → Ω), IsApproxLoci (𝔽 := 𝔽) 𝒰 b a X V := by
  classical
  obtain ⟨I, hI⟩ := hX
  have hfg : I.FG := IsNoetherian.noetherian I
  obtain ⟨S, hSfin, hSspan⟩ := Submodule.fg_def.mp hfg
  let X₀ : Finset (MvPolynomial (Fin m) 𝔽) := hSfin.toFinset
  have hX₀span : Ideal.span (X₀ : Set (MvPolynomial (Fin m) 𝔽)) = I := by
    simpa [X₀, Set.Finite.coe_toFinset] using hSspan
  have hXeq : zeroLocus Ω (Ideal.span (X₀ : Set (MvPolynomial (Fin m) 𝔽))) = X := by
    rw [hX₀span, hI]
  have haX₀ : ∀ f ∈ X₀, aeval a f = 0 := by
    intro f hf
    apply haX
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hxI : x ∈ zeroLocus Ω I := by simpa [hI] using hx
    have hfI : f ∈ I := by
      rw [← hX₀span]
      exact Ideal.subset_span hf
    exact hxI f hfI
  let Zof : (ℕ → Finset (MvPolynomial (Fin m) 𝔽)) → ℕ → Set (Fin m → Ω) :=
    fun G ℓ => zeroLocus Ω (Ideal.span (G ℓ : Set (MvPolynomial (Fin m) 𝔽)))
  have hdim_bound : ∀ Z : Set (Fin m → Ω), Var.dim Z ≤ (m : WithBot ℕ∞) := by
    intro Z
    unfold Var.dim
    refine (ringKrullDim_quotient_le (vanishingIdeal Ω Z)).trans ?_
    have h := MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := Ω) (ι := Fin m)
    rw [h, ringKrullDim_eq_zero_of_field Ω]
    simp
  have hdim_mono : ∀ {A B : Set (Fin m → Ω)}, A ⊆ B → Var.dim A ≤ Var.dim B := by
    intro A B hAB
    unfold Var.dim
    have hIle : vanishingIdeal Ω B ≤ vanishingIdeal Ω A :=
      MvPolynomial.vanishingIdeal_anti_mono hAB
    let f : (MvPolynomial (Fin m) Ω ⧸ vanishingIdeal Ω B) →+*
        (MvPolynomial (Fin m) Ω ⧸ vanishingIdeal Ω A) :=
      Ideal.Quotient.lift (vanishingIdeal Ω B)
        (Ideal.Quotient.mk (vanishingIdeal Ω A))
        (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hIle hx))
    have hfsurj : Function.Surjective f := fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ x, rfl⟩
    exact ringKrullDim_le_of_surjective f hfsurj
  have hdim_ne_bot : ∀ Z : Set (Fin m → Ω), Z.Nonempty → Var.dim Z ≠ ⊥ := by
    intro Z hZ hbot
    unfold Var.dim at hbot
    have hsub : Subsingleton (MvPolynomial (Fin m) Ω ⧸ vanishingIdeal Ω Z) :=
      ringKrullDim_eq_bot_iff_subsingleton.mp hbot
    obtain ⟨x, hx⟩ := hZ
    have hq : Ideal.Quotient.mk (vanishingIdeal Ω Z) (1 : MvPolynomial (Fin m) Ω) = 0 := by
      have := Subsingleton.elim
        (Ideal.Quotient.mk (vanishingIdeal Ω Z) (1 : MvPolynomial (Fin m) Ω))
        (Ideal.Quotient.mk (vanishingIdeal Ω Z) (0 : MvPolynomial (Fin m) Ω))
      simpa using this
    have hmem1 : (1 : MvPolynomial (Fin m) Ω) ∈ vanishingIdeal Ω Z :=
      Ideal.Quotient.eq_zero_iff_mem.mp hq
    have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem1) x hx
    simp at h0
  have hdim_cases : ∀ d : WithBot ℕ∞, d ≠ ⊥ → d ≤ (m : WithBot ℕ∞) →
      ∃ e : Fin (m + 1), d = (e.1 : WithBot ℕ∞) := by
    intro d hne hle
    cases d with
    | bot => exact absurd rfl hne
    | coe x =>
        have hxle : x ≤ (m : ℕ∞) := by exact WithBot.coe_le_coe.mp hle
        obtain ⟨e, hxe, hem⟩ := ENat.le_natCast_iff.mp hxle
        refine ⟨⟨e, Nat.lt_succ_of_le hem⟩, ?_⟩
        simp [hxe]
  have hnonempty_ev : ∀ G : ℕ → Finset (MvPolynomial (Fin m) 𝔽),
      IsAdmissibleSeq 𝒰 b a X₀ G → ∀ᶠ ℓ in (𝒰 : Filter ℕ), (Zof G ℓ).Nonempty := by
    intro G hG
    obtain ⟨ε, hεneg, hεbound⟩ := hG.uniform_small (Ω := Ω) h𝔽 h𝒰 hb 0
    have hεlt : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ε ℓ < 1 := by
      have h := hεneg 0
      filter_upwards [h] with ℓ hℓ
      have hbpos : (0 : ℝ) < b := by linarith
      have hexp : b ^ (-((ℓ : ℝ) ^ (0 : ℕ))) < 1 := by
        rw [pow_zero, Real.rpow_neg hbpos.le, Real.rpow_one]
        exact inv_lt_one_of_one_lt₀ hb
      linarith
    filter_upwards [hεbound, hεlt] with ℓ hbound hlt
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hmem : (1 : MvPolynomial (Fin m) 𝔽) ∈ vanishingIdeal 𝔽 (Zof G ℓ) := by
      rw [show Zof G ℓ = ∅ from hne, MvPolynomial.vanishingIdeal_empty]
      exact Submodule.mem_top
    have hdeg : (1 : MvPolynomial (Fin m) 𝔽).totalDegree ≤ ℓ ^ (0 : ℕ) := by
      rw [MvPolynomial.totalDegree_one, pow_zero]
      omega
    have h1 := hbound 1 hmem hdeg
    have h1' : (1 : ℝ) ≤ ε ℓ := by simpa using h1
    linarith
  have hdim_ev : ∀ G : ℕ → Finset (MvPolynomial (Fin m) 𝔽),
      IsAdmissibleSeq 𝒰 b a X₀ G →
      ∃ e : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.dim (Zof G ℓ) = (e : WithBot ℕ∞) := by
    intro G hG
    let Sset : ℕ → Set ℕ := fun e => {ℓ | Var.dim (Zof G ℓ) = (e : WithBot ℕ∞)}
    have hcover_ev : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∃ e : Fin (m + 1), ℓ ∈ Sset e.1 := by
      filter_upwards [hnonempty_ev G hG] with ℓ hne
      exact hdim_cases (Var.dim (Zof G ℓ)) (hdim_ne_bot _ hne) (hdim_bound _)
    have hcover_mem : (⋃ e ∈ (Set.univ : Set (Fin (m + 1))), Sset e.1) ∈ (𝒰 : Filter ℕ) := by
      refine Filter.mem_of_superset hcover_ev ?_
      intro ℓ hℓ
      rcases hℓ with ⟨e, he⟩
      exact Set.mem_biUnion (Set.mem_univ e) he
    have hex := (Ultrafilter.finite_biUnion_mem_iff (f := 𝒰)
      (is := (Set.univ : Set (Fin (m + 1)))) Set.finite_univ).mp hcover_mem
    rcases hex with ⟨e, -, he_mem⟩
    exact ⟨e.1, he_mem⟩
  have hconst : IsAdmissibleSeq 𝒰 b a X₀ (fun _ => X₀) :=
    isAdmissibleSeq_const 𝒰 h𝒰 hb a X₀ haX₀
  let P : ℕ → Prop := fun e =>
    ∃ G : ℕ → Finset (MvPolynomial (Fin m) 𝔽),
      IsAdmissibleSeq 𝒰 b a X₀ G ∧
        ∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.dim (Zof G ℓ) = (e : WithBot ℕ∞)
  have hPex : ∃ e, P e := by
    obtain ⟨e, he⟩ := hdim_ev (fun _ => X₀) hconst
    exact ⟨e, fun _ => X₀, hconst, he⟩
  let e0 : ℕ := Nat.find hPex
  have he0P : P e0 := Nat.find_spec hPex
  have hminP : ∀ e', P e' → e0 ≤ e' := fun e' he' => Nat.find_min' hPex he'
  obtain ⟨G0, hG0, hG0dim⟩ := he0P
  obtain ⟨G1, hG1, hG1ev⟩ :=
    IsAdmissibleSeq.exists_component (Ω := Ω) (K := K) h𝔽 h𝒰 hb hG0
  have hG1irr : ∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.IsIrredOver 𝔽 Ω (Zof G1 ℓ) := by
    filter_upwards [hG1ev] with ℓ hℓ
    exact hℓ.2
  obtain ⟨e1, hdim1⟩ := hdim_ev G1 hG1
  have hmin1 : e0 ≤ e1 := hminP e1 ⟨G1, hG1, hdim1⟩
  have he1le : e1 ≤ e0 := by
    have hboth : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
        Var.dim (Zof G1 ℓ) = (e1 : WithBot ℕ∞) ∧
        Var.dim (Zof G0 ℓ) = (e0 : WithBot ℕ∞) ∧ Zof G1 ℓ ⊆ Zof G0 ℓ := by
      filter_upwards [hdim1, hG0dim, hG1ev] with ℓ hd1 hd0 hsup
      exact ⟨hd1, hd0, zeroLocus_anti_mono (Ideal.span_mono hsup.1)⟩
    obtain ⟨ℓ, hd1, hd0, hsub⟩ := hboth.exists
    have hle : (e1 : WithBot ℕ∞) ≤ (e0 : WithBot ℕ∞) := by
      rw [← hd1, ← hd0]
      exact hdim_mono hsub
    exact_mod_cast hle
  have heq : e1 = e0 := le_antisymm he1le hmin1
  have hG1dim : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      Var.dim (Zof G1 ℓ) = (e0 : WithBot ℕ∞) := by
    simpa [heq] using hdim1
  have hminfun : ∀ G' : ℕ → Finset (MvPolynomial (Fin m) 𝔽),
      IsAdmissibleSeq 𝒰 b a X₀ G' → ∀ e' : ℕ,
      (∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.dim (Zof G' ℓ) = (e' : WithBot ℕ∞)) → e0 ≤ e' := by
    intro G' hG' e' hd'
    exact hminP e' ⟨G', hG', hd'⟩
  have hA1 := IsAdmissibleSeq.isApproxLoci_of_minimal (Ω := Ω) (K := K) h𝔽 h𝒰 hb hG1
    hG1irr hG1dim hminfun
  refine ⟨fun ℓ => Zof G1 ℓ, ?_⟩
  simpa [hXeq] using hA1


end DenisAxSchanuel
