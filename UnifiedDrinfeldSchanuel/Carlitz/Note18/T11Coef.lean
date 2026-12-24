module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.T11Aux
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.KernelDependence

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The high-weight coefficient (4.3) of [P, §4.2] (`α = 1`)

If every monomial of the top translation coefficient `F_a` is a pure `p`-power `Y_i^{p^k}`
(Lemma 4.1: additivity, `TopAdditive`, plus the structure of additive polynomials, R4c), then
the `S^W`-coefficient of `F_a(E_{0,n}(S))` is explicit (`t11G_of_shape`):

  `[S^W] F_a(E_{0,n}(S)) = ∑_m F_{a,m}(θ) ∑_{1 ≤ j ≤ g, |m| q^j = W} ∏_i c_{i,j}^{m_i}`,

where `c_{i,j}` are the coefficients of the early-error polynomials (`errCoef`, `r = 0`):
`E_{0,n,i}(S) = ∑_j c_{i,j} S^{q^j}` and `(∑_j c_{i,j} S^{q^j})^{p^k} = ∑_j c_{i,j}^{p^k} S^{p^k q^j}`
in characteristic `p`.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- `KInf F` has the characteristic of `F`. -/
theorem charP_KInf (p : ℕ) [CharP F p] : CharP (KInf F) p :=
  charP_of_injective_algebraMap (algebraMap F (KInf F)).injective p

theorem twistCoeff_zero (c : A F) : twistCoeff 0 c = Polynomial.C (polynomialMap c) := by
  rw [twistCoeff_apply]
  congr 2
  simp only [twEval, pow_zero, pow_one]
  rw [eval_map, algebraMap_eq, eval₂_C_X]

/-- One term of the early error at `S₀ = 1/D_n`. -/
theorem errCoef_mul_eq (N Q : Polynomial (A F)) (n r j : ℕ) :
    errCoef N Q n r j * ((polynomialMap (D (Fq := F) n))⁻¹) ^ (q F ^ j) =
      alignedKernelTerm N Q r (n + j) := by
  have hD := D_factorial_identity (Fq := F) (n + j) j (by omega)
  rw [Nat.add_sub_cancel] at hD
  rw [errCoef, alignedKernelTerm, hD, map_mul, map_pow, ← eval_K, ← Kat]
  simp only [Kat]
  ring

/-- **The error coefficients and the kernel sequences**:
`c_{j}^{q^ℓ} D_n^{-q^{j+ℓ}} = K_ℓ(T_h) R^{(ℓ)}(T_h) / D_h` with `h = n + j + ℓ`. -/
theorem errCoef_pow_eq (N Q : Polynomial (A F)) (n j ℓ : ℕ) :
    errCoef N Q n 0 j ^ (q F ^ ℓ) * ((polynomialMap (D (Fq := F) n))⁻¹) ^ (q F ^ (j + ℓ)) =
      kernelSequence N Q ℓ (n + j + ℓ) / polynomialMap (D (Fq := F) (n + j + ℓ)) := by
  have h0 := kernelTerm_pow_eq_aligned (F := F) N Q 0 (n + j) (Nat.zero_le _)
  rw [Nat.sub_zero, pow_zero, pow_one] at h0
  have hℓ := kernelTerm_pow_eq_aligned (F := F) N Q ℓ (n + j + ℓ) (Nat.le_add_left _ _)
  rw [Nat.add_sub_cancel] at hℓ
  have e1 : errCoef N Q n 0 j ^ (q F ^ ℓ) *
      ((polynomialMap (D (Fq := F) n))⁻¹) ^ (q F ^ (j + ℓ)) =
      (errCoef N Q n 0 j * ((polynomialMap (D (Fq := F) n))⁻¹) ^ (q F ^ j)) ^ (q F ^ ℓ) := by
    rw [mul_pow, ← pow_mul, ← pow_add]
  rw [e1, errCoef_mul_eq, ← h0, hℓ, alignedKernelTerm, kernelSequence, div_div]

omit [Field F] [Fintype F] in
theorem sum_Icc_eq_sum_range_reflect {M : Type*} [AddCommMonoid M] (g : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 g, f j = ∑ ℓ ∈ Finset.range g, f (g - ℓ) := by
  refine Finset.sum_nbij' (fun j => g - j) (fun ℓ => g - ℓ) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;>
    simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
  · omega
  · omega
  · omega
  · omega
  · congr 1; omega

namespace KernelRel

variable (R : KernelRel F) {D : ℕ}

/-- **[P, (4.3)], first equality**: the `S^W`-coefficient of `F_a(E_{0,n}(S))` when the
monomials of `F_a` are pure `p`-powers. -/
theorem t11G_of_shape (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (P₀ : MvPolynomial (Fin R.t) (A F)) (n g : ℕ) (a : R.LowMono D) (W : ℕ)
    (hshape : ∀ m ∈ (R.transCoeff P₀ fun i => (a.1 i : ℕ)).support,
      ∃ i k, m = Finsupp.single i (p ^ k)) :
    R.t11G P₀ n g 0 a W = ∑ m ∈ (R.transCoeff P₀ fun i => (a.1 i : ℕ)).support,
      polynomialMap ((R.transCoeff P₀ fun i => (a.1 i : ℕ)).coeff m) *
        ∑ j ∈ Finset.Icc 1 g, if (∑ i, m i) * q F ^ j = W then
          ∏ i, errCoef (R.N i) R.Q n 0 j ^ (m i) else 0 := by
  classical
  have := charP_KInf (F := F) p
  unfold t11G
  rw [MvPolynomial.eval₂_eq, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨i, k, rfl⟩ := hshape m hm
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  rw [Finsupp.support_single _ hpk, Finset.prod_singleton, Finsupp.single_eq_same,
    twistCoeff_zero, coeff_C_mul, errPoly, sum_pow_char_pow, finsetSum_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hsum : ∑ i', (Finsupp.single i (p ^ k) : Fin R.t →₀ ℕ) i' = p ^ k := by
    simp [Finsupp.single_apply]
  have hprod : ∏ i', errCoef (R.N i') R.Q n 0 j ^ ((Finsupp.single i (p ^ k) : Fin R.t →₀ ℕ) i') =
      errCoef (R.N i) R.Q n 0 j ^ (p ^ k) := by
    rw [Finset.prod_eq_single i]
    · rw [Finsupp.single_eq_same]
    · intro i' _ hi'
      rw [Finsupp.single_eq_of_ne hi', pow_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum, hprod, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first
    | rfl
    | (exfalso; rw [mul_comm] at h1; exact h2 h1.symm)
    | (exfalso; rw [mul_comm] at h2; exact h1 h2.symm)

/-- **[P, (4.3)] in kernel form.** With pure `p`-power monomials,
`[S^{p^b q^g}] F_a(E_{0,n}(S)) = λ_n^{p^b} ∑_{i, ℓ < g} F_a[Y_i^{p^b q^ℓ}] (K_ℓ R_i^{(ℓ)})(T_{n+g})^{p^b}`
with `λ_n = D_n^{q^g} / D_{n+g}`. -/
theorem t11G_eq_kernel (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (P₀ : MvPolynomial (Fin R.t) (A F)) (n g b : ℕ) (a : R.LowMono D)
    (hshape : ∀ m ∈ (R.transCoeff P₀ fun i => (a.1 i : ℕ)).support,
      ∃ i k, m = Finsupp.single i (p ^ k)) :
    R.t11G P₀ n g 0 a (p ^ b * q F ^ g) =
      (polynomialMap (Carlitz.D (Fq := F) n) ^ (q F ^ g) / polynomialMap (Carlitz.D (Fq := F) (n + g))) ^ (p ^ b) *
        ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
          polynomialMap ((R.transCoeff P₀ fun i => (a.1 i : ℕ)).coeff
            (Finsupp.single i (p ^ b * q F ^ ℓ))) *
          kernelSequence (R.N i) R.Q ℓ (n + g) ^ (p ^ b) := by
  classical
  set Fa := R.transCoeff P₀ fun i => (a.1 i : ℕ)
  set lam : KInf F := polynomialMap (Carlitz.D (Fq := F) n) ^ (q F ^ g) / polynomialMap (Carlitz.D (Fq := F) (n + g))
  have hq0 : 0 < q F := Fintype.card_pos
  have hDn : polynomialMap (Carlitz.D (Fq := F) n) ≠ 0 :=
    (map_ne_zero_iff _ polynomialMap_injective).mpr (D_ne_zero one_lt_card_field n)
  -- the error coefficients in kernel form
  have hcoef (i : Fin R.t) (ℓ : ℕ) (hℓ : ℓ < g) :
      errCoef (R.N i) R.Q n 0 (g - ℓ) ^ (q F ^ ℓ) = kernelSequence (R.N i) R.Q ℓ (n + g) * lam := by
    have h := errCoef_pow_eq (F := F) (R.N i) R.Q n (g - ℓ) ℓ
    rw [show g - ℓ + ℓ = g by omega, show n + (g - ℓ) + ℓ = n + g by omega, inv_pow] at h
    have hDg : polynomialMap (Carlitz.D (Fq := F) n) ^ (q F ^ g) ≠ 0 := pow_ne_zero _ hDn
    simp only [lam]
    field_simp at h ⊢
    exact h
  -- the right side as a sum over the support
  have hR : ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g, polynomialMap (Fa.coeff
        (Finsupp.single i (p ^ b * q F ^ ℓ))) * kernelSequence (R.N i) R.Q ℓ (n + g) ^ (p ^ b) =
      ∑ m ∈ Fa.support, polynomialMap (Fa.coeff m) * ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
        if m = Finsupp.single i (p ^ b * q F ^ ℓ) then
          kernelSequence (R.N i) R.Q ℓ (n + g) ^ (p ^ b) else 0 := by
    symm
    calc ∑ m ∈ Fa.support, polynomialMap (Fa.coeff m) * ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
          (if m = Finsupp.single i (p ^ b * q F ^ ℓ) then
            kernelSequence (R.N i) R.Q ℓ (n + g) ^ (p ^ b) else 0)
        = ∑ m ∈ Fa.support, ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
            (if m = Finsupp.single i (p ^ b * q F ^ ℓ) then polynomialMap (Fa.coeff m) *
              kernelSequence (R.N i) R.Q ℓ (n + g) ^ (p ^ b) else 0) := by
          simp only [Finset.mul_sum, mul_ite, mul_zero]
      _ = ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g, ∑ m ∈ Fa.support,
            (if m = Finsupp.single i (p ^ b * q F ^ ℓ) then polynomialMap (Fa.coeff m) *
              kernelSequence (R.N i) R.Q ℓ (n + g) ^ (p ^ b) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro ℓ _
          rw [Finset.sum_ite_eq']
          split_ifs with h
          · rfl
          · rw [MvPolynomial.notMem_support_iff.mp h, map_zero, zero_mul]
  rw [t11G_of_shape R p P₀ n g a _ hshape, hR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨i₀, k, rfl⟩ := hshape m hm
  have hsum : ∑ i', (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) i' = p ^ k := by
    simp [Finsupp.single_apply]
  have hprod (j : ℕ) : ∏ i', errCoef (R.N i') R.Q n 0 j ^
      ((Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) i') = errCoef (R.N i₀) R.Q n 0 j ^ (p ^ k) := by
    rw [Finset.prod_eq_single i₀]
    · rw [Finsupp.single_eq_same]
    · intro i' _ hi'
      rw [Finsupp.single_eq_of_ne hi', pow_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  -- the right inner sum collapses to `i = i₀`
  have hRi (ℓ : ℕ) : ∑ i : Fin R.t, (if (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) =
      Finsupp.single i (p ^ b * q F ^ ℓ) then kernelSequence (R.N i) R.Q ℓ (n + g) ^ (p ^ b)
        else 0) =
      if p ^ k = p ^ b * q F ^ ℓ then kernelSequence (R.N i₀) R.Q ℓ (n + g) ^ (p ^ b) else 0 := by
    rw [Finset.sum_eq_single i₀]
    · by_cases h : p ^ k = p ^ b * q F ^ ℓ
      · have h' : (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) =
            Finsupp.single i₀ (p ^ b * q F ^ ℓ) := by rw [h]
        simp only [h', ↓reduceIte]
        simp only [h, ↓reduceIte]
      · have h' : (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) ≠
            Finsupp.single i₀ (p ^ b * q F ^ ℓ) := fun h' => h (Finsupp.single_injective i₀ h')
        simp only [h', h, ↓reduceIte]
    · intro i _ hi
      refine ite_eq_right_iff.mpr fun h' => ?_
      exfalso
      rcases Finsupp.single_eq_single_iff _ _ _ _ |>.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hi h1.symm
      · exact hpk h1
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hinner : ∑ j ∈ Finset.Icc 1 g, (if (∑ i', (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) i') *
        q F ^ j = p ^ b * q F ^ g then ∏ i', errCoef (R.N i') R.Q n 0 j ^
          ((Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) i') else 0) =
      lam ^ (p ^ b) * ∑ i : Fin R.t, ∑ ℓ ∈ Finset.range g,
        (if (Finsupp.single i₀ (p ^ k) : Fin R.t →₀ ℕ) = Finsupp.single i (p ^ b * q F ^ ℓ) then
          kernelSequence (R.N i) R.Q ℓ (n + g) ^ (p ^ b) else 0) := by
    rw [Finset.sum_comm, sum_Icc_eq_sum_range_reflect, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    have hℓg : ℓ < g := Finset.mem_range.mp hℓ
    rw [hRi, hsum, hprod]
    have hsplit : q F ^ g = q F ^ ℓ * q F ^ (g - ℓ) := by
      rw [← pow_add]; congr 1; omega
    have hpos : 0 < q F ^ (g - ℓ) := pow_pos hq0 _
    by_cases h : p ^ k = p ^ b * q F ^ ℓ
    · have h1 : p ^ k * q F ^ (g - ℓ) = p ^ b * q F ^ g := by rw [h, hsplit]; ring
      simp only [h1, ↓reduceIte]
      simp only [h, ↓reduceIte]
      rw [mul_comm (p ^ b), pow_mul, hcoef i₀ ℓ hℓg, mul_pow]
      ring
    · have h1 : ¬ p ^ k * q F ^ (g - ℓ) = p ^ b * q F ^ g := by
        intro h'
        apply h
        rw [hsplit, ← mul_assoc] at h'
        exact Nat.eq_of_mul_eq_mul_right hpos h'
      simp only [h1, h, ↓reduceIte, mul_zero]
  rw [hinner]
  ring

end KernelRel

end

end Carlitz
