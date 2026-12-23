module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Tactic.LinearCombination

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-!
# Hilbert polynomial of a homogeneous quotient (VD-HS1)

For a homogeneous ideal `I` of `k[x_1..x_n]` (standard grading), the function
`d ↦ dim_k (k[x]/I)_d` is eventually a polynomial (`hs1_exists`, Hilbert's theorem).

Route (colon-ideal induction, Hilbert series form). Write `h_I(d) = dim (A/I)_d` and
`H_I = ∑ h_I(d) t^d ∈ ℚ⟦t⟧`. For a variable `x = x_j` put `K = I : x` and `J = I + (x)`.
The exact sequence `0 → (A/K)_{d-1} →·x (A/I)_d → (A/J)_d → 0` gives
`H_I = t H_K + H_J` (no regularity needed). We prove by well-founded induction on `I`
(`WellFoundedGT` on Noetherian ideals) that `H_I (1 - t)^{c(I)}` is a polynomial, where
`c(I)` is the number of variables `x_j` not in `I`. The case `K = I` gives
`(1 - t) H_I = H_J` and the case `K ≠ I` uses the induction hypothesis for `K`. When
`c(I) = 0`, `I` contains all variables and `H_I` is constant. Mathlib's
`Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval` then gives the eventual polynomial.

Dimension identities are proved on subspaces of `A`: `h_I(d) + dim (I ∩ A_d) = dim A_d`,
and `dim (J ∩ A_{d+1}) + dim (K ∩ A_d) = dim (I ∩ A_{d+1}) + dim A_d`.
-/

namespace DenisAxSchanuel.Var

open MvPolynomial Filter

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type*} [Field k]

/-- The degree-`d` piece of `k[x_1..x_n]` for the standard grading. -/
abbrev hsG (k : Type*) [Field k] (n : ℕ) : ℕ → Submodule k (MvPolynomial (Fin n) k) :=
  MvPolynomial.homogeneousSubmodule (Fin n) k

instance hs1_fin {n : ℕ} (d : ℕ) : FiniteDimensional k (hsG k n d) :=
  (Submodule.fg_iff_finiteDimensional _).1 (MvPolynomial.homogeneousSubmodule_fg (Fin n) k d)

/-- The Hilbert function `dim_k (k[x]/I)_d`. -/
noncomputable def hs1_h {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (d : ℕ) : ℕ :=
  Module.finrank k ((hsG k n d).map (Ideal.Quotient.mkₐ k I).toLinearMap)

/-- Rank-nullity for the degree-`d` piece: `h_I(d) + dim (I ∩ A_d) = dim A_d`. -/
theorem hs1_rank {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (d : ℕ) :
    hs1_h I d + Module.finrank k ((I.restrictScalars k ⊓ hsG k n d : Submodule k _)) =
      Module.finrank k (hsG k n d) := by
  unfold hs1_h
  set V := hsG k n d with hV
  set W : Submodule k (MvPolynomial (Fin n) k) := I.restrictScalars k ⊓ V with hW
  let g : V →ₗ[k] MvPolynomial (Fin n) k ⧸ I := (Ideal.Quotient.mkₐ k I).toLinearMap.comp V.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have hr : LinearMap.range g = V.map (Ideal.Quotient.mkₐ k I).toLinearMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker (Ideal.Quotient.mkₐ k I).toLinearMap = I.restrictScalars k := by
    ext a
    simp [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hk : LinearMap.ker g = W.comap V.subtype := by
    simp only [g]
    rw [LinearMap.ker_comp, hker]
    ext v
    simp [W]
  have hW' : Module.finrank k (LinearMap.ker g) = Module.finrank k W := by
    rw [hk]
    exact (Submodule.comapSubtypeEquivOfLe (inf_le_right : W ≤ V)).finrank_eq
  rw [hr, hW'] at h1
  exact h1


theorem hs1_decompose_add {n : ℕ} (u v : MvPolynomial (Fin n) k) (m : ℕ) :
    (DirectSum.decompose (hsG k n) (u + v) m : MvPolynomial (Fin n) k) =
      (DirectSum.decompose (hsG k n) u m : MvPolynomial (Fin n) k) +
        (DirectSum.decompose (hsG k n) v m : MvPolynomial (Fin n) k) := by
  simp [DirectSum.decompose_add]

/-- The colon ideal `I : x` for a variable `x = X j`. -/
noncomputable abbrev hsColon {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (j : Fin n) :
    Ideal (MvPolynomial (Fin n) k) :=
  Submodule.comap (LinearMap.mulLeft (MvPolynomial (Fin n) k) (X j)) I

/-- Membership in the colon ideal. -/
theorem hs1_mem_colon {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (j : Fin n) (a : MvPolynomial (Fin n) k) :
    a ∈ hsColon I j ↔ X j * a ∈ I := Iff.rfl

/-- Homogeneity of `X j * ·` on homogeneous elements: the decomposition of `x * b`. -/
theorem hs1_decompose_mul_X {n : ℕ} (j : Fin n) (b : MvPolynomial (Fin n) k) (m : ℕ) :
    (DirectSum.decompose (hsG k n) (X j * b) (m + 1) : MvPolynomial (Fin n) k) =
      X j * (DirectSum.decompose (hsG k n) b m : MvPolynomial (Fin n) k) := by
  have hx : (X j : MvPolynomial (Fin n) k) ∈ hsG k n 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X k j)
  have := DirectSum.coe_decompose_mul_of_left_mem_of_le (hsG k n) hx (b := b) (n := m + 1)
    (Nat.le_add_left 1 m)
  simpa using this

/-- Colon ideals of homogeneous ideals are homogeneous. -/
theorem hs1_colon_hom {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I.IsHomogeneous (hsG k n)) (j : Fin n) : (hsColon I j).IsHomogeneous (hsG k n) := by
  intro m r hr
  rw [hs1_mem_colon] at hr
  rw [hs1_mem_colon, ← hs1_decompose_mul_X]
  exact hI (i := m + 1) hr

/-- `I + (x)` is homogeneous when `I` is and `x` is a variable. -/
theorem hs1_sup_hom {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I.IsHomogeneous (hsG k n)) (j : Fin n) :
    (I ⊔ Ideal.span {X j}).IsHomogeneous (hsG k n) := by
  refine Ideal.IsHomogeneous.sup hI (Ideal.homogeneous_span _ _ ?_)
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨1, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X k j)⟩

/-- Degree-`0` part: `(I + (x)) ∩ A_0 = I ∩ A_0`. -/
theorem hs1_deg0 {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I.IsHomogeneous (hsG k n)) (j : Fin n) :
    I.restrictScalars k ⊓ hsG k n 0 = (I ⊔ Ideal.span {X j}).restrictScalars k ⊓ hsG k n 0 := by
  ext p
  constructor
  · rintro ⟨hp, h0⟩
    exact ⟨Submodule.mem_sup_left hp, h0⟩
  · rintro ⟨hpJ, h0⟩
    have hpJ' : p ∈ I ⊔ Ideal.span {X j} := hpJ
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hpJ'
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hmul : (DirectSum.decompose (hsG k n) (a * X j) 0 : MvPolynomial (Fin n) k) = 0 := by
      have hx : (X j : MvPolynomial (Fin n) k) ∈ hsG k n 1 :=
        (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X k j)
      rw [mul_comm]
      exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le (hsG k n) hx (b := a) (n := 0)
        (by omega)
    have key : y + a * X j = (DirectSum.decompose (hsG k n) y 0 : MvPolynomial (Fin n) k) := by
      conv_lhs => rw [← DirectSum.decompose_of_mem_same (hsG k n) h0]
      rw [hs1_decompose_add, hmul, add_zero]
    refine Submodule.mem_inf.2 ⟨?_, h0⟩
    show _ ∈ I
    rw [key]
    exact hI (i := 0) hy

/-- Multiplication by a nonzero element is injective, so it preserves dimensions of subspaces. -/
theorem hs1_finrank_map_mul {n : ℕ} (j : Fin n) (S : Submodule k (MvPolynomial (Fin n) k)) :
    Module.finrank k (S.map (LinearMap.mulLeft k (X j))) = Module.finrank k S := by
  have hinj : Function.Injective (LinearMap.mulLeft k (X j : MvPolynomial (Fin n) k)) := fun a b h =>
    mul_right_injective₀ (MvPolynomial.X_ne_zero j) h
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj S)).symm

/-- The exact-sequence dimension identity in degree `d + 1`:
`dim (J ∩ A_{d+1}) + dim (K ∩ A_d) = dim (I ∩ A_{d+1}) + dim A_d` for `J = I + (x)`,
`K = I : x`, `x = X j`, `I` homogeneous. -/
theorem hs1_key {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (hI : I.IsHomogeneous (hsG k n))
    (j : Fin n) (d : ℕ) :
    Module.finrank k ((I ⊔ Ideal.span {X j}).restrictScalars k ⊓ hsG k n (d + 1) : Submodule k _) +
      Module.finrank k ((hsColon I j).restrictScalars k ⊓ hsG k n d : Submodule k _) =
    Module.finrank k (I.restrictScalars k ⊓ hsG k n (d + 1) : Submodule k _) +
      Module.finrank k (hsG k n d) := by
  have hx : (X j : MvPolynomial (Fin n) k) ∈ hsG k n 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X k j)
  have hxJ : (X j : MvPolynomial (Fin n) k) ∈ I ⊔ Ideal.span {X j} :=
    Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hMle : (hsG k n d).map (LinearMap.mulLeft k (X j)) ≤ hsG k n (d + 1) := by
    rintro _ ⟨a, ha, rfl⟩
    show X j * a ∈ hsG k n (d + 1)
    rw [add_comm]
    exact SetLike.mul_mem_graded hx ha
  have hQ : (I ⊔ Ideal.span {X j}).restrictScalars k ⊓ hsG k n (d + 1) =
      (I.restrictScalars k ⊓ hsG k n (d + 1)) ⊔ (hsG k n d).map (LinearMap.mulLeft k (X j)) := by
    apply le_antisymm
    · rintro p ⟨hpJ, hpV⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (show _ ∈ I ⊔ Ideal.span {X j} from hpJ)
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hz
      have key : y + a * X j = (DirectSum.decompose (hsG k n) y (d + 1) : MvPolynomial (Fin n) k) +
          X j * (DirectSum.decompose (hsG k n) a d : MvPolynomial (Fin n) k) := by
        conv_lhs => rw [← DirectSum.decompose_of_mem_same (hsG k n) hpV]
        rw [hs1_decompose_add, mul_comm a (X j), hs1_decompose_mul_X]
      rw [key]
      refine Submodule.add_mem_sup ⟨hI (i := d + 1) hy, SetLike.coe_mem _⟩ ⟨_, SetLike.coe_mem _, rfl⟩
    · apply sup_le
      · intro p hp
        exact ⟨Submodule.mem_sup_left hp.1, hp.2⟩
      · rintro _ ⟨a, ha, rfl⟩
        refine ⟨?_, hMle ⟨a, ha, rfl⟩⟩
        show X j * a ∈ I ⊔ Ideal.span {X j}
        rw [mul_comm]
        exact (I ⊔ Ideal.span {X j}).mul_mem_left a hxJ
  have hPM : (I.restrictScalars k ⊓ hsG k n (d + 1)) ⊓
      (hsG k n d).map (LinearMap.mulLeft k (X j)) =
      ((hsColon I j).restrictScalars k ⊓ hsG k n d).map (LinearMap.mulLeft k (X j)) := by
    ext p
    constructor
    · rintro ⟨⟨hpI, _⟩, a, ha, hap⟩
      subst hap
      exact ⟨a, ⟨hpI, ha⟩, rfl⟩
    · rintro ⟨a, ⟨haK, ha⟩, rfl⟩
      exact ⟨⟨haK, hMle ⟨a, ha, rfl⟩⟩, ⟨a, ha, rfl⟩⟩
  have : FiniteDimensional k (I.restrictScalars k ⊓ hsG k n (d + 1) : Submodule k _) :=
    Submodule.finiteDimensional_of_le (inf_le_right : _ ≤ hsG k n (d + 1))
  have : FiniteDimensional k ((hsG k n d).map (LinearMap.mulLeft k (X j))) :=
    Submodule.finiteDimensional_of_le hMle
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (I.restrictScalars k ⊓ hsG k n (d + 1))
    ((hsG k n d).map (LinearMap.mulLeft k (X j)))
  rw [← hQ, hPM, hs1_finrank_map_mul, hs1_finrank_map_mul] at h1
  omega

/-- `h_{I}(d+1) = h_{I : x}(d) + h_{I + (x)}(d+1)` for `x = X j`, `I` homogeneous. -/
theorem hs1_h_succ {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (hI : I.IsHomogeneous (hsG k n))
    (j : Fin n) (d : ℕ) :
    hs1_h I (d + 1) = hs1_h (hsColon I j) d + hs1_h (I ⊔ Ideal.span {X j}) (d + 1) := by
  have h1 := hs1_rank I (d + 1)
  have h2 := hs1_rank (hsColon I j) d
  have h3 := hs1_rank (I ⊔ Ideal.span {X j}) (d + 1)
  have h4 := hs1_key I hI j d
  omega

/-- `h_I(0) = h_{I + (x)}(0)` for `x = X j`, `I` homogeneous. -/
theorem hs1_h_zero {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (hI : I.IsHomogeneous (hsG k n))
    (j : Fin n) : hs1_h I 0 = hs1_h (I ⊔ Ideal.span {X j}) 0 := by
  have h1 := hs1_rank I 0
  have h2 := hs1_rank (I ⊔ Ideal.span {X j}) 0
  rw [hs1_deg0 I hI j] at h1
  omega

/-- The Hilbert series `∑ h_I(d) t^d` in `ℚ⟦t⟧`. -/
noncomputable def hs1_ser {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) : PowerSeries ℚ :=
  PowerSeries.mk fun d => (hs1_h I d : ℚ)

/-- The Hilbert series identity `H_I = t H_{I:x} + H_{I+(x)}`. -/
theorem hs1_ser_series {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (hI : I.IsHomogeneous (hsG k n))
    (j : Fin n) :
    hs1_ser I = PowerSeries.X * hs1_ser (hsColon I j) + hs1_ser (I ⊔ Ideal.span {X j}) := by
  ext d
  rcases d with _ | d
  · rw [map_add, PowerSeries.coeff_zero_X_mul, zero_add]
    simp only [hs1_ser, PowerSeries.coeff_mk]
    rw [hs1_h_zero I hI j]
  · rw [map_add, PowerSeries.coeff_succ_X_mul]
    simp only [hs1_ser, PowerSeries.coeff_mk]
    rw [hs1_h_succ I hI j d]
    push_cast
    ring

/-- `F (1 - t)^m` is a polynomial (as a power series). -/
def hs1_Good (F : PowerSeries ℚ) (m : ℕ) : Prop :=
  ∃ p : Polynomial ℚ, F * (1 - PowerSeries.X) ^ m = (p : PowerSeries ℚ)

theorem hs1_good_mono {F : PowerSeries ℚ} {m m' : ℕ} (h : hs1_Good F m) (hmm : m ≤ m') :
    hs1_Good F m' := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hmm
  refine ⟨p * (1 - Polynomial.X) ^ e, ?_⟩
  rw [pow_add, ← mul_assoc, hp]
  push_cast
  ring

/-- The number of variables `x_j` not lying in `I`. -/
noncomputable def hs1_c {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) : ℕ :=
  Set.ncard {j : Fin n | (X j : MvPolynomial (Fin n) k) ∉ I}

/-- Base case: if all variables lie in `I`, then `H_I` is constant. -/
theorem hs1_base {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k))
    (hc : hs1_c I = 0) : hs1_Good (hs1_ser I) 0 := by
  have hall : ∀ j, (X j : MvPolynomial (Fin n) k) ∈ I := by
    intro j
    by_contra hj
    have hmem : j ∈ {j : Fin n | (X j : MvPolynomial (Fin n) k) ∉ I} := hj
    have hpos : 0 < hs1_c I := (Set.ncard_pos (Set.toFinite _)).2 ⟨j, hmem⟩
    omega
  have hdeg : ∀ d, 1 ≤ d → hs1_h I d = 0 := by
    intro d hd
    have hle : hsG k n d ≤ I.restrictScalars k := by
      intro p hp
      have hspan : p ∈ Ideal.span (X '' (Set.univ : Set (Fin n)) : Set (MvPolynomial (Fin n) k)) := by
        rw [MvPolynomial.mem_ideal_span_X_image]
        intro m hm
        by_contra hcon
        push_neg at hcon
        have hdegm := ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hp).degree_eq_sum_deg_support hm
        rw [Finset.sum_eq_zero (fun i hi => hcon i (Set.mem_univ _))] at hdegm
        omega
      have hsub : Ideal.span (X '' (Set.univ : Set (Fin n)) : Set (MvPolynomial (Fin n) k)) ≤ I := by
        rw [Ideal.span_le]
        rintro _ ⟨i, -, rfl⟩
        exact hall i
      exact hsub hspan
    have h1 := hs1_rank I d
    rw [inf_eq_right.2 hle] at h1
    omega
  refine ⟨Polynomial.C (hs1_h I 0 : ℚ), ?_⟩
  rw [pow_zero, mul_one]
  ext d
  rcases d with _ | d
  · simp [hs1_ser]
  · simp [hs1_ser, hdeg (d + 1) (by omega)]

/-- Induction on the ideal (WellFoundedGT on Noetherian ideals): `H_I (1 - t)^{c(I)}` is a
polynomial for every homogeneous `I`. -/
theorem hs1_main {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) :
    I.IsHomogeneous (hsG k n) → hs1_Good (hs1_ser I) (hs1_c I) := by
  refine WellFoundedGT.induction (motive := fun I : Ideal (MvPolynomial (Fin n) k) =>
    I.IsHomogeneous (hsG k n) → hs1_Good (hs1_ser I) (hs1_c I)) I ?_
  intro I ih hI
  by_cases hc : hs1_c I = 0
  · rw [hc]
    exact hs1_base I hc
  obtain ⟨j, hj⟩ : ∃ j, (X j : MvPolynomial (Fin n) k) ∉ I := by
    by_contra hcon
    push_neg at hcon
    apply hc
    have hempty : {j : Fin n | (X j : MvPolynomial (Fin n) k) ∉ I} = ∅ := by
      ext j
      simp [hcon j]
    simp [hs1_c, hempty]
  have hxJ : (X j : MvPolynomial (Fin n) k) ∈ I ⊔ Ideal.span {X j} :=
    Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hIJ : I ≤ I ⊔ Ideal.span {X j} := le_sup_left
  have hIK : I ≤ hsColon I j := fun a ha => I.mul_mem_left (X j) ha
  have hcJ : hs1_c (I ⊔ Ideal.span {X j}) < hs1_c I := by
    unfold hs1_c
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine ⟨fun i hi hiI => hi (hIJ hiI), fun hsub => ?_⟩
    have hjJ := hsub (show j ∈ {j : Fin n | (X j : MvPolynomial (Fin n) k) ∉ I} from hj)
    exact hjJ hxJ
  have hcK : hs1_c (hsColon I j) ≤ hs1_c I := by
    unfold hs1_c
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro i hi hiI
    exact hi (hIK hiI)
  have hIJgt : I < I ⊔ Ideal.span {X j} := by
    refine lt_of_le_of_ne hIJ (fun h => hj ?_)
    rw [h]
    exact hxJ
  have hJhom := hs1_sup_hom I hI j
  have hKhom := hs1_colon_hom I hI j
  have hJgood := ih _ hIJgt hJhom
  have hser := hs1_ser_series I hI j
  by_cases hKI : hsColon I j = I
  · have hserI : hs1_ser I * (1 - PowerSeries.X) = hs1_ser (I ⊔ Ideal.span {X j}) := by
      have hK' : hs1_ser (hsColon I j) = hs1_ser I := by rw [hKI]
      rw [hK'] at hser
      linear_combination hser
    obtain ⟨m, hm⟩ : ∃ m, hs1_c I = m + 1 := ⟨hs1_c I - 1, by omega⟩
    obtain ⟨pJ, hpJ⟩ := hs1_good_mono hJgood (show hs1_c (I ⊔ Ideal.span {X j}) ≤ m by omega)
    refine ⟨pJ, ?_⟩
    rw [hm, pow_succ]
    calc hs1_ser I * ((1 - PowerSeries.X) ^ m * (1 - PowerSeries.X))
        = (hs1_ser I * (1 - PowerSeries.X)) * (1 - PowerSeries.X) ^ m := by ring
      _ = hs1_ser (I ⊔ Ideal.span {X j}) * (1 - PowerSeries.X) ^ m := by rw [hserI]
      _ = (pJ : PowerSeries ℚ) := hpJ
  · have hIKgt : I < hsColon I j := lt_of_le_of_ne hIK (fun h => hKI h.symm)
    have hKgood := ih _ hIKgt hKhom
    obtain ⟨pK, hpK⟩ := hs1_good_mono hKgood hcK
    obtain ⟨pJ, hpJ⟩ := hs1_good_mono hJgood (show hs1_c (I ⊔ Ideal.span {X j}) ≤ hs1_c I by omega)
    refine ⟨Polynomial.X * pK + pJ, ?_⟩
    rw [hser]
    push_cast
    linear_combination PowerSeries.X * hpK + hpJ

/-- VD-HS1 (general form): for a homogeneous ideal `I` of `k[x_1..x_n]`, `dim (k[x]/I)_d` is
eventually a polynomial with rational coefficients. -/
theorem hs1_exists {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) k)) :
    ∃ P : Polynomial ℚ, ∀ᶠ d in Filter.atTop,
      ((Module.finrank k ((MvPolynomial.homogeneousSubmodule (Fin n) k d).map
        (Ideal.Quotient.mkₐ k I).toLinearMap) : ℕ) : ℚ) = P.eval (d : ℚ) := by
  obtain ⟨p, hp⟩ := hs1_main I hI
  have hval : (1 - PowerSeries.X : PowerSeries ℚ) ^ hs1_c I *
      (PowerSeries.invOneSubPow ℚ (hs1_c I) : PowerSeries ℚ) = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow ℚ (hs1_c I)).inv_val
  have hF : hs1_ser I = (p : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (hs1_c I) : PowerSeries ℚ) := by
    calc hs1_ser I = hs1_ser I * ((1 - PowerSeries.X) ^ hs1_c I *
          (PowerSeries.invOneSubPow ℚ (hs1_c I) : PowerSeries ℚ)) := by rw [hval, mul_one]
      _ = (hs1_ser I * (1 - PowerSeries.X) ^ hs1_c I) *
          (PowerSeries.invOneSubPow ℚ (hs1_c I) : PowerSeries ℚ) := by ring
      _ = _ := by rw [hp]
  refine ⟨Polynomial.hilbertPoly p (hs1_c I), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨p.natDegree + 1, fun d hd => ?_⟩
  have h1 := Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval (F := ℚ) (p := p)
    (d := hs1_c I) (n := d) (by omega)
  rw [← h1, ← hF, hs1_ser, PowerSeries.coeff_mk]
  rfl

end DenisAxSchanuel.Var
