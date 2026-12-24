module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.T11Engine
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.T11Surv
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TopAdditive

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Theorem 1.1 for `α = 1` (R8, [P, §4])

The outer argument: a nonzero polynomial relation among the values `S_1(R_i)` is chosen of
minimal total degree `D`; it gives a `KernelRel` with `P = C P₀`, the top translation index
`a₀`, a residue `b` and a cutoff `g`, and `false_of_engine_T11` gives the contradiction.

The inputs not yet formalized are named propositions (each is a checklist task):
`ColMulBounded` (from E2), `ApproxBounded` (E8), `ErrorBounds` (E4′), `QtotZeroNonzero` (E18),
`ParamGrowth` (R7e), `TopShape` (R5d), `TopResidue` (R5b).
-/

namespace Carlitz

open Polynomial Filter WithZero

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ### Helpers -/

/-- `expDeg` is linear in `g`. -/
theorem expDeg_le_linear (D g cdeg cbN cbQ : ℕ) (hD : 1 ≤ D) :
    expDeg F D g cdeg cbN cbQ ≤
      (2 * D * cbQ + 2 * (2 * D + 1) * (q F - 1)) * g +
        (cdeg + D * cbN + 2 * (2 * D + 1) * (q F - 1) * (D + 1)) := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hlog : Nat.log (q F) (D * q F ^ g) ≤ g + D := by
    have hlt : D * q F ^ g < q F ^ (g + D) := by
      rw [pow_add, mul_comm]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self hq) (pow_pos (by omega) _)
    exact (Nat.log_lt_of_lt_pow (by positivity) hlt).le
  unfold expDeg carryDeg
  have h1 : (2 * D + 1) * (2 * (q F - 1) * (Nat.log (q F) (D * q F ^ g) + 1)) ≤
      (2 * D + 1) * (2 * (q F - 1) * (g + D + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  nlinarith

namespace KernelRel

variable {R : KernelRel F}

/-- `|LowMono D| ≤ D^t`. -/
theorem card_lowMono_le (D : ℕ) : Fintype.card (R.LowMono D) ≤ D ^ R.t := by
  refine (Fintype.card_subtype_le _).trans ?_
  simp

/-- The size of the matrix (4.4). -/
theorem t11Dim_succ_le {D g Ws T : ℕ} (y₀ : R.T11Row (lowWts F D g Ws) D T) :
    R.t11Dim (lowWts F D g Ws) D T + 1 ≤ D * (g + 1) ^ D * D ^ R.t * (T + 1) := by
  rw [← card_t11Row y₀]
  simp only [T11Row, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have h1 : (lowWts F D g Ws).card ≤ D * (g + 1) ^ D :=
    (Finset.card_filter_le _ _).trans (card_wts_le D g)
  have h2 := card_lowMono_le (R := R) D
  calc (lowWts F D g Ws).card * (Fintype.card (R.LowMono D) * (T + 1))
      ≤ D * (g + 1) ^ D * (D ^ R.t * (T + 1)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
    _ = _ := by ring

end KernelRel

/-! ### The inputs, as named propositions -/

variable (F)

/-- From E2: the column multipliers stay bounded. -/
def ColMulBounded : Prop :=
  ∀ (R : KernelRel F) (D g r : ℕ), ∃ C : ℤ, ∀ᶠ n in atTop, w (R.colMul D g n r) ≤ exp C

/-- E8: the approximants and the Frobenius powers of the values stay bounded. -/
def ApproxBounded : Prop :=
  ∀ (R : KernelRel F) (d : ℕ), ∃ Y : ℤ, 0 ≤ Y ∧ ∀ᶠ n in atTop, ∀ r ≤ d, ∀ i,
    w (R.approx r n i) ≤ exp Y ∧ w (R.x i ^ (q F ^ r)) ≤ exp Y

/-- E4′: the early and late error bounds. -/
def ErrorBounds : Prop :=
  ∀ (R : KernelRel F) (d g : ℕ), ∃ c₀ : ℕ,
    (∀ᶠ n in atTop, ∀ r ≤ d, ∀ i,
      w (R.early n g r i) ≤ exp (-(((n + 1 - c₀) * q F ^ (n + 1) : ℕ) : ℤ))) ∧
    ∀ᶠ n in atTop, ∀ r ≤ d, ∀ i,
      w (R.late n g r i) ≤ exp (-(((n + g + 1 - c₀) * q F ^ (n + g + 1) : ℕ) : ℤ))

/-- E18: `Q_0 = ∏_j Q(T_{n+j}) ≠ 0` eventually. -/
def QtotZeroNonzero : Prop :=
  ∀ (R : KernelRel F) (g : ℕ), ∀ᶠ n in atTop, Qtw (Qtot R.Q n g) 0 ≠ 0

/-- R7e: exponential growth beats the matrix size. -/
def ParamGrowth : Prop :=
  ∀ (p f b t D c₀ c₁ : ℕ), 2 ≤ p → q F = p ^ f → ∃ g₀, ∀ g ≥ g₀,
    D * (D * (g + 1) ^ D) * D ^ t * (c₁ * g + c₀ + 1) < p ^ b * q F ^ g

/-- R7f (in `A`-coefficient form): independence of the `x^a` over `A` gives independence of
the `x^a θ^μ` over `F`. -/
def MonoIndep : Prop :=
  ∀ (R : KernelRel F) (D T : ℕ),
    (∀ e : R.LowMono D → A F, ∑ a, polynomialMap (e a) * R.mono a R.x = 0 → ∀ a, e a = 0) →
    LinearIndependent F (fun y : R.LowMono D × Fin (T + 1) =>
      R.mono y.1 R.x * polynomialMap (X ^ (y.2 : ℕ)))

/-- R5d: the top translation coefficient has pure `p`-power monomials. -/
def TopShape : Prop :=
  ∀ (R : KernelRel F) (p : ℕ) [Fact p.Prime] [CharP F p] (P₀ : MvPolynomial (Fin R.t) (A F))
    (fs : Fin R.t → ℕ), R.transCoeff P₀ fs ≠ 0 →
    (∀ f, R.transCoeff P₀ f ≠ 0 → ∑ i, f i ≤ ∑ i, fs i) →
    ∀ m ∈ (R.transCoeff P₀ fs).support, ∃ i k, m = Finsupp.single i (p ^ k)

/-- R5b: a nonzero coefficient in a residue class `b < f`, and `W* = p^b q^g ∈ Γ_g`. -/
def TopResidue : Prop :=
  ∀ (R : KernelRel F) (p f D : ℕ) (P₀ : MvPolynomial (Fin R.t) (A F)) (fs : Fin R.t → ℕ),
    2 ≤ p → q F = p ^ f → P₀.totalDegree ≤ D → R.transCoeff P₀ fs ≠ 0 →
    (∀ m ∈ (R.transCoeff P₀ fs).support, ∃ i k, m = Finsupp.single i (p ^ k)) →
    ∃ b < f, ∃ (i : Fin R.t) (ℓ : ℕ),
      (R.transCoeff P₀ fs).coeff (Finsupp.single i (p ^ b * q F ^ ℓ)) ≠ 0 ∧
        ∀ g > ℓ, p ^ b * q F ^ g ∈ wts F D g

/-- Condition (2) of Theorem 1.1 for `α = 1`, with coefficients in `A` (equivalent to `k`
after clearing denominators): no eventual linear relation among the kernel sequences
`K_r(T_h) R_i^{(r)}(T_h)`. -/
def Cond2 {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F)) : Prop :=
  ∀ (s : Finset (Fin t × ℕ)) (d : Fin t × ℕ → A F),
    (∀ᶠ h in atTop, ∑ x ∈ s, polynomialMap (d x) * kernelSequence (N x.1) Q x.2 h = 0) →
      ∀ x ∈ s, d x = 0

variable {F}

/-- **[P, Theorem 1.1], `α = 1`, reverse implication.** Under condition (2), the values
`S_1(R_i) = kernelValue N_i Q h₀` satisfy no nonzero polynomial relation over `A`. The
remaining inputs are the named propositions above. -/
theorem eq_zero_of_relation_T11 (hCB : ColMulBounded F) (hAB : ApproxBounded F)
    (hEB : ErrorBounds F) (hQZ : QtotZeroNonzero F) (hPG : ParamGrowth F) (hMI : MonoIndep F)
    (hTS : TopShape F) (hTR : TopResidue F)
    {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F)) (h₀ : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (hcond : Cond2 F N Q)
    (P : MvPolynomial (Fin t) (A F))
    (hP : MvPolynomial.eval₂ (polynomialMap (F := F)).toRingHom
      (fun i => kernelValue (N i) Q h₀) P = 0) : P = 0 := by
  classical
  by_contra hP0
  set x : Fin t → KInf F := fun i => kernelValue (N i) Q h₀
  set φ : A F →+* KInf F := (polynomialMap (F := F)).toRingHom
  -- a relation of minimal total degree
  have hex : ∃ D, ∃ P' : MvPolynomial (Fin t) (A F), P' ≠ 0 ∧ MvPolynomial.eval₂ φ x P' = 0 ∧
      P'.totalDegree = D := ⟨_, P, hP0, hP, rfl⟩
  set D := Nat.find hex
  obtain ⟨P₀, hP₀, hrel₀, hdeg₀⟩ := Nat.find_spec hex
  have hmin : ∀ P' : MvPolynomial (Fin t) (A F), P' ≠ 0 → MvPolynomial.eval₂ φ x P' = 0 →
      D ≤ P'.totalDegree := fun P' h1 h2 => Nat.find_min' hex ⟨P', h1, h2, rfl⟩
  -- the relation as a `KernelRel`
  let R : KernelRel F := ⟨t, N, Q, h₀, hQ, Polynomial.C P₀⟩
  have hc0 : R.P.coeff 0 = P₀ := Polynomial.coeff_C_zero
  have hcb : ∀ b, b ≠ 0 → R.P.coeff b = 0 := fun b hb => Polynomial.coeff_C_of_ne_zero hb
  have htw : ∀ (y : Fin t → KInf F) (p' : MvPolynomial (Fin t) (A F)),
      R.evalTw 0 y p' = MvPolynomial.eval₂ φ y p' := by
    intro y p'
    simp only [KernelRel.evalTw]
    congr 1
  have hrel : R.evalTw 0 R.x (R.P.coeff 0) = 0 := by
    rw [hc0, htw]; exact hrel₀
  have hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D := by
    intro b
    by_cases hb : b = 0
    · subst hb; rw [hc0, hdeg₀]
    · rw [hcb b hb]; simp
  set cdeg := P₀.support.sup fun m => (P₀.coeff m).natDegree
  have hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg := by
    intro b m
    by_cases hb : b = 0
    · subst hb
      rw [hc0]
      by_cases hm : m ∈ P₀.support
      · exact Finset.le_sup (f := fun m => (P₀.coeff m).natDegree) hm
      · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
    · rw [hcb b hb]; simp
  set cbN := ∑ i, coeffBound (N i)
  have hcbN : ∀ i, coeffBound (R.N i) ≤ cbN := fun i =>
    Finset.single_le_sum (f := fun i => coeffBound (N i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hφinj : Function.Injective φ := polynomialMap_injective
  -- `D ≥ 1`
  have hD1 : 1 ≤ D := by
    by_contra h0
    have hD0 : P₀.totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD0
    rw [hC, MvPolynomial.eval₂_C] at hrel₀
    have : P₀.coeff 0 = 0 := hφinj (hrel₀.trans (map_zero φ).symm)
    exact hP₀ (by rw [hC, this, map_zero])
  -- independence of the `x^a`, `|a| < D`, over `A` (minimality)
  have hindA : ∀ e : R.LowMono D → A F,
      ∑ a, polynomialMap (e a) * R.mono a R.x = 0 → ∀ a, e a = 0 := by
    intro e he
    let toF : R.LowMono D → (Fin t →₀ ℕ) :=
      fun a => Finsupp.equivFunOnFinite.symm (fun i => (a.1 i : ℕ))
    have hinj : Function.Injective toF := by
      intro a a' h
      apply Subtype.ext
      funext i
      have := congrArg (fun m : Fin t →₀ ℕ => m i) h
      simp only [toF, Finsupp.coe_equivFunOnFinite_symm] at this
      exact Fin.ext this
    let Pe : MvPolynomial (Fin t) (A F) := ∑ a, MvPolynomial.monomial (toF a) (e a)
    have hev : MvPolynomial.eval₂ φ x Pe = 0 := by
      rw [← he]
      simp only [Pe, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    have hdeg : Pe.totalDegree < D := by
      refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)]
      intro a _
      refine lt_of_le_of_lt (MvPolynomial.totalDegree_monomial_le _ _) ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact a.2
    have hPe : Pe = 0 := by
      by_contra h
      exact absurd (hmin Pe h hev) (not_le.mpr hdeg)
    intro a
    have hco := congrArg (fun q : MvPolynomial (Fin t) (A F) => q.coeff (toF a)) hPe
    simp only [Pe, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hco
    rw [Finset.sum_eq_single a] at hco
    · simpa using hco
    · intro a' _ ha'
      simp [hinj.ne ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  -- a nonzero translation coefficient exists
  have hexF : ∃ f, R.transCoeff P₀ f ≠ 0 := by
    by_contra hall
    push Not at hall
    have h := R.aeval_add_sub_trans (S := MvPolynomial (Fin t) (A F)) 0
      (fun i => MvPolynomial.X i) P₀
    simp only [hall, map_zero, mul_zero, Finset.sum_const_zero] at h
    have hX : (fun i => (0 : Fin t → MvPolynomial (Fin t) (A F)) i + MvPolynomial.X i) =
        MvPolynomial.X := by funext i; simp
    rw [hX, MvPolynomial.aeval_X_left_apply, MvPolynomial.aeval_zero, sub_eq_zero] at h
    have h0 : P₀.totalDegree = 0 := by
      rw [h]; exact MvPolynomial.totalDegree_C _
    omega
  -- the top index `a₀`
  set S := (R.transIdx P₀).filter (fun f => R.transCoeff P₀ f ≠ 0)
  obtain ⟨f₁, hf₁⟩ := hexF
  have hS : S.Nonempty := ⟨f₁, Finset.mem_filter.mpr ⟨R.mem_transIdx_of_ne_zero hf₁, hf₁⟩⟩
  obtain ⟨fs, hfsS, hfsmax⟩ := S.exists_max_image (fun f => ∑ i, f i) hS
  have hne : R.transCoeff P₀ fs ≠ 0 := (Finset.mem_filter.mp hfsS).2
  have hmax : ∀ f, R.transCoeff P₀ f ≠ 0 → ∑ i, f i ≤ ∑ i, fs i := fun f hf =>
    hfsmax f (Finset.mem_filter.mpr ⟨R.mem_transIdx_of_ne_zero hf, hf⟩)
  have hlt : ∑ i, fs i < D := by
    have := R.sum_lt_of_transCoeff_ne_zero P₀ fs hne
    rw [hdeg₀] at this
    exact this
  let a₀ : R.LowMono D := ⟨fun i => ⟨fs i, lt_of_le_of_lt
    (Finset.single_le_sum (fun j _ => Nat.zero_le (fs j)) (Finset.mem_univ i)) hlt⟩, hlt⟩
  -- the characteristic
  obtain ⟨p, hchar⟩ := CharP.exists F
  obtain ⟨fN, hpprime, hcard⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hpprime⟩
  have hq : q F = p ^ (fN : ℕ) := hcard
  have hp2 : 2 ≤ p := hpprime.two_le
  -- shape and residue (R5d, R5b)
  have hshape := hTS R p P₀ fs hne hmax
  obtain ⟨b, hbf, i₁, ℓ, hcoef, hwts⟩ := hTR R p fN D P₀ fs hp2 hq hdeg₀.le hne hshape
  -- the parameters
  set c₁ := 2 * D * coeffBound Q + 2 * (2 * D + 1) * (q F - 1)
  set c₀ := cdeg + D * cbN + 2 * (2 * D + 1) * (q F - 1) * (D + 1)
  obtain ⟨g₀, hg₀⟩ := hPG p fN b t D c₀ c₁ hp2 hq
  set g := max g₀ (ℓ + 1)
  set Ws := p ^ b * q F ^ g
  set T := expDeg F D g cdeg cbN (coeffBound R.Q)
  have hTlin : T ≤ c₁ * g + c₀ := expDeg_le_linear D g cdeg cbN (coeffBound Q) hD1
  have hWs : Ws ∈ wts F D g := hwts g (by omega)
  have hWsq : Ws < q F ^ (g + 1) := by
    rw [pow_succ, mul_comm (q F ^ g)]
    refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos Fintype.card_pos _)
    rw [hq]
    exact Nat.pow_lt_pow_right hp2 hbf
  have hWsΓ : Ws ∈ KernelRel.lowWts F D g Ws := by simp [KernelRel.lowWts, hWs]
  let y₀ : R.T11Row (KernelRel.lowWts F D g Ws) D T := (⟨Ws, hWsΓ⟩, a₀, 0)
  have hbig : D * (R.t11Dim (KernelRel.lowWts F D g Ws) D T + 1) < Ws := by
    have h1 := KernelRel.t11Dim_succ_le y₀
    have h2 := hg₀ g (le_max_left _ _)
    calc D * (R.t11Dim (KernelRel.lowWts F D g Ws) D T + 1)
        ≤ D * (D * (g + 1) ^ D * D ^ R.t * (T + 1)) := Nat.mul_le_mul_left _ h1
      _ ≤ D * (D * (g + 1) ^ D) * D ^ t * (c₁ * g + c₀ + 1) := by
          have : T + 1 ≤ c₁ * g + c₀ + 1 := by omega
          calc D * (D * (g + 1) ^ D * D ^ R.t * (T + 1))
              = D * (D * (g + 1) ^ D) * D ^ t * (T + 1) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ this
      _ < Ws := h2
  -- independence (R7f)
  have hmon := hMI R D T hindA
  -- the coefficient (4.3) survives (R5c)
  have hcond' : ∀ d : Fin R.t × Fin g → A F, (∀ᶠ h in atTop, ∑ x, polynomialMap (d x) *
      kernelSequence (R.N x.1) R.Q x.2 h = 0) → ∀ x, d x = 0 := by
    intro d hd x'
    let e : Fin t × Fin g → Fin t × ℕ := fun x => (x.1, (x.2 : ℕ))
    have he : Function.Injective e := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      simp only [e, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)
    let d' : Fin t × ℕ → A F := fun y => if h : y.2 < g then d (y.1, ⟨y.2, h⟩) else 0
    have hd' : ∀ x : Fin t × Fin g, d' (e x) = d x := by
      rintro ⟨i, j⟩
      simp [d', e, j.isLt]
    have := hcond (Finset.univ.image e) d' (by
      filter_upwards [hd] with h hh
      rw [Finset.sum_image (fun a _ b _ hab => he hab)]
      simpa only [hd'] using hh) (e x') (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rwa [hd'] at this
  have hsurv : ∃ᶠ n in atTop, R.t11G (R.P.coeff 0) n g 0 a₀ Ws ≠ 0 := by
    rw [hc0]
    exact R.frequently_t11G_ne_zero p P₀ g b a₀ hshape ⟨(i₁, ⟨ℓ, by omega⟩), hcoef⟩ hcond'
  -- the analytic inputs and the engine
  obtain ⟨Y, hY, hXb⟩ := hAB R (R.t11Dim (KernelRel.lowWts F D g Ws) D T)
  obtain ⟨c₀', hE, hL⟩ := hEB R (R.t11Dim (KernelRel.lowWts F D g Ws) D T) g
  exact KernelRel.false_of_engine_T11 hrel hPdeg hcdeg hcbN le_rfl hWs hWsq hbig hmon hsurv
    (hQZ R g) (fun r => hCB R D g r) hY hXb hE hL

end

end Carlitz
