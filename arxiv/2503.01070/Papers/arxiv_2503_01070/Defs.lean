module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara,
   Jean-Christophe Pesquet, "An adaptive forward-backward-forward splitting algorithm for
   solving pseudo-monotone inclusions", arXiv:2503.01070 (v1), https://arxiv.org/abs/2503.01070v1,
   DOI: https://doi.org/10.1287/moor.2025.0931. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import PaperLib.Optimization.MonotoneOperator.PseudoMonotone

/-!
# Adaptive Forward-Backward-Forward Splitting: Assumptions and Algorithm Operators

Foundational three-operator splitting model, Section 2 background bridges, Section 3 standing
regularity and resolvent-projection growth assumptions (`Assumption 1`), and Section 4.1 adaptive
forward-backward-forward (AFBF) single-step, trajectory, and state-dependent stepsize recursion
operators for finding a zero of a pseudo-monotone sum $0 \in A(\bar{z}) + B(\bar{z}) + C(\bar{z})$
(`arXiv:2503.01070v1`), proved under standard Lean axioms.

## Main declarations

- **Section 2 background bridges**: `abs_sub_sub_inner_le_of_hasHolderGradOn_univ`.
- **Three-operator sum**: `threeOpSum`, `threeOpSum_eq_opAdd_right`,
  `threeOpSum_eq_opAdd_ofFun_add`, `mem_threeOpSum_iff`, `mem_threeOpSum_iff_sub_mem`,
  `mem_zeroSet_threeOpSum_iff`, `effectiveDomain_threeOpSum`,
  `zeroSet_threeOpSum_subset_effectiveDomain`, `isSetMonotone_threeOpSum`,
  `isSetPseudoMonotone_threeOpSum_of_isSetMonotone`,
  `isSetPseudoMonotone_threeOpSum_convexNormalCone`.
- **Resolvent-projection growth & generalized Lipschitz regularity**: `HasResolventProjGrowth`,
  `HasResolventProjGrowth.mono`, `HasResolventProjGrowth.norm_sub_resolvent_le_of_mem`,
  `hasResolventProjGrowth_iff_forall_mem`, `effectiveDomain_convexNormalCone`,
  `hasResolventProjGrowth_convexNormalCone`, `afbfDirBound`, `continuousOn_afbfDirBound`,
  `IsGeneralizedLipschitzOn`, `isGeneralizedLipschitzOn_of_holder`,
  `isGeneralizedLipschitzOn_of_lipschitz`, `IsMultiTermLipschitzOn`,
  `IsGeneralizedLipschitzOn.toMultiTerm`, `IsAFBFBaseSplitting`, `IsAFBFStandingSplitting`.
- **AFBF step operators, trajectories, and adaptive stepsize recursion**: `afbfForward`,
  `afbfBackward`, `afbfExtragrad`, `afbfShadow`, `afbfStep`, `afbfResidual`, `afbfResidual_eq_alt`,
  `afbfIter`, `afbfZSeq`, `afbfPSeq`, `afbfQSeq`, `afbfHatSeq`, `afbfResidualSeq`,
  `afbfAdaptivePair`, `afbfAdaptiveGamma`, `afbfAdaptiveGamma_eq_stepGamma`,
  `existsUnique_afbfAdaptiveGamma`.

## Source correspondence

Anchored to `MOR_feb25_vers1.tex` (`arXiv:2503.01070v1`):
- Section 1, Eq. (1) (lines 145–158): `threeOpSum` and zero-set / domain API.
- Section 2, Eq. (3)–Definition 4 (lines 214–302): canonical bridges to
  `TauCeti.subdifferential`, `MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone`,
  `Optimization.HasHolderGradOn`, `abs_sub_sub_inner_le_of_hasHolderGradOn_univ`,
  `MonotoneOperator.IsPseudoConvexWithGradOn`, `MonotoneOperator.IsSetPseudoMonotone`, and
  `MonotoneOperator.resolvent`.
- Section 3, Assumption 1, Eq. (8) (lines 306–348): `HasResolventProjGrowth`, `afbfDirBound`,
  `IsGeneralizedLipschitzOn`, `IsMultiTermLipschitzOn`, `IsAFBFBaseSplitting`,
  `IsAFBFStandingSplitting`.
- Subsection 4.1 (Steps 2(a)–2(f)), Eq. (45) (lines 882–926, 1082–1086):
  `afbfForward`, `afbfBackward`, `afbfExtragrad`, `afbfShadow`, `afbfStep`, `afbfResidual`,
  `afbfResidual_eq_alt`, `afbfIter`, `afbfZSeq`, `afbfPSeq`, `afbfQSeq`, `afbfHatSeq`,
  `afbfResidualSeq`, `afbfAdaptivePair`, `afbfAdaptiveGamma`, `existsUnique_afbfAdaptiveGamma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_01070

open Filter Finset MonotoneOperator Optimization Set Topology
open scoped InnerProductSpace NNReal

/-! ### Section 2 Background Bridge: Global Hölder-Gradient Descent Sandwich -/

section BackgroundBridges
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Global two-sided $(\nu, L_g)$-Hölder gradient Taylor bound on a real inner product space:
if $(g, \nabla g)$ has $(\nu, L_g)$-Hölder continuous gradient on `Set.univ`, then
$|g(w) - g(x) - \langle \nabla g(x), w - x \rangle| \le \frac{L_g}{1 + \nu} \|w - x\|^{1 + \nu}$
for all $x, w \in H$. -/
theorem abs_sub_sub_inner_le_of_hasHolderGradOn_univ {ν Lg : ℝ} {g : H → ℝ} {gradG : H → H}
    (hg : HasHolderGradOn ν Lg g gradG Set.univ) (x w : H) :
    |g w - g x - ⟪gradG x, w - x⟫_ℝ| ≤ (Lg / (1 + ν)) * ‖w - x‖ ^ (1 + ν) := by
  rw [norm_sub_rev]
  exact hg.abs_sub_sub_inner_le convex_univ (Set.mem_univ x) (Set.mem_univ w)

end BackgroundBridges

/-! ### Three-Operator Sum -/

section ThreeOperatorSum
variable {α β : Type*}

/-- Pointwise sum $A + B + C$ of single-valued $A, B : \alpha \to \beta$ and set-valued
$C : \alpha \to \mathcal{P}(\beta)$, defined as `((ofFun A) + (ofFun B)) + C`. -/
def threeOpSum [Add β] (A B : α → β) (C : α → Set β) : α → Set β :=
  opAdd (opAdd (ofFun A) (ofFun B)) C

/-- Definitional unfolding of `threeOpSum`. -/
theorem threeOpSum_def [Add β] (A B : α → β) (C : α → Set β) :
    threeOpSum A B C = opAdd (opAdd (ofFun A) (ofFun B)) C := by rfl

/-- Right-associated decomposition `threeOpSum A B C = opAdd (ofFun A) (opAdd (ofFun B) C)`. -/
theorem threeOpSum_eq_opAdd_right [AddSemigroup β] (A B : α → β) (C : α → Set β) :
    threeOpSum A B C = opAdd (ofFun A) (opAdd (ofFun B) C) :=
  opAdd_assoc (ofFun A) (ofFun B) C

/-- Single-valued-sum collapse `threeOpSum A B C = opAdd (ofFun (fun x ↦ A x + B x)) C`. -/
theorem threeOpSum_eq_opAdd_ofFun_add [Add β] (A B : α → β) (C : α → Set β) :
    threeOpSum A B C = opAdd (ofFun (fun x ↦ A x + B x)) C := by
  rw [threeOpSum_def, opAdd_ofFun]

@[simp, grind =] theorem mem_threeOpSum_iff [Add β] {A B : α → β} {C : α → Set β} {x : α} {w : β} :
    w ∈ threeOpSum A B C x ↔ ∃ c ∈ C x, A x + B x + c = w := by
  rw [threeOpSum_eq_opAdd_ofFun_add, mem_opAdd_iff]; simp only [mem_ofFun_iff, exists_eq_left]

/-- Subtraction membership characterization: $w \in (A + B + C)(x) \iff w - (A(x) + B(x)) \in C(x)$.
-/
theorem mem_threeOpSum_iff_sub_mem [AddCommGroup β] {A B : α → β} {C : α → Set β} {x : α} {w : β} :
    w ∈ threeOpSum A B C x ↔ w - (A x + B x) ∈ C x := by
  rw [mem_threeOpSum_iff]
  exact ⟨fun ⟨_, hc, heq⟩ ↦ by rwa [← heq, add_sub_cancel_left],
    fun h ↦ ⟨w - (A x + B x), h, add_sub_cancel _ _⟩⟩

/-- Zero-set characterization: $x \in \mathrm{zer}(A + B + C) \iff -(A(x) + B(x)) \in C(x)$. -/
theorem mem_zeroSet_threeOpSum_iff [AddCommGroup β] {A B : α → β} {C : α → Set β} {x : α} :
    x ∈ zeroSet (threeOpSum A B C) ↔ -(A x + B x) ∈ C x := by
  rw [mem_zeroSet_iff, mem_threeOpSum_iff_sub_mem, zero_sub]

@[simp] theorem effectiveDomain_threeOpSum [Add β] (A B : α → β) (C : α → Set β) :
    effectiveDomain (threeOpSum A B C) = effectiveDomain C := by
  rw [threeOpSum_def, effectiveDomain_opAdd, effectiveDomain_opAdd, effectiveDomain_ofFun,
    effectiveDomain_ofFun, Set.univ_inter, Set.univ_inter]

/-- Every zero of `threeOpSum A B C` lies in `effectiveDomain C`. -/
theorem zeroSet_threeOpSum_subset_effectiveDomain [Add β] [Zero β] (A B : α → β) (C : α → Set β) :
    zeroSet (threeOpSum A B C) ⊆ effectiveDomain C := fun _ hx ↦ by
  rw [← effectiveDomain_threeOpSum A B C, mem_effectiveDomain_iff]
  exact ⟨0, mem_zeroSet_iff.mp hx⟩

end ThreeOperatorSum

section ThreeOperatorMonotonicity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `A, B` are monotone single-valued operators and `C` is set-valued monotone, then
`threeOpSum A B C` is set-valued monotone. -/
theorem isSetMonotone_threeOpSum {A B : H → H} {C : H → Set H}
    (hA : IsMonotoneOperator A) (hB : IsMonotoneOperator B) (hC : IsSetMonotone C) :
    IsSetMonotone (threeOpSum A B C) := by
  rw [threeOpSum_def]
  exact isSetMonotone_opAdd
    (isSetMonotone_opAdd (isSetMonotone_ofFun_iff.mpr hA) (isSetMonotone_ofFun_iff.mpr hB)) hC

/-- If `A, B` are monotone single-valued operators and `C` is set-valued monotone, then
`threeOpSum A B C` is set-valued pseudo-monotone. -/
theorem isSetPseudoMonotone_threeOpSum_of_isSetMonotone {A B : H → H} {C : H → Set H}
    (hA : IsMonotoneOperator A) (hB : IsMonotoneOperator B) (hC : IsSetMonotone C) :
    IsSetPseudoMonotone (threeOpSum A B C) :=
  (isSetMonotone_threeOpSum hA hB hC).isSetPseudoMonotone

/-- If `x ↦ A x + B x` is pseudo-monotone on $D \subseteq H$, then
`threeOpSum A B (VariationalAnalysis.convexNormalCone D)` is set-valued pseudo-monotone. -/
theorem isSetPseudoMonotone_threeOpSum_convexNormalCone {D : Set H} {A B : H → H}
    (hAB : GameTheory.IsPseudoMonotoneOperatorOn D (fun x ↦ A x + B x)) :
    IsSetPseudoMonotone (threeOpSum A B (VariationalAnalysis.convexNormalCone D)) := by
  rw [threeOpSum_eq_opAdd_ofFun_add]
  exact isSetPseudoMonotone_opAdd_convexNormalCone_of_isPseudoMonotoneOperatorOn hAB

end ThreeOperatorMonotonicity

/-! ### Resolvent-Projection Linear Growth, Direction Bound, and Generalized Lipschitz Regularity -/

section ResolventGrowthAndSmoothness

section NormedGroupDefs
variable {H : Type*} [NormedAddCommGroup H]

/-- Forward-direction norm bound $d(x) = \zeta \|A(x) + B(x)\| + \tau$ governing single-step
resolvent displacement in adaptive forward-backward-forward splitting. -/
def afbfDirBound (A B : H → H) (ζ τ : ℝ) (x : H) : ℝ := ζ * ‖A x + B x‖ + τ

/-- Definitional unfolding of `afbfDirBound`. -/
theorem afbfDirBound_def (A B : H → H) (ζ τ : ℝ) :
    afbfDirBound A B ζ τ = fun x ↦ ζ * ‖A x + B x‖ + τ := by rfl

@[simp, grind =] theorem afbfDirBound_apply (A B : H → H) (ζ τ : ℝ) (x : H) :
    afbfDirBound A B ζ τ x = ζ * ‖A x + B x‖ + τ := by rfl

/-- For $\zeta \ge 0$, `afbfDirBound A B ζ τ x` is bounded below by $\tau$. -/
theorem le_afbfDirBound {A B : H → H} {ζ τ : ℝ} (hζ : 0 ≤ ζ) (x : H) :
    τ ≤ afbfDirBound A B ζ τ x := by
  rw [afbfDirBound_apply]; linarith [mul_nonneg hζ (norm_nonneg (A x + B x))]

/-- For $\zeta \ge 0$ and $\tau > 0$, `afbfDirBound A B ζ τ x` is strictly positive everywhere. -/
theorem afbfDirBound_pos {A B : H → H} {ζ τ : ℝ} (hζ : 0 ≤ ζ) (hτ : 0 < τ) (x : H) :
    0 < afbfDirBound A B ζ τ x := hτ.trans_le (le_afbfDirBound hζ x)

/-- For $\zeta \ge 0$ and $\tau \ge 0$, `afbfDirBound A B ζ τ x` is nonnegative everywhere. -/
theorem afbfDirBound_nonneg {A B : H → H} {ζ τ : ℝ} (hζ : 0 ≤ ζ) (hτ : 0 ≤ τ) (x : H) :
    0 ≤ afbfDirBound A B ζ τ x := hτ.trans (le_afbfDirBound hζ x)

/-- Continuity of `afbfDirBound` on any set $D$ where $A$ and $B$ are continuous. -/
theorem continuousOn_afbfDirBound {D : Set H} {A B : H → H}
    (hA : ContinuousOn A D) (hB : ContinuousOn B D) (ζ τ : ℝ) :
    ContinuousOn (afbfDirBound A B ζ τ) D :=
  (continuousOn_const.mul (hA.add hB).norm).add continuousOn_const

/-- Three-term generalized Lipschitz condition for $A : H \to H$ on $D \subseteq H$ with continuous
nonnegative state-dependent moduli $a, b, c : H \to [0, \infty)$ and exponents $\mu, \theta, \beta$:
$\|A(z_1) - A(z_2)\|^2 \le a(z_1)\|z_1 - z_2\|^\mu + b(z_1)\|z_1 - z_2\|^\theta +
c(z_1)\|z_1 - z_2\|^\beta$ for all $z_1, z_2 \in D$. -/
def IsGeneralizedLipschitzOn (D : Set H) (A : H → H) (a b c : H → ℝ) (μ θ β : ℝ) : Prop :=
  Continuous a ∧ Continuous b ∧ Continuous c ∧
    (∀ x, 0 ≤ a x) ∧ (∀ x, 0 ≤ b x) ∧ (∀ x, 0 ≤ c x) ∧
    ∀ ⦃z₁ : H⦄, z₁ ∈ D → ∀ ⦃z₂ : H⦄, z₂ ∈ D →
      ‖A z₁ - A z₂‖ ^ 2 ≤
        a z₁ * ‖z₁ - z₂‖ ^ μ + b z₁ * ‖z₁ - z₂‖ ^ θ + c z₁ * ‖z₁ - z₂‖ ^ β

/-- Definitional unfolding of `IsGeneralizedLipschitzOn`. -/
theorem isGeneralizedLipschitzOn_def (D : Set H) (A : H → H) (a b c : H → ℝ) (μ θ β : ℝ) :
    IsGeneralizedLipschitzOn D A a b c μ θ β ↔
      Continuous a ∧ Continuous b ∧ Continuous c ∧
        (∀ x, 0 ≤ a x) ∧ (∀ x, 0 ≤ b x) ∧ (∀ x, 0 ≤ c x) ∧
        ∀ ⦃z₁ : H⦄, z₁ ∈ D → ∀ ⦃z₂ : H⦄, z₂ ∈ D →
          ‖A z₁ - A z₂‖ ^ 2 ≤
            a z₁ * ‖z₁ - z₂‖ ^ μ + b z₁ * ‖z₁ - z₂‖ ^ θ + c z₁ * ‖z₁ - z₂‖ ^ β := Iff.rfl

@[grind =] theorem isGeneralizedLipschitzOn_iff {D : Set H} {A : H → H}
    {a b c : H → ℝ} {μ θ β : ℝ} :
    IsGeneralizedLipschitzOn D A a b c μ θ β ↔
      Continuous a ∧ Continuous b ∧ Continuous c ∧
        (∀ x, 0 ≤ a x) ∧ (∀ x, 0 ≤ b x) ∧ (∀ x, 0 ≤ c x) ∧
        ∀ ⦃z₁ : H⦄, z₁ ∈ D → ∀ ⦃z₂ : H⦄, z₂ ∈ D →
          ‖A z₁ - A z₂‖ ^ 2 ≤
            a z₁ * ‖z₁ - z₂‖ ^ μ + b z₁ * ‖z₁ - z₂‖ ^ θ + c z₁ * ‖z₁ - z₂‖ ^ β := Iff.rfl

/-- Continuity of the leading modulus `a` under `IsGeneralizedLipschitzOn`. -/
theorem IsGeneralizedLipschitzOn.continuous_a {D : Set H} {A : H → H} {a b c : H → ℝ}
    {μ θ β : ℝ} (h : IsGeneralizedLipschitzOn D A a b c μ θ β) : Continuous a := h.1

/-- Continuity of the second modulus `b` under `IsGeneralizedLipschitzOn`. -/
theorem IsGeneralizedLipschitzOn.continuous_b {D : Set H} {A : H → H} {a b c : H → ℝ}
    {μ θ β : ℝ} (h : IsGeneralizedLipschitzOn D A a b c μ θ β) : Continuous b := h.2.1

/-- Continuity of the third modulus `c` under `IsGeneralizedLipschitzOn`. -/
theorem IsGeneralizedLipschitzOn.continuous_c {D : Set H} {A : H → H} {a b c : H → ℝ}
    {μ θ β : ℝ} (h : IsGeneralizedLipschitzOn D A a b c μ θ β) : Continuous c := h.2.2.1

/-- Nonnegativity of `a` under `IsGeneralizedLipschitzOn`. -/
theorem IsGeneralizedLipschitzOn.a_nonneg {D : Set H} {A : H → H} {a b c : H → ℝ}
    {μ θ β : ℝ} (h : IsGeneralizedLipschitzOn D A a b c μ θ β) (x : H) : 0 ≤ a x :=
  h.2.2.2.1 x

/-- Nonnegativity of `b` under `IsGeneralizedLipschitzOn`. -/
theorem IsGeneralizedLipschitzOn.b_nonneg {D : Set H} {A : H → H} {a b c : H → ℝ}
    {μ θ β : ℝ} (h : IsGeneralizedLipschitzOn D A a b c μ θ β) (x : H) : 0 ≤ b x :=
  h.2.2.2.2.1 x

/-- Nonnegativity of `c` under `IsGeneralizedLipschitzOn`. -/
theorem IsGeneralizedLipschitzOn.c_nonneg {D : Set H} {A : H → H} {a b c : H → ℝ}
    {μ θ β : ℝ} (h : IsGeneralizedLipschitzOn D A a b c μ θ β) (x : H) : 0 ≤ c x :=
  h.2.2.2.2.2.1 x

/-- Pointwise squared-norm bound on $D$ under `IsGeneralizedLipschitzOn`. -/
theorem IsGeneralizedLipschitzOn.norm_sub_sq_le {D : Set H} {A : H → H} {a b c : H → ℝ}
    {μ θ β : ℝ} (h : IsGeneralizedLipschitzOn D A a b c μ θ β)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ D) (hz₂ : z₂ ∈ D) :
    ‖A z₁ - A z₂‖ ^ 2 ≤
      a z₁ * ‖z₁ - z₂‖ ^ μ + b z₁ * ‖z₁ - z₂‖ ^ θ + c z₁ * ‖z₁ - z₂‖ ^ β :=
  h.2.2.2.2.2.2 hz₁ hz₂

/-- Domain restriction of `IsGeneralizedLipschitzOn` along $D' \subseteq D$. -/
theorem IsGeneralizedLipschitzOn.subset {D D' : Set H} {A : H → H} {a b c : H → ℝ}
    {μ θ β : ℝ} (h : IsGeneralizedLipschitzOn D A a b c μ θ β) (hsub : D' ⊆ D) :
    IsGeneralizedLipschitzOn D' A a b c μ θ β :=
  ⟨h.continuous_a, h.continuous_b, h.continuous_c, h.a_nonneg, h.b_nonneg, h.c_nonneg,
    fun _ hz₁ _ hz₂ ↦ h.norm_sub_sq_le (hsub hz₁) (hsub hz₂)⟩

/-- Any $\nu$-Hölder operator $\|A(z_1) - A(z_2)\| \le L \|z_1 - z_2\|^\nu$ on $D$ satisfies
`IsGeneralizedLipschitzOn` with leading modulus $L^2$ and exponent $2\nu$. -/
theorem isGeneralizedLipschitzOn_of_holder {D : Set H} {A : H → H} {L ν : ℝ} (θ β : ℝ)
    (hhold : ∀ ⦃z₁ : H⦄, z₁ ∈ D → ∀ ⦃z₂ : H⦄, z₂ ∈ D → ‖A z₁ - A z₂‖ ≤ L * ‖z₁ - z₂‖ ^ ν) :
    IsGeneralizedLipschitzOn D A (fun _ ↦ L ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) (2 * ν) θ β := by
  refine ⟨continuous_const, continuous_const, continuous_const, fun _ ↦ sq_nonneg L,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hsq : ‖A z₁ - A z₂‖ ^ 2 ≤ (L * ‖z₁ - z₂‖ ^ ν) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hhold hz₁ hz₂) 2
  have hrpow : (‖z₁ - z₂‖ ^ ν) ^ 2 = ‖z₁ - z₂‖ ^ (2 * ν) := by
    rw [← Real.rpow_natCast (‖z₁ - z₂‖ ^ ν) 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
  calc ‖A z₁ - A z₂‖ ^ 2 ≤ L ^ 2 * (‖z₁ - z₂‖ ^ ν) ^ 2 := by linarith [mul_pow L (‖z₁ - z₂‖ ^ ν) 2]
    _ = L ^ 2 * ‖z₁ - z₂‖ ^ (2 * ν) + 0 * ‖z₁ - z₂‖ ^ θ + 0 * ‖z₁ - z₂‖ ^ β := by rw [hrpow]; ring

/-- Any $L$-Lipschitz operator $\|A(z_1) - A(z_2)\| \le L \|z_1 - z_2\|$ on $D$ satisfies
`IsGeneralizedLipschitzOn` with leading modulus $L^2$ and $\mu = 2$. -/
theorem isGeneralizedLipschitzOn_of_lipschitz {D : Set H} {A : H → H} {L : ℝ} (θ β : ℝ)
    (hlip : ∀ ⦃z₁ : H⦄, z₁ ∈ D → ∀ ⦃z₂ : H⦄, z₂ ∈ D → ‖A z₁ - A z₂‖ ≤ L * ‖z₁ - z₂‖) :
    IsGeneralizedLipschitzOn D A (fun _ ↦ L ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) 2 θ β := by
  simpa only [mul_one] using isGeneralizedLipschitzOn_of_holder (D := D) (A := A) (L := L)
    (ν := 1) θ β fun z₁ hz₁ z₂ hz₂ ↦ by simpa only [Real.rpow_one] using hlip hz₁ hz₂

/-- Multi-term generalized Lipschitz condition for $A : H \to H$ on $D \subseteq H$ with $\mu > 0$,
exponents $\theta_i \ge 2$ ($i \in \mathrm{Fin}\,m$), and continuous nonnegative moduli:
$\|A(z_1) - A(z_2)\|^2 \le a(z_1)\|z_1 - z_2\|^\mu + \sum_{i=1}^m b_i(z_1)\|z_1 - z_2\|^{\theta_i}$.
-/
def IsMultiTermLipschitzOn {m : ℕ} (D : Set H) (A : H → H) (a : H → ℝ)
    (b : Fin m → H → ℝ) (μ : ℝ) (θ : Fin m → ℝ) : Prop :=
  0 < μ ∧ (∀ i, 2 ≤ θ i) ∧ Continuous a ∧ (∀ i, Continuous (b i)) ∧
    (∀ x, 0 ≤ a x) ∧ (∀ i x, 0 ≤ b i x) ∧
    ∀ ⦃z₁ : H⦄, z₁ ∈ D → ∀ ⦃z₂ : H⦄, z₂ ∈ D →
      ‖A z₁ - A z₂‖ ^ 2 ≤ a z₁ * ‖z₁ - z₂‖ ^ μ + ∑ i, b i z₁ * ‖z₁ - z₂‖ ^ θ i

/-- Definitional unfolding of `IsMultiTermLipschitzOn`. -/
theorem isMultiTermLipschitzOn_def {m : ℕ} (D : Set H) (A : H → H) (a : H → ℝ)
    (b : Fin m → H → ℝ) (μ : ℝ) (θ : Fin m → ℝ) :
    IsMultiTermLipschitzOn D A a b μ θ ↔
      0 < μ ∧ (∀ i, 2 ≤ θ i) ∧ Continuous a ∧ (∀ i, Continuous (b i)) ∧
        (∀ x, 0 ≤ a x) ∧ (∀ i x, 0 ≤ b i x) ∧
        ∀ ⦃z₁ : H⦄, z₁ ∈ D → ∀ ⦃z₂ : H⦄, z₂ ∈ D →
          ‖A z₁ - A z₂‖ ^ 2 ≤ a z₁ * ‖z₁ - z₂‖ ^ μ + ∑ i, b i z₁ * ‖z₁ - z₂‖ ^ θ i := Iff.rfl

@[grind =] theorem isMultiTermLipschitzOn_iff {m : ℕ} {D : Set H} {A : H → H}
    {a : H → ℝ} {b : Fin m → H → ℝ} {μ : ℝ} {θ : Fin m → ℝ} :
    IsMultiTermLipschitzOn D A a b μ θ ↔
      0 < μ ∧ (∀ i, 2 ≤ θ i) ∧ Continuous a ∧ (∀ i, Continuous (b i)) ∧
        (∀ x, 0 ≤ a x) ∧ (∀ i x, 0 ≤ b i x) ∧
        ∀ ⦃z₁ : H⦄, z₁ ∈ D → ∀ ⦃z₂ : H⦄, z₂ ∈ D →
          ‖A z₁ - A z₂‖ ^ 2 ≤ a z₁ * ‖z₁ - z₂‖ ^ μ + ∑ i, b i z₁ * ‖z₁ - z₂‖ ^ θ i := Iff.rfl

/-- Embedding of `IsGeneralizedLipschitzOn` ($\mu > 0$, $\theta \ge 2$, $\beta \ge 2$) into
`IsMultiTermLipschitzOn` with $m = 2$ higher-order terms. -/
theorem IsGeneralizedLipschitzOn.toMultiTerm {D : Set H} {A : H → H} {a b c : H → ℝ}
    {μ θ β : ℝ} (h : IsGeneralizedLipschitzOn D A a b c μ θ β)
    (hμ : 0 < μ) (hθ : 2 ≤ θ) (hβ : 2 ≤ β) :
    IsMultiTermLipschitzOn D A a (Fin.cons (n := 1) (α := fun _ ↦ H → ℝ) b (fun _ ↦ c)) μ
      (Fin.cons (n := 1) (α := fun _ ↦ ℝ) θ (fun _ ↦ β)) := by
  refine ⟨hμ, Fin.forall_fin_two.mpr ⟨hθ, hβ⟩, h.continuous_a,
    Fin.forall_fin_two.mpr ⟨h.continuous_b, h.continuous_c⟩, h.a_nonneg,
    Fin.forall_fin_two.mpr ⟨h.b_nonneg, h.c_nonneg⟩, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [Fin.sum_univ_two]
  simpa only [Fin.cons_zero, Fin.cons_one, ← add_assoc] using h.norm_sub_sq_le hz₁ hz₂

end NormedGroupDefs

section NormedSpaceDefs
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Linear stepsize growth of the resolvent of $C$ from projected anchor points
$q = \mathrm{proj}_{\mathrm{dom}(C)}(w)$: for all $u, w \in H$ and $\gamma > 0$,
$\|q - J_{\gamma C}(q - \gamma u)\| \le \gamma (\zeta \|u\| + \tau)$. -/
def HasResolventProjGrowth (C : H → Set H) (ζ τ : ℝ) : Prop :=
  ∀ (u w : H) {γ : ℝ}, 0 < γ →
    ‖Metric.nearestPointProj (effectiveDomain C) w -
        resolvent C γ (Metric.nearestPointProj (effectiveDomain C) w - γ • u)‖ ≤
      γ * (ζ * ‖u‖ + τ)

/-- Definitional unfolding of `HasResolventProjGrowth`. -/
theorem hasResolventProjGrowth_def (C : H → Set H) (ζ τ : ℝ) :
    HasResolventProjGrowth C ζ τ ↔
      ∀ (u w : H) {γ : ℝ}, 0 < γ →
        ‖Metric.nearestPointProj (effectiveDomain C) w -
            resolvent C γ (Metric.nearestPointProj (effectiveDomain C) w - γ • u)‖ ≤
          γ * (ζ * ‖u‖ + τ) := Iff.rfl

@[simp, grind =] theorem hasResolventProjGrowth_iff {C : H → Set H} {ζ τ : ℝ} :
    HasResolventProjGrowth C ζ τ ↔
      ∀ (u w : H) {γ : ℝ}, 0 < γ →
        ‖Metric.nearestPointProj (effectiveDomain C) w -
            resolvent C γ (Metric.nearestPointProj (effectiveDomain C) w - γ • u)‖ ≤
          γ * (ζ * ‖u‖ + τ) := Iff.rfl

/-- Monotonicity of `HasResolventProjGrowth` in $\zeta_1 \le \zeta_2$ and $\tau_1 \le \tau_2$. -/
theorem HasResolventProjGrowth.mono {C : H → Set H} {ζ₁ ζ₂ τ₁ τ₂ : ℝ}
    (h : HasResolventProjGrowth C ζ₁ τ₁) (hζ : ζ₁ ≤ ζ₂) (hτ : τ₁ ≤ τ₂) :
    HasResolventProjGrowth C ζ₂ τ₂ := fun u w _ hγ ↦
  (h u w hγ).trans <| mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hζ (norm_nonneg u)) hτ) hγ.le

/-- At every feasible anchor $q \in \mathrm{dom}(C)$, `HasResolventProjGrowth C ζ τ` implies
$\|q - J_{\gamma C}(q - \gamma u)\| \le \gamma (\zeta \|u\| + \tau)$ for $\gamma > 0$. -/
theorem HasResolventProjGrowth.norm_sub_resolvent_le_of_mem {C : H → Set H} {ζ τ : ℝ}
    (h : HasResolventProjGrowth C ζ τ) {q : H} (hq : q ∈ effectiveDomain C) (u : H)
    {γ : ℝ} (hγ : 0 < γ) :
    ‖q - resolvent C γ (q - γ • u)‖ ≤ γ * (ζ * ‖u‖ + τ) := by
  simpa only [Metric.nearestPointProj_of_mem hq] using h u q hγ

end NormedSpaceDefs

section HilbertGrowth
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The effective domain of `VariationalAnalysis.convexNormalCone D` is $D$ itself. -/
theorem effectiveDomain_convexNormalCone (D : Set H) :
    effectiveDomain (VariationalAnalysis.convexNormalCone D) = D := by
  ext x; rw [mem_effectiveDomain_iff]
  exact ⟨fun ⟨_, hv⟩ ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp hv).1,
    fun hx ↦ ⟨0, VariationalAnalysis.zero_mem_convexNormalCone hx⟩⟩

/-- Nonexpansiveness of nearest-point projection onto closed convex $D$ around any $z \in D$. -/
theorem norm_nearestPointProj_sub_le_of_mem [CompleteSpace H] {D : Set H}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {z : H} (hz : z ∈ D) (w : H) :
    ‖Metric.nearestPointProj D w - z‖ ≤ ‖w - z‖ := by
  have hD_ne : D.Nonempty := ⟨z, hz⟩
  have hmax := isMaximalMonotone_convexNormalCone hD_ne hD_closed hD_conv
  have hres : Metric.nearestPointProj D =
      resolvent (VariationalAnalysis.convexNormalCone D) 1 := funext fun y ↦
    (resolvent_convexNormalCone_eq_nearestPointProj hD_ne hD_closed hD_conv zero_lt_one y).symm
  have hlip : LipschitzWith 1 (Metric.nearestPointProj D) := by
    rw [hres]; exact (hmax.isFirmlyNonexpansive_resolvent zero_lt_one).lipschitzWith_one
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, Metric.nearestPointProj_of_mem hz] using
    hlip.dist_le_mul w z

/-- On a real Hilbert space with nonempty closed convex $\mathrm{dom}(C)$, `HasResolventProjGrowth`
is equivalent to the resolvent bound at all anchors $q \in \mathrm{dom}(C)$. -/
theorem hasResolventProjGrowth_iff_forall_mem [CompleteSpace H] {C : H → Set H}
    (hdom_ne : (effectiveDomain C).Nonempty) (hdom_closed : IsClosed (effectiveDomain C))
    (hdom_conv : Convex ℝ (effectiveDomain C)) {ζ τ : ℝ} :
    HasResolventProjGrowth C ζ τ ↔
      ∀ ⦃q : H⦄, q ∈ effectiveDomain C → ∀ (u : H) {γ : ℝ}, 0 < γ →
        ‖q - resolvent C γ (q - γ • u)‖ ≤ γ * (ζ * ‖u‖ + τ) :=
  ⟨fun h _ hq u _ hγ ↦ h.norm_sub_resolvent_le_of_mem hq u hγ,
    fun h u w _ hγ ↦ h
      (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hdom_ne hdom_closed
        hdom_conv w).1 u hγ⟩

/-- For nonempty closed convex $D \subseteq H$, $\zeta \ge 1$, and $\tau \ge 0$, the normal cone
`VariationalAnalysis.convexNormalCone D` satisfies `HasResolventProjGrowth` with $(\zeta, \tau)$. -/
theorem hasResolventProjGrowth_convexNormalCone [CompleteSpace H] {D : Set H}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {ζ τ : ℝ} (hζ : 1 ≤ ζ) (hτ : 0 ≤ τ) :
    HasResolventProjGrowth (VariationalAnalysis.convexNormalCone D) ζ τ := by
  have hne : (effectiveDomain (VariationalAnalysis.convexNormalCone D)).Nonempty := by
    rwa [effectiveDomain_convexNormalCone]
  have hcl : IsClosed (effectiveDomain (VariationalAnalysis.convexNormalCone D)) := by
    rwa [effectiveDomain_convexNormalCone]
  have hcv : Convex ℝ (effectiveDomain (VariationalAnalysis.convexNormalCone D)) := by
    rwa [effectiveDomain_convexNormalCone]
  refine (hasResolventProjGrowth_iff_forall_mem hne hcl hcv).mpr fun q hq u γ hγ ↦ ?_
  rw [effectiveDomain_convexNormalCone] at hq
  rw [resolvent_convexNormalCone_eq_nearestPointProj hD_ne hD_closed hD_conv hγ, norm_sub_rev]
  have hle := norm_nearestPointProj_sub_le_of_mem hD_closed hD_conv hq (q - γ • u)
  have hsub : ‖(q - γ • u) - q‖ = γ * ‖u‖ := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le]
  rw [hsub] at hle
  have h1 : 1 * ‖u‖ + 0 ≤ ζ * ‖u‖ + τ :=
    add_le_add (mul_le_mul_of_nonneg_right hζ (norm_nonneg u)) hτ
  exact hle.trans (by linarith [mul_le_mul_of_nonneg_left h1 hγ.le])

end HilbertGrowth
end ResolventGrowthAndSmoothness

/-! ### Standing Three-Operator Splitting Assumptions -/

section StandingAssumptions
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Base structural, smoothness, and resolvent-growth assumptions for three-operator splitting
$0 \in A(\bar{z}) + B(\bar{z}) + C(\bar{z})$ (excluding pseudo-monotonicity of $A + B + C$,
allowing direct specialization to weak Minty or star-power monotonicity). -/
structure IsAFBFBaseSplitting (A B : H → H) (C : H → Set H)
    (LB ζ τ μ θ β : ℝ) (a b c : H → ℝ) : Prop where
  /-- The effective domain $\mathrm{dom}(C)$ is nonempty. -/
  dom_nonempty : (effectiveDomain C).Nonempty
  /-- The effective domain $\mathrm{dom}(C)$ is closed. -/
  dom_closed : IsClosed (effectiveDomain C)
  /-- The effective domain $\mathrm{dom}(C)$ is convex. -/
  dom_convex : Convex ℝ (effectiveDomain C)
  /-- The set-valued operator $C$ is maximally monotone. -/
  maximalMonotone_C : IsMaximalMonotone C
  /-- The single-valued operator $A$ is continuous on $\mathrm{dom}(C)$. -/
  continuousOn_A : ContinuousOn A (effectiveDomain C)
  /-- The Lipschitz modulus $L_B$ of $B$ is strictly positive. -/
  pos_LB : 0 < LB
  /-- The single-valued operator $B$ is $L_B$-Lipschitz on $\mathrm{dom}(C)$. -/
  lipschitz_B : ∀ ⦃x : H⦄, x ∈ effectiveDomain C → ∀ ⦃y : H⦄, y ∈ effectiveDomain C →
    ‖B x - B y‖ ≤ LB * ‖x - y‖
  /-- The linear resolvent-growth slope $\zeta$ is strictly positive. -/
  pos_ζ : 0 < ζ
  /-- The additive resolvent-growth offset $\tau$ is strictly positive. -/
  pos_τ : 0 < τ
  /-- The operator $C$ satisfies $(\zeta, \tau)$-resolvent-projection linear stepsize growth. -/
  resolvent_growth : HasResolventProjGrowth C ζ τ
  /-- The leading generalized-Lipschitz exponent $\mu$ is strictly positive. -/
  pos_μ : 0 < μ
  /-- The leading generalized-Lipschitz exponent satisfies $\mu \le 2$. -/
  μ_le_two : μ ≤ 2
  /-- The second generalized-Lipschitz exponent satisfies $2 \le \theta$. -/
  two_le_θ : 2 ≤ θ
  /-- The third generalized-Lipschitz exponent satisfies $2 \le \beta$. -/
  two_le_β : 2 ≤ β
  /-- The operator $A$ satisfies the $(\mu, \theta, \beta)$ generalized Lipschitz bound on
  $\mathrm{dom}(C)$. -/
  gen_lipschitz_A : IsGeneralizedLipschitzOn (effectiveDomain C) A a b c μ θ β

/-- Full standing assumptions for adaptive forward-backward-forward splitting on
$0 \in A(\bar{z}) + B(\bar{z}) + C(\bar{z})$, extending `IsAFBFBaseSplitting` with set-valued
pseudo-monotonicity of $A + B + C$. -/
structure IsAFBFStandingSplitting (A B : H → H) (C : H → Set H)
    (LB ζ τ μ θ β : ℝ) (a b c : H → ℝ) : Prop extends
    IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c where
  /-- The three-operator sum $A + B + C$ is set-valued pseudo-monotone. -/
  pseudoMonotone_sum : IsSetPseudoMonotone (threeOpSum A B C)

/-- `LipschitzOnWith` bridge for $B$ on $\mathrm{dom}(C)$ under `IsAFBFBaseSplitting`. -/
theorem IsAFBFBaseSplitting.lipschitzOnWith_B {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (h : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) :
    LipschitzOnWith (Real.toNNReal LB) B (effectiveDomain C) :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa only [dist_eq_norm, Real.coe_toNNReal LB h.pos_LB.le] using h.lipschitz_B hx hy

/-- Continuity of $B$ on $\mathrm{dom}(C)$ derived from `lipschitz_B`. -/
theorem IsAFBFBaseSplitting.continuousOn_B {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (h : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) :
    ContinuousOn B (effectiveDomain C) := h.lipschitzOnWith_B.continuousOn

/-- Continuity of `afbfDirBound A B ζ τ` on $\mathrm{dom}(C)$ under `IsAFBFBaseSplitting`. -/
theorem IsAFBFBaseSplitting.continuousOn_afbfDirBound {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (h : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) :
    ContinuousOn (afbfDirBound A B ζ τ) (effectiveDomain C) :=
  Papers.arxiv_2503_01070.continuousOn_afbfDirBound h.continuousOn_A h.continuousOn_B ζ τ

/-- Strict positivity of `afbfDirBound A B ζ τ x` under `IsAFBFBaseSplitting`. -/
theorem IsAFBFBaseSplitting.afbfDirBound_pos {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (h : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (x : H) :
    0 < afbfDirBound A B ζ τ x := Papers.arxiv_2503_01070.afbfDirBound_pos h.pos_ζ.le h.pos_τ x

/-- Lower bound $\tau \le d(x)$ under `IsAFBFBaseSplitting`. -/
theorem IsAFBFBaseSplitting.le_afbfDirBound {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (h : IsAFBFBaseSplitting A B C LB ζ τ μ θ β a b c) (x : H) :
    τ ≤ afbfDirBound A B ζ τ x := Papers.arxiv_2503_01070.le_afbfDirBound h.pos_ζ.le x

/-- When $B = 0$, any positive constant $L_B > 0$ satisfies the Lipschitz condition on $B$,
building `IsAFBFBaseSplitting A 0 C LB ζ τ μ θ β a b c`. -/
theorem IsAFBFBaseSplitting.of_zero_B {A : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (hdom_ne : (effectiveDomain C).Nonempty) (hdom_closed : IsClosed (effectiveDomain C))
    (hdom_conv : Convex ℝ (effectiveDomain C)) (hC : IsMaximalMonotone C)
    (hA : ContinuousOn A (effectiveDomain C)) (hLB : 0 < LB) (hζ : 0 < ζ) (hτ : 0 < τ)
    (hres : HasResolventProjGrowth C ζ τ) (hμ_pos : 0 < μ) (hμ_le : μ ≤ 2)
    (hθ : 2 ≤ θ) (hβ : 2 ≤ β)
    (hgen : IsGeneralizedLipschitzOn (effectiveDomain C) A a b c μ θ β) :
    IsAFBFBaseSplitting A 0 C LB ζ τ μ θ β a b c :=
  { dom_nonempty := hdom_ne, dom_closed := hdom_closed, dom_convex := hdom_conv,
    maximalMonotone_C := hC, continuousOn_A := hA, pos_LB := hLB,
    lipschitz_B := fun x _ y _ ↦ by
      simp only [Pi.zero_apply, sub_zero, norm_zero]; exact mul_nonneg hLB.le (norm_nonneg (x - y)),
    pos_ζ := hζ, pos_τ := hτ, resolvent_growth := hres, pos_μ := hμ_pos, μ_le_two := hμ_le,
    two_le_θ := hθ, two_le_β := hβ, gen_lipschitz_A := hgen }

/-- Every `IsAFBFStandingSplitting` instance satisfies the $0$-weak Minty condition on
`zeroSet (threeOpSum A B C)`. -/
theorem IsAFBFStandingSplitting.satisfiesWeakMintyOn_zero {A B : H → H} {C : H → Set H}
    {LB ζ τ μ θ β : ℝ} {a b c : H → ℝ}
    (h : IsAFBFStandingSplitting A B C LB ζ τ μ θ β a b c) :
    SatisfiesWeakMintyOn 0 (zeroSet (threeOpSum A B C)) (threeOpSum A B C) :=
  h.pseudoMonotone_sum.satisfiesWeakMintyOn_zeroSet

end StandingAssumptions

/-! ### AFBF Single-Step Operators, Trajectories, and Adaptive Stepsize Recursion -/

section AFBFAlgorithm
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Explicit forward step $z = x - \gamma (A(x) + B(x))$ in the AFBF algorithm. -/
def afbfForward (A B : H → H) (γ : ℝ) (x : H) : H := x - γ • (A x + B x)

/-- Definitional unfolding of `afbfForward`. -/
theorem afbfForward_def (A B : H → H) (γ : ℝ) :
    afbfForward A B γ = fun x ↦ x - γ • (A x + B x) := by rfl

@[simp, grind =] theorem afbfForward_apply (A B : H → H) (γ : ℝ) (x : H) :
    afbfForward A B γ x = x - γ • (A x + B x) := by rfl

/-- Implicit backward (resolvent) step $p = J_{\gamma C}(z)$ in the AFBF algorithm. -/
noncomputable def afbfBackward (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) : H :=
  resolvent C γ (afbfForward A B γ x)

/-- Definitional unfolding of `afbfBackward`. -/
theorem afbfBackward_def (A B : H → H) (C : H → Set H) (γ : ℝ) :
    afbfBackward A B C γ = fun x ↦ resolvent C γ (afbfForward A B γ x) := by rfl

@[simp, grind =] theorem afbfBackward_apply (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) :
    afbfBackward A B C γ x = resolvent C γ (afbfForward A B γ x) := by rfl

/-- Second forward (extragradient) evaluation $q = p - \gamma (A(p) + B(p))$ in AFBF. -/
noncomputable def afbfExtragrad (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) : H :=
  afbfBackward A B C γ x - γ • (A (afbfBackward A B C γ x) + B (afbfBackward A B C γ x))

/-- Definitional unfolding of `afbfExtragrad`. -/
theorem afbfExtragrad_def (A B : H → H) (C : H → Set H) (γ : ℝ) :
    afbfExtragrad A B C γ = fun x ↦
      afbfBackward A B C γ x -
        γ • (A (afbfBackward A B C γ x) + B (afbfBackward A B C γ x)) := by rfl

@[simp, grind =] theorem afbfExtragrad_apply (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) :
    afbfExtragrad A B C γ x =
      afbfBackward A B C γ x -
        γ • (A (afbfBackward A B C γ x) + B (afbfBackward A B C γ x)) := by rfl

/-- Unprojected shadow update $\hat{x} = q - z + x$ in the AFBF algorithm. -/
noncomputable def afbfShadow (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) : H :=
  afbfExtragrad A B C γ x - afbfForward A B γ x + x

/-- Definitional unfolding of `afbfShadow`. -/
theorem afbfShadow_def (A B : H → H) (C : H → Set H) (γ : ℝ) :
    afbfShadow A B C γ = fun x ↦ afbfExtragrad A B C γ x - afbfForward A B γ x + x := by rfl

@[simp, grind =] theorem afbfShadow_apply (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) :
    afbfShadow A B C γ x = afbfExtragrad A B C γ x - afbfForward A B γ x + x := by rfl

/-- Full projected AFBF update $x^+ = \mathrm{proj}_{\mathrm{dom}(C)}(\hat{x})$. -/
noncomputable def afbfStep (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) : H :=
  Metric.nearestPointProj (effectiveDomain C) (afbfShadow A B C γ x)

/-- Definitional unfolding of `afbfStep`. -/
theorem afbfStep_def (A B : H → H) (C : H → Set H) (γ : ℝ) :
    afbfStep A B C γ =
      fun x ↦ Metric.nearestPointProj (effectiveDomain C) (afbfShadow A B C γ x) := by rfl

@[simp, grind =] theorem afbfStep_apply (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) :
    afbfStep A B C γ x =
      Metric.nearestPointProj (effectiveDomain C) (afbfShadow A B C γ x) := by rfl

/-- Inclusion certificate (residual) vector $u = \gamma^{-1}(z - p) + A(p) + B(p)$ of an AFBF step.
-/
noncomputable def afbfResidual (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) : H :=
  γ⁻¹ • (afbfForward A B γ x - afbfBackward A B C γ x) +
    A (afbfBackward A B C γ x) + B (afbfBackward A B C γ x)

/-- Definitional unfolding of `afbfResidual`. -/
theorem afbfResidual_def (A B : H → H) (C : H → Set H) (γ : ℝ) :
    afbfResidual A B C γ = fun x ↦
      γ⁻¹ • (afbfForward A B γ x - afbfBackward A B C γ x) +
        A (afbfBackward A B C γ x) + B (afbfBackward A B C γ x) := by rfl

@[simp, grind =] theorem afbfResidual_apply (A B : H → H) (C : H → Set H) (γ : ℝ) (x : H) :
    afbfResidual A B C γ x =
      γ⁻¹ • (afbfForward A B γ x - afbfBackward A B C γ x) +
        A (afbfBackward A B C γ x) + B (afbfBackward A B C γ x) := by rfl

/-- Expanded representation of `afbfResidual` for nonzero $\gamma \ne 0$:
$u = \gamma^{-1}(x - p) + A(p) + B(p) - A(x) - B(x)$. -/
theorem afbfResidual_eq_alt {A B : H → H} {C : H → Set H} {γ : ℝ} (hγ : γ ≠ 0) (x : H) :
    afbfResidual A B C γ x =
      γ⁻¹ • (x - afbfBackward A B C γ x) + A (afbfBackward A B C γ x) +
        B (afbfBackward A B C γ x) - A x - B x := by
  rw [afbfResidual_apply, afbfForward_apply,
    show x - γ • (A x + B x) - afbfBackward A B C γ x =
      (x - afbfBackward A B C γ x) - γ • (A x + B x) by abel,
    smul_sub, inv_smul_smul₀ hγ]
  abel

/-- Primary iterate trajectory $(x_k)_{k \in \mathbb{N}}$ of the AFBF algorithm with stepsize
sequence $\gamma : \mathbb{N} \to \mathbb{R}$ and initial point $x_0 \in H$. -/
noncomputable def afbfIter (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => afbfStep A B C (γ k) (afbfIter A B C γ x₀ k)

/-- Definitional unfolding of `afbfIter`. -/
theorem afbfIter_def (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) :
    ∀ k : ℕ, afbfIter A B C γ x₀ k =
      match k with | 0 => x₀ | m + 1 => afbfStep A B C (γ m) (afbfIter A B C γ x₀ m)
  | 0 => by rfl
  | _ + 1 => by rfl

@[simp, grind =] theorem afbfIter_zero (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) :
    afbfIter A B C γ x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem afbfIter_succ (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    afbfIter A B C γ x₀ (k + 1) = afbfStep A B C (γ k) (afbfIter A B C γ x₀ k) := by rfl

/-- Prefix congruence for `afbfIter`: `afbfIter A B C γ x₀ k` depends only on `γ 0, ..., γ (k - 1)`.
-/
theorem afbfIter_congr {A B : H → H} {C : H → Set H} {γ₁ γ₂ : ℕ → ℝ} (x₀ : H) {k : ℕ}
    (hγ : ∀ j < k, γ₁ j = γ₂ j) :
    afbfIter A B C γ₁ x₀ k = afbfIter A B C γ₂ x₀ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [afbfIter_succ, afbfIter_succ, hγ m (Nat.lt_succ_self m),
      ih fun j hj ↦ hγ j (Nat.lt_succ_of_lt hj)]

/-- Forward-step sequence $z_k = x_k - \gamma_k (A(x_k) + B(x_k))$ along `afbfIter`. -/
noncomputable def afbfZSeq (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  afbfForward A B (γ k) (afbfIter A B C γ x₀ k)

/-- Definitional unfolding of `afbfZSeq`. -/
theorem afbfZSeq_def (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) :
    afbfZSeq A B C γ x₀ = fun k ↦ afbfForward A B (γ k) (afbfIter A B C γ x₀ k) := by rfl

@[simp, grind =] theorem afbfZSeq_apply (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    afbfZSeq A B C γ x₀ k = afbfForward A B (γ k) (afbfIter A B C γ x₀ k) := by rfl

/-- Backward (resolvent) sequence $p_k = J_{\gamma_k C}(z_k)$ along `afbfIter`. -/
noncomputable def afbfPSeq (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  afbfBackward A B C (γ k) (afbfIter A B C γ x₀ k)

/-- Definitional unfolding of `afbfPSeq`. -/
theorem afbfPSeq_def (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) :
    afbfPSeq A B C γ x₀ = fun k ↦ afbfBackward A B C (γ k) (afbfIter A B C γ x₀ k) := by rfl

@[simp, grind =] theorem afbfPSeq_apply (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    afbfPSeq A B C γ x₀ k = afbfBackward A B C (γ k) (afbfIter A B C γ x₀ k) := by rfl

/-- Second-forward (extragradient) sequence $q_k = p_k - \gamma_k (A(p_k) + B(p_k))$ along
`afbfIter`. -/
noncomputable def afbfQSeq (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  afbfExtragrad A B C (γ k) (afbfIter A B C γ x₀ k)

/-- Definitional unfolding of `afbfQSeq`. -/
theorem afbfQSeq_def (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) :
    afbfQSeq A B C γ x₀ = fun k ↦ afbfExtragrad A B C (γ k) (afbfIter A B C γ x₀ k) := by rfl

@[simp, grind =] theorem afbfQSeq_apply (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    afbfQSeq A B C γ x₀ k = afbfExtragrad A B C (γ k) (afbfIter A B C γ x₀ k) := by rfl

/-- Unprojected shadow sequence $\hat{x}_k = q_k - z_k + x_k$ along `afbfIter`. -/
noncomputable def afbfHatSeq (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  afbfShadow A B C (γ k) (afbfIter A B C γ x₀ k)

/-- Definitional unfolding of `afbfHatSeq`. -/
theorem afbfHatSeq_def (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) :
    afbfHatSeq A B C γ x₀ = fun k ↦ afbfShadow A B C (γ k) (afbfIter A B C γ x₀ k) := by rfl

@[simp, grind =] theorem afbfHatSeq_apply (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H)
    (k : ℕ) :
    afbfHatSeq A B C γ x₀ k = afbfShadow A B C (γ k) (afbfIter A B C γ x₀ k) := by rfl

/-- Inclusion-residual sequence $u_k = \gamma_k^{-1}(z_k - p_k) + A(p_k) + B(p_k)$ along `afbfIter`.
-/
noncomputable def afbfResidualSeq (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  afbfResidual A B C (γ k) (afbfIter A B C γ x₀ k)

/-- Definitional unfolding of `afbfResidualSeq`. -/
theorem afbfResidualSeq_def (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H) :
    afbfResidualSeq A B C γ x₀ = fun k ↦ afbfResidual A B C (γ k) (afbfIter A B C γ x₀ k) := by rfl

@[simp, grind =] theorem afbfResidualSeq_apply (A B : H → H) (C : H → Set H) (γ : ℕ → ℝ) (x₀ : H)
    (k : ℕ) :
    afbfResidualSeq A B C γ x₀ k = afbfResidual A B C (γ k) (afbfIter A B C γ x₀ k) := by rfl

/-- Simultaneous state-and-stepsize recursion $(x_k, \gamma_k)_{k \in \mathbb{N}}$ generated from an
adaptive stepsize selector `stepGamma : ℕ → H → ℝ` and initial point $x_0 \in H$. -/
noncomputable def afbfAdaptivePair (A B : H → H) (C : H → Set H) (stepGamma : ℕ → H → ℝ)
    (x₀ : H) : ℕ → H × ℝ
  | 0 => (x₀, stepGamma 0 x₀)
  | k + 1 =>
    let xNext := afbfStep A B C (afbfAdaptivePair A B C stepGamma x₀ k).2
      (afbfAdaptivePair A B C stepGamma x₀ k).1
    (xNext, stepGamma (k + 1) xNext)

/-- Definitional unfolding of `afbfAdaptivePair`. -/
theorem afbfAdaptivePair_def (A B : H → H) (C : H → Set H) (stepGamma : ℕ → H → ℝ) (x₀ : H) :
    ∀ k : ℕ, afbfAdaptivePair A B C stepGamma x₀ k =
      match k with
      | 0 => (x₀, stepGamma 0 x₀)
      | m + 1 =>
        let xNext := afbfStep A B C (afbfAdaptivePair A B C stepGamma x₀ m).2
          (afbfAdaptivePair A B C stepGamma x₀ m).1
        (xNext, stepGamma (m + 1) xNext)
  | 0 => by rfl
  | _ + 1 => by rfl

@[simp, grind =] theorem afbfAdaptivePair_zero (A B : H → H) (C : H → Set H)
    (stepGamma : ℕ → H → ℝ) (x₀ : H) :
    afbfAdaptivePair A B C stepGamma x₀ 0 = (x₀, stepGamma 0 x₀) := by rfl

@[simp, grind =] theorem afbfAdaptivePair_succ (A B : H → H) (C : H → Set H)
    (stepGamma : ℕ → H → ℝ) (x₀ : H) (k : ℕ) :
    afbfAdaptivePair A B C stepGamma x₀ (k + 1) =
      (afbfStep A B C (afbfAdaptivePair A B C stepGamma x₀ k).2
        (afbfAdaptivePair A B C stepGamma x₀ k).1,
        stepGamma (k + 1) (afbfStep A B C (afbfAdaptivePair A B C stepGamma x₀ k).2
          (afbfAdaptivePair A B C stepGamma x₀ k).1)) := by rfl

/-- At every step $k$, the second component of `afbfAdaptivePair` equals `stepGamma` applied to its
first component. -/
theorem afbfAdaptivePair_snd (A B : H → H) (C : H → Set H) (stepGamma : ℕ → H → ℝ) (x₀ : H) :
    ∀ k : ℕ, (afbfAdaptivePair A B C stepGamma x₀ k).2 =
      stepGamma k (afbfAdaptivePair A B C stepGamma x₀ k).1
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Adaptive stepsize sequence $\gamma_k = \mathrm{stepGamma}(k, x_k)$ induced by a state-dependent
stepsize rule `stepGamma : ℕ → H → ℝ` starting at $x_0 \in H$. -/
noncomputable def afbfAdaptiveGamma (A B : H → H) (C : H → Set H) (stepGamma : ℕ → H → ℝ)
    (x₀ : H) (k : ℕ) : ℝ :=
  (afbfAdaptivePair A B C stepGamma x₀ k).2

/-- Definitional unfolding of `afbfAdaptiveGamma`. -/
theorem afbfAdaptiveGamma_def (A B : H → H) (C : H → Set H) (stepGamma : ℕ → H → ℝ) (x₀ : H) :
    afbfAdaptiveGamma A B C stepGamma x₀ =
      fun k ↦ (afbfAdaptivePair A B C stepGamma x₀ k).2 := by rfl

@[simp, grind =] theorem afbfAdaptiveGamma_apply (A B : H → H) (C : H → Set H)
    (stepGamma : ℕ → H → ℝ) (x₀ : H) (k : ℕ) :
    afbfAdaptiveGamma A B C stepGamma x₀ k = (afbfAdaptivePair A B C stepGamma x₀ k).2 := by rfl

/-- Running `afbfIter` with `afbfAdaptiveGamma` recovers the state component of `afbfAdaptivePair`
at every step $k \in \mathbb{N}$. -/
theorem afbfIter_afbfAdaptiveGamma (A B : H → H) (C : H → Set H) (stepGamma : ℕ → H → ℝ) (x₀ : H) :
    ∀ k : ℕ, afbfIter A B C (afbfAdaptiveGamma A B C stepGamma x₀) x₀ k =
      (afbfAdaptivePair A B C stepGamma x₀ k).1
  | 0 => by rfl
  | k + 1 => by
    rw [afbfIter_succ, afbfAdaptiveGamma_apply, afbfIter_afbfAdaptiveGamma A B C stepGamma x₀ k,
      afbfAdaptivePair_succ]

/-- Fixed-point feedback equation for `afbfAdaptiveGamma`: at every iteration $k \in \mathbb{N}$,
$\gamma_k = \mathrm{stepGamma}(k, x_k)$ where $x_k = \mathrm{afbfIter}(A, B, C, \gamma, x_0, k)$. -/
theorem afbfAdaptiveGamma_eq_stepGamma (A B : H → H) (C : H → Set H) (stepGamma : ℕ → H → ℝ)
    (x₀ : H) (k : ℕ) :
    afbfAdaptiveGamma A B C stepGamma x₀ k =
      stepGamma k (afbfIter A B C (afbfAdaptiveGamma A B C stepGamma x₀) x₀ k) := by
  rw [afbfIter_afbfAdaptiveGamma, afbfAdaptiveGamma_apply, afbfAdaptivePair_snd]

/-- Any stepsize sequence $\gamma : \mathbb{N} \to \mathbb{R}$ satisfying
$\gamma_k = \mathrm{stepGamma}(k, \mathrm{afbfIter}(A, B, C, \gamma, x_0, k))$ for all $k$ coincides
with `afbfAdaptiveGamma A B C stepGamma x₀`. -/
theorem eq_afbfAdaptiveGamma_of_forall_eq {A B : H → H} {C : H → Set H} {stepGamma : ℕ → H → ℝ}
    {x₀ : H} {γ : ℕ → ℝ} (hγ : ∀ k, γ k = stepGamma k (afbfIter A B C γ x₀ k)) :
    γ = afbfAdaptiveGamma A B C stepGamma x₀ := by
  funext k
  refine Nat.strong_induction_on k fun n ih ↦ ?_
  rw [hγ n, afbfAdaptiveGamma_eq_stepGamma, afbfIter_congr x₀ ih]

/-- Existence and uniqueness of a stepsize trajectory $\gamma : \mathbb{N} \to \mathbb{R}$ coupled
with `afbfIter` via $\gamma_k = \mathrm{stepGamma}(k, x_k)$ for all $k \in \mathbb{N}$. -/
theorem existsUnique_afbfAdaptiveGamma (A B : H → H) (C : H → Set H) (stepGamma : ℕ → H → ℝ)
    (x₀ : H) :
    ∃! γ : ℕ → ℝ, ∀ k, γ k = stepGamma k (afbfIter A B C γ x₀ k) :=
  ⟨afbfAdaptiveGamma A B C stepGamma x₀, afbfAdaptiveGamma_eq_stepGamma A B C stepGamma x₀,
    fun _ hγ ↦ eq_afbfAdaptiveGamma_of_forall_eq hγ⟩

end AFBFAlgorithm

end Papers.arxiv_2503_01070
