module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Chen, Deliang Wei, Jiale Yao, Fang Li,
   "Tensor Completion via Monotone Inclusion: Generalized Low-Rank Priors Meet Deep Denoisers",
   arXiv:2510.12425 (v2), https://arxiv.org/abs/2510.12425v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity

/-!
# Functional Analysis Operators, Pseudo-Contractivity, and Subdifferential Resolvents

Formalizes the functional-analytic operator classes and foundational lemmas of Section 2.2 and
Section 3.2 of `arXiv:2510.12425v2` on an arbitrary real Hilbert space `H`:
* Pseudo-contractive ($k$-PC) and strictly pseudo-contractive ($k$-SPC) operators,
* The operator hierarchy firmly nonexpansive $\implies$ nonexpansive $\implies$ PC,
* Equivalence between $k$-pseudo-contractivity of $D$ and $\frac{1-k}{2}$-cocoercivity of
  $\mathrm{Id} - D$,
* Scaling of cocoercive operators ($\alpha A$ is $\beta_0 / \alpha$-cocoercive for $\alpha > 0$),
* Maximal monotonicity and proximal resolvent identity for proper, closed (closed-epigraph),
  convex extended-real functions via Rockafellar's theorem.

## Main declarations

* `IsPseudoContractive`, `IsStrictlyPseudoContractive`: Definition 6 (`main.tex` L264–270,
  $k$-PC and $k$-SPC operators).
* `isPseudoContractive_zero_iff_lipschitzWith_one`, `IsPseudoContractive.mono`,
  `isPseudoContractive_of_lipschitzWith_one`, `isPseudoContractive_of_isFirmlyNonexpansive`:
  operator hierarchy Eq. (3) (`main.tex` L273–275).
* `isPseudoContractive_iff_isCocoercive_id_sub`: Lemma 4 (`main.tex` L377–379).
* `isCocoercive_smul`: Remark 5 (`main.tex` L381–390).
* `IsProperClosedConvex`, `isClosed_epigraph_iff_lowerSemicontinuous`,
  `subdifferential_maximalMonotone_and_resolvent_eq_proximalOp`: Lemma 2 (`main.tex` L287–298).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.12425v2`):
* Definitions 2–7 (`main.tex` L238–286), Eq. (3) (`main.tex` L273–275).
* Lemma 2 (`main.tex` L287–298).
* Lemma 4 (`main.tex` L377–379) and Remark 5 (`main.tex` L381–390).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_12425

open scoped InnerProductSpace NNReal
open MonotoneOperator VariationalAnalysis

section PseudoContractiveNormed

variable {H : Type*} [SeminormedAddCommGroup H]

/-- An operator $D : H \to H$ is *$k$-pseudo-contractive* ($k$-PC) for $k \in [0, 1]$ if
$\|D x - D y\|^2 \le \|x - y\|^2 + k \|(x - D x) - (y - D y)\|^2$ for all $x, y \in H$. -/
def IsPseudoContractive (k : ℝ) (D : H → H) : Prop :=
  k ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ x y : H, ‖D x - D y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖(x - D x) - (y - D y)‖ ^ 2

theorem isPseudoContractive_def (k : ℝ) (D : H → H) :
    IsPseudoContractive k D =
      (k ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ x y : H, ‖D x - D y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖(x - D x) - (y - D y)‖ ^ 2) := by rfl

theorem isPseudoContractive_iff {k : ℝ} {D : H → H} :
    IsPseudoContractive k D ↔
      k ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ x y : H, ‖D x - D y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖(x - D x) - (y - D y)‖ ^ 2 := by rfl

/-- An operator $D : H \to H$ is *$k$-strictly pseudo-contractive* ($k$-SPC) when $k \in (0, 1)$
and $D$ is $k$-pseudo-contractive. -/
def IsStrictlyPseudoContractive (k : ℝ) (D : H → H) : Prop :=
  k ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ x y : H, ‖D x - D y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖(x - D x) - (y - D y)‖ ^ 2

theorem isStrictlyPseudoContractive_def (k : ℝ) (D : H → H) :
    IsStrictlyPseudoContractive k D =
      (k ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x y : H, ‖D x - D y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖(x - D x) - (y - D y)‖ ^ 2) := by rfl

theorem isStrictlyPseudoContractive_iff {k : ℝ} {D : H → H} :
    IsStrictlyPseudoContractive k D ↔
      k ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x y : H, ‖D x - D y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖(x - D x) - (y - D y)‖ ^ 2 := by rfl

/-- Every $k$-SPC operator is $k$-PC. -/
theorem IsStrictlyPseudoContractive.isPseudoContractive {k : ℝ} {D : H → H}
    (hD : IsStrictlyPseudoContractive k D) : IsPseudoContractive k D :=
  ⟨⟨hD.1.1.le, hD.1.2.le⟩, hD.2⟩

/-- Monotonicity of $k$-pseudo-contractivity in the parameter $k \in [0, 1]$. -/
theorem IsPseudoContractive.mono {k₁ k₂ : ℝ} {D : H → H}
    (hD : IsPseudoContractive k₁ D) (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ 1) :
    IsPseudoContractive k₂ D := by
  refine ⟨⟨hD.1.1.trans hk, hk₂⟩, fun x y ↦ ?_⟩
  have h1 := hD.2 x y
  have h2 : k₁ * ‖(x - D x) - (y - D y)‖ ^ 2 ≤ k₂ * ‖(x - D x) - (y - D y)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  linarith

/-- Nonexpansiveness (`LipschitzWith 1`) coincides with $0$-pseudo-contractivity. -/
theorem isPseudoContractive_zero_iff_lipschitzWith_one {D : H → H} :
    IsPseudoContractive 0 D ↔ LipschitzWith 1 D := by
  rw [isPseudoContractive_iff, lipschitzWith_iff_dist_le_mul]
  constructor
  · rintro ⟨-, h⟩ x y
    have hxy := h x y
    simp only [zero_mul, add_zero] at hxy
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hxy
  · intro h
    refine ⟨⟨le_rfl, zero_le_one⟩, fun x y ↦ ?_⟩
    have hxy := h x y
    simp only [dist_eq_norm, NNReal.coe_one, one_mul, zero_mul, add_zero] at hxy ⊢
    exact pow_le_pow_left₀ (norm_nonneg _) hxy 2

/-- Hierarchy Eq. (3): every nonexpansive operator is $k$-PC for any $k \in [0, 1]$. -/
theorem isPseudoContractive_of_lipschitzWith_one {D : H → H} (hD : LipschitzWith 1 D)
    {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) : IsPseudoContractive k D :=
  (isPseudoContractive_zero_iff_lipschitzWith_one.mpr hD).mono hk.1 hk.2

end PseudoContractiveNormed

section PseudoContractiveInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hierarchy Eq. (3): every firmly nonexpansive operator is nonexpansive and hence $k$-PC for any
$k \in [0, 1]$. -/
theorem isPseudoContractive_of_isFirmlyNonexpansive {D : H → H} (hD : IsFirmlyNonexpansive D)
    {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) : IsPseudoContractive k D :=
  isPseudoContractive_of_lipschitzWith_one hD.lipschitzWith_one hk

/-- Equivalence between paper Definition 4 (`main.tex` L256–258) and `IsFirmlyNonexpansive`. -/
theorem isFirmlyNonexpansive_iff_sq_le_inner {D : H → H} :
    IsFirmlyNonexpansive D ↔ ∀ x y : H, ‖D x - D y‖ ^ 2 ≤ ⟪x - y, D x - D y⟫_ℝ := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  simp only [one_mul, real_inner_comm]

/-- Algebraic identity relating $\|D x - D y\|^2 - \|x - y\|^2$ to
$\langle (\mathrm{Id} - D) x - (\mathrm{Id} - D) y, x - y \rangle$. -/
private theorem norm_sub_sq_eq_id_sub_inner (D : H → H) (x y : H) :
    ‖D x - D y‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * ⟪(x - D x) - (y - D y), x - y⟫_ℝ +
      ‖(x - D x) - (y - D y)‖ ^ 2 := by
  have hrew : D x - D y = (x - y) - ((x - D x) - (y - D y)) := by abel
  rw [hrew, norm_sub_sq_real, real_inner_comm (x - y)]

/-- **Lemma 4** (`main.tex` L377–379): for $k \in [0, 1]$, an operator $D : H \to H$ is
$k$-pseudo-contractive if and only if $\mathrm{Id} - D$ is $\frac{1 - k}{2}$-cocoercive. -/
theorem isPseudoContractive_iff_isCocoercive_id_sub {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1)
    {D : H → H} :
    IsPseudoContractive k D ↔ IsCocoercive ((1 - k) / 2) (fun x ↦ x - D x) := by
  rw [isPseudoContractive_iff, isCocoercive_iff]
  constructor
  · rintro ⟨-, h⟩ x y
    have hxy := h x y
    rw [norm_sub_sq_eq_id_sub_inner D x y] at hxy
    linarith
  · intro h
    refine ⟨hk, fun x y ↦ ?_⟩
    have hxy := h x y
    rw [norm_sub_sq_eq_id_sub_inner D x y]
    linarith

/-- Corollary for $k$-SPC operators: $\mathrm{Id} - D$ is $\frac{1-k}{2}$-cocoercive with
$\frac{1-k}{2} > 0$. -/
theorem IsStrictlyPseudoContractive.isCocoercive_id_sub {k : ℝ} {D : H → H}
    (hD : IsStrictlyPseudoContractive k D) :
    IsCocoercive ((1 - k) / 2) (fun x ↦ x - D x) :=
  (isPseudoContractive_iff_isCocoercive_id_sub ⟨hD.1.1.le, hD.1.2.le⟩).mp hD.isPseudoContractive

/-- **Remark 5** (`main.tex` L381–390): if $A : H \to H$ is $\beta_0$-cocoercive and
$\alpha > 0$, then $\alpha A$ is $(\beta_0 / \alpha)$-cocoercive. -/
theorem isCocoercive_smul {β₀ α : ℝ} {A : H → H} (hA : IsCocoercive β₀ A) (hα : 0 < α) :
    IsCocoercive (β₀ / α) (fun x ↦ α • A x) := by
  rw [isCocoercive_iff] at hA ⊢
  intro x y
  rw [← smul_sub, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
  have hmul := mul_le_mul_of_nonneg_left (hA x y) hα.le
  have hring : β₀ / α * (α ^ 2 * ‖A x - A y‖ ^ 2) = α * (β₀ * ‖A x - A y‖ ^ 2) := by
    field_simp [hα.ne']
  linarith

end PseudoContractiveInner

/-! ### 2. Closed epigraph, lower semicontinuity, and Lemma 2 (`main.tex` L287–298) -/

section EpigraphClosed

variable {H : Type*} [PseudoMetricSpace H]

/-- An extended-real function $f : H \to (-\infty, \infty]$ (never taking $-\infty$) has closed
epigraph if and only if it is lower semicontinuous. -/
theorem isClosed_epigraph_iff_lowerSemicontinuous {f : H → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    IsClosed {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} ↔ LowerSemicontinuous f := by
  constructor
  · intro hclosed x y hy
    cases y using EReal.rec with
    | bot => exact Filter.Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.mpr (hbot z)
    | top => exact False.elim (not_top_lt hy)
    | coe r =>
      have hnotmem : (x, r) ∉ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
        simp [not_le.mpr hy]
      have hopen : IsOpen {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}ᶜ := hclosed.isOpen_compl
      rw [Metric.isOpen_iff] at hopen
      obtain ⟨ε, hε, hball⟩ := hopen (x, r) hnotmem
      filter_upwards [Metric.ball_mem_nhds x hε] with z hz
      have hzr : (z, r) ∈ Metric.ball (x, r) ε := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hz
      have hnot : ¬ (f z ≤ (r : EReal)) := hball hzr
      exact lt_of_not_ge hnot
  · intro hlsc
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨x, r⟩ hxr
    have hlt : (r : EReal) < f x := lt_of_not_ge hxr
    obtain ⟨s, hrs, hsf⟩ := EReal.exists_between_coe_real hlt
    have hev : ∀ᶠ z in nhds x, (s : EReal) < f z := hlsc x (s : EReal) hsf
    have hball_r : Set.Iio s ∈ nhds r := Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hrs)
    rw [nhds_prod_eq]
    refine Filter.mem_of_superset (Filter.prod_mem_prod hev hball_r) ?_
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    change ¬ (f z ≤ (t : EReal))
    exact not_le.mpr (lt_trans (EReal.coe_lt_coe_iff.mpr ht) hz)

end EpigraphClosed

section SubdifferentialResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An extended-real function $f : H \to (-\infty, \infty]$ is proper, closed, and convex if it
never takes $-\infty$, has nonempty effective domain, has closed epigraph, and has convex
epigraph. -/
def IsProperClosedConvex (f : H → EReal) : Prop :=
  IsProperPotential f ∧ IsClosed {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
    Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}

theorem isProperClosedConvex_def (f : H → EReal) :
    IsProperClosedConvex f =
      (IsProperPotential f ∧ IsClosed {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
        Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}) := by rfl

theorem isProperClosedConvex_iff {f : H → EReal} :
    IsProperClosedConvex f ↔
      IsProperPotential f ∧ IsClosed {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
        Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by rfl

/-- **Lemma 2** (`main.tex` L287–298; Bauschke–Combettes Theorem 20.25 & Example 23.3):
for a proper, closed, convex function $f : H \to (-\infty, +\infty]$ on a real Hilbert space,
(1) its subdifferential $\partial f$ is maximally monotone, and
(2) for every $\tau > 0$ and $x \in H$, the resolvent $\mathrm{J}_{\tau \partial f}(x)$
coincides with the proximal operator $\mathrm{Prox}_{\tau f}(x)$, which is the unique
minimizer of $z \mapsto f(z) + \frac{1}{2\tau} \|z - x\|^2$. -/
theorem subdifferential_maximalMonotone_and_resolvent_eq_proximalOp [CompleteSpace H]
    {f : H → EReal} (hf : IsProperClosedConvex f) :
    IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) f) ∧
      ∀ {τ : ℝ} (hτ : 0 < τ) (x : H),
        resolvent (TauCeti.subdifferential (innerₗ H) f) τ x =
          proximalOp f ⟨τ, hτ.le⟩ x ∧
        (∀ z : H, f (proximalOp f ⟨τ, hτ.le⟩ x) +
            ((‖proximalOp f ⟨τ, hτ.le⟩ x - x‖ ^ 2 / (2 * τ) : ℝ) : EReal) ≤
            f z + ((‖z - x‖ ^ 2 / (2 * τ) : ℝ) : EReal)) := by
  have hlsc : LowerSemicontinuous f :=
    (isClosed_epigraph_iff_lowerSemicontinuous hf.1.ne_bot).mp hf.2.1
  refine ⟨isMaximalMonotone_subdifferential hf.1 hf.2.2 hlsc, fun {τ} hτ x ↦ ?_⟩
  refine ⟨resolvent_subdifferential_eq_proximalOp_of_pos hf.1 hf.2.2 hlsc hτ x, fun z ↦ ?_⟩
  have hmem := proximalOp_mem_moreauYosidaResolvent hf.1 hf.2.2 hlsc
    (show (0 : ℝ≥0) < ⟨τ, hτ.le⟩ from hτ) x
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent
    (show (0 : ℝ≥0) < ⟨τ, hτ.le⟩ from hτ) hmem z
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x, norm_sub_rev x] at hmin
  exact hmin

end SubdifferentialResolvent

end Papers.arxiv_2510_12425
