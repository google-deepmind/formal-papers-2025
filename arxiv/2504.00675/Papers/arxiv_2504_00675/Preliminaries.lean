module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fischer, Jobst Ziebell, "Tikhonov
   Well-Posedness and Differentiability on Asymmetrically Normed Spaces", arXiv:2504.00675 (v2),
   https://arxiv.org/abs/2504.00675v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.AsymmetricNorm.Cone
public import PaperLib.Analysis.Normed.AsymmetricNorm.DualCone
public import PaperLib.Analysis.Normed.AsymmetricNorm.FenchelConjugate

/-!
# Section 2: Cones, Asymmetrically Normed Spaces, Convex Analysis, and Cone Derivatives

Formalizes the definitions and preliminary lemmas from Section 2 of Jan Fischer and Jobst Ziebell,
*Tikhonov Well-Posedness and Differentiability on Asymmetrically Normed Spaces*,
`arXiv:2504.00675v2`, on top of the canonical asymmetric-norm, dual-cone, and Fenchel-conjugate
carriers in `PaperLib.Analysis.AsymmetricNorm`.

## Main declarations

- `Papers.arxiv_2504_00675.evalMap`: linear evaluation map $\mathrm{ev}_x : X_s^* \to \mathbb{R}$.
- `Papers.arxiv_2504_00675.continuous_evalMap_dualCone` and
  `Papers.arxiv_2504_00675.continuous_evalMap_dualCone_conj`: continuity of the restriction of
  $\mathrm{ev}_x$ to $X^*$ and $\bar{X}^*$.
- `Papers.arxiv_2504_00675.exists_dualCone_norm_le_one_apply_eq` and
  `Papers.arxiv_2504_00675.norm_eq_iSup_dualCone`: attainment of the asymmetric norm by unit
  elements of the dual cone.
- `Papers.arxiv_2504_00675.WeakConverges`: weak convergence of sequences in an asymmetrically
  normed space.
- `Papers.arxiv_2504_00675.IsConvexFunc`, `Papers.arxiv_2504_00675.IsProperFunc`,
  `Papers.arxiv_2504_00675.fenchelConj`, `Papers.arxiv_2504_00675.fenchelPreconj`, and
  `Papers.arxiv_2504_00675.double_conjugate_le`: asymmetric Fenchel conjugation and
  $f^{**} \le f$.
- `Papers.arxiv_2504_00675.HasRightGateauxDerivAt` and
  `Papers.arxiv_2504_00675.HasRightFrechetDerivAt`: right Gâteaux and right Fréchet
  differentiability on normed cones.

## Source correspondence

Corresponds to Section 2 (`document.tex:78-291`) of `arXiv:2504.00675v2`:

- `\label{eq:NormByDualFunctionalsIsAttained}` (`document.tex:131-136`):
  `Papers.arxiv_2504_00675.exists_dualCone_norm_le_one_apply_eq`,
  `Papers.arxiv_2504_00675.norm_eq_iSup_dualCone`.
- Definition of $\mathrm{ev}_x$ (`document.tex:140-143`): `Papers.arxiv_2504_00675.evalMap`.
- `\label{lem:EvaluationMap}` (`document.tex:145-189`):
  `Papers.arxiv_2504_00675.continuous_evalMap_dualCone`,
  `Papers.arxiv_2504_00675.continuous_evalMap_dualCone_conj`.
- Weak convergence (`document.tex:192-198`): `Papers.arxiv_2504_00675.WeakConverges`.
- Epigraph convexity, properness, and asymmetric Fenchel conjugates (`document.tex:200-234`):
  `Papers.arxiv_2504_00675.IsConvexFunc`, `Papers.arxiv_2504_00675.IsProperFunc`,
  `Papers.arxiv_2504_00675.fenchelConj`, `Papers.arxiv_2504_00675.fenchelPreconj`.
- `\label{lem:DoubleConjugateIsSmaller}` (`document.tex:235-265`):
  `Papers.arxiv_2504_00675.double_conjugate_le`.
- Right Gâteaux and right Fréchet derivatives (`document.tex:272-290`):
  `Papers.arxiv_2504_00675.HasRightGateauxDerivAt`,
  `Papers.arxiv_2504_00675.HasRightFrechetDerivAt`.
-/

public section

noncomputable section

open Filter Metric PaperLib.Metric Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00675

section AsymmetricSpaces

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The symmetrized continuous dual space $X_s^*$ associated with an asymmetrically normed
real vector space $(E, p)$. -/
abbrev SymmDual (p : AsymmetricNorm E) : Type _ :=
  @StrongDual ℝ _ _ E p.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
    p.toNormedAddCommGroup.toAddCommMonoid p.toNormedSpace.toModule

/-- Every element $x \in E$ generates a linear evaluation functional
$\mathrm{ev}_x : X_s^* \to \mathbb{R}$, $\phi \mapsto \phi(x)$. -/
@[expose] def evalMap (p : AsymmetricNorm E) (x : E) : SymmDual p →ₗ[ℝ] ℝ where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma evalMap_apply (p : AsymmetricNorm E) (x : E) (φ : SymmDual p) :
    evalMap p x φ = φ x := rfl

/-- The restriction of $\mathrm{ev}_x$ to the dual cone $X^* = \mathrm{DualCone}(p)$ is
continuous with respect to the dual cone norm topology. -/
theorem continuous_evalMap_dualCone (p : AsymmetricNorm E) (x : E) :
    @Continuous (AsymmetricNorm.DualCone p) ℝ (p.dualConeNorm).toTopologicalSpace _
      (fun φ : AsymmetricNorm.DualCone p ↦
        evalMap p x (AsymmetricNorm.DualCone.toStrongDual p φ)) := by
  simpa [evalMap_apply, AsymmetricNorm.DualCone.toStrongDual_apply] using
    p.continuous_eval_dualCone x

/-- The restriction of $\mathrm{ev}_x$ to the conjugate dual cone
$\bar{X}^* = \mathrm{DualCone}(\bar{p})$ is continuous with respect to the conjugate dual cone
norm topology. -/
theorem continuous_evalMap_dualCone_conj (p : AsymmetricNorm E) (x : E) :
    @Continuous (AsymmetricNorm.DualCone p.conj) ℝ (p.conj.dualConeNorm).toTopologicalSpace _
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦
        evalMap p.conj x (AsymmetricNorm.DualCone.toStrongDual p.conj ψ)) := by
  simpa [evalMap_apply, AsymmetricNorm.DualCone.toStrongDual_apply] using
    p.continuous_eval_dualCone_conj x

/-- For every $x \in E$, there exists $\phi \in X^*$ with $\|\phi\|_{X^*} \le 1$ attaining
$\phi(x) = p(x)$. -/
theorem exists_dualCone_norm_le_one_apply_eq (p : AsymmetricNorm E) (x : E) :
    ∃ φ : AsymmetricNorm.DualCone p, p.dualConeNorm φ ≤ 1 ∧ φ x = p x := by
  by_cases hx : 0 < p x
  · obtain ⟨φ, hnorm, heval⟩ := p.exists_dualCone_norm_eq_one_apply_eq hx
    exact ⟨φ, hnorm.le, heval⟩
  · have hx0 : p x = 0 := le_antisymm (not_lt.mp hx) (p.nonneg x)
    exact ⟨0, by simp, by simp [hx0]⟩

/-- The asymmetric norm is the supremum of $\phi(x)$ over $\phi \in X^*$ with
$\|\phi\|_{X^*} \le 1$. -/
theorem norm_eq_iSup_dualCone (p : AsymmetricNorm E) (x : E) :
    p x = ⨆ (φ : AsymmetricNorm.DualCone p) (_ : p.dualConeNorm φ ≤ 1), φ x :=
  p.eq_iSup_dualCone x

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ converges weakly to $x \in E$ in $(E, p)$ if
$\limsup_{n \to \infty} \phi(x_n - x) \le 0$ for every $\phi \in X^*$. -/
def WeakConverges (p : AsymmetricNorm E) (u : ℕ → E) (x : E) : Prop :=
  AsymmetricNorm.WeakTendsto p u x

lemma weakConverges_def (p : AsymmetricNorm E) (u : ℕ → E) (x : E) :
    WeakConverges p u x =
      ∀ φ : AsymmetricNorm.DualCone p,
        Filter.limsup (fun n ↦ (φ (u n - x) : EReal)) Filter.atTop ≤ 0 :=
  AsymmetricNorm.weakTendsto_def p u x

lemma weakConverges_iff {p : AsymmetricNorm E} {u : ℕ → E} {x : E} :
    WeakConverges p u x ↔
      ∀ φ : AsymmetricNorm.DualCone p,
        Filter.limsup (fun n ↦ (φ (u n - x) : EReal)) Filter.atTop ≤ 0 :=
  AsymmetricNorm.weakTendsto_iff

end AsymmetricSpaces

section ConvexAnalysis

/-- A function $f : X \to \overline{\mathbb{R}}$ on a cone $X$ is convex if its real epigraph
$\{(x, t) \in X \times \mathbb{R} : f(x) \le t\}$ is $\mathbb{R}_{\ge 0}$-convex. -/
def IsConvexFunc {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X] (f : X → EReal) : Prop :=
  IsEpigraphConvex f

lemma isConvexFunc_iff {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X] {f : X → EReal} :
    IsConvexFunc f ↔ Convex ℝ≥0 {q : X × ℝ | f q.1 ≤ (q.2 : EReal)} :=
  isEpigraphConvex_iff

/-- A function $f : X \to \overline{\mathbb{R}}$ is proper if $f(x) \ne -\infty$ for all $x$
and $f(x_0) \ne +\infty$ for at least one $x_0 \in X$. -/
def IsProperFunc {X : Type*} (f : X → EReal) : Prop :=
  IsProperEReal f

lemma isProperFunc_iff {X : Type*} {f : X → EReal} :
    IsProperFunc f ↔ (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤ :=
  isProperEReal_iff

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The asymmetric Fenchel conjugate $f^* : \bar{X}^* \to \overline{\mathbb{R}}$ of
$f : E \to \overline{\mathbb{R}}$, defined by $f^*(\phi) = \sup_{x \in E} [\phi(x) - f(x)]$. -/
def fenchelConj (p : AsymmetricNorm E) (f : E → EReal)
    (φ : AsymmetricNorm.DualCone p.conj) : EReal :=
  p.fenchelConj f φ

@[simp]
lemma fenchelConj_apply (p : AsymmetricNorm E) (f : E → EReal)
    (φ : AsymmetricNorm.DualCone p.conj) :
    fenchelConj p f φ = ⨆ x : E, ((φ x : EReal) - f x) :=
  p.fenchelConj_apply f φ

/-- The asymmetric Fenchel preconjugate $g^* : E \to \overline{\mathbb{R}}$ of
$g : \bar{X}^* \to \overline{\mathbb{R}}$, defined by
$g^*(x) = \sup_{\phi \in \bar{X}^*} [\phi(x) - g(\phi)]$. -/
def fenchelPreconj (p : AsymmetricNorm E) (g : AsymmetricNorm.DualCone p.conj → EReal)
    (x : E) : EReal :=
  p.fenchelPreconj g x

@[simp]
lemma fenchelPreconj_apply (p : AsymmetricNorm E) (g : AsymmetricNorm.DualCone p.conj → EReal)
    (x : E) :
    fenchelPreconj p g x = ⨆ φ : AsymmetricNorm.DualCone p.conj, ((φ x : EReal) - g φ) :=
  p.fenchelPreconj_apply g x

/-- The asymmetric Fenchel conjugate $f^*$ is convex on $\bar{X}^*$. -/
theorem fenchelConj_isConvexFunc (p : AsymmetricNorm E) (f : E → EReal) :
    IsConvexFunc (fenchelConj p f) :=
  p.isEpigraphConvex_fenchelConj f

/-- The asymmetric Fenchel conjugate $f^*$ is lower semicontinuous on $\bar{X}^*$. -/
theorem fenchelConj_lowerSemicontinuous (p : AsymmetricNorm E) (f : E → EReal) :
    @LowerSemicontinuous (AsymmetricNorm.DualCone p.conj) EReal
      (p.conj.dualConeNorm).toTopologicalSpace _ (fenchelConj p f) :=
  p.lowerSemicontinuous_fenchelConj f

/-- The asymmetric Fenchel preconjugate $g^*$ is convex on $E$. -/
theorem fenchelPreconj_isConvexFunc (p : AsymmetricNorm E)
    (g : AsymmetricNorm.DualCone p.conj → EReal) :
    IsConvexFunc (fenchelPreconj p g) :=
  p.isEpigraphConvex_fenchelPreconj g

/-- The asymmetric Fenchel preconjugate $g^*$ is lower semicontinuous on $E$. -/
theorem fenchelPreconj_lowerSemicontinuous (p : AsymmetricNorm E)
    (g : AsymmetricNorm.DualCone p.conj → EReal) :
    @LowerSemicontinuous E EReal p.toTopologicalSpace _ (fenchelPreconj p g) :=
  p.lowerSemicontinuous_fenchelPreconj g

/-- Order reversal of the asymmetric Fenchel conjugate: $f_1 \le f_2 \implies f_2^* \le f_1^*$. -/
theorem fenchelConj_antitone (p : AsymmetricNorm E) {f₁ f₂ : E → EReal} (h : f₁ ≤ f₂) :
    fenchelConj p f₂ ≤ fenchelConj p f₁ :=
  p.fenchelConj_antitone h

/-- Order reversal of the asymmetric Fenchel preconjugate:
$g_1 \le g_2 \implies g_2^* \le g_1^*$. -/
theorem fenchelPreconj_antitone (p : AsymmetricNorm E)
    {g₁ g₂ : AsymmetricNorm.DualCone p.conj → EReal} (h : g₁ ≤ g₂) :
    fenchelPreconj p g₂ ≤ fenchelPreconj p g₁ :=
  p.fenchelPreconj_antitone h

/-- The biconjugate satisfies $f^{**} \le f$ pointwise on $E$. -/
theorem double_conjugate_le (p : AsymmetricNorm E) (f : E → EReal) :
    fenchelPreconj p (fenchelConj p f) ≤ f :=
  p.fenchelPreconj_fenchelConj_le f

end ConvexAnalysis

section ConeDerivatives

variable {X : Type*} [AddCommMonoid X] [Module ℝ≥0 X]

/-- Right Gâteaux differentiability of $f : X \to \overline{\mathbb{R}}$ at $x \in X$ with
derivative $L : X \to \mathbb{R}$. -/
def HasRightGateauxDerivAt (p : NormedCone X) (f : X → EReal) (x : X) (L : X → ℝ) : Prop :=
  NormedCone.HasRightGateauxDerivAt p f x L

lemma hasRightGateauxDerivAt_iff {p : NormedCone X} {f : X → EReal} {x : X} {L : X → ℝ} :
    HasRightGateauxDerivAt p f x L ↔ NormedCone.HasRightGateauxDerivAt p f x L :=
  Iff.rfl

/-- Right Fréchet differentiability of $f : X \to \overline{\mathbb{R}}$ at $x \in X$ with
derivative $L : X \to \mathbb{R}$. -/
def HasRightFrechetDerivAt (p : NormedCone X) (f : X → EReal) (x : X) (L : X → ℝ) : Prop :=
  NormedCone.HasRightFrechetDerivAt p f x L

lemma hasRightFrechetDerivAt_iff {p : NormedCone X} {f : X → EReal} {x : X} {L : X → ℝ} :
    HasRightFrechetDerivAt p f x L ↔ NormedCone.HasRightFrechetDerivAt p f x L :=
  Iff.rfl

/-- Uniqueness of the right Gâteaux derivative on a normed cone. -/
theorem rightGateauxDeriv_unique {p : NormedCone X} {f : X → EReal} {x : X}
    {L₁ L₂ : X → ℝ} (h₁ : HasRightGateauxDerivAt p f x L₁)
    (h₂ : HasRightGateauxDerivAt p f x L₂) : L₁ = L₂ :=
  h₁.unique h₂

/-- Uniqueness of the right Fréchet derivative on a normed cone. -/
theorem rightFrechetDeriv_unique {p : NormedCone X} {f : X → EReal} {x : X}
    {L₁ L₂ : X → ℝ} (h₁ : HasRightFrechetDerivAt p f x L₁)
    (h₂ : HasRightFrechetDerivAt p f x L₂) : L₁ = L₂ :=
  h₁.unique h₂

end ConeDerivatives

end Papers.arxiv_2504_00675
