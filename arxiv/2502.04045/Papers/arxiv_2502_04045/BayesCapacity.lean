module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Mark Dras, Pedro Faustini,
   Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi, "Comparing
   privacy notions for protection against reconstruction attacks in machine learning",
   arXiv:2502.04045 (v1), https://arxiv.org/abs/2502.04045. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reconstruction Attack Threat Model and Discrete Bayes' Capacity

Formalization of the gradient-based reconstruction attack model for federated learning with DP-SGD
and the theory of discrete Bayes' capacity under standard Lean axioms, corresponding to
`arXiv:2502.04045v1`:

- **Section 4**:
  - **Algorithm 1 & Appendix B.6**: deterministic per-example gradient clipping
    `clipVector`, batch-average norm preservation `norm_batchAvg_clipVector_le`, and flattened
    layerwise clipping bounds `norm_flattenLayers_clipVector_one_le_sqrt` and
    `norm_flattenLayers_clipVector_one_le`.
  - **Section 4.2**: discrete channel decomposition on canonical
    `InformationTheory.IsDiscreteMarkovKernel`, `InformationTheory.compKernel`, and
    `InformationTheory.idKernel`, together with `IsDeterministicChannel`, `detChannelOfFun`,
    `isDeterministicChannel_iff_exists_detChannelOfFun`, `HasNoZeroColumns`, and
    `hasNoZeroColumns_detChannelOfFun_iff`.
  - **Section 4.4 (Eq. (10), Eq. (12))**: discrete priors
    `IsDiscretePrior`, general $g$-vulnerabilities `priorGVulnerability` and
    `posteriorGVulnerability`, multiplicative $g$-leakage `multGLeakage`, one-try Bayes gain
    `bayesGain`, uniform-on-support priors `uniformSupportPrior`, and the exact closed-form prior
    vulnerability, posterior vulnerability, and multiplicative leakage identities.
- **Section 5 & Appendix B.1–B.5**:
  - **Eq. (13) & Miracle Theorem**: `discreteBayesCapacity`, full-support
    uniform leakage identity `multGLeakage_bayesGain_uniform_univ_eq_discreteBayesCapacity`, and
    the Miracle Theorem upper bound `multGLeakage_le_discreteBayesCapacity` with tightness
    `exists_multGLeakage_eq_discreteBayesCapacity`.
  - **Lemma 1 (Appendix B.1)**:
    `discreteBayesCapacity_compKernel_of_isDeterministicChannel` (plus sharpness counterexample
    when `HasNoZeroColumns` is omitted).
  - **Lemma 2 (Appendix B.2)**: `leakNothingChannel`,
    `leakEverythingChannel`, `discreteBayesCapacity_leakNothingChannel`,
    `discreteBayesCapacity_const_row`, and `discreteBayesCapacity_leakEverythingChannel`.
  - **Corollary 1 (Appendix B.3)**: `restrictChannel`,
    `discreteBayesCapacity_restrictChannel_mono`, and the `Finset` set-difference `max` split
    `discreteBayesCapacityOn_eq_sum_max_sdiff`.
  - **Lemma 3 (Appendix B.4)**:
    `discreteBayesCapacity_compKernel_le_left`, `discreteBayesCapacity_compKernel_le_right`, and
    `discreteBayesCapacity_compKernel_le_min`.
  - **Theorem 4 (Appendix B.5)**:
    `multGLeakage_uniform_univ_compKernel_det`,
    `multGLeakage_uniform_univ_compKernel_of_isDet`, and
    `multGLeakage_uniformSupportPrior_compKernel_det`.
  - **Definition 6 & Section 5.4**:
    `IsSaferDiscrete` and `isSaferDiscrete_compKernel_iff`.

## Main declarations

- `Papers.arxiv_2502_04045.clipVector`
- `Papers.arxiv_2502_04045.flattenLayers`
- `Papers.arxiv_2502_04045.IsDeterministicChannel`
- `Papers.arxiv_2502_04045.detChannelOfFun`
- `Papers.arxiv_2502_04045.HasNoZeroColumns`
- `Papers.arxiv_2502_04045.IsDiscretePrior`
- `Papers.arxiv_2502_04045.priorGVulnerability`
- `Papers.arxiv_2502_04045.posteriorGVulnerability`
- `Papers.arxiv_2502_04045.multGLeakage`
- `Papers.arxiv_2502_04045.bayesGain`
- `Papers.arxiv_2502_04045.uniformSupportPrior`
- `Papers.arxiv_2502_04045.discreteBayesCapacity`
- `Papers.arxiv_2502_04045.leakNothingChannel`
- `Papers.arxiv_2502_04045.leakEverythingChannel`
- `Papers.arxiv_2502_04045.restrictChannel`
- `Papers.arxiv_2502_04045.IsSaferDiscrete`

## Formalization notes

None for the discrete results formalized in this module. Note that in the multi-layer Euclidean
setting where $R \ge 1$ layers are each clipped to Euclidean norm at most $1$, the concatenated
gradient has Euclidean norm at most $\sqrt{R} \le R$.
-/

public section

open scoped BigOperators
open InformationTheory ProbabilityTheory

namespace Papers.arxiv_2502_04045

/-! ### Deterministic DP-SGD Clipping and Batch Averaging -/

section GradientClipping

variable {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Deterministic gradient clipping map $\bar{g} = g / \max(1, \|g\| / B)$ scaling vectors of norm
exceeding $B$ back to radius $B$ while leaving vectors inside the closed ball of radius $B$
unchanged. -/
@[nolint defsWithUnderscore]
noncomputable def clipVector (B : ℝ) (g : E) : E :=
  (max 1 (‖g‖ / B))⁻¹ • g

lemma clipVector_def (B : ℝ) :
    clipVector (E := E) B = fun g ↦ (max 1 (‖g‖ / B))⁻¹ • g := by rfl

@[simp, grind =]
lemma clipVector_apply (B : ℝ) (g : E) :
    clipVector B g = (max 1 (‖g‖ / B))⁻¹ • g := by rfl

lemma clipVector_zero (B : ℝ) : clipVector B (0 : E) = 0 := by
  simp

/-- Vectors whose norm is already at most $B > 0$ are fixed by `clipVector B`. -/
theorem clipVector_eq_self_of_norm_le {B : ℝ} (hB : 0 < B) {g : E} (hg : ‖g‖ ≤ B) :
    clipVector B g = g := by
  have hdiv : ‖g‖ / B ≤ 1 := (div_le_one hB).mpr hg
  rw [clipVector_apply, max_eq_left hdiv, inv_one, one_smul]

/-- Vectors whose norm is at least $B > 0$ are projected onto the sphere of radius $B$. -/
theorem norm_clipVector_eq_of_le_norm {B : ℝ} (hB : 0 < B) {g : E} (hg : B ≤ ‖g‖) :
    ‖clipVector B g‖ = B := by
  have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le hB hg
  have hdiv : 1 ≤ ‖g‖ / B := (one_le_div hB).mpr hg
  rw [clipVector_apply, max_eq_right hdiv, norm_smul, Real.norm_eq_abs, inv_div,
    abs_of_pos (div_pos hB hg_pos), div_mul_cancel₀ B (ne_of_gt hg_pos)]

/-- Every clipped vector `clipVector B g` has norm at most $B$ whenever $B > 0$. -/
theorem norm_clipVector_le {B : ℝ} (hB : 0 < B) (g : E) : ‖clipVector B g‖ ≤ B := by
  rcases le_or_gt ‖g‖ B with hg | hg
  · rw [clipVector_eq_self_of_norm_le hB hg]
    exact hg
  · rw [norm_clipVector_eq_of_le_norm hB hg.le]

/-- Averaging clipped per-example gradients over any nonempty finite batch $L$ preserves the norm
bound $B > 0$. -/
theorem norm_batchAvg_clipVector_le {B : ℝ} (hB : 0 < B) {L : Finset ι} (hL : L.Nonempty)
    (g : ι → E) :
    ‖(L.card : ℝ)⁻¹ • ∑ i ∈ L, clipVector B (g i)‖ ≤ B := by
  have hcard_pos : (0 : ℝ) < L.card := Nat.cast_pos.mpr hL.card_pos
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcard_pos)]
  calc
    (L.card : ℝ)⁻¹ * ‖∑ i ∈ L, clipVector B (g i)‖
      ≤ (L.card : ℝ)⁻¹ * ∑ i ∈ L, ‖clipVector B (g i)‖ := by
          gcongr
          exact norm_sum_le L (fun i ↦ clipVector B (g i))
    _ ≤ (L.card : ℝ)⁻¹ * ∑ _i ∈ L, B := by
          gcongr with i _hi
          exact norm_clipVector_le hB (g i)
    _ = B := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt hcard_pos)]

end GradientClipping

section LayerwiseClipping

/-- Block concatenation (flattening) of $R$ Euclidean layer vectors of dimensions $p_0, \dots,
p_{R-1}$ into a single Euclidean vector indexed by $\Sigma_{r : \mathrm{Fin}\,R} \mathrm{Fin}(p_r)$.
-/
@[nolint defsWithUnderscore]
def flattenLayers {R : ℕ} {p : Fin R → ℕ}
    (g : ∀ r : Fin R, EuclideanSpace ℝ (Fin (p r))) :
    EuclideanSpace ℝ (Σ r : Fin R, Fin (p r)) :=
  WithLp.toLp 2 (fun idx ↦ g idx.1 idx.2)

lemma flattenLayers_def {R : ℕ} {p : Fin R → ℕ} :
    flattenLayers (p := p) = fun g ↦ WithLp.toLp 2 (fun idx ↦ g idx.1 idx.2) := by rfl

@[simp, grind =]
lemma flattenLayers_ofLp_apply {R : ℕ} {p : Fin R → ℕ}
    (g : ∀ r : Fin R, EuclideanSpace ℝ (Fin (p r))) (idx : Σ r : Fin R, Fin (p r)) :
    (flattenLayers g).ofLp idx = g idx.1 idx.2 := by rfl

/-- The squared Euclidean norm of a flattened multi-layer vector equals the sum of the squared
Euclidean norms of its layers. -/
theorem norm_flattenLayers_sq {R : ℕ} {p : Fin R → ℕ}
    (g : ∀ r : Fin R, EuclideanSpace ℝ (Fin (p r))) :
    ‖flattenLayers g‖ ^ 2 = ∑ r : Fin R, ‖g r‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- If each of $R$ layers is clipped to Euclidean norm at most $B > 0$, the flattened vector has
Euclidean norm at most $B \sqrt{R}$. -/
theorem norm_flattenLayers_clipVector_le_mul_sqrt {R : ℕ} {p : Fin R → ℕ} {B : ℝ} (hB : 0 < B)
    (g : ∀ r : Fin R, EuclideanSpace ℝ (Fin (p r))) :
    ‖flattenLayers (fun r ↦ clipVector B (g r))‖ ≤ B * Real.sqrt R := by
  have hsq : ‖flattenLayers (fun r ↦ clipVector B (g r))‖ ^ 2 ≤ (B * Real.sqrt R) ^ 2 := by
    rw [norm_flattenLayers_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg R)]
    calc
      ∑ r : Fin R, ‖clipVector B (g r)‖ ^ 2 ≤ ∑ _r : Fin R, B ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_clipVector_le hB (g r)) 2
      _ = B ^ 2 * (R : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- If each of $R$ layers is clipped to Euclidean norm at most $1$, the flattened vector has
Euclidean norm at most $\sqrt{R}$. -/
theorem norm_flattenLayers_clipVector_one_le_sqrt {R : ℕ} {p : Fin R → ℕ}
    (g : ∀ r : Fin R, EuclideanSpace ℝ (Fin (p r))) :
    ‖flattenLayers (fun r ↦ clipVector 1 (g r))‖ ≤ Real.sqrt R := by
  simpa using norm_flattenLayers_clipVector_le_mul_sqrt one_pos g

/-- For $R \ge 1$ layers each clipped to Euclidean norm at most $1$, the flattened vector lies in
the closed Euclidean ball of radius $R$. -/
theorem norm_flattenLayers_clipVector_one_le {R : ℕ} {p : Fin R → ℕ} (hR : 1 ≤ R)
    (g : ∀ r : Fin R, EuclideanSpace ℝ (Fin (p r))) :
    ‖flattenLayers (fun r ↦ clipVector 1 (g r))‖ ≤ (R : ℝ) := by
  have h1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hsqrt : Real.sqrt R ≤ (R : ℝ) :=
    calc
      Real.sqrt R ≤ Real.sqrt ((R : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (R : ℝ) := Real.sqrt_sq (Nat.cast_nonneg R)
  exact (norm_flattenLayers_clipVector_one_le_sqrt g).trans hsqrt

end LayerwiseClipping

/-! ### Discrete Information-Theoretic Channel Model -/

section Channels

variable {X Y Z : Type*}

/-- A discrete channel $C : X \to Y \to \mathbb{R}$ into a finite observation space $Y$ is
deterministic when it is a discrete Markov kernel whose entries all lie in $\{0, 1\}$. -/
@[nolint defsWithUnderscore]
def IsDeterministicChannel [Fintype Y] (C : X → Y → ℝ) : Prop :=
  IsDiscreteMarkovKernel C ∧ ∀ x y, C x y = 0 ∨ C x y = 1

lemma isDeterministicChannel_def [Fintype Y] (C : X → Y → ℝ) :
    IsDeterministicChannel C = (IsDiscreteMarkovKernel C ∧ ∀ x y, C x y = 0 ∨ C x y = 1) := by
  rfl

@[simp, grind =]
lemma isDeterministicChannel_iff [Fintype Y] {C : X → Y → ℝ} :
    IsDeterministicChannel C ↔ IsDiscreteMarkovKernel C ∧ ∀ x y, C x y = 0 ∨ C x y = 1 := Iff.rfl

/-- Point-mass deterministic channel $C_f(x, y) = \mathbf{1}_{\{f(x)\}}(y)$ induced by a function
$f : X \to Y$. -/
@[nolint defsWithUnderscore]
noncomputable def detChannelOfFun (f : X → Y) : X → Y → ℝ :=
  fun x y ↦ idKernel (f x) y

lemma detChannelOfFun_def (f : X → Y) :
    detChannelOfFun f = fun x y ↦ idKernel (f x) y := by rfl

@[grind =]
lemma detChannelOfFun_apply (f : X → Y) (x : X) (y : Y) :
    detChannelOfFun f x y = idKernel (f x) y := by rfl

@[simp, grind =]
lemma detChannelOfFun_self (f : X → Y) (x : X) :
    detChannelOfFun f x (f x) = 1 := by
  rw [detChannelOfFun_apply, idKernel_self]

lemma detChannelOfFun_of_ne (f : X → Y) {x : X} {y : Y} (h : f x ≠ y) :
    detChannelOfFun f x y = 0 := by
  rw [detChannelOfFun_apply, idKernel_of_ne h]

lemma detChannelOfFun_eq_ite [DecidableEq Y] (f : X → Y) (x : X) (y : Y) :
    detChannelOfFun f x y = if f x = y then 1 else 0 := by
  rw [detChannelOfFun_apply, idKernel_eq_ite]

/-- Every function $f : X \to Y$ into a finite space $Y$ induces a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_detChannelOfFun [Fintype Y] (f : X → Y) :
    IsDiscreteMarkovKernel (detChannelOfFun f) :=
  fun x ↦ isDiscreteMarkovKernel_idKernel (f x)

/-- Every function $f : X \to Y$ into a finite space $Y$ induces a deterministic channel. -/
theorem isDeterministicChannel_detChannelOfFun [Fintype Y] (f : X → Y) :
    IsDeterministicChannel (detChannelOfFun f) := by
  refine ⟨isDiscreteMarkovKernel_detChannelOfFun f, fun x y ↦ ?_⟩
  rcases eq_or_ne (f x) y with rfl | hne
  · exact Or.inr (detChannelOfFun_self f x)
  · exact Or.inl (detChannelOfFun_of_ne f hne)

/-- Post-composing `detChannelOfFun f` with any kernel $D : Y \to Z \to \mathbb{R}$ pulls back rows
of $D$ along $f$: $(C_f \cdot D)(x, z) = D(f(x), z)$. -/
@[grind =]
lemma compKernel_detChannelOfFun_apply [Fintype Y] (f : X → Y) (D : Y → Z → ℝ) (x : X) (z : Z) :
    compKernel (detChannelOfFun f) D x z = D (f x) z := by
  simpa [compKernel_apply, detChannelOfFun_apply] using idKernel_compKernel_apply D (f x) z

/-- Matrix composition `compKernel (detChannelOfFun f) D` equals row pullback `fun x z ↦ D (f x) z`.
-/
theorem compKernel_detChannelOfFun [Fintype Y] (f : X → Y) (D : Y → Z → ℝ) :
    compKernel (detChannelOfFun f) D = fun x z ↦ D (f x) z := by
  ext x z
  exact compKernel_detChannelOfFun_apply f D x z

/-- A channel $C : X \to Y \to \mathbb{R}$ into a finite space $Y$ is deterministic if and only if
it arises as `detChannelOfFun f` for some function $f : X \to Y$. -/
theorem isDeterministicChannel_iff_exists_detChannelOfFun [Fintype Y] {C : X → Y → ℝ} :
    IsDeterministicChannel C ↔ ∃ f : X → Y, C = detChannelOfFun f := by
  classical
  constructor
  · rintro ⟨hM, h01⟩
    have hex : ∀ x : X, ∃ y : Y, C x y = 1 := fun x ↦ by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ y : Y, C x y = 0 := fun y ↦
        (h01 x y).resolve_right (hnone y)
      have hsum : ∑ y : Y, C x y = 0 := Finset.sum_eq_zero fun y _ ↦ hzero y
      linarith [hM.sum_eq_one x]
    let f : X → Y := fun x ↦ Classical.choose (hex x)
    refine ⟨f, ?_⟩
    ext x y
    have hfx : C x (f x) = 1 := Classical.choose_spec (hex x)
    rcases eq_or_ne (f x) y with rfl | hne
    · rw [hfx, detChannelOfFun_self]
    · rw [detChannelOfFun_of_ne f hne]
      rcases h01 x y with hy0 | hy1
      · exact hy0
      · exfalso
        have hpair : C x (f x) + C x y ≤ 1 := by
          simpa [Finset.sum_pair hne] using
            hM.sum_finset_le_one x ({f x, y} : Finset Y)
        linarith
  · rintro ⟨f, rfl⟩
    exact isDeterministicChannel_detChannelOfFun f

/-- A channel $C : X \to Y \to \mathbb{R}$ has no zero columns when every observation $y \in Y$
occurs with nonzero weight under at least one input $x \in X$. -/
@[nolint defsWithUnderscore]
def HasNoZeroColumns (C : X → Y → ℝ) : Prop :=
  ∀ y : Y, ∃ x : X, C x y ≠ 0

lemma hasNoZeroColumns_def (C : X → Y → ℝ) :
    HasNoZeroColumns C = ∀ y : Y, ∃ x : X, C x y ≠ 0 := by rfl

@[simp, grind =]
lemma hasNoZeroColumns_iff {C : X → Y → ℝ} :
    HasNoZeroColumns C ↔ ∀ y : Y, ∃ x : X, C x y ≠ 0 := Iff.rfl

/-- For a deterministic channel `detChannelOfFun f`, having no zero columns is equivalent to
surjectivity of $f : X \to Y$. -/
theorem hasNoZeroColumns_detChannelOfFun_iff {f : X → Y} :
    HasNoZeroColumns (detChannelOfFun f) ↔ Function.Surjective f := by
  rw [hasNoZeroColumns_iff]
  refine forall_congr' fun y ↦ exists_congr fun x ↦ ?_
  rcases eq_or_ne (f x) y with rfl | h
  · simp
  · simp [detChannelOfFun_of_ne f h, h]

end Channels

/-! ### Bayesian Attacker, Gain Functions, Vulnerability, and Multiplicative Leakage -/

section VulnerabilityAndLeakage

variable {W X Y : Type*}

/-- A discrete prior distribution $\pi : X \to \mathbb{R}$ on a finite secret space $X$ has
nonnegative weights summing to $1$. -/
@[nolint defsWithUnderscore]
def IsDiscretePrior [Fintype X] (π : X → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1

lemma isDiscretePrior_def [Fintype X] (π : X → ℝ) :
    IsDiscretePrior π = ((∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1) := by rfl

@[simp, grind =]
lemma isDiscretePrior_iff [Fintype X] {π : X → ℝ} :
    IsDiscretePrior π ↔ (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 := Iff.rfl

/-- Equivalence between `IsDiscretePrior` and `ProbabilityTheory.IsProbDist`. -/
theorem isDiscretePrior_iff_isProbDist [Fintype X] {π : X → ℝ} :
    IsDiscretePrior π ↔ IsProbDist π := by
  rw [isDiscretePrior_iff, isProbDist_iff]

/-- Prior $g$-vulnerability $V_g(\pi) = \max_{w \in W} \sum_{x \in X} \pi_x g(w, x)$ of a secret
distribution $\pi$ against an adversary with finite nonempty action space $W$ and gain function
$g : W \to X \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def priorGVulnerability [Fintype W] [Nonempty W] [Fintype X]
    (g : W → X → ℝ) (π : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w ↦ ∑ x : X, π x * g w x)

lemma priorGVulnerability_def [Fintype W] [Nonempty W] [Fintype X]
    (g : W → X → ℝ) (π : X → ℝ) :
    priorGVulnerability g π =
      Finset.univ.sup' Finset.univ_nonempty (fun w ↦ ∑ x : X, π x * g w x) := by rfl

@[simp, grind =]
lemma priorGVulnerability_apply [Fintype W] [Nonempty W] [Fintype X]
    (g : W → X → ℝ) (π : X → ℝ) :
    priorGVulnerability g π =
      Finset.univ.sup' Finset.univ_nonempty (fun w ↦ ∑ x : X, π x * g w x) := by rfl

/-- Posterior $g$-vulnerability $V_g(\pi, M) = \sum_{y \in Y} \max_{w \in W} \sum_{x \in X}
\pi_x M_{x, y} g(w, x)$ after observing the output of a discrete channel $M : X \to Y \to
\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def posteriorGVulnerability [Fintype W] [Nonempty W] [Fintype X] [Fintype Y]
    (g : W → X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) : ℝ :=
  ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun w ↦ ∑ x : X, π x * M x y * g w x)

lemma posteriorGVulnerability_def [Fintype W] [Nonempty W] [Fintype X] [Fintype Y]
    (g : W → X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) :
    posteriorGVulnerability g π M =
      ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun w ↦ ∑ x : X, π x * M x y * g w x) := by
  rfl

@[simp, grind =]
lemma posteriorGVulnerability_apply [Fintype W] [Nonempty W] [Fintype X] [Fintype Y]
    (g : W → X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) :
    posteriorGVulnerability g π M =
      ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun w ↦ ∑ x : X, π x * M x y * g w x) := by
  rfl

/-- Multiplicative $g$-leakage $\mathcal{L}_g(\pi, M) = V_g(\pi, M) / V_g(\pi)$ of a discrete
channel $M$ under prior $\pi$ and gain function $g$. -/
@[nolint defsWithUnderscore]
noncomputable def multGLeakage [Fintype W] [Nonempty W] [Fintype X] [Fintype Y]
    (g : W → X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) : ℝ :=
  posteriorGVulnerability g π M / priorGVulnerability g π

lemma multGLeakage_def [Fintype W] [Nonempty W] [Fintype X] [Fintype Y]
    (g : W → X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) :
    multGLeakage g π M = posteriorGVulnerability g π M / priorGVulnerability g π := by rfl

@[simp, grind =]
lemma multGLeakage_apply [Fintype W] [Nonempty W] [Fintype X] [Fintype Y]
    (g : W → X → ℝ) (π : X → ℝ) (M : X → Y → ℝ) :
    multGLeakage g π M = posteriorGVulnerability g π M / priorGVulnerability g π := by rfl

/-- Observing the output of any discrete Markov kernel $M$ never decreases expected gain:
$V_g(\pi) \le V_g(\pi, M)$. -/
theorem priorGVulnerability_le_posteriorGVulnerability [Fintype W] [Nonempty W] [Fintype X]
    [Fintype Y] (g : W → X → ℝ) (π : X → ℝ) {M : X → Y → ℝ} (hM : IsDiscreteMarkovKernel M) :
    priorGVulnerability g π ≤ posteriorGVulnerability g π M := by
  rw [priorGVulnerability_apply, posteriorGVulnerability_apply]
  refine Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦ ?_
  calc
    ∑ x : X, π x * g w x
      = ∑ x : X, π x * (∑ y : Y, M x y) * g w x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hM.sum_eq_one x, mul_one]
    _ = ∑ y : Y, ∑ x : X, π x * M x y * g w x := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_comm
    _ ≤ ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty
          (fun w' ↦ ∑ x : X, π x * M x y * g w' x) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          exact Finset.le_sup' (fun w' ↦ ∑ x : X, π x * M x y * g w' x) (Finset.mem_univ w)

/-- One-try Bayes gain function $\mathrm{bv}(w, x) = \mathbf{1}_{\{w\}}(x)$ rewarding an exact
single-guess reconstruction of the secret $x$. -/
@[nolint defsWithUnderscore]
noncomputable def bayesGain (w x : X) : ℝ :=
  ({w} : Set X).indicator 1 x

lemma bayesGain_def : bayesGain (X := X) = fun w x ↦ ({w} : Set X).indicator 1 x := by rfl

@[grind =]
lemma bayesGain_apply (w x : X) : bayesGain w x = ({w} : Set X).indicator 1 x := by rfl

@[simp, grind =]
lemma bayesGain_self (w : X) : bayesGain w w = 1 := by
  simp [bayesGain_apply]

lemma bayesGain_of_ne {w x : X} (h : x ≠ w) : bayesGain w x = 0 := by
  simp [bayesGain_apply, h]

lemma bayesGain_eq_ite [DecidableEq X] (w x : X) :
    bayesGain w x = if x = w then 1 else 0 := by
  rcases eq_or_ne x w with rfl | h
  · simp
  · simp [bayesGain_of_ne h, h]

lemma bayesGain_nonneg (w x : X) : 0 ≤ bayesGain w x := by
  classical
  rw [bayesGain_eq_ite]
  split_ifs <;> norm_num

@[simp]
lemma sum_mul_bayesGain [Fintype X] (f : X → ℝ) (w : X) :
    ∑ x : X, f x * bayesGain w x = f w := by
  classical
  simp_rw [bayesGain_eq_ite, mul_ite, mul_one, mul_zero]
  simp

/-- Under `bayesGain`, prior vulnerability equals the maximum prior probability $\max_{x \in X}
\pi_x$. -/
theorem priorGVulnerability_bayesGain [Fintype X] [Nonempty X] (π : X → ℝ) :
    priorGVulnerability bayesGain π = Finset.univ.sup' Finset.univ_nonempty π := by
  simp [priorGVulnerability_apply]

/-- Under `bayesGain`, posterior vulnerability equals $\sum_{y \in Y} \max_{x \in X} \pi_x M_{x,y}$.
-/
theorem posteriorGVulnerability_bayesGain [Fintype X] [Nonempty X] [Fintype Y]
    (π : X → ℝ) (M : X → Y → ℝ) :
    posteriorGVulnerability bayesGain π M =
      ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ π x * M x y) := by
  simp [posteriorGVulnerability_apply]

/-- Discrete distribution $\upsilon_S(x) = |S|^{-1} \mathbf{1}_S(x)$ that is uniform over a finite
support set $S \subseteq X$ and zero outside $S$. -/
@[nolint defsWithUnderscore]
noncomputable def uniformSupportPrior (S : Finset X) (x : X) : ℝ :=
  (S : Set X).indicator (fun _ ↦ (S.card : ℝ)⁻¹) x

lemma uniformSupportPrior_def (S : Finset X) :
    uniformSupportPrior S = fun x ↦ (S : Set X).indicator (fun _ ↦ (S.card : ℝ)⁻¹) x := by rfl

@[grind =]
lemma uniformSupportPrior_apply (S : Finset X) (x : X) :
    uniformSupportPrior S x = (S : Set X).indicator (fun _ ↦ (S.card : ℝ)⁻¹) x := by rfl

lemma uniformSupportPrior_of_mem {S : Finset X} {x : X} (hx : x ∈ S) :
    uniformSupportPrior S x = (S.card : ℝ)⁻¹ := by
  simp [uniformSupportPrior_apply, hx]

lemma uniformSupportPrior_of_notMem {S : Finset X} {x : X} (hx : x ∉ S) :
    uniformSupportPrior S x = 0 := by
  simp [uniformSupportPrior_apply, hx]

lemma uniformSupportPrior_eq_ite [DecidableEq X] (S : Finset X) (x : X) :
    uniformSupportPrior S x = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  by_cases hx : x ∈ S
  · simp [uniformSupportPrior_of_mem hx, hx]
  · simp [uniformSupportPrior_of_notMem hx, hx]

@[simp]
lemma uniformSupportPrior_univ [Fintype X] (x : X) :
    uniformSupportPrior (Finset.univ : Finset X) x = (Fintype.card X : ℝ)⁻¹ := by
  simp [uniformSupportPrior_apply]

/-- For any nonempty finite support $S \subseteq X$, `uniformSupportPrior S` is a valid discrete
prior distribution on $X$. -/
theorem isDiscretePrior_uniformSupportPrior [Fintype X] {S : Finset X} (hS : S.Nonempty) :
    IsDiscretePrior (uniformSupportPrior S) := by
  classical
  rw [isDiscretePrior_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [uniformSupportPrior_eq_ite]
    split_ifs <;> positivity
  · simp_rw [uniformSupportPrior_eq_ite]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS))]

/-- Prior one-try vulnerability of the uniform prior on a nonempty finite support $S$ equals
$|S|^{-1}$. -/
theorem priorGVulnerability_bayesGain_uniformSupportPrior [Fintype X] [Nonempty X]
    {S : Finset X} (hS : S.Nonempty) :
    priorGVulnerability bayesGain (uniformSupportPrior S) = (S.card : ℝ)⁻¹ := by
  rw [priorGVulnerability_bayesGain]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · rw [uniformSupportPrior_of_mem hx]
    · rw [uniformSupportPrior_of_notMem hx]
      positivity
  · obtain ⟨x₀, hx₀⟩ := hS
    calc
      (S.card : ℝ)⁻¹ = uniformSupportPrior S x₀ := (uniformSupportPrior_of_mem hx₀).symm
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (uniformSupportPrior S) :=
        Finset.le_sup' (uniformSupportPrior S) (Finset.mem_univ x₀)

private lemma sup'_mul_pos_left {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 < c) (f : ι → ℝ) :
    s.sup' hs (fun i ↦ c * f i) = c * s.sup' hs f := by
  apply le_antisymm
  · refine Finset.sup'_le hs _ fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc.le
  · rw [← le_inv_mul_iff₀ hc]
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    have hle := Finset.le_sup' (fun j ↦ c * f j) hi
    calc
      f i = c⁻¹ * (c * f i) := (inv_mul_cancel_left₀ (ne_of_gt hc) (f i)).symm
      _ ≤ c⁻¹ * s.sup' hs (fun j ↦ c * f j) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)

/-- Posterior one-try vulnerability of the uniform prior on a nonempty finite support $S$ across a
nonnegative channel $M$ equals $|S|^{-1} \sum_{y \in Y} \max_{x \in S} M_{x, y}$. -/
theorem posteriorGVulnerability_bayesGain_uniformSupportPrior [Fintype X] [Nonempty X] [Fintype Y]
    {S : Finset X} (hS : S.Nonempty) {M : X → Y → ℝ} (hM : ∀ x y, 0 ≤ M x y) :
    posteriorGVulnerability bayesGain (uniformSupportPrior S) M =
      (S.card : ℝ)⁻¹ * ∑ y : Y, S.sup' hS (fun x ↦ M x y) := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hinv_pos : (0 : ℝ) < (S.card : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  rw [posteriorGVulnerability_bayesGain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← sup'_mul_pos_left hS hinv_pos]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · rw [uniformSupportPrior_of_mem hx]
      exact Finset.le_sup' (fun x' ↦ (S.card : ℝ)⁻¹ * M x' y) hx
    · rw [uniformSupportPrior_of_notMem hx, zero_mul]
      obtain ⟨x₀, hx₀⟩ := hS
      exact le_trans (mul_nonneg hinv_pos.le (hM x₀ y))
        (Finset.le_sup' (fun x' ↦ (S.card : ℝ)⁻¹ * M x' y) hx₀)
  · refine Finset.sup'_le hS _ fun x hx ↦ ?_
    calc
      (S.card : ℝ)⁻¹ * M x y = uniformSupportPrior S x * M x y := by
        rw [uniformSupportPrior_of_mem hx]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ uniformSupportPrior S x' * M x' y) :=
        Finset.le_sup' (fun x' ↦ uniformSupportPrior S x' * M x' y) (Finset.mem_univ x)

/-- Multiplicative one-try leakage of a nonnegative channel $M$ under the uniform prior on a
nonempty finite support $S$ equals $\sum_{y \in Y} \max_{x \in S} M_{x, y}$. -/
theorem multGLeakage_bayesGain_uniformSupportPrior [Fintype X] [Nonempty X] [Fintype Y]
    {S : Finset X} (hS : S.Nonempty) {M : X → Y → ℝ} (hM : ∀ x y, 0 ≤ M x y) :
    multGLeakage bayesGain (uniformSupportPrior S) M =
      ∑ y : Y, S.sup' hS (fun x ↦ M x y) := by
  have hinv_ne : (S.card : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS))
  rw [multGLeakage_apply, posteriorGVulnerability_bayesGain_uniformSupportPrior hS hM,
    priorGVulnerability_bayesGain_uniformSupportPrior hS, mul_div_cancel_left₀ _ hinv_ne]

end VulnerabilityAndLeakage

/-! ### Discrete Bayes' Capacity, the Miracle Theorem, and Structural Properties -/

section DiscreteBayesCapacity

variable {W X Y Z : Type*}

/-- Discrete Bayes' capacity $\mathcal{C}_{\mathrm{Bayes}}(M) = \sum_{y \in Y} \max_{x \in X}
M_{x, y}$ summing the column maxima of a discrete channel $M : X \to Y \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def discreteBayesCapacity [Fintype X] [Nonempty X] [Fintype Y] (M : X → Y → ℝ) : ℝ :=
  ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ M x y)

lemma discreteBayesCapacity_def [Fintype X] [Nonempty X] [Fintype Y] :
    discreteBayesCapacity (X := X) (Y := Y) =
      fun M ↦ ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ M x y) := by rfl

@[simp, grind =]
lemma discreteBayesCapacity_apply [Fintype X] [Nonempty X] [Fintype Y] (M : X → Y → ℝ) :
    discreteBayesCapacity M = ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ M x y) := by
  rfl

/-- Under the full-support uniform prior `uniformSupportPrior Finset.univ` and one-try gain
`bayesGain`, multiplicative leakage equals `discreteBayesCapacity M`. -/
theorem multGLeakage_bayesGain_uniform_univ_eq_discreteBayesCapacity
    [Fintype X] [Nonempty X] [Fintype Y] (M : X → Y → ℝ) :
    multGLeakage bayesGain (uniformSupportPrior (Finset.univ : Finset X)) M =
      discreteBayesCapacity M := by
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_pos : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  rw [multGLeakage_apply, posteriorGVulnerability_bayesGain,
    priorGVulnerability_bayesGain_uniformSupportPrior Finset.univ_nonempty, Finset.card_univ]
  have hpost : (∑ y : Y, Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ uniformSupportPrior (Finset.univ : Finset X) x * M x y)) =
      (Fintype.card X : ℝ)⁻¹ * discreteBayesCapacity M := by
    rw [discreteBayesCapacity_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [uniformSupportPrior_univ]
    exact sup'_mul_pos_left Finset.univ_nonempty hinv_pos (fun x ↦ M x y)
  rw [hpost, mul_div_cancel_left₀ _ (ne_of_gt hinv_pos)]

/-- Division-free form of the Miracle Theorem: for any nonnegative weights $\pi$, nonnegative
channel $M$, and nonnegative gain $g$, posterior $g$-vulnerability is bounded by prior
$g$-vulnerability times `discreteBayesCapacity M`. -/
theorem posteriorGVulnerability_le_mul_capacity
    [Fintype W] [Nonempty W] [Fintype X] [Nonempty X] [Fintype Y]
    {g : W → X → ℝ} {π : X → ℝ} {M : X → Y → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hM : ∀ x y, 0 ≤ M x y) (hg : ∀ w x, 0 ≤ g w x) :
    posteriorGVulnerability g π M ≤ priorGVulnerability g π * discreteBayesCapacity M := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [posteriorGVulnerability_apply, discreteBayesCapacity_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦ ?_
  have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ M x y) :=
    le_trans (hM x₀ y) (Finset.le_sup' (fun x ↦ M x y) (Finset.mem_univ x₀))
  calc
    ∑ x : X, π x * M x y * g w x
      ≤ ∑ x : X, (π x * g w x) * Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ M x' y) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [show π x * M x y * g w x = (π x * g w x) * M x y by ring]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun x' ↦ M x' y) (Finset.mem_univ x))
            (mul_nonneg (hπ x) (hg w x))
    _ = (∑ x : X, π x * g w x) * Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ M x' y) := by
          rw [← Finset.sum_mul]
    _ ≤ priorGVulnerability g π * Finset.univ.sup' Finset.univ_nonempty (fun x' ↦ M x' y) := by
          exact mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun w' ↦ ∑ x : X, π x * g w' x) (Finset.mem_univ w)) hsup_nonneg

/-- Miracle Theorem (Alvim et al.): discrete Bayes' capacity upper-bounds multiplicative
$g$-leakage over every discrete prior $\pi$ and every nonnegative gain function $g$ with positive
prior vulnerability. -/
theorem multGLeakage_le_discreteBayesCapacity
    [Fintype W] [Nonempty W] [Fintype X] [Nonempty X] [Fintype Y]
    {g : W → X → ℝ} {π : X → ℝ} {M : X → Y → ℝ}
    (hπ : IsDiscretePrior π) (hM : ∀ x y, 0 ≤ M x y) (hg : ∀ w x, 0 ≤ g w x)
    (hV : 0 < priorGVulnerability g π) :
    multGLeakage g π M ≤ discreteBayesCapacity M := by
  rw [multGLeakage_apply, div_le_iff₀ hV, mul_comm]
  exact posteriorGVulnerability_le_mul_capacity hπ.1 hM hg

/-- Tightness of the Miracle Theorem: for every channel $M : X \to Y \to \mathbb{R}$, there exists
a discrete prior $\pi$ with positive prior one-try vulnerability whose multiplicative one-try
leakage achieves `discreteBayesCapacity M`. -/
theorem exists_multGLeakage_eq_discreteBayesCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (M : X → Y → ℝ) :
    ∃ π : X → ℝ, IsDiscretePrior π ∧ 0 < priorGVulnerability bayesGain π ∧
      multGLeakage bayesGain π M = discreteBayesCapacity M := by
  refine ⟨uniformSupportPrior (Finset.univ : Finset X),
    isDiscretePrior_uniformSupportPrior Finset.univ_nonempty, ?_,
    multGLeakage_bayesGain_uniform_univ_eq_discreteBayesCapacity M⟩
  rw [priorGVulnerability_bayesGain_uniformSupportPrior Finset.univ_nonempty, Finset.card_univ]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- Pre-processing a kernel $D : Y \to Z \to \mathbb{R}$ by `detChannelOfFun f` for a surjective
map $f : X \to Y$ preserves discrete Bayes' capacity. -/
theorem discreteBayesCapacity_compKernel_detChannelOfFun
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
    {f : X → Y} (hf : Function.Surjective f) (D : Y → Z → ℝ) :
    discreteBayesCapacity (compKernel (detChannelOfFun f) D) = discreteBayesCapacity D := by
  rw [discreteBayesCapacity_apply, discreteBayesCapacity_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp_rw [compKernel_detChannelOfFun_apply]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    exact Finset.le_sup' (fun y ↦ D y z) (Finset.mem_univ (f x))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ ?_
    obtain ⟨x, rfl⟩ := hf y
    exact Finset.le_sup' (fun x' ↦ D (f x') z) (Finset.mem_univ x)

/-- Pre-processing a channel $D$ by any deterministic channel $C$ with no zero columns preserves
discrete Bayes' capacity: $\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) =
\mathcal{C}_{\mathrm{Bayes}}(D)$. -/
theorem discreteBayesCapacity_compKernel_of_isDeterministicChannel
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
    {C : X → Y → ℝ} (hC : IsDeterministicChannel C) (hno0 : HasNoZeroColumns C)
    (D : Y → Z → ℝ) :
    discreteBayesCapacity (compKernel C D) = discreteBayesCapacity D := by
  obtain ⟨f, rfl⟩ := isDeterministicChannel_iff_exists_detChannelOfFun.mp hC
  exact discreteBayesCapacity_compKernel_detChannelOfFun
    (hasNoZeroColumns_detChannelOfFun_iff.mp hno0) D

/-- Canonical channel $M_{\mathbf{1}} : X \to \mathrm{Unit} \to \mathbb{R}$ consisting of a single
column of $1$s that leaks no information about the secret $x \in X$. -/
@[nolint defsWithUnderscore]
def leakNothingChannel (X : Type*) : X → Unit → ℝ :=
  fun _ _ ↦ 1

lemma leakNothingChannel_def (X : Type*) :
    leakNothingChannel X = fun _ _ ↦ 1 := by rfl

@[simp, grind =]
lemma leakNothingChannel_apply (X : Type*) (x : X) (u : Unit) :
    leakNothingChannel X x u = 1 := by rfl

/-- `leakNothingChannel X` is a discrete Markov kernel. -/
theorem isDiscreteMarkovKernel_leakNothingChannel (X : Type*) :
    IsDiscreteMarkovKernel (leakNothingChannel X) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp⟩

/-- Canonical channel $M_{\mathbf{0}} : X \to X \to \mathbb{R}$ given by the identity kernel
`idKernel`, which leaks the secret $x \in X$ completely. -/
@[nolint defsWithUnderscore]
noncomputable def leakEverythingChannel (X : Type*) : X → X → ℝ :=
  idKernel

lemma leakEverythingChannel_def (X : Type*) :
    leakEverythingChannel X = idKernel := by rfl

@[simp, grind =]
lemma leakEverythingChannel_apply (X : Type*) (x y : X) :
    leakEverythingChannel X x y = idKernel x y := by rfl

/-- `leakEverythingChannel X` is a discrete Markov kernel on any finite domain $X$. -/
theorem isDiscreteMarkovKernel_leakEverythingChannel (X : Type*) [Fintype X] :
    IsDiscreteMarkovKernel (leakEverythingChannel X) :=
  isDiscreteMarkovKernel_idKernel

/-- Any input-independent channel whose identical rows sum to $1$ has discrete Bayes' capacity $1$.
-/
theorem discreteBayesCapacity_const_row (X : Type*) [Fintype X] [Nonempty X] [Fintype Y]
    {p : Y → ℝ} (hp : ∑ y : Y, p y = 1) :
    discreteBayesCapacity (fun (_ : X) y ↦ p y) = 1 := by
  simpa [discreteBayesCapacity_apply] using hp

/-- The single-column leak-nothing channel $M_{\mathbf{1}}$ has discrete Bayes' capacity $1$. -/
theorem discreteBayesCapacity_leakNothingChannel (X : Type*) [Fintype X] [Nonempty X] :
    discreteBayesCapacity (leakNothingChannel X) = 1 :=
  discreteBayesCapacity_const_row X (by simp)

/-- The identity leak-everything channel $M_{\mathbf{0}}$ on a finite nonempty domain $X$ has
discrete Bayes' capacity $|X|$. -/
theorem discreteBayesCapacity_leakEverythingChannel (X : Type*) [Fintype X] [Nonempty X] :
    discreteBayesCapacity (leakEverythingChannel X) = Fintype.card X := by
  rw [discreteBayesCapacity_apply]
  have hcol : ∀ y : X,
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ leakEverythingChannel X x y) = 1 := fun y ↦ by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
      rw [leakEverythingChannel_apply]
      rcases eq_or_ne x y with rfl | hne
      · simp
      · simp [idKernel_of_ne hne]
    · calc
        (1 : ℝ) = leakEverythingChannel X y y := by simp
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ leakEverythingChannel X x y) :=
          Finset.le_sup' (fun x ↦ leakEverythingChannel X x y) (Finset.mem_univ y)
  simp_rw [hcol]
  simp

/-- Every discrete Markov kernel $M : X \to Y \to \mathbb{R}$ on a finite nonempty domain $X$ has
discrete Bayes' capacity at least $1$. -/
theorem one_le_discreteBayesCapacity [Fintype X] [Nonempty X] [Fintype Y]
    {M : X → Y → ℝ} (hM : IsDiscreteMarkovKernel M) :
    1 ≤ discreteBayesCapacity M := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [← hM.sum_eq_one x₀, discreteBayesCapacity_apply]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  exact Finset.le_sup' (fun x ↦ M x y) (Finset.mem_univ x₀)

/-- Every discrete Markov kernel $M : X \to Y \to \mathbb{R}$ on a finite nonempty domain $X$ has
discrete Bayes' capacity at most $|X|$. -/
theorem discreteBayesCapacity_le_card [Fintype X] [Nonempty X] [Fintype Y]
    {M : X → Y → ℝ} (hM : IsDiscreteMarkovKernel M) :
    discreteBayesCapacity M ≤ Fintype.card X := by
  rw [discreteBayesCapacity_apply]
  calc
    ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ M x y)
      ≤ ∑ y : Y, ∑ x : X, M x y := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
          exact Finset.single_le_sum (fun x' _ ↦ hM.nonneg x' y) (Finset.mem_univ x)
    _ = ∑ x : X, ∑ y : Y, M x y := Finset.sum_comm
    _ = Fintype.card X := by simp [hM.sum_eq_one]

/-- Domain restriction $C_S : S \to Y \to \mathbb{R}$ of a channel $C : X \to Y \to \mathbb{R}$ to
a subset $S \subseteq X$ of secrets. -/
@[nolint defsWithUnderscore]
def restrictChannel (S : Set X) (C : X → Y → ℝ) : S → Y → ℝ :=
  fun x y ↦ C x.1 y

lemma restrictChannel_def (S : Set X) (C : X → Y → ℝ) :
    restrictChannel S C = fun x y ↦ C x.1 y := by rfl

@[simp, grind =]
lemma restrictChannel_apply (S : Set X) (C : X → Y → ℝ) (x : S) (y : Y) :
    restrictChannel S C x y = C x.1 y := by rfl

/-- Restricting a discrete Markov kernel to any subset of secrets yields a discrete Markov kernel.
-/
theorem isDiscreteMarkovKernel_restrictChannel [Fintype Y] (S : Set X) {C : X → Y → ℝ}
    (hC : IsDiscreteMarkovKernel C) :
    IsDiscreteMarkovKernel (restrictChannel S C) :=
  fun x ↦ hC x.1

/-- Monotonicity of discrete Bayes' capacity in the secret domain: $S \subseteq S'$ implies
$\mathcal{C}_{\mathrm{Bayes}}(C_S) \le \mathcal{C}_{\mathrm{Bayes}}(C_{S'})$. -/
theorem discreteBayesCapacity_restrictChannel_mono {S S' : Set X}
    [Fintype S] [Nonempty S] [Fintype S'] [Nonempty S'] [Fintype Y]
    (hSS' : S ⊆ S') (C : X → Y → ℝ) :
    discreteBayesCapacity (restrictChannel S C) ≤
      discreteBayesCapacity (restrictChannel S' C) := by
  rw [discreteBayesCapacity_apply, discreteBayesCapacity_apply]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
  let x' : S' := ⟨x.1, hSS' x.2⟩
  exact Finset.le_sup' (fun u : S' ↦ restrictChannel S' C u y) (Finset.mem_univ x')

/-- Discrete Bayes' capacity of a channel $C : X \to Y \to \mathbb{R}$ restricted to a nonempty
finite secret `Finset` $S \subseteq X$. -/
@[nolint defsWithUnderscore]
def discreteBayesCapacityOn [Fintype Y] (S : Finset X) (hS : S.Nonempty) (C : X → Y → ℝ) : ℝ :=
  ∑ y : Y, S.sup' hS (fun x ↦ C x y)

lemma discreteBayesCapacityOn_def [Fintype Y] (S : Finset X) (hS : S.Nonempty) :
    discreteBayesCapacityOn (Y := Y) S hS = fun C ↦ ∑ y : Y, S.sup' hS (fun x ↦ C x y) := by rfl

@[simp, grind =]
lemma discreteBayesCapacityOn_apply [Fintype Y] (S : Finset X) (hS : S.Nonempty)
    (C : X → Y → ℝ) :
    discreteBayesCapacityOn S hS C = ∑ y : Y, S.sup' hS (fun x ↦ C x y) := by rfl

/-- Set-difference column-max decomposition $\mathcal{C}_{\mathrm{Bayes}}(C_{S'}) = \sum_{y \in Y}
\max\{\max_{x \in S} C_{x, y}, \max_{x \in S' \setminus S} C_{x, y}\}$ for $S \subseteq S'$ with
nonempty complement $S' \setminus S$. -/
theorem discreteBayesCapacityOn_eq_sum_max_sdiff [DecidableEq X] [Fintype Y]
    {S S' : Finset X} (hS : S.Nonempty) (hS' : S'.Nonempty) (hdiff : (S' \ S).Nonempty)
    (hSS' : S ⊆ S') (C : X → Y → ℝ) :
    discreteBayesCapacityOn S' hS' C =
      ∑ y : Y, max (S.sup' hS (fun x ↦ C x y)) ((S' \ S).sup' hdiff (fun x ↦ C x y)) := by
  rw [discreteBayesCapacityOn_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  apply le_antisymm
  · refine Finset.sup'_le hS' _ fun x hx' ↦ ?_
    by_cases hx : x ∈ S
    · exact le_max_of_le_left (Finset.le_sup' (fun u ↦ C u y) hx)
    · exact le_max_of_le_right
        (Finset.le_sup' (fun u ↦ C u y) (Finset.mem_sdiff.mpr ⟨hx', hx⟩))
  · refine max_le ?_ ?_
    · exact Finset.sup'_mono (fun u ↦ C u y) hSS' hS
    · exact Finset.sup'_mono (fun u ↦ C u y) Finset.sdiff_subset hdiff

/-- Monotonicity of `discreteBayesCapacityOn` with respect to `Finset` inclusion $S \subseteq S'$.
-/
theorem discreteBayesCapacityOn_mono [Fintype Y] {S S' : Finset X}
    (hS : S.Nonempty) (hS' : S'.Nonempty) (hSS' : S ⊆ S') (C : X → Y → ℝ) :
    discreteBayesCapacityOn S hS C ≤ discreteBayesCapacityOn S' hS' C := by
  rw [discreteBayesCapacityOn_apply, discreteBayesCapacityOn_apply]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  exact Finset.sup'_mono (fun x ↦ C x y) hSS' hS

/-- Data processing inequality (post-processing) for discrete Bayes' capacity: composing any
channel $C : X \to Y \to \mathbb{R}$ on the right with a discrete Markov kernel $D : Y \to Z \to
\mathbb{R}$ satisfies $\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) \le
\mathcal{C}_{\mathrm{Bayes}}(C)$. -/
theorem discreteBayesCapacity_compKernel_le_left
    [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]
    (C : X → Y → ℝ) {D : Y → Z → ℝ} (hD : IsDiscreteMarkovKernel D) :
    discreteBayesCapacity (compKernel C D) ≤ discreteBayesCapacity C := by
  rw [discreteBayesCapacity_apply, discreteBayesCapacity_apply]
  calc
    ∑ z : Z, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ compKernel C D x z)
      ≤ ∑ z : Z, ∑ y : Y,
          Finset.univ.sup' Finset.univ_nonempty (fun x ↦ C x y) * D y z := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
          rw [compKernel_apply]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun x' ↦ C x' y) (Finset.mem_univ x)) (hD.nonneg y z)
    _ = ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ C x y) * (∑ z : Z, D y z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = ∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x ↦ C x y) := by
          simp [hD.sum_eq_one]

/-- Pre-processing inequality for discrete Bayes' capacity: composing a discrete Markov kernel
$C : X \to Y \to \mathbb{R}$ on the left of any channel $D : Y \to Z \to \mathbb{R}$ satisfies
$\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) \le \mathcal{C}_{\mathrm{Bayes}}(D)$. -/
theorem discreteBayesCapacity_compKernel_le_right
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
    {C : X → Y → ℝ} (hC : IsDiscreteMarkovKernel C) (D : Y → Z → ℝ) :
    discreteBayesCapacity (compKernel C D) ≤ discreteBayesCapacity D := by
  rw [discreteBayesCapacity_apply, discreteBayesCapacity_apply]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
  rw [compKernel_apply]
  calc
    ∑ y : Y, C x y * D y z
      ≤ ∑ y : Y, C x y * Finset.univ.sup' Finset.univ_nonempty (fun y' ↦ D y' z) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun y' ↦ D y' z) (Finset.mem_univ y)) (hC.nonneg x y)
    _ = (∑ y : Y, C x y) * Finset.univ.sup' Finset.univ_nonempty (fun y' ↦ D y' z) := by
          rw [← Finset.sum_mul]
    _ = Finset.univ.sup' Finset.univ_nonempty (fun y' ↦ D y' z) := by
          rw [hC.sum_eq_one x, one_mul]

/-- Two-sided composition bound $\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) \le
\min\{\mathcal{C}_{\mathrm{Bayes}}(C), \mathcal{C}_{\mathrm{Bayes}}(D)\}$ for discrete Markov
kernels $C$ and $D$. -/
theorem discreteBayesCapacity_compKernel_le_min
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
    {C : X → Y → ℝ} (hC : IsDiscreteMarkovKernel C)
    {D : Y → Z → ℝ} (hD : IsDiscreteMarkovKernel D) :
    discreteBayesCapacity (compKernel C D) ≤
      min (discreteBayesCapacity C) (discreteBayesCapacity D) :=
  le_min (discreteBayesCapacity_compKernel_le_left C hD)
    (discreteBayesCapacity_compKernel_le_right hC D)

/-! ### Reconstruction Risk for Federated Learning with DP-SGD and Safety Ordering -/

/-- For a DP-SGD system factored into a surjective deterministic pre-processing `detChannelOfFun
preproc` followed by a noise-adding mechanism $D$, the full-support one-try reconstruction risk
equals $\mathcal{C}_{\mathrm{Bayes}}(D)$. -/
theorem multGLeakage_uniform_univ_compKernel_det
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
    {preproc : X → Y} (hsurj : Function.Surjective preproc) (D : Y → Z → ℝ) :
    multGLeakage bayesGain (uniformSupportPrior (Finset.univ : Finset X))
        (compKernel (detChannelOfFun preproc) D) =
      discreteBayesCapacity D := by
  rw [multGLeakage_bayesGain_uniform_univ_eq_discreteBayesCapacity,
    discreteBayesCapacity_compKernel_detChannelOfFun hsurj]

/-- General channel form of federated learning reconstruction risk: for any deterministic
pre-processing channel $C$ with no zero columns followed by $D$, full-support one-try
multiplicative leakage equals $\mathcal{C}_{\mathrm{Bayes}}(D)$. -/
theorem multGLeakage_uniform_univ_compKernel_of_isDet
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
    {C : X → Y → ℝ} (hC : IsDeterministicChannel C) (hno0 : HasNoZeroColumns C)
    (D : Y → Z → ℝ) :
    multGLeakage bayesGain (uniformSupportPrior (Finset.univ : Finset X)) (compKernel C D) =
      discreteBayesCapacity D := by
  rw [multGLeakage_bayesGain_uniform_univ_eq_discreteBayesCapacity,
    discreteBayesCapacity_compKernel_of_isDeterministicChannel hC hno0]

/-- Support-restricted reconstruction risk: if a deterministic pre-processing `preproc` maps a
nonempty feasible secret support $S \subseteq X$ surjectively onto the intermediate domain $Y$ of a
nonnegative noise mechanism $D$, then the one-try multiplicative leakage under
`uniformSupportPrior S` equals $\mathcal{C}_{\mathrm{Bayes}}(D)$. -/
theorem multGLeakage_uniformSupportPrior_compKernel_det
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
    {S : Finset X} (hS : S.Nonempty) {preproc : X → Y}
    (hsurj : ∀ y : Y, ∃ x ∈ S, preproc x = y)
    {D : Y → Z → ℝ} (hD : ∀ y z, 0 ≤ D y z) :
    multGLeakage bayesGain (uniformSupportPrior S) (compKernel (detChannelOfFun preproc) D) =
      discreteBayesCapacity D := by
  have hCD : ∀ x z, 0 ≤ compKernel (detChannelOfFun preproc) D x z := fun x z ↦ by
    rw [compKernel_detChannelOfFun_apply]
    exact hD (preproc x) z
  rw [multGLeakage_bayesGain_uniformSupportPrior hS hCD, discreteBayesCapacity_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp_rw [compKernel_detChannelOfFun_apply]
  apply le_antisymm
  · refine Finset.sup'_le hS _ fun x _ ↦ ?_
    exact Finset.le_sup' (fun y ↦ D y z) (Finset.mem_univ (preproc x))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hsurj y
    exact Finset.le_sup' (fun x' ↦ D (preproc x') z) hx

/-- Strict safety ordering against reconstruction threats for discrete mechanisms defined on a
common finite nonempty secret domain $X$: $M$ is safer than $M'$ iff
$\mathcal{C}_{\mathrm{Bayes}}(M) < \mathcal{C}_{\mathrm{Bayes}}(M')$. -/
@[nolint defsWithUnderscore]
def IsSaferDiscrete [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]
    (M : X → Y → ℝ) (M' : X → Z → ℝ) : Prop :=
  discreteBayesCapacity M < discreteBayesCapacity M'

lemma isSaferDiscrete_def [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]
    (M : X → Y → ℝ) (M' : X → Z → ℝ) :
    IsSaferDiscrete M M' = (discreteBayesCapacity M < discreteBayesCapacity M') := by rfl

@[simp, grind =]
lemma isSaferDiscrete_iff [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]
    {M : X → Y → ℝ} {M' : X → Z → ℝ} :
    IsSaferDiscrete M M' ↔ discreteBayesCapacity M < discreteBayesCapacity M' := Iff.rfl

lemma IsSaferDiscrete.irrefl [Fintype X] [Nonempty X] [Fintype Y] (M : X → Y → ℝ) :
    ¬ IsSaferDiscrete M M :=
  lt_irrefl (discreteBayesCapacity M)

lemma IsSaferDiscrete.asymm [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]
    {M : X → Y → ℝ} {M' : X → Z → ℝ} (h : IsSaferDiscrete M M') :
    ¬ IsSaferDiscrete M' M :=
  lt_asymm h

lemma IsSaferDiscrete.trans {Z₁ Z₂ Z₃ : Type*} [Fintype X] [Nonempty X]
    [Fintype Z₁] [Fintype Z₂] [Fintype Z₃]
    {M₁ : X → Z₁ → ℝ} {M₂ : X → Z₂ → ℝ} {M₃ : X → Z₃ → ℝ}
    (h₁₂ : IsSaferDiscrete M₁ M₂) (h₂₃ : IsSaferDiscrete M₂ M₃) :
    IsSaferDiscrete M₁ M₃ :=
  lt_trans h₁₂ h₂₃

/-- Comparing two DP-SGD mechanisms sharing a common deterministic pre-processing channel $C$ with
no zero columns reduces strictly to comparing their noise-adding post-processing mechanisms $D_1$
and $D_2$. -/
theorem isSaferDiscrete_compKernel_iff {Z₁ Z₂ : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z₁] [Fintype Z₂]
    {C : X → Y → ℝ} (hC : IsDeterministicChannel C) (hno0 : HasNoZeroColumns C)
    (D₁ : Y → Z₁ → ℝ) (D₂ : Y → Z₂ → ℝ) :
    IsSaferDiscrete (compKernel C D₁) (compKernel C D₂) ↔ IsSaferDiscrete D₁ D₂ := by
  simp only [isSaferDiscrete_iff,
    discreteBayesCapacity_compKernel_of_isDeterministicChannel hC hno0]

end DiscreteBayesCapacity

/-! ### Concrete Separation Examples and Hypothesis Sharpness -/

section NonVacuityAndSharpness

/-- On any finite nontrivial secret space $X$, `leakNothingChannel X` is strictly safer than
`leakEverythingChannel X`. -/
theorem isSaferDiscrete_leakNothing_leakEverything (X : Type*) [Fintype X] [Nontrivial X] :
    IsSaferDiscrete (leakNothingChannel X) (leakEverythingChannel X) := by
  rw [isSaferDiscrete_iff, discreteBayesCapacity_leakNothingChannel,
    discreteBayesCapacity_leakEverythingChannel]
  exact Nat.one_lt_cast.mpr Fintype.one_lt_card

/-- Concrete separation on binary secrets `Fin 2`: `leakNothingChannel (Fin 2)` is strictly safer
than `leakEverythingChannel (Fin 2)`. -/
theorem isSaferDiscrete_leakNothing_leakEverything_fin_two :
    IsSaferDiscrete (leakNothingChannel (Fin 2)) (leakEverythingChannel (Fin 2)) :=
  isSaferDiscrete_leakNothing_leakEverything (Fin 2)

/-- Sharpness of the `HasNoZeroColumns` hypothesis: a deterministic channel with an all-zero column
need not preserve discrete Bayes' capacity under composition. -/
theorem exists_isDetChannel_compKernel_ne :
    ∃ (C D : Fin 2 → Fin 2 → ℝ),
      IsDeterministicChannel C ∧ IsDiscreteMarkovKernel D ∧
        discreteBayesCapacity (compKernel C D) ≠ discreteBayesCapacity D := by
  refine ⟨detChannelOfFun (fun _ : Fin 2 ↦ (0 : Fin 2)), leakEverythingChannel (Fin 2),
    isDeterministicChannel_detChannelOfFun _, isDiscreteMarkovKernel_leakEverythingChannel (Fin 2),
    ?_⟩
  have hcomp : compKernel (detChannelOfFun (fun _ : Fin 2 ↦ (0 : Fin 2)))
      (leakEverythingChannel (Fin 2)) = fun _ y ↦ idKernel (0 : Fin 2) y :=
    compKernel_detChannelOfFun _ _
  rw [hcomp, discreteBayesCapacity_const_row (Fin 2) (isDiscreteMarkovKernel_idKernel.sum_eq_one 0),
    discreteBayesCapacity_leakEverythingChannel]
  norm_num

end NonVacuityAndSharpness

end Papers.arxiv_2502_04045
