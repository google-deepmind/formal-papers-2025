module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naokant Deo, Sandeep Kumar, "Durrmeyer type
   operators linked with Boas-Buck type polynomials", arXiv:2503.02243,
   https://arxiv.org/abs/2503.02243. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02243.Korovkin

/-!
# Weighted Approximation in $C_B^*[0, \infty)$

This module formalizes Section 4 of `arXiv:2503.02243v1`: the quadratic-growth and
weighted-convergent function spaces $C_B^{x^2}[0, \infty)$ and $C_B^*[0, \infty)$, the weighted norm
$\|\cdot\|_{x^2}$, the weighted modulus of continuity $\vartheta(f, \delta)$ with its
monotonicity, vanishing, and subadditivity properties, the weighted Korovkin convergence theorem
(Theorem 4.1), and the higher-weight convergence corollary (Corollary 4.1). All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_02243.MemQuadGrowth`, `Papers.arxiv_2503_02243.MemWeightedConv`,
  `Papers.arxiv_2503_02243.weightedNorm`, `Papers.arxiv_2503_02243.weightedModulus`:
  quadratic-growth and weighted-convergent function spaces $C_B^{x^2}[0, \infty)$ and
  $C_B^*[0, \infty)$, weighted norm $\|\cdot\|_{x^2}$, and weighted modulus $\vartheta(f, \delta)$.
* `Papers.arxiv_2503_02243.weightedModulus_nonneg`,
  `Papers.arxiv_2503_02243.weightedModulus_mono`,
  `Papers.arxiv_2503_02243.tendsto_weightedModulus_zero`,
  `Papers.arxiv_2503_02243.weightedModulus_nat_mul_le`,
  `Papers.arxiv_2503_02243.weightedModulus_mul_le_one_add`: properties of $\vartheta(f, \delta)$.
* `Papers.arxiv_2503_02243.tendsto_weightedNorm_boasBuckDurrmeyerOp_monomial`,
  `Papers.arxiv_2503_02243.tendsto_weightedNorm_boasBuckDurrmeyerOp`: weighted Korovkin
  convergence on $C_B^*[0, \infty)$ (Theorem 4.1).
* `Papers.arxiv_2503_02243.tendsto_higherWeightedNorm_boasBuckDurrmeyerOp`: convergence in the
  $(1 + x^2)^{1 + \alpha}$-weighted norm for $\alpha > 0$ (Corollary 4.1).

## Source correspondence

* Section 4, Eq. (4.1) and lines 316-324: `MemQuadGrowth`, `MemWeightedConv`, `weightedNorm`,
  `weightedModulus` (with outer absolute value `|f (x + h) - f x|` restored in Eq. (4.1)), and
  its monotonicity, vanishing, and subadditivity properties.
* Section 4, Theorem 4.1 (lines 325-347): `tendsto_weightedNorm_boasBuckDurrmeyerOp_monomial` and
  `tendsto_weightedNorm_boasBuckDurrmeyerOp`.
* Section 4, Corollary 4.1 (lines 348-361): `tendsto_higherWeightedNorm_boasBuckDurrmeyerOp`.
-/

public section

namespace Papers.arxiv_2503_02243

open scoped Topology NNReal Nat
open Filter MeasureTheory Set

/-! ### Section 4: Weighted Function Spaces $C_B^{x^2}[0, \infty)$ and $C_B^*[0, \infty)$ -/

/-- Membership in $C_B^{x^2}[0, \infty)$: $f$ is continuous on $[0, \infty)$ and satisfies
$|f(x)| \le K (1 + x^2)$ for all $x \ge 0$ and some constant $K \ge 0$. -/
@[expose, nolint defsWithUnderscore] def MemQuadGrowth (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ K * (1 + x ^ 2)

/-- Membership in $C_B^*[0, \infty)$: $f \in C_B^{x^2}[0, \infty)$ and
$\lim_{x \to \infty} f(x) / (1 + x^2)$ exists in $\mathbb{R}$. -/
@[expose, nolint defsWithUnderscore] def MemWeightedConv (f : ℝ → ℝ) : Prop :=
  MemQuadGrowth f ∧ ∃ L : ℝ, Tendsto (fun x : ℝ ↦ f x / (1 + x ^ 2)) atTop (𝓝 L)

/-- Weighted supremum norm $\|f\|_{x^2} = \sup_{x \in [0, \infty)} \frac{|f(x)|}{1 + x^2}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def weightedNorm (f : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ if 0 ≤ x then |f x| / (1 + x ^ 2) else 0)

lemma memQuadGrowth_def (f : ℝ → ℝ) :
    MemQuadGrowth f =
      (ContinuousOn f (Ici 0) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ K * (1 + x ^ 2)) := rfl

@[simp, grind =]
lemma memQuadGrowth_iff {f : ℝ → ℝ} :
    MemQuadGrowth f ↔
      ContinuousOn f (Ici 0) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ K * (1 + x ^ 2) :=
  Iff.rfl

lemma memWeightedConv_def (f : ℝ → ℝ) :
    MemWeightedConv f =
      (MemQuadGrowth f ∧ ∃ L : ℝ, Tendsto (fun x : ℝ ↦ f x / (1 + x ^ 2)) atTop (𝓝 L)) := rfl

@[simp, grind =]
lemma memWeightedConv_iff {f : ℝ → ℝ} :
    MemWeightedConv f ↔
      MemQuadGrowth f ∧ ∃ L : ℝ, Tendsto (fun x : ℝ ↦ f x / (1 + x ^ 2)) atTop (𝓝 L) :=
  Iff.rfl

lemma weightedNorm_def (f : ℝ → ℝ) :
    weightedNorm f =
      sSup (Set.range fun x : ℝ ↦ if 0 ≤ x then |f x| / (1 + x ^ 2) else 0) := rfl

private lemma bddAbove_weightedNorm_of_bound {f : ℝ → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x : ℝ, 0 ≤ x → |f x| ≤ K * (1 + x ^ 2)) :
    BddAbove (Set.range fun x : ℝ ↦ if 0 ≤ x then |f x| / (1 + x ^ 2) else 0) := by
  refine ⟨K, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only; split_ifs with hx
  · exact (div_le_iff₀ (by positivity : 0 < 1 + x ^ 2)).mpr (hK x hx)
  · exact hK0

private lemma bddAbove_weightedNorm_range {f : ℝ → ℝ} (hf : MemQuadGrowth f) :
    BddAbove (Set.range fun x : ℝ ↦ if 0 ≤ x then |f x| / (1 + x ^ 2) else 0) :=
  let ⟨_, _, hK0, hK⟩ := hf; bddAbove_weightedNorm_of_bound hK0 hK

/-- Nonnegativity of `weightedNorm f`. -/
theorem weightedNorm_nonneg (f : ℝ → ℝ) : 0 ≤ weightedNorm f := by
  by_cases hbdd : BddAbove (Set.range fun x : ℝ ↦ if 0 ≤ x then |f x| / (1 + x ^ 2) else 0)
  · exact le_csSup hbdd ⟨-1, ite_eq_right_iff.mpr fun h ↦ by linarith⟩
  · exact (Real.sSup_of_not_bddAbove hbdd).ge

/-- Weighted ratio bound $|f(x)| / (1 + x^2) \le \|f\|_{x^2}$ for $f \in C_B^{x^2}[0, \infty)$
and $x \ge 0$. -/
theorem abs_div_one_add_sq_le_weightedNorm {f : ℝ → ℝ} (hf : MemQuadGrowth f) {x : ℝ}
    (hx : 0 ≤ x) : |f x| / (1 + x ^ 2) ≤ weightedNorm f :=
  le_csSup (bddAbove_weightedNorm_range hf) ⟨x, ite_eq_left_iff.mpr fun h ↦ absurd hx h⟩

/-- Pointwise quadratic growth bound $|f(x)| \le \|f\|_{x^2} (1 + x^2)$ for
$f \in C_B^{x^2}[0, \infty)$ and $x \ge 0$. -/
theorem abs_le_weightedNorm_mul {f : ℝ → ℝ} (hf : MemQuadGrowth f) {x : ℝ} (hx : 0 ≤ x) :
    |f x| ≤ weightedNorm f * (1 + x ^ 2) :=
  (div_le_iff₀ (by positivity : 0 < 1 + x ^ 2)).mp (abs_div_one_add_sq_le_weightedNorm hf hx)

/-- Triangle inequality $\|f + g\|_{x^2} \le \|f\|_{x^2} + \|g\|_{x^2}$ on
$C_B^{x^2}[0, \infty)$. -/
theorem weightedNorm_add_le {f g : ℝ → ℝ} (hf : MemQuadGrowth f) (hg : MemQuadGrowth g) :
    weightedNorm (fun x ↦ f x + g x) ≤ weightedNorm f + weightedNorm g := by
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩; dsimp only; split_ifs with hx
  · have h1 := abs_div_one_add_sq_le_weightedNorm hf hx
    have h2 := abs_div_one_add_sq_le_weightedNorm hg hx
    have htri := div_le_div_of_nonneg_right (abs_add_le (f x) (g x)) (by positivity : 0 ≤ 1 + x ^ 2)
    rw [add_div] at htri; linarith
  · exact add_nonneg (weightedNorm_nonneg f) (weightedNorm_nonneg g)

/-- Absolute homogeneity $\|c \cdot f\|_{x^2} = |c| \|f\|_{x^2}$ on $C_B^{x^2}[0, \infty)$. -/
theorem weightedNorm_smul (c : ℝ) {f : ℝ → ℝ} (hf : MemQuadGrowth f) :
    weightedNorm (fun x ↦ c * f x) = |c| * weightedNorm f := by
  have hle : ∀ (a : ℝ) (g : ℝ → ℝ), MemQuadGrowth g →
      weightedNorm (fun x ↦ a * g x) ≤ |a| * weightedNorm g := by
    intro a g hg
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩; dsimp only; split_ifs with hx
    · rw [abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (abs_div_one_add_sq_le_weightedNorm hg hx) (abs_nonneg a)
    · exact mul_nonneg (abs_nonneg a) (weightedNorm_nonneg g)
  refine le_antisymm (hle c f hf) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [weightedNorm_nonneg]
  · obtain ⟨hcont, K, hK0, hK⟩ := hf
    have hcf : MemQuadGrowth (fun x ↦ c * f x) :=
      ⟨continuousOn_const.mul hcont, |c| * K, mul_nonneg (abs_nonneg c) hK0, fun x hx ↦ by
        rw [abs_mul]; nlinarith [hK x hx, abs_nonneg c]⟩
    have hinv := hle c⁻¹ (fun x ↦ c * f x) hcf
    simp only [inv_mul_cancel_left₀ hc, abs_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (abs_nonneg c)
    rwa [mul_inv_cancel_left₀ (abs_ne_zero.mpr hc)] at hmul

/-- Every function in $C_B^{x^2}[0, \infty)$ belongs to $C_2[0, \infty)$. -/
theorem MemQuadGrowth.memPolyGrowth {f : ℝ → ℝ} (hf : MemQuadGrowth f) : MemPolyGrowth 2 f := by
  obtain ⟨hcont, K, hK0, hK⟩ := hf
  refine ⟨hcont, K + 1, by positivity, fun s hs ↦ ?_⟩
  rw [Real.rpow_two]; nlinarith [hK s hs, sq_nonneg s]

/-- Every function in $C_B^*[0, \infty)$ belongs to $C_B^{x^2}[0, \infty)$. -/
theorem MemWeightedConv.memQuadGrowth {f : ℝ → ℝ} (hf : MemWeightedConv f) : MemQuadGrowth f := hf.1

/-! ### Weighted Modulus of Continuity $\vartheta(f, \delta)$ -/

/-- Weighted modulus of continuity $\vartheta(f, \delta)$ from Eq. (4.1) of
`arXiv:2503.02243v1`:
$$\vartheta(f, \delta) = \sup_{x \in [0, \infty),\, 0 < h \le \delta}
  \frac{|f(x + h) - f(x)|}{1 + (x + h)^2}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedModulus (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ x h : ℝ, 0 ≤ x ∧ 0 < h ∧ h ≤ δ ∧ y = |f (x + h) - f x| / (1 + (x + h) ^ 2)}

lemma weightedModulus_def (f : ℝ → ℝ) (δ : ℝ) :
    weightedModulus f δ =
      sSup {y : ℝ | ∃ x h : ℝ, 0 ≤ x ∧ 0 < h ∧ h ≤ δ ∧ y = |f (x + h) - f x| / (1 + (x + h) ^ 2)} :=
  rfl

private lemma bddAbove_weightedModulus_set {f : ℝ → ℝ} (hf : MemQuadGrowth f) (δ : ℝ) :
    BddAbove
      {y : ℝ | ∃ x h : ℝ, 0 ≤ x ∧ 0 < h ∧ h ≤ δ ∧ y = |f (x + h) - f x| / (1 + (x + h) ^ 2)} := by
  obtain ⟨_, K, hK0, hK⟩ := hf; refine ⟨2 * K, ?_⟩; rintro y ⟨x, h, hx, hh, _, rfl⟩
  refine (div_le_iff₀ (by positivity : 0 < 1 + (x + h) ^ 2)).mpr ?_
  have h1 := abs_sub (f (x + h)) (f x); have h2 := hK (x + h) (by linarith)
  have h3 := hK x hx; have h4 : K * (1 + x ^ 2) ≤ K * (1 + (x + h) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hK0
  linarith

private lemma weightedModulus_set_nonempty (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    {y : ℝ | ∃ x h : ℝ, 0 ≤ x ∧ 0 < h ∧ h ≤ δ ∧
      y = |f (x + h) - f x| / (1 + (x + h) ^ 2)}.Nonempty :=
  ⟨|f (0 + δ) - f 0| / (1 + (0 + δ) ^ 2), 0, δ, le_rfl, hδ, le_rfl, rfl⟩

/-- Nonnegativity of `weightedModulus f δ` for `f ∈ C_B^{x^2}[0, ∞)` and `δ > 0`. -/
theorem weightedModulus_nonneg {f : ℝ → ℝ} (hf : MemQuadGrowth f) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ weightedModulus f δ :=
  (by positivity : 0 ≤ |f (0 + δ) - f 0| / (1 + (0 + δ) ^ 2)).trans
    (le_csSup (bddAbove_weightedModulus_set hf δ) ⟨0, δ, le_rfl, hδ, le_rfl, rfl⟩)

/-- Monotonicity of `weightedModulus f` in `δ > 0`. -/
theorem weightedModulus_mono {f : ℝ → ℝ} (hf : MemQuadGrowth f) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) : weightedModulus f δ₁ ≤ weightedModulus f δ₂ :=
  csSup_le_csSup (bddAbove_weightedModulus_set hf δ₂) (weightedModulus_set_nonempty f hδ₁)
    fun _ ⟨x, h, hx, hh0, hh1, hy⟩ ↦ ⟨x, h, hx, hh0, hh1.trans hδ, hy⟩

/-- Vanishing of the weighted modulus $\lim_{\delta \to 0^+} \vartheta(f, \delta) = 0$ for every
$f \in C_B^*[0, \infty)$. -/
theorem tendsto_weightedModulus_zero {f : ℝ → ℝ} (hf : MemWeightedConv f) :
    Tendsto (weightedModulus f) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hf_quad, L, hf_lim⟩ := hf
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let g : ℝ → ℝ := fun x ↦ f x - L * (1 + x ^ 2)
  have hg_cont : ContinuousOn g (Ici 0) :=
    hf_quad.1.sub (continuousOn_const.mul (continuousOn_const.add (continuous_pow 2).continuousOn))
  have hg_lim : Tendsto (fun x : ℝ ↦ g x / (1 + x ^ 2)) atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦ g x / (1 + x ^ 2)) = fun x : ℝ ↦ f x / (1 + x ^ 2) - L := by
      ext x; dsimp only [g]; field_simp [(by positivity : 1 + x ^ 2 ≠ 0)]
    rw [heq]; simpa using hf_lim.sub_const L
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hg_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 8)))
  set R : ℝ := max R₀ 1
  have hR_tail : ∀ y : ℝ, R ≤ y → |g y| ≤ (ε / 8) * (1 + y ^ 2) := fun y hy ↦ by
    have hb := hR₀ y ((le_max_left R₀ 1).trans hy)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : 0 < 1 + y ^ 2)] at hb
    exact (div_le_iff₀ (by positivity : 0 < 1 + y ^ 2)).mp hb.le
  have huc := EMetric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).uniformContinuousOn_of_continuous
      (hg_cont.mono Icc_subset_Ici_self))
  obtain ⟨δ_e, hδ_e, hδ_uc⟩ := huc (ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨δ₁, hδ₁0, hδ₁_le⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ENNReal.ofReal δ₁ ≤ δ_e := by
    rcases eq_top_or_lt_top δ_e with rfl | hδ_top
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨δ_e.toReal, ENNReal.toReal_pos hδ_e.ne' hδ_top.ne,
        (ENNReal.ofReal_toReal hδ_top.ne).le⟩
  set δ : ℝ := min 1 (min (δ₁ / 2) (ε / (8 * (|L| + 1))))
  have hδ0 : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hδ₁0) (by positivity))
  refine ⟨δ, hδ0, fun δ' hδ'_pos hδ'_dist ↦ ?_⟩
  have hδ'_lt : δ' < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ'_pos] at hδ'_dist
  have hmod_le : weightedModulus f δ ≤ ε / 2 := by
    refine csSup_le (weightedModulus_set_nonempty f hδ0) ?_
    rintro y ⟨x, h, hx, hh0, hhδ, rfl⟩
    have hden : 0 < 1 + (x + h) ^ 2 := by positivity
    have h1 : h ≤ 1 := hhδ.trans (min_le_left _ _)
    have h2 : h ≤ δ₁ / 2 := hhδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : h ≤ ε / (8 * (|L| + 1)) := hhδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hg_part : |g (x + h) - g x| / (1 + (x + h) ^ 2) ≤ ε / 4 := by
      rcases le_or_gt R x with hxR | hxR
      · have hsq : 1 + x ^ 2 ≤ 1 + (x + h) ^ 2 := by nlinarith
        calc |g (x + h) - g x| / (1 + (x + h) ^ 2)
            ≤ (|g (x + h)| + |g x|) / (1 + (x + h) ^ 2) :=
              div_le_div_of_nonneg_right (abs_sub _ _) hden.le
          _ ≤ ((ε / 8) * (1 + (x + h) ^ 2) + (ε / 8) * (1 + (x + h) ^ 2)) /
                (1 + (x + h) ^ 2) := by
              gcongr
              · exact hR_tail (x + h) (by linarith)
              · exact (hR_tail x hxR).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
          _ = ε / 4 := by field_simp [hden.ne']; ring
      · have hed : edist (x + h) x < δ_e := lt_of_lt_of_le (by
          rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ₁0, Real.dist_eq, add_sub_cancel_left,
            abs_of_pos hh0]; linarith) hδ₁_le
        have huc_lt := hδ_uc ⟨by linarith, by linarith⟩ ⟨hx, by linarith⟩ hed
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity), Real.dist_eq] at huc_lt
        exact (div_le_self (abs_nonneg _) (by linarith [sq_nonneg (x + h)])).trans huc_lt.le
    have hL_part : |L * (1 + (x + h) ^ 2) - L * (1 + x ^ 2)| / (1 + (x + h) ^ 2) ≤ ε / 4 := by
      rw [show L * (1 + (x + h) ^ 2) - L * (1 + x ^ 2) = L * (h * (2 * x + h)) by ring,
        abs_mul, abs_of_pos (mul_pos hh0 (by linarith))]
      have h2x : 2 * x + h ≤ 2 * (1 + (x + h) ^ 2) := by
        nlinarith [sq_nonneg (x - 1), sq_nonneg (h - 1)]
      have hquad : h * (2 * x + h) ≤ 2 * h * (1 + (x + h) ^ 2) := by
        calc h * (2 * x + h) ≤ h * (2 * (1 + (x + h) ^ 2)) := mul_le_mul_of_nonneg_left h2x hh0.le
          _ = 2 * h * (1 + (x + h) ^ 2) := by ring
      have hL1 : |L| + 1 ≠ 0 := by positivity
      calc |L| * (h * (2 * x + h)) / (1 + (x + h) ^ 2)
          ≤ |L| * (2 * h * (1 + (x + h) ^ 2)) / (1 + (x + h) ^ 2) := by gcongr
        _ = 2 * |L| * h := by field_simp [hden.ne']
        _ ≤ 2 * (|L| + 1) * (ε / (8 * (|L| + 1))) := by nlinarith [abs_nonneg L]
        _ = ε / 4 := by field_simp [hL1]; norm_num
    calc |f (x + h) - f x| / (1 + (x + h) ^ 2)
        ≤ |g (x + h) - g x| / (1 + (x + h) ^ 2) +
            |L * (1 + (x + h) ^ 2) - L * (1 + x ^ 2)| / (1 + (x + h) ^ 2) := by
          rw [← add_div, show f (x + h) - f x =
            (g (x + h) - g x) + (L * (1 + (x + h) ^ 2) - L * (1 + x ^ 2)) by dsimp only [g]; ring]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) hden.le
      _ ≤ ε / 4 + ε / 4 := add_le_add hg_part hL_part
      _ = ε / 2 := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedModulus_nonneg hf_quad hδ'_pos)]
  linarith [weightedModulus_mono hf_quad hδ'_pos hδ'_lt.le]

private lemma weightedModulus_zero (f : ℝ → ℝ) : weightedModulus f 0 = 0 := by
  have hemp : {y : ℝ | ∃ x h : ℝ, 0 ≤ x ∧ 0 < h ∧ h ≤ 0 ∧
      y = |f (x + h) - f x| / (1 + (x + h) ^ 2)} = ∅ := by
    ext y; simp only [mem_empty_iff_false, iff_false]; rintro ⟨_, _, _, hh0, hhle, _⟩; linarith
  rw [weightedModulus_def, hemp, Real.sSup_empty]

/-- Subadditivity for natural-number multiples $\vartheta(f, k \delta) \le k\,\vartheta(f, \delta)$
for $k \in \mathbb{N}$, $\delta > 0$, and $f \in C_B^{x^2}[0, \infty)$. -/
theorem weightedModulus_nat_mul_le {f : ℝ → ℝ} (hf : MemQuadGrowth f) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) : weightedModulus f ((k : ℝ) * δ) ≤ (k : ℝ) * weightedModulus f δ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [weightedModulus_zero]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    refine csSup_le (weightedModulus_set_nonempty f (mul_pos hk_pos hδ)) ?_
    rintro y ⟨x, h, hx, hh0, hhkδ, rfl⟩
    set h₀ : ℝ := h / (k : ℝ); have hh₀_pos : 0 < h₀ := div_pos hh0 hk_pos
    have hh₀_le : h₀ ≤ δ := (div_le_iff₀ hk_pos).mpr (by linarith); have htele : f (x + h) - f x =
        ∑ i ∈ Finset.range k, (f (x + ((i + 1 : ℕ) : ℝ) * h₀) - f (x + (i : ℝ) * h₀)) := by
      rw [Finset.sum_range_sub (fun i : ℕ ↦ f (x + (i : ℝ) * h₀)) k,
        Nat.cast_zero, zero_mul, add_zero, mul_div_cancel₀ h hk_pos.ne']
    have hterm_le : ∀ i ∈ Finset.range k,
        |f (x + ((i + 1 : ℕ) : ℝ) * h₀) - f (x + (i : ℝ) * h₀)| / (1 + (x + h) ^ 2) ≤
          weightedModulus f δ := by
      intro i hi; set xi : ℝ := x + (i : ℝ) * h₀
      have hxi_nn : 0 ≤ xi + h₀ := by positivity
      have hxi_step : xi + h₀ = x + ((i + 1 : ℕ) : ℝ) * h₀ := by dsimp only [xi]; push_cast; ring
      have hi1_le : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
      have hk_mul : (k : ℝ) * h₀ = h := mul_div_cancel₀ h hk_pos.ne'
      have hstep_le : xi + h₀ ≤ x + h := by
        rw [hxi_step]; linarith [mul_le_mul_of_nonneg_right hi1_le hh₀_pos.le]
      calc |f (x + ((i + 1 : ℕ) : ℝ) * h₀) - f (x + (i : ℝ) * h₀)| / (1 + (x + h) ^ 2)
          = |f (xi + h₀) - f xi| / (1 + (x + h) ^ 2) := by rw [hxi_step]
        _ ≤ |f (xi + h₀) - f xi| / (1 + (xi + h₀) ^ 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [hxi_nn])
        _ ≤ weightedModulus f δ := le_csSup (bddAbove_weightedModulus_set hf δ)
            ⟨xi, h₀, by positivity, hh₀_pos, hh₀_le, rfl⟩
    calc |f (x + h) - f x| / (1 + (x + h) ^ 2)
        ≤ (∑ i ∈ Finset.range k,
            |f (x + ((i + 1 : ℕ) : ℝ) * h₀) - f (x + (i : ℝ) * h₀)|) / (1 + (x + h) ^ 2) := by
          rw [htele]
          exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ i ∈ Finset.range k,
            |f (x + ((i + 1 : ℕ) : ℝ) * h₀) - f (x + (i : ℝ) * h₀)| / (1 + (x + h) ^ 2) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _i ∈ Finset.range k, weightedModulus f δ := Finset.sum_le_sum hterm_le
      _ = (k : ℝ) * weightedModulus f δ := by simp

/-- Real dilation bound $\vartheta(f, \alpha \delta) \le (1 + \alpha)\,\vartheta(f, \delta)$
for $\alpha \ge 0$, $\delta > 0$, and $f \in C_B^{x^2}[0, \infty)$. -/
theorem weightedModulus_mul_le_one_add {f : ℝ → ℝ} (hf : MemQuadGrowth f) {α δ : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ) : weightedModulus f (α * δ) ≤ (1 + α) * weightedModulus f δ := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp [weightedModulus_zero, weightedModulus_nonneg hf hδ]
  · set k : ℕ := Nat.floor α + 1
    have hα_lt_k : α < (k : ℝ) := by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one α
    have hk_le : (k : ℝ) ≤ 1 + α := by push_cast [k]; linarith [Nat.floor_le hα]
    calc weightedModulus f (α * δ)
        ≤ weightedModulus f ((k : ℝ) * δ) :=
          weightedModulus_mono hf (mul_pos hα_pos hδ) (mul_le_mul_of_nonneg_right hα_lt_k.le hδ.le)
      _ ≤ (k : ℝ) * weightedModulus f δ := weightedModulus_nat_mul_le hf hδ k
      _ ≤ (1 + α) * weightedModulus f δ :=
          mul_le_mul_of_nonneg_right hk_le (weightedModulus_nonneg hf hδ)

/-! ### Theorem 4.1 & Corollary 4.1: Weighted Korovkin Convergence -/

private lemma quadArg_ge_V_one_w (B : BoasBuckSetup) (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1) : B.V 1 ≤ B.quadArg n x := by
  rw [BoasBuckSetup.quadArg_def]
  have h1 : 0 ≤ (n : ℝ) ^ 2 * x ^ 2 * B.T 1 := by positivity
  have h2 : 0 ≤ (n : ℝ) * x * B.U 1 := by positivity
  linarith

private lemma quadArg_ge_linear_w (B : BoasBuckSetup) (n : ℕ) {δ x : ℝ}
    (hx : δ ≤ x) (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1) :
    (n : ℝ) * δ * B.U 1 + B.V 1 ≤ B.quadArg n x := by
  rw [BoasBuckSetup.quadArg_def]
  have h1 : 0 ≤ (n : ℝ) ^ 2 * x ^ 2 * B.T 1 := by positivity
  have h2 : (n : ℝ) * δ * B.U 1 ≤ (n : ℝ) * x * B.U 1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)) hU1.le
  linarith

private lemma exists_bound_on_Ici_one_w {g : ℝ → ℝ} {a : ℝ}
    (hg_cont : ContinuousOn g (Ici a)) (hg_lim : Tendsto g atTop (𝓝 1)) :
    ∃ M > 0, ∀ t ∈ Ici a, |g t| ≤ M := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hg_lim.eventually (Metric.ball_mem_nhds 1 zero_lt_one))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := max a T)).exists_bound_of_continuousOn
    (hg_cont.mono Icc_subset_Ici_self)
  refine ⟨max K 2, lt_of_lt_of_le zero_lt_two (le_max_right _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt t (max a T) with hle | hgt
  · have hb := hK t ⟨ht, hle⟩; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
  · have hb := hT t ((le_max_right _ _).trans hgt.le); rw [Real.dist_eq] at hb
    have htri := abs_sub_abs_le_abs_sub (g t) 1; rw [abs_one] at htri
    exact (by linarith : |g t| ≤ 2).trans (le_max_right _ _)

private lemma exists_bounds_log_derivs_w (B : BoasBuckSetup)
    (hξ1 : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hξ2 : Tendsto (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1) :
    (∃ M₁ > 0, ∀ t ∈ Ici (B.V 1), |deriv B.ξ t / B.ξ t| ≤ M₁) ∧
      (∃ M₂ > 0, ∀ t ∈ Ici (B.V 1), |iteratedDeriv 2 B.ξ t / B.ξ t| ≤ M₂) := by
  have hξ_pos : ∀ t ∈ Ici (B.V 1), 0 < B.ξ t := by
    intro t ht; set b : ℝ := (t - B.V 1) / B.U 1
    let q : ℝ → ℝ := fun x ↦ x ^ 2 * B.T 1 + x * B.U 1 + B.V 1
    have hq0 : q 0 ≤ t := by
      dsimp only [q]; have h0 : (0 : ℝ) ^ 2 * B.T 1 + 0 * B.U 1 + B.V 1 = B.V 1 := by ring
      linarith [show B.V 1 ≤ t from ht]
    have hqb : t ≤ q b := by
      dsimp only [q]; have : 0 ≤ b ^ 2 * B.T 1 := by positivity
      have : b * B.U 1 = t - B.V 1 := div_mul_cancel₀ _ hU1.ne'; linarith
    obtain ⟨x, hx, hqx⟩ := intermediate_value_Icc
      (div_nonneg (sub_nonneg.mpr ht) hU1.le) (by fun_prop : Continuous q).continuousOn ⟨hq0, hqb⟩
    have hq_eq : q x = B.quadArg 1 x := by dsimp only [q]; rw [BoasBuckSetup.quadArg_def]; simp
    rw [← hqx, hq_eq]; exact B.ξ_quadArg_pos 1 x le_rfl hx.1
  have hd1_cont : Continuous (deriv B.ξ) := by
    rw [← iteratedDeriv_one]; exact B.contDiff_ξ.continuous_iteratedDeriv (m := 1) (by norm_num)
  exact ⟨exists_bound_on_Ici_one_w (hd1_cont.continuousOn.div B.contDiff_ξ.continuous.continuousOn
      fun t ht ↦ (hξ_pos t ht).ne') hξ1,
    exists_bound_on_Ici_one_w ((B.contDiff_ξ.continuous_iteratedDeriv (m := 2)
      le_rfl).continuousOn.div B.contDiff_ξ.continuous.continuousOn
      fun t ht ↦ (hξ_pos t ht).ne') hξ2⟩

private lemma eventually_abs_log_deriv_sub_one_w (B : BoasBuckSetup) {g : ℝ → ℝ}
    (hg : Tendsto g atTop (𝓝 1)) (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, δ ≤ x → |g (B.quadArg n x) - 1| < η := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hg.eventually (Metric.ball_mem_nhds 1 hη))
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * δ * B.U 1 + B.V 1) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hδ).atTop_mul_const hU1).atTop_add
      tendsto_const_nhds
  filter_upwards [hlim.eventually_ge_atTop T] with n hn x hx
  have hb := hT (B.quadArg n x) (hn.trans (quadArg_ge_linear_w B n hx hT1 hU1))
  rwa [Real.dist_eq] at hb

private lemma tendsto_natCast_div_sub_one_w :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n : ℝ) - 1) = (1 - 1 / (n : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) - 1 ≠ 0)]
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hinv' : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - 1 / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using hinv.inv₀ (by norm_num)
  exact hinv'.congr' (hev.mono fun _ h ↦ h.symm)

private lemma x_div_one_add_sq_le_one (x : ℝ) : x / (1 + x ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity : 0 < 1 + x ^ 2)]; nlinarith [sq_nonneg (x - 1)]

private lemma sq_div_one_add_sq_le_one (x : ℝ) : x ^ 2 / (1 + x ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity : 0 < 1 + x ^ 2)]; linarith

private lemma boasBuckDurrmeyerOp_sq_coeff_bounds (B : BoasBuckSetup)
    {M₁ M₂ : ℝ} (hbound1 : ∀ t ∈ Ici (B.V 1), |deriv B.ξ t / B.ξ t| ≤ M₁)
    (hbound2 : ∀ t ∈ Ici (B.V 1), |iteratedDeriv 2 B.ξ t / B.ξ t| ≤ M₂)
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1) (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y)) +
        (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y)) +
        2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y))| ≤
      2 * |deriv B.S 1 / B.S 1| * M₁ + |2 + iteratedDeriv 2 B.U 1| * M₁ +
        2 * |deriv B.V 1| * M₂ ∧
    |(iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
        (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
          (deriv B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y)) +
        (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y))| ≤
      |(iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1| +
        |2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1| * M₁ +
        (deriv B.V 1) ^ 2 * M₂ := by
  have hq_mem : B.quadArg n y ∈ Ici (B.V 1) := quadArg_ge_V_one_w B n hy hT1 hU1
  set r1 : ℝ := deriv B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y)
  set r2 : ℝ := iteratedDeriv 2 B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y)
  have hg1 : |r1| ≤ M₁ := hbound1 _ hq_mem; have hg2 : |r2| ≤ M₂ := hbound2 _ hq_mem
  have htri1 := abs_add_le (2 * (deriv B.S 1 / B.S 1) * r1) ((2 + iteratedDeriv 2 B.U 1) * r1)
  refine ⟨?_, ?_⟩
  · calc |2 * (deriv B.S 1 / B.S 1) * r1 + (2 + iteratedDeriv 2 B.U 1) * r1 +
            2 * deriv B.V 1 * r2|
        ≤ |2 * (deriv B.S 1 / B.S 1) * r1 + (2 + iteratedDeriv 2 B.U 1) * r1| +
            |2 * deriv B.V 1 * r2| := abs_add_le _ _
      _ ≤ |2 * (deriv B.S 1 / B.S 1) * r1| + |(2 + iteratedDeriv 2 B.U 1) * r1| +
            |2 * deriv B.V 1 * r2| := by linarith
      _ = 2 * |deriv B.S 1 / B.S 1| * |r1| + |2 + iteratedDeriv 2 B.U 1| * |r1| +
            2 * |deriv B.V 1| * |r2| := by simp only [abs_mul, Nat.abs_ofNat]
      _ ≤ 2 * |deriv B.S 1 / B.S 1| * M₁ + |2 + iteratedDeriv 2 B.U 1| * M₁ +
            2 * |deriv B.V 1| * M₂ := by gcongr
  · set c0 : ℝ := (iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1
    set c1 : ℝ := 2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1
    calc |c0 + c1 * r1 + (deriv B.V 1) ^ 2 * r2|
        ≤ |c0 + c1 * r1| + |(deriv B.V 1) ^ 2 * r2| := abs_add_le _ _
      _ ≤ |c0| + |c1 * r1| + |(deriv B.V 1) ^ 2 * r2| := by linarith [abs_add_le c0 (c1 * r1)]
      _ = |c0| + |c1| * |r1| + (deriv B.V 1) ^ 2 * |r2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (deriv B.V 1))]
      _ ≤ |c0| + |c1| * M₁ + (deriv B.V 1) ^ 2 * M₂ := by gcongr

/-- Weighted-norm convergence of the test functions $e_0(s) = 1$, $e_1(s) = s$, $e_2(s) = s^2$,
and $1 + s^2$ under $\tilde{\mathcal{B}}_n$ (Eq. (4.2) of `arXiv:2503.02243v1`). -/
theorem tendsto_weightedNorm_boasBuckDurrmeyerOp_monomial (B : BoasBuckSetup)
    (hξ1 : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hξ2 : Tendsto (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1) :
    Tendsto (fun n : ℕ ↦ weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n (fun _ ↦ 1) x - 1))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n (fun s ↦ s) x - x))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n (fun s ↦ s ^ 2) x - x ^ 2))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n (fun s ↦ 1 + s ^ 2) x - (1 + x ^ 2)))
        atTop (𝓝 0) := by
  obtain ⟨⟨M₁, hM₁, hbound1⟩, ⟨M₂, hM₂, hbound2⟩⟩ := exists_bounds_log_derivs_w B hξ1 hξ2 hT1 hU1
  have h_one : Tendsto (fun n : ℕ ↦
      weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n (fun _ ↦ 1) x - 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; symm
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (weightedNorm_nonneg _)
    rintro _ ⟨x, rfl⟩; dsimp only; split_ifs with hx
    · rw [boasBuckDurrmeyerOp_one B hn hx, sub_self, abs_zero, zero_div]
    · exact le_rfl
  have h_id : Tendsto (fun n : ℕ ↦
      weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n (fun s ↦ s) x - x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := ε / (3 * (M₁ + 1)); have hδ0 : 0 < δ := by positivity
    set C_tail : ℝ := |deriv B.S 1 / B.S 1| + |deriv B.V 1| * M₁ + 1
    have hC0 : 0 < C_tail := by positivity
    have htail_lim : Tendsto (fun n : ℕ ↦ C_tail / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hfar := eventually_abs_log_deriv_sub_one_w B hξ1 hT1 hU1 hδ0 (by positivity : 0 < ε / 3)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
      ((htail_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and hfar))
    refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hn1, htail, hfar_n⟩ := hN n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hwn_le : weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n (fun s ↦ s) x - x) ≤ 2 * ε / 3 := by
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩; dsimp only; split_ifs with hx
      · have hden : 0 < 1 + x ^ 2 := by positivity
        set r1 : ℝ := deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)
        set d1 : ℝ := deriv B.S 1 / B.S 1 + deriv B.V 1 * r1
        have hg1_le : |r1| ≤ M₁ := hbound1 _ (quadArg_ge_V_one_w B n hx hT1 hU1)
        rw [boasBuckDurrmeyerOp_id B hn1 hx,
          show r1 * x + (1 / (n : ℝ)) * d1 - x = (r1 - 1) * x + (1 / (n : ℝ)) * d1 by ring]
        have ht1 : |(r1 - 1) * x| / (1 + x ^ 2) ≤ ε / 3 := by
          rw [abs_mul, abs_of_nonneg hx, mul_div_assoc]
          rcases le_or_gt x δ with hxδ | hxδ
          · have hd_le : |r1 - 1| ≤ M₁ + 1 := by
              calc |r1 - 1| ≤ |r1| + |(-1 : ℝ)| := abs_add_le _ _
                _ ≤ M₁ + 1 := by norm_num; linarith
            have hx_div : x / (1 + x ^ 2) ≤ δ :=
              (div_le_self hx (by linarith [sq_nonneg x])).trans hxδ
            calc |r1 - 1| * (x / (1 + x ^ 2))
                ≤ (M₁ + 1) * δ := mul_le_mul hd_le hx_div (div_nonneg hx hden.le) (by positivity)
              _ = ε / 3 := by dsimp only [δ]; field_simp [(by positivity : M₁ + 1 ≠ 0)]
          · calc |r1 - 1| * (x / (1 + x ^ 2))
                ≤ (ε / 3) * 1 := mul_le_mul (hfar_n x hxδ.le).le
                  (x_div_one_add_sq_le_one x) (div_nonneg hx hden.le) (by positivity)
              _ = ε / 3 := mul_one _
        have ht2 : |(1 / (n : ℝ)) * d1| / (1 + x ^ 2) ≤ ε / 3 := by
          refine (div_le_self (abs_nonneg _) (by linarith [sq_nonneg x])).trans ?_
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
          have hnum : |d1| ≤ C_tail := by
            have := mul_le_mul_of_nonneg_left hg1_le (abs_nonneg (deriv B.V 1))
            calc |d1| ≤ |deriv B.S 1 / B.S 1| + |deriv B.V 1 * r1| := abs_add_le _ _
              _ = |deriv B.S 1 / B.S 1| + |deriv B.V 1| * |r1| := by rw [abs_mul]
              _ ≤ C_tail := by dsimp only [C_tail]; linarith
          calc (1 / (n : ℝ)) * |d1| ≤ C_tail / (n : ℝ) := by
                rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ ε / 3 := htail.le
        calc |(r1 - 1) * x + (1 / (n : ℝ)) * d1| / (1 + x ^ 2)
            ≤ |(r1 - 1) * x| / (1 + x ^ 2) + |(1 / (n : ℝ)) * d1| / (1 + x ^ 2) := by
              rw [← add_div]; exact div_le_div_of_nonneg_right (abs_add_le _ _) hden.le
          _ ≤ 2 * ε / 3 := by linarith
      · positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedNorm_nonneg _)]; linarith
  have h_sq :
      Tendsto (fun n : ℕ ↦ weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n (fun s ↦ s ^ 2) x - x ^ 2))
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min 1 (ε / (4 * (2 * M₂ + 1)))
    have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
    set C₁ : ℝ := 2 * |deriv B.S 1 / B.S 1| * M₁ + |2 + iteratedDeriv 2 B.U 1| * M₁ +
      2 * |deriv B.V 1| * M₂ + 1
    set C₂ : ℝ := |(iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1| +
      |2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1| * M₁ +
      (deriv B.V 1) ^ 2 * M₂ + 1
    have hC₁0 : 0 < C₁ := by positivity
    have hC₂0 : 0 < C₂ := by positivity
    have hlim1 : Tendsto (fun n : ℕ ↦ C₁ / ((n : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim2 : Tendsto (fun n : ℕ ↦ C₂ / ((n : ℝ) * ((n : ℝ) - 1))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 2] with n hn
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; nlinarith
    have hfar :=
      eventually_abs_log_deriv_sub_one_w B hξ2 hT1 hU1 hδ0 (by positivity : 0 < ε / 8)
    have hratio_ev := tendsto_natCast_div_sub_one_w.eventually
      (Metric.ball_mem_nhds 1 (by positivity : 0 < ε / (8 * M₂)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
      ((hlim1.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and
        ((hlim2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and
          (hratio_ev.and hfar))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn2, ht1, ht2, hrat, hfar_n⟩ := hN n hn
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hwn_le :
        weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n (fun s ↦ s ^ 2) x - x ^ 2) ≤ 3 * ε / 4 := by
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩; dsimp only; split_ifs with hx
      · have hden : 0 < 1 + x ^ 2 := by positivity
        have h1_le : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
        set r2 : ℝ := iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)
        have hg2_le : |r2| ≤ M₂ := hbound2 _ (quadArg_ge_V_one_w B n hx hT1 hU1)
        obtain ⟨hB_cb, hC_cb⟩ :=
          boasBuckDurrmeyerOp_sq_coeff_bounds B hbound1 hbound2 hT1 hU1 n hx
        rw [boasBuckDurrmeyerOp_sq B hn2 hx]
        set A : ℝ := ((n : ℝ) / ((n : ℝ) - 1)) * r2 - 1; set Bcoef : ℝ :=
          2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            2 * deriv B.V 1 * r2
        set Ccoef : ℝ :=
          (iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
            (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
              (deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) +
            (deriv B.V 1) ^ 2 * r2
        rw [show ((n : ℝ) / ((n : ℝ) - 1)) * r2 * x ^ 2 + (1 / ((n : ℝ) - 1)) * (Bcoef * x) +
              (1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef - x ^ 2 =
            A * x ^ 2 + (1 / ((n : ℝ) - 1)) * (Bcoef * x) +
              (1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef by dsimp only [A]; ring]
        have hA : |A * x ^ 2| / (1 + x ^ 2) ≤ ε / 4 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg x), mul_div_assoc]
          rcases le_or_gt x δ with hxδ | hxδ
          · have hrat_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hn_sub1]; linarith
            have hd_le : |A| ≤ 2 * M₂ + 1 := by
              calc |A| ≤ |((n : ℝ) / ((n : ℝ) - 1)) * r2| + |(-1 : ℝ)| := abs_add_le _ _
                _ ≤ 2 * M₂ + 1 := by
                    rw [abs_mul, abs_of_pos (div_pos hn_pos hn_sub1)]; norm_num
                    nlinarith [abs_nonneg r2]
            have hδ1 : δ ≤ 1 := min_le_left _ _
            have hx2_div : x ^ 2 / (1 + x ^ 2) ≤ δ := by
              calc x ^ 2 / (1 + x ^ 2) ≤ x ^ 2 := div_le_self (sq_nonneg x) h1_le
                _ ≤ δ := by nlinarith
            calc |A| * (x ^ 2 / (1 + x ^ 2))
                ≤ (2 * M₂ + 1) * (ε / (4 * (2 * M₂ + 1))) :=
                  mul_le_mul hd_le (hx2_div.trans (min_le_right _ _))
                    (div_nonneg (sq_nonneg x) hden.le) (by positivity)
              _ = ε / 4 := by field_simp [(by positivity : 4 * (2 * M₂ + 1) ≠ 0)]
          · rw [Real.dist_eq] at hrat
            have hd_le : |A| ≤ ε / 4 := by
              rw [show A = ((n : ℝ) / ((n : ℝ) - 1) - 1) * r2 + (r2 - 1) by dsimp only [A]; ring]
              calc |((n : ℝ) / ((n : ℝ) - 1) - 1) * r2 + (r2 - 1)|
                  ≤ |((n : ℝ) / ((n : ℝ) - 1) - 1)| * |r2| + |r2 - 1| := by
                    simpa [abs_mul] using abs_add_le (((n : ℝ) / ((n : ℝ) - 1) - 1) * r2) (r2 - 1)
                _ ≤ (ε / (8 * M₂)) * M₂ + ε / 8 := add_le_add
                    (mul_le_mul hrat.le hg2_le (abs_nonneg _) (by positivity)) (hfar_n x hxδ.le).le
                _ = ε / 4 := by field_simp [hM₂.ne']; ring
            calc |A| * (x ^ 2 / (1 + x ^ 2))
                ≤ (ε / 4) * 1 := mul_le_mul hd_le (sq_div_one_add_sq_le_one x)
                  (div_nonneg (sq_nonneg x) hden.le) (by positivity)
              _ = ε / 4 := mul_one _
        have hB_term : |(1 / ((n : ℝ) - 1)) * (Bcoef * x)| / (1 + x ^ 2) ≤ ε / 4 := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_sub1), abs_mul, abs_of_nonneg hx,
            mul_div_assoc, mul_div_assoc]
          have hbr : |Bcoef| ≤ C₁ := by dsimp only [Bcoef, C₁]; linarith
          calc (1 / ((n : ℝ) - 1)) * (|Bcoef| * (x / (1 + x ^ 2)))
              ≤ C₁ / ((n : ℝ) - 1) := by
                rw [one_div_mul_eq_div]; refine div_le_div_of_nonneg_right ?_ hn_sub1.le
                simpa using mul_le_mul hbr (x_div_one_add_sq_le_one x)
                  (div_nonneg hx hden.le) hC₁0.le
            _ ≤ ε / 4 := ht1.le
        have hC_term : |(1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef| / (1 + x ^ 2) ≤ ε / 4 := by
          refine (div_le_self (abs_nonneg _) h1_le).trans ?_
          rw [abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos hn_pos hn_sub1)), one_div_mul_eq_div]
          have hnum : |Ccoef| ≤ C₂ := by dsimp only [Ccoef, C₂]; linarith
          exact (div_le_div_of_nonneg_right hnum (mul_nonneg hn_pos.le hn_sub1.le)).trans ht2.le
        calc |A * x ^ 2 + (1 / ((n : ℝ) - 1)) * (Bcoef * x) +
                (1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef| / (1 + x ^ 2)
            ≤ |A * x ^ 2| / (1 + x ^ 2) + |(1 / ((n : ℝ) - 1)) * (Bcoef * x)| / (1 + x ^ 2) +
                |(1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef| / (1 + x ^ 2) := by
              rw [← add_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ hden.le
              linarith [abs_add_le (A * x ^ 2 + (1 / ((n : ℝ) - 1)) * (Bcoef * x))
                ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef),
                abs_add_le (A * x ^ 2) ((1 / ((n : ℝ) - 1)) * (Bcoef * x))]
          _ ≤ 3 * ε / 4 := by linarith
      · positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedNorm_nonneg _)]; linarith
  have h_one_add_sq :
      Tendsto (fun n : ℕ ↦
        weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n (fun s ↦ 1 + s ^ 2) x - (1 + x ^ 2)))
        atTop (𝓝 0) := by
    refine h_sq.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : 1 ≤ n := by omega
    simp only [weightedNorm_def]; congr 1; ext y; simp only [Set.mem_range]
    constructor <;> rintro ⟨x, rfl⟩ <;> refine ⟨x, ?_⟩ <;> split_ifs with hx <;>
      first | rfl | (rw [boasBuckDurrmeyerOp_add B (durrmeyerAdmissible_const n 1)
        (durrmeyerAdmissible_sq hn2) hx, boasBuckDurrmeyerOp_one B hn1 hx]; ring_nf)
  exact ⟨h_one, h_id, h_sq, h_one_add_sq⟩

private lemma exists_unif_quad_bound_on_Icc {g : ℝ → ℝ} {R ε : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 (R + 1))) (hε : 0 < ε) :
    ∃ K > 0, ∃ δ > 0, (∀ y ∈ Icc (0 : ℝ) (R + 1), |g y| ≤ K) ∧
      ∀ x ∈ Icc (0 : ℝ) (R + 1), ∀ s ∈ Icc (0 : ℝ) (R + 1),
        |g s - g x| ≤ ε + (2 * K / δ ^ 2) * (s - x) ^ 2 := by
  obtain ⟨K₀, hK₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).exists_bound_of_continuousOn hg_cont
  set K : ℝ := max K₀ 1
  have hK_bound : ∀ y ∈ Icc (0 : ℝ) (R + 1), |g y| ≤ K := fun y hy ↦ by
    have hb := (hK₀ y hy).trans (le_max_left K₀ 1); rwa [Real.norm_eq_abs] at hb
  have huc := EMetric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).uniformContinuousOn_of_continuous hg_cont)
  obtain ⟨δ_e, hδ_e, hδ_uc⟩ := huc (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨δ, hδ0, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ δ_e := by
    rcases eq_top_or_lt_top δ_e with rfl | hδ_top
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨δ_e.toReal, ENNReal.toReal_pos hδ_e.ne' hδ_top.ne,
        (ENNReal.ofReal_toReal hδ_top.ne).le⟩
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_right _ _), δ, hδ0, hK_bound, fun x hx s hs ↦ ?_⟩
  rcases lt_or_ge |s - x| δ with hlt_sx | hge_sx
  · have hed : edist s x < δ_e := lt_of_lt_of_le (by
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ0, Real.dist_eq]; exact hlt_sx) hδ_le
    have hlt := hδ_uc hs hx hed
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε, Real.dist_eq] at hlt
    have hnn : 0 ≤ (2 * K / δ ^ 2) * (s - x) ^ 2 := by positivity
    linarith
  · have h1_le : 1 ≤ (s - x) ^ 2 / δ ^ 2 :=
      (one_le_div (sq_pos_of_pos hδ0)).mpr (sq_le_sq.mpr (by rwa [abs_of_pos hδ0]))
    have hmul := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ 2 * K)
    have hrew : 2 * K * ((s - x) ^ 2 / δ ^ 2) = (2 * K / δ ^ 2) * (s - x) ^ 2 := by ring
    linarith [abs_sub (g s) (g x), hK_bound s hs, hK_bound x hx]

private lemma exists_weighted_quad_majorant {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0))
    (hg_lim : Tendsto (fun x : ℝ ↦ g x / (1 + x ^ 2)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → ∀ s : ℝ, 0 ≤ s →
      |g s - g x| ≤ (ε / 4) * (1 + x ^ 2) + C * (s - x) ^ 2 := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hg_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 16)))
  set R : ℝ := max R₀ 1
  have hR_tail : ∀ y : ℝ, R ≤ y → |g y| ≤ (ε / 16) * (1 + y ^ 2) := fun y hy ↦ by
    have hb := hR₀ y ((le_max_left R₀ 1).trans hy)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : 0 < 1 + y ^ 2)] at hb
    exact (div_le_iff₀ (by positivity : 0 < 1 + y ^ 2)).mp hb.le
  obtain ⟨K, hK0, δ, hδ0, hK_bound, hIcc⟩ :=
    exists_unif_quad_bound_on_Icc (R := R + 1)
      (hg_cont.mono Icc_subset_Ici_self) (by positivity : 0 < ε / 4)
  set C : ℝ := max (2 * K / δ ^ 2) (max (K + (ε / 16) * (1 + (R + 2) ^ 2)) (ε / 8))
  refine ⟨C, by positivity, fun x hx s hs ↦ ?_⟩
  have h1x : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hC1 : 2 * K / δ ^ 2 ≤ C := le_max_left _ _
  have hC2 : K + (ε / 16) * (1 + (R + 2) ^ 2) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : ε / 8 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  by_cases hboth : x ≤ R + 2 ∧ s ≤ R + 2
  · have := hIcc x ⟨hx, by linarith [hboth.1]⟩ s ⟨hs, by linarith [hboth.2]⟩
    nlinarith [sq_nonneg (s - x)]
  · by_cases hxR1 : x ≤ R + 1
    · have hsR2 : R + 2 < s := by
        by_contra hle; exact hboth ⟨by linarith, by linarith⟩
      have hsx1 : 1 ≤ s - x := by linarith
      have hsx2 : 1 ≤ (s - x) ^ 2 := one_le_pow₀ hsx1
      have hs_le : s ≤ (R + 2) * (s - x) := by nlinarith
      have hs_sq : s ^ 2 ≤ (R + 2) ^ 2 * (s - x) ^ 2 := by nlinarith
      have := add_le_add (hR_tail s (by linarith)) (hK_bound x ⟨hx, by linarith⟩)
      nlinarith [abs_sub (g s) (g x), sq_nonneg (s - x)]
    · by_cases hsR1 : s ≤ R + 1
      · have hxR2 : R + 2 < x := by
          by_contra hle; exact hboth ⟨by linarith, by linarith⟩
        have hxs1 : 1 ≤ x - s := by linarith
        have hxs2 : 1 ≤ (s - x) ^ 2 := by nlinarith
        have := add_le_add (hK_bound s ⟨hs, by linarith⟩) (hR_tail x (by linarith))
        nlinarith [abs_sub (g s) (g x), sq_nonneg (R + 2), sq_nonneg (s - x)]
      · have hsq_s : 1 + s ^ 2 ≤ 2 * (1 + x ^ 2) + 2 * (s - x) ^ 2 := by
          nlinarith [sq_nonneg (2 * x - s)]
        have := add_le_add (hR_tail s (by linarith)) (hR_tail x (by linarith))
        nlinarith [abs_sub (g s) (g x), sq_nonneg (s - x)]

private lemma bddAbove_weightedNorm_op_sub (B : BoasBuckSetup)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hbound1 : ∀ t ∈ Ici (B.V 1), |deriv B.ξ t / B.ξ t| ≤ M₁)
    (hbound2 : ∀ t ∈ Ici (B.V 1), |iteratedDeriv 2 B.ξ t / B.ξ t| ≤ M₂)
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    {n : ℕ} (hn2 : 2 ≤ n) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h (Measure.restrict volume (Ioi 0)))
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ s : ℝ, 0 ≤ s → |h s| ≤ K * (1 + s ^ 2)) :
    BddAbove (Set.range fun y : ℝ ↦
      if 0 ≤ y then |boasBuckDurrmeyerOp B n h y - h y| / (1 + y ^ 2) else 0) := by
  have hn1 : 1 ≤ n := by omega
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hadm_h : DurrmeyerAdmissible n h :=
    ⟨hm, 2, zero_le_two, by linarith, K + 1, by positivity, fun s hs ↦ by
      rw [Real.rpow_two]; nlinarith [hK s hs.le, sq_nonneg s]⟩
  have hadm_w : DurrmeyerAdmissible n (fun s : ℝ ↦ 1 + s ^ 2) :=
    (durrmeyerAdmissible_const n 1).add (durrmeyerAdmissible_sq hn2)
  set C_B : ℝ :=
    2 * |deriv B.S 1 / B.S 1| * M₁ + |2 + iteratedDeriv 2 B.U 1| * M₁ + 2 * |deriv B.V 1| * M₂
  set C_C : ℝ :=
    |(iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1| +
      |2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1| * M₁ +
      (deriv B.V 1) ^ 2 * M₂
  set C_sq : ℝ := 2 * M₂ + C_B + C_C + 1
  refine bddAbove_weightedNorm_of_bound (K := K * (C_sq + 1)) (by positivity) fun y hy ↦ ?_
  have hg2 : |iteratedDeriv 2 B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y)| ≤ M₂ :=
    hbound2 _ (quadArg_ge_V_one_w B n hy hT1 hU1)
  obtain ⟨hB_cb, hC_cb⟩ := boasBuckDurrmeyerOp_sq_coeff_bounds B hbound1 hbound2 hT1 hU1 n hy
  have hsq_bound : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) y ≤ (C_sq - 1) * (1 + y ^ 2) := by
    rw [boasBuckDurrmeyerOp_sq B hn2 hy]
    set Bcoef := 2 * (deriv B.S 1 / B.S 1) * (deriv B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y)) +
      (2 + iteratedDeriv 2 B.U 1) * (deriv B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y)) +
      2 * deriv B.V 1 * (iteratedDeriv 2 B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y))
    set Ccoef := (iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
      (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) *
        (deriv B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y)) +
      (deriv B.V 1) ^ 2 * (iteratedDeriv 2 B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y))
    have hrat_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hn_sub1]; linarith
    have h1_sub : 1 / ((n : ℝ) - 1) ≤ 1 := by rw [div_le_iff₀ hn_sub1]; linarith
    have h1_prod : 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
      rw [div_le_iff₀ (mul_pos hn_pos hn_sub1)]; nlinarith
    have ht1 : ((n : ℝ) / ((n : ℝ) - 1)) *
        (iteratedDeriv 2 B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y)) * y ^ 2 ≤
        2 * M₂ * (1 + y ^ 2) := by
      have h_abs := le_abs_self (((n : ℝ) / ((n : ℝ) - 1)) *
        (iteratedDeriv 2 B.ξ (B.quadArg n y) / B.ξ (B.quadArg n y)) * y ^ 2)
      rw [abs_mul, abs_mul, abs_of_pos (div_pos hn_pos hn_sub1),
        abs_of_nonneg (sq_nonneg y)] at h_abs
      exact h_abs.trans (mul_le_mul (mul_le_mul hrat_le hg2 (abs_nonneg _) zero_le_two)
        (by linarith : y ^ 2 ≤ 1 + y ^ 2) (sq_nonneg y) (by positivity))
    have ht2 : (1 / ((n : ℝ) - 1)) * (Bcoef * y) ≤ C_B * (1 + y ^ 2) := by
      have h_abs := le_abs_self ((1 / ((n : ℝ) - 1)) * (Bcoef * y))
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_sub1), abs_mul, abs_of_nonneg hy] at h_abs
      exact h_abs.trans ((mul_le_mul h1_sub (mul_le_mul hB_cb
        (by nlinarith [sq_nonneg (y - 1)] : y ≤ 1 + y ^ 2) hy (by positivity))
        (by positivity) zero_le_one).trans_eq (one_mul _))
    have ht3 : (1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef ≤ C_C * (1 + y ^ 2) := by
      have hC_le : Ccoef ≤ C_C := (le_abs_self Ccoef).trans hC_cb
      have hC_C_nn : 0 ≤ C_C := by positivity
      calc (1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef
          ≤ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * C_C := mul_le_mul_of_nonneg_left hC_le (by positivity)
        _ ≤ 1 * C_C := mul_le_mul_of_nonneg_right h1_prod hC_C_nn
        _ = C_C := one_mul _
        _ ≤ C_C * (1 + y ^ 2) := le_mul_of_one_le_right hC_C_nn (by linarith [sq_nonneg y])
    dsimp only [C_sq]; linarith
  have hw_bound : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ 1 + s ^ 2) y ≤ C_sq * (1 + y ^ 2) := by
    rw [boasBuckDurrmeyerOp_add B (durrmeyerAdmissible_const n 1) (durrmeyerAdmissible_sq hn2) hy,
      boasBuckDurrmeyerOp_one B hn1 hy]
    have h1_le : 1 ≤ 1 + y ^ 2 := by linarith [sq_nonneg y]
    linarith [show (C_sq - 1) * (1 + y ^ 2) = C_sq * (1 + y ^ 2) - (1 + y ^ 2) by ring]
  have hop_h : |boasBuckDurrmeyerOp B n h y| ≤ K * (C_sq * (1 + y ^ 2)) := by
    have hmono :=
      boasBuckDurrmeyerOp_mono B hn1 hadm_h.abs (hadm_w.const_mul K) hy (fun s hs ↦ hK s hs)
    rw [boasBuckDurrmeyerOp_const_mul B K hadm_w hy] at hmono
    exact (abs_boasBuckDurrmeyerOp_le B hn1 hadm_h hy).trans
      (hmono.trans (mul_le_mul_of_nonneg_left hw_bound hK0))
  calc |boasBuckDurrmeyerOp B n h y - h y| ≤ |boasBuckDurrmeyerOp B n h y| + |h y| := abs_sub _ _
    _ ≤ K * (C_sq * (1 + y ^ 2)) + K * (1 + y ^ 2) := add_le_add hop_h (hK y hy)
    _ = K * (C_sq + 1) * (1 + y ^ 2) := by ring

private lemma eventually_weightedNorm_central_two_lt (B : BoasBuckSetup)
    (hξ1 : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hξ2 : Tendsto (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
      boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x / (1 + x ^ 2) ≤ η := by
  obtain ⟨⟨M₁, hM₁, hbound1⟩, ⟨M₂, hM₂, hbound2⟩⟩ := exists_bounds_log_derivs_w B hξ1 hξ2 hT1 hU1
  set M : ℝ := 2 * M₂ + 2 * M₁ + 3
  set δ : ℝ := min 1 (η / (4 * M))
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  set C₁ : ℝ := 2 * |deriv B.S 1 / B.S 1| * M₁ + |2 + iteratedDeriv 2 B.U 1| * M₁ +
    2 * |deriv B.V 1| * M₂ + 1
  set C_d1 : ℝ := 2 * (|deriv B.S 1 / B.S 1| + |deriv B.V 1| * M₁) + 1
  set C₂ : ℝ := |(iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1| +
    |2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1| * M₁ +
    (deriv B.V 1) ^ 2 * M₂ + 1
  have hC₁0 : 0 < C₁ := by positivity
  have hCd10 : 0 < C_d1 := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  have hlim1 : Tendsto (fun n : ℕ ↦ C₁ / ((n : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_d1 : Tendsto (fun n : ℕ ↦ C_d1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ ↦ C₂ / ((n : ℝ) * ((n : ℝ) - 1))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; nlinarith
  have hfar1 :=
    eventually_abs_log_deriv_sub_one_w B hξ1 hT1 hU1 hδ0 (by positivity : 0 < η / 16)
  have hfar2 :=
    eventually_abs_log_deriv_sub_one_w B hξ2 hT1 hU1 hδ0 (by positivity : 0 < η / 16)
  have hratio_ev := tendsto_natCast_div_sub_one_w.eventually
    (Metric.ball_mem_nhds 1 (by positivity : 0 < η / (16 * M₂)))
  filter_upwards [eventually_ge_atTop 2, hlim1.eventually (gt_mem_nhds (by positivity : 0 < η / 4)),
    hlim_d1.eventually (gt_mem_nhds (by positivity : 0 < η / 4)),
    hlim2.eventually (gt_mem_nhds (by positivity : 0 < η / 4)),
    hratio_ev, hfar1, hfar2] with n hn2 ht1 htd1 ht2 hrat hfar1_n hfar2_n x hx
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hden : 0 < 1 + x ^ 2 := by positivity
  have h1_le : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  set r1 : ℝ := deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)
  set r2 : ℝ := iteratedDeriv 2 B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)
  have hg1_le : |r1| ≤ M₁ := hbound1 _ (quadArg_ge_V_one_w B n hx hT1 hU1)
  have hg2_le : |r2| ≤ M₂ := hbound2 _ (quadArg_ge_V_one_w B n hx hT1 hU1)
  obtain ⟨hB_cb, hC_cb⟩ := boasBuckDurrmeyerOp_sq_coeff_bounds B hbound1 hbound2 hT1 hU1 n hx
  rw [boasBuckDurrmeyerOp_central_two B hn2 hx]
  set A : ℝ := ((n : ℝ) / ((n : ℝ) - 1)) * r2 - 2 * r1 + 1
  set Bcoef : ℝ := 2 * (deriv B.S 1 / B.S 1) * r1 +
    (2 + iteratedDeriv 2 B.U 1) * r1 + 2 * deriv B.V 1 * r2
  set Dcoef : ℝ := deriv B.S 1 / B.S 1 + deriv B.V 1 * r1
  set Ccoef : ℝ := (iteratedDeriv 2 B.S 1 + 2 * deriv B.S 1) / B.S 1 +
    (2 * (deriv B.S 1 / B.S 1) * deriv B.V 1 + 2 * deriv B.V 1 + iteratedDeriv 2 B.V 1) * r1 +
    (deriv B.V 1) ^ 2 * r2
  have hA : |A * x ^ 2| / (1 + x ^ 2) ≤ η / 4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x), mul_div_assoc]
    rcases le_or_gt x δ with hxδ | hxδ
    · have hrat_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hn_sub1]; linarith
      have hd_le : |A| ≤ M := by
        have hm2 := mul_le_mul hrat_le hg2_le (abs_nonneg r2) zero_le_two
        calc |A| ≤ |((n : ℝ) / ((n : ℝ) - 1)) * r2 - 2 * r1| + |(1 : ℝ)| := abs_add_le _ _
          _ ≤ |((n : ℝ) / ((n : ℝ) - 1)) * r2| + |2 * r1| + 1 := by
              rw [abs_one]; linarith [abs_sub (((n : ℝ) / ((n : ℝ) - 1)) * r2) (2 * r1)]
          _ = ((n : ℝ) / ((n : ℝ) - 1)) * |r2| + 2 * |r1| + 1 := by
              rw [abs_mul, abs_of_pos (div_pos hn_pos hn_sub1), abs_mul,
                abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
          _ ≤ 2 * M₂ + 2 * M₁ + 1 := by linarith
          _ ≤ M := by dsimp only [M]; linarith
      have hx2 : x ^ 2 ≤ δ := by
        calc x ^ 2 = x * x := sq x
          _ ≤ 1 * δ := mul_le_mul (hxδ.trans (min_le_left _ _)) hxδ hx zero_le_one
          _ = δ := one_mul δ
      have hx2_div : x ^ 2 / (1 + x ^ 2) ≤ δ :=
        (div_le_self (sq_nonneg x) h1_le).trans hx2
      calc |A| * (x ^ 2 / (1 + x ^ 2))
          ≤ M * (η / (4 * M)) := mul_le_mul hd_le (hx2_div.trans (min_le_right _ _))
            (div_nonneg (sq_nonneg x) hden.le) (by positivity)
        _ = η / 4 := by field_simp [(by positivity : 4 * M ≠ 0)]; exact div_self (by positivity)
    · rw [Real.dist_eq] at hrat
      have hd_le : |A| ≤ η / 4 := by
        rw [show A = (((n : ℝ) / ((n : ℝ) - 1) - 1) * r2 + (r2 - 1)) - 2 * (r1 - 1) by
          dsimp only [A]; ring]
        have hr2_prod := mul_le_mul hrat.le hg2_le (abs_nonneg _) (by positivity)
        have hf2 := (hfar2_n x hxδ.le).le
        have hf1 := (hfar1_n x hxδ.le).le
        calc |(((n : ℝ) / ((n : ℝ) - 1) - 1) * r2 + (r2 - 1)) - 2 * (r1 - 1)|
            ≤ |((n : ℝ) / ((n : ℝ) - 1) - 1) * r2 + (r2 - 1)| + |2 * (r1 - 1)| := abs_sub _ _
          _ ≤ |((n : ℝ) / ((n : ℝ) - 1) - 1)| * |r2| + |r2 - 1| + 2 * |r1 - 1| := by
              have h1 := abs_add_le (((n : ℝ) / ((n : ℝ) - 1) - 1) * r2) (r2 - 1)
              rw [abs_mul] at h1
              rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
              linarith
          _ ≤ (η / (16 * M₂)) * M₂ + η / 16 + 2 * (η / 16) := by linarith
          _ = η / 4 := by field_simp [hM₂.ne']; ring
      calc |A| * (x ^ 2 / (1 + x ^ 2))
          ≤ (η / 4) * 1 := mul_le_mul hd_le (sq_div_one_add_sq_le_one x)
            (div_nonneg (sq_nonneg x) hden.le) (by positivity)
        _ = η / 4 := mul_one _
  have hB_term : |(1 / ((n : ℝ) - 1)) * (Bcoef * x)| / (1 + x ^ 2) ≤ η / 4 := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_sub1), abs_mul, abs_of_nonneg hx,
      mul_div_assoc, mul_div_assoc]
    have hbr : |Bcoef| ≤ C₁ := by dsimp only [C₁]; linarith [hB_cb]
    calc (1 / ((n : ℝ) - 1)) * (|Bcoef| * (x / (1 + x ^ 2)))
        ≤ C₁ / ((n : ℝ) - 1) := by
          rw [one_div_mul_eq_div]; refine div_le_div_of_nonneg_right ?_ hn_sub1.le
          simpa using mul_le_mul hbr (x_div_one_add_sq_le_one x)
            (div_nonneg hx hden.le) hC₁0.le
      _ ≤ η / 4 := ht1.le
  have hD_term : |(2 / (n : ℝ)) * (Dcoef * x)| / (1 + x ^ 2) ≤ η / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / (n : ℝ)), abs_mul, abs_of_nonneg hx,
      mul_div_assoc, mul_div_assoc]
    have hdr : 2 * |Dcoef| ≤ C_d1 := by
      have h1 : |Dcoef| ≤ |deriv B.S 1 / B.S 1| + |deriv B.V 1| * |r1| := by
        calc |Dcoef| ≤ |deriv B.S 1 / B.S 1| + |deriv B.V 1 * r1| := abs_add_le _ _
          _ = |deriv B.S 1 / B.S 1| + |deriv B.V 1| * |r1| := by rw [abs_mul]
      have h2 := mul_le_mul_of_nonneg_left hg1_le (abs_nonneg (deriv B.V 1))
      dsimp only [C_d1]; linarith
    calc (2 / (n : ℝ)) * (|Dcoef| * (x / (1 + x ^ 2)))
        ≤ C_d1 / (n : ℝ) := by
          rw [show (2 / (n : ℝ)) * (|Dcoef| * (x / (1 + x ^ 2))) =
              ((2 * |Dcoef|) * (x / (1 + x ^ 2))) / (n : ℝ) by ring]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          simpa using mul_le_mul hdr (x_div_one_add_sq_le_one x)
            (div_nonneg hx hden.le) hCd10.le
      _ ≤ η / 4 := htd1.le
  have hC_term : |(1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef| / (1 + x ^ 2) ≤ η / 4 := by
    refine (div_le_self (abs_nonneg _) h1_le).trans ?_
    rw [abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos hn_pos hn_sub1)), one_div_mul_eq_div]
    have hnum : |Ccoef| ≤ C₂ := by dsimp only [C₂]; linarith [hC_cb]
    exact (div_le_div_of_nonneg_right hnum (mul_nonneg hn_pos.le hn_sub1.le)).trans ht2.le
  refine (div_le_div_of_nonneg_right (le_abs_self _) hden.le).trans ?_
  calc |A * x ^ 2 + (1 / ((n : ℝ) - 1)) * (Bcoef * x) - (2 / (n : ℝ)) * (Dcoef * x) +
          (1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef| / (1 + x ^ 2)
      ≤ (|A * x ^ 2| + |(1 / ((n : ℝ) - 1)) * (Bcoef * x)| +
          |(2 / (n : ℝ)) * (Dcoef * x)| +
          |(1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef|) / (1 + x ^ 2) := by
        refine div_le_div_of_nonneg_right ?_ hden.le
        have h1 := abs_add_le (A * x ^ 2 + (1 / ((n : ℝ) - 1)) * (Bcoef * x) -
          (2 / (n : ℝ)) * (Dcoef * x)) ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef)
        have h2 := abs_sub (A * x ^ 2 + (1 / ((n : ℝ) - 1)) * (Bcoef * x))
          ((2 / (n : ℝ)) * (Dcoef * x))
        have h3 := abs_add_le (A * x ^ 2) ((1 / ((n : ℝ) - 1)) * (Bcoef * x))
        linarith
    _ = |A * x ^ 2| / (1 + x ^ 2) + |(1 / ((n : ℝ) - 1)) * (Bcoef * x)| / (1 + x ^ 2) +
          |(2 / (n : ℝ)) * (Dcoef * x)| / (1 + x ^ 2) +
          |(1 / ((n : ℝ) * ((n : ℝ) - 1))) * Ccoef| / (1 + x ^ 2) := by ring
    _ ≤ η / 4 + η / 4 + η / 4 + η / 4 := by linarith
    _ = η := by ring

/-- Weighted Korovkin convergence theorem (Theorem 4.1 of `arXiv:2503.02243v1`): for every
$f \in C_B^*[0, \infty)$, under $\xi'(t)/\xi(t) \to 1$, $\xi''(t)/\xi(t) \to 1$,
$\mathcal{T}(1) \ge 0$, and $\mathcal{U}(1) > 0$,
$\lim_{n \to \infty} \|\tilde{\mathcal{B}}_n(f; \cdot) - f\|_{x^2} = 0$. -/
theorem tendsto_weightedNorm_boasBuckDurrmeyerOp (B : BoasBuckSetup)
    (hξ1 : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hξ2 : Tendsto (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    {f : ℝ → ℝ} (hf : MemWeightedConv f) :
    Tendsto (fun n : ℕ ↦ weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n f x - f x))
      atTop (𝓝 0) := by
  obtain ⟨hf_quad, L, hf_lim⟩ := hf
  obtain ⟨⟨M₁, hM₁, hbound1⟩, ⟨M₂, hM₂, hbound2⟩⟩ := exists_bounds_log_derivs_w B hξ1 hξ2 hT1 hU1
  let g : ℝ → ℝ := fun x ↦ f x - L * (1 + x ^ 2)
  have hg_quad : MemQuadGrowth g := by
    obtain ⟨hcont, K, hK0, hK⟩ := hf_quad
    refine ⟨hcont.sub (continuousOn_const.mul
        (continuousOn_const.add (continuous_pow 2).continuousOn)),
      K + |L|, by positivity, fun x hx ↦ ?_⟩
    calc |f x - L * (1 + x ^ 2)| ≤ |f x| + |L * (1 + x ^ 2)| := abs_sub _ _
      _ = |f x| + |L| * (1 + x ^ 2) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + x ^ 2)]
      _ ≤ K * (1 + x ^ 2) + |L| * (1 + x ^ 2) := by linarith [hK x hx]
      _ = (K + |L|) * (1 + x ^ 2) := by ring
  have hg_lim : Tendsto (fun x : ℝ ↦ g x / (1 + x ^ 2)) atTop (𝓝 0) := by
    rw [show (fun x : ℝ ↦ g x / (1 + x ^ 2)) = fun x : ℝ ↦ f x / (1 + x ^ 2) - L by
      ext x; dsimp only [g]; field_simp [(by positivity : 1 + x ^ 2 ≠ 0)]]
    simpa using hf_lim.sub_const L
  obtain ⟨_, _, _, h_one_add_sq⟩ :=
    tendsto_weightedNorm_boasBuckDurrmeyerOp_monomial B hξ1 hξ2 hT1 hU1
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨C, hC0, hpt⟩ := exists_weighted_quad_majorant hg_quad.1 hg_lim hε
  have hq_ev := eventually_weightedNorm_central_two_lt B hξ1 hξ2 hT1 hU1
    (by positivity : 0 < ε / (4 * C))
  have h3_ev :=
    h_one_add_sq.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (4 * (|L| + 1))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and (hq_ev.and h3_ev))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn2, hq_n, hw3⟩ := hN n hn
  have hn1 : 1 ≤ n := by omega
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedNorm_nonneg _)] at hw3
  have hb3 := bddAbove_weightedNorm_op_sub B hM₁ hM₂ hbound1 hbound2 hT1 hU1 hn2
    ((continuous_const.add (continuous_pow 2)).continuousOn.aestronglyMeasurable measurableSet_Ioi)
    zero_le_one fun s _ ↦ by
      change |1 + s ^ 2| ≤ 1 * (1 + s ^ 2)
      rw [one_mul, abs_of_pos (by positivity : 0 < 1 + s ^ 2)]
  have hwn_le : weightedNorm (fun x ↦ boasBuckDurrmeyerOp B n f x - f x) ≤ 3 * ε / 4 := by
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩; dsimp only; split_ifs with hx
    · have hden : 0 < 1 + x ^ 2 := by positivity
      have hadm_1 := durrmeyerAdmissible_const n 1; have hadm_sq := durrmeyerAdmissible_sq hn2
      have hadm_w := hadm_1.add hadm_sq
      have hadm_g := hg_quad.memPolyGrowth.durrmeyerAdmissible zero_lt_two (by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2; linarith)
      have hadm_gx := durrmeyerAdmissible_const n (g x)
      have hadm_q : DurrmeyerAdmissible n (fun s : ℝ ↦ (s - x) ^ 2) := by
        rw [show (fun s : ℝ ↦ (s - x) ^ 2) = fun s : ℝ ↦ s ^ 2 + ((-2 * x) * s + x ^ 2) by
          ext; ring]
        exact hadm_sq.add (((durrmeyerAdmissible_id hn1).const_mul (-2 * x)).add
          (durrmeyerAdmissible_const n (x ^ 2)))
      have hadm_rhs :=
        (durrmeyerAdmissible_const n ((ε / 4) * (1 + x ^ 2))).add (hadm_q.const_mul C)
      have hlin_f : boasBuckDurrmeyerOp B n f x - f x =
          (boasBuckDurrmeyerOp B n g x - g x) +
            L * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ 1 + s ^ 2) x - (1 + x ^ 2)) := by
        rw [show f = fun s : ℝ ↦ g s + L * (1 + s ^ 2) by ext s; dsimp only [g]; ring,
          boasBuckDurrmeyerOp_add B hadm_g (hadm_w.const_mul L) hx,
          boasBuckDurrmeyerOp_const_mul B L hadm_w hx]; ring
      have hgx_op : boasBuckDurrmeyerOp B n (fun _ : ℝ ↦ g x) x = g x := by
        rw [show (fun _ : ℝ ↦ g x) = fun _ : ℝ ↦ g x * 1 by ext; ring,
          boasBuckDurrmeyerOp_const_mul B (g x) hadm_1 hx,
          boasBuckDurrmeyerOp_one B hn1 hx, mul_one]
      have hmono := boasBuckDurrmeyerOp_mono B hn1 (hadm_g.sub hadm_gx).abs hadm_rhs hx (hpt x hx)
      rw [boasBuckDurrmeyerOp_add B (durrmeyerAdmissible_const n ((ε / 4) * (1 + x ^ 2)))
            (hadm_q.const_mul C) hx, boasBuckDurrmeyerOp_const_mul B C hadm_q hx,
          show (fun _ : ℝ ↦ (ε / 4) * (1 + x ^ 2)) = fun _ : ℝ ↦ ((ε / 4) * (1 + x ^ 2)) * 1 by
            ext; ring,
          boasBuckDurrmeyerOp_const_mul B ((ε / 4) * (1 + x ^ 2)) hadm_1 hx,
          boasBuckDurrmeyerOp_one B hn1 hx, mul_one] at hmono
      have habs_g := abs_boasBuckDurrmeyerOp_le B hn1 (hadm_g.sub hadm_gx) hx
      rw [boasBuckDurrmeyerOp_sub B hadm_g hadm_gx hx, hgx_op] at habs_g
      have h3_bound : |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ 1 + s ^ 2) x - (1 + x ^ 2)| /
          (1 + x ^ 2) ≤ ε / (4 * (|L| + 1)) :=
        (le_csSup hb3 ⟨x, ite_eq_left_iff.mpr fun h ↦ absurd hx h⟩).trans hw3.le
      have hq_div := hq_n x hx
      have hg_div : |boasBuckDurrmeyerOp B n g x - g x| / (1 + x ^ 2) ≤ ε / 2 := by
        have hstep := div_le_div_of_nonneg_right (habs_g.trans hmono) hden.le
        rw [add_div, mul_div_cancel_right₀ _ hden.ne', mul_div_assoc] at hstep
        have := mul_le_mul_of_nonneg_left hq_div hC0.le
        field_simp [hC0.ne'] at this
        exact (div_le_iff₀ hden).mpr (by linarith)
      have hL_div : |L * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ 1 + s ^ 2) x - (1 + x ^ 2))| /
            (1 + x ^ 2) ≤ ε / 4 := by
        rw [abs_mul, mul_div_assoc]
        have hne : |L| + 1 ≠ 0 := by positivity
        calc |L| * (|boasBuckDurrmeyerOp B n (fun s : ℝ ↦ 1 + s ^ 2) x - (1 + x ^ 2)| /
              (1 + x ^ 2))
            ≤ (|L| + 1) * (ε / (4 * (|L| + 1))) := mul_le_mul (by linarith) h3_bound
              (div_nonneg (abs_nonneg _) hden.le) (by positivity)
          _ = ε / 4 := by field_simp [hne]
      rw [hlin_f]
      have htri := div_le_div_of_nonneg_right (abs_add_le (boasBuckDurrmeyerOp B n g x - g x)
        (L * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ 1 + s ^ 2) x - (1 + x ^ 2)))) hden.le
      rw [add_div] at htri; linarith
    · positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedNorm_nonneg _)]; linarith

/-- Higher-weight convergence corollary (Corollary 4.1 of `arXiv:2503.02243v1`): for every
$\alpha > 0$ and $f \in C_B^*[0, \infty)$, under $\xi'(t)/\xi(t) \to 1$, $\xi''(t)/\xi(t) \to 1$,
$\mathcal{T}(1) \ge 0$, and $\mathcal{U}(1) > 0$,
$\lim_{n \to \infty} \sup_{x \ge 0}
  \frac{|\tilde{\mathcal{B}}_n(f; x) - f(x)|}{(1 + x^2)^{1 + \alpha}} = 0$. -/
theorem tendsto_higherWeightedNorm_boasBuckDurrmeyerOp (B : BoasBuckSetup)
    (hξ1 : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hξ2 : Tendsto (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} (hf : MemWeightedConv f) :
    Tendsto
      (fun n : ℕ ↦
        sSup (Set.range fun x : ℝ ↦
          if 0 ≤ x then |boasBuckDurrmeyerOp B n f x - f x| / (1 + x ^ 2) ^ (1 + α) else 0))
      atTop (𝓝 0) := by
  obtain ⟨⟨M₁, hM₁, hbound1⟩, ⟨M₂, hM₂, hbound2⟩⟩ := exists_bounds_log_derivs_w B hξ1 hξ2 hT1 hU1
  obtain ⟨hcont_f, K_f, hKf0, hKf⟩ := hf.1
  have hm_f : AEStronglyMeasurable f (Measure.restrict volume (Ioi 0)) :=
    (hcont_f.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_weightedNorm_boasBuckDurrmeyerOp B hξ1 hξ2 hT1 hU1 hf)
    (Filter.Eventually.of_forall fun n ↦ ?_) ?_
  · by_cases hbdd : BddAbove (Set.range fun x : ℝ ↦
        if 0 ≤ x then |boasBuckDurrmeyerOp B n f x - f x| / (1 + x ^ 2) ^ (1 + α) else 0)
    · exact le_csSup hbdd ⟨-1, by simp⟩
    · exact (Real.sSup_of_not_bddAbove hbdd).ge
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hbdd_n := bddAbove_weightedNorm_op_sub B hM₁ hM₂ hbound1 hbound2 hT1 hU1 hn2 hm_f hKf0 hKf
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩; dsimp only; split_ifs with hx
    · have hpow_ge : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ (1 + α) :=
        (Real.rpow_one (1 + x ^ 2)).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg x]) (by linarith))
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hpow_ge).trans
        (le_csSup hbdd_n ⟨x, ite_eq_left_iff.mpr fun h ↦ absurd hx h⟩)
    · exact weightedNorm_nonneg _

end Papers.arxiv_2503_02243
