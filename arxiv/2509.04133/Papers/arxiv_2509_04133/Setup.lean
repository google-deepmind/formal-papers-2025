module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Medyakov, Gleb Molodtsov, Grigoriy
   Evseev, Egor Petrov, Aleksandr Beznosikov, "Shuffling Heuristic in Variational Inequalities:
   Establishing New Convergence Guarantees", arXiv:2509.04133, https://arxiv.org/abs/2509.04133.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Composite Variational Inequality Setup, Examples, Basic Inequalities, and Shuffling PMFs

Foundational variational inequality formulations, proximal operator characterizations, motivating
convex optimization and convex-concave saddle-point examples, Euclidean/Hilbert norm inequalities,
finite-sum operator assumptions, Tikhonov regularization, and discrete probability mass function
(`PMF`) expectations for random permutations and Bernoulli updates under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_04133.IsCompositeVISol`, `Papers.arxiv_2509_04133.proxStep`:
  composite variational inequality solution predicate and real-stepsize Hilbert proximal step
  $\mathrm{prox}_{\gamma g}(x)$, with extended-real, subdifferential, variational inequality,
  nonexpansiveness, and fixed-point characterizations.
* `Papers.arxiv_2509_04133.isCompositeVISol_grad_iff_forall_le`,
  `Papers.arxiv_2509_04133.isCompositeVISol_grad_iff_isMinOn`: equivalence between composite
  variational inequalities with $F = \nabla f$ and convex regularized minimization of $f + g$.
* `Papers.arxiv_2509_04133.saddleOp`, `Papers.arxiv_2509_04133.saddleReg`,
  `Papers.arxiv_2509_04133.IsCompositeSaddlePoint`,
  `Papers.arxiv_2509_04133.isCompositeVISol_saddleOp_iff_isCompositeSaddlePoint`: equivalence
  between composite variational inequalities on `WithLp 2 (Hx × Hy)` and convex-concave regularized
  saddle-point problems $\min_x \max_y [f(x, y) + g_1(x) - g_2(y)]$.
* `Papers.arxiv_2509_04133.inner_le_div_add_mul_norm_sq`,
  `Papers.arxiv_2509_04133.two_mul_inner_eq_norm_add_sq_sub`,
  `Papers.arxiv_2509_04133.neg_two_mul_norm_sq_le`,
  `Papers.arxiv_2509_04133.norm_add_sq_le_one_add_inv_mul`,
  `Papers.arxiv_2509_04133.norm_sum_sq_le_card_mul_sum_norm_sq`: inner-product and norm-squared
  inequalities on real inner product spaces.
* `Papers.arxiv_2509_04133.finiteSumOp`, `Papers.arxiv_2509_04133.IsComponentLipschitz`,
  `Papers.arxiv_2509_04133.IsComponentMonotone`,
  `Papers.arxiv_2509_04133.IsComponentStronglyMonotone`,
  `Papers.arxiv_2509_04133.IsBoundedAtSol`,
  `Papers.arxiv_2509_04133.existsUnique_isCompositeVISol`,
  `Papers.arxiv_2509_04133.tikhonovOp`: finite-sum operator structure, componentwise Lipschitz,
  monotonicity, and strong monotonicity hypotheses, variance bound at the solution,
  Banach-contraction existence and uniqueness of solutions, and Tikhonov regularization for
  monotone operators.
* `Papers.arxiv_2509_04133.pmfExpect`, `Papers.arxiv_2509_04133.pmfVecExpect`,
  `Papers.arxiv_2509_04133.uniformPermPMF`, `Papers.arxiv_2509_04133.bernoulliBoolPMF`:
  finite-support expectation operators, uniform distribution over `Equiv.Perm (Fin n)` with
  epoch-start marginal unbiasedness, and Bernoulli coin-flip distribution on `Bool`.

## Source correspondence

Read against `brainlab.tex` (`arXiv:2509.04133`):

* Section 1, Eq. (1) (`brainlab.tex:50–54`): `IsCompositeVISol`,
  `isCompositeVISol_iff_forall_ereal_le`, `isCompositeVISol_iff_neg_mem_subdifferential`,
  `isCompositeVISol_iff_proxStep_eq_self`.
* Example 1 and Eq. (2) (`brainlab.tex:55–61`):
  `isCompositeVISol_grad_iff_forall_le`, `isCompositeVISol_grad_iff_isMinOn`.
* Example 2 and Eq. (3) (`brainlab.tex:63–69`): `saddleOp`, `saddleReg`,
  `IsCompositeSaddlePoint`, `isCompositeVISol_saddleOp_iff_isCompositeSaddlePoint`.
* Eq. (4) (`brainlab.tex:76–78`) and Assumptions 1–3 (`brainlab.tex:174–182`): `finiteSumOp`,
  `IsComponentLipschitz`, `IsComponentStronglyMonotone`, `IsBoundedAtSol`,
  `existsUnique_isCompositeVISol`, `existsUnique_isCompositeVISol_finiteSumOp`.
* Proximal operator setup (`brainlab.tex:184–195`), Eq. (Prox) (`brainlab.tex:509`), and Eq. (7)
  (`brainlab.tex:522–524`): `proxStep`, `eq_proxStep_iff`, `eq_proxStep_one_iff`,
  `proxStep_variational_ineq`, `proxStep_sub_smul_variational_ineq`, `norm_proxStep_sub_sq_le`,
  `norm_proxStep_sub_le`.
* Remark 1 (`brainlab.tex:265–267`) and Remark 2 (`brainlab.tex:324–326`): `IsComponentMonotone`,
  `tikhonovOp`, `tikhonovOp_stronglyMonotone`, `tikhonovOp_lipschitz`, `norm_tikhonov_sol_sub_le`,
  `tikhonov_sol_variational_residual_le`, `tikhonov_approx_variational_residual_le`.
* Appendix B (`brainlab.tex:501–510`, Eqs. (Scalar)–(Sum)): `inner_le_div_add_mul_norm_sq`,
  `two_mul_inner_le_div_add_mul_norm_sq`, `neg_div_sub_mul_norm_sq_le_inner`,
  `two_mul_inner_eq_norm_add_sq_sub`, `two_mul_inner_sub_eq_norm_sub_sq`, `norm_add_sq_le_two_mul`,
  `neg_two_mul_norm_sq_le`, `neg_norm_add_sq_le`, `neg_norm_sub_sq_le`,
  `norm_add_sq_le_one_add_inv_mul`, `norm_sub_sq_le_one_add_inv_mul`,
  `norm_sum_sq_le_card_mul_sum_norm_sq`, `norm_sum_fin_sq_le`.
* Shuffling permutations (`brainlab.tex:204–248, 573`) and Algorithm 3 line 11 Bernoulli updates
  (`brainlab.tex:290–293, 804–806`): `pmfExpect`, `pmfVecExpect`, `uniformPermPMF`,
  `pmfExpect_uniformPermPMF_eval`, `pmfVecExpect_uniformPermPMF_apply_op`,
  `pmfExpect_uniformPermPMF_norm_sq`, `bernoulliBoolPMF`, `pmfExpect_bernoulliBoolPMF`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_04133

/-! ### Composite variational inequalities and Hilbert proximal steps -/

section ProxStepDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Real-stepsize proximal operator $\mathrm{prox}_{\gamma g}(x)$, defined via
`TauCeti.proximalMap g γ.toNNReal x` so that for `0 < γ` it minimizes
`y ↦ g y + ‖x - y‖ ^ 2 / (2 * γ)`. -/
@[expose] def proxStep (g : H → EReal) (γ : ℝ) (x : H) : H := TauCeti.proximalMap g γ.toNNReal x

/-- Defining formula for `proxStep`. -/
theorem proxStep_def (g : H → EReal) (γ : ℝ) (x : H) :
    proxStep g γ x = TauCeti.proximalMap g γ.toNNReal x := rfl
/-- Coercing a nonnegative stepsize `γ : ℝ≥0` into `proxStep` recovers `TauCeti.proximalMap`. -/
@[simp, grind =] theorem proxStep_coe_nnreal (g : H → EReal) (γ : ℝ≥0) (x : H) :
    proxStep g (γ : ℝ) x = TauCeti.proximalMap g γ x := by rw [proxStep_def, Real.toNNReal_coe]
/-- For a proper regularizer `g`, `proxStep g γ x` never has regularizer value `⊥`. -/
theorem apply_proxStep_ne_bot {g : H → EReal} (hproper : TauCeti.IsProper g) (γ : ℝ) (x : H) :
    g (proxStep g γ x) ≠ ⊥ := hproper.ne_bot _

/-- For the zero regularizer `0 : H → EReal`, `proxStep` is the identity map. -/
@[simp, grind =] theorem proxStep_zero_fun [NormedSpace ℝ H] (γ : ℝ) (x : H) :
    proxStep (0 : H → EReal) γ x = x := by
  simpa [TauCeti.proxGradStep_def, proxStep_def] using
    TauCeti.proxGradStep_zero_regularizer (0 : H → H) γ.toNNReal x

end ProxStepDefs

section CompositeVI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `zStar : H` solves the composite variational inequality associated with an operator
`F : H → H` and an extended-real regularizer `g : H → EReal` when `g zStar` is finite and
`0 ≤ ⟪F zStar, z - zStar⟫_ℝ + (g z).toReal - (g zStar).toReal` for every `z` where `g z` is
finite. -/
@[expose] def IsCompositeVISol (F : H → H) (g : H → EReal) (zStar : H) : Prop :=
  g zStar ≠ ⊥ ∧ g zStar ≠ ⊤ ∧
    ∀ z : H, g z ≠ ⊥ → g z ≠ ⊤ → 0 ≤ ⟪F zStar, z - zStar⟫_ℝ + (g z).toReal - (g zStar).toReal

/-- Defining formula for `IsCompositeVISol`. -/
theorem isCompositeVISol_def (F : H → H) (g : H → EReal) (zStar : H) :
    IsCompositeVISol F g zStar ↔ g zStar ≠ ⊥ ∧ g zStar ≠ ⊤ ∧
      ∀ z : H, g z ≠ ⊥ → g z ≠ ⊤ →
        0 ≤ ⟪F zStar, z - zStar⟫_ℝ + (g z).toReal - (g zStar).toReal := Iff.rfl
/-- Simp characterization of `IsCompositeVISol`. -/
@[simp, grind =] theorem isCompositeVISol_iff {F : H → H} {g : H → EReal} {zStar : H} :
    IsCompositeVISol F g zStar ↔ g zStar ≠ ⊥ ∧ g zStar ≠ ⊤ ∧
      ∀ z : H, g z ≠ ⊥ → g z ≠ ⊤ →
        0 ≤ ⟪F zStar, z - zStar⟫_ℝ + (g z).toReal - (g zStar).toReal := Iff.rfl

/-- A composite variational inequality solution never has regularizer value `⊥`. -/
theorem IsCompositeVISol.ne_bot {F : H → H} {g : H → EReal} {zStar : H}
    (h : IsCompositeVISol F g zStar) : g zStar ≠ ⊥ := h.1
/-- A composite variational inequality solution lies in the effective domain `g zStar ≠ ⊤`. -/
theorem IsCompositeVISol.ne_top {F : H → H} {g : H → EReal} {zStar : H}
    (h : IsCompositeVISol F g zStar) : g zStar ≠ ⊤ := h.2.1
/-- Forward variational inequality at any point `z` where `g z` is finite. -/
theorem IsCompositeVISol.inner_add_sub_nonneg {F : H → H} {g : H → EReal} {zStar : H}
    (h : IsCompositeVISol F g zStar) {z : H} (hbot : g z ≠ ⊥) (htop : g z ≠ ⊤) :
    0 ≤ ⟪F zStar, z - zStar⟫_ℝ + (g z).toReal - (g zStar).toReal := h.2.2 z hbot htop

/-- Negated variational inequality `⟪F zStar, zStar - z⟫_ℝ + (g zStar).toReal - (g z).toReal ≤ 0`
at any point `z` where `g z` is finite. -/
theorem IsCompositeVISol.inner_add_sub_nonpos {F : H → H} {g : H → EReal} {zStar : H}
    (h : IsCompositeVISol F g zStar) {z : H} (hbot : g z ≠ ⊥) (htop : g z ≠ ⊤) :
    ⟪F zStar, zStar - z⟫_ℝ + (g zStar).toReal - (g z).toReal ≤ 0 := by
  have hge := h.inner_add_sub_nonneg hbot htop
  rw [← neg_sub z zStar, inner_neg_right]; linarith

/-- For proper `g`, `0 ≤ ⟪F zStar, z - zStar⟫_ℝ + (g z).toReal - (g zStar).toReal` when `g z ≠ ⊤`.
-/
theorem IsCompositeVISol.inner_add_sub_nonneg_of_isProper {F : H → H} {g : H → EReal} {zStar : H}
    (h : IsCompositeVISol F g zStar) (hproper : TauCeti.IsProper g) {z : H} (htop : g z ≠ ⊤) :
    0 ≤ ⟪F zStar, z - zStar⟫_ℝ + (g z).toReal - (g zStar).toReal :=
  h.inner_add_sub_nonneg (hproper.ne_bot z) htop

/-- For proper `g`, `⟪F zStar, zStar - z⟫_ℝ + (g zStar).toReal - (g z).toReal ≤ 0` when `g z ≠ ⊤`.
-/
theorem IsCompositeVISol.inner_add_sub_nonpos_of_isProper {F : H → H} {g : H → EReal} {zStar : H}
    (h : IsCompositeVISol F g zStar) (hproper : TauCeti.IsProper g) {z : H} (htop : g z ≠ ⊤) :
    ⟪F zStar, zStar - z⟫_ℝ + (g zStar).toReal - (g z).toReal ≤ 0 :=
  h.inner_add_sub_nonpos (hproper.ne_bot z) htop

/-- When `g` avoids `⊥` everywhere and `g zStar ≠ ⊤`, `IsCompositeVISol F g zStar` is equivalent to
`((⟪F zStar, zStar - z⟫_ℝ : ℝ) : EReal) + g zStar ≤ g z` for all `z : H`. -/
theorem isCompositeVISol_iff_forall_ereal_le {F : H → H} {g : H → EReal} {zStar : H}
    (hbot : ∀ z, g z ≠ ⊥) (htop : g zStar ≠ ⊤) :
    IsCompositeVISol F g zStar ↔
      ∀ z : H, ((⟪F zStar, zStar - z⟫_ℝ : ℝ) : EReal) + g zStar ≤ g z := by
  rw [isCompositeVISol_iff]
  refine ⟨fun h z ↦ ?_, fun h ↦ ⟨hbot zStar, htop, fun z _ hz_top ↦ ?_⟩⟩
  · rcases eq_or_ne (g z) ⊤ with hz_top | hz_top
    · rw [hz_top]; exact le_top
    · have hle := h.2.2 z (hbot z) hz_top
      rw [← EReal.coe_toReal htop (hbot zStar), ← EReal.coe_toReal hz_top (hbot z),
        ← EReal.coe_add, EReal.coe_le_coe_iff, ← neg_sub z zStar, inner_neg_right]
      linarith
  · have hle := h z
    rw [← EReal.coe_toReal htop (hbot zStar), ← EReal.coe_toReal hz_top (hbot z),
      ← EReal.coe_add, EReal.coe_le_coe_iff, ← neg_sub z zStar, inner_neg_right] at hle
    linarith

/-- When `g` never takes the value `⊥`, `IsCompositeVISol F g zStar` holds if and only if
`-F zStar ∈ TauCeti.subdifferential (innerₗ H) g zStar`. -/
theorem isCompositeVISol_iff_neg_mem_subdifferential {F : H → H} {g : H → EReal}
    (hbot : ∀ z, g z ≠ ⊥) (zStar : H) :
    IsCompositeVISol F g zStar ↔ -F zStar ∈ TauCeti.subdifferential (innerₗ H) g zStar := by
  rcases eq_or_ne (g zStar) ⊤ with htop | htop
  · simp [IsCompositeVISol, TauCeti.mem_subdifferential_iff, htop]
  · rw [isCompositeVISol_iff_forall_ereal_le hbot htop,
      TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hbot htop]
    refine ⟨fun h z hz_top ↦ ?_, fun h z ↦ ?_⟩
    · have hle := h z
      rw [← EReal.coe_toReal htop (hbot zStar), ← EReal.coe_toReal hz_top (hbot z),
        ← EReal.coe_add, EReal.coe_le_coe_iff, ← neg_sub z zStar, inner_neg_right] at hle
      rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]; linarith
    · rcases eq_or_ne (g z) ⊤ with hz_top | hz_top
      · rw [hz_top]; exact le_top
      · have hle := h z hz_top
        rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hle
        rw [← EReal.coe_toReal htop (hbot zStar), ← EReal.coe_toReal hz_top (hbot z),
          ← EReal.coe_add, EReal.coe_le_coe_iff, ← neg_sub z zStar, inner_neg_right]
        linarith

/-- Under strict strong monotonicity `0 < μ` of `G`, the composite variational inequality for
`(G, g)` admits at most one solution. -/
theorem IsCompositeVISol.unique {G : H → H} {g : H → EReal} {μ : ℝ} (hμ : 0 < μ)
    (hmono : ∀ z₁ z₂ : H, μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪G z₁ - G z₂, z₁ - z₂⟫_ℝ)
    {z₁ z₂ : H} (hz₁ : IsCompositeVISol G g z₁) (hz₂ : IsCompositeVISol G g z₂) : z₁ = z₂ := by
  have h₁ := hz₁.inner_add_sub_nonneg hz₂.ne_bot hz₂.ne_top
  have h₂ := hz₂.inner_add_sub_nonneg hz₁.ne_bot hz₁.ne_top
  rw [← neg_sub z₁ z₂, inner_neg_right] at h₁
  have hsum : ⟪G z₁ - G z₂, z₁ - z₂⟫_ℝ ≤ 0 := by rw [inner_sub_left]; linarith
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right ((hmono z₁ z₂).trans hsum) hμ
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (z₁ - z₂)])
    (norm_nonneg _)))

section CompleteSpace

variable [CompleteSpace H]

/-- On a Hilbert space, for proper lower semicontinuous `g` with convex real epigraph and `0 < γ`,
`proxStep g γ x` lies in the effective domain `g (proxStep g γ x) ≠ ⊤`. -/
theorem apply_proxStep_ne_top {g : H → EReal} (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) (x : H) : g (proxStep g γ x) ≠ ⊤ :=
  TauCeti.apply_proximalMap_ne_top hproper hconv hlsc (Real.toNNReal_pos.2 hγ) x

/-- Variational characterization of the scaled proximal operator: for `0 < γ`,
`zHat = proxStep g γ z` holds if and only if `g zHat ≠ ⊤` and
`γ * ((g zHat).toReal - (g u).toReal) ≤ ⟪zHat - z, u - zHat⟫_ℝ` for every `u` with `g u ≠ ⊤`. -/
theorem eq_proxStep_iff {g : H → EReal} (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) {z zHat : H} :
    zHat = proxStep g γ z ↔ g zHat ≠ ⊤ ∧
      ∀ u : H, g u ≠ ⊤ → γ * ((g zHat).toReal - (g u).toReal) ≤ ⟪zHat - z, u - zHat⟫_ℝ := by
  have hγ_nn : 0 < γ.toNNReal := Real.toNNReal_pos.2 hγ
  have hγ_coe : (γ.toNNReal : ℝ) = γ := Real.coe_toNNReal γ hγ.le
  rw [proxStep_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hproper hconv hlsc hγ_nn,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hproper hconv hγ_nn, hγ_coe]
  rcases eq_or_ne (g zHat) ⊤ with htop | htop
  · simp [TauCeti.mem_subdifferential_iff, htop]
  · rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hproper.ne_bot htop]
    simp only [htop, ne_eq, not_false_eq_true, true_and, innerₗ_apply_apply, real_inner_smul_right]
    refine forall₂_congr fun u _ ↦ ?_
    have hinner : ⟪u - zHat, z - zHat⟫_ℝ = -⟪zHat - z, u - zHat⟫_ℝ := by
      rw [← neg_sub zHat z, inner_neg_right, real_inner_comm]
    rw [hinner]
    constructor <;> intro h
    · have hmul := mul_le_mul_of_nonneg_left h hγ.le
      have hc : γ * (γ⁻¹ * -⟪zHat - z, u - zHat⟫_ℝ) = -⟪zHat - z, u - zHat⟫_ℝ := by
        field_simp [hγ.ne']
      linarith
    · have hmul := mul_le_mul_of_nonneg_left h (inv_pos.2 hγ).le
      have hc : γ⁻¹ * (γ * ((g zHat).toReal - (g u).toReal)) =
          (g zHat).toReal - (g u).toReal := by field_simp [hγ.ne']
      linarith

/-- Unit-stepsize proximal variational characterization: `zHat = proxStep g 1 z` holds if and only
if `g zHat ≠ ⊤` and `(g zHat).toReal - (g u).toReal ≤ ⟪zHat - z, u - zHat⟫_ℝ` for every `u` with
`g u ≠ ⊤`. -/
theorem eq_proxStep_one_iff {g : H → EReal} (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) {z zHat : H} :
    zHat = proxStep g 1 z ↔ g zHat ≠ ⊤ ∧
      ∀ u : H, g u ≠ ⊤ → (g zHat).toReal - (g u).toReal ≤ ⟪zHat - z, u - zHat⟫_ℝ := by
  simpa using eq_proxStep_iff hproper hconv hlsc zero_lt_one (z := z) (zHat := zHat)

/-- Forward variational inequality for `proxStep g γ z` against any `u` with `g u ≠ ⊤`. -/
theorem proxStep_variational_ineq {g : H → EReal} (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) (z : H) {u : H} (hu : g u ≠ ⊤) :
    γ * ((g (proxStep g γ z)).toReal - (g u).toReal) ≤
      ⟪proxStep g γ z - z, u - proxStep g γ z⟫_ℝ :=
  ((eq_proxStep_iff hproper hconv hlsc hγ).1 rfl).2 u hu

/-- Forward variational inequality for a proximal-gradient step `proxStep g γ (z - γ • v)` against
any `u` with `g u ≠ ⊤`. -/
theorem proxStep_sub_smul_variational_ineq {g : H → EReal} (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) (z v : H) {u : H} (hu : g u ≠ ⊤) :
    γ * ((g (proxStep g γ (z - γ • v))).toReal - (g u).toReal) ≤
      ⟪proxStep g γ (z - γ • v) - z + γ • v, u - proxStep g γ (z - γ • v)⟫_ℝ := by
  have h := proxStep_variational_ineq hproper hconv hlsc hγ (z - γ • v) hu
  have heq : proxStep g γ (z - γ • v) - (z - γ • v) =
      proxStep g γ (z - γ • v) - z + γ • v := by abel
  rwa [heq] at h

/-- Nonexpansiveness of `proxStep` in norm for `0 < γ`. -/
theorem norm_proxStep_sub_le {g : H → EReal} (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) (x y : H) : ‖proxStep g γ x - proxStep g γ y‖ ≤ ‖x - y‖ := by
  have hlip := TauCeti.lipschitzWith_proximalMap hproper hconv hlsc (Real.toNNReal_pos.2 hγ)
  simpa [proxStep_def, dist_eq_norm] using hlip.dist_le_mul x y

/-- Nonexpansiveness of `proxStep` in squared norm for `0 < γ`. -/
theorem norm_proxStep_sub_sq_le {g : H → EReal} (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {γ : ℝ} (hγ : 0 < γ) (x y : H) : ‖proxStep g γ x - proxStep g γ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_proxStep_sub_le hproper hconv hlsc hγ x y) 2

/-- Fixed-point characterization of composite variational inequality solutions: for `0 < γ`,
`IsCompositeVISol F g zStar` holds if and only if `proxStep g γ (zStar - γ • F zStar) = zStar`. -/
theorem isCompositeVISol_iff_proxStep_eq_self {F : H → H} {g : H → EReal}
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) {γ : ℝ} (hγ : 0 < γ) (zStar : H) :
    IsCompositeVISol F g zStar ↔ proxStep g γ (zStar - γ • F zStar) = zStar := by
  have hγ_nn : 0 < γ.toNNReal := Real.toNNReal_pos.2 hγ
  have hγ_coe : (γ.toNNReal : ℝ) = γ := Real.coe_toNNReal γ hγ.le
  rw [isCompositeVISol_iff_neg_mem_subdifferential hproper.ne_bot zStar,
    ← TauCeti.proxGradStep_eq_self_iff_neg_mem_subdifferential F hproper hlsc hconv hγ_nn zStar,
    TauCeti.proxGradStep_def, proxStep_def, hγ_coe]

end CompleteSpace

end CompositeVI

/-! ### Motivating examples: convex regularized optimization and convex-concave saddles -/

section ConvexOptimizationExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasFDerivAt_innerSL_of_hasGradientAt {f : H → ℝ} {gradF : H → H}
    (hf_grad : ∀ z : H, HasGradientAt f (gradF z) z) (z : H) :
    HasFDerivAt f (innerSL ℝ (gradF z)) z := by
  have hd := (hf_grad z).hasFDerivAt
  have heq : InnerProductSpace.toDual ℝ H (gradF z) = innerSL ℝ (gradF z) := by ext v; rfl
  rwa [heq] at hd

/-- Convex regularized optimization as a composite variational inequality: for convex `f : H → ℝ`
with gradient `gradF`, convex extended-real regularizer `g` avoiding `⊥`, and `zStar` with
`g zStar ≠ ⊤`, `IsCompositeVISol gradF g zStar` holds if and only if `zStar` minimizes
`z ↦ f z + (g z).toReal` over all `z` with `g z ≠ ⊤`. -/
theorem isCompositeVISol_grad_iff_forall_le {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_grad : ∀ z : H, HasGradientAt f (gradF z) z)
    (hg_bot : ∀ z : H, g z ≠ ⊥) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {zStar : H} (hzStar : g zStar ≠ ⊤) :
    IsCompositeVISol gradF g zStar ↔
      ∀ z : H, g z ≠ ⊤ → f zStar + (g zStar).toReal ≤ f z + (g z).toReal := by
  have hproper : TauCeti.IsProper g := TauCeti.isProper_iff.2 ⟨hg_bot, zStar, hzStar⟩
  rw [isCompositeVISol_iff_neg_mem_subdifferential hg_bot zStar,
    TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hproper hg_conv hf_conv
      (hasFDerivAt_innerSL_of_hasGradientAt hf_grad) zStar]
  refine ⟨fun h z hz ↦ ?_, fun h z ↦ ?_⟩
  · have hle := h z
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_bot zStar) hzStar,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_bot z) hz, EReal.coe_le_coe_iff,
      TauCeti.compositeObj_def, TauCeti.compositeObj_def] at hle
    exact hle
  · rcases eq_or_ne (g z) ⊤ with hz | hz
    · rw [TauCeti.erealCompositeObj_def f g z, hz, EReal.coe_add_top]; exact le_top
    · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_bot zStar) hzStar,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_bot z) hz, EReal.coe_le_coe_iff,
        TauCeti.compositeObj_def, TauCeti.compositeObj_def]
      exact h z hz

/-- Extended-real `IsMinOn` formulation of the convex regularized optimization equivalence: for
`zStar` with `g zStar ≠ ⊤`, `IsCompositeVISol gradF g zStar` holds if and only if `zStar` is a
global minimizer of `z ↦ (f z : EReal) + g z` on `Set.univ`. -/
theorem isCompositeVISol_grad_iff_isMinOn {f : H → ℝ} {gradF : H → H} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_grad : ∀ z : H, HasGradientAt f (gradF z) z)
    (hg_bot : ∀ z : H, g z ≠ ⊥) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    {zStar : H} (hzStar : g zStar ≠ ⊤) :
    IsCompositeVISol gradF g zStar ↔ IsMinOn (fun z ↦ (f z : EReal) + g z) Set.univ zStar := by
  have hproper : TauCeti.IsProper g := TauCeti.isProper_iff.2 ⟨hg_bot, zStar, hzStar⟩
  rw [isCompositeVISol_iff_neg_mem_subdifferential hg_bot zStar,
    TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hproper hg_conv hf_conv
      (hasFDerivAt_innerSL_of_hasGradientAt hf_grad) zStar, isMinOn_univ_iff]
  rfl

end ConvexOptimizationExample

section SaddlePointDefs

variable {Hx Hy : Type*}

/-- Saddle-point operator `(x, y) ↦ (gradX x y, -gradY x y)` on `WithLp 2 (Hx × Hy)`. -/
@[expose] def saddleOp [Neg Hy] (gradX : Hx → Hy → Hx) (gradY : Hx → Hy → Hy)
    (z : WithLp 2 (Hx × Hy)) : WithLp 2 (Hx × Hy) :=
  WithLp.toLp 2 (gradX z.ofLp.1 z.ofLp.2, -gradY z.ofLp.1 z.ofLp.2)

/-- Defining formula for `saddleOp`. -/
theorem saddleOp_def [Neg Hy] (gradX : Hx → Hy → Hx) (gradY : Hx → Hy → Hy)
    (z : WithLp 2 (Hx × Hy)) :
    saddleOp gradX gradY z = WithLp.toLp 2 (gradX z.ofLp.1 z.ofLp.2, -gradY z.ofLp.1 z.ofLp.2) :=
  rfl
/-- Evaluation of `saddleOp` on `WithLp.toLp 2 (x, y)`. -/
@[simp, grind =] theorem saddleOp_toLp [Neg Hy] (gradX : Hx → Hy → Hx) (gradY : Hx → Hy → Hy)
    (x : Hx) (y : Hy) :
    saddleOp gradX gradY (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (gradX x y, -gradY x y) := rfl

/-- Separable extended-real regularizer `(x, y) ↦ g₁ x + g₂ y` on `WithLp 2 (Hx × Hy)`. -/
@[expose] def saddleReg (g₁ : Hx → EReal) (g₂ : Hy → EReal) (z : WithLp 2 (Hx × Hy)) : EReal :=
  g₁ z.ofLp.1 + g₂ z.ofLp.2

/-- Defining formula for `saddleReg`. -/
theorem saddleReg_def (g₁ : Hx → EReal) (g₂ : Hy → EReal) (z : WithLp 2 (Hx × Hy)) :
    saddleReg g₁ g₂ z = g₁ z.ofLp.1 + g₂ z.ofLp.2 := rfl
/-- Evaluation of `saddleReg` on `WithLp.toLp 2 (x, y)`. -/
@[simp, grind =] theorem saddleReg_toLp (g₁ : Hx → EReal) (g₂ : Hy → EReal) (x : Hx) (y : Hy) :
    saddleReg g₁ g₂ (WithLp.toLp 2 (x, y)) = g₁ x + g₂ y := rfl

/-- When `g₁` and `g₂` avoid `⊥`, `saddleReg g₁ g₂` never takes the value `⊥`. -/
theorem saddleReg_ne_bot {g₁ : Hx → EReal} {g₂ : Hy → EReal}
    (hg₁_bot : ∀ x, g₁ x ≠ ⊥) (hg₂_bot : ∀ y, g₂ y ≠ ⊥) (z : WithLp 2 (Hx × Hy)) :
    saddleReg g₁ g₂ z ≠ ⊥ :=
  fun h ↦ (EReal.add_eq_bot_iff.1 h).elim (hg₁_bot _) (hg₂_bot _)

/-- When `g₁` and `g₂` avoid `⊥`, `saddleReg g₁ g₂ z ≠ ⊤` holds if and only if both components lie
in their effective domains. -/
theorem saddleReg_ne_top_iff {g₁ : Hx → EReal} {g₂ : Hy → EReal}
    (hg₁_bot : ∀ x, g₁ x ≠ ⊥) (hg₂_bot : ∀ y, g₂ y ≠ ⊥) (z : WithLp 2 (Hx × Hy)) :
    saddleReg g₁ g₂ z ≠ ⊤ ↔ g₁ z.ofLp.1 ≠ ⊤ ∧ g₂ z.ofLp.2 ≠ ⊤ := by
  rw [saddleReg_def]
  refine ⟨fun h ↦ ⟨fun h₁ ↦ h (by rw [h₁, EReal.top_add_of_ne_bot (hg₂_bot _)]),
    fun h₂ ↦ h (by rw [h₂, EReal.add_top_of_ne_bot (hg₁_bot _)])⟩,
    fun ⟨h₁, h₂⟩ ↦ EReal.add_ne_top h₁ h₂⟩

/-- Real projection of `saddleReg g₁ g₂ z` on `dom g₁ × dom g₂`. -/
theorem toReal_saddleReg {g₁ : Hx → EReal} {g₂ : Hy → EReal}
    (hg₁_bot : ∀ x, g₁ x ≠ ⊥) (hg₂_bot : ∀ y, g₂ y ≠ ⊥) {z : WithLp 2 (Hx × Hy)}
    (hx : g₁ z.ofLp.1 ≠ ⊤) (hy : g₂ z.ofLp.2 ≠ ⊤) :
    (saddleReg g₁ g₂ z).toReal = (g₁ z.ofLp.1).toReal + (g₂ z.ofLp.2).toReal := by
  conv_lhs =>
    rw [saddleReg_def, ← EReal.coe_toReal hx (hg₁_bot _), ← EReal.coe_toReal hy (hg₂_bot _),
      ← EReal.coe_add, EReal.toReal_coe]

/-- A pair `(xStar, yStar)` is a composite saddle point of `f(x, y) + g₁(x) - g₂(y)` when both
components lie in the effective domains of `g₁, g₂`, `yStar` maximizes in `y` over `dom g₂`, and
`xStar` minimizes in `x` over `dom g₁`. -/
@[expose] def IsCompositeSaddlePoint (f : Hx → Hy → ℝ) (g₁ : Hx → EReal) (g₂ : Hy → EReal)
    (xStar : Hx) (yStar : Hy) : Prop :=
  g₁ xStar ≠ ⊤ ∧ g₂ yStar ≠ ⊤ ∧
    (∀ y : Hy, g₂ y ≠ ⊤ →
      f xStar y + (g₁ xStar).toReal - (g₂ y).toReal ≤
        f xStar yStar + (g₁ xStar).toReal - (g₂ yStar).toReal) ∧
    (∀ x : Hx, g₁ x ≠ ⊤ →
      f xStar yStar + (g₁ xStar).toReal - (g₂ yStar).toReal ≤
        f x yStar + (g₁ x).toReal - (g₂ yStar).toReal)

/-- Defining formula for `IsCompositeSaddlePoint`. -/
theorem isCompositeSaddlePoint_def (f : Hx → Hy → ℝ) (g₁ : Hx → EReal) (g₂ : Hy → EReal)
    (xStar : Hx) (yStar : Hy) :
    IsCompositeSaddlePoint f g₁ g₂ xStar yStar ↔ g₁ xStar ≠ ⊤ ∧ g₂ yStar ≠ ⊤ ∧
      (∀ y : Hy, g₂ y ≠ ⊤ → f xStar y + (g₁ xStar).toReal - (g₂ y).toReal ≤
        f xStar yStar + (g₁ xStar).toReal - (g₂ yStar).toReal) ∧
      (∀ x : Hx, g₁ x ≠ ⊤ → f xStar yStar + (g₁ xStar).toReal - (g₂ yStar).toReal ≤
        f x yStar + (g₁ x).toReal - (g₂ yStar).toReal) := Iff.rfl
/-- Simp characterization of `IsCompositeSaddlePoint`. -/
@[simp, grind =] theorem isCompositeSaddlePoint_iff {f : Hx → Hy → ℝ} {g₁ : Hx → EReal}
    {g₂ : Hy → EReal} {xStar : Hx} {yStar : Hy} :
    IsCompositeSaddlePoint f g₁ g₂ xStar yStar ↔ g₁ xStar ≠ ⊤ ∧ g₂ yStar ≠ ⊤ ∧
      (∀ y : Hy, g₂ y ≠ ⊤ → f xStar y + (g₁ xStar).toReal - (g₂ y).toReal ≤
        f xStar yStar + (g₁ xStar).toReal - (g₂ yStar).toReal) ∧
      (∀ x : Hx, g₁ x ≠ ⊤ → f xStar yStar + (g₁ xStar).toReal - (g₂ yStar).toReal ≤
        f x yStar + (g₁ x).toReal - (g₂ yStar).toReal) := Iff.rfl

end SaddlePointDefs

section SaddlePointExample

variable {Hx Hy : Type*}
  [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
  [NormedAddCommGroup Hy] [InnerProductSpace ℝ Hy] [CompleteSpace Hy]

/-- Convex-concave regularized saddle-point problems as composite variational inequalities: for
`(xStar, yStar)` with `g₁ xStar ≠ ⊤` and `g₂ yStar ≠ ⊤`, `WithLp.toLp 2 (xStar, yStar)` solves the
composite variational inequality for `(saddleOp gradX gradY, saddleReg g₁ g₂)` if and only if
`IsCompositeSaddlePoint f g₁ g₂ xStar yStar` holds. -/
theorem isCompositeVISol_saddleOp_iff_isCompositeSaddlePoint
    {f : Hx → Hy → ℝ} {gradX : Hx → Hy → Hx} {gradY : Hx → Hy → Hy}
    {g₁ : Hx → EReal} {g₂ : Hy → EReal}
    (hf_gradX : ∀ x y, HasGradientAt (fun x' ↦ f x' y) (gradX x y) x)
    (hf_gradY : ∀ x y, HasGradientAt (fun y' ↦ f x y') (gradY x y) y)
    (hf_conv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hf_conc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hg₁_bot : ∀ x, g₁ x ≠ ⊥) (hg₂_bot : ∀ y, g₂ y ≠ ⊥)
    (hg₁_conv : Convex ℝ {p : Hx × ℝ | g₁ p.1 ≤ p.2})
    (hg₂_conv : Convex ℝ {p : Hy × ℝ | g₂ p.1 ≤ p.2})
    {xStar : Hx} {yStar : Hy} (hxStar : g₁ xStar ≠ ⊤) (hyStar : g₂ yStar ≠ ⊤) :
    IsCompositeVISol (saddleOp gradX gradY) (saddleReg g₁ g₂) (WithLp.toLp 2 (xStar, yStar)) ↔
      IsCompositeSaddlePoint f g₁ g₂ xStar yStar := by
  have hx_equiv := isCompositeVISol_grad_iff_forall_le (hf_conv yStar)
    (fun x ↦ hf_gradX x yStar) hg₁_bot hg₁_conv hxStar
  have hy_grad : ∀ y, HasGradientAt (fun y' ↦ -f xStar y') (-gradY xStar y) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]; exact (hf_gradY xStar y).hasFDerivAt.neg
  have hy_equiv := isCompositeVISol_grad_iff_forall_le (hf_conc xStar).neg
    hy_grad hg₂_bot hg₂_conv hyStar
  set zStar : WithLp 2 (Hx × Hy) := WithLp.toLp 2 (xStar, yStar)
  have hzStar_top : saddleReg g₁ g₂ zStar ≠ ⊤ :=
    (saddleReg_ne_top_iff hg₁_bot hg₂_bot zStar).2 ⟨hxStar, hyStar⟩
  have hsplit : IsCompositeVISol (saddleOp gradX gradY) (saddleReg g₁ g₂) zStar ↔
      IsCompositeVISol (fun x ↦ gradX x yStar) g₁ xStar ∧
        IsCompositeVISol (fun y ↦ -gradY xStar y) g₂ yStar := by
    simp only [isCompositeVISol_iff, saddleReg_ne_bot hg₁_bot hg₂_bot, hzStar_top, hg₁_bot, hg₂_bot,
      hxStar, hyStar, ne_eq, not_false_eq_true, true_and, true_implies]
    constructor
    · intro h
      refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · have hxy := h (WithLp.toLp 2 (x, yStar))
          ((saddleReg_ne_top_iff hg₁_bot hg₂_bot _).2 ⟨hx, hyStar⟩)
        rw [toReal_saddleReg hg₁_bot hg₂_bot hx hyStar,
          toReal_saddleReg hg₁_bot hg₂_bot hxStar hyStar] at hxy
        simp only [zStar, saddleOp_toLp, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
          Prod.snd_sub, sub_self, inner_zero_right, add_zero] at hxy
        linarith
      · have hxy := h (WithLp.toLp 2 (xStar, y))
          ((saddleReg_ne_top_iff hg₁_bot hg₂_bot _).2 ⟨hxStar, hy⟩)
        rw [toReal_saddleReg hg₁_bot hg₂_bot hxStar hy,
          toReal_saddleReg hg₁_bot hg₂_bot hxStar hyStar] at hxy
        simp only [zStar, saddleOp_toLp, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
          Prod.snd_sub, sub_self, inner_zero_right, zero_add] at hxy
        linarith
    · rintro ⟨hx_vi, hy_vi⟩ z hz_top
      obtain ⟨hx_top, hy_top⟩ := (saddleReg_ne_top_iff hg₁_bot hg₂_bot z).1 hz_top
      have h₁ := hx_vi z.ofLp.1 hx_top
      have h₂ := hy_vi z.ofLp.2 hy_top
      rw [toReal_saddleReg hg₁_bot hg₂_bot hx_top hy_top,
        toReal_saddleReg hg₁_bot hg₂_bot hxStar hyStar]
      simp only [zStar, saddleOp_toLp, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
        Prod.snd_sub]
      linarith
  rw [hsplit, hx_equiv, hy_equiv, isCompositeSaddlePoint_iff]
  simp only [hxStar, hyStar, ne_eq, not_false_eq_true, true_and, Pi.neg_apply]
  exact ⟨fun ⟨hx_min, hy_min⟩ ↦ ⟨fun y hy ↦ by linarith [hy_min y hy],
      fun x hx ↦ by linarith [hx_min x hx]⟩,
    fun ⟨hy_max, hx_min⟩ ↦ ⟨fun x hx ↦ by linarith [hx_min x hx],
      fun y hy ↦ by linarith [hy_max y hy]⟩⟩

end SaddlePointExample

/-! ### Inner-product and norm-squared inequalities -/

section NormSumInequalities

variable {H : Type*} [NormedAddCommGroup H]

/-- Cauchy–Schwarz inequality for finite vector sums:
`‖∑ i ∈ s, x i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖x i‖ ^ 2`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (x : ι → H) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s x) 2
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (‖x i‖ - ‖x j‖) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (‖x i‖ - ‖x j‖) ^ 2) =
      2 * (s.card : ℝ) * (∑ i ∈ s, ‖x i‖ ^ 2) - 2 * (∑ i ∈ s, ‖x i‖) ^ 2 := by
    have hinner : ∀ i : ι, (∑ j ∈ s, (‖x i‖ - ‖x j‖) ^ 2) =
        (s.card : ℝ) * ‖x i‖ ^ 2 - 2 * ‖x i‖ * (∑ j ∈ s, ‖x j‖) + ∑ j ∈ s, ‖x j‖ ^ 2 := fun i ↦ by
      have h1 : (∑ j ∈ s, (‖x i‖ - ‖x j‖) ^ 2) =
          ∑ j ∈ s, ((‖x i‖ ^ 2 - 2 * ‖x i‖ * ‖x j‖) + ‖x j‖ ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

/-- Specialization of `norm_sum_sq_le_card_mul_sum_norm_sq` to `Fin n`. -/
theorem norm_sum_fin_sq_le {n : ℕ} (x : Fin n → H) :
    ‖∑ i : Fin n, x i‖ ^ 2 ≤ n * ∑ i : Fin n, ‖x i‖ ^ 2 := by
  simpa using norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ x

end NormSumInequalities

section BasicInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Young's weighted inner-product inequality: for `0 < α`,
`⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2 / (2 * α) + α * ‖y‖ ^ 2 / 2`. -/
theorem inner_le_div_add_mul_norm_sq {x y : H} {α : ℝ} (hα : 0 < α) :
    ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2 / (2 * α) + α * ‖y‖ ^ 2 / 2 := by
  have hcs := real_inner_le_norm x y
  have hsq : 0 ≤ (‖x‖ - α * ‖y‖) ^ 2 / (2 * α) := by positivity
  have hid : (‖x‖ - α * ‖y‖) ^ 2 / (2 * α) =
      ‖x‖ ^ 2 / (2 * α) + α * ‖y‖ ^ 2 / 2 - ‖x‖ * ‖y‖ := by field_simp [hα.ne']; ring
  linarith

/-- Scaled Young inequality `2 * ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2 / α + α * ‖y‖ ^ 2` for `0 < α`. -/
theorem two_mul_inner_le_div_add_mul_norm_sq {x y : H} {α : ℝ} (hα : 0 < α) :
    2 * ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2 / α + α * ‖y‖ ^ 2 := by
  have h := inner_le_div_add_mul_norm_sq (x := x) (y := y) hα
  have hid : 2 * (‖x‖ ^ 2 / (2 * α) + α * ‖y‖ ^ 2 / 2) = ‖x‖ ^ 2 / α + α * ‖y‖ ^ 2 := by
    field_simp [hα.ne']
  linarith

/-- Lower-bound Young inequality `-‖x‖ ^ 2 / (2 * α) - α * ‖y‖ ^ 2 / 2 ≤ ⟪x, y⟫_ℝ` for `0 < α`. -/
theorem neg_div_sub_mul_norm_sq_le_inner {x y : H} {α : ℝ} (hα : 0 < α) :
    -‖x‖ ^ 2 / (2 * α) - α * ‖y‖ ^ 2 / 2 ≤ ⟪x, y⟫_ℝ := by
  have h := inner_le_div_add_mul_norm_sq (x := -x) (y := y) hα
  rw [inner_neg_left, norm_neg] at h
  rw [neg_div]
  linarith

/-- Polarization identity `2 * ⟪x, y⟫_ℝ = ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2`. -/
theorem two_mul_inner_eq_norm_add_sq_sub (x y : H) :
    2 * ⟪x, y⟫_ℝ = ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2 := by linarith [norm_add_sq_real x y]

/-- Three-point polarization identity
`2 * ⟪a - b, c - a⟫_ℝ = ‖b - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖c - a‖ ^ 2`. -/
theorem two_mul_inner_sub_eq_norm_sub_sq (a b c : H) :
    2 * ⟪a - b, c - a⟫_ℝ = ‖b - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖c - a‖ ^ 2 := by
  have h := two_mul_inner_eq_norm_add_sq_sub (a - b) (c - a)
  have hsum : (a - b) + (c - a) = c - b := by abel
  rwa [hsum, norm_sub_rev c b] at h

/-- Parallelogram upper bound `‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2`. -/
theorem norm_add_sq_le_two_mul (x y : H) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  linarith [norm_add_sq_real x y, norm_sub_sq_real x y, sq_nonneg ‖x - y‖]

/-- Rearranged parallelogram inequality `-2 * ‖x‖ ^ 2 ≤ -‖x + y‖ ^ 2 + 2 * ‖y‖ ^ 2`. -/
theorem neg_two_mul_norm_sq_le (x y : H) : -2 * ‖x‖ ^ 2 ≤ -‖x + y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  linarith [norm_add_sq_le_two_mul x y]

/-- Halved reverse triangle norm-squared inequality `-‖x + y‖ ^ 2 ≤ -(1 / 2) * ‖y‖ ^ 2 + ‖x‖ ^ 2`.
-/
theorem neg_norm_add_sq_le (x y : H) : -‖x + y‖ ^ 2 ≤ -(1 / 2) * ‖y‖ ^ 2 + ‖x‖ ^ 2 := by
  have h := norm_add_sq_le_two_mul (x + y) (-x)
  rw [add_neg_cancel_comm, norm_neg] at h; linarith

/-- Three-point halved reverse norm-squared inequality
`-‖a - c‖ ^ 2 ≤ -(1 / 2) * ‖b - c‖ ^ 2 + ‖a - b‖ ^ 2`. -/
theorem neg_norm_sub_sq_le (a b c : H) : -‖a - c‖ ^ 2 ≤ -(1 / 2) * ‖b - c‖ ^ 2 + ‖a - b‖ ^ 2 := by
  have h := neg_norm_add_sq_le (a - b) (b - c); rwa [sub_add_sub_cancel] at h

/-- Weighted norm-squared triangle inequality
`‖x + y‖ ^ 2 ≤ (1 + 1 / a) * ‖x‖ ^ 2 + (1 + a) * ‖y‖ ^ 2` for `0 < a`. -/
theorem norm_add_sq_le_one_add_inv_mul {x y : H} {a : ℝ} (ha : 0 < a) :
    ‖x + y‖ ^ 2 ≤ (1 + 1 / a) * ‖x‖ ^ 2 + (1 + a) * ‖y‖ ^ 2 := by
  have h := two_mul_inner_le_div_add_mul_norm_sq (x := x) (y := y) ha
  have hexp := norm_add_sq_real x y
  have hid : ‖x‖ ^ 2 + (‖x‖ ^ 2 / a + a * ‖y‖ ^ 2) + ‖y‖ ^ 2 =
      (1 + 1 / a) * ‖x‖ ^ 2 + (1 + a) * ‖y‖ ^ 2 := by ring
  linarith

/-- Three-point weighted norm-squared triangle inequality
`‖x - z‖ ^ 2 ≤ (1 + 1 / a) * ‖x - y‖ ^ 2 + (1 + a) * ‖y - z‖ ^ 2` for `0 < a`. -/
theorem norm_sub_sq_le_one_add_inv_mul (x y z : H) {a : ℝ} (ha : 0 < a) :
    ‖x - z‖ ^ 2 ≤ (1 + 1 / a) * ‖x - y‖ ^ 2 + (1 + a) * ‖y - z‖ ^ 2 := by
  have h := norm_add_sq_le_one_add_inv_mul (x := x - y) (y := y - z) ha
  rwa [sub_add_sub_cancel] at h

end BasicInequalities

/-! ### Finite-sum operators, standing assumptions, contraction, and Tikhonov regularization -/

section FiniteSumNormedDefs

variable {H : Type*}

/-- Empirical average operator `F(z) = n⁻¹ • ∑ i : Fin n, F i z`. -/
@[expose] def finiteSumOp [AddCommMonoid H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H) (z : H) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, F i z

/-- Defining formula for `finiteSumOp`. -/
theorem finiteSumOp_def [AddCommMonoid H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H) (z : H) :
    finiteSumOp F z = (n : ℝ)⁻¹ • ∑ i : Fin n, F i z := rfl
/-- Pointwise evaluation of `finiteSumOp`. -/
@[simp, grind =] theorem finiteSumOp_apply [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (z : H) : finiteSumOp F z = (n : ℝ)⁻¹ • ∑ i : Fin n, F i z := rfl

/-- Tikhonov-regularized operator `F̂(z) = G z + μ • (z - z₀)` anchored at `z₀ : H`. -/
@[expose] def tikhonovOp [AddCommGroup H] [Module ℝ H] (G : H → H) (μ : ℝ) (z₀ z : H) : H :=
  G z + μ • (z - z₀)

/-- Defining formula for `tikhonovOp`. -/
theorem tikhonovOp_def [AddCommGroup H] [Module ℝ H] (G : H → H) (μ : ℝ) (z₀ z : H) :
    tikhonovOp G μ z₀ z = G z + μ • (z - z₀) := rfl
/-- Pointwise evaluation of `tikhonovOp`. -/
@[simp, grind =] theorem tikhonovOp_apply [AddCommGroup H] [Module ℝ H]
    (G : H → H) (μ : ℝ) (z₀ z : H) : tikhonovOp G μ z₀ z = G z + μ • (z - z₀) := rfl

/-- Componentwise Tikhonov regularization commutes with `finiteSumOp` for `0 < n`. -/
theorem finiteSumOp_tikhonovOp [AddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (hn : 0 < n) (μ : ℝ) (z₀ z : H) :
    finiteSumOp (fun i ↦ tikhonovOp (F i) μ z₀) z = tikhonovOp (finiteSumOp F) μ z₀ z := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  simp only [finiteSumOp_def, tikhonovOp_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_add]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]

variable [NormedAddCommGroup H]

/-- Componentwise `L`-Lipschitz continuity of a family of operators `F : Fin n → H → H`. -/
@[expose] def IsComponentLipschitz {n : ℕ} (F : Fin n → H → H) (L : ℝ) : Prop :=
  ∀ (i : Fin n) (z₁ z₂ : H), ‖F i z₁ - F i z₂‖ ≤ L * ‖z₁ - z₂‖

/-- Defining formula for `IsComponentLipschitz`. -/
theorem isComponentLipschitz_def {n : ℕ} (F : Fin n → H → H) (L : ℝ) :
    IsComponentLipschitz F L ↔ ∀ (i : Fin n) (z₁ z₂ : H), ‖F i z₁ - F i z₂‖ ≤ L * ‖z₁ - z₂‖ :=
  Iff.rfl
/-- Simp characterization of `IsComponentLipschitz`. -/
@[simp, grind =] theorem isComponentLipschitz_iff {n : ℕ} {F : Fin n → H → H} {L : ℝ} :
    IsComponentLipschitz F L ↔ ∀ (i : Fin n) (z₁ z₂ : H), ‖F i z₁ - F i z₂‖ ≤ L * ‖z₁ - z₂‖ :=
  Iff.rfl

/-- On a nontrivial space with `0 < n`, any componentwise Lipschitz constant `L` is nonnegative. -/
theorem IsComponentLipschitz.nonneg [Nontrivial H] {n : ℕ} {F : Fin n → H → H} {L : ℝ}
    (hn : 0 < n) (hL : IsComponentLipschitz F L) : 0 ≤ L := by
  obtain ⟨z₁, z₂, hne⟩ := exists_pair_ne H
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hL ⟨0, hn⟩ z₁ z₂))
    (norm_sub_pos_iff.2 hne)

/-- Squared-norm form of componentwise Lipschitz continuity. -/
theorem IsComponentLipschitz.norm_sub_sq_le {n : ℕ} {F : Fin n → H → H} {L : ℝ}
    (hL : IsComponentLipschitz F L) (i : Fin n) (z₁ z₂ : H) :
    ‖F i z₁ - F i z₂‖ ^ 2 ≤ L ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hL i z₁ z₂) 2

variable [NormedSpace ℝ H]

/-- Bounded second moment of component operators and full finite-sum operator at `zStar`. -/
@[expose] def IsBoundedAtSol {n : ℕ} (F : Fin n → H → H) (zStar : H) (σStar : ℝ) : Prop :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i zStar‖ ^ 2 ≤ σStar ^ 2) ∧ ‖finiteSumOp F zStar‖ ^ 2 ≤ σStar ^ 2

/-- Defining formula for `IsBoundedAtSol`. -/
theorem isBoundedAtSol_def {n : ℕ} (F : Fin n → H → H) (zStar : H) (σStar : ℝ) :
    IsBoundedAtSol F zStar σStar ↔
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i zStar‖ ^ 2 ≤ σStar ^ 2) ∧
        ‖finiteSumOp F zStar‖ ^ 2 ≤ σStar ^ 2 := Iff.rfl
/-- Simp characterization of `IsBoundedAtSol`. -/
@[simp, grind =] theorem isBoundedAtSol_iff {n : ℕ} {F : Fin n → H → H} {zStar : H} {σStar : ℝ} :
    IsBoundedAtSol F zStar σStar ↔
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i zStar‖ ^ 2 ≤ σStar ^ 2) ∧
        ‖finiteSumOp F zStar‖ ^ 2 ≤ σStar ^ 2 := Iff.rfl

/-- Extract the empirical second-moment bound from `IsBoundedAtSol`. -/
theorem IsBoundedAtSol.mean_norm_sq_le {n : ℕ} {F : Fin n → H → H} {zStar : H} {σStar : ℝ}
    (h : IsBoundedAtSol F zStar σStar) : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i zStar‖ ^ 2 ≤ σStar ^ 2 :=
  h.1
/-- Extract the squared-norm bound on `finiteSumOp F zStar` from `IsBoundedAtSol`. -/
theorem IsBoundedAtSol.norm_finiteSumOp_sq_le {n : ℕ} {F : Fin n → H → H} {zStar : H} {σStar : ℝ}
    (h : IsBoundedAtSol F zStar σStar) : ‖finiteSumOp F zStar‖ ^ 2 ≤ σStar ^ 2 := h.2

/-- By Cauchy–Schwarz, the squared norm of `finiteSumOp F z` never exceeds the empirical average of
squared component norms. -/
theorem norm_finiteSumOp_sq_le_mean_norm_sq {n : ℕ} (F : Fin n → H → H) (z : H) :
    ‖finiteSumOp F z‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i z‖ ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [finiteSumOp]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [finiteSumOp_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
    have hmul := mul_le_mul_of_nonneg_left (norm_sum_fin_sq_le (fun i ↦ F i z))
      (sq_nonneg (n : ℝ)⁻¹)
    have hrhs : (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖F i z‖ ^ 2) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i z‖ ^ 2 := by field_simp [hn_pos.ne']
    rwa [hrhs] at hmul

/-- Bounding `(n : ℝ)⁻¹ * ∑ i, ‖F i zStar‖ ^ 2 ≤ σStar ^ 2` automatically implies
`IsBoundedAtSol F zStar σStar`. -/
theorem isBoundedAtSol_of_mean_norm_sq_le {n : ℕ} {F : Fin n → H → H} {zStar : H} {σStar : ℝ}
    (h : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i zStar‖ ^ 2 ≤ σStar ^ 2) :
    IsBoundedAtSol F zStar σStar :=
  ⟨h, (norm_finiteSumOp_sq_le_mean_norm_sq F zStar).trans h⟩

/-- For `0 < n`, `finiteSumOp F` inherits `L`-Lipschitz continuity from `IsComponentLipschitz F L`.
-/
theorem norm_finiteSumOp_sub_le {n : ℕ} {F : Fin n → H → H} {L : ℝ} (hn : 0 < n)
    (hL : IsComponentLipschitz F L) (z₁ z₂ : H) :
    ‖finiteSumOp F z₁ - finiteSumOp F z₂‖ ≤ L * ‖z₁ - z₂‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [finiteSumOp_def, finiteSumOp_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
  have hsum : ‖∑ i : Fin n, (F i z₁ - F i z₂)‖ ≤ (n : ℝ) * (L * ‖z₁ - z₂‖) :=
    calc ‖∑ i : Fin n, (F i z₁ - F i z₂)‖
        ≤ ∑ i : Fin n, ‖F i z₁ - F i z₂‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, L * ‖z₁ - z₂‖ := Finset.sum_le_sum fun i _ ↦ hL i z₁ z₂
      _ = (n : ℝ) * (L * ‖z₁ - z₂‖) := by simp
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (F i z₁ - F i z₂)‖
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L * ‖z₁ - z₂‖)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
    _ = L * ‖z₁ - z₂‖ := inv_mul_cancel_left₀ hn_pos.ne' _

/-- If `G` is `L`-Lipschitz and `0 ≤ μ`, then `tikhonovOp G μ z₀` is `(L + μ)`-Lipschitz. -/
theorem tikhonovOp_lipschitz {G : H → H} {L μ : ℝ}
    (hL : ∀ z₁ z₂ : H, ‖G z₁ - G z₂‖ ≤ L * ‖z₁ - z₂‖) (hμ : 0 ≤ μ) (z₀ z₁ z₂ : H) :
    ‖tikhonovOp G μ z₀ z₁ - tikhonovOp G μ z₀ z₂‖ ≤ (L + μ) * ‖z₁ - z₂‖ := by
  have hdiff : tikhonovOp G μ z₀ z₁ - tikhonovOp G μ z₀ z₂ = (G z₁ - G z₂) + μ • (z₁ - z₂) := by
    simp only [tikhonovOp_def]; module
  rw [hdiff]
  calc ‖(G z₁ - G z₂) + μ • (z₁ - z₂)‖
      ≤ ‖G z₁ - G z₂‖ + ‖μ • (z₁ - z₂)‖ := norm_add_le _ _
    _ ≤ L * ‖z₁ - z₂‖ + μ * ‖z₁ - z₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg hμ]; exact add_le_add (hL z₁ z₂) le_rfl
    _ = (L + μ) * ‖z₁ - z₂‖ := by ring

end FiniteSumNormedDefs

section FiniteSumInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Componentwise monotonicity of a finite-sum family of operators `F : Fin n → H → H`. -/
@[expose] def IsComponentMonotone {n : ℕ} (F : Fin n → H → H) : Prop :=
  ∀ (i : Fin n) (z₁ z₂ : H), 0 ≤ ⟪F i z₁ - F i z₂, z₁ - z₂⟫_ℝ

/-- Defining formula for `IsComponentMonotone`. -/
theorem isComponentMonotone_def {n : ℕ} (F : Fin n → H → H) :
    IsComponentMonotone F ↔ ∀ (i : Fin n) (z₁ z₂ : H), 0 ≤ ⟪F i z₁ - F i z₂, z₁ - z₂⟫_ℝ := Iff.rfl
/-- Simp characterization of `IsComponentMonotone`. -/
@[simp, grind =] theorem isComponentMonotone_iff {n : ℕ} {F : Fin n → H → H} :
    IsComponentMonotone F ↔ ∀ (i : Fin n) (z₁ z₂ : H), 0 ≤ ⟪F i z₁ - F i z₂, z₁ - z₂⟫_ℝ := Iff.rfl

/-- Componentwise `μ`-strong monotonicity of a family of operators `F : Fin n → H → H`. -/
@[expose] def IsComponentStronglyMonotone {n : ℕ} (F : Fin n → H → H) (μ : ℝ) : Prop :=
  ∀ (i : Fin n) (z₁ z₂ : H), μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪F i z₁ - F i z₂, z₁ - z₂⟫_ℝ

/-- Defining formula for `IsComponentStronglyMonotone`. -/
theorem isComponentStronglyMonotone_def {n : ℕ} (F : Fin n → H → H) (μ : ℝ) :
    IsComponentStronglyMonotone F μ ↔
      ∀ (i : Fin n) (z₁ z₂ : H), μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪F i z₁ - F i z₂, z₁ - z₂⟫_ℝ := Iff.rfl
/-- Simp characterization of `IsComponentStronglyMonotone`. -/
@[simp, grind =] theorem isComponentStronglyMonotone_iff {n : ℕ} {F : Fin n → H → H} {μ : ℝ} :
    IsComponentStronglyMonotone F μ ↔
      ∀ (i : Fin n) (z₁ z₂ : H), μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪F i z₁ - F i z₂, z₁ - z₂⟫_ℝ := Iff.rfl

/-- On a nontrivial space with `0 < n`, componentwise `L`-Lipschitz continuity and `μ`-strong
monotonicity force `μ ≤ L`. -/
theorem le_of_isComponentLipschitz_of_isComponentStronglyMonotone [Nontrivial H] {n : ℕ}
    {F : Fin n → H → H} {L μ : ℝ} (hn : 0 < n) (hL : IsComponentLipschitz F L)
    (hμ : IsComponentStronglyMonotone F μ) : μ ≤ L := by
  obtain ⟨z₁, z₂, hne⟩ := exists_pair_ne H
  have hpos : 0 < ‖z₁ - z₂‖ := norm_sub_pos_iff.2 hne
  let i₀ : Fin n := ⟨0, hn⟩
  have hchain : μ * ‖z₁ - z₂‖ ^ 2 ≤ L * ‖z₁ - z₂‖ ^ 2 :=
    calc μ * ‖z₁ - z₂‖ ^ 2
        ≤ ⟪F i₀ z₁ - F i₀ z₂, z₁ - z₂⟫_ℝ := hμ i₀ z₁ z₂
      _ ≤ ‖F i₀ z₁ - F i₀ z₂‖ * ‖z₁ - z₂‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖z₁ - z₂‖) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right (hL i₀ z₁ z₂) hpos.le
      _ = L * ‖z₁ - z₂‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right hchain (sq_pos_of_pos hpos)

/-- For `0 < n`, `finiteSumOp F` inherits `μ`-strong monotonicity from
`IsComponentStronglyMonotone F μ`. -/
theorem inner_finiteSumOp_sub_ge {n : ℕ} {F : Fin n → H → H} {μ : ℝ} (hn : 0 < n)
    (hμ : IsComponentStronglyMonotone F μ) (z₁ z₂ : H) :
    μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪finiteSumOp F z₁ - finiteSumOp F z₂, z₁ - z₂⟫_ℝ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [finiteSumOp_def, finiteSumOp_def, ← smul_sub, ← Finset.sum_sub_distrib,
    real_inner_smul_left, sum_inner]
  have hsum : (n : ℝ) * (μ * ‖z₁ - z₂‖ ^ 2) ≤ ∑ i : Fin n, ⟪F i z₁ - F i z₂, z₁ - z₂⟫_ℝ :=
    calc (n : ℝ) * (μ * ‖z₁ - z₂‖ ^ 2)
        = ∑ _i : Fin n, μ * ‖z₁ - z₂‖ ^ 2 := by simp
      _ ≤ ∑ i : Fin n, ⟪F i z₁ - F i z₂, z₁ - z₂⟫_ℝ := Finset.sum_le_sum fun i _ ↦ hμ i z₁ z₂
  calc μ * ‖z₁ - z₂‖ ^ 2
      = (n : ℝ)⁻¹ * ((n : ℝ) * (μ * ‖z₁ - z₂‖ ^ 2)) := (inv_mul_cancel_left₀ hn_pos.ne' _).symm
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪F i z₁ - F i z₂, z₁ - z₂⟫_ℝ :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)

/-- On a complete real Hilbert space, every composite variational inequality with `L`-Lipschitz and
`μ`-strongly monotone (`0 < μ`) operator `G` and proper convex lower semicontinuous regularizer `g`
admits a unique solution. -/
theorem existsUnique_isCompositeVISol [CompleteSpace H] {G : H → H} {g : H → EReal} {L μ : ℝ}
    (hL : ∀ z₁ z₂ : H, ‖G z₁ - G z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hμ_pos : 0 < μ) (hmono : ∀ z₁ z₂ : H, μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪G z₁ - G z₂, z₁ - z₂⟫_ℝ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) : ∃! zStar : H, IsCompositeVISol G g zStar := by
  set M : ℝ := max L (max μ 1)
  have hM_pos : 0 < M := zero_lt_one.trans_le ((le_max_right μ 1).trans (le_max_right L _))
  have hL_le_M : L ≤ M := le_max_left L _
  have hμ_le_M : μ ≤ M := (le_max_left μ 1).trans (le_max_right L _)
  have hM_lip : ∀ x y : H, ‖G x - G y‖ ≤ M * ‖x - y‖ := fun x y ↦
    (hL x y).trans (mul_le_mul_of_nonneg_right hL_le_M (norm_nonneg _))
  set γ : ℝ := μ / (2 * M ^ 2)
  have hγ_pos : 0 < γ := by positivity
  set q : ℝ := 1 - 3 * μ ^ 2 / (4 * M ^ 2)
  have hfrac_pos : 0 < 3 * μ ^ 2 / (4 * M ^ 2) := by positivity
  have hfrac_le : 3 * μ ^ 2 / (4 * M ^ 2) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ hμ_pos.le hμ_le_M 2]
  have hq_nonneg : 0 ≤ q := by simp only [q]; linarith
  have hq_lt_one : q < 1 := by simp only [q]; linarith
  let K : ℝ≥0 := ⟨Real.sqrt q, Real.sqrt_nonneg q⟩
  have hK_lt_one : K < 1 := by
    change Real.sqrt q < 1
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq_nonneg hq_lt_one
  let T : H → H := fun z ↦ proxStep g γ (z - γ • G z)
  have hT_lip : LipschitzWith K T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    change ‖T x - T y‖ ≤ Real.sqrt q * ‖x - y‖
    have hprox := norm_proxStep_sub_sq_le hproper hconv hlsc hγ_pos (x - γ • G x) (y - γ • G y)
    have hdiff : (x - γ • G x) - (y - γ • G y) = (x - y) - γ • (G x - G y) := by module
    have hexp : ‖(x - y) - γ • (G x - G y)‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * γ * ⟪G x - G y, x - y⟫_ℝ + γ ^ 2 * ‖G x - G y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - y), norm_smul,
        Real.norm_of_nonneg hγ_pos.le, mul_pow]; ring
    have hG_sq : ‖G x - G y‖ ^ 2 ≤ M ^ 2 * ‖x - y‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hM_lip x y) 2
    have hcoef : 1 - 2 * γ * μ + γ ^ 2 * M ^ 2 = q := by
      simp only [γ, q]; field_simp [hM_pos.ne']; ring
    have hsq_le : ‖T x - T y‖ ^ 2 ≤ (Real.sqrt q * ‖x - y‖) ^ 2 :=
      calc ‖T x - T y‖ ^ 2
          ≤ ‖(x - γ • G x) - (y - γ • G y)‖ ^ 2 := hprox
        _ = ‖x - y‖ ^ 2 - 2 * γ * ⟪G x - G y, x - y⟫_ℝ + γ ^ 2 * ‖G x - G y‖ ^ 2 := by
            rw [hdiff, hexp]
        _ ≤ ‖x - y‖ ^ 2 - 2 * γ * (μ * ‖x - y‖ ^ 2) + γ ^ 2 * (M ^ 2 * ‖x - y‖ ^ 2) := by
            nlinarith [hmono x y, hG_sq]
        _ = q * ‖x - y‖ ^ 2 := by rw [← hcoef]; ring
        _ = (Real.sqrt q * ‖x - y‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hq_nonneg]
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  have hcontr : ContractingWith K T := ⟨hK_lt_one, hT_lip⟩
  obtain ⟨zStar, hzStar_fix, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top 0 (T 0))
  have hzStar_sol : IsCompositeVISol G g zStar :=
    (isCompositeVISol_iff_proxStep_eq_self hproper hconv hlsc hγ_pos zStar).2 hzStar_fix.eq
  exact ⟨zStar, hzStar_sol, fun z hz ↦ hz.unique hμ_pos hmono hzStar_sol⟩

/-- Specialization of `existsUnique_isCompositeVISol` to `finiteSumOp F` for `0 < n`. -/
theorem existsUnique_isCompositeVISol_finiteSumOp [CompleteSpace H] {n : ℕ} {F : Fin n → H → H}
    {g : H → EReal} {L μ : ℝ} (hn : 0 < n) (hL : IsComponentLipschitz F L) (hμ_pos : 0 < μ)
    (hμ : IsComponentStronglyMonotone F μ) (hproper : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g) :
    ∃! zStar : H, IsCompositeVISol (finiteSumOp F) g zStar :=
  existsUnique_isCompositeVISol (norm_finiteSumOp_sub_le hn hL) hμ_pos
    (inner_finiteSumOp_sub_ge hn hμ) hproper hconv hlsc

/-- If `G` is monotone, `tikhonovOp G μ z₀` is `μ`-strongly monotone. -/
theorem tikhonovOp_stronglyMonotone {G : H → H} (hmono : ∀ z₁ z₂ : H, 0 ≤ ⟪G z₁ - G z₂, z₁ - z₂⟫_ℝ)
    (μ : ℝ) (z₀ z₁ z₂ : H) :
    μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪tikhonovOp G μ z₀ z₁ - tikhonovOp G μ z₀ z₂, z₁ - z₂⟫_ℝ := by
  have hdiff : tikhonovOp G μ z₀ z₁ - tikhonovOp G μ z₀ z₂ = (G z₁ - G z₂) + μ • (z₁ - z₂) := by
    simp only [tikhonovOp_def]; module
  rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith [hmono z₁ z₂]

/-- Joint norm-squared bound for the Tikhonov-regularized solution `zMu` relative to any exact
solution `zStar` of the monotone composite variational inequality for `(G, g)` and anchor `z₀`:
`‖zMu - zStar‖ ^ 2 + ‖zMu - z₀‖ ^ 2 ≤ ‖z₀ - zStar‖ ^ 2`. -/
theorem norm_tikhonov_sol_sub_sq_add_le {G : H → H} {g : H → EReal} {μ : ℝ} {z₀ zStar zMu : H}
    (hmono : ∀ z₁ z₂ : H, 0 ≤ ⟪G z₁ - G z₂, z₁ - z₂⟫_ℝ) (hμ : 0 < μ)
    (hzStar : IsCompositeVISol G g zStar)
    (hzMu : IsCompositeVISol (tikhonovOp G μ z₀) g zMu) :
    ‖zMu - zStar‖ ^ 2 + ‖zMu - z₀‖ ^ 2 ≤ ‖z₀ - zStar‖ ^ 2 := by
  have h₁ := hzStar.inner_add_sub_nonneg hzMu.ne_bot hzMu.ne_top
  have h₂ := hzMu.inner_add_sub_nonneg hzStar.ne_bot hzStar.ne_top
  rw [tikhonovOp_def, inner_add_left, real_inner_smul_left] at h₂
  have hG : ⟪G zMu, zStar - zMu⟫_ℝ + ⟪G zStar, zMu - zStar⟫_ℝ ≤ 0 := by
    have hm := hmono zMu zStar
    rw [← neg_sub zStar zMu, inner_neg_right, inner_sub_left] at hm
    rw [← neg_sub zStar zMu, inner_neg_right]
    linarith
  have hinner : 0 ≤ ⟪zMu - z₀, zStar - zMu⟫_ℝ :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ μ * ⟪zMu - z₀, zStar - zMu⟫_ℝ) hμ
  have hpol := two_mul_inner_sub_eq_norm_sub_sq zMu z₀ zStar
  rw [norm_sub_rev zStar zMu] at hpol; linarith

/-- Proximity bound `‖zMu - zStar‖ ≤ ‖z₀ - zStar‖` between the Tikhonov-regularized solution `zMu`
and any solution `zStar` of the unregularized monotone composite variational inequality. -/
theorem norm_tikhonov_sol_sub_le {G : H → H} {g : H → EReal} {μ : ℝ} {z₀ zStar zMu : H}
    (hmono : ∀ z₁ z₂ : H, 0 ≤ ⟪G z₁ - G z₂, z₁ - z₂⟫_ℝ) (hμ : 0 < μ)
    (hzStar : IsCompositeVISol G g zStar)
    (hzMu : IsCompositeVISol (tikhonovOp G μ z₀) g zMu) : ‖zMu - zStar‖ ≤ ‖z₀ - zStar‖ := by
  have hsq := norm_tikhonov_sol_sub_sq_add_le hmono hμ hzStar hzMu
  exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖zMu - z₀‖]) (norm_nonneg _)).2

/-- Variational residual bound at the exact Tikhonov-regularized solution `zMu`: for `0 ≤ μ` and
every `u` where `g u` is finite,
`⟪G zMu, zMu - u⟫_ℝ + (g zMu).toReal - (g u).toReal ≤ (μ / 2) * ‖u - z₀‖ ^ 2`. -/
theorem tikhonov_sol_variational_residual_le {G : H → H} {g : H → EReal} {μ : ℝ} {z₀ zMu : H}
    (hμ : 0 ≤ μ) (hzMu : IsCompositeVISol (tikhonovOp G μ z₀) g zMu)
    {u : H} (hubot : g u ≠ ⊥) (hutop : g u ≠ ⊤) :
    ⟪G zMu, zMu - u⟫_ℝ + (g zMu).toReal - (g u).toReal ≤ (μ / 2) * ‖u - z₀‖ ^ 2 := by
  have hvi := hzMu.inner_add_sub_nonpos hubot hutop
  rw [tikhonovOp_def, inner_add_left, real_inner_smul_left] at hvi
  have hneg : ⟪zMu - z₀, zMu - u⟫_ℝ = -⟪zMu - z₀, u - zMu⟫_ℝ := by
    rw [← neg_sub u zMu, inner_neg_right]
  have hpol := two_mul_inner_sub_eq_norm_sub_sq zMu z₀ u
  rw [norm_sub_rev z₀ u] at hpol
  have hinner_le : 2 * ⟪zMu - z₀, u - zMu⟫_ℝ ≤ ‖u - z₀‖ ^ 2 := by
    linarith [sq_nonneg ‖zMu - z₀‖, sq_nonneg ‖u - zMu‖]
  have hmul := mul_le_mul_of_nonneg_left hinner_le (div_nonneg hμ zero_le_two)
  nlinarith

/-- Regularization reduction for an approximate iterate `z` satisfying `‖z - zMu‖ ^ 2 ≤ ε / 2`:
combines the squared-distance bound `‖z - zStar‖ ^ 2 ≤ ε + 2 * ‖z₀ - zStar‖ ^ 2` against any
solution `zStar` with the variational residual estimate against every `u` where `g u` is finite. -/
theorem tikhonov_approx_variational_residual_le {G : H → H} {g : H → EReal} {L μ ε : ℝ}
    {z₀ zStar zMu z : H} (hmono : ∀ z₁ z₂ : H, 0 ≤ ⟪G z₁ - G z₂, z₁ - z₂⟫_ℝ)
    (hL : ∀ z₁ z₂ : H, ‖G z₁ - G z₂‖ ≤ L * ‖z₁ - z₂‖) (hL₀ : 0 ≤ L) (hμ : 0 < μ)
    (hzStar : IsCompositeVISol G g zStar) (hzMu : IsCompositeVISol (tikhonovOp G μ z₀) g zMu)
    (hz : ‖z - zMu‖ ^ 2 ≤ ε / 2) :
    ‖z - zStar‖ ^ 2 ≤ ε + 2 * ‖z₀ - zStar‖ ^ 2 ∧
      ∀ u : H, g u ≠ ⊥ → g u ≠ ⊤ →
        ⟪G z, z - u⟫_ℝ + (g zMu).toReal - (g u).toReal ≤
          (‖G zMu‖ + L * ‖z - u‖) * Real.sqrt (ε / 2) + (μ / 2) * ‖u - z₀‖ ^ 2 := by
  have hsol_sq : ‖zMu - zStar‖ ^ 2 ≤ ‖z₀ - zStar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_tikhonov_sol_sub_le hmono hμ hzStar hzMu) 2
  have htri : ‖z - zStar‖ ^ 2 ≤ 2 * ‖z - zMu‖ ^ 2 + 2 * ‖zMu - zStar‖ ^ 2 := by
    simpa [sub_add_sub_cancel] using norm_add_sq_le_two_mul (z - zMu) (zMu - zStar)
  refine ⟨by linarith, fun u hubot hutop ↦ ?_⟩
  have hnorm_le : ‖z - zMu‖ ≤ Real.sqrt (ε / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hz
  have hres := tikhonov_sol_variational_residual_le hμ.le hzMu hubot hutop
  have hdecomp : ⟪G z, z - u⟫_ℝ =
      ⟪G z - G zMu, z - u⟫_ℝ + ⟪G zMu, z - zMu⟫_ℝ + ⟪G zMu, zMu - u⟫_ℝ := by
    rw [inner_sub_left, add_assoc, ← inner_add_right, sub_add_sub_cancel]; ring
  have h₁ : ⟪G z - G zMu, z - u⟫_ℝ ≤ L * ‖z - u‖ * ‖z - zMu‖ :=
    (real_inner_le_norm _ _).trans <| by
      calc ‖G z - G zMu‖ * ‖z - u‖
          ≤ (L * ‖z - zMu‖) * ‖z - u‖ := mul_le_mul_of_nonneg_right (hL z zMu) (norm_nonneg _)
        _ = L * ‖z - u‖ * ‖z - zMu‖ := by ring
  have h₂ : ⟪G zMu, z - zMu⟫_ℝ ≤ ‖G zMu‖ * ‖z - zMu‖ := real_inner_le_norm _ _
  have h₃ : (‖G zMu‖ + L * ‖z - u‖) * ‖z - zMu‖ ≤
      (‖G zMu‖ + L * ‖z - u‖) * Real.sqrt (ε / 2) :=
    mul_le_mul_of_nonneg_left hnorm_le (by positivity)
  linarith

end FiniteSumInnerProduct

/-! ### Discrete probability mass function infrastructure for shuffling and Bernoulli updates -/

section DiscreteProbability

/-- Real-valued expectation of `f : α → ℝ` under a finite-support `PMF`. -/
@[expose] def pmfExpect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (p a).toReal * f a
/-- Defining formula for `pmfExpect`. -/
theorem pmfExpect_def {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfExpect p f = ∑ a : α, (p a).toReal * f a := rfl

/-- Vector-valued expectation of `f : α → E` under a finite-support `PMF`. -/
@[expose] def pmfVecExpect {α : Type*} [Fintype α] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : PMF α) (f : α → E) : E := ∑ a : α, (p a).toReal • f a
/-- Defining formula for `pmfVecExpect`. -/
theorem pmfVecExpect_def {α : Type*} [Fintype α] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : PMF α) (f : α → E) : pmfVecExpect p f = ∑ a : α, (p a).toReal • f a := rfl

/-- Expectation of a constant real function equals that constant. -/
@[simp] theorem pmfExpect_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    pmfExpect p (fun _ ↦ c) = c := by
  rw [pmfExpect_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Vector expectation of a constant vector equals that vector. -/
@[simp] theorem pmfVecExpect_const {α : Type*} [Fintype α] {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (p : PMF α) (v : E) : pmfVecExpect p (fun _ ↦ v) = v := by
  rw [pmfVecExpect_def, ← Finset.sum_smul, PMF.sum_toReal_eq_one, one_smul]

/-- Linearity of `pmfExpect` over addition. -/
theorem pmfExpect_add {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun a ↦ f a + g a) = pmfExpect p f + pmfExpect p g := by
  simp only [pmfExpect_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `pmfExpect` over subtraction. -/
theorem pmfExpect_sub {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun a ↦ f a - g a) = pmfExpect p f - pmfExpect p g := by
  simp only [pmfExpect_def, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `pmfExpect` under left scalar multiplication. -/
theorem pmfExpect_mul_left {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect p (fun a ↦ c * f a) = c * pmfExpect p f := by
  rw [pmfExpect_def, pmfExpect_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Linearity of `pmfExpect` over finite sums. -/
theorem pmfExpect_finset_sum {α ι : Type*} [Fintype α] (p : PMF α) (s : Finset ι)
    (f : ι → α → ℝ) : pmfExpect p (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, pmfExpect p (f i) := by
  simp only [pmfExpect_def, Finset.mul_sum]; exact Finset.sum_comm

/-- Linearity of `pmfVecExpect` over addition. -/
theorem pmfVecExpect_add {α : Type*} [Fintype α] {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : PMF α) (f g : α → E) :
    pmfVecExpect p (fun a ↦ f a + g a) = pmfVecExpect p f + pmfVecExpect p g := by
  simp only [pmfVecExpect_def, smul_add, Finset.sum_add_distrib]

/-- Linearity of `pmfVecExpect` over subtraction. -/
theorem pmfVecExpect_sub {α : Type*} [Fintype α] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : PMF α) (f g : α → E) :
    pmfVecExpect p (fun a ↦ f a - g a) = pmfVecExpect p f - pmfVecExpect p g := by
  simp only [pmfVecExpect_def, smul_sub, Finset.sum_sub_distrib]

/-- Expectation under a Dirac point mass `PMF.pure a₀`. -/
@[simp, grind =] theorem pmfExpect_pure {α : Type*} [Fintype α] (a₀ : α) (f : α → ℝ) :
    pmfExpect (PMF.pure a₀) f = f a₀ := by
  classical
  have hterm : ∀ a : α, (PMF.pure a₀ a).toReal * f a = if a = a₀ then f a₀ else 0 := fun a ↦ by
    rw [PMF.pure_apply]; split_ifs with h <;> [subst h; skip] <;> simp
  rw [pmfExpect_def, Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_ite_eq' Finset.univ a₀]
  simp

/-- Vector expectation under a Dirac point mass `PMF.pure a₀`. -/
@[simp, grind =] theorem pmfVecExpect_pure {α : Type*} [Fintype α] {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (a₀ : α) (f : α → E) : pmfVecExpect (PMF.pure a₀) f = f a₀ := by
  classical
  have hterm : ∀ a : α, (PMF.pure a₀ a).toReal • f a = if a = a₀ then f a₀ else 0 := fun a ↦ by
    rw [PMF.pure_apply]; split_ifs with h <;> [subst h; skip] <;> simp
  rw [pmfVecExpect_def, Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_ite_eq' Finset.univ a₀]
  simp

/-- Monotonicity of `pmfExpect` with respect to pointwise order. -/
theorem pmfExpect_mono {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    pmfExpect p f ≤ pmfExpect p g :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

/-- Nonnegativity of `pmfExpect` for pointwise nonnegative integrands. -/
theorem pmfExpect_nonneg {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ pmfExpect p f :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (h a)

/-- Tower / monadic bind formula for `pmfExpect`. -/
theorem pmfExpect_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (q : α → PMF β)
    (f : β → ℝ) : pmfExpect (p.bind q) f = pmfExpect p (fun a ↦ pmfExpect (q a) f) := by
  simp only [pmfExpect_def, PMF.bind_apply]
  have hsum : ∀ b : β, (∑' a : α, p a * q a b).toReal * f b =
      ∑ a : α, (p a).toReal * ((q a b).toReal * f b) := fun b ↦ by
    rw [tsum_fintype, ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun b _ ↦ hsum b, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm

/-- Tower / monadic bind formula for `pmfVecExpect`. -/
theorem pmfVecExpect_bind {α β : Type*} [Fintype α] [Fintype β] {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (p : PMF α) (q : α → PMF β) (f : β → E) :
    pmfVecExpect (p.bind q) f = pmfVecExpect p (fun a ↦ pmfVecExpect (q a) f) := by
  simp only [pmfVecExpect_def, PMF.bind_apply]
  have hsum : ∀ b : β, (∑' a : α, p a * q a b).toReal • f b =
      ∑ a : α, (p a).toReal • ((q a b).toReal • f b) := fun b ↦ by
    rw [tsum_fintype, ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b), Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, mul_smul]
  rw [Finset.sum_congr rfl fun b _ ↦ hsum b, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.smul_sum).symm

/-- Pushforward formula for `pmfExpect` along `PMF.map`. -/
theorem pmfExpect_map {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExpect (p.map g) f = pmfExpect p (f ∘ g) := by
  rw [← PMF.bind_pure_comp, pmfExpect_bind]; simp [Function.comp_def]

/-- Pushforward formula connecting `pmfExpect` on a finite sample space `α` to the `tsum` over a
possibly infinite target space `β` (such as an infinite-dimensional Hilbert space). -/
theorem pmfExpect_eq_tsum_map {α β : Type*} [Fintype α] (p : PMF α) (det : α → β) (φ : β → ℝ) :
    pmfExpect p (fun a ↦ φ (det a)) = ∑' b : β, ((p.map det) b).toReal * φ b := by
  classical
  let s : Finset β := Finset.univ.image det
  have hzero : ∀ b : β, b ∉ s → ((p.map det) b).toReal * φ b = 0 := fun b hb ↦ by
    have hne : ∀ a : α, b ≠ det a := fun a heq ↦
      hb (Finset.mem_image.2 ⟨a, Finset.mem_univ a, heq.symm⟩)
    simp [show (p.map det) b = 0 by simp [PMF.map_apply, hne]]
  rw [tsum_eq_sum hzero]
  have hterm : ∀ b ∈ s, ((p.map det) b).toReal * φ b =
      ∑ a ∈ Finset.univ.filter (fun a ↦ det a = b), (p a).toReal * φ (det a) := fun b _ ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top a], Finset.sum_mul,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : det a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_fiberwise_of_maps_to (fun a _ ↦ Finset.mem_image_of_mem det (Finset.mem_univ a)),
    pmfExpect_def]

/-- Pushforward formula for `pmfVecExpect` along `PMF.map`. -/
theorem pmfVecExpect_map {α β : Type*} [Fintype α] [Fintype β] {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (p : PMF α) (g : α → β) (f : β → E) :
    pmfVecExpect (p.map g) f = pmfVecExpect p (f ∘ g) := by
  rw [← PMF.bind_pure_comp, pmfVecExpect_bind]; simp [Function.comp_def]

/-- Commutation of `pmfVecExpect` with the left slot of the real inner product. -/
theorem inner_pmfVecExpect_left {α H : Type*} [Fintype α] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (p : PMF α) (v : α → H) (w : H) :
    ⟪pmfVecExpect p v, w⟫_ℝ = pmfExpect p (fun a ↦ ⟪v a, w⟫_ℝ) := by
  rw [pmfVecExpect_def, pmfExpect_def, sum_inner]
  exact Finset.sum_congr rfl fun a _ ↦ real_inner_smul_left _ _ _

/-- Commutation of `pmfVecExpect` with the right slot of the real inner product. -/
theorem inner_pmfVecExpect_right {α H : Type*} [Fintype α] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (p : PMF α) (w : H) (v : α → H) :
    ⟪w, pmfVecExpect p v⟫_ℝ = pmfExpect p (fun a ↦ ⟪w, v a⟫_ℝ) := by
  rw [pmfVecExpect_def, pmfExpect_def, inner_sum]
  exact Finset.sum_congr rfl fun a _ ↦ real_inner_smul_right _ _ _

/-- Bridge between `pmfExpect` and the Bochner integral with respect to `p.toMeasure`. -/
theorem pmfExpect_eq_integral {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ) :
    pmfExpect p f = ∫ a, f a ∂p.toMeasure := by
  simpa [pmfExpect_def, smul_eq_mul] using (PMF.integral_eq_sum p f).symm

/-- Bridge between `pmfVecExpect` and the Bochner integral with respect to `p.toMeasure`. -/
theorem pmfVecExpect_eq_integral {α E : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PMF α) (f : α → E) : pmfVecExpect p f = ∫ a, f a ∂p.toMeasure :=
  (PMF.integral_eq_sum p f).symm

/-- Uniform probability mass function over the symmetric group `Equiv.Perm (Fin n)`. -/
@[expose] def uniformPermPMF (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- Defining formula for `uniformPermPMF`. -/
theorem uniformPermPMF_def (n : ℕ) :
    uniformPermPMF n = PMF.ofFintype (fun _ ↦ (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)) := rfl
/-- Mass assigned by `uniformPermPMF n` to any permutation `π`. -/
@[simp, grind =] theorem uniformPermPMF_apply (n : ℕ) (π : Equiv.Perm (Fin n)) :
    uniformPermPMF n π = (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ := rfl
/-- Real mass `(uniformPermPMF n π).toReal` assigned to any permutation `π`. -/
theorem toReal_uniformPermPMF_apply (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (uniformPermPMF n π).toReal = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ := by
  rw [uniformPermPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma inv_card_perm_mul_card_fiber {n : ℕ} (t i : Fin n) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π t = i).card : ℝ) = (n : ℝ)⁻¹ := by
  have hbij : ∀ j : Fin n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π t = j).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π t = i).card := fun j ↦ by
    refine Finset.card_bij (fun π _ ↦ Equiv.swap j i * π) (fun π hπ ↦ ?_)
      (fun _ _ _ _ h ↦ mul_left_cancel h) (fun π' hπ' ↦ ⟨Equiv.swap j i * π', ?_,
        by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [Equiv.Perm.mul_apply, hπ, Equiv.swap_apply_left]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ' ⊢
      rw [Equiv.Perm.mul_apply, hπ', Equiv.swap_apply_right]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun π : Equiv.Perm (Fin n) ↦ π t) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Finset.sum_congr rfl fun j _ ↦ hbij j, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hfib
  have hmul : (n : ℝ) * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π t = i).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast hfib.symm
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 t.pos).ne'
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp [hn_ne, hcard_ne]; linarith

/-- Marginal unbiasedness of a uniformly random permutation at any step index `t : Fin n` for
real-valued functions `φ : Fin n → ℝ`. -/
@[simp] theorem pmfExpect_uniformPermPMF_eval {n : ℕ} (t : Fin n) (φ : Fin n → ℝ) :
    pmfExpect (uniformPermPMF n) (fun π ↦ φ (π t)) = (n : ℝ)⁻¹ * ∑ i : Fin n, φ i := by
  rw [pmfExpect_def]
  simp only [toReal_uniformPermPMF_apply]
  rw [← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) ↦ π t)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.1 hπ).2], Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc, inv_card_perm_mul_card_fiber t i]

/-- Marginal unbiasedness of a uniformly random permutation at any step index `t : Fin n` for
vector-valued functions `φ : Fin n → E`. -/
@[simp] theorem pmfVecExpect_uniformPermPMF_eval {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (t : Fin n) (φ : Fin n → E) :
    pmfVecExpect (uniformPermPMF n) (fun π ↦ φ (π t)) = (n : ℝ)⁻¹ • ∑ i : Fin n, φ i := by
  rw [pmfVecExpect_def]
  simp only [toReal_uniformPermPMF_apply]
  rw [← Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) ↦ π t)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.1 hπ).2], Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_card_perm_mul_card_fiber t i]

/-- Evaluating `F (π t) z` at a deterministic point `z` under `uniformPermPMF n` is an unbiased
estimator of `finiteSumOp F z`. -/
@[simp] theorem pmfVecExpect_uniformPermPMF_apply_op {n : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (F : Fin n → E → E) (t : Fin n) (z : E) :
    pmfVecExpect (uniformPermPMF n) (fun π ↦ F (π t) z) = finiteSumOp F z := by
  rw [pmfVecExpect_uniformPermPMF_eval t (fun i ↦ F i z), finiteSumOp_def]

/-- Expected inner product `⟪F (π t) z, w⟫_ℝ` at deterministic points `z, w` under
`uniformPermPMF n` equals `⟪finiteSumOp F z, w⟫_ℝ`. -/
theorem pmfExpect_uniformPermPMF_inner_left {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (F : Fin n → H → H) (t : Fin n) (z w : H) :
    pmfExpect (uniformPermPMF n) (fun π ↦ ⟪F (π t) z, w⟫_ℝ) = ⟪finiteSumOp F z, w⟫_ℝ := by
  rw [← inner_pmfVecExpect_left, pmfVecExpect_uniformPermPMF_apply_op]

/-- Expected squared norm `‖F (π t) z‖ ^ 2` at a deterministic point `z` under `uniformPermPMF n`
equals the empirical second moment `(n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i z‖ ^ 2`. -/
@[simp] theorem pmfExpect_uniformPermPMF_norm_sq {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (F : Fin n → H → H) (t : Fin n) (z : H) :
    pmfExpect (uniformPermPMF n) (fun π ↦ ‖F (π t) z‖ ^ 2) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖F i z‖ ^ 2 :=
  pmfExpect_uniformPermPMF_eval t (fun i ↦ ‖F i z‖ ^ 2)

/-- Bernoulli probability mass function on `Bool` assigning probability `p` (`0 ≤ p ≤ 1`) to `true`
and `1 - p` to `false`. -/
@[expose] def bernoulliBoolPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.2 hp₁), add_sub_cancel, ENNReal.ofReal_one])

/-- Defining formula for `bernoulliBoolPMF`. -/
theorem bernoulliBoolPMF_def (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bernoulliBoolPMF p hp₀ hp₁ =
      PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
        rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.2 hp₁), add_sub_cancel, ENNReal.ofReal_one]) :=
  rfl
/-- Mass assigned to `true` by `bernoulliBoolPMF`. -/
@[simp, grind =] theorem bernoulliBoolPMF_apply_true (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bernoulliBoolPMF p hp₀ hp₁ true = ENNReal.ofReal p := rfl
/-- Mass assigned to `false` by `bernoulliBoolPMF`. -/
@[simp, grind =] theorem bernoulliBoolPMF_apply_false (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bernoulliBoolPMF p hp₀ hp₁ false = ENNReal.ofReal (1 - p) := rfl

/-- Expectation of `f : Bool → ℝ` under `bernoulliBoolPMF p hp₀ hp₁`. -/
@[simp, grind =] theorem pmfExpect_bernoulliBoolPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (f : Bool → ℝ) :
    pmfExpect (bernoulliBoolPMF p hp₀ hp₁) f = p * f true + (1 - p) * f false := by
  rw [pmfExpect_def, Fintype.sum_bool, bernoulliBoolPMF_apply_true, bernoulliBoolPMF_apply_false,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (sub_nonneg.2 hp₁)]

/-- Vector expectation of `v : Bool → E` under `bernoulliBoolPMF p hp₀ hp₁`. -/
@[simp, grind =] theorem pmfVecExpect_bernoulliBoolPMF {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (v : Bool → E) :
    pmfVecExpect (bernoulliBoolPMF p hp₀ hp₁) v = p • v true + (1 - p) • v false := by
  rw [pmfVecExpect_def, Fintype.sum_bool, bernoulliBoolPMF_apply_true, bernoulliBoolPMF_apply_false,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (sub_nonneg.2 hp₁)]

end DiscreteProbability

end Papers.arxiv_2509_04133
