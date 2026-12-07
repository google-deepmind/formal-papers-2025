module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, Kenton Ke, "Boundedness
   criteria for real quivers of rank 3", arXiv:2505.16955 (v3),
   https://arxiv.org/abs/2505.16955, DOI: https://doi.org/10.5802/alco.481. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2505_16955.MarkovConstant

/-!
# Hyperbolic Point Realizations and Spherical / Euclidean Reflection Models

Formalizes the mutation-cyclic hyperbolic point realization ($\pi$-rotations on
`TauCeti.hyperboloid E`) and the spherical ($S^2$, $C < 4$) and Euclidean ($\mathbb{E}^2$, $C = 4$)
unit-normal reflection models from Section 3 (`main.tex` lines 649--679, Figure 3) of
`arXiv:2505.16955v3`.

## Main declarations

- `Papers.arxiv_2505_16955.hyperbolicPointWeight`,
  `Papers.arxiv_2505_16955.hyperbolicPointQuiver`,
  `Papers.arxiv_2505_16955.hyperbolicPointWeight_triple_eq_two_iff`,
  `Papers.arxiv_2505_16955.hyperboloidPointReflect`,
  `Papers.arxiv_2505_16955.hyperbolicPointWeight_hyperboloidPointReflect`,
  `Papers.arxiv_2505_16955.hyperboloidAltSeq`,
  `Papers.arxiv_2505_16955.tendsto_hyperbolicPointWeight_hyperboloidAltSeq`,
  `Papers.arxiv_2505_16955.not_isMutationBounded_hyperbolicPointQuiver`
- `Papers.arxiv_2505_16955.unitNormalWeight`, `Papers.arxiv_2505_16955.unitReflect`,
  `Papers.arxiv_2505_16955.unitReflectAtWord`,
  `Papers.arxiv_2505_16955.unitNormalWeight_unitReflectAtWord_le_two`,
  `Papers.arxiv_2505_16955.euclideanTripleGram`,
  `Papers.arxiv_2505_16955.cyclicMarkov_two_inner_lt_four_iff_linearIndependent`,
  `Papers.arxiv_2505_16955.cyclicMarkov_two_inner_fin_two_eq_four`

## Source correspondence

- `main.tex` lines 649--666, Figure 3 (`fig:mutationcyclic`): mutation-cyclic hyperbolic point
  realization $2\cosh d(a_i, a_j) \ge 2$, coincidence iff Markov quiver $(2, 2, 2)$, hyperbolic
  $\pi$-rotation mutation identity, and unbounded alternating $\pi$-rotations.
- `main.tex` lines 668--679 (Cases 1 and 2 in $S^2$ and $\mathbb{E}^2$): unit-normal reflection
  model with uniform weight bound $|2\cos\alpha_{ij}| \le 2$ and Gram-determinant characterization
  $C < 4$ on $S^2$ (`LinearIndependent`) versus $C = 4$ on $\mathbb{E}^2$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_16955

open Filter Matrix Set TauCeti TauCeti.Hyperboloid
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Mutation-Cyclic Hyperbolic Point Realization and π-Rotations -/

section HyperbolicPointModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hyperbolic point-pair edge weight $2\cosh d(a, b)$ on `TauCeti.hyperboloid E`. -/
noncomputable def hyperbolicPointWeight (a b : hyperboloid E) : ℝ :=
  2 * Real.cosh (hyperboloidDist a b)

theorem hyperbolicPointWeight_def (a b : hyperboloid E) :
    hyperbolicPointWeight a b = 2 * Real.cosh (hyperboloidDist a b) := by rfl

theorem hyperbolicPointWeight_eq_neg_two_lorentzForm (a b : hyperboloid E) :
    hyperbolicPointWeight a b = -2 * lorentzForm (a : ℝ × E) b := by
  rw [hyperbolicPointWeight_def, cosh_hyperboloidDist]; ring

@[simp, grind =] theorem hyperbolicPointWeight_self (a : hyperboloid E) :
    hyperbolicPointWeight a a = 2 := by simp [hyperbolicPointWeight_def]

theorem hyperbolicPointWeight_comm (a b : hyperboloid E) :
    hyperbolicPointWeight a b = hyperbolicPointWeight b a := by
  rw [hyperbolicPointWeight_def, hyperbolicPointWeight_def, hyperboloidDist_comm]

/-- Every hyperbolic point-pair weight is at least `2`. -/
theorem two_le_hyperbolicPointWeight (a b : hyperboloid E) : 2 ≤ hyperbolicPointWeight a b := by
  rw [hyperbolicPointWeight_def]; linarith [Real.one_le_cosh (hyperboloidDist a b)]

/-- `hyperbolicPointWeight a b = 2` if and only if `a = b`. -/
@[simp, grind =] theorem hyperbolicPointWeight_eq_two_iff {a b : hyperboloid E} :
    hyperbolicPointWeight a b = 2 ↔ a = b := by
  rw [hyperbolicPointWeight_eq_neg_two_lorentzForm,
    show (-2 * lorentzForm (a : ℝ × E) b = 2) ↔ lorentzForm (a : ℝ × E) b = -1 by
      constructor <;> intro h <;> linarith,
    lorentzForm_eq_neg_one_iff]

theorem two_lt_hyperbolicPointWeight_iff {a b : hyperboloid E} :
    2 < hyperbolicPointWeight a b ↔ a ≠ b := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, hyperbolicPointWeight_eq_two_iff]
  exact ⟨And.right, fun h ↦ ⟨two_le_hyperbolicPointWeight a b, h⟩⟩

/-- Cyclic rank-3 quiver realized by three points `(a₀, a₁, a₂)` on `hyperboloid E`. -/
noncomputable def hyperbolicPointQuiver (a₀ a₁ a₂ : hyperboloid E) : Matrix (Fin 3) (Fin 3) ℝ :=
  cyclicQuiverMatrix (hyperbolicPointWeight a₀ a₁) (hyperbolicPointWeight a₁ a₂)
    (hyperbolicPointWeight a₂ a₀)

theorem hyperbolicPointQuiver_def (a₀ a₁ a₂ : hyperboloid E) :
    hyperbolicPointQuiver a₀ a₁ a₂ = cyclicQuiverMatrix (hyperbolicPointWeight a₀ a₁)
      (hyperbolicPointWeight a₁ a₂) (hyperbolicPointWeight a₂ a₀) := by rfl

theorem skewSymm_hyperbolicPointQuiver (a₀ a₁ a₂ : hyperboloid E) :
    (hyperbolicPointQuiver a₀ a₁ a₂)ᵀ = -hyperbolicPointQuiver a₀ a₁ a₂ :=
  skewSymm_cyclicQuiverMatrix _ _ _

theorem isCyclicWeightedQuiver_hyperbolicPointQuiver (a₀ a₁ a₂ : hyperboloid E) :
    (hyperbolicPointQuiver a₀ a₁ a₂).IsCyclicWeightedQuiver :=
  isCyclicWeightedQuiver_cyclicQuiverMatrix (by linarith [two_le_hyperbolicPointWeight a₀ a₁])
    (by linarith [two_le_hyperbolicPointWeight a₁ a₂])
    (by linarith [two_le_hyperbolicPointWeight a₂ a₀])

/-- Every triple `(a₀, a₁, a₂)` on `hyperboloid E` has cyclic Markov constant at most `4`. -/
theorem cyclicMarkov_hyperbolicPointWeight_le_four (a₀ a₁ a₂ : hyperboloid E) :
    cyclicMarkov (hyperbolicPointWeight a₀ a₁) (hyperbolicPointWeight a₁ a₂)
        (hyperbolicPointWeight a₂ a₀) ≤ 4 := by
  have hcs := lorentzForm_tangent_sq_le a₀ (tangentProjection a₀ a₁) (tangentProjection a₀ a₂)
  rw [lorentzForm_tangentProjection_apply, lorentzForm_tangentProjection_self,
    lorentzForm_tangentProjection_self, lorentzForm_self_eq_neg_one,
    lorentzForm_self_eq_neg_one] at hcs
  rw [cyclicMarkov_def, hyperbolicPointWeight_eq_neg_two_lorentzForm,
    hyperbolicPointWeight_eq_neg_two_lorentzForm, hyperbolicPointWeight_eq_neg_two_lorentzForm,
    lorentzForm_comm (a₂ : ℝ × E) a₀]
  nlinarith

/-- Non-degenerate realization on `hyperboloid (EuclideanSpace ℝ (Fin 2))` with `C(Q) < 4`. -/
theorem exists_hyperbolicPointQuiver_markovConstant_lt_four :
    ∃ a₀ a₁ a₂ : hyperboloid (EuclideanSpace ℝ (Fin 2)),
      a₀ ≠ a₁ ∧ a₁ ≠ a₂ ∧ a₂ ≠ a₀ ∧ markovConstant (hyperbolicPointQuiver a₀ a₁ a₂) < 4 := by
  let a₀ : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let a₁ : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization e₀
  let a₂ : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization e₁
  have hn0 : ‖e₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have hn1 : ‖e₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
  have hi01 : ⟪e₀, e₁⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
  have hw01 : hyperbolicPointWeight a₀ a₁ = 2 * Real.sqrt 2 := by
    rw [hyperbolicPointWeight_eq_neg_two_lorentzForm, lorentzForm_apply]
    simp [a₀, a₁, coe_parametrization, hn0]; ring
  have hw12 : hyperbolicPointWeight a₁ a₂ = 4 := by
    rw [hyperbolicPointWeight_eq_neg_two_lorentzForm, lorentzForm_apply]
    simp only [a₁, a₂, coe_parametrization, hi01, hn0, hn1, zero_sub]; norm_num
  have hw20 : hyperbolicPointWeight a₂ a₀ = 2 * Real.sqrt 2 := by
    rw [hyperbolicPointWeight_comm, hyperbolicPointWeight_eq_neg_two_lorentzForm, lorentzForm_apply]
    simp [a₀, a₂, coe_parametrization, hn1]; ring
  have hsqrt2 : 1 < Real.sqrt 2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨a₀, a₁, a₂, two_lt_hyperbolicPointWeight_iff.mp (by linarith),
    two_lt_hyperbolicPointWeight_iff.mp (by linarith),
    two_lt_hyperbolicPointWeight_iff.mp (by linarith), ?_⟩
  rw [markovConstant_of_isCyclic (isCyclicWeightedQuiver_hyperbolicPointQuiver a₀ a₁ a₂),
    hyperbolicPointQuiver_def, cyclicQuiverMatrix_zero_one, cyclicQuiverMatrix_one_two,
    cyclicQuiverMatrix_two_zero, abs_of_pos (by linarith [two_le_hyperbolicPointWeight a₀ a₁]),
    abs_of_pos (by linarith [two_le_hyperbolicPointWeight a₁ a₂]),
    abs_of_pos (by linarith [two_le_hyperbolicPointWeight a₂ a₀]), hw01, hw12, hw20,
    cyclicMarkov_def]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Case (i) (`main.tex` line 662): `a₀ = a₁ ∧ a₁ = a₂` iff all three pairwise weights equal `2`. -/
theorem hyperbolicPointWeight_triple_eq_two_iff {a₀ a₁ a₂ : hyperboloid E} :
    (hyperbolicPointWeight a₀ a₁ = 2 ∧ hyperbolicPointWeight a₁ a₂ = 2 ∧
      hyperbolicPointWeight a₂ a₀ = 2) ↔ a₀ = a₁ ∧ a₁ = a₂ := by
  simp only [hyperbolicPointWeight_eq_two_iff]
  exact ⟨fun ⟨h01, h12, _⟩ ↦ ⟨h01, h12⟩, fun ⟨h01, h12⟩ ↦ ⟨h01, h12, (h01.trans h12).symm⟩⟩

/-- Case (i) (`main.tex` line 662): three points coincide iff `hyperbolicPointQuiver` equals
`markovQuiver`. -/
theorem hyperbolicPointQuiver_eq_markovQuiver_iff {a₀ a₁ a₂ : hyperboloid E} :
    hyperbolicPointQuiver a₀ a₁ a₂ = markovQuiver ↔ a₀ = a₁ ∧ a₁ = a₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h01, h12⟩ ↦ ?_⟩
  · have h01 : hyperbolicPointWeight a₀ a₁ = 2 := by
      simpa [hyperbolicPointQuiver_def, markovQuiver_def] using congr_fun (congr_fun h 0) 1
    have h12 : hyperbolicPointWeight a₁ a₂ = 2 := by
      simpa [hyperbolicPointQuiver_def, markovQuiver_def] using congr_fun (congr_fun h 1) 2
    exact ⟨hyperbolicPointWeight_eq_two_iff.mp h01, hyperbolicPointWeight_eq_two_iff.mp h12⟩
  · subst h01; subst h12; simp [hyperbolicPointQuiver_def, markovQuiver_def]

/-- Coinciding points realize `markovQuiver`, with Markov constant `4` and bounded mutation class.
-/
theorem markovConstant_and_isMutationBounded_of_coincide {a₀ a₁ a₂ : hyperboloid E}
    (h01 : a₀ = a₁) (h12 : a₁ = a₂) :
    hyperbolicPointQuiver a₀ a₁ a₂ = markovQuiver ∧
      markovConstant (hyperbolicPointQuiver a₀ a₁ a₂) = 4 ∧
      (hyperbolicPointQuiver a₀ a₁ a₂).IsMutationBounded := by
  have hM := hyperbolicPointQuiver_eq_markovQuiver_iff.mpr ⟨h01, h12⟩
  have hb := isMutationBounded_of_isMarkovQuiver skewSymm_markovQuiver isMarkovQuiver_markovQuiver
  exact ⟨hM, hM ▸ hb.1, hM ▸ hb.2.2.2.2.1⟩

/-- Hyperbolic $\pi$-rotation (geodesic point reflection) of `q` across `p` on `hyperboloid E`. -/
noncomputable def hyperboloidPointReflect (p q : hyperboloid E) : hyperboloid E :=
  ⟨(-2 * lorentzForm (p : ℝ × E) q) • (p : ℝ × E) - (q : ℝ × E), by
    set v : ℝ × E := (-2 * lorentzForm (p : ℝ × E) q) • (p : ℝ × E) - (q : ℝ × E)
    have hvv : lorentzForm v v = -1 := by
      simp only [v, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        lorentzForm_self_eq_neg_one]
      rw [lorentzForm_comm (q : ℝ × E) p]; ring
    have hmink : minkowskiNormSq v = 1 := by linarith [lorentzForm_self v]
    have hpv : lorentzForm (p : ℝ × E) v ≤ -1 := by
      have h1 : lorentzForm (p : ℝ × E) v = lorentzForm (p : ℝ × E) q := by
        simp only [v, map_sub, map_smul, smul_eq_mul, lorentzForm_self_eq_neg_one]; ring
      linarith [lorentzForm_le_neg_one p q]
    refine mem_hyperboloid.mpr ⟨?_, hmink⟩
    by_contra hle
    have hv_ne : v.1 ≠ 0 := fun h0 ↦ by
      rw [minkowskiNormSq_def, h0] at hmink; nlinarith [sq_nonneg ‖v.2‖]
    have hneg_mem : -v ∈ hyperboloid E := mem_hyperboloid.mpr
      ⟨by simp only [Prod.fst_neg]; linarith [lt_of_le_of_ne (not_lt.mp hle) hv_ne],
       by simpa using (minkowskiNormSq_smul (-1) v).trans (by simp [hmink])⟩
    have hcontra := lorentzForm_le_neg_one p ⟨-v, hneg_mem⟩
    simp only [map_neg] at hcontra; linarith⟩

@[simp] theorem coe_hyperboloidPointReflect (p q : hyperboloid E) :
    (hyperboloidPointReflect p q : ℝ × E) =
      (-2 * lorentzForm (p : ℝ × E) q) • (p : ℝ × E) - (q : ℝ × E) := by rfl

theorem lorentzForm_hyperboloidPointReflect_right (r p q : hyperboloid E) :
    lorentzForm (r : ℝ × E) (hyperboloidPointReflect p q) =
      -2 * lorentzForm (r : ℝ × E) p * lorentzForm (p : ℝ × E) q - lorentzForm (r : ℝ × E) q := by
  rw [coe_hyperboloidPointReflect]; simp only [map_sub, map_smul, smul_eq_mul]; ring

@[grind =] theorem lorentzForm_self_hyperboloidPointReflect (p q : hyperboloid E) :
    lorentzForm (p : ℝ × E) (hyperboloidPointReflect p q) = lorentzForm (p : ℝ × E) q := by
  rw [lorentzForm_hyperboloidPointReflect_right, lorentzForm_self_eq_neg_one]; ring

@[simp, grind =] theorem hyperboloidPointReflect_involutive (p q : hyperboloid E) :
    hyperboloidPointReflect p (hyperboloidPointReflect p q) = q := by
  apply Subtype.ext
  rw [coe_hyperboloidPointReflect, lorentzForm_self_hyperboloidPointReflect,
    coe_hyperboloidPointReflect]; abel

@[simp, grind =] theorem hyperboloidPointReflect_self (p : hyperboloid E) :
    hyperboloidPointReflect p p = p := by
  apply Subtype.ext; rw [coe_hyperboloidPointReflect, lorentzForm_self_eq_neg_one]; simp [two_smul]

@[simp, grind =] theorem hyperboloidDist_self_hyperboloidPointReflect (p q : hyperboloid E) :
    hyperboloidDist p (hyperboloidPointReflect p q) = hyperboloidDist p q := by
  rw [hyperboloidDist_def, hyperboloidDist_def, lorentzForm_self_hyperboloidPointReflect]

theorem hyperboloidDist_hyperboloidPointReflect_hyperboloidPointReflect (p q r : hyperboloid E) :
    hyperboloidDist (hyperboloidPointReflect p q) (hyperboloidPointReflect p r) =
      hyperboloidDist q r := by
  rw [hyperboloidDist_def, hyperboloidDist_def]
  congr 2
  rw [lorentzForm_hyperboloidPointReflect_right,
    lorentzForm_comm (hyperboloidPointReflect p q : ℝ × E) p,
    lorentzForm_self_hyperboloidPointReflect,
    lorentzForm_comm (hyperboloidPointReflect p q : ℝ × E) r,
    lorentzForm_hyperboloidPointReflect_right, lorentzForm_comm (r : ℝ × E) p,
    lorentzForm_comm (r : ℝ × E) q]
  ring

/-- Fomin--Zelevinsky mutation identity for hyperbolic $\pi$-rotation (`main.tex` line 664). -/
theorem hyperbolicPointWeight_hyperboloidPointReflect (a₀ a₁ a₂ : hyperboloid E) :
    hyperbolicPointWeight a₀ (hyperboloidPointReflect a₁ a₂) =
      hyperbolicPointWeight a₀ a₁ * hyperbolicPointWeight a₁ a₂ - hyperbolicPointWeight a₀ a₂ := by
  simp only [hyperbolicPointWeight_eq_neg_two_lorentzForm,
    lorentzForm_hyperboloidPointReflect_right]; ring

theorem orderedMatrixMutation_hyperbolicPointQuiver_one (a₀ a₁ a₂ : hyperboloid E) :
    (hyperbolicPointQuiver a₀ a₁ a₂).orderedMatrixMutation 1 =
      -hyperbolicPointQuiver (hyperboloidPointReflect a₁ a₀) a₁ a₂ := by
  have hp : 0 ≤ hyperbolicPointWeight a₀ a₁ := by linarith [two_le_hyperbolicPointWeight a₀ a₁]
  have hq : 0 ≤ hyperbolicPointWeight a₁ a₂ := by linarith [two_le_hyperbolicPointWeight a₁ a₂]
  have hw01 : hyperbolicPointWeight (hyperboloidPointReflect a₁ a₀) a₁ =
      hyperbolicPointWeight a₀ a₁ := by
    rw [hyperbolicPointWeight_comm, hyperbolicPointWeight_def,
      hyperboloidDist_self_hyperboloidPointReflect, hyperbolicPointWeight_comm,
      hyperbolicPointWeight_def]
  have hw20 : hyperbolicPointWeight a₂ (hyperboloidPointReflect a₁ a₀) =
      hyperbolicPointWeight a₀ a₁ * hyperbolicPointWeight a₁ a₂ - hyperbolicPointWeight a₂ a₀ := by
    have hd : hyperboloidDist a₂ (hyperboloidPointReflect a₁ a₀) =
        hyperboloidDist a₀ (hyperboloidPointReflect a₁ a₂) := by
      rw [← hyperboloidDist_hyperboloidPointReflect_hyperboloidPointReflect a₁ a₂
        (hyperboloidPointReflect a₁ a₀), hyperboloidPointReflect_involutive, hyperboloidDist_comm]
    rw [hyperbolicPointWeight_def, hd, ← hyperbolicPointWeight_def,
      hyperbolicPointWeight_hyperboloidPointReflect, hyperbolicPointWeight_comm a₀ a₂]
  rw [hyperbolicPointQuiver_def, orderedMatrixMutation_cyclicQuiverMatrix_one hp hq,
    hyperbolicPointQuiver_def, hw01, hw20, cyclicQuiverMatrix_def, neg_signedQuiverMatrix]; simp

theorem orderedMatrixMutation_hyperbolicPointQuiver_zero (a₀ a₁ a₂ : hyperboloid E) :
    (hyperbolicPointQuiver a₀ a₁ a₂).orderedMatrixMutation 0 =
      -hyperbolicPointQuiver a₀ (hyperboloidPointReflect a₀ a₁) a₂ := by
  have hp : 0 ≤ hyperbolicPointWeight a₀ a₁ := by linarith [two_le_hyperbolicPointWeight a₀ a₁]
  have hr : 0 ≤ hyperbolicPointWeight a₂ a₀ := by linarith [two_le_hyperbolicPointWeight a₂ a₀]
  have hw01 : hyperbolicPointWeight a₀ (hyperboloidPointReflect a₀ a₁) =
      hyperbolicPointWeight a₀ a₁ := by
    rw [hyperbolicPointWeight_def, hyperboloidDist_self_hyperboloidPointReflect,
      ← hyperbolicPointWeight_def]
  have hw12 : hyperbolicPointWeight (hyperboloidPointReflect a₀ a₁) a₂ =
      hyperbolicPointWeight a₀ a₁ * hyperbolicPointWeight a₂ a₀ - hyperbolicPointWeight a₁ a₂ := by
    have hd : hyperboloidDist (hyperboloidPointReflect a₀ a₁) a₂ =
        hyperboloidDist a₁ (hyperboloidPointReflect a₀ a₂) := by
      rw [← hyperboloidDist_hyperboloidPointReflect_hyperboloidPointReflect a₀ _ a₂,
        hyperboloidPointReflect_involutive]
    rw [hyperbolicPointWeight_def, hd, ← hyperbolicPointWeight_def,
      hyperbolicPointWeight_hyperboloidPointReflect, hyperbolicPointWeight_comm a₁ a₀,
      hyperbolicPointWeight_comm a₀ a₂]
  rw [hyperbolicPointQuiver_def, orderedMatrixMutation_cyclicQuiverMatrix_zero hp hr,
    hyperbolicPointQuiver_def, hw01, hw12, cyclicQuiverMatrix_def, neg_signedQuiverMatrix]
  congr 1 <;> ring

/-- Alternating $\pi$-rotation sequence along `(a₀, a₁)` (`main.tex` line 664, Figure 3). -/
noncomputable def hyperboloidAltSeq (a₀ a₁ : hyperboloid E) : ℕ → hyperboloid E
  | 0 => a₀
  | 1 => a₁
  | n + 2 => hyperboloidPointReflect (hyperboloidAltSeq a₀ a₁ (n + 1)) (hyperboloidAltSeq a₀ a₁ n)

@[simp] theorem hyperboloidAltSeq_zero (a₀ a₁ : hyperboloid E) :
    hyperboloidAltSeq a₀ a₁ 0 = a₀ := by rfl

@[simp] theorem hyperboloidAltSeq_one (a₀ a₁ : hyperboloid E) :
    hyperboloidAltSeq a₀ a₁ 1 = a₁ := by rfl

theorem hyperboloidAltSeq_add_two (a₀ a₁ : hyperboloid E) (n : ℕ) :
    hyperboloidAltSeq a₀ a₁ (n + 2) =
      hyperboloidPointReflect (hyperboloidAltSeq a₀ a₁ (n + 1)) (hyperboloidAltSeq a₀ a₁ n) := by
  rfl

private lemma hyperboloidDist_hyperboloidAltSeq_succ (a₀ a₁ : hyperboloid E) (n : ℕ) :
    hyperboloidDist (hyperboloidAltSeq a₀ a₁ n) (hyperboloidAltSeq a₀ a₁ (n + 1)) =
      hyperboloidDist a₀ a₁ := by
  induction n with
  | zero => rw [hyperboloidAltSeq_zero, hyperboloidAltSeq_one]
  | succ n ih =>
    rw [hyperboloidAltSeq_add_two, hyperboloidDist_self_hyperboloidPointReflect,
      hyperboloidDist_comm, ih]

private lemma neg_lorentzForm_hyperboloidAltSeq (a₀ a₁ : hyperboloid E) (n : ℕ) :
    -lorentzForm (a₀ : ℝ × E) (hyperboloidAltSeq a₀ a₁ n) =
      Real.cosh ((n : ℝ) * hyperboloidDist a₀ a₁) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [hyperboloidAltSeq_zero, lorentzForm_self_eq_neg_one]; simp
    · rw [hyperboloidAltSeq_one, ← cosh_hyperboloidDist]; simp
    · have hm1 : lorentzForm (a₀ : ℝ × E) (hyperboloidAltSeq a₀ a₁ (m + 1)) =
          -Real.cosh (((m + 1 : ℕ) : ℝ) * hyperboloidDist a₀ a₁) := by
        linarith [ih (m + 1) (by omega)]
      have hm0 : lorentzForm (a₀ : ℝ × E) (hyperboloidAltSeq a₀ a₁ m) =
          -Real.cosh ((m : ℝ) * hyperboloidDist a₀ a₁) := by linarith [ih m (by omega)]
      have hstep : lorentzForm (hyperboloidAltSeq a₀ a₁ (m + 1) : ℝ × E)
          (hyperboloidAltSeq a₀ a₁ m) = -Real.cosh (hyperboloidDist a₀ a₁) := by
        rw [← hyperboloidDist_hyperboloidAltSeq_succ a₀ a₁ m, hyperboloidDist_comm,
          cosh_hyperboloidDist, neg_neg]
      change -lorentzForm (a₀ : ℝ × E) (hyperboloidAltSeq a₀ a₁ (m + 2)) =
        Real.cosh (((m + 2 : ℕ) : ℝ) * hyperboloidDist a₀ a₁)
      rw [hyperboloidAltSeq_add_two, lorentzForm_hyperboloidPointReflect_right, hm1, hm0, hstep]
      have h1 := Real.cosh_add (((m + 1 : ℕ) : ℝ) * hyperboloidDist a₀ a₁)
        (hyperboloidDist a₀ a₁)
      have h2 := Real.cosh_sub (((m + 1 : ℕ) : ℝ) * hyperboloidDist a₀ a₁)
        (hyperboloidDist a₀ a₁)
      push_cast at h1 h2 ⊢
      rw [show ((m : ℝ) + 1) * hyperboloidDist a₀ a₁ + hyperboloidDist a₀ a₁ =
        ((m : ℝ) + 2) * hyperboloidDist a₀ a₁ by ring] at h1
      rw [show ((m : ℝ) + 1) * hyperboloidDist a₀ a₁ - hyperboloidDist a₀ a₁ =
        (m : ℝ) * hyperboloidDist a₀ a₁ by ring] at h2
      linarith

/-- Alternating $\pi$-rotations step distance `n * d(a₀, a₁)` from `a₀` along the geodesic ray. -/
theorem hyperboloidDist_hyperboloidAltSeq (a₀ a₁ : hyperboloid E) (n : ℕ) :
    hyperboloidDist a₀ (hyperboloidAltSeq a₀ a₁ n) = (n : ℝ) * hyperboloidDist a₀ a₁ := by
  rw [hyperboloidDist_def, neg_lorentzForm_hyperboloidAltSeq,
    Real.arcosh_cosh (mul_nonneg (Nat.cast_nonneg n) (hyperboloidDist_nonneg a₀ a₁))]

private lemma hyperboloidAltSeq_shift (a₀ a₁ : hyperboloid E) (n k : ℕ) :
    hyperboloidAltSeq a₀ a₁ (n + k) =
      hyperboloidAltSeq (hyperboloidAltSeq a₀ a₁ n) (hyperboloidAltSeq a₀ a₁ (n + 1)) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp
    · simp
    · rw [show n + (m + 2) = (n + m) + 2 by omega, hyperboloidAltSeq_add_two,
        hyperboloidAltSeq_add_two, show n + m + 1 = n + (m + 1) by omega,
        ih (m + 1) (by omega), ih m (by omega)]

/-- Each pair of alternating $\pi$-rotations shifts `a₀, a₁` by `2 * d(a₀, a₁)` (`main.tex` L664).
-/
theorem hyperboloidDist_hyperboloidAltSeq_add_two (a₀ a₁ : hyperboloid E) (n : ℕ) :
    hyperboloidDist (hyperboloidAltSeq a₀ a₁ n) (hyperboloidAltSeq a₀ a₁ (n + 2)) =
      2 * hyperboloidDist a₀ a₁ := by
  rw [hyperboloidAltSeq_shift a₀ a₁ n 2, hyperboloidDist_hyperboloidAltSeq,
    hyperboloidDist_hyperboloidAltSeq_succ]; norm_num

/-- Case (ii) (`main.tex` line 664, Footnote 3): for `a₀ ≠ a₁` and any `a₂ : hyperboloid E`
(including `a₂ = a₀` or `a₂ = a₁`), `hyperbolicPointWeight (hyperboloidAltSeq a₀ a₁ n) a₂ → +∞`. -/
theorem tendsto_hyperbolicPointWeight_hyperboloidAltSeq {a₀ a₁ : hyperboloid E} (hne : a₀ ≠ a₁)
    (a₂ : hyperboloid E) :
    Tendsto (fun n ↦ hyperbolicPointWeight (hyperboloidAltSeq a₀ a₁ n) a₂) atTop atTop := by
  have hd : 0 < hyperboloidDist a₀ a₁ := (hyperboloidDist_pos_iff a₀ a₁).mpr hne
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * hyperboloidDist a₀ a₁ + -hyperboloidDist a₀ a₂)
      atTop atTop := (tendsto_natCast_atTop_atTop.atTop_mul_const hd).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun n ↦ ?_) hlin
  have htri := hyperboloidDist_triangle a₀ a₂ (hyperboloidAltSeq a₀ a₁ n)
  rw [hyperboloidDist_hyperboloidAltSeq, hyperboloidDist_comm a₂] at htri
  have hexp := Real.add_one_le_exp (hyperboloidDist (hyperboloidAltSeq a₀ a₁ n) a₂)
  have hpos := Real.exp_pos (-hyperboloidDist (hyperboloidAltSeq a₀ a₁ n) a₂)
  rw [hyperbolicPointWeight_def, Real.cosh_eq]
  linarith

theorem hyperbolicPointQuiver_hyperboloidAltSeq_mem (a₀ a₁ a₂ : hyperboloid E) (n : ℕ) :
    hyperbolicPointQuiver (hyperboloidAltSeq a₀ a₁ (2 * n))
      (hyperboloidAltSeq a₀ a₁ (2 * n + 1)) a₂ ∈
      (hyperbolicPointQuiver a₀ a₁ a₂).orderedMutationClass := by
  induction n with
  | zero => exact (hyperbolicPointQuiver a₀ a₁ a₂).self_mem_orderedMutationClass
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, show 2 * n + 2 + 1 = (2 * n + 1) + 2 by ring]
    set p := hyperboloidAltSeq a₀ a₁ (2 * n)
    set q := hyperboloidAltSeq a₀ a₁ (2 * n + 1)
    have hstep1 : -hyperbolicPointQuiver (hyperboloidPointReflect q p) q a₂ ∈
        (hyperbolicPointQuiver p q a₂).orderedMutationClass := by
      rw [← orderedMatrixMutation_hyperbolicPointQuiver_one]
      exact (hyperbolicPointQuiver p q a₂).orderedMatrixMutation_mem_orderedMutationClass 1
    have hstep2 : ((-hyperbolicPointQuiver (hyperboloidPointReflect q p) q a₂).orderedMatrixMutation
        0) ∈ (hyperbolicPointQuiver p q a₂).orderedMutationClass := by
      rw [← orderedMutationClass_eq_of_mem hstep1]
      exact (-hyperbolicPointQuiver (hyperboloidPointReflect q p) q
        a₂).orderedMatrixMutation_mem_orderedMutationClass 0
    rw [orderedMatrixMutation_neg, orderedMatrixMutation_hyperbolicPointQuiver_zero, neg_neg]
      at hstep2
    rw [← orderedMutationClass_eq_of_mem ih]
    exact hstep2

/-- Every hyperbolic point quiver with `a₀ ≠ a₁` has an unbounded mutation class (`main.tex` L664).
-/
theorem not_isMutationBounded_hyperbolicPointQuiver {a₀ a₁ : hyperboloid E} (hne : a₀ ≠ a₁)
    (a₂ : hyperboloid E) : ¬ (hyperbolicPointQuiver a₀ a₁ a₂).IsMutationBounded := by
  rw [not_isMutationBounded_iff]
  intro M
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_hyperbolicPointWeight_hyperboloidAltSeq hne a₂).eventually_gt_atTop M)
  set B' := hyperbolicPointQuiver (hyperboloidAltSeq a₀ a₁ (2 * N))
    (hyperboloidAltSeq a₀ a₁ (2 * N + 1)) a₂
  have h20 : |B' 2 0| = hyperbolicPointWeight (hyperboloidAltSeq a₀ a₁ (2 * N)) a₂ := by
    rw [show B' 2 0 = hyperbolicPointWeight a₂ (hyperboloidAltSeq a₀ a₁ (2 * N)) by
      simp [B', hyperbolicPointQuiver_def], hyperbolicPointWeight_comm,
      abs_of_pos (by linarith [two_le_hyperbolicPointWeight (hyperboloidAltSeq a₀ a₁ (2 * N)) a₂])]
  exact ⟨B', hyperbolicPointQuiver_hyperboloidAltSeq_mem a₀ a₁ a₂ N,
    lt_of_lt_of_le (hN (2 * N) (by omega)) (h20 ▸ abs_apply_le_quiverNorm B' 2 0)⟩

end HyperbolicPointModel

/-! ### 2. Spherical ($S^2$, $C < 4$) and Euclidean ($\mathbb{E}^2$, $C = 4$) Reflection Models -/

section EuclideanAndSphericalModels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Intersection weight `|2 * ⟪u, v⟫|` (`= |2 cos α|`) of unit normals in $S^2$ or $\mathbb{E}^2$.
-/
def unitNormalWeight (u v : E) : ℝ := |2 * ⟪u, v⟫|

theorem unitNormalWeight_def (u v : E) : unitNormalWeight u v = |2 * ⟪u, v⟫| := by rfl

theorem unitNormalWeight_comm (u v : E) : unitNormalWeight u v = unitNormalWeight v u := by
  rw [unitNormalWeight_def, unitNormalWeight_def, real_inner_comm]

/-- Any two unit normals in `E` have intersection weight `unitNormalWeight u v ≤ 2`. -/
theorem unitNormalWeight_le_two {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    unitNormalWeight u v ≤ 2 := by
  rw [unitNormalWeight_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [abs_real_inner_le_norm u v, show ‖u‖ * ‖v‖ = 1 by rw [hu, hv, mul_one]]

/-- Orthogonal Householder reflection of `v` across the hyperplane orthogonal to unit normal `u`. -/
def unitReflect (u v : E) : E := v - (2 * ⟪v, u⟫) • u

theorem unitReflect_def (u v : E) : unitReflect u v = v - (2 * ⟪v, u⟫) • u := by rfl

theorem inner_unitReflect_unitReflect {u : E} (hu : ‖u‖ = 1) (v w : E) :
    ⟪unitReflect u v, unitReflect u w⟫ = ⟪v, w⟫ := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [unitReflect_def, unitReflect_def, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left_eq_smul, inner_smul_right_eq_smul, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul]
  simp only [smul_eq_mul, huu]; rw [real_inner_comm u w]; ring

theorem norm_unitReflect {u : E} (hu : ‖u‖ = 1) (v : E) : ‖unitReflect u v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_unitReflect_unitReflect hu]

@[simp, grind =] theorem unitReflect_involutive {u : E} (hu : ‖u‖ = 1) (v : E) :
    unitReflect u (unitReflect u v) = v := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [unitReflect_def, unitReflect_def, inner_sub_left, inner_smul_left_eq_smul]
  simp only [smul_eq_mul, huu, mul_one]; module

@[simp, grind =] theorem unitReflect_self {u : E} (hu : ‖u‖ = 1) : unitReflect u u = -u := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [unitReflect_def, huu, mul_one, two_smul]; abel

/-- Reflecting element `p.1` of a triple `U : Fin 3 → E` across `p.2` along a word of pairs. -/
def unitReflectAtWord (U : Fin 3 → E) : List (Fin 3 × Fin 3) → Fin 3 → E
  | [] => U
  | (i, j) :: w => unitReflectAtWord (Function.update U i (unitReflect (U j) (U i))) w

@[simp, grind =] theorem unitReflectAtWord_nil (U : Fin 3 → E) :
    unitReflectAtWord U [] = U := by rfl

@[simp, grind =] theorem unitReflectAtWord_cons (U : Fin 3 → E) (i j : Fin 3)
    (w : List (Fin 3 × Fin 3)) :
    unitReflectAtWord U ((i, j) :: w) =
      unitReflectAtWord (Function.update U i (unitReflect (U j) (U i))) w := by rfl

/-- Cases 1 & 2 (`main.tex` lines 676--679): every triple generated by iterated Householder
reflections from unit normals stays on the unit sphere and has all pairwise weights at most `2`. -/
theorem unitNormalWeight_unitReflectAtWord_le_two {U : Fin 3 → E} (hU : ∀ k, ‖U k‖ = 1)
    (w : List (Fin 3 × Fin 3)) (i j : Fin 3) :
    ‖unitReflectAtWord U w i‖ = 1 ∧
      unitNormalWeight (unitReflectAtWord U w i) (unitReflectAtWord U w j) ≤ 2 := by
  suffices ∀ (v : List (Fin 3 × Fin 3)) (V : Fin 3 → E), (∀ k, ‖V k‖ = 1) →
      ∀ k, ‖unitReflectAtWord V v k‖ = 1 by
    exact ⟨this w U hU i, unitNormalWeight_le_two (this w U hU i) (this w U hU j)⟩
  intro v
  induction v with
  | nil => intro V hV k; exact hV k
  | cons p v ih =>
    intro V hV k; refine ih _ (fun m ↦ ?_) k
    by_cases hm : m = p.1
    · subst hm; simp [norm_unitReflect (hV p.2), hV p.1]
    · simp [hm, hV m]

/-- Euclidean `3 × 3` Gram matrix of three vectors `u₀, u₁, u₂ : E`. -/
def euclideanTripleGram (u₀ u₁ u₂ : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ⟪![u₀, u₁, u₂] i, ![u₀, u₁, u₂] j⟫

theorem euclideanTripleGram_def (u₀ u₁ u₂ : E) :
    euclideanTripleGram u₀ u₁ u₂ =
      Matrix.of fun i j ↦ ⟪![u₀, u₁, u₂] i, ![u₀, u₁, u₂] j⟫ := by rfl

private lemma det_euclideanTripleGram_expand (u₀ u₁ u₂ : E) :
    (euclideanTripleGram u₀ u₁ u₂).det =
      ⟪u₀, u₀⟫ * ⟪u₁, u₁⟫ * ⟪u₂, u₂⟫ - ⟪u₀, u₀⟫ * ⟪u₁, u₂⟫ ^ 2 -
        ⟪u₁, u₁⟫ * ⟪u₂, u₀⟫ ^ 2 - ⟪u₂, u₂⟫ * ⟪u₀, u₁⟫ ^ 2 +
        2 * ⟪u₀, u₁⟫ * ⟪u₁, u₂⟫ * ⟪u₂, u₀⟫ := by
  rw [Matrix.det_fin_three, euclideanTripleGram_def]
  simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [real_inner_comm u₁ u₀, real_inner_comm u₂ u₁, real_inner_comm u₀ u₂]; ring

theorem cyclicMarkov_two_inner_eq_det {u₀ u₁ u₂ : E}
    (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) :
    cyclicMarkov (2 * ⟪u₀, u₁⟫) (2 * ⟪u₁, u₂⟫) (2 * ⟪u₂, u₀⟫) =
      4 * (1 - (euclideanTripleGram u₀ u₁ u₂).det) := by
  have i0 : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0, one_pow]
  have i1 : ⟪u₁, u₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have i2 : ⟪u₂, u₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  rw [det_euclideanTripleGram_expand, i0, i1, i2, cyclicMarkov_def]; ring

theorem acyclicMarkov_neg_two_inner_eq_det {u₀ u₁ u₂ : E}
    (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) :
    acyclicMarkov (-2 * ⟪u₀, u₁⟫) (-2 * ⟪u₁, u₂⟫) (-2 * ⟪u₂, u₀⟫) =
      4 * (1 - (euclideanTripleGram u₀ u₁ u₂).det) := by
  rw [← cyclicMarkov_two_inner_eq_det h0 h1 h2, cyclicMarkov_def, acyclicMarkov_def]; ring

theorem det_euclideanTripleGram_nonneg (u₀ u₁ u₂ : E) :
    0 ≤ (euclideanTripleGram u₀ u₁ u₂).det := by
  rcases eq_or_ne u₀ 0 with rfl | hu0
  · rw [det_euclideanTripleGram_expand]; simp
  · have ha00 : 0 < ⟪u₀, u₀⟫ := real_inner_self_pos.mpr hu0
    let w₁ : E := ⟪u₀, u₀⟫ • u₁ - ⟪u₀, u₁⟫ • u₀
    let w₂ : E := ⟪u₀, u₀⟫ • u₂ - ⟪u₀, u₂⟫ • u₀
    have hcs := real_inner_mul_inner_self_le w₁ w₂
    have hw11 : ⟪w₁, w₁⟫ = ⟪u₀, u₀⟫ * (⟪u₀, u₀⟫ * ⟪u₁, u₁⟫ - ⟪u₀, u₁⟫ ^ 2) := by
      simp only [w₁, inner_sub_left, inner_sub_right, inner_smul_left_eq_smul,
        inner_smul_right_eq_smul, smul_eq_mul]; rw [real_inner_comm u₁ u₀]; ring
    have hw22 : ⟪w₂, w₂⟫ = ⟪u₀, u₀⟫ * (⟪u₀, u₀⟫ * ⟪u₂, u₂⟫ - ⟪u₀, u₂⟫ ^ 2) := by
      simp only [w₂, inner_sub_left, inner_sub_right, inner_smul_left_eq_smul,
        inner_smul_right_eq_smul, smul_eq_mul]; rw [real_inner_comm u₂ u₀]; ring
    have hw12 : ⟪w₁, w₂⟫ = ⟪u₀, u₀⟫ * (⟪u₀, u₀⟫ * ⟪u₁, u₂⟫ - ⟪u₀, u₁⟫ * ⟪u₀, u₂⟫) := by
      simp only [w₁, w₂, inner_sub_left, inner_sub_right, inner_smul_left_eq_smul,
        inner_smul_right_eq_smul, smul_eq_mul]; rw [real_inner_comm u₁ u₀]; ring
    have hid : ⟪w₁, w₁⟫ * ⟪w₂, w₂⟫ - ⟪w₁, w₂⟫ * ⟪w₁, w₂⟫ =
        ⟪u₀, u₀⟫ ^ 3 * (euclideanTripleGram u₀ u₁ u₂).det := by
      rw [hw11, hw22, hw12, det_euclideanTripleGram_expand, real_inner_comm u₂ u₀]; ring
    have hpos3 : 0 < ⟪u₀, u₀⟫ ^ 3 := pow_pos ha00 3
    nlinarith

theorem det_euclideanTripleGram_pos_iff_linearIndependent (u₀ u₁ u₂ : E) :
    0 < (euclideanTripleGram u₀ u₁ u₂).det ↔ LinearIndependent ℝ ![u₀, u₁, u₂] := by
  rw [lt_iff_le_and_ne, ne_comm]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun hli ↦ ⟨det_euclideanTripleGram_nonneg u₀ u₁ u₂, fun h0 ↦ ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc; by_contra h_ex
    have hc_ne : c ≠ 0 := fun h0 ↦ h_ex (by simp [h0])
    have hmul : (euclideanTripleGram u₀ u₁ u₂).mulVec c = 0 := by
      ext i; simp only [mulVec, dotProduct, euclideanTripleGram_def, of_apply, Pi.zero_apply]
      have hi : ⟪![u₀, u₁, u₂] i, ∑ j : Fin 3, c j • ![u₀, u₁, u₂] j⟫ = 0 := by
        rw [hc, inner_zero_right]
      simpa [inner_sum, inner_smul_right_eq_smul, mul_comm] using hi
    exact hne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hmul⟩)
  · obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ i : Fin 3, c i • ![u₀, u₁, u₂] i = 0 := by
      refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sum, sum_inner, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
        smul_eq_mul]
      have hdot : ∀ i : Fin 3,
          ∑ j : Fin 3, c j * ⟪![u₀, u₁, u₂] j, ![u₀, u₁, u₂] i⟫ =
            (euclideanTripleGram u₀ u₁ u₂).mulVec c i := fun i ↦ by
        simp only [mulVec, dotProduct, euclideanTripleGram_def, of_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]; ring
      simp [hdot, hmul]
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c hsum))

/-- Case 1 ($S^2$, `main.tex` line 676): unit normals on $S^2 \subset \mathbb{R}^3$ have Markov
invariant `≤ 4`, with `< 4` iff the three normals are linearly independent. -/
theorem cyclicMarkov_two_inner_lt_four_iff_linearIndependent
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) :
    cyclicMarkov (2 * ⟪u₀, u₁⟫) (2 * ⟪u₁, u₂⟫) (2 * ⟪u₂, u₀⟫) < 4 ↔
      LinearIndependent ℝ ![u₀, u₁, u₂] := by
  rw [cyclicMarkov_two_inner_eq_det h0 h1 h2,
    show 4 * (1 - (euclideanTripleGram u₀ u₁ u₂).det) < 4 ↔
      0 < (euclideanTripleGram u₀ u₁ u₂).det by constructor <;> intro h <;> linarith,
    det_euclideanTripleGram_pos_iff_linearIndependent]

/-- Case 2 ($\mathbb{E}^2$, `main.tex` line 678): every triple of unit normals in
`EuclideanSpace ℝ (Fin 2)` is linearly dependent and hence has Markov invariant identically `4`. -/
theorem cyclicMarkov_two_inner_fin_two_eq_four
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) :
    cyclicMarkov (2 * ⟪u₀, u₁⟫) (2 * ⟪u₁, u₂⟫) (2 * ⟪u₂, u₀⟫) = 4 ∧
      acyclicMarkov (-2 * ⟪u₀, u₁⟫) (-2 * ⟪u₁, u₂⟫) (-2 * ⟪u₂, u₀⟫) = 4 := by
  have hnli : ¬ LinearIndependent ℝ ![u₀, u₁, u₂] := fun hli ↦ by
    have hcard := hli.fintype_card_le_finrank; simp [finrank_euclideanSpace] at hcard
  have hdet : (euclideanTripleGram u₀ u₁ u₂).det = 0 :=
    le_antisymm (le_of_not_gt ((det_euclideanTripleGram_pos_iff_linearIndependent u₀ u₁ u₂).not.mpr
      hnli)) (det_euclideanTripleGram_nonneg u₀ u₁ u₂)
  exact ⟨by rw [cyclicMarkov_two_inner_eq_det h0 h1 h2, hdet]; ring,
    by rw [acyclicMarkov_neg_two_inner_eq_det h0 h1 h2, hdet]; ring⟩

end EuclideanAndSphericalModels


end Papers.arxiv_2505_16955
