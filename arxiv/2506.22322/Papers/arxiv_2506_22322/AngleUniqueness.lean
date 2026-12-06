module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lung-Hui Chen, "Recovering the Topology in
   One Point Interaction Problem on Extended Non-Local Star Graphs", arXiv:2506.22322 (v1),
   https://arxiv.org/abs/2506.22322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2506_22322.FourierSine
public import Papers.arxiv_2506_22322.Geometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Topology-Angle Uniqueness and Algebraic Residue Extraction

This module formalizes Proposition 3.2 and the algebraic / `L²`-smallness
Fourier-coefficient extraction lemmas for Theorem 3.4:
1. Under pairwise rational independence of radial edge lengths `l_j`, equality of the
   characteristic functions `\Phi^1(z) = \Phi^2(z)` (or `\Phi_{aligned}^1(z) = \Phi_{aligned}^2(z)`,
   or `-𝒦^1(z) = -𝒦^2(z)`) on the edge-scaled spectral lattice
   `\bigcup_j (\mathbb{Z} \setminus \{0\}) \pi / l_j`, or away from the Dirichlet poles,
   uniquely determines the extended outer edge lengths `\bar{l}_j^1 = \bar{l}_j^2` and hence
   the inter-edge angles `\theta_j^1 = \theta_j^2`.
2. Algebraic extraction of imaginary and real parts from the quadratic Fourier-coefficient
   residue system Eq. (3.14) yields unconditional uniqueness of `\mathrm{Im}(q_j)` a.e.
   on `(0, l_j]` and full uniqueness `q_j^1 = q_j^2` a.e. under non-resonance or the sharp
   `L²`-smallness bound `∫_0^{l_j} ‖q_j^σ(x)‖^2 dx < π^2 / (8 l_j)`.
-/

namespace Papers.arxiv_2506_22322

public section

open scoped ComplexConjugate
open Filter Topology MeasureTheory Set

/-! ### Pairwise Incommensurable Edge Lengths and Spectral Non-Vanishing -/

/-- Pairwise rational independence (`l_i / l_j ∉ ℚ` for `i ≠ j`) of the radial edge lengths. -/
@[expose, nolint defsWithUnderscore] def PairwiseIncommensurable {m : ℕ} (l : Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, i ≠ j → Irrational (l i / l j)

/-- At `z = nπ / l_j`, the radial sine factor `sin(z l_j)` vanishes. -/
@[simp]
theorem sin_mul_edgeLen_eq_zero_at_pole {m : ℕ} (T : StarGraphConfig m) (j : Fin m) (n : ℤ) :
    Complex.sin (((n : ℂ) * Real.pi / T.edgeLen j) * T.edgeLen j) = 0 := by
  have hlj : (T.edgeLen j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.edgeLen_pos j).ne'
  have harg : ((n : ℂ) * Real.pi / T.edgeLen j) * T.edgeLen j = (n : ℂ) * Real.pi := by
    field_simp [hlj]
  rw [harg, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
    Real.sin_int_mul_pi]
  simp

/-- Under `PairwiseIncommensurable T.edgeLen`, `∏_{k ≠ j} sin(nπ l_k / l_j) ≠ 0` for every
nonzero integer `n : ℤ`. -/
theorem otherSinProd_ne_zero_at_pole {m : ℕ} (T : StarGraphConfig m)
    (hinc : PairwiseIncommensurable T.edgeLen) (j : Fin m) {n : ℤ} (hn : n ≠ 0) :
    otherSinProd T j ((n : ℂ) * Real.pi / T.edgeLen j) ≠ 0 := by
  rw [otherSinProd_def, Finset.prod_ne_zero_iff]
  intro k hk
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  have hcast : (((n : ℂ) * Real.pi / T.edgeLen j) * T.edgeLen k) =
      (((n : ℝ) * Real.pi * (T.edgeLen k / T.edgeLen j) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, ← Complex.ofReal_sin, ne_eq, Complex.ofReal_eq_zero, Real.sin_eq_zero_iff]
  rintro ⟨r, hr⟩
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hrat : T.edgeLen k / T.edgeLen j = ((r : ℚ) / (n : ℚ) : ℚ) := by
    push_cast
    have h1 : ((n : ℝ) * (T.edgeLen k / T.edgeLen j)) * Real.pi = (r : ℝ) * Real.pi := by linarith
    have hmul := mul_right_cancel₀ hpi h1
    rw [eq_div_iff hn']; linarith
  exact hinc k j hkj ⟨(r : ℚ) / (n : ℚ), hrat.symm⟩

/-- For `i ≠ j`, `j ∈ Finset.univ.erase i`, so `otherSinProd T i (nπ / l_j) = 0`. -/
theorem otherSinProd_eq_zero_of_ne_at_pole {m : ℕ} (T : StarGraphConfig m)
    {i j : Fin m} (hij : i ≠ j) (n : ℤ) :
    otherSinProd T i ((n : ℂ) * Real.pi / T.edgeLen j) = 0 := by
  rw [otherSinProd_def]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    (sin_mul_edgeLen_eq_zero_at_pole T j n)

/-! ### Proposition 3.2: Recovering Extended Edge Lengths and Angles -/

private lemma irrational_div_pi_false_of_nat_mul_eq {L : ℝ} (hL : 0 < L)
    (hpi : Irrational (L / Real.pi)) (m : ℕ) (hm : 0 < m) (k : ℤ)
    (hk : (k : ℝ) * (2 * Real.pi) = (m : ℝ) * (Real.pi ^ 2 / L)) : False := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_ne : (k : ℝ) ≠ 0 := by
    intro hk0; rw [hk0, zero_mul] at hk
    have : 0 < (m : ℝ) * (Real.pi ^ 2 / L) := by positivity
    linarith
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hrat : L / Real.pi = ((m : ℚ) / (2 * (k : ℚ)) : ℚ) := by
    push_cast
    have h2 : (m : ℝ) * (Real.pi ^ 2 / L) = (k : ℝ) * (2 * Real.pi) := hk.symm
    field_simp [hL.ne'] at h2
    rw [div_eq_div_iff hpi_ne (by positivity)]
    linarith
  exact hpi ⟨(m : ℚ) / (2 * (k : ℚ)), hrat.symm⟩

private lemma cos_pi_sq_div_ne_cos_two_pi_sq_div {L : ℝ} (hL : 0 < L)
    (hpi : Irrational (L / Real.pi)) :
    Complex.cos ((Real.pi ^ 2 / L : ℝ) : ℂ) ≠ Complex.cos ((2 * Real.pi ^ 2 / L : ℝ) : ℂ) := by
  intro heq
  rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, Complex.ofReal_inj] at heq
  let α : ℝ := Real.pi ^ 2 / L
  have h2α : 2 * Real.pi ^ 2 / L = 2 * α := by simp only [α]; ring
  rw [h2α, Real.cos_two_mul] at heq
  have hfact : (2 * Real.cos α + 1) * (Real.cos α - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with h1 | h2
  · have hcos3 : Real.cos (3 * α) = 1 := by
      have : Real.cos α = -(1 / 2 : ℝ) := by linarith
      rw [Real.cos_three_mul, this]; ring
    rw [Real.cos_eq_one_iff] at hcos3
    rcases hcos3 with ⟨k, hk⟩
    exact irrational_div_pi_false_of_nat_mul_eq hL hpi 3 (by norm_num) k (by simpa [α] using hk)
  · have hcos : Real.cos α = 1 := sub_eq_zero.mp h2
    rw [Real.cos_eq_one_iff] at hcos
    rcases hcos with ⟨k, hk⟩
    exact irrational_div_pi_false_of_nat_mul_eq hL hpi 1 one_pos k (by simpa [α] using hk)

private lemma irrational_div_pi_or_nextIdx {m : ℕ} (T : StarGraphConfig m)
    (hinc : PairwiseIncommensurable T.edgeLen) (j : Fin m) :
    Irrational (T.edgeLen j / Real.pi) ∨
      Irrational (T.edgeLen (nextIdx T.two_le_edges j) / Real.pi) := by
  by_cases hj : Irrational (T.edgeLen j / Real.pi)
  · exact Or.inl hj
  · right
    intro hnext
    have hne : j ≠ nextIdx T.two_le_edges j :=
      (MetricGraph.extendedStarNextIdx_ne_self T.two_le_edges j).symm
    simp only [Irrational, Set.mem_range, not_exists, not_forall, not_not] at hj hnext
    rcases hj with ⟨rj, hrj⟩
    rcases hnext with ⟨rk, hrk⟩
    have hrk_ne : (rk : ℝ) ≠ 0 := by
      rw [hrk]
      exact div_ne_zero (T.edgeLen_pos _).ne' Real.pi_pos.ne'
    have hrat :
        T.edgeLen j / T.edgeLen (nextIdx T.two_le_edges j) = ((rj / rk : ℚ) : ℝ) := by
      push_cast
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      calc
        T.edgeLen j / T.edgeLen (nextIdx T.two_le_edges j)
          = (T.edgeLen j / Real.pi) / (T.edgeLen (nextIdx T.two_le_edges j) / Real.pi) := by
            field_simp [hpi_ne]
        _ = (rj : ℝ) / (rk : ℝ) := by rw [hrj, hrk]
    exact hinc j (nextIdx T.two_le_edges j) hne ⟨rj / rk, hrat.symm⟩

private lemma one_add_cos_ne_zero_or_two_mul (α : ℝ) :
    1 + Complex.cos (α : ℂ) ≠ 0 ∨ 1 + Complex.cos ((2 * α : ℝ) : ℂ) ≠ 0 := by
  by_cases h1 : 1 + Complex.cos (α : ℂ) = 0
  · right
    have hcos_c : Complex.cos (α : ℂ) = -1 := eq_neg_of_add_eq_zero_right h1
    rw [← Complex.ofReal_cos, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      Complex.ofReal_inj] at hcos_c
    have hcos2 : Real.cos (2 * α) = 1 := by
      rw [Real.cos_two_mul, hcos_c]; norm_num
    rw [← Complex.ofReal_cos, hcos2, Complex.ofReal_one]
    norm_num
  · exact Or.inl h1

private noncomputable def extEdgeDiffSum {m : ℕ} (T₁ T₂ : StarGraphConfig m) (z : ℂ) : ℂ :=
  ∑ j : Fin m,
    ((z * Real.pi / T₁.extEdgeLen (prevIdx T₁.two_le_edges j) -
        z * Real.pi / T₂.extEdgeLen (prevIdx T₂.two_le_edges j)) +
      (z * Real.pi / T₁.extEdgeLen j - z * Real.pi / T₂.extEdgeLen j) *
        Complex.cos (z * Real.pi)) *
      otherSinProd T₁ j z

private noncomputable def kirchDiffSum {m : ℕ} (T₁ T₂ : StarGraphConfig m) (z : ℂ) : ℂ :=
  ∑ j : Fin m,
    ((z * Real.pi / T₁.extEdgeLen j - z * Real.pi / T₂.extEdgeLen j) *
      (1 + Complex.cos (z * Real.pi))) * otherSinProd T₁ j z

private lemma charFunc_sub_eq_extEdge_sum {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen) (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : Q₂.pot = Q₁.pot) (z : ℂ) :
    charFunc T₁ Q₁ z - charFunc T₂ Q₂ z = extEdgeDiffSum T₁ T₂ z := by
  have hprod : ∀ j : Fin m, otherSinProd T₂ j z = otherSinProd T₁ j z := fun j ↦ by
    simp [otherSinProd_def, hlen]
  simp only [charFunc_def, extEdgeDiffSum, hlen, hpot, hprod]
  have hcancel : ∀ a b c d : ℂ, (a + b + c) - (a + b + d) = c - d := fun _ _ _ _ ↦ by ring
  rw [hcancel, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma charFuncAligned_sub_eq_extEdge_sum {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen) (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : Q₂.pot = Q₁.pot) (z : ℂ) :
    charFuncAligned T₁ Q₁ z - charFuncAligned T₂ Q₂ z = extEdgeDiffSum T₁ T₂ z := by
  have hprod : ∀ j : Fin m, otherSinProd T₂ j z = otherSinProd T₁ j z := fun j ↦ by
    simp [otherSinProd_def, hlen]
  simp only [charFuncAligned_def, extEdgeDiffSum, hlen, hpot, hprod]
  have hcancel : ∀ a b c d : ℂ, (a + b + c) - (a + b + d) = c - d := fun _ _ _ _ ↦ by ring
  rw [hcancel, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma charFuncKirchhoff_sub_eq_extEdge_sum {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen) (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : Q₂.pot = Q₁.pot) (z : ℂ) :
    charFuncKirchhoff T₁ Q₁ z - charFuncKirchhoff T₂ Q₂ z = kirchDiffSum T₁ T₂ z := by
  have hprod : ∀ j : Fin m, otherSinProd T₂ j z = otherSinProd T₁ j z := fun j ↦ by
    simp [otherSinProd_def, hlen]
  simp only [charFuncKirchhoff_def, kirchDiffSum, hlen, hpot, hprod]
  have hcancel : ∀ a b c d : ℂ, (a + b + c) - (a + b + d) = c - d := fun _ _ _ _ ↦ by ring
  rw [hcancel, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma extEdgeDiffSum_eq_zero_of_tendsto {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    {f : ℂ → ℂ} (hf : f = extEdgeDiffSum T₁ T₂) {z₀ : ℂ}
    (htend : Tendsto f (𝓝[≠] z₀) (𝓝 0)) :
    extEdgeDiffSum T₁ T₂ z₀ = 0 := by
  have hcont : Continuous (extEdgeDiffSum T₁ T₂) := by
    unfold extEdgeDiffSum; simp only [otherSinProd_def]; fun_prop
  have hlim : Tendsto (extEdgeDiffSum T₁ T₂) (𝓝[≠] z₀) (𝓝 (extEdgeDiffSum T₁ T₂ z₀)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hf] at htend
  exact tendsto_nhds_unique hlim htend

private lemma kirchDiffSum_eq_zero_of_tendsto {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    {f : ℂ → ℂ} (hf : f = kirchDiffSum T₁ T₂) {z₀ : ℂ}
    (htend : Tendsto f (𝓝[≠] z₀) (𝓝 0)) :
    kirchDiffSum T₁ T₂ z₀ = 0 := by
  have hcont : Continuous (kirchDiffSum T₁ T₂) := by
    unfold kirchDiffSum; simp only [otherSinProd_def]; fun_prop
  have hlim : Tendsto (kirchDiffSum T₁ T₂) (𝓝[≠] z₀) (𝓝 (kirchDiffSum T₁ T₂ z₀)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hf] at htend
  exact tendsto_nhds_unique hlim htend

private lemma extEdgeDiffSum_eq_zero_of_off_poles {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hoff : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      extEdgeDiffSum T₁ T₂ z = 0) (z : ℂ) :
    extEdgeDiffSum T₁ T₂ z = 0 := by
  let S : Set ℂ := ⋃ (i : Fin m) (k : ℕ),
    {w : ℂ | w ^ 2 = (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2}
  have hS_count : S.Countable := by
    refine Set.countable_iUnion fun i ↦ Set.countable_iUnion fun k ↦ ?_
    let p : ℂ := ((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i
    have hsub : {w : ℂ | w ^ 2 = p ^ 2} = ({p, -p} : Set ℂ) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        sq_eq_sq_iff_eq_or_eq_neg]
    rw [hsub]; exact (Set.countable_singleton (-p)).insert p
  have hdense : Dense Sᶜ := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub : U ⊆ S := Set.disjoint_compl_right_iff_subset.mp
      (Set.disjoint_iff_inter_eq_empty.mpr hdisj)
    exact hU.measure_ne_zero volume hUne (measure_mono_null hsub (hS_count.measure_zero volume))
  have hcont : Continuous (extEdgeDiffSum T₁ T₂) := by
    unfold extEdgeDiffSum; simp only [otherSinProd_def]; fun_prop
  have hcl : IsClosed {w : ℂ | extEdgeDiffSum T₁ T₂ w = 0} := isClosed_eq hcont continuous_const
  have hsub : closure Sᶜ ⊆ {w : ℂ | extEdgeDiffSum T₁ T₂ w = 0} :=
    hcl.closure_subset_iff.mpr fun w hw ↦ hoff w (by simpa [S] using hw)
  exact hsub (hdense z)

private lemma extEdgeLen_and_angle_of_extEdgeDiffSum_eq_zero {m : ℕ}
    (T₁ T₂ : StarGraphConfig m) (hlen : T₁.edgeLen = T₂.edgeLen)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (hdiff : ∀ (j : Fin m) (n : ℤ), n ≠ 0 →
      extEdgeDiffSum T₁ T₂ ((n : ℂ) * Real.pi / T₁.edgeLen j) = 0) :
    (∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) ∧
      (∀ j : Fin m, T₁.angle j = T₂.angle j) := by
  let aPrev (i : Fin m) : ℂ :=
    (T₁.extEdgeLen (prevIdx T₁.two_le_edges i) : ℂ)⁻¹ -
      (T₂.extEdgeLen (prevIdx T₂.two_le_edges i) : ℂ)⁻¹
  let aCurr (i : Fin m) : ℂ := (T₁.extEdgeLen i : ℂ)⁻¹ - (T₂.extEdgeLen i : ℂ)⁻¹
  have heval : ∀ (i : Fin m) (n : ℤ), n ≠ 0 →
      aPrev i + aCurr i * Complex.cos (((n : ℝ) * Real.pi ^ 2 / T₁.edgeLen i : ℝ) : ℂ) = 0 := by
    intro i n hn
    let z : ℂ := (n : ℂ) * Real.pi / T₁.edgeLen i
    have hli : (T₁.edgeLen i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T₁.edgeLen_pos i).ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hsum0 := hdiff i n hn
    dsimp only [extEdgeDiffSum] at hsum0
    have hsingle : (∑ r : Fin m,
        ((z * Real.pi / T₁.extEdgeLen (prevIdx T₁.two_le_edges r) -
            z * Real.pi / T₂.extEdgeLen (prevIdx T₂.two_le_edges r)) +
          (z * Real.pi / T₁.extEdgeLen r - z * Real.pi / T₂.extEdgeLen r) *
            Complex.cos (z * Real.pi)) *
          otherSinProd T₁ r z) =
        ((z * Real.pi / T₁.extEdgeLen (prevIdx T₁.two_le_edges i) -
            z * Real.pi / T₂.extEdgeLen (prevIdx T₂.two_le_edges i)) +
          (z * Real.pi / T₁.extEdgeLen i - z * Real.pi / T₂.extEdgeLen i) *
            Complex.cos (z * Real.pi)) *
          otherSinProd T₁ i z := by
      refine Finset.sum_eq_single i ?_ (fun h ↦ False.elim (h (Finset.mem_univ i)))
      intro r _ hri
      rw [otherSinProd_eq_zero_of_ne_at_pole T₁ hri n, mul_zero]
    rw [hsingle] at hsum0
    have hbrack := mul_eq_zero.mp hsum0 |>.resolve_right
      (otherSinProd_ne_zero_at_pole T₁ hinc i hn)
    have harg : z * Real.pi = (((n : ℝ) * Real.pi ^ 2 / T₁.edgeLen i : ℝ) : ℂ) := by
      simp only [z]; push_cast; ring
    have hz_ne : z * Real.pi ≠ 0 := by
      simp only [z]
      exact mul_ne_zero (div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) hpi_ne) hli) hpi_ne
    have hfactor : (z * Real.pi) *
        (aPrev i + aCurr i * Complex.cos (((n : ℝ) * Real.pi ^ 2 / T₁.edgeLen i : ℝ) : ℂ)) =
        0 := by
      rw [← harg]; convert hbrack using 1; dsimp only [aPrev, aCurr]; ring
    exact mul_eq_zero.mp hfactor |>.resolve_left hz_ne
  have hirr_pair : ∀ (i : Fin m), Irrational (T₁.edgeLen i / Real.pi) →
      aCurr i = 0 ∧ aPrev i = 0 := by
    intro i hi
    have h1 := heval i 1 (by norm_num)
    have h2 := heval i 2 (by norm_num)
    simp only [Int.cast_one, one_mul, Int.cast_ofNat] at h1 h2
    have hdiff_cos : aCurr i *
        (Complex.cos ((Real.pi ^ 2 / T₁.edgeLen i : ℝ) : ℂ) -
          Complex.cos ((2 * Real.pi ^ 2 / T₁.edgeLen i : ℝ) : ℂ)) = 0 := by
      linear_combination h1 - h2
    have haCurr : aCurr i = 0 :=
      mul_eq_zero.mp hdiff_cos |>.resolve_right
        (sub_ne_zero.mpr (cos_pi_sq_div_ne_cos_two_pi_sq_div (T₁.edgeLen_pos i) hi))
    have haPrev : aPrev i = 0 := by
      simpa [haCurr] using h1
    exact ⟨haCurr, haPrev⟩
  have hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j := by
    intro j
    have haCurr : aCurr j = 0 := by
      rcases irrational_div_pi_or_nextIdx T₁ hinc j with hj | hk
      · exact (hirr_pair j hj).1
      · let k := nextIdx T₁.two_le_edges j
        have haPrev_k := (hirr_pair k hk).2
        have hprev1 : prevIdx T₁.two_le_edges k = j := prevIdx_nextIdx T₁.two_le_edges j
        have hprev2 : prevIdx T₂.two_le_edges k = j := by
          simpa [prevIdx_def] using hprev1
        simpa [aPrev, aCurr, hprev1, hprev2] using haPrev_k
    exact Complex.ofReal_inj.mp (inv_injective (sub_eq_zero.mp haCurr))
  exact ⟨hext, fun j ↦ T₁.angle_eq_of_extEdgeLen_eq T₂ hlen j (hext j)⟩

/-- **Proposition 3.2** (source label `T3.2`, `Top_Star.tex:195-217`):
Suppose two extended star graphs `T₁, T₂` have the same pairwise incommensurable radial edge
lengths `l_j` and identical non-local potentials `q_j` on each radial edge. If
`\Phi^1(z) - \Phi^2(z) \to 0` as `z \to n\pi / l_j` (in punctured neighborhoods avoiding the
Dirichlet poles) for all `j : Fin m` and `n \neq 0`, then `\bar{l}_j^1 = \bar{l}_j^2` and
`\theta_j^1 = \theta_j^2` for every `j : Fin m`. -/
theorem unique_extEdgeLen_and_angle_of_charFunc_eq {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : Q₂.pot = Q₁.pot)
    (hchar : ∀ (j : Fin m) (n : ℤ), n ≠ 0 →
      Tendsto (fun z : ℂ ↦ charFunc T₁ Q₁ z - charFunc T₂ Q₂ z)
        (𝓝[≠] ((n : ℂ) * Real.pi / T₁.edgeLen j)) (𝓝 0)) :
    (∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) ∧
      (∀ j : Fin m, T₁.angle j = T₂.angle j) := by
  refine extEdgeLen_and_angle_of_extEdgeDiffSum_eq_zero T₁ T₂ hlen hinc fun j n hn ↦ ?_
  exact extEdgeDiffSum_eq_zero_of_tendsto T₁ T₂
    (funext (charFunc_sub_eq_extEdge_sum T₁ T₂ hlen Q₁ Q₂ hpot)) (hchar j n hn)

/-- Identical topology-angle uniqueness theorem for `charFuncAligned`. -/
theorem unique_extEdgeLen_and_angle_of_charFuncAligned_eq {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : Q₂.pot = Q₁.pot)
    (hchar : ∀ (j : Fin m) (n : ℤ), n ≠ 0 →
      Tendsto (fun z : ℂ ↦ charFuncAligned T₁ Q₁ z - charFuncAligned T₂ Q₂ z)
        (𝓝[≠] ((n : ℂ) * Real.pi / T₁.edgeLen j)) (𝓝 0)) :
    (∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) ∧
      (∀ j : Fin m, T₁.angle j = T₂.angle j) := by
  refine extEdgeLen_and_angle_of_extEdgeDiffSum_eq_zero T₁ T₂ hlen hinc fun j n hn ↦ ?_
  exact extEdgeDiffSum_eq_zero_of_tendsto T₁ T₂
    (funext (charFuncAligned_sub_eq_extEdge_sum T₁ T₂ hlen Q₁ Q₂ hpot)) (hchar j n hn)

/-- Topology-angle uniqueness for `charFuncKirchhoff` (`-𝒦(z)`): if
`charFuncKirchhoff T₁ Q₁ z - charFuncKirchhoff T₂ Q₂ z → 0` as `z → nπ / l_j` (avoiding poles)
for all `j` and `n ≠ 0`, then `\bar{l}_j^1 = \bar{l}_j^2` and `\theta_j^1 = \theta_j^2` for all
`j : Fin m`. -/
theorem unique_extEdgeLen_and_angle_of_charFuncKirchhoff_eq {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : Q₂.pot = Q₁.pot)
    (hchar : ∀ (j : Fin m) (n : ℤ), n ≠ 0 →
      Tendsto (fun z : ℂ ↦ charFuncKirchhoff T₁ Q₁ z - charFuncKirchhoff T₂ Q₂ z)
        (𝓝[≠] ((n : ℂ) * Real.pi / T₁.edgeLen j)) (𝓝 0)) :
    (∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) ∧
      (∀ j : Fin m, T₁.angle j = T₂.angle j) := by
  have hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j := by
    intro j
    have heval : ∀ (n : ℤ), n ≠ 0 →
        ((T₁.extEdgeLen j : ℂ)⁻¹ - (T₂.extEdgeLen j : ℂ)⁻¹) *
          (1 + Complex.cos (((n : ℝ) * Real.pi ^ 2 / T₁.edgeLen j : ℝ) : ℂ)) = 0 := by
      intro n hn
      let z : ℂ := (n : ℂ) * Real.pi / T₁.edgeLen j
      have hdiff := kirchDiffSum_eq_zero_of_tendsto T₁ T₂
        (funext (charFuncKirchhoff_sub_eq_extEdge_sum T₁ T₂ hlen Q₁ Q₂ hpot)) (hchar j n hn)
      dsimp only [kirchDiffSum] at hdiff
      have hsingle : (∑ i : Fin m,
          ((z * Real.pi / T₁.extEdgeLen i - z * Real.pi / T₂.extEdgeLen i) *
            (1 + Complex.cos (z * Real.pi))) * otherSinProd T₁ i z) =
          ((z * Real.pi / T₁.extEdgeLen j - z * Real.pi / T₂.extEdgeLen j) *
            (1 + Complex.cos (z * Real.pi))) * otherSinProd T₁ j z := by
        refine Finset.sum_eq_single j ?_ (fun h ↦ False.elim (h (Finset.mem_univ j)))
        intro i _ hij
        rw [otherSinProd_eq_zero_of_ne_at_pole T₁ hij n, mul_zero]
      rw [hsingle] at hdiff
      have hterm0 := mul_eq_zero.mp hdiff |>.resolve_right
        (otherSinProd_ne_zero_at_pole T₁ hinc j hn)
      have harg : z * Real.pi = (((n : ℝ) * Real.pi ^ 2 / T₁.edgeLen j : ℝ) : ℂ) := by
        simp only [z]; push_cast; ring
      have hlj : (T₁.edgeLen j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T₁.edgeLen_pos j).ne'
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hz_ne : z * Real.pi ≠ 0 := by
        simp only [z]
        exact mul_ne_zero (div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) hpi_ne) hlj) hpi_ne
      have hfactor : (z * Real.pi) *
          (((T₁.extEdgeLen j : ℂ)⁻¹ - (T₂.extEdgeLen j : ℂ)⁻¹) *
            (1 + Complex.cos (((n : ℝ) * Real.pi ^ 2 / T₁.edgeLen j : ℝ) : ℂ))) = 0 := by
        rw [← harg]; convert hterm0 using 1; ring
      exact mul_eq_zero.mp hfactor |>.resolve_left hz_ne
    have h1 := heval 1 one_ne_zero
    have h2 := heval 2 (by norm_num)
    simp only [Int.cast_one, one_mul, Int.cast_ofNat] at h1 h2
    have hsub0 : (T₁.extEdgeLen j : ℂ)⁻¹ - (T₂.extEdgeLen j : ℂ)⁻¹ = 0 := by
      rcases one_add_cos_ne_zero_or_two_mul (Real.pi ^ 2 / T₁.edgeLen j) with hc1 | hc2
      · exact mul_eq_zero.mp h1 |>.resolve_right hc1
      · have harg2 : 2 * (Real.pi ^ 2 / T₁.edgeLen j) = 2 * Real.pi ^ 2 / T₁.edgeLen j := by ring
        have h2' : ((T₁.extEdgeLen j : ℂ)⁻¹ - (T₂.extEdgeLen j : ℂ)⁻¹) *
            (1 + Complex.cos ((2 * (Real.pi ^ 2 / T₁.edgeLen j) : ℝ) : ℂ)) = 0 := by
          rwa [harg2]
        exact mul_eq_zero.mp h2' |>.resolve_right hc2
    exact Complex.ofReal_inj.mp (inv_injective (sub_eq_zero.mp hsub0))
  exact ⟨hext, fun j ↦ T₁.angle_eq_of_extEdgeLen_eq T₂ hlen j (hext j)⟩

/-- Topology-angle uniqueness from equality of `charFunc` off the Dirichlet poles. -/
theorem unique_extEdgeLen_and_angle_of_charFunc_eq_off_poles {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : Q₂.pot = Q₁.pot)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFunc T₁ Q₁ z = charFunc T₂ Q₂ z) :
    (∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) ∧
      (∀ j : Fin m, T₁.angle j = T₂.angle j) := by
  have heq_all := extEdgeDiffSum_eq_zero_of_off_poles T₁ T₂ fun z hz ↦ by
    rw [← charFunc_sub_eq_extEdge_sum T₁ T₂ hlen Q₁ Q₂ hpot z, hchar z hz, sub_self]
  exact extEdgeLen_and_angle_of_extEdgeDiffSum_eq_zero T₁ T₂ hlen hinc fun j n _ ↦
    heq_all ((n : ℂ) * Real.pi / T₁.edgeLen j)

/-- Topology-angle uniqueness from equality of `charFuncAligned` off the Dirichlet poles. -/
theorem unique_extEdgeLen_and_angle_of_charFuncAligned_eq_off_poles {m : ℕ}
    (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : Q₂.pot = Q₁.pot)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFuncAligned T₁ Q₁ z = charFuncAligned T₂ Q₂ z) :
    (∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) ∧
      (∀ j : Fin m, T₁.angle j = T₂.angle j) := by
  have heq_all := extEdgeDiffSum_eq_zero_of_off_poles T₁ T₂ fun z hz ↦ by
    rw [← charFuncAligned_sub_eq_extEdge_sum T₁ T₂ hlen Q₁ Q₂ hpot z, hchar z hz, sub_self]
  exact extEdgeLen_and_angle_of_extEdgeDiffSum_eq_zero T₁ T₂ hlen hinc fun j n _ ↦
    heq_all ((n : ℂ) * Real.pi / T₁.edgeLen j)

/-- `a.e.` potential-equality variant of `unique_extEdgeLen_and_angle_of_charFunc_eq`
reflecting `q_j ∈ L²(0, l_j)`. -/
theorem unique_extEdgeLen_and_angle_of_charFunc_eq_ae {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : ∀ j, Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T₁.edgeLen j))] Q₂.pot j)
    (hchar : ∀ (j : Fin m) (n : ℤ), n ≠ 0 →
      Tendsto (fun z : ℂ ↦ charFunc T₁ Q₁ z - charFunc T₂ Q₂ z)
        (𝓝[≠] ((n : ℂ) * Real.pi / T₁.edgeLen j)) (𝓝 0)) :
    (∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) ∧
      (∀ j : Fin m, T₁.angle j = T₂.angle j) := by
  let Q₂' : EdgePotentials T₂ := ⟨Q₁.pot, fun j ↦ hlen ▸ Q₁.memLp_pot j⟩
  have hpot' : ∀ j, Q₂'.pot j =ᵐ[volume.restrict (Ioc 0 (T₂.edgeLen j))] Q₂.pot j :=
    fun j ↦ hlen ▸ hpot j
  have heq : (fun z : ℂ ↦ charFunc T₁ Q₁ z - charFunc T₂ Q₂' z) =
      (fun z : ℂ ↦ charFunc T₁ Q₁ z - charFunc T₂ Q₂ z) := by
    ext z; rw [charFunc_congr_ae rfl (fun _ ↦ rfl) hpot' z]
  refine unique_extEdgeLen_and_angle_of_charFunc_eq T₁ T₂ hlen hinc Q₁ Q₂' rfl ?_
  intro j n hn; rw [heq]; exact hchar j n hn

/-- `a.e.` potential-equality variant of `unique_extEdgeLen_and_angle_of_charFuncAligned_eq`
reflecting `q_j ∈ L²(0, l_j)`. -/
theorem unique_extEdgeLen_and_angle_of_charFuncAligned_eq_ae {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : ∀ j, Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T₁.edgeLen j))] Q₂.pot j)
    (hchar : ∀ (j : Fin m) (n : ℤ), n ≠ 0 →
      Tendsto (fun z : ℂ ↦ charFuncAligned T₁ Q₁ z - charFuncAligned T₂ Q₂ z)
        (𝓝[≠] ((n : ℂ) * Real.pi / T₁.edgeLen j)) (𝓝 0)) :
    (∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) ∧
      (∀ j : Fin m, T₁.angle j = T₂.angle j) := by
  let Q₂' : EdgePotentials T₂ := ⟨Q₁.pot, fun j ↦ hlen ▸ Q₁.memLp_pot j⟩
  have hpot' : ∀ j, Q₂'.pot j =ᵐ[volume.restrict (Ioc 0 (T₂.edgeLen j))] Q₂.pot j :=
    fun j ↦ hlen ▸ hpot j
  have heq : (fun z : ℂ ↦ charFuncAligned T₁ Q₁ z - charFuncAligned T₂ Q₂' z) =
      (fun z : ℂ ↦ charFuncAligned T₁ Q₁ z - charFuncAligned T₂ Q₂ z) := by
    ext z; rw [charFuncAligned_congr_ae rfl (fun _ ↦ rfl) hpot' z]
  refine unique_extEdgeLen_and_angle_of_charFuncAligned_eq T₁ T₂ hlen hinc Q₁ Q₂' rfl ?_
  intro j n hn; rw [heq]; exact hchar j n hn

/-- `a.e.` potential-equality variant of `unique_extEdgeLen_and_angle_of_charFuncKirchhoff_eq`
reflecting `q_j ∈ L²(0, l_j)`. -/
theorem unique_extEdgeLen_and_angle_of_charFuncKirchhoff_eq_ae {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : ∀ j, Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T₁.edgeLen j))] Q₂.pot j)
    (hchar : ∀ (j : Fin m) (n : ℤ), n ≠ 0 →
      Tendsto (fun z : ℂ ↦ charFuncKirchhoff T₁ Q₁ z - charFuncKirchhoff T₂ Q₂ z)
        (𝓝[≠] ((n : ℂ) * Real.pi / T₁.edgeLen j)) (𝓝 0)) :
    (∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) ∧
      (∀ j : Fin m, T₁.angle j = T₂.angle j) := by
  let Q₂' : EdgePotentials T₂ := ⟨Q₁.pot, fun j ↦ hlen ▸ Q₁.memLp_pot j⟩
  have hpot' : ∀ j, Q₂'.pot j =ᵐ[volume.restrict (Ioc 0 (T₂.edgeLen j))] Q₂.pot j :=
    fun j ↦ hlen ▸ hpot j
  have heq : (fun z : ℂ ↦ charFuncKirchhoff T₁ Q₁ z - charFuncKirchhoff T₂ Q₂' z) =
      (fun z : ℂ ↦ charFuncKirchhoff T₁ Q₁ z - charFuncKirchhoff T₂ Q₂ z) := by
    ext z; rw [charFuncKirchhoff_congr_ae rfl (fun _ ↦ rfl) hpot' z]
  refine unique_extEdgeLen_and_angle_of_charFuncKirchhoff_eq T₁ T₂ hlen hinc Q₁ Q₂' rfl ?_
  intro j n hn; rw [heq]; exact hchar j n hn

/-- `a.e.` potential-equality variant of
`unique_extEdgeLen_and_angle_of_charFunc_eq_off_poles` reflecting `q_j ∈ L²(0, l_j)`. -/
theorem unique_extEdgeLen_and_angle_of_charFunc_eq_off_poles_ae {m : ℕ}
    (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : ∀ j, Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T₁.edgeLen j))] Q₂.pot j)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFunc T₁ Q₁ z = charFunc T₂ Q₂ z) :
    (∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) ∧
      (∀ j : Fin m, T₁.angle j = T₂.angle j) := by
  let Q₂' : EdgePotentials T₂ := ⟨Q₁.pot, fun j ↦ hlen ▸ Q₁.memLp_pot j⟩
  have hpot' : ∀ j, Q₂'.pot j =ᵐ[volume.restrict (Ioc 0 (T₂.edgeLen j))] Q₂.pot j :=
    fun j ↦ hlen ▸ hpot j
  refine unique_extEdgeLen_and_angle_of_charFunc_eq_off_poles T₁ T₂ hlen hinc Q₁ Q₂' rfl ?_
  intro z hz
  rw [hchar z hz]
  exact (charFunc_congr_ae rfl (fun _ ↦ rfl) hpot' _).symm

/-- `a.e.` potential-equality variant of
`unique_extEdgeLen_and_angle_of_charFuncAligned_eq_off_poles` reflecting `q_j ∈ L²(0, l_j)`. -/
theorem unique_extEdgeLen_and_angle_of_charFuncAligned_eq_off_poles_ae {m : ℕ}
    (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hpot : ∀ j, Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T₁.edgeLen j))] Q₂.pot j)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFuncAligned T₁ Q₁ z = charFuncAligned T₂ Q₂ z) :
    (∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j) ∧
      (∀ j : Fin m, T₁.angle j = T₂.angle j) := by
  let Q₂' : EdgePotentials T₂ := ⟨Q₁.pot, fun j ↦ hlen ▸ Q₁.memLp_pot j⟩
  have hpot' : ∀ j, Q₂'.pot j =ᵐ[volume.restrict (Ioc 0 (T₂.edgeLen j))] Q₂.pot j :=
    fun j ↦ hlen ▸ hpot j
  refine unique_extEdgeLen_and_angle_of_charFuncAligned_eq_off_poles T₁ T₂ hlen hinc
    Q₁ Q₂' rfl ?_
  intro z hz
  rw [hchar z hz]
  exact (charFuncAligned_congr_ae rfl (fun _ ↦ rfl) hpot' _).symm

/-! ### Algebraic Residue Extraction and `L²`-Smallness Lemmas (Theorem 3.4) -/

/-- Algebraic imaginary-part uniqueness from the quadratic residue relation Eq. (3.14)
(`Top_Star.tex:274-283`): for every `n : ℕ`, `(d_{n+1}).im = 0`. -/
theorem im_fourierSineCoeff_eq_of_residue_relation {L : ℝ}
    (q₁ q₂ : ℕ → ℂ)
    (hrel : ∀ n : ℕ,
      conj (q₁ (n + 1) - q₂ (n + 1)) +
        (-1 : ℂ) ^ (n + 1) * ((L : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
          ((‖q₁ (n + 1)‖ ^ 2 : ℝ) - (‖q₂ (n + 1)‖ ^ 2 : ℝ)) +
        (1 + (-1 : ℂ) ^ (n + 1)) * (q₁ (n + 1) - q₂ (n + 1)) = 0) :
    ∀ n : ℕ, (q₁ (n + 1)).im = (q₂ (n + 1)).im := by
  intro n
  have h := congrArg Complex.im (hrel n)
  let c : ℝ := (-1 : ℝ) ^ (n + 1) * (L / (((n + 1 : ℕ) : ℝ) * Real.pi))
  have hc_cast : (-1 : ℂ) ^ (n + 1) * ((L : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) = (c : ℂ) := by
    simp only [c]; push_cast; ring
  have h1_cast : (1 + (-1 : ℂ) ^ (n + 1)) = ((1 + (-1 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc_cast, h1_cast] at h
  simp only [Complex.add_im, Complex.zero_im, Complex.conj_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_self, add_zero] at h
  have hsign : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have him : (-1 : ℝ) ^ (n + 1) * ((q₁ (n + 1)).im - (q₂ (n + 1)).im) = 0 := by linarith
  exact sub_eq_zero.mp (mul_eq_zero.mp him |>.resolve_left hsign)

/-- Algebraic real-and-imaginary uniqueness from Eq. (3.14) under the non-resonance
condition `(2 + (-1)^{n+1}) + (-1)^{n+1} (L / ((n + 1)π)) Re(q₁_{n+1} + q₂_{n+1}) ≠ 0`. -/
theorem fourierSineCoeff_eq_of_residue_relation {L : ℝ} (hL : 0 < L)
    (q₁ q₂ : ℕ → ℂ)
    (hrel : ∀ n : ℕ,
      conj (q₁ (n + 1) - q₂ (n + 1)) +
        (-1 : ℂ) ^ (n + 1) * ((L : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
          ((‖q₁ (n + 1)‖ ^ 2 : ℝ) - (‖q₂ (n + 1)‖ ^ 2 : ℝ)) +
        (1 + (-1 : ℂ) ^ (n + 1)) * (q₁ (n + 1) - q₂ (n + 1)) = 0)
    (hnonres : ∀ n : ℕ,
      (2 + (-1 : ℝ) ^ (n + 1)) +
        (-1 : ℝ) ^ (n + 1) * (L / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
          (q₁ (n + 1) + q₂ (n + 1)).re ≠ 0) :
    ∀ n : ℕ, q₁ (n + 1) = q₂ (n + 1) := by
  have him_eq := im_fourierSineCoeff_eq_of_residue_relation q₁ q₂ hrel
  intro n
  have hre := congrArg Complex.re (hrel n)
  let c : ℝ := (-1 : ℝ) ^ (n + 1) * (L / (((n + 1 : ℕ) : ℝ) * Real.pi))
  have hc_cast : (-1 : ℂ) ^ (n + 1) * ((L : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) = (c : ℂ) := by
    simp only [c]; push_cast; ring
  have h1_cast : (1 + (-1 : ℂ) ^ (n + 1)) = ((1 + (-1 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc_cast, h1_cast] at hre
  simp only [Complex.add_re, Complex.zero_re, Complex.conj_re, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  have hnorm_diff : ‖q₁ (n + 1)‖ ^ 2 - ‖q₂ (n + 1)‖ ^ 2 =
      ((q₁ (n + 1)).re - (q₂ (n + 1)).re) * ((q₁ (n + 1)).re + (q₂ (n + 1)).re) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, him_eq n]
    ring
  rw [hnorm_diff] at hre
  have hfactor_L : L * (((q₁ (n + 1)).re - (q₂ (n + 1)).re) *
      ((2 + (-1 : ℝ) ^ (n + 1)) +
        (-1 : ℝ) ^ (n + 1) * (L / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
          (q₁ (n + 1) + q₂ (n + 1)).re)) = 0 := by
    simp only [c, Complex.add_re] at hre ⊢; linear_combination L * hre
  have hfactor := mul_eq_zero.mp hfactor_L |>.resolve_left hL.ne'
  exact Complex.ext (sub_eq_zero.mp (mul_eq_zero.mp hfactor |>.resolve_right (hnonres n)))
    (him_eq n)

/-- Sufficient `L²`-smallness condition ensuring the non-resonance condition of Theorem 3.4:
if `∫_0^L ‖f₁ x‖^2 dx < π^2 / (8 L)` and `∫_0^L ‖f₂ x‖^2 dx < π^2 / (8 L)`, then every
Fourier-sine mode satisfies `|Re(q₁_{n+1} + q₂_{n+1})| < π / L`, so `(2 + (-1)^{n+1}) + ... ≠ 0`. -/
theorem nonres_of_integral_norm_sq_lt {L : ℝ} (hL : 0 < L) {f₁ f₂ : ℝ → ℂ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioc 0 L)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioc 0 L)))
    (hsmall₁ : ∫ x in (0 : ℝ)..L, ‖f₁ x‖ ^ 2 < Real.pi ^ 2 / (8 * L))
    (hsmall₂ : ∫ x in (0 : ℝ)..L, ‖f₂ x‖ ^ 2 < Real.pi ^ 2 / (8 * L)) (n : ℕ) :
    (2 + (-1 : ℝ) ^ (n + 1)) +
      (-1 : ℝ) ^ (n + 1) * (L / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
        (fourierSineCoeff L f₁ (n + 1) + fourierSineCoeff L f₂ (n + 1)).re ≠ 0 := by
  have hb {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioc 0 L)))
      (hsmall : ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 < Real.pi ^ 2 / (8 * L)) :
      ‖fourierSineCoeff L f (n + 1)‖ < Real.pi / (2 * L) := by
    have h2L : 0 < 2 / L := by positivity
    have hlt : ‖fourierSineCoeff L f (n + 1)‖ ^ 2 < (Real.pi / (2 * L)) ^ 2 := by
      calc
        ‖fourierSineCoeff L f (n + 1)‖ ^ 2
          ≤ (2 / L) * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 := norm_fourierSineCoeff_sq_le hL hf n
        _ < (2 / L) * (Real.pi ^ 2 / (8 * L)) := mul_lt_mul_of_pos_left hsmall h2L
        _ = (Real.pi / (2 * L)) ^ 2 := by field_simp [hL.ne']; ring
    nlinarith [norm_nonneg (fourierSineCoeff L f (n + 1)),
      show (0 : ℝ) < Real.pi / (2 * L) by positivity]
  have hsum_re : |(fourierSineCoeff L f₁ (n + 1) + fourierSineCoeff L f₂ (n + 1)).re| <
      Real.pi / L := by
    calc
      |(fourierSineCoeff L f₁ (n + 1) + fourierSineCoeff L f₂ (n + 1)).re|
        ≤ ‖fourierSineCoeff L f₁ (n + 1) + fourierSineCoeff L f₂ (n + 1)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖fourierSineCoeff L f₁ (n + 1)‖ + ‖fourierSineCoeff L f₂ (n + 1)‖ := norm_add_le _ _
      _ < Real.pi / (2 * L) + Real.pi / (2 * L) := add_lt_add (hb hf₁ hsmall₁) (hb hf₂ hsmall₂)
      _ = Real.pi / L := by ring
  have h1_le_n1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hcoeff_nonneg : 0 ≤ L / (((n + 1 : ℕ) : ℝ) * Real.pi) := by positivity
  have hcoeff_le : L / (((n + 1 : ℕ) : ℝ) * Real.pi) ≤ L / Real.pi := by
    gcongr; nlinarith [Real.pi_pos]
  have hprod_lt : |(L / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
      (fourierSineCoeff L f₁ (n + 1) + fourierSineCoeff L f₂ (n + 1)).re| < 1 := by
    rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
    calc
      (L / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
          |(fourierSineCoeff L f₁ (n + 1) + fourierSineCoeff L f₂ (n + 1)).re|
        ≤ (L / Real.pi) * |(fourierSineCoeff L f₁ (n + 1) + fourierSineCoeff L f₂ (n + 1)).re| := by
          gcongr
      _ < (L / Real.pi) * (Real.pi / L) :=
          mul_lt_mul_of_pos_left hsum_re (div_pos hL Real.pi_pos)
      _ = 1 := by field_simp [hL.ne', Real.pi_pos.ne']
  have hterm_lt : |(-1 : ℝ) ^ (n + 1) * (L / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
      (fourierSineCoeff L f₁ (n + 1) + fourierSineCoeff L f₂ (n + 1)).re| < 1 := by
    rw [mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hprod_lt
  have hlead_ge : (1 : ℝ) ≤ 2 + (-1 : ℝ) ^ (n + 1) := by
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, pow_mul]; norm_num
    · rw [hk, pow_add, pow_mul]; norm_num
  have hlt1 := (abs_lt.mp hterm_lt).1
  linarith

/-- Completeness corollary for imaginary parts: if `(q₁_{n+1}).im = (q₂_{n+1}).im` for all `n`,
then `(f₁ x).im = (f₂ x).im` a.e. on `(0, L]`. -/
theorem im_ae_eq_of_im_fourierSineCoeff_eq {L : ℝ} (hL : 0 < L) {f₁ f₂ : ℝ → ℂ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioc 0 L)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioc 0 L)))
    (him : ∀ n : ℕ, (fourierSineCoeff L f₁ (n + 1)).im = (fourierSineCoeff L f₂ (n + 1)).im) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 L)), (f₁ x).im = (f₂ x).im := by
  let g : ℝ → ℂ := fun x ↦ (((f₁ x).im - (f₂ x).im : ℝ) : ℂ)
  have hg_mem : MemLp g 2 (volume.restrict (Ioc 0 L)) := by
    have hsub := hf₁.sub hf₂
    refine hsub.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Complex.continuous_im.comp_aestronglyMeasurable hsub.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [g, Pi.sub_apply, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_im]
    exact Complex.abs_im_le_norm (f₁ x - f₂ x)
  have hcoeff_zero : ∀ n : ℕ, fourierSineCoeff L g (n + 1) = 0 := by
    intro n
    let s : ℝ → ℝ := fun x ↦ Real.sin ((((n + 1 : ℕ) : ℝ) * Real.pi / L) * (L - x))
    have harg_real : ∀ x : ℝ,
        Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x)) = ((s x : ℝ) : ℂ) := by
      intro x; simp only [s]; push_cast; rfl
    simp only [fourierSineCoeff_def, g]
    simp_rw [harg_real, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
    have hint_im (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
        (∫ x in (0 : ℝ)..L, f x * ((s x : ℝ) : ℂ)).im = ∫ x in (0 : ℝ)..L, (f x).im * s x := by
      have hint : IntervalIntegrable (fun x : ℝ ↦ f x * ((s x : ℝ) : ℂ)) volume 0 L :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr
          (hf.integrable one_le_two)).mul_continuousOn
            (by fun_prop : Continuous fun x : ℝ ↦ ((s x : ℝ) : ℂ)).continuousOn
      have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint
      have hpt : (fun x : ℝ ↦ Complex.imCLM (f x * ((s x : ℝ) : ℂ))) =
          (fun x : ℝ ↦ (f x).im * s x) := by ext x; simp
      rw [hpt] at hcomm; exact hcomm.symm
    have hint_real (f : ℝ → ℂ) (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
        IntervalIntegrable (fun x : ℝ ↦ (f x).im * s x) volume 0 L :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr
        (Complex.imCLM.integrable_comp (hf.integrable one_le_two))).mul_continuousOn
          (by fun_prop : Continuous s).continuousOn
    have hc1 := congrArg Complex.im (fourierSineCoeff_def L f₁ (n + 1))
    have hc2 := congrArg Complex.im (fourierSineCoeff_def L f₂ (n + 1))
    have h2L_cast : (2 / (L : ℂ)) = ((2 / L : ℝ) : ℂ) := by push_cast; rfl
    rw [h2L_cast] at hc1 hc2
    simp_rw [harg_real] at hc1 hc2
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hc1 hc2
    rw [hint_im f₁ hf₁] at hc1
    rw [hint_im f₂ hf₂] at hc2
    have heq1 : ∫ x in (0 : ℝ)..L, (f₁ x).im * s x = ∫ x in (0 : ℝ)..L, (f₂ x).im * s x :=
      mul_left_cancel₀ (by positivity : (2 / L) ≠ 0) (by rw [← hc1, ← hc2, him n])
    have hsub_fn : (fun x : ℝ ↦ ((f₁ x).im - (f₂ x).im) * s x) =
        (fun x : ℝ ↦ (f₁ x).im * s x - (f₂ x).im * s x) := by ext x; ring
    rw [hsub_fn, intervalIntegral.integral_sub (hint_real f₁ hf₁) (hint_real f₂ hf₂),
      heq1, sub_self, Complex.ofReal_zero, mul_zero]
  have hae := ae_eq_zero_of_fourierSineCoeff_eq_zero hL hg_mem hcoeff_zero
  filter_upwards [hae] with x hx
  simp only [g, Pi.zero_apply, Complex.ofReal_eq_zero, sub_eq_zero] at hx
  exact hx

/-- **Theorem 3.4 (Imaginary-part uniqueness)** (source label `T3.3`, `Top_Star.tex:252-283`):
Given the quadratic Fourier-coefficient residue relation Eq. (3.14) on edge `j`, the
imaginary parts of the two potentials `q_j^1` and `q_j^2` agree almost everywhere on
`(0, l_j]`. -/
theorem im_potential_ae_eq_of_residue_relation {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (j : Fin m)
    (hrel : ∀ n : ℕ,
      conj (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
            fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) +
        (-1 : ℂ) ^ (n + 1) * ((T.edgeLen j : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
          ((‖fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1)‖ ^ 2 : ℝ) -
           (‖fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)‖ ^ 2 : ℝ)) +
        (1 + (-1 : ℂ) ^ (n + 1)) *
          (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
           fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) = 0) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 (T.edgeLen j))), (Q₁.pot j x).im = (Q₂.pot j x).im :=
  im_ae_eq_of_im_fourierSineCoeff_eq (T.edgeLen_pos j) (Q₁.memLp_pot j) (Q₂.memLp_pot j)
    (im_fourierSineCoeff_eq_of_residue_relation
      (fourierSineCoeff (T.edgeLen j) (Q₁.pot j))
      (fourierSineCoeff (T.edgeLen j) (Q₂.pot j)) hrel)

/-- **Theorem 3.4 (Full potential uniqueness under non-resonance)**:
If the quadratic Fourier-coefficient residue system Eq. (3.14) holds on edge `j` and the
non-resonance condition `(2 + (-1)^{n+1}) + (-1)^{n+1} (l_j / ((n + 1)π)) Re(q₁_{j,n+1} +
q₂_{j,n+1}) ≠ 0` holds for every `n : ℕ`, then `q_j^1 = q_j^2` almost everywhere on `(0, l_j]`. -/
theorem potential_ae_eq_of_residue_relation {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (j : Fin m)
    (hrel : ∀ n : ℕ,
      conj (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
            fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) +
        (-1 : ℂ) ^ (n + 1) * ((T.edgeLen j : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
          ((‖fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1)‖ ^ 2 : ℝ) -
           (‖fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)‖ ^ 2 : ℝ)) +
        (1 + (-1 : ℂ) ^ (n + 1)) *
          (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
           fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) = 0)
    (hnonres : ∀ n : ℕ,
      (2 + (-1 : ℝ) ^ (n + 1)) +
        (-1 : ℝ) ^ (n + 1) * (T.edgeLen j / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
          (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) +
           fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)).re ≠ 0) :
    Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T.edgeLen j))] Q₂.pot j := by
  have hcoeff := fourierSineCoeff_eq_of_residue_relation (T.edgeLen_pos j)
    (fourierSineCoeff (T.edgeLen j) (Q₁.pot j))
    (fourierSineCoeff (T.edgeLen j) (Q₂.pot j)) hrel hnonres
  have hzero : ∀ n : ℕ,
      fourierSineCoeff (T.edgeLen j) (fun x ↦ Q₁.pot j x - Q₂.pot j x) (n + 1) = 0 := by
    intro n
    simp only [fourierSineCoeff_def, sub_mul]
    have hint (Q : EdgePotentials T) : IntervalIntegrable
        (fun x : ℝ ↦ Q.pot j x *
          Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) * (T.edgeLen j - x)))
        volume 0 (T.edgeLen j) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (T.edgeLen_pos j).le).mpr
        ((Q.memLp_pot j).integrable one_le_two)).mul_continuousOn
          (by fun_prop : Continuous fun x : ℝ ↦
            Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) *
              (T.edgeLen j - x))).continuousOn
    rw [intervalIntegral.integral_sub (hint Q₁) (hint Q₂), mul_sub,
      ← fourierSineCoeff_def, ← fourierSineCoeff_def, hcoeff n, sub_self]
  have hae := ae_eq_zero_of_fourierSineCoeff_eq_zero (T.edgeLen_pos j)
    ((Q₁.memLp_pot j).sub (Q₂.memLp_pot j)) hzero
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

/-- **Theorem 3.4 (`L²`-smallness uniqueness corollary)**:
When both potentials satisfy `∫_0^{l_j} ‖q_j^σ(x)‖^2 dx < π^2 / (8 l_j)`, the quadratic residue
relation Eq. (3.14) uniquely determines `q_j^1 = q_j^2` almost everywhere on `(0, l_j]`. -/
theorem potential_ae_eq_of_residue_relation_of_L2_small {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (j : Fin m)
    (hrel : ∀ n : ℕ,
      conj (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
            fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) +
        (-1 : ℂ) ^ (n + 1) * ((T.edgeLen j : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
          ((‖fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1)‖ ^ 2 : ℝ) -
           (‖fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)‖ ^ 2 : ℝ)) +
        (1 + (-1 : ℂ) ^ (n + 1)) *
          (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
           fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) = 0)
    (hsmall₁ : ∫ x in (0 : ℝ)..T.edgeLen j, ‖Q₁.pot j x‖ ^ 2 < Real.pi ^ 2 / (8 * T.edgeLen j))
    (hsmall₂ : ∫ x in (0 : ℝ)..T.edgeLen j, ‖Q₂.pot j x‖ ^ 2 < Real.pi ^ 2 / (8 * T.edgeLen j)) :
    Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T.edgeLen j))] Q₂.pot j :=
  potential_ae_eq_of_residue_relation T Q₁ Q₂ j hrel
    (nonres_of_integral_norm_sq_lt (T.edgeLen_pos j) (Q₁.memLp_pot j) (Q₂.memLp_pot j)
      hsmall₁ hsmall₂)

end

end Papers.arxiv_2506_22322
