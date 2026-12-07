module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, "Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket", arXiv:2508.14436 (v2), https://arxiv.org/abs/2508.14436.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2508_14436.FractalInterpolation

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Oscillation Spaces on the Sierpiński Gasket

This module formalizes the level-$n$ cell oscillations $R_g[L_w(SG)]$, total oscillations $R(n, g)$,
and the oscillation Banach spaces $\mathcal{C}^\beta(SG)$ on the Sierpiński gasket, together with
their infinite dimensionality for $0 < \beta < \log 3 / \log 2$ and one-dimensionality at the upper
endpoint $\beta = \log 3 / \log 2$, from Section 3.1 of Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, *Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket* (`arXiv:2508.14436v2`).

## Main declarations

- **Cell oscillation, total oscillation, and weights**:
  `Papers.arxiv_2508_14436.sgCellOsc`, `Papers.arxiv_2508_14436.sgTotalOsc`,
  `Papers.arxiv_2508_14436.sgOscExponent`, `Papers.arxiv_2508_14436.sgOscWeight`,
  `Papers.arxiv_2508_14436.three_pow_div_sgOscWeight`.
- **Oscillation Banach space $\mathcal{C}^\beta(SG)$**:
  `Papers.arxiv_2508_14436.OscillationSpace`, `Papers.arxiv_2508_14436.sgOscSeminorm`,
  `Papers.arxiv_2508_14436.norm_oscillationSpace_eq`,
  `Papers.arxiv_2508_14436.oscBasisKernel1`,
  `Papers.arxiv_2508_14436.not_finiteDimensional_oscillationSpace`,
  `Papers.arxiv_2508_14436.eq_constOscillationSpace_of_log_three_div_log_two`,
  `Papers.arxiv_2508_14436.oscillationSpaceEndpointLinearIsometryEquiv`,
  `Papers.arxiv_2508_14436.finiteDimensional_oscillationSpace_log_three_div_log_two`,
  `Papers.arxiv_2508_14436.finrank_oscillationSpace_log_three_div_log_two`.

## Source correspondence

- Cell oscillation $R_g[L_w(SG)]$, total oscillation $R(n, g)$, and the oscillation Banach space
  $\mathcal{C}^\beta(SG)$ (`main2.tex`, Section 3.1,
  lines 187–250 and 413, `arXiv:2508.14436v2`): `sgCellOsc`, `sgTotalOsc`, `sgOscExponent`,
  `sgOscWeight`, `OscillationSpace`, `sgOscSeminorm`, `not_finiteDimensional_oscillationSpace`,
  `eq_constOscillationSpace_of_log_three_div_log_two`,
  `oscillationSpaceEndpointLinearIsometryEquiv`,
  `finiteDimensional_oscillationSpace_log_three_div_log_two`,
  `finrank_oscillationSpace_log_three_div_log_two`.

## Formalization Notes

See `README.md#formalization-notes` (`main2.tex:198,290,413`: at the upper endpoint
$\beta = \log 3 / \log 2$, $\mathcal{C}^{\log 3 / \log 2}(SG)$ is the $1$-dimensional space of
constant functions rather than infinite-dimensional).
-/

@[expose] public section

namespace Papers.arxiv_2508_14436

open Dynamics Set TopologicalSpace

section CellAndTotalOscillation

/-- Cell oscillation $R_g[L_w(SG)] = \sup_{x_1, x_2 \in SG} |g(L_w(x_1)) - g(L_w(x_2))|$ of a
continuous function $g \in C(SG, \mathbb{R})$ on the level-$n$ cell $L_w(SG)$. -/
noncomputable def sgCellOsc {n : ℕ} (g : C(sierpinskiGasket, ℝ)) (w : Fin n → Fin 3) : ℝ :=
  sSup (Set.range fun p : sierpinskiGasket × sierpinskiGasket ↦
    |g (sgSubMap w p.1) - g (sgSubMap w p.2)|)

private lemma bddAbove_sgCellOsc_range {n : ℕ} (g : C(sierpinskiGasket, ℝ)) (w : Fin n → Fin 3) :
    BddAbove (Set.range fun p : sierpinskiGasket × sierpinskiGasket ↦
      |g (sgSubMap w p.1) - g (sgSubMap w p.2)|) :=
  (isCompact_range (((g.continuous.comp ((sgSubMap w).continuous.comp continuous_fst)).sub
    (g.continuous.comp ((sgSubMap w).continuous.comp continuous_snd))).abs)).bddAbove

/-- Every cell oscillation $R_g[L_w(SG)]$ is nonnegative. -/
theorem sgCellOsc_nonneg {n : ℕ} (g : C(sierpinskiGasket, ℝ)) (w : Fin n → Fin 3) :
    0 ≤ sgCellOsc g w := by
  let x₀ : sierpinskiGasket := sgVertexPt 0
  have h0 : |g (sgSubMap w x₀) - g (sgSubMap w x₀)| = 0 := by simp
  exact h0 ▸ le_csSup (bddAbove_sgCellOsc_range g w) ⟨(x₀, x₀), rfl⟩

/-- Pointwise oscillation bound $|g(L_w(x)) - g(L_w(y))| \le R_g[L_w(SG)]$ for $x, y \in SG$. -/
theorem abs_sub_le_sgCellOsc {n : ℕ} (g : C(sierpinskiGasket, ℝ)) (w : Fin n → Fin 3)
    (x y : sierpinskiGasket) : |g (sgSubMap w x) - g (sgSubMap w y)| ≤ sgCellOsc g w :=
  le_csSup (bddAbove_sgCellOsc_range g w) ⟨(x, y), rfl⟩

/-- Characterization of upper bounds on `sgCellOsc g w`. -/
theorem sgCellOsc_le_iff {n : ℕ} {g : C(sierpinskiGasket, ℝ)} {w : Fin n → Fin 3} {C : ℝ} :
    sgCellOsc g w ≤ C ↔ ∀ x y : sierpinskiGasket, |g (sgSubMap w x) - g (sgSubMap w y)| ≤ C := by
  refine ⟨fun h x y ↦ (abs_sub_le_sgCellOsc g w x y).trans h, fun h ↦ ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact h x y

@[simp, grind =] lemma sgCellOsc_zero (n : ℕ) (w : Fin n → Fin 3) :
    sgCellOsc (0 : C(sierpinskiGasket, ℝ)) w = 0 :=
  le_antisymm (sgCellOsc_le_iff.mpr fun _ _ ↦ by simp) (sgCellOsc_nonneg _ w)

/-- Triangle inequality $R_{g_1 + g_2}[L_w(SG)] \le R_{g_1}[L_w(SG)] + R_{g_2}[L_w(SG)]$. -/
theorem sgCellOsc_add_le {n : ℕ} (g₁ g₂ : C(sierpinskiGasket, ℝ)) (w : Fin n → Fin 3) :
    sgCellOsc (g₁ + g₂) w ≤ sgCellOsc g₁ w + sgCellOsc g₂ w := by
  refine sgCellOsc_le_iff.mpr fun x y ↦ ?_
  simp only [ContinuousMap.add_apply]
  have heq : g₁ (sgSubMap w x) + g₂ (sgSubMap w x) - (g₁ (sgSubMap w y) + g₂ (sgSubMap w y)) =
      (g₁ (sgSubMap w x) - g₁ (sgSubMap w y)) + (g₂ (sgSubMap w x) - g₂ (sgSubMap w y)) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_sub_le_sgCellOsc g₁ w x y) (abs_sub_le_sgCellOsc g₂ w x y))

/-- Absolute scalar homogeneity $R_{c g}[L_w(SG)] = |c|\, R_g[L_w(SG)]$. -/
theorem sgCellOsc_smul {n : ℕ} (c : ℝ) (g : C(sierpinskiGasket, ℝ)) (w : Fin n → Fin 3) :
    sgCellOsc (c • g) w = |c| * sgCellOsc g w := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · refine sgCellOsc_le_iff.mpr fun x y ↦ ?_
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_sgCellOsc g w x y) (abs_nonneg c)
    · rw [← le_div_iff₀' hc_pos]
      refine sgCellOsc_le_iff.mpr fun x y ↦ ?_
      rw [le_div_iff₀' hc_pos]
      have h := abs_sub_le_sgCellOsc (c • g) w x y
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul] at h
      exact h

@[simp, grind =] theorem sgCellOsc_neg {n : ℕ} (g : C(sierpinskiGasket, ℝ)) (w : Fin n → Fin 3) :
    sgCellOsc (-g) w = sgCellOsc g w := by
  simpa using sgCellOsc_smul (-1 : ℝ) g w

/-- Uniform bound $R_g[L_w(SG)] \le 2 \|g\|_\infty$. -/
theorem sgCellOsc_le_two_mul_norm {n : ℕ} (g : C(sierpinskiGasket, ℝ)) (w : Fin n → Fin 3) :
    sgCellOsc g w ≤ 2 * ‖g‖ := by
  refine sgCellOsc_le_iff.mpr fun x y ↦ ?_
  have hx : |g (sgSubMap w x)| ≤ ‖g‖ := Real.norm_eq_abs _ ▸ g.norm_coe_le_norm (sgSubMap w x)
  have hy : |g (sgSubMap w y)| ≤ ‖g‖ := Real.norm_eq_abs _ ▸ g.norm_coe_le_norm (sgSubMap w y)
  linarith [abs_sub (g (sgSubMap w x)) (g (sgSubMap w y))]

/-- Leibniz oscillation bound $R_{g_1 g_2}[L_w(SG)] \le \|g_1\|_\infty R_{g_2}[L_w(SG)] +
\|g_2\|_\infty R_{g_1}[L_w(SG)]$. -/
theorem sgCellOsc_mul_le {n : ℕ} (g₁ g₂ : C(sierpinskiGasket, ℝ)) (w : Fin n → Fin 3) :
    sgCellOsc (g₁ * g₂) w ≤ ‖g₁‖ * sgCellOsc g₂ w + ‖g₂‖ * sgCellOsc g₁ w := by
  refine sgCellOsc_le_iff.mpr fun x y ↦ ?_
  simp only [ContinuousMap.mul_apply]
  have hid : g₁ (sgSubMap w x) * g₂ (sgSubMap w x) - g₁ (sgSubMap w y) * g₂ (sgSubMap w y) =
      g₁ (sgSubMap w x) * (g₂ (sgSubMap w x) - g₂ (sgSubMap w y)) +
        g₂ (sgSubMap w y) * (g₁ (sgSubMap w x) - g₁ (sgSubMap w y)) := by ring
  rw [hid]
  have hx₁ : |g₁ (sgSubMap w x)| ≤ ‖g₁‖ := Real.norm_eq_abs _ ▸ g₁.norm_coe_le_norm (sgSubMap w x)
  have hy₂ : |g₂ (sgSubMap w y)| ≤ ‖g₂‖ := Real.norm_eq_abs _ ▸ g₂.norm_coe_le_norm (sgSubMap w y)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul hx₁ (abs_sub_le_sgCellOsc g₂ w x y) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul hy₂ (abs_sub_le_sgCellOsc g₁ w x y) (abs_nonneg _) (norm_nonneg _))

private lemma list_ofFn_fin_append {N m : ℕ} (w : Fin N → Fin 3) (τ : Fin m → Fin 3) :
    List.ofFn (Fin.append w τ) = List.ofFn w ++ List.ofFn τ := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with hlt <;> simp [Fin.append, Fin.addCases, hlt]

private lemma sgSubMap_append {N m : ℕ} (w : Fin N → Fin 3) (τ : Fin m → Fin 3)
    (x : sierpinskiGasket) :
    sgSubMap (Fin.append w τ) x = sgSubMap w (sgSubMap τ x) := by
  ext1
  simp only [coe_sgSubMap_apply, sgTupleMap_def, list_ofFn_fin_append, wordMap_append,
    Function.comp_apply]

/-- Cell oscillation on a concatenated word $w \tau$ equals the cell oscillation of $g \circ L_w$
on $\tau$. -/
theorem sgCellOsc_append {N m : ℕ} (g : C(sierpinskiGasket, ℝ)) (w : Fin N → Fin 3)
    (τ : Fin m → Fin 3) :
    sgCellOsc g (Fin.append w τ) = sgCellOsc (g.comp (sgSubMap w)) τ := by
  simp only [sgCellOsc, sgSubMap_append, ContinuousMap.comp_apply]

/-- Total oscillation $R(n, g) = \sum_{w \in (\mathrm{Fin}\,3)^n} R_g[L_w(SG)]$ of order $n$. -/
noncomputable def sgTotalOsc (n : ℕ) (g : C(sierpinskiGasket, ℝ)) : ℝ :=
  ∑ w : Fin n → Fin 3, sgCellOsc g w

lemma sgTotalOsc_def (n : ℕ) (g : C(sierpinskiGasket, ℝ)) :
    sgTotalOsc n g = ∑ w : Fin n → Fin 3, sgCellOsc g w := rfl

theorem sgTotalOsc_nonneg (n : ℕ) (g : C(sierpinskiGasket, ℝ)) : 0 ≤ sgTotalOsc n g :=
  Finset.sum_nonneg fun w _ ↦ sgCellOsc_nonneg g w

@[simp, grind =] lemma sgTotalOsc_zero_fn (n : ℕ) :
    sgTotalOsc n (0 : C(sierpinskiGasket, ℝ)) = 0 := by simp [sgTotalOsc]

theorem sgTotalOsc_add_le (n : ℕ) (g₁ g₂ : C(sierpinskiGasket, ℝ)) :
    sgTotalOsc n (g₁ + g₂) ≤ sgTotalOsc n g₁ + sgTotalOsc n g₂ := by
  simp only [sgTotalOsc, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w _ ↦ sgCellOsc_add_le g₁ g₂ w

theorem sgTotalOsc_smul (n : ℕ) (c : ℝ) (g : C(sierpinskiGasket, ℝ)) :
    sgTotalOsc n (c • g) = |c| * sgTotalOsc n g := by
  simp only [sgTotalOsc, sgCellOsc_smul, Finset.mul_sum]

@[simp, grind =] theorem sgTotalOsc_neg (n : ℕ) (g : C(sierpinskiGasket, ℝ)) :
    sgTotalOsc n (-g) = sgTotalOsc n g := by simp only [sgTotalOsc, sgCellOsc_neg]

theorem sgTotalOsc_sub_le (n : ℕ) (g₁ g₂ : C(sierpinskiGasket, ℝ)) :
    sgTotalOsc n (g₁ - g₂) ≤ sgTotalOsc n g₁ + sgTotalOsc n g₂ := by
  rw [sub_eq_add_neg, ← sgTotalOsc_neg n g₂]
  exact sgTotalOsc_add_le n g₁ (-g₂)

@[simp, grind =] lemma sgTotalOsc_add_const (n : ℕ) (g : C(sierpinskiGasket, ℝ)) (c : ℝ) :
    sgTotalOsc n (g + ContinuousMap.const sierpinskiGasket c) = sgTotalOsc n g := by
  simp [sgTotalOsc, sgCellOsc]

theorem sgTotalOsc_le_two_mul_three_pow_mul_norm (n : ℕ) (g : C(sierpinskiGasket, ℝ)) :
    sgTotalOsc n g ≤ 2 * (3 : ℝ) ^ n * ‖g‖ := by
  calc ∑ _w : Fin n → Fin 3, sgCellOsc g _
      ≤ ∑ _w : Fin n → Fin 3, (2 * ‖g‖) :=
        Finset.sum_le_sum fun w _ ↦ sgCellOsc_le_two_mul_norm g w
    _ = 2 * (3 : ℝ) ^ n * ‖g‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

private def finWordConcatEquiv (N m : ℕ) :
    (Fin N → Fin 3) × (Fin m → Fin 3) ≃ (Fin (N + m) → Fin 3) where
  toFun p := Fin.append p.1 p.2
  invFun σ := (fun i ↦ σ (Fin.castAdd m i), fun j ↦ σ (Fin.natAdd N j))
  left_inv p := by ext i <;> simp
  right_inv σ := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Level-splitting identity $R(N + m, g) = \sum_{w \in (\mathrm{Fin}\,3)^N} R(m, g \circ L_w)$. -/
theorem sgTotalOsc_add (N m : ℕ) (g : C(sierpinskiGasket, ℝ)) :
    sgTotalOsc (N + m) g = ∑ w : Fin N → Fin 3, sgTotalOsc m (g.comp (sgSubMap w)) := by
  rw [sgTotalOsc, ← Equiv.sum_comp (finWordConcatEquiv N m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [finWordConcatEquiv, Equiv.coe_fn_mk, sgCellOsc_append, sgTotalOsc]

/-- Oscillation scaling exponent $\frac{\log 3}{\log 2} - \beta$. -/
noncomputable def sgOscExponent (β : ℝ) : ℝ := Real.log 3 / Real.log 2 - β

/-- Dyadic oscillation weight $2^{n(\log 3 / \log 2 - \beta)}$ at level $n$. -/
noncomputable def sgOscWeight (β : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) * sgOscExponent β)

theorem sgOscWeight_pos (β : ℝ) (n : ℕ) : 0 < sgOscWeight β n :=
  Real.rpow_pos_of_pos (by norm_num) _

@[simp, grind =] lemma sgOscWeight_zero (β : ℝ) : sgOscWeight β 0 = 1 := by simp [sgOscWeight]

theorem sgOscWeight_add (β : ℝ) (m n : ℕ) :
    sgOscWeight β (m + n) = sgOscWeight β m * sgOscWeight β n := by
  simp only [sgOscWeight, Nat.cast_add, add_mul, Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]

private lemma two_rpow_log_three_div_log_two : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog2, Real.exp_log (by norm_num)]

/-- Exact scaling identity $\frac{3^N}{2^{N(\log 3 / \log 2 - \beta)}} = 2^{N\beta}$. -/
theorem three_pow_div_sgOscWeight (β : ℝ) (N : ℕ) :
    (3 : ℝ) ^ N / sgOscWeight β N = (2 : ℝ) ^ ((N : ℝ) * β) := by
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h3_eq : (3 : ℝ) = (2 : ℝ) ^ (Real.log 3 / Real.log 2) := two_rpow_log_three_div_log_two.symm
  have h3_pow : (3 : ℝ) ^ N = (2 : ℝ) ^ ((N : ℝ) * (Real.log 3 / Real.log 2)) := by
    conv_lhs => rw [← Real.rpow_natCast (3 : ℝ) N, h3_eq, ← Real.rpow_mul h2_pos.le, mul_comm]
  rw [h3_pow, sgOscWeight, sgOscExponent, ← Real.rpow_sub h2_pos]
  congr 1; ring

end CellAndTotalOscillation

section OscillationBanachSpace

/-- The oscillation Banach space $\mathcal{C}^\beta(SG)$ of continuous functions on $SG$ with
finite oscillation seminorm $\sup_{n \in \mathbb{N}} R(n, g) / 2^{n(\log 3 / \log 2 - \beta)}$. -/
@[ext]
structure OscillationSpace (β : ℝ) where
  /-- Underlying continuous real-valued function on the Sierpiński gasket. -/
  toContinuousMap : C(sierpinskiGasket, ℝ)
  /-- Boundedness of the normalized level-$n$ total oscillations. -/
  bddAbove_osc :
    BddAbove (Set.range fun n : ℕ ↦ sgTotalOsc n toContinuousMap / sgOscWeight β n)

instance (β : ℝ) : CoeOut (OscillationSpace β) C(sierpinskiGasket, ℝ) :=
  ⟨OscillationSpace.toContinuousMap⟩

/-- Oscillation seminorm $\sup_{n \in \mathbb{N}} \frac{R(n, g)}{2^{n(\log 3 / \log 2 - \beta)}}$
on $\mathcal{C}^\beta(SG)$. -/
noncomputable def sgOscSeminorm {β : ℝ} (g : OscillationSpace β) : ℝ :=
  sSup (Set.range fun n : ℕ ↦ sgTotalOsc n g.toContinuousMap / sgOscWeight β n)

theorem sgOscSeminorm_nonneg {β : ℝ} (g : OscillationSpace β) : 0 ≤ sgOscSeminorm g :=
  (div_nonneg (sgTotalOsc_nonneg 0 g.toContinuousMap) (sgOscWeight_pos β 0).le).trans
    (le_csSup g.bddAbove_osc ⟨0, rfl⟩)

theorem div_sgOscWeight_le_sgOscSeminorm {β : ℝ} (g : OscillationSpace β) (n : ℕ) :
    sgTotalOsc n g.toContinuousMap / sgOscWeight β n ≤ sgOscSeminorm g :=
  le_csSup g.bddAbove_osc ⟨n, rfl⟩

theorem sgOscSeminorm_le_iff {β : ℝ} {g : OscillationSpace β} {C : ℝ} :
    sgOscSeminorm g ≤ C ↔ ∀ n : ℕ, sgTotalOsc n g.toContinuousMap / sgOscWeight β n ≤ C := by
  refine ⟨fun h n ↦ (div_sgOscWeight_le_sgOscSeminorm g n).trans h, fun h ↦ ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  exact h n

noncomputable instance (β : ℝ) : Zero (OscillationSpace β) where
  zero := ⟨0, ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩⟩

noncomputable instance (β : ℝ) : Add (OscillationSpace β) where
  add g₁ g₂ := ⟨g₁.toContinuousMap + g₂.toContinuousMap, by
    refine ⟨sgOscSeminorm g₁ + sgOscSeminorm g₂, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc sgTotalOsc n (g₁.toContinuousMap + g₂.toContinuousMap) / sgOscWeight β n
        ≤ (sgTotalOsc n g₁.toContinuousMap + sgTotalOsc n g₂.toContinuousMap) / sgOscWeight β n :=
          div_le_div_of_nonneg_right (sgTotalOsc_add_le n _ _) (sgOscWeight_pos β n).le
      _ = sgTotalOsc n g₁.toContinuousMap / sgOscWeight β n +
            sgTotalOsc n g₂.toContinuousMap / sgOscWeight β n := add_div _ _ _
      _ ≤ sgOscSeminorm g₁ + sgOscSeminorm g₂ :=
          add_le_add (div_sgOscWeight_le_sgOscSeminorm g₁ n)
            (div_sgOscWeight_le_sgOscSeminorm g₂ n)⟩

noncomputable instance (β : ℝ) : Neg (OscillationSpace β) where
  neg g := ⟨-g.toContinuousMap, by simpa only [sgTotalOsc_neg] using g.bddAbove_osc⟩

noncomputable instance (β : ℝ) : Sub (OscillationSpace β) where
  sub g₁ g₂ := ⟨g₁.toContinuousMap - g₂.toContinuousMap, by
    have hb := (g₁ + -g₂).bddAbove_osc
    have heq : (g₁ + -g₂).toContinuousMap = g₁.toContinuousMap - g₂.toContinuousMap :=
      (sub_eq_add_neg _ _).symm
    rwa [heq] at hb⟩

noncomputable instance (β : ℝ) : SMul ℕ (OscillationSpace β) where
  smul n g := ⟨n • g.toContinuousMap, by
    refine ⟨(n : ℝ) * sgOscSeminorm g, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    rw [← Nat.cast_smul_eq_nsmul ℝ n g.toContinuousMap, sgTotalOsc_smul,
      Nat.abs_cast, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_sgOscWeight_le_sgOscSeminorm g m) (Nat.cast_nonneg n)⟩

noncomputable instance (β : ℝ) : SMul ℤ (OscillationSpace β) where
  smul z g := ⟨z • g.toContinuousMap, by
    refine ⟨|(z : ℝ)| * sgOscSeminorm g, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    rw [← Int.cast_smul_eq_zsmul ℝ z g.toContinuousMap, sgTotalOsc_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_sgOscWeight_le_sgOscSeminorm g m) (abs_nonneg _)⟩

noncomputable instance (β : ℝ) : SMul ℝ (OscillationSpace β) where
  smul c g := ⟨c • g.toContinuousMap, by
    refine ⟨|c| * sgOscSeminorm g, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [sgTotalOsc_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_sgOscWeight_le_sgOscSeminorm g n) (abs_nonneg c)⟩

@[simp, grind =] lemma toContinuousMap_zero {β : ℝ} :
    (0 : OscillationSpace β).toContinuousMap = 0 := rfl
@[simp, grind =] lemma toContinuousMap_add {β : ℝ} (g₁ g₂ : OscillationSpace β) :
    (g₁ + g₂).toContinuousMap = g₁.toContinuousMap + g₂.toContinuousMap := rfl
@[simp, grind =] lemma toContinuousMap_neg {β : ℝ} (g : OscillationSpace β) :
    (-g).toContinuousMap = -g.toContinuousMap := rfl
@[simp, grind =] lemma toContinuousMap_sub {β : ℝ} (g₁ g₂ : OscillationSpace β) :
    (g₁ - g₂).toContinuousMap = g₁.toContinuousMap - g₂.toContinuousMap := rfl
@[simp, grind =] lemma toContinuousMap_smul {β : ℝ} (c : ℝ) (g : OscillationSpace β) :
    (c • g).toContinuousMap = c • g.toContinuousMap := rfl

@[simp, grind =] theorem sgOscSeminorm_zero (β : ℝ) :
    sgOscSeminorm (0 : OscillationSpace β) = 0 :=
  le_antisymm (sgOscSeminorm_le_iff.mpr fun n ↦ by simp) (sgOscSeminorm_nonneg _)

theorem sgOscSeminorm_add_le {β : ℝ} (g₁ g₂ : OscillationSpace β) :
    sgOscSeminorm (g₁ + g₂) ≤ sgOscSeminorm g₁ + sgOscSeminorm g₂ := by
  refine sgOscSeminorm_le_iff.mpr fun n ↦ ?_
  rw [toContinuousMap_add]
  calc sgTotalOsc n (g₁.toContinuousMap + g₂.toContinuousMap) / sgOscWeight β n
      ≤ (sgTotalOsc n g₁.toContinuousMap + sgTotalOsc n g₂.toContinuousMap) / sgOscWeight β n :=
        div_le_div_of_nonneg_right (sgTotalOsc_add_le n _ _) (sgOscWeight_pos β n).le
    _ = sgTotalOsc n g₁.toContinuousMap / sgOscWeight β n +
          sgTotalOsc n g₂.toContinuousMap / sgOscWeight β n := add_div _ _ _
    _ ≤ sgOscSeminorm g₁ + sgOscSeminorm g₂ :=
        add_le_add (div_sgOscWeight_le_sgOscSeminorm g₁ n) (div_sgOscWeight_le_sgOscSeminorm g₂ n)

theorem sgOscSeminorm_smul {β : ℝ} (c : ℝ) (g : OscillationSpace β) :
    sgOscSeminorm (c • g) = |c| * sgOscSeminorm g := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (0 : ℝ) • g = 0 := OscillationSpace.ext (zero_smul ℝ _)
    rw [h0, sgOscSeminorm_zero, abs_zero, zero_mul]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · refine sgOscSeminorm_le_iff.mpr fun n ↦ ?_
      rw [toContinuousMap_smul, sgTotalOsc_smul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_sgOscWeight_le_sgOscSeminorm g n) (abs_nonneg c)
    · rw [← le_div_iff₀' hc_pos]
      refine sgOscSeminorm_le_iff.mpr fun n ↦ ?_
      rw [le_div_iff₀' hc_pos]
      have h := div_sgOscWeight_le_sgOscSeminorm (c • g) n
      rw [toContinuousMap_smul, sgTotalOsc_smul, mul_div_assoc] at h
      exact h

@[simp, grind =] theorem sgOscSeminorm_neg {β : ℝ} (g : OscillationSpace β) :
    sgOscSeminorm (-g) = sgOscSeminorm g := by
  have h1 : -g = (-1 : ℝ) • g := OscillationSpace.ext (neg_one_smul ℝ _).symm
  rw [h1, sgOscSeminorm_smul, abs_neg, abs_one, one_mul]

noncomputable instance instAddCommGroupOscillationSpace (β : ℝ) :
    AddCommGroup (OscillationSpace β) where
  add_assoc _ _ _ := OscillationSpace.ext (add_assoc _ _ _)
  zero_add _ := OscillationSpace.ext (zero_add _)
  add_zero _ := OscillationSpace.ext (add_zero _)
  nsmul n a := n • a
  nsmul_zero a := OscillationSpace.ext (zero_nsmul a.toContinuousMap)
  nsmul_succ n a := OscillationSpace.ext (succ_nsmul a.toContinuousMap n)
  zsmul z a := z • a
  zsmul_zero' a := OscillationSpace.ext (zero_zsmul a.toContinuousMap)
  zsmul_succ' n a := OscillationSpace.ext (by
    change (Int.ofNat n.succ) • a.toContinuousMap =
      (Int.ofNat n) • a.toContinuousMap + a.toContinuousMap
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n a := OscillationSpace.ext (by
    change -(((n + 1 : ℕ) : ℤ) • a.toContinuousMap) = -((n.succ : ℕ) • a.toContinuousMap)
    rw [natCast_zsmul])
  neg_add_cancel _ := OscillationSpace.ext (neg_add_cancel _)
  add_comm _ _ := OscillationSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := OscillationSpace.ext (sub_eq_add_neg _ _)

/-- Group norm $\|g\|_{\mathcal{C}^\beta} = \|g\|_\infty + \mathrm{osc}_\beta(g)$ on
$\mathcal{C}^\beta(SG)$. -/
noncomputable def oscillationGroupNorm (β : ℝ) : AddGroupNorm (OscillationSpace β) where
  toFun g := ‖g.toContinuousMap‖ + sgOscSeminorm g
  map_zero' := by simp
  add_le' g₁ g₂ := by
    simp only [toContinuousMap_add]
    linarith [norm_add_le g₁.toContinuousMap g₂.toContinuousMap, sgOscSeminorm_add_le g₁ g₂]
  neg' g := by simp only [toContinuousMap_neg, norm_neg, sgOscSeminorm_neg]
  eq_zero_of_map_eq_zero' g h := OscillationSpace.ext (norm_eq_zero.mp (by
    linarith [norm_nonneg g.toContinuousMap, sgOscSeminorm_nonneg g]))

noncomputable instance instNormedAddCommGroupOscillationSpace (β : ℝ) :
    NormedAddCommGroup (OscillationSpace β) :=
  (oscillationGroupNorm β).toNormedAddCommGroup

noncomputable instance instModuleRealOscillationSpace (β : ℝ) :
    Module ℝ (OscillationSpace β) where
  one_smul _ := OscillationSpace.ext (one_smul _ _)
  mul_smul _ _ _ := OscillationSpace.ext (mul_smul _ _ _)
  smul_zero _ := OscillationSpace.ext (smul_zero _)
  smul_add _ _ _ := OscillationSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := OscillationSpace.ext (add_smul _ _ _)
  zero_smul _ := OscillationSpace.ext (zero_smul ℝ _)

noncomputable instance instNormedSpaceRealOscillationSpace (β : ℝ) :
    NormedSpace ℝ (OscillationSpace β) where
  toModule := instModuleRealOscillationSpace β
  norm_smul_le c g := by
    change ‖(c • g).toContinuousMap‖ + sgOscSeminorm (c • g) ≤
      ‖c‖ * (‖g.toContinuousMap‖ + sgOscSeminorm g)
    rw [toContinuousMap_smul, norm_smul, Real.norm_eq_abs, sgOscSeminorm_smul, mul_add]

/-- Explicit formula $\|g\|_{\mathcal{C}^\beta} = \|g\|_\infty +
\sup_{n \in \mathbb{N}} \frac{R(n, g)}{2^{n(\log 3 / \log 2 - \beta)}}$. -/
theorem norm_oscillationSpace_eq {β : ℝ} (g : OscillationSpace β) :
    ‖g‖ = ‖g.toContinuousMap‖ + sgOscSeminorm g := rfl

theorem norm_toContinuousMap_le {β : ℝ} (g : OscillationSpace β) :
    ‖g.toContinuousMap‖ ≤ ‖g‖ :=
  le_add_of_nonneg_right (sgOscSeminorm_nonneg g)

theorem sgOscSeminorm_le_norm {β : ℝ} (g : OscillationSpace β) :
    sgOscSeminorm g ≤ ‖g‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

/-- If $g \in \mathcal{C}^\beta(SG)$ vanishes at $p_0$, then $\|g\|_\infty$ is bounded by its
oscillation seminorm, hence $2 \|g\|_\infty \le \|g\|_{\mathcal{C}^\beta}$. -/
theorem norm_toContinuousMap_le_sgOscSeminorm_of_apply_eq_zero {β : ℝ} (g : OscillationSpace β)
    (h0 : g.toContinuousMap (sgVertexPt 0) = 0) :
    ‖g.toContinuousMap‖ ≤ sgOscSeminorm g := by
  refine (ContinuousMap.norm_le _ (sgOscSeminorm_nonneg g)).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs]
  have hx : |g.toContinuousMap x| =
      |g.toContinuousMap (sgSubMap (Fin.elim0 : Fin 0 → Fin 3) x) -
        g.toContinuousMap (sgSubMap (Fin.elim0 : Fin 0 → Fin 3) (sgVertexPt 0))| := by
    have hsubx : sgSubMap (Fin.elim0 : Fin 0 → Fin 3) x = x := Subtype.ext rfl
    have hsub0 : sgSubMap (Fin.elim0 : Fin 0 → Fin 3) (sgVertexPt 0) = sgVertexPt 0 :=
      Subtype.ext rfl
    rw [hsubx, hsub0, h0, sub_zero]
  have hcell : sgCellOsc g.toContinuousMap (Fin.elim0 : Fin 0 → Fin 3) =
      sgTotalOsc 0 g.toContinuousMap / sgOscWeight β 0 := by
    rw [sgTotalOsc, Finset.univ_unique, Finset.sum_singleton, sgOscWeight_zero, div_one]
    rfl
  rw [hx]
  exact (abs_sub_le_sgCellOsc g.toContinuousMap (Fin.elim0 : Fin 0 → Fin 3) x (sgVertexPt 0)).trans
    (hcell ▸ div_sgOscWeight_le_sgOscSeminorm g 0)

/-- Every constant function on $SG$ belongs to $\mathcal{C}^\beta(SG)$. -/
noncomputable def constOscillationSpace (β c : ℝ) : OscillationSpace β :=
  ⟨ContinuousMap.const sierpinskiGasket c, ⟨0, by
    rintro _ ⟨n, rfl⟩
    have h0 : sgTotalOsc n (ContinuousMap.const sierpinskiGasket c) = 0 := by
      simpa using sgTotalOsc_add_const n 0 c
    simp [h0]⟩⟩

noncomputable instance instNontrivialOscillationSpace (β : ℝ) : Nontrivial (OscillationSpace β) :=
  ⟨⟨constOscillationSpace β 0, constOscillationSpace β 1, fun h ↦ by
    have hval := DFunLike.congr_fun (congr_arg OscillationSpace.toContinuousMap h) (sgVertexPt 0)
    simp [constOscillationSpace] at hval⟩⟩

/-- Every oscillation space $\mathcal{C}^\beta(SG)$ is a Banach space. -/
noncomputable instance instCompleteSpaceOscillationSpace (β : ℝ) :
    CompleteSpace (OscillationSpace β) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h_unif : CauchySeq (fun k ↦ (u k).toContinuousMap) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← toContinuousMap_sub]
    exact (norm_toContinuousMap_le (u m - u n)).trans_lt
      (by rw [← dist_eq_norm]; exact hN m hm n hn)
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete h_unif
  have h_tail : ∀ {ε : ℝ} {K : ℕ}, (∀ m ≥ K, ∀ k ≥ K, dist (u m) (u k) ≤ ε) →
      ∀ m ≥ K, ∀ n : ℕ, sgTotalOsc n ((u m).toContinuousMap - f₀) / sgOscWeight β n ≤ ε := by
    intro ε K hK m hm n
    have hlim : Filter.Tendsto
        (fun k ↦ sgTotalOsc n ((u m - u k).toContinuousMap) / sgOscWeight β n)
        Filter.atTop (nhds (sgTotalOsc n ((u m).toContinuousMap - f₀) / sgOscWeight β n)) := by
      rw [Metric.tendsto_atTop] at hf₀ ⊢
      intro δ hδ
      have hden_pos : 0 < 2 * (3 : ℝ) ^ n + 1 := by positivity
      obtain ⟨M, hM⟩ := hf₀ _ (div_pos (mul_pos hδ (sgOscWeight_pos β n)) hden_pos)
      refine ⟨M, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (sgOscWeight_pos β n),
        div_lt_iff₀ (sgOscWeight_pos β n)]
      have hdiff1 : sgTotalOsc n ((u m - u k).toContinuousMap) -
          sgTotalOsc n ((u m).toContinuousMap - f₀) ≤
            sgTotalOsc n (f₀ - (u k).toContinuousMap) := by
        have heq : (u m - u k).toContinuousMap =
            ((u m).toContinuousMap - f₀) + (f₀ - (u k).toContinuousMap) := by
          rw [toContinuousMap_sub]; abel
        rw [heq]
        linarith [sgTotalOsc_add_le n ((u m).toContinuousMap - f₀) (f₀ - (u k).toContinuousMap)]
      have hdiff2 : sgTotalOsc n ((u m).toContinuousMap - f₀) -
          sgTotalOsc n ((u m - u k).toContinuousMap) ≤
            sgTotalOsc n ((u k).toContinuousMap - f₀) := by
        have heq : (u m).toContinuousMap - f₀ =
            (u m - u k).toContinuousMap + ((u k).toContinuousMap - f₀) := by
          rw [toContinuousMap_sub]; abel
        rw [heq]
        linarith [sgTotalOsc_add_le n (u m - u k).toContinuousMap ((u k).toContinuousMap - f₀)]
      have habs : |sgTotalOsc n ((u m - u k).toContinuousMap) -
          sgTotalOsc n ((u m).toContinuousMap - f₀)| ≤
            2 * (3 : ℝ) ^ n * dist (u k).toContinuousMap f₀ := by
        rw [abs_le, dist_eq_norm]
        have h1 := sgTotalOsc_le_two_mul_three_pow_mul_norm n ((u k).toContinuousMap - f₀)
        have h2 : sgTotalOsc n (f₀ - (u k).toContinuousMap) ≤
            2 * (3 : ℝ) ^ n * ‖(u k).toContinuousMap - f₀‖ := by
          rw [← norm_sub_rev]; exact sgTotalOsc_le_two_mul_three_pow_mul_norm n _
        exact ⟨by linarith, by linarith⟩
      calc |sgTotalOsc n ((u m - u k).toContinuousMap) -
            sgTotalOsc n ((u m).toContinuousMap - f₀)|
          ≤ 2 * (3 : ℝ) ^ n * dist (u k).toContinuousMap f₀ := habs
        _ ≤ (2 * (3 : ℝ) ^ n + 1) * dist (u k).toContinuousMap f₀ := by
            nlinarith [dist_nonneg (x := (u k).toContinuousMap) (y := f₀)]
        _ < (2 * (3 : ℝ) ^ n + 1) * (δ * sgOscWeight β n / (2 * (3 : ℝ) ^ n + 1)) :=
            mul_lt_mul_of_pos_left (hM k hk) hden_pos
        _ = δ * sgOscWeight β n := mul_div_cancel₀ _ hden_pos.ne'
    refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
    exact (div_sgOscWeight_le_sgOscSeminorm (u m - u k) n).trans
      ((sgOscSeminorm_le_norm (u m - u k)).trans (by rw [← dist_eq_norm]; exact hK m hm k hk))
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨K₀, hK₀⟩ := hu 1 zero_lt_one
  have hbnd : BddAbove (Set.range fun n : ℕ ↦ sgTotalOsc n f₀ / sgOscWeight β n) := by
    refine ⟨sgOscSeminorm (u K₀) + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hsplit : f₀ = (u K₀).toContinuousMap - ((u K₀).toContinuousMap - f₀) := by abel
    have hosc : sgTotalOsc n f₀ ≤
        sgTotalOsc n (u K₀).toContinuousMap + sgTotalOsc n ((u K₀).toContinuousMap - f₀) := by
      conv_lhs => rw [hsplit]
      exact sgTotalOsc_sub_le n (u K₀).toContinuousMap ((u K₀).toContinuousMap - f₀)
    calc sgTotalOsc n f₀ / sgOscWeight β n
        ≤ (sgTotalOsc n (u K₀).toContinuousMap + sgTotalOsc n ((u K₀).toContinuousMap - f₀)) /
            sgOscWeight β n := div_le_div_of_nonneg_right hosc (sgOscWeight_pos β n).le
      _ = sgTotalOsc n (u K₀).toContinuousMap / sgOscWeight β n +
            sgTotalOsc n ((u K₀).toContinuousMap - f₀) / sgOscWeight β n := add_div _ _ _
      _ ≤ sgOscSeminorm (u K₀) + 1 :=
          add_le_add (div_sgOscWeight_le_sgOscSeminorm (u K₀) n)
            (h_tail (fun m hm k hk ↦ le_of_lt (hK₀ m hm k hk)) K₀ le_rfl n)
  let f : OscillationSpace β := ⟨f₀, hbnd⟩
  refine ⟨f, ?_⟩
  rw [Metric.tendsto_atTop] at hf₀ ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hu (ε / 4) (by linarith)
  obtain ⟨K₂, hK₂⟩ := hf₀ (ε / 4) (by linarith)
  refine ⟨max K₁ K₂, fun m hm ↦ ?_⟩
  have hsem : sgOscSeminorm (u m - f) ≤ ε / 4 :=
    sgOscSeminorm_le_iff.mpr fun n ↦
      h_tail (fun a ha b hb ↦ le_of_lt (hK₁ a ha b hb)) m ((le_max_left K₁ K₂).trans hm) n
  have hunif : ‖(u m - f).toContinuousMap‖ < ε / 4 := by
    rw [toContinuousMap_sub, ← dist_eq_norm]; exact hK₂ m ((le_max_right K₁ K₂).trans hm)
  rw [dist_eq_norm, norm_oscillationSpace_eq]; linarith

end OscillationBanachSpace

section InfiniteDimensionality

private noncomputable def sgCellBranch {M : ℕ}
    (ψ : (Fin M → Fin 3) → C(sierpinskiGasket, ℝ))
    (w : Fin M → Fin 3) (x : sierpinskiGasket) : ℝ := by
  classical
  exact if hx : x.1 ∈ sgCell w then
    ψ w ⟨sgTupleInvMap w x.1, sgTupleInvMap_mem_sierpinskiGasket hx⟩
  else 0

private abbrev sgCellOverlap {M : ℕ} (ψ : (Fin M → Fin 3) → C(sierpinskiGasket, ℝ)) : Prop :=
  ∀ ⦃w₁ w₂ : Fin M → Fin 3⦄ ⦃x : sierpinskiGasket⦄,
    x ∈ {y : sierpinskiGasket | y.1 ∈ sgCell w₁} →
    x ∈ {y : sierpinskiGasket | y.1 ∈ sgCell w₂} →
    sgCellBranch ψ w₁ x = sgCellBranch ψ w₂ x

private lemma sgCellBranch_sgSubMap {M : ℕ}
    (ψ : (Fin M → Fin 3) → C(sierpinskiGasket, ℝ))
    (w : Fin M → Fin 3) (u : sierpinskiGasket) :
    sgCellBranch ψ w (sgSubMap w u) = ψ w u := by
  classical
  have hx : (sgSubMap w u).1 ∈ sgCell w := ⟨u.1, u.2, rfl⟩
  simp only [sgCellBranch, hx, ↓reduceDIte]; congr 1; ext1; simp

private lemma sgCellBranch_overlap_of_vertex_zero {M : ℕ}
    (ψ : (Fin M → Fin 3) → C(sierpinskiGasket, ℝ))
    (hψ : ∀ (w : Fin M → Fin 3) (i : Fin 3), ψ w (sgVertexPt i) = 0) :
    sgCellOverlap ψ := by
  intro w₁ w₂ x hx₁ hx₂
  rcases eq_or_ne w₁ w₂ with rfl | hne
  · rfl
  · have hinter : x.1 ∈ sgTupleMap w₁ '' sgBoundarySet ∩ sgTupleMap w₂ '' sgBoundarySet := by
      rw [← sgCell_inter_sgCell_eq_of_ne hne]; exact ⟨hx₁, hx₂⟩
    rcases hinter with ⟨⟨_, ⟨i₁, rfl⟩, hx_eq₁⟩, ⟨_, ⟨i₂, rfl⟩, hx_eq₂⟩⟩
    have hpt₁ : x = sgSubMap w₁ (sgVertexPt i₁) := Subtype.ext hx_eq₁.symm
    have hpt₂ : x = sgSubMap w₂ (sgVertexPt i₂) := Subtype.ext hx_eq₂.symm
    calc sgCellBranch ψ w₁ x
        = sgCellBranch ψ w₁ (sgSubMap w₁ (sgVertexPt i₁)) := by rw [hpt₁]
      _ = 0 := by rw [sgCellBranch_sgSubMap, hψ]
      _ = sgCellBranch ψ w₂ (sgSubMap w₂ (sgVertexPt i₂)) := by rw [sgCellBranch_sgSubMap, hψ]
      _ = sgCellBranch ψ w₂ x := by rw [← hpt₂]

private noncomputable def sgCellPaste {M : ℕ}
    (ψ : (Fin M → Fin 3) → C(sierpinskiGasket, ℝ)) (hoverlap : sgCellOverlap ψ) :
    C(sierpinskiGasket, ℝ) := by
  classical
  let S : (Fin M → Fin 3) → Set sierpinskiGasket := fun w ↦ {x | x.1 ∈ sgCell w}
  have hS_closed : ∀ w, IsClosed (S w) := fun w ↦
    (isCompact_sgCell w).isClosed.preimage continuous_subtype_val
  have hS_cov : (⋃ w, S w) = Set.univ :=
    eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr (exists_mem_sgCell x)
  have hcont : ∀ w : Fin M → Fin 3, ContinuousOn (sgCellBranch ψ w) (S w) := by
    intro w
    rw [continuousOn_iff_continuous_domRestrict]
    let inv : S w → sierpinskiGasket :=
      fun y ↦ ⟨sgTupleInvMap w y.1.1, sgTupleInvMap_mem_sierpinskiGasket y.2⟩
    have hinv : Continuous inv :=
      ((continuous_sgTupleInvMap w).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have heq : (S w).domRestrict (sgCellBranch ψ w) = fun y : S w ↦ ψ w (inv y) :=
      funext fun y ↦ by
        have hy : y.1.1 ∈ sgCell w := y.2
        simp only [Set.domRestrict_apply, sgCellBranch, hy, ↓reduceDIte, inv]
    rw [heq]; exact (ψ w).continuous.comp hinv
  exact ⟨Set.piecewiseCover S (sgCellBranch ψ) 0,
    Set.continuous_piecewiseCover_of_iUnion_eq_univ hS_closed hS_cov hoverlap hcont⟩

private lemma sgCellPaste_comp_sgSubMap {M : ℕ}
    (ψ : (Fin M → Fin 3) → C(sierpinskiGasket, ℝ)) (hoverlap : sgCellOverlap ψ)
    (w : Fin M → Fin 3) : (sgCellPaste ψ hoverlap).comp (sgSubMap w) = ψ w := by
  ext u
  have hmem : sgSubMap w u ∈ {x : sierpinskiGasket | x.1 ∈ sgCell w} := ⟨u.1, u.2, rfl⟩
  change Set.piecewiseCover _ (sgCellBranch ψ) 0 (sgSubMap w u) = ψ w u
  rw [Set.piecewiseCover_of_mem hoverlap hmem, sgCellBranch_sgSubMap]

private lemma sgCellPaste_eq_zero_of_notMem {M : ℕ}
    (ψ : (Fin M → Fin 3) → C(sierpinskiGasket, ℝ)) (hoverlap : sgCellOverlap ψ)
    (w₀ : Fin M → Fin 3) (hzero : ∀ w ≠ w₀, ψ w = 0)
    {x : sierpinskiGasket} (hx : x.1 ∉ sgCell w₀) :
    sgCellPaste ψ hoverlap x = 0 := by
  rcases exists_mem_sgCell (N := M) x with ⟨w, y, hy, hyx⟩
  have hw : w ≠ w₀ := fun heq ↦ hx ⟨y, hy, heq ▸ hyx⟩
  have hsub : sgSubMap w ⟨y, hy⟩ = x := Subtype.ext hyx
  rw [← hsub]
  change (sgCellPaste ψ hoverlap).comp (sgSubMap w) ⟨y, hy⟩ = 0
  rw [sgCellPaste_comp_sgSubMap, hzero w hw, ContinuousMap.zero_apply]

private lemma fin3_cases_loc (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma sierpinskiGasket_coord0_bounds {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ sierpinskiGasket) : 0 ≤ y.ofLp 0 ∧ y.ofLp 0 ≤ 1 := by
  have hsub : sierpinskiGasket ⊆
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1} := by
    rw [sierpinskiGasket_def, isHyperbolicIFSWith_sgMap.attractor_eq]
    refine attractor_subset_of_mapsTo isHyperbolicIFSWith_sgMap.isHyperbolicIFS
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const))
      ⟨sgVertex 0, by simp⟩ fun i x ⟨hx0, hx1⟩ ↦ ?_
    simp only [Set.mem_ofPred_eq, sgMap_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rcases fin3_cases_loc i with rfl | rfl | rfl <;> simp <;> constructor <;> linarith
  exact hsub hy

private lemma sgMap_vertex_comm (i j : Fin 3) :
    sgMap i (sgVertex j) = sgMap j (sgVertex i) := by
  ext k; fin_cases k <;> simp [sgMap_apply, add_comm]

private lemma sgMap_sgVertex_eq_sgMap_sgVertex_iff (u i v j : Fin 3) :
    sgMap u (sgVertex i) = sgMap v (sgVertex j) ↔ (u = v ∧ i = j) ∨ (u = j ∧ i = v) := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have hc0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) h
    have hc1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) h
    revert hc0 hc1
    fin_cases u <;> fin_cases i <;> fin_cases v <;> fin_cases j <;>
      simp [sgMap_apply, sgVertex_zero, sgVertex_one, sgVertex_two] <;>
      norm_num <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp only [sgMap_apply, add_comm]

private noncomputable def oscSelfSimilarKernel (v₀ : Fin 3) (a : ℝ)
    (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 4) :
    C(sierpinskiGasket, ℝ) := by
  classical
  let B : sgVertexSet 1 → ℝ := fun v ↦
    if v.1 = sgVertex v₀ then 1 else if ∃ j : Fin 3, v.1 = sgMap v₀ (sgVertex j) then a else 0
  let α : (Fin 1 → Fin 3) → C(sierpinskiGasket, ℝ) := fun w ↦
    ContinuousMap.const sierpinskiGasket (if w 0 = v₀ then 1 - a else a)
  let q : (Fin 1 → Fin 3) → C(sierpinskiGasket, ℝ) := fun w ↦
    ContinuousMap.const sierpinskiGasket (if w 0 = v₀ then a else 0)
  have hα : sgSupNorm α < 1 := by
    rw [sgSupNorm_lt_iff]
    intro w
    refine (ContinuousMap.norm_lt_iff _ zero_lt_one).mpr fun _ ↦ ?_
    simp only [α, ContinuousMap.const_apply]
    split_ifs <;> rw [Real.norm_eq_abs, abs_of_pos (by linarith)] <;> linarith
  have hq : ∀ (w : Fin 1 → Fin 3) (i : Fin 3),
      q w (sgVertexPt i) =
        B ⟨sgTupleMap w (sgVertex i), sgTupleMap_sgVertex_mem_sgVertexSet w i⟩ -
          α w (sgVertexPt i) * B ⟨sgVertex i, sgBoundarySet_subset_sgVertexSet 1 ⟨i, rfl⟩⟩ := by
    intro w i
    have htuple : sgTupleMap w (sgVertex i) = sgMap (w 0) (sgVertex i) := by
      simp [sgTupleMap_def, List.ofFn_succ, List.ofFn_zero]
    have h1 : sgMap (w 0) (sgVertex i) = sgVertex v₀ ↔ w 0 = v₀ ∧ i = v₀ := by
      rw [← sgMap_sgVertex_self v₀, sgMap_sgVertex_eq_sgMap_sgVertex_iff]; tauto
    have h2 : (∃ j : Fin 3, sgMap (w 0) (sgVertex i) = sgMap v₀ (sgVertex j)) ↔
        w 0 = v₀ ∨ i = v₀ := by
      simp only [sgMap_sgVertex_eq_sgMap_sgVertex_iff]
      refine ⟨by rintro ⟨j, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ <;> tauto, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨w 0, Or.inr ⟨rfl, rfl⟩⟩
    have h3 : sgVertex i = sgVertex v₀ ↔ i = v₀ :=
      ⟨fun h ↦ sgVertex_injective h, fun h ↦ by rw [h]⟩
    have h4 : (∃ j : Fin 3, sgVertex i = sgMap v₀ (sgVertex j)) ↔ i = v₀ := by
      conv_lhs => enter [1, j]; rw [← sgMap_sgVertex_self i, sgMap_sgVertex_eq_sgMap_sgVertex_iff]
      exact ⟨by rintro ⟨j, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ <;> rfl,
        by rintro rfl; exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
    dsimp only [q, α, B]
    simp only [ContinuousMap.const_apply, htuple, h1, h2, h3, h4]
    by_cases hw : w 0 = v₀ <;> by_cases hi : i = v₀ <;> simp [hw, hi]
  exact sgFIF B α q hα hq

private lemma oscSelfSimilarKernel_spec (v₀ : Fin 3) (a : ℝ) (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 4) :
    (∀ i : Fin 3, oscSelfSimilarKernel v₀ a ha₀ ha₁ (sgVertexPt i) = if i = v₀ then 1 else 0) ∧
      ∀ n : ℕ, sgTotalOsc n (oscSelfSimilarKernel v₀ a ha₀ ha₁) ≤
        (1 + a) ^ n * (2 * ‖oscSelfSimilarKernel v₀ a ha₀ ha₁‖) := by
  classical
  have h_eq : ∀ (w : Fin 1 → Fin 3) (u : sierpinskiGasket),
      oscSelfSimilarKernel v₀ a ha₀ ha₁ (sgSubMap w u) =
        (if w 0 = v₀ then 1 - a else a) * oscSelfSimilarKernel v₀ a ha₀ ha₁ u +
          (if w 0 = v₀ then a else 0) := by
    intro w u; unfold oscSelfSimilarKernel; rw [sgFIF_sgSubMap]
    simp only [ContinuousMap.const_apply]
  have hv : ∀ i : Fin 3,
      oscSelfSimilarKernel v₀ a ha₀ ha₁ (sgVertexPt i) = if i = v₀ then 1 else 0 := by
    intro i
    have hi := h_eq (fun _ ↦ i) (sgVertexPt i)
    rw [sgSubMap_const_sgVertexPt] at hi
    split_ifs at hi ⊢ <;> nlinarith
  refine ⟨hv, fun n ↦ ?_⟩
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, sgTotalOsc, Finset.univ_unique, Finset.sum_singleton]
    exact sgCellOsc_le_two_mul_norm _ _
  | succ n ih =>
    rw [Nat.add_comm n 1, sgTotalOsc_add 1 n]
    have hbranch : ∀ w : Fin 1 → Fin 3,
        sgTotalOsc n ((oscSelfSimilarKernel v₀ a ha₀ ha₁).comp (sgSubMap w)) =
          (if w 0 = v₀ then 1 - a else a) * sgTotalOsc n (oscSelfSimilarKernel v₀ a ha₀ ha₁) := by
      intro w
      have hcomp : (oscSelfSimilarKernel v₀ a ha₀ ha₁).comp (sgSubMap w) =
          (if w 0 = v₀ then 1 - a else a) • oscSelfSimilarKernel v₀ a ha₀ ha₁ +
            ContinuousMap.const sierpinskiGasket (if w 0 = v₀ then a else 0) :=
        ContinuousMap.ext fun u ↦ h_eq w u
      rw [hcomp, sgTotalOsc_add_const, sgTotalOsc_smul, abs_of_pos (by split_ifs <;> linarith)]
    simp only [hbranch]
    let e1 : (Fin 1 → Fin 3) ≃ Fin 3 := Equiv.funUnique (Fin 1) (Fin 3)
    rw [← Equiv.sum_comp e1.symm, Fin.sum_univ_three]
    have hcoeff : ((if (e1.symm 0) 0 = v₀ then 1 - a else a) +
        ((if (e1.symm 1) 0 = v₀ then 1 - a else a) +
          (if (e1.symm 2) 0 = v₀ then 1 - a else a))) = 1 + a := by
      fin_cases v₀ <;> simp [e1] <;> ring
    have hsum : (if (e1.symm 0) 0 = v₀ then 1 - a else a) *
          sgTotalOsc n (oscSelfSimilarKernel v₀ a ha₀ ha₁) +
        ((if (e1.symm 1) 0 = v₀ then 1 - a else a) *
          sgTotalOsc n (oscSelfSimilarKernel v₀ a ha₀ ha₁) +
        (if (e1.symm 2) 0 = v₀ then 1 - a else a) *
          sgTotalOsc n (oscSelfSimilarKernel v₀ a ha₀ ha₁)) =
        (1 + a) * sgTotalOsc n (oscSelfSimilarKernel v₀ a ha₀ ha₁) := by
      linear_combination sgTotalOsc n (oscSelfSimilarKernel v₀ a ha₀ ha₁) * hcoeff
    rw [add_assoc, hsum, Nat.add_comm 1 n, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by linarith)

private lemma oscLevel1Tent_overlap (a : ℝ) (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 4) :
    ∀ ⦃w₁ w₂ : Fin 1 → Fin 3⦄ ⦃x : sierpinskiGasket⦄,
      x ∈ {y : sierpinskiGasket | y.1 ∈ sgCell w₁} →
      x ∈ {y : sierpinskiGasket | y.1 ∈ sgCell w₂} →
      sgCellBranch (fun w : Fin 1 → Fin 3 ↦
        if w 0 = 0 then oscSelfSimilarKernel 2 a ha₀ ha₁
        else if w 0 = 2 then oscSelfSimilarKernel 0 a ha₀ ha₁ else 0) w₁ x =
      sgCellBranch (fun w : Fin 1 → Fin 3 ↦
        if w 0 = 0 then oscSelfSimilarKernel 2 a ha₀ ha₁
        else if w 0 = 2 then oscSelfSimilarKernel 0 a ha₀ ha₁ else 0) w₂ x := by
  classical
  obtain ⟨hv2, _⟩ := oscSelfSimilarKernel_spec 2 a ha₀ ha₁
  obtain ⟨hv0, _⟩ := oscSelfSimilarKernel_spec 0 a ha₀ ha₁
  let ψ : (Fin 1 → Fin 3) → C(sierpinskiGasket, ℝ) := fun w ↦
    if w 0 = 0 then oscSelfSimilarKernel 2 a ha₀ ha₁
    else if w 0 = 2 then oscSelfSimilarKernel 0 a ha₀ ha₁ else 0
  have hval : ∀ (u v : Fin 3), ψ (fun _ ↦ u) (sgVertexPt v) =
      if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1 else 0 := by
    intro u v; simp only [ψ]; fin_cases u <;> fin_cases v <;> simp [hv2, hv0]
  intro w₁ w₂ x hx₁ hx₂
  rcases eq_or_ne w₁ w₂ with rfl | hne
  · rfl
  · have hinter : x.1 ∈ sgTupleMap w₁ '' sgBoundarySet ∩ sgTupleMap w₂ '' sgBoundarySet := by
      rw [← sgCell_inter_sgCell_eq_of_ne hne]; exact ⟨hx₁, hx₂⟩
    rcases hinter with ⟨⟨_, ⟨i₁, rfl⟩, hx_eq₁⟩, ⟨_, ⟨i₂, rfl⟩, hx_eq₂⟩⟩
    have hpt₁ : x = sgSubMap w₁ (sgVertexPt i₁) := Subtype.ext hx_eq₁.symm
    have hpt₂ : x = sgSubMap w₂ (sgVertexPt i₂) := Subtype.ext hx_eq₂.symm
    have hw₁_eq : w₁ = fun _ ↦ w₁ 0 := funext fun z ↦ by fin_cases z; rfl
    have hw₂_eq : w₂ = fun _ ↦ w₂ 0 := funext fun z ↦ by fin_cases z; rfl
    have hmap_eq : sgMap (w₁ 0) (sgVertex i₁) = sgMap (w₂ 0) (sgVertex i₂) := by
      have h1 : sgTupleMap w₁ (sgVertex i₁) = sgMap (w₁ 0) (sgVertex i₁) := by
        simp [sgTupleMap_def, List.ofFn_succ, List.ofFn_zero]
      have h2 : sgTupleMap w₂ (sgVertex i₂) = sgMap (w₂ 0) (sgVertex i₂) := by
        simp [sgTupleMap_def, List.ofFn_succ, List.ofFn_zero]
      rw [← h1, ← h2, hx_eq₁, hx_eq₂]
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hc0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) hmap_eq
    have hc1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) hmap_eq
    have hrel : (w₁ 0 = 0 ∧ i₁ = 2) ∨ (w₁ 0 = 2 ∧ i₁ = 0) ↔
        (w₂ 0 = 0 ∧ i₂ = 2) ∨ (w₂ 0 = 2 ∧ i₂ = 0) := by
      have hwne : w₁ 0 ≠ w₂ 0 := fun h ↦ hne (funext fun z ↦ by fin_cases z; exact h)
      revert hwne hc0 hc1
      generalize w₁ 0 = a₁; generalize w₂ 0 = a₂
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases i₁ <;> fin_cases i₂ <;>
        simp [sgMap_apply, sgVertex_zero, sgVertex_one, sgVertex_two]
    calc sgCellBranch ψ w₁ x
        = sgCellBranch ψ w₁ (sgSubMap w₁ (sgVertexPt i₁)) := by rw [hpt₁]
      _ = ψ (fun _ ↦ w₁ 0) (sgVertexPt i₁) := by rw [sgCellBranch_sgSubMap, ← hw₁_eq]
      _ = if (w₁ 0 = 0 ∧ i₁ = 2) ∨ (w₁ 0 = 2 ∧ i₁ = 0) then 1 else 0 := hval (w₁ 0) i₁
      _ = if (w₂ 0 = 0 ∧ i₂ = 2) ∨ (w₂ 0 = 2 ∧ i₂ = 0) then 1 else 0 := by simp only [hrel]
      _ = ψ (fun _ ↦ w₂ 0) (sgVertexPt i₂) := (hval (w₂ 0) i₂).symm
      _ = sgCellBranch ψ w₂ (sgSubMap w₂ (sgVertexPt i₂)) := by rw [sgCellBranch_sgSubMap, ← hw₂_eq]
      _ = sgCellBranch ψ w₂ x := by rw [← hpt₂]

private noncomputable def oscLevel1Tent (a : ℝ) (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 4) :
    C(sierpinskiGasket, ℝ) := by
  classical
  exact sgCellPaste
    (fun w : Fin 1 → Fin 3 ↦
      if w 0 = 0 then oscSelfSimilarKernel 2 a ha₀ ha₁
      else if w 0 = 2 then oscSelfSimilarKernel 0 a ha₀ ha₁ else 0)
    (oscLevel1Tent_overlap a ha₀ ha₁)

private noncomputable def oscTentNormBound (a : ℝ) (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 4) : ℝ :=
  4 * max ‖oscSelfSimilarKernel 2 a ha₀ ha₁‖ ‖oscSelfSimilarKernel 0 a ha₀ ha₁‖

private lemma oscLevel1Tent_spec (a : ℝ) (ha₀ : 0 < a) (ha₁ : a ≤ 1 / 4) :
    (∀ i : Fin 3, oscLevel1Tent a ha₀ ha₁ (sgVertexPt i) = 0) ∧
      oscLevel1Tent a ha₀ ha₁ (sgSubMap ![0] (sgVertexPt 2)) = 1 ∧
      ∀ m : ℕ, sgTotalOsc (1 + m) (oscLevel1Tent a ha₀ ha₁) ≤
        (1 + a) ^ m * oscTentNormBound a ha₀ ha₁ := by
  classical
  obtain ⟨hv2, hosc2⟩ := oscSelfSimilarKernel_spec 2 a ha₀ ha₁
  obtain ⟨hv0, hosc0⟩ := oscSelfSimilarKernel_spec 0 a ha₀ ha₁
  let ψ : (Fin 1 → Fin 3) → C(sierpinskiGasket, ℝ) := fun w ↦
    if w 0 = 0 then oscSelfSimilarKernel 2 a ha₀ ha₁
    else if w 0 = 2 then oscSelfSimilarKernel 0 a ha₀ ha₁ else 0
  have hcomp : ∀ w : Fin 1 → Fin 3, (oscLevel1Tent a ha₀ ha₁).comp (sgSubMap w) = ψ w :=
    fun w ↦ sgCellPaste_comp_sgSubMap ψ (oscLevel1Tent_overlap a ha₀ ha₁) w
  have hv : ∀ i : Fin 3, oscLevel1Tent a ha₀ ha₁ (sgVertexPt i) = 0 := by
    intro i
    have hsub := DFunLike.congr_fun (hcomp (fun _ ↦ i)) (sgVertexPt i)
    rw [ContinuousMap.comp_apply, sgSubMap_const_sgVertexPt] at hsub
    rw [hsub]; simp only [ψ]; fin_cases i <;> simp [hv2, hv0]
  have hpeak : oscLevel1Tent a ha₀ ha₁ (sgSubMap ![0] (sgVertexPt 2)) = 1 := by
    have hsub := DFunLike.congr_fun (hcomp ![0]) (sgVertexPt 2)
    rw [ContinuousMap.comp_apply] at hsub
    rw [hsub]; simp [ψ, hv2]
  refine ⟨hv, hpeak, fun m ↦ ?_⟩
  rw [sgTotalOsc_add 1 m]
  let e1 : (Fin 1 → Fin 3) ≃ Fin 3 := Equiv.funUnique (Fin 1) (Fin 3)
  rw [← Equiv.sum_comp e1.symm, Fin.sum_univ_three]
  simp only [hcomp, ψ]
  have h00 : (e1.symm 0) 0 = 0 := rfl
  have h10 : (e1.symm 1) 0 ≠ 0 := by decide
  have h12 : (e1.symm 1) 0 ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h22 : (e1.symm 2) 0 = 2 := rfl
  simp only [h00, h10, h12, h20, h22, ↓reduceIte, sgTotalOsc_zero_fn, add_zero]
  have ha_pow : 0 ≤ (1 + a) ^ m := pow_nonneg (by linarith) m
  have hmax1 : ‖oscSelfSimilarKernel 2 a ha₀ ha₁‖ ≤
      max ‖oscSelfSimilarKernel 2 a ha₀ ha₁‖ ‖oscSelfSimilarKernel 0 a ha₀ ha₁‖ := le_max_left _ _
  have hmax2 : ‖oscSelfSimilarKernel 0 a ha₀ ha₁‖ ≤
      max ‖oscSelfSimilarKernel 2 a ha₀ ha₁‖ ‖oscSelfSimilarKernel 0 a ha₀ ha₁‖ := le_max_right _ _
  have h1_bound : sgTotalOsc m (oscSelfSimilarKernel 2 a ha₀ ha₁) ≤
      (1 + a) ^ m *
        (2 * max ‖oscSelfSimilarKernel 2 a ha₀ ha₁‖ ‖oscSelfSimilarKernel 0 a ha₀ ha₁‖) :=
    (hosc2 m).trans (mul_le_mul_of_nonneg_left (by linarith) ha_pow)
  have h2_bound : sgTotalOsc m (oscSelfSimilarKernel 0 a ha₀ ha₁) ≤
      (1 + a) ^ m *
        (2 * max ‖oscSelfSimilarKernel 2 a ha₀ ha₁‖ ‖oscSelfSimilarKernel 0 a ha₀ ha₁‖) :=
    (hosc0 m).trans (mul_le_mul_of_nonneg_left (by linarith) ha_pow)
  dsimp only [oscTentNormBound]; linarith

private def oscBranchWord (k : ℕ) : Fin (k + 1) → Fin 3 :=
  fun m ↦ if m.1 = k then 1 else 0

private noncomputable def oscBranchPoint (k : ℕ) : sierpinskiGasket :=
  sgSubMap (oscBranchWord k) (sgSubMap ![0] (sgVertexPt 2))

private lemma sgTupleMap_oscBranchWord_coord0 (k : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    (sgTupleMap (oscBranchWord k) y).ofLp 0 =
      (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) * (y.ofLp 0 + 1)) := by
  induction k with
  | zero =>
    have hw0 : oscBranchWord 0 0 = 1 := rfl
    simp only [sgTupleMap_def, List.ofFn_succ, List.ofFn_zero, wordMap_cons, wordMap_nil,
      Function.comp_apply, id_eq]
    change (sgMap (oscBranchWord 0 0) y).ofLp 0 = _
    rw [hw0]
    simp only [sgMap_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sgVertex_one,
      Matrix.cons_val_zero, pow_zero, one_mul]
  | succ k ih =>
    have hcons : List.ofFn (oscBranchWord (k + 1)) = 0 :: List.ofFn (oscBranchWord k) := by
      rw [List.ofFn_succ]; congr 1
      congr 1; funext m; simp [oscBranchWord]
    rw [sgTupleMap_def, hcons, wordMap_cons, Function.comp_apply, ← sgTupleMap_def]
    simp only [sgMap_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sgVertex_zero,
      Matrix.cons_val_zero, add_zero]
    rw [ih, pow_succ']; ring

private lemma oscBranchPoint_notMem_sgCell_of_ne {j k : ℕ} (hjk : j ≠ k) :
    (oscBranchPoint j).1 ∉ sgCell (oscBranchWord k) := by
  rintro ⟨y, hy, hyx⟩
  have hy0 : (sgTupleMap ![0] (sgVertex 2)).ofLp 0 = 1 / 4 := by
    have hidx0 : (![0] : Fin 1 → Fin 3) 0 = 0 := rfl
    simp only [sgTupleMap_def, List.ofFn_succ, List.ofFn_zero, wordMap_cons, wordMap_nil,
      Function.comp_apply, id_eq]
    change (sgMap ((![0] : Fin 1 → Fin 3) 0) (sgVertex 2)).ofLp 0 = 1 / 4
    rw [hidx0]
    simp only [sgMap_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sgVertex_two,
      sgVertex_zero, Matrix.cons_val_zero]
    ring
  have hx_val : (oscBranchPoint j).1.ofLp 0 = (1 / 2 : ℝ) ^ j * (5 / 8 : ℝ) := by
    simp only [oscBranchPoint, coe_sgSubMap_apply, sgTupleMap_oscBranchWord_coord0,
      coe_sgVertexPt]
    rw [hy0]; ring
  have hk_val := sgTupleMap_oscBranchWord_coord0 k y
  obtain ⟨hy0_lo, hy0_hi⟩ := sierpinskiGasket_coord0_bounds hy
  have hcell_lo : (1 / 2 : ℝ) ^ (k + 1) ≤ (sgTupleMap (oscBranchWord k) y).ofLp 0 := by
    rw [hk_val, pow_succ']; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) k]
  have hcell_hi : (sgTupleMap (oscBranchWord k) y).ofLp 0 ≤ (1 / 2 : ℝ) ^ k := by
    rw [hk_val]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) k]
  have heq0 : (sgTupleMap (oscBranchWord k) y).ofLp 0 = (oscBranchPoint j).1.ofLp 0 :=
    congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hyx
  rw [heq0, hx_val] at hcell_lo hcell_hi
  have hj_pos : 0 < (1 / 2 : ℝ) ^ j := pow_pos (by norm_num) j
  by_cases hlt : j < k
  · have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
    rw [pow_succ'] at hpow; linarith
  · have hgt : k < j := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hjk.symm
    have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)
    linarith

/-- For every $0 < \beta < \frac{\log 3}{\log 2}$, the oscillation Banach space
$\mathcal{C}^\beta(SG)$ is infinite-dimensional. (At the upper endpoint
$\beta = \frac{\log 3}{\log 2}$, $2^{n(\log 3 / \log 2 - \beta)} = 1$, so
$\mathcal{C}^{\log 3 / \log 2}(SG)$ reduces to the $1$-dimensional space of constant
functions.) -/
theorem not_finiteDimensional_oscillationSpace {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < Real.log 3 / Real.log 2) :
    ¬ FiniteDimensional ℝ (OscillationSpace β) := by
  classical
  have _ := hβ₀.le
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h2β_lt3 : (2 : ℝ) ^ β < 3 := by
    rw [← two_rpow_log_three_div_log_two]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hβ₁
  have h2β_pos : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos h2_pos β
  have hratio_gt1 : 1 < (3 : ℝ) / (2 : ℝ) ^ β := (one_lt_div h2β_pos).mpr h2β_lt3
  let a : ℝ := min (1 / 4 : ℝ) ((3 : ℝ) / (2 : ℝ) ^ β - 1)
  have ha₀ : 0 < a := lt_min (by norm_num) (by linarith)
  have ha₁ : a ≤ 1 / 4 := min_le_left _ _
  have ha_rate : 1 + a ≤ (3 : ℝ) / (2 : ℝ) ^ β := by
    linarith [min_le_right (1 / 4 : ℝ) ((3 : ℝ) / (2 : ℝ) ^ β - 1)]
  let bump : C(sierpinskiGasket, ℝ) := oscLevel1Tent a ha₀ ha₁
  let C_bump : ℝ := oscTentNormBound a ha₀ ha₁
  have hB_nonneg : 0 ≤ C_bump :=
    mul_nonneg (by norm_num) (le_max_of_le_left (norm_nonneg _))
  obtain ⟨hv_bump, hpeak_bump, hosc_b⟩ := oscLevel1Tent_spec a ha₀ ha₁
  have hosc_bump : ∀ m : ℕ, sgTotalOsc (1 + m) bump ≤ C_bump * sgOscWeight β m := by
    intro m
    have hrate_pow : (1 + a) ^ m ≤ sgOscWeight β m := by
      have h1 : (1 + a) ^ m ≤ ((3 : ℝ) / (2 : ℝ) ^ β) ^ m :=
        pow_le_pow_left₀ (by linarith) ha_rate m
      have h2 : ((3 : ℝ) / (2 : ℝ) ^ β) ^ m = sgOscWeight β m := by
        have h1step : (3 : ℝ) / (2 : ℝ) ^ β = (2 : ℝ) ^ sgOscExponent β := by
          rw [← two_rpow_log_three_div_log_two, sgOscExponent, ← Real.rpow_sub h2_pos]
        rw [h1step, sgOscWeight, ← Real.rpow_natCast ((2 : ℝ) ^ sgOscExponent β) m,
          ← Real.rpow_mul h2_pos.le, mul_comm]
      exact h2 ▸ h1
    exact (hosc_b m).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hrate_pow hB_nonneg)
  let ψ_k : ∀ m : ℕ, (Fin (m + 1) → Fin 3) → C(sierpinskiGasket, ℝ) :=
    fun m w ↦ if w = oscBranchWord m then bump else 0
  have hov_k : ∀ k : ℕ, ∀ ⦃w₁ w₂ : Fin (k + 1) → Fin 3⦄ ⦃x : sierpinskiGasket⦄,
      x ∈ {y : sierpinskiGasket | y.1 ∈ sgCell w₁} →
      x ∈ {y : sierpinskiGasket | y.1 ∈ sgCell w₂} →
      sgCellBranch (ψ_k k) w₁ x = sgCellBranch (ψ_k k) w₂ x := fun k ↦
    sgCellBranch_overlap_of_vertex_zero (ψ_k k) fun w i ↦ by
      dsimp only [ψ_k]; split_ifs <;> simp [bump, hv_bump i]
  let g_cont : ℕ → C(sierpinskiGasket, ℝ) := fun k ↦ sgCellPaste (ψ_k k) (hov_k k)
  have hg_mem : ∀ k : ℕ,
      BddAbove (Set.range fun n : ℕ ↦ sgTotalOsc n (g_cont k) / sgOscWeight β n) := by
    intro k
    let C₀ : ℝ := max (2 * (3 : ℝ) ^ (k + 2) * ‖g_cont k‖)
      (C_bump * (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * β))
    refine ⟨C₀, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    by_cases hn : n < k + 2
    · have hw1 : 1 ≤ sgOscWeight β n :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hβ₁.le))
      have hpow3 : 2 * (3 : ℝ) ^ n ≤ 2 * (3 : ℝ) ^ (k + 2) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.le_of_lt hn)) (by norm_num)
      have hnum : sgTotalOsc n (g_cont k) ≤ 2 * (3 : ℝ) ^ (k + 2) * ‖g_cont k‖ :=
        (sgTotalOsc_le_two_mul_three_pow_mul_norm n (g_cont k)).trans
          (mul_le_mul_of_nonneg_right hpow3 (norm_nonneg _))
      exact ((div_le_self (sgTotalOsc_nonneg n _) hw1).trans hnum).trans (le_max_left _ _)
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (k + 1) + (1 + m) := ⟨n - (k + 2), by omega⟩
      rw [sgTotalOsc_add (k + 1) (1 + m)]
      have hsum_k : ∑ w : Fin (k + 1) → Fin 3,
          sgTotalOsc (1 + m) ((g_cont k).comp (sgSubMap w)) = sgTotalOsc (1 + m) bump := by
        rw [Finset.sum_eq_single (oscBranchWord k)]
        · have hcomp : (g_cont k).comp (sgSubMap (oscBranchWord k)) = bump := by
            simpa [g_cont, ψ_k] using sgCellPaste_comp_sgSubMap (ψ_k k) (hov_k k) (oscBranchWord k)
          rw [hcomp]
        · intro w _ hw
          have hcomp : (g_cont k).comp (sgSubMap w) = 0 := by
            simpa [g_cont, ψ_k, hw] using sgCellPaste_comp_sgSubMap (ψ_k k) (hov_k k) w
          rw [hcomp, sgTotalOsc_zero_fn]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hsum_k]
      have hlen : (k + 1) + (1 + m) = (k + 2) + m := by omega
      rw [hlen, sgOscWeight_add β (k + 2) m]
      calc sgTotalOsc (1 + m) bump / (sgOscWeight β (k + 2) * sgOscWeight β m)
          ≤ (C_bump * sgOscWeight β m) / (sgOscWeight β (k + 2) * sgOscWeight β m) :=
            div_le_div_of_nonneg_right (hosc_bump m)
              (mul_nonneg (sgOscWeight_pos β _).le (sgOscWeight_pos β _).le)
        _ = C_bump / sgOscWeight β (k + 2) :=
            mul_div_mul_right _ _ (sgOscWeight_pos β m).ne'
        _ ≤ C_bump * ((3 : ℝ) ^ (k + 2) / sgOscWeight β (k + 2)) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right
              (le_mul_of_one_le_right hB_nonneg (one_le_pow₀ (by norm_num)))
              (sgOscWeight_pos β _).le
        _ = C_bump * (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * β) := by
            rw [three_pow_div_sgOscWeight]
        _ ≤ C₀ := le_max_right _ _
  let g : ℕ → OscillationSpace β := fun k ↦ ⟨g_cont k, hg_mem k⟩
  have hg_diag : ∀ k : ℕ, (g k).toContinuousMap (oscBranchPoint k) = 1 := fun k ↦ by
    have hcomp := DFunLike.congr_fun
      (sgCellPaste_comp_sgSubMap (ψ_k k) (hov_k k) (oscBranchWord k))
      (sgSubMap ![0] (sgVertexPt 2))
    simpa [g, g_cont, ψ_k, oscBranchPoint, bump, hpeak_bump] using hcomp
  have hg_off : ∀ {j k : ℕ}, j ≠ k → (g k).toContinuousMap (oscBranchPoint j) = 0 := by
    intro j k hjk
    exact sgCellPaste_eq_zero_of_notMem (ψ_k k) (hov_k k) (oscBranchWord k)
      (fun w hw ↦ by dsimp only [ψ_k]; simp [hw]) (oscBranchPoint_notMem_sgCell_of_ne hjk)
  have hlin : LinearIndependent ℝ g := by
    rw [linearIndependent_iff']
    intro s c hc k hks
    have heval : (∑ j ∈ s, c j • g j).toContinuousMap (oscBranchPoint k) = 0 := by
      have h0 := DFunLike.congr_fun
        (congr_arg OscillationSpace.toContinuousMap hc) (oscBranchPoint k)
      simpa only [toContinuousMap_zero, ContinuousMap.zero_apply] using h0
    have hsum_eval : ∀ (t : Finset ℕ),
        (∑ j ∈ t, c j • g j).toContinuousMap (oscBranchPoint k) =
          ∑ j ∈ t, c j * (g j).toContinuousMap (oscBranchPoint k) := by
      intro t; induction t using Finset.induction_on with
      | empty =>
        change (0 : OscillationSpace β).toContinuousMap (oscBranchPoint k) = 0
        simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (c a • g a + ∑ j ∈ t, c j • g j).toContinuousMap (oscBranchPoint k) = _
        rw [toContinuousMap_add, toContinuousMap_smul, ContinuousMap.add_apply,
          ContinuousMap.smul_apply, smul_eq_mul, ih]
    rw [hsum_eval s, Finset.sum_eq_single k] at heval
    · simpa [hg_diag k] using heval
    · intro j _ hjk; rw [hg_off hjk.symm, mul_zero]
    · intro hk_not; exact (hk_not hks).elim
  intro hfin
  let m := Module.finrank ℝ (OscillationSpace β) + 1
  have hcard := (hlin.comp (fun i : Fin m ↦ i.1) Fin.val_injective).fintype_card_le_finrank
  simp only [Fintype.card_fin, m] at hcard; omega

end InfiniteDimensionality
end Papers.arxiv_2508_14436
end

public section
namespace Papers.arxiv_2508_14436
open Dynamics Set TopologicalSpace

/-- Self-similar $V_0$-Lagrange basis function $\phi_{v_0} \in \mathcal{C}^1(SG)$ taking value $1$
at $p_{v_0}$ and $0$ at the remaining two vertices of $V_0$. -/
noncomputable def oscBasisKernel1 (v₀ : Fin 3) : OscillationSpace 1 :=
  ⟨oscSelfSimilarKernel v₀ (1 / 4) (by norm_num) le_rfl, by
    obtain ⟨_, hosc⟩ := oscSelfSimilarKernel_spec v₀ (1 / 4) (by norm_num) le_rfl
    refine ⟨2 * ‖oscSelfSimilarKernel v₀ (1 / 4) (by norm_num) le_rfl‖, ?_⟩
    rintro _ ⟨n, rfl⟩; dsimp only; rw [div_le_iff₀ (sgOscWeight_pos 1 n)]
    have htr := three_pow_div_sgOscWeight 1 n
    rw [mul_one, Real.rpow_natCast, div_eq_iff (sgOscWeight_pos 1 n).ne'] at htr
    have h1 : sgOscWeight 1 n = (3 / 2 : ℝ) ^ n := by
      rw [div_pow]; exact (eq_div_iff (pow_ne_zero n (by norm_num))).mpr (by linarith)
    have hw := h1 ▸ pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 4) (by norm_num) n
    have hb := hosc n; rw [show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num] at hb
    exact hb.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hw (by positivity))⟩

/-- Evaluation of `oscBasisKernel1 v₀` at a boundary vertex `sgVertexPt i`. -/
@[simp] theorem oscBasisKernel1_sgVertexPt (v₀ i : Fin 3) :
    (oscBasisKernel1 v₀).toContinuousMap (sgVertexPt i) = if i = v₀ then 1 else 0 :=
  (oscSelfSimilarKernel_spec v₀ (1 / 4) (by norm_num) le_rfl).1 i

/-- Sum of the three $V_0$-basis functions `oscBasisKernel1` at $L_0(p_1)$. -/
theorem sum_oscBasisKernel1_midpoint :
    ∑ v₀ : Fin 3, (oscBasisKernel1 v₀).toContinuousMap (sgSubMap ![0] (sgVertexPt 1)) = 1 / 2 := by
  have hmid (v₀ : Fin 3) : (oscBasisKernel1 v₀).toContinuousMap (sgSubMap ![0] (sgVertexPt 1)) =
      (if (0 : Fin 3) = v₀ then (3 / 4 : ℝ) else 1 / 4) * (if (1 : Fin 3) = v₀ then 1 else 0) +
        if (0 : Fin 3) = v₀ then (1 / 4 : ℝ) else 0 := by
    change oscSelfSimilarKernel v₀ (1 / 4) (by norm_num) le_rfl (sgSubMap ![0] (sgVertexPt 1)) = _
    unfold oscSelfSimilarKernel; rw [sgFIF_sgSubMap]; simp only [ContinuousMap.const_apply]
    change (if (![0] : Fin 1 → Fin 3) 0 = v₀ then 1 - (1 / 4 : ℝ) else 1 / 4) *
      oscSelfSimilarKernel v₀ (1 / 4) (by norm_num) le_rfl (sgVertexPt 1) + _ = _
    rw [(oscSelfSimilarKernel_spec v₀ (1 / 4) (by norm_num) le_rfl).1 1]
    change (if 0 = v₀ then _ else _) * _ + (if 0 = v₀ then _ else _) = _; ring_nf
  rw [Fin.sum_univ_three, hmid 0, hmid 1, hmid 2]; norm_num

section EndpointConstancy

/-- At $\beta = \frac{\log 3}{\log 2}$, every oscillation weight equals $1$. -/
@[simp] theorem sgOscWeight_log_three_div_log_two (n : ℕ) :
    sgOscWeight (Real.log 3 / Real.log 2) n = 1 := by simp [sgOscWeight, sgOscExponent]

private noncomputable def sgTriPerim (h : C(sierpinskiGasket, ℝ)) : ℝ :=
  |h (sgVertexPt 0) - h (sgVertexPt 1)| +
    |h (sgVertexPt 1) - h (sgVertexPt 2)| + |h (sgVertexPt 2) - h (sgVertexPt 0)|

private lemma sgTriPerim_nonneg (h : C(sierpinskiGasket, ℝ)) : 0 ≤ sgTriPerim h := by
  dsimp only [sgTriPerim]; positivity

private noncomputable def sgLevelPerim (n : ℕ) (h : C(sierpinskiGasket, ℝ)) : ℝ :=
  ∑ w : Fin n → Fin 3, sgTriPerim (h.comp (sgSubMap w))

private lemma sgLevelPerim_add (n m : ℕ) (h : C(sierpinskiGasket, ℝ)) :
    sgLevelPerim (n + m) h = ∑ w : Fin n → Fin 3, sgLevelPerim m (h.comp (sgSubMap w)) := by
  rw [sgLevelPerim, ← Equiv.sum_comp (finWordConcatEquiv n m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 1; ext x
  simp only [finWordConcatEquiv, Equiv.coe_fn_mk, ContinuousMap.comp_apply, sgSubMap_append]

private lemma sgLevelPerim_le_three_mul_sgTotalOsc (n : ℕ) (h : C(sierpinskiGasket, ℝ)) :
    sgLevelPerim n h ≤ 3 * sgTotalOsc n h := by
  rw [sgLevelPerim, sgTotalOsc, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  dsimp only [sgTriPerim, ContinuousMap.comp_apply]
  linarith [abs_sub_le_sgCellOsc h w (sgVertexPt 0) (sgVertexPt 1),
    abs_sub_le_sgCellOsc h w (sgVertexPt 1) (sgVertexPt 2),
    abs_sub_le_sgCellOsc h w (sgVertexPt 2) (sgVertexPt 0)]

private def sgEdgeWords (i j : Fin 3) (m : ℕ) : Finset (Fin m → Fin 3) :=
  Finset.univ.filter fun w ↦ ∀ k : Fin m, w k = i ∨ w k = j

private lemma two_mul_abs_sub_le_sgTriPerim (h : C(sierpinskiGasket, ℝ)) (i j : Fin 3) :
    2 * |h (sgVertexPt i) - h (sgVertexPt j)| ≤ sgTriPerim h := by
  have h012 := abs_sub_le (h (sgVertexPt 0)) (h (sgVertexPt 1)) (h (sgVertexPt 2))
  have h120 := abs_sub_le (h (sgVertexPt 1)) (h (sgVertexPt 2)) (h (sgVertexPt 0))
  have h201 := abs_sub_le (h (sgVertexPt 2)) (h (sgVertexPt 0)) (h (sgVertexPt 1))
  have hc01 := abs_sub_comm (h (sgVertexPt 0)) (h (sgVertexPt 1))
  have hc12 := abs_sub_comm (h (sgVertexPt 1)) (h (sgVertexPt 2))
  have hc20 := abs_sub_comm (h (sgVertexPt 2)) (h (sgVertexPt 0))
  fin_cases i <;> fin_cases j <;> dsimp only [sgTriPerim] <;> simp <;> linarith

private lemma two_mul_abs_sub_le_sum_sgEdgeWords {i j : Fin 3} (hij : i ≠ j) (m : ℕ)
    (h : C(sierpinskiGasket, ℝ)) :
    2 * |h (sgVertexPt i) - h (sgVertexPt j)| ≤
      ∑ w ∈ sgEdgeWords i j m, sgTriPerim (h.comp (sgSubMap w)) := by
  induction m generalizing h with
  | zero =>
    have huniv : sgEdgeWords i j 0 = Finset.univ := by ext w; simp [sgEdgeWords]
    rw [huniv, Finset.univ_unique, Finset.sum_singleton]
    convert two_mul_abs_sub_le_sgTriPerim h i j using 2; ext x; rfl
  | succ m ih =>
    let fi : (Fin m → Fin 3) ↪ (Fin (m + 1) → Fin 3) :=
      ⟨fun u ↦ Fin.cons i u, fun u v huv ↦ funext fun k ↦ by simpa using congr_fun huv k.succ⟩
    let fj : (Fin m → Fin 3) ↪ (Fin (m + 1) → Fin 3) :=
      ⟨fun u ↦ Fin.cons j u, fun u v huv ↦ funext fun k ↦ by simpa using congr_fun huv k.succ⟩
    have hdisj : Disjoint ((sgEdgeWords i j m).map fi) ((sgEdgeWords i j m).map fj) := by
      rw [Finset.disjoint_left]; rintro _ hwi hwj
      rcases Finset.mem_map.mp hwi with ⟨u, _, rfl⟩
      rcases Finset.mem_map.mp hwj with ⟨v, _, hv⟩
      have hv0 : j = i := congr_fun hv 0
      exact hij hv0.symm
    have hsub : (sgEdgeWords i j m).map fi ∪ (sgEdgeWords i j m).map fj ⊆
        sgEdgeWords i j (m + 1) := by
      intro w hw; simp only [sgEdgeWords, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp hw with hwi | hwj
      · rcases Finset.mem_map.mp hwi with ⟨u, hu, rfl⟩
        exact Fin.cases (Or.inl rfl) ((Finset.mem_filter.mp hu).2)
      · rcases Finset.mem_map.mp hwj with ⟨u, hu, rfl⟩
        exact Fin.cases (Or.inr rfl) ((Finset.mem_filter.mp hu).2)
    have hcons : ∀ (a : Fin 3) (u : Fin m → Fin 3),
        h.comp (sgSubMap (Fin.cons a u)) =
          (h.comp (sgSubMap (fun _ : Fin 1 ↦ a))).comp (sgSubMap u) := by
      intro a u; ext x; simp only [ContinuousMap.comp_apply]; congr 1; ext1
      simp only [coe_sgSubMap_apply, sgTupleMap_def, List.ofFn_succ, Fin.cons_zero,
        Fin.cons_succ, List.ofFn_zero, wordMap_cons, wordMap_nil, Function.comp_apply, id_eq]
    have hmid_eq : (h.comp (sgSubMap (fun _ : Fin 1 ↦ i))) (sgVertexPt j) =
        (h.comp (sgSubMap (fun _ : Fin 1 ↦ j))) (sgVertexPt i) := by
      simp only [ContinuousMap.comp_apply]; congr 1; ext1
      simp only [coe_sgSubMap_apply, coe_sgVertexPt, sgTupleMap_def, List.ofFn_succ,
        List.ofFn_zero, wordMap_cons, wordMap_nil, Function.comp_apply, id_eq, sgMap_vertex_comm]
    have hleft := ih (h.comp (sgSubMap (fun _ : Fin 1 ↦ i)))
    have hright := ih (h.comp (sgSubMap (fun _ : Fin 1 ↦ j)))
    simp only [ContinuousMap.comp_apply, sgSubMap_const_sgVertexPt] at hleft hright
    rw [show h (sgSubMap (fun _ : Fin 1 ↦ i) (sgVertexPt j)) =
      h (sgSubMap (fun _ : Fin 1 ↦ j) (sgVertexPt i)) from hmid_eq] at hleft
    have hsum_split : ∑ w ∈ (sgEdgeWords i j m).map fi ∪ (sgEdgeWords i j m).map fj,
          sgTriPerim (h.comp (sgSubMap w)) =
        (∑ u ∈ sgEdgeWords i j m,
          sgTriPerim ((h.comp (sgSubMap (fun _ : Fin 1 ↦ i))).comp (sgSubMap u))) +
        ∑ u ∈ sgEdgeWords i j m,
          sgTriPerim ((h.comp (sgSubMap (fun _ : Fin 1 ↦ j))).comp (sgSubMap u)) := by
      rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      exact congrArg₂ _
        (Finset.sum_congr rfl fun u _ ↦ by
          change sgTriPerim (h.comp (sgSubMap (Fin.cons i u))) = _; rw [hcons])
        (Finset.sum_congr rfl fun u _ ↦ by
          change sgTriPerim (h.comp (sgSubMap (Fin.cons j u))) = _; rw [hcons])
    have hle_tot := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦
      sgTriPerim_nonneg (h.comp (sgSubMap w))
    linarith [abs_sub_le (h (sgVertexPt i)) (h (sgSubMap (fun _ : Fin 1 ↦ j) (sgVertexPt i)))
      (h (sgVertexPt j))]

private lemma two_mul_sgTriPerim_le {m : ℕ} (hm : 1 ≤ m) (h : C(sierpinskiGasket, ℝ)) :
    2 * sgTriPerim h ≤ sgLevelPerim m h +
      ∑ i : Fin 3, sgTriPerim (h.comp (sgSubMap (fun _ : Fin m ↦ i))) := by
  classical
  let F : (Fin m → Fin 3) → ℝ := fun w ↦ sgTriPerim (h.comp (sgSubMap w))
  have h01 := two_mul_abs_sub_le_sum_sgEdgeWords (by decide : (0 : Fin 3) ≠ 1) m h
  have h12 := two_mul_abs_sub_le_sum_sgEdgeWords (by decide : (1 : Fin 3) ≠ 2) m h
  have h20 := two_mul_abs_sub_le_sum_sgEdgeWords (by decide : (2 : Fin 3) ≠ 0) m h
  suffices hsum : (∑ w ∈ sgEdgeWords 0 1 m, F w) + (∑ w ∈ sgEdgeWords 1 2 m, F w) +
        (∑ w ∈ sgEdgeWords 2 0 m, F w) ≤
      (∑ w : Fin m → Fin 3, F w) + (F (fun _ ↦ 0) + F (fun _ ↦ 1) + F (fun _ ↦ 2)) by
    rw [Fin.sum_univ_three, sgLevelPerim]; dsimp only [F, sgTriPerim] at hsum h01 h12 h20 ⊢
    linarith
  have hc (a : Fin 3) : F (fun _ ↦ a) = ∑ w : Fin m → Fin 3, if w = (fun _ ↦ a) then F w else 0 :=
    by simp
  dsimp only [sgEdgeWords]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, hc 0, hc 1, hc 2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hw_nn : 0 ≤ F w := sgTriPerim_nonneg _
  have ht {P : Prop} [Decidable P] (hP : P) (x : ℝ) : (if P then x else 0) = x := by split_ifs; rfl
  have hf {P : Prop} [Decidable P] (hP : ¬ P) (x : ℝ) : (if P then x else 0) = 0 := by
    split_ifs; rfl
  have hi (a : Fin 3) : 0 ≤ (if w = fun _ ↦ a then F w else 0) := by split_ifs <;> linarith
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2
  let k₀ : Fin m := ⟨0, hm⟩
  by_cases ha : ∀ k, w k = 0 ∨ w k = 1 <;>
    by_cases hb : ∀ k, w k = 1 ∨ w k = 2 <;>
    by_cases hc' : ∀ k, w k = 2 ∨ w k = 0
  · rcases ha k₀ with _ | _ <;> rcases hb k₀ with _ | _ <;> rcases hc' k₀ with _ | _ <;> omega
  · have hw : w = (fun _ ↦ 1) := funext fun k ↦ by
      rcases ha k with _ | _ <;> rcases hb k with _ | _ <;> omega
    rw [ht ha, ht hb, hf hc']; linarith [ht hw (F w)]
  · have hw : w = (fun _ ↦ 0) := funext fun k ↦ by
      rcases hc' k with _ | _ <;> rcases ha k with _ | _ <;> omega
    rw [ht ha, hf hb, ht hc']; linarith [ht hw (F w)]
  · rw [ht ha, hf hb, hf hc']; linarith
  · have hw : w = (fun _ ↦ 2) := funext fun k ↦ by
      rcases hb k with _ | _ <;> rcases hc' k with _ | _ <;> omega
    rw [hf ha, ht hb, ht hc']; linarith [ht hw (F w)]
  · rw [hf ha, ht hb, hf hc']; linarith
  · rw [hf ha, hf hb, ht hc']; linarith
  · rw [hf ha, hf hb, hf hc']; linarith

private lemma sgTupleMap_const_eq (m : ℕ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sgTupleMap (fun _ : Fin m ↦ i) x = sgVertex i + (1 / 2 : ℝ) ^ m • (x - sgVertex i) := by
  induction m with
  | zero => simp [sgTupleMap_def]
  | succ m ih =>
    rw [sgTupleMap_def, List.ofFn_succ, wordMap_cons, Function.comp_apply, ← sgTupleMap_def, ih,
      sgMap_apply]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pow_succ']; ring

private lemma tendsto_sgTriPerim_const (h : C(sierpinskiGasket, ℝ)) (i : Fin 3) :
    Filter.Tendsto (fun m : ℕ ↦ sgTriPerim (h.comp (sgSubMap (fun _ : Fin m ↦ i))))
      Filter.atTop (nhds 0) := by
  have hpt (j : Fin 3) :
      Filter.Tendsto (fun m : ℕ ↦ h (sgSubMap (fun _ : Fin m ↦ i) (sgVertexPt j)))
        Filter.atTop (nhds (h (sgVertexPt i))) := by
    refine (h.continuous.tendsto (sgVertexPt i)).comp (tendsto_subtype_rng.mpr ?_)
    have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hvec : Filter.Tendsto
        (fun m : ℕ ↦ sgVertex i + (1 / 2 : ℝ) ^ m • (sgVertex j - sgVertex i))
        Filter.atTop (nhds (sgVertex i + (0 : ℝ) • (sgVertex j - sgVertex i))) :=
      tendsto_const_nhds.add (hpow.smul_const _)
    simp only [zero_smul, add_zero] at hvec
    exact hvec.congr fun m ↦ (sgTupleMap_const_eq m i (sgVertex j)).symm
  have hdiff (j₁ j₂ : Fin 3) : Filter.Tendsto (fun m : ℕ ↦
      |h (sgSubMap (fun _ : Fin m ↦ i) (sgVertexPt j₁)) -
        h (sgSubMap (fun _ : Fin m ↦ i) (sgVertexPt j₂))|) Filter.atTop (nhds 0) := by
    simpa using ((hpt j₁).sub (hpt j₂)).abs
  simpa only [sgTriPerim, ContinuousMap.comp_apply, add_zero] using
    ((hdiff 0 1).add (hdiff 1 2)).add (hdiff 2 0)

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m ↦ ∑ a ∈ s, f a m) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    simpa [Finset.sum_insert hb] using (hf b (Finset.mem_insert_self b t)).add
      (ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

/-- At the upper endpoint $\beta = \frac{\log 3}{\log 2}$, every function in
$\mathcal{C}^{\log 3 / \log 2}(SG)$ is constant on the Sierpiński gasket. -/
theorem eq_constOscillationSpace_of_log_three_div_log_two
    (g : OscillationSpace (Real.log 3 / Real.log 2)) :
    g = constOscillationSpace (Real.log 3 / Real.log 2) (g.toContinuousMap (sgVertexPt 0)) := by
  have hbnd : BddAbove (Set.range fun n : ℕ ↦ sgLevelPerim n g.toContinuousMap) := by
    refine ⟨3 * sgOscSeminorm g, ?_⟩; rintro _ ⟨n, rfl⟩
    have h2 := div_sgOscWeight_le_sgOscSeminorm g n
    rw [sgOscWeight_log_three_div_log_two, div_one] at h2
    linarith [sgLevelPerim_le_three_mul_sgTotalOsc n g.toContinuousMap]
  have hperim_zero : ∀ n : ℕ, sgLevelPerim n g.toContinuousMap = 0 := by
    let M : ℝ := sSup (Set.range fun n : ℕ ↦ sgLevelPerim n g.toContinuousMap)
    have hM_le_zero : M ≤ 0 := by
      by_contra hM_pos; push Not at hM_pos
      rcases (lt_csSup_iff hbnd (Set.range_nonempty _)).mp
        (show (3 / 4 : ℝ) * M < M by linarith) with ⟨_, ⟨n, rfl⟩, hn⟩
      dsimp only at hn
      let err : ℕ → ℝ := fun m ↦ ∑ w : Fin n → Fin 3, ∑ i : Fin 3,
        sgTriPerim ((g.toContinuousMap.comp (sgSubMap w)).comp (sgSubMap (fun _ : Fin m ↦ i)))
      have herr : Filter.Tendsto err Filter.atTop (nhds 0) :=
        tendsto_sum_zero Finset.univ fun w _ ↦ tendsto_sum_zero Finset.univ fun i _ ↦
          tendsto_sgTriPerim_const (g.toContinuousMap.comp (sgSubMap w)) i
      rcases (Metric.tendsto_atTop.mp herr) _
        (show 0 < 2 * sgLevelPerim n g.toContinuousMap - M by linarith) with ⟨K, hK⟩
      let m : ℕ := max K 1
      have hd := hK m (le_max_left K 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sgTriPerim_nonneg _)] at hd
      have h2sum : 2 * sgLevelPerim n g.toContinuousMap ≤
          sgLevelPerim (n + m) g.toContinuousMap + err m := by
        rw [sgLevelPerim_add n m g.toContinuousMap, sgLevelPerim, Finset.mul_sum]
        dsimp only [err]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun w _ ↦
          two_mul_sgTriPerim_le (le_max_right K 1) (g.toContinuousMap.comp (sgSubMap w))
      linarith [le_csSup hbnd ⟨n + m, rfl⟩]
    exact fun n ↦ le_antisymm ((le_csSup hbnd ⟨n, rfl⟩).trans hM_le_zero)
      (Finset.sum_nonneg fun _ _ ↦ sgTriPerim_nonneg _)
  have hcell_eq {n : ℕ} (w : Fin n → Fin 3) (i j : Fin 3) :
      g.toContinuousMap (sgSubMap w (sgVertexPt i)) =
        g.toContinuousMap (sgSubMap w (sgVertexPt j)) := by
    have hw0 : sgTriPerim (g.toContinuousMap.comp (sgSubMap w)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ sgTriPerim_nonneg _).mp
        (hperim_zero n) w (Finset.mem_univ w)
    dsimp only [sgTriPerim, ContinuousMap.comp_apply] at hw0
    set a0 := g.toContinuousMap (sgSubMap w (sgVertexPt 0))
    set a1 := g.toContinuousMap (sgSubMap w (sgVertexPt 1))
    set a2 := g.toContinuousMap (sgSubMap w (sgVertexPt 2))
    have eq01 : a0 = a1 := sub_eq_zero.mp (abs_eq_zero.mp
      (by linarith [abs_nonneg (a0 - a1), abs_nonneg (a1 - a2), abs_nonneg (a2 - a0)]))
    have eq12 : a1 = a2 := sub_eq_zero.mp (abs_eq_zero.mp
      (by linarith [abs_nonneg (a0 - a1), abs_nonneg (a1 - a2), abs_nonneg (a2 - a0)]))
    fin_cases i <;> fin_cases j <;> simp [a0, a1, a2, eq01, eq12]
  have hverts (n : ℕ) : ∀ (w : Fin n → Fin 3) (i : Fin 3),
      g.toContinuousMap (sgSubMap w (sgVertexPt i)) = g.toContinuousMap (sgVertexPt 0) := by
    induction n with
    | zero =>
      intro w i
      have hsub (j : Fin 3) : sgSubMap w (sgVertexPt j) = sgVertexPt j := Subtype.ext rfl
      simpa only [hsub] using hcell_eq w i 0
    | succ n ih =>
      intro w i
      let u : Fin n → Fin 3 := fun k ↦ w k.castSucc
      let a : Fin 3 := w (Fin.last n)
      have hw_eq : w = Fin.append u (fun _ : Fin 1 ↦ a) := funext fun k ↦
        Fin.lastCases
          (by change w (Fin.last n) = Fin.append u _ (Fin.natAdd n 0); rw [Fin.append_right])
          (fun k' ↦ (Fin.append_left u (fun _ : Fin 1 ↦ a) k').symm) k
      calc g.toContinuousMap (sgSubMap w (sgVertexPt i))
          = g.toContinuousMap (sgSubMap w (sgVertexPt a)) := hcell_eq w i a
        _ = g.toContinuousMap (sgSubMap u (sgVertexPt a)) := by
            conv_lhs => rw [hw_eq, sgSubMap_append, sgSubMap_const_sgVertexPt]
        _ = g.toContinuousMap (sgVertexPt 0) := ih u a
  ext1; ext x; change g.toContinuousMap x = g.toContinuousMap (sgVertexPt 0); by_contra hne
  rcases Metric.continuousAt_iff.mp g.toContinuousMap.continuous.continuousAt _
    (abs_pos.mpr (sub_ne_zero.mpr hne)) with ⟨r, hr, hcont⟩
  have hx_cl : x.1 ∈ closure (⋃ N : ℕ, sgVertexSet N) := by
    rw [closure_allVertices_sierpinskiGasket]; exact x.2
  rcases Metric.mem_closure_iff.mp hx_cl r hr with ⟨v, hv_mem, hdist⟩
  rcases Set.mem_iUnion.mp hv_mem with ⟨N, hvN⟩
  rw [sgVertexSet_eq_iUnion_sgTupleMap] at hvN
  rcases Set.mem_iUnion.mp hvN with ⟨w, _, ⟨i, rfl⟩, rfl⟩
  have hval := hcont (show dist (sgSubMap w (sgVertexPt i)) x < r from
    dist_comm x.1 (sgTupleMap w (sgVertex i)) ▸ hdist)
  rw [Real.dist_eq, hverts N w i, abs_sub_comm] at hval; exact lt_irrefl _ hval

/-- Isometric linear equivalence $\mathcal{C}^{\log 3 / \log 2}(SG) \simeq_{\ell i} \mathbb{R}$
identifying the upper-endpoint oscillation Banach space with constant functions on $SG$. -/
noncomputable def oscillationSpaceEndpointLinearIsometryEquiv :
    OscillationSpace (Real.log 3 / Real.log 2) ≃ₗᵢ[ℝ] ℝ where
  toFun g := g.toContinuousMap (sgVertexPt 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := constOscillationSpace (Real.log 3 / Real.log 2) c
  left_inv g := (eq_constOscillationSpace_of_log_three_div_log_two g).symm
  right_inv _ := rfl
  norm_map' g := by
    let c := g.toContinuousMap (sgVertexPt 0)
    change ‖c‖ = ‖g‖
    rw [eq_constOscillationSpace_of_log_three_div_log_two g, norm_oscillationSpace_eq]
    have hsem : sgOscSeminorm (constOscillationSpace (Real.log 3 / Real.log 2) c) = 0 := by
      refine le_antisymm (sgOscSeminorm_le_iff.mpr fun n ↦ ?_) (sgOscSeminorm_nonneg _)
      have h0 : sgTotalOsc n (ContinuousMap.const sierpinskiGasket c) = 0 := by
        simpa using sgTotalOsc_add_const n 0 c
      change sgTotalOsc n (ContinuousMap.const sierpinskiGasket c) / _ ≤ 0; rw [h0, zero_div]
    have hunif : ‖(constOscillationSpace (Real.log 3 / Real.log 2) c).toContinuousMap‖ = ‖c‖ :=
      le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg c)).mpr fun _ ↦ le_rfl)
        ((ContinuousMap.const sierpinskiGasket c).norm_coe_le_norm (sgVertexPt 0))
    rw [hunif, hsem, add_zero]

/-- At $\beta = \frac{\log 3}{\log 2}$, $\mathcal{C}^{\log 3 / \log 2}(SG)$ is
finite-dimensional over $\mathbb{R}$. -/
theorem finiteDimensional_oscillationSpace_log_three_div_log_two :
    FiniteDimensional ℝ (OscillationSpace (Real.log 3 / Real.log 2)) :=
  Module.Finite.equiv oscillationSpaceEndpointLinearIsometryEquiv.toLinearEquiv.symm

/-- Dimension identity $\dim_{\mathbb{R}} \mathcal{C}^{\log 3 / \log 2}(SG) = 1$. -/
theorem finrank_oscillationSpace_log_three_div_log_two :
    Module.finrank ℝ (OscillationSpace (Real.log 3 / Real.log 2)) = 1 := by
  rw [oscillationSpaceEndpointLinearIsometryEquiv.toLinearEquiv.finrank_eq, Module.finrank_self]

end EndpointConstancy

end Papers.arxiv_2508_14436
