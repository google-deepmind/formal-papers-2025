module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Lazar, "A lattice point counting
   approach for the study of the number of self-avoiding walks on $\mathbb{Z}^{d}$",
   arXiv:2504.13093v2, https://arxiv.org/abs/2504.13093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13093.BumpMollifier
public import Papers.arxiv_2504_13093.InfiniteProducts
public import Papers.arxiv_2504_13093.MeanSquaredDisplacement
public import Papers.arxiv_2504_13093.PsiFourier
public import Papers.arxiv_2504_13093.UnimodularTransform

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Integral-Convolution Theorems, Volume-Term Disproof, and MSD Bridge

Formalization under standard Lean axioms of Theorems `\ref{main}` ($d = 2$) and `\ref{maind}`
(general dimension $d \ge 2$), Sections 3.4 and 4.2–4.3, and the closed-form Section 5
mean-squared-displacement bridge of Youssef Lazar's preprint `arXiv:2504.13093v2` (*"A lattice point
counting approach for the study of the number of self-avoiding walks on $\mathbb{Z}^{d}$"*).

## Main declarations

- **Ordered-pair enumeration & `iteratedPsiConv` (Section 3.4)**: `lastOrderedPair`,
  `orderedPairIndex`, `orderedPairEquivFin`, `orderedPairInit`, `orderedPairEquiv`,
  `prod_orderedPair_eq_prod_init_mul_last`, `iteratedPsiConv`, `iteratedPsiConv_one`,
  `fourierIntegral_psiProd_eq_iteratedPsiConv`.
- **Theorems `\ref{maind}` & `\ref{main}`**: `summable_mollified_iteratedPsiConv`,
  `sawCount_eq_tsum_mollified_iteratedPsiConv`, `tendsto_tsum_mollified_iteratedPsiConv`,
  `sawCount_two_eq_tsum_mollified_iteratedPsiConv`, `tendsto_tsum_mollified_iteratedPsiConv_two`,
  `quarter_lt_sqrt_two_sub_one`, `latticeMargin_one_quarter_pos`,
  `sawCount_two_one_eq_tsum_mollified_psiFourierFormula`.
- **Sections 4.2–4.3 ($U_n, V_n, W_n, I_n(v)$, volume term $I_n(0)$, splitting & disproof)**:
  `fourierTermI`, `volumeTermI`, `sectionFourU`, `sectionFourV`, `sectionFourW`,
  `pairConvIntegrand`, `sectionFourU_mul_sectionFourV_mul_sectionFourW`,
  `card_sectionFourU_indices`, `card_sectionFourV_indices`, `norm_pairConvIntegrand_le_zero`,
  `volumeTermI_eq_integral`, `volumeTermI_re_eq_integral`, `volumeTermI_im_eq_zero`,
  `volumeTermI_re_nonneg`, `volumeTermI_two_re_le`, `volumeTermI_two_zero_re_le`,
  `volumeTermI_two_zero_div_sawCount_tendsto_zero`, `volumeTermI_two_div_sawCount_tendsto_zero`,
  `volumeTermI_two_admissible_div_sawCount_tendsto_zero`,
  `not_tendsto_volumeTermI_two_div_sawCount_one`, `lInfBox`, `isClosed_lInfBox`,
  `measurableSet_lInfBox`, `integral_eq_add_compl_lInfBox`.
- **Section 5 closed-form MSD bridge**:
  `fourierIntegral_psiWeight_mul_psiProd_eq_conv_formula`,
  `fourierIntegral_psiWeight_mul_psiProd_eq_iteratedConvFin_formula`,
  `tendsto_tsum_mollified_conv_formula_eq_sawEndNormSqSum`,
  `tendsto_mollified_ratio_formula_eq_sawMeanSqDisplacement`,
  `tendsto_mollified_ratio_formula_two`.

## Source correspondence

- **Section 1.3 (Theorems `\ref{main}` & `\ref{maind}`) and Section 3.4**: `orderedPairEquiv`,
  `iteratedPsiConv`, `fourierIntegral_psiProd_eq_iteratedPsiConv`,
  `sawCount_eq_tsum_mollified_iteratedPsiConv`, `tendsto_tsum_mollified_iteratedPsiConv`,
  `sawCount_two_eq_tsum_mollified_iteratedPsiConv`, `tendsto_tsum_mollified_iteratedPsiConv_two`.
- **Section 1.3 Remark and Sections 4.2–4.3**: `fourierTermI`, `volumeTermI`, `sectionFourU`,
  `sectionFourV`, `sectionFourW`, `pairConvIntegrand`, `norm_pairConvIntegrand_le_zero`,
  `volumeTermI_eq_integral`, `volumeTermI_two_zero_div_sawCount_tendsto_zero`,
  `volumeTermI_two_div_sawCount_tendsto_zero`,
  `volumeTermI_two_admissible_div_sawCount_tendsto_zero`, `lInfBox`,
  `integral_eq_add_compl_lInfBox`.
- **Section 5**: `fourierIntegral_psiWeight_mul_psiProd_eq_conv_formula`,
  `fourierIntegral_psiWeight_mul_psiProd_eq_iteratedConvFin_formula`,
  `tendsto_tsum_mollified_conv_formula_eq_sawEndNormSqSum`,
  `tendsto_mollified_ratio_formula_eq_sawMeanSqDisplacement`,
  `tendsto_mollified_ratio_formula_two`.

## Formalization Notes

- In `arXiv:2504.13093v2`, the Remark following Theorem `\ref{main}` (p. 4) and Section 4.3
  (pp. 10–11) state that the $v = 0$ Poisson volume term $I_n(0)$ gives the leading asymptotic
  $c_n \sim I_n(0)$ on $\mathbb{Z}^2$. Here `volumeTermI_two_zero_div_sawCount_tendsto_zero`,
  `volumeTermI_two_div_sawCount_tendsto_zero`, and
  `volumeTermI_two_admissible_div_sawCount_tendsto_zero` prove that
  $I_{3(m+1)}(0) / c_{3(m+1)} \to 0$ exponentially fast as $m \to \infty$ at $\delta = 0$, for
  every fixed $0 \le \delta \le 1 / 100$, and along every admissible sequence
  $0 \le \delta_n < \sqrt{n^2 + 1} - n$.
- In Section 3.4 (p. 9) and Section 4.2 (p. 10) of `arXiv:2504.13093v2`, the displayed pair
  sums and products restrict to $1 \le j < k \le n - 1$ and $1 \le j \le n - 2$ (yielding
  $(n - 2)(n + 1) / 2$ variables), omitting the $j = 0$ pairs from $0 \le j < k \le n$. Including
  $j = 0$ gives $n(n + 1) / 2 - 1$ convolution variables, split into $n(n - 1) / 2$ pairs in
  `sectionFourU` and $n - 1$ pairs in `sectionFourV`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13093

open Filter MeasureTheory Metric Set Topology
open scoped FourierTransform Real

/-! ### Part 1: Canonical Enumeration of Ordered Pairs and `iteratedPsiConv` -/

private lemma triangular_pred_add {k : ℕ} (hk : 1 ≤ k) :
    k * (k - 1) / 2 + k = k * (k + 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmul : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
  rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by norm_num)]

private lemma one_le_triangular {n : ℕ} (hn : 1 ≤ n) : 1 ≤ n * (n + 1) / 2 := by
  have : 2 ≤ n * (n + 1) := by nlinarith
  omega

private lemma triangular_pred_add_pred {n : ℕ} (hn : 1 ≤ n) :
    n * (n - 1) / 2 + (n - 1) = n * (n + 1) / 2 - 1 := by
  have := triangular_pred_add hn; omega

private lemma delta_lt_half_of_lt_sqrt_sub {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) : δ < 1 / 2 := by
  have hlt : √((n : ℝ) ^ 2 + 1) < (n : ℝ) + 1 / 2 := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  linarith

/-- The final ordered pair `(n - 1, n)` in `OrderedPair n` for `1 ≤ n`. -/
def lastOrderedPair (n : ℕ) (hn : 1 ≤ n) : OrderedPair n :=
  ⟨(⟨n - 1, by omega⟩, Fin.last n), by simp [Fin.lt_def]; omega⟩

/-- First coordinate of `lastOrderedPair n hn`. -/
@[simp]
theorem lastOrderedPair_fst (n : ℕ) (hn : 1 ≤ n) :
    (lastOrderedPair n hn).1.1 = ⟨n - 1, by omega⟩ := rfl

/-- Second coordinate of `lastOrderedPair n hn`. -/
@[simp]
theorem lastOrderedPair_snd (n : ℕ) (hn : 1 ≤ n) :
    (lastOrderedPair n hn).1.2 = Fin.last n := rfl

/-- Colexicographic index `k * (k - 1) / 2 + j` of an ordered pair `(j, k)` in `OrderedPair n`. -/
def orderedPairIndex {n : ℕ} (p : OrderedPair n) : Fin (n * (n + 1) / 2) :=
  ⟨(p.1.2 : ℕ) * ((p.1.2 : ℕ) - 1) / 2 + (p.1.1 : ℕ), by
    have hjk : (p.1.1 : ℕ) < (p.1.2 : ℕ) := p.2
    have hk_pos : 1 ≤ (p.1.2 : ℕ) := by omega
    have hk_le : (p.1.2 : ℕ) ≤ n := Nat.le_of_lt_succ p.1.2.isLt
    have h1 : (p.1.2 : ℕ) * ((p.1.2 : ℕ) - 1) / 2 + (p.1.1 : ℕ) <
        (p.1.2 : ℕ) * ((p.1.2 : ℕ) + 1) / 2 := by
      rw [← triangular_pred_add hk_pos]; omega
    exact lt_of_lt_of_le h1
      (Nat.div_le_div_right (Nat.mul_le_mul hk_le (Nat.add_le_add_right hk_le 1)))⟩

private lemma orderedPairIndex_lt_of_snd_lt {n : ℕ} {a b : OrderedPair n}
    (hab : (a.1.2 : ℕ) < (b.1.2 : ℕ)) :
    (a.1.2 : ℕ) * ((a.1.2 : ℕ) - 1) / 2 + (a.1.1 : ℕ) <
      (b.1.2 : ℕ) * ((b.1.2 : ℕ) - 1) / 2 + (b.1.1 : ℕ) := by
  have ha_lt : (a.1.1 : ℕ) < (a.1.2 : ℕ) := a.2
  have ha_pos : 1 ≤ (a.1.2 : ℕ) := by omega
  have h1 : (a.1.2 : ℕ) * ((a.1.2 : ℕ) - 1) / 2 + (a.1.1 : ℕ) <
      (a.1.2 : ℕ) * ((a.1.2 : ℕ) + 1) / 2 := by
    rw [← triangular_pred_add ha_pos]; omega
  have h2 : (a.1.2 : ℕ) * ((a.1.2 : ℕ) + 1) ≤ (b.1.2 : ℕ) * ((b.1.2 : ℕ) - 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul hab (by omega)
  have h3 := Nat.div_le_div_right (c := 2) h2
  omega

/-- Injectivity of `orderedPairIndex`. -/
theorem orderedPairIndex_injective (n : ℕ) : Function.Injective (orderedPairIndex (n := n)) := by
  intro p q hpq
  have hval : (p.1.2 : ℕ) * ((p.1.2 : ℕ) - 1) / 2 + (p.1.1 : ℕ) =
      (q.1.2 : ℕ) * ((q.1.2 : ℕ) - 1) / 2 + (q.1.1 : ℕ) := congrArg Fin.val hpq
  have hk_eq : (p.1.2 : ℕ) = (q.1.2 : ℕ) := by
    rcases lt_trichotomy (p.1.2 : ℕ) (q.1.2 : ℕ) with hlt | heq | hgt
    · exact absurd hval (ne_of_lt (orderedPairIndex_lt_of_snd_lt hlt))
    · exact heq
    · exact absurd hval.symm (ne_of_lt (orderedPairIndex_lt_of_snd_lt hgt))
  have hj_eq : (p.1.1 : ℕ) = (q.1.1 : ℕ) := by rw [hk_eq] at hval; omega
  exact Subtype.ext (Prod.ext (Fin.ext hj_eq) (Fin.ext hk_eq))

/-- Canonical colexicographic equivalence `OrderedPair n ≃ Fin (n * (n + 1) / 2)` sending
`(j, k)` to `k * (k - 1) / 2 + j`. -/
noncomputable def orderedPairEquivFin (n : ℕ) : OrderedPair n ≃ Fin (n * (n + 1) / 2) :=
  Equiv.ofBijective (orderedPairIndex (n := n))
    ((Fintype.bijective_iff_injective_and_card (orderedPairIndex (n := n))).2
      ⟨orderedPairIndex_injective n, by rw [card_orderedPair, Fintype.card_fin]⟩)

/-- Explicit value of `orderedPairEquivFin n p`. -/
@[simp]
theorem orderedPairEquivFin_apply (n : ℕ) (p : OrderedPair n) :
    (orderedPairEquivFin n p : ℕ) = (p.1.2 : ℕ) * ((p.1.2 : ℕ) - 1) / 2 + (p.1.1 : ℕ) := rfl

/-- Under `orderedPairEquivFin n`, `lastOrderedPair n hn` maps to `n * (n + 1) / 2 - 1`. -/
theorem orderedPairEquivFin_last (n : ℕ) (hn : 1 ≤ n) :
    (orderedPairEquivFin n (lastOrderedPair n hn) : ℕ) = n * (n + 1) / 2 - 1 := by
  simp only [orderedPairEquivFin_apply, lastOrderedPair_fst, lastOrderedPair_snd, Fin.val_last]
  exact triangular_pred_add_pred hn

/-- Embedding of the `n * (n + 1) / 2 - 1` initial ordered pairs (all pairs other than
`lastOrderedPair n hn`) into `OrderedPair n`. -/
noncomputable def orderedPairInit (n : ℕ) (hn : 1 ≤ n) :
    Fin (n * (n + 1) / 2 - 1) ↪ OrderedPair n where
  toFun i := (orderedPairEquivFin n).symm ⟨i.1, by have := one_le_triangular hn; omega⟩
  inj' i j h := by
    have h' := (orderedPairEquivFin n).symm.injective h
    exact Fin.ext (by simpa [Fin.ext_iff] using h')

/-- Index of `orderedPairInit n hn i` under `orderedPairEquivFin n`. -/
theorem orderedPairEquivFin_init (n : ℕ) (hn : 1 ≤ n) (i : Fin (n * (n + 1) / 2 - 1)) :
    (orderedPairEquivFin n (orderedPairInit n hn i) : ℕ) = (i : ℕ) := by
  change ((orderedPairEquivFin n ((orderedPairEquivFin n).symm
    ⟨i.1, by have := one_le_triangular hn; omega⟩)) : ℕ) = i.1
  rw [(orderedPairEquivFin n).apply_symm_apply]

/-- Every initial pair `orderedPairInit n hn i` is distinct from `lastOrderedPair n hn`. -/
theorem orderedPairInit_ne_last (n : ℕ) (hn : 1 ≤ n) (i : Fin (n * (n + 1) / 2 - 1)) :
    orderedPairInit n hn i ≠ lastOrderedPair n hn := fun h ↦ by
  have hv := congrArg (fun p ↦ (orderedPairEquivFin n p : ℕ)) h
  rw [orderedPairEquivFin_init, orderedPairEquivFin_last] at hv; omega

/-- Canonical equivalence splitting `OrderedPair n` into `none` (`lastOrderedPair n hn`) and
`some i` (`orderedPairInit n hn i`). -/
noncomputable def orderedPairEquiv (n : ℕ) (hn : 1 ≤ n) :
    OrderedPair n ≃ Option (Fin (n * (n + 1) / 2 - 1)) where
  toFun p :=
    if h : (orderedPairEquivFin n p : ℕ) < n * (n + 1) / 2 - 1 then
      some ⟨(orderedPairEquivFin n p : ℕ), h⟩
    else none
  invFun
    | none => lastOrderedPair n hn
    | some i => orderedPairInit n hn i
  left_inv p := by
    dsimp only
    split_ifs with h
    · exact (orderedPairEquivFin n).injective (Fin.ext (orderedPairEquivFin_init n hn _))
    · refine (orderedPairEquivFin n).injective (Fin.ext ?_)
      have hlt : (orderedPairEquivFin n p : ℕ) < n * (n + 1) / 2 := (orderedPairEquivFin n p).isLt
      rw [orderedPairEquivFin_last]; omega
  right_inv x := by
    cases x with
    | none =>
      dsimp only
      have hnot : ¬ (orderedPairEquivFin n (lastOrderedPair n hn) : ℕ) < n * (n + 1) / 2 - 1 := by
        rw [orderedPairEquivFin_last]; omega
      exact dite_eq_right hnot
    | some i =>
      dsimp only
      have hlt : (orderedPairEquivFin n (orderedPairInit n hn i) : ℕ) < n * (n + 1) / 2 - 1 := by
        rw [orderedPairEquivFin_init]; exact i.isLt
      rw [dite_eq_left hlt]
      exact congrArg some (Fin.ext (orderedPairEquivFin_init n hn i))

/-- `orderedPairEquiv n hn` sends `lastOrderedPair n hn` to `none`. -/
@[simp]
theorem orderedPairEquiv_last (n : ℕ) (hn : 1 ≤ n) :
    orderedPairEquiv n hn (lastOrderedPair n hn) = none := by
  change (if h : _ then _ else none) = none
  have hnot : ¬ (orderedPairEquivFin n (lastOrderedPair n hn) : ℕ) < n * (n + 1) / 2 - 1 := by
    rw [orderedPairEquivFin_last]; omega
  exact dite_eq_right hnot

/-- Inverse of `orderedPairEquiv n hn` at `none` is `lastOrderedPair n hn`. -/
@[simp]
theorem orderedPairEquiv_symm_none (n : ℕ) (hn : 1 ≤ n) :
    (orderedPairEquiv n hn).symm none = lastOrderedPair n hn := rfl

/-- Inverse of `orderedPairEquiv n hn` at `some i` is `orderedPairInit n hn i`. -/
@[simp]
theorem orderedPairEquiv_symm_some (n : ℕ) (hn : 1 ≤ n) (i : Fin (n * (n + 1) / 2 - 1)) :
    (orderedPairEquiv n hn).symm (some i) = orderedPairInit n hn i := rfl

/-- Product over `OrderedPair n` factors as the product over `orderedPairInit n hn` times the
final pair `lastOrderedPair n hn`. -/
theorem prod_orderedPair_eq_prod_init_mul_last {α : Type*} [CommMonoid α]
    (n : ℕ) (hn : 1 ≤ n) (f : OrderedPair n → α) :
    (∏ p : OrderedPair n, f p) =
      (∏ i : Fin (n * (n + 1) / 2 - 1), f (orderedPairInit n hn i)) *
        f (lastOrderedPair n hn) := by
  rw [← (orderedPairEquiv n hn).symm.prod_comp f, Fintype.prod_option, mul_comm]; rfl

/-- Iterated frequency convolution of the closed-form Fourier transforms `psiFourierFormula d n δ`
across all ordered pairs `0 ≤ j < k ≤ n` in canonical colexicographic order, terminating at
`lastOrderedPair n hn = (n - 1, n)`. -/
noncomputable def iteratedPsiConv (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (v : EuclideanLatticeConfig d n) : ℂ :=
  iteratedConvFin
    (fun i : Fin (n * (n + 1) / 2 - 1) ↦
      psiFourierFormula d n δ (orderedPairInit n hn i).1.1 (orderedPairInit n hn i).1.2)
    (psiFourierFormula d n δ (lastOrderedPair n hn).1.1 (lastOrderedPair n hn).1.2) v

/-- Definitional unfolding lemma for `iteratedPsiConv`. -/
theorem iteratedPsiConv_def (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (v : EuclideanLatticeConfig d n) :
    iteratedPsiConv d n hn δ v =
      iteratedConvFin
        (fun i : Fin (n * (n + 1) / 2 - 1) ↦
          psiFourierFormula d n δ (orderedPairInit n hn i).1.1 (orderedPairInit n hn i).1.2)
        (psiFourierFormula d n δ (lastOrderedPair n hn).1.1 (lastOrderedPair n hn).1.2) v := rfl

/-- Base-case evaluation at `n = 1`: `iteratedPsiConv d 1 le_rfl δ v` reduces directly to the
single-pair formula `psiFourierFormula d 1 δ 0 1 v`. -/
theorem iteratedPsiConv_one (d : ℕ) (δ : ℝ) (v : EuclideanLatticeConfig d 1) :
    iteratedPsiConv d 1 le_rfl δ v = psiFourierFormula d 1 δ 0 1 v := rfl

/-- **Exact Fourier transform of `psiProd d n δ` as an iterated frequency convolution**
(Section 3.4): for `d ≥ 2`, `n ≥ 1`, and `0 ≤ δ < 1 / 2`,
`𝓕 (psiProd d n δ) v = iteratedPsiConv d n hn δ v`. -/
theorem fourierIntegral_psiProd_eq_iteratedPsiConv (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (v : EuclideanLatticeConfig d n) :
    𝓕 (psiProd d n δ) v = iteratedPsiConv d n hn δ v := by
  let f : Fin (n * (n + 1) / 2 - 1) → EuclideanLatticeConfig d n → ℂ :=
    fun i ↦ psiFactor d n δ (orderedPairInit n hn i).1.1 (orderedPairInit n hn i).1.2
  let g : EuclideanLatticeConfig d n → ℂ :=
    psiFactor d n δ (lastOrderedPair n hn).1.1 (lastOrderedPair n hn).1.2
  have hprod : psiProd d n δ = fun σ ↦ (∏ i : Fin (n * (n + 1) / 2 - 1), f i σ) * g σ :=
    funext fun σ ↦ prod_orderedPair_eq_prod_init_mul_last n hn
      (fun p ↦ psiFactor d n δ p.1.1 p.1.2 σ)
  rw [hprod, fourierIntegral_prod_eq_iteratedConvFin f g
    (fun i ↦ integrable_psiFactor d n δ hδ0 _ _ (orderedPairInit n hn i).2)
    (fun i ↦ memLp_two_psiFactor d n δ hδ0 _ _ (orderedPairInit n hn i).2)
    (fun i ↦ ⟨1, norm_psiFactor_le_one d n δ _ _⟩)
    (integrable_psiFactor d n δ hδ0 _ _ (lastOrderedPair n hn).2)
    (memLp_two_psiFactor d n δ hδ0 _ _ (lastOrderedPair n hn).2)
    ⟨1, norm_psiFactor_le_one d n δ _ _⟩ v, iteratedPsiConv_def]
  exact iteratedConvFin_congr
    (fun i ξ ↦ fourierIntegral_psiFactor hd hδ0 hδ1 (orderedPairInit n hn i).2 ξ)
    (fun ξ ↦ fourierIntegral_psiFactor hd hδ0 hδ1 (lastOrderedPair n hn).2 ξ) v

/-! ### Part 2: Main Theorems — Theorems `\ref{maind}` ($d \ge 2$) and `\ref{main}` ($d = 2$) -/

/-- **Summability of the mollified Fourier–convolution lattice series** for `d ≥ 2`, `n ≥ 1`,
`0 ≤ δ < 1 / 2`, and `0 < ε`. -/
theorem summable_mollified_iteratedPsiConv (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (ε : ℝ) (hε0 : 0 < ε) :
    Summable fun v : IntegerLatticeConfig d n ↦
      𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε0) (latticePt v) *
        iteratedPsiConv d n hn δ (latticePt v) :=
  (summable_fourier_mollified_lattice (ι := Fin d × Fin n) ε hε0
    (hasCompactSupport_psiProd d n δ hδ0) (integrable_psiProd d n δ hδ0)).congr fun v ↦ by
      rw [fourierIntegral_psiProd_eq_iteratedPsiConv d n hd hn δ hδ0 hδ1 (latticePt v)]

/-- **Theorem `\ref{maind}` (exact finite-`ε` mollified Poisson–convolution identity, $d \ge 2$)**:
for all `d ≥ 2`, `n ≥ 1`, `0 < δ < √(n^2 + 1) - n`, and `0 < ε ≤ latticeMargin n δ`, the exact
self-avoiding walk count `Combinatorics.sawCount d n` equals the mollified lattice series of
`iteratedPsiConv d n hn δ`. -/
theorem sawCount_eq_tsum_mollified_iteratedPsiConv (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ latticeMargin n δ) :
    ((Combinatorics.sawCount d n : ℕ) : ℂ) =
      ∑' v : IntegerLatticeConfig d n,
        𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε0) (latticePt v) *
          iteratedPsiConv d n hn δ (latticePt v) := by
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_lt_sqrt_sub hn hδ1
  rw [← tsum_mollified_fourier_psiProd_eq_sawCount d n hn δ hδ0 hδ1 ε hε0 hε1]
  exact tsum_congr fun v ↦ by
    rw [fourierIntegral_psiProd_eq_iteratedPsiConv d n hd hn δ hδ0.le hδ_half (latticePt v)]

/-- **Theorem `\ref{maind}` ($\varepsilon \to 0^+$ limit, $d \ge 2$)**: for all `d ≥ 2`, `n ≥ 1`,
and `0 < δ < √(n^2 + 1) - n`, the mollified Fourier–convolution lattice series converges to
`Combinatorics.sawCount d n` as `ε → 0⁺`. -/
theorem tendsto_tsum_mollified_iteratedPsiConv (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) :
    Filter.Tendsto
      (fun ε : ℝ ↦ if hε : 0 < ε then
        ∑' v : IntegerLatticeConfig d n,
          𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε) (latticePt v) *
            iteratedPsiConv d n hn δ (latticePt v)
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Combinatorics.sawCount d n : ℕ) : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.inter_mem
    (nhdsWithin_le_nhds (Iio_mem_nhds (latticeMargin_pos n hn δ hδ0 hδ1)))
    self_mem_nhdsWithin] with ε ⟨hε_lt, hε_pos⟩
  have hε0 : 0 < ε := hε_pos
  simp only [hε0, reduceDIte]
  exact sawCount_eq_tsum_mollified_iteratedPsiConv d n hd hn δ hδ0 hδ1 ε hε0 hε_lt.le

/-- **Theorem `\ref{main}` (exact finite-`ε` two-dimensional specialization, $d = 2$)**:
for all `n ≥ 1`, `0 < δ < √(n^2 + 1) - n`, and `0 < ε ≤ latticeMargin n δ`, the exact planar
self-avoiding walk count `Combinatorics.sawCount 2 n` equals the mollified lattice series of
`iteratedPsiConv 2 n hn δ`. -/
theorem sawCount_two_eq_tsum_mollified_iteratedPsiConv (n : ℕ) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ latticeMargin n δ) :
    ((Combinatorics.sawCount 2 n : ℕ) : ℂ) =
      ∑' v : IntegerLatticeConfig 2 n,
        𝓕 (complexMollifier (EuclideanLatticeConfig 2 n) ε hε0) (latticePt v) *
          iteratedPsiConv 2 n hn δ (latticePt v) :=
  sawCount_eq_tsum_mollified_iteratedPsiConv 2 n le_rfl hn δ hδ0 hδ1 ε hε0 hε1

/-- **Theorem `\ref{main}` ($\varepsilon \to 0^+$ limit, $d = 2$)**: for all `n ≥ 1` and
`0 < δ < √(n^2 + 1) - n`, the planar mollified Fourier–convolution lattice series converges to
`Combinatorics.sawCount 2 n` as `ε → 0⁺`. -/
theorem tendsto_tsum_mollified_iteratedPsiConv_two (n : ℕ) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) :
    Filter.Tendsto
      (fun ε : ℝ ↦ if hε : 0 < ε then
        ∑' v : IntegerLatticeConfig 2 n,
          𝓕 (complexMollifier (EuclideanLatticeConfig 2 n) ε hε) (latticePt v) *
            iteratedPsiConv 2 n hn δ (latticePt v)
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Combinatorics.sawCount 2 n : ℕ) : ℂ)) :=
  tendsto_tsum_mollified_iteratedPsiConv 2 n le_rfl hn δ hδ0 hδ1

/-- Admissible dilation witness for `n = 1`: `1 / 4 < √2 - 1`. -/
theorem quarter_lt_sqrt_two_sub_one : (1 / 4 : ℝ) < √2 - 1 := by
  have h : (5 / 4 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- Positivity of `latticeMargin 1 (1 / 4)`. -/
theorem latticeMargin_one_quarter_pos : 0 < latticeMargin 1 (1 / 4) :=
  latticeMargin_pos 1 le_rfl (1 / 4) (by norm_num) (by
    simpa [one_pow, one_add_one_eq_two] using quarter_lt_sqrt_two_sub_one)

/-- Explicit non-vacuity and base-case verification at `d = 2`, `n = 1`, `δ = 1 / 4`, and
`ε = latticeMargin 1 (1 / 4)`: the mollified Fourier lattice sum of `psiFourierFormula 2 1 (1 / 4)`
recovers `c_2(1) = 4`. -/
theorem sawCount_two_one_eq_tsum_mollified_psiFourierFormula :
    ((4 : ℕ) : ℂ) =
      ∑' v : IntegerLatticeConfig 2 1,
        𝓕 (complexMollifier (EuclideanLatticeConfig 2 1) (latticeMargin 1 (1 / 4))
            latticeMargin_one_quarter_pos) (latticePt v) *
          psiFourierFormula 2 1 (1 / 4) 0 1 (latticePt v) := by
  have h := sawCount_two_eq_tsum_mollified_iteratedPsiConv 1 le_rfl (1 / 4) (by norm_num)
    (by simpa [one_pow, one_add_one_eq_two] using quarter_lt_sqrt_two_sub_one)
    (latticeMargin 1 (1 / 4)) latticeMargin_one_quarter_pos le_rfl
  rw [Combinatorics.sawCount_one 2] at h
  simpa only [iteratedPsiConv_one] using h

/-! ### Part 3: Section 4.2–4.3 Factors, Volume Term $I_n(0)$, Splitting, and Disproof -/

/-- The Section 4.2 Fourier term `I_n(v)` at frequency `v`, defined as `iteratedPsiConv d n hn δ v`.
-/
noncomputable def fourierTermI (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (v : EuclideanLatticeConfig d n) : ℂ :=
  iteratedPsiConv d n hn δ v

/-- Definitional unfolding lemma for `fourierTermI`. -/
theorem fourierTermI_def (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (v : EuclideanLatticeConfig d n) :
    fourierTermI d n hn δ v = iteratedPsiConv d n hn δ v := rfl

/-- The Section 4.2–4.3 volume term `I_n(0)` corresponding to the `v = 0` frequency in Poisson
summation. -/
noncomputable def volumeTermI (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ) : ℂ :=
  iteratedPsiConv d n hn δ 0

/-- Definitional unfolding lemma for `volumeTermI`. -/
theorem volumeTermI_def (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ) :
    volumeTermI d n hn δ = iteratedPsiConv d n hn δ 0 := rfl

/-- Evaluating `fourierTermI` at `v = 0` gives `volumeTermI`. -/
@[simp]
theorem fourierTermI_zero (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ) :
    fourierTermI d n hn δ 0 = volumeTermI d n hn δ := rfl

/-- Section 4.2 product factor $U_n(\xi)$ over all ordered pairs `0 ≤ j < k ≤ n - 1` (initial pairs
with upper index `k ≠ n`). -/
noncomputable def sectionFourU (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (ξ : Fin (n * (n + 1) / 2 - 1) → EuclideanLatticeConfig d n) : ℂ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin (n * (n + 1) / 2 - 1) ↦
      (orderedPairInit n hn i).1.2 ≠ Fin.last n),
    psiFourierFormula d n δ (orderedPairInit n hn i).1.1 (orderedPairInit n hn i).1.2 (ξ i)

/-- Definitional unfolding lemma for `sectionFourU`. -/
theorem sectionFourU_def (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (ξ : Fin (n * (n + 1) / 2 - 1) → EuclideanLatticeConfig d n) :
    sectionFourU d n hn δ ξ =
      ∏ i ∈ Finset.univ.filter (fun i : Fin (n * (n + 1) / 2 - 1) ↦
          (orderedPairInit n hn i).1.2 ≠ Fin.last n),
        psiFourierFormula d n δ (orderedPairInit n hn i).1.1 (orderedPairInit n hn i).1.2 (ξ i) :=
  rfl

/-- Section 4.2 product factor $V_n(\xi)$ over all ordered pairs `0 ≤ j ≤ n - 2` with `k = n`
(initial pairs with upper index `k = n`). -/
noncomputable def sectionFourV (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (ξ : Fin (n * (n + 1) / 2 - 1) → EuclideanLatticeConfig d n) : ℂ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin (n * (n + 1) / 2 - 1) ↦
      (orderedPairInit n hn i).1.2 = Fin.last n),
    psiFourierFormula d n δ (orderedPairInit n hn i).1.1 (orderedPairInit n hn i).1.2 (ξ i)

/-- Definitional unfolding lemma for `sectionFourV`. -/
theorem sectionFourV_def (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (ξ : Fin (n * (n + 1) / 2 - 1) → EuclideanLatticeConfig d n) :
    sectionFourV d n hn δ ξ =
      ∏ i ∈ Finset.univ.filter (fun i : Fin (n * (n + 1) / 2 - 1) ↦
          (orderedPairInit n hn i).1.2 = Fin.last n),
        psiFourierFormula d n δ (orderedPairInit n hn i).1.1 (orderedPairInit n hn i).1.2 (ξ i) :=
  rfl

/-- Section 4.2 terminal convolution factor
$W_n(\xi, v) = \widehat{\psi_{n - 1, n}}\bigl(v - \sum_i \xi_i\bigr)$. -/
noncomputable def sectionFourW (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (v : EuclideanLatticeConfig d n)
    (ξ : Fin (n * (n + 1) / 2 - 1) → EuclideanLatticeConfig d n) : ℂ :=
  psiFourierFormula d n δ (lastOrderedPair n hn).1.1 (lastOrderedPair n hn).1.2
    (v - ∑ i : Fin (n * (n + 1) / 2 - 1), ξ i)

/-- Definitional unfolding lemma for `sectionFourW`. -/
theorem sectionFourW_def (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (v : EuclideanLatticeConfig d n)
    (ξ : Fin (n * (n + 1) / 2 - 1) → EuclideanLatticeConfig d n) :
    sectionFourW d n hn δ v ξ =
      psiFourierFormula d n δ (lastOrderedPair n hn).1.1 (lastOrderedPair n hn).1.2
        (v - ∑ i : Fin (n * (n + 1) / 2 - 1), ξ i) := rfl

/-- Full multivariate convolution integrand across all `n * (n + 1) / 2 - 1` initial pair variables
and the terminal factor at `lastOrderedPair n hn`. -/
noncomputable def pairConvIntegrand (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (v : EuclideanLatticeConfig d n)
    (ξ : Fin (n * (n + 1) / 2 - 1) → EuclideanLatticeConfig d n) : ℂ :=
  (∏ i : Fin (n * (n + 1) / 2 - 1),
    psiFourierFormula d n δ (orderedPairInit n hn i).1.1 (orderedPairInit n hn i).1.2 (ξ i)) *
  psiFourierFormula d n δ (lastOrderedPair n hn).1.1 (lastOrderedPair n hn).1.2
    (v - ∑ i : Fin (n * (n + 1) / 2 - 1), ξ i)

/-- Definitional unfolding lemma for `pairConvIntegrand`. -/
theorem pairConvIntegrand_def (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (v : EuclideanLatticeConfig d n)
    (ξ : Fin (n * (n + 1) / 2 - 1) → EuclideanLatticeConfig d n) :
    pairConvIntegrand d n hn δ v ξ =
      (∏ i : Fin (n * (n + 1) / 2 - 1),
        psiFourierFormula d n δ (orderedPairInit n hn i).1.1 (orderedPairInit n hn i).1.2 (ξ i)) *
      psiFourierFormula d n δ (lastOrderedPair n hn).1.1 (lastOrderedPair n hn).1.2
        (v - ∑ i : Fin (n * (n + 1) / 2 - 1), ξ i) := rfl

/-- **Section 4.2 factorization**: `U_n(ξ) * V_n(ξ) * W_n(ξ, v) = pairConvIntegrand d n hn δ v ξ`.
-/
theorem sectionFourU_mul_sectionFourV_mul_sectionFourW (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (v : EuclideanLatticeConfig d n)
    (ξ : Fin (n * (n + 1) / 2 - 1) → EuclideanLatticeConfig d n) :
    sectionFourU d n hn δ ξ * sectionFourV d n hn δ ξ * sectionFourW d n hn δ v ξ =
      pairConvIntegrand d n hn δ v ξ := by
  rw [sectionFourU_def, sectionFourV_def, sectionFourW_def, pairConvIntegrand_def]
  congr 1
  have hpart := Finset.prod_filter_mul_prod_filter_not
    (Finset.univ : Finset (Fin (n * (n + 1) / 2 - 1)))
    (fun i ↦ (orderedPairInit n hn i).1.2 = Fin.last n)
    (fun i ↦ psiFourierFormula d n δ
      (orderedPairInit n hn i).1.1 (orderedPairInit n hn i).1.2 (ξ i))
  rwa [mul_comm] at hpart

private lemma orderedPairInit_snd_ne_last_iff (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (n * (n + 1) / 2 - 1)) :
    (orderedPairInit n hn i).1.2 ≠ Fin.last n ↔ (i : ℕ) < n * (n - 1) / 2 := by
  set p := orderedPairInit n hn i
  have hidx : (p.1.2 : ℕ) * ((p.1.2 : ℕ) - 1) / 2 + (p.1.1 : ℕ) = (i : ℕ) := by
    simpa [p] using orderedPairEquivFin_init n hn i
  have hjk : (p.1.1 : ℕ) < (p.1.2 : ℕ) := p.2
  have hk_pos : 1 ≤ (p.1.2 : ℕ) := by omega
  have hk_le : (p.1.2 : ℕ) ≤ n := Nat.le_of_lt_succ p.1.2.isLt
  constructor
  · intro hne
    have hk_lt : (p.1.2 : ℕ) < n := lt_of_le_of_ne hk_le (fun heq ↦ hne (Fin.ext heq))
    have h1 : (p.1.2 : ℕ) * ((p.1.2 : ℕ) - 1) / 2 + (p.1.1 : ℕ) <
        (p.1.2 : ℕ) * ((p.1.2 : ℕ) + 1) / 2 := by
      rw [← triangular_pred_add hk_pos]; omega
    have h2 : (p.1.2 : ℕ) * ((p.1.2 : ℕ) + 1) ≤ n * (n - 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul hk_lt (by omega)
    have h3 := Nat.div_le_div_right (c := 2) h2
    omega
  · intro hlt heq
    have hk_eq : (p.1.2 : ℕ) = n := congrArg Fin.val heq
    rw [hk_eq] at hidx; omega

/-- Exact count of `U_n` pair indices (`0 ≤ j < k ≤ n - 1`): `n * (n - 1) / 2`. -/
theorem card_sectionFourU_indices (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun i : Fin (n * (n + 1) / 2 - 1) ↦
      (orderedPairInit n hn i).1.2 ≠ Fin.last n)).card = n * (n - 1) / 2 := by
  have hle : n * (n - 1) / 2 ≤ n * (n + 1) / 2 - 1 := by
    have := triangular_pred_add_pred hn; omega
  have hfilt : Finset.univ.filter (fun i : Fin (n * (n + 1) / 2 - 1) ↦
      (orderedPairInit n hn i).1.2 ≠ Fin.last n) =
      Finset.univ.filter (fun i : Fin (n * (n + 1) / 2 - 1) ↦ (i : ℕ) < n * (n - 1) / 2) := by
    ext i; simp [orderedPairInit_snd_ne_last_iff]
  rw [hfilt]
  have hcard :
      (Finset.univ.filter (fun i : Fin (n * (n + 1) / 2 - 1) ↦
        (i : ℕ) < n * (n - 1) / 2)).card = (Finset.range (n * (n - 1) / 2)).card :=
    Finset.card_bij (fun i _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  exact hcard.trans (Finset.card_range _)

/-- Exact count of `V_n` pair indices (`0 ≤ j ≤ n - 2`, `k = n`): `n - 1`. -/
theorem card_sectionFourV_indices (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun i : Fin (n * (n + 1) / 2 - 1) ↦
      (orderedPairInit n hn i).1.2 = Fin.last n)).card = n - 1 := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n * (n + 1) / 2 - 1))))
    (p := fun i ↦ (orderedPairInit n hn i).1.2 = Fin.last n)
  rw [card_sectionFourU_indices n hn, Finset.card_univ, Fintype.card_fin] at hsum
  have := triangular_pred_add_pred hn; omega

private lemma psiFourierFormula_at_zero_im {d n : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) {j k : Fin (n + 1)} (hjk : j < k) :
    (psiFourierFormula d n δ j k 0).im = 0 := by
  rw [← fourierIntegral_psiFactor hd hδ0 hδ1 hjk 0,
    fourierIntegral_psiFactor_at_zero hd hδ0 hδ1 hjk, Complex.ofReal_im]

private lemma psiFourierFormula_at_zero_re_nonneg {d n : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) {j k : Fin (n + 1)} (hjk : j < k) :
    0 ≤ (psiFourierFormula d n δ j k 0).re := by
  have h := norm_fourierIntegral_psiFactor_le_zero (d := d) (n := n) hδ0 hjk 0
  rw [fourierIntegral_psiFactor hd hδ0 hδ1 hjk 0] at h
  exact (norm_nonneg _).trans h

private lemma re_prod_of_im_eq_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (him : ∀ i ∈ s, (f i).im = 0) :
    (∏ i ∈ s, f i).re = ∏ i ∈ s, (f i).re := by
  have hcoe : (∏ i ∈ s, f i) = ((∏ i ∈ s, (f i).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i hi ↦ Complex.ext rfl (him i hi)
  rw [hcoe, Complex.ofReal_re]

/-- **Section 4.3 global-maximum bound for `pairConvIntegrand`**: for `d ≥ 2`, `n ≥ 1`, and
`0 ≤ δ < 1 / 2`, every factor of `pairConvIntegrand` attains its modulus maximum at the origin, so
`‖pairConvIntegrand d n hn δ v ξ‖ ≤ (pairConvIntegrand d n hn δ 0 0).re`. -/
theorem norm_pairConvIntegrand_le_zero (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (v : EuclideanLatticeConfig d n)
    (ξ : Fin (n * (n + 1) / 2 - 1) → EuclideanLatticeConfig d n) :
    ‖pairConvIntegrand d n hn δ v ξ‖ ≤ (pairConvIntegrand d n hn δ 0 0).re := by
  have hfac_le : ∀ (p : OrderedPair n) (η : EuclideanLatticeConfig d n),
      ‖psiFourierFormula d n δ p.1.1 p.1.2 η‖ ≤ (psiFourierFormula d n δ p.1.1 p.1.2 0).re := by
    intro p η
    rw [← fourierIntegral_psiFactor hd hδ0 hδ1 p.2 η,
      ← fourierIntegral_psiFactor hd hδ0 hδ1 p.2 0]
    exact norm_fourierIntegral_psiFactor_le_zero hδ0 p.2 η
  have hprod_le :
      (∏ i : Fin (n * (n + 1) / 2 - 1),
        ‖psiFourierFormula d n δ (orderedPairInit n hn i).1.1
          (orderedPairInit n hn i).1.2 (ξ i)‖) ≤
      ∏ i : Fin (n * (n + 1) / 2 - 1),
        (psiFourierFormula d n δ (orderedPairInit n hn i).1.1
          (orderedPairInit n hn i).1.2 0).re :=
    Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
      (fun i _ ↦ hfac_le (orderedPairInit n hn i) (ξ i))
  have hlast_le := hfac_le (lastOrderedPair n hn) (v - ∑ i, ξ i)
  have hzero_re : (pairConvIntegrand d n hn δ 0 0).re =
      (∏ i : Fin (n * (n + 1) / 2 - 1),
        (psiFourierFormula d n δ (orderedPairInit n hn i).1.1
          (orderedPairInit n hn i).1.2 0).re) *
      (psiFourierFormula d n δ (lastOrderedPair n hn).1.1
        (lastOrderedPair n hn).1.2 0).re := by
    rw [pairConvIntegrand_def]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero, Complex.mul_re]
    rw [psiFourierFormula_at_zero_im hd hδ0 hδ1 (lastOrderedPair n hn).2, mul_zero, sub_zero,
      re_prod_of_im_eq_zero]
    exact fun i _ ↦ psiFourierFormula_at_zero_im hd hδ0 hδ1 (orderedPairInit n hn i).2
  rw [pairConvIntegrand_def, norm_mul, norm_prod, hzero_re]
  exact mul_le_mul hprod_le hlast_le (norm_nonneg _)
    (Finset.prod_nonneg fun i _ ↦
      psiFourierFormula_at_zero_re_nonneg hd hδ0 hδ1 (orderedPairInit n hn i).2)

/-- **Volume-term integral representation**: `volumeTermI d n hn δ = ∫ σ, psiProd d n δ σ`
for `d ≥ 2`, `n ≥ 1`, and `0 ≤ δ < 1 / 2`. -/
theorem volumeTermI_eq_integral (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    volumeTermI d n hn δ = ∫ σ : EuclideanLatticeConfig d n, psiProd d n δ σ := by
  rw [volumeTermI_def, ← fourierIntegral_psiProd_eq_iteratedPsiConv d n hd hn δ hδ0 hδ1 0,
    Real.fourier_eq]
  exact integral_congr_ae (.of_forall fun σ ↦ by simp)

/-- Real part of `volumeTermI d n hn δ` as the real Lebesgue integral of `(psiProd d n δ).re`. -/
theorem volumeTermI_re_eq_integral (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    (volumeTermI d n hn δ).re = ∫ σ : EuclideanLatticeConfig d n, (psiProd d n δ σ).re := by
  rw [volumeTermI_eq_integral d n hd hn δ hδ0 hδ1]
  simpa using (Complex.reCLM.integral_comp_comm (integrable_psiProd d n δ hδ0)).symm

/-- `volumeTermI d n hn δ` is purely real (`im = 0`) for `d ≥ 2`, `n ≥ 1`, `0 ≤ δ < 1 / 2`. -/
theorem volumeTermI_im_eq_zero (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    (volumeTermI d n hn δ).im = 0 := by
  rw [volumeTermI_eq_integral d n hd hn δ hδ0 hδ1]
  have him := (Complex.imCLM.integral_comp_comm (integrable_psiProd d n δ hδ0)).symm
  change (∫ σ : EuclideanLatticeConfig d n, psiProd d n δ σ).im = 0
  rw [show (∫ σ : EuclideanLatticeConfig d n, psiProd d n δ σ).im =
      ∫ σ : EuclideanLatticeConfig d n, (psiProd d n δ σ).im from him]
  exact integral_eq_zero_of_ae (.of_forall fun σ ↦ by
    rcases psiProd_eq_zero_or_one d n δ σ with h | h <;> simp [h])

/-- Nonnegativity of `(volumeTermI d n hn δ).re` for `d ≥ 2`, `n ≥ 1`, and `0 ≤ δ < 1 / 2`. -/
theorem volumeTermI_re_nonneg (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    0 ≤ (volumeTermI d n hn δ).re := by
  rw [volumeTermI_re_eq_integral d n hd hn δ hδ0 hδ1]
  exact integral_nonneg fun σ ↦ by rcases psiProd_eq_zero_or_one d n δ σ with h | h <;> simp [h]

/-- Two-dimensional volume upper bound for `volumeTermI 2 n hn δ` when `0 ≤ δ < 1 / 2`. -/
theorem volumeTermI_two_re_le (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    (volumeTermI 2 n hn δ).re ≤ (Real.pi * ((1 + δ) ^ 2 - (1 / 2 - δ) ^ 2)) ^ n := by
  rw [volumeTermI_re_eq_integral 2 n le_rfl hn δ hδ0 hδ1]
  exact volume_psiProd_two_le n δ hδ0 hδ1

/-- Two-dimensional volume upper bound at `δ = 0`:
`(volumeTermI 2 n hn 0).re ≤ (3 * Real.pi / 4) ^ n`. -/
theorem volumeTermI_two_zero_re_le (n : ℕ) (hn : 1 ≤ n) :
    (volumeTermI 2 n hn 0).re ≤ (3 * Real.pi / 4) ^ n := by
  rw [volumeTermI_re_eq_integral 2 n le_rfl hn 0 le_rfl (by norm_num)]
  exact volume_psiProd_two_zero_le n

/-- **Disproof of Remark after Theorem `\ref{main}` & Section 4.3 at `δ = 0`**:
the `v = 0` volume term decays exponentially relative to `sawCount 2 n`, so `c_n ~ I_n(0)` fails
along `n = 3 * (m + 1)`. -/
theorem volumeTermI_two_zero_div_sawCount_tendsto_zero :
    Filter.Tendsto
      (fun m : ℕ ↦
        (volumeTermI 2 (3 * (m + 1)) (by omega) 0).re /
          (Combinatorics.sawCount 2 (3 * (m + 1)) : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ratio_three_pi_div_four_pow_div_sawCount_tendsto_zero.comp (tendsto_add_atTop_nat 1))
    (fun m ↦ div_nonneg (volumeTermI_re_nonneg 2 (3 * (m + 1)) le_rfl (by omega) 0 le_rfl
      (by norm_num)) (Nat.cast_nonneg _))
    (fun m ↦ div_le_div_of_nonneg_right (volumeTermI_two_zero_re_le (3 * (m + 1)) (by omega))
      (Nat.cast_nonneg _))

private lemma thirtyNine_pi_div_fifty_cubed_lt_fifteen : (39 * Real.pi / 50) ^ 3 < 15 := by
  calc (39 * Real.pi / 50) ^ 3
      < (39 * (3.15 : ℝ) / 50) ^ 3 := by gcongr; exact Real.pi_lt_d2
    _ < 15 := by norm_num

private lemma volumeTermI_two_div_sawCount_le_ratio (m : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100) :
    (volumeTermI 2 (3 * (m + 1)) (by omega) δ).re /
      (Combinatorics.sawCount 2 (3 * (m + 1)) : ℝ) ≤
      ((39 * Real.pi / 50) ^ 3 / 15) ^ (m + 1) := by
  have hdiff : (1 + δ) ^ 2 - (1 / 2 - δ) ^ 2 = 3 / 4 + 3 * δ := by ring
  have hbase : Real.pi * ((1 + δ) ^ 2 - (1 / 2 - δ) ^ 2) ≤ 39 * Real.pi / 50 := by
    rw [hdiff]; nlinarith [Real.pi_pos]
  have hbase_nn : 0 ≤ Real.pi * ((1 + δ) ^ 2 - (1 / 2 - δ) ^ 2) := by
    rw [hdiff]; positivity [Real.pi_pos]
  have hvol : (volumeTermI 2 (3 * (m + 1)) (by omega) δ).re ≤
      (39 * Real.pi / 50) ^ (3 * (m + 1)) :=
    (volumeTermI_two_re_le (3 * (m + 1)) (by omega) δ hδ0 (by linarith)).trans
      (pow_le_pow_left₀ hbase_nn hbase _)
  calc (volumeTermI 2 (3 * (m + 1)) (by omega) δ).re /
        (Combinatorics.sawCount 2 (3 * (m + 1)) : ℝ)
      ≤ (39 * Real.pi / 50) ^ (3 * (m + 1)) /
          (Combinatorics.sawCount 2 (3 * (m + 1)) : ℝ) :=
        div_le_div_of_nonneg_right hvol (Nat.cast_nonneg _)
    _ ≤ (39 * Real.pi / 50) ^ (3 * (m + 1)) / (15 : ℝ) ^ (m + 1) := by
        gcongr; exact_mod_cast fifteen_pow_le_sawCount_two (m + 1)
    _ = ((39 * Real.pi / 50) ^ 3 / 15) ^ (m + 1) := by rw [pow_mul, ← div_pow]

/-- **Disproof of Section 4.3 volume-term asymptotic for small positive dilation**: for any fixed
`0 ≤ δ ≤ 1 / 100`, `I_{3(m+1)}^{(\delta)}(0) / c_{3(m+1)} → 0` exponentially fast as `m → ∞`. -/
theorem volumeTermI_two_div_sawCount_tendsto_zero {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (volumeTermI 2 (3 * (m + 1)) (by omega) δ).re /
          (Combinatorics.sawCount 2 (3 * (m + 1)) : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity [Real.pi_pos])
      ((div_lt_one (by norm_num : (0 : ℝ) < 15)).mpr
        thirtyNine_pi_div_fifty_cubed_lt_fifteen)).comp (tendsto_add_atTop_nat 1))
    (fun m ↦ div_nonneg (volumeTermI_re_nonneg 2 (3 * (m + 1)) le_rfl (by omega) δ hδ0
      (by linarith)) (Nat.cast_nonneg _))
    (fun m ↦ volumeTermI_two_div_sawCount_le_ratio m hδ0 hδ1)

/-- **Disproof of Section 4.3 volume-term asymptotic along every admissible dilation sequence**:
for any sequence `δ : ℕ → ℝ` satisfying `0 ≤ δ n < √(n^2 + 1) - n` for all `n ≥ 1`, the ratio
`I_{3(m+1)}^{(\delta_{3(m+1)})}(0) / c_{3(m+1)}` converges to `0` as `m → ∞`. -/
theorem volumeTermI_two_admissible_div_sawCount_tendsto_zero
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 1 ≤ n → 0 ≤ δ n)
    (hδ1 : ∀ n, 1 ≤ n → δ n < √((n : ℝ) ^ 2 + 1) - n) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (volumeTermI 2 (3 * (m + 1)) (by omega) (δ (3 * (m + 1)))).re /
          (Combinatorics.sawCount 2 (3 * (m + 1)) : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity [Real.pi_pos])
      ((div_lt_one (by norm_num : (0 : ℝ) < 15)).mpr
        thirtyNine_pi_div_fifty_cubed_lt_fifteen)).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun m ↦ div_nonneg
      (volumeTermI_re_nonneg 2 (3 * (m + 1)) le_rfl (by omega) (δ (3 * (m + 1)))
        (hδ0 _ (by omega)) (delta_lt_half_of_lt_sqrt_sub (by omega) (hδ1 _ (by omega))))
      (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 33] with m hm
  have hn100 : (100 : ℝ) ≤ (3 * (m + 1) : ℕ) := by exact_mod_cast (by omega : 100 ≤ 3 * (m + 1))
  have hsqrt : √(((3 * (m + 1) : ℕ) : ℝ) ^ 2 + 1) < ((3 * (m + 1) : ℕ) : ℝ) + 1 / 100 :=
    (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
  exact volumeTermI_two_div_sawCount_le_ratio m (hδ0 _ (by omega))
    (by linarith [hδ1 (3 * (m + 1)) (by omega)])

/-- Explicit negation of `c_n ~ I_n(0)` on $\mathbb{Z}^2$: for any `0 ≤ δ ≤ 1 / 100`, the ratio
`I_{3(m+1)}^{(\delta)}(0) / c_{3(m+1)}` cannot tend to `1`. -/
theorem not_tendsto_volumeTermI_two_div_sawCount_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100) :
    ¬ Filter.Tendsto
      (fun m : ℕ ↦
        (volumeTermI 2 (3 * (m + 1)) (by omega) δ).re /
          (Combinatorics.sawCount 2 (3 * (m + 1)) : ℝ))
      Filter.atTop (nhds 1) := fun h1 ↦
  zero_ne_one (tendsto_nhds_unique (volumeTermI_two_div_sawCount_tendsto_zero hδ0 hδ1) h1)

/-- The $\ell^\infty$ box `{ξ | ∀ i p, |ξ i p| ≤ ρ}` in the Section 4.3 integral splitting. -/
def lInfBox (d n M : ℕ) (ρ : ℝ) : Set (Fin M → EuclideanLatticeConfig d n) :=
  {ξ | ∀ (i : Fin M) (p : Fin d × Fin n), |ξ i p| ≤ ρ}

/-- Membership characterization for `lInfBox d n M ρ`. -/
@[simp]
theorem mem_lInfBox_iff (d n M : ℕ) (ρ : ℝ)
    (ξ : Fin M → EuclideanLatticeConfig d n) :
    ξ ∈ lInfBox d n M ρ ↔ ∀ (i : Fin M) (p : Fin d × Fin n), |ξ i p| ≤ ρ := Iff.rfl

/-- `lInfBox d n M ρ` is closed in `Fin M → EuclideanLatticeConfig d n`. -/
theorem isClosed_lInfBox (d n M : ℕ) (ρ : ℝ) : IsClosed (lInfBox d n M ρ) := by
  have heq : lInfBox d n M ρ =
      ⋂ (i : Fin M) (p : Fin d × Fin n),
        (fun ξ : Fin M → EuclideanLatticeConfig d n ↦ |ξ i p|) ⁻¹' Set.Iic ρ := by
    ext ξ; simp [lInfBox]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun p ↦ isClosed_Iic.preimage
    (continuous_abs.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d × Fin n ↦ ℝ) p).comp (continuous_apply i)))

/-- `lInfBox d n M ρ` is Borel measurable. -/
theorem measurableSet_lInfBox (d n M : ℕ) (ρ : ℝ) : MeasurableSet (lInfBox d n M ρ) :=
  (isClosed_lInfBox d n M ρ).measurableSet

/-- **Section 4.3 integral splitting**: any Lebesgue-integrable function `F` on
`Fin M → EuclideanLatticeConfig d n` splits cleanly into its integral over `lInfBox d n M ρ` and
its complement. -/
theorem integral_eq_add_compl_lInfBox {d n M : ℕ} (ρ : ℝ)
    {F : (Fin M → EuclideanLatticeConfig d n) → ℂ} (hF : Integrable F volume) :
    ∫ ξ, F ξ = (∫ ξ in lInfBox d n M ρ, F ξ) + (∫ ξ in (lInfBox d n M ρ)ᶜ, F ξ) :=
  (MeasureTheory.integral_add_compl (measurableSet_lInfBox d n M ρ) hF).symm

/-! ### Part 4: Bridge to Section 5 — Mean Squared Displacement via Closed-Form Convolutions -/

/-- **Closed-form frequency-convolution identity for `psiWeight * psiProd`** (Section 5 bridge):
for `d ≥ 2`, `n ≥ 1`, and `0 ≤ δ < 1 / 2`, the Fourier transform of
`psiWeight d n δ * psiProd d n δ` equals the binary frequency convolution of
`psiWeightFourierFormula d n δ` with `iteratedPsiConv d n hn δ`. -/
theorem fourierIntegral_psiWeight_mul_psiProd_eq_conv_formula (d n : ℕ) (hd : 2 ≤ d)
    (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (v : EuclideanLatticeConfig d n) :
    𝓕 (fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ) v =
      freqConv (psiWeightFourierFormula d n δ) (iteratedPsiConv d n hn δ) v := by
  rw [fourierIntegral_psiWeight_mul_psiProd d n δ hδ0 v]
  exact freqConv_congr
    (fun ξ ↦ fourierIntegral_psiWeight d n hn δ hδ0 ξ)
    (fun ξ ↦ fourierIntegral_psiProd_eq_iteratedPsiConv d n hd hn δ hδ0 hδ1 ξ) v

/-- Fully unfolded iterated-convolution form of
`fourierIntegral_psiWeight_mul_psiProd_eq_conv_formula`, placing `psiWeightFourierFormula d n δ` at
the head of `iteratedConvFin`. -/
theorem fourierIntegral_psiWeight_mul_psiProd_eq_iteratedConvFin_formula (d n : ℕ) (hd : 2 ≤ d)
    (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (v : EuclideanLatticeConfig d n) :
    𝓕 (fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ) v =
      iteratedConvFin
        (Fin.cons (psiWeightFourierFormula d n δ)
          (fun i : Fin (n * (n + 1) / 2 - 1) ↦
            psiFourierFormula d n δ (orderedPairInit n hn i).1.1 (orderedPairInit n hn i).1.2))
        (psiFourierFormula d n δ (lastOrderedPair n hn).1.1 (lastOrderedPair n hn).1.2) v := by
  rw [fourierIntegral_psiWeight_mul_psiProd_eq_conv_formula d n hd hn δ hδ0 hδ1 v,
    iteratedConvFin_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]; rfl

/-- **Section 5 numerator limit in closed-form Fourier convolution notation**: for `d ≥ 2`, `n ≥ 1`,
and `0 < δ < √(n^2 + 1) - n`, the mollified lattice series of
`freqConv (psiWeightFourierFormula d n δ) (iteratedPsiConv d n hn δ)` converges to
`sawEndNormSqSum d n` as `ε → 0⁺`. -/
theorem tendsto_tsum_mollified_conv_formula_eq_sawEndNormSqSum (d n : ℕ) (hd : 2 ≤ d)
    (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) :
    Filter.Tendsto
      (fun ε : ℝ ↦ if hε : 0 < ε then
        ∑' v : IntegerLatticeConfig d n,
          𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε) (latticePt v) *
            freqConv (psiWeightFourierFormula d n δ) (iteratedPsiConv d n hn δ) (latticePt v)
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((sawEndNormSqSum d n : ℝ) : ℂ)) := by
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_lt_sqrt_sub hn hδ1
  refine (tendsto_tsum_mollified_fourier_psiWeight_mul_psiProd d n hn δ hδ0 hδ1).congr fun ε ↦ ?_
  split_ifs with hε
  · exact tsum_congr fun v ↦ by
      rw [fourierIntegral_psiWeight_mul_psiProd_eq_conv_formula d n hd hn δ hδ0.le hδ_half]
  · rfl

/-- **Section 5 closed-form Fourier-convolution quotient limit for `sawMeanSqDisplacement d n`**
(general dimension $d \ge 2$): for `d ≥ 2`, `n ≥ 1`, and `0 < δ < √(n^2 + 1) - n`, the quotient of
mollified lattice series built from
`freqConv (psiWeightFourierFormula d n δ) (iteratedPsiConv d n hn δ)` and
`iteratedPsiConv d n hn δ` converges to `sawMeanSqDisplacement d n` as `ε → 0⁺`. -/
theorem tendsto_mollified_ratio_formula_eq_sawMeanSqDisplacement (d n : ℕ) (hd : 2 ≤ d)
    (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) :
    Filter.Tendsto
      (fun ε : ℝ ↦ if hε : 0 < ε then
        (∑' v : IntegerLatticeConfig d n,
          𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε) (latticePt v) *
            freqConv (psiWeightFourierFormula d n δ) (iteratedPsiConv d n hn δ) (latticePt v)) /
        (∑' v : IntegerLatticeConfig d n,
          𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε) (latticePt v) *
            iteratedPsiConv d n hn δ (latticePt v))
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((sawMeanSqDisplacement d n : ℝ) : ℂ)) := by
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_lt_sqrt_sub hn hδ1
  refine (tendsto_mollified_ratio_eq_sawMeanSqDisplacement d n (by omega) hn δ hδ0 hδ1).congr
    fun ε ↦ ?_
  split_ifs with hε
  · congr 1
    · exact tsum_congr fun v ↦ by
        rw [fourierIntegral_psiWeight_mul_psiProd_eq_conv_formula d n hd hn δ hδ0.le hδ_half]
    · exact tsum_congr fun v ↦ by
        rw [fourierIntegral_psiProd_eq_iteratedPsiConv d n hd hn δ hδ0.le hδ_half]
  · rfl

/-- **Two-dimensional specialization ($d = 2$) of the Section 5 closed-form Fourier-convolution
quotient limit** for the planar self-avoiding walk mean squared displacement. -/
theorem tendsto_mollified_ratio_formula_two (n : ℕ) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) :
    Filter.Tendsto
      (fun ε : ℝ ↦ if hε : 0 < ε then
        (∑' v : IntegerLatticeConfig 2 n,
          𝓕 (complexMollifier (EuclideanLatticeConfig 2 n) ε hε) (latticePt v) *
            freqConv (psiWeightFourierFormula 2 n δ) (iteratedPsiConv 2 n hn δ) (latticePt v)) /
        (∑' v : IntegerLatticeConfig 2 n,
          𝓕 (complexMollifier (EuclideanLatticeConfig 2 n) ε hε) (latticePt v) *
            iteratedPsiConv 2 n hn δ (latticePt v))
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((sawMeanSqDisplacement 2 n : ℝ) : ℂ)) :=
  tendsto_mollified_ratio_formula_eq_sawMeanSqDisplacement 2 n le_rfl hn δ hδ0 hδ1

end Papers.arxiv_2504_13093
