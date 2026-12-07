module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "Analysis of Semantic Communication for Logic-based Hypothesis Deduction",
   arXiv:2508.21755 (v2), https://arxiv.org/abs/2508.21755v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2508_21755.FOLWorld

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Node-to-Node Semantic Communication, Hintikka Posterior, and Stirling Asymptotic Reduction

Formalizes Section IV of Saz, Xiong, and Fekri, *Analysis of Semantic Communication for
Logic-based Hypothesis Deduction* (`arXiv:2508.21755v2`, `main.tex:224-305`):

- **SCLD message selection and MAP deduction (Eqs. 6–8, `main.tex:230-245`)**:
  `IsSCLDOptimalMessage`, `exists_isSCLDOptimalMessage`, `isSCLDOptimalMessage_contInfo_iff`,
  `widthKLDiv` (bridged to `InformationTheory.discreteKLDiv`), `IsMAPHypothesis`,
  `isMAPHypothesis_iff_min_contInfo`, `isMAPHypothesis_inductiveLogicalProb_iff`, and
  `exists_isMAPHypothesis_inductiveLogicalProb`.
- **Bayes' rule, Pochhammer symbol, and Hintikka posterior (Eqs. 9–12, `main.tex:247-279`)**:
  `totalAttributiveConstituentCount`,
  `totalAttributiveConstituentCount_eq_natCard_attributiveIndex`, `bayesPosterior`,
  `sum_compatibleSubsets_hintikkaUnnormWeight`, `hintikkaPosterior_eq_bayesPosterior`,
  `pochhammer`, `realPochhammer`, `hintikkaUnnormWeight`, `hintikkaNormDenom`,
  `hintikkaPosterior`, and `hintikkaPosterior_eq_inv_sum`.
- **Stirling asymptotic reduction (Eqs. 13 & 17, `main.tex:282-302, 322-325`)**:
  `stirlingPochhammer`, `approxExponent`, `approxCoeff`, `approxPosterior`,
  `hintikkaPosterior_stirling_eq_approxPosterior`, `stirlingGammaForm`,
  `tendsto_Gamma_div_stirlingGammaForm`, `tendsto_realPochhammer_div_stirlingPochhammer`,
  `tendsto_pochhammer_div_stirlingPochhammer`, quantitative bounds
  `le_hintikkaPosterior_div_approxPosterior` / `hintikkaPosterior_div_approxPosterior_le`, and
  `tendsto_hintikkaPosterior_div_approxPosterior`.

## Main declarations

- `Papers.arxiv_2508_21755.IsSCLDOptimalMessage`,
  `Papers.arxiv_2508_21755.exists_isSCLDOptimalMessage`,
  `Papers.arxiv_2508_21755.isSCLDOptimalMessage_contInfo_iff`,
  `Papers.arxiv_2508_21755.widthKLDiv`, `Papers.arxiv_2508_21755.IsMAPHypothesis`,
  `Papers.arxiv_2508_21755.isMAPHypothesis_inductiveLogicalProb_iff`,
  `Papers.arxiv_2508_21755.exists_isMAPHypothesis_inductiveLogicalProb`
- `Papers.arxiv_2508_21755.totalAttributiveConstituentCount`,
  `Papers.arxiv_2508_21755.totalAttributiveConstituentCount_eq_natCard_attributiveIndex`,
  `Papers.arxiv_2508_21755.bayesPosterior`, `Papers.arxiv_2508_21755.pochhammer`,
  `Papers.arxiv_2508_21755.realPochhammer`, `Papers.arxiv_2508_21755.hintikkaPosterior`,
  `Papers.arxiv_2508_21755.hintikkaPosterior_eq_bayesPosterior`
- `Papers.arxiv_2508_21755.stirlingPochhammer`, `Papers.arxiv_2508_21755.approxExponent`,
  `Papers.arxiv_2508_21755.approxCoeff`, `Papers.arxiv_2508_21755.approxPosterior`,
  `Papers.arxiv_2508_21755.hintikkaPosterior_stirling_eq_approxPosterior`,
  `Papers.arxiv_2508_21755.tendsto_hintikkaPosterior_div_approxPosterior`
-/

public section

namespace Papers.arxiv_2508_21755

open scoped BigOperators

section NodeToNodeFramework

variable {M H : Type*}

/-- **Equation (6) (SCLD cont-information message selection rule, `main.tex:230-232`)**:
$\varphi_t^* \in \argmax_{\varphi \in \mathcal{E}_t \setminus \{\varphi_1, \dots, \varphi_{t-1}\},
|\varphi| \le B} \mathrm{cont}(\varphi, \mathcal{E}_r \land \bigwedge_{z=1}^{t-1} \varphi_z)$. -/
def IsSCLDOptimalMessage (avail : Set M) (sent : Set M) (size : M → ℝ) (B : ℝ)
    (contScore : M → ℝ) (gStar : M) : Prop :=
  gStar ∈ avail \ sent ∧ size gStar ≤ B ∧
    ∀ g ∈ avail \ sent, size g ≤ B → contScore g ≤ contScore gStar

/-- Definitional unfolding of `IsSCLDOptimalMessage`. -/
theorem isSCLDOptimalMessage_iff (avail : Set M) (sent : Set M) (size : M → ℝ) (B : ℝ)
    (contScore : M → ℝ) (gStar : M) :
    IsSCLDOptimalMessage avail sent size B contScore gStar ↔
      gStar ∈ avail \ sent ∧ size gStar ≤ B ∧
        ∀ g ∈ avail \ sent, size g ≤ B → contScore g ≤ contScore gStar :=
  Iff.rfl

/-- Since $\mathrm{cont}(g; e) = 1 - c(g, e)$, maximizing cont-information over budget-feasible
messages is equivalent to minimizing the inductive confirmation $c(g, e)$ with respect to prior
receiver evidence. -/
theorem isSCLDOptimalMessage_iff_min_confirmation (avail : Set M) (sent : Set M)
    (size : M → ℝ) (B : ℝ) (confScore : M → ℝ) (gStar : M) :
    IsSCLDOptimalMessage avail sent size B (fun g ↦ contInfoOfProb (confScore g)) gStar ↔
      gStar ∈ avail \ sent ∧ size gStar ≤ B ∧
        ∀ g ∈ avail \ sent, size g ≤ B → confScore gStar ≤ confScore g := by
  simp only [isSCLDOptimalMessage_iff, contInfoOfProb_def]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ sub_le_sub_iff_left 1

/-- Existence of an SCLD-optimal message $\varphi^* \in (\mathcal{E}_t \setminus \mathcal{G}_{t-1})
\cap \{\varphi \mid |\varphi| \le B\}$ whenever the budget-feasible candidate pool is finite and
nonempty (`main.tex:230-232`, Eq. 6). -/
theorem exists_isSCLDOptimalMessage {avail sent : Set M} {size : M → ℝ} {B : ℝ}
    (contScore : M → ℝ)
    (hfin : ((avail \ sent) ∩ {g : M | size g ≤ B}).Finite)
    (hne : ((avail \ sent) ∩ {g : M | size g ≤ B}).Nonempty) :
    ∃ gStar : M, IsSCLDOptimalMessage avail sent size B contScore gStar := by
  have hS_ne : hfin.toFinset.Nonempty := hne.elim fun g hg ↦ ⟨g, hfin.mem_toFinset.mpr hg⟩
  rcases Finset.exists_max_image hfin.toFinset contScore hS_ne with ⟨gStar, hgMem, hgMax⟩
  have hgSet := hfin.mem_toFinset.mp hgMem
  exact ⟨gStar, hgSet.1, hgSet.2, fun g ha hs ↦ hgMax g (hfin.mem_toFinset.mpr ⟨ha, hs⟩)⟩

/-- **Equation (6) specialized to `FOLWorld.contInfo` (`main.tex:230-232`)**:
maximizing $\mathrm{cont}(\varphi; e_r \land \bigwedge_{z=1}^{t-1} \varphi_z)$ over budget-feasible
remaining sentences $\varphi \in \mathcal{E}_t \setminus \{\varphi_1, \dots, \varphi_{t-1}\}$ is
equivalent to minimizing the receiver inductive logical probability
$c(\varphi, e_r \land \bigwedge_{z=1}^{t-1} \varphi_z)$. -/
theorem isSCLDOptimalMessage_contInfo_iff {I_P : Type*} {E : Type*}
    [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (avail sent : Set (binaryRelLanguage I_P).Sentence)
    (size : (binaryRelLanguage I_P).Sentence → ℝ) (B : ℝ)
    (e_r : (binaryRelLanguage I_P).Sentence)
    (prevMsgs : List (binaryRelLanguage I_P).Sentence)
    (φStar : (binaryRelLanguage I_P).Sentence) :
    IsSCLDOptimalMessage avail sent size B
        (fun φ ↦ contInfo μ φ (e_r ⊓ FirstOrder.Language.BoundedFormula.listInf prevMsgs))
        φStar ↔
      φStar ∈ avail \ sent ∧ size φStar ≤ B ∧
        ∀ φ ∈ avail \ sent, size φ ≤ B →
          inductiveLogicalProb μ φStar
              (e_r ⊓ FirstOrder.Language.BoundedFormula.listInf prevMsgs) ≤
            inductiveLogicalProb μ φ
              (e_r ⊓ FirstOrder.Language.BoundedFormula.listInf prevMsgs) := by
  simpa only [contInfo_eq_contInfoOfProb] using
    isSCLDOptimalMessage_iff_min_confirmation avail sent size B
      (fun φ ↦ inductiveLogicalProb μ φ
        (e_r ⊓ FirstOrder.Language.BoundedFormula.listInf prevMsgs)) φStar

/-- **Equation (7) (Kullback–Leibler divergence over compatible widths $f \le w \le K$,
`main.tex:236-239`)**:
$\mathrm{D}_{\mathrm{KL}}(p_t \Vert p_r) = \sum_{w=f}^K p_t(w) \log(p_t(w) / p_r(w))$. -/
noncomputable def widthKLDiv (f K : ℕ) (p_t p_r : ℕ → ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc f K, p_t w * Real.log (p_t w / p_r w)

/-- Definitional unfolding of `widthKLDiv`. -/
theorem widthKLDiv_def (f K : ℕ) (p_t p_r : ℕ → ℝ) :
    widthKLDiv f K p_t p_r = ∑ w ∈ Finset.Icc f K, p_t w * Real.log (p_t w / p_r w) := by rfl

/-- `widthKLDiv` coincides with `InformationTheory.discreteKLDiv` on the finite subtype
`Finset.Icc f K`. -/
theorem widthKLDiv_eq_discreteKLDiv (f K : ℕ) (p_t p_r : ℕ → ℝ) :
    widthKLDiv f K p_t p_r =
      InformationTheory.discreteKLDiv
        (fun w : Finset.Icc f K ↦ p_t w.1)
        (fun w : Finset.Icc f K ↦ p_r w.1) := by
  rw [InformationTheory.discreteKLDiv_eq_sum, widthKLDiv_def,
    ← Finset.sum_coe_sort (Finset.Icc f K)]

/-- Self-divergence vanishes: $\mathrm{D}_{\mathrm{KL}}(p \Vert p) = 0$. -/
@[simp, grind =]
theorem widthKLDiv_self (f K : ℕ) (p : ℕ → ℝ) :
    widthKLDiv f K p p = 0 := by
  rw [widthKLDiv_eq_discreteKLDiv, InformationTheory.discreteKLDiv_self]

/-- Gibbs' nonnegativity $\mathrm{D}_{\mathrm{KL}}(p_t \Vert p_r) \ge 0$ for probability
distributions over compatible constituent widths $f \le w \le K$. -/
theorem widthKLDiv_nonneg {f K : ℕ} {p_t p_r : ℕ → ℝ}
    (hpt : ∀ w ∈ Finset.Icc f K, 0 ≤ p_t w)
    (hpr : ∀ w ∈ Finset.Icc f K, 0 ≤ p_r w)
    (hsum_t : ∑ w ∈ Finset.Icc f K, p_t w = 1)
    (hsum_r : ∑ w ∈ Finset.Icc f K, p_r w = 1)
    (hsupp : ∀ w ∈ Finset.Icc f K, p_r w = 0 → p_t w = 0) :
    0 ≤ widthKLDiv f K p_t p_r := by
  rw [widthKLDiv_eq_discreteKLDiv]
  refine InformationTheory.discreteKLDiv_nonneg
    (fun w ↦ hpt w.1 w.2) (fun w ↦ hpr w.1 w.2) ?_ ?_ (fun w ↦ hsupp w.1 w.2)
  · rwa [Finset.sum_coe_sort (Finset.Icc f K)]
  · rwa [Finset.sum_coe_sort (Finset.Icc f K)]

/-- **Equation (8) (Receiver MAP hypothesis deduction rule, `main.tex:243-245`)**:
$h^* \in \argmax_{h \in \mathcal{H}} c(h, \bigwedge_{t=1}^T \varphi_t)$. -/
def IsMAPHypothesis (HSet : Finset H) (conf : H → ℝ) (hStar : H) : Prop :=
  hStar ∈ HSet ∧ ∀ h ∈ HSet, conf h ≤ conf hStar

/-- Definitional unfolding of `IsMAPHypothesis`. -/
theorem isMAPHypothesis_iff (HSet : Finset H) (conf : H → ℝ) (hStar : H) :
    IsMAPHypothesis HSet conf hStar ↔ hStar ∈ HSet ∧ ∀ h ∈ HSet, conf h ≤ conf hStar :=
  Iff.rfl

/-- Every finite nonempty hypothesis set $\mathcal{H}$ admits a MAP hypothesis $h^*$. -/
theorem exists_isMAPHypothesis {HSet : Finset H} (hne : HSet.Nonempty) (conf : H → ℝ) :
    ∃ hStar : H, IsMAPHypothesis HSet conf hStar :=
  Finset.exists_max_image HSet conf hne

/-- Since $\mathrm{cont}(h; e) = 1 - c(h, e)$, receiver MAP selection maximizing `confScore`
over $\mathcal{H}$ is equivalent to minimizing `contInfoOfProb (confScore h)`. -/
theorem isMAPHypothesis_iff_min_contInfo (HSet : Finset H) (confScore : H → ℝ) (hStar : H) :
    IsMAPHypothesis HSet confScore hStar ↔
      hStar ∈ HSet ∧
        ∀ h ∈ HSet, contInfoOfProb (confScore hStar) ≤ contInfoOfProb (confScore h) := by
  simp only [isMAPHypothesis_iff, contInfoOfProb_def]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ (sub_le_sub_iff_left (1 : ℝ)).symm

/-- **Equation (8) specialized to `FOLWorld.inductiveLogicalProb` (`main.tex:243-245`)**:
receiver MAP selection $h^* \in \argmax_{h \in \mathcal{H}} c(h, \bigwedge_{t=1}^T \varphi_t)$
given received messages `msgs` holds iff $h^*$ minimizes the residual cont-information
$\mathrm{cont}(h; \bigwedge_{t=1}^T \varphi_t)$. -/
theorem isMAPHypothesis_inductiveLogicalProb_iff {I_P : Type*} {E : Type*}
    [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    (HSet : Finset (binaryRelLanguage I_P).Sentence)
    (msgs : List (binaryRelLanguage I_P).Sentence)
    (hStar : (binaryRelLanguage I_P).Sentence) :
    IsMAPHypothesis HSet
        (fun h ↦ inductiveLogicalProb μ h (FirstOrder.Language.BoundedFormula.listInf msgs))
        hStar ↔
      hStar ∈ HSet ∧ ∀ h ∈ HSet,
        contInfo μ hStar (FirstOrder.Language.BoundedFormula.listInf msgs) ≤
          contInfo μ h (FirstOrder.Language.BoundedFormula.listInf msgs) := by
  simpa only [contInfo_eq_contInfoOfProb] using
    isMAPHypothesis_iff_min_contInfo HSet
      (fun h ↦ inductiveLogicalProb μ h (FirstOrder.Language.BoundedFormula.listInf msgs)) hStar

/-- Every finite nonempty hypothesis set $\mathcal{H}$ of FOL sentences admits a MAP hypothesis
$h^*$ with respect to `inductiveLogicalProb` given received messages `msgs` (`main.tex:243-245`,
Eq. 8). -/
theorem exists_isMAPHypothesis_inductiveLogicalProb {I_P : Type*} {E : Type*}
    [MeasurableSpace (I_P → E → E → Prop)]
    (μ : MeasureTheory.Measure (I_P → E → E → Prop))
    {HSet : Finset (binaryRelLanguage I_P).Sentence} (hne : HSet.Nonempty)
    (msgs : List (binaryRelLanguage I_P).Sentence) :
    ∃ hStar : (binaryRelLanguage I_P).Sentence,
      IsMAPHypothesis HSet
        (fun h ↦ inductiveLogicalProb μ h (FirstOrder.Language.BoundedFormula.listInf msgs))
        hStar :=
  exists_isMAPHypothesis hne _

/-- Total number of possible attributive constituents
$K = 2^{4^{|\mathbf{P}|}}$ (`main.tex:144, 247`). -/
def totalAttributiveConstituentCount (cardP : ℕ) : ℕ :=
  2 ^ (4 ^ cardP)

/-- Definitional unfolding of `totalAttributiveConstituentCount`. -/
theorem totalAttributiveConstituentCount_def (cardP : ℕ) :
    totalAttributiveConstituentCount cardP = 2 ^ (4 ^ cardP) := by rfl

/-- Exact agreement between `totalAttributiveConstituentCount` and
`FOLWorld.natCard_attributiveIndex` (`main.tex:144`). -/
theorem totalAttributiveConstituentCount_eq_natCard_attributiveIndex
    {I_P : Type*} [Finite I_P] :
    totalAttributiveConstituentCount (Nat.card I_P) =
      Nat.card (AttributiveIndex I_P) :=
  (natCard_attributiveIndex (I_P := I_P)).symm

/-- **Equation (10) (Bayes' rule posterior over constituent widths, `main.tex:252-254`)**:
$$p(C^{w,k} \mid \mathcal{E}) =
\frac{p(C^{w,k}) p(\mathcal{E} \mid C^{w,k})}
{\sum_{w'} p(C^{w',k}) p(\mathcal{E} \mid C^{w',k})}.$$ -/
noncomputable def bayesPosterior {ι : Type*} [Fintype ι] (prior likelihood : ι → ℝ) (w : ι) : ℝ :=
  prior w * likelihood w / ∑ w' : ι, prior w' * likelihood w'

/-- Definitional unfolding of `bayesPosterior`. -/
theorem bayesPosterior_def {ι : Type*} [Fintype ι] (prior likelihood : ι → ℝ) (w : ι) :
    bayesPosterior prior likelihood w =
      prior w * likelihood w / ∑ w' : ι, prior w' * likelihood w' := by rfl

/-- Bayes posterior sums to $1$ whenever the marginal likelihood denominator is nonzero. -/
theorem sum_bayesPosterior_eq_one {ι : Type*} [Fintype ι] {prior likelihood : ι → ℝ}
    (hden : ∑ w' : ι, prior w' * likelihood w' ≠ 0) :
    ∑ w : ι, bayesPosterior prior likelihood w = 1 := by
  simp only [bayesPosterior_def, ← Finset.sum_div]
  exact div_self hden

end NodeToNodeFramework

section PochhammerAndHintikkaPosterior

/-- **Equation (12) (Discrete Pochhammer symbol / rising factorial, `main.tex:277-279`)**:
$\pi(\alpha, x) = \prod_{i=0}^{\alpha - 1} (i + x)$. -/
def pochhammer (m : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range m, ((i : ℝ) + x)

/-- Definitional unfolding of `pochhammer`. -/
theorem pochhammer_def (m : ℕ) (x : ℝ) :
    pochhammer m x = ∏ i ∈ Finset.range m, ((i : ℝ) + x) := by rfl

@[simp, grind =]
theorem pochhammer_zero (x : ℝ) : pochhammer 0 x = 1 := by
  simp [pochhammer]

@[simp, grind =]
theorem pochhammer_one (x : ℝ) : pochhammer 1 x = x := by
  simp [pochhammer]

theorem pochhammer_succ (m : ℕ) (x : ℝ) :
    pochhammer (m + 1) x = pochhammer m x * ((m : ℝ) + x) := by
  rw [pochhammer_def, Finset.prod_range_succ, ← pochhammer_def]

/-- `pochhammer m x` agrees with evaluation of Mathlib's polynomial `ascPochhammer ℝ m` at `x`. -/
theorem pochhammer_eq_ascPochhammer_eval (m : ℕ) (x : ℝ) :
    pochhammer m x = (ascPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp [ascPochhammer_zero]
  | succ k ih =>
    rw [pochhammer_succ, ih, ascPochhammer_succ_eval, add_comm]

/-- **Equation (12) (Pochhammer–Gamma identity, `main.tex:277-279`)**:
$\pi(\alpha, x) = \prod_{i=0}^{\alpha-1} (i + x) = \frac{\Gamma(x + \alpha)}{\Gamma(x)}$. -/
theorem pochhammer_eq_Gamma_div_Gamma (m : ℕ) {x : ℝ} (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) :
    pochhammer m x = Real.Gamma (x + (m : ℝ)) / Real.Gamma x := by
  rw [pochhammer_eq_ascPochhammer_eval, ← Real.Gamma_add_nat_div_Gamma_eq x hx]

/-- Strict positivity of `pochhammer m x` for $x > 0$. -/
theorem pochhammer_pos (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 < pochhammer m x := by
  rw [pochhammer_eq_ascPochhammer_eval]
  exact ascPochhammer_pos m x hx

/-- Real-parameter Pochhammer symbol $\pi(\alpha, x) = \Gamma(x + \alpha) / \Gamma(x)$ for general
real $\alpha \ge 0$ (`main.tex:276-279`). -/
noncomputable def realPochhammer (α x : ℝ) : ℝ :=
  Real.Gamma (x + α) / Real.Gamma x

/-- Definitional unfolding of `realPochhammer`. -/
theorem realPochhammer_def (α x : ℝ) :
    realPochhammer α x = Real.Gamma (x + α) / Real.Gamma x := by rfl

/-- For $\alpha \in \mathbb{N}$ and $x$ avoiding non-positive integers, `realPochhammer (m : ℝ) x`
coincides with the product `pochhammer m x`. -/
theorem realPochhammer_natCast_eq_pochhammer (m : ℕ) {x : ℝ} (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) :
    realPochhammer (m : ℝ) x = pochhammer m x :=
  (pochhammer_eq_Gamma_div_Gamma m hx).symm

/-- Strict positivity of `realPochhammer α x` for $\alpha \ge 0$ and $x > 0$. -/
theorem realPochhammer_pos {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    0 < realPochhammer α x := by
  rw [realPochhammer_def]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hx)

/-- Unnormalized Hintikka constituent weight for width $w$:
$\pi(\alpha, w\lambda / K) \prod_{j=1}^f \pi(n_j, \lambda / w)$ (numerator of Eq. 11,
`main.tex:263`). -/
noncomputable def hintikkaUnnormWeight {f : ℕ} (K : ℕ) (α lam : ℝ) (n : Fin f → ℕ) (w : ℕ) : ℝ :=
  realPochhammer α ((w : ℝ) * lam / (K : ℝ)) *
    ∏ j : Fin f, pochhammer (n j) (lam / (w : ℝ))

/-- Definitional unfolding of `hintikkaUnnormWeight`. -/
theorem hintikkaUnnormWeight_def {f : ℕ} (K : ℕ) (α lam : ℝ) (n : Fin f → ℕ) (w : ℕ) :
    hintikkaUnnormWeight K α lam n w =
      realPochhammer α ((w : ℝ) * lam / (K : ℝ)) *
        ∏ j : Fin f, pochhammer (n j) (lam / (w : ℝ)) := by rfl

/-- Strict positivity of `hintikkaUnnormWeight` when $K > 0$, $w > 0$, $\alpha \ge 0$, and
$\lambda > 0$. -/
theorem hintikkaUnnormWeight_pos {f K w : ℕ} {α lam : ℝ} (hK : 0 < K) (hw : 0 < w)
    (hα : 0 ≤ α) (hlam : 0 < lam) (n : Fin f → ℕ) :
    0 < hintikkaUnnormWeight K α lam n w := by
  rw [hintikkaUnnormWeight_def]
  exact mul_pos (realPochhammer_pos hα
    (div_pos (mul_pos (Nat.cast_pos.mpr hw) hlam) (Nat.cast_pos.mpr hK)))
    (Finset.prod_pos fun j _ ↦ pochhammer_pos (n j) (div_pos hlam (Nat.cast_pos.mpr hw)))

/-- Normalizing denominator of the Hintikka posterior (denominator of Eq. 11, `main.tex:265-271`):
$\sum_{i=0}^{K-f} \binom{K-f}{i} \pi(\alpha, (f+i)\lambda / K)
\prod_{j=1}^f \pi(n_j, \lambda / (f+i))$. -/
noncomputable def hintikkaNormDenom {f : ℕ} (K : ℕ) (α lam : ℝ) (n : Fin f → ℕ) : ℝ :=
  ∑ i ∈ Finset.range (K - f + 1),
    ((K - f).choose i : ℝ) * hintikkaUnnormWeight K α lam n (f + i)

/-- Definitional unfolding of `hintikkaNormDenom`. -/
theorem hintikkaNormDenom_def {f : ℕ} (K : ℕ) (α lam : ℝ) (n : Fin f → ℕ) :
    hintikkaNormDenom K α lam n =
      ∑ i ∈ Finset.range (K - f + 1),
        ((K - f).choose i : ℝ) * hintikkaUnnormWeight K α lam n (f + i) := by rfl

/-- Strict positivity of `hintikkaNormDenom` when $1 \le f \le K$, $\alpha \ge 0$, and
$\lambda > 0$. -/
theorem hintikkaNormDenom_pos {f K : ℕ} {α lam : ℝ} (hf : 1 ≤ f) (hfK : f ≤ K)
    (hα : 0 ≤ α) (hlam : 0 < lam) (n : Fin f → ℕ) :
    0 < hintikkaNormDenom K α lam n := by
  rw [hintikkaNormDenom_def]
  have hK : 0 < K := lt_of_lt_of_le (by omega) hfK
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (hintikkaUnnormWeight_pos hK (by omega) hα hlam n).le)
    ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  simpa using hintikkaUnnormWeight_pos hK (by omega) hα hlam n

/-- **Equation (11) (Hintikka inductive posterior over constituents, `main.tex:258-274`)**:
$$p(C^{w,k} \mid \mathcal{E}) =
\frac{\pi(\alpha, w\lambda / K) \prod_{j=1}^f \pi(n_j, \lambda / w)}
{\sum_{i=0}^{K-f} \binom{K-f}{i} \pi(\alpha, (f+i)\lambda / K)
\prod_{j=1}^f \pi(n_j, \lambda / (f+i))}.$$ -/
noncomputable def hintikkaPosterior {f : ℕ} (K : ℕ) (α lam : ℝ) (n : Fin f → ℕ) (w : ℕ) : ℝ :=
  hintikkaUnnormWeight K α lam n w / hintikkaNormDenom K α lam n

/-- Definitional unfolding of `hintikkaPosterior`. -/
theorem hintikkaPosterior_def {f : ℕ} (K : ℕ) (α lam : ℝ) (n : Fin f → ℕ) (w : ℕ) :
    hintikkaPosterior K α lam n w =
      hintikkaUnnormWeight K α lam n w / hintikkaNormDenom K α lam n := by rfl

/-- Strict positivity of `hintikkaPosterior` for any compatible constituent width
$f \le w \le K$. -/
theorem hintikkaPosterior_pos {f K w : ℕ} {α lam : ℝ} (hf : 1 ≤ f) (hfK : f ≤ K)
    (hfw : f ≤ w) (hα : 0 ≤ α) (hlam : 0 < lam) (n : Fin f → ℕ) :
    0 < hintikkaPosterior K α lam n w :=
  hintikkaPosterior_def K α lam n w ▸ div_pos
    (hintikkaUnnormWeight_pos (by omega) (by omega) hα hlam n)
    (hintikkaNormDenom_pos hf hfK hα hlam n)

/-- Normalization of `hintikkaPosterior` across all $\binom{K-f}{i}$ compatible constituents of each
width $f + i$ ($0 \le i \le K - f$):
$\sum_{i=0}^{K-f} \binom{K-f}{i} p(C^{f+i,k} \mid \mathcal{E}) = 1$. -/
theorem sum_choose_mul_hintikkaPosterior_eq_one {f K : ℕ} {α lam : ℝ}
    (hf : 1 ≤ f) (hfK : f ≤ K) (hα : 0 ≤ α) (hlam : 0 < lam) (n : Fin f → ℕ) :
    ∑ i ∈ Finset.range (K - f + 1),
      ((K - f).choose i : ℝ) * hintikkaPosterior K α lam n (f + i) = 1 := by
  simp only [hintikkaPosterior_def, mul_div_assoc', ← Finset.sum_div, ← hintikkaNormDenom_def]
  exact div_self (hintikkaNormDenom_pos hf hfK hα hlam n).ne'

/-- Reciprocal-sum form of `hintikkaPosterior` obtained by dividing numerator and denominator by the
width-$w$ numerator `hintikkaUnnormWeight K α lam n w`. -/
theorem hintikkaPosterior_eq_inv_sum {f K w : ℕ} {α lam : ℝ}
    (hK : 0 < K) (hw : 0 < w) (hα : 0 ≤ α) (hlam : 0 < lam) (n : Fin f → ℕ) :
    hintikkaPosterior K α lam n w =
      (∑ i ∈ Finset.range (K - f + 1),
        ((K - f).choose i : ℝ) *
          (realPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) /
            realPochhammer α ((w : ℝ) * lam / (K : ℝ))) *
          ∏ j : Fin f,
            (pochhammer (n j) (lam / ((f + i : ℕ) : ℝ)) /
              pochhammer (n j) (lam / (w : ℝ))))⁻¹ := by
  have hW_ne := (hintikkaUnnormWeight_pos hK hw hα hlam n).ne'
  rw [hintikkaPosterior_def, ← inv_div, hintikkaNormDenom_def, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hintikkaUnnormWeight_def, hintikkaUnnormWeight_def, Finset.prod_div_distrib]; ring

/-- Summing `hintikkaUnnormWeight` over all compatible extension subsets
`S : Finset (Fin (K - f))` groups by cardinality `i = S.card` into $\binom{K - f}{i}$ equal
terms of width `f + i`, yielding `hintikkaNormDenom K α lam n` (`main.tex:258-274`). -/
theorem sum_compatibleSubsets_hintikkaUnnormWeight {f : ℕ} (K : ℕ) (α lam : ℝ)
    (n : Fin f → ℕ) :
    ∑ S : Finset (Fin (K - f)), hintikkaUnnormWeight K α lam n (f + S.card) =
      hintikkaNormDenom K α lam n := by
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin (K - f)))),
      S.card ∈ Finset.range (K - f + 1) := fun S _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [Finset.card_fin] using S.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun S ↦ hintikkaUnnormWeight K α lam n (f + S.card)), hintikkaNormDenom_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfib : Finset.univ.filter (fun S : Finset (Fin (K - f)) ↦ S.card = i) =
      Finset.powersetCard i (Finset.univ : Finset (Fin (K - f))) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfib, Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]

/-- **Equations (10)–(11) bridge (`main.tex:252-274`)**: for every compatible extension subset
`S : Finset (Fin (K - f))` representing a constituent of width `f + S.card`, `bayesPosterior`
with uniform prior over `Finset (Fin (K - f))` and likelihood `hintikkaUnnormWeight` coincides
identically with `hintikkaPosterior K α lam n (f + S.card)`. -/
theorem hintikkaPosterior_eq_bayesPosterior {f : ℕ} (K : ℕ) (α lam : ℝ)
    (n : Fin f → ℕ) (S : Finset (Fin (K - f))) :
    bayesPosterior (fun _ : Finset (Fin (K - f)) ↦ (1 : ℝ))
        (fun T ↦ hintikkaUnnormWeight K α lam n (f + T.card)) S =
      hintikkaPosterior K α lam n (f + S.card) := by
  simp only [bayesPosterior_def, one_mul, sum_compatibleSubsets_hintikkaUnnormWeight,
    hintikkaPosterior_def]

/-- Under $1 \le f \le K$, $\alpha \ge 0$, and $\lambda > 0$, the uniform-prior Bayes posterior
over compatible extension subsets `Finset (Fin (K - f))` is strictly positive and sums to $1$. -/
theorem sum_bayesPosterior_compatibleSubsets_eq_one {f K : ℕ} {α lam : ℝ} (hf : 1 ≤ f)
    (hfK : f ≤ K) (hα : 0 ≤ α) (hlam : 0 < lam) (n : Fin f → ℕ) :
    ∑ S : Finset (Fin (K - f)),
      bayesPosterior (fun _ : Finset (Fin (K - f)) ↦ (1 : ℝ))
        (fun T ↦ hintikkaUnnormWeight K α lam n (f + T.card)) S = 1 :=
  sum_bayesPosterior_eq_one (by
    simpa only [one_mul, sum_compatibleSubsets_hintikkaUnnormWeight] using
      (hintikkaNormDenom_pos hf hfK hα hlam n).ne')

end PochhammerAndHintikkaPosterior

section StirlingAsymptoticPosterior

/-- Leading Stirling asymptotic form of the Pochhammer symbol (`main.tex:282-284`):
since $\Gamma(z + m) \sim \Gamma(m) m^z$ as $m \to \infty$, the Pochhammer ratio
$\pi(m, x) = \Gamma(x + m) / \Gamma(x)$ has leading asymptotic form
$\tilde{\pi}(m, x) = \Gamma(m) m^x / \Gamma(x)$. -/
noncomputable def stirlingPochhammer (m x : ℝ) : ℝ :=
  Real.Gamma m * m ^ x / Real.Gamma x

/-- Definitional unfolding of `stirlingPochhammer`. -/
theorem stirlingPochhammer_def (m x : ℝ) :
    stirlingPochhammer m x = Real.Gamma m * m ^ x / Real.Gamma x := by rfl

/-- Strict positivity of `stirlingPochhammer m x` for $m > 0$ and $x > 0$. -/
theorem stirlingPochhammer_pos {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    0 < stirlingPochhammer m x := by
  rw [stirlingPochhammer_def]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hm) (Real.rpow_pos_of_pos hm x))
    (Real.Gamma_pos_of_pos hx)

/-- **Exact cancellation of $\Gamma(m)$ in Stirling Pochhammer ratios (`main.tex:284-299`)**:
for $m > 0$,
$$\frac{\tilde{\pi}(m, y)}{\tilde{\pi}(m, x)} = \frac{\Gamma(x)}{\Gamma(y)} m^{y - x}.$$ -/
theorem stirlingPochhammer_div_stirlingPochhammer {m : ℝ} (hm : 0 < m) (x y : ℝ) :
    stirlingPochhammer m y / stirlingPochhammer m x =
      (Real.Gamma x / Real.Gamma y) * m ^ (y - x) := by
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hmx : m ^ x ≠ 0 := (Real.rpow_pos_of_pos hm x).ne'
  rw [stirlingPochhammer_def, stirlingPochhammer_def, Real.rpow_sub hm]
  field_simp [hGm, hmx]

/-- **Equation (17) exponent $\beta_i(w)$ (`main.tex:298, 325`)**:
$\beta_i(w) = \left(\frac{1}{f + i} - \frac{1}{w}\right)\lambda$. -/
noncomputable def approxExponent (f : ℕ) (lam : ℝ) (w i : ℕ) : ℝ :=
  (1 / ((f + i : ℕ) : ℝ) - 1 / (w : ℝ)) * lam

/-- Definitional unfolding of `approxExponent`. -/
theorem approxExponent_def (f : ℕ) (lam : ℝ) (w i : ℕ) :
    approxExponent f lam w i = (1 / ((f + i : ℕ) : ℝ) - 1 / (w : ℝ)) * lam := by rfl

/-- At $f + i = w$, the exponent $\beta_i(w)$ vanishes. -/
@[simp, grind =]
theorem approxExponent_self (f : ℕ) (lam : ℝ) (i : ℕ) :
    approxExponent f lam (f + i) i = 0 := by
  simp [approxExponent]

/-- **Equations (13) and (17) coefficient $A_w(i)$ (`main.tex:291-298, 322-324`)**:
$$A_w(i) = \binom{K-f}{i} \frac{\Gamma(w\lambda / K)}{\Gamma((f+i)\lambda / K)}
\alpha^{\frac{(f+i-w)\lambda}{K}}
\left(\frac{\Gamma(\lambda / w)}{\Gamma(\lambda / (f+i))}\right)^f.$$ -/
noncomputable def approxCoeff (f K : ℕ) (α lam : ℝ) (w i : ℕ) : ℝ :=
  ((K - f).choose i : ℝ) *
    (Real.Gamma ((w : ℝ) * lam / (K : ℝ)) /
      Real.Gamma (((f + i : ℕ) : ℝ) * lam / (K : ℝ))) *
    α ^ ((((f + i : ℕ) : ℝ) - (w : ℝ)) * lam / (K : ℝ)) *
    (Real.Gamma (lam / (w : ℝ)) /
      Real.Gamma (lam / ((f + i : ℕ) : ℝ))) ^ f

/-- Definitional unfolding of `approxCoeff`. -/
theorem approxCoeff_def (f K : ℕ) (α lam : ℝ) (w i : ℕ) :
    approxCoeff f K α lam w i =
      ((K - f).choose i : ℝ) *
        (Real.Gamma ((w : ℝ) * lam / (K : ℝ)) /
          Real.Gamma (((f + i : ℕ) : ℝ) * lam / (K : ℝ))) *
        α ^ ((((f + i : ℕ) : ℝ) - (w : ℝ)) * lam / (K : ℝ)) *
        (Real.Gamma (lam / (w : ℝ)) /
          Real.Gamma (lam / ((f + i : ℕ) : ℝ))) ^ f := by rfl

/-- Strict positivity of `approxCoeff f K α lam w i` for $i \le K - f$ when $1 \le f \le K$,
$1 \le w$, $\alpha > 0$, and $\lambda > 0$. -/
theorem approxCoeff_pos {f K w i : ℕ} {α lam : ℝ} (hf : 1 ≤ f) (hfK : f ≤ K)
    (hw : 1 ≤ w) (hi : i ≤ K - f) (hα : 0 < α) (hlam : 0 < lam) :
    0 < approxCoeff f K α lam w i := by
  rw [approxCoeff_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfi_pos : (0 : ℝ) < ((f + i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : (0 : ℝ) < ((K - f).choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hG1 := Real.Gamma_pos_of_pos (div_pos (mul_pos hw_pos hlam) hK_pos)
  have hG2 := Real.Gamma_pos_of_pos (div_pos (mul_pos hfi_pos hlam) hK_pos)
  have hG3 := Real.Gamma_pos_of_pos (div_pos hlam hw_pos)
  have hG4 := Real.Gamma_pos_of_pos (div_pos hlam hfi_pos)
  have hpow := Real.rpow_pos_of_pos hα ((((f + i : ℕ) : ℝ) - (w : ℝ)) * lam / (K : ℝ))
  positivity

/-- When $w = f + i$ with $1 \le f$, $0 < K$, and $0 < \lambda$, the Stirling posterior
coefficient simplifies to the binomial multiplicity $A_{f+i}(i) = \binom{K - f}{i}$. -/
theorem approxCoeff_self {f K : ℕ} (hf : 1 ≤ f) (hK : 0 < K) (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (i : ℕ) :
    approxCoeff f K α lam (f + i) i = ((K - f).choose i : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hfi_pos : (0 : ℝ) < ((f + i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG1 := (Real.Gamma_pos_of_pos (div_pos (mul_pos hfi_pos hlam) hK_pos)).ne'
  have hG2 := (Real.Gamma_pos_of_pos (div_pos hlam hfi_pos)).ne'
  rw [approxCoeff_def, div_self hG1, div_self hG2, sub_self, zero_mul, zero_div,
    Real.rpow_zero, one_pow, mul_one, mul_one, mul_one]

/-- At $w = f$ and $i = 0$, $A_f(0) = 1$ when $1 \le f$, $0 < K$, and $0 < \lambda$. -/
theorem approxCoeff_first_eq_one {f K : ℕ} (hf : 1 ≤ f) (hK : 0 < K) (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    approxCoeff f K α lam f 0 = 1 := by
  simpa using approxCoeff_self hf hK α hlam 0

/-- At $w = K$ and $i = K - f$, $A_K(K - f) = 1$ when $1 \le f \le K$ and $0 < \lambda$. -/
theorem approxCoeff_last_eq_one {f K : ℕ} (hf : 1 ≤ f) (hfK : f ≤ K) (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    approxCoeff f K α lam K (K - f) = 1 := by
  have h := approxCoeff_self hf (lt_of_lt_of_le (by omega) hfK) α hlam (K - f)
  rwa [Nat.add_sub_of_le hfK, Nat.choose_self, Nat.cast_one] at h

/-- Swap-product identity for $A_w(i)$: when $1 \le f$, $0 < K$, $\alpha > 0$, and $\lambda > 0$,
$$A_{f + i_1}(i_2) \cdot A_{f + i_2}(i_1) = \binom{K - f}{i_2} \binom{K - f}{i_1}.$$ -/
theorem approxCoeff_mul_swap {f K : ℕ} (hf : 1 ≤ f) (hK : 0 < K) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (i₁ i₂ : ℕ) :
    approxCoeff f K α lam (f + i₁) i₂ * approxCoeff f K α lam (f + i₂) i₁ =
      ((K - f).choose i₂ : ℝ) * ((K - f).choose i₁ : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hi₁_pos : (0 : ℝ) < ((f + i₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi₂_pos : (0 : ℝ) < ((f + i₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set g₁ := Real.Gamma (((f + i₁ : ℕ) : ℝ) * lam / (K : ℝ))
  set g₂ := Real.Gamma (((f + i₂ : ℕ) : ℝ) * lam / (K : ℝ))
  set q₁ := Real.Gamma (lam / ((f + i₁ : ℕ) : ℝ))
  set q₂ := Real.Gamma (lam / ((f + i₂ : ℕ) : ℝ))
  have hg1 : g₁ ≠ 0 := (Real.Gamma_pos_of_pos (div_pos (mul_pos hi₁_pos hlam) hK_pos)).ne'
  have hg2 : g₂ ≠ 0 := (Real.Gamma_pos_of_pos (div_pos (mul_pos hi₂_pos hlam) hK_pos)).ne'
  have hq1 : q₁ ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hlam hi₁_pos)).ne'
  have hq2 : q₂ ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hlam hi₂_pos)).ne'
  set e := (((f + i₂ : ℕ) : ℝ) - ((f + i₁ : ℕ) : ℝ)) * lam / (K : ℝ)
  have he : (((f + i₁ : ℕ) : ℝ) - ((f + i₂ : ℕ) : ℝ)) * lam / (K : ℝ) = -e := by dsimp [e]; ring
  rw [approxCoeff_def, approxCoeff_def, he]
  have hpow : α ^ e * α ^ (-e) = 1 := by rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero]
  have hpow_f : (q₁ / q₂) ^ f * (q₂ / q₁) ^ f = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hq2, div_self hq1, one_pow]
  calc
    _ = ((K - f).choose i₂ : ℝ) * ((K - f).choose i₁ : ℝ) *
          ((g₁ / g₂) * (g₂ / g₁)) * (α ^ e * α ^ (-e)) * ((q₁ / q₂) ^ f * (q₂ / q₁) ^ f) := by
      ring
    _ = _ := by rw [div_mul_div_cancel₀ hg2, div_self hg1, hpow, hpow_f, mul_one, mul_one, mul_one]

/-- **Equations (13) and (17) (Stirling-approximated posterior distribution over constituent widths,
`main.tex:286-302, 322-325`)**:
$$p(C^{w,k} \mid \mathcal{E}) \approx
\left[ \sum_{i=0}^{K-f} A_w(i) \prod_{j=1}^f n_j^{\beta_i(w)} \right]^{-1}.$$ -/
noncomputable def approxPosterior {f : ℕ} (K : ℕ) (α lam : ℝ) (n : Fin f → ℝ) (w : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (K - f + 1),
    approxCoeff f K α lam w i *
      ∏ j : Fin f, (n j) ^ (approxExponent f lam w i))⁻¹

/-- Definitional unfolding of `approxPosterior`. -/
theorem approxPosterior_def {f : ℕ} (K : ℕ) (α lam : ℝ) (n : Fin f → ℝ) (w : ℕ) :
    approxPosterior K α lam n w =
      (∑ i ∈ Finset.range (K - f + 1),
        approxCoeff f K α lam w i *
          ∏ j : Fin f, (n j) ^ (approxExponent f lam w i))⁻¹ := by rfl

/-- Strict positivity of `approxPosterior` when $1 \le f \le K$, $1 \le w$, $\alpha > 0$,
$\lambda > 0$, and $n_j > 0$ for all $j$. -/
theorem approxPosterior_pos {f K w : ℕ} {α lam : ℝ} {n : Fin f → ℝ}
    (hf : 1 ≤ f) (hfK : f ≤ K) (hw : 1 ≤ w) (hα : 0 < α) (hlam : 0 < lam)
    (hn : ∀ j : Fin f, 0 < n j) :
    0 < approxPosterior K α lam n w := by
  rw [approxPosterior_def]
  refine inv_pos.mpr (Finset.sum_pos (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩)
  exact mul_pos (approxCoeff_pos hf hfK hw (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hα hlam)
    (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hn j) _)

/-- **Algebraic reduction from Equation (11) to Equation (13) / Equation (17)
(`main.tex:282-302, 322-325`)**: replacing each Pochhammer factor $\pi(m, x)$ in the reciprocal-sum
form of Equation (11) by its Stirling leading form `stirlingPochhammer m x` yields `approxPosterior`
identically. -/
theorem hintikkaPosterior_stirling_eq_approxPosterior {f K w : ℕ} {α lam : ℝ}
    {n : Fin f → ℝ} (hα : 0 < α) (hn : ∀ j : Fin f, 0 < n j) :
    (∑ i ∈ Finset.range (K - f + 1),
      ((K - f).choose i : ℝ) *
        (stirlingPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) /
          stirlingPochhammer α ((w : ℝ) * lam / (K : ℝ))) *
        ∏ j : Fin f,
          (stirlingPochhammer (n j) (lam / ((f + i : ℕ) : ℝ)) /
            stirlingPochhammer (n j) (lam / (w : ℝ))))⁻¹ =
      approxPosterior K α lam n w := by
  rw [approxPosterior_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stirlingPochhammer_div_stirlingPochhammer hα]
  have hprod :
      (∏ j : Fin f, stirlingPochhammer (n j) (lam / ((f + i : ℕ) : ℝ)) /
          stirlingPochhammer (n j) (lam / (w : ℝ))) =
        (Real.Gamma (lam / (w : ℝ)) / Real.Gamma (lam / ((f + i : ℕ) : ℝ))) ^ f *
          ∏ j : Fin f, (n j) ^ (approxExponent f lam w i) := by
    calc
      _ = ∏ j : Fin f, ((Real.Gamma (lam / (w : ℝ)) / Real.Gamma (lam / ((f + i : ℕ) : ℝ))) *
            (n j) ^ (approxExponent f lam w i)) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [stirlingPochhammer_div_stirlingPochhammer (hn j), approxExponent_def]; congr 2; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hprod, approxCoeff_def, show ((f + i : ℕ) : ℝ) * lam / (K : ℝ) -
    (w : ℝ) * lam / (K : ℝ) = (((f + i : ℕ) : ℝ) - (w : ℝ)) * lam / (K : ℝ) by ring]
  ring

end StirlingAsymptoticPosterior

section RealStirlingAsymptotics

/-- Leading continuous Stirling form of Euler's Gamma function (`main.tex:282`):
$S(z) = \sqrt{2\pi}\, z^{z - 1/2} e^{-z}$. -/
noncomputable def stirlingGammaForm (z : ℝ) : ℝ :=
  √(2 * Real.pi) * z ^ (z - 1 / 2) * Real.exp (-z)

/-- Definitional unfolding of `stirlingGammaForm`. -/
theorem stirlingGammaForm_def (z : ℝ) :
    stirlingGammaForm z = √(2 * Real.pi) * z ^ (z - 1 / 2) * Real.exp (-z) := by rfl

/-- Strict positivity of `stirlingGammaForm z` for $z > 0$. -/
theorem stirlingGammaForm_pos {z : ℝ} (hz : 0 < z) : 0 < stirlingGammaForm z := by
  rw [stirlingGammaForm_def]
  positivity

/-- Lower Stirling ratio bound: $1 < \Gamma(z) / S(z)$ for all $z > 0$, directly from
`Real.sqrt_two_pi_mul_rpow_lt_Gamma`. -/
theorem one_lt_Gamma_div_stirlingGammaForm {z : ℝ} (hz : 0 < z) :
    1 < Real.Gamma z / stirlingGammaForm z :=
  (one_lt_div (stirlingGammaForm_pos hz)).mpr (Real.sqrt_two_pi_mul_rpow_lt_Gamma hz)

/-- Upper Stirling ratio bound: $\Gamma(z) / S(z) < \exp(1 / (12 z))$ for all $z > 0$, directly
from `Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp`. -/
theorem Gamma_div_stirlingGammaForm_lt_exp {z : ℝ} (hz : 0 < z) :
    Real.Gamma z / stirlingGammaForm z < Real.exp (1 / (12 * z)) :=
  (div_lt_iff₀ (stirlingGammaForm_pos hz)).mpr
    (by simpa [stirlingGammaForm_def, mul_comm] using Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hz)

private theorem tendsto_const_div_mul_add_atTop (a b c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun z : ℝ ↦ b / (c * (z + a))) Filter.atTop (nhds 0) := by
  have hAdd := Filter.tendsto_atTop_add_const_right Filter.atTop a Filter.tendsto_id
  simpa [div_eq_mul_inv] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop hc hAdd))

private theorem tendsto_exp_one_of_tendsto_zero {α : Type*} {l : Filter α} {g : α → ℝ}
    (hg : Filter.Tendsto g l (nhds 0)) :
    Filter.Tendsto (fun x ↦ Real.exp (g x)) l (nhds 1) := by
  simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hg

/-- **Stirling's asymptotic formula for Euler's Gamma function (`main.tex:282`)**:
$$\lim_{z \to \infty} \frac{\Gamma(z)}{\sqrt{2\pi}\, z^{z - 1/2} e^{-z}} = 1.$$ -/
theorem tendsto_Gamma_div_stirlingGammaForm :
    Filter.Tendsto (fun z : ℝ ↦ Real.Gamma z / stirlingGammaForm z) Filter.atTop (nhds 1) := by
  have hExp : Filter.Tendsto (fun z : ℝ ↦ Real.exp (1 / (12 * z))) Filter.atTop (nhds 1) :=
    tendsto_exp_one_of_tendsto_zero
      (by simpa using tendsto_const_div_mul_add_atTop 0 1 12 (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExp
    ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦
      (one_lt_Gamma_div_stirlingGammaForm (by linarith)).le)
    ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦
      (Gamma_div_stirlingGammaForm_lt_exp (by linarith)).le)

/-- Explicit two-sided logarithmic remainder bounds for Stirling's Pochhammer approximation:
for $m \ge 1$ and $x > 0$,
$$-\frac{x}{2(m + x)} \le \left(m + x - \frac{1}{2}\right)\log\!\left(1 + \frac{x}{m}\right) - x
\le \frac{x(x - 1/2)}{m}.$$ -/
theorem stirling_log_one_add_remainder_bounds {m x : ℝ} (hm : 1 ≤ m) (hx : 0 < x) :
    -(x / (2 * (m + x))) ≤ (m + x - 1 / 2) * Real.log (1 + x / m) - x ∧
      (m + x - 1 / 2) * Real.log (1 + x / m) - x ≤ x * (x - 1 / 2) / m := by
  have hm_pos : 0 < m := by linarith
  have hmx_pos : 0 < m + x := by linarith
  have hcoeff : 0 ≤ m + x - 1 / 2 := by linarith
  have h1xm : 0 < 1 + x / m := by positivity
  have hlog_lo : x / (m + x) ≤ Real.log (1 + x / m) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1xm)
    rw [Real.log_inv] at h
    have heq : (1 + x / m)⁻¹ - 1 = -(x / (m + x)) := by field_simp [hm_pos.ne', hmx_pos.ne']; ring
    linarith
  have hlog_hi : Real.log (1 + x / m) ≤ x / m := by linarith [Real.log_le_sub_one_of_pos h1xm]
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hlog_lo hcoeff
    have hid : (m + x - 1 / 2) * (x / (m + x)) - x = -(x / (2 * (m + x))) := by
      field_simp [hmx_pos.ne']; ring
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hlog_hi hcoeff
    have hid : (m + x - 1 / 2) * (x / m) - x = x * (x - 1 / 2) / m := by
      field_simp [hm_pos.ne']; ring
    linarith

private theorem realPochhammer_div_stirlingPochhammer_eq {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    realPochhammer m x / stirlingPochhammer m x =
      (Real.Gamma (m + x) / stirlingGammaForm (m + x)) /
        (Real.Gamma m / stirlingGammaForm m) *
        Real.exp ((m + x - 1 / 2) * Real.log (1 + x / m) - x) := by
  have hmx_pos : 0 < m + x := add_pos hm hx
  have hS_ratio :
      stirlingGammaForm (m + x) / (stirlingGammaForm m * m ^ x) =
        Real.exp ((m + x - 1 / 2) * Real.log (1 + x / m) - x) := by
    have hpow_add : m ^ (m - 1 / 2) * m ^ x = m ^ (m + x - 1 / 2) := by
      rw [← Real.rpow_add hm]; congr 1; ring
    have hdiv_rpow :
        (m + x) ^ (m + x - 1 / 2) / m ^ (m + x - 1 / 2) =
          Real.exp ((m + x - 1 / 2) * Real.log (1 + x / m)) := by
      rw [← Real.div_rpow hmx_pos.le hm.le, show (m + x) / m = 1 + x / m by field_simp [hm.ne'],
        Real.rpow_def_of_pos (by positivity), mul_comm]
    have hsqrt_ne : √(2 * Real.pi) ≠ 0 := by positivity
    have hexp_ne : Real.exp (-m) ≠ 0 := (Real.exp_pos _).ne'
    have hpow_ne : m ^ (m + x - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    rw [stirlingGammaForm_def, stirlingGammaForm_def,
      show √(2 * Real.pi) * m ^ (m - 1 / 2) * Real.exp (-m) * m ^ x =
        √(2 * Real.pi) * (m ^ (m - 1 / 2) * m ^ x) * Real.exp (-m) by ring, hpow_add,
      show √(2 * Real.pi) * (m + x) ^ (m + x - 1 / 2) * Real.exp (-(m + x)) /
          (√(2 * Real.pi) * m ^ (m + x - 1 / 2) * Real.exp (-m)) =
        ((m + x) ^ (m + x - 1 / 2) / m ^ (m + x - 1 / 2)) *
          (Real.exp (-(m + x)) / Real.exp (-m)) by field_simp,
      hdiv_rpow, ← Real.exp_sub, ← Real.exp_add]
    congr 1; ring
  have hGx : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hSm : stirlingGammaForm m ≠ 0 := (stirlingGammaForm_pos hm).ne'
  have hSmx : stirlingGammaForm (m + x) ≠ 0 := (stirlingGammaForm_pos hmx_pos).ne'
  have hmx_pow : m ^ x ≠ 0 := (Real.rpow_pos_of_pos hm x).ne'
  rw [realPochhammer_def, stirlingPochhammer_def, add_comm x m, ← hS_ratio]
  field_simp

/-- Explicit lower bound on `realPochhammer m x / stirlingPochhammer m x` for $m \ge 1$ and
$x > 0$. -/
theorem realPochhammer_div_stirlingPochhammer_gt {m x : ℝ} (hm : 1 ≤ m) (hx : 0 < x) :
    Real.exp (-(1 / (12 * m)) - x / (2 * (m + x))) <
      realPochhammer m x / stirlingPochhammer m x := by
  have hm_pos : 0 < m := by linarith
  have hmx_pos : 0 < m + x := by linarith
  have hQ1_gt := one_lt_Gamma_div_stirlingGammaForm hmx_pos
  have hQ2_gt := one_lt_Gamma_div_stirlingGammaForm hm_pos
  have hQ2_lt := Gamma_div_stirlingGammaForm_lt_exp hm_pos
  have hQ2_pos : 0 < Real.Gamma m / stirlingGammaForm m := by linarith
  have hQ_ratio : Real.exp (-(1 / (12 * m))) <
      (Real.Gamma (m + x) / stirlingGammaForm (m + x)) /
        (Real.Gamma m / stirlingGammaForm m) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) hQ2_pos]
    nlinarith [Real.exp_pos (1 / (12 * m))]
  have hExp_le := Real.exp_le_exp.mpr (stirling_log_one_add_remainder_bounds hm hx).1
  rw [realPochhammer_div_stirlingPochhammer_eq hm_pos hx]
  have hmul := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hExp_le (Real.exp_pos _).le)
    (mul_lt_mul_of_pos_right hQ_ratio (Real.exp_pos _))
  rwa [← Real.exp_add, ← sub_eq_add_neg] at hmul

/-- Explicit upper bound on `realPochhammer m x / stirlingPochhammer m x` for $m \ge 1$ and
$x > 0$. -/
theorem realPochhammer_div_stirlingPochhammer_lt {m x : ℝ} (hm : 1 ≤ m) (hx : 0 < x) :
    realPochhammer m x / stirlingPochhammer m x <
      Real.exp (1 / (12 * (m + x)) + x * (x - 1 / 2) / m) := by
  have hm_pos : 0 < m := by linarith
  have hmx_pos : 0 < m + x := by linarith
  have hQ1_lt := Gamma_div_stirlingGammaForm_lt_exp hmx_pos
  have hQ2_gt := one_lt_Gamma_div_stirlingGammaForm hm_pos
  have hQ2_pos : 0 < Real.Gamma m / stirlingGammaForm m := by linarith
  have hQ_ratio : (Real.Gamma (m + x) / stirlingGammaForm (m + x)) /
      (Real.Gamma m / stirlingGammaForm m) < Real.exp (1 / (12 * (m + x))) := by
    rw [div_lt_iff₀ hQ2_pos]; nlinarith [Real.exp_pos (1 / (12 * (m + x)))]
  have hExp_le := Real.exp_le_exp.mpr (stirling_log_one_add_remainder_bounds hm hx).2
  rw [realPochhammer_div_stirlingPochhammer_eq hm_pos hx]
  have hmul := lt_of_lt_of_le (mul_lt_mul_of_pos_right hQ_ratio (Real.exp_pos _))
    (mul_le_mul_of_nonneg_left hExp_le (Real.exp_pos _).le)
  rwa [← Real.exp_add] at hmul

/-- **Stirling asymptotic equivalence for `realPochhammer` (`main.tex:282-284`)**:
for any $x > 0$, $\pi(m, x) / \tilde{\pi}(m, x) \to 1$ as $m \to \infty$ in $\mathbb{R}$. -/
theorem tendsto_realPochhammer_div_stirlingPochhammer {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun m : ℝ ↦ realPochhammer m x / stirlingPochhammer m x)
      Filter.atTop (nhds 1) := by
  have hLo : Filter.Tendsto (fun m : ℝ ↦ Real.exp (-(1 / (12 * m)) - x / (2 * (m + x))))
      Filter.atTop (nhds 1) := tendsto_exp_one_of_tendsto_zero <| by
    simpa using (tendsto_const_div_mul_add_atTop 0 1 12 (by norm_num)).neg.sub
      (tendsto_const_div_mul_add_atTop x x 2 (by norm_num))
  have hHi : Filter.Tendsto (fun m : ℝ ↦ Real.exp (1 / (12 * (m + x)) + x * (x - 1 / 2) / m))
      Filter.atTop (nhds 1) := tendsto_exp_one_of_tendsto_zero <| by
    simpa using (tendsto_const_div_mul_add_atTop x 1 12 (by norm_num)).add
      (by simpa using tendsto_const_div_mul_add_atTop 0 (x * (x - 1 / 2)) 1 (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi
    ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun _ hm ↦
      (realPochhammer_div_stirlingPochhammer_gt hm hx).le)
    ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun _ hm ↦
      (realPochhammer_div_stirlingPochhammer_lt hm hx).le)

/-- **Stirling asymptotic equivalence for discrete `pochhammer` (`main.tex:282-284`)**:
for any $x > 0$, $\pi(m, x) / \tilde{\pi}(m, x) \to 1$ as $m \to \infty$ in $\mathbb{N}$. -/
theorem tendsto_pochhammer_div_stirlingPochhammer {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun m : ℕ ↦ pochhammer m x / stirlingPochhammer (m : ℝ) x)
      Filter.atTop (nhds 1) := by
  have hx_avoid : ∀ k : ℕ, x ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hEq : (fun m : ℕ ↦ pochhammer m x / stirlingPochhammer (m : ℝ) x) =
      (fun m : ℝ ↦ realPochhammer m x / stirlingPochhammer m x) ∘ Nat.cast := by
    ext m; simp only [Function.comp_apply, realPochhammer_natCast_eq_pochhammer m hx_avoid]
  rw [hEq]
  exact (tendsto_realPochhammer_div_stirlingPochhammer hx).comp tendsto_natCast_atTop_atTop

private theorem ratio_bounds_of_Icc {a b r_lo r_hi : ℝ} (hr_lo : 0 < r_lo) (hr_hi : r_lo ≤ r_hi)
    (ha : r_lo ≤ a ∧ a ≤ r_hi) (hb : r_lo ≤ b ∧ b ≤ r_hi) :
    r_lo / r_hi ≤ a / b ∧ a / b ≤ r_hi / r_lo := by
  have hb_pos : 0 < b := lt_of_lt_of_le hr_lo hb.1
  have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le hr_lo hr_hi
  exact ⟨(div_le_div_iff₀ hr_hi_pos hb_pos).mpr (by nlinarith [ha.1, hb.2]),
    (div_le_div_iff₀ hb_pos hr_lo).mpr (by nlinarith [ha.2, hb.1])⟩

private theorem ratio_mul_identity {a b a₀ b₀ : ℝ} (hb : b ≠ 0) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) :
    ((a / a₀) / (b / b₀)) * (a₀ / b₀) = a / b := by
  field_simp

private theorem hintikkaPosterior_div_approxPosterior_bounds {f K w : ℕ} {α lam r_lo r_hi : ℝ}
    {n : Fin f → ℕ} (hf : 1 ≤ f) (hfw : f ≤ w) (hwK : w ≤ K) (hα : 0 < α) (hlam : 0 < lam)
    (hn : ∀ j : Fin f, 0 < n j) (hr_lo : 0 < r_lo) (hr_hi : r_lo ≤ r_hi)
    (hα_ratio : ∀ i ∈ Finset.range (K - f + 1),
      r_lo ≤ realPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) /
          stirlingPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) ∧
        realPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) /
          stirlingPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) ≤ r_hi)
    (hn_ratio : ∀ i ∈ Finset.range (K - f + 1), ∀ j : Fin f,
      r_lo ≤ pochhammer (n j) (lam / ((f + i : ℕ) : ℝ)) /
          stirlingPochhammer (n j : ℝ) (lam / ((f + i : ℕ) : ℝ)) ∧
        pochhammer (n j) (lam / ((f + i : ℕ) : ℝ)) /
          stirlingPochhammer (n j : ℝ) (lam / ((f + i : ℕ) : ℝ)) ≤ r_hi) :
    (r_lo / r_hi) ^ (f + 1) ≤
        hintikkaPosterior K α lam n w / approxPosterior K α lam (fun j ↦ (n j : ℝ)) w ∧
      hintikkaPosterior K α lam n w / approxPosterior K α lam (fun j ↦ (n j : ℝ)) w ≤
        (r_hi / r_lo) ^ (f + 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le hr_lo hr_hi
  have hq_nn : 0 ≤ r_lo / r_hi := div_nonneg hr_lo.le hr_hi_pos.le
  have hiw : w - f ∈ Finset.range (K - f + 1) := Finset.mem_range.mpr (by omega)
  have hfiw : f + (w - f) = w := by omega
  have hα_w := hα_ratio (w - f) hiw; rw [hfiw] at hα_w
  have hn_w := fun j ↦ by have h := hn_ratio (w - f) hiw j; rwa [hfiw] at h
  let xα (i : ℕ) := ((f + i : ℕ) : ℝ) * lam / (K : ℝ)
  let yn (i : ℕ) := lam / ((f + i : ℕ) : ℝ)
  let T (i : ℕ) := ((K - f).choose i : ℝ) *
    (realPochhammer α (xα i) / realPochhammer α ((w : ℝ) * lam / (K : ℝ))) *
    ∏ j : Fin f, (pochhammer (n j) (yn i) / pochhammer (n j) (lam / (w : ℝ)))
  let S (i : ℕ) := ((K - f).choose i : ℝ) *
    (stirlingPochhammer α (xα i) / stirlingPochhammer α ((w : ℝ) * lam / (K : ℝ))) *
    ∏ j : Fin f,
      (stirlingPochhammer (n j : ℝ) (yn i) / stirlingPochhammer (n j : ℝ) (lam / (w : ℝ)))
  have hTerm : ∀ i ∈ Finset.range (K - f + 1),
      (r_lo / r_hi) ^ (f + 1) * S i ≤ T i ∧ T i ≤ (r_hi / r_lo) ^ (f + 1) * S i := by
    intro i hi
    have hfi_pos : (0 : ℝ) < ((f + i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let qα := (realPochhammer α (xα i) / stirlingPochhammer α (xα i)) /
      (realPochhammer α ((w : ℝ) * lam / (K : ℝ)) /
        stirlingPochhammer α ((w : ℝ) * lam / (K : ℝ)))
    let qn : Fin f → ℝ := fun j ↦
      (pochhammer (n j) (yn i) / stirlingPochhammer (n j : ℝ) (yn i)) /
      (pochhammer (n j) (lam / (w : ℝ)) / stirlingPochhammer (n j : ℝ) (lam / (w : ℝ)))
    have hqα_b := ratio_bounds_of_Icc hr_lo hr_hi (hα_ratio i hi) hα_w
    have hqn_b := fun j ↦ ratio_bounds_of_Icc hr_lo hr_hi (hn_ratio i hi j) (hn_w j)
    have hEqT : T i = (qα * ∏ j : Fin f, qn j) * S i := by
      have hαEq : realPochhammer α (xα i) / realPochhammer α ((w : ℝ) * lam / (K : ℝ)) =
          qα * (stirlingPochhammer α (xα i) / stirlingPochhammer α ((w : ℝ) * lam / (K : ℝ))) :=
        (ratio_mul_identity (realPochhammer_pos hα.le (div_pos (mul_pos hw_pos hlam) hK_pos)).ne'
          (stirlingPochhammer_pos hα (div_pos (mul_pos hfi_pos hlam) hK_pos)).ne'
          (stirlingPochhammer_pos hα (div_pos (mul_pos hw_pos hlam) hK_pos)).ne').symm
      have hnEq : (∏ j : Fin f, pochhammer (n j) (yn i) / pochhammer (n j) (lam / (w : ℝ))) =
          (∏ j : Fin f, qn j) * ∏ j : Fin f,
            (stirlingPochhammer (n j : ℝ) (yn i) /
              stirlingPochhammer (n j : ℝ) (lam / (w : ℝ))) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ (ratio_mul_identity
          (pochhammer_pos (n j) (div_pos hlam hw_pos)).ne'
          (stirlingPochhammer_pos (Nat.cast_pos.mpr (hn j)) (div_pos hlam hfi_pos)).ne'
          (stirlingPochhammer_pos (Nat.cast_pos.mpr (hn j)) (div_pos hlam hw_pos)).ne').symm
      dsimp only [T, S]; rw [hαEq, hnEq]; ring
    have hprod_lo : (r_lo / r_hi) ^ f ≤ ∏ j : Fin f, qn j := by
      simpa only [Finset.prod_const, Finset.card_fin] using
        Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hq_nn) fun j _ ↦ (hqn_b j).1
    have hprod_hi : ∏ j : Fin f, qn j ≤ (r_hi / r_lo) ^ f := by
      simpa only [Finset.prod_const, Finset.card_fin] using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun j _ ↦ le_trans hq_nn (hqn_b j).1) fun j _ ↦ (hqn_b j).2
    have hS_nn : 0 ≤ S i := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (stirlingPochhammer_pos hα (div_pos (mul_pos hfi_pos hlam) hK_pos)).le
      (stirlingPochhammer_pos hα (div_pos (mul_pos hw_pos hlam) hK_pos)).le))
      (Finset.prod_nonneg fun j _ ↦ div_nonneg
        (stirlingPochhammer_pos (Nat.cast_pos.mpr (hn j)) (div_pos hlam hfi_pos)).le
        (stirlingPochhammer_pos (Nat.cast_pos.mpr (hn j)) (div_pos hlam hw_pos)).le)
    rw [hEqT]
    refine ⟨mul_le_mul_of_nonneg_right ?_ hS_nn, mul_le_mul_of_nonneg_right ?_ hS_nn⟩
    · rw [pow_succ']
      exact mul_le_mul hqα_b.1 hprod_lo (pow_nonneg hq_nn f) (le_trans hq_nn hqα_b.1)
    · rw [pow_succ']
      exact mul_le_mul hqα_b.2 hprod_hi
        (Finset.prod_nonneg fun j _ ↦ le_trans hq_nn (hqn_b j).1) (div_nonneg hr_hi_pos.le hr_lo.le)
  have hSumLo : (r_lo / r_hi) ^ (f + 1) * ∑ i ∈ Finset.range (K - f + 1), S i ≤
      ∑ i ∈ Finset.range (K - f + 1), T i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ (hTerm i hi).1
  have hSumHi : ∑ i ∈ Finset.range (K - f + 1), T i ≤
      (r_hi / r_lo) ^ (f + 1) * ∑ i ∈ Finset.range (K - f + 1), S i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ (hTerm i hi).2
  have hH_eq := hintikkaPosterior_eq_inv_sum (by omega : 0 < K) (by omega : 0 < w) hα.le hlam n
  have hA_eq := hintikkaPosterior_stirling_eq_approxPosterior (K := K) (w := w) (lam := lam)
    hα (fun j ↦ Nat.cast_pos.mpr (hn j))
  have hsumT_pos : 0 < ∑ i ∈ Finset.range (K - f + 1), T i := by
    have h := inv_pos.mpr (hintikkaPosterior_pos hf (by omega : f ≤ K) hfw hα.le hlam n)
    rwa [hH_eq, inv_inv] at h
  rw [hH_eq, ← hA_eq, inv_div_inv]
  refine ⟨?_, ?_⟩
  · have hp : 0 < (r_hi / r_lo) ^ (f + 1) := pow_pos (div_pos hr_hi_pos hr_lo) _
    rw [← show ((r_hi / r_lo) ^ (f + 1))⁻¹ = (r_lo / r_hi) ^ (f + 1) by rw [← inv_pow, inv_div],
      le_div_iff₀ hsumT_pos, inv_mul_le_iff₀ hp]
    exact hSumHi
  · have hp : 0 < (r_lo / r_hi) ^ (f + 1) := pow_pos (div_pos hr_lo hr_hi_pos) _
    rw [← show ((r_lo / r_hi) ^ (f + 1))⁻¹ = (r_hi / r_lo) ^ (f + 1) by rw [← inv_pow, inv_div],
      div_le_iff₀ hsumT_pos, le_inv_mul_iff₀ hp]
    exact hSumLo

/-- Quantitative relative lower bound between Equation (11) (`hintikkaPosterior`) and
Equation (13)/(17) (`approxPosterior`) whenever all Stirling Pochhammer ratios on
`0 ≤ i ≤ K - f` lie in `[r_lo, r_hi]`. -/
theorem le_hintikkaPosterior_div_approxPosterior {f K w : ℕ} {α lam r_lo r_hi : ℝ}
    {n : Fin f → ℕ} (hf : 1 ≤ f) (hfw : f ≤ w) (hwK : w ≤ K) (hα : 0 < α) (hlam : 0 < lam)
    (hn : ∀ j : Fin f, 0 < n j) (hr_lo : 0 < r_lo) (hr_hi : r_lo ≤ r_hi)
    (hα_ratio : ∀ i ∈ Finset.range (K - f + 1),
      r_lo ≤ realPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) /
          stirlingPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) ∧
        realPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) /
          stirlingPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) ≤ r_hi)
    (hn_ratio : ∀ i ∈ Finset.range (K - f + 1), ∀ j : Fin f,
      r_lo ≤ pochhammer (n j) (lam / ((f + i : ℕ) : ℝ)) /
          stirlingPochhammer (n j : ℝ) (lam / ((f + i : ℕ) : ℝ)) ∧
        pochhammer (n j) (lam / ((f + i : ℕ) : ℝ)) /
          stirlingPochhammer (n j : ℝ) (lam / ((f + i : ℕ) : ℝ)) ≤ r_hi) :
    (r_lo / r_hi) ^ (f + 1) ≤
      hintikkaPosterior K α lam n w / approxPosterior K α lam (fun j ↦ (n j : ℝ)) w :=
  (hintikkaPosterior_div_approxPosterior_bounds hf hfw hwK hα hlam hn hr_lo hr_hi
    hα_ratio hn_ratio).1

/-- Quantitative relative upper bound between Equation (11) (`hintikkaPosterior`) and
Equation (13)/(17) (`approxPosterior`) whenever all Stirling Pochhammer ratios on
`0 ≤ i ≤ K - f` lie in `[r_lo, r_hi]`. -/
theorem hintikkaPosterior_div_approxPosterior_le {f K w : ℕ} {α lam r_lo r_hi : ℝ}
    {n : Fin f → ℕ} (hf : 1 ≤ f) (hfw : f ≤ w) (hwK : w ≤ K) (hα : 0 < α) (hlam : 0 < lam)
    (hn : ∀ j : Fin f, 0 < n j) (hr_lo : 0 < r_lo) (hr_hi : r_lo ≤ r_hi)
    (hα_ratio : ∀ i ∈ Finset.range (K - f + 1),
      r_lo ≤ realPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) /
          stirlingPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) ∧
        realPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) /
          stirlingPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) ≤ r_hi)
    (hn_ratio : ∀ i ∈ Finset.range (K - f + 1), ∀ j : Fin f,
      r_lo ≤ pochhammer (n j) (lam / ((f + i : ℕ) : ℝ)) /
          stirlingPochhammer (n j : ℝ) (lam / ((f + i : ℕ) : ℝ)) ∧
        pochhammer (n j) (lam / ((f + i : ℕ) : ℝ)) /
          stirlingPochhammer (n j : ℝ) (lam / ((f + i : ℕ) : ℝ)) ≤ r_hi) :
    hintikkaPosterior K α lam n w / approxPosterior K α lam (fun j ↦ (n j : ℝ)) w ≤
      (r_hi / r_lo) ^ (f + 1) :=
  (hintikkaPosterior_div_approxPosterior_bounds hf hfw hwK hα hlam hn hr_lo hr_hi
    hα_ratio hn_ratio).2

/-- **True asymptotic equivalence of Equations (11) and (13)/(17) (`main.tex:282-302`)**:
for $1 \le f \le w \le K$, $\lambda > 0$, and any count sequence $n^{(k)}$ with
$n_j^{(k)} \to \infty$ for every $j \in \mathrm{Fin}\, f$, the ratio of the exact Hintikka
posterior (Eq. 11) to its Stirling approximation (Eq. 13/17) converges to $1$ along
$(\alpha, k) \to (\infty, \infty)$ (`Filter.atTop ×ˢ Filter.atTop`). -/
theorem tendsto_hintikkaPosterior_div_approxPosterior {f K w : ℕ} {lam : ℝ}
    (hf : 1 ≤ f) (hfw : f ≤ w) (hwK : w ≤ K) (hlam : 0 < lam)
    (nSeq : ℕ → Fin f → ℕ)
    (hnSeq : ∀ j : Fin f, Filter.Tendsto (fun k ↦ nSeq k j) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun p : ℝ × ℕ ↦
        hintikkaPosterior K p.1 lam (nSeq p.2) w /
          approxPosterior K p.1 lam (fun j ↦ (nSeq p.2 j : ℝ)) w)
      (Filter.atTop ×ˢ Filter.atTop) (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hContLo : ContinuousAt (fun δ : ℝ ↦ ((1 - δ) / (1 + δ)) ^ (f + 1)) 0 :=
    ((continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.add continuousAt_id) (by norm_num)).pow (f + 1)
  have hContHi : ContinuousAt (fun δ : ℝ ↦ ((1 + δ) / (1 - δ)) ^ (f + 1)) 0 :=
    ((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by norm_num)).pow (f + 1)
  rcases Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp (by simpa using hContLo.tendsto) ε hε) with
    ⟨r₁, hr₁, hball₁⟩
  rcases Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp (by simpa using hContHi.tendsto) ε hε) with
    ⟨r₂, hr₂, hball₂⟩
  set δ : ℝ := min (1 / 2) (min r₁ r₂ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos (lt_min hr₁ hr₂))
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_r₁ : dist δ 0 < r₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂))
      (min_le_left _ _))
  have hδ_r₂ : dist δ 0 < r₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂))
      (min_le_right _ _))
  have hPowLo : 1 - ε < ((1 - δ) / (1 + δ)) ^ (f + 1) := by
    have hd : dist (((1 - δ) / (1 + δ)) ^ (f + 1)) 1 < ε := hball₁ (Metric.mem_ball.mpr hδ_r₁)
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hPowHi : ((1 + δ) / (1 - δ)) ^ (f + 1) < 1 + ε := by
    have hd : dist (((1 + δ) / (1 - δ)) ^ (f + 1)) 1 < ε := hball₂ (Metric.mem_ball.mpr hδ_r₂)
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hEv_α_pos : ∀ᶠ α : ℝ in Filter.atTop, 0 < α :=
    (Filter.eventually_ge_atTop (1 : ℝ)).mono fun _ h ↦ by linarith
  have hEv_α_ratio : ∀ᶠ α : ℝ in Filter.atTop, ∀ i ∈ Finset.range (K - f + 1),
      1 - δ ≤ realPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) /
          stirlingPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) ∧
        realPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) /
          stirlingPochhammer α (((f + i : ℕ) : ℝ) * lam / (K : ℝ)) ≤ 1 + δ := by
    rw [Filter.eventually_all_finset]; intro i _
    have hx_pos : 0 < ((f + i : ℕ) : ℝ) * lam / (K : ℝ) :=
      div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hlam) (Nat.cast_pos.mpr (by omega))
    exact (Metric.tendsto_nhds.mp (tendsto_realPochhammer_div_stirlingPochhammer hx_pos) δ
      hδ_pos).mono fun α hαd ↦ by rw [Real.dist_eq, abs_lt] at hαd; exact ⟨by linarith, by linarith⟩
  have hEv_n_pos : ∀ᶠ k : ℕ in Filter.atTop, ∀ j : Fin f, 0 < nSeq k j := by
    rw [Filter.eventually_all]; intro j
    exact ((hnSeq j).eventually_ge_atTop 1).mono fun _ h ↦ by omega
  have hEv_n_ratio : ∀ᶠ k : ℕ in Filter.atTop, ∀ i ∈ Finset.range (K - f + 1), ∀ j : Fin f,
      1 - δ ≤ pochhammer (nSeq k j) (lam / ((f + i : ℕ) : ℝ)) /
          stirlingPochhammer (nSeq k j : ℝ) (lam / ((f + i : ℕ) : ℝ)) ∧
        pochhammer (nSeq k j) (lam / ((f + i : ℕ) : ℝ)) /
          stirlingPochhammer (nSeq k j : ℝ) (lam / ((f + i : ℕ) : ℝ)) ≤ 1 + δ := by
    rw [Filter.eventually_all_finset]; intro i _
    rw [Filter.eventually_all]; intro j
    have hy_pos : 0 < lam / ((f + i : ℕ) : ℝ) := div_pos hlam (Nat.cast_pos.mpr (by omega))
    exact (Metric.tendsto_nhds.mp ((tendsto_pochhammer_div_stirlingPochhammer hy_pos).comp
      (hnSeq j)) δ hδ_pos).mono fun k hkd ↦ by
      rw [Function.comp_apply, Real.dist_eq, abs_lt] at hkd; exact ⟨by linarith, by linarith⟩
  refine ((hEv_α_pos.and hEv_α_ratio).prod_mk (hEv_n_pos.and hEv_n_ratio)).mono
    fun p ⟨⟨hα_pos, hα_r⟩, ⟨hn_pos, hn_r⟩⟩ ↦ ?_
  have hLoB := le_hintikkaPosterior_div_approxPosterior hf hfw hwK hα_pos hlam hn_pos
    (by linarith) (by linarith) hα_r hn_r
  have hHiB := hintikkaPosterior_div_approxPosterior_le hf hfw hwK hα_pos hlam hn_pos
    (by linarith) (by linarith) hα_r hn_r
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end RealStirlingAsymptotics

end Papers.arxiv_2508_21755

end
