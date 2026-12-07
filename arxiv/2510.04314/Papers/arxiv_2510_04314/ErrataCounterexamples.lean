module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny, "Relative Divergence
   and Maximum Relative Divergence Principle for Grading Functions on Partially Ordered Sets",
   arXiv:2510.04314 (v1), https://arxiv.org/abs/2510.04314. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Papers.arxiv_2510_04314.Defs
public import Papers.arxiv_2510_04314.PosetMRDP
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Counterexamples for Source Statement Discrepancies

Concrete, compiling counterexamples on genuine carriers satisfying all standing
assumptions of Dukhovny (`arXiv:2510.04314v1`), witnessing the formula
discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- `erratum1_normalized_entropy_counterexample`: on $W = \{0, 1, 2\}$ with
  $F(i) = i$ ($m = 0, M = 2$), $\mathcal{H}(F) = 0$ whereas
  $\mathcal{H}(\hat{F}) + \ln(M - m) = 2\ln 2 \ne 0$.
- `erratum2a_prop_2_1_1_max_value_counterexample`: for $n = 2, K = 1, m_0 = 0, m_1 = 2$,
  the paper's expression $\Delta_1 m\,\Delta_1 n - \Delta_1 m \ln \Delta_1 n = 4 - 2\ln 2$
  disagrees with the true maximum General Entropy $0$.
- `erratum2b_prop_2_1_1_intercept_counterexample`: for $n = 2, K = 1, m_0 = 0, m_1 = 2$,
  the paper's intercept $a_1 = m_1 - b_1 n_0 = 2$ yields $a_1 + b_1 n_1 = 4 \ne 2 = m_1$.
- `erratum3_prop_4_1_1_null_symbol_counterexample`: for $K = 1, n_0 = 1$, $F_0(i) = i$,
  and $G_0(i) = 2i \ne N_0(i)$, $\mathcal{D}(F_0 \Vert G_0) = \ln 2 \ne 0 =
  \mathcal{D}(F_0 \Vert N_0)$.
- `discrepancy4_prop_3_3_2_extendGF_counterexample`: on the 2-element discrete poset
  `TwoAntichain` with $F(a) = 0, F(b) = 1$, `F` is a grading function but
  `OrderEnclosure.extendGF F` is not strictly monotone (and no range-preserving
  grading-function extension exists).

## Source correspondence

- `MRDP_for_GFs_on_Posets.tex` lines 93--96,
  lines 128 and 137 (Proposition 2.1.1), lines 237--238 (Proposition 3.3.2),
  and lines 416--421 (Proposition 4.1.1).
-/

namespace Papers.arxiv_2510_04314

open Finset Real

public section

/-- **Erratum 1 counterexample (`MRDP_for_GFs_on_Posets.tex:93--96`)**:
On the 3-element chain $W = \{0, 1, 2\}$ (`Fin 3`) with the grading function
$F = \mathrm{natChainGF}\,2$ ($m = F(0) = 0 < 2 = F(2) = M$),
$\mathcal{H}(F) = 0$ whereas the source expression
$\mathcal{H}(\hat{F}) + \ln(M - m)$ evaluates to $2 \ln 2 \ne 0$. -/
theorem erratum1_normalized_entropy_counterexample :
    let c₀ : Fin 3 ↪o Fin 3 := RelEmbedding.refl (· ≤ ·)
    let F : Fin 3 → ℝ := natChainGF 2
    let m : ℝ := F (c₀ 0)
    let M : ℝ := F (c₀ (Fin.last 2))
    IsGradingFunction F ∧ m < M ∧
      chainGeneralEntropy F c₀ ≠
        chainGeneralEntropy (normalizedGF m M F) c₀ + Real.log (M - m) := by
  intro c₀ F m M
  have hF : IsGradingFunction F := isGradingFunction_natChainGF 2
  have hm : m = 0 := by simp [m, F, c₀]
  have hM : M = 2 := by simp [M, F, c₀]
  have hmM : m < M := by linarith
  have hLHS : chainGeneralEntropy F c₀ = 0 := by
    simp [chainGeneralEntropy_def, chainIncrement_apply, F, c₀]
  have hRHS : chainGeneralEntropy (normalizedGF m M F) c₀ + Real.log (M - m) =
      2 * Real.log 2 := by
    simp only [chainGeneralEntropy_def, Fin.sum_univ_two, chainIncrement_apply,
      normalizedGF_apply, hm, hM, F, c₀, natChainGF_apply]
    norm_num
    have hhalf : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hhalf]
    ring
  refine ⟨hF, hmM, ?_⟩
  rw [hLHS, hRHS]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- **Erratum 2a counterexample (`MRDP_for_GFs_on_Posets.tex:128`)**:
For $n = 2$, $K = 1$, $n_0 = 0, n_1 = 2$, $m_0 = 0, m_1 = 2$ ($\Delta_1 n = 2$,
$\Delta_1 m = 2$), the unique maximum General Entropy among grading functions on
$\{0, 1, 2\}$ with $F(0) = 0, F(2) = 2$ is $0$, whereas the source formula
$\Delta_1 m\,\Delta_1 n - \Delta_1 m \ln \Delta_1 n$ equals $4 - 2\ln 2 \ne 0$. -/
theorem erratum2a_prop_2_1_1_max_value_counterexample :
    let Δn : ℝ := 2
    let Δm : ℝ := 2
    chainGeneralEntropy (natChainGF 2) (RelEmbedding.refl (· ≤ ·)) = 0 ∧
      Δm * Δn - Δm * Real.log Δn ≠
        Δm * Real.log Δn - Δm * Real.log Δm := by
  intro Δn Δm
  have h0 : chainGeneralEntropy (natChainGF 2) (RelEmbedding.refl (· ≤ ·)) = 0 := by
    simp [chainGeneralEntropy_def, chainIncrement_apply]
  refine ⟨h0, ?_⟩
  simp only [Δn, Δm]
  have hlog2 : Real.log 2 < 1 := by
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  linarith

/-- **Erratum 2b counterexample (`MRDP_for_GFs_on_Posets.tex:137`)**:
For $n_0 = 0, n_1 = 2, m_0 = 0, m_1 = 2$, $b_1 = \Delta_1 m / \Delta_1 n = 1$,
the source's intercept formula $a_1 = m_1 - b_1 n_0$ evaluates to $2$, so
$a_1 + b_1 n_1 = 4 \ne 2 = m_1$, violating $F(n_1) = m_1$. -/
theorem erratum2b_prop_2_1_1_intercept_counterexample :
    let n₀ : ℝ := 0
    let n₁ : ℝ := 2
    let m₀ : ℝ := 0
    let m₁ : ℝ := 2
    let b₁ : ℝ := (m₁ - m₀) / (n₁ - n₀)
    let a₁_source : ℝ := m₁ - b₁ * n₀
    let a₁_repaired : ℝ := m₁ - b₁ * n₁
    a₁_source + b₁ * n₁ ≠ m₁ ∧ a₁_repaired + b₁ * n₁ = m₁ := by
  intro n₀ n₁ m₀ m₁ b₁ a₁_source a₁_repaired
  norm_num [n₀, n₁, m₀, m₁, b₁, a₁_source, a₁_repaired]

/-- **Erratum 3 counterexample (`MRDP_for_GFs_on_Posets.tex:416--421`)**:
For a 1-factor chain bundle with $n_0 = 1$, $F_0(i) = i$, and $G_0(i) = 2i$,
both $F_0$ and $G_0$ are strict grading functions on $\{0, 1\}$, and
$\mathcal{D}(F_0 \Vert G_0)\vert_{W_0} = \ln 2 \ne 0 =
\mathcal{D}(F_0 \Vert N_0)\vert_{W_0}$. -/
theorem erratum3_prop_4_1_1_null_symbol_counterexample :
    let c₀ : Fin 2 ↪o Fin 2 := RelEmbedding.refl (· ≤ ·)
    let F₀ : Fin 2 → ℝ := natChainGF 1
    let G₀ : Fin 2 → ℝ := fun i ↦ 2 * (i : ℝ)
    IsGradingFunction F₀ ∧ IsGradingFunction G₀ ∧
      chainRelDiv F₀ G₀ c₀ ≠ chainRelDiv F₀ (natChainGF 1) c₀ := by
  intro c₀ F₀ G₀
  have hF : IsGradingFunction F₀ := isGradingFunction_natChainGF 1
  have hG : IsGradingFunction G₀ := by
    intro i j hij
    simp only [G₀]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (by norm_num)
  have hFG : chainRelDiv F₀ G₀ c₀ = Real.log 2 := by
    simp only [chainRelDiv_def, Fin.sum_univ_one, chainIncrement_apply, F₀, G₀, c₀,
      natChainGF_apply]
    norm_num
    rw [one_div, Real.log_inv]
    ring
  have hFN : chainRelDiv F₀ (natChainGF 1) c₀ = 0 := by
    simp [chainRelDiv_def, chainIncrement_apply, F₀, c₀]
  refine ⟨hF, hG, ?_⟩
  rw [hFG, hFN]
  exact (Real.log_pos (by norm_num)).ne'

/-- Two-element antichain `{a, b}` with the discrete partial order (`x ≤ y ↔ x = y`). -/
inductive TwoAntichain : Type
  | a
  | b
  deriving DecidableEq, Repr

instance : PartialOrder TwoAntichain where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

instance : Nonempty TwoAntichain := ⟨.a⟩

/-- **Proposition 3.3.2 extension counterexample (`MRDP_for_GFs_on_Posets.tex:237--238`)**:
On the nonempty 2-element discrete poset `TwoAntichain` (which has no least and no
greatest element), `F` taking values `0` and `1` is a grading function, yet
`OrderEnclosure.extendGF F` is not a grading function (and no grading function on
`OrderEnclosure TwoAntichain` extending `F` can remain inside
`[sInf (Set.range F), sSup (Set.range F)] = [0, 1]`). -/
theorem discrepancy4_prop_3_3_2_extendGF_counterexample :
    let F : TwoAntichain → ℝ := fun x ↦ match x with | .a => 0 | .b => 1
    IsGradingFunction F ∧
      ¬ IsGradingFunction (OrderEnclosure.extendGF F) ∧
      ¬ ∃ G : OrderEnclosure TwoAntichain → ℝ,
        IsGradingFunction G ∧
          (∀ w : TwoAntichain, G (OrderEnclosure.embed w) = F w) ∧
          Set.range G ⊆ Set.Icc (sInf (Set.range F)) (sSup (Set.range F)) := by
  intro F
  have hF : IsGradingFunction F := fun _ _ hxy ↦ absurd hxy.1.symm hxy.2
  have hnb : ¬ ∃ x : TwoAntichain, ∀ w : TwoAntichain, x ≤ w := by
    rintro ⟨x, hx⟩
    cases x
    · cases (hx .b)
    · cases (hx .a)
  have hlt : (⊥ : OrderEnclosure TwoAntichain) < OrderEnclosure.embed .a :=
    lt_of_le_of_ne bot_le fun h ↦ OrderEnclosure.bot_not_mem_range hnb ⟨.a, h.symm⟩
  have hbdd : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    cases w <;> norm_num [F]
  have hinf : sInf (Set.range F) = 0 := by
    refine le_antisymm (csInf_le hbdd ⟨.a, rfl⟩) (le_csInf (Set.range_nonempty F) ?_)
    rintro _ ⟨w, rfl⟩
    cases w <;> norm_num [F]
  refine ⟨hF, ?_, ?_⟩
  · intro hExt
    have h1 := hExt hlt
    rw [OrderEnclosure.extendGF_bot F hnb, OrderEnclosure.extendGF_embed, hinf] at h1
    exact lt_irrefl 0 h1
  · rintro ⟨G, hG_gf, hG_ext, hG_range⟩
    have hlt_G := hG_gf hlt
    rw [hG_ext .a] at hlt_G
    have hbot_mem : G ⊥ ∈ Set.Icc (sInf (Set.range F)) (sSup (Set.range F)) :=
      hG_range ⟨⊥, rfl⟩
    have hbot_nonneg : 0 ≤ G ⊥ := hinf ▸ hbot_mem.1
    change G ⊥ < 0 at hlt_G
    linarith

end

end Papers.arxiv_2510_04314
