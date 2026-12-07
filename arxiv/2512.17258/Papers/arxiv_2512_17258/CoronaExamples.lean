module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Nobuaki Obata,
   Aditya Purwa Santika, "Quadratic Embedding Constants of Corona Graphs", arXiv:2512.17258,
   https://arxiv.org/abs/2512.17258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17258.MainFormula
public import Papers.arxiv_2512_17258.RegularSpectra

/-!
# Regular-Fiber Formulas, Canonical Corona QEC Examples, and Extremal Characterization

This module formalizes the regular-fiber quadratic embedding constant formulas, all seven canonical
corona families ($G \odot \bar{K}_n$, double stars $K_2 \odot \bar{K}_n$, bearded complete graphs
$K_m \odot K_1$, cluster fibers $G \odot p K_q$, complete fibers $G \odot K_n$, even-cycle union
fibers $G \odot p C_q$, and non-regular two-clique-size fibers
$G \odot (p_1 K_{q_1} \cup p_2 K_{q_2})$), the strict lower bound
$\mathrm{QEC}(G \odot H) > -2 + \sqrt{2}$ for $|V_1| \ge 2$ and $|V_2| \ge 2$, the formal
refutation of the over-narrow extremal claim in Remark 5.8, and the sharp repaired extremal
characterization
$\mathrm{QEC}(G \odot H) = -2 + \sqrt{2} \iff G = \top \wedge \mathrm{Subsingleton}\;V_2$
for Ferdi, Edy Tri Baskoro, Nobuaki Obata, and Aditya Purwa Santika,
*Quadratic Embedding Constants of Corona Graphs*
(`FBOS_QEC_CoronaGraph_20251219.tex`, Subsection 4.4 and Section 5).

## Main declarations

- **Regular-fiber corona QEC theorems**:
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_isRegularOfDegree`,
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_radical_of_isRegularOfDegree`,
  `Papers.arxiv_2512_17258.connected_qec_corona_of_isRegularOfDegree_of_sInf_eq_neg_two`,
`Papers.arxiv_2512_17258.connected_qec_corona_eq_radical_of_isRegularOfDegree_of_sInf_eq_neg_two`.
- **Empty-fiber coronas $G \odot \bar{K}_n$, double stars, and bearded complete graphs**:
  `Papers.arxiv_2512_17258.coronaOmega_bot`, `Papers.arxiv_2512_17258.coronaLambdaStar_bot`,
  `Papers.arxiv_2512_17258.coronaPsi_bot`, `Papers.arxiv_2512_17258.coronaPsiInv_bot`,
  `Papers.arxiv_2512_17258.connected_qec_corona_bot`,
  `Papers.arxiv_2512_17258.connected_qec_corona_bot_eq_radical`,
  `Papers.arxiv_2512_17258.connected_qec_corona_bot_fin`,
  `Papers.arxiv_2512_17258.qec_corona_completeGraph_two_bot`,
  `Papers.arxiv_2512_17258.qec_corona_completeGraph_two_bot_fin`,
  `Papers.arxiv_2512_17258.qec_corona_completeGraph_of_unique`,
  `Papers.arxiv_2512_17258.qec_corona_completeGraph_fin_one`.
- **Disjoint unions of cliques $G \odot p K_q$ and complete fibers $G \odot K_n$**:
  `Papers.arxiv_2512_17258.spectrum_adjMatrix_disjointUnion_completeGraph`,
  `Papers.arxiv_2512_17258.mainEigenvalues_disjointUnion_completeGraph`,
  `Papers.arxiv_2512_17258.connected_qec_corona_disjointUnion_completeGraph_eq_coronaPsiInv`,
  `Papers.arxiv_2512_17258.connected_qec_corona_disjointUnion_completeGraph`,
  `Papers.arxiv_2512_17258.connected_qec_corona_completeGraph_eq_coronaPsiInv`,
  `Papers.arxiv_2512_17258.connected_qec_corona_completeGraph`,
  `Papers.arxiv_2512_17258.connected_qec_corona_completeGraph_fin`.
- **Disjoint unions of cycles $G \odot p C_q$ and branch witness on $C_4$**:
  `Papers.arxiv_2512_17258.mainEigenvalues_disjointUnion_cycleGraph`,
  `Papers.arxiv_2512_17258.coronaOmega_disjointUnion_cycleGraph`,
  `Papers.arxiv_2512_17258.coronaLambdaStar_disjointUnion_cycleGraph`,
  `Papers.arxiv_2512_17258.coronaPsi_disjointUnion_cycleGraph`,
  `Papers.arxiv_2512_17258.coronaPsiInv_disjointUnion_cycleGraph`,
  `Papers.arxiv_2512_17258.sInf_spectrum_adjMatrix_disjointUnion_cycleGraph_of_even`,
  `Papers.arxiv_2512_17258.connected_qec_corona_disjointUnion_cycleGraph_of_even_pos`,
  `Papers.arxiv_2512_17258.connected_qec_corona_disjointUnion_cycleGraph_of_even`,
  `Papers.arxiv_2512_17258.qec_corona_cycleGraph_four_witness`.
- **Non-regular two-clique-size disjoint union $G \odot (p_1 K_{q_1} \cup p_2 K_{q_2})$**:
  `Papers.arxiv_2512_17258.connected_qec_corona_twoCliqueUnionGraph`,
  `Papers.arxiv_2512_17258.connected_isGreatest_coronaPsi_eq_qec_corona_twoCliqueUnionGraph`,
  `Papers.arxiv_2512_17258.coronaPsi_twoCliqueUnionGraph_neg_one`.
- **Extremal $-2 + \sqrt{2}$ lower bound, Remark 5.8 counterexample, and repaired theorem**:
  `Papers.arxiv_2512_17258.qec_corona_completeGraph_two_two`,
  `Papers.arxiv_2512_17258.qec_corona_completeGraph_two_disjointUnion_two_one`,
  `Papers.arxiv_2512_17258.connected_neg_two_add_sqrt_two_lt_qec_corona_of_nontrivial`,
  `Papers.arxiv_2512_17258.qec_corona_completeGraph_three_one_counterexample`,
  `Papers.arxiv_2512_17258.not_forall_qec_corona_eq_neg_two_add_sqrt_two_imp_iso_pathGraph_four`,
  `Papers.arxiv_2512_17258.connected_qec_eq_neg_one_iff_eq_top`,
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_neg_two_add_sqrt_two_iff`.

## Source correspondence

Corresponds to `FBOS_QEC_CoronaGraph_20251219.tex`:
- Subsection 4.4 (`lines 2023–2149`):
  - `\label{04thm:main formula for regular graph}`, `\label{03eqn:QEC(GoH) for a regular H}`:
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_isRegularOfDegree`,
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_radical_of_isRegularOfDegree`.
  - `\label{04thm:QEC for H with minev=-2}`:
    `Papers.arxiv_2512_17258.connected_qec_corona_of_isRegularOfDegree_of_sInf_eq_neg_two`,
`Papers.arxiv_2512_17258.connected_qec_corona_eq_radical_of_isRegularOfDegree_of_sInf_eq_neg_two`.
- Section 5 (`lines 2165–2496`):
  - `\label{05ex:H=empty graph}`, `\label{03eqn:psi_H* inverse for empty graph}`
    (`lines 2167–2223`): `Papers.arxiv_2512_17258.coronaOmega_bot`,
    `Papers.arxiv_2512_17258.coronaLambdaStar_bot`, `Papers.arxiv_2512_17258.coronaPsi_bot`,
    `Papers.arxiv_2512_17258.coronaPsiInv_bot`,
    `Papers.arxiv_2512_17258.connected_qec_corona_bot`,
    `Papers.arxiv_2512_17258.connected_qec_corona_bot_eq_radical`,
    `Papers.arxiv_2512_17258.connected_qec_corona_bot_fin`.
  - `\label{05ex:H=double star}` (`lines 2225–2237`):
    `Papers.arxiv_2512_17258.qec_corona_completeGraph_two_bot`,
    `Papers.arxiv_2512_17258.qec_corona_completeGraph_two_bot_fin`.
  - `\label{05ex:bearded complete graph}` (`lines 2239–2254`):
    `Papers.arxiv_2512_17258.qec_corona_completeGraph_of_unique`,
    `Papers.arxiv_2512_17258.qec_corona_completeGraph_fin_one`.
  - `\label{05ex:H=pKq}` (`lines 2256–2326`):
    `Papers.arxiv_2512_17258.spectrum_adjMatrix_disjointUnion_completeGraph`,
    `Papers.arxiv_2512_17258.mainEigenvalues_disjointUnion_completeGraph`,
    `Papers.arxiv_2512_17258.connected_qec_corona_disjointUnion_completeGraph_eq_coronaPsiInv`,
    `Papers.arxiv_2512_17258.connected_qec_corona_disjointUnion_completeGraph`.
  - `\label{05ex:H=Kn}` (`lines 2328–2343`):
    `Papers.arxiv_2512_17258.connected_qec_corona_completeGraph_eq_coronaPsiInv`,
    `Papers.arxiv_2512_17258.connected_qec_corona_completeGraph`,
    `Papers.arxiv_2512_17258.connected_qec_corona_completeGraph_fin`.
  - `\label{05ex:H=pCq}`, `\label{05eqn:in Ex 5.6}` (`lines 2346–2397`):
    `Papers.arxiv_2512_17258.mainEigenvalues_disjointUnion_cycleGraph`,
    `Papers.arxiv_2512_17258.coronaOmega_disjointUnion_cycleGraph`,
    `Papers.arxiv_2512_17258.coronaLambdaStar_disjointUnion_cycleGraph`,
    `Papers.arxiv_2512_17258.coronaPsi_disjointUnion_cycleGraph`,
    `Papers.arxiv_2512_17258.coronaPsiInv_disjointUnion_cycleGraph`,
    `Papers.arxiv_2512_17258.sInf_spectrum_adjMatrix_disjointUnion_cycleGraph_of_even`,
    `Papers.arxiv_2512_17258.connected_qec_corona_disjointUnion_cycleGraph_of_even_pos`,
    `Papers.arxiv_2512_17258.connected_qec_corona_disjointUnion_cycleGraph_of_even`,
    `Papers.arxiv_2512_17258.qec_corona_cycleGraph_four_witness`.
  - Example 5.7 (`lines 2403–2472`):
    `Papers.arxiv_2512_17258.connected_qec_corona_twoCliqueUnionGraph`,
    `Papers.arxiv_2512_17258.connected_isGreatest_coronaPsi_eq_qec_corona_twoCliqueUnionGraph`,
    `Papers.arxiv_2512_17258.coronaPsi_twoCliqueUnionGraph_neg_one`.
  - Remark 5.8 (`lines 2476–2496`):
    `Papers.arxiv_2512_17258.qec_corona_completeGraph_two_two`,
    `Papers.arxiv_2512_17258.qec_corona_completeGraph_two_disjointUnion_two_one`,
    `Papers.arxiv_2512_17258.connected_neg_two_add_sqrt_two_lt_qec_corona_of_nontrivial`,
    `Papers.arxiv_2512_17258.qec_corona_completeGraph_three_one_counterexample`,
  `Papers.arxiv_2512_17258.not_forall_qec_corona_eq_neg_two_add_sqrt_two_imp_iso_pathGraph_four`,
    `Papers.arxiv_2512_17258.connected_qec_eq_neg_one_iff_eq_top`,
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_neg_two_add_sqrt_two_iff`.

## Formalization notes

In Remark 5.8 (`lines 2490–2492`), after establishing $\mathrm{QEC}(G \odot H) > -2 + \sqrt{2}$
whenever $|V_1| \ge 2$ and $|V_2| \ge 2$, the source paper states that
$\mathrm{QEC}(G \odot H) = -2 + \sqrt{2}$ holds if and only if $G \cong K_2$ and $H \cong K_1$
(that is, $G \odot H \cong P_4$). However, the "only if" implication does not hold in general: as
shown in Example 5.3 (`\label{05ex:bearded complete graph}`, `lines 2248–2250`), every bearded
complete graph $K_m \odot K_1$ with $m \ge 3$ also has $\mathrm{QEC}(K_m \odot K_1) = -2 +
\sqrt{2}$,
whereas $|V(K_3 \odot K_1)| = 6 \neq 4$ so $K_3 \not\cong K_2$ and $K_3 \odot K_1 \not\cong P_4$.
We formalize the counterexample on $K_3 \odot K_1$ in
`Papers.arxiv_2512_17258.qec_corona_completeGraph_three_one_counterexample` and
`Papers.arxiv_2512_17258.not_forall_qec_corona_eq_neg_two_add_sqrt_two_imp_iso_pathGraph_four`,
and prove the sharp characterization
`Papers.arxiv_2512_17258.connected_qec_corona_eq_neg_two_add_sqrt_two_iff`: for connected $G$ on
nontrivial finite $V_1$ and $H$ on nonempty finite $V_2$, $\mathrm{QEC}(G \odot H) = -2 + \sqrt{2}$
holds if and only if $G = \top$ ($G \cong K_{|V_1|}$) and $V_2$ is subsingleton
($|V_2| = 1$, i.e., $H \cong K_1$).
-/

public section

namespace Papers.arxiv_2512_17258

open Set SimpleGraph
open scoped Matrix Papers.arxiv_2512_17258

/-! ### 1. Regular-Fiber Formulas for $\mathrm{QEC}(G \odot H)$ -/

section RegularFiberFormulas

private lemma coronaPsiInv_zero_eq_zero_of_neg_two_le_sInf {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    [DecidableEq V₂] {H : SimpleGraph V₂} [DecidableRel H.Adj]
    (hmin : -2 ≤ sInf (spectrum ℝ (H.adjMatrix ℝ))) : coronaPsiInv H 0 = 0 := by
  have hleast : IsLeast (H.mainEigenvalues ∪ {-2}) (-2) :=
    ⟨Or.inr rfl, fun x hx ↦ hx.elim
      (fun hm ↦ hmin.trans ((isLeast_sInf_spectrum_adjMatrix H).2
        (mainEigenvalues_subset_spectrum_adjMatrix H hm)))
      (fun hEq ↦ (Set.mem_singleton_iff.mp hEq).ge)⟩
  rw [coronaPsiInv_zero H, hleast.csInf_eq]; ring

/-- For connected `G` on a nontrivial finite vertex type `V₁` and `κ`-regular `H` on a nonempty
finite vertex type `V₂`, if `-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)` and
`-2 - sInf (spectrum ℝ (H.adjMatrix ℝ)) ≤ -((κ : ℝ) + 2) / ((Fintype.card V₂ : ℝ) + 1)`, then
`(G.corona H).qec = coronaPsiInv H G.qec`. -/
theorem connected_qec_corona_eq_coronaPsiInv_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂] [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [H.LocallyFinite] [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ))
    (hmin : -2 - sInf (spectrum ℝ (H.adjMatrix ℝ)) ≤
      -((κ : ℝ) + 2) / ((Fintype.card V₂ : ℝ) + 1)) :
    (G.corona H).qec = coronaPsiInv H G.qec := by
  have hl : coronaLambdaStar H < coronaPsiInv H G.qec :=
    coronaLambdaStar_lt_coronaPsiInv H G.qec
  rw [isRegularOfDegree_coronaLambdaStar_eq hH] at hl
  have hsup : coronaGamma3Sup G H ≤ (coronaPsiInv H G.qec : EReal) :=
    (coronaGamma3Sup_le G H).trans (EReal.coe_le_coe_iff.mpr (by linarith))
  have hmax := connected_coe_qec_corona_eq_max_coronaGamma3Sup hG hev
  rw [max_eq_left hsup] at hmax
  exact EReal.coe_injective hmax

/-- Explicit quadratic radical formula for `(G.corona H).qec` when `G` is connected on a nontrivial
finite vertex type `V₁`, `H` is `κ`-regular on a nonempty finite vertex type `V₂`,
`-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`, and
`-2 - sInf (spectrum ℝ (H.adjMatrix ℝ)) ≤ -((κ : ℝ) + 2) / ((Fintype.card V₂ : ℝ) + 1)`. -/
theorem connected_qec_corona_eq_radical_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂] [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [H.LocallyFinite] [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ))
    (hmin : -2 - sInf (spectrum ℝ (H.adjMatrix ℝ)) ≤
      -((κ : ℝ) + 2) / ((Fintype.card V₂ : ℝ) + 1)) :
    (G.corona H).qec = ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) +
      Real.sqrt ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) ^ 2 +
        4 * ((κ : ℝ) + 2) * G.qec)) / 2 := by
  rw [connected_qec_corona_eq_coronaPsiInv_of_isRegularOfDegree hG hH hev hmin,
    isRegularOfDegree_coronaPsiInv_eq hH]

/-- Dichotomy formula for `(G.corona H).qec` when `G` is connected on a nontrivial finite vertex
type `V₁` and `H` is `κ`-regular on a nonempty finite vertex type `V₂` with minimum adjacency
eigenvalue `sInf (spectrum ℝ (H.adjMatrix ℝ)) = -2`: `(G.corona H).qec` equals
`coronaPsiInv H G.qec` if `0 < G.qec`, and `0` otherwise. -/
theorem connected_qec_corona_of_isRegularOfDegree_of_sInf_eq_neg_two {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂] [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [H.LocallyFinite] [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hmin : sInf (spectrum ℝ (H.adjMatrix ℝ)) = -2) :
    (G.corona H).qec = if 0 < G.qec then coronaPsiInv H G.qec else 0 := by
  split_ifs with hpos
  · have h0 : coronaPsiInv H 0 = 0 := coronaPsiInv_zero_eq_zero_of_neg_two_le_sInf hmin.symm.le
    have hpsi_pos : 0 < coronaPsiInv H G.qec := h0 ▸ strictMono_coronaPsiInv H hpos
    exact connected_qec_corona_eq_coronaPsiInv_of_lt_sInf hG (by linarith)
  · exact connected_qec_corona_eq_zero_of_right hG (not_lt.mp hpos)
      ((isRegularOfDegree_qec_join_completeGraph_unit_eq_zero_iff hH).mpr hmin)

/-- Explicit radical dichotomy formula for `(G.corona H).qec` when `G` is connected on a nontrivial
finite vertex type `V₁` and `H` is `κ`-regular on a nonempty finite vertex type `V₂` with
`sInf (spectrum ℝ (H.adjMatrix ℝ)) = -2`. -/
theorem connected_qec_corona_eq_radical_of_isRegularOfDegree_of_sInf_eq_neg_two {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂] [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [H.LocallyFinite] [DecidableRel H.Adj] {κ : ℕ}
    (hG : G.Connected) (hH : H.IsRegularOfDegree κ)
    (hmin : sInf (spectrum ℝ (H.adjMatrix ℝ)) = -2) :
    (G.corona H).qec = if 0 < G.qec then
      ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) +
        Real.sqrt ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((κ : ℝ) + 2)) ^ 2 +
          4 * ((κ : ℝ) + 2) * G.qec)) / 2
      else 0 := by
  rw [connected_qec_corona_of_isRegularOfDegree_of_sInf_eq_neg_two hG hH hmin,
    isRegularOfDegree_coronaPsiInv_eq hH]

end RegularFiberFormulas

/-! ### 2. Empty-Fiber Coronas $G \odot \bar{K}_n$, Double Stars, and Bearded Complete Graphs -/

section EmptyFiberAndStars

/-- Closed-form expression for `coronaOmega (⊥ : SimpleGraph V₂) lam` on a nonempty finite vertex
type `V₂` away from its unique pole `lam = -2`. -/
theorem coronaOmega_bot {V₂ : Type*} [Fintype V₂] [Nonempty V₂] {lam : ℝ} (hlam : lam ≠ -2) :
    coronaOmega (⊥ : SimpleGraph V₂) lam =
      (((Fintype.card V₂ : ℝ) + 1) * lam + 2) / (2 + lam) := by
  simpa using isRegularOfDegree_coronaOmega_eq (IsRegularOfDegree.bot (V :=
    V₂)) (by simpa using hlam)

/-- On a nonempty finite vertex type `V₂`, the largest zero of `coronaOmega (⊥ : SimpleGraph V₂)`
equals `-2 / ((Fintype.card V₂ : ℝ) + 1)`. -/
theorem coronaLambdaStar_bot {V₂ : Type*} [Fintype V₂] [Nonempty V₂] :
    coronaLambdaStar (⊥ : SimpleGraph V₂) = -2 / ((Fintype.card V₂ : ℝ) + 1) := by
  simpa using isRegularOfDegree_coronaLambdaStar_eq (IsRegularOfDegree.bot (V := V₂))

/-- Closed-form expression for `coronaPsi (⊥ : SimpleGraph V₂) lam` on a nonempty finite vertex
type `V₂` away from `lam = -2 / ((Fintype.card V₂ : ℝ) + 1)`. -/
theorem coronaPsi_bot {V₂ : Type*} [Fintype V₂] [Nonempty V₂] {lam : ℝ}
    (hlam : lam ≠ -2 / ((Fintype.card V₂ : ℝ) + 1)) :
    coronaPsi (⊥ : SimpleGraph V₂) lam =
      lam * (lam + 2) / (((Fintype.card V₂ : ℝ) + 1) * lam + 2) := by
  simpa [add_assoc] using
    isRegularOfDegree_coronaPsi_eq (IsRegularOfDegree.bot (V := V₂)) (by simpa using hlam)

/-- Closed-form quadratic radical expression for `coronaPsiInv (⊥ : SimpleGraph V₂) y` on a
nonempty finite vertex type `V₂`. -/
theorem coronaPsiInv_bot {V₂ : Type*} [Fintype V₂] [Nonempty V₂] (y : ℝ) :
    coronaPsiInv (⊥ : SimpleGraph V₂) y =
      ((((Fintype.card V₂ : ℝ) + 1) * y - 2) +
        Real.sqrt ((((Fintype.card V₂ : ℝ) + 1) * y - 2) ^ 2 + 8 * y)) / 2 := by
  rw [isRegularOfDegree_coronaPsiInv_eq (IsRegularOfDegree.bot (V := V₂)) y]
  norm_num

/-- For any connected graph `G` on a nontrivial finite vertex type `V₁` and any nonempty finite
vertex type `V₂`, `(G.corona (⊥ : SimpleGraph V₂)).qec = coronaPsiInv (⊥ : SimpleGraph V₂) G.qec`.
-/
theorem connected_qec_corona_bot {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂]
    [Nonempty V₂] {G : SimpleGraph V₁} (hG : G.Connected) :
    (G.corona (⊥ : SimpleGraph V₂)).qec = coronaPsiInv (⊥ : SimpleGraph V₂) G.qec := by
  classical
  have hn : (1 : ℝ) ≤ (Fintype.card V₂ : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hl : -2 / ((Fintype.card V₂ : ℝ) + 1) < coronaPsiInv (⊥ : SimpleGraph V₂) G.qec :=
    coronaLambdaStar_bot (V₂ := V₂) ▸ coronaLambdaStar_lt_coronaPsiInv (⊥ : SimpleGraph V₂) G.qec
  have hgt : -1 ≤ -2 / ((Fintype.card V₂ : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  refine connected_qec_corona_eq_coronaPsiInv_of_isRegularOfDegree hG IsRegularOfDegree.bot ?_ ?_
  · rw [spectrum_adjMatrix_bot, Set.mem_singleton_iff]; linarith
  · rw [sInf_spectrum_adjMatrix_bot]; norm_num
    rw [le_div_iff₀ (by linarith)]; linarith

/-- Explicit radical formula for `(G.corona (⊥ : SimpleGraph V₂)).qec` when `G` is connected on a
nontrivial finite vertex type `V₁` and `V₂` is a nonempty finite vertex type. -/
theorem connected_qec_corona_bot_eq_radical {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] [Nonempty V₂] {G : SimpleGraph V₁} (hG : G.Connected) :
    (G.corona (⊥ : SimpleGraph V₂)).qec =
      ((((Fintype.card V₂ : ℝ) + 1) * G.qec - 2) +
        Real.sqrt ((((Fintype.card V₂ : ℝ) + 1) * G.qec - 2) ^ 2 + 8 * G.qec)) / 2 := by
  rw [connected_qec_corona_bot hG, coronaPsiInv_bot]

/-- Specialization of `connected_qec_corona_bot_eq_radical` to empty fibers on `Fin n` (`1 ≤ n`).
-/
theorem connected_qec_corona_bot_fin {V₁ : Type*} [Fintype V₁] [Nontrivial V₁]
    {G : SimpleGraph V₁} {n : ℕ} (hG : G.Connected) (hn : 1 ≤ n) :
    (G.corona (⊥ : SimpleGraph (Fin n))).qec =
      ((((n : ℝ) + 1) * G.qec - 2) +
        Real.sqrt ((((n : ℝ) + 1) * G.qec - 2) ^ 2 + 8 * G.qec)) / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using connected_qec_corona_bot_eq_radical hG (V₂ := Fin n)

/-- Quadratic embedding constant of the double star `(completeGraph (Fin 2)).corona ⊥` on a
nonempty finite fiber vertex type `V₂`. -/
theorem qec_corona_completeGraph_two_bot {V₂ : Type*} [Fintype V₂] [Nonempty V₂] :
    ((completeGraph (Fin 2)).corona (⊥ : SimpleGraph V₂)).qec =
      (-((Fintype.card V₂ : ℝ) + 3) + Real.sqrt (((Fintype.card V₂ : ℝ) + 3) ^ 2 - 8)) / 2 := by
  rw [connected_qec_corona_bot_eq_radical connected_top, qec_completeGraph]
  congr 2
  · ring
  · congr 1; ring

/-- Quadratic embedding constant of the double star
`(completeGraph (Fin 2)).corona (⊥ : SimpleGraph (Fin n))` for `1 ≤ n`. -/
theorem qec_corona_completeGraph_two_bot_fin {n : ℕ} (hn : 1 ≤ n) :
    ((completeGraph (Fin 2)).corona (⊥ : SimpleGraph (Fin n))).qec =
      (-((n : ℝ) + 3) + Real.sqrt (((n : ℝ) + 3) ^ 2 - 8)) / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using qec_corona_completeGraph_two_bot (V₂ := Fin n)

/-- Quadratic embedding constant `-2 + Real.sqrt 2` of the bearded complete graph
`(completeGraph V₁).corona (completeGraph V₂)` for nontrivial finite `V₁` and unique `V₂`. -/
theorem qec_corona_completeGraph_of_unique {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] [Unique V₂] :
    ((completeGraph V₁).corona (completeGraph V₂)).qec = -2 + Real.sqrt 2 := by
  have hbot : completeGraph V₂ = (⊥ : SimpleGraph V₂) := by
    ext x y; simp [Subsingleton.elim x y]
  rw [hbot, connected_qec_corona_bot_eq_radical connected_top, qec_completeGraph,
    Fintype.card_unique]
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  norm_num [h8]; ring

/-- Quadratic embedding constant `-2 + Real.sqrt 2` of the bearded complete graph
`(completeGraph (Fin m)).corona (completeGraph (Fin 1))` for `2 ≤ m`. -/
theorem qec_corona_completeGraph_fin_one {m : ℕ} (hm : 2 ≤ m) :
    ((completeGraph (Fin m)).corona (completeGraph (Fin 1))).qec = -2 + Real.sqrt 2 := by
  have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact qec_corona_completeGraph_of_unique

end EmptyFiberAndStars

/-! ### 3. Disjoint Unions of Cliques $G \odot p K_q$ and Complete Fibers $G \odot K_n$ -/

section CliqueUnionAndCompleteFibers

/-- For `1 ≤ p` and `2 ≤ q`, the disjoint union of `p` copies of `completeGraph (Fin q)` has
adjacency eigenvalue set `{-1, (q : ℝ) - 1}`. -/
theorem spectrum_adjMatrix_disjointUnion_completeGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    spectrum ℝ ((disjointUnion fun _ : Fin p ↦ completeGraph (Fin q)).adjMatrix ℝ) =
      {-1, (q : ℝ) - 1} := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have : Nontrivial (Fin q) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  rw [spectrum_adjMatrix_disjointUnion, Set.iUnion_const,
    spectrum_adjMatrix_completeGraph_of_nontrivial, Fintype.card_fin]

/-- For `1 ≤ p` and `1 ≤ q`, the disjoint union of `p` copies of `completeGraph (Fin q)` has unique
main adjacency eigenvalue `(q : ℝ) - 1`. -/
theorem mainEigenvalues_disjointUnion_completeGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (disjointUnion fun _ : Fin p ↦ completeGraph (Fin q)).mainEigenvalues =
      {(q : ℝ) - 1} := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [mainEigenvalues_disjointUnion, Set.iUnion_const,
    mainEigenvalues_completeGraph, Fintype.card_fin]

/-- For connected `G` on a nontrivial finite vertex type `V₁` and `1 ≤ p`, `1 ≤ q`,
`(G.corona (disjointUnion fun _ : Fin p ↦ completeGraph (Fin q))).qec` equals
`coronaPsiInv (disjointUnion fun _ : Fin p ↦ completeGraph (Fin q)) G.qec`. -/
theorem connected_qec_corona_disjointUnion_completeGraph_eq_coronaPsiInv {V₁ : Type*}
    [Fintype V₁] [Nontrivial V₁] {G : SimpleGraph V₁} {p q : ℕ} (hG : G.Connected)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (G.corona (disjointUnion fun _ : Fin p ↦ completeGraph (Fin q))).qec =
      coronaPsiInv (disjointUnion fun _ : Fin p ↦ completeGraph (Fin q)) G.qec := by
  classical
  let H := disjointUnion fun _ : Fin p ↦ completeGraph (Fin q)
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have : Nonempty (Σ _ : Fin p, Fin q) := ⟨⟨⟨0, hp⟩, ⟨0, hq⟩⟩⟩
  have hreg : H.IsRegularOfDegree (q - 1) :=
    isRegularOfDegree_disjointUnion fun _ ↦ by simpa using IsRegularOfDegree.top (V := Fin q)
  have hpR : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hqR : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hl_eq : coronaLambdaStar H = -((q : ℝ) + 1) / ((p : ℝ) * (q : ℝ) + 1) := by
    rw [isRegularOfDegree_coronaLambdaStar_eq hreg, Nat.cast_sub hq, Nat.cast_one]
    simp [Fintype.card_sigma]; ring
  have hl_ge : -1 ≤ coronaLambdaStar H := by
    rw [hl_eq, le_div_iff₀ (by positivity)]; nlinarith
  have hpsi_gt : -1 < coronaPsiInv H G.qec := hl_ge.trans_lt (coronaLambdaStar_lt_coronaPsiInv H _)
  have hsInf_ge : -1 ≤ sInf (spectrum ℝ (H.adjMatrix ℝ)) := by
    rcases eq_or_lt_of_le hq with rfl | hq2
    · change -1 ≤ sInf (spectrum ℝ
        ((disjointUnion fun _ : Fin p ↦ completeGraph (Fin 1)).adjMatrix ℝ))
      rw [spectrum_adjMatrix_disjointUnion, Set.iUnion_const,
        spectrum_adjMatrix_completeGraph_of_unique, csInf_singleton]
      norm_num
    · have hleast : IsLeast (spectrum ℝ (H.adjMatrix ℝ)) (-1) := by
        rw [spectrum_adjMatrix_disjointUnion_completeGraph hp hq2]
        refine ⟨by simp, fun α hα ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hα with rfl | hEq
        · exact le_rfl
        · rw [Set.mem_singleton_iff.mp hEq]; linarith
      rw [hleast.csInf_eq]
  exact connected_qec_corona_eq_coronaPsiInv_of_lt_sInf hG (by linarith)

/-- Explicit quadratic radical formula for
`(G.corona (disjointUnion fun _ : Fin p ↦ completeGraph (Fin q))).qec` for connected `G` on a
nontrivial finite vertex type `V₁` and all `1 ≤ p`, `1 ≤ q`. -/
theorem connected_qec_corona_disjointUnion_completeGraph {V₁ : Type*} [Fintype V₁] [Nontrivial V₁]
    {G : SimpleGraph V₁} {p q : ℕ} (hG : G.Connected) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (G.corona (disjointUnion fun _ : Fin p ↦ completeGraph (Fin q))).qec =
      ((((p : ℝ) * (q : ℝ) + 1) * G.qec - ((q : ℝ) + 1)) +
        Real.sqrt ((((p : ℝ) * (q : ℝ) + 1) * G.qec - ((q : ℝ) + 1)) ^ 2 +
          4 * ((q : ℝ) + 1) * G.qec)) / 2 := by
  classical
  have : Nonempty (Σ _ : Fin p, Fin q) := ⟨⟨⟨0, hp⟩, ⟨0, hq⟩⟩⟩
  have hreg : (disjointUnion fun _ : Fin p ↦ completeGraph (Fin q)).IsRegularOfDegree (q - 1) :=
    isRegularOfDegree_disjointUnion fun _ ↦ by simpa using IsRegularOfDegree.top (V := Fin q)
  rw [connected_qec_corona_disjointUnion_completeGraph_eq_coronaPsiInv hG hp hq,
    isRegularOfDegree_coronaPsiInv_eq hreg, Nat.cast_sub hq, Nat.cast_one]
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.cast_mul]
  ring_nf

/-- For connected `G` on a nontrivial finite vertex type `V₁` and any nonempty finite vertex type
`V₂`, `(G.corona (completeGraph V₂)).qec = coronaPsiInv (completeGraph V₂) G.qec`. -/
theorem connected_qec_corona_completeGraph_eq_coronaPsiInv {V₁ V₂ : Type*} [Fintype V₁]
    [Nontrivial V₁] [Fintype V₂] [Nonempty V₂] {G : SimpleGraph V₁} (hG : G.Connected) :
    (G.corona (completeGraph V₂)).qec = coronaPsiInv (completeGraph V₂) G.qec := by
  classical
  have hn : 1 ≤ Fintype.card V₂ := Fintype.card_pos
  have hl_eq : coronaLambdaStar (completeGraph V₂) = -1 := by
    rw [isRegularOfDegree_coronaLambdaStar_eq (IsRegularOfDegree.top (V := V₂)),
      Nat.cast_sub hn, Nat.cast_one,
      show (Fintype.card V₂ : ℝ) - 1 + 2 = (Fintype.card V₂ : ℝ) + 1 by ring,
      neg_div, div_self (by positivity)]
  have hpsi_gt : -1 < coronaPsiInv (completeGraph V₂) G.qec :=
    hl_eq ▸ coronaLambdaStar_lt_coronaPsiInv (completeGraph V₂) G.qec
  have hsInf_ge : -1 ≤ sInf (spectrum ℝ ((completeGraph V₂).adjMatrix ℝ)) := by
    by_cases hnt : Nontrivial V₂
    · rw [sInf_spectrum_adjMatrix_completeGraph_of_nontrivial]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine le_of_le_of_eq (by norm_num : (-1 : ℝ) ≤ 0) ?_
      convert (sInf_spectrum_adjMatrix_bot (V₂ := V₂)).symm
      ext x y; simp [hnt.elim x y]
  exact connected_qec_corona_eq_coronaPsiInv_of_lt_sInf hG (by linarith)

/-- Explicit quadratic radical formula for `(G.corona (completeGraph V₂)).qec` when `G` is
connected on a nontrivial finite vertex type `V₁` and `V₂` is a nonempty finite vertex type. -/
theorem connected_qec_corona_completeGraph {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] [Nonempty V₂] {G : SimpleGraph V₁} (hG : G.Connected) :
    (G.corona (completeGraph V₂)).qec =
      ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((Fintype.card V₂ : ℝ) + 1)) +
        Real.sqrt ((((Fintype.card V₂ : ℝ) + 1) * G.qec - ((Fintype.card V₂ : ℝ) + 1)) ^ 2 +
          4 * ((Fintype.card V₂ : ℝ) + 1) * G.qec)) / 2 := by
  classical
  rw [connected_qec_corona_completeGraph_eq_coronaPsiInv hG,
    isRegularOfDegree_coronaPsiInv_eq (IsRegularOfDegree.top (V := V₂)),
    Nat.cast_sub Fintype.card_pos, Nat.cast_one,
    show (Fintype.card V₂ : ℝ) - 1 + 2 = (Fintype.card V₂ : ℝ) + 1 by ring]

/-- Specialization of `connected_qec_corona_completeGraph` to `completeGraph (Fin n)` (`1 ≤ n`).
-/
theorem connected_qec_corona_completeGraph_fin {V₁ : Type*} [Fintype V₁] [Nontrivial V₁]
    {G : SimpleGraph V₁} {n : ℕ} (hG : G.Connected) (hn : 1 ≤ n) :
    (G.corona (completeGraph (Fin n))).qec =
      ((((n : ℝ) + 1) * G.qec - ((n : ℝ) + 1)) +
        Real.sqrt ((((n : ℝ) + 1) * G.qec - ((n : ℝ) + 1)) ^ 2 +
          4 * ((n : ℝ) + 1) * G.qec)) / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using connected_qec_corona_completeGraph hG (V₂ := Fin n)

end CliqueUnionAndCompleteFibers

/-! ### 4. Disjoint Unions of Cycles $G \odot p C_q$ and Even-Cycle Dichotomy -/

section CycleUnionFibers

/-- For `1 ≤ p` and `3 ≤ q`, the disjoint union of `p` copies of `cycleGraph q` has unique main
adjacency eigenvalue `2`. -/
theorem mainEigenvalues_disjointUnion_cycleGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (disjointUnion fun _ : Fin p ↦ cycleGraph q).mainEigenvalues = {2} := by
  classical
  have : Nonempty (Σ _ : Fin p, Fin q) := ⟨⟨⟨0, hp⟩, ⟨0, by omega⟩⟩⟩
  simpa using isRegularOfDegree_mainEigenvalues_eq_singleton
    (isRegularOfDegree_disjointUnion fun _ : Fin p ↦ isRegularOfDegree_cycleGraph hq)

/-- Closed-form expression for `coronaOmega (disjointUnion fun _ : Fin p ↦ cycleGraph q) lam` when
`1 ≤ p`, `3 ≤ q`, and `lam ≠ -4`. -/
theorem coronaOmega_disjointUnion_cycleGraph {p q : ℕ} {lam : ℝ} (hp : 1 ≤ p) (hq : 3 ≤ q)
    (hlam : lam ≠ -4) :
    coronaOmega (disjointUnion fun _ : Fin p ↦ cycleGraph q) lam =
      (((p : ℝ) * (q : ℝ) + 1) * lam + 4) / (lam + 4) := by
  classical
  have : Nonempty (Σ _ : Fin p, Fin q) := ⟨⟨⟨0, hp⟩, ⟨0, by omega⟩⟩⟩
  have hreg := isRegularOfDegree_disjointUnion fun _ : Fin p ↦ isRegularOfDegree_cycleGraph hq
  rw [isRegularOfDegree_coronaOmega_eq hreg (by norm_num; exact hlam)]
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- For `1 ≤ p` and `3 ≤ q`, the largest zero of
`coronaOmega (disjointUnion fun _ : Fin p ↦ cycleGraph q)` equals `-4 / ((p : ℝ) * (q : ℝ) + 1)`.
-/
theorem coronaLambdaStar_disjointUnion_cycleGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 3 ≤ q) :
    coronaLambdaStar (disjointUnion fun _ : Fin p ↦ cycleGraph q) =
      -4 / ((p : ℝ) * (q : ℝ) + 1) := by
  classical
  have : Nonempty (Σ _ : Fin p, Fin q) := ⟨⟨⟨0, hp⟩, ⟨0, by omega⟩⟩⟩
  have hreg := isRegularOfDegree_disjointUnion fun _ : Fin p ↦ isRegularOfDegree_cycleGraph hq
  rw [isRegularOfDegree_coronaLambdaStar_eq hreg]
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Closed-form expression for `coronaPsi (disjointUnion fun _ : Fin p ↦ cycleGraph q) lam` when
`1 ≤ p`, `3 ≤ q`, and `lam ≠ -4 / ((p : ℝ) * (q : ℝ) + 1)`. -/
theorem coronaPsi_disjointUnion_cycleGraph {p q : ℕ} {lam : ℝ} (hp : 1 ≤ p) (hq : 3 ≤ q)
    (hlam : lam ≠ -4 / ((p : ℝ) * (q : ℝ) + 1)) :
    coronaPsi (disjointUnion fun _ : Fin p ↦ cycleGraph q) lam =
      lam * (lam + 4) / (((p : ℝ) * (q : ℝ) + 1) * lam + 4) := by
  classical
  have : Nonempty (Σ _ : Fin p, Fin q) := ⟨⟨⟨0, hp⟩, ⟨0, by omega⟩⟩⟩
  have hreg := isRegularOfDegree_disjointUnion fun _ : Fin p ↦ isRegularOfDegree_cycleGraph hq
  have hlam' : lam ≠ -((2 : ℕ) + 2 : ℝ) / ((Fintype.card (Σ _ : Fin p, Fin q) : ℝ) + 1) := by
    simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    norm_num
    exact hlam
  rw [isRegularOfDegree_coronaPsi_eq hreg hlam']
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Closed-form quadratic radical expression for
`coronaPsiInv (disjointUnion fun _ : Fin p ↦ cycleGraph q) y` when `1 ≤ p` and `3 ≤ q`. -/
theorem coronaPsiInv_disjointUnion_cycleGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 3 ≤ q) (y : ℝ) :
    coronaPsiInv (disjointUnion fun _ : Fin p ↦ cycleGraph q) y =
      ((((p : ℝ) * (q : ℝ) + 1) * y - 4) +
        Real.sqrt ((((p : ℝ) * (q : ℝ) + 1) * y - 4) ^ 2 + 16 * y)) / 2 := by
  classical
  have : Nonempty (Σ _ : Fin p, Fin q) := ⟨⟨⟨0, hp⟩, ⟨0, by omega⟩⟩⟩
  have hreg := isRegularOfDegree_disjointUnion fun _ : Fin p ↦ isRegularOfDegree_cycleGraph hq
  rw [isRegularOfDegree_coronaPsiInv_eq hreg y]
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  norm_num

/-- For `1 ≤ p` and even `q ≥ 4`, the minimum adjacency eigenvalue of
`disjointUnion fun _ : Fin p ↦ cycleGraph q` equals `-2`. -/
theorem sInf_spectrum_adjMatrix_disjointUnion_cycleGraph_of_even {p q : ℕ} (hp : 1 ≤ p)
    (hq : 4 ≤ q) (heven : Even q) :
    sInf (spectrum ℝ ((disjointUnion fun _ : Fin p ↦ cycleGraph q).adjMatrix ℝ)) = -2 := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [spectrum_adjMatrix_disjointUnion, Set.iUnion_const,
    sInf_spectrum_adjMatrix_cycleGraph_of_even hq heven]

/-- Dichotomy formula for `(G.corona (disjointUnion fun _ : Fin p ↦ cycleGraph q)).qec` when `G` is
connected on a nontrivial finite vertex type `V₁`, `1 ≤ p`, and `q ≥ 4` is even: it equals
`coronaPsiInv (disjointUnion fun _ : Fin p ↦ cycleGraph q) G.qec` if `0 < G.qec`, and `0`
otherwise. -/
theorem connected_qec_corona_disjointUnion_cycleGraph_of_even_pos {V₁ : Type*} [Fintype V₁]
    [Nontrivial V₁] {G : SimpleGraph V₁} {p q : ℕ} (hG : G.Connected) (hp : 1 ≤ p)
    (hq : 4 ≤ q) (heven : Even q) :
    (G.corona (disjointUnion fun _ : Fin p ↦ cycleGraph q)).qec =
      if 0 < G.qec then coronaPsiInv (disjointUnion fun _ : Fin p ↦ cycleGraph q) G.qec else 0 := by
  classical
  have : Nonempty (Σ _ : Fin p, Fin q) := ⟨⟨⟨0, hp⟩, ⟨0, by omega⟩⟩⟩
  have hreg := isRegularOfDegree_disjointUnion fun _ : Fin p ↦
    isRegularOfDegree_cycleGraph (by omega : 3 ≤ q)
  exact connected_qec_corona_of_isRegularOfDegree_of_sInf_eq_neg_two hG hreg
    (sInf_spectrum_adjMatrix_disjointUnion_cycleGraph_of_even hp hq heven)

/-- Explicit radical dichotomy formula for
`(G.corona (disjointUnion fun _ : Fin p ↦ cycleGraph q)).qec` when `G` is connected on a nontrivial
finite vertex type `V₁`, `1 ≤ p`, and `q ≥ 4` is even, expressed over `0 ≤ G.qec` versus
`G.qec < 0`. -/
theorem connected_qec_corona_disjointUnion_cycleGraph_of_even {V₁ : Type*} [Fintype V₁]
    [Nontrivial V₁] {G : SimpleGraph V₁} {p q : ℕ} (hG : G.Connected) (hp : 1 ≤ p)
    (hq : 4 ≤ q) (heven : Even q) :
    (G.corona (disjointUnion fun _ : Fin p ↦ cycleGraph q)).qec =
      if 0 ≤ G.qec then
        ((((p : ℝ) * (q : ℝ) + 1) * G.qec - 4) +
          Real.sqrt ((((p : ℝ) * (q : ℝ) + 1) * G.qec - 4) ^ 2 + 16 * G.qec)) / 2
      else 0 := by
  rw [connected_qec_corona_disjointUnion_cycleGraph_of_even_pos hG hp hq heven,
    coronaPsiInv_disjointUnion_cycleGraph hp (by omega)]
  by_cases hpos : 0 < G.qec
  · simp only [hpos, hpos.le, ↓reduceIte]
  · by_cases hnn : 0 ≤ G.qec
    · have hzero : G.qec = 0 := le_antisymm (not_lt.mp hpos) hnn
      simp only [hpos, hnn, ↓reduceIte]
      rw [hzero, show ((((p : ℝ) * (q : ℝ) + 1) * 0 - 4) ^ 2 + 16 * 0 : ℝ) = 4 ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
      norm_num
    · simp only [hpos, hnn, ↓reduceIte]

/-- Intended-domain witness exercising both the positive branch (`K_{2,3} ⊙ C_4`) and the vanishing
branch (`P_3 ⊙ C_4`) of the `min ev = -2` regular-fiber dichotomy on `cycleGraph 4`. -/
theorem qec_corona_cycleGraph_four_witness :
    ((completeBipartiteGraph (Fin 2) (Fin 3)).corona (cycleGraph 4)).qec =
        coronaPsiInv (cycleGraph 4) (completeBipartiteGraph (Fin 2) (Fin 3)).qec ∧
      0 < ((completeBipartiteGraph (Fin 2) (Fin 3)).corona (cycleGraph 4)).qec ∧
      ((pathGraph 3).corona (cycleGraph 4)).qec = 0 := by
  classical
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph (by decide)
  have hsInf : sInf (spectrum ℝ ((cycleGraph 4).adjMatrix ℝ)) = -2 :=
    sInf_spectrum_adjMatrix_cycleGraph_of_even (by decide) (by decide)
  have hconn₁ : (completeBipartiteGraph (Fin 2) (Fin 3)).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hr : ∀ z : Fin 2 ⊕ Fin 3,
        (completeBipartiteGraph (Fin 2) (Fin 3)).Reachable (Sum.inl 0) z := by
      rintro (i | j)
      · fin_cases i
        · exact Reachable.rfl
        · exact (Walk.cons (Or.inl ⟨rfl, rfl⟩ :
            (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0))
            (Walk.cons (Or.inr ⟨rfl, rfl⟩) .nil)).reachable
      · exact SimpleGraph.Adj.reachable (G := completeBipartiteGraph (Fin 2) (Fin 3))
          (Or.inl ⟨rfl, rfl⟩)
    exact (hr x).symm.trans (hr y)
  have hpos : 0 < (completeBipartiteGraph (Fin 2) (Fin 3)).qec :=
    qec_completeBipartiteGraph_two_three_pos
  have hbr₁ : ((completeBipartiteGraph (Fin 2) (Fin 3)).corona (cycleGraph 4)).qec =
      coronaPsiInv (cycleGraph 4) (completeBipartiteGraph (Fin 2) (Fin 3)).qec := by
    rw [connected_qec_corona_of_isRegularOfDegree_of_sInf_eq_neg_two hconn₁ hreg hsInf]
    simp only [hpos, ↓reduceIte]
  refine ⟨hbr₁, lt_of_lt_of_le hpos (le_qec_corona_left _ _), ?_⟩
  rw [connected_qec_corona_of_isRegularOfDegree_of_sInf_eq_neg_two
    (connected_pathGraph_add_one 2) hreg hsInf, qec_pathGraph_three]
  norm_num

end CycleUnionFibers

/-! ### 5. Non-Regular Two-Clique-Size Disjoint Union $G \odot (p_1 K_{q_1} \cup p_2 K_{q_2})$ -/

section TwoCliqueUnionCorona

/-- For connected `G` on a nontrivial finite vertex type `V₁` and `1 ≤ p₁`, `1 ≤ p₂`, `1 ≤ q₁`,
`q₁ < q₂`, `(G.corona (twoCliqueUnionGraph p₁ q₁ p₂ q₂)).qec` equals
`coronaPsiInv (twoCliqueUnionGraph p₁ q₁ p₂ q₂) G.qec`. -/
theorem connected_qec_corona_twoCliqueUnionGraph {V₁ : Type*} [Fintype V₁] [Nontrivial V₁]
    {G : SimpleGraph V₁} {p₁ q₁ p₂ q₂ : ℕ} (hG : G.Connected) (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) :
    (G.corona (twoCliqueUnionGraph p₁ q₁ p₂ q₂)).qec =
      coronaPsiInv (twoCliqueUnionGraph p₁ q₁ p₂ q₂) G.qec := by
  let H := twoCliqueUnionGraph p₁ q₁ p₂ q₂
  have : Nonempty ((Σ _ : Fin p₁, Fin q₁) ⊕ (Σ _ : Fin p₂, Fin q₂)) :=
    ⟨.inl ⟨⟨0, hp₁⟩, ⟨0, hq₁⟩⟩⟩
  have hl : -1 < coronaLambdaStar H :=
    (coronaLambdaStar_twoCliqueUnionGraph_mem_Ioo hp₁ hp₂ hq₁ hq₁₂).1
  have hpsi : -1 < coronaPsiInv H G.qec := hl.trans (coronaLambdaStar_lt_coronaPsiInv H G.qec)
  have hsInf : sInf (spectrum ℝ (H.adjMatrix ℝ)) = -1 :=
    sInf_spectrum_adjMatrix_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂
  exact connected_qec_corona_eq_coronaPsiInv_of_lt_sInf hG (by linarith)

/-- For connected `G` on a nontrivial finite vertex type `V₁` and `1 ≤ p₁`, `1 ≤ p₂`, `1 ≤ q₁`,
`q₁ < q₂`, `(G.corona (twoCliqueUnionGraph p₁ q₁ p₂ q₂)).qec` is the greatest real solution `lam`
to `coronaPsi (twoCliqueUnionGraph p₁ q₁ p₂ q₂) lam = G.qec`. -/
theorem connected_isGreatest_coronaPsi_eq_qec_corona_twoCliqueUnionGraph {V₁ : Type*}
    [Fintype V₁] [Nontrivial V₁] {G : SimpleGraph V₁} {p₁ q₁ p₂ q₂ : ℕ} (hG : G.Connected)
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) :
    IsGreatest {lam : ℝ | coronaPsi (twoCliqueUnionGraph p₁ q₁ p₂ q₂) lam = G.qec}
      (G.corona (twoCliqueUnionGraph p₁ q₁ p₂ q₂)).qec := by
  have : Nonempty ((Σ _ : Fin p₁, Fin q₁) ⊕ (Σ _ : Fin p₂, Fin q₂)) :=
    ⟨.inl ⟨⟨0, hp₁⟩, ⟨0, hq₁⟩⟩⟩
  rw [connected_qec_corona_twoCliqueUnionGraph hG hp₁ hp₂ hq₁ hq₁₂]
  exact isGreatest_coronaPsi_eq_coronaPsiInv (twoCliqueUnionGraph p₁ q₁ p₂ q₂) G.qec

/-- Rational root witness at `lam = -1` for `twoCliqueUnionGraph`: when `1 ≤ p₁`, `1 ≤ p₂`,
`1 ≤ q₁`, and `q₁ < q₂`, `coronaPsi (twoCliqueUnionGraph p₁ q₁ p₂ q₂) (-1)` equals
`1 / ((p₁ : ℝ) + (p₂ : ℝ) - 1)`, explaining why the cubic equation `ψ_H(lam) = G.qec` factors over
a quadratic field when `G.qec = 1 / ((p₁ : ℝ) + (p₂ : ℝ) - 1)`. -/
theorem coronaPsi_twoCliqueUnionGraph_neg_one {p₁ q₁ p₂ q₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) :
    coronaPsi (twoCliqueUnionGraph p₁ q₁ p₂ q₂) (-1) = 1 / ((p₁ : ℝ) + (p₂ : ℝ) - 1) := by
  let H := twoCliqueUnionGraph p₁ q₁ p₂ q₂
  have hp1R : (1 : ℝ) ≤ (p₁ : ℝ) := Nat.one_le_cast.mpr hp₁
  have hp2R : (1 : ℝ) ≤ (p₂ : ℝ) := Nat.one_le_cast.mpr hp₂
  have hq1R : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁
  have hq12R : (q₁ : ℝ) < (q₂ : ℝ) := Nat.cast_lt.mpr hq₁₂
  have hnp : (-1 : ℝ) ∉ coronaOmegaPoles H := by
    rw [mem_coronaOmegaPoles_iff H, mainEigenvalues_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂]
    rintro ⟨hmem, -⟩
    rcases Set.mem_insert_iff.mp hmem with hEq | hEq
    · linarith
    · linarith [Set.mem_singleton_iff.mp hEq]
  have hom : coronaOmega H (-1) = 1 - (p₁ : ℝ) - (p₂ : ℝ) := by
    rw [coronaOmega_twoCliqueUnionGraph_eq_add hp₁ hp₂ hq₁ hq₁₂ (by linarith) (by linarith),
      show (-1 : ℝ) + (q₁ : ℝ) + 1 = (q₁ : ℝ) by ring,
      show (-1 : ℝ) + (q₂ : ℝ) + 1 = (q₂ : ℝ) by ring]
    field_simp [show (q₁ : ℝ) ≠ 0 by linarith, show (q₂ : ℝ) ≠ 0 by linarith]
    ring
  rw [coronaPsi_eq_div_coronaOmega H hnp, hom]
  field_simp [show 1 - (p₁ : ℝ) - (p₂ : ℝ) ≠ 0 by linarith,
    show (p₁ : ℝ) + (p₂ : ℝ) - 1 ≠ 0 by linarith]
  ring

end TwoCliqueUnionCorona

/-! ### 6. Extremal $-2 + \sqrt{2}$ Lower Bound, Remark 5.8 Counterexample, and Characterization -/

section ExtremalCharacterization

/-- Quadratic embedding constant `-3 + Real.sqrt 6` of `(completeGraph (Fin 2)).corona
(completeGraph (Fin 2))` ($K_2 \odot K_2$). -/
theorem qec_corona_completeGraph_two_two :
    ((completeGraph (Fin 2)).corona (completeGraph (Fin 2))).qec = -3 + Real.sqrt 6 := by
  rw [connected_qec_corona_completeGraph_fin connected_top (by decide), qec_completeGraph]
  have h24 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  norm_num [h24]; ring

/-- Quadratic embedding constant `(-5 + Real.sqrt 17) / 2` of
`(completeGraph (Fin 2)).corona (disjointUnion fun _ : Fin 2 ↦ completeGraph (Fin 1))`
($K_2 \odot 2 K_1$). -/
theorem qec_corona_completeGraph_two_disjointUnion_two_one :
    ((completeGraph (Fin 2)).corona (disjointUnion fun _ : Fin 2 ↦ completeGraph (Fin 1))).qec =
      (-5 + Real.sqrt 17) / 2 := by
  rw [connected_qec_corona_disjointUnion_completeGraph connected_top (by decide) (by decide),
    qec_completeGraph]
  norm_num

private lemma dist_corona_sumMap_prodMap {V₁ V₂ : Type*} {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) {H₀ : SimpleGraph (Fin 2)} (f₁ : Fin 2 ↪ V₁) (f₂ : Fin 2 ↪ V₂)
    (hf₁ : ∀ a b : Fin 2, G.dist (f₁ a) (f₁ b) = (completeGraph (Fin 2)).dist a b)
    (hf₂ : ∀ c d : Fin 2, H.Adj (f₂ c) (f₂ d) ↔ H₀.Adj c d)
    (z₁ z₂ : Fin 2 ⊕ (Fin 2 × Fin 2)) :
    (G.corona H).dist (f₁.sumMap (f₁.prodMap f₂) z₁) (f₁.sumMap (f₁.prodMap f₂) z₂) =
      ((completeGraph (Fin 2)).corona H₀).dist z₁ z₂ := by
  classical
  rcases z₁ with a₁ | ⟨a₁, b₁⟩ <;> rcases z₂ with a₂ | ⟨a₂, b₂⟩
  · simp [hf₁]
  · simp [dist_corona_inl_inr H hG, dist_corona_inl_inr H₀ connected_top, hf₁]
  · simp [dist_corona_inr_inl H hG, dist_corona_inr_inl H₀ connected_top, hf₁]
  · by_cases ha : a₁ = a₂
    · subst ha
      change (G.corona H).dist (Sum.inr (f₁ a₁, f₂ b₁)) (Sum.inr (f₁ a₁, f₂ b₂)) =
        ((completeGraph (Fin 2)).corona H₀).dist (Sum.inr (a₁, b₁)) (Sum.inr (a₁, b₂))
      simp only [dist_corona_inr_inr_same, dist_join_completeGraph_unit_inr_inr_nat,
        f₂.injective.eq_iff, hf₂]
    · change (G.corona H).dist (Sum.inr (f₁ a₁, f₂ b₁)) (Sum.inr (f₁ a₂, f₂ b₂)) =
        ((completeGraph (Fin 2)).corona H₀).dist (Sum.inr (a₁, b₁)) (Sum.inr (a₂, b₂))
      rw [dist_corona_inr_inr_of_ne H hG (f₁.injective.ne ha),
        dist_corona_inr_inr_of_ne H₀ connected_top ha, hf₁]

/-- Strict lower bound `-2 + Real.sqrt 2 < (G.corona H).qec` whenever `G` is connected on a
nontrivial finite vertex type `V₁` and `V₂` is a nontrivial finite vertex type (`|V₁| ≥ 2` and
`|V₂| ≥ 2`), proved via isometric embedding of $K_2 \odot K_2$ or $K_2 \odot \bar{K}_2$. -/
theorem connected_neg_two_add_sqrt_two_lt_qec_corona_of_nontrivial {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nontrivial V₂] {G : SimpleGraph V₁}
    (H : SimpleGraph V₂) (hG : G.Connected) :
    -2 + Real.sqrt 2 < (G.corona H).qec := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V₁
  obtain ⟨p⟩ := hG.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ j _ hij _ =>
    have hij_ne : u ≠ j := hij.ne
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V₂
    let f₁ : Fin 2 ↪ V₁ := ⟨![u, j], fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      exacts [rfl, absurd hab hij_ne, absurd hab.symm hij_ne, rfl]⟩
    let f₂ : Fin 2 ↪ V₂ := ⟨![x, y], fun c d hcd ↦ by
      fin_cases c <;> fin_cases d
      exacts [rfl, absurd hcd hxy, absurd hcd.symm hxy, rfl]⟩
    have hf₁ : ∀ a b : Fin 2, G.dist (f₁ a) (f₁ b) = (completeGraph (Fin 2)).dist a b := by
      intro a b
      fin_cases a <;> fin_cases b
      · simp
      · change G.dist u j = (completeGraph (Fin 2)).dist 0 1
        rw [dist_eq_one_iff_adj.mpr hij, dist_top_of_ne (by decide)]
      · change G.dist j u = (completeGraph (Fin 2)).dist 1 0
        rw [dist_eq_one_iff_adj.mpr hij.symm, dist_top_of_ne (by decide)]
      · simp
    have h2sqrt2 : 2 * Real.sqrt 2 < 3 := by
      rw [show (2 : ℝ) * Real.sqrt 2 = Real.sqrt 8 by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)],
        show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    by_cases hadj : H.Adj x y
    · have hf₂ : ∀ c d : Fin 2, H.Adj (f₂ c) (f₂ d) ↔ (completeGraph (Fin 2)).Adj c d := by
        intro c d; fin_cases c <;> fin_cases d
        exacts [iff_of_false (H.loopless.irrefl x) (by decide),
          iff_of_true hadj (by decide), iff_of_true hadj.symm (by decide),
          iff_of_false (H.loopless.irrefl y) (by decide)]
      have hle : -3 + Real.sqrt 6 ≤ (G.corona H).qec :=
        qec_corona_completeGraph_two_two ▸ qec_le_of_dist_eq (f₁.sumMap (f₁.prodMap f₂))
          (dist_corona_sumMap_prodMap hG f₁ f₂ hf₁ hf₂)
      have hlt6 : Real.sqrt 2 + 1 < Real.sqrt 6 := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        have hnn : 0 ≤ Real.sqrt 2 + 1 := add_nonneg (Real.sqrt_nonneg 2) zero_le_one
        rw [← Real.sqrt_sq hnn]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
      linarith
    · have hf₂ : ∀ c d : Fin 2, H.Adj (f₂ c) (f₂ d) ↔ (⊥ : SimpleGraph (Fin 2)).Adj c d := by
        intro c d; fin_cases c <;> fin_cases d
        exacts [iff_of_false (H.loopless.irrefl x) (by decide),
          iff_of_false hadj (by decide),
          iff_of_false (fun h ↦ hadj h.symm) (by decide),
          iff_of_false (H.loopless.irrefl y) (by decide)]
      have hbot_val : ((completeGraph (Fin 2)).corona (⊥ : SimpleGraph (Fin 2))).qec =
          (-5 + Real.sqrt 17) / 2 := by
        rw [qec_corona_completeGraph_two_bot_fin (by decide)]; norm_num
      have hle : (-5 + Real.sqrt 17) / 2 ≤ (G.corona H).qec :=
        hbot_val ▸ qec_le_of_dist_eq (f₁.sumMap (f₁.prodMap f₂))
          (dist_corona_sumMap_prodMap hG f₁ f₂ hf₁ hf₂)
      have hlt17 : (4 : ℝ) < Real.sqrt 17 := by
        rw [show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith

/-- Explicit counterexample on $K_3 \odot K_1$ refuting the "only if" assertion that
`(G.corona H).qec = -2 + Real.sqrt 2` implies $G \cong K_2$ and $G \odot H \cong P_4$:
`completeGraph (Fin 3)` is connected and `((completeGraph (Fin 3)).corona (completeGraph (Fin 1)))`
has quadratic embedding constant `-2 + Real.sqrt 2`, yet neither graph isomorphism exists. -/
theorem qec_corona_completeGraph_three_one_counterexample :
    (completeGraph (Fin 3)).Connected ∧
      ((completeGraph (Fin 3)).corona (completeGraph (Fin 1))).qec = -2 + Real.sqrt 2 ∧
      IsEmpty (completeGraph (Fin 3) ≃g completeGraph (Fin 2)) ∧
      IsEmpty ((completeGraph (Fin 3)).corona (completeGraph (Fin 1)) ≃g pathGraph 4) := by
  refine ⟨connected_top, qec_corona_completeGraph_fin_one (by decide), ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · have h := Fintype.card_congr e.toEquiv; norm_num at h
  · have h := Fintype.card_congr e.toEquiv; norm_num [Fintype.card_sum, Fintype.card_prod] at h

/-- Universal-statement refutation: it is false that for all `2 ≤ n₁`, `1 ≤ n₂`, connected
`G : SimpleGraph (Fin n₁)`, and `H : SimpleGraph (Fin n₂)`, `(G.corona H).qec = -2 + Real.sqrt 2`
implies `G.corona H` is isomorphic to `pathGraph 4`. -/
theorem not_forall_qec_corona_eq_neg_two_add_sqrt_two_imp_iso_pathGraph_four :
    ¬ (∀ (n₁ n₂ : ℕ), 2 ≤ n₁ → 1 ≤ n₂ →
      ∀ (G : SimpleGraph (Fin n₁)) (H : SimpleGraph (Fin n₂)),
        G.Connected → (G.corona H).qec = -2 + Real.sqrt 2 →
          Nonempty (G.corona H ≃g pathGraph 4)) := by
  intro hall
  obtain ⟨hconn, hqec, -, hempty⟩ := qec_corona_completeGraph_three_one_counterexample
  obtain ⟨e⟩ := hall 3 1 (by decide) (by decide) (completeGraph (Fin 3)) (completeGraph (Fin 1))
    hconn hqec
  exact hempty.false e

/-- Extremal edge-bound characterization of `G.qec`: for any connected graph `G` on a nontrivial
finite vertex type `V₁`, `G.qec = -1` holds if and only if `G = ⊤`. -/
theorem connected_qec_eq_neg_one_iff_eq_top {V₁ : Type*} [Fintype V₁] [Nontrivial V₁]
    {G : SimpleGraph V₁} (hG : G.Connected) :
    G.qec = -1 ↔ G = ⊤ := by
  refine ⟨fun hqec ↦ ?_, fun htop ↦ htop ▸ qec_completeGraph⟩
  by_contra hne_top
  have hex : ∃ u v : V₁, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hall; push Not at hall
    exact hne_top (by ext u v; by_cases huv : u = v <;> simp [huv, hall u v])
  obtain ⟨u, v, huv, hnadj⟩ := hex
  obtain ⟨p, hp⟩ := (hG.preconnected u v).exists_walk_length_eq_dist
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ hadj₁ rest =>
    cases rest with
    | nil => exact hnadj hadj₁
    | @cons _ z _ hadj₂ rest₂ =>
      have huw : G.dist u w = 1 := dist_eq_one_iff_adj.mpr hadj₁
      have hwz : G.dist w z = 1 := dist_eq_one_iff_adj.mpr hadj₂
      have huz_le : G.dist u z ≤ 2 := G.dist_le (Walk.cons hadj₁ (Walk.cons hadj₂ .nil))
      have huz_ge : 2 ≤ G.dist u z := by
        by_contra hlt; push Not at hlt
        obtain ⟨q, hq⟩ := (hadj₁.reachable.trans hadj₂.reachable).exists_walk_length_eq_dist
        have happ := G.dist_le (q.append rest₂)
        rw [Walk.length_append, hq] at happ
        simp only [Walk.length_cons] at hp
        omega
      have huz : G.dist u z = 2 := le_antisymm huz_le huz_ge
      have huz_ne : u ≠ z := fun h ↦ by subst h; simp at huz
      let e : Fin 3 ↪ V₁ := ⟨![u, w, z], fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        exacts [rfl, absurd hab hadj₁.ne, absurd hab huz_ne, absurd hab.symm hadj₁.ne, rfl,
          absurd hab hadj₂.ne, absurd hab.symm huz_ne, absurd hab.symm hadj₂.ne, rfl]⟩
      have hp01 : (pathGraph 3).dist 0 1 = 1 := dist_eq_one_iff_adj.mpr (by decide)
      have hp12 : (pathGraph 3).dist 1 2 = 1 := dist_eq_one_iff_adj.mpr (by decide)
      have hp02 : (pathGraph 3).dist 0 2 = 2 := by
        have hed : (pathGraph 3).edist 0 2 = 2 :=
          edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by rw [mem_commonNeighbors]; decide⟩⟩
        rw [SimpleGraph.dist, hed]; rfl
      have he : ∀ a b : Fin 3, G.dist (e a) (e b) = (pathGraph 3).dist a b := by
        intro a b
        fin_cases a <;> fin_cases b
        · simp
        · exact huw.trans hp01.symm
        · exact huz.trans hp02.symm
        · change G.dist w u = (pathGraph 3).dist 1 0
          rw [G.dist_comm, huw, (pathGraph 3).dist_comm, hp01]
        · simp
        · exact hwz.trans hp12.symm
        · change G.dist z u = (pathGraph 3).dist 2 0
          rw [G.dist_comm, huz, (pathGraph 3).dist_comm, hp02]
        · change G.dist z w = (pathGraph 3).dist 2 1
          rw [G.dist_comm, hwz, (pathGraph 3).dist_comm, hp12]
        · simp
      have hge : (-2 / 3 : ℝ) ≤ G.qec := qec_pathGraph_three ▸ qec_le_of_dist_eq e he
      linarith

/-- Sharp repaired extremal characterization for `(G.corona H).qec`: for any connected graph `G`
on a nontrivial finite vertex type `V₁` and any graph `H` on a nonempty finite vertex type `V₂`,
`(G.corona H).qec = -2 + Real.sqrt 2` holds if and only if `G = ⊤` and `Subsingleton V₂`. -/
theorem connected_qec_corona_eq_neg_two_add_sqrt_two_iff {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂] {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} (hG : G.Connected) :
    (G.corona H).qec = -2 + Real.sqrt 2 ↔ G = ⊤ ∧ Subsingleton V₂ := by
  refine ⟨fun hqec ↦ ?_, fun ⟨htop, hsub⟩ ↦ ?_⟩
  · have hsub : Subsingleton V₂ := by
      by_contra hnsub
      have : Nontrivial V₂ := not_subsingleton_iff_nontrivial.mp hnsub
      linarith [connected_neg_two_add_sqrt_two_lt_qec_corona_of_nontrivial H hG]
    obtain ⟨x₀⟩ := ‹Nonempty V₂›
    have : Unique V₂ := ⟨⟨x₀⟩, fun y ↦ hsub.elim y x₀⟩
    have hH_bot : H = (⊥ : SimpleGraph V₂) := by ext x y; simp [hsub.elim x y]
    have htop_bot : completeGraph V₂ = (⊥ : SimpleGraph V₂) := by ext x y; simp [hsub.elim x y]
    have hGH : (G.corona (⊥ : SimpleGraph V₂)).qec = -2 + Real.sqrt 2 := hH_bot ▸ hqec
    have hpsi_eq : coronaPsiInv (⊥ : SimpleGraph V₂) G.qec =
        coronaPsiInv (⊥ : SimpleGraph V₂) (-1) := by
      rw [← connected_qec_corona_bot hG, hGH,
        ← qec_corona_completeGraph_of_unique (V₁ := V₁) (V₂ := V₂),
        htop_bot, connected_qec_corona_bot connected_top, qec_completeGraph]
    exact ⟨(connected_qec_eq_neg_one_iff_eq_top hG).mp
      ((strictMono_coronaPsiInv (⊥ : SimpleGraph V₂)).injective hpsi_eq), hsub⟩
  · obtain ⟨x₀⟩ := ‹Nonempty V₂›
    have : Unique V₂ := ⟨⟨x₀⟩, fun y ↦ hsub.elim y x₀⟩
    have hH_top : H = completeGraph V₂ := by ext x y; simp [hsub.elim x y]
    rw [htop, hH_top]
    exact qec_corona_completeGraph_of_unique

end ExtremalCharacterization

end Papers.arxiv_2512_17258
