module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, Xinyi Chen, Hao Liu, "Hexagonal and
   k-hexagonal graph's normalized Laplacian spectrum and applications", arXiv:2504.12781,
   https://arxiv.org/abs/2504.12781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.DegreeKirchhoff
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2504_12781.Applications
public import Papers.arxiv_2504_12781.Defs
public import Papers.arxiv_2504_12781.Spectrum
public import Papers.arxiv_2504_12781.SpectrumPoly

import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
import PaperLib.Combinatorics.MatrixTree.ConeGraph
import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_12781.OrderSize

/-!
# Numerical Experiments (`C_6`) and Errata Counterexamples

Exact Lean 4 verification (with standard axioms) of the polynomial root equivalences (`eq18`,
`eq19`, `eq60`), the Section 4 numerical benchmark on the 6-cycle $C_6 = \mathrm{cycleGraph}\ 6$,
and compiling counterexamples on canonical graphs witnessing the typographical and numerical
discrepancies in `arXiv:2504.12781`:

1. **Polynomial root equivalences (`eq18`, `eq19`, `eq60`)**: `eq18_iff_fiberCubic_eval`,
   `eq19_iff_fiberPoly_eval`, and `eq60_iff_fiberPoly_one_eval`.
2. **Section 4 numerical experiment on `C_6 = cycleGraph 6`**: isomorphism
   `cycleGraphSixIsoHexGraph : cycleGraph 6 ≃g hexGraph (⊤ : SimpleGraph (Fin 2)) 1`, exact
   normalized Laplacian spectrum `{0, 1 / 2, 1 / 2, 3 / 2, 3 / 2, 2}`, base invariants
   (`K(C_6) = 35 / 6`, `Kf'(C_6) = 70`, `τ(C_6) = 6`), and exact iterated invariants for
   `H_1(C_6)`, `H_2(C_6)`, `H^2_1(C_6)`, and `H^2_2(C_6)`.
3. **Compiled errata counterexamples**:
   - `eq27` (`main.tex:873`) duplicate-reciprocal typo disproved for every `σ ∈ (0, 2)` and
     instantiated on `σ = 1 ∈ normLapSpectrum (cycleGraph 4)`.
   - `theo46` (`main.tex:1149`) missing-`k` typo disproved on `K_2 = (⊤ : SimpleGraph (Fin 2))`
     at `k = 2, n = 1` (`2157 / 7 ≠ 10081 / 35`).
   - `main.tex:694` `φ(λ)` proof-step typo omitting the `λ` factor on `(25k + 5)` (`25k + 5 ≠ 0`).
   - Section 4 Tables 1–3 (`main.tex:1316-1366`) discrepancies against Palacios–Renom's lower bound
     `25 / 6 ≤ K(G)` and the exact computed invariants for `C_6`, `H_1(C_6)`, `H_2(C_6)`,
     `H^2_1(C_6)`, and `H^2_2(C_6)`.

## Main declarations

- `Papers.«arxiv-2504.12781».eq18_iff_fiberCubic_eval`,
  `Papers.«arxiv-2504.12781».eq19_iff_fiberPoly_eval`,
  `Papers.«arxiv-2504.12781».eq60_iff_fiberPoly_one_eval`.
- `Papers.«arxiv-2504.12781».cycleGraphSixIsoHexGraph`,
  `Papers.«arxiv-2504.12781».normLapSpectrum_cycleGraph_six`,
  `Papers.«arxiv-2504.12781».section4_base_cycleGraph_six`,
  `Papers.«arxiv-2504.12781».section4_hexagonal_one_values`,
  `Papers.«arxiv-2504.12781».section4_hexagonal_two_values`,
  `Papers.«arxiv-2504.12781».section4_two_hexagonal_one_values`,
  `Papers.«arxiv-2504.12781».section4_two_hexagonal_two_values`.
- `Papers.«arxiv-2504.12781».erratum_eq27_cycleGraph_four_witness`,
  `Papers.«arxiv-2504.12781».erratum_theo46_top_fin_two_counterexample`,
  `Papers.«arxiv-2504.12781».erratum_phi_proof_step_typo`,
  `Papers.«arxiv-2504.12781».erratum_section4_tables_discrepancies`.

## Source correspondence

Corresponds to Equations `eq18`, `eq19`, `eq27`, `eq60`, `main.tex:694`, `main.tex:1149`, and
Section 4 (`main.tex:1316-1366`) of Hao Li, Xinyi Chen, and Hao Liu, *"Hexagonal and $k$-hexagonal
graph's normalized Laplacian spectrum and applications"* (`arXiv:2504.12781`).
-/

public section

namespace Papers.arxiv_2504_12781

open Polynomial SimpleGraph

/-! ### 1. Direct Polynomial Root Equivalences (`eq18`, `eq19`, `eq60`) -/

section PolynomialEquivalences

/-- Equation (`eq18`) `4 λ^3 - (10 + 2σ) λ^2 + (5 + 4σ) λ - σ = 0` holds if and only if `λ` is
a root of `fiberCubic σ`. -/
theorem eq18_iff_fiberCubic_eval (σ lam : ℝ) :
    4 * lam ^ 3 - (10 + 2 * σ) * lam ^ 2 + (5 + 4 * σ) * lam - σ = 0 ↔
      (fiberCubic σ).eval lam = 0 := by
  have h :
      4 * lam ^ 3 - (10 + 2 * σ) * lam ^ 2 + (5 + 4 * σ) * lam - σ =
        4 * (fiberCubic σ).eval lam := by
    rw [fiberCubic_eval]
    ring
  rw [h, mul_eq_zero]
  norm_num

/-- Equation (`eq19`) `(16k + 16) λ^5 - ... - σ(k + 5) = 0` holds if and only if `λ` is a root
of `fiberPoly k σ`. -/
theorem eq19_iff_fiberPoly_eval (k : ℕ) (σ lam : ℝ) :
    (16 * (k : ℝ) + 16) * lam ^ 5 - (80 * (k : ℝ) + 64 + 16 * σ) * lam ^ 4 +
        (140 * (k : ℝ) + 84 + 64 * σ) * lam ^ 3 - (100 * (k : ℝ) + 40 + 84 * σ) * lam ^ 2 +
        (25 * (k : ℝ) + 5 + 40 * σ) * lam - σ * ((k : ℝ) + 5) = 0 ↔
      (fiberPoly k σ).eval lam = 0 := by
  have hk : (16 * (k : ℝ) + 16) ≠ 0 := by positivity
  have h :
      (16 * (k : ℝ) + 16) * lam ^ 5 - (80 * (k : ℝ) + 64 + 16 * σ) * lam ^ 4 +
          (140 * (k : ℝ) + 84 + 64 * σ) * lam ^ 3 - (100 * (k : ℝ) + 40 + 84 * σ) * lam ^ 2 +
          (25 * (k : ℝ) + 5 + 40 * σ) * lam - σ * ((k : ℝ) + 5) =
        (16 * (k : ℝ) + 16) * (fiberPoly k σ).eval lam := by
    rw [fiberPoly_eval, phiPoly_eval, detPoly_eval]
    field_simp [hk]
    ring
  rw [h, mul_eq_zero, or_iff_right hk]

/-- Equation (`eq60`) `8(λ - 1/2)(λ - 3/2)(4λ^3 - (10 + 2σ)λ^2 + (5 + 4σ)λ - σ) = 0` holds if and
only if `λ` is a root of `fiberPoly 1 σ`. -/
theorem eq60_iff_fiberPoly_one_eval (σ lam : ℝ) :
    8 * (lam - 1 / 2) * (lam - 3 / 2) *
        (4 * lam ^ 3 - (10 + 2 * σ) * lam ^ 2 + (5 + 4 * σ) * lam - σ) = 0 ↔
      (fiberPoly 1 σ).eval lam = 0 := by
  have h :
      8 * (lam - 1 / 2) * (lam - 3 / 2) *
          (4 * lam ^ 3 - (10 + 2 * σ) * lam ^ 2 + (5 + 4 * σ) * lam - σ) =
        32 * (fiberPoly 1 σ).eval lam := by
    rw [fiberPoly_one_eq]
    simp only [eval_mul, eval_sub, eval_X, eval_C, fiberCubic_eval]
    ring
  rw [h, mul_eq_zero]
  norm_num

end PolynomialEquivalences

/-! ### 2. Section 4 Numerical Experiment on `C_6 = cycleGraph 6` -/

section SectionFourC6Experiment

private noncomputable def topTwoEdge : (⊤ : SimpleGraph (Fin 2)).edgeSet :=
  ⟨s(0, 1), by decide⟩

private lemma topTwoEdge_unique (e : (⊤ : SimpleGraph (Fin 2)).edgeSet) : e = topTwoEdge := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := hs
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact Subtype.ext rfl
    · exact Subtype.ext (Sym2.eq_swap)
    · exact absurd rfl hab

private lemma finTwo_eq_src_or_tgt (x : Fin 2) :
    x = edgeSrc (⊤ : SimpleGraph (Fin 2)) topTwoEdge ∨
      x = edgeTgt (⊤ : SimpleGraph (Fin 2)) topTwoEdge := by
  have hne := edgeSrc_ne_edgeTgt (⊤ : SimpleGraph (Fin 2)) topTwoEdge
  have hx := x.isLt
  have ha := (edgeSrc (⊤ : SimpleGraph (Fin 2)) topTwoEdge).isLt
  have hb := (edgeTgt (⊤ : SimpleGraph (Fin 2)) topTwoEdge).isLt
  simp only [Fin.ext_iff] at hne ⊢
  omega

/-- Canonical graph isomorphism between the 6-cycle `cycleGraph 6` and the hexagonal graph
`hexGraph (⊤ : SimpleGraph (Fin 2)) 1 = H(K_2)`. -/
noncomputable def cycleGraphSixIsoHexGraph :
    cycleGraph 6 ≃g hexGraph (⊤ : SimpleGraph (Fin 2)) 1 where
  toFun i := match i with
    | 0 => .inl (edgeSrc (⊤ : SimpleGraph (Fin 2)) topTwoEdge)
    | 1 => .inr (topTwoEdge, 0, 0)
    | 2 => .inr (topTwoEdge, 0, 1)
    | 3 => .inr (topTwoEdge, 0, 2)
    | 4 => .inr (topTwoEdge, 0, 3)
    | 5 => .inl (edgeTgt (⊤ : SimpleGraph (Fin 2)) topTwoEdge)
  invFun x := match x with
    | .inl a => if a = edgeSrc (⊤ : SimpleGraph (Fin 2)) topTwoEdge then 0 else 5
    | .inr (_, _, t) => ⟨t.1 + 1, by omega⟩
  left_inv i := by
    have hne := edgeSrc_ne_edgeTgt (⊤ : SimpleGraph (Fin 2)) topTwoEdge
    fin_cases i <;> simp [hne.symm]
  right_inv x := by
    rcases x with a | ⟨e, l, t⟩
    · rcases finTwo_eq_src_or_tgt a with rfl | rfl
      · simp
      · have hne := edgeSrc_ne_edgeTgt (⊤ : SimpleGraph (Fin 2)) topTwoEdge
        simp [hne.symm]
    · have he := topTwoEdge_unique e
      have hl : l = 0 := Fin.eq_zero l
      subst he
      subst hl
      fin_cases t <;> rfl
  map_rel_iff' {i j} := by
    have hne := edgeSrc_ne_edgeTgt (⊤ : SimpleGraph (Fin 2)) topTwoEdge
    have hadj := adj_edgeSrc_edgeTgt (⊤ : SimpleGraph (Fin 2)) topTwoEdge
    fin_cases i <;> fin_cases j <;>
      (simp only [cycleGraph_adj, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk, Equiv.coe_fn_mk,
        hexGraph_adj_inl_inl, hexGraph_adj_inl_inr, hexGraph_adj_inr_inl, hexGraph_adj_inr_inr,
        top_adj, ne_eq, hne, hne.symm, hadj, hadj.symm, not_true_eq_false,
        and_true, and_false, true_and, or_true, or_self, true_or,
        true_iff, false_iff, Fin.reduceEq, one_ne_zero];
       clear hne hadj;
       decide)

private lemma normLapSpectrum_top_fin_two :
    normLapSpectrum (⊤ : SimpleGraph (Fin 2)) = {2, 0} := by
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))).val = {0, 1} := by decide
  rw [normLapSpectrum_def, huniv]
  simp [Multiset.insert_eq_cons, eigenvalues₀_normLapMatrix_top_fin_two]

/-- The normalized Laplacian spectrum of `C_6 = cycleGraph 6` is
`{0, 1 / 2, 1 / 2, 3 / 2, 3 / 2, 2}`. -/
theorem normLapSpectrum_cycleGraph_six :
    normLapSpectrum (cycleGraph 6) = {0, 1 / 2, 1 / 2, 3 / 2, 3 / 2, 2} := by
  have hbip : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk id fun h ↦ h⟩
  have hhex := normLapSpectrum_hexagonalGraph_of_isBipartite (⊤ : SimpleGraph (Fin 2))
    connected_top hbip
  have hfilt :
      ((normLapSpectrum (⊤ : SimpleGraph (Fin 2))).filter fun σ ↦ σ ≠ 0 ∧ σ ≠ 2) = 0 := by
    rw [normLapSpectrum_top_fin_two]
    simp
  have hE : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rw [hfilt, Multiset.zero_bind, add_zero, hE, Fintype.card_fin] at hhex
  simp only [Nat.reduceAdd, Nat.sub_self, zero_smul, add_zero] at hhex
  have hhex' : normLapSpectrum (hexGraph (⊤ : SimpleGraph (Fin 2)) 1) =
      {0, 2} + 2 • ({1 / 2, 3 / 2} : Multiset ℝ) := hhex
  rw [← Iso.normLapSpectrum_eq (cycleGraph 6) cycleGraphSixIsoHexGraph, hhex']
  ext x
  simp only [two_nsmul, Multiset.insert_eq_cons, Multiset.singleton_add, Multiset.cons_add,
    Multiset.count_cons, Multiset.count_singleton]
  ring

/-- Base graph invariants of `C_6 = cycleGraph 6` (`N_0 = 6`, `E_0 = 6`, `K(C_6) = 35 / 6`,
`Kf'(C_6) = 70`, `τ(C_6) = 6`). -/
theorem section4_base_cycleGraph_six :
    (cycleGraph 6).Connected ∧ (cycleGraph 6).IsBipartite ∧
      (cycleGraph 6).edgeFinset.card = 6 ∧
      (cycleGraph 6).kemenyConstant = 35 / 6 ∧
      (cycleGraph 6).multiplicativeDegreeKirchhoff = 70 ∧
      Fintype.card (cycleGraph 6).SpanningTree = 6 := by
  have hconn : (cycleGraph 6).Connected := connected_cycleGraph_add_one (n := 5)
  have hbip : (cycleGraph 6).IsBipartite := IsBipartite.cycleGraph_of_even (by decide : Even 6)
  have hedge : (cycleGraph 6).edgeFinset.card = 6 := by decide
  obtain ⟨_, hK, hR, hT, _⟩ := applications_top_fin_two_witness
  let e : iterHexagonalGraph (⊤ : SimpleGraph (Fin 2)) 1 ≃g cycleGraph 6 :=
    (iterHexGraphSuccIso (⊤ : SimpleGraph (Fin 2)) 1 0).trans cycleGraphSixIsoHexGraph.symm
  have heconn : (iterHexagonalGraph (⊤ : SimpleGraph (Fin 2)) 1).Connected :=
    (iterHexGraph_connected_iff (⊤ : SimpleGraph (Fin 2)) 1 1).mpr SimpleGraph.connected_top
  refine ⟨hconn, hbip, hedge, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Iso.kemenyConstant_eq e heconn, hK]
  · rw [SimpleGraph.Iso.multiplicativeDegreeKirchhoff_eq e, hR]
  · rw [iso_card_spanningTree_eq e, hT]

/-- Exact Section 4 invariants for `H_1(C_6) = iterHexagonalGraph (cycleGraph 6) 1`. -/
theorem section4_hexagonal_one_values :
    (iterHexagonalGraph (cycleGraph 6) 1).kemenyConstant = 403 / 6 ∧
      (iterHexagonalGraph (cycleGraph 6) 1).multiplicativeDegreeKirchhoff = 4836 ∧
      Fintype.card (iterHexagonalGraph (cycleGraph 6) 1).SpanningTree = 233280 := by
  obtain ⟨hconn, _, hE, hK0, hR0, hT0⟩ := section4_base_cycleGraph_six
  have h0K : (iterHexagonalGraph (cycleGraph 6) (1 - 1)).kemenyConstant = 35 / 6 := hK0
  have h0R : (iterHexagonalGraph (cycleGraph 6) (1 - 1)).multiplicativeDegreeKirchhoff = 70 := hR0
  have h0T : Fintype.card (iterHexagonalGraph (cycleGraph 6) (1 - 1)).SpanningTree = 6 := hT0
  have hK : (iterHexagonalGraph (cycleGraph 6) 1).kemenyConstant = 403 / 6 := by
    have h := theo43_kemenyConstant_rec (cycleGraph 6) hconn le_rfl
    rw [h, h0K, Fintype.card_fin, hE]
    norm_num
  have hR : (iterHexagonalGraph (cycleGraph 6) 1).multiplicativeDegreeKirchhoff = 4836 := by
    have h := theo42_multiplicativeDegreeKirchhoff_rec (cycleGraph 6) hconn le_rfl
    rw [h, h0R, Fintype.card_fin, hE]
    norm_num
  have hT : Fintype.card (iterHexagonalGraph (cycleGraph 6) 1).SpanningTree = 233280 := by
    have h := thm404_card_spanningTree_rec_nat (cycleGraph 6) hconn le_rfl
    have hN0 : Fintype.card (HexVertIter (cycleGraph 6) 1 (1 - 1)) = 6 := Fintype.card_fin 6
    have hE0 : (iterHexagonalGraph (cycleGraph 6) (1 - 1)).edgeFinset.card = 6 := hE
    rw [h, hN0, hE0, h0T]
    norm_num
  exact ⟨hK, hR, hT⟩

/-- Exact Section 4 invariants for `H_2(C_6) = iterHexagonalGraph (cycleGraph 6) 2`. -/
theorem section4_hexagonal_two_values :
    (iterHexagonalGraph (cycleGraph 6) 2).kemenyConstant = 3491 / 6 ∧
      (iterHexagonalGraph (cycleGraph 6) 2).multiplicativeDegreeKirchhoff = 251352 ∧
      Fintype.card (iterHexagonalGraph (cycleGraph 6) 2).SpanningTree = 5 ^ 8 * 6 ^ 35 := by
  obtain ⟨hconn, _, hE, _, _, _⟩ := section4_base_cycleGraph_six
  obtain ⟨hK1, hR1, hT1⟩ := section4_hexagonal_one_values
  have hK : (iterHexagonalGraph (cycleGraph 6) 2).kemenyConstant = 3491 / 6 := by
    have h := theo43_kemenyConstant_rec (cycleGraph 6) hconn (by decide : 1 ≤ 2)
    rw [h, show (2 - 1 : ℕ) = 1 from rfl, hK1, Fintype.card_fin, hE]
    norm_num
  have hR : (iterHexagonalGraph (cycleGraph 6) 2).multiplicativeDegreeKirchhoff = 251352 := by
    have h := theo42_multiplicativeDegreeKirchhoff_rec (cycleGraph 6) hconn (by decide : 1 ≤ 2)
    rw [h, show (2 - 1 : ℕ) = 1 from rfl, hR1, Fintype.card_fin, hE]
    norm_num
  have hT : Fintype.card (iterHexagonalGraph (cycleGraph 6) 2).SpanningTree = 5 ^ 8 * 6 ^ 35 := by
    have h := thm404_card_spanningTree_rec_nat (cycleGraph 6) hconn (by decide : 1 ≤ 2)
    have hN1 : Fintype.card (HexVertIter (cycleGraph 6) 1 1) = 30 := by
      have h5 := five_mul_card_hexVertIter (cycleGraph 6) 1 1
      rw [Fintype.card_fin, hE] at h5
      omega
    have hE1 : (iterHexagonalGraph (cycleGraph 6) 1).edgeFinset.card = 36 := by
      have he := card_edgeFinset_iterHexagonalGraph (cycleGraph 6) 1
      rw [hE] at he
      exact he
    rw [h, show (2 - 1 : ℕ) = 1 from rfl, hN1, hE1, hT1]
    norm_num
  exact ⟨hK, hR, hT⟩

/-- Exact Section 4 invariants for `H^2_1(C_6) = iterHexGraph (cycleGraph 6) 2 1`. -/
theorem section4_two_hexagonal_one_values :
    (iterHexGraph (cycleGraph 6) 2 1).kemenyConstant = 58567 / 462 ∧
      (iterHexGraph (cycleGraph 6) 2 1).multiplicativeDegreeKirchhoff = 117134 / 7 ∧
      Fintype.card (iterHexGraph (cycleGraph 6) 2 1).SpanningTree = 7878281250 := by
  obtain ⟨hconn, _, hE, hK0, hR0, hT0⟩ := section4_base_cycleGraph_six
  have h0K : (iterHexGraph (cycleGraph 6) 2 (1 - 1)).kemenyConstant = 35 / 6 := hK0
  have h0R : (iterHexGraph (cycleGraph 6) 2 (1 - 1)).multiplicativeDegreeKirchhoff = 70 := hR0
  have h0T : Fintype.card (iterHexGraph (cycleGraph 6) 2 (1 - 1)).SpanningTree = 6 := hT0
  have hK : (iterHexGraph (cycleGraph 6) 2 1).kemenyConstant = 58567 / 462 := by
    have h := theo45_kemenyConstant_rec (cycleGraph 6) hconn (by decide : 1 ≤ 2) le_rfl
    rw [h, h0K, Fintype.card_fin, hE]
    norm_num
  have hR : (iterHexGraph (cycleGraph 6) 2 1).multiplicativeDegreeKirchhoff = 117134 / 7 := by
    have h := theo46_multiplicativeDegreeKirchhoff_rec (cycleGraph 6) hconn
      (by decide : 1 ≤ 2) le_rfl
    rw [h, h0R, Fintype.card_fin, hE]
    norm_num
  have hT : Fintype.card (iterHexGraph (cycleGraph 6) 2 1).SpanningTree = 7878281250 := by
    have h := theo48_card_spanningTree_rec_nat (cycleGraph 6) hconn (by decide : 1 ≤ 2) le_rfl
    have hN0 : Fintype.card (HexVertIter (cycleGraph 6) 2 (1 - 1)) = 6 := Fintype.card_fin 6
    have hE0 : (iterHexGraph (cycleGraph 6) 2 (1 - 1)).edgeFinset.card = 6 := hE
    rw [h, hN0, hE0, h0T]
    norm_num
  exact ⟨hK, hR, hT⟩

/-- Exact Section 4 invariants for `H^2_2(C_6) = iterHexGraph (cycleGraph 6) 2 2`. -/
theorem section4_two_hexagonal_two_values :
    (iterHexGraph (cycleGraph 6) 2 2).kemenyConstant = 6232753 / 3234 ∧
      (iterHexGraph (cycleGraph 6) 2 2).multiplicativeDegreeKirchhoff = 137120566 / 49 ∧
      Fintype.card (iterHexGraph (cycleGraph 6) 2 2).SpanningTree = 7 ^ 58 * 5 ^ 86 * 6 := by
  obtain ⟨hconn, _, hE, _, _, _⟩ := section4_base_cycleGraph_six
  obtain ⟨hK1, hR1, hT1⟩ := section4_two_hexagonal_one_values
  have hK : (iterHexGraph (cycleGraph 6) 2 2).kemenyConstant = 6232753 / 3234 := by
    have h := theo45_kemenyConstant_rec (cycleGraph 6) hconn (by decide : 1 ≤ 2)
      (by decide : 1 ≤ 2)
    rw [h, show (2 - 1 : ℕ) = 1 from rfl, hK1, Fintype.card_fin, hE]
    norm_num
  have hR : (iterHexGraph (cycleGraph 6) 2 2).multiplicativeDegreeKirchhoff = 137120566 / 49 := by
    have h := theo46_multiplicativeDegreeKirchhoff_rec (cycleGraph 6) hconn (by decide : 1 ≤ 2)
      (by decide : 1 ≤ 2)
    rw [h, show (2 - 1 : ℕ) = 1 from rfl, hR1, Fintype.card_fin, hE]
    norm_num
  have hT :
      Fintype.card (iterHexGraph (cycleGraph 6) 2 2).SpanningTree = 7 ^ 58 * 5 ^ 86 * 6 := by
    have h := theo48_card_spanningTree_rec_nat (cycleGraph 6) hconn (by decide : 1 ≤ 2)
      (by decide : 1 ≤ 2)
    have hN1 : Fintype.card (HexVertIter (cycleGraph 6) 2 1) = 54 := by
      have h5 := five_mul_card_hexVertIter (cycleGraph 6) 2 1
      rw [Fintype.card_fin, hE] at h5
      omega
    have hE1 : (iterHexGraph (cycleGraph 6) 2 1).edgeFinset.card = 66 := by
      have he := card_edgeFinset_iterHexGraph (cycleGraph 6) 2 1
      rw [hE] at he
      exact he
    rw [h, show (2 - 1 : ℕ) = 1 from rfl, hN1, hE1, hT1]
    norm_num
  exact ⟨hK, hR, hT⟩

end SectionFourC6Experiment

/-! ### 3. Compiling Errata Counterexamples (`eq27`, `theo46`, `main.tex:694`, Section 4) -/

section ErrataCounterexamples

/-- Disproof of the literal printed `eq27` (`main.tex:873`) for every `0 < σ`: replacing
`1 / f_3(σ)` with a duplicate `1 / f_2(σ)` makes `1 / f_0 + 1 / f_1 + 1 / f_1 > (5 + 4σ) / σ`. -/
theorem erratum_eq27_strict_lt_of_mem {σ : ℝ} (hσ0 : 0 < σ)
    {f : Fin 3 → ℝ} (hf : StrictMono f)
    (h0 : 0 < f 0) (hsplit : fiberCubic σ = ∏ i : Fin 3, (X - C (f i))) :
    (5 + 4 * σ) / σ < (f 0)⁻¹ + (f 1)⁻¹ + (f 1)⁻¹ := by
  have hvieta := (vieta_fiberCubic hσ0.ne' hsplit).1
  rw [Fin.sum_univ_three] at hvieta
  have hf1 : 0 < f 1 := h0.trans (hf (by decide : (0 : Fin 3) < 1))
  have hf12 : f 1 < f 2 := hf (by decide : (1 : Fin 3) < 2)
  have hinv : (f 2)⁻¹ < (f 1)⁻¹ := inv_strictAnti₀ hf1 hf12
  linarith

/-- Concrete counterexample to literal printed `eq27` (`main.tex:873`) on the connected bipartite
graph `C_4 = cycleGraph 4` at its normalized Laplacian eigenvalue `σ = 1`. -/
theorem erratum_eq27_cycleGraph_four_witness :
    (cycleGraph 4).Connected ∧ (cycleGraph 4).IsBipartite ∧
      (1 : ℝ) ∈ normLapSpectrum (cycleGraph 4) ∧
      ∃ f : Fin 3 → ℝ, StrictMono f ∧
        fiberCubic 1 = ∏ i : Fin 3, (X - C (f i)) ∧
        (f 0)⁻¹ + (f 1)⁻¹ + (f 1)⁻¹ ≠ (5 + 4 * 1) / 1 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hbip : (cycleGraph 4).IsBipartite := IsBipartite.cycleGraph_of_even (by decide : Even 4)
  have hmem : (1 : ℝ) ∈ normLapSpectrum (cycleGraph 4) := by
    rw [normLapSpectrum_def, Multiset.mem_map]
    refine ⟨(1 : Fin 4), Finset.mem_val.mpr (Finset.mem_univ _), ?_⟩
    rw [eigenvalues₀_normLapMatrix_cycleGraph_four]
    rfl
  obtain ⟨f, hf, h0, _, _, _, _, _, hsplit⟩ :=
    exists_roots_fiberCubic (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
  have hgt := erratum_eq27_strict_lt_of_mem (by norm_num) hf h0 hsplit
  exact ⟨hconn, hbip, hmem, f, hf, hsplit, hgt.ne'⟩

/-- Concrete counterexample to the literal printed `theo46` recurrence (`main.tex:1149`, omitting
factor `k` in `64 / (5 * (k + 5)) * (5k + 1)^n * (E^k_0)^2`) on `K_2 = (⊤ : SimpleGraph (Fin 2))`
at `k = 2, n = 1`: true `Kf'(H^2_1(K_2)) = 2157 / 7`, whereas printed `theo46` yields `10081 / 35`.
-/
theorem erratum_theo46_top_fin_two_counterexample :
    let G := (⊤ : SimpleGraph (Fin 2))
    G.Connected ∧ G.IsBipartite ∧
      let printedRHS :=
        (5 * (5 * (2 : ℝ) + 1) ^ 2 / ((2 : ℝ) + 5)) * G.multiplicativeDegreeKirchhoff -
          (16 * (2 : ℝ) * (5 * (2 : ℝ) + 1) ^ 1 / ((2 : ℝ) + 5)) *
            (G.edgeFinset.card : ℝ) * (Fintype.card (Fin 2) : ℝ) +
          ((64 / (5 * ((2 : ℝ) + 5))) * (5 * (2 : ℝ) + 1) ^ 1 +
            (16 * (2 : ℝ) * (5 * (2 : ℝ) + 21) / (5 * ((2 : ℝ) + 5))) *
              (5 * (2 : ℝ) + 1) ^ (2 * 1 - 1)) * (G.edgeFinset.card : ℝ) ^ 2 +
          (8 * (5 * (2 : ℝ) ^ 2 - 23 * (2 : ℝ)) / ((2 : ℝ) + 5)) *
            (5 * (2 : ℝ) + 1) ^ (1 - 1) * (G.edgeFinset.card : ℝ)
      (iterHexGraph G 2 1).multiplicativeDegreeKirchhoff = 2157 / 7 ∧
        printedRHS = 10081 / 35 ∧
        (iterHexGraph G 2 1).multiplicativeDegreeKirchhoff ≠ printedRHS := by
  intro G
  have hconn : G.Connected := SimpleGraph.connected_top
  have hbip : G.IsBipartite := ⟨SimpleGraph.Coloring.mk id fun h ↦ h⟩
  obtain ⟨_, hR0, _⟩ := SimpleGraph.degreeKirchhoff_top_fin_two_witness
  have htrue : (iterHexGraph G 2 1).multiplicativeDegreeKirchhoff = 2157 / 7 :=
    applications_top_fin_two_witness.2.2.2.2.2.1
  have hE : (G.edgeFinset.card : ℝ) = 1 := by norm_num [show G.edgeFinset.card = 1 by decide]
  have hN : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hpr :
      (5 * (5 * (2 : ℝ) + 1) ^ 2 / ((2 : ℝ) + 5)) * G.multiplicativeDegreeKirchhoff -
          (16 * (2 : ℝ) * (5 * (2 : ℝ) + 1) ^ 1 / ((2 : ℝ) + 5)) *
            (G.edgeFinset.card : ℝ) * (Fintype.card (Fin 2) : ℝ) +
          ((64 / (5 * ((2 : ℝ) + 5))) * (5 * (2 : ℝ) + 1) ^ 1 +
            (16 * (2 : ℝ) * (5 * (2 : ℝ) + 21) / (5 * ((2 : ℝ) + 5))) *
              (5 * (2 : ℝ) + 1) ^ (2 * 1 - 1)) * (G.edgeFinset.card : ℝ) ^ 2 +
          (8 * (5 * (2 : ℝ) ^ 2 - 23 * (2 : ℝ)) / ((2 : ℝ) + 5)) *
            (5 * (2 : ℝ) + 1) ^ (1 - 1) * (G.edgeFinset.card : ℝ) = 10081 / 35 := by
    dsimp only [G]
    rw [hR0, hE, hN]
    norm_num
  refine ⟨hconn, hbip, htrue, hpr, ?_⟩
  rw [htrue, hpr]
  norm_num

/-- Proof-step counterexample for `main.tex:694`: the printed `φ(λ)` expression omits the linear
variable `λ` on `(25k + 5)`, evaluating at `λ = 0` to `25k + 5 ≠ 0` whereas `(phiPoly k).eval 0 = 0`
(the value required for `σ = 0`). -/
theorem erratum_phi_proof_step_typo (k : ℕ) :
    let printedPhi : ℝ → ℝ := fun lam ↦
      (16 * (k : ℝ) + 16) * lam ^ 5 - (80 * (k : ℝ) + 64) * lam ^ 4 +
        (140 * (k : ℝ) + 84) * lam ^ 3 - (100 * (k : ℝ) + 40) * lam ^ 2 + (25 * (k : ℝ) + 5)
    (phiPoly k).eval 0 = 0 ∧
      printedPhi 0 = 25 * (k : ℝ) + 5 ∧
      printedPhi 0 ≠ 0 ∧
      printedPhi 0 / (detPoly.eval 0 + (k : ℝ)) ≠ 0 := by
  intro printedPhi
  have hphi0 : (phiPoly k).eval 0 = 0 := by simp [phiPoly_eval]
  have hpr0 : printedPhi 0 = 25 * (k : ℝ) + 5 := by simp [printedPhi]
  have hpos1 : (0 : ℝ) < 25 * (k : ℝ) + 5 := by positivity
  have hdet0 : detPoly.eval 0 + (k : ℝ) = (k : ℝ) + 5 := by simp [detPoly_eval]; ring
  have hpos2 : (0 : ℝ) < (k : ℝ) + 5 := by positivity
  exact ⟨hphi0, hpr0, by rw [hpr0]; exact hpos1.ne',
    by rw [hpr0, hdet0]; exact (div_pos hpos1 hpos2).ne'⟩

/-- Discrepancies between the exact invariants for `C_6 = cycleGraph 6` and the printed entries in
Section 4 Tables 1–3 (`main.tex:1316-1366`), including violation of the Palacios–Renom lower bound
`25 / 6 ≤ K(G)` by Table 2's `K(H_0) = 0.89`. -/
theorem erratum_section4_tables_discrepancies :
    (89 / 100 : ℝ) < ((Fintype.card (Fin 6) : ℝ) - 1) ^ 2 / (Fintype.card (Fin 6) : ℝ) ∧
      ((Fintype.card (Fin 6) : ℝ) - 1) ^ 2 / (Fintype.card (Fin 6) : ℝ) ≤
        (cycleGraph 6).kemenyConstant ∧
      (cycleGraph 6).kemenyConstant ≠ 89 / 100 ∧
      (cycleGraph 6).multiplicativeDegreeKirchhoff ≠ 1067 / 100 ∧
      (iterHexagonalGraph (cycleGraph 6) 1).kemenyConstant ≠ 4244 / 100 ∧
      (iterHexagonalGraph (cycleGraph 6) 1).multiplicativeDegreeKirchhoff ≠ 3056 ∧
      Fintype.card (iterHexagonalGraph (cycleGraph 6) 1).SpanningTree ≠ 241943 ∧
      Fintype.card (iterHexagonalGraph (cycleGraph 6) 2).SpanningTree <
        671512031151729 * 10 ^ 18 ∧
      (iterHexGraph (cycleGraph 6) 2 1).kemenyConstant ≠ 8792 / 100 ∧
      (iterHexGraph (cycleGraph 6) 2 1).multiplicativeDegreeKirchhoff ≠ 1160533 / 100 ∧
      Fintype.card (iterHexGraph (cycleGraph 6) 2 1).SpanningTree ≠ 8426691368 ∧
      Fintype.card (iterHexGraph (cycleGraph 6) 2 2).SpanningTree <
        804003508846179 * 10 ^ 95 := by
  obtain ⟨hconn, _, _, hK0, hR0, _⟩ := section4_base_cycleGraph_six
  obtain ⟨hK1, hR1, hT1⟩ := section4_hexagonal_one_values
  obtain ⟨_, _, hT2⟩ := section4_hexagonal_two_values
  obtain ⟨hK21, hR21, hT21⟩ := section4_two_hexagonal_one_values
  obtain ⟨_, _, hT22⟩ := section4_two_hexagonal_two_values
  have hPR := SimpleGraph.card_sub_one_sq_div_card_le_kemenyConstant hconn
  refine ⟨by norm_num, hPR, by rw [hK0]; norm_num, by rw [hR0]; norm_num,
    by rw [hK1]; norm_num, by rw [hR1]; norm_num, by rw [hT1]; norm_num,
    ?_, by rw [hK21]; norm_num, by rw [hR21]; norm_num, by rw [hT21]; norm_num, ?_⟩
  · rw [hT2]
    norm_num
  · rw [hT22]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2504_12781
