module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Classification of
   Elements of Sequence Space $Seq(\mathbb{R})$", arXiv:2511.21751 (v2),
   https://arxiv.org/abs/2511.21751, DOI: https://doi.org/10.22052/mir.2026.259151.1595.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Nth
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Foundations for the Asymptotic Classification of `Seq(ℝ)`

Formalizes Section 2 (Preliminaries: Set-Theoretic Foundations, Linear-Algebraic Foundations,
and Special Sequences) of Mohsen Soltanifar, *A Classification of Elements of Sequence Space
$Seq(\mathbb{R})$*, `arXiv:2511.21751v2`.

## Main declarations

- `Papers.arxiv_2511_21751.SeqR`: the real vector space `ℕ → ℝ` of real-valued sequences.
- `Papers.arxiv_2511_21751.tailInf`, `Papers.arxiv_2511_21751.tailSup`,
  `Papers.arxiv_2511_21751.limInfSeq`, `Papers.arxiv_2511_21751.limSupSeq`,
  `Papers.arxiv_2511_21751.limitProfile`: tail extrema and extended-real limit profile
  $(L_1(a), L_2(a)) \in \overline{\mathbb{R}}^2$.
- `Papers.arxiv_2511_21751.prop2_3_tailInf_monotone`,
  `Papers.arxiv_2511_21751.prop2_3_tailSup_antitone`,
  `Papers.arxiv_2511_21751.prop2_3_tailInf_le_self_le_tailSup`,
  `Papers.arxiv_2511_21751.prop2_3_tendsto_tailInf`,
  `Papers.arxiv_2511_21751.prop2_3_tendsto_tailSup`,
  `Papers.arxiv_2511_21751.prop2_3_limInfSeq_le_limSupSeq`: general properties of tail extrema,
  $\liminf$, and $\limsup$.
- `Papers.arxiv_2511_21751.cor2_4_limInfSeq_add_const`,
  `Papers.arxiv_2511_21751.cor2_4_limSupSeq_add_const`: translation equivariance of $L_1, L_2$.
- `Papers.arxiv_2511_21751.thm2_4_iff_tendsto`,
  `Papers.arxiv_2511_21751.thm2_4_not_convergent_of_lt`,
  `Papers.arxiv_2511_21751.thm2_4_cluster_points_of_lt`: convergence criterion and cluster-value
  separation for $L_1(a) < L_2(a)$.
- `Papers.arxiv_2511_21751.rema2_5_nat_limInf_limSup`,
  `Papers.arxiv_2511_21751.rema2_5_alt_nat_limInf_limSup`: extremal divergence examples.
- `Papers.arxiv_2511_21751.IsHamelBasis`, `Papers.arxiv_2511_21751.hamel_dim_seqR`,
  `Papers.arxiv_2511_21751.IsSchauderBasis`, `Papers.arxiv_2511_21751.stdBasisVec`: Hamel
  dimension $\mathfrak{c}$ of `Seq(ℝ)` and Schauder-basis definitions.
- `Papers.arxiv_2511_21751.hadamardProd`,
  `Papers.arxiv_2511_21751.lem2_1_infinitely_many_zeros`,
  `Papers.arxiv_2511_21751.lem2_2_hadamard_patterns`: Hadamard product behavior on sequences
  with infinitely many zeros and sequences not eventually zero.

## Source correspondence

- `\label{def2.1}` (`preprintarticle.tex:91`): `SeqR`
- `\label{def2.2}` (`preprintarticle.tex:100`): `tailInf`, `tailSup`, `limInfSeq`, `limSupSeq`,
  `limitProfile`
- `\label{prop2.3}` (`preprintarticle.tex:121`): `prop2_3_*`
- `\label{col2.4}` (`preprintarticle.tex:144`): `cor2_4_limInfSeq_add_const`,
  `cor2_4_limSupSeq_add_const`
- `\label{thm2.4}` (`preprintarticle.tex:150`): `thm2_4_*`
- `\label{rema2.5}` (`preprintarticle.tex:171`): `rema2_5_*`
- `\label{def2.6}`, `\label{rema2.10}`
  (`preprintarticle.tex:182-240`): `IsHamelBasis`, `hamel_dim_seqR`, `IsSchauderBasis`,
  `stdBasisVec`
- `\label{lem2.1}` (`preprintarticle.tex:246`): `lem2_1_infinitely_many_zeros`
- `\label{lem2.2}` (`preprintarticle.tex:254`): `hadamardProd`, `lem2_2_hadamard_patterns`

## Implementation notes

In the proof of Lemma 2.13(A) (`preprintarticle.tex:284`), restricting the nonzero scaling to
an infinite sub-enumeration with infinite complement avoids degenerate behavior when
$a_n \neq 0$ for all $n$; the formal proof implements this refinement.
-/

@[expose] public section

namespace Papers.arxiv_2511_21751

open Filter Topology

/-! ### Section 2.1: Set-Theoretic Foundations -/

/-- The sequence space $Seq(\mathbb{R}) = \mathbb{R}^{\mathbb{N}}$ of real-valued sequences,
equipped with its canonical pointwise real vector space structure. -/
abbrev SeqR : Type := ℕ → ℝ

/-- The cardinality of $Seq(\mathbb{R})$ equals the continuum $\mathfrak{c}$. -/
theorem card_seqR : Cardinal.mk SeqR = Cardinal.continuum := by
  simp [SeqR, Cardinal.mk_real]

/-- The $n$-th tail infimum $\alpha_n = \inf_{k \ge n} a_k$ in $\overline{\mathbb{R}}$. -/
noncomputable def tailInf (a : SeqR) (n : ℕ) : EReal :=
  ⨅ k ≥ n, (a k : EReal)

/-- The $n$-th tail supremum $\beta_n = \sup_{k \ge n} a_k$ in $\overline{\mathbb{R}}$. -/
noncomputable def tailSup (a : SeqR) (n : ℕ) : EReal :=
  ⨆ k ≥ n, (a k : EReal)

/-- The extended-real limit inferior $L_1(a) = \liminf_{n \to \infty} a_n$ in
$\overline{\mathbb{R}}$. -/
noncomputable def limInfSeq (a : SeqR) : EReal :=
  Filter.liminf (fun n ↦ (a n : EReal)) Filter.atTop

/-- The extended-real limit superior $L_2(a) = \limsup_{n \to \infty} a_n$ in
$\overline{\mathbb{R}}$. -/
noncomputable def limSupSeq (a : SeqR) : EReal :=
  Filter.limsup (fun n ↦ (a n : EReal)) Filter.atTop

/-- The limit profile $(L_1(a), L_2(a)) \in \overline{\mathbb{R}} \times \overline{\mathbb{R}}$
of a real sequence $a$. -/
noncomputable def limitProfile (a : SeqR) : EReal × EReal :=
  (limInfSeq a, limSupSeq a)

lemma tailInf_def (a : SeqR) (n : ℕ) : tailInf a n = ⨅ k ≥ n, (a k : EReal) := rfl

lemma tailSup_def (a : SeqR) (n : ℕ) : tailSup a n = ⨆ k ≥ n, (a k : EReal) := rfl

/-- Expression of $L_1(a)$ as $\sup_{n \in \mathbb{N}} \alpha_n$. -/
theorem limInfSeq_eq_iSup_tailInf (a : SeqR) : limInfSeq a = ⨆ n, tailInf a n := by
  simp only [limInfSeq, tailInf, Filter.liminf_eq, Filter.eventually_atTop]
  refine le_antisymm ?_ ?_
  · refine sSup_le fun x hx ↦ ?_
    rcases hx with ⟨n, hn⟩
    exact le_iSup_of_le n (le_iInf fun k ↦ le_iInf fun hk ↦ hn k hk)
  · refine iSup_le fun n ↦ le_sSup ?_
    exact ⟨n, fun k hk ↦ iInf₂_le k hk⟩

/-- Expression of $L_2(a)$ as $\inf_{n \in \mathbb{N}} \beta_n$. -/
theorem limSupSeq_eq_iInf_tailSup (a : SeqR) : limSupSeq a = ⨅ n, tailSup a n := by
  simp only [limSupSeq, tailSup, Filter.limsup_eq, Filter.eventually_atTop]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun n ↦ sInf_le ?_
    exact ⟨n, fun k hk ↦ le_iSup₂_of_le k hk le_rfl⟩
  · refine le_sInf fun x hx ↦ ?_
    rcases hx with ⟨n, hn⟩
    exact iInf_le_of_le n (iSup_le fun k ↦ iSup_le fun hk ↦ hn k hk)

/-- Proposition 2.3(i), first part: $(\alpha_n)_{n \in \mathbb{N}}$ is non-decreasing. -/
theorem prop2_3_tailInf_monotone (a : SeqR) : Monotone (tailInf a) := by
  intro m n hmn
  refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
  exact iInf₂_le k (le_trans hmn hk)

/-- Proposition 2.3(i), second part: $(\beta_n)_{n \in \mathbb{N}}$ is non-increasing. -/
theorem prop2_3_tailSup_antitone (a : SeqR) : Antitone (tailSup a) := by
  intro m n hmn
  refine iSup_le fun k ↦ iSup_le fun hk ↦ ?_
  exact le_iSup₂_of_le k (le_trans hmn hk) le_rfl

/-- Proposition 2.3(ii): for every $n \in \mathbb{N}$, $\alpha_n \le a_n \le \beta_n$. -/
theorem prop2_3_tailInf_le_self_le_tailSup (a : SeqR) (n : ℕ) :
    tailInf a n ≤ (a n : EReal) ∧ (a n : EReal) ≤ tailSup a n :=
  ⟨iInf₂_le n le_rfl, le_iSup₂_of_le n le_rfl le_rfl⟩

/-- Proposition 2.3(iii), first part: $\lim_{n \to \infty} \alpha_n = \liminf_{n \to \infty} a_n$.
-/
theorem prop2_3_tendsto_tailInf (a : SeqR) :
    Filter.Tendsto (tailInf a) Filter.atTop (nhds (limInfSeq a)) := by
  rw [limInfSeq_eq_iSup_tailInf]
  exact tendsto_atTop_iSup (prop2_3_tailInf_monotone a)

/-- Proposition 2.3(iii), second part: $\lim_{n \to \infty} \beta_n = \limsup_{n \to \infty} a_n$.
-/
theorem prop2_3_tendsto_tailSup (a : SeqR) :
    Filter.Tendsto (tailSup a) Filter.atTop (nhds (limSupSeq a)) := by
  rw [limSupSeq_eq_iInf_tailSup]
  exact tendsto_atTop_iInf (prop2_3_tailSup_antitone a)

/-- Proposition 2.3(iv): $\liminf_{n \to \infty} a_n \le \limsup_{n \to \infty} a_n$. -/
theorem prop2_3_limInfSeq_le_limSupSeq (a : SeqR) : limInfSeq a ≤ limSupSeq a :=
  Filter.liminf_le_limsup

/-- Negation duality $L_1(-a) = -L_2(a)$. -/
theorem limInfSeq_neg (a : SeqR) : limInfSeq (-a) = -limSupSeq a := by
  have h : (fun n ↦ ((-a) n : EReal)) = (fun x : EReal ↦ -x) ∘ fun n ↦ (a n : EReal) := by
    ext n; simp [EReal.coe_neg]
  have hant : Antitone (fun x : EReal ↦ -x) := fun _ _ hxy ↦ EReal.negOrderIso.monotone hxy
  simp only [limInfSeq, limSupSeq, h]
  exact (hant.map_limsup_of_continuousAt (fun n ↦ (a n : EReal)) continuous_neg.continuousAt).symm

/-- Negation duality $L_2(-a) = -L_1(a)$. -/
theorem limSupSeq_neg (a : SeqR) : limSupSeq (-a) = -limInfSeq a := by
  have h : -(-a) = a := neg_neg a
  have h1 := limInfSeq_neg (-a)
  rw [h] at h1
  rw [h1, neg_neg]

private lemma ereal_add_sub_cancel (x : EReal) (α : ℝ) :
    x + (α : EReal) + ((-α : ℝ) : EReal) = x := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring

private noncomputable def erealAddConstOrderIso (α : ℝ) : EReal ≃o EReal where
  toFun x := x + (α : EReal)
  invFun x := x + ((-α : ℝ) : EReal)
  left_inv x := ereal_add_sub_cancel x α
  right_inv x := by
    simpa [neg_neg] using ereal_add_sub_cancel x (-α)
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h _⟩
    have h' : x + (α : EReal) + ((-α : ℝ) : EReal) ≤
        y + (α : EReal) + ((-α : ℝ) : EReal) := add_le_add_left h _
    rwa [ereal_add_sub_cancel, ereal_add_sub_cancel] at h'

/-- Corollary 2.4(i): $L_1(a + \alpha) = L_1(a) + \alpha$ for $\alpha \in \mathbb{R}$. -/
theorem cor2_4_limInfSeq_add_const (a : SeqR) (α : ℝ) :
    limInfSeq (fun n ↦ a n + α) = limInfSeq a + (α : EReal) := by
  let e := erealAddConstOrderIso α
  have htail : ∀ n, tailInf (fun k ↦ a k + α) n = e (tailInf a n) := by
    intro n
    simp only [tailInf, e.map_iInf]
    refine iInf_congr fun k ↦ iInf_congr fun _ ↦ ?_
    simp [e, erealAddConstOrderIso, EReal.coe_add]
  calc
    limInfSeq (fun n ↦ a n + α) = ⨆ n, tailInf (fun k ↦ a k + α) n :=
      limInfSeq_eq_iSup_tailInf _
    _ = ⨆ n, e (tailInf a n) := by simp_rw [htail]
    _ = e (⨆ n, tailInf a n) := (e.map_iSup _).symm
    _ = limInfSeq a + (α : EReal) := by rw [← limInfSeq_eq_iSup_tailInf]; rfl

/-- Corollary 2.4(ii): $L_2(a + \alpha) = L_2(a) + \alpha$ for $\alpha \in \mathbb{R}$. -/
theorem cor2_4_limSupSeq_add_const (a : SeqR) (α : ℝ) :
    limSupSeq (fun n ↦ a n + α) = limSupSeq a + (α : EReal) := by
  let e := erealAddConstOrderIso α
  have htail : ∀ n, tailSup (fun k ↦ a k + α) n = e (tailSup a n) := by
    intro n
    simp only [tailSup, e.map_iSup]
    refine iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
    simp [e, erealAddConstOrderIso, EReal.coe_add]
  calc
    limSupSeq (fun n ↦ a n + α) = ⨅ n, tailSup (fun k ↦ a k + α) n :=
      limSupSeq_eq_iInf_tailSup _
    _ = ⨅ n, e (tailSup a n) := by simp_rw [htail]
    _ = e (⨅ n, tailSup a n) := (e.map_iInf _).symm
    _ = limSupSeq a + (α : EReal) := by rw [← limSupSeq_eq_iInf_tailSup]; rfl

/-- Theorem 2.4(i): if $a_n \to L \in \mathbb{R}$, then $L_1(a) = L_2(a) = L$. -/
theorem thm2_4_of_tendsto {a : SeqR} {L : ℝ}
    (h : Filter.Tendsto a Filter.atTop (nhds L)) :
    limInfSeq a = (L : EReal) ∧ limSupSeq a = (L : EReal) := by
  have he : Filter.Tendsto (fun n ↦ (a n : EReal)) Filter.atTop (nhds (L : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp h
  exact ⟨he.liminf_eq, he.limsup_eq⟩

/-- Theorem 2.4(ii): if $L_1(a) = L_2(a) = L \in \mathbb{R}$, then $a_n \to L$. -/
theorem thm2_4_tendsto_of_eq {a : SeqR} {L : ℝ}
    (h1 : limInfSeq a = (L : EReal)) (h2 : limSupSeq a = (L : EReal)) :
    Filter.Tendsto a Filter.atTop (nhds L) := by
  have he : Filter.Tendsto (fun n ↦ (a n : EReal)) Filter.atTop (nhds (L : EReal)) :=
    tendsto_of_liminf_eq_limsup h1 h2
  have hmem : (L : EReal) ∈ ({⊥, ⊤}ᶜ : Set EReal) := by simp
  have hcomp :=
    (EReal.continuousOn_toReal.continuousAt (IsOpen.mem_nhds (by simp) hmem)).tendsto.comp he
  simpa [Function.comp_def] using hcomp

/-- Equivalence combining Theorem 2.4(i) and (ii). -/
theorem thm2_4_iff_tendsto (a : SeqR) (L : ℝ) :
    Filter.Tendsto a Filter.atTop (nhds L) ↔
      limInfSeq a = (L : EReal) ∧ limSupSeq a = (L : EReal) :=
  ⟨thm2_4_of_tendsto, fun ⟨h1, h2⟩ ↦ thm2_4_tendsto_of_eq h1 h2⟩

/-- Theorem 2.4(iii), non-convergence: if $L_1(a) < L_2(a)$, then $(a_n)$ does not converge in
$\mathbb{R}$. -/
theorem thm2_4_not_convergent_of_lt {a : SeqR} (hlt : limInfSeq a < limSupSeq a) :
    ¬ ∃ L : ℝ, Filter.Tendsto a Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  obtain ⟨h1, h2⟩ := thm2_4_of_tendsto hL
  rw [h1, h2] at hlt
  exact lt_irrefl _ hlt

/-- Theorem 2.4(iii), cluster values: if $L_1(a) < L_2(a)$, then $L_1(a)$ and $L_2(a)$ are
distinct extended-real cluster values of $(a_n)$. -/
theorem thm2_4_cluster_points_of_lt {a : SeqR} (hlt : limInfSeq a < limSupSeq a) :
    MapClusterPt (limInfSeq a) Filter.atTop (fun n ↦ (a n : EReal)) ∧
      MapClusterPt (limSupSeq a) Filter.atTop (fun n ↦ (a n : EReal)) ∧
      limInfSeq a ≠ limSupSeq a :=
  ⟨MapClusterPt.liminf, MapClusterPt.limsup, ne_of_lt hlt⟩

/-! ### Helper Bounds on `limInfSeq` and `limSupSeq` -/

/-- If $a_n \to +\infty$, then $L_1(a) = L_2(a) = +\infty$. -/
theorem limInf_limSup_eq_top_of_tendsto_atTop {a : SeqR}
    (h : Filter.Tendsto a Filter.atTop Filter.atTop) :
    limInfSeq a = ⊤ ∧ limSupSeq a = ⊤ := by
  have h1 : limInfSeq a = ⊤ := by
    rw [limInfSeq_eq_iSup_tailInf, eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | top => exact (lt_irrefl _ hc).elim
    | bot =>
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually (Filter.eventually_ge_atTop 0))
      have hle : (0 : EReal) ≤ tailInf a N :=
        le_iInf fun k ↦ le_iInf fun hk ↦ EReal.coe_le_coe_iff.mpr (hN k hk)
      exact lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_trans hle (le_iSup (tailInf a) N))
    | coe r =>
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (h.eventually (Filter.eventually_ge_atTop (r + 1)))
      have hle : ((r + 1 : ℝ) : EReal) ≤ tailInf a N :=
        le_iInf fun k ↦ le_iInf fun hk ↦ EReal.coe_le_coe_iff.mpr (hN k hk)
      refine lt_of_lt_of_le ?_ (le_trans hle (le_iSup (tailInf a) N))
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
  exact ⟨h1, top_unique (h1 ▸ prop2_3_limInfSeq_le_limSupSeq a)⟩

/-- If $a_n \to -\infty$, then $L_1(a) = L_2(a) = -\infty$. -/
theorem limInf_limSup_eq_bot_of_tendsto_atBot {a : SeqR}
    (h : Filter.Tendsto a Filter.atTop Filter.atBot) :
    limInfSeq a = ⊥ ∧ limSupSeq a = ⊥ := by
  have hneg : Filter.Tendsto (-a) Filter.atTop Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp h
  obtain ⟨h1, h2⟩ := limInf_limSup_eq_top_of_tendsto_atTop hneg
  rw [limInfSeq_neg, ← neg_inj, neg_neg, EReal.neg_top] at h1
  rw [limSupSeq_neg, ← neg_inj, neg_neg, EReal.neg_top] at h2
  exact ⟨h2, h1⟩

/-- If $a_n \le c$ frequently, then $L_1(a) \le c$. -/
theorem limInfSeq_le_of_frequently_le {a : SeqR} {c : ℝ}
    (hf : ∃ᶠ n in Filter.atTop, a n ≤ c) :
    limInfSeq a ≤ (c : EReal) := by
  rw [limInfSeq_eq_iSup_tailInf]
  refine iSup_le fun n ↦ ?_
  obtain ⟨k, hnk, hak⟩ := Filter.frequently_atTop.mp hf n
  exact le_trans (iInf₂_le k hnk) (EReal.coe_le_coe_iff.mpr hak)

/-- If $c \le a_n$ frequently, then $c \le L_2(a)$. -/
theorem le_limSupSeq_of_frequently_ge {a : SeqR} {c : ℝ}
    (hf : ∃ᶠ n in Filter.atTop, c ≤ a n) :
    (c : EReal) ≤ limSupSeq a := by
  rw [limSupSeq_eq_iInf_tailSup]
  refine le_iInf fun n ↦ ?_
  obtain ⟨k, hnk, hak⟩ := Filter.frequently_atTop.mp hf n
  exact le_trans (EReal.coe_le_coe_iff.mpr hak) (le_iSup₂_of_le k hnk le_rfl)

/-- If $c \le a_n$ eventually, then $c \le L_1(a)$. -/
theorem le_limInfSeq_of_eventually_ge {a : SeqR} {c : ℝ}
    (hev : ∀ᶠ n in Filter.atTop, c ≤ a n) :
    (c : EReal) ≤ limInfSeq a := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  rw [limInfSeq_eq_iSup_tailInf]
  refine le_iSup_of_le N ?_
  exact le_iInf fun k ↦ le_iInf fun hk ↦ EReal.coe_le_coe_iff.mpr (hN k hk)

/-- If $a_n \le c$ eventually, then $L_2(a) \le c$. -/
theorem limSupSeq_le_of_eventually_le {a : SeqR} {c : ℝ}
    (hev : ∀ᶠ n in Filter.atTop, a n ≤ c) :
    limSupSeq a ≤ (c : EReal) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  rw [limSupSeq_eq_iInf_tailSup]
  refine iInf_le_of_le N ?_
  exact iSup_le fun k ↦ iSup_le fun hk ↦ EReal.coe_le_coe_iff.mpr (hN k hk)

/-- If a subsequence $a_{\varphi(k)}$ tends to $-\infty$ along $\varphi(k) \to \infty$, then
$L_1(a) = -\infty$. -/
theorem limInfSeq_eq_bot_of_subseq_atBot {a : SeqR} {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    (ha : Filter.Tendsto (a ∘ φ) Filter.atTop Filter.atBot) :
    limInfSeq a = ⊥ := by
  rw [eq_bot_iff]
  refine le_of_forall_gt fun c hc ↦ ?_
  have hfreq_le : ∀ r : ℝ, ∃ᶠ n in Filter.atTop, a n ≤ r := by
    intro r
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp (hφ.eventually (Filter.eventually_ge_atTop N))
    obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp (ha.eventually (Filter.eventually_le_atBot r))
    let K := max K1 K2
    exact ⟨φ K, hK1 K (le_max_left _ _), hK2 K (le_max_right _ _)⟩
  induction c using EReal.rec with
  | bot => exact (lt_irrefl _ hc).elim
  | top =>
    exact lt_of_le_of_lt (limInfSeq_le_of_frequently_le (hfreq_le 0)) (EReal.coe_lt_top 0)
  | coe r =>
    exact lt_of_le_of_lt (limInfSeq_le_of_frequently_le (hfreq_le (r - 1)))
      (EReal.coe_lt_coe_iff.mpr (by linarith))

/-- If a subsequence $a_{\varphi(k)}$ tends to $+\infty$ along $\varphi(k) \to \infty$, then
$L_2(a) = +\infty$. -/
theorem limSupSeq_eq_top_of_subseq_atTop {a : SeqR} {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    (ha : Filter.Tendsto (a ∘ φ) Filter.atTop Filter.atTop) :
    limSupSeq a = ⊤ := by
  have hneg : Filter.Tendsto ((-a) ∘ φ) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp ha
  have hbot := limInfSeq_eq_bot_of_subseq_atBot hφ hneg
  rw [limInfSeq_neg, ← neg_inj, neg_neg, EReal.neg_bot] at hbot
  exact hbot

/-- Remark 2.5, first example: $a_n = n$ has $L_1(a) = L_2(a) = +\infty$. -/
theorem rema2_5_nat_limInf_limSup :
    limInfSeq (fun n : ℕ ↦ (n : ℝ)) = ⊤ ∧ limSupSeq (fun n : ℕ ↦ (n : ℝ)) = ⊤ :=
  limInf_limSup_eq_top_of_tendsto_atTop tendsto_natCast_atTop_atTop

/-- Remark 2.5, second example: $a_n = (-1)^n n$ has $L_1(a) = -\infty$ and $L_2(a) = +\infty$. -/
theorem rema2_5_alt_nat_limInf_limSup :
    limInfSeq (fun n : ℕ ↦ (-1 : ℝ) ^ n * (n : ℝ)) = ⊥ ∧
      limSupSeq (fun n : ℕ ↦ (-1 : ℝ) ^ n * (n : ℝ)) = ⊤ := by
  have htwo : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hodd : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  refine ⟨?_, ?_⟩
  · refine limInfSeq_eq_bot_of_subseq_atBot hodd ?_
    have hsub : ((fun n : ℕ ↦ (-1 : ℝ) ^ n * (n : ℝ)) ∘ fun k ↦ 2 * k + 1) =
        fun k ↦ -((2 * k + 1 : ℕ) : ℝ) := by
      ext k
      simp [pow_add, pow_mul]
    rw [hsub]
    exact Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hodd)
  · refine limSupSeq_eq_top_of_subseq_atTop htwo ?_
    have hsub : ((fun n : ℕ ↦ (-1 : ℝ) ^ n * (n : ℝ)) ∘ fun k ↦ 2 * k) =
        fun k ↦ ((2 * k : ℕ) : ℝ) := by
      ext k
      simp [pow_mul]
    rw [hsub]
    exact tendsto_natCast_atTop_atTop.comp htwo

/-- Evaluation of $\sin(n\pi / 2)$ by residue modulo $4$. -/
theorem sin_nat_mul_pi_div_two (n : ℕ) :
    Real.sin ((n : ℝ) * Real.pi / 2) =
      if n % 4 = 0 then 0
      else if n % 4 = 1 then 1
      else if n % 4 = 2 then 0
      else -1 := by
  have hdecomp : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hcast : ((n : ℝ) * Real.pi / 2) =
      ((n % 4 : ℕ) : ℝ) * (Real.pi / 2) + (n / 4 : ℕ) * (2 * Real.pi) := by
    conv_lhs => rw [hdecomp]
    push_cast
    ring
  rw [hcast, Real.sin_add_nat_mul_two_pi]
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · simp [h]
  · simp [h]
  · rw [h]
    have hpi : ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi := by norm_num; ring
    rw [hpi, Real.sin_pi]
    norm_num
  · rw [h]
    have hpi : ((3 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by norm_num; ring
    rw [hpi, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num

/-! ### Section 2.2: Linear-Algebraic Foundations -/

/-- Definition 2.7: $B \subseteq Seq(\mathbb{R})$ is a Hamel basis if it is linearly independent
over $\mathbb{R}$ and spans $Seq(\mathbb{R})$. -/
def IsHamelBasis (B : Set SeqR) : Prop :=
  LinearIndependent ℝ (Subtype.val : B → SeqR) ∧ Submodule.span ℝ B = ⊤

/-- Geometric sequences $(r^n)_{n \in \mathbb{N}}$ for distinct $r \in \mathbb{R}$ are linearly
independent over $\mathbb{R}$ (by nonsingularity of Vandermonde matrices). -/
theorem linearIndependent_geomSeq :
    LinearIndependent ℝ (fun r : ℝ ↦ (fun n : ℕ ↦ r ^ n)) := by
  rw [linearIndependent_iff']
  intro s g hg r hr
  let e : Fin s.card ≃ s := s.equivFin.symm
  let v : Fin s.card → ℝ := fun i ↦ (e i).1
  have hv_inj : Function.Injective v := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hdet : IsUnit (Matrix.vandermonde v).det :=
    Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj)
  have hvec : Matrix.vecMul (fun i ↦ g (e i)) (Matrix.vandermonde v) = 0 := by
    ext j
    have hj := congr_fun hg j.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    have hsum : ∑ i : Fin s.card, g (e i) * v i ^ j.1 = ∑ x ∈ s, g x * x ^ j.1 := by
      rw [← Finset.sum_coe_sort s (fun x ↦ g x * x ^ j.1)]
      exact Fintype.sum_equiv e (fun i ↦ g (e i) * v i ^ j.1) (fun x : s ↦ g x.1 * x.1 ^ j.1)
        (fun _ ↦ rfl)
    simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, v, hsum] using hj
  have hzero : (fun i ↦ g (e i)) = 0 := by
    calc
      (fun i ↦ g (e i)) = Matrix.vecMul (Matrix.vecMul (fun i ↦ g (e i)) (Matrix.vandermonde v))
          (Matrix.vandermonde v)⁻¹ := by
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  have h0 := congr_fun hzero (e.symm ⟨r, hr⟩)
  simpa using h0

/-- Remark 2.8: the Hamel dimension of $Seq(\mathbb{R})$ over $\mathbb{R}$ equals the cardinality
of the continuum $\mathfrak{c}$. -/
theorem hamel_dim_seqR : Module.rank ℝ SeqR = Cardinal.continuum := by
  have hmk : Cardinal.mk SeqR = Cardinal.continuum := by
    simp [SeqR, Cardinal.mk_real]
  have hle : Module.rank ℝ SeqR ≤ Cardinal.continuum := by
    rw [← hmk, Module.rank_def]
    exact ciSup_le' fun ⟨s, _⟩ ↦ Cardinal.mk_set_le s
  have hge : Cardinal.continuum ≤ Module.rank ℝ SeqR := by
    have hli := linearIndependent_geomSeq.comp (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ)
      Subtype.val_injective
    have hcard := hli.cardinal_le_rank
    rwa [Cardinal.mk_Ioo_real zero_lt_one] at hcard
  exact le_antisymm hle hge

/-- A sequence $(e_n)_{n \in \mathbb{N}}$ in a real normed space $E$ is a Schauder basis if every
$x \in E$ admits a unique scalar expansion $x = \sum_{n=0}^\infty \alpha_n e_n$. -/
def IsSchauderBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℕ → E) : Prop :=
  ∀ x : E, ∃! α : ℕ → ℝ,
    Filter.Tendsto (fun m ↦ ∑ n ∈ Finset.range m, α n • e n) Filter.atTop (nhds x)

/-- Remark 2.10: the $k$-th canonical unit sequence $e^{(k)}$ in $Seq(\mathbb{R})$. -/
noncomputable def stdBasisVec (k : ℕ) : SeqR :=
  Pi.single k 1

lemma stdBasisVec_apply (k n : ℕ) : stdBasisVec k n = if n = k then 1 else 0 := by
  simp [stdBasisVec, Pi.single_apply]

/-! ### Section 2.3: Special Sequences and Hadamard Product -/

/-- The Hadamard (pointwise) product $(a \odot c)_n = a_n c_n$ on $Seq(\mathbb{R})$. -/
def hadamardProd (a c : SeqR) : SeqR :=
  a * c

@[simp]
lemma hadamardProd_apply (a c : SeqR) (n : ℕ) : hadamardProd a c n = a n * c n := rfl

/-- Lemma 2.1: if a real sequence $a$ has infinitely many zeros, then
$-\infty \le L_1(a) \le 0 \le L_2(a) \le +\infty$, so $L_1(a)$ and $L_2(a)$ cannot both be
$+\infty$ nor both be $-\infty$. -/
theorem lem2_1_infinitely_many_zeros {a : SeqR} (hz : {n : ℕ | a n = 0}.Infinite) :
    (limInfSeq a ≤ 0 ∧ (0 : EReal) ≤ limSupSeq a) ∧
      ¬ (limInfSeq a = ⊤ ∧ limSupSeq a = ⊤) ∧
      ¬ (limInfSeq a = ⊥ ∧ limSupSeq a = ⊥) := by
  have hfreq : ∃ᶠ n in Filter.atTop, a n = 0 := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hkS, hkN⟩ := hz.exists_gt N
    exact ⟨k, le_of_lt hkN, hkS⟩
  have hle : limInfSeq a ≤ 0 :=
    limInfSeq_le_of_frequently_le (hfreq.mono fun _ h ↦ le_of_eq h)
  have hge : (0 : EReal) ≤ limSupSeq a :=
    le_limSupSeq_of_frequently_ge (hfreq.mono fun _ h ↦ le_of_eq h.symm)
  refine ⟨⟨hle, hge⟩, ?_, ?_⟩
  · rintro ⟨h1, _⟩
    rw [h1] at hle
    exact not_le_of_gt (EReal.coe_lt_top 0) hle
  · rintro ⟨_, h2⟩
    rw [h2] at hge
    exact not_le_of_gt (EReal.bot_lt_coe 0) hge

private noncomputable def enumSubseq (S : Set ℕ) (k : ℕ) : ℕ :=
  Nat.nth (· ∈ S) k

private lemma enumSubseq_mem {S : Set ℕ} (hs : S.Infinite) (k : ℕ) : enumSubseq S k ∈ S :=
  Nat.nth_mem_of_infinite hs k

private lemma enumSubseq_injective {S : Set ℕ} (hs : S.Infinite) :
    Function.Injective (enumSubseq S) :=
  Nat.nth_injective hs

private lemma enumSubseq_tendsto {S : Set ℕ} (hs : S.Infinite) :
    Filter.Tendsto (enumSubseq S) Filter.atTop Filter.atTop :=
  (Nat.nth_strictMono hs).tendsto_atTop

/-- Lemma 2.2: if $a \in Seq(\mathbb{R})$ is not eventually zero ($a_n \neq 0$ for infinitely many
$n$), there exist connectors $c \in Seq(\mathbb{R})$ realizing Hadamard products $a \odot c$ in
patterns (A), (B), (C), and (D). -/
theorem lem2_2_hadamard_patterns {a : SeqR} (hnz : {n : ℕ | a n ≠ 0}.Infinite) :
    (∃ c : SeqR, limInfSeq (hadamardProd a c) = ⊥ ∧
      ∃ r : ℝ, limSupSeq (hadamardProd a c) = (r : EReal)) ∧
    (∃ c : SeqR, ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧
      limInfSeq (hadamardProd a c) = (r₁ : EReal) ∧
      limSupSeq (hadamardProd a c) = (r₂ : EReal)) ∧
    (∃ c : SeqR, (∃ r : ℝ, limInfSeq (hadamardProd a c) = (r : EReal)) ∧
      limSupSeq (hadamardProd a c) = ⊤) ∧
    (∃ c : SeqR, limInfSeq (hadamardProd a c) = ⊥ ∧ limSupSeq (hadamardProd a c) = ⊤) := by
  classical
  let sEven : ℕ → ℕ := fun k ↦ enumSubseq {n : ℕ | a n ≠ 0} (2 * k)
  let sOdd : ℕ → ℕ := fun k ↦ enumSubseq {n : ℕ | a n ≠ 0} (2 * k + 1)
  have hsEven_inj : Function.Injective sEven :=
    (enumSubseq_injective hnz).comp (fun _ _ h ↦ by omega)
  have hsOdd_inj : Function.Injective sOdd :=
    (enumSubseq_injective hnz).comp (fun _ _ h ↦ by omega)
  have hsDisj : ∀ j k, sEven j ≠ sOdd k := by
    intro j k h
    have := enumSubseq_injective hnz h
    omega
  have htwo : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hodd : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hsEven_tendsto : Filter.Tendsto sEven Filter.atTop Filter.atTop :=
    (enumSubseq_tendsto hnz).comp htwo
  have hsOdd_tendsto : Filter.Tendsto sOdd Filter.atTop Filter.atTop :=
    (enumSubseq_tendsto hnz).comp hodd
  have haEven : ∀ k, a (sEven k) ≠ 0 := fun k ↦ enumSubseq_mem hnz (2 * k)
  have haOdd : ∀ k, a (sOdd k) ≠ 0 := fun k ↦ enumSubseq_mem hnz (2 * k + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Pattern (A): L₁ = -∞, L₂ = 0
    let c : SeqR := fun n ↦
      if h : ∃ k, sEven k = n then (-((Classical.choose h : ℕ) : ℝ)) / a n else 0
    refine ⟨c, ?_, 0, ?_⟩
    · refine limInfSeq_eq_bot_of_subseq_atBot hsEven_tendsto ?_
      have hsub : (hadamardProd a c ∘ sEven) = fun k : ℕ ↦ -(k : ℝ) := by
        ext k
        simp only [Function.comp_apply, hadamardProd_apply, c]
        split_ifs with hex
        · have hch : Classical.choose hex = k := hsEven_inj (Classical.choose_spec hex)
          rw [hch, mul_div_cancel₀ _ (haEven k)]
        · exact (hex ⟨k, rfl⟩).elim
      rw [hsub]
      exact Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    · refine le_antisymm ?_ ?_
      · refine limSupSeq_le_of_eventually_le (Filter.Eventually.of_forall fun n ↦ ?_)
        simp only [hadamardProd_apply, c]
        split_ifs with hex
        · have han : a n ≠ 0 := by obtain ⟨k, rfl⟩ := hex; exact haEven k
          rw [mul_div_cancel₀ _ han]
          linarith [Nat.cast_nonneg (α := ℝ) (Classical.choose hex)]
        · simp
      · refine le_limSupSeq_of_frequently_ge ?_
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
          (hsOdd_tendsto.eventually (Filter.eventually_ge_atTop N))
        refine ⟨sOdd K, hK K le_rfl, ?_⟩
        simp only [hadamardProd_apply, c]
        split_ifs with hex
        · obtain ⟨j, hj⟩ := hex
          exact (hsDisj j K hj).elim
        · simp
  · -- Pattern (B): L₁ = -1 < L₂ = 1
    let c : SeqR := fun n ↦
      if ∃ k, sEven k = n then 1 / a n
      else if ∃ k, sOdd k = n then -1 / a n
      else 0
    refine ⟨c, -1, 1, by norm_num, ?_, ?_⟩
    · refine le_antisymm ?_ ?_
      · refine limInfSeq_le_of_frequently_le ?_
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
          (hsOdd_tendsto.eventually (Filter.eventually_ge_atTop N))
        refine ⟨sOdd K, hK K le_rfl, ?_⟩
        simp only [hadamardProd_apply, c]
        split_ifs with hE hO
        · obtain ⟨j, hj⟩ := hE
          exact (hsDisj j K hj).elim
        · rw [mul_div_cancel₀ _ (haOdd K)]
        · exact (hO ⟨K, rfl⟩).elim
      · refine le_limInfSeq_of_eventually_ge (Filter.Eventually.of_forall fun n ↦ ?_)
        simp only [hadamardProd_apply, c]
        split_ifs with hE hO
        · obtain ⟨k, rfl⟩ := hE
          rw [mul_div_cancel₀ _ (haEven k)]
          norm_num
        · obtain ⟨k, rfl⟩ := hO
          rw [mul_div_cancel₀ _ (haOdd k)]
        · norm_num
    · refine le_antisymm ?_ ?_
      · refine limSupSeq_le_of_eventually_le (Filter.Eventually.of_forall fun n ↦ ?_)
        simp only [hadamardProd_apply, c]
        split_ifs with hE hO
        · obtain ⟨k, rfl⟩ := hE
          rw [mul_div_cancel₀ _ (haEven k)]
        · obtain ⟨k, rfl⟩ := hO
          rw [mul_div_cancel₀ _ (haOdd k)]
          norm_num
        · norm_num
      · refine le_limSupSeq_of_frequently_ge ?_
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
          (hsEven_tendsto.eventually (Filter.eventually_ge_atTop N))
        refine ⟨sEven K, hK K le_rfl, ?_⟩
        simp only [hadamardProd_apply, c]
        split_ifs with hE
        · rw [mul_div_cancel₀ _ (haEven K)]
        · exact (hE ⟨K, rfl⟩).elim
        · exact (hE ⟨K, rfl⟩).elim
  · -- Pattern (C): L₁ = 0, L₂ = +∞
    let c : SeqR := fun n ↦
      if h : ∃ k, sEven k = n then ((Classical.choose h : ℕ) : ℝ) / a n else 0
    refine ⟨c, ⟨0, ?_⟩, ?_⟩
    · refine le_antisymm ?_ ?_
      · refine limInfSeq_le_of_frequently_le ?_
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
          (hsOdd_tendsto.eventually (Filter.eventually_ge_atTop N))
        refine ⟨sOdd K, hK K le_rfl, ?_⟩
        simp only [hadamardProd_apply, c]
        split_ifs with hex
        · obtain ⟨j, hj⟩ := hex
          exact (hsDisj j K hj).elim
        · simp
      · refine le_limInfSeq_of_eventually_ge (Filter.Eventually.of_forall fun n ↦ ?_)
        simp only [hadamardProd_apply, c]
        split_ifs with hex
        · have han : a n ≠ 0 := by obtain ⟨k, rfl⟩ := hex; exact haEven k
          rw [mul_div_cancel₀ _ han]
          exact Nat.cast_nonneg _
        · simp
    · refine limSupSeq_eq_top_of_subseq_atTop hsEven_tendsto ?_
      have hsub : (hadamardProd a c ∘ sEven) = fun k : ℕ ↦ (k : ℝ) := by
        ext k
        simp only [Function.comp_apply, hadamardProd_apply, c]
        split_ifs with hex
        · have hch : Classical.choose hex = k := hsEven_inj (Classical.choose_spec hex)
          rw [hch, mul_div_cancel₀ _ (haEven k)]
        · exact (hex ⟨k, rfl⟩).elim
      rw [hsub]
      exact tendsto_natCast_atTop_atTop
  · -- Pattern (D): L₁ = -∞, L₂ = +∞
    let c : SeqR := fun n ↦
      if h : ∃ k, sEven k = n then ((Classical.choose h : ℕ) : ℝ) / a n
      else if h : ∃ k, sOdd k = n then (-((Classical.choose h : ℕ) : ℝ)) / a n
      else 0
    refine ⟨c, ?_, ?_⟩
    · refine limInfSeq_eq_bot_of_subseq_atBot hsOdd_tendsto ?_
      have hsub : (hadamardProd a c ∘ sOdd) = fun k : ℕ ↦ -(k : ℝ) := by
        ext k
        simp only [Function.comp_apply, hadamardProd_apply, c]
        split_ifs with hexE hexO
        · obtain ⟨j, hj⟩ := hexE
          exact (hsDisj j k hj).elim
        · have hch : Classical.choose hexO = k := hsOdd_inj (Classical.choose_spec hexO)
          rw [hch, mul_div_cancel₀ _ (haOdd k)]
        · exact (hexO ⟨k, rfl⟩).elim
      rw [hsub]
      exact Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    · refine limSupSeq_eq_top_of_subseq_atTop hsEven_tendsto ?_
      have hsub : (hadamardProd a c ∘ sEven) = fun k : ℕ ↦ (k : ℝ) := by
        ext k
        simp only [Function.comp_apply, hadamardProd_apply, c]
        split_ifs with hexE
        · have hch : Classical.choose hexE = k := hsEven_inj (Classical.choose_spec hexE)
          rw [hch, mul_div_cancel₀ _ (haEven k)]
        · exact (hexE ⟨k, rfl⟩).elim
        · exact (hexE ⟨k, rfl⟩).elim
      rw [hsub]
      exact tendsto_natCast_atTop_atTop

end Papers.arxiv_2511_21751
