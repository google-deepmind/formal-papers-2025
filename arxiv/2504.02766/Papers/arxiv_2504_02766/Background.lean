module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujun Huang, Marius Furter, Gioele Zardini,
   "On Composable and Parametric Uncertainty in Systems Co-Design", arXiv:2504.02766 (v2),
   https://arxiv.org/abs/2504.02766. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.UpperLower.DesignProblem
public import Mathlib.Order.UpperLower.Closure

/-!
# Monotone Co-Design Theory and Interval Uncertainty (`arXiv:2504.02766v2`, Section 2)

This module formalizes Section 2 (`chapters/dp_background.tex`) of
*On Composable and Parametric Uncertainty in Systems Co-Design* (`arXiv:2504.02766v2`):
- **Order-theoretic preliminaries**: opposite posets (`OrderDual`),
  product posets (`Prod`), upper closures (`upperClosure`), upper sets (`UpperSet`) ordered by
  reverse inclusion (`U ≤ U' ↔ (U' : Set P) ⊆ U`), and closure of monotone maps under
  composition and Cartesian products.
- **Monotone design problems**: canonical realization on
  `Order.DesignProblem F R`, inclusion ordering opposite to `UpperSet (Fᵒᵈ × R)`, composition
  operations (`series`, `parallel`, `trace`, binary `⊔`/`⊓`, and indexed `⨆`/`⨅` from
  Definition 10), `Order.MDPI`, and feasibility
  queries `minResources` / `maxFunctionalities`.
- **Interval uncertainty**: interval design problems
  `Order.IntervalDP F R`, lifted operations, deterministic
  embedding `Order.IntervalDP.ofDP`, and post-observation interval union interpretation.

## Main declarations

- `Papers.arxiv_2504_02766.upperClosure_eq_self_iff_isUpperSet`,
  `Papers.arxiv_2504_02766.upperSet_le_iff_superset`,
  `Papers.arxiv_2504_02766.dp_feasibility_monotone`,
  `Papers.arxiv_2504_02766.dp_order_iff_subset`,
  `Papers.arxiv_2504_02766.dp_series_mem_iff`,
  `Papers.arxiv_2504_02766.dp_parallel_mem_iff`,
  `Papers.arxiv_2504_02766.dp_trace_mem_iff`,
  `Papers.arxiv_2504_02766.dp_iSup_mem_iff`,
  `Papers.arxiv_2504_02766.dp_iInf_mem_iff`,
  `Papers.arxiv_2504_02766.mdpi_toDP_mem_iff`,
  `Papers.arxiv_2504_02766.fixFuncMinRes_monotone`,
  `Papers.arxiv_2504_02766.fixResMaxFunc_antitone`,
  `Papers.arxiv_2504_02766.interval_lifted_ops_sound`,
  `Papers.arxiv_2504_02766.interval_ofDP_commutes`,
  `Papers.arxiv_2504_02766.interval_union_post_choice_iff`.

## Source correspondence

Compiled source `chapters/dp_background.tex` (`arXiv:2504.02766v2`):
- Section 2.1: `opposite_poset_le_iff`, `product_poset_le_iff`,
  `mem_upperClosure_iff`, `upperClosure_eq_self_iff_isUpperSet`, `upperSet_le_iff_superset`,
  `monotone_comp_preserved`, `monotone_prod_preserved`.
- Section 2.2: `dp_feasibility_monotone`, `dp_order_iff_subset`,
  `dp_order_dual_upperSet`, `dp_series_mem_iff`, `dp_parallel_mem_iff`, `dp_trace_mem_iff`,
  `dp_union_mem_iff`, `dp_inter_mem_iff`, `dp_iSup_mem_iff`, `dp_iInf_mem_iff`,
  `mdpi_toDP_mem_iff`, `fixFuncMinRes_monotone`, `fixResMaxFunc_antitone`.
- Section 2.3:
  `interval_lifted_ops_sound`, `interval_ofDP_injective`, `interval_ofDP_commutes`,
  `interval_union_post_choice_iff`.
-/

public section

namespace Papers.arxiv_2504_02766

open Order OrderDual Set

section OrderPreliminaries

/-- Opposite poset order characterization (`dp_background.tex:42-48`):
`x ≤ y` in `Pᵒᵈ` if and only if `ofDual y ≤ ofDual x` in `P`. -/
theorem opposite_poset_le_iff {P : Type*} [PartialOrder P] (x y : Pᵒᵈ) :
    x ≤ y ↔ ofDual y ≤ ofDual x :=
  Iff.rfl

/-- Product poset order characterization (`dp_background.tex:50-55`):
`(x₁, y₁) ≤ (x₂, y₂)` in `P × Q` if and only if `x₁ ≤ x₂ ∧ y₁ ≤ y₂`. -/
theorem product_poset_le_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (x₁ x₂ : P) (y₁ y₂ : Q) :
    (x₁, y₁) ≤ (x₂, y₂) ↔ x₁ ≤ x₂ ∧ y₁ ≤ y₂ :=
  Prod.mk_le_mk

/-- Upper closure membership characterization (Definition 4,
`dp_background.tex:57-62`). -/
theorem mem_upperClosure_iff {P : Type*} [PartialOrder P] (s : Set P) (x : P) :
    x ∈ (upperClosure s : Set P) ↔ ∃ y ∈ s, y ≤ x :=
  mem_upperClosure

/-- A subset `s` of a poset `P` is an upper set if and only if it equals its own upper closure
`\uparrow s = s` (Definition 5, `dp_background.tex:64-66`). -/
theorem upperClosure_eq_self_iff_isUpperSet {P : Type*} [PartialOrder P] (s : Set P) :
    (upperClosure s : Set P) = s ↔ IsUpperSet s :=
  upperClosure_eq

/-- Reverse-inclusion ordering on `UpperSet P` (Definition 5,
`dp_background.tex:67`): `U ≤ U' ↔ (U' : Set P) ⊆ U`. -/
theorem upperSet_le_iff_superset {P : Type*} [PartialOrder P] (U U' : UpperSet P) :
    U ≤ U' ↔ (U' : Set P) ⊆ U :=
  Iff.rfl

/-- Composition of monotone maps is monotone (`dp_background.tex:75-77`). -/
theorem monotone_comp_preserved {P Q R : Type*} [PartialOrder P] [PartialOrder Q]
    [PartialOrder R] {f : P → Q} {g : Q → R} (hf : Monotone f) (hg : Monotone g) :
    Monotone (g ∘ f) :=
  hg.comp hf

/-- Product of monotone maps is monotone (`dp_background.tex:75-77`). -/
theorem monotone_prod_preserved {P Q P' Q' : Type*} [PartialOrder P] [PartialOrder Q]
    [PartialOrder P'] [PartialOrder Q'] {f : P → Q} {g : P' → Q'}
    (hf : Monotone f) (hg : Monotone g) :
    Monotone (Prod.map f g) :=
  hf.prodMap hg

end OrderPreliminaries

section MonotoneCoDesign

variable {F R P Q P₁ Q₁ P₂ Q₂ : Type*}
  [PartialOrder F] [PartialOrder R]
  [PartialOrder P] [PartialOrder Q]
  [PartialOrder P₁] [PartialOrder Q₁] [PartialOrder P₂] [PartialOrder Q₂]

/-- Feasibility monotonicity for a design problem (`dp_background.tex:108-119`): if `(f₁, r₁)` is
feasible in `dp`, `f₂ ≤ f₁`, and `r₁ ≤ r₂`, then `(f₂, r₂)` is feasible in `dp`. -/
theorem dp_feasibility_monotone (dp : DesignProblem F R) {f₁ f₂ : F} {r₁ r₂ : R}
    (hf : f₂ ≤ f₁) (hr : r₁ ≤ r₂) (h : (f₁, r₁) ∈ dp) : (f₂, r₂) ∈ dp :=
  dp.monotone_mem hf hr h

/-- Ordering on `DesignProblem F R` is subset inclusion (`dp_background.tex:112`). -/
theorem dp_order_iff_subset (dp₁ dp₂ : DesignProblem F R) :
    dp₁ ≤ dp₂ ↔ (dp₁ : Set (F × R)) ⊆ dp₂ :=
  DesignProblem.le_def

/-- The order on `DesignProblem F R` is opposite to the reverse-inclusion order on
`UpperSet (Fᵒᵈ × R)` (`dp_background.tex:113`), realized via
`DesignProblem.orderIsoUpperSetDual`. -/
theorem dp_order_dual_upperSet (dp₁ dp₂ : DesignProblem F R) :
    dp₁ ≤ dp₂ ↔
      (ofDual (DesignProblem.orderIsoUpperSetDual F R dp₁) : UpperSet (Fᵒᵈ × R)) ≥
        ofDual (DesignProblem.orderIsoUpperSetDual F R dp₂) :=
  (DesignProblem.orderIsoUpperSetDual F R).le_iff_le.symm

/-- Series composition feasibility characterization (Definition 10,
`dp_background.tex:157-162`). -/
theorem dp_series_mem_iff (dp₁ : DesignProblem P Q) (dp₂ : DesignProblem Q R) (p : P) (r : R) :
    (p, r) ∈ dp₁.series dp₂ ↔ ∃ q : Q, (p, q) ∈ dp₁ ∧ (q, r) ∈ dp₂ :=
  DesignProblem.mem_series

/-- Parallel composition feasibility characterization (Definition 10,
`dp_background.tex:164-169`). -/
theorem dp_parallel_mem_iff (dp₁ : DesignProblem P₁ Q₁) (dp₂ : DesignProblem P₂ Q₂)
    (p₁ : P₁) (p₂ : P₂) (q₁ : Q₁) (q₂ : Q₂) :
    ((p₁, p₂), (q₁, q₂)) ∈ dp₁.parallel dp₂ ↔ (p₁, q₁) ∈ dp₁ ∧ (p₂, q₂) ∈ dp₂ :=
  DesignProblem.mem_parallel

/-- Feedback/trace feasibility characterization (Definition 10,
`dp_background.tex:171-175`). -/
theorem dp_trace_mem_iff (dp : DesignProblem (P × R) (Q × R)) (p : P) (q : Q) :
    (p, q) ∈ dp.trace ↔ ∃ r : R, ((p, r), (q, r)) ∈ dp :=
  DesignProblem.mem_trace

/-- Binary union feasibility characterization (Definition 10,
`dp_background.tex:177-182`). -/
theorem dp_union_mem_iff (dp₁ dp₂ : DesignProblem F R) (f : F) (r : R) :
    (f, r) ∈ dp₁ ⊔ dp₂ ↔ (f, r) ∈ dp₁ ∨ (f, r) ∈ dp₂ :=
  DesignProblem.mem_sup

/-- Binary intersection feasibility characterization (Definition 10,
`dp_background.tex:184-189`). -/
theorem dp_inter_mem_iff (dp₁ dp₂ : DesignProblem F R) (f : F) (r : R) :
    (f, r) ∈ dp₁ ⊓ dp₂ ↔ (f, r) ∈ dp₁ ∧ (f, r) ∈ dp₂ :=
  DesignProblem.mem_inf

/-- Indexed union feasibility characterization (Definition 10,
`dp_background.tex:190`). -/
theorem dp_iSup_mem_iff {ι : Type*} (dp : ι → DesignProblem F R) (f : F) (r : R) :
    (f, r) ∈ (⨆ i : ι, dp i) ↔ ∃ i : ι, (f, r) ∈ dp i :=
  DesignProblem.mem_iSup

/-- Indexed intersection feasibility characterization (Definition 10,
`dp_background.tex:190`). -/
theorem dp_iInf_mem_iff {ι : Type*} (dp : ι → DesignProblem F R) (f : F) (r : R) :
    (f, r) ∈ (⨅ i : ι, dp i) ↔ ∀ i : ι, (f, r) ∈ dp i :=
  DesignProblem.mem_iInf

/-- Feasibility characterization for a monotone design problem with implementations
(Definition 11, `dp_background.tex:202-209`). -/
theorem mdpi_toDP_mem_iff {I : Type*} (m : MDPI I F R) (f : F) (r : R) :
    (f, r) ∈ m.toDesignProblem ↔ ∃ i : I, f ≤ m.prov i ∧ m.reqs i ≤ r :=
  m.mem_toDesignProblem_iff

/-- Query 1 (Definition 12, `dp_background.tex:220`): fixing functionalities `f` and
returning feasible resources yields a monotone map `F → UpperSet R`. -/
theorem fixFuncMinRes_monotone (dp : DesignProblem F R) :
    Monotone (fun f : F ↦ dp.minResources f) :=
  dp.minResources.monotone

/-- Repaired Query 2 (Definition 12, `dp_background.tex:221`): fixing resources `r`
and returning feasible functionalities yields an antitone map `R → UpperSet Fᵒᵈ` under the
reverse-inclusion order on `UpperSet Fᵒᵈ` (equivalently monotone into `(UpperSet Fᵒᵈ)ᵒᵈ`). -/
theorem fixResMaxFunc_antitone (dp : DesignProblem F R) :
    Antitone (fun r : R ↦ ofDual (dp.maxFunctionalities r)) :=
  dp.maxFunctionalities_antitone

end MonotoneCoDesign

section IntervalUncertainty

variable {F R P Q P₁ Q₁ P₂ Q₂ : Type*}
  [PartialOrder F] [PartialOrder R]
  [PartialOrder P] [PartialOrder Q]
  [PartialOrder P₁] [PartialOrder Q₁] [PartialOrder P₂] [PartialOrder Q₂]

/-- Interval bounds and soundness of the five lifted composition operations on `IntervalDP`
(Lemma 1, `dp_background.tex:247-256`). -/
theorem interval_lifted_ops_sound
    (a : IntervalDP P Q) (b : IntervalDP Q R)
    (c : IntervalDP P₁ Q₁) (d : IntervalDP P₂ Q₂)
    (e : IntervalDP (P × R) (Q × R))
    (u v : IntervalDP F R) :
    (IntervalDP.series a b).fst ≤ (IntervalDP.series a b).snd ∧
      (IntervalDP.parallel c d).fst ≤ (IntervalDP.parallel c d).snd ∧
      (IntervalDP.trace e).fst ≤ (IntervalDP.trace e).snd ∧
      (IntervalDP.union u v).fst ≤ (IntervalDP.union u v).snd ∧
      (IntervalDP.inter u v).fst ≤ (IntervalDP.inter u v).snd :=
  ⟨(IntervalDP.series a b).fst_le_snd,
   (IntervalDP.parallel c d).fst_le_snd,
   (IntervalDP.trace e).fst_le_snd,
   (IntervalDP.union u v).fst_le_snd,
   (IntervalDP.inter u v).fst_le_snd⟩

/-- The deterministic embedding `DesignProblem F R ↪ IntervalDP F R` sending `dp ↦ [dp, dp]` is
injective (Lemma 1, `dp_background.tex:255`). -/
theorem interval_ofDP_injective : Function.Injective (IntervalDP.ofDP F R) :=
  (IntervalDP.ofDP F R).injective

/-- The embedding `dp ↦ [dp, dp]` commutes with series, parallel, trace, union, and intersection
(Lemma 1, `dp_background.tex:247-256`). -/
theorem interval_ofDP_commutes
    (a : DesignProblem P Q) (b : DesignProblem Q R)
    (c : DesignProblem P₁ Q₁) (d : DesignProblem P₂ Q₂)
    (e : DesignProblem (P × R) (Q × R))
    (u v : DesignProblem F R) :
    IntervalDP.ofDP P R (a.series b) =
        IntervalDP.series (IntervalDP.ofDP P Q a) (IntervalDP.ofDP Q R b) ∧
      IntervalDP.ofDP (P₁ × P₂) (Q₁ × Q₂) (c.parallel d) =
        IntervalDP.parallel (IntervalDP.ofDP P₁ Q₁ c) (IntervalDP.ofDP P₂ Q₂ d) ∧
      IntervalDP.ofDP P Q e.trace =
        IntervalDP.trace (IntervalDP.ofDP (P × R) (Q × R) e) ∧
      IntervalDP.ofDP F R (u ⊔ v) =
        IntervalDP.union (IntervalDP.ofDP F R u) (IntervalDP.ofDP F R v) ∧
      IntervalDP.ofDP F R (u ⊓ v) =
        IntervalDP.inter (IntervalDP.ofDP F R u) (IntervalDP.ofDP F R v) :=
  ⟨IntervalDP.ofDP_series a b,
   IntervalDP.ofDP_parallel c d,
   IntervalDP.ofDP_trace e,
   IntervalDP.ofDP_union u v,
   IntervalDP.ofDP_inter u v⟩

/-- Post-observation interpretation of interval union (`dp_background.tex:260`,
`uncertain_dp.tex:278-293`): a pair `(f, r)` is feasible in the pessimistic (respectively
optimistic) bound of `IntervalDP.union a b` if and only if it is feasible in at least one
pessimistic (respectively optimistic) realization. -/
theorem interval_union_post_choice_iff (a b : IntervalDP F R) (f : F) (r : R) :
    ((f, r) ∈ (IntervalDP.union a b).fst ↔ (f, r) ∈ a.fst ∨ (f, r) ∈ b.fst) ∧
      ((f, r) ∈ (IntervalDP.union a b).snd ↔ (f, r) ∈ a.snd ∨ (f, r) ∈ b.snd) := by
  simp [IntervalDP.fst_union, IntervalDP.snd_union]

end IntervalUncertainty

end Papers.arxiv_2504_02766

end
