module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Naik, Lorenz Biegler, Russell Bent,
   Robert Parker, "Variable aggregation for nonlinear optimization problems",
   arXiv:2502.13869 (v3), https://arxiv.org/abs/2502.13869. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.IndependentSet
public import Papers.arxiv_2502_13869.MaxAggregationProblem

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Karp Reduction from Independent Set and $\mathrm{NP}$-Completeness of Maximum Aggregation

Formalizes the polynomial-time Karp reduction from Independent Set and proves unconditional
$\mathrm{NP}$-completeness of both the Balanced Linear Tearing subproblem and the Maximum
Aggregation Set Problem from Sakshi Naik, Lorenz Biegler, Russell Bent, and Robert Parker,
*Variable aggregation for nonlinear optimization problems* (`arXiv:2502.13869v3`), proved under
standard Lean axioms.

Given an Independent Set instance `(⟨n, H⟩, k)` (`Computability.IndependentSetInstance`),
`Papers.«arxiv-2502.13869».independentSetToBalancedLinear` constructs a balanced purely-linear
tearing instance of dimension $n(n + 1)$ and target $(n + 1)k$ by blowing up each vertex
$v \in \{0, \dots, n - 1\}$ into a diagonal block of size $B = n + 1$ and inserting off-diagonal
linear incidence edges between blocks $u$ and $v$ whenever $H$ has an edge $\{u, v\}$. Soundness
follows by pigeonhole counting over the $n$ vertex blocks: any block containing no diagonal entry
of an ordered elimination witness contributes at most one variable, so any witness of length
$(n + 1)k$ yields at least $k$ pairwise non-adjacent blocks containing diagonal entries. Combining
this polynomial-time reduction with Karp's 3-SAT-to-Independent-Set reduction and the Cook--Levin
theorem establishes unconditional $\mathrm{NP}$-completeness of both
`Papers.«arxiv-2502.13869».balancedLinearTearingLanguage` and
`Papers.«arxiv-2502.13869».maxAggregationLanguage`.

## Main declarations

- **Block-blowup Karp reduction from Independent Set**:
  `Papers.«arxiv-2502.13869».independentSetToBalancedLinear`,
  `Papers.«arxiv-2502.13869».independentSetToBalancedLinear_def`,
  `Papers.«arxiv-2502.13869».independentSetToBalancedLinear_n`,
  `Papers.«arxiv-2502.13869».independentSetToBalancedLinear_target`,
  `Papers.«arxiv-2502.13869».independentSetToBalancedLinear_mem_iff`,
  `Papers.«arxiv-2502.13869».computableInPolyTime_independentSetToBalancedLinear`.
- **Unconditional $\mathrm{NP}$-hardness & $\mathrm{NP}$-completeness**:
  `Papers.«arxiv-2502.13869».polyTimeManyOneReducible_independentSet_balancedLinearTearing`,
  `Papers.«arxiv-2502.13869».polyTimeManyOneReducible_threeSAT_balancedLinearTearing`,
  `Papers.«arxiv-2502.13869».balancedLinearTearingLanguage_isNPHard`,
  `Papers.«arxiv-2502.13869».balancedLinearTearingLanguage_isNPComplete`,
  `Papers.«arxiv-2502.13869».polyTimeManyOneReducible_independentSet_maxAggregation`,
  `Papers.«arxiv-2502.13869».polyTimeManyOneReducible_threeSAT_maxAggregation`,
  `Papers.«arxiv-2502.13869».maxAggregationLanguage_isNPHard`,
  `Papers.«arxiv-2502.13869».maxAggregationLanguage_isNPComplete`.
- **$\mathrm{P} = \mathrm{NP}$ collapse criteria & concrete witness preservation**:
  `Papers.«arxiv-2502.13869».inP_balancedLinearTearingLanguage_iff_eq`,
  `Papers.«arxiv-2502.13869».inP_maxAggregationLanguage_iff_eq`,
  `Papers.«arxiv-2502.13869».independentSetToBalancedLinear_yesWitness_mem`,
  `Papers.«arxiv-2502.13869».independentSetToBalancedLinear_noWitness_not_mem`.

## Source correspondence

- `var-elim.tex` (`arXiv:2502.13869v3`), Section 3
  (`\label{sec:methods}`), Section 3.1, Theorem 1 (`\label{thm:np-complete}`, lines 534–569):
  - Karp reduction from Independent Set to balanced purely-linear perfect-matching tearing:
    `Papers.«arxiv-2502.13869».independentSetToBalancedLinear`,
    `Papers.«arxiv-2502.13869».independentSetToBalancedLinear_mem_iff`,
    `Papers.«arxiv-2502.13869».computableInPolyTime_independentSetToBalancedLinear`,
    `Papers.«arxiv-2502.13869».polyTimeManyOneReducible_independentSet_balancedLinearTearing`,
    `Papers.«arxiv-2502.13869».balancedLinearTearingLanguage_isNPComplete`.
  - Unconditional $\mathrm{NP}$-completeness of the Maximum Aggregation Set Problem (Theorem 1):
    `Papers.«arxiv-2502.13869».polyTimeManyOneReducible_independentSet_maxAggregation`,
    `Papers.«arxiv-2502.13869».polyTimeManyOneReducible_threeSAT_maxAggregation`,
    `Papers.«arxiv-2502.13869».maxAggregationLanguage_isNPHard`,
    `Papers.«arxiv-2502.13869».maxAggregationLanguage_isNPComplete`.

-/

public section

namespace Papers.arxiv_2502_13869

open Computability

/-! ### Section 1: Block-Blowup Karp Reduction from Independent Set -/

/-- Polynomial-time Karp reduction mapping an Independent Set instance `(⟨n, H⟩, k)` to a
`BalancedLinearTearingInstance` of dimension `n * (n + 1)` and target `(n + 1) * k`. Each vertex
`v : Fin n` is blown up into a diagonal block of size `B = n + 1`, with off-diagonal linear edges
joining every entry of block `u` to every entry of block `v` whenever `H.Adj u v`. -/
noncomputable def independentSetToBalancedLinear (I : IndependentSetInstance) :
    BalancedLinearTearingInstance :=
  let n := I.1.1
  let B := n + 1
  { n := n * B
    offDiag := fun c x ↦
      let _ := Classical.decRel I.1.2.Adj
      decide (I.1.2.Adj
        ⟨c.1 / B, (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr c.2⟩
        ⟨x.1 / B, (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr x.2⟩)
    target := B * I.2 }

lemma independentSetToBalancedLinear_def (I : IndependentSetInstance) :
    independentSetToBalancedLinear I =
      (let n := I.1.1
       let B := n + 1
       { n := n * B
         offDiag := fun c x ↦
           let _ := Classical.decRel I.1.2.Adj
           decide (I.1.2.Adj
             ⟨c.1 / B, (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr c.2⟩
             ⟨x.1 / B, (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr x.2⟩)
         target := B * I.2 }) := by rfl

@[simp, grind =]
lemma independentSetToBalancedLinear_n (I : IndependentSetInstance) :
    (independentSetToBalancedLinear I).n = I.1.1 * (I.1.1 + 1) := by rfl

@[simp, grind =]
lemma independentSetToBalancedLinear_target (I : IndependentSetInstance) :
    (independentSetToBalancedLinear I).target = (I.1.1 + 1) * I.2 := by rfl

private lemma independentSetToBalancedLinear_sound {I : IndependentSetInstance}
    (hJ : independentSetToBalancedLinear I ∈ balancedLinearTearingLanguage) :
    I ∈ independentSetLanguage := by
  rcases I with ⟨⟨n, H⟩, k⟩
  obtain ⟨xSeq, cSeq, hx, _, hdiag, htri⟩ :=
    (mem_balancedLinearTearingLanguage_iff_orderedWitness _).mp hJ
  dsimp only [independentSetToBalancedLinear] at xSeq cSeq hx hdiag htri
  have hBpos : 0 < n + 1 := Nat.succ_pos n
  classical
  let blk : Fin (n * (n + 1)) → Fin n :=
    fun z ↦ ⟨z.1 / (n + 1), (Nat.div_lt_iff_lt_mul hBpos).mpr z.2⟩
  have hEdge_iff : ∀ x c : Fin (n * (n + 1)),
      ({ n := n * (n + 1)
         offDiag := fun c' x' ↦
           let _ := Classical.decRel H.Adj; decide (H.Adj (blk c') (blk x'))
         target := (n + 1) * k } : BalancedLinearTearingInstance).hasEdge x c = true ↔
        c = x ∨ H.Adj (blk c) (blk x) := fun x c ↦ by
    simp
  have hdiag_or : ∀ t : Fin ((n + 1) * k),
      cSeq t = xSeq t ∨ H.Adj (blk (cSeq t)) (blk (xSeq t)) :=
    fun t ↦ (hEdge_iff (xSeq t) (cSeq t)).mp (hdiag t)
  have htri_not_adj : ∀ t₁ t₂ : Fin ((n + 1) * k), t₁ < t₂ →
      ¬ H.Adj (blk (cSeq t₁)) (blk (xSeq t₂)) := fun t₁ t₂ hlt hadj ↦ by
    have htr := (hEdge_iff (xSeq t₂) (cSeq t₁)).mpr (Or.inr hadj)
    exact Bool.noConfusion ((htri t₁ t₂ hlt).symm.trans htr)
  let sDiag : Finset (Fin n) :=
    Finset.univ.filter fun v ↦ ∃ t : Fin ((n + 1) * k), cSeq t = xSeq t ∧ blk (xSeq t) = v
  have hsDiag_indep : H.IsIndepSet (sDiag : Set (Fin n)) := by
    intro v₁ hv₁ v₂ hv₂ hne hadj
    simp only [Finset.mem_coe, sDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    obtain ⟨t₁, heq₁, hblk₁⟩ := hv₁
    obtain ⟨t₂, heq₂, hblk₂⟩ := hv₂
    have htne : t₁ ≠ t₂ := fun h ↦ hne (by rw [← hblk₁, ← hblk₂, h])
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact htri_not_adj t₁ t₂ hlt (by rw [heq₁, hblk₁, hblk₂]; exact hadj)
    · exact htne rfl
    · exact htri_not_adj t₂ t₁ hgt (by rw [heq₂, hblk₂, hblk₁]; exact hadj.symm)
  let fiber : Fin n → Finset (Fin ((n + 1) * k)) :=
    fun v ↦ Finset.univ.filter fun t ↦ blk (xSeq t) = v
  have hfiber_le_B : ∀ v : Fin n, (fiber v).card ≤ n + 1 := fun v ↦ by
    let rem : Fin ((n + 1) * k) → Fin (n + 1) :=
      fun t ↦ ⟨(xSeq t).1 % (n + 1), Nat.mod_lt _ hBpos⟩
    have hinj : Set.InjOn rem (fiber v) := fun t₁ ht₁ t₂ ht₂ hrem ↦ by
      simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      have hdiv : (xSeq t₁).1 / (n + 1) = (xSeq t₂).1 / (n + 1) :=
        (congrArg Fin.val ht₁).trans (congrArg Fin.val ht₂).symm
      have hmod : (xSeq t₁).1 % (n + 1) = (xSeq t₂).1 % (n + 1) := congrArg Fin.val hrem
      apply hx; apply Fin.ext
      rw [← Nat.div_add_mod (xSeq t₁).1 (n + 1), ← Nat.div_add_mod (xSeq t₂).1 (n + 1),
        hdiv, hmod]
    simpa using Finset.card_le_card_of_injOn rem (fun _ _ ↦ Finset.mem_univ _) hinj
  have hfiber_le_one : ∀ v : Fin n, v ∉ sDiag → (fiber v).card ≤ 1 := fun v hv_not ↦ by
    by_contra hgt1
    obtain ⟨t₁, ht₁, t₂, ht₂, htne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hgt1)
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    have hbad : ∀ a b : Fin ((n + 1) * k), a < b → blk (xSeq a) = v → blk (xSeq b) = v → False :=
      fun a b hab ha hb ↦ by
        rcases hdiag_or a with heq_a | hadj_a
        · exact hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨a, heq_a, ha⟩⟩)
        · rw [ha, ← hb] at hadj_a; exact htri_not_adj a b hab hadj_a
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact hbad t₁ t₂ hlt ht₁ ht₂
    · exact htne rfl
    · exact hbad t₂ t₁ hgt ht₂ ht₁
  have hsum_fibers : (∑ v : Fin n, (fiber v).card) = (n + 1) * k := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin ((n + 1) * k)))) (t := (Finset.univ : Finset (Fin n)))
      (f := fun t ↦ blk (xSeq t)) (fun _ _ ↦ Finset.mem_univ _)
    simpa [fiber] using h.symm
  have hsum_le : (n + 1) * k ≤ ∑ v ∈ (Finset.univ : Finset (Fin n)),
      (1 + (if v ∈ sDiag then n else 0)) := by
    rw [← hsum_fibers]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hv : v ∈ sDiag
    · simp only [hv, ↓reduceIte, Nat.add_comm 1 n]; exact hfiber_le_B v
    · simp only [hv, ↓reduceIte, add_zero]; exact hfiber_le_one v hv
  have hrhs_eq : (∑ v ∈ (Finset.univ : Finset (Fin n)), (1 + (if v ∈ sDiag then n else 0))) =
      n + sDiag.card * n := by
    rw [Finset.sum_add_distrib]; simp
  rw [hrhs_eq] at hsum_le
  have hk_le : k ≤ sDiag.card := by
    by_contra hnotle
    have hmul := Nat.mul_le_mul_right n (show sDiag.card + 1 ≤ k by omega)
    nlinarith
  exact (mem_independentSetLanguage_iff_exists_isIndepSet_le (⟨n, H⟩, k)).mpr
    ⟨sDiag, hsDiag_indep, hk_le⟩

private lemma independentSetToBalancedLinear_complete {I : IndependentSetInstance}
    (hI : I ∈ independentSetLanguage) :
    independentSetToBalancedLinear I ∈ balancedLinearTearingLanguage := by
  rcases I with ⟨⟨n, H⟩, k⟩
  obtain ⟨s, hs⟩ := mem_independentSetLanguage_iff.mp hI
  dsimp only at s hs
  rw [mem_balancedLinearTearingLanguage_iff_orderedWitness]
  dsimp only [independentSetToBalancedLinear]
  have hBpos : 0 < n + 1 := Nat.succ_pos n
  classical
  let eS : Fin k ≃ {v // v ∈ s} := (Finset.equivFinOfCardEq hs.card_eq).symm
  have hidx_lt : ∀ (j : Fin k) (r : Fin (n + 1)), (eS j).1.1 * (n + 1) + r.1 < n * (n + 1) :=
    fun j r ↦ by
      have hv1 := Nat.mul_le_mul_right (n + 1) (eS j).1.2
      rw [Nat.add_one_mul] at hv1; omega
  have hj_lt : ∀ t : Fin ((n + 1) * k), t.1 / (n + 1) < k :=
    fun t ↦ (Nat.div_lt_iff_lt_mul hBpos).mpr (Nat.mul_comm (n + 1) k ▸ t.2)
  let xSeq : Fin ((n + 1) * k) → Fin (n * (n + 1)) := fun t ↦
    ⟨(eS ⟨t.1 / (n + 1), hj_lt t⟩).1.1 * (n + 1) + t.1 % (n + 1),
     hidx_lt ⟨t.1 / (n + 1), hj_lt t⟩ ⟨t.1 % (n + 1), Nat.mod_lt t.1 hBpos⟩⟩
  have hxSeq_div : ∀ t : Fin ((n + 1) * k),
      (xSeq t).1 / (n + 1) = (eS ⟨t.1 / (n + 1), hj_lt t⟩).1.1 := fun t ↦ by
    dsimp only [xSeq]
    rw [mul_comm _ (n + 1), Nat.mul_add_div hBpos, Nat.div_eq_of_lt (Nat.mod_lt t.1 hBpos),
      add_zero]
  have hxSeq_mod : ∀ t : Fin ((n + 1) * k), (xSeq t).1 % (n + 1) = t.1 % (n + 1) := fun t ↦ by
    dsimp only [xSeq]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (Nat.mod_lt t.1 hBpos)]
  have hx_inj : Function.Injective xSeq := fun t₁ t₂ h ↦ by
    have hdiv := congrArg (· / (n + 1)) (congrArg Fin.val h)
    rw [hxSeq_div t₁, hxSeq_div t₂] at hdiv
    have ht_div : t₁.1 / (n + 1) = t₂.1 / (n + 1) :=
      congrArg Fin.val (eS.injective (Subtype.ext (Fin.ext hdiv)))
    have ht_mod : t₁.1 % (n + 1) = t₂.1 % (n + 1) := by
      have hm := congrArg (· % (n + 1)) (congrArg Fin.val h)
      rwa [hxSeq_mod t₁, hxSeq_mod t₂] at hm
    apply Fin.ext
    rw [← Nat.div_add_mod t₁.1 (n + 1), ← Nat.div_add_mod t₂.1 (n + 1), ht_div, ht_mod]
  refine ⟨xSeq, xSeq, hx_inj, hx_inj, fun t ↦ by simp, fun t₁ t₂ hlt ↦ ?_⟩
  have hne_x : xSeq t₁ ≠ xSeq t₂ := fun h ↦ ne_of_lt hlt (hx_inj h)
  simp only [BalancedLinearTearingInstance.hasEdge_apply, Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  refine ⟨hne_x, ?_⟩
  have hb1 : (⟨(xSeq t₁).1 / (n + 1), (Nat.div_lt_iff_lt_mul hBpos).mpr (xSeq t₁).2⟩ : Fin n) =
      (eS ⟨t₁.1 / (n + 1), hj_lt t₁⟩).1 := Fin.ext (hxSeq_div t₁)
  have hb2 : (⟨(xSeq t₂).1 / (n + 1), (Nat.div_lt_iff_lt_mul hBpos).mpr (xSeq t₂).2⟩ : Fin n) =
      (eS ⟨t₂.1 / (n + 1), hj_lt t₂⟩).1 := Fin.ext (hxSeq_div t₂)
  rw [hb1, hb2]
  by_cases hv : (eS ⟨t₁.1 / (n + 1), hj_lt t₁⟩).1 = (eS ⟨t₂.1 / (n + 1), hj_lt t₂⟩).1
  · rw [hv]; exact H.loopless.irrefl _
  · exact hs.isIndepSet (eS ⟨t₁.1 / (n + 1), hj_lt t₁⟩).2 (eS ⟨t₂.1 / (n + 1), hj_lt t₂⟩).2 hv

/-- Exact soundness and completeness of the block-blowup reduction:
`independentSetToBalancedLinear I ∈ balancedLinearTearingLanguage` if and only if
`I ∈ independentSetLanguage`. -/
theorem independentSetToBalancedLinear_mem_iff (I : IndependentSetInstance) :
    independentSetToBalancedLinear I ∈ balancedLinearTearingLanguage ↔
      I ∈ independentSetLanguage :=
  ⟨independentSetToBalancedLinear_sound, independentSetToBalancedLinear_complete⟩

/-! ### Section 2: Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness -/

section ReductionPolyTime

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma of_encode_eq_poly {α β β' αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {eb' : β' → List βΓ}
    {f : α → β} {f' : α → β'}
    (hf' : ComputableInPolyTime ea eb' f') (heq : ∀ x, eb (f x) = eb' (f' x)) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf' with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma encodeFinGraph_getD_adj (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

/-- `independentSetToBalancedLinear` is computable in polynomial time from `encodeIndependentSet`
to `encodeBalancedLinearTearing`. -/
theorem computableInPolyTime_independentSetToBalancedLinear :
    ComputableInPolyTime encodeIndependentSet encodeBalancedLinearTearing
      independentSetToBalancedLinear := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hgBits := computableInPolyTime_graph_independentSet.comp hbits0
  have hn := computableInPolyTime_numVertices_independentSet
  have hk := computableInPolyTime_target_independentSet
  have hB := padd hn (pconst 1)
  have hN := pmul hn hB
  have hT := pmul hB hk
  have hgBits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    (pfst.comp pfst).comp hgBits
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.1.1) := (pfst.comp pfst).comp hn
  have hB2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.1.1 + 1) := (pfst.comp pfst).comp hB
  have hc2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hx2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hEntry := pgetD hgBits2 (padd (pmul (pdiv hc2 hB2) hn2) (pdiv hx2 hB2))
  have hoffBits := hN.build_flatMap_bool ((pfst.comp hN).build_bool_list hEntry)
  refine of_encode_eq_poly (hN.prodMk (hoffBits.prodMk hT)) fun I ↦ ?_
  rw [encodeBalancedLinearTearing_def, independentSetToBalancedLinear_n,
    independentSetToBalancedLinear_target]
  congr 1; congr 1; congr 1
  rw [balancedTearingOffDiagBits_def]
  dsimp only [independentSetToBalancedLinear]
  refine flatMap_finRange_eq_range (I.1.1 * (I.1.1 + 1)) _ _ fun c ↦
    map_finRange_eq_range (I.1.1 * (I.1.1 + 1)) _ _ fun x ↦ ?_
  have hc_lt : c.1 / (I.1.1 + 1) < I.1.1 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos I.1.1)).mpr c.2
  have hx_lt : x.1 / (I.1.1 + 1) < I.1.1 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos I.1.1)).mpr x.2
  exact (encodeFinGraph_getD_adj I.1 ⟨c.1 / (I.1.1 + 1), hc_lt⟩
    ⟨x.1 / (I.1.1 + 1), hx_lt⟩).symm

end ReductionPolyTime

/-- Polynomial-time many-one (Karp) reduction from `independentSetLanguage` to
`balancedLinearTearingLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_balancedLinearTearing :
    PolyTimeManyOneReducible encodeIndependentSet encodeBalancedLinearTearing
      independentSetLanguage balancedLinearTearingLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToBalancedLinear, computableInPolyTime_independentSetToBalancedLinear,
      fun I ↦ (independentSetToBalancedLinear_mem_iff I).symm⟩

/-- Polynomial-time many-one (Karp) reduction from `threeSATLanguage` to
`balancedLinearTearingLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_balancedLinearTearing :
    PolyTimeManyOneReducible encodeThreeSAT encodeBalancedLinearTearing
      threeSATLanguage balancedLinearTearingLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_balancedLinearTearing

/-- `balancedLinearTearingLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeBalancedLinearTearing`. -/
theorem balancedLinearTearingLanguage_isNPHard :
    IsNPHard encodeBalancedLinearTearing balancedLinearTearingLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_balancedLinearTearing

/-- Unconditional $\mathrm{NP}$-completeness of the Balanced Linear Tearing subproblem under
`encodeBalancedLinearTearing`. -/
theorem balancedLinearTearingLanguage_isNPComplete :
    IsNPComplete encodeBalancedLinearTearing balancedLinearTearingLanguage :=
  IsNPComplete.of_threeSAT_reducible balancedLinearTearingLanguage_inNP
    polyTimeManyOneReducible_threeSAT_balancedLinearTearing

/-- Polynomial-time many-one (Karp) reduction from `independentSetLanguage` to
`maxAggregationLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_maxAggregation :
    PolyTimeManyOneReducible encodeIndependentSet encodeMaxAggregation
      independentSetLanguage maxAggregationLanguage :=
  polyTimeManyOneReducible_independentSet_balancedLinearTearing.trans
    polyTimeManyOneReducible_balancedLinearTearing_maxAggregation

/-- Polynomial-time many-one (Karp) reduction from `threeSATLanguage` to
`maxAggregationLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_maxAggregation :
    PolyTimeManyOneReducible encodeThreeSAT encodeMaxAggregation
      threeSATLanguage maxAggregationLanguage :=
  polyTimeManyOneReducible_threeSAT_balancedLinearTearing.trans
    polyTimeManyOneReducible_balancedLinearTearing_maxAggregation

/-- `maxAggregationLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeMaxAggregation`. -/
theorem maxAggregationLanguage_isNPHard :
    IsNPHard encodeMaxAggregation maxAggregationLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_maxAggregation

/-- Unconditional $\mathrm{NP}$-completeness of the Maximum Aggregation Set Problem:
`maxAggregationLanguage` is $\mathrm{NP}$-complete under `encodeMaxAggregation`. -/
theorem maxAggregationLanguage_isNPComplete :
    IsNPComplete encodeMaxAggregation maxAggregationLanguage :=
  IsNPComplete.of_threeSAT_reducible maxAggregationLanguage_inNP
    polyTimeManyOneReducible_threeSAT_maxAggregation

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for the Balanced Linear Tearing subproblem:
`balancedLinearTearingLanguage` belongs to `InP encodeBalancedLinearTearing` if and only if
`InP encodeBalancedLinearTearing` and `InNP encodeBalancedLinearTearing` coincide on all subsets
of `BalancedLinearTearingInstance`. -/
theorem inP_balancedLinearTearingLanguage_iff_eq :
    InP encodeBalancedLinearTearing balancedLinearTearingLanguage ↔
      {S : Set BalancedLinearTearingInstance | InP encodeBalancedLinearTearing S} =
        {S : Set BalancedLinearTearingInstance | InNP encodeBalancedLinearTearing S} :=
  balancedLinearTearingLanguage_isNPComplete.inP_iff_eq

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for the Maximum Aggregation Set Problem:
`maxAggregationLanguage` belongs to `InP encodeMaxAggregation` if and only if
`InP encodeMaxAggregation` and `InNP encodeMaxAggregation` coincide on all subsets of
`MaxAggregationInstance`. -/
theorem inP_maxAggregationLanguage_iff_eq :
    InP encodeMaxAggregation maxAggregationLanguage ↔
      {S : Set MaxAggregationInstance | InP encodeMaxAggregation S} =
        {S : Set MaxAggregationInstance | InNP encodeMaxAggregation S} :=
  maxAggregationLanguage_isNPComplete.inP_iff_eq

/-- Concrete positive witness preservation under `independentSetToBalancedLinear`:
`independentSetToBalancedLinear yesWitnessIndependentSet` belongs to
`balancedLinearTearingLanguage`. -/
theorem independentSetToBalancedLinear_yesWitness_mem :
    independentSetToBalancedLinear yesWitnessIndependentSet ∈ balancedLinearTearingLanguage :=
  (independentSetToBalancedLinear_mem_iff yesWitnessIndependentSet).mpr
    yesWitnessIndependentSet_mem

/-- Concrete negative witness preservation under `independentSetToBalancedLinear`:
`independentSetToBalancedLinear noWitnessIndependentSet` does not belong to
`balancedLinearTearingLanguage`. -/
theorem independentSetToBalancedLinear_noWitness_not_mem :
    independentSetToBalancedLinear noWitnessIndependentSet ∉ balancedLinearTearingLanguage :=
  fun h ↦ noWitnessIndependentSet_not_mem
    ((independentSetToBalancedLinear_mem_iff noWitnessIndependentSet).mp h)

end Papers.arxiv_2502_13869
