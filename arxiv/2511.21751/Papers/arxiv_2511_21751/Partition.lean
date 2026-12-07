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

public import Papers.arxiv_2511_21751.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seven-Block Asymptotic Partition of `Seq(ℝ)`

Formalizes Definition 3.1, Theorem 3.2, and Table 1 of Section 3.1 of Mohsen Soltanifar,
*A Classification of Elements of Sequence Space $Seq(\mathbb{R})$*, `arXiv:2511.21751v2`.

## Main declarations

- `Papers.arxiv_2511_21751.AsympRel`, `Papers.arxiv_2511_21751.asympRel_equivalence`,
  `Papers.arxiv_2511_21751.asympSetoid`: asymptotic equivalence relation
  $a \mathcal{R}_{\mathrm{asymp}} b$ defined by equality of $(L_1, L_2)$.
- `Papers.arxiv_2511_21751.Block`, `Papers.arxiv_2511_21751.blockSet`,
  `Papers.arxiv_2511_21751.classify`: the seven macroscale blocks $A, B, C, D, E, F, G$
  partitioning `SeqR`.
- `Papers.arxiv_2511_21751.repA`, `Papers.arxiv_2511_21751.repB`,
  `Papers.arxiv_2511_21751.repC`, `Papers.arxiv_2511_21751.repD`,
  `Papers.arxiv_2511_21751.repE`, `Papers.arxiv_2511_21751.repF`,
  `Papers.arxiv_2511_21751.repG`, `Papers.arxiv_2511_21751.blockRep`: explicit closed-form
  representatives from Table 1.
- `Papers.arxiv_2511_21751.thm3_2_pairwise_disjoint`,
  `Papers.arxiv_2511_21751.thm3_2_iUnion_eq_univ`,
  `Papers.arxiv_2511_21751.thm3_2_card_eq_continuum`: finite partition of `SeqR` into seven
  disjoint blocks, each of cardinality $\mathfrak{c}$.

## Source correspondence

- `\label{Def3.1}` (`preprintarticle.tex:355`): `AsympRel`, `asympRel_equivalence`, `asympSetoid`
- `\label{thm3.2}`, `\label{tab1}` (`preprintarticle.tex:361-394`): `Block`, `blockSet`,
  `classify`, `blockRep`, `thm3_2_*`

## Formalization Notes

None for Definition 3.1, Theorem 3.2, or Table 1.
-/

@[expose] public section

namespace Papers.arxiv_2511_21751

open Filter Topology Cardinal

/-! ### Definition 3.1: Asymptotic Equivalence -/

/-- Definition 3.1: sequences $a, b \in Seq(\mathbb{R})$ are asymptotically equivalent
($a \mathcal{R}_{\mathrm{asymp}} b$) when $L_1(a) = L_1(b)$ and $L_2(a) = L_2(b)$. -/
def AsympRel (a b : SeqR) : Prop :=
  limInfSeq a = limInfSeq b ∧ limSupSeq a = limSupSeq b

/-- Asymptotic equivalence $\mathcal{R}_{\mathrm{asymp}}$ is an equivalence relation on
$Seq(\mathbb{R})$. -/
theorem asympRel_equivalence : Equivalence AsympRel where
  refl _ := ⟨rfl, rfl⟩
  symm h := ⟨h.1.symm, h.2.symm⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- The `Setoid` on `SeqR` induced by `AsympRel`. -/
def asympSetoid : Setoid SeqR where
  r := AsympRel
  iseqv := asympRel_equivalence

/-! ### Table 1 & Theorem 3.2: Seven Macroscale Blocks -/

/-- The seven asymptotic limit-profile block labels $A, B, C, D, E, F, G$ of $Seq(\mathbb{R})$. -/
inductive Block : Type
  | A | B | C | D | E | F | G
  deriving DecidableEq, Repr

/-- Equivalence between `Block` and `Fin 7`. -/
def blockEquivFin : Block ≃ Fin 7 where
  toFun
    | .A => 0
    | .B => 1
    | .C => 2
    | .D => 3
    | .E => 4
    | .F => 5
    | .G => 6
  invFun i :=
    match i.1 with
    | 0 => .A
    | 1 => .B
    | 2 => .C
    | 3 => .D
    | 4 => .E
    | 5 => .F
    | _ => .G
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Block := Fintype.ofEquiv (Fin 7) blockEquivFin.symm

/-- The subset of $Seq(\mathbb{R})$ belonging to block $X \in \{A, B, C, D, E, F, G\}$
(Table 1). -/
noncomputable def blockSet : Block → Set SeqR
  | .A => {a | limInfSeq a = ⊥ ∧ ∃ r : ℝ, limSupSeq a = (r : EReal)}
  | .B => {a | ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ limInfSeq a = (r₁ : EReal) ∧ limSupSeq a = (r₂ : EReal)}
  | .C => {a | (∃ r : ℝ, limInfSeq a = (r : EReal)) ∧ limSupSeq a = ⊤}
  | .D => {a | limInfSeq a = ⊥ ∧ limSupSeq a = ⊤}
  | .E => {a | limInfSeq a = ⊥ ∧ limSupSeq a = ⊥}
  | .F => {a | limInfSeq a = ⊤ ∧ limSupSeq a = ⊤}
  | .G => {a | ∃ r : ℝ, limInfSeq a = (r : EReal) ∧ limSupSeq a = (r : EReal)}

/-- Map an extended-real pair $(L_1, L_2)$ to its block label. -/
noncomputable def blockOfProfile (p : EReal × EReal) : Block :=
  if p.1 = ⊥ then
    if p.2 = ⊥ then .E
    else if p.2 = ⊤ then .D
    else .A
  else if p.1 = ⊤ then
    .F
  else if p.2 = ⊤ then
    .C
  else if p.1 = p.2 then
    .G
  else
    .B

/-- Classification map assigning each sequence $a \in Seq(\mathbb{R})$ to its unique block. -/
noncomputable def classify (a : SeqR) : Block :=
  blockOfProfile (limInfSeq a, limSupSeq a)

/-- An extended real number distinct from $\bot$ and $\top$ is a finite real number. -/
theorem ereal_eq_coe_of_ne_bot_ne_top {x : EReal} (hb : x ≠ ⊥) (ht : x ≠ ⊤) :
    ∃ r : ℝ, x = (r : EReal) := by
  induction x using EReal.rec with
  | bot => exact (hb rfl).elim
  | top => exact (ht rfl).elim
  | coe r => exact ⟨r, rfl⟩

@[simp]
theorem mem_blockSet_G_iff (a : SeqR) :
    a ∈ blockSet Block.G ↔ ∃ r : ℝ, limInfSeq a = (r : EReal) ∧ limSupSeq a = (r : EReal) :=
  Iff.rfl

/-- Every sequence $a \in Seq(\mathbb{R})$ belongs to `blockSet (classify a)`. -/
theorem mem_blockSet_classify (a : SeqR) : a ∈ blockSet (classify a) := by
  have hle := prop2_3_limInfSeq_le_limSupSeq a
  simp only [classify, blockOfProfile]
  split_ifs with h1b h2b h2t h1t h2t' heq
  · exact ⟨h1b, h2b⟩
  · exact ⟨h1b, h2t⟩
  · refine ⟨h1b, ereal_eq_coe_of_ne_bot_ne_top h2b h2t⟩
  · rw [h1t] at hle
    exact ⟨h1t, top_unique hle⟩
  · exact ⟨ereal_eq_coe_of_ne_bot_ne_top h1b h1t, h2t'⟩
  · have h2nb : limSupSeq a ≠ ⊥ := by
      intro hbot
      rw [hbot] at hle
      exact h1b (bot_unique hle)
    obtain ⟨r, hr⟩ := ereal_eq_coe_of_ne_bot_ne_top h1b h1t
    exact ⟨r, hr, heq.symm.trans hr⟩
  · have h2nb : limSupSeq a ≠ ⊥ := by
      intro hbot
      rw [hbot] at hle
      exact h1b (bot_unique hle)
    obtain ⟨r₁, hr₁⟩ := ereal_eq_coe_of_ne_bot_ne_top h1b h1t
    obtain ⟨r₂, hr₂⟩ := ereal_eq_coe_of_ne_bot_ne_top h2nb h2t'
    have hlt : r₁ < r₂ := by
      rw [← EReal.coe_lt_coe_iff, ← hr₁, ← hr₂]
      exact lt_of_le_of_ne hle heq
    exact ⟨r₁, r₂, hlt, hr₁, hr₂⟩

private lemma classify_eq_of_mem_blockSet {a : SeqR} {X : Block} (ha : a ∈ blockSet X) :
    classify a = X := by
  cases X <;> simp only [blockSet, Set.mem_ofPred_eq] at ha <;>
    simp only [classify, blockOfProfile]
  · rcases ha with ⟨h1, r, h2⟩
    simp [h1, h2]
  · rcases ha with ⟨r₁, r₂, hlt, h1, h2⟩
    have hne : r₁ ≠ r₂ := ne_of_lt hlt
    simp [h1, h2, EReal.coe_eq_coe_iff, hne]
  · rcases ha with ⟨⟨r, h1⟩, h2⟩
    simp [h1, h2]
  · rcases ha with ⟨h1, h2⟩
    simp [h1, h2]
  · rcases ha with ⟨h1, h2⟩
    simp [h1, h2]
  · rcases ha with ⟨h1, _⟩
    simp [h1]
  · rcases ha with ⟨r, h1, h2⟩
    simp [h1, h2]

/-- Theorem 3.2 (disjointness): the seven blocks $A, B, C, D, E, F, G$ are pairwise disjoint. -/
theorem thm3_2_pairwise_disjoint : Set.PairwiseDisjoint (Set.univ : Set Block) blockSet := by
  intro X _ Y _ hXY
  refine Set.disjoint_left.mpr fun a haX haY ↦ hXY ?_
  rw [← classify_eq_of_mem_blockSet haX, ← classify_eq_of_mem_blockSet haY]

/-- Membership in `blockSet X` is equivalent to `classify a = X`. -/
theorem mem_blockSet_iff_classify (a : SeqR) (X : Block) : a ∈ blockSet X ↔ classify a = X := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ mem_blockSet_classify a⟩
  by_contra hne
  exact Set.disjoint_left.mp (thm3_2_pairwise_disjoint trivial trivial hne)
    (mem_blockSet_classify a) ha

/-- Theorem 3.2 (exhaustiveness): the union of the seven blocks equals all of $Seq(\mathbb{R})$. -/
theorem thm3_2_iUnion_eq_univ : (⋃ X : Block, blockSet X) = Set.univ := by
  ext a
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨classify a, mem_blockSet_classify a⟩

/-! ### Closed-Form Representatives (Table 1) -/

/-- Table 1 representative for Block $A$: $a_n = n(\sin(n\pi / 2) - 1)$. -/
noncomputable def repA : SeqR :=
  fun n ↦ (n : ℝ) * (Real.sin ((n : ℝ) * Real.pi / 2) - 1)

/-- Table 1 representative for Block $B$: $a_n = \sin(n\pi / 2)$. -/
noncomputable def repB : SeqR :=
  fun n ↦ Real.sin ((n : ℝ) * Real.pi / 2)

/-- Table 1 representative for Block $C$: $a_n = n(\sin(n\pi / 2) + 1)$. -/
noncomputable def repC : SeqR :=
  fun n ↦ (n : ℝ) * (Real.sin ((n : ℝ) * Real.pi / 2) + 1)

/-- Table 1 representative for Block $D$: $a_n = n\sin(n\pi / 2)$. -/
noncomputable def repD : SeqR :=
  fun n ↦ (n : ℝ) * Real.sin ((n : ℝ) * Real.pi / 2)

/-- Table 1 representative for Block $E$: $a_n = -n$. -/
def repE : SeqR :=
  fun n ↦ -(n : ℝ)

/-- Table 1 representative for Block $F$: $a_n = n$. -/
def repF : SeqR :=
  fun n ↦ (n : ℝ)

/-- Table 1 representative for Block $G$: $a_n = 1/(n+1)$ (indexing $(1/k)_{k \ge 1}$ from $0$). -/
noncomputable def repG : SeqR :=
  fun n ↦ 1 / ((n : ℝ) + 1)

/-- Explicit closed-form representative for each block $X \in \{A, B, C, D, E, F, G\}$ (Table 1). -/
noncomputable def blockRep : Block → SeqR
  | .A => repA
  | .B => repB
  | .C => repC
  | .D => repD
  | .E => repE
  | .F => repF
  | .G => repG

@[simp] lemma repA_apply (n : ℕ) :
    repA n = (n : ℝ) * (Real.sin ((n : ℝ) * Real.pi / 2) - 1) := rfl

@[simp] lemma repB_apply (n : ℕ) : repB n = Real.sin ((n : ℝ) * Real.pi / 2) := rfl

@[simp] lemma repC_apply (n : ℕ) :
    repC n = (n : ℝ) * (Real.sin ((n : ℝ) * Real.pi / 2) + 1) := rfl

@[simp] lemma repD_apply (n : ℕ) : repD n = (n : ℝ) * Real.sin ((n : ℝ) * Real.pi / 2) := rfl

@[simp] lemma repE_apply (n : ℕ) : repE n = -(n : ℝ) := rfl

@[simp] lemma repF_apply (n : ℕ) : repF n = (n : ℝ) := rfl

@[simp] lemma repG_apply (n : ℕ) : repG n = 1 / ((n : ℝ) + 1) := rfl

@[simp] lemma blockRep_A : blockRep Block.A = repA := rfl
@[simp] lemma blockRep_B : blockRep Block.B = repB := rfl
@[simp] lemma blockRep_C : blockRep Block.C = repC := rfl
@[simp] lemma blockRep_D : blockRep Block.D = repD := rfl
@[simp] lemma blockRep_E : blockRep Block.E = repE := rfl
@[simp] lemma blockRep_F : blockRep Block.F = repF := rfl
@[simp] lemma blockRep_G : blockRep Block.G = repG := rfl

private lemma tendsto_four_mul_add (r : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ 4 * k + r) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

/-- Verification that `repA` lies in Block $A$ with $(L_1, L_2) = (-\infty, 0)$. -/
theorem repA_mem_A : repA ∈ blockSet Block.A := by
  refine ⟨?_, 0, ?_⟩
  · refine limInfSeq_eq_bot_of_subseq_atBot (tendsto_four_mul_add 3) ?_
    have hsub : (repA ∘ fun k ↦ 4 * k + 3) = fun k ↦ -2 * ((4 * k + 3 : ℕ) : ℝ) := by
      ext k
      simp only [Function.comp_apply, repA, sin_nat_mul_pi_div_two]
      have hm : (4 * k + 3) % 4 = 3 := by omega
      simp [hm]
      ring
    rw [hsub]
    have h1 : Filter.Tendsto (fun k : ℕ ↦ ((4 * k + 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_four_mul_add 3)
    have h2 : Filter.Tendsto (fun k : ℕ ↦ 2 * ((4 * k + 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) h1
    have h3 : (fun k : ℕ ↦ -2 * ((4 * k + 3 : ℕ) : ℝ)) =
        fun k ↦ -(2 * ((4 * k + 3 : ℕ) : ℝ)) := by ext k; ring
    rw [h3]
    exact Filter.tendsto_neg_atTop_atBot.comp h2
  · refine le_antisymm ?_ ?_
    · refine limSupSeq_le_of_eventually_le (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [repA, sin_nat_mul_pi_div_two]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      split_ifs <;> nlinarith
    · refine le_limSupSeq_of_frequently_ge ?_
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨4 * N + 1, by omega, ?_⟩
      simp only [repA, sin_nat_mul_pi_div_two]
      have hm : (4 * N + 1) % 4 = 1 := by omega
      simp [hm]

/-- Verification that `repB` lies in Block $B$ with $(L_1, L_2) = (-1, 1)$. -/
theorem repB_mem_B : repB ∈ blockSet Block.B := by
  refine ⟨-1, 1, by norm_num, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine limInfSeq_le_of_frequently_le ?_
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨4 * N + 3, by omega, ?_⟩
      simp only [repB, sin_nat_mul_pi_div_two]
      have hm : (4 * N + 3) % 4 = 3 := by omega
      simp [hm]
    · refine le_limInfSeq_of_eventually_ge (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [repB, sin_nat_mul_pi_div_two]
      split_ifs <;> norm_num
  · refine le_antisymm ?_ ?_
    · refine limSupSeq_le_of_eventually_le (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [repB, sin_nat_mul_pi_div_two]
      split_ifs <;> norm_num
    · refine le_limSupSeq_of_frequently_ge ?_
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨4 * N + 1, by omega, ?_⟩
      simp only [repB, sin_nat_mul_pi_div_two]
      have hm : (4 * N + 1) % 4 = 1 := by omega
      simp [hm]

/-- Verification that `repC` lies in Block $C$ with $(L_1, L_2) = (0, +\infty)$. -/
theorem repC_mem_C : repC ∈ blockSet Block.C := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine limInfSeq_le_of_frequently_le ?_
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨4 * N + 3, by omega, ?_⟩
      simp only [repC, sin_nat_mul_pi_div_two]
      have hm : (4 * N + 3) % 4 = 3 := by omega
      simp [hm]
    · refine le_limInfSeq_of_eventually_ge (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [repC, sin_nat_mul_pi_div_two]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      split_ifs <;> nlinarith
  · refine limSupSeq_eq_top_of_subseq_atTop (tendsto_four_mul_add 1) ?_
    have hsub : (repC ∘ fun k ↦ 4 * k + 1) = fun k ↦ 2 * ((4 * k + 1 : ℕ) : ℝ) := by
      ext k
      simp only [Function.comp_apply, repC, sin_nat_mul_pi_div_two]
      have hm : (4 * k + 1) % 4 = 1 := by omega
      simp [hm]
      ring
    rw [hsub]
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      (tendsto_natCast_atTop_atTop.comp (tendsto_four_mul_add 1))

/-- Verification that `repD` lies in Block $D$ with $(L_1, L_2) = (-\infty, +\infty)$. -/
theorem repD_mem_D : repD ∈ blockSet Block.D := by
  refine ⟨?_, ?_⟩
  · refine limInfSeq_eq_bot_of_subseq_atBot (tendsto_four_mul_add 3) ?_
    have hsub : (repD ∘ fun k ↦ 4 * k + 3) = fun k ↦ -((4 * k + 3 : ℕ) : ℝ) := by
      ext k
      simp only [Function.comp_apply, repD, sin_nat_mul_pi_div_two]
      have hm : (4 * k + 3) % 4 = 3 := by omega
      simp [hm]
    rw [hsub]
    exact Filter.tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_four_mul_add 3))
  · refine limSupSeq_eq_top_of_subseq_atTop (tendsto_four_mul_add 1) ?_
    have hsub : (repD ∘ fun k ↦ 4 * k + 1) = fun k ↦ ((4 * k + 1 : ℕ) : ℝ) := by
      ext k
      simp only [Function.comp_apply, repD, sin_nat_mul_pi_div_two]
      have hm : (4 * k + 1) % 4 = 1 := by omega
      simp [hm]
    rw [hsub]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_four_mul_add 1)

/-- Verification that `repE` lies in Block $E$ with $(L_1, L_2) = (-\infty, -\infty)$. -/
theorem repE_mem_E : repE ∈ blockSet Block.E := by
  have hneg : Filter.Tendsto repE Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  exact limInf_limSup_eq_bot_of_tendsto_atBot hneg

/-- Verification that `repF` lies in Block $F$ with $(L_1, L_2) = (+\infty, +\infty)$. -/
theorem repF_mem_F : repF ∈ blockSet Block.F :=
  rema2_5_nat_limInf_limSup

/-- Verification that `repG` lies in Block $G$ with $(L_1, L_2) = (0, 0)$. -/
theorem repG_mem_G : repG ∈ blockSet Block.G := by
  have ht : Filter.Tendsto repG Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨h1, h2⟩ := thm2_4_of_tendsto ht
  exact ⟨0, h1, h2⟩

/-- Every Table 1 representative `blockRep X` belongs to `blockSet X`. -/
theorem blockRep_mem_blockSet (X : Block) : blockRep X ∈ blockSet X := by
  cases X
  · exact repA_mem_A
  · exact repB_mem_B
  · exact repC_mem_C
  · exact repD_mem_D
  · exact repE_mem_E
  · exact repF_mem_F
  · exact repG_mem_G

/-- Shifting any sequence $a \in X$ by a real constant $\alpha \in \mathbb{R}$ keeps it in $X$. -/
theorem add_const_mem_blockSet {X : Block} {a : SeqR} (ha : a ∈ blockSet X) (α : ℝ) :
    (fun n ↦ a n + α) ∈ blockSet X := by
  have h1 := cor2_4_limInfSeq_add_const a α
  have h2 := cor2_4_limSupSeq_add_const a α
  cases X <;> simp only [blockSet, Set.mem_ofPred_eq] at ha ⊢
  · rcases ha with ⟨ha1, r, ha2⟩
    refine ⟨by simp [h1, ha1], r + α, ?_⟩
    simp [h2, ha2, EReal.coe_add]
  · rcases ha with ⟨r₁, r₂, hlt, ha1, ha2⟩
    refine ⟨r₁ + α, r₂ + α, by linarith, ?_, ?_⟩
    · simp [h1, ha1, EReal.coe_add]
    · simp [h2, ha2, EReal.coe_add]
  · rcases ha with ⟨⟨r, ha1⟩, ha2⟩
    refine ⟨⟨r + α, ?_⟩, by simp [h2, ha2]⟩
    simp [h1, ha1, EReal.coe_add]
  · rcases ha with ⟨ha1, ha2⟩
    exact ⟨by simp [h1, ha1], by simp [h2, ha2]⟩
  · rcases ha with ⟨ha1, ha2⟩
    exact ⟨by simp [h1, ha1], by simp [h2, ha2]⟩
  · rcases ha with ⟨ha1, ha2⟩
    exact ⟨by simp [h1, ha1], by simp [h2, ha2]⟩
  · rcases ha with ⟨r, ha1, ha2⟩
    refine ⟨r + α, ?_, ?_⟩
    · simp [h1, ha1, EReal.coe_add]
    · simp [h2, ha2, EReal.coe_add]

/-- Theorem 3.2 (cardinality): every block $X \in \{A, B, C, D, E, F, G\}$ has cardinality equal
to the continuum $\mathfrak{c}$. -/
theorem thm3_2_card_eq_continuum (X : Block) : #(blockSet X) = Cardinal.continuum := by
  have hle : #(blockSet X) ≤ Cardinal.continuum := by
    have hsub : #(blockSet X) ≤ #SeqR := Cardinal.mk_set_le (blockSet X)
    rwa [card_seqR] at hsub
  have hge : Cardinal.continuum ≤ #(blockSet X) := by
    let f : ℝ → blockSet X := fun α ↦
      ⟨fun n ↦ blockRep X n + α, add_const_mem_blockSet (blockRep_mem_blockSet X) α⟩
    have hinj : Function.Injective f := by
      intro α β hαβ
      have h0 := congr_fun (Subtype.ext_iff.mp hαβ) 0
      dsimp [f] at h0
      linarith
    have hcard := Cardinal.mk_le_of_injective hinj
    rwa [Cardinal.mk_real] at hcard
  exact le_antisymm hle hge

end Papers.arxiv_2511_21751
