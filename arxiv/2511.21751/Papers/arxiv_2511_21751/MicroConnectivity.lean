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

public import Papers.arxiv_2511_21751.MacroConnectivity
public import Papers.arxiv_2511_21751.SubspaceClassification

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Microscale Hadamard Connectivity and Matrix Comparison (`U` vs `V`)

Formalizes Section 3.2.2 (Microscale relationships between blocks, Definition 3.7, Remarks 3.8–3.9,
Theorem 3.10, Remark 3.11) and Section 4.2 (Comparison of Macroscale Matrix $U$ versus Microscale
Matrix $V$) of Mohsen Soltanifar, *A Classification of Elements of Sequence Space
$Seq(\mathbb{R})$*, `arXiv:2511.21751v2`.

## Main declarations

- `Papers.arxiv_2511_21751.MicroSeqConn`, `Papers.arxiv_2511_21751.MicroBlockConn`,
  `Papers.arxiv_2511_21751.microMatrix`, `Papers.arxiv_2511_21751.thm3_10_microBlockConn_iff`,
  `Papers.arxiv_2511_21751.thm3_10_counterexample_G_A`,
  `Papers.arxiv_2511_21751.thm3_10_counterexample_B_F`,
  `Papers.arxiv_2511_21751.microBlockConn_to_G`,
  `Papers.arxiv_2511_21751.not_microBlockConn_from_G`: Hadamard-product microscale connectivity
  matrix $V$ (28 edges), sharp characterization of microscale block connectivity, global
  attractor property of $G$, and counterexamples to the unqualified wording of Theorem 3.10.
- `Papers.arxiv_2511_21751.micro_le_macro`, `Papers.arxiv_2511_21751.n11`,
  `Papers.arxiv_2511_21751.n10`, `Papers.arxiv_2511_21751.n01`,
  `Papers.arxiv_2511_21751.n00`, `Papers.arxiv_2511_21751.coverageUV`,
  `Papers.arxiv_2511_21751.consistencyUV`, `Papers.arxiv_2511_21751.jaccardSimUV`,
  `Papers.arxiv_2511_21751.hammingSimUV`: subgraph containment $E(V) \subseteq E(U)$ and
  similarity metrics between $U$ and $V$.

## Source correspondence

- `\label{Def3.7}`, `\label{rema3.9}` (`preprintarticle.tex:811-830`):
  `MicroSeqConn`, `rema3_8_asympRel_imp_microSeqConn`, `MicroBlockConn`
- `\label{thm3.10}`, `\label{rem3.11}`
  (`preprintarticle.tex:832-1072`): `microMatrix`, `thm3_10_microBlockConn_iff`,
  `thm3_10_counterexample_G_A`, `thm3_10_counterexample_B_F`, `microMatrix_sum_eq`,
  `microBlockConn_to_G`, `not_microBlockConn_from_G`
- Section 4.2 (`preprintarticle.tex:1081-1146`): `micro_le_macro`, `n11`, `n10`, `n01`, `n00`,
  `coverageUV`, `consistencyUV`, `jaccardSimUV`, `hammingSimUV`

## Formalization Notes

- **Theorem 3.10 (`\label{thm3.10}`, `preprintarticle.tex:832-834`, Section 3.2.2)**: The prose
  statement claims all pairs of distinct blocks are microscale-connected, whereas the proof
  (`preprintarticle.tex:836-1057`) and Equation `(16)` prove that 28 pairs
  are connected and 14 are not (`thm3_10_counterexample_G_A`, `thm3_10_counterexample_B_F`,
  `thm3_10_microBlockConn_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2511_21751

open Filter Topology

/-! ### Section 3.2.2: Microscale Connectivity & Sharp Theorem 3.10 -/

/-- Definition 3.7: $a$ is microscale-connected to $b$
($a \stackrel{\mathrm{conn}}{\sim} b$) when there exists $c \in Seq(\mathbb{R})$ with
$a \odot c \mathcal{R}_{\mathrm{asymp}} b$. -/
def MicroSeqConn (a b : SeqR) : Prop :=
  ∃ c : SeqR, AsympRel (hadamardProd a c) b

/-- Remark 3.8: taking $c = 1$ shows that asymptotic equivalence implies
microscale sequence connection. -/
theorem rema3_8_asympRel_imp_microSeqConn {a b : SeqR} (h : AsympRel a b) : MicroSeqConn a b := by
  refine ⟨1, ?_⟩
  have h1 : hadamardProd a 1 = a := mul_one a
  rwa [h1]

/-- Remark 3.9: block $X$ is microscale-connected to block $Y$ ($X \to Y$)
when for every $a \in X$ there exists $c \in Seq(\mathbb{R})$ with $a \odot c \in Y$. -/
def MicroBlockConn (X Y : Block) : Prop :=
  ∀ a ∈ blockSet X, ∃ c : SeqR, hadamardProd a c ∈ blockSet Y

/-- Every block is microscale-connected to itself via the unit connector $c = 1$. -/
theorem microBlockConn_refl (X : Block) : MicroBlockConn X X := by
  intro a ha
  refine ⟨1, ?_⟩
  have h1 : hadamardProd a 1 = a := mul_one a
  rwa [h1]

/-- Microscale adjacency matrix $V = [v_{XY}]$ (`\label{matrix-v}`, Eq. 16) for distinctive pairs
$(X, Y)$. -/
def microMatrix : Matrix Block Block ℕ :=
  Matrix.of fun X Y ↦
    if X = Y then 0
    else if Y = .G then 1
    else if Y = .A ∨ Y = .B ∨ Y = .C ∨ Y = .D then
      if X ≠ .G then 1 else 0
    else if (X = .E ∧ Y = .F) ∨ (X = .F ∧ Y = .E) then 1
    else 0

/-- There are 28 directed microscale edges in $V$ (`Remark 3.11`). -/
theorem microMatrix_sum_eq : ∑ X : Block, ∑ Y : Block, microMatrix X Y = 28 := by
  decide

private theorem infinitely_many_nonzero_of_ne_G {X : Block} (hXG : X ≠ Block.G)
    {a : SeqR} (ha : a ∈ blockSet X) : {n : ℕ | a n ≠ 0}.Infinite := by
  rw [← Set.not_finite]
  intro hfin
  have hev : ∀ᶠ n in Filter.atTop, a n = 0 := by
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hnz
    have hle : n ≤ N := hN hnz
    omega
  have ht : Filter.Tendsto a Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have haG : a ∈ blockSet Block.G := (mem_G_iff_convergent a).mpr ⟨0, ht⟩
  exact Set.disjoint_left.mp (thm3_2_pairwise_disjoint trivial trivial hXG) ha haG

private def zeroWitnessA : SeqR := fun n ↦ if n % 2 = 0 then 0 else -(n : ℝ)
private def zeroWitnessB : SeqR := fun n ↦ if n % 2 = 0 then 0 else 1
private def zeroWitnessC : SeqR := fun n ↦ if n % 2 = 0 then 0 else (n : ℝ)
private def zeroWitnessD : SeqR := fun n ↦
  if n % 3 = 0 then -(n : ℝ) else if n % 3 = 1 then 0 else (n : ℝ)

private lemma zeroWitnessA_mem_and_zeros :
    zeroWitnessA ∈ blockSet Block.A ∧ {n : ℕ | zeroWitnessA n = 0}.Infinite := by
  have hodd : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  refine ⟨⟨?_, 0, ?_⟩, ?_⟩
  · refine limInfSeq_eq_bot_of_subseq_atBot hodd ?_
    have hsub : (zeroWitnessA ∘ fun k ↦ 2 * k + 1) = fun k ↦ -((2 * k + 1 : ℕ) : ℝ) := by
      ext k
      simp [zeroWitnessA]
    rw [hsub]
    exact Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hodd)
  · refine le_antisymm ?_ ?_
    · refine limSupSeq_le_of_eventually_le (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [zeroWitnessA]
      split_ifs
      · rfl
      · linarith [Nat.cast_nonneg (α := ℝ) n]
    · refine le_limSupSeq_of_frequently_ge ?_
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨2 * N, by omega, ?_⟩
      simp [zeroWitnessA]
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
      (fun _ _ h ↦ by dsimp at h; omega) fun k ↦ ?_
    simp [zeroWitnessA]

private lemma zeroWitnessB_mem_and_zeros :
    zeroWitnessB ∈ blockSet Block.B ∧ {n : ℕ | zeroWitnessB n = 0}.Infinite := by
  refine ⟨⟨0, 1, by norm_num, ?_, ?_⟩, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine limInfSeq_le_of_frequently_le ?_
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨2 * N, by omega, ?_⟩
      simp [zeroWitnessB]
    · refine le_limInfSeq_of_eventually_ge (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [zeroWitnessB]
      split_ifs <;> norm_num
  · refine le_antisymm ?_ ?_
    · refine limSupSeq_le_of_eventually_le (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [zeroWitnessB]
      split_ifs <;> norm_num
    · refine le_limSupSeq_of_frequently_ge ?_
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨2 * N + 1, by omega, ?_⟩
      simp [zeroWitnessB]
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
      (fun _ _ h ↦ by dsimp at h; omega) fun k ↦ ?_
    simp [zeroWitnessB]

private lemma zeroWitnessC_mem_and_zeros :
    zeroWitnessC ∈ blockSet Block.C ∧ {n : ℕ | zeroWitnessC n = 0}.Infinite := by
  have hodd : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  refine ⟨⟨⟨0, ?_⟩, ?_⟩, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine limInfSeq_le_of_frequently_le ?_
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨2 * N, by omega, ?_⟩
      simp [zeroWitnessC]
    · refine le_limInfSeq_of_eventually_ge (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [zeroWitnessC]
      split_ifs
      · rfl
      · exact Nat.cast_nonneg n
  · refine limSupSeq_eq_top_of_subseq_atTop hodd ?_
    have hsub : (zeroWitnessC ∘ fun k ↦ 2 * k + 1) = fun k ↦ ((2 * k + 1 : ℕ) : ℝ) := by
      ext k
      simp [zeroWitnessC]
    rw [hsub]
    exact tendsto_natCast_atTop_atTop.comp hodd
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
      (fun _ _ h ↦ by dsimp at h; omega) fun k ↦ ?_
    simp [zeroWitnessC]

private lemma zeroWitnessD_mem_and_zeros :
    zeroWitnessD ∈ blockSet Block.D ∧ {n : ℕ | zeroWitnessD n = 0}.Infinite := by
  have h30 : Filter.Tendsto (fun k : ℕ ↦ 3 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have h32 : Filter.Tendsto (fun k : ℕ ↦ 3 * k + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine limInfSeq_eq_bot_of_subseq_atBot h30 ?_
    have hsub : (zeroWitnessD ∘ fun k ↦ 3 * k) = fun k ↦ -((3 * k : ℕ) : ℝ) := by
      ext k
      simp [zeroWitnessD]
    rw [hsub]
    exact Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp h30)
  · refine limSupSeq_eq_top_of_subseq_atTop h32 ?_
    have hsub : (zeroWitnessD ∘ fun k ↦ 3 * k + 2) = fun k ↦ ((3 * k + 2 : ℕ) : ℝ) := by
      ext k
      simp [zeroWitnessD]
    rw [hsub]
    exact tendsto_natCast_atTop_atTop.comp h32
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 3 * k + 1)
      (fun _ _ h ↦ by dsimp at h; omega) fun k ↦ ?_
    simp [zeroWitnessD]

private lemma not_microBlockConn_of_zero_witness {X Y : Block} {a : SeqR}
    (haX : a ∈ blockSet X) (hz : {n : ℕ | a n = 0}.Infinite)
    (hY : Y = Block.E ∨ Y = Block.F) :
    ¬ MicroBlockConn X Y := by
  intro hconn
  obtain ⟨c, hcY⟩ := hconn a haX
  have hzc : {n : ℕ | hadamardProd a c n = 0}.Infinite :=
    hz.mono (fun n (hn : n ∈ {n : ℕ | a n = 0}) ↦ by
      change a n = 0 at hn
      simp [hadamardProd_apply, hn])
  obtain ⟨_, hnotF, hnotE⟩ := lem2_1_infinitely_many_zeros hzc
  rcases hY with rfl | rfl
  · exact hnotE hcY
  · exact hnotF hcY

/-- Counterexample 1 to the unqualified statement of Theorem 3.10 (`preprintarticle.tex:832-834`):
$G \neq A$, yet $G$ is not microscale-connected to $A$ because $0 \in G$ satisfies
$0 \odot c = 0 \in G \notin A$ for every connector $c$. -/
theorem thm3_10_counterexample_G_A :
    Block.G ≠ Block.A ∧ ¬ MicroBlockConn Block.G Block.A := by
  refine ⟨by decide, fun hconn ↦ ?_⟩
  obtain ⟨c, hcA⟩ := hconn 0 convergentSubspace.zero_mem
  have hzero : hadamardProd (0 : SeqR) c = 0 := zero_mul c
  rw [hzero] at hcA
  exact Set.disjoint_left.mp
    (thm3_2_pairwise_disjoint trivial trivial (by decide : Block.G ≠ Block.A))
    convergentSubspace.zero_mem hcA

/-- Counterexample 2 to the unqualified statement of Theorem 3.10 (`preprintarticle.tex:832-834`):
$B \neq F$, yet $B$ is not microscale-connected to $F$ because $(0, 1, 0, 1, \dots) \in B$ has
infinitely many zeros and therefore no Hadamard product can diverge to $+\infty$. -/
theorem thm3_10_counterexample_B_F :
    Block.B ≠ Block.F ∧ ¬ MicroBlockConn Block.B Block.F :=
  ⟨by decide, not_microBlockConn_of_zero_witness zeroWitnessB_mem_and_zeros.1
    zeroWitnessB_mem_and_zeros.2 (Or.inr rfl)⟩

/-- Sharp Theorem 3.10 (`\label{thm3.10}`, `preprintarticle.tex:832-1057`): for any two distinct
blocks $X, Y \in \{A, B, C, D, E, F, G\}$, $X$ is microscale-connected to $Y$ if and only if
$V_{X,Y} = 1$. -/
theorem thm3_10_microBlockConn_iff (X Y : Block) (hXY : X ≠ Y) :
    MicroBlockConn X Y ↔ microMatrix X Y = 1 := by
  cases Y
  · -- Target Y = A
    cases X
    · exact (hXY rfl).elim
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨⟨c, hc1, r, hc2⟩, _, _, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hc1, r, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨⟨c, hc1, r, hc2⟩, _, _, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hc1, r, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨⟨c, hc1, r, hc2⟩, _, _, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hc1, r, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨⟨c, hc1, r, hc2⟩, _, _, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hc1, r, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨⟨c, hc1, r, hc2⟩, _, _, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hc1, r, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      exact ⟨fun h ↦ (thm3_10_counterexample_G_A.2 h).elim, fun h ↦ by contradiction⟩
  · -- Target Y = B
    cases X
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, ⟨c, r₁, r₂, hlt, hc1, hc2⟩, _, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, r₁, r₂, hlt, hc1, hc2⟩
    · exact (hXY rfl).elim
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, ⟨c, r₁, r₂, hlt, hc1, hc2⟩, _, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, r₁, r₂, hlt, hc1, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, ⟨c, r₁, r₂, hlt, hc1, hc2⟩, _, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, r₁, r₂, hlt, hc1, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, ⟨c, r₁, r₂, hlt, hc1, hc2⟩, _, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, r₁, r₂, hlt, hc1, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, ⟨c, r₁, r₂, hlt, hc1, hc2⟩, _, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, r₁, r₂, hlt, hc1, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun hconn ↦ ?_, fun h ↦ by contradiction⟩
      obtain ⟨c, hcB⟩ := hconn 0 convergentSubspace.zero_mem
      have hzero : hadamardProd (0 : SeqR) c = 0 := zero_mul c
      rw [hzero] at hcB
      exact (Set.disjoint_left.mp
        (thm3_2_pairwise_disjoint trivial trivial (by decide : Block.G ≠ Block.B))
        convergentSubspace.zero_mem hcB).elim
  · -- Target Y = C
    cases X
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, _, ⟨c, hr, hc2⟩, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hr, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, _, ⟨c, hr, hc2⟩, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hr, hc2⟩
    · exact (hXY rfl).elim
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, _, ⟨c, hr, hc2⟩, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hr, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, _, ⟨c, hr, hc2⟩, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hr, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, _, ⟨c, hr, hc2⟩, _⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hr, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun hconn ↦ ?_, fun h ↦ by contradiction⟩
      obtain ⟨c, hcC⟩ := hconn 0 convergentSubspace.zero_mem
      have hzero : hadamardProd (0 : SeqR) c = 0 := zero_mul c
      rw [hzero] at hcC
      exact (Set.disjoint_left.mp
        (thm3_2_pairwise_disjoint trivial trivial (by decide : Block.G ≠ Block.C))
        convergentSubspace.zero_mem hcC).elim
  · -- Target Y = D
    cases X
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, _, _, ⟨c, hc1, hc2⟩⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hc1, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, _, _, ⟨c, hc1, hc2⟩⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hc1, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, _, _, ⟨c, hc1, hc2⟩⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hc1, hc2⟩
    · exact (hXY rfl).elim
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, _, _, ⟨c, hc1, hc2⟩⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hc1, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ha ↦ ?_⟩
      obtain ⟨_, _, _, ⟨c, hc1, hc2⟩⟩ :=
        lem2_2_hadamard_patterns (infinitely_many_nonzero_of_ne_G (by decide) ha)
      exact ⟨c, hc1, hc2⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun hconn ↦ ?_, fun h ↦ by contradiction⟩
      obtain ⟨c, hcD⟩ := hconn 0 convergentSubspace.zero_mem
      have hzero : hadamardProd (0 : SeqR) c = 0 := zero_mul c
      rw [hzero] at hcD
      exact (Set.disjoint_left.mp
        (thm3_2_pairwise_disjoint trivial trivial (by decide : Block.G ≠ Block.D))
        convergentSubspace.zero_mem hcD).elim
  · -- Target Y = E
    cases X
    · simp only [microMatrix, Matrix.of_apply]
      exact ⟨fun h ↦ (not_microBlockConn_of_zero_witness zeroWitnessA_mem_and_zeros.1
        zeroWitnessA_mem_and_zeros.2 (Or.inl rfl) h).elim, fun h ↦ by contradiction⟩
    · simp only [microMatrix, Matrix.of_apply]
      exact ⟨fun h ↦ (not_microBlockConn_of_zero_witness zeroWitnessB_mem_and_zeros.1
        zeroWitnessB_mem_and_zeros.2 (Or.inl rfl) h).elim, fun h ↦ by contradiction⟩
    · simp only [microMatrix, Matrix.of_apply]
      exact ⟨fun h ↦ (not_microBlockConn_of_zero_witness zeroWitnessC_mem_and_zeros.1
        zeroWitnessC_mem_and_zeros.2 (Or.inl rfl) h).elim, fun h ↦ by contradiction⟩
    · simp only [microMatrix, Matrix.of_apply]
      exact ⟨fun h ↦ (not_microBlockConn_of_zero_witness zeroWitnessD_mem_and_zeros.1
        zeroWitnessD_mem_and_zeros.2 (Or.inl rfl) h).elim, fun h ↦ by contradiction⟩
    · exact (hXY rfl).elim
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ⟨ha1, ha2⟩ ↦ ⟨-1, ?_⟩⟩
      have hneg : hadamardProd a (-1) = -a := mul_neg_one a
      rw [hneg]
      exact ⟨by simp [limInfSeq_neg, ha2, EReal.neg_top],
        by simp [limSupSeq_neg, ha1, EReal.neg_top]⟩
    · simp only [microMatrix, Matrix.of_apply]
      exact ⟨fun h ↦ (not_microBlockConn_of_zero_witness convergentSubspace.zero_mem
        (Set.infinite_univ.mono fun _ _ ↦ rfl) (Or.inl rfl) h).elim, fun h ↦ by contradiction⟩
  · -- Target Y = F
    cases X
    · simp only [microMatrix, Matrix.of_apply]
      exact ⟨fun h ↦ (not_microBlockConn_of_zero_witness zeroWitnessA_mem_and_zeros.1
        zeroWitnessA_mem_and_zeros.2 (Or.inr rfl) h).elim, fun h ↦ by contradiction⟩
    · simp only [microMatrix, Matrix.of_apply]
      exact ⟨fun h ↦ (thm3_10_counterexample_B_F.2 h).elim, fun h ↦ by contradiction⟩
    · simp only [microMatrix, Matrix.of_apply]
      exact ⟨fun h ↦ (not_microBlockConn_of_zero_witness zeroWitnessC_mem_and_zeros.1
        zeroWitnessC_mem_and_zeros.2 (Or.inr rfl) h).elim, fun h ↦ by contradiction⟩
    · simp only [microMatrix, Matrix.of_apply]
      exact ⟨fun h ↦ (not_microBlockConn_of_zero_witness zeroWitnessD_mem_and_zeros.1
        zeroWitnessD_mem_and_zeros.2 (Or.inr rfl) h).elim, fun h ↦ by contradiction⟩
    · simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a ⟨ha1, ha2⟩ ↦ ⟨-1, ?_⟩⟩
      have hneg : hadamardProd a (-1) = -a := mul_neg_one a
      rw [hneg]
      exact ⟨by simp [limInfSeq_neg, ha2, EReal.neg_bot],
        by simp [limSupSeq_neg, ha1, EReal.neg_bot]⟩
    · exact (hXY rfl).elim
    · simp only [microMatrix, Matrix.of_apply]
      exact ⟨fun h ↦ (not_microBlockConn_of_zero_witness convergentSubspace.zero_mem
        (Set.infinite_univ.mono fun _ _ ↦ rfl) (Or.inr rfl) h).elim, fun h ↦ by contradiction⟩
  · -- Target Y = G
    cases X with
    | G => exact (hXY rfl).elim
    | _ =>
      simp only [microMatrix, Matrix.of_apply]
      refine ⟨fun _ ↦ by decide, fun _ a _ ↦ ⟨0, ?_⟩⟩
      have hz : hadamardProd a 0 = 0 := mul_zero a
      rw [hz]
      exact convergentSubspace.zero_mem

/-- Global attractor property of $G$ (`Figure 3`, `preprintarticle.tex:1067`): every block
$X \in \{A, B, C, D, E, F, G\}$ is microscale-connected to $G$. -/
theorem microBlockConn_to_G (X : Block) : MicroBlockConn X Block.G := by
  by_cases hX : X = Block.G
  · subst hX; exact microBlockConn_refl Block.G
  · rw [thm3_10_microBlockConn_iff X Block.G hX]
    cases X with
    | G => exact (hX rfl).elim
    | _ => decide

/-- No outgoing edges from $G$ (`Figure 3`, `preprintarticle.tex:1067`): for every $X \neq G$,
$G$ is not microscale-connected to $X$. -/
theorem not_microBlockConn_from_G {X : Block} (hX : X ≠ Block.G) :
    ¬ MicroBlockConn Block.G X := by
  rw [thm3_10_microBlockConn_iff Block.G X hX.symm]
  cases X <;> simp [microMatrix] at hX ⊢

/-! ### Section 4.2: Comparison of Macroscale Matrix $U$ and Microscale Matrix $V$ -/

/-- Edge-set containment $E(V) \subseteq E(U)$: every microscale connection is macroscale-admissible
(`preprintarticle.tex:1085`). -/
theorem micro_le_macro (X Y : Block) : microMatrix X Y ≤ macroMatrix X Y := by
  fin_cases X <;> fin_cases Y <;> decide

/-- Contingency count $n_{11} = \#\{(X, Y) : U_{XY} = 1 \text{ and } V_{XY} = 1\}$
(`preprintarticle.tex:1093`). -/
def n11 : ℕ :=
  (Finset.univ.filter fun p : Block × Block ↦
    macroMatrix p.1 p.2 = 1 ∧ microMatrix p.1 p.2 = 1).card

/-- Contingency count $n_{10} = \#\{(X, Y) : U_{XY} = 1 \text{ and } V_{XY} = 0\}$
(`preprintarticle.tex:1094`). -/
def n10 : ℕ :=
  (Finset.univ.filter fun p : Block × Block ↦
    macroMatrix p.1 p.2 = 1 ∧ microMatrix p.1 p.2 = 0).card

/-- Contingency count $n_{01} = \#\{(X, Y) : U_{XY} = 0 \text{ and } V_{XY} = 1\}$
(`preprintarticle.tex:1095`). -/
def n01 : ℕ :=
  (Finset.univ.filter fun p : Block × Block ↦
    macroMatrix p.1 p.2 = 0 ∧ microMatrix p.1 p.2 = 1).card

/-- Contingency count $n_{00} = \#\{(X, Y) : U_{XY} = 0 \text{ and } V_{XY} = 0\}$
(`preprintarticle.tex:1096`). -/
def n00 : ℕ :=
  (Finset.univ.filter fun p : Block × Block ↦
    macroMatrix p.1 p.2 = 0 ∧ microMatrix p.1 p.2 = 0).card

theorem n11_eq : n11 = 28 := by decide
theorem n10_eq : n10 = 14 := by decide
theorem n01_eq : n01 = 0 := by decide
theorem n00_eq : n00 = 7 := by decide

/-- Coverage of $U$ by $V$: $\mathrm{Coverage}(U, V) = \frac{n_{11}}{n_{11} + n_{10}} = \frac{2}{3}$
(`preprintarticle.tex:1103`). -/
def coverageUV : ℚ :=
  (n11 : ℚ) / ((n11 : ℚ) + (n10 : ℚ))

/-- Consistency of $V$ with $U$: $\mathrm{Consistency}(U, V) = \frac{n_{11}}{n_{11} + n_{01}} = 1$
(`preprintarticle.tex:1115`). -/
def consistencyUV : ℚ :=
  (n11 : ℚ) / ((n11 : ℚ) + (n01 : ℚ))

/-- Jaccard similarity $\mathrm{JacSim}(U, V) = \frac{n_{11}}{n_{11} + n_{10} + n_{01}} =
\frac{2}{3}$ (`preprintarticle.tex:1125`). -/
def jaccardSimUV : ℚ :=
  (n11 : ℚ) / ((n11 : ℚ) + (n10 : ℚ) + (n01 : ℚ))

/-- Hamming similarity $\mathrm{HamSim}(U, V) = \frac{n_{11} + n_{00}}{49} = \frac{5}{7}$
(`preprintarticle.tex:1138`). -/
def hammingSimUV : ℚ :=
  ((n11 : ℚ) + (n00 : ℚ)) / 49

theorem coverageUV_eq : coverageUV = 2 / 3 := by
  simp only [coverageUV, n11_eq, n10_eq]; norm_num

theorem consistencyUV_eq : consistencyUV = 1 := by
  simp only [consistencyUV, n11_eq, n01_eq]; norm_num

theorem jaccardSimUV_eq : jaccardSimUV = 2 / 3 := by
  simp only [jaccardSimUV, n11_eq, n10_eq, n01_eq]; norm_num

theorem hammingSimUV_eq : hammingSimUV = 5 / 7 := by
  simp only [hammingSimUV, n11_eq, n00_eq]; norm_num

end Papers.arxiv_2511_21751
