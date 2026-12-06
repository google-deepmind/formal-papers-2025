module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijo S. Anand, Manoj Changat, Mitre C.
   Dourado, Prasanth G. Narasimha-Shenoi, Sabeer S. Ramla, "Partitions and covers in $\Delta$
   convexity", arXiv:2501.16960v2, https://arxiv.org/abs/2501.16960. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KColoring
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2501_16960.Defs

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# $\mathrm{NP}$-Completeness of $\Delta$-Convex $p$-Partition and $p$-Cover ($p \ge 4$)

This module formalizes the complexity results of Section 2 (lines 219–246, Theorem 1 and
Corollary 2) of `partition.tex` (`arXiv:2501.16960v2`) under standard Lean axioms, proving that
**$\Delta$-Convex $p$-Partition** (`convexPPartitionLanguage p`) and **$\Delta$-Convex $p$-Cover**
(`convexPCoverLanguage p`) belong to $\mathrm{NP}$ for every $p \in \mathbb{N}$ and are
unconditionally $\mathrm{NP}$-complete under `SimpleGraph.encodeFinGraph` for every fixed $p \ge 4$.

## Main declarations

- **Languages & non-vacuity**: `Papers.arxiv_2501_16960.convexPCoverLanguage`,
  `Papers.arxiv_2501_16960.convexPPartitionLanguage`,
  `Papers.arxiv_2501_16960.convexPPartitionLanguage_subset_convexPCoverLanguage`,
  `Papers.arxiv_2501_16960.exists_mem_and_not_mem_convexPCoverLanguage`,
  `Papers.arxiv_2501_16960.exists_mem_and_not_mem_convexPPartitionLanguage`.
- **Uniform $\mathrm{NP}$-membership**: `Papers.arxiv_2501_16960.convexPCoverLanguage_inNP`,
  `Papers.arxiv_2501_16960.convexPPartitionLanguage_inNP`.
- **Universal-apex characterization on connected graphs (`partition.tex`, lines 230–246)**:
  `Papers.arxiv_2501_16960.addUniversalApex`,
  `Papers.arxiv_2501_16960.isIndepSet_part_of_isDeltaConvexCover_addUniversalApex`,
  `Papers.arxiv_2501_16960.exists_isDeltaConvexPartition_of_isDeltaConvexCover_indep`,
  `Papers.arxiv_2501_16960.colorable_iff_isDeltaConvexCover_addUniversalApex`,
  `Papers.arxiv_2501_16960.colorable_iff_isDeltaConvexPartition_addUniversalApex`.
- **Karp reduction & $\mathrm{NP}$-completeness ($p \ge 4$)**:
  `Papers.arxiv_2501_16960.connectifyFinGraph`,
  `Papers.arxiv_2501_16960.colorToDeltaFinGraph`,
  `Papers.arxiv_2501_16960.computableInPolyTime_colorToDeltaFinGraph`,
  `Papers.arxiv_2501_16960.polyTimeManyOneReducible_kColorable_convexPCover`,
  `Papers.arxiv_2501_16960.polyTimeManyOneReducible_kColorable_convexPPartition`,
  `Papers.arxiv_2501_16960.convexPCoverLanguage_isNPHard`,
  `Papers.arxiv_2501_16960.convexPCoverLanguage_isNPComplete`,
  `Papers.arxiv_2501_16960.convexPPartitionLanguage_isNPHard`,
  `Papers.arxiv_2501_16960.convexPPartitionLanguage_isNPComplete`.

## Source correspondence

- `partition.tex` (`arXiv:2501.16960v2`, Section 2, lines 223–246):
  - Theorem 1 (lines 223–235): `convexPPartitionLanguage_inNP`, `addUniversalApex`,
    `colorToDeltaFinGraph`, `convexPPartitionLanguage_isNPComplete`.
  - Corollary 2 (lines 237–246): `convexPCoverLanguage_inNP`,
    `exists_isDeltaConvexPartition_of_isDeltaConvexCover_indep`,
    `convexPCoverLanguage_isNPComplete`.

## Formalization notes

- In `partition.tex` (Section 2, Theorem 1, line 230), the reduction from $k$-Colorability
  ($k \ge 3$) assumes without loss of generality that the input graph $G$ is a non-trivial
  connected graph before adjoining a single universal vertex $u$. Over the full input domain of
  $k$-Colorability, two boundary conditions are required for $G \vee \{u\}$:
  1. **Connectivity**: For the disconnected non-$3$-colorable graph
     $G = K_4 \sqcup \overline{K_3}$, $G \vee \{u\}$ admits the $\Delta$-convex $4$-partition
     $(V(K_4) \cup \{u\}, \{x_1\}, \{x_2\}, \{x_3\})$ and hence a $4$-cover
     (`not_colorable_three_and_partition_four_disconnected`).
  2. **Order $|V(G)| \ge k$**: Forming a $(k + 1)$-partition $(V_1, \dots, V_k, \{u\})$ with
     nonempty parts requires $|V(G)| \ge k$; for $G = K_2$ (connected, non-trivial, and
     $3$-colorable), $G \vee \{u\} = K_3$ has $3 < 4$ vertices and admits no $\Delta$-convex
     $4$-cover (`colorable_three_and_not_cover_four_k2`).
  Both conditions hold on connected graphs of order at least $k$
  (`colorable_iff_isDeltaConvexPartition_addUniversalApex`,
  `colorable_iff_isDeltaConvexCover_addUniversalApex`), and our polynomial-time Karp reduction
  `colorToDeltaFinGraph` prepends an explicit connectivity-and-palette gadget
  `connectifyFinGraph`.
-/

public section

namespace Papers.arxiv_2501_16960

open Computability Function

/-! ### Section 1: Decision Languages and Non-Vacuity Witnesses -/

/-- The **Convex `p`-Cover** decision language in $\Delta$-convexity over `SimpleGraph.FinGraph`:
finite simple graphs `I = ⟨n, G⟩` admitting a $\Delta$-convex `p`-cover of `Fin n`. -/
def convexPCoverLanguage (p : ℕ) : Set SimpleGraph.FinGraph :=
  {I | ∃ V_fam : Fin p → Set (Fin I.1), IsDeltaConvexCover I.2 p V_fam}

/-- Definitional expansion of `convexPCoverLanguage`. -/
theorem convexPCoverLanguage_def (p : ℕ) :
    convexPCoverLanguage p =
      {I : SimpleGraph.FinGraph |
        ∃ V_fam : Fin p → Set (Fin I.1), IsDeltaConvexCover I.2 p V_fam} := by rfl

@[simp, grind =]
theorem mem_convexPCoverLanguage_iff {p : ℕ} {I : SimpleGraph.FinGraph} :
    I ∈ convexPCoverLanguage p ↔
      ∃ V_fam : Fin p → Set (Fin I.1), IsDeltaConvexCover I.2 p V_fam := by rfl

/-- The **Convex `p`-Partition** decision language in $\Delta$-convexity over
`SimpleGraph.FinGraph`: finite simple graphs `I = ⟨n, G⟩` admitting a $\Delta$-convex
`p`-partition of `Fin n`. -/
def convexPPartitionLanguage (p : ℕ) : Set SimpleGraph.FinGraph :=
  {I | ∃ V_fam : Fin p → Set (Fin I.1), IsDeltaConvexPartition I.2 p V_fam}

/-- Definitional expansion of `convexPPartitionLanguage`. -/
theorem convexPPartitionLanguage_def (p : ℕ) :
    convexPPartitionLanguage p =
      {I : SimpleGraph.FinGraph |
        ∃ V_fam : Fin p → Set (Fin I.1), IsDeltaConvexPartition I.2 p V_fam} := by rfl

@[simp, grind =]
theorem mem_convexPPartitionLanguage_iff {p : ℕ} {I : SimpleGraph.FinGraph} :
    I ∈ convexPPartitionLanguage p ↔
      ∃ V_fam : Fin p → Set (Fin I.1), IsDeltaConvexPartition I.2 p V_fam := by rfl

/-- Every graph in `convexPPartitionLanguage p` belongs to `convexPCoverLanguage p`. -/
theorem convexPPartitionLanguage_subset_convexPCoverLanguage (p : ℕ) :
    convexPPartitionLanguage p ⊆ convexPCoverLanguage p :=
  fun _ ⟨V_fam, hpart⟩ ↦ ⟨V_fam, hpart.isDeltaConvexCover⟩

private theorem completeFinGraph_mem_convexPPartitionLanguage (p : ℕ) :
    completeFinGraph p ∈ convexPPartitionLanguage p :=
  mem_convexPPartitionLanguage_iff.mpr ⟨fun i ↦ {i}, isDeltaConvexPartition_iff.mpr
    ⟨fun i ↦ isDeltaConvex_singleton _ i, fun i ↦ Set.singleton_nonempty i,
      fun _ _ hij ↦ Set.disjoint_singleton.mpr hij,
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, rfl⟩⟩⟩

private theorem exists_not_mem_convexPCoverLanguage (p : ℕ) :
    ∃ I : SimpleGraph.FinGraph, I ∉ convexPCoverLanguage p := by
  rcases p with _ | _ | p
  · refine ⟨completeFinGraph 1, fun h ↦ ?_⟩
    rcases mem_convexPCoverLanguage_iff.mp h with ⟨V_fam, hcov⟩
    have huniv := (isDeltaConvexCover_iff.mp hcov).2.1
    rcases Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ (0 : Fin 1)) with ⟨i, -⟩
    exact i.elim0
  · refine ⟨completeFinGraph 0, fun h ↦ ?_⟩
    rcases mem_convexPCoverLanguage_iff.mp h with ⟨_, hcov⟩
    rcases hcov.nonempty_part 0 with ⟨x, -⟩
    exact x.elim0
  · refine ⟨completeFinGraph (p + 3), fun h ↦ ?_⟩
    rcases mem_convexPCoverLanguage_iff.mp h with ⟨_, hcov⟩
    have hle : deltaCoverNum (⊤ : SimpleGraph (Fin (p + 3))) ≤ p + 2 :=
      hcov.deltaCoverNum_le (by omega)
    have htop : deltaCoverNum (⊤ : SimpleGraph (Fin (p + 3))) = p + 3 := by
      simpa using deltaCoverNum_top (V := Fin (p + 3)) (by simp)
    omega

/-- Non-vacuity for every `p : ℕ`: `convexPCoverLanguage p` contains both yes- and
no-instances. -/
theorem exists_mem_and_not_mem_convexPCoverLanguage (p : ℕ) :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ convexPCoverLanguage p ∧ I₂ ∉ convexPCoverLanguage p := by
  rcases exists_not_mem_convexPCoverLanguage p with ⟨I₂, hI₂⟩
  exact ⟨completeFinGraph p, I₂,
    convexPPartitionLanguage_subset_convexPCoverLanguage p
      (completeFinGraph_mem_convexPPartitionLanguage p), hI₂⟩

/-- Non-vacuity for every `p : ℕ`: `convexPPartitionLanguage p` contains both yes- and
no-instances. -/
theorem exists_mem_and_not_mem_convexPPartitionLanguage (p : ℕ) :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ convexPPartitionLanguage p ∧ I₂ ∉ convexPPartitionLanguage p := by
  rcases exists_not_mem_convexPCoverLanguage p with ⟨I₂, hI₂⟩
  exact ⟨completeFinGraph p, I₂, completeFinGraph_mem_convexPPartitionLanguage p,
    fun h ↦ hI₂ (convexPPartitionLanguage_subset_convexPCoverLanguage p h)⟩

/-! ### Section 2: Polynomial-Time Verifiers and Uniform $\mathrm{NP}$-Membership -/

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
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma computableInPolyTime_finGraphOrder :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma encodeFinGraph_getElem (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I)[i.1 * I.1 + j.1]'(by
        rw [SimpleGraph.length_encodeFinGraph]; nlinarith [i.2, j.2]) =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (idx : ℕ) (hidx : idx < L.length),
      (L.flatMap f)[idx * I.1 + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.2]) =
        (f (L[idx]'hidx))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L; induction L with
    | nil => intro _ hidx; cases hidx
    | cons a as ih =>
      intro idx hidx; cases idx with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ idx =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (idx + 1) * I.1 + j.1 - (f a).length = idx * I.1 + j.1 := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih idx (Nat.lt_of_succ_lt_succ hidx)
  have hres := haux (List.finRange I.1) i.1 (by simp)
  have hdef := SimpleGraph.encodeFinGraph_def I
  simp only [hdef]
  rw [hres]
  simp [f]

private lemma getD_encodeFinGraph_eq (I : SimpleGraph.FinGraph) {idx : ℕ}
    (hidx : idx < I.1 * I.1) :
    (SimpleGraph.encodeFinGraph I).getD idx false = true ↔
      I.2.Adj ⟨idx / I.1, Nat.div_lt_of_lt_mul hidx⟩
        ⟨idx % I.1, Nat.mod_lt idx (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx)⟩ := by
  have hpos : 0 < I.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx
  let i : Fin I.1 := ⟨idx / I.1, Nat.div_lt_of_lt_mul hidx⟩
  let j : Fin I.1 := ⟨idx % I.1, Nat.mod_lt idx hpos⟩
  have hmul : i.1 * I.1 + j.1 = idx := by
    dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx I.1
  have hklen : idx < (SimpleGraph.encodeFinGraph I).length := by
    rw [SimpleGraph.length_encodeFinGraph]; exact hidx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen, Option.getD_some]
  have hg := encodeFinGraph_getElem I i j
  simp only [hmul] at hg
  dsimp only [i, j] at hg
  rw [hg]
  simp

private lemma getD_encodeFinGraph_pair (I : SimpleGraph.FinGraph) (u v : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v.1) false = true ↔ I.2.Adj u v := by
  have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
  have hidx : u.1 * I.1 + v.1 < I.1 * I.1 := by nlinarith [u.2, v.2]
  have hdiv : (u.1 * I.1 + v.1) / I.1 = u.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.2, add_zero]
  have hmod : (u.1 * I.1 + v.1) % I.1 = v.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
  have hu : (⟨(u.1 * I.1 + v.1) / I.1, Nat.div_lt_of_lt_mul hidx⟩ : Fin I.1) = u := Fin.ext hdiv
  have hv : (⟨(u.1 * I.1 + v.1) % I.1, Nat.mod_lt _ hpos⟩ : Fin I.1) = v := Fin.ext hmod
  rw [getD_encodeFinGraph_eq I hidx, hu, hv]

private lemma getD_flatMap_const (n p : ℕ) (g : ℕ → List Bool) (hg : ∀ v, (g v).length = p)
    {v i : ℕ} (hv : v < n) (hi : i < p) :
    ((List.range n).flatMap g).getD (v * p + i) false = (g v).getD i false := by
  induction n with
  | zero => exact (Nat.not_lt_zero v hv).elim
  | succ n ih =>
    have hlen : ((List.range n).flatMap g).length = n * p := by
      rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hg a), List.map_const',
        List.length_range, List.sum_replicate, smul_eq_mul]
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases hvn : v < n
    · have hlt : v * p + i < ((List.range n).flatMap g).length := by rw [hlen]; nlinarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact ih hvn
    · obtain rfl : v = n := by omega
      have hge : ((List.range v).flatMap g).length ≤ v * p + i := by rw [hlen]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen,
        show v * p + i - v * p = i by omega, ← List.getD_eq_getElem?_getD]

private def decodeWitnessFamily (p n : ℕ) (w : List Bool) (i : Fin p) : Set (Fin n) :=
  {v : Fin n | w.getD (v.1 * p + i.1) false = true}

private noncomputable def encodeWitnessFamily (p n : ℕ) (V_fam : Fin p → Set (Fin n)) :
    List Bool := by
  classical
  exact (List.range n).flatMap fun v ↦
    (List.range p).map fun i ↦
      if hv : v < n then if hi : i < p then decide (⟨v, hv⟩ ∈ V_fam ⟨i, hi⟩) else false else false

private lemma length_encodeWitnessFamily (p n : ℕ) (V_fam : Fin p → Set (Fin n)) :
    (encodeWitnessFamily p n V_fam).length = n * p := by
  classical
  unfold encodeWitnessFamily
  rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ p) (fun _ _ ↦ by simp),
    List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]

private lemma decode_encodeWitnessFamily (p n : ℕ) (V_fam : Fin p → Set (Fin n)) :
    decodeWitnessFamily p n (encodeWitnessFamily p n V_fam) = V_fam := by
  classical
  funext i; ext v
  let g : ℕ → List Bool := fun u ↦ (List.range p).map fun j ↦
    if hu : u < n then if hj : j < p then decide (⟨u, hu⟩ ∈ V_fam ⟨j, hj⟩) else false else false
  have hg : ∀ u, (g u).length = p := fun _ ↦ by simp [g]
  change ((List.range n).flatMap g).getD (v.1 * p + i.1) false = true ↔ v ∈ V_fam i
  rw [getD_flatMap_const n p g hg v.2 i.2]
  have hi_len : i.1 < (g v.1).length := by rw [hg]; exact i.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
  simp [g, v.2, i.2]

private noncomputable abbrev VerEnc :=
  encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
private noncomputable abbrev VerEncU := encodeProdList VerEnc unaryUnit
private noncomputable abbrev VerEncUU := encodeProdList VerEncU unaryUnit
private noncomputable abbrev VerEncUUU := encodeProdList VerEncUU unaryUnit

private lemma ver_n : ComputableInPolyTime VerEnc unaryUnit (fun x ↦ x.1.1) :=
  pfst.comp computableInPolyTime_finGraphOrder
private lemma ver_nU : ComputableInPolyTime VerEncU unaryUnit (fun x ↦ x.1.1.1) :=
  pfst.comp ver_n
private lemma ver_wUU : ComputableInPolyTime VerEncUU (id : List Bool → List Bool)
    (fun x ↦ x.1.1.2) := pfst.comp (pfst.comp psnd)
private lemma ver_aUU : ComputableInPolyTime VerEncUU unaryUnit (fun x ↦ x.1.2) := pfst.comp psnd
private lemma ver_bUU : ComputableInPolyTime VerEncUU unaryUnit (fun x ↦ x.2) := psnd
private lemma ver_wUUU : ComputableInPolyTime VerEncUUU (id : List Bool → List Bool)
    (fun x ↦ x.1.1.1.2) := pfst.comp ver_wUU
private lemma ver_aUUU : ComputableInPolyTime VerEncUUU unaryUnit (fun x ↦ x.1.1.2) :=
  pfst.comp ver_aUU
private lemma ver_bUUU : ComputableInPolyTime VerEncUUU unaryUnit (fun x ↦ x.1.2) :=
  pfst.comp ver_bUU
private lemma ver_cUUU : ComputableInPolyTime VerEncUUU unaryUnit (fun x ↦ x.2) := psnd

private noncomputable def deltaConvexUnionCheck (p : ℕ)
    (q : SimpleGraph.FinGraph × List Bool) : Bool :=
  let I := q.1; let w := q.2; let Gbits := SimpleGraph.encodeFinGraph I
  ((List.range I.1).all fun v ↦ (List.range p).any fun i ↦ w.getD (v * p + i) false) &&
    (List.range Gbits.length).all fun e ↦
      (List.range I.1).all fun z ↦
        (List.range p).all fun i ↦
          !((((Gbits.getD e false && Gbits.getD ((e / I.1) * I.1 + z) false) &&
              Gbits.getD ((e % I.1) * I.1 + z) false) &&
              w.getD ((e / I.1) * p + i) false) && w.getD ((e % I.1) * p + i) false) ||
            w.getD (z * p + i) false

private lemma computableInPolyTime_deltaConvexUnionCheck (p : ℕ) :
    ComputableInPolyTime VerEnc encodeBool (deltaConvexUnionCheck p) := by
  have hG : ComputableInPolyTime VerEnc (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.encodeFinGraph x.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hL : ComputableInPolyTime VerEnc unaryUnit
      (fun x ↦ (SimpleGraph.encodeFinGraph x.1).length) :=
    pfst.comp (computableInPolyTime_length SimpleGraph.encodeFinGraph)
  have hG_U : ComputableInPolyTime VerEncU (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.encodeFinGraph x.1.1) := pfst.comp hG
  have hG_UU : ComputableInPolyTime VerEncUU (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.encodeFinGraph x.1.1.1) := pfst.comp hG_U
  have hG_UUU : ComputableInPolyTime VerEncUUU (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.encodeFinGraph x.1.1.1.1) := pfst.comp hG_UU
  have hN_UU : ComputableInPolyTime VerEncUU unaryUnit (fun x ↦ x.1.1.1.1) := pfst.comp ver_nU
  have hN_UUU : ComputableInPolyTime VerEncUUU unaryUnit (fun x ↦ x.1.1.1.1.1) := pfst.comp hN_UU
  have hUnion := ver_n.forall_lt
    ((pconst p).exists_lt (pgetD ver_wUU (padd (pmul ver_aUU (pconst p)) ver_bUU)))
  have hu := pdiv ver_aUUU hN_UUU
  have hv := pmod ver_aUUU hN_UUU
  have hTri := (((((pgetD hG_UUU ver_aUUU).and
      (pgetD hG_UUU (padd (pmul hu hN_UUU) ver_bUUU))).and
      (pgetD hG_UUU (padd (pmul hv hN_UUU) ver_bUUU))).and
      (pgetD ver_wUUU (padd (pmul hu (pconst p)) ver_cUUU))).and
      (pgetD ver_wUUU (padd (pmul hv (pconst p)) ver_cUUU))).not.or
    (pgetD ver_wUUU (padd (pmul ver_bUUU (pconst p)) ver_cUUU))
  exact (hUnion.and (hL.forall_lt (ver_nU.forall_lt ((pconst p).forall_lt hTri)))).of_eq
    fun _ ↦ rfl

private lemma deltaConvexUnionCheck_eq_true_iff (p : ℕ) (I : SimpleGraph.FinGraph)
    (w : List Bool) :
    deltaConvexUnionCheck p (I, w) = true ↔
      (⋃ i : Fin p, decodeWitnessFamily p I.1 w i) = Set.univ ∧
        ∀ i : Fin p, IsDeltaConvex I.2 (decodeWitnessFamily p I.1 w i) := by
  simp only [deltaConvexUnionCheck, SimpleGraph.length_encodeFinGraph, Bool.and_eq_true,
    List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun h ↦ Set.eq_univ_of_forall fun v ↦ ?_, fun huniv v hv ↦ ?_⟩
    · rcases h v.1 v.2 with ⟨i, hi, hbit⟩
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hbit⟩
    · rcases Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ (⟨v, hv⟩ : Fin I.1)) with ⟨i, hbit⟩
      exact ⟨i.1, i.2, hbit⟩
  · constructor
    · intro h i
      rw [isDeltaConvex_iff_forall_triangle]
      intro u v z hu hv huv huz hvz
      have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
      let e := u.1 * I.1 + v.1
      have he : e < I.1 * I.1 := by dsimp only [e]; nlinarith [u.2, v.2]
      have hdiv : e / I.1 = u.1 := by
        dsimp only [e]; rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.2, add_zero]
      have hmod : e % I.1 = v.1 := by
        dsimp only [e]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
      have h1 := (getD_encodeFinGraph_pair I u v).mpr huv
      have h2 := (getD_encodeFinGraph_pair I u z).mpr huz
      have h3 := (getD_encodeFinGraph_pair I v z).mpr hvz
      rcases h e he z.1 z.2 i.1 i.2 with
        ((((hf | hf) | hf) | hf) | hf) | htrue
      · rw [h1] at hf; exact Bool.noConfusion hf
      · rw [hdiv, h2] at hf; exact Bool.noConfusion hf
      · rw [hmod, h3] at hf; exact Bool.noConfusion hf
      · rw [hdiv] at hf; change u ∈ decodeWitnessFamily p I.1 w i at hu
        rw [hu] at hf; exact Bool.noConfusion hf
      · rw [hmod] at hf; change v ∈ decodeWitnessFamily p I.1 w i at hv
        rw [hv] at hf; exact Bool.noConfusion hf
      · exact htrue
    · intro hconv e he z hz i hi
      by_contra hneg; push Not at hneg; rcases hneg with ⟨hprem, hnotZ⟩
      have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hz
      let u : Fin I.1 := ⟨e / I.1, Nat.div_lt_of_lt_mul he⟩
      let v : Fin I.1 := ⟨e % I.1, Nat.mod_lt e hpos⟩
      have huv := (getD_encodeFinGraph_eq I he).mp (Bool.eq_true_of_ne_false hprem.1.1.1.1)
      have huz :=
        (getD_encodeFinGraph_pair I u ⟨z, hz⟩).mp (Bool.eq_true_of_ne_false hprem.1.1.1.2)
      have hvz := (getD_encodeFinGraph_pair I v ⟨z, hz⟩).mp (Bool.eq_true_of_ne_false hprem.1.1.2)
      exact hnotZ (isDeltaConvex_iff_forall_triangle.mp (hconv ⟨i, hi⟩)
        (Bool.eq_true_of_ne_false hprem.1.2) (Bool.eq_true_of_ne_false hprem.2) huv huz hvz)

/-- For every `p : ℕ`, **Convex `p`-Cover** (`convexPCoverLanguage p`) belongs to
`Computability.InNP SimpleGraph.encodeFinGraph`. -/
theorem convexPCoverLanguage_inNP (p : ℕ) :
    InNP SimpleGraph.encodeFinGraph (convexPCoverLanguage p) := by
  have hOther := (pconst p).forall_lt
    ((peq ver_cUUU ver_aUUU).or (pgetD ver_wUUU (padd (pmul ver_bUUU (pconst p)) ver_cUUU)).not)
  have hPriv := (pconst p).forall_lt
    (ver_nU.exists_lt ((pgetD ver_wUU (padd (pmul ver_bUU (pconst p)) ver_aUU)).and hOther))
  refine inNP_iff.mpr ⟨Polynomial.C p * Polynomial.X, _,
    (computableInPolyTime_deltaConvexUnionCheck p).and hPriv, fun I ↦ ?_⟩
  simp only [mem_convexPCoverLanguage_iff, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, SimpleGraph.length_encodeFinGraph, Bool.and_eq_true,
    deltaConvexUnionCheck_eq_true_iff]
  constructor
  · rintro ⟨V_fam, hcov⟩
    let w := encodeWitnessFamily p I.1 V_fam
    have hdec : decodeWitnessFamily p I.1 w = V_fam := decode_encodeWitnessFamily p I.1 V_fam
    have hget : ∀ (u : Fin I.1) (j : Fin p),
        w.getD (u.1 * p + j.1) false = true ↔ u ∈ V_fam j := fun u j ↦ by rw [← hdec]; rfl
    refine ⟨w, ?_, ?_⟩
    · rw [length_encodeWitnessFamily, Nat.mul_comm]
      exact Nat.mul_le_mul_left p (Nat.le_mul_self I.1)
    · rw [hdec]
      refine ⟨⟨(isDeltaConvexCover_iff.mp hcov).2.1, (isDeltaConvexCover_iff.mp hcov).1⟩, ?_⟩
      simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      intro i hi
      rcases hcov.exists_mem_not_mem_other ⟨i, hi⟩ with ⟨v, hvi, hnot⟩
      refine ⟨v.1, v.2, (hget v ⟨i, hi⟩).mpr hvi, fun j hj ↦ ?_⟩
      by_cases hji : j = i
      · exact Or.inl hji
      · exact Or.inr (Bool.eq_false_iff.mpr fun ht ↦
          hnot ⟨j, hj⟩ (fun heq ↦ hji (congrArg Fin.val heq)) ((hget v ⟨j, hj⟩).mp ht))
  · rintro ⟨w, -, ⟨⟨huniv, hconv⟩, hpriv⟩⟩
    refine ⟨decodeWitnessFamily p I.1 w,
      isDeltaConvexCover_iff.mpr ⟨hconv, huniv, fun i hsub ↦ ?_⟩⟩
    simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpriv
    rcases hpriv i.1 i.2 with ⟨v, hv, hvi, hother⟩
    have hvi_mem : (⟨v, hv⟩ : Fin I.1) ∈ decodeWitnessFamily p I.1 w i := hvi
    rcases Set.mem_iUnion₂.mp (hsub hvi_mem) with ⟨j, hji, hvj⟩
    rcases hother j.1 j.2 with heq | hfalse
    · exact hji (Fin.ext heq)
    · change w.getD (v * p + j.1) false = true at hvj
      rw [hfalse] at hvj; exact Bool.noConfusion hvj

/-- For every `p : ℕ`, **Convex `p`-Partition** (`convexPPartitionLanguage p`) belongs to
`Computability.InNP SimpleGraph.encodeFinGraph`. -/
theorem convexPPartitionLanguage_inNP (p : ℕ) :
    InNP SimpleGraph.encodeFinGraph (convexPPartitionLanguage p) := by
  have hNonempty := (pconst p).forall_lt
    (ver_nU.exists_lt (pgetD ver_wUU (padd (pmul ver_bUU (pconst p)) ver_aUU)))
  have hDisjBody := (peq ver_bUUU ver_cUUU).or
    ((pgetD ver_wUUU (padd (pmul ver_aUUU (pconst p)) ver_bUUU)).and
      (pgetD ver_wUUU (padd (pmul ver_aUUU (pconst p)) ver_cUUU))).not
  have hDisj := ver_n.forall_lt ((pconst p).forall_lt ((pconst p).forall_lt hDisjBody))
  refine inNP_iff.mpr ⟨Polynomial.C p * Polynomial.X, _,
    ((computableInPolyTime_deltaConvexUnionCheck p).and hNonempty).and hDisj, fun I ↦ ?_⟩
  simp only [mem_convexPPartitionLanguage_iff, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, SimpleGraph.length_encodeFinGraph, Bool.and_eq_true,
    deltaConvexUnionCheck_eq_true_iff]
  constructor
  · rintro ⟨V_fam, hpart⟩
    rcases isDeltaConvexPartition_iff.mp hpart with ⟨hconv, hne, hdisj, huniv⟩
    let w := encodeWitnessFamily p I.1 V_fam
    have hdec : decodeWitnessFamily p I.1 w = V_fam := decode_encodeWitnessFamily p I.1 V_fam
    have hget : ∀ (u : Fin I.1) (j : Fin p),
        w.getD (u.1 * p + j.1) false = true ↔ u ∈ V_fam j := fun u j ↦ by rw [← hdec]; rfl
    refine ⟨w, ?_, ⟨⟨⟨hdec ▸ huniv, hdec ▸ hconv⟩, ?_⟩, ?_⟩⟩
    · rw [length_encodeWitnessFamily, Nat.mul_comm]
      exact Nat.mul_le_mul_left p (Nat.le_mul_self I.1)
    · simp only [List.all_eq_true, List.any_eq_true, List.mem_range]
      intro i hi
      rcases hne ⟨i, hi⟩ with ⟨v, hvi⟩
      exact ⟨v.1, v.2, (hget v ⟨i, hi⟩).mpr hvi⟩
    · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.and_eq_false_iff]
      intro v hv i hi j hj
      by_cases hij : i = j
      · exact Or.inl hij
      · right; by_contra hboth; push Not at hboth
        exact Set.disjoint_left.mp (hdisj fun heq ↦ hij (congrArg Fin.val heq))
          ((hget ⟨v, hv⟩ ⟨i, hi⟩).mp (Bool.eq_true_of_ne_false hboth.1))
          ((hget ⟨v, hv⟩ ⟨j, hj⟩).mp (Bool.eq_true_of_ne_false hboth.2))
  · rintro ⟨w, -, ⟨⟨⟨huniv, hconv⟩, hne⟩, hdisj⟩⟩
    refine ⟨decodeWitnessFamily p I.1 w, isDeltaConvexPartition_iff.mpr ⟨hconv, ?_, ?_, huniv⟩⟩
    · simp only [List.all_eq_true, List.any_eq_true, List.mem_range] at hne
      exact fun i ↦ let ⟨v, hv, hvi⟩ := hne i.1 i.2; ⟨⟨v, hv⟩, hvi⟩
    · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.and_eq_false_iff] at hdisj
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro v hvi hvj
      rcases hdisj v.1 v.2 i.1 i.2 j.1 j.2 with heq | (hfi | hfj)
      · exact hij (Fin.ext heq)
      · change w.getD (v.1 * p + i.1) false = true at hvi
        rw [hfi] at hvi; exact Bool.noConfusion hvi
      · change w.getD (v.1 * p + j.1) false = true at hvj
        rw [hfj] at hvj; exact Bool.noConfusion hvj

/-! ### Section 3: Universal-Apex Reduction on Connected Graphs and Boundary Counterexamples -/

section UniversalApex

variable {V : Type*}

/-- The simple graph `G ∨ {u}` on `Option V` obtained from `G : SimpleGraph V` by adjoining one
new universal vertex `none` adjacent to every `some v` (`v : V`). -/
def addUniversalApex (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨fun a b hab ↦ by cases a <;> cases b <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun a ha ↦ by cases a <;> simp_all⟩

/-- Definitional expansion of adjacency in `addUniversalApex G`. -/
theorem addUniversalApex_def (G : SimpleGraph V) (a b : Option V) :
    (addUniversalApex G).Adj a b = match a, b with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some u, some v => G.Adj u v := by rfl

/-- The adjoined universal vertex `none` is not adjacent to itself in `addUniversalApex G`. -/
theorem addUniversalApex_adj_none_none (G : SimpleGraph V) :
    ¬ (addUniversalApex G).Adj none none := by
  rw [addUniversalApex_def]; exact id

@[simp]
theorem addUniversalApex_adj_none_some (G : SimpleGraph V) (v : V) :
    (addUniversalApex G).Adj none (some v) := by
  rw [addUniversalApex_def]; trivial

@[simp]
theorem addUniversalApex_adj_some_none (G : SimpleGraph V) (v : V) :
    (addUniversalApex G).Adj (some v) none := by
  rw [addUniversalApex_def]; trivial

@[simp, grind =]
theorem addUniversalApex_adj_some_some (G : SimpleGraph V) (u v : V) :
    (addUniversalApex G).Adj (some u) (some v) ↔ G.Adj u v := by
  rw [addUniversalApex_def]

private lemma mem_some_of_walk_addUniversalApex {G : SimpleGraph V} {S : Set (Option V)}
    (hS : IsDeltaConvex (addUniversalApex G) S) (hu : none ∈ S) {x y : V} (p : G.Walk x y)
    (hx : some x ∈ S) : some y ∈ S := by
  induction p with
  | nil => exact hx
  | @cons a b _ hadj _ ih =>
    exact ih (isDeltaConvex_iff_forall_triangle.mp hS hx hu (addUniversalApex_adj_some_none G a)
      ((addUniversalApex_adj_some_some G a b).mpr hadj) (addUniversalApex_adj_none_some G b))

/-- If `G` is connected and `V_fam` is a $\Delta$-convex `p`-cover of `addUniversalApex G` with
`2 ≤ p`, then every part `V_fam j` is an independent set in `addUniversalApex G`. -/
theorem isIndepSet_part_of_isDeltaConvexCover_addUniversalApex {G : SimpleGraph V}
    (hconn : G.Connected) {p : ℕ} (hp : 2 ≤ p) {V_fam : Fin p → Set (Option V)}
    (hcov : IsDeltaConvexCover (addUniversalApex G) p V_fam) (j : Fin p) :
    (addUniversalApex G).IsIndepSet (V_fam j) := by
  intro a ha b hb _ hadj
  have hconv : IsDeltaConvex (addUniversalApex G) (V_fam j) :=
    (isDeltaConvexCover_iff.mp hcov).1 j
  have hnone : none ∈ V_fam j := by
    cases a with
    | none => exact ha
    | some u =>
      cases b with
      | none => exact hb
      | some v =>
        exact isDeltaConvex_iff_forall_triangle.mp hconv ha hb hadj
          (addUniversalApex_adj_some_none G u) (addUniversalApex_adj_some_none G v)
  have hex_some : ∃ v' : V, some v' ∈ V_fam j := by
    cases a with
    | none =>
      cases b with
      | none => exact False.elim (addUniversalApex_adj_none_none G hadj)
      | some v => exact ⟨v, hb⟩
    | some u => exact ⟨u, ha⟩
  rcases hex_some with ⟨v', hv'⟩
  rcases Set.exists_of_ssubset (hcov.ssubset_univ hp j) with ⟨y, -, hynot⟩
  cases y with
  | none => exact hynot hnone
  | some w =>
    rcases hconn v' w with ⟨walk⟩
    exact hynot (mem_some_of_walk_addUniversalApex hconv hnone walk hv')

/-- Every $\Delta$-convex `p`-cover of a graph `H` whose parts are all independent sets can be
refined (preserving each part's private vertex) to a $\Delta$-convex `p`-partition of `H` into
independent sets. -/
theorem exists_isDeltaConvexPartition_of_isDeltaConvexCover_indep {W : Type*} {H : SimpleGraph W}
    {p : ℕ} {V_fam : Fin p → Set W} (hcov : IsDeltaConvexCover H p V_fam)
    (hind : ∀ j, H.IsIndepSet (V_fam j)) :
    ∃ V_part : Fin p → Set W,
      (∀ j, V_part j ⊆ V_fam j) ∧ (∀ j, H.IsIndepSet (V_part j)) ∧
        IsDeltaConvexPartition H p V_part := by
  classical
  have huniv := (isDeltaConvexCover_iff.mp hcov).2.1
  have hex : ∀ w : W, ∃ j : Fin p, w ∈ V_fam j := fun w ↦
    Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ w)
  let owner : W → Fin p := fun w ↦ Classical.choose (hex w)
  have howner_mem : ∀ w : W, w ∈ V_fam (owner w) := fun w ↦ Classical.choose_spec (hex w)
  let V_part : Fin p → Set W := fun j ↦ {w : W | owner w = j}
  have hsub : ∀ j, V_part j ⊆ V_fam j := fun _ _ hw ↦ hw ▸ howner_mem _
  have hind' : ∀ j, H.IsIndepSet (V_part j) := fun j ↦ (hind j).mono (hsub j)
  refine ⟨V_part, hsub, hind', isDeltaConvexPartition_iff.mpr
    ⟨fun j ↦ isDeltaConvex_of_isIndepSet (hind' j), ?_, ?_, ?_⟩⟩
  · intro j
    rcases hcov.exists_mem_not_mem_other j with ⟨x, -, hxnot⟩
    exact ⟨x, Classical.byContradiction fun hne ↦ hxnot (owner x) hne (howner_mem x)⟩
  · exact fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hwi hwj ↦ hij (hwi.symm.trans hwj)
  · ext w; simp [V_part]

private lemma exists_surjective_coloring {G : SimpleGraph V} [Fintype V] {k : ℕ}
    (hcard : k ≤ Fintype.card V) (hc : G.Colorable k) :
    ∃ c : G.Coloring (Fin k), Surjective c := by
  classical
  have hstep : ∀ m : ℕ, ∀ c : G.Coloring (Fin k), k - (Finset.univ.image c).card ≤ m →
      ∃ c' : G.Coloring (Fin k), Surjective c' := by
    intro m; induction m with
    | zero =>
      intro c hm
      have hge : (Finset.univ : Finset (Fin k)).card ≤ (Finset.univ.image c).card := by
        rw [Finset.card_fin]; omega
      have himg : Finset.univ.image c = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hge
      refine ⟨c, fun r ↦ ?_⟩
      rcases Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ r) with ⟨v, -, hvr⟩
      exact ⟨v, hvr⟩
    | succ m ih =>
      intro c hm
      by_cases hfull : (Finset.univ.image c).card = k
      · exact ih c (by omega)
      · have hle : (Finset.univ.image c).card ≤ k := by
          simpa using Finset.card_le_univ (Finset.univ.image c)
        have hsub : ¬ (Finset.univ : Finset (Fin k)) ⊆ Finset.univ.image c := fun hs ↦ by
          have hge := Finset.card_le_card hs; simp only [Finset.card_fin] at hge
          omega
        rcases Finset.not_subset.mp hsub with ⟨r, -, hr_not⟩
        have hnot_inj : ¬ Injective c := fun hinj ↦ by
          have hci : (Finset.univ.image c).card = Fintype.card V := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
          omega
        simp only [Injective, not_forall] at hnot_inj
        rcases hnot_inj with ⟨x, y, hxy_eq, hxy_ne⟩
        let f : V → Fin k := fun z ↦ if z = x then r else c z
        have hvalid : ∀ {a b : V}, G.Adj a b → f a ≠ f b := by
          intro a b hab hfab; dsimp only [f] at hfab
          split_ifs at hfab with hax hbx
          · exact hab.ne (hax.trans hbx.symm)
          · exact hr_not (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hfab.symm⟩)
          · exact hr_not (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hfab⟩)
          · exact c.valid hab hfab
        let c' : G.Coloring (Fin k) := SimpleGraph.Coloring.mk f hvalid
        have hsub_ins : insert r (Finset.univ.image c) ⊆ Finset.univ.image c' := by
          intro s hs
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hs ⊢
          rcases hs with rfl | ⟨z, rfl⟩
          · refine ⟨x, ?_⟩
            change f x = s
            simp [f]
          · by_cases hzx : z = x
            · refine ⟨y, ?_⟩
              have hyx : y ≠ x := Ne.symm hxy_ne
              change f y = c z
              simp [f, hyx, hzx, hxy_eq]
            · refine ⟨z, ?_⟩
              change f z = c z
              simp [f, hzx]
        have hcard_lt : (Finset.univ.image c).card + 1 ≤ (Finset.univ.image c').card := by
          simpa [Finset.card_insert_of_notMem hr_not] using Finset.card_le_card hsub_ins
        exact ih c' (by omega)
  rcases hc with ⟨c⟩
  exact hstep (k - (Finset.univ.image c).card) c le_rfl

/-- On any connected finite graph `G` of order at least `k` (`1 ≤ k`), `G` is `k`-colorable if and
only if `addUniversalApex G` admits a $\Delta$-convex `(k + 1)`-cover. -/
theorem colorable_iff_isDeltaConvexCover_addUniversalApex {G : SimpleGraph V} [Fintype V]
    (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) (hcard : k ≤ Fintype.card V) :
    G.Colorable k ↔
      ∃ V_fam : Fin (k + 1) → Set (Option V),
        IsDeltaConvexCover (addUniversalApex G) (k + 1) V_fam := by
  classical
  constructor
  · intro hc
    rcases exists_surjective_coloring hcard hc with ⟨c, hsurj⟩
    let V_fam : Fin (k + 1) → Set (Option V) := fun i ↦
      if hi : i.1 < k then some '' (c ⁻¹' {⟨i.1, hi⟩}) else {none}
    refine ⟨V_fam, (isDeltaConvexPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩).isDeltaConvexCover⟩
    · intro i; apply isDeltaConvex_of_isIndepSet; dsimp only [V_fam]; split_ifs with hi
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ hadj
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu hv
        exact c.valid ((addUniversalApex_adj_some_some G u v).mp hadj) (hu.trans hv.symm)
      · exact fun _ ha _ hb hne _ ↦ hne (ha.trans hb.symm)
    · intro i; dsimp only [V_fam]; split_ifs with hi
      · rcases hsurj ⟨i.1, hi⟩ with ⟨v, hv⟩; exact ⟨some v, v, hv, rfl⟩
      · exact ⟨none, rfl⟩
    · intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro w hwi hwj
      dsimp only [V_fam] at hwi hwj; split_ifs at hwi hwj with hi hj
      · rcases hwi with ⟨u, hu, rfl⟩; rcases hwj with ⟨v, hv, heq⟩; cases heq
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu hv
        exact hij (Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hu.symm.trans hv)))
      · rcases hwi with ⟨u, -, heq⟩; rw [Set.mem_singleton_iff] at hwj
        exact nomatch heq.trans hwj
      · rcases hwj with ⟨v, -, heq⟩; rw [Set.mem_singleton_iff] at hwi
        exact nomatch heq.trans hwi
      · exact hij (Fin.ext (by omega))
    · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases w with
      | none => exact ⟨Fin.last k, by simp [V_fam]⟩
      | some v => exact ⟨(c v).castSucc, by simp [V_fam, (c v).2]⟩
  · rintro ⟨V_fam, hcov⟩
    have hind := isIndepSet_part_of_isDeltaConvexCover_addUniversalApex hconn (by omega) hcov
    rcases exists_isDeltaConvexPartition_of_isDeltaConvexCover_indep hcov hind with
      ⟨V_part, -, hind_part, hpart⟩
    have huniv := (isDeltaConvexPartition_iff.mp hpart).2.2.2
    rcases Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ none) with ⟨ju, hju⟩
    have hex_v : ∀ v : V, ∃ j : Fin (k + 1), some v ∈ V_part j := fun v ↦
      Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ (some v))
    let idxOf : V → Fin (k + 1) := fun v ↦ Classical.choose (hex_v v)
    have hidx_mem : ∀ v : V, some v ∈ V_part (idxOf v) := fun v ↦ Classical.choose_spec (hex_v v)
    have hidx_ne : ∀ v : V, idxOf v ≠ ju := fun v heq ↦
      have hmem_ju : some v ∈ V_part ju := heq ▸ hidx_mem v
      hind_part ju hju hmem_ju (fun h ↦ nomatch h) (addUniversalApex_adj_none_some G v)
    let S : Finset (Fin (k + 1)) := Finset.univ.erase ju
    have hScard : Fintype.card S = k := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ ju), Finset.card_fin]; omega
    let e : S ≃ Fin k := Fintype.equivFinOfCardEq hScard
    refine ⟨SimpleGraph.Coloring.mk
      (fun v ↦ e ⟨idxOf v, Finset.mem_erase.mpr ⟨hidx_ne v, Finset.mem_univ _⟩⟩)
      fun {u v} huv heq ↦ ?_⟩
    have hidx_eq : idxOf u = idxOf v := congrArg Subtype.val (e.injective heq)
    exact hind_part (idxOf u) (hidx_mem u) (hidx_eq ▸ hidx_mem v)
      (fun hs ↦ huv.ne (Option.some.inj hs)) ((addUniversalApex_adj_some_some G u v).mpr huv)

/-- On any connected finite graph `G` of order at least `k` (`1 ≤ k`), `G` is `k`-colorable if and
only if `addUniversalApex G` admits a $\Delta$-convex `(k + 1)`-partition. -/
theorem colorable_iff_isDeltaConvexPartition_addUniversalApex {G : SimpleGraph V} [Fintype V]
    (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) (hcard : k ≤ Fintype.card V) :
    G.Colorable k ↔
      ∃ V_fam : Fin (k + 1) → Set (Option V),
        IsDeltaConvexPartition (addUniversalApex G) (k + 1) V_fam := by
  refine ⟨fun hc ↦ ?_, fun ⟨V_fam, hpart⟩ ↦
    (colorable_iff_isDeltaConvexCover_addUniversalApex hconn hk hcard).mpr
      ⟨V_fam, hpart.isDeltaConvexCover⟩⟩
  rcases (colorable_iff_isDeltaConvexCover_addUniversalApex hconn hk hcard).mp hc with
    ⟨V_fam, hcov⟩
  rcases exists_isDeltaConvexPartition_of_isDeltaConvexCover_indep hcov
    (isIndepSet_part_of_isDeltaConvexCover_addUniversalApex hconn (by omega) hcov) with
    ⟨V_part, -, -, hpart⟩
  exact ⟨V_part, hpart⟩

/-- Boundary witness for $|V(G)| < k$: $K_2$ (`⊤ : SimpleGraph (Fin 2)`) is connected, nontrivial,
and $3$-colorable, yet `addUniversalApex ⊤` ($K_3$ on `Option (Fin 2)`) admits no $\Delta$-convex
$4$-cover. -/
theorem colorable_three_and_not_cover_four_k2 :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (⊤ : SimpleGraph (Fin 2)).Colorable 3 ∧
      ¬ ∃ V_fam : Fin 4 → Set (Option (Fin 2)),
          IsDeltaConvexCover (addUniversalApex (⊤ : SimpleGraph (Fin 2))) 4 V_fam := by
  refine ⟨SimpleGraph.connected_top,
    (SimpleGraph.selfColoring ⊤).colorable.mono (by decide), ?_⟩
  rintro ⟨V_fam, hcov⟩
  choose f hf using fun i : Fin 4 ↦ hcov.exists_mem_not_mem_other i
  have hinj : Injective f := fun i j hij ↦
    Classical.byContradiction fun hne ↦ (hf i).2 j (Ne.symm hne) (hij ▸ (hf j).1)
  have hle := Fintype.card_le_of_injective f hinj
  simp at hle

/-- Disconnected counterexample graph $K_4 \sqcup \overline{K_3}$ on `Fin 7`: vertices
`0, 1, 2, 3` form a $4$-clique and vertices `4, 5, 6` are isolated. -/
def disconnectedCounterexampleGraph : SimpleGraph (Fin 7) where
  Adj u v := u.1 < 4 ∧ v.1 < 4 ∧ u ≠ v
  symm := ⟨fun _ _ ⟨hu, hv, hne⟩ ↦ ⟨hv, hu, Ne.symm hne⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne⟩ ↦ hne rfl⟩

/-- Definitional expansion of `disconnectedCounterexampleGraph`. -/
theorem disconnectedCounterexampleGraph_def (u v : Fin 7) :
    disconnectedCounterexampleGraph.Adj u v = (u.1 < 4 ∧ v.1 < 4 ∧ u ≠ v) := by rfl

@[simp, grind =]
theorem disconnectedCounterexampleGraph_adj_iff (u v : Fin 7) :
    disconnectedCounterexampleGraph.Adj u v ↔ u.1 < 4 ∧ v.1 < 4 ∧ u ≠ v := by rfl

/-- Boundary witness without connectivity preprocessing: `disconnectedCounterexampleGraph`
($K_4 \sqcup \overline{K_3}$) is not $3$-colorable, yet `addUniversalApex` applied to it admits a
$\Delta$-convex $4$-partition (and hence a $\Delta$-convex $4$-cover). -/
theorem not_colorable_three_and_partition_four_disconnected :
    ¬ disconnectedCounterexampleGraph.Colorable 3 ∧
      ∃ V_fam : Fin 4 → Set (Option (Fin 7)),
        IsDeltaConvexPartition (addUniversalApex disconnectedCounterexampleGraph) 4 V_fam := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · let emb : Fin 4 → Fin 7 := fun i ↦ ⟨i.1, by omega⟩
    have h4 := hc.card_le_of_pairwise_adj emb fun i j hij ↦ by
      dsimp only
      rw [disconnectedCounterexampleGraph_adj_iff]
      exact ⟨i.2, j.2, fun heq ↦ hij (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) heq))⟩
    simp at h4
  · let V_fam : Fin 4 → Set (Option (Fin 7)) := fun i ↦ match i.1 with
      | 0 => {w | match w with | none => True | some v => v.1 < 4}
      | 1 => {some ⟨4, by omega⟩}
      | 2 => {some ⟨5, by omega⟩}
      | _ => {some ⟨6, by omega⟩}
    refine ⟨V_fam, isDeltaConvexPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i; fin_cases i
      · rw [isDeltaConvex_iff_forall_triangle]
        intro a b c _ _ hab hac hbc
        cases c with
        | none => trivial
        | some vc =>
          change vc.1 < 4
          by_contra hge
          cases a with
          | none =>
            cases b with
            | none => exact addUniversalApex_adj_none_none _ hab
            | some _ =>
              rw [addUniversalApex_adj_some_some, disconnectedCounterexampleGraph_adj_iff] at hbc
              exact hge hbc.2.1
          | some _ =>
            rw [addUniversalApex_adj_some_some, disconnectedCounterexampleGraph_adj_iff] at hac
            exact hge hac.2.1
      · exact isDeltaConvex_singleton _ _
      · exact isDeltaConvex_singleton _ _
      · exact isDeltaConvex_singleton _ _
    · intro i; fin_cases i
      · exact ⟨none, trivial⟩
      · exact ⟨some ⟨4, by omega⟩, rfl⟩
      · exact ⟨some ⟨5, by omega⟩, rfl⟩
      · exact ⟨some ⟨6, by omega⟩, rfl⟩
    · intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro w hwi hwj
      fin_cases i <;> fin_cases j <;> simp_all [V_fam]
    · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases w with
      | none => exact ⟨0, trivial⟩
      | some v =>
        fin_cases v
        · exact ⟨0, by simp [V_fam]⟩
        · exact ⟨0, by simp [V_fam]⟩
        · exact ⟨0, by simp [V_fam]⟩
        · exact ⟨0, by simp [V_fam]⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩

end UniversalApex

/-! ### Section 4: Polynomial-Time Karp Reduction and $\mathrm{NP}$-Completeness ($p \ge 4$) -/

/-- Connectivity-and-palette preprocessing gadget $\widehat{G}_k(I)$ on `2 * I.1 + k` vertices for
`I = ⟨n, G⟩`: original vertices `0 .. n - 1`, subdivision vertices `n .. 2 * n - 1` adjacent to
`v` and `2 * n`, and a `k`-clique on `2 * n .. 2 * n + k - 1`. -/
@[expose]
def connectifyFinGraph (k : ℕ) (I : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  ⟨2 * I.1 + k,
    { Adj := fun a b ↦
        (∃ (ha : a.1 < I.1) (hb : b.1 < I.1), I.2.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
          (a.1 < I.1 ∧ b.1 = I.1 + a.1) ∨ (b.1 < I.1 ∧ a.1 = I.1 + b.1) ∨
          (0 < k ∧ ((I.1 ≤ a.1 ∧ a.1 < 2 * I.1 ∧ b.1 = 2 * I.1) ∨
            (I.1 ≤ b.1 ∧ b.1 < 2 * I.1 ∧ a.1 = 2 * I.1))) ∨
          (2 * I.1 ≤ a.1 ∧ 2 * I.1 ≤ b.1 ∧ a ≠ b)
      symm := ⟨fun _ _ hab ↦ by
        rcases hab with ⟨ha, hb, hadj⟩ | h1 | h2 | ⟨hk, h3 | h4⟩ | ⟨ha, hb, hne⟩
        · exact Or.inl ⟨hb, ha, hadj.symm⟩
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, Or.inr h3⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, Or.inl h4⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, ha, Ne.symm hne⟩)))⟩
      loopless := ⟨fun _ ha ↦ by
        rcases ha with ⟨_, _, hadj⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ | ⟨_, _, hne⟩
        · exact I.2.loopless.irrefl _ hadj
        · omega
        · omega
        · omega
        · omega
        · exact hne rfl⟩ }⟩

/-- Definitional expansion of `connectifyFinGraph`. -/
theorem connectifyFinGraph_def (k : ℕ) (I : SimpleGraph.FinGraph) :
    (connectifyFinGraph k I).1 = 2 * I.1 + k ∧
      ∀ a b : Fin (2 * I.1 + k), (connectifyFinGraph k I).2.Adj a b ↔
        (∃ (ha : a.1 < I.1) (hb : b.1 < I.1), I.2.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
          (a.1 < I.1 ∧ b.1 = I.1 + a.1) ∨ (b.1 < I.1 ∧ a.1 = I.1 + b.1) ∨
          (0 < k ∧ ((I.1 ≤ a.1 ∧ a.1 < 2 * I.1 ∧ b.1 = 2 * I.1) ∨
            (I.1 ≤ b.1 ∧ b.1 < 2 * I.1 ∧ a.1 = 2 * I.1))) ∨
          (2 * I.1 ≤ a.1 ∧ 2 * I.1 ≤ b.1 ∧ a ≠ b) := ⟨rfl, fun _ _ ↦ Iff.rfl⟩

@[simp, grind =]
theorem connectifyFinGraph_fst (k : ℕ) (I : SimpleGraph.FinGraph) :
    (connectifyFinGraph k I).1 = 2 * I.1 + k := rfl

/-- Explicit adjacency characterization for `connectifyFinGraph k I`. -/
theorem connectifyFinGraph_adj_iff (k : ℕ) (I : SimpleGraph.FinGraph)
    (a b : Fin (2 * I.1 + k)) :
    (connectifyFinGraph k I).2.Adj a b ↔
      (∃ (ha : a.1 < I.1) (hb : b.1 < I.1), I.2.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
        (a.1 < I.1 ∧ b.1 = I.1 + a.1) ∨ (b.1 < I.1 ∧ a.1 = I.1 + b.1) ∨
        (0 < k ∧ ((I.1 ≤ a.1 ∧ a.1 < 2 * I.1 ∧ b.1 = 2 * I.1) ∨
          (I.1 ≤ b.1 ∧ b.1 < 2 * I.1 ∧ a.1 = 2 * I.1))) ∨
        (2 * I.1 ≤ a.1 ∧ 2 * I.1 ≤ b.1 ∧ a ≠ b) := Iff.rfl

/-- For every `k ≥ 1` and every `I : SimpleGraph.FinGraph`, `(connectifyFinGraph k I).2` is
connected. -/
theorem connected_connectifyFinGraph {k : ℕ} (hk : 1 ≤ k) (I : SimpleGraph.FinGraph) :
    (connectifyFinGraph k I).2.Connected := by
  let p₀ : Fin (2 * I.1 + k) := ⟨2 * I.1, by omega⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨p₀, fun w ↦ ?_⟩
  by_cases hw1 : w.1 < I.1
  · let xw : Fin (2 * I.1 + k) := ⟨I.1 + w.1, by omega⟩
    have h1 : (connectifyFinGraph k I).2.Adj p₀ xw :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,
        Or.inr ⟨by simp [xw], by simp [xw]; omega, rfl⟩⟩)))
    have h2 : (connectifyFinGraph k I).2.Adj xw w := Or.inr (Or.inr (Or.inl ⟨hw1, rfl⟩))
    exact h1.reachable.trans h2.reachable
  · by_cases hw2 : w.1 < 2 * I.1
    · exact SimpleGraph.Adj.reachable
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr ⟨by omega, hw2, rfl⟩⟩))))
    · by_cases hwp : w = p₀
      · exact hwp ▸ SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨le_rfl, by omega, Ne.symm hwp⟩))))

/-- For every `k ≥ 3` and every `I : SimpleGraph.FinGraph`, `connectifyFinGraph k I` is
`k`-colorable if and only if `I` is `k`-colorable. -/
theorem colorable_connectifyFinGraph_iff {k : ℕ} (hk : 3 ≤ k) (I : SimpleGraph.FinGraph) :
    (connectifyFinGraph k I).2.Colorable k ↔ I.2.Colorable k := by
  constructor
  · rintro ⟨C⟩
    exact ⟨SimpleGraph.Coloring.mk
      (fun u : Fin I.1 ↦ C ⟨u.1, by have := u.2; simp only [connectifyFinGraph_fst]; omega⟩)
      fun {u v} huv heq ↦ C.valid (Or.inl ⟨u.2, v.2, huv⟩) heq⟩
  · rintro ⟨C⟩
    let col : Fin (2 * I.1 + k) → Fin k := fun w ↦
      if hw1 : w.1 < I.1 then C ⟨w.1, hw1⟩
      else if hw2 : w.1 < 2 * I.1 then
        if (C ⟨w.1 - I.1, by omega⟩).1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      else ⟨w.1 - 2 * I.1, by omega⟩
    refine ⟨SimpleGraph.Coloring.mk col fun {a b} hadj heq ↦ ?_⟩
    rcases hadj with ⟨ha, hb, hab⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ |
      ⟨_, ⟨ha1, ha2, hb⟩ | ⟨hb1, hb2, ha⟩⟩ | ⟨ha, hb, hne⟩
    · dsimp only [col] at heq; simp only [ha, hb, ↓reduceDIte] at heq; exact C.valid hab heq
    · have hb1 : ¬ b.1 < I.1 := by omega
      have hb2 : b.1 < 2 * I.1 := by omega
      have hba : (⟨b.1 - I.1, by omega⟩ : Fin I.1) = ⟨a.1, ha⟩ := Fin.ext (by simp [hb])
      have hca : col a = C ⟨a.1, ha⟩ := by simp only [col, ha, ↓reduceDIte]
      have hcb : col b =
          if (C ⟨b.1 - I.1, by omega⟩).1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩ := by
        simp only [col, hb1, hb2, ↓reduceDIte]
      rw [hba] at hcb
      rw [hca, hcb] at heq
      split_ifs at heq with hc1
      · have hval := congrArg Fin.val heq; simp only at hval; omega
      · have hval := congrArg Fin.val heq; simp only at hval; exact hc1 hval
    · have ha1 : ¬ a.1 < I.1 := by omega
      have ha2 : a.1 < 2 * I.1 := by omega
      have hab' : (⟨a.1 - I.1, by omega⟩ : Fin I.1) = ⟨b.1, hb⟩ := Fin.ext (by simp [ha])
      have hca : col a =
          if (C ⟨a.1 - I.1, by omega⟩).1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩ := by
        simp only [col, ha1, ha2, ↓reduceDIte]
      have hcb : col b = C ⟨b.1, hb⟩ := by simp only [col, hb, ↓reduceDIte]
      rw [hab'] at hca
      rw [hca, hcb] at heq
      split_ifs at heq with hc1
      · have hval := congrArg Fin.val heq; simp only at hval; omega
      · have hval := congrArg Fin.val heq; simp only at hval; exact hc1 hval.symm
    · have ha_not : ¬ a.1 < I.1 := by omega
      have hb1 : ¬ b.1 < I.1 := by omega
      have hb2 : ¬ b.1 < 2 * I.1 := by omega
      have hca : col a =
          if (C ⟨a.1 - I.1, by omega⟩).1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩ := by
        simp only [col, ha_not, ha2, ↓reduceDIte]
      have hcb : col b = ⟨b.1 - 2 * I.1, by omega⟩ := by
        simp only [col, hb1, hb2, ↓reduceDIte]
      rw [hca, hcb] at heq
      split_ifs at heq
      · have hval := congrArg Fin.val heq; simp only at hval; omega
      · have hval := congrArg Fin.val heq; simp only at hval; omega
    · have hb_not : ¬ b.1 < I.1 := by omega
      have ha1 : ¬ a.1 < I.1 := by omega
      have ha2 : ¬ a.1 < 2 * I.1 := by omega
      have hca : col a = ⟨a.1 - 2 * I.1, by omega⟩ := by
        simp only [col, ha1, ha2, ↓reduceDIte]
      have hcb : col b =
          if (C ⟨b.1 - I.1, by omega⟩).1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩ := by
        simp only [col, hb_not, hb2, ↓reduceDIte]
      rw [hca, hcb] at heq
      split_ifs at heq
      · have hval := congrArg Fin.val heq; simp only at hval; omega
      · have hval := congrArg Fin.val heq; simp only at hval; omega
    · have ha1 : ¬ a.1 < I.1 := by omega
      have ha2 : ¬ a.1 < 2 * I.1 := by omega
      have hb1 : ¬ b.1 < I.1 := by omega
      have hb2 : ¬ b.1 < 2 * I.1 := by omega
      dsimp only [col] at heq
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte, Fin.ext_iff] at heq
      exact hne (Fin.ext (by omega))

private lemma of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {g : α → List βΓ} {f : α → β}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ heq a ▸ M.outputsFun a }⟩

private noncomputable def connectifyEntry (k : ℕ) (q : SimpleGraph.FinGraph × ℕ) : Bool :=
  let n := q.1.1; let m := 2 * n + k; let u := q.2 / m; let v := q.2 % m
  let Gbits := SimpleGraph.encodeFinGraph q.1
  ((((decide (u < n) && decide (v < n)) && Gbits.getD (u * n + v) false) ||
      ((decide (u < n) && decide (v = n + u)) || (decide (v < n) && decide (u = n + v)))) ||
    (decide (0 < k) &&
      (((decide (n ≤ u) && decide (u < 2 * n)) && decide (v = 2 * n)) ||
        ((decide (n ≤ v) && decide (v < 2 * n)) && decide (u = 2 * n))))) ||
    ((decide (2 * n ≤ u) && decide (2 * n ≤ v)) && !decide (u = v))

private lemma computableInPolyTime_connectifyEntry (k : ℕ) :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) encodeBool
      (connectifyEntry k) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hG0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hM0 : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ 2 * I.1 + k) :=
    padd (pmul (pconst 2) computableInPolyTime_finGraphOrder) (pconst k)
  have hG : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : SimpleGraph.FinGraph × ℕ ↦ SimpleGraph.encodeFinGraph q.1) := pfst.comp hG0
  have hn : ComputableInPolyTime enc unaryUnit (fun q : SimpleGraph.FinGraph × ℕ ↦ q.1.1) :=
    pfst.comp computableInPolyTime_finGraphOrder
  have h2n := pmul (pconst 2) hn
  have hM : ComputableInPolyTime enc unaryUnit
      (fun q : SimpleGraph.FinGraph × ℕ ↦ 2 * q.1.1 + k) := pfst.comp hM0
  have hu := pdiv psnd hM
  have hv := pmod psnd hM
  have hc1 := ((plt hu hn).and (plt hv hn)).and (pgetD hG (padd (pmul hu hn) hv))
  have hc2 := ((plt hu hn).and (peq hv (padd hn hu))).or ((plt hv hn).and (peq hu (padd hn hv)))
  have hc3 := (pconst (decide (0 < k))).and
    ((((ple hn hu).and (plt hu h2n)).and (peq hv h2n)).or
      (((ple hn hv).and (plt hv h2n)).and (peq hu h2n)))
  have hc4 := ((ple h2n hu).and (ple h2n hv)).and (peq hu hv).not
  exact (((hc1.or hc2).or hc3).or hc4).of_eq fun _ ↦ rfl

private lemma encodeFinGraph_connectifyFinGraph_eq (k : ℕ) (I : SimpleGraph.FinGraph) :
    SimpleGraph.encodeFinGraph (connectifyFinGraph k I) =
      (List.range ((2 * I.1 + k) * (2 * I.1 + k))).map
        (fun idx ↦ connectifyEntry k (I, idx)) := by
  let J := connectifyFinGraph k I
  refine List.ext_getElem
      (by simp only [SimpleGraph.length_encodeFinGraph, List.length_map, List.length_range]; rfl)
      fun idx hidx1 _ ↦ ?_
  rw [SimpleGraph.length_encodeFinGraph] at hidx1
  have hpos : 0 < J.1 := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hidx1; exact Nat.not_lt_zero _ hidx1
  let u : Fin J.1 := ⟨idx / J.1, Nat.div_lt_of_lt_mul hidx1⟩
  let v : Fin J.1 := ⟨idx % J.1, Nat.mod_lt idx hpos⟩
  have hmul : u.1 * J.1 + v.1 = idx := by
    dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx J.1
  have hget := encodeFinGraph_getElem J u v
  simp only [hmul] at hget; rw [hget]
  simp only [List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  have hdec : (let _ := Classical.decRel J.2.Adj; decide (J.2.Adj u v)) = true ↔ J.2.Adj u v := by
    simp
  rw [hdec]
  change (connectifyFinGraph k I).2.Adj u v ↔ connectifyEntry k (I, idx) = true
  rw [show (connectifyFinGraph k I).2.Adj u v ↔ _ from connectifyFinGraph_adj_iff k I u v]
  dsimp only [connectifyEntry]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  have hc1_iff :
      (∃ (ha : u.1 < I.1) (hb : v.1 < I.1), I.2.Adj ⟨u.1, ha⟩ ⟨v.1, hb⟩) ↔
        (u.1 < I.1 ∧ v.1 < I.1) ∧
          (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v.1) false = true :=
    ⟨fun ⟨ha, hb, hadj⟩ ↦ ⟨⟨ha, hb⟩, (getD_encodeFinGraph_pair I ⟨u.1, ha⟩ ⟨v.1, hb⟩).mpr hadj⟩,
      fun ⟨⟨ha, hb⟩, hbit⟩ ↦ ⟨ha, hb, (getD_encodeFinGraph_pair I ⟨u.1, ha⟩ ⟨v.1, hb⟩).mp hbit⟩⟩
  have hne_iff : u ≠ v ↔ ¬ u.1 = v.1 := by simp [Fin.ext_iff]
  change ((∃ (ha : u.1 < I.1) (hb : v.1 < I.1), I.2.Adj ⟨u.1, ha⟩ ⟨v.1, hb⟩) ∨
      (u.1 < I.1 ∧ v.1 = I.1 + u.1) ∨ (v.1 < I.1 ∧ u.1 = I.1 + v.1) ∨
      (0 < k ∧ ((I.1 ≤ u.1 ∧ u.1 < 2 * I.1 ∧ v.1 = 2 * I.1) ∨
        (I.1 ≤ v.1 ∧ v.1 < 2 * I.1 ∧ u.1 = 2 * I.1))) ∨
      (2 * I.1 ≤ u.1 ∧ 2 * I.1 ≤ v.1 ∧ u ≠ v)) ↔
    ((((u.1 < I.1 ∧ v.1 < I.1) ∧
        (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v.1) false = true) ∨
      (u.1 < I.1 ∧ v.1 = I.1 + u.1 ∨ v.1 < I.1 ∧ u.1 = I.1 + v.1)) ∨
      0 < k ∧ ((I.1 ≤ u.1 ∧ u.1 < 2 * I.1) ∧ v.1 = 2 * I.1 ∨
        (I.1 ≤ v.1 ∧ v.1 < 2 * I.1) ∧ u.1 = 2 * I.1)) ∨
      (2 * I.1 ≤ u.1 ∧ 2 * I.1 ≤ v.1) ∧ ¬ u.1 = v.1
  rw [hc1_iff, hne_iff]
  simp only [or_assoc, and_assoc]

private lemma computableInPolyTime_connectifyFinGraph (k : ℕ) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (connectifyFinGraph k) := by
  have hM0 : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ 2 * I.1 + k) :=
    padd (pmul (pconst 2) computableInPolyTime_finGraphOrder) (pconst k)
  exact of_encode_eq ((pmul hM0 hM0).build_bool_list (computableInPolyTime_connectifyEntry k))
    (encodeFinGraph_connectifyFinGraph_eq k)

/-- Polynomial-time Karp reduction gadget `colorToDeltaFinGraph k I` on `2 * I.1 + k + 1`
vertices: adjoins one universal vertex (`joinCompleteFinGraph 1`) to `connectifyFinGraph k I`. -/
@[expose]
def colorToDeltaFinGraph (k : ℕ) (I : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  joinCompleteFinGraph 1 (connectifyFinGraph k I)

/-- Definitional expansion of `colorToDeltaFinGraph`. -/
theorem colorToDeltaFinGraph_def (k : ℕ) (I : SimpleGraph.FinGraph) :
    colorToDeltaFinGraph k I = joinCompleteFinGraph 1 (connectifyFinGraph k I) := rfl

@[simp, grind =]
theorem colorToDeltaFinGraph_fst (k : ℕ) (I : SimpleGraph.FinGraph) :
    (colorToDeltaFinGraph k I).1 = 2 * I.1 + k + 1 := rfl

/-- Explicit adjacency characterization for `colorToDeltaFinGraph k I`. -/
theorem colorToDeltaFinGraph_adj_iff (k : ℕ) (I : SimpleGraph.FinGraph)
    (u v : Fin (2 * I.1 + k + 1)) :
    (colorToDeltaFinGraph k I).2.Adj u v ↔
      if h : u.1 < 2 * I.1 + k ∧ v.1 < 2 * I.1 + k then
        (connectifyFinGraph k I).2.Adj ⟨u.1, h.1⟩ ⟨v.1, h.2⟩
      else u ≠ v := Iff.rfl

private def addUniversalApexIsoJoinOne (J : SimpleGraph.FinGraph) :
    addUniversalApex J.2 ≃g (joinCompleteFinGraph 1 J).2 where
  toFun := fun x ↦ Fin.cast (joinCompleteFinGraph_fst 1 J).symm <|
    match x with
    | none => Fin.natAdd J.1 (0 : Fin 1)
    | some v => Fin.castAdd 1 v
  invFun := fun y ↦ if hy : y.1 < J.1 then some ⟨y.1, hy⟩ else none
  left_inv := fun x ↦ by
    cases x with
    | none => simp
    | some v => simp [v.2]
  right_inv := fun y ↦ by
    have hy_bound : y.1 < J.1 + 1 := (joinCompleteFinGraph_fst 1 J) ▸ y.2
    by_cases hy : y.1 < J.1
    · simp only [hy, ↓reduceDIte]; exact Fin.ext (by simp)
    · simp only [hy, ↓reduceDIte]; exact Fin.ext (by simp; omega)
  map_rel_iff' := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none =>
        change (joinCompleteFinGraph 1 J).2.Adj (Fin.natAdd J.1 0) (Fin.natAdd J.1 0) ↔
          (addUniversalApex J.2).Adj none none
        simp
      | some v =>
        change (joinCompleteFinGraph 1 J).2.Adj (Fin.natAdd J.1 0) (Fin.castAdd 1 v) ↔
          (addUniversalApex J.2).Adj none (some v)
        simp
    | some u =>
      cases b with
      | none =>
        change (joinCompleteFinGraph 1 J).2.Adj (Fin.castAdd 1 u) (Fin.natAdd J.1 0) ↔
          (addUniversalApex J.2).Adj (some u) none
        simp
      | some v =>
        change (joinCompleteFinGraph 1 J).2.Adj (Fin.castAdd 1 u) (Fin.castAdd 1 v) ↔
          (addUniversalApex J.2).Adj (some u) (some v)
        simp

/-- For every `k ≥ 3` and every `I : SimpleGraph.FinGraph`, `colorToDeltaFinGraph k I` belongs to
`convexPPartitionLanguage (k + 1)` if and only if `I` belongs to `kColorableLanguage k`. -/
theorem colorToDeltaFinGraph_mem_convexPPartitionLanguage_iff {k : ℕ} (hk : 3 ≤ k)
    (I : SimpleGraph.FinGraph) :
    colorToDeltaFinGraph k I ∈ convexPPartitionLanguage (k + 1) ↔
      I ∈ kColorableLanguage k := by
  rw [mem_convexPPartitionLanguage_iff, mem_kColorableLanguage_iff,
    ← colorable_connectifyFinGraph_iff hk I,
    colorable_iff_isDeltaConvexPartition_addUniversalApex
      (connected_connectifyFinGraph (by omega) I) (by omega)
      (by rw [Fintype.card_fin, connectifyFinGraph_fst]; omega)]
  let e := addUniversalApexIsoJoinOne (connectifyFinGraph k I)
  exact ⟨fun ⟨W_fam, hW⟩ ↦ ⟨fun i ↦ e.symm '' W_fam i,
      (isDeltaConvexPartition_iso_iff e.symm).mp hW⟩,
    fun ⟨V_fam, hV⟩ ↦ ⟨fun i ↦ e '' V_fam i, (isDeltaConvexPartition_iso_iff e).mp hV⟩⟩

/-- For every `k ≥ 3` and every `I : SimpleGraph.FinGraph`, `colorToDeltaFinGraph k I` belongs to
`convexPCoverLanguage (k + 1)` if and only if `I` belongs to `kColorableLanguage k`. -/
theorem colorToDeltaFinGraph_mem_convexPCoverLanguage_iff {k : ℕ} (hk : 3 ≤ k)
    (I : SimpleGraph.FinGraph) :
    colorToDeltaFinGraph k I ∈ convexPCoverLanguage (k + 1) ↔
      I ∈ kColorableLanguage k := by
  rw [mem_convexPCoverLanguage_iff, mem_kColorableLanguage_iff,
    ← colorable_connectifyFinGraph_iff hk I,
    colorable_iff_isDeltaConvexCover_addUniversalApex
      (connected_connectifyFinGraph (by omega) I) (by omega)
      (by rw [Fintype.card_fin, connectifyFinGraph_fst]; omega)]
  let e := addUniversalApexIsoJoinOne (connectifyFinGraph k I)
  exact ⟨fun ⟨W_fam, hW⟩ ↦ ⟨fun i ↦ e.symm '' W_fam i,
      (isDeltaConvexCover_iso_iff e.symm).mp hW⟩,
    fun ⟨V_fam, hV⟩ ↦ ⟨fun i ↦ e '' V_fam i, (isDeltaConvexCover_iso_iff e).mp hV⟩⟩

/-- For every `k : ℕ`, the Karp reduction `colorToDeltaFinGraph k` is computable in deterministic
polynomial time under `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_colorToDeltaFinGraph (k : ℕ) :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (colorToDeltaFinGraph k) :=
  (computableInPolyTime_connectifyFinGraph k).comp (computableInPolyTime_joinCompleteFinGraph 1)

/-- Polynomial-time many-one reduction from Graph `(p - 1)`-Colorability to
`convexPCoverLanguage p` for every fixed `p ≥ 4`. -/
theorem polyTimeManyOneReducible_kColorable_convexPCover {p : ℕ} (hp : 4 ≤ p) :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (kColorableLanguage (p - 1)) (convexPCoverLanguage p) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨colorToDeltaFinGraph (p - 1), computableInPolyTime_colorToDeltaFinGraph (p - 1), fun I ↦ ?_⟩
  have hiff := (colorToDeltaFinGraph_mem_convexPCoverLanguage_iff (k := p - 1) (by omega) I).symm
  rwa [show p - 1 + 1 = p by omega] at hiff

/-- Polynomial-time many-one reduction from Graph `(p - 1)`-Colorability to
`convexPPartitionLanguage p` for every fixed `p ≥ 4`. -/
theorem polyTimeManyOneReducible_kColorable_convexPPartition {p : ℕ} (hp : 4 ≤ p) :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (kColorableLanguage (p - 1)) (convexPPartitionLanguage p) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨colorToDeltaFinGraph (p - 1), computableInPolyTime_colorToDeltaFinGraph (p - 1), fun I ↦ ?_⟩
  have hiff :=
    (colorToDeltaFinGraph_mem_convexPPartitionLanguage_iff (k := p - 1) (by omega) I).symm
  rwa [show p - 1 + 1 = p by omega] at hiff

/-- For every fixed `p ≥ 4`, **Convex `p`-Cover** (`convexPCoverLanguage p`) is unconditionally
$\mathrm{NP}$-hard under `SimpleGraph.encodeFinGraph`. -/
theorem convexPCoverLanguage_isNPHard {p : ℕ} (hp : 4 ≤ p) :
    IsNPHard SimpleGraph.encodeFinGraph (convexPCoverLanguage p) :=
  (kColorableLanguage_isNPHard (k := p - 1) (by omega)).of_manyOneReducible
    (polyTimeManyOneReducible_kColorable_convexPCover hp)

/-- For every fixed `p ≥ 4`, **Convex `p`-Cover** (`convexPCoverLanguage p`) is unconditionally
$\mathrm{NP}$-complete under `SimpleGraph.encodeFinGraph`. -/
theorem convexPCoverLanguage_isNPComplete {p : ℕ} (hp : 4 ≤ p) :
    IsNPComplete SimpleGraph.encodeFinGraph (convexPCoverLanguage p) :=
  isNPComplete_iff.mpr ⟨convexPCoverLanguage_inNP p, convexPCoverLanguage_isNPHard hp⟩

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for **Convex `p`-Cover** (`p ≥ 4`). -/
theorem inP_convexPCoverLanguage_iff_eq {p : ℕ} (hp : 4 ≤ p) :
    InP SimpleGraph.encodeFinGraph (convexPCoverLanguage p) ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  (convexPCoverLanguage_isNPComplete hp).inP_iff_eq

/-- For every fixed `p ≥ 4`, **Convex `p`-Partition** (`convexPPartitionLanguage p`) is
unconditionally $\mathrm{NP}$-hard under `SimpleGraph.encodeFinGraph`. -/
theorem convexPPartitionLanguage_isNPHard {p : ℕ} (hp : 4 ≤ p) :
    IsNPHard SimpleGraph.encodeFinGraph (convexPPartitionLanguage p) :=
  (kColorableLanguage_isNPHard (k := p - 1) (by omega)).of_manyOneReducible
    (polyTimeManyOneReducible_kColorable_convexPPartition hp)

/-- For every fixed `p ≥ 4`, **Convex `p`-Partition** (`convexPPartitionLanguage p`) is
unconditionally $\mathrm{NP}$-complete under `SimpleGraph.encodeFinGraph`. -/
theorem convexPPartitionLanguage_isNPComplete {p : ℕ} (hp : 4 ≤ p) :
    IsNPComplete SimpleGraph.encodeFinGraph (convexPPartitionLanguage p) :=
  isNPComplete_iff.mpr ⟨convexPPartitionLanguage_inNP p, convexPPartitionLanguage_isNPHard hp⟩

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for **Convex `p`-Partition** (`p ≥ 4`). -/
theorem inP_convexPPartitionLanguage_iff_eq {p : ℕ} (hp : 4 ≤ p) :
    InP SimpleGraph.encodeFinGraph (convexPPartitionLanguage p) ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  (convexPPartitionLanguage_isNPComplete hp).inP_iff_eq

end Papers.arxiv_2501_16960
