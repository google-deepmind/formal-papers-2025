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

public import Papers.arxiv_2511_21751.Partition

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Subspaces and Inclusion-Based Maximality among Block Unions

Formalizes Corollary 3.3, Lemma 3.4, and Theorem 3.5 of Section 3.1 of Mohsen Soltanifar,
*A Classification of Elements of Sequence Space $Seq(\mathbb{R})$*, `arXiv:2511.21751v2`.

## Main declarations

- `Papers.arxiv_2511_21751.mem_G_iff_convergent`,
  `Papers.arxiv_2511_21751.convergentSubspace`,
  `Papers.arxiv_2511_21751.cor3_3_not_subspace`,
  `Papers.arxiv_2511_21751.cor3_3_G_rank`: $G = c$ is the unique block forming a linear subspace
  of $Seq(\mathbb{R})$ and has Hamel dimension $\mathfrak{c}$.
- `Papers.arxiv_2511_21751.mem_B_union_G_iff_bounded`: characterization of
  $B \cup G = \ell^\infty$ as the set of bounded real sequences.
- `Papers.arxiv_2511_21751.lem3_4_block_subset_union`,
  `Papers.arxiv_2511_21751.thm3_5_block_union_subspace_iff`: characterization of all
  block-union linear subspaces of $Seq(\mathbb{R})$ as $\{G, B \cup G, Seq(\mathbb{R})\}$.

## Source correspondence

- `\label{cor3.3}` (`preprintarticle.tex:408`): `mem_G_iff_convergent`, `convergentSubspace`,
  `cor3_3_*`
- `\label{lem3.4}` (`preprintarticle.tex:421`): `lem3_4_block_subset_union`
- `\label{thm3.5}` (`preprintarticle.tex:437`): `mem_B_union_G_iff_bounded`,
  `thm3_5_block_union_subspace_iff`

## Formalization Notes

None for Corollary 3.3, Lemma 3.4, or Theorem 3.5.
-/

@[expose] public section

namespace Papers.arxiv_2511_21751

open Filter Topology Cardinal

/-! ### Corollary 3.3: Linear Subspace Status and Dimension of Block $G$ -/

/-- Block $G$ equals the set of convergent real sequences ($G = c$). -/
theorem mem_G_iff_convergent (a : SeqR) :
    a ∈ blockSet Block.G ↔ ∃ L : ℝ, Filter.Tendsto a Filter.atTop (nhds L) := by
  rw [mem_blockSet_G_iff]
  exact exists_congr fun L ↦ (thm2_4_iff_tendsto a L).symm

/-- Corollary 3.3(i): the convergent block $G$ as a real linear subspace of $Seq(\mathbb{R})$. -/
noncomputable def convergentSubspace : Submodule ℝ SeqR where
  carrier := blockSet Block.G
  zero_mem' := (mem_G_iff_convergent 0).mpr ⟨0, tendsto_const_nhds⟩
  add_mem' {a b} ha hb := by
    obtain ⟨La, hLa⟩ := (mem_G_iff_convergent a).mp ha
    obtain ⟨Lb, hLb⟩ := (mem_G_iff_convergent b).mp hb
    exact (mem_G_iff_convergent (a + b)).mpr ⟨La + Lb, hLa.add hLb⟩
  smul_mem' c {a} ha := by
    obtain ⟨La, hLa⟩ := (mem_G_iff_convergent a).mp ha
    exact (mem_G_iff_convergent (c • a)).mpr ⟨c * La, hLa.const_smul c⟩

/-- Corollary 3.3(ii): none of the blocks $A, B, C, D, E, F$ is a linear subspace of
$Seq(\mathbb{R})$. -/
theorem cor3_3_not_subspace {X : Block} (hX : X ≠ Block.G) :
    ¬ ∃ W : Submodule ℝ SeqR, (W : Set SeqR) = blockSet X := by
  rintro ⟨W, hW⟩
  have hzeroW : (0 : SeqR) ∈ blockSet X := hW ▸ W.zero_mem
  have hzeroG : (0 : SeqR) ∈ blockSet Block.G := convergentSubspace.zero_mem
  exact Set.disjoint_left.mp (thm3_2_pairwise_disjoint trivial trivial hX) hzeroW hzeroG

/-- Corollary 3.3(iii): the Hamel dimension of $G$ equals the continuum $\mathfrak{c}$. -/
theorem cor3_3_G_rank : Module.rank ℝ convergentSubspace = Cardinal.continuum := by
  have hle : Module.rank ℝ convergentSubspace ≤ Cardinal.continuum := by
    have hsub := Submodule.rank_le convergentSubspace
    rwa [hamel_dim_seqR] at hsub
  have hge : Cardinal.continuum ≤ Module.rank ℝ convergentSubspace := by
    let g : Set.Ioo (0 : ℝ) 1 → convergentSubspace := fun r ↦
      ⟨fun n : ℕ ↦ (r : ℝ) ^ n, (mem_G_iff_convergent _).mpr
        ⟨0, tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt r.2.1) r.2.2⟩⟩
    have hli : LinearIndependent ℝ g := by
      have hcomp : ((Submodule.subtype convergentSubspace) ∘ g) =
          (fun r : ℝ ↦ (fun n : ℕ ↦ r ^ n)) ∘ (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) := rfl
      have hbase := linearIndependent_geomSeq.comp (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ)
        Subtype.val_injective
      rw [← hcomp] at hbase
      exact hbase.of_comp convergentSubspace.subtype
    have hcard := hli.cardinal_le_rank
    rwa [Cardinal.mk_Ioo_real zero_lt_one] at hcard
  exact le_antisymm hle hge

/-! ### Lemma 3.4 & Theorem 3.5: Classification of Block-Union Subspaces -/

/-- Lemma 3.4: if $M = \bigcup_{Y \in S} Y$ is a union of blocks and $M \cap X \neq \emptyset$, then
$X \subseteq M$. -/
theorem lem3_4_block_subset_union {S : Set Block} {X : Block}
    (hne : ((⋃ Y ∈ S, blockSet Y) ∩ blockSet X).Nonempty) :
    blockSet X ⊆ ⋃ Y ∈ S, blockSet Y := by
  obtain ⟨a, haM, haX⟩ := hne
  simp only [Set.mem_iUnion] at haM
  obtain ⟨Y, hYS, haY⟩ := haM
  have hXY : Y = X := by
    by_contra hne'
    exact Set.disjoint_left.mp (thm3_2_pairwise_disjoint trivial trivial hne') haY haX
  subst hXY
  exact Set.subset_iUnion₂_of_subset Y hYS le_rfl

private theorem neg_mem_blockSet {a : SeqR} :
    (a ∈ blockSet Block.A → -a ∈ blockSet Block.C) ∧
    (a ∈ blockSet Block.C → -a ∈ blockSet Block.A) ∧
    (a ∈ blockSet Block.E → -a ∈ blockSet Block.F) ∧
    (a ∈ blockSet Block.F → -a ∈ blockSet Block.E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, r, h2⟩
    refine ⟨⟨-r, ?_⟩, ?_⟩
    · simp [limInfSeq_neg, h2, EReal.coe_neg]
    · simp [limSupSeq_neg, h1, EReal.neg_bot]
  · rintro ⟨⟨r, h1⟩, h2⟩
    refine ⟨?_, -r, ?_⟩
    · simp [limInfSeq_neg, h2, EReal.neg_top]
    · simp [limSupSeq_neg, h1, EReal.coe_neg]
  · rintro ⟨h1, h2⟩
    exact ⟨by simp [limInfSeq_neg, h2, EReal.neg_bot], by simp [limSupSeq_neg, h1, EReal.neg_bot]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simp [limInfSeq_neg, h2, EReal.neg_top], by simp [limSupSeq_neg, h1, EReal.neg_top]⟩

/-- Characterization of $B \cup G = \ell^\infty$ as the space of bounded real sequences. -/
theorem mem_B_union_G_iff_bounded (a : SeqR) :
    a ∈ blockSet Block.B ∪ blockSet Block.G ↔ ∃ C : ℝ, ∀ n : ℕ, |a n| ≤ C := by
  refine ⟨fun hBG ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · rcases hBG with ⟨r₁, r₂, _, hr₁, hr₂⟩ | ⟨r, hr₁, hr₂⟩
    · have hgt : limInfSeq a > ((r₁ - 1 : ℝ) : EReal) := by
        rw [hr₁]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have hlt : limSupSeq a < ((r₂ + 1 : ℝ) : EReal) := by
        rw [hr₂]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
      rw [limInfSeq_eq_iSup_tailInf] at hgt
      rw [limSupSeq_eq_iInf_tailSup] at hlt
      obtain ⟨N₁, hN₁⟩ := lt_iSup_iff.mp hgt
      obtain ⟨N₂, hN₂⟩ := iInf_lt_iff.mp hlt
      let N := max N₁ N₂
      let S := insert (0 : ℝ) ((Finset.range N).image (fun n ↦ |a n|))
      have hSne : S.Nonempty := Finset.insert_nonempty _ _
      refine ⟨max (max (|r₁ - 1|) (|r₂ + 1|)) (S.sup' hSne id), fun n ↦ ?_⟩
      by_cases hn : n < N
      · have hmem : |a n| ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
        have hleS : |a n| ≤ S.sup' hSne id := Finset.le_sup' id hmem
        exact le_trans hleS (le_max_right _ _)
      · push Not at hn
        have h1 : ((r₁ - 1 : ℝ) : EReal) ≤ (a n : EReal) :=
          le_trans (le_of_lt hN₁) (iInf₂_le n (le_trans (le_max_left _ _) hn))
        have h2 : (a n : EReal) ≤ ((r₂ + 1 : ℝ) : EReal) :=
          le_trans (le_iSup₂_of_le n (le_trans (le_max_right _ _) hn) le_rfl) (le_of_lt hN₂)
        rw [EReal.coe_le_coe_iff] at h1 h2
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have : -(max (|r₁ - 1|) (|r₂ + 1|)) ≤ r₁ - 1 := by
            have := neg_abs_le (r₁ - 1)
            linarith [le_max_left (|r₁ - 1|) (|r₂ + 1|)]
          linarith [le_max_left (max (|r₁ - 1|) (|r₂ + 1|)) (S.sup' hSne id)]
        · have : r₂ + 1 ≤ max (|r₁ - 1|) (|r₂ + 1|) :=
            le_trans (le_abs_self _) (le_max_right _ _)
          linarith [le_max_left (max (|r₁ - 1|) (|r₂ + 1|)) (S.sup' hSne id)]
    · obtain ⟨L, hL⟩ := (mem_G_iff_convergent a).mp ⟨r, hr₁, hr₂⟩
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL 1 zero_lt_one
      let S := insert (0 : ℝ) ((Finset.range N).image (fun n ↦ |a n|))
      have hSne : S.Nonempty := Finset.insert_nonempty _ _
      refine ⟨max (|L| + 1) (S.sup' hSne id), fun n ↦ ?_⟩
      by_cases hn : n < N
      · have hmem : |a n| ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
        have hleS : |a n| ≤ S.sup' hSne id := Finset.le_sup' id hmem
        exact le_trans hleS (le_max_right _ _)
      · push Not at hn
        have hd := hN n hn
        rw [Real.dist_eq] at hd
        have habs : |a n| ≤ |L| + 1 := by
          have := abs_sub_abs_le_abs_sub (a n) L
          linarith
        exact le_trans habs (le_max_left _ _)
  · have hle : ((-C : ℝ) : EReal) ≤ limInfSeq a :=
      le_limInfSeq_of_eventually_ge (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hC n)).1)
    have hge : limSupSeq a ≤ (C : EReal) :=
      limSupSeq_le_of_eventually_le (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hC n)).2)
    have h1nb : limInfSeq a ≠ ⊥ := by
      intro hb; rw [hb] at hle; exact not_le_of_gt (EReal.bot_lt_coe (-C)) hle
    have h1nt : limInfSeq a ≠ ⊤ := by
      intro ht
      have htop := top_unique (ht ▸ prop2_3_limInfSeq_le_limSupSeq a)
      rw [htop] at hge
      exact not_le_of_gt (EReal.coe_lt_top C) hge
    have h2nb : limSupSeq a ≠ ⊥ := by
      intro hb
      have hbot := bot_unique (hb ▸ prop2_3_limInfSeq_le_limSupSeq a)
      exact h1nb hbot
    have h2nt : limSupSeq a ≠ ⊤ := by
      intro ht; rw [ht] at hge; exact not_le_of_gt (EReal.coe_lt_top C) hge
    obtain ⟨r₁, hr₁⟩ := ereal_eq_coe_of_ne_bot_ne_top h1nb h1nt
    obtain ⟨r₂, hr₂⟩ := ereal_eq_coe_of_ne_bot_ne_top h2nb h2nt
    have hrle : r₁ ≤ r₂ := by
      rw [← EReal.coe_le_coe_iff, ← hr₁, ← hr₂]
      exact prop2_3_limInfSeq_le_limSupSeq a
    rcases eq_or_lt_of_le hrle with rfl | hlt
    · exact Or.inr ⟨r₁, hr₁, hr₂⟩
    · exact Or.inl ⟨r₁, r₂, hlt, hr₁, hr₂⟩

private lemma tendsto_four_mul_add (r : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ 4 * k + r) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

private theorem d_witnesses_mem_D :
    (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((n : ℝ) ^ 2)) ∈ blockSet Block.D ∧
    (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2) - (n : ℝ)) ∈ blockSet Block.D := by
  have htwo : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hodd : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hcast_even : Filter.Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp htwo
  have hcast_odd : Filter.Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hodd
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine limInfSeq_eq_bot_of_subseq_atBot hodd ?_
    have hsub : ((fun n : ℕ ↦ (-1 : ℝ) ^ n * ((n : ℝ) ^ 2)) ∘ fun k ↦ 2 * k + 1) =
        fun k ↦ -(((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
      ext k; simp [pow_add, pow_mul]
    rw [hsub]
    exact Filter.tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by omega)).comp hcast_odd)
  · refine limSupSeq_eq_top_of_subseq_atTop htwo ?_
    have hsub : ((fun n : ℕ ↦ (-1 : ℝ) ^ n * ((n : ℝ) ^ 2)) ∘ fun k ↦ 2 * k) =
        fun k ↦ ((2 * k : ℕ) : ℝ) ^ 2 := by
      ext k; simp [pow_mul]
    rw [hsub]
    exact (tendsto_pow_atTop (by omega)).comp hcast_even
  · refine limInfSeq_eq_bot_of_subseq_atBot htwo ?_
    have hsub : ((fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2) - (n : ℝ)) ∘ fun k ↦ 2 * k) =
        fun k ↦ -(((2 * k : ℕ) : ℝ) ^ 2 + ((2 * k : ℕ) : ℝ)) := by
      ext k; simp [pow_add, pow_mul]; ring
    rw [hsub]
    exact Filter.tendsto_neg_atTop_atBot.comp
      (((tendsto_pow_atTop (by omega)).comp hcast_even).atTop_add_atTop hcast_even)
  · refine limSupSeq_eq_top_of_subseq_atTop hodd ?_
    have hsub :
        ((fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2) - (n : ℝ)) ∘ fun k ↦ 2 * k + 1) =
        fun k ↦ ((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 1) := by
      ext k
      have hpow : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
        have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [this, pow_mul]
        norm_num
      simp only [Function.comp_apply, hpow, one_mul]
      ring
    rw [hsub]
    refine Filter.Tendsto.atTop_mul_atTop₀ hcast_odd ?_
    exact Filter.tendsto_atTop_add_const_right _ (-1) hcast_odd

private theorem case3_witnesses_mem_EF_and_sum_D :
    let e : SeqR := fun n ↦ if n % 2 = 1 then -((n : ℝ) ^ 2) else -(n : ℝ)
    let f : SeqR := fun n ↦ if n % 2 = 1 then (n : ℝ) else (n : ℝ) ^ 2
    e ∈ blockSet Block.E ∧ f ∈ blockSet Block.F ∧ e + f ∈ blockSet Block.D := by
  intro e f
  have htwo : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hodd : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hcast_even : Filter.Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp htwo
  have hcast_odd : Filter.Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hodd
  refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
  · refine limInf_limSup_eq_bot_of_tendsto_atBot ?_
    have hneg : -e = fun n : ℕ ↦ if n % 2 = 1 then (n : ℝ) ^ 2 else (n : ℝ) := by
      ext n; simp only [Pi.neg_apply, e]; split_ifs <;> ring
    have ht : Filter.Tendsto (-e) Filter.atTop Filter.atTop := by
      rw [hneg, Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (max b 1)))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hnb : max b 1 ≤ (n : ℝ) := hN n hn
      have hb : b ≤ (n : ℝ) := le_trans (le_max_left _ _) hnb
      have h1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_right _ _) hnb
      split_ifs
      · nlinarith
      · exact hb
    have hnn : -(-e) = e := neg_neg e
    rw [← hnn]
    exact Filter.tendsto_neg_atTop_atBot.comp ht
  · refine limInf_limSup_eq_top_of_tendsto_atTop ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (max b 1)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnb : max b 1 ≤ (n : ℝ) := hN n hn
    have hb : b ≤ (n : ℝ) := le_trans (le_max_left _ _) hnb
    have h1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_right _ _) hnb
    simp only [f]
    split_ifs
    · exact hb
    · nlinarith
  · refine limInfSeq_eq_bot_of_subseq_atBot hodd ?_
    have hsub : ((e + f) ∘ fun k ↦ 2 * k + 1) =
        fun k ↦ -(((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 1)) := by
      ext k
      have hk : (2 * k + 1) % 2 = 1 := by omega
      simp only [Function.comp_apply, Pi.add_apply, e, f, hk, ↓reduceIte]
      ring
    rw [hsub]
    refine Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_mul_atTop₀ hcast_odd ?_)
    exact Filter.tendsto_atTop_add_const_right _ (-1) hcast_odd
  · refine limSupSeq_eq_top_of_subseq_atTop htwo ?_
    have hsub : ((e + f) ∘ fun k ↦ 2 * k) =
        fun k ↦ ((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) - 1) := by
      ext k
      have hk : (2 * k) % 2 ≠ 1 := by omega
      simp only [Function.comp_apply, Pi.add_apply, e, f, hk, ↓reduceIte]
      ring
    rw [hsub]
    refine Filter.Tendsto.atTop_mul_atTop₀ hcast_even ?_
    exact Filter.tendsto_atTop_add_const_right _ (-1) hcast_even

/-- Theorem 3.5: a union $M = \bigcup_{X \in S} X$ of blocks is a linear subspace of
$Seq(\mathbb{R})$ if and only if $M \in \{G, B \cup G, Seq(\mathbb{R})\}$. -/
theorem thm3_5_block_union_subspace_iff (S : Set Block) :
    (∃ W : Submodule ℝ SeqR, (W : Set SeqR) = ⋃ X ∈ S, blockSet X) ↔
      S = {Block.G} ∨ S = {Block.B, Block.G} ∨ S = Set.univ := by
  classical
  refine ⟨fun ⟨W, hW⟩ ↦ ?_, fun hS ↦ ?_⟩
  · have hmem : ∀ X : Block, X ∈ S ↔ blockRep X ∈ W := by
      intro X
      refine ⟨fun hX ↦ ?_, fun hrep ↦ ?_⟩
      · rw [← SetLike.mem_coe, hW]
        exact Set.mem_biUnion hX (blockRep_mem_blockSet X)
      · rw [← SetLike.mem_coe, hW, Set.mem_iUnion₂] at hrep
        obtain ⟨Y, hYS, hrepY⟩ := hrep
        have hXY : Y = X := by
          by_contra hne
          exact Set.disjoint_left.mp (thm3_2_pairwise_disjoint trivial trivial hne)
            hrepY (blockRep_mem_blockSet X)
        rwa [← hXY]
    have hG : Block.G ∈ S := by
      have h0 : (0 : SeqR) ∈ W := W.zero_mem
      rw [← SetLike.mem_coe, hW, Set.mem_iUnion₂] at h0
      obtain ⟨Y, hYS, h0Y⟩ := h0
      have hYG : Y = Block.G := by
        by_contra hne
        exact Set.disjoint_left.mp (thm3_2_pairwise_disjoint trivial trivial hne)
          h0Y convergentSubspace.zero_mem
      rwa [← hYG]
    have hD_all : Block.D ∈ S → S = Set.univ := by
      intro hD
      obtain ⟨hd1, hd2⟩ := d_witnesses_mem_D
      have hd1W : (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((n : ℝ) ^ 2)) ∈ W := by
        rw [← SetLike.mem_coe, hW]; exact Set.mem_biUnion hD hd1
      have hd2W : (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2) - (n : ℝ)) ∈ W := by
        rw [← SetLike.mem_coe, hW]; exact Set.mem_biUnion hD hd2
      have hsumE : (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((n : ℝ) ^ 2)) +
          (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2) - (n : ℝ)) = repE := by
        ext n; simp [pow_add]; ring
      have hE : Block.E ∈ S := by
        rw [hmem, blockRep_E, ← hsumE]
        exact W.add_mem hd1W hd2W
      have hF : Block.F ∈ S := by
        rw [hmem, blockRep_F]
        have hnegE : -repE ∈ W := W.neg_mem ((hmem Block.E).mp hE)
        have hEq : -repE = repF := by ext n; simp
        rwa [hEq] at hnegE
      have hB : Block.B ∈ S := by
        rw [hmem, blockRep_B]
        have hFW : repF ∈ W := (hmem Block.F).mp hF
        have hrepFW : repF + repB ∈ W := by
          have hmemF : repF + repB ∈ blockSet Block.F := by
            refine limInf_limSup_eq_top_of_tendsto_atTop ?_
            rw [Filter.tendsto_atTop_atTop]
            intro b
            refine ⟨Nat.ceil (max b 0) + 2, fun n hn ↦ ?_⟩
            have hnb : max b 0 + 1 ≤ (n : ℝ) := by
              have : (Nat.ceil (max b 0) + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith [Nat.le_ceil (max b 0)]
            have hb : b ≤ (n : ℝ) - 1 := by linarith [le_max_left b 0]
            have hsin : -1 ≤ repB n := by
              simp only [repB_apply, sin_nat_mul_pi_div_two]
              split_ifs <;> norm_num
            simp only [Pi.add_apply, repF_apply]
            linarith
          rw [← SetLike.mem_coe, hW]
          exact Set.mem_biUnion hF hmemF
        have hsub : (repF + repB) - repF = repB := by ext n; simp
        rw [← hsub]
        exact W.sub_mem hrepFW hFW
      have hC : Block.C ∈ S := by
        rw [hmem, blockRep_C]
        have hDW : repD ∈ W := (hmem Block.D).mp hD
        have hFW : repF ∈ W := (hmem Block.F).mp hF
        have hsum : repD + repF = repC := by ext n; simp; ring
        rw [← hsum]
        exact W.add_mem hDW hFW
      have hA : Block.A ∈ S := by
        have hCW : repC ∈ W := (hmem Block.C).mp hC
        have hnegC : -repC ∈ blockSet Block.A :=
          neg_mem_blockSet.2.1 repC_mem_C
        have hnegCW : -repC ∈ W := W.neg_mem hCW
        rw [← SetLike.mem_coe, hW, Set.mem_iUnion₂] at hnegCW
        obtain ⟨Y, hYS, hnegY⟩ := hnegCW
        have hYA : Y = Block.A := by
          by_contra hne
          exact Set.disjoint_left.mp (thm3_2_pairwise_disjoint trivial trivial hne)
            hnegY hnegC
        rwa [← hYA]
      ext X
      cases X <;> simp [hA, hB, hC, hD, hE, hF, hG]
    by_cases hD : Block.D ∈ S
    · exact Or.inr (Or.inr (hD_all hD))
    by_cases hA : Block.A ∈ S
    · exfalso
      apply hD
      have hAW : repA ∈ W := (hmem Block.A).mp hA
      have hnegA : -repA ∈ W := W.neg_mem hAW
      have h2D : repA + repC ∈ blockSet Block.D := by
        have heq : repA + repC = (2 : ℝ) • repD := by
          ext n; simp; ring
        rw [heq]
        refine ⟨?_, ?_⟩
        · refine limInfSeq_eq_bot_of_subseq_atBot (tendsto_four_mul_add 3) ?_
          have hsub : (((2 : ℝ) • repD) ∘ fun k ↦ 4 * k + 3) =
              fun k ↦ -2 * ((4 * k + 3 : ℕ) : ℝ) := by
            ext k
            simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, repD_apply,
              sin_nat_mul_pi_div_two]
            have hm : (4 * k + 3) % 4 = 3 := by omega
            simp [hm]
            ring
          rw [hsub]
          have h1 : Filter.Tendsto (fun k : ℕ ↦ 2 * ((4 * k + 3 : ℕ) : ℝ))
              Filter.atTop Filter.atTop :=
            Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
              (tendsto_natCast_atTop_atTop.comp (tendsto_four_mul_add 3))
          have h2 : (fun k : ℕ ↦ -2 * ((4 * k + 3 : ℕ) : ℝ)) =
              fun k ↦ -(2 * ((4 * k + 3 : ℕ) : ℝ)) := by ext k; ring
          rw [h2]
          exact Filter.tendsto_neg_atTop_atBot.comp h1
        · refine limSupSeq_eq_top_of_subseq_atTop (tendsto_four_mul_add 1) ?_
          have hsub : (((2 : ℝ) • repD) ∘ fun k ↦ 4 * k + 1) =
              fun k ↦ 2 * ((4 * k + 1 : ℕ) : ℝ) := by
            ext k
            simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, repD_apply,
              sin_nat_mul_pi_div_two]
            have hm : (4 * k + 1) % 4 = 1 := by omega
            simp [hm]
          rw [hsub]
          exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
            (tendsto_natCast_atTop_atTop.comp (tendsto_four_mul_add 1))
      have hnegAC : -repA ∈ blockSet Block.C := neg_mem_blockSet.1 repA_mem_A
      have hCW : repC ∈ W := by
        rw [← SetLike.mem_coe, hW, Set.mem_iUnion₂] at hnegA
        obtain ⟨Y, hYS, hnegY⟩ := hnegA
        have hYC : Y = Block.C := by
          by_contra hne
          exact Set.disjoint_left.mp (thm3_2_pairwise_disjoint trivial trivial hne)
            hnegY hnegAC
        subst hYC
        exact (hmem Block.C).mp hYS
      have h2DW : repA + repC ∈ W := W.add_mem hAW hCW
      rw [← SetLike.mem_coe, hW, Set.mem_iUnion₂] at h2DW
      obtain ⟨Y, hYS, h2DY⟩ := h2DW
      have hYD : Y = Block.D := by
        by_contra hne
        exact Set.disjoint_left.mp (thm3_2_pairwise_disjoint trivial trivial hne)
          h2DY h2D
      rwa [← hYD]
    by_cases hC : Block.C ∈ S
    · exfalso
      apply hA
      have hCW : repC ∈ W := (hmem Block.C).mp hC
      have hnegC : -repC ∈ W := W.neg_mem hCW
      have hnegCA : -repC ∈ blockSet Block.A := neg_mem_blockSet.2.1 repC_mem_C
      rw [← SetLike.mem_coe, hW, Set.mem_iUnion₂] at hnegC
      obtain ⟨Y, hYS, hnegY⟩ := hnegC
      have hYA : Y = Block.A := by
        by_contra hne
        exact Set.disjoint_left.mp (thm3_2_pairwise_disjoint trivial trivial hne)
          hnegY hnegCA
      rwa [← hYA]
    by_cases hE : Block.E ∈ S
    · exfalso
      apply hD
      have hnegE : -repE ∈ W := W.neg_mem ((hmem Block.E).mp hE)
      have hEq : -repE = repF := by ext n; simp
      have hF : Block.F ∈ S := by rw [hmem, blockRep_F, ← hEq]; exact hnegE
      obtain ⟨heE, hfF, hefD⟩ := case3_witnesses_mem_EF_and_sum_D
      have heW : (fun n : ℕ ↦ if n % 2 = 1 then -((n : ℝ) ^ 2) else -(n : ℝ)) ∈ W := by
        rw [← SetLike.mem_coe, hW]; exact Set.mem_biUnion hE heE
      have hfW : (fun n : ℕ ↦ if n % 2 = 1 then (n : ℝ) else (n : ℝ) ^ 2) ∈ W := by
        rw [← SetLike.mem_coe, hW]; exact Set.mem_biUnion hF hfF
      have hefW := W.add_mem heW hfW
      rw [← SetLike.mem_coe, hW, Set.mem_iUnion₂] at hefW
      obtain ⟨Y, hYS, hefY⟩ := hefW
      have hYD : Y = Block.D := by
        by_contra hne
        exact Set.disjoint_left.mp (thm3_2_pairwise_disjoint trivial trivial hne)
          hefY hefD
      rwa [← hYD]
    by_cases hF : Block.F ∈ S
    · exfalso
      apply hE
      have hnegF : -repF ∈ W := W.neg_mem ((hmem Block.F).mp hF)
      have hEq : -repF = repE := by ext n; simp
      rw [hmem, blockRep_E, ← hEq]
      exact hnegF
    by_cases hB : Block.B ∈ S
    · refine Or.inr (Or.inl ?_)
      ext X
      cases X <;> simp [hA, hB, hC, hD, hE, hF, hG]
    · refine Or.inl ?_
      ext X
      cases X <;> simp [hA, hB, hC, hD, hE, hF, hG]
  · rcases hS with rfl | rfl | rfl
    · refine ⟨convergentSubspace, ?_⟩
      ext a
      simp [convergentSubspace]
    · refine ⟨{
        carrier := blockSet Block.B ∪ blockSet Block.G
        zero_mem' := Or.inr convergentSubspace.zero_mem
        add_mem' := fun {a b} ha hb ↦ by
          obtain ⟨Ca, hCa⟩ := (mem_B_union_G_iff_bounded a).mp ha
          obtain ⟨Cb, hCb⟩ := (mem_B_union_G_iff_bounded b).mp hb
          refine (mem_B_union_G_iff_bounded (a + b)).mpr ⟨Ca + Cb, fun n ↦ ?_⟩
          exact le_trans (abs_add_le (a n) (b n)) (add_le_add (hCa n) (hCb n))
        smul_mem' := fun c {a} ha ↦ by
          obtain ⟨Ca, hCa⟩ := (mem_B_union_G_iff_bounded a).mp ha
          refine (mem_B_union_G_iff_bounded (c • a)).mpr ⟨|c| * Ca, fun n ↦ ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hCa n) (abs_nonneg c)
      }, ?_⟩
      ext a
      rw [Set.mem_iUnion₂]
      simp
      rfl
    · refine ⟨⊤, ?_⟩
      ext a
      simp only [Submodule.top_coe, Set.mem_univ, Set.mem_iUnion, exists_prop, true_and, true_iff]
      exact ⟨classify a, mem_blockSet_classify a⟩

end Papers.arxiv_2511_21751
