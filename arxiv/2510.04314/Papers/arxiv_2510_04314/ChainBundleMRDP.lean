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

public import Papers.arxiv_2510_04314.Defs
public import Mathlib.Order.Zorn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Relative Divergence and MRDP on Chain Bundles

Formalization of Section 4 and Section 4.1 of Dukhovny (`arXiv:2510.04314v1`):
direct products of finite chains ("chain bundles") $W = \prod_{k=1}^K \{0, \dots, n_k\}$,
height grading functions, characterization of maximal chains, height-dependent
grading functions (Equation `(11)`), Proposition 4.1.1 on additively separable
grading functions (Equation `(12)`), and parameter-controlled grading functions
with unique Gibbs-exponential optimal distribution (Equation `(13)`).

## Main declarations

- `ChainBundle`: direct product $\prod_{k : \mathrm{Fin}\,K} \mathrm{Fin}(n_k + 1)$
  ordered componentwise (`Pi.partialOrder`).
- `bundleHeight`: total coordinate height $N(\vec{i}) = \sum_{k=1}^K i_k$.
- `chainBundle_maxChain_props`: every maximal chain in `ChainBundle K n` starts
  at $\bot$, ends at $\top$, has length $Q = \sum_{k=1}^K n_k$, and advances by
  $+1$ in a single coordinate at each step.
- `heightDependent_mrdp_unique_max`: Equation `(11)`, unique linear-in-height
  MRDP maximizer $F(\vec{i}) = m + N(\vec{i})(M - m)/Q$.
- `prop_4_1_1_additively_separable`: Proposition 4.1.1, decomposition of
  Relative Divergence for additively separable grading functions.
- `paramControlled_mrdp_unique_max`: Equation `(13)`, existence and uniqueness of
  the normalizing multiplier $\lambda$ and unique optimal probability vector
  $p_k = \exp(-1 + (D_k - \lambda)/(M_k - m_k))$.

## Source correspondence

- Section 4, Section 4.1, Equations `(11)`, `(12)`, and `(13)`, and Proposition 4.1.1
  in `MRDP_for_GFs_on_Posets.tex` (lines 360--466).
-/

namespace Papers.arxiv_2510_04314

open Finset Real

public section

/-! ### Chain bundles, height function, and maximal chains -/

/-- A chain bundle $W = \prod_{k=1}^K \{0, 1, \dots, n_k\}$ ordered componentwise. -/
abbrev ChainBundle (K : ℕ) (n : Fin K → ℕ) : Type :=
  ∀ k : Fin K, Fin (n k + 1)

/-- Height function $N(\vec{i}) = \sum_{k=1}^K i_k$ on a chain bundle. -/
@[expose] def bundleHeight {K : ℕ} {n : Fin K → ℕ} (v : ChainBundle K n) : ℝ :=
  ∑ k : Fin K, (v k : ℝ)

@[simp]
theorem bundleHeight_apply {K : ℕ} {n : Fin K → ℕ} (v : ChainBundle K n) :
    bundleHeight v = ∑ k : Fin K, (v k : ℝ) :=
  rfl

/-- Natural-number height $\sum_{k=1}^K i_k$ on a chain bundle. -/
@[expose] def bundleHeightNat {K : ℕ} {n : Fin K → ℕ} (v : ChainBundle K n) : ℕ :=
  ∑ k : Fin K, (v k : ℕ)

@[simp]
theorem bundleHeightNat_apply {K : ℕ} {n : Fin K → ℕ} (v : ChainBundle K n) :
    bundleHeightNat v = ∑ k : Fin K, (v k : ℕ) :=
  rfl

theorem bundleHeight_eq_cast {K : ℕ} {n : Fin K → ℕ} (v : ChainBundle K n) :
    bundleHeight v = (bundleHeightNat v : ℝ) := by
  simp [bundleHeight, bundleHeightNat]

/-- The height function `bundleHeight` is a strict grading function on `ChainBundle K n`. -/
theorem isGradingFunction_bundleHeight {K : ℕ} (n : Fin K → ℕ) :
    IsGradingFunction (bundleHeight (n := n)) := by
  intro u v huv
  rw [Pi.lt_def] at huv
  rcases huv with ⟨hle, k₀, hk₀⟩
  simp only [bundleHeight_apply]
  refine Finset.sum_lt_sum (fun k _ ↦ Nat.cast_le.mpr (hle k)) ?_
  exact ⟨k₀, Finset.mem_univ k₀, Nat.cast_lt.mpr hk₀⟩

theorem bundleHeight_bot {K : ℕ} (n : Fin K → ℕ) :
    bundleHeight (⊥ : ChainBundle K n) = 0 := by
  simp only [bundleHeight_apply, Pi.bot_apply]
  simp [bot_eq_zero]

theorem bundleHeight_top {K : ℕ} (n : Fin K → ℕ) :
    bundleHeight (⊤ : ChainBundle K n) = ((∑ k : Fin K, n k : ℕ) : ℝ) := by
  simp [bundleHeight_apply, Fin.top_eq_last]

private lemma chainBundle_step_exists {K : ℕ} {n : Fin K → ℕ}
    {u v : ChainBundle K n} (huv : u < v) :
    ∃ (k : Fin K) (hk : (u k : ℕ) + 1 < n k + 1),
      let w : ChainBundle K n := Function.update u k ⟨(u k : ℕ) + 1, hk⟩
      u < w ∧ w ≤ v := by
  rw [Pi.lt_def] at huv
  rcases huv with ⟨hle, k₀, hk₀⟩
  have hk₀_lt : (u k₀ : ℕ) < (v k₀ : ℕ) := hk₀
  have hv_le : (v k₀ : ℕ) ≤ n k₀ := Nat.le_of_lt_succ (v k₀).isLt
  have hbound : (u k₀ : ℕ) + 1 < n k₀ + 1 := by omega
  refine ⟨k₀, hbound, ?_, ?_⟩
  · rw [Pi.lt_def]
    refine ⟨fun k ↦ ?_, k₀, ?_⟩
    · by_cases hk : k = k₀
      · subst hk; simp [Fin.le_def]
      · simp [Function.update_of_ne hk]
    · simp [Fin.lt_def]
  · intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [Function.update_self, Fin.le_def]
      omega
    · simp [Function.update_of_ne hk, hle k]

/-- Along any maximal chain `c : Fin (L + 1) ↪o ChainBundle K n`, the chain starts
at `⊥`, ends at `⊤`, has `L = ∑ k, n k`, and each step increments a single coordinate
by `1`. -/
theorem chainBundle_maxChain_props {K : ℕ} {n : Fin K → ℕ} {L : ℕ}
    (c : Fin (L + 1) ↪o ChainBundle K n)
    (hmax : IsMaxChain (· ≤ ·) (Set.range c)) :
    c 0 = ⊥ ∧ c (Fin.last L) = ⊤ ∧
      (∀ q : Fin L, ∃! k : Fin K,
        (c q.succ k : ℕ) = (c q.castSucc k : ℕ) + 1 ∧
        ∀ j : Fin K, j ≠ k → c q.succ j = c q.castSucc j) ∧
      L = ∑ k : Fin K, n k := by
  have hmem_of_comparable : ∀ w : ChainBundle K n,
      (∀ y ∈ Set.range c, y ≤ w ∨ w ≤ y) → w ∈ Set.range c := by
    intro w hw
    have hss : Set.range c ⊆ insert w (Set.range c) := Set.subset_insert w _
    have hchain : IsChain (· ≤ ·) (insert w (Set.range c)) := by
      refine hmax.1.insert fun y hy _ ↦ ?_
      rcases hw y hy with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    have heq := hmax.2 hchain hss
    rw [heq]
    exact Set.mem_insert w _
  have hbot : c 0 = ⊥ := by
    have hbot_mem : (⊥ : ChainBundle K n) ∈ Set.range c :=
      hmem_of_comparable ⊥ fun _ _ ↦ Or.inr bot_le
    rcases hbot_mem with ⟨i, hi⟩
    have hi0 : i = 0 := by
      by_contra hne
      have hpos : (0 : Fin (L + 1)) < i := Fin.pos_iff_ne_zero.mpr hne
      have hlt : c 0 < c i := c.strictMono hpos
      rw [hi] at hlt
      exact not_lt_of_ge bot_le hlt
    rwa [hi0] at hi
  have htop : c (Fin.last L) = ⊤ := by
    have htop_mem : (⊤ : ChainBundle K n) ∈ Set.range c :=
      hmem_of_comparable ⊤ fun _ _ ↦ Or.inl le_top
    rcases htop_mem with ⟨i, hi⟩
    have hilast : i = Fin.last L := by
      by_contra hne
      have hlt_i : i < Fin.last L := lt_of_le_of_ne (Fin.le_last i) hne
      have hlt : c i < c (Fin.last L) := c.strictMono hlt_i
      rw [hi] at hlt
      exact not_lt_of_ge le_top hlt
    rwa [hilast] at hi
  have hstep : ∀ q : Fin L, ∃! k : Fin K,
      (c q.succ k : ℕ) = (c q.castSucc k : ℕ) + 1 ∧
      ∀ j : Fin K, j ≠ k → c q.succ j = c q.castSucc j := by
    intro q
    have hlt_q : c q.castSucc < c q.succ := c.strictMono Fin.castSucc_lt_succ
    rcases chainBundle_step_exists hlt_q with ⟨k₀, hbound, hw_gt, hw_le⟩
    set w : ChainBundle K n := Function.update (c q.castSucc) k₀ ⟨(c q.castSucc k₀ : ℕ) + 1, hbound⟩
    have hw_mem : w ∈ Set.range c := by
      refine hmem_of_comparable w ?_
      rintro _ ⟨i, rfl⟩
      rcases le_or_gt i q.castSucc with hi1 | hi2
      · exact Or.inl (le_trans (c.monotone hi1) hw_gt.le)
      · have hsucc_le : q.succ ≤ i := Nat.succ_le_of_lt hi2
        exact Or.inr (le_trans hw_le (c.monotone hsucc_le))
    rcases hw_mem with ⟨i, hi⟩
    have hi_eq : i = q.succ := by
      have hgt_i : q.castSucc < i := by
        rw [← c.lt_iff_lt, hi]
        exact hw_gt
      have hle_i : i ≤ q.succ := by
        rw [← c.le_iff_le, hi]
        exact hw_le
      exact le_antisymm hle_i (Nat.succ_le_of_lt hgt_i)
    rw [hi_eq] at hi
    refine ⟨k₀, ⟨?_, ?_⟩, ?_⟩
    · have h0 := congrFun hi k₀
      simp only [w, Function.update_self] at h0
      exact Fin.ext_iff.mp h0
    · intro j hj
      have hj0 := congrFun hi j
      simp only [w, Function.update_of_ne hj] at hj0
      exact hj0
    · intro k' ⟨hk'_inc, _⟩
      by_contra hne
      have hk'0 := congrFun hi k'
      simp only [w, Function.update_of_ne hne] at hk'0
      have hval : (c q.succ k' : ℕ) = (c q.castSucc k' : ℕ) := congrArg Fin.val hk'0
      omega
  have hL : L = ∑ k : Fin K, n k := by
    have hheight_step : ∀ q : Fin L,
        bundleHeight (c q.succ) - bundleHeight (c q.castSucc) = 1 := by
      intro q
      rcases hstep q with ⟨k₀, ⟨hk₀_eq, hother⟩, _⟩
      simp only [bundleHeight_apply, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀_eq]
      · intro j _ hj
        simp [hother j hj]
      · intro hnot
        exact absurd (Finset.mem_univ k₀) hnot
    have hsum := sum_chainIncrement (bundleHeight (n := n)) c
    simp only [chainIncrement_apply, hheight_step, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, htop, hbot, bundleHeight_top, bundleHeight_bot,
      sub_zero] at hsum
    exact Nat.cast_injective hsum
  exact ⟨hbot, htop, hstep, hL⟩

/-- Every maximal chain in `ChainBundle K n` has unit height increments at every step. -/
theorem chainBundle_height_increment_one {K : ℕ} {n : Fin K → ℕ} {L : ℕ}
    (c : Fin (L + 1) ↪o ChainBundle K n)
    (hmax : IsMaxChain (· ≤ ·) (Set.range c)) (q : Fin L) :
    chainIncrement (bundleHeight (n := n)) c q = 1 := by
  rcases (chainBundle_maxChain_props c hmax).2.2.1 q with ⟨k₀, ⟨hk₀_eq, hother⟩, _⟩
  simp only [chainIncrement_apply, bundleHeight_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k₀]
  · simp [hk₀_eq]
  · intro j _ hj
    simp [hother j hj]
  · intro hnot
    exact absurd (Finset.mem_univ k₀) hnot

/-- Relative Divergence on a chain bundle $W = \prod_{k=1}^K \{0, \dots, n_k\}$,
defined as the infimum of chain Relative Divergences over all maximal chains in $W$. -/
@[expose]
noncomputable def bundleRelDiv {K : ℕ} {n : Fin K → ℕ}
    (F G : ChainBundle K n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (L : ℕ) (c : Fin (L + 1) ↪o ChainBundle K n),
    IsMaxChain (· ≤ ·) (Set.range c) ∧ r = chainRelDiv F G c}

/-- General Entropy $\mathcal{H}(F)\vert_W = \mathcal{D}(F \Vert N)\vert_W$ on a
chain bundle with respect to the height function `bundleHeight`. -/
@[expose]
noncomputable def bundleGeneralEntropy {K : ℕ} {n : Fin K → ℕ}
    (F : ChainBundle K n → ℝ) : ℝ :=
  bundleRelDiv F (bundleHeight (n := n))

private lemma bundleHeightNat_bot {K : ℕ} (n : Fin K → ℕ) :
    bundleHeightNat (⊥ : ChainBundle K n) = 0 := by
  simp [bundleHeightNat_apply, bot_eq_zero]

private lemma exists_maxChain_chainBundle {K : ℕ} (n : Fin K → ℕ) :
    ∃ (L : ℕ) (c : Fin (L + 1) ↪o ChainBundle K n),
      IsMaxChain (· ≤ ·) (Set.range c) := by
  have hsingle : IsChain (· ≤ ·) ({⊥} : Set (ChainBundle K n)) := Set.subsingleton_singleton.isChain
  rcases hsingle.exists_maxChain with ⟨C, hCmax, _⟩
  have hCfin : C.Finite := Set.toFinite C
  let L := hCfin.toFinset.card - 1
  have hcard : hCfin.toFinset.card = L + 1 := by
    have hne : hCfin.toFinset.Nonempty := by
      refine ⟨⊥, hCfin.mem_toFinset.mpr ?_⟩
      have hss : C ⊆ insert (⊥ : ChainBundle K n) C := Set.subset_insert _ _
      have hch : IsChain (· ≤ ·) (insert (⊥ : ChainBundle K n) C) :=
        hCmax.1.insert fun _ _ _ ↦ Or.inl bot_le
      rw [hCmax.2 hch hss]
      exact Set.mem_insert _ _
    have hpos : 0 < hCfin.toFinset.card := Finset.Nonempty.card_pos hne
    omega
  classical
  let instLin : LinearOrder hCfin.toFinset :=
    { le_total := fun a b ↦ by
        rcases eq_or_ne a b with rfl | hne
        · exact Or.inl le_rfl
        · exact hCmax.1 (hCfin.mem_toFinset.mp a.2) (hCfin.mem_toFinset.mp b.2)
            (Subtype.coe_ne_coe.mpr hne)
      toDecidableLE := Classical.decRel _ }
  let e0 := @Finset.orderIsoOfFin hCfin.toFinset instLin Finset.univ (L + 1)
    (by simpa [Finset.card_univ] using hcard)
  let c : Fin (L + 1) ↪o ChainBundle K n :=
    e0.toOrderEmbedding.trans ((OrderEmbedding.subtype _).trans (OrderEmbedding.subtype _))
  have hrange : Set.range c = C := by
    ext x
    simp only [c, RelEmbedding.trans_apply, OrderEmbedding.subtype_apply, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact hCfin.mem_toFinset.mp (e0 i).1.2
    · intro hx
      refine ⟨e0.symm ⟨⟨x, hCfin.mem_toFinset.mpr hx⟩, Finset.mem_univ _⟩, ?_⟩
      change (((e0 (e0.symm ⟨⟨x, hCfin.mem_toFinset.mpr hx⟩, Finset.mem_univ _⟩) :
        {y : hCfin.toFinset // y ∈ Finset.univ}) : hCfin.toFinset) : ChainBundle K n) = x
      rw [e0.apply_symm_apply]
  exact ⟨L, c, hrange ▸ hCmax⟩

/-! ### Height-dependent grading functions on chain bundles (Equation 11) -/

/-- A height-dependent grading function $F(\vec{i}) = \varphi(N(\vec{i}))$ on
`ChainBundle K n`, where $Q = \sum_{k=1}^K n_k$. -/
@[expose]
def heightDependentGF {K : ℕ} (n : Fin K → ℕ)
    (φ : Fin ((∑ k : Fin K, n k) + 1) → ℝ) (v : ChainBundle K n) : ℝ :=
  φ ⟨bundleHeightNat v, Nat.lt_succ_of_le (Finset.sum_le_sum fun k _ ↦
    Nat.le_of_lt_succ (v k).isLt)⟩

/-- Along any maximal chain in `ChainBundle K n`, `bundleGeneralEntropy` of a
height-dependent grading function reduces to the 1D chain General Entropy of `φ`. -/
theorem bundleGeneralEntropy_heightDependent {K : ℕ} (n : Fin K → ℕ)
    (φ : Fin ((∑ k : Fin K, n k) + 1) → ℝ) :
    bundleGeneralEntropy (heightDependentGF n φ) =
      chainGeneralEntropy φ (RelEmbedding.refl (· ≤ ·)) := by
  have hconst : ∀ (L : ℕ) (c : Fin (L + 1) ↪o ChainBundle K n),
      IsMaxChain (· ≤ ·) (Set.range c) →
        chainRelDiv (heightDependentGF n φ) (bundleHeight (n := n)) c =
          chainGeneralEntropy φ (RelEmbedding.refl (· ≤ ·)) := by
    intro L c hmax
    rcases chainBundle_maxChain_props c hmax with ⟨hbot, _, _, hL⟩
    subst hL
    have hidx : ∀ i : Fin ((∑ k : Fin K, n k) + 1),
        bundleHeightNat (c i) = i.val := by
      intro i
      induction i using Fin.induction with
      | zero => rw [hbot]; exact bundleHeightNat_bot n
      | succ j ih =>
        have h1 := chainBundle_height_increment_one c hmax j
        simp only [chainIncrement_apply, bundleHeight_eq_cast] at h1
        have hnat : bundleHeightNat (c j.succ) = bundleHeightNat (c j.castSucc) + 1 := by
          exact_mod_cast (show (bundleHeightNat (c j.succ) : ℝ) =
            (bundleHeightNat (c j.castSucc) : ℝ) + 1 by linarith)
        rw [hnat, ih]
        simp
    simp only [chainRelDiv_def, chainGeneralEntropy_def]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hN : chainIncrement (bundleHeight (n := n)) c q = 1 :=
      chainBundle_height_increment_one c hmax q
    have hF : chainIncrement (heightDependentGF n φ) c q =
        chainIncrement φ (RelEmbedding.refl (· ≤ ·)) q := by
      simp only [chainIncrement_apply, heightDependentGF, RelEmbedding.refl_apply]
      have hs : (⟨bundleHeightNat (c q.succ),
          Nat.lt_succ_of_le (Finset.sum_le_sum fun k _ ↦
            Nat.le_of_lt_succ (c q.succ k).isLt)⟩ :
          Fin ((∑ k : Fin K, n k) + 1)) = q.succ :=
        Fin.ext (hidx q.succ)
      have hc : (⟨bundleHeightNat (c q.castSucc),
          Nat.lt_succ_of_le (Finset.sum_le_sum fun k _ ↦
            Nat.le_of_lt_succ (c q.castSucc k).isLt)⟩ :
          Fin ((∑ k : Fin K, n k) + 1)) = q.castSucc :=
        Fin.ext (hidx q.castSucc)
      rw [hs, hc]
    rw [hN, div_one, hF]
  rw [bundleGeneralEntropy, bundleRelDiv]
  have heq_set : {r : ℝ | ∃ (L : ℕ) (c : Fin (L + 1) ↪o ChainBundle K n),
      IsMaxChain (· ≤ ·) (Set.range c) ∧
        r = chainRelDiv (heightDependentGF n φ) (bundleHeight (n := n)) c} =
      {chainGeneralEntropy φ (RelEmbedding.refl (· ≤ ·))} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨L, c, hmax, rfl⟩
      exact hconst L c hmax
    · rintro rfl
      rcases exists_maxChain_chainBundle n with ⟨L, c, hmax⟩
      exact ⟨L, c, hmax, (hconst L c hmax).symm⟩
  rw [heq_set, csInf_singleton]

/-- **Equation `(11)` (Height-dependent MRDP on chain bundles)**: for $Q = \sum_{k=1}^K n_k > 0$
and fixed boundary values $F(\vec{0}) = m < M = F(\vec{n})$, the General Entropy of any
height-dependent grading function $F(\vec{i}) = \varphi(N(\vec{i}))$ is bounded above by
$(M - m)\ln Q - (M - m)\ln(M - m)$, with equality if and only if
$F(\vec{i}) = m + N(\vec{i})\frac{M - m}{Q}$. -/
theorem heightDependent_mrdp_unique_max {K : ℕ} (n : Fin K → ℕ)
    (hQ : 0 < ∑ k : Fin K, n k) {m M : ℝ} (hmM : m < M)
    (φ : Fin ((∑ k : Fin K, n k) + 1) → ℝ)
    (hφ_gf : IsGradingFunction φ)
    (hφ_zero : φ 0 = m) (hφ_last : φ (Fin.last (∑ k : Fin K, n k)) = M) :
    let Q := ∑ k : Fin K, n k
    bundleGeneralEntropy (heightDependentGF n φ) ≤
      (M - m) * Real.log Q - (M - m) * Real.log (M - m) ∧
    (bundleGeneralEntropy (heightDependentGF n φ) =
      (M - m) * Real.log Q - (M - m) * Real.log (M - m) ↔
      ∀ v : ChainBundle K n,
        heightDependentGF n φ v = m + bundleHeight v * ((M - m) / (Q : ℝ))) := by
  intro Q
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hMm_pos : 0 < M - m := sub_pos.mpr hmM
  let idC : Fin (Q + 1) ↪o Fin (Q + 1) := RelEmbedding.refl (· ≤ ·)
  have hφ_last' : φ (Fin.last Q) = M := hφ_last
  have hnorm := chainGeneralEntropy_normalized hφ_gf idC hQ
  simp only [idC, RelEmbedding.refl_apply, hφ_zero] at hnorm
  rw [hφ_last'] at hnorm
  let φhat := normalizedGF m M φ
  let p : Fin Q → ℝ := fun q ↦ chainIncrement φhat idC q
  have hp_nonneg : ∀ q : Fin Q, 0 ≤ p q := by
    intro q
    simp only [p, chainIncrement_apply, φhat, normalizedGF_apply, idC, RelEmbedding.refl_apply]
    rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr (by linarith [hφ_gf.monotone (Fin.castSucc_le_succ q)]))
      hMm_pos.le
  have hp_sum : ∑ q : Fin Q, p q = 1 := by
    simp only [p, sum_chainIncrement, idC, RelEmbedding.refl_apply, φhat, normalizedGF_apply,
      hφ_zero, sub_self, zero_div, sub_zero]
    rw [hφ_last']
    exact div_self hMm_pos.ne'
  have hent_eq : chainGeneralEntropy φhat idC = - ∑ q : Fin Q, p q * Real.log (p q) :=
    chainGeneralEntropy_def φhat idC
  have hub := shannonEntropy_le_log hQ hp_nonneg hp_sum
  have heq_iff := shannonEntropy_eq_log_iff hQ hp_nonneg hp_sum
  rw [bundleGeneralEntropy_heightDependent]
  refine ⟨?_, ?_⟩
  · rw [hnorm, hent_eq]
    nlinarith
  · rw [hnorm, hent_eq]
    constructor
    · intro heq v
      have hshan : - ∑ q : Fin Q, p q * Real.log (p q) = Real.log Q := by
        nlinarith [hMm_pos]
      have hunif := heq_iff.mp hshan
      have hφ_formula : ∀ i : Fin (Q + 1), φ i = m + (i : ℝ) * ((M - m) / (Q : ℝ)) := by
        intro i
        induction i using Fin.induction with
        | zero => simp [hφ_zero]
        | succ j ih =>
          have hstep := hunif j
          simp only [p, chainIncrement_apply, idC, RelEmbedding.refl_apply, φhat,
            normalizedGF_apply] at hstep
          field_simp [hMm_pos.ne', hQ_pos.ne'] at hstep
          have hstep' : (φ j.succ - φ j.castSucc) * (Q : ℝ) = M - m := by
            change (φ j.succ - m - (φ j.castSucc - m)) * (Q : ℝ) = M - m at hstep
            linarith
          have hdiff : φ j.succ - φ j.castSucc = (M - m) / (Q : ℝ) := by
            rw [eq_div_iff hQ_pos.ne']
            exact hstep'
          have hcast : ((j.succ : Fin (Q + 1)) : ℝ) = ((j.castSucc : Fin (Q + 1)) : ℝ) + 1 := by
            simp
          rw [hcast]
          linarith
      simp only [heightDependentGF, hφ_formula, bundleHeight_eq_cast]
    · intro hlin
      have hunif : ∀ q : Fin Q, p q = 1 / (Q : ℝ) := by
        intro q
        have hex : ∀ r : Fin (Q + 1), ∃ v : ChainBundle K n, bundleHeightNat v = r.val := by
          intro r
          rcases exists_maxChain_chainBundle n with ⟨L, c, hmax⟩
          rcases chainBundle_maxChain_props c hmax with ⟨hbot, _, _, hL⟩
          subst hL
          refine ⟨c r, ?_⟩
          induction r using Fin.induction with
          | zero => rw [hbot]; exact bundleHeightNat_bot n
          | succ j ih =>
            have h1 := chainBundle_height_increment_one c hmax j
            simp only [chainIncrement_apply, bundleHeight_eq_cast] at h1
            have hnat : bundleHeightNat (c j.succ) = bundleHeightNat (c j.castSucc) + 1 := by
              exact_mod_cast (show (bundleHeightNat (c j.succ) : ℝ) =
                (bundleHeightNat (c j.castSucc) : ℝ) + 1 by linarith)
            rw [hnat, ih]
            simp
        rcases hex q.castSucc with ⟨v₁, hv₁⟩
        rcases hex q.succ with ⟨v₂, hv₂⟩
        have h1 := hlin v₁
        have h2 := hlin v₂
        simp only [heightDependentGF, bundleHeight_eq_cast, hv₁, hv₂] at h1 h2
        have h1' : φ q.castSucc = m + (q.castSucc : ℝ) * ((M - m) / (Q : ℝ)) := by
          have hfin : (⟨q.castSucc.val, _⟩ : Fin (Q + 1)) = q.castSucc := Fin.ext rfl
          rwa [hfin] at h1
        have h2' : φ q.succ = m + (q.succ : ℝ) * ((M - m) / (Q : ℝ)) := by
          have hfin : (⟨q.succ.val, _⟩ : Fin (Q + 1)) = q.succ := Fin.ext rfl
          rwa [hfin] at h2
        simp only [p, chainIncrement_apply, idC, RelEmbedding.refl_apply, φhat,
          normalizedGF_apply, h1', h2']
        have hcast : ((q.succ : Fin (Q + 1)) : ℝ) = ((q.castSucc : Fin (Q + 1)) : ℝ) + 1 := by
          simp
        rw [hcast]
        field_simp [hMm_pos.ne', hQ_pos.ne']
        ring
      rw [heq_iff.mpr hunif]

/-! ### Proposition 4.1.1: Additively separable grading functions on chain bundles -/

/-- Additively separable function $F(\vec{i}) = \sum_{k=1}^K F_k(i_k)$ on a chain bundle. -/
@[expose]
def addSepGF {K : ℕ} {n : Fin K → ℕ}
    (F : ∀ k : Fin K, Fin (n k + 1) → ℝ) (v : ChainBundle K n) : ℝ :=
  ∑ k : Fin K, F k (v k)

@[simp]
theorem addSepGF_apply {K : ℕ} {n : Fin K → ℕ}
    (F : ∀ k : Fin K, Fin (n k + 1) → ℝ) (v : ChainBundle K n) :
    addSepGF F v = ∑ k : Fin K, F k (v k) :=
  rfl

/-- If each component `F k` is a grading function on `Fin (n k + 1)`, then `addSepGF F`
is a grading function on `ChainBundle K n`. -/
theorem isGradingFunction_addSepGF {K : ℕ} {n : Fin K → ℕ}
    {F : ∀ k : Fin K, Fin (n k + 1) → ℝ} (hF : ∀ k : Fin K, IsGradingFunction (F k)) :
    IsGradingFunction (addSepGF F) := by
  intro u v huv
  rw [Pi.lt_def] at huv
  rcases huv with ⟨hle, k₀, hk₀⟩
  simp only [addSepGF_apply]
  refine Finset.sum_lt_sum (fun k _ ↦ (hF k).monotone (hle k)) ?_
  exact ⟨k₀, Finset.mem_univ k₀, hF k₀ hk₀⟩

private lemma chainRelDiv_addSepGF_prefix {K : ℕ} {n : Fin K → ℕ}
    (F G : ∀ k : Fin K, Fin (n k + 1) → ℝ) {L : ℕ}
    (c : Fin (L + 1) ↪o ChainBundle K n)
    (hbot : c 0 = ⊥)
    (hstep : ∀ q : Fin L, ∃! k : Fin K,
      (c q.succ k : ℕ) = (c q.castSucc k : ℕ) + 1 ∧
      ∀ j : Fin K, j ≠ k → c q.succ j = c q.castSucc j)
    (t : ℕ) (ht : t ≤ L) :
    - ∑ q ∈ Finset.univ.filter (fun q : Fin L ↦ q.val < t),
        chainIncrement (addSepGF F) c q *
          Real.log (chainIncrement (addSepGF F) c q / chainIncrement (addSepGF G) c q) =
      ∑ k : Fin K, - ∑ j ∈ Finset.univ.filter (fun j : Fin (n k) ↦
          j.val < (c ⟨t, Nat.lt_succ_of_le ht⟩ k : ℕ)),
        (F k j.succ - F k j.castSucc) *
          Real.log ((F k j.succ - F k j.castSucc) / (G k j.succ - G k j.castSucc)) := by
  induction t with
  | zero =>
    simp [hbot, bot_eq_zero]
  | succ t ih =>
    have ht' : t ≤ L := Nat.le_of_succ_le ht
    let q₀ : Fin L := ⟨t, ht⟩
    have hfilt_q : Finset.univ.filter (fun q : Fin L ↦ q.val < t + 1) =
        insert q₀ (Finset.univ.filter (fun q : Fin L ↦ q.val < t)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, q₀]
      omega
    have hnotmem_q : q₀ ∉ Finset.univ.filter (fun q : Fin L ↦ q.val < t) := by
      simp [q₀]
    rw [hfilt_q, Finset.sum_insert hnotmem_q, neg_add, ih ht']
    rcases hstep q₀ with ⟨k₀, ⟨hk₀_eq, hother⟩, _⟩
    have hbound : (c q₀.castSucc k₀ : ℕ) + 1 < n k₀ + 1 := by
      have : (c q₀.succ k₀ : ℕ) < n k₀ + 1 := (c q₀.succ k₀).isLt
      omega
    have hincF : chainIncrement (addSepGF F) c q₀ =
        F k₀ ⟨(c q₀.castSucc k₀ : ℕ) + 1, hbound⟩ - F k₀ (c q₀.castSucc k₀) := by
      simp only [chainIncrement_apply, addSepGF_apply, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k₀]
      · congr 1
        exact congrArg (F k₀) (Fin.ext hk₀_eq)
      · intro j _ hj
        simp [hother j hj]
      · intro hnot
        exact absurd (Finset.mem_univ k₀) hnot
    have hincG : chainIncrement (addSepGF G) c q₀ =
        G k₀ ⟨(c q₀.castSucc k₀ : ℕ) + 1, hbound⟩ - G k₀ (c q₀.castSucc k₀) := by
      simp only [chainIncrement_apply, addSepGF_apply, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k₀]
      · congr 1
        exact congrArg (G k₀) (Fin.ext hk₀_eq)
      · intro j _ hj
        simp [hother j hj]
      · intro hnot
        exact absurd (Finset.mem_univ k₀) hnot
    have hq₀_cast : (⟨t, Nat.lt_succ_of_le ht'⟩ : Fin (L + 1)) = q₀.castSucc := rfl
    have hq₀_succ : (⟨t + 1, Nat.lt_succ_of_le ht⟩ : Fin (L + 1)) = q₀.succ := rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hrest :
        ∑ k ∈ Finset.univ.erase k₀,
          - ∑ j ∈ Finset.univ.filter (fun j : Fin (n k) ↦
              j.val < (c ⟨t, Nat.lt_succ_of_le ht'⟩ k : ℕ)),
            (F k j.succ - F k j.castSucc) *
              Real.log ((F k j.succ - F k j.castSucc) / (G k j.succ - G k j.castSucc)) =
        ∑ k ∈ Finset.univ.erase k₀,
          - ∑ j ∈ Finset.univ.filter (fun j : Fin (n k) ↦
              j.val < (c ⟨t + 1, Nat.lt_succ_of_le ht⟩ k : ℕ)),
            (F k j.succ - F k j.castSucc) *
              Real.log ((F k j.succ - F k j.castSucc) / (G k j.succ - G k j.castSucc)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hsame : (c ⟨t + 1, Nat.lt_succ_of_le ht⟩ k : ℕ) =
          (c ⟨t, Nat.lt_succ_of_le ht'⟩ k : ℕ) := by
        rw [hq₀_succ, hq₀_cast, hother k hne]
      rw [hsame]
    rw [hrest]
    let j₀ : Fin (n k₀) := ⟨(c q₀.castSucc k₀ : ℕ), Nat.lt_of_succ_lt_succ hbound⟩
    have hfilt_j : Finset.univ.filter (fun j : Fin (n k₀) ↦
        j.val < (c ⟨t + 1, Nat.lt_succ_of_le ht⟩ k₀ : ℕ)) =
        insert j₀ (Finset.univ.filter (fun j : Fin (n k₀) ↦
          j.val < (c ⟨t, Nat.lt_succ_of_le ht'⟩ k₀ : ℕ))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j₀, hq₀_cast, hq₀_succ, hk₀_eq]
      omega
    have hnotmem_j : j₀ ∉ Finset.univ.filter (fun j : Fin (n k₀) ↦
        j.val < (c ⟨t, Nat.lt_succ_of_le ht'⟩ k₀ : ℕ)) := by
      simp [j₀, hq₀_cast]
    rw [hfilt_j, Finset.sum_insert hnotmem_j, neg_add, hincF, hincG]
    have hj₀_cast : j₀.castSucc = c q₀.castSucc k₀ := Fin.ext rfl
    have hj₀_succ : j₀.succ = ⟨(c q₀.castSucc k₀ : ℕ) + 1, hbound⟩ := Fin.ext rfl
    rw [hj₀_cast, hj₀_succ]
    ring

/-- **Proposition 4.1.1**: If $F(\vec{i}) = \sum_{k=1}^K F_k(i_k)$ and
$G(\vec{i}) = \sum_{k=1}^K G_k(i_k)$ are additively separable functions on a chain bundle
$W = \prod_{k=1}^K \{0, \dots, n_k\}$, then Relative Divergence decomposes as
$\mathcal{D}(F \Vert G)\vert_W = \sum_{k=1}^K \mathcal{D}(F_k \Vert G_k)\vert_{W_k}$. -/
theorem prop_4_1_1_additively_separable {K : ℕ} {n : Fin K → ℕ}
    (F G : ∀ k : Fin K, Fin (n k + 1) → ℝ) :
    bundleRelDiv (addSepGF F) (addSepGF G) =
      ∑ k : Fin K, chainRelDiv (F k) (G k) (RelEmbedding.refl (· ≤ ·)) := by
  have hconst : ∀ (L : ℕ) (c : Fin (L + 1) ↪o ChainBundle K n),
      IsMaxChain (· ≤ ·) (Set.range c) →
        chainRelDiv (addSepGF F) (addSepGF G) c =
          ∑ k : Fin K, chainRelDiv (F k) (G k) (RelEmbedding.refl (· ≤ ·)) := by
    intro L c hmax
    rcases chainBundle_maxChain_props c hmax with ⟨hbot, htop, hstep, _⟩
    have hpref := chainRelDiv_addSepGF_prefix F G c hbot hstep L le_rfl
    have hfiltL : Finset.univ.filter (fun q : Fin L ↦ q.val < L) = Finset.univ := by
      ext q; simp
    have hlast : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
    rw [hfiltL, hlast, htop] at hpref
    simp only [chainRelDiv_def, RelEmbedding.refl_apply, chainIncrement_apply] at hpref ⊢
    rw [hpref]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfiltk : Finset.univ.filter (fun j : Fin (n k) ↦
        j.val < ((⊤ : ChainBundle K n) k : ℕ)) = Finset.univ := by
      ext j; simp
    rw [hfiltk]
  rw [bundleRelDiv]
  have heq_set : {r : ℝ | ∃ (L : ℕ) (c : Fin (L + 1) ↪o ChainBundle K n),
      IsMaxChain (· ≤ ·) (Set.range c) ∧
        r = chainRelDiv (addSepGF F) (addSepGF G) c} =
      {∑ k : Fin K, chainRelDiv (F k) (G k) (RelEmbedding.refl (· ≤ ·))} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨L, c, hmax, rfl⟩
      exact hconst L c hmax
    · rintro rfl
      rcases exists_maxChain_chainBundle n with ⟨L, c, hmax⟩
      exact ⟨L, c, hmax, (hconst L c hmax).symm⟩
  rw [heq_set, csInf_singleton]

/-- Specialization of Proposition 4.1.1 (Equation `(12)`) to the height null function
$N(\vec{i}) = \sum_{k=1}^K i_k$: $\mathcal{D}(F \Vert N)\vert_W = \sum_{k=1}^K
\mathcal{D}(F_k \Vert N_k)\vert_{W_k}$. -/
theorem prop_4_1_1_generalEntropy {K : ℕ} {n : Fin K → ℕ}
    (F : ∀ k : Fin K, Fin (n k + 1) → ℝ) :
    bundleGeneralEntropy (addSepGF F) =
      ∑ k : Fin K, chainGeneralEntropy (F k) (RelEmbedding.refl (· ≤ ·)) := by
  have hN : (bundleHeight (n := n)) = addSepGF (fun k ↦ natChainGF (n k)) := by
    ext v; simp [bundleHeight, addSepGF, natChainGF_apply]
  rw [bundleGeneralEntropy, hN, prop_4_1_1_additively_separable]
  refine Finset.sum_congr rfl fun k _ ↦ chainRelDiv_natChainGF_refl (F k)

/-! ### Section 4.1: Parameter-controlled grading functions (Equation 13) -/

/-- Exact Relative Divergence of a parameter-controlled additively separable grading
function $F(\vec{i}) = \sum_{k=1}^K p_k F_k(i_k)$ from $G(\vec{i}) = c \sum_{k=1}^K i_k$
($c > 0$, $p_k > 0$), where $D_k = \mathcal{H}(F_k)\vert_{W_k}$ and $F_k(0) = m_k$,
$F_k(n_k) = M_k$. -/
theorem bundleRelDiv_paramControlled {K : ℕ} {n : Fin K → ℕ}
    (F : ∀ k : Fin K, Fin (n k + 1) → ℝ)
    (hF : ∀ k : Fin K, IsGradingFunction (F k))
    {p : Fin K → ℝ} (hp : ∀ k : Fin K, 0 < p k) {c : ℝ} (hc : 0 < c) :
    let m : Fin K → ℝ := fun k ↦ F k 0
    let M : Fin K → ℝ := fun k ↦ F k (Fin.last (n k))
    let D : Fin K → ℝ := fun k ↦ chainGeneralEntropy (F k) (RelEmbedding.refl (· ≤ ·))
    bundleRelDiv (addSepGF fun k i ↦ p k * F k i) (fun v ↦ c * bundleHeight v) =
      (∑ k : Fin K, p k * (D k - (M k - m k) * Real.log (p k))) +
        Real.log c * ∑ k : Fin K, (M k - m k) * p k := by
  intro m M D
  have hG : (fun v : ChainBundle K n ↦ c * bundleHeight v) =
      addSepGF (fun k i ↦ c * natChainGF (n k) i) := by
    ext v
    simp [bundleHeight, addSepGF, natChainGF_apply, Finset.mul_sum]
  rw [hG, prop_4_1_1_additively_separable]
  have hterm : ∀ k : Fin K,
      chainRelDiv (fun i ↦ p k * F k i) (fun i ↦ c * natChainGF (n k) i)
        (RelEmbedding.refl (· ≤ ·)) =
        p k * (D k - (M k - m k) * Real.log (p k)) + Real.log c * ((M k - m k) * p k) := by
    intro k
    let idK : Fin (n k + 1) ↪o Fin (n k + 1) := RelEmbedding.refl (· ≤ ·)
    have hinner : ∀ j : Fin (n k),
        chainIncrement (fun i ↦ p k * F k i) idK j *
          Real.log (chainIncrement (fun i ↦ p k * F k i) idK j /
            chainIncrement (fun i ↦ c * natChainGF (n k) i) idK j) =
          p k * (chainIncrement (F k) idK j * Real.log (chainIncrement (F k) idK j)) +
            (p k * Real.log (p k) - p k * Real.log c) * chainIncrement (F k) idK j := by
      intro j
      have hfj : 0 < chainIncrement (F k) idK j := chainIncrement_pos (hF k) idK j
      have hnum : chainIncrement (fun i ↦ p k * F k i) idK j =
          p k * chainIncrement (F k) idK j := by
        simp [chainIncrement_apply, mul_sub]
      have hden : chainIncrement (fun i ↦ c * natChainGF (n k) i) idK j = c := by
        simp only [chainIncrement_apply, natChainGF_apply, idK, RelEmbedding.refl_apply,
          Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_castSucc]
        ring
      rw [hnum, hden, mul_div_assoc,
        Real.log_mul (hp k).ne' (div_pos hfj hc).ne',
        Real.log_div hfj.ne' hc.ne']
      ring
    simp only [chainRelDiv_def, hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_chainIncrement, idK, RelEmbedding.refl_apply, D, chainGeneralEntropy_def, m, M]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.mul_sum]

/-- Objective functional $\sum_{k=1}^K p_k [D_k - (M_k - m_k)\ln p_k]$ of Equation `(13)`. -/
@[expose]
noncomputable def paramControlledObj {K : ℕ} (D m M p : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, p k * (D k - (M k - m k) * Real.log (p k))

/-- Optimal probability weights $p_k(\lambda) = \exp(-1 + (D_k - \lambda)/(M_k - m_k))$. -/
@[expose]
noncomputable def paramControlledOptProb {K : ℕ} (D m M : Fin K → ℝ) (lam : ℝ)
    (k : Fin K) : ℝ :=
  Real.exp (- 1 + (D k - lam) / (M k - m k))

/-- Existence and uniqueness of the normalizing multiplier $\lambda \in \mathbb{R}$ such
that $\sum_{k=1}^K \exp(-1 + (D_k - \lambda)/(M_k - m_k)) = 1$ (for $K \ge 1$ and $m_k < M_k$). -/
theorem existsUnique_lagrangeMultiplier {K : ℕ} (hK : 0 < K) (D m M : Fin K → ℝ)
    (hmM : ∀ k : Fin K, m k < M k) :
    ∃! lam : ℝ, ∑ k : Fin K, paramControlledOptProb D m M lam k = 1 := by
  let S : ℝ → ℝ := fun lam ↦ ∑ k : Fin K, paramControlledOptProb D m M lam k
  have hS_cont : Continuous S := by
    unfold S paramControlledOptProb
    fun_prop
  have hS_strictAnti : StrictAnti S := by
    intro a b hab
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k _ ↦ ?_
    have hΔ : 0 < M k - m k := sub_pos.mpr (hmM k)
    refine Real.exp_lt_exp.mpr ?_
    linarith [div_lt_div_of_pos_right (sub_lt_sub_left hab (D k)) hΔ]
  have hex_hi : ∃ hi : ℝ, S hi < 1 := by
    let B : ℝ := Finset.sup' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      (fun k ↦ |D k| + (M k - m k) * (Real.log (K : ℝ) + 2))
    refine ⟨B, ?_⟩
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hterm : ∀ k : Fin K, paramControlledOptProb D m M B k < 1 / (K : ℝ) := by
      intro k
      have hΔ : 0 < M k - m k := sub_pos.mpr (hmM k)
      have hBk : |D k| + (M k - m k) * (Real.log (K : ℝ) + 2) ≤ B :=
        Finset.le_sup' (fun j ↦ |D j| + (M j - m j) * (Real.log (K : ℝ) + 2)) (Finset.mem_univ k)
      have hDk : D k ≤ |D k| := le_abs_self (D k)
      have hquot : - 1 + (D k - B) / (M k - m k) < - Real.log (K : ℝ) := by
        have hlt1 : D k - B < - (M k - m k) * (Real.log (K : ℝ) + 1) := by nlinarith
        have hlt2 : (D k - B) / (M k - m k) < - (Real.log (K : ℝ) + 1) := by
          rw [div_lt_iff₀ hΔ]
          nlinarith
        linarith
      calc
        paramControlledOptProb D m M B k
            = Real.exp (- 1 + (D k - B) / (M k - m k)) := rfl
        _ < Real.exp (- Real.log (K : ℝ)) := Real.exp_lt_exp.mpr hquot
        _ = 1 / (K : ℝ) := by rw [Real.exp_neg, Real.exp_log hK_pos, one_div]
    calc
      S B < ∑ _k : Fin K, 1 / (K : ℝ) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k _ ↦ hterm k
      _ = 1 := by simp [mul_inv_cancel₀ hK_pos.ne']
  have hex_lo : ∃ lo : ℝ, 1 < S lo := by
    let k₀ : Fin K := ⟨0, hK⟩
    have hΔ : 0 < M k₀ - m k₀ := sub_pos.mpr (hmM k₀)
    refine ⟨D k₀ - 2 * (M k₀ - m k₀), ?_⟩
    have hterm0 : 1 < paramControlledOptProb D m M (D k₀ - 2 * (M k₀ - m k₀)) k₀ := by
      unfold paramControlledOptProb
      rw [Real.one_lt_exp_iff]
      have : (D k₀ - (D k₀ - 2 * (M k₀ - m k₀))) / (M k₀ - m k₀) = 2 := by
        field_simp [hΔ.ne']
        ring
      linarith
    have hle : paramControlledOptProb D m M (D k₀ - 2 * (M k₀ - m k₀)) k₀ ≤
        S (D k₀ - 2 * (M k₀ - m k₀)) :=
      Finset.single_le_sum
        (f := fun k ↦ paramControlledOptProb D m M (D k₀ - 2 * (M k₀ - m k₀)) k)
        (fun k _ ↦ Real.exp_nonneg _) (Finset.mem_univ k₀)
    linarith
  rcases hex_lo with ⟨lo, hlo⟩
  rcases hex_hi with ⟨hi, hhi⟩
  have hlo_lt_hi : lo < hi := by
    by_contra hge
    exact not_lt_of_ge (hS_strictAnti.antitone (not_lt.mp hge)) (lt_trans hhi hlo)
  have hmem : (1 : ℝ) ∈ Set.Icc (S hi) (S lo) := ⟨hhi.le, hlo.le⟩
  rcases intermediate_value_Icc' hlo_lt_hi.le hS_cont.continuousOn hmem with ⟨lam, _, hlam⟩
  refine ⟨lam, hlam, fun lam' hlam' ↦ ?_⟩
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · exact absurd (hS_strictAnti hlt) (by linarith)
  · rfl
  · exact absurd (hS_strictAnti hgt) (by linarith)

/-- **Equation `(13)` (MRDP for parameter-controlled grading functions)**: if $\lambda$ is the
unique normalizing multiplier satisfying $\sum_{k=1}^K \exp(-1 + (D_k - \lambda)/(M_k - m_k)) = 1$,
then $p^*_k = \exp(-1 + (D_k - \lambda)/(M_k - m_k))$ uniquely maximizes
$\sum_{k=1}^K p_k [D_k - (M_k - m_k)\ln p_k]$ over all nonnegative probability
vectors $p$. -/
theorem paramControlled_mrdp_unique_max {K : ℕ} (D m M : Fin K → ℝ)
    (hmM : ∀ k : Fin K, m k < M k) {lam : ℝ}
    (hnorm : ∑ k : Fin K, paramControlledOptProb D m M lam k = 1)
    {p : Fin K → ℝ} (hp_nonneg : ∀ k : Fin K, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1) :
    paramControlledObj D m M p ≤ paramControlledObj D m M (paramControlledOptProb D m M lam) ∧
    (paramControlledObj D m M p = paramControlledObj D m M (paramControlledOptProb D m M lam) ↔
      p = paramControlledOptProb D m M lam) := by
  let pStar := paramControlledOptProb D m M lam
  have hpStar_pos : ∀ k : Fin K, 0 < pStar k := fun _ ↦ Real.exp_pos _
  have hlog_pStar : ∀ k : Fin K,
      D k - (M k - m k) * Real.log (pStar k) = (M k - m k) + lam := by
    intro k
    have hΔ : 0 < M k - m k := sub_pos.mpr (hmM k)
    simp only [pStar, paramControlledOptProb, Real.log_exp]
    field_simp [hΔ.ne']
    ring
  have hopt_val : paramControlledObj D m M pStar =
      (∑ k : Fin K, (M k - m k) * pStar k) + lam := by
    have hnormStar : ∑ k : Fin K, pStar k = 1 := hnorm
    simp only [paramControlledObj, hlog_pStar, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hnormStar, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hp_val : paramControlledObj D m M p =
      (∑ k : Fin K, (M k - m k) * p k) + lam -
        ∑ k : Fin K, ((M k - m k) * p k) * Real.log (p k / pStar k) := by
    have hterm : ∀ k : Fin K,
        p k * (D k - (M k - m k) * Real.log (p k)) =
          (M k - m k) * p k + lam * p k -
            ((M k - m k) * p k) * Real.log (p k / pStar k) := by
      intro k
      rcases eq_or_lt_of_le (hp_nonneg k) with hk0 | hkpos
      · simp [← hk0]
      · have hlog_div : Real.log (p k / pStar k) = Real.log (p k) - Real.log (pStar k) :=
          Real.log_div hkpos.ne' (hpStar_pos k).ne'
        have hD := hlog_pStar k
        rw [hlog_div]
        linear_combination p k * hD
    simp only [paramControlledObj, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp_sum, mul_one]
  let f : Fin K → ℝ := fun k ↦ (M k - m k) * p k
  let a : Fin K → ℝ := fun k ↦ (M k - m k) * pStar k
  have hf_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ f k := fun k _ ↦
    mul_nonneg (sub_pos.mpr (hmM k)).le (hp_nonneg k)
  have ha_pos : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 < a k := fun k _ ↦
    mul_pos (sub_pos.mpr (hmM k)) (hpStar_pos k)
  have hdiv_eq : ∀ k : Fin K, f k / a k = p k / pStar k := by
    intro k
    exact mul_div_mul_left _ _ (sub_pos.mpr (hmM k)).ne'
  have hg := sum_neg_mul_log_div_le Finset.univ hf_nonneg ha_pos
  have heq_iff := sum_neg_mul_log_div_eq_iff Finset.univ hf_nonneg ha_pos
  simp only [f, a, hdiv_eq] at hg heq_iff
  refine ⟨?_, ?_⟩
  · linarith [hopt_val, hp_val, hg]
  · constructor
    · intro h
      have hgibbs : - ∑ k : Fin K, ((M k - m k) * p k) * Real.log (p k / pStar k) =
          (∑ k : Fin K, (M k - m k) * pStar k) - ∑ k : Fin K, (M k - m k) * p k := by
        linarith [hopt_val, hp_val, h]
      ext k
      have hk := (heq_iff.mp hgibbs) k (Finset.mem_univ k)
      exact mul_left_cancel₀ (sub_pos.mpr (hmM k)).ne' hk
    · intro hp_eq
      subst hp_eq
      rfl

end

end Papers.arxiv_2510_04314
