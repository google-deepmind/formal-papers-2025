module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, Erez Nesharim, "Sums of
   Laurent series with bounded partial quotients", arXiv:2511.11832,
   https://arxiv.org/abs/2511.11832, DOI: https://doi.org/10.2140/cnt.2026.15.9. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.Hankel
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.ContinuedFractions.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Definitions, Partial-Quotient Sets, and Hankel Characterization

This module defines the partial-quotient degree functional $d_n(\alpha) = \deg a_n(\alpha)$ on
formal Laurent series $K((t^{-1}))$, the bounded, lower-bounded, diverging, and strictly
increasing partial-quotient sets $\mathcal{F}(k)$, $\mathcal{S}(k)$, $\mathcal{G}$, and
$\mathcal{G}'$ (together with their real counterparts $F(k)$, $S(k)$, $G$, and $G'$), the open
sumset problem $G' + G' = \mathbb{R}$, and the Hankel-determinant criterion for membership in
$\mathcal{F}(k)$.

## Main declarations

- `Papers.arxiv_2511_11832.laurentPartialQuotDeg`
- `Papers.arxiv_2511_11832.laurentFSet`, `Papers.arxiv_2511_11832.laurentSSet`,
  `Papers.arxiv_2511_11832.laurentGSet`, `Papers.arxiv_2511_11832.laurentGPrimeSet`,
  `Papers.arxiv_2511_11832.laurentGPrimeSet_subset_laurentGSet`
- `Papers.arxiv_2511_11832.realPartialQuot`, `Papers.arxiv_2511_11832.realFSet`,
  `Papers.arxiv_2511_11832.realSSet`, `Papers.arxiv_2511_11832.realGSet`,
  `Papers.arxiv_2511_11832.realGPrimeSet`,
  `Papers.arxiv_2511_11832.realGPrime_sumset_problem`
- `Papers.arxiv_2511_11832.mem_laurentFSet_iff_hankelDet`,
  `Papers.arxiv_2511_11832.mem_laurentFSet_one_iff_hankelDet`

## Source correspondence

In `shulga_analogue.tex` (`arXiv:2511.11832v2`):

* Section 1 (`\label{eq:FS}`, and the definitions of $\mathcal{F}(k)$,
  $\mathcal{S}(k)$, $\mathcal{G}$, $\mathcal{G}'$, and $G'$): `laurentPartialQuotDeg`,
  `laurentFSet`, `laurentSSet`, `laurentGSet`, `laurentGPrimeSet`,
  `laurentGPrimeSet_subset_laurentGSet`, `realPartialQuot`, `realFSet`, `realSSet`, `realGSet`,
  `realGPrimeSet`, `realGPrime_sumset_problem`.
* Section 2: `mem_laurentFSet_iff_hankelDet`,
  `mem_laurentFSet_one_iff_hankelDet`.
-/

@[expose] public section

open Filter LaurentSeries
open scoped LaurentSeries Pointwise Polynomial

namespace Papers.arxiv_2511_11832

section LaurentDefinitions

variable {K : Type*} [Field K]

/-- The degree $d_n(\alpha) = \deg a_n(\alpha)$ of the $n$-th partial quotient of a formal
Laurent series $\alpha \in K((t^{-1}))$. -/
noncomputable def laurentPartialQuotDeg (α : LaurentSeries K) (n : ℕ) : ℕ :=
  (cfPartialQuot α n).natDegree

/-- Definitional unfolding of `laurentPartialQuotDeg`. -/
@[simp, grind =] theorem laurentPartialQuotDeg_def (α : LaurentSeries K) (n : ℕ) :
    laurentPartialQuotDeg α n = (cfPartialQuot α n).natDegree := rfl

/-- Positive-index partial-quotient degrees depend only on the tail $\pi_{\ge 1}(\alpha)$. -/
theorem laurentPartialQuotDeg_eq_of_eq_tailCutoffProj {α₁ α₂ : LaurentSeries K}
    (h : tailCutoffProj K 1 α₁ = tailCutoffProj K 1 α₂) {n : ℕ} (hn : 1 ≤ n) :
    laurentPartialQuotDeg α₁ n = laurentPartialQuotDeg α₂ n := by
  simp only [laurentPartialQuotDeg_def]
  rw [cfPartialQuot_succ_eq_of_eq_tailCutoffProj h n hn]

/-- At every valid positive index $n \ge 1$, the partial-quotient degree satisfies
$d_n(\alpha) \ge 1$. -/
theorem one_le_laurentPartialQuotDeg {α : LaurentSeries K} {n : ℕ} (hn1 : 1 ≤ n)
    (hn : IsCfIndex α n) : 1 ≤ laurentPartialQuotDeg α n :=
  one_le_natDegree_cfPartialQuot hn1 hn

end LaurentDefinitions

section LaurentSetDefinitions

/-- The set $\mathcal{F}(k)$ of formal Laurent series $\alpha \in K((t^{-1}))$ whose continued
fraction expansion is infinite and satisfies $d_n(\alpha) \le k$ for every $n \ge 1$. -/
def laurentFSet (K : Type*) [Field K] (k : ℕ) : Set (LaurentSeries K) :=
  {α | ∀ n : ℕ, 1 ≤ n → IsCfIndex α n ∧ laurentPartialQuotDeg α n ≤ k}

/-- The set $\mathcal{S}(k)$ of formal Laurent series $\alpha \in K((t^{-1}))$ satisfying
$d_n(\alpha) \ge k$ for every $n \ge 1$ for which $a_n(\alpha)$ is defined. -/
def laurentSSet (K : Type*) [Field K] (k : ℕ) : Set (LaurentSeries K) :=
  {α | ∀ n : ℕ, 1 ≤ n → IsCfIndex α n → k ≤ laurentPartialQuotDeg α n}

/-- The set $\mathcal{G}$ of formal Laurent series $\alpha \in K((t^{-1}))$ that are either
rational functions in $K(t)$ or have $d_n(\alpha) \to \infty$ as $n \to \infty$. -/
def laurentGSet (K : Type*) [Field K] : Set (LaurentSeries K) :=
  {α | (cfLength α = ⊤ ∧ Tendsto (laurentPartialQuotDeg α) atTop atTop) ∨
    α ∈ Set.range (ratFuncAtInf (K := K))}

/-- The set $\mathcal{G}'$ of formal Laurent series $\alpha \in K((t^{-1}))$ whose partial-quotient
degrees are strictly increasing: $d_n(\alpha) < d_{n+1}(\alpha)$ whenever $a_{n+1}(\alpha)$ is
defined ($n \ge 1$). -/
def laurentGPrimeSet (K : Type*) [Field K] : Set (LaurentSeries K) :=
  {α | ∀ n : ℕ, 1 ≤ n → IsCfIndex α (n + 1) →
    laurentPartialQuotDeg α n < laurentPartialQuotDeg α (n + 1)}

/-- Every element of $\mathcal{G}'$ belongs to $\mathcal{G}$. -/
theorem laurentGPrimeSet_subset_laurentGSet (K : Type*) [Field K] :
    laurentGPrimeSet K ⊆ laurentGSet K := by
  intro α hα
  rw [laurentGPrimeSet] at hα
  rw [laurentGSet]
  by_cases hlen : cfLength α = ⊤
  · left
    refine ⟨hlen, ?_⟩
    have hidx : ∀ n : ℕ, IsCfIndex α n := fun n ↦
      (isCfIndex_iff_coe_le_cfLength α n).mpr (hlen ▸ le_top)
    have hge : ∀ n : ℕ, 1 ≤ n → n ≤ laurentPartialQuotDeg α n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact one_le_laurentPartialQuotDeg le_rfl (hidx 1)
      | succ m hm ih =>
        have hlt := hα m hm (hidx (m + 1))
        omega
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono hge) tendsto_id
  · right
    by_contra hnot
    exact hlen ((cfLength_eq_top_iff α).mpr hnot)

end LaurentSetDefinitions

section LaurentMembershipLemmas

variable {K : Type*} [Field K]

/-- Membership characterization for `laurentFSet`. -/
@[simp] theorem mem_laurentFSet_iff {α : LaurentSeries K} {k : ℕ} :
    α ∈ laurentFSet K k ↔ ∀ n : ℕ, 1 ≤ n → IsCfIndex α n ∧ laurentPartialQuotDeg α n ≤ k :=
  Iff.rfl

/-- Membership characterization for `laurentSSet`. -/
@[simp] theorem mem_laurentSSet_iff {α : LaurentSeries K} {k : ℕ} :
    α ∈ laurentSSet K k ↔ ∀ n : ℕ, 1 ≤ n → IsCfIndex α n → k ≤ laurentPartialQuotDeg α n :=
  Iff.rfl

/-- Membership characterization for `laurentGSet`. -/
@[simp] theorem mem_laurentGSet_iff {α : LaurentSeries K} :
    α ∈ laurentGSet K ↔
      (cfLength α = ⊤ ∧ Tendsto (laurentPartialQuotDeg α) atTop atTop) ∨
        α ∈ Set.range (ratFuncAtInf (K := K)) :=
  Iff.rfl

/-- Membership characterization for `laurentGPrimeSet`. -/
@[simp] theorem mem_laurentGPrimeSet_iff {α : LaurentSeries K} :
    α ∈ laurentGPrimeSet K ↔
      ∀ n : ℕ, 1 ≤ n → IsCfIndex α (n + 1) →
        laurentPartialQuotDeg α n < laurentPartialQuotDeg α (n + 1) :=
  Iff.rfl

end LaurentMembershipLemmas

section RealDefinitions

/-- The $n$-th partial quotient $a_n(\alpha) \in \mathbb{N}$ of a real number
$\alpha \in \mathbb{R}$ when its regular continued fraction expansion has length at least $n$
(`n ≥ 1`), and $\lfloor \alpha \rfloor$ (as a natural magnitude) at `n = 0`. -/
noncomputable def realPartialQuot (α : ℝ) : ℕ → Option ℕ
  | 0 => some ⌊α⌋.natAbs
  | n + 1 => ((GenContFract.of α).partDens.get? n).map fun b ↦ Int.natAbs ⌊b⌋

/-- The set $F(k)$ of real numbers $\alpha \in \mathbb{R}$ whose regular continued fraction
expansion is infinite and satisfies $a_n(\alpha) \le k$ for every $n \ge 1$. -/
def realFSet (k : ℕ) : Set ℝ :=
  {α | ∀ n : ℕ, 1 ≤ n → ∃ a : ℕ, realPartialQuot α n = some a ∧ a ≤ k}

/-- The set $S(k)$ of real numbers $\alpha \in \mathbb{R}$ satisfying $a_n(\alpha) \ge k$ for every
$n \ge 1$ for which $a_n(\alpha)$ is defined. -/
def realSSet (k : ℕ) : Set ℝ :=
  {α | ∀ n a : ℕ, 1 ≤ n → realPartialQuot α n = some a → k ≤ a}

/-- The set $G$ of real numbers $\alpha \in \mathbb{R}$ that are either rational or satisfy
$a_n(\alpha) \to \infty$ as $n \to \infty$. -/
def realGSet : Set ℝ :=
  {α | (Irrational α ∧
      Tendsto (fun n : ℕ ↦ (realPartialQuot α (n + 1)).getD 0) atTop atTop) ∨
    α ∈ Set.range (Rat.cast : ℚ → ℝ)}

/-- The set $G'$ of real numbers $\alpha \in \mathbb{R}$ whose partial quotients are strictly
increasing: $a_n(\alpha) < a_{n+1}(\alpha)$ for every $n \ge 1$ such that $a_{n+1}(\alpha)$ is
defined. -/
def realGPrimeSet : Set ℝ :=
  {α | ∀ n a b : ℕ, 1 ≤ n → realPartialQuot α n = some a →
    realPartialQuot α (n + 1) = some b → a < b}

/-- Open problem on whether the sumset $G' + G'$ covers $\mathbb{R}$. -/
def realGPrime_sumset_problem : Prop :=
  realGPrimeSet + realGPrimeSet = Set.univ

end RealDefinitions

section HankelCharacterization

variable {K : Type*} [Field K]

/-- Hankel-determinant criterion for $\mathcal{F}(k)$: for any $\alpha \in K((t^{-1}))$ and
$k \ge 1$, $\alpha \in \mathcal{F}(k)$ if and only if for every $h \ge k$, whenever
$\Delta_{h-i}(\alpha) = 0$ for all $1 \le i < k$, we have $\Delta_h(\alpha) \ne 0$. -/
theorem mem_laurentFSet_iff_hankelDet (α : LaurentSeries K) {k : ℕ} (hk : 1 ≤ k) :
    α ∈ laurentFSet K k ↔
      ∀ h : ℕ, k ≤ h →
        (∀ i : ℕ, 1 ≤ i → i < k → hankelDet (fun n ↦ α.coeff (n : ℤ)) (h - i) = 0) →
        hankelDet (fun n ↦ α.coeff (n : ℤ)) h ≠ 0 := by
  let Δ (m : ℕ) : K := hankelDet (fun n ↦ α.coeff (n : ℤ)) m
  let qdeg (n : ℕ) : ℕ := (cfDen (cfPartialQuot α) n).natDegree
  have hqdeg_zero : qdeg 0 = 0 := by simp [qdeg]
  have hqdeg_succ {n : ℕ} (hn : IsCfIndex α (n + 1)) :
      qdeg (n + 1) = qdeg n + laurentPartialQuotDeg α (n + 1) :=
    natDegree_cfDen_succ_of_isCfIndex hn
  have hqdeg_strict {m n : ℕ} (hmn : m < n) (hn : IsCfIndex α n) : qdeg m < qdeg n := by
    induction n, hmn using Nat.le_induction with
    | base =>
      rw [hqdeg_succ hn]
      have hd := one_le_laurentPartialQuotDeg (by omega : 1 ≤ m + 1) hn
      omega
    | succ r hmr ih =>
      have h1 := ih hn.pred
      rw [hqdeg_succ hn]
      have hd := one_le_laurentPartialQuotDeg (by omega : 1 ≤ r + 1) hn
      omega
  constructor
  · intro hα h hkh hzero
    rw [mem_laurentFSet_iff] at hα
    have hidx_all : ∀ n : ℕ, IsCfIndex α n := fun n ↦ by
      cases n with
      | zero => exact isCfIndex_zero α
      | succ m => exact (hα (m + 1) (by omega)).1
    have hdeg_le_k : ∀ n : ℕ, qdeg (n + 1) ≤ qdeg n + k := fun n ↦ by
      rw [hqdeg_succ (hidx_all (n + 1))]
      have hd := (hα (n + 1) (by omega)).2
      omega
    have hex_ge : ∃ n : ℕ, h ≤ qdeg n := ⟨h, natDegree_cfDen_ge_of_isCfIndex (hidx_all h)⟩
    classical
    let n₀ := Nat.find hex_ge
    have hn₀_ge : h ≤ qdeg n₀ := Nat.find_spec hex_ge
    have hn₀_pos : 1 ≤ n₀ := by
      by_contra h0
      have : n₀ = 0 := by omega
      rw [this, hqdeg_zero] at hn₀_ge
      omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hn₀_pos
    have hr_lt : qdeg r < h := by
      by_contra hge
      have hmin := Nat.find_min' hex_ge (show h ≤ qdeg r by omega)
      omega
    have hr1_ge : h ≤ qdeg (r + 1) := hr ▸ hn₀_ge
    have hr1_le : qdeg (r + 1) ≤ qdeg r + k := hdeg_le_k r
    by_cases h_eq : qdeg (r + 1) = h
    · exact (hankelDet_coeff_ne_zero_iff α (by omega : 1 ≤ h)).mpr
        ⟨r + 1, by omega, hidx_all (r + 1), h_eq⟩
    · by_cases hr0 : r = 0
      · subst hr0
        rw [hqdeg_zero, zero_add, zero_add] at hr1_le
        rw [zero_add] at hr1_ge h_eq
        omega
      · have hr_pos : 1 ≤ r := by omega
        set i := h - qdeg r
        have hi1 : 1 ≤ i := by omega
        have hik : i < k := by omega
        have hhi_eq : h - i = qdeg r := by omega
        have hhi_pos : 1 ≤ h - i := by omega
        have hΔ_ne : Δ (h - i) ≠ 0 :=
          (hankelDet_coeff_ne_zero_iff α hhi_pos).mpr ⟨r, hr_pos, hidx_all r, hhi_eq.symm⟩
        exact False.elim (hΔ_ne (hzero i hi1 hik))
  · intro hΔ
    have h_inf_nz : ∀ M : ℕ, k ≤ M → ∃ h : ℕ, M + 1 ≤ h ∧ h ≤ M + k ∧ Δ h ≠ 0 := by
      intro M hM
      by_cases hex : ∃ i : ℕ, 1 ≤ i ∧ i < k ∧ Δ (M + k - i) ≠ 0
      · obtain ⟨i, hi1, hik, hne⟩ := hex
        exact ⟨M + k - i, by omega, by omega, hne⟩
      · push Not at hex
        exact ⟨M + k, by omega, le_rfl, hΔ (M + k) (by omega) hex⟩
    have hlen_top : cfLength α = ⊤ := by
      by_contra hnot
      have hex_rem : ∃ N : ℕ, cfRem α N = 0 := by
        by_contra hall
        push Not at hall
        exact hnot (cfLength_eq_top_of_forall_ne_zero hall)
      classical
      obtain ⟨N, hN, hN_min⟩ : ∃ N : ℕ, cfRem α N = 0 ∧ ∀ r : ℕ, cfRem α r = 0 → N ≤ r :=
        ⟨Nat.find hex_rem, Nat.find_spec hex_rem, fun _ hr ↦ Nat.find_min' hex_rem hr⟩
      have hN_idx : IsCfIndex α N := by
        cases N with
        | zero => exact isCfIndex_zero α
        | succ r => exact fun h0 ↦ by have := hN_min r h0; omega
      obtain ⟨h, hh1, _, hne⟩ := h_inf_nz (qdeg N + k) (by omega)
      obtain ⟨m, _, hm_idx, hm_deg⟩ :=
        (hankelDet_coeff_ne_zero_iff α (by omega : 1 ≤ h)).mp hne
      have hm_le_N : m ≤ N := by
        by_contra hgt
        have hN1 : IsCfIndex α (N + 1) := hm_idx.anti (by omega)
        exact hN1 hN
      have hq_le : qdeg m ≤ qdeg N := by
        rcases eq_or_lt_of_le hm_le_N with rfl | hlt
        · exact le_rfl
        · exact (hqdeg_strict hlt hN_idx).le
      change qdeg m = h at hm_deg
      omega
    have hidx_all : ∀ n : ℕ, IsCfIndex α n := fun n ↦
      (isCfIndex_iff_coe_le_cfLength α n).mpr (hlen_top ▸ le_top)
    rw [mem_laurentFSet_iff]
    intro n hn1
    refine ⟨hidx_all n, ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    by_contra hgt
    push Not at hgt
    set h := qdeg r + k
    have hh_ge : k ≤ h := by omega
    have hh_lt : h < qdeg (r + 1) := by
      rw [hqdeg_succ (hidx_all (r + 1))]
      omega
    have hΔ_h_zero : Δ h = 0 := by
      by_contra hne
      obtain ⟨m, hm1, hm_idx, hm_deg⟩ :=
        (hankelDet_coeff_ne_zero_iff α (by omega : 1 ≤ h)).mp hne
      change qdeg m = h at hm_deg
      rw [← hm_deg] at hh_lt
      rcases lt_trichotomy m r with hlt | rfl | hgt'
      · have := hqdeg_strict hlt (hidx_all r); omega
      · omega
      · by_cases hm1' : m = r + 1
        · subst hm1'; omega
        · have := hqdeg_strict (show r + 1 < m by omega) (hidx_all m); omega
    have h_mid_zero : ∀ i : ℕ, 1 ≤ i → i < k → Δ (h - i) = 0 := by
      intro i hi1 hik
      by_contra hne
      have hhi_pos : 1 ≤ h - i := by omega
      obtain ⟨m, _, hm_idx, hm_deg⟩ :=
        (hankelDet_coeff_ne_zero_iff α hhi_pos).mp hne
      change qdeg m = h - i at hm_deg
      rcases lt_trichotomy m r with hlt | rfl | hgt'
      · have := hqdeg_strict hlt (hidx_all r); omega
      · omega
      · by_cases hm1' : m = r + 1
        · subst hm1'; omega
        · have := hqdeg_strict (show r + 1 < m by omega) (hidx_all m); omega
    exact hΔ h hh_ge h_mid_zero hΔ_h_zero

/-- Specialization of `mem_laurentFSet_iff_hankelDet` to $k = 1$: $\alpha \in \mathcal{F}(1)$ if
and only if $\Delta_h(\alpha) \ne 0$ for every $h \ge 1$. -/
theorem mem_laurentFSet_one_iff_hankelDet (α : LaurentSeries K) :
    α ∈ laurentFSet K 1 ↔
      ∀ h : ℕ, 1 ≤ h → hankelDet (fun n ↦ α.coeff (n : ℤ)) h ≠ 0 := by
  rw [mem_laurentFSet_iff_hankelDet α le_rfl]
  refine ⟨fun H h hh ↦ H h hh (fun i hi1 hik ↦ by omega), fun H h hh _ ↦ H h hh⟩

end HankelCharacterization

end Papers.arxiv_2511_11832
