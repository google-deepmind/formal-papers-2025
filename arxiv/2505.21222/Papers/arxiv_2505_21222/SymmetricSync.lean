module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Lisi, Luca Sabatini, "Sylow
   subgroups for distinct primes and intersection of nilpotent subgroups", arXiv:2505.21222,
   https://arxiv.org/abs/2505.21222, DOI: https://doi.org/10.1016/j.jalgebra.2025.12.028.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SylowIntersection.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.GroupTheory.SylowIntersection.SymmetricProb
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Sylow Synchronization in Symmetric and Alternating Groups and Direct-Power Good-Element Decay

This module formalizes the probabilistic Sylow synchronization results for symmetric and
alternating groups of large degree together with the direct-power good-element decay example on
$\mathrm{Sym}(3)^n$:

1. **Trivial $p$-cores for $n \ge 5$ and $n = 4$ sharpness**:
   $O_p(\mathrm{Sym}(n)) = \bot$ and $O_p(\mathrm{Alt}(n)) = \bot$ for every prime $p$ and
   $n \ge 5$, contrasted with $O_2(\mathrm{Alt}(4)) = V_4 \ne \bot$ and
   $O_2(\mathrm{Sym}(4)) \ne \bot$.
2. **Union-bound criterion and conjugate-intersection probability bounds**:
   if $\sum_{i \in s} \mu_G(K_i) < 1$ in a finite group $G$, some $x \in G$ satisfies
   $K_i \cap x K_i x^{-1} = \bot$ simultaneously for all $i \in s$; in $\mathrm{Sym}(n)$ and
   $\mathrm{Alt}(n)$, Sylow $p$-subgroups satisfy $\mu_G(P) \le C / n$ uniformly for odd primes $p$
   and $\mu_G(P) \le 99 / 100$ for $p = 2$ and all sufficiently large $n$.
3. **Simultaneous Sylow trivial intersection and synchronization for large degree**:
   there exists a single threshold $n_0 \in \mathbb{N}$ such that for all $n \ge n_0$ and any
   family $(P_i)_{i \in \iota}$ of Sylow subgroups of $G = \mathrm{Sym}(n)$ or $G = \mathrm{Alt}(n)$
   corresponding to pairwise distinct primes (for an arbitrary, possibly infinite index type
   $\iota$), there exists $x \in G$ with $P_i \cap (x \cdot P_i) = \bot$ for all $i \in \iota$.
   Consequently, both $\mathrm{Sym}(n)$ and $\mathrm{Alt}(n)$ satisfy $(*)$,
   `Group.CoreSylowSynchronizationFor`, and `Group.SylowSynchronizationFor` for all $n \ge n_0$.
4. **Direct-power decay of good elements in metanilpotent groups**:
   for $P \in \mathrm{Syl}_2(\mathrm{Sym}(3))$, $\Gamma_{\mathrm{Sym}(3)}(P) = \mathrm{Sym}(3)
   \setminus P$, and in the metanilpotent direct power $D_n = \mathrm{Sym}(3)^n$ with
   $Q_n = P^n \in \mathrm{Syl}_2(D_n)$, $|\Gamma_{D_n}(Q_n)| / |D_n| = (2 / 3)^n \to 0$ as
   $n \to \infty$.

## Main declarations

- `Papers.arxiv_2505_21222.Equiv.Perm.pCore_eq_bot_of_five_le`,
  `Papers.arxiv_2505_21222.alternatingGroup.pCore_eq_bot_of_five_le`,
  `Papers.arxiv_2505_21222.alternatingGroup.pCore_two_fin_four_ne_bot`,
  `Papers.arxiv_2505_21222.Equiv.Perm.pCore_two_fin_four_ne_bot`.
- `Papers.arxiv_2505_21222.Subgroup.exists_conj_inf_eq_bot_of_sum_conjInterNeBotProb_lt_one`.
- `Papers.arxiv_2505_21222.Equiv.Perm.exists_const_conjInterNeBotProb_sylow_le_of_odd_prime`
  and `alternatingGroup.exists_const_conjInterNeBotProb_sylow_le_of_odd_prime`,
  `Papers.arxiv_2505_21222.Equiv.Perm.exists_conjInterNeBotProb_sylow_two_le`,
  `Papers.arxiv_2505_21222.alternatingGroup.exists_conjInterNeBotProb_sylow_two_le`.
- `Papers.arxiv_2505_21222.Equiv.Perm.exists_sylow_conjInter_eq_bot_of_large`,
  `Papers.arxiv_2505_21222.alternatingGroup.exists_sylow_conjInter_eq_bot_of_large`,
  `Papers.arxiv_2505_21222.exists_sylow_conjInter_eq_bot_sym_and_alt_of_large`,
  `Papers.arxiv_2505_21222.Equiv.Perm.exists_hasSylowCoreIntersection_of_large`,
  `Papers.arxiv_2505_21222.alternatingGroup.exists_hasSylowCoreIntersection_of_large`,
  `Papers.arxiv_2505_21222.Equiv.Perm.exists_sylowSynchronizationFor_of_large`,
  `Papers.arxiv_2505_21222.Equiv.Perm.exists_coreSylowSynchronizationFor_of_large`,
  `Papers.arxiv_2505_21222.alternatingGroup.exists_sylowSynchronizationFor_of_large`,
  `Papers.arxiv_2505_21222.alternatingGroup.exists_coreSylowSynchronizationFor_of_large`,
  `Papers.arxiv_2505_21222.Group.exists_sylowSynchronizationFor_sym_and_alt_of_large`.
- `Papers.arxiv_2505_21222.Sylow.goodElements_two_perm_fin_three_eq_compl`,
  `Papers.arxiv_2505_21222.Sylow.goodElements_ratio_two_perm_fin_three_pi`,
  `Papers.arxiv_2505_21222.Sylow.tendsto_goodElements_ratio_two_perm_fin_three_pi`,
  `Papers.arxiv_2505_21222.Group.isMetanilpotent_pi_perm_fin_three`.

## Source correspondence

- `Syl_Sync_Small.tex`:
  - Section 4.1 (`\label{sec4}`, line 557):
    `Papers.arxiv_2505_21222.Equiv.Perm.pCore_eq_bot_of_five_le`,
    `Papers.arxiv_2505_21222.alternatingGroup.pCore_eq_bot_of_five_le`,
    `Papers.arxiv_2505_21222.alternatingGroup.pCore_two_fin_four_ne_bot`,
    `Papers.arxiv_2505_21222.Equiv.Perm.pCore_two_fin_four_ne_bot`.
  - Equation `\label{eqSym}` (lines 560–578):
    `Papers.arxiv_2505_21222.Subgroup.exists_conj_inf_eq_bot_of_sum_conjInterNeBotProb_lt_one`.
  - `\label{propSym}` (Proposition 4.1, lines 583–620):
    `Papers.arxiv_2505_21222.Equiv.Perm.exists_const_conjInterNeBotProb_sylow_le_of_odd_prime`
    and `alternatingGroup.exists_const_conjInterNeBotProb_sylow_le_of_odd_prime`,
    `Papers.arxiv_2505_21222.Equiv.Perm.exists_conjInterNeBotProb_sylow_two_le`,
    `Papers.arxiv_2505_21222.alternatingGroup.exists_conjInterNeBotProb_sylow_two_le`.
  - `\label{thSym}` (Theorem 1.4, lines 245–249, 622–630):
    `Papers.arxiv_2505_21222.Equiv.Perm.exists_sylow_conjInter_eq_bot_of_large`,
    `Papers.arxiv_2505_21222.alternatingGroup.exists_sylow_conjInter_eq_bot_of_large`,
    `Papers.arxiv_2505_21222.exists_sylow_conjInter_eq_bot_sym_and_alt_of_large`,
    `Papers.arxiv_2505_21222.Equiv.Perm.exists_hasSylowCoreIntersection_of_large`,
    `Papers.arxiv_2505_21222.alternatingGroup.exists_hasSylowCoreIntersection_of_large`,
    `Papers.arxiv_2505_21222.Equiv.Perm.exists_sylowSynchronizationFor_of_large`,
    `Papers.arxiv_2505_21222.Equiv.Perm.exists_coreSylowSynchronizationFor_of_large`,
    `Papers.arxiv_2505_21222.alternatingGroup.exists_sylowSynchronizationFor_of_large`,
    `Papers.arxiv_2505_21222.alternatingGroup.exists_coreSylowSynchronizationFor_of_large`,
    `Papers.arxiv_2505_21222.Group.exists_sylowSynchronizationFor_sym_and_alt_of_large`.
  - `\label{remSmallGS}` (Remark 4.2, lines 644–652):
    `Papers.arxiv_2505_21222.Sylow.goodElements_two_perm_fin_three_eq_compl`,
    `Papers.arxiv_2505_21222.Sylow.goodElements_ratio_two_perm_fin_three_pi`,
    `Papers.arxiv_2505_21222.Sylow.tendsto_goodElements_ratio_two_perm_fin_three_pi`,
    `Papers.arxiv_2505_21222.Group.isMetanilpotent_pi_perm_fin_three`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2505_21222

/-! ### 1. Trivial $p$-cores in $\mathrm{Sym}(n)$ and $\mathrm{Alt}(n)$ for $n \ge 5$ -/

section PCores

private lemma sixty_dvd_natCard_alternatingGroup {n : ℕ} (hn : 5 ≤ n) :
    60 ∣ Nat.card (alternatingGroup (Fin n)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hmul := two_mul_nat_card_alternatingGroup (α := Fin n)
  rw [Nat.card_perm, Nat.card_fin] at hmul
  have h120 : 120 ∣ 2 * Nat.card (alternatingGroup (Fin n)) :=
    hmul.symm ▸ (show 120 = Nat.factorial 5 by decide) ▸ Nat.factorial_dvd_factorial hn
  obtain ⟨m, hm⟩ := h120
  exact ⟨m, by omega⟩

private lemma not_isPGroup_of_sixty_dvd_card {H : Type*} [Group H] [Finite H] {p : ℕ}
    (hp : p.Prime) (hdvd : 60 ∣ Nat.card H) : ¬ IsPGroup p H := by
  have : Fact p.Prime := ⟨hp⟩
  intro hP
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  rw [hk] at hdvd
  have h2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 60).trans hdvd))
  have h3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow ((by decide : 3 ∣ 60).trans hdvd))
  omega

/-- For every `n ≥ 5` and prime `p`, the `p`-core $O_p(\mathrm{Sym}(n))$ is trivial (`⊥`). -/
theorem Equiv.Perm.pCore_eq_bot_of_five_le {n p : ℕ} (hn : 5 ≤ n) (hp : p.Prime) :
    Subgroup.pCore p (Equiv.Perm (Fin n)) = ⊥ := by
  by_contra hne
  have hnt : Nontrivial (Subgroup.pCore p (Equiv.Perm (Fin n))) :=
    (Subgroup.pCore p (Equiv.Perm (Fin n))).nontrivial_iff_ne_bot.mpr hne
  have hle : alternatingGroup (Fin n) ≤ Subgroup.pCore p (Equiv.Perm (Fin n)) :=
    Equiv.Perm.alternatingGroup_le_of_normal (by simpa using hn) hnt
  exact not_isPGroup_of_sixty_dvd_card hp
    ((sixty_dvd_natCard_alternatingGroup hn).trans (Subgroup.card_dvd_of_le hle))
    (Subgroup.isPGroup_pCore p (Equiv.Perm (Fin n)))

/-- For every `n ≥ 5` and prime `p`, the `p`-core $O_p(\mathrm{Alt}(n))$ is trivial (`⊥`). -/
theorem alternatingGroup.pCore_eq_bot_of_five_le {n p : ℕ} (hn : 5 ≤ n) (hp : p.Prime) :
    Subgroup.pCore p (alternatingGroup (Fin n)) = ⊥ := by
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin n) (by simpa using hn)
      (N := Subgroup.pCore p (alternatingGroup (Fin n))) with hbot | htop
  · exact hbot
  · exfalso
    have hdvd : 60 ∣ Nat.card (Subgroup.pCore p (alternatingGroup (Fin n))) := by
      rw [htop, Subgroup.card_top]
      exact sixty_dvd_natCard_alternatingGroup hn
    exact not_isPGroup_of_sixty_dvd_card hp hdvd
      (Subgroup.isPGroup_pCore p (alternatingGroup (Fin n)))

private lemma pCore_two_fin_four_eq_kleinFour :
    Subgroup.pCore 2 (alternatingGroup (Fin 4)) = alternatingGroup.kleinFour (Fin 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S⟩ : Nonempty (Sylow 2 (alternatingGroup (Fin 4))) := inferInstance
  have hS : (S : Subgroup (alternatingGroup (Fin 4))) = alternatingGroup.kleinFour (Fin 4) :=
    alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four (by simp) S
  have hnorm : (alternatingGroup.kleinFour (Fin 4)).Normal :=
    alternatingGroup.normal_kleinFour (by simp)
  rw [Subgroup.pCore_eq_normalCore_sylow S, hS]
  exact le_antisymm (Subgroup.normalCore_le _) (Subgroup.normal_le_normalCore.mpr le_rfl)

/-- Degree sharpness witness for `alternatingGroup.pCore_eq_bot_of_five_le`: at `n = 4`,
$O_2(\mathrm{Alt}(4)) \ne \bot$. -/
theorem alternatingGroup.pCore_two_fin_four_ne_bot :
    Subgroup.pCore 2 (alternatingGroup (Fin 4)) ≠ ⊥ := by
  rw [pCore_two_fin_four_eq_kleinFour]
  intro hbot
  have hcard := alternatingGroup.kleinFour_card_of_card_eq_four (α := Fin 4) (by simp)
  rw [hbot, Subgroup.card_bot] at hcard
  omega

/-- Degree sharpness witness for `Equiv.Perm.pCore_eq_bot_of_five_le`: at `n = 4`,
$O_2(\mathrm{Sym}(4)) \ne \bot$. -/
theorem Equiv.Perm.pCore_two_fin_four_ne_bot :
    Subgroup.pCore 2 (Equiv.Perm (Fin 4)) ≠ ⊥ := by
  let K : Subgroup (alternatingGroup (Fin 4)) := alternatingGroup.kleinFour (Fin 4)
  have hchar : K.Characteristic := alternatingGroup.characteristic_kleinFour (by simp)
  let V : Subgroup (Equiv.Perm (Fin 4)) := K.map (alternatingGroup (Fin 4)).subtype
  have hV_norm : V.Normal := ConjAct.normal_of_characteristic_of_normal
  have hK_p : IsPGroup 2 K := by
    rw [show K = Subgroup.pCore 2 (alternatingGroup (Fin 4)) from
      pCore_two_fin_four_eq_kleinFour.symm]
    exact Subgroup.isPGroup_pCore 2 (alternatingGroup (Fin 4))
  have hV_le : V ≤ Subgroup.pCore 2 (Equiv.Perm (Fin 4)) :=
    Subgroup.le_pCore_of_normal_of_isPGroup (hK_p.map (alternatingGroup (Fin 4)).subtype)
  refine ne_bot_of_le_ne_bot (fun hbot ↦ ?_) hV_le
  have hK_bot : K = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective K (alternatingGroup (Fin 4)).subtype_injective).mp hbot
  exact alternatingGroup.pCore_two_fin_four_ne_bot (pCore_two_fin_four_eq_kleinFour.trans hK_bot)

end PCores

/-! ### 2. Union bound helper and conjugate-intersection probability bounds -/

section ProbBounds

/-- **Union bound criterion for simultaneous trivial conjugate intersections**: in a finite group
`G`, if a finite family of subgroups `K : ι → Subgroup G` indexed by `s : Finset ι` satisfies
`∑ i ∈ s, (K i).conjInterNeBotProb < 1`, then there exists `x : G` such that
`K i ⊓ MulAut.conj x • K i = ⊥` for all `i ∈ s`. -/
theorem Subgroup.exists_conj_inf_eq_bot_of_sum_conjInterNeBotProb_lt_one {G : Type*} [Group G]
    [Finite G] {ι : Type*} (s : Finset ι) (K : ι → Subgroup G)
    (hsum : ∑ i ∈ s, (K i).conjInterNeBotProb < 1) :
    ∃ x : G, ∀ i ∈ s, K i ⊓ MulAut.conj x • K i = ⊥ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  by_contra hnone
  push Not at hnone
  let B : ι → Finset G := fun i ↦ Finset.univ.filter fun g : G ↦ K i ⊓ MulAut.conj g • K i ≠ ⊥
  have hcover : (Finset.univ : Finset G) ⊆ s.biUnion B := fun x _ ↦ by
    obtain ⟨i, his, hne⟩ := hnone x
    exact Finset.mem_biUnion.mpr ⟨i, his, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩⟩
  have hcard_le : Fintype.card G ≤ ∑ i ∈ s, (B i).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hG_pos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hprob_eq : ∀ i, ((B i).card : ℝ) / (Nat.card G : ℝ) = (K i).conjInterNeBotProb := fun i ↦ by
    rw [Subgroup.conjInterNeBotProb_def]
    congr 2
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_ofFinset (B i) fun g ↦ by simp [B]).symm
  have hge_one : (1 : ℝ) ≤ ∑ i ∈ s, (K i).conjInterNeBotProb := by
    calc (1 : ℝ) = (Nat.card G : ℝ) / (Nat.card G : ℝ) := (div_self hG_pos.ne').symm
      _ ≤ (∑ i ∈ s, ((B i).card : ℝ)) / (Nat.card G : ℝ) := by
          gcongr
          rw [Nat.card_eq_fintype_card]
          exact_mod_cast hcard_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) / (Nat.card G : ℝ) := by
          simp_rw [div_eq_mul_inv]
          exact Finset.sum_mul s _ _
      _ = ∑ i ∈ s, (K i).conjInterNeBotProb := Finset.sum_congr rfl fun i _ ↦ hprob_eq i
  linarith

/-- **Uniform $O(1 / n)$ conjugate-intersection probability bound for odd primes in
$\mathrm{Sym}(n)$**: there exists an absolute constant `C > 0` such that for every `n ≥ 1`, every
odd prime `p`, and every `P : Sylow p (Equiv.Perm (Fin n))`,
`(P : Subgroup (Equiv.Perm (Fin n))).conjInterNeBotProb ≤ C / n`. -/
theorem Equiv.Perm.exists_const_conjInterNeBotProb_sylow_le_of_odd_prime :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 1, ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∀ P : Sylow p (Equiv.Perm (Fin n)),
        (P : Subgroup (Equiv.Perm (Fin n))).conjInterNeBotProb ≤ C / n := by
  refine ⟨900, by norm_num, fun n hn p hp hp2 P ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [Subgroup.conjInterNeBotProb_def]
  simp_rw [← Sylow.coe_subgroup_smul]
  exact Equiv.Perm.sylow_conjInter_ne_bot_prob_le_of_odd_prime hn hp2 P

/-- **Uniform $O(1 / n)$ conjugate-intersection probability bound for odd primes in
$\mathrm{Alt}(n)$**: there exists an absolute constant `C > 0` such that for every `n ≥ 1`, every
odd prime `p`, and every `P : Sylow p (alternatingGroup (Fin n))`,
`(P : Subgroup (alternatingGroup (Fin n))).conjInterNeBotProb ≤ C / n`. -/
theorem alternatingGroup.exists_const_conjInterNeBotProb_sylow_le_of_odd_prime :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 1, ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∀ P : Sylow p (alternatingGroup (Fin n)),
        (P : Subgroup (alternatingGroup (Fin n))).conjInterNeBotProb ≤ C / n := by
  refine ⟨1800, by norm_num, fun n hn p hp hp2 P ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [Subgroup.conjInterNeBotProb_def]
  simp_rw [← Sylow.coe_subgroup_smul]
  exact alternatingGroup.sylow_conjInter_ne_bot_prob_le_of_odd_prime hn hp2 P

/-- **Asymptotic $\le 99 / 100$ conjugate-intersection probability bound for Sylow $2$-subgroups
of $\mathrm{Sym}(n)$**: for all sufficiently large `n` and every
`P : Sylow 2 (Equiv.Perm (Fin n))`,
`(P : Subgroup (Equiv.Perm (Fin n))).conjInterNeBotProb ≤ 99 / 100`. -/
theorem Equiv.Perm.exists_conjInterNeBotProb_sylow_two_le :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ P : Sylow 2 (Equiv.Perm (Fin n)),
      (P : Subgroup (Equiv.Perm (Fin n))).conjInterNeBotProb ≤ 99 / 100 := by
  obtain ⟨N₀, hN₀⟩ := Equiv.Perm.exists_sylow_two_conjInter_ne_bot_prob_le
  refine ⟨N₀, fun n hn P ↦ ?_⟩
  rw [Subgroup.conjInterNeBotProb_def]
  simp_rw [← Sylow.coe_subgroup_smul]
  exact hN₀ n hn P

/-- **Asymptotic $\le 99 / 100$ conjugate-intersection probability bound for Sylow $2$-subgroups
of $\mathrm{Alt}(n)$**: for all sufficiently large `n` and every
`P : Sylow 2 (alternatingGroup (Fin n))`,
`(P : Subgroup (alternatingGroup (Fin n))).conjInterNeBotProb ≤ 99 / 100`. -/
theorem alternatingGroup.exists_conjInterNeBotProb_sylow_two_le :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ P : Sylow 2 (alternatingGroup (Fin n)),
      (P : Subgroup (alternatingGroup (Fin n))).conjInterNeBotProb ≤ 99 / 100 := by
  obtain ⟨N₀, hN₀⟩ := alternatingGroup.exists_sylow_two_conjInter_ne_bot_prob_le
  refine ⟨N₀, fun n hn P ↦ ?_⟩
  rw [Subgroup.conjInterNeBotProb_def]
  simp_rw [← Sylow.coe_subgroup_smul]
  exact hN₀ n hn P

end ProbBounds

/-! ### 3. Simultaneous Sylow trivial intersection and synchronization for large degree -/

section LargeDegreeSync

private lemma sylow_eq_bot_of_gt_factorial_dvd {G : Type*} [Group G] [Finite G] {n p : ℕ}
    (hdvd : Nat.card G ∣ n.factorial) (hp : p.Prime) (hnp : n < p) (P : Sylow p G) :
    (P : Subgroup G) = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have hnotdvd : ¬ p ∣ Nat.card G :=
    fun h ↦ (not_le_of_gt hnp) (hp.dvd_factorial.mp (h.trans hdvd))
  have hcard : Nat.card P = 1 := by
    rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hnotdvd, pow_zero]
  exact Subgroup.card_eq_one.mp hcard

private lemma exists_sylow_conjInter_eq_bot_of_bounds.{u} {G : Type*} [Group G] [Finite G]
    {n : ℕ} {C : ℝ} (hn1 : 1 ≤ n) (hC : 0 < C) (hdvd : Nat.card G ∣ n.factorial)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ Q : Sylow q G,
      (Q : Subgroup G).conjInterNeBotProb ≤ C / n)
    (htwo : ∀ Q : Sylow 2 G, (Q : Subgroup G).conjInterNeBotProb ≤ 99 / 100)
    (hpi : C * ((n.primeCounting : ℝ) / (n : ℝ)) < 1 / 100)
    {ι : Type u} (p : ι → ℕ) (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime)
    (P : ∀ i, Sylow (p i) G) :
    ∃ x : G, ∀ i, (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G) = ⊥ := by
  classical
  let qSet : Finset ℕ := (Nat.primesLE n).filter fun q ↦ ∃ i : ι, p i = q
  let s : Finset ι := qSet.attach.image fun q ↦ ((Finset.mem_filter.mp q.2).2).choose
  have hmem_s : ∀ i : ι, p i ≤ n → i ∈ s := fun i hle ↦ by
    have hq : p i ∈ qSet :=
      Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, hp_prime i⟩, ⟨i, rfl⟩⟩
    refine Finset.mem_image.mpr ⟨⟨p i, hq⟩, Finset.mem_attach _ _, ?_⟩
    exact hp_inj ((Finset.mem_filter.mp hq).2).choose_spec
  have hp_mem_primesLE : ∀ i ∈ s, p i ∈ Nat.primesLE n := fun i hi ↦ by
    obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_image.mp hi
    rw [((Finset.mem_filter.mp hq).2).choose_spec]
    exact (Finset.mem_filter.mp hq).1
  let s₂ : Finset ι := s.filter fun i ↦ p i = 2
  let s_odd : Finset ι := s.filter fun i ↦ p i ≠ 2
  have hs_union : s = s₂ ∪ s_odd := (Finset.filter_union_filter_not_eq (fun i ↦ p i = 2) s).symm
  have hs_disj : Disjoint s₂ s_odd := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hs₂_card : s₂.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦
    hp_inj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have htwo_gen : ∀ (q : ℕ), q = 2 → ∀ Q : Sylow q G,
      (Q : Subgroup G).conjInterNeBotProb ≤ 99 / 100 := by
    rintro _ rfl Q; exact htwo Q
  have hsum_two : ∑ i ∈ s₂, (P i : Subgroup G).conjInterNeBotProb ≤ 99 / 100 := by
    calc ∑ i ∈ s₂, (P i : Subgroup G).conjInterNeBotProb
        ≤ ∑ _i ∈ s₂, (99 / 100 : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ htwo_gen (p i) (Finset.mem_filter.mp hi).2 (P i)
      _ = (s₂.card : ℝ) * (99 / 100) := by simp
      _ ≤ 1 * (99 / 100) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs₂_card) (by norm_num)
      _ = 99 / 100 := one_mul _
  have hs_odd_card : s_odd.card ≤ n.primeCounting := by
    rw [← Finset.card_image_of_injective s_odd hp_inj, ← Nat.primesLE_card_eq_primeCounting n]
    refine Finset.card_le_card fun q hq ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact hp_mem_primesLE i (Finset.mem_of_mem_filter i hi)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsum_odd : ∑ i ∈ s_odd, (P i : Subgroup G).conjInterNeBotProb < 1 / 100 := by
    calc ∑ i ∈ s_odd, (P i : Subgroup G).conjInterNeBotProb
        ≤ ∑ _i ∈ s_odd, C / (n : ℝ) :=
          Finset.sum_le_sum fun i hi ↦
            hodd (p i) (hp_prime i) (Finset.mem_filter.mp hi).2 (P i)
      _ = (s_odd.card : ℝ) * (C / (n : ℝ)) := by simp
      _ ≤ (n.primeCounting : ℝ) * (C / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs_odd_card) (by positivity)
      _ = C * ((n.primeCounting : ℝ) / (n : ℝ)) := by ring
      _ < 1 / 100 := hpi
  have hsum_lt_one : ∑ i ∈ s, (P i : Subgroup G).conjInterNeBotProb < 1 := by
    rw [hs_union, Finset.sum_union hs_disj]
    linarith
  obtain ⟨x, hx⟩ := Subgroup.exists_conj_inf_eq_bot_of_sum_conjInterNeBotProb_lt_one s
    (fun i ↦ (P i : Subgroup G)) hsum_lt_one
  refine ⟨x, fun i ↦ ?_⟩
  by_cases hle : p i ≤ n
  · rw [Sylow.coe_subgroup_smul]
    exact hx i (hmem_s i hle)
  · rw [sylow_eq_bot_of_gt_factorial_dvd hdvd (hp_prime i) (Nat.lt_of_not_ge hle) (P i),
      bot_inf_eq]

/-- **Simultaneous trivial conjugate intersection of Sylow subgroups for $\mathrm{Sym}(n)$ and
$\mathrm{Alt}(n)$ of large degree**: there exists a single threshold `n₀ : ℕ` such that for every
`n ≥ n₀` and any family of Sylow subgroups indexed by an arbitrary type `ι : Type u` at pairwise
distinct primes `p : ι → ℕ`, both `Equiv.Perm (Fin n)` and `alternatingGroup (Fin n)` admit a
single group element `x` making `P i ⊓ x • P i = ⊥` simultaneously for all `i : ι`. -/
theorem exists_sylow_conjInter_eq_bot_sym_and_alt_of_large.{u} :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ {ι : Type u} (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
        ∀ (P : ∀ i, Sylow (p i) (Equiv.Perm (Fin n))),
          ∃ x : Equiv.Perm (Fin n), ∀ i,
            (P i : Subgroup (Equiv.Perm (Fin n))) ⊓
              ((x • P i : Sylow (p i) (Equiv.Perm (Fin n))) :
                Subgroup (Equiv.Perm (Fin n))) = ⊥) ∧
      (∀ {ι : Type u} (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
        ∀ (P : ∀ i, Sylow (p i) (alternatingGroup (Fin n))),
          ∃ x : alternatingGroup (Fin n), ∀ i,
            (P i : Subgroup (alternatingGroup (Fin n))) ⊓
              ((x • P i : Sylow (p i) (alternatingGroup (Fin n))) :
                Subgroup (alternatingGroup (Fin n))) = ⊥) := by
  obtain ⟨C₁, hC₁_pos, hodd_sym⟩ :=
    Equiv.Perm.exists_const_conjInterNeBotProb_sylow_le_of_odd_prime
  obtain ⟨C₂, hC₂_pos, hodd_alt⟩ :=
    alternatingGroup.exists_const_conjInterNeBotProb_sylow_le_of_odd_prime
  obtain ⟨N₁, htwo_sym⟩ := Equiv.Perm.exists_conjInterNeBotProb_sylow_two_le
  obtain ⟨N₂, htwo_alt⟩ := alternatingGroup.exists_conjInterNeBotProb_sylow_two_le
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left C₁ C₂)
  have htend : Filter.Tendsto (fun n : ℕ ↦ C * ((n.primeCounting : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using Nat.tendsto_primeCounting_div_atTop_zero.const_mul C
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  refine ⟨max 5 (max (max N₁ N₂) N₃), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by have := (le_max_left 5 _).trans hn; omega
  have hN123 : max (max N₁ N₂) N₃ ≤ n := (le_max_right _ _).trans hn
  have hN₁ : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_left _ N₃)).trans hN123
  have hN₂ : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_left _ N₃)).trans hN123
  have hN₃_le : N₃ ≤ n := (le_max_right _ N₃).trans hN123
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hdvd_sym : Nat.card (Equiv.Perm (Fin n)) ∣ n.factorial := by
    rw [Nat.card_perm, Nat.card_fin]
  have hdvd_alt : Nat.card (alternatingGroup (Fin n)) ∣ n.factorial :=
    (Subgroup.card_subgroup_dvd_card (alternatingGroup (Fin n))).trans hdvd_sym
  refine ⟨fun p hp_inj hp_prime P ↦
      exists_sylow_conjInter_eq_bot_of_bounds hn1 hC_pos hdvd_sym
        (fun q hq hq2 Q ↦ (hodd_sym n hn1 q hq hq2 Q).trans
          (div_le_div_of_nonneg_right (le_max_left C₁ C₂) hn_pos.le))
        (htwo_sym n hN₁) (hN₃ n hN₃_le) p hp_inj hp_prime P,
    fun p hp_inj hp_prime P ↦
      exists_sylow_conjInter_eq_bot_of_bounds hn1 hC_pos hdvd_alt
        (fun q hq hq2 Q ↦ (hodd_alt n hn1 q hq hq2 Q).trans
          (div_le_div_of_nonneg_right (le_max_right C₁ C₂) hn_pos.le))
        (htwo_alt n hN₂) (hN₃ n hN₃_le) p hp_inj hp_prime P⟩

/-- **Simultaneous trivial conjugate intersection of Sylow subgroups in $\mathrm{Sym}(n)$ of large
degree**: for all sufficiently large `n` and any family of Sylow subgroups indexed by an arbitrary
type `ι : Type u` at pairwise distinct primes `p : ι → ℕ`, there exists `x : Equiv.Perm (Fin n)`
such that `P i ⊓ x • P i = ⊥` for all `i : ι`. -/
theorem Equiv.Perm.exists_sylow_conjInter_eq_bot_of_large.{u} :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {ι : Type u} (p : ι → ℕ), Function.Injective p →
      (∀ i, (p i).Prime) → ∀ (P : ∀ i, Sylow (p i) (Equiv.Perm (Fin n))),
        ∃ x : Equiv.Perm (Fin n), ∀ i,
          (P i : Subgroup (Equiv.Perm (Fin n))) ⊓
            ((x • P i : Sylow (p i) (Equiv.Perm (Fin n))) :
              Subgroup (Equiv.Perm (Fin n))) = ⊥ := by
  obtain ⟨n₀, hn₀⟩ := exists_sylow_conjInter_eq_bot_sym_and_alt_of_large.{u}
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).1⟩

/-- **Simultaneous trivial conjugate intersection of Sylow subgroups in $\mathrm{Alt}(n)$ of large
degree**: for all sufficiently large `n` and any family of Sylow subgroups indexed by an arbitrary
type `ι : Type u` at pairwise distinct primes `p : ι → ℕ`, there exists
`x : alternatingGroup (Fin n)` such that `P i ⊓ x • P i = ⊥` for all `i : ι`. -/
theorem alternatingGroup.exists_sylow_conjInter_eq_bot_of_large.{u} :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {ι : Type u} (p : ι → ℕ), Function.Injective p →
      (∀ i, (p i).Prime) → ∀ (P : ∀ i, Sylow (p i) (alternatingGroup (Fin n))),
        ∃ x : alternatingGroup (Fin n), ∀ i,
          (P i : Subgroup (alternatingGroup (Fin n))) ⊓
            ((x • P i : Sylow (p i) (alternatingGroup (Fin n))) :
              Subgroup (alternatingGroup (Fin n))) = ⊥ := by
  obtain ⟨n₀, hn₀⟩ := exists_sylow_conjInter_eq_bot_sym_and_alt_of_large.{u}
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).2⟩

private lemma hasSylowCoreIntersection_of_forall_conjInter_eq_bot {G : Type*} [Group G] [Finite G]
    (h : ∀ {ι : Type} (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
      ∀ P : ∀ i, Sylow (p i) G, ∃ x : G, ∀ i,
        (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G) = ⊥) :
    Group.HasSylowCoreIntersection G := by
  rw [Group.hasSylowCoreIntersection_iff]
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P₀⟩ : Nonempty (Sylow p G) := inferInstance
  obtain ⟨x, hx⟩ := h (fun _ : Unit ↦ p) (fun _ _ _ ↦ rfl) (fun _ ↦ hp) (fun _ ↦ P₀)
  have hle : Subgroup.pCore p G ≤ (P₀ : Subgroup G) ⊓ ((x • P₀ : Sylow p G) : Subgroup G) := by
    rw [Subgroup.pCore_eq_iInf_sylow]
    exact le_inf (iInf_le _ P₀) (iInf_le _ (x • P₀))
  rw [Group.hasSylowCoreIntersectionAt_iff]
  refine ⟨P₀, x • P₀, ?_⟩
  rw [hx ()] at hle ⊢
  exact (le_bot_iff.mp hle).symm

private lemma sylowSynchronizationFor_of_forall_conjInter_eq_bot {G : Type*} [Group G]
    (h : ∀ {ι : Type} (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
      ∀ P : ∀ i, Sylow (p i) G, ∃ x : G, ∀ i,
        (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G) = ⊥) :
    Group.SylowSynchronizationFor G := by
  rw [Group.sylowSynchronizationFor_iff]
  intro ι _ p hp_inj hp_prime P
  obtain ⟨x, hx⟩ := h p hp_inj hp_prime P
  refine ⟨x, fun i ↦ Sylow.mem_goodElements_iff_forall.mpr fun g _ ↦ ?_⟩
  rw [hx i]
  exact bot_le

/-- **Unified Sylow synchronization for $\mathrm{Sym}(n)$ and $\mathrm{Alt}(n)$ of large degree**:
there exists a single threshold `n₀ : ℕ` such that for all `n ≥ n₀`, both `Equiv.Perm (Fin n)` and
`alternatingGroup (Fin n)` satisfy `Group.HasSylowCoreIntersection`,
`Group.SylowSynchronizationFor`, and `Group.CoreSylowSynchronizationFor`. -/
theorem Group.exists_sylowSynchronizationFor_sym_and_alt_of_large :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Group.HasSylowCoreIntersection (Equiv.Perm (Fin n)) ∧
      Group.SylowSynchronizationFor (Equiv.Perm (Fin n)) ∧
      Group.CoreSylowSynchronizationFor (Equiv.Perm (Fin n)) ∧
      Group.HasSylowCoreIntersection (alternatingGroup (Fin n)) ∧
      Group.SylowSynchronizationFor (alternatingGroup (Fin n)) ∧
      Group.CoreSylowSynchronizationFor (alternatingGroup (Fin n)) := by
  obtain ⟨n₀, hn₀⟩ := exists_sylow_conjInter_eq_bot_sym_and_alt_of_large.{0}
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hsym, halt⟩ := hn₀ n hn
  have hcore_sym := hasSylowCoreIntersection_of_forall_conjInter_eq_bot hsym
  have hsync_sym := sylowSynchronizationFor_of_forall_conjInter_eq_bot hsym
  have hcore_alt := hasSylowCoreIntersection_of_forall_conjInter_eq_bot halt
  have hsync_alt := sylowSynchronizationFor_of_forall_conjInter_eq_bot halt
  exact ⟨hcore_sym, hsync_sym,
    Group.coreSylowSynchronizationFor_of_sylowSynchronizationFor hcore_sym hsync_sym,
    hcore_alt, hsync_alt,
    Group.coreSylowSynchronizationFor_of_sylowSynchronizationFor hcore_alt hsync_alt⟩

/-- For all sufficiently large `n`, `Equiv.Perm (Fin n)` satisfies
`Group.HasSylowCoreIntersection`. -/
theorem Equiv.Perm.exists_hasSylowCoreIntersection_of_large :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Group.HasSylowCoreIntersection (Equiv.Perm (Fin n)) := by
  obtain ⟨n₀, hn₀⟩ := Group.exists_sylowSynchronizationFor_sym_and_alt_of_large
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).1⟩

/-- For all sufficiently large `n`, `Equiv.Perm (Fin n)` satisfies
`Group.SylowSynchronizationFor`. -/
theorem Equiv.Perm.exists_sylowSynchronizationFor_of_large :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Group.SylowSynchronizationFor (Equiv.Perm (Fin n)) := by
  obtain ⟨n₀, hn₀⟩ := Group.exists_sylowSynchronizationFor_sym_and_alt_of_large
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).2.1⟩

/-- For all sufficiently large `n`, `Equiv.Perm (Fin n)` satisfies
`Group.CoreSylowSynchronizationFor`. -/
theorem Equiv.Perm.exists_coreSylowSynchronizationFor_of_large :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Group.CoreSylowSynchronizationFor (Equiv.Perm (Fin n)) := by
  obtain ⟨n₀, hn₀⟩ := Group.exists_sylowSynchronizationFor_sym_and_alt_of_large
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).2.2.1⟩

/-- For all sufficiently large `n`, `alternatingGroup (Fin n)` satisfies
`Group.HasSylowCoreIntersection`. -/
theorem alternatingGroup.exists_hasSylowCoreIntersection_of_large :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Group.HasSylowCoreIntersection (alternatingGroup (Fin n)) := by
  obtain ⟨n₀, hn₀⟩ := Group.exists_sylowSynchronizationFor_sym_and_alt_of_large
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).2.2.2.1⟩

/-- For all sufficiently large `n`, `alternatingGroup (Fin n)` satisfies
`Group.SylowSynchronizationFor`. -/
theorem alternatingGroup.exists_sylowSynchronizationFor_of_large :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Group.SylowSynchronizationFor (alternatingGroup (Fin n)) := by
  obtain ⟨n₀, hn₀⟩ := Group.exists_sylowSynchronizationFor_sym_and_alt_of_large
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).2.2.2.2.1⟩

/-- For all sufficiently large `n`, `alternatingGroup (Fin n)` satisfies
`Group.CoreSylowSynchronizationFor`. -/
theorem alternatingGroup.exists_coreSylowSynchronizationFor_of_large :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Group.CoreSylowSynchronizationFor (alternatingGroup (Fin n)) := by
  obtain ⟨n₀, hn₀⟩ := Group.exists_sylowSynchronizationFor_sym_and_alt_of_large
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).2.2.2.2.2⟩

end LargeDegreeSync

/-! ### 4. Direct-power good-element decay in $\mathrm{Sym}(3)^n$ -/

section DirectPowerSmallGoodSet

/-- In $\mathrm{Sym}(3)$, the set of good elements of any Sylow $2$-subgroup $P$ is its complement
$\mathrm{Sym}(3) \setminus P$. -/
theorem Sylow.goodElements_two_perm_fin_three_eq_compl (P : Sylow 2 (Equiv.Perm (Fin 3))) :
    P.goodElements = (P : Set (Equiv.Perm (Fin 3)))ᶜ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have hcardP : Nat.card P = 2 := by
    rw [P.card_eq_multiplicity, hcardG, show (6 : ℕ) = 2 * 3 from rfl,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero, pow_one]
  have hsub : P.goodElements ⊆ (P : Set (Equiv.Perm (Fin 3)))ᶜ := fun x hx hxP ↦ by
    have hxN : x ∈ Subgroup.normalizer (P : Set (Equiv.Perm (Fin 3))) :=
      Subgroup.le_normalizer (H := (P : Subgroup (Equiv.Perm (Fin 3)))) hxP
    have hx_smul : x • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr hxN
    have hP_le : ∀ g : Equiv.Perm (Fin 3),
        (P : Subgroup (Equiv.Perm (Fin 3))) ≤
          (P : Subgroup (Equiv.Perm (Fin 3))) ⊓
            ((g • P : Sylow 2 (Equiv.Perm (Fin 3))) : Subgroup (Equiv.Perm (Fin 3))) := fun g ↦ by
      have h := Sylow.mem_goodElements_iff_forall.mp hx g
      rw [hx_smul, inf_idem] at h
      exact h inf_le_left
    have huniv : P.goodElements = Set.univ := Set.eq_univ_of_forall fun g ↦
      Sylow.mem_goodElements_iff_forall.mpr fun h _ ↦
        (le_antisymm inf_le_left (hP_le g)).le.trans (hP_le h)
    have h4 := Sylow.natCard_goodElements_two_perm_fin_three P
    rw [huniv, Nat.card_congr (Equiv.Set.univ _), hcardG] at h4
    omega
  refine Set.eq_of_subset_of_card_le hsub ?_
  let H : Subgroup (Equiv.Perm (Fin 3)) := P
  have hcompl : Fintype.card ↥((H : Set (Equiv.Perm (Fin 3)))ᶜ) =
      Fintype.card (Equiv.Perm (Fin 3)) - Fintype.card H :=
    Fintype.card_subtype_compl (· ∈ H)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Sylow.natCard_goodElements_two_perm_fin_three P, Nat.card_eq_fintype_card]
  change Fintype.card ↥((H : Set (Equiv.Perm (Fin 3)))ᶜ) ≤ 4
  rw [hcompl, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardG, hcardP]

/-- For any `n : ℕ` and `P : Sylow 2 (Equiv.Perm (Fin 3))`, the proportion of good elements for the
componentwise Sylow $2$-subgroup `Sylow.pi (ι := Fin n) P` in `Fin n → Equiv.Perm (Fin 3)` equals
`(2 / 3) ^ n`. -/
theorem Sylow.goodElements_ratio_two_perm_fin_three_pi (n : ℕ)
    (P : Sylow 2 (Equiv.Perm (Fin 3))) :
    (Nat.card (Sylow.pi (ι := Fin n) P).goodElements : ℝ) /
        (Nat.card (Fin n → Equiv.Perm (Fin 3)) : ℝ) = (2 / 3 : ℝ) ^ n := by
  rw [Sylow.goodElements_ratio_pi, Sylow.goodElements_ratio_two_perm_fin_three, Nat.card_fin]

/-- For any `P : Sylow 2 (Equiv.Perm (Fin 3))`, the proportion of good elements of
`Sylow.pi (ι := Fin n) P` in `Fin n → Equiv.Perm (Fin 3)` tends to `0` as `n → ∞`. -/
theorem Sylow.tendsto_goodElements_ratio_two_perm_fin_three_pi
    (P : Sylow 2 (Equiv.Perm (Fin 3))) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Nat.card (Sylow.pi (ι := Fin n) P).goodElements : ℝ) /
        (Nat.card (Fin n → Equiv.Perm (Fin 3)) : ℝ))
      Filter.atTop (nhds 0) := by
  simp_rw [Sylow.goodElements_ratio_two_perm_fin_three_pi _ P]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

private lemma isMetanilpotent_pi {ι G : Type*} [Group G] (hG : Group.IsMetanilpotent G) :
    Group.IsMetanilpotent (ι → G) := by
  obtain ⟨N, _, hN_nil, hQ_nil⟩ := Group.isMetanilpotent_iff G |>.mp hG
  let φ : (ι → G) →* (ι → G ⧸ N) :=
    { toFun := fun f i ↦ QuotientGroup.mk' N (f i)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hφ_surj : Function.Surjective φ := fun f ↦
    ⟨fun i ↦ (QuotientGroup.mk'_surjective N (f i)).choose,
      funext fun i ↦ (QuotientGroup.mk'_surjective N (f i)).choose_spec⟩
  let eKer : φ.ker ≃* (ι → N) :=
    { toFun := fun x i ↦
        ⟨x.1 i, (QuotientGroup.eq_one_iff (x.1 i)).mp (congrFun (MonoidHom.mem_ker.mp x.2) i)⟩
      invFun := fun g ↦
        ⟨fun i ↦ (g i).1,
          MonoidHom.mem_ker.mpr (funext fun i ↦ (QuotientGroup.eq_one_iff ((g i).1)).mpr (g i).2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hKer_nil : Group.IsNilpotent φ.ker :=
    (Group.isNilpotent_congr eKer).mpr
      (Group.isNilpotent_pi_of_bounded_class (Group.nilpotencyClass N) fun _ ↦ le_rfl)
  have hQuot_nil : Group.IsNilpotent ((ι → G) ⧸ φ.ker) :=
    (Group.isNilpotent_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)).mpr
      (Group.isNilpotent_pi_of_bounded_class (Group.nilpotencyClass (G ⧸ N)) fun _ ↦ le_rfl)
  exact (Group.isMetanilpotent_iff (ι → G)).mpr ⟨φ.ker, φ.normal_ker, hKer_nil, hQuot_nil⟩

/-- For every `n : ℕ`, the direct power `Fin n → Equiv.Perm (Fin 3)` is metanilpotent. -/
theorem Group.isMetanilpotent_pi_perm_fin_three (n : ℕ) :
    Group.IsMetanilpotent (Fin n → Equiv.Perm (Fin 3)) :=
  isMetanilpotent_pi Group.isMetanilpotent_perm_fin_three

end DirectPowerSmallGoodSet

end Papers.arxiv_2505_21222
