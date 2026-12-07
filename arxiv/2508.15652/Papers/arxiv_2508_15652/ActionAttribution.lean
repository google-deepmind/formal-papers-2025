module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ardian Selmonaj, Miroslav Strupl, Oleg
   Szehr, Alessandro Antonucci, "Understanding Action Effects through Instrumental Empowerment
   in Multi-Agent Reinforcement Learning", arXiv:2508.15652 (v2),
   https://arxiv.org/abs/2508.15652. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.CooperativeGame
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm

import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Shapley Values and Intended Cooperation Value Action Attribution

Formalizes Sections 3.2, 4.2, and Appendix A of Selmonaj, Štrupl, Szehr, and Antonucci
(`arXiv:2508.15652v2`):
- Partial feature observations (`partialObservation`), the
  coalitional Shapley value (`paperShapleyValue`), its
  equivalence with `GameTheory.shapleyValue`, and the four Shapley axioms
  (Appendix A, `main.tex:1454-1482`: efficiency, symmetry, additivity, dummy player).
- Succeeding-agent coalitions (`succeedingCoalition`), active
  execution orderings (`activeOrders`) with exact cardinality
  $|\Sigma^i_+| = n! - (n-1)!$, marginal contribution $\Delta \nu$ (`marginalContribution`),
  Intended Cooperation Value $\Phi_i(\nu)$ (`intendedCooperationValue`),
  and unbiasedness of the Monte Carlo estimator $\hat{\Phi}_i(\nu)$
  (`mcIntendedCooperationValue`).

## Main declarations
- `Papers.arxiv_2508_15652.partialObservation`: Restriction of a feature vector to a subset.
- `Papers.arxiv_2508_15652.paperShapleyValue`: Coalitional Shapley value formula.
- `Papers.arxiv_2508_15652.succeedingCoalition`: Agents succeeding player $i$ in ordering
  $\sigma$.
- `Papers.arxiv_2508_15652.activeOrders`: Permutations with nonempty succeeding coalition.
- `Papers.arxiv_2508_15652.card_activeOrders`: Proof that $|\Sigma^i_+| = n! - (n-1)!$.
- `Papers.arxiv_2508_15652.marginalContribution`: Sub-step marginal contribution $\Delta \nu$.
- `Papers.arxiv_2508_15652.intendedCooperationValue`: Exact Intended Cooperation Value $\Phi_i$.
- `Papers.arxiv_2508_15652.mcIntendedCooperationValue`: Monte Carlo ICV estimator $\hat{\Phi}_i$.

## Source correspondence
- `main.tex` Definition 3 (`main.tex:240-243`), Definition 4 (`main.tex:245-251`) (Section 3.2).
- `main.tex` Definition 7 (`main.tex:404-407`), Definition 8 (`main.tex:409-413`),
  Definition 9 (`main.tex:424-428`), Eq. (4) (`main.tex:431-434`) (Section 4.2).
- `main.tex` Eqs. (8)–(11) (`main.tex:1458-1482`) (Appendix A).
-/

public section

namespace Papers.arxiv_2508_15652

/-- Partial observation $z_{\mathcal{K}} = \{z_i\}_{i \in \mathcal{K}}$ obtained by restricting a
joint feature configuration $z \in \prod_{i \in \mathcal{M}} \mathcal{Z}_i$ to a subset
$\mathcal{K} \subseteq \mathcal{M}$. -/
def partialObservation {ι : Type*} {Z : ι → Type*} (z : ∀ i, Z i) (K : Finset ι) :
    ∀ i : K, Z i.1 :=
  fun i ↦ z i.1

lemma partialObservation_def {ι : Type*} {Z : ι → Type*} (z : ∀ i, Z i) (K : Finset ι) :
    partialObservation z K = fun i : K ↦ z i.1 := by
  unfold partialObservation; rfl

@[simp]
theorem partialObservation_apply {ι : Type*} {Z : ι → Type*} (z : ∀ i, Z i) (K : Finset ι)
    (i : K) :
    partialObservation z K i = z i.1 := by
  unfold partialObservation; rfl

/-- Standard coalitional Shapley value
$\phi_i(v) = \sum_{\mathcal{K} \subseteq \mathcal{M} \setminus \{i\}}
\frac{|\mathcal{K}|!\,(|\mathcal{M}| - |\mathcal{K}| - 1)!}{|\mathcal{M}|!}
[v(\mathcal{K} \cup \{i\}) - v(\mathcal{K})]$. -/
noncomputable def paperShapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ K ∈ (Finset.univ.erase i).powerset,
    (((Nat.factorial K.card * Nat.factorial (Fintype.card ι - K.card - 1) : ℕ) : ℝ) /
      (Nat.factorial (Fintype.card ι) : ℝ)) * (v (insert i K) - v K)

lemma paperShapleyValue_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (i : ι) :
    paperShapleyValue v i =
      ∑ K ∈ (Finset.univ.erase i).powerset,
        (((Nat.factorial K.card * Nat.factorial (Fintype.card ι - K.card - 1) : ℕ) : ℝ) /
          (Nat.factorial (Fintype.card ι) : ℝ)) * (v (insert i K) - v K) := by
  unfold paperShapleyValue; rfl

/-- `paperShapleyValue` coincides with `GameTheory.shapleyValue`. -/
theorem paperShapleyValue_eq_gameTheory_shapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (i : ι) :
    paperShapleyValue v i = GameTheory.shapleyValue v i := by
  simp only [paperShapleyValue_def, GameTheory.shapleyValue_def, GameTheory.shapleyWeight_def]

/-- Efficiency axiom: $\sum_{i \in \mathcal{N}} \phi_i(v) = v(\mathcal{N}) - v(\emptyset)$
(and $\sum_{i \in \mathcal{N}} \phi_i(v) = v(\mathcal{N})$ when $v(\emptyset) = 0$). -/
theorem paperShapleyValue_efficiency {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) :
    ∑ i : ι, paperShapleyValue v i = v Finset.univ - v ∅ := by
  simp_rw [paperShapleyValue_eq_gameTheory_shapleyValue]
  exact GameTheory.isEfficientAllocation_shapleyValue v

/-- Efficiency axiom under standard zero-normalized empty coalition $v(\emptyset) = 0$. -/
theorem paperShapleyValue_efficiency_of_empty_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} (hv0 : v ∅ = 0) :
    ∑ i : ι, paperShapleyValue v i = v Finset.univ := by
  rw [paperShapleyValue_efficiency, hv0, sub_zero]

/-- Symmetry axiom: interchangeable players $i, j$ receive equal Shapley values. -/
theorem paperShapleyValue_symmetry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} {i j : ι}
    (hsym : ∀ C : Finset ι, i ∉ C → j ∉ C → v (insert i C) = v (insert j C)) :
    paperShapleyValue v i = paperShapleyValue v j := by
  simp_rw [paperShapleyValue_eq_gameTheory_shapleyValue]
  exact GameTheory.isSymmetricAllocation_shapleyValue v i j hsym

/-- Additivity axiom: $\phi_i(v + w) = \phi_i(v) + \phi_i(w)$. -/
theorem paperShapleyValue_additivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : Finset ι → ℝ) (i : ι) :
    paperShapleyValue (fun C ↦ v C + w C) i = paperShapleyValue v i + paperShapleyValue w i := by
  simp_rw [paperShapleyValue_eq_gameTheory_shapleyValue]
  exact GameTheory.shapleyValue_add v w i

/-- Dummy player axiom: if $v(C \cup \{i\}) = v(C)$ for all $C \not\ni i$, then $\phi_i(v) = 0$. -/
theorem paperShapleyValue_dummy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} {i : ι} (hdum : ∀ C : Finset ι, i ∉ C → v (insert i C) = v C) :
    paperShapleyValue v i = 0 := by
  simp_rw [paperShapleyValue_eq_gameTheory_shapleyValue]
  exact GameTheory.isDummyAllocation_shapleyValue v i hdum

/-- Agent-specific succeeding coalition
$\mathcal{C}_\sigma^i \coloneqq \{j \in \mathcal{N} : j \succ_\sigma i\}$, consisting of all
players that appear strictly after agent $i$ in ordering $\sigma$. -/
def succeedingCoalition {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ σ.symm i < σ.symm j

lemma succeedingCoalition_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    succeedingCoalition σ i = Finset.univ.filter fun j : Fin n ↦ σ.symm i < σ.symm j := by
  unfold succeedingCoalition; rfl

@[simp]
theorem mem_succeedingCoalition_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    j ∈ succeedingCoalition σ i ↔ σ.symm i < σ.symm j := by
  simp [succeedingCoalition_def]

theorem not_mem_succeedingCoalition {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∉ succeedingCoalition σ i := by
  simp [succeedingCoalition_def]

/-- Exact cardinality $|\mathcal{C}_\sigma^i| = n - 1 - \sigma^{-1}(i)$ of the succeeding
coalition. -/
theorem card_succeedingCoalition {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (succeedingCoalition σ i).card = n - 1 - (σ.symm i).val := by
  have himg : (succeedingCoalition σ i).image σ.symm =
      Finset.univ.filter fun k : Fin n ↦ σ.symm i < k := by
    ext k
    simp only [Finset.mem_image, mem_succeedingCoalition_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hk
      exact ⟨σ k, by simpa using hk, by simp⟩
  rw [← Finset.card_image_of_injective _ σ.symm.injective, himg]
  have hval : ((Finset.univ.filter fun k : Fin n ↦ σ.symm i < k).image Fin.val) =
      Finset.Ioo (σ.symm i).val n := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, k.isLt⟩
    · rintro ⟨hm1, hm2⟩
      exact ⟨⟨m, hm2⟩, hm1, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hval, Nat.card_Ioo]
  omega

/-- Set of active execution orderings $\Sigma^i_+ = \{\sigma \in \Sigma : \mathcal{C}_\sigma^i
\neq \emptyset\}$ in which player $i$ is not the final actor. -/
def activeOrders (n : ℕ) (i : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (succeedingCoalition σ i).Nonempty

lemma activeOrders_def (n : ℕ) (i : Fin n) :
    activeOrders n i =
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (succeedingCoalition σ i).Nonempty := by
  unfold activeOrders; rfl

/-- An ordering $\sigma$ belongs to $\Sigma^i_+$ iff $\sigma^{-1}(i) + 1 < n$. -/
theorem mem_activeOrders_iff {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ activeOrders n i ↔ (σ.symm i).val + 1 < n := by
  rw [activeOrders_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ← Finset.card_pos, card_succeedingCoalition]
  omega

/-- Exact cardinality $|\Sigma^i_+| = n! - (n - 1)!$ of the active ordering set. -/
theorem card_activeOrders (n : ℕ) (i : Fin n) :
    (activeOrders n i).card = n.factorial - (n - 1).factorial := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))))
      (fun σ ↦ (succeedingCoalition σ i).Nonempty)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
    have hcomp_eq :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦
          ¬ (succeedingCoalition σ i).Nonempty) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ (Fin.last m) = i := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hact := mem_activeOrders_iff i σ
      rw [activeOrders_def, Finset.mem_filter] at hact
      simp only [Finset.mem_univ, true_and] at hact
      constructor
      · intro hnot
        have hge : m ≤ (σ.symm i).val := by
          by_contra hlt
          exact hnot (hact.mpr (by omega))
        have hlast : σ.symm i = Fin.last m := Fin.ext (by simp; omega)
        exact (congrArg σ hlast).symm.trans (Equiv.apply_symm_apply σ i)
      · intro hlast hne
        have hlt := hact.mp hne
        have hsymm : σ.symm i = Fin.last m := by
          rw [← hlast, Equiv.symm_apply_apply]
        simp [hsymm] at hlt
    let eZero : {σ : Equiv.Perm (Fin (m + 1)) // σ (Fin.last m) = i} ≃
        {τ : Equiv.Perm (Fin (m + 1)) // τ 0 = i} :=
      { toFun := fun σ ↦
          ⟨σ.1 * Equiv.swap 0 (Fin.last m), by simp [σ.2]⟩
        invFun := fun τ ↦
          ⟨τ.1 * Equiv.swap 0 (Fin.last m), by simp [τ.2]⟩
        left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext (by
          ext x
          simp)
        right_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext (by
          ext x
          simp) }
    let eFix : {τ : Equiv.Perm (Fin (m + 1)) // τ 0 = i} ≃ Equiv.Perm (Fin m) :=
      { toFun := fun τ ↦ (Equiv.Perm.decomposeFin τ.1).2
        invFun := fun ρ ↦
          ⟨Equiv.Perm.decomposeFin.symm (i, ρ),
            Equiv.Perm.decomposeFin_symm_apply_zero i ρ⟩
        left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext (by
          rcases hd : Equiv.Perm.decomposeFin τ with ⟨p, ρ⟩
          have hp : p = i := by
            rw [← hτ, ← Equiv.Perm.decomposeFin.symm_apply_apply τ, hd,
              Equiv.Perm.decomposeFin_symm_apply_zero]
          subst hp
          dsimp only
          have h2 : (Equiv.Perm.decomposeFin τ).2 = ρ := congrArg Prod.snd hd
          rw [h2]
          exact (congrArg Equiv.Perm.decomposeFin.symm hd).symm.trans
            (Equiv.Perm.decomposeFin.symm_apply_apply τ))
        right_inv := fun ρ ↦ by simp }
    have hcomp_card :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦
          ¬ (succeedingCoalition σ i).Nonempty).card = m.factorial := by
      rw [hcomp_eq, ← Fintype.card_subtype, Fintype.card_congr (eZero.trans eFix),
        Fintype.card_perm, Fintype.card_fin]
    have hact_eq : activeOrders (m + 1) i =
        Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦
          (succeedingCoalition σ i).Nonempty := activeOrders_def (m + 1) i
    rw [← hact_eq, hcomp_card] at hpart
    change (activeOrders (m + 1) i).card = (m + 1).factorial - m.factorial
    omega

/-- When $n \ge 2$, the active ordering set $\Sigma^i_+$ is nonempty for every agent $i$. -/
theorem activeOrders_nonempty {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (activeOrders n i).Nonempty := by
  rw [← Finset.card_pos, card_activeOrders]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  change 0 < (m + 2).factorial - (m + 1).factorial
  have hlt : (m + 1).factorial < (m + 2).factorial :=
    (Nat.factorial_lt (by omega)).mpr (by omega)
  omega

/-- Uniform weight $w \coloneqq \frac{1}{|\Sigma^i_+|} = \frac{1}{n! - (n-1)!}$ assigned to
each active ordering $\sigma \in \Sigma^i_+$. -/
noncomputable def activeOrderWeight (n : ℕ) : ℝ :=
  1 / ((n.factorial - (n - 1).factorial : ℕ) : ℝ)

lemma activeOrderWeight_def (n : ℕ) :
    activeOrderWeight n = 1 / ((n.factorial - (n - 1).factorial : ℕ) : ℝ) := by
  unfold activeOrderWeight; rfl

/-- Marginal contribution of agent $i = \sigma(k)$ across sub-steps $k-1$ and $k$:
$\Delta \nu(\mathcal{C}_\sigma^i, s_{t,(k)}) \coloneqq
\nu(\mathcal{C}_\sigma^i, s_{t,(k)}) - \nu(\mathcal{C}_\sigma^i, s_{t,(k-1)})$. -/
def marginalContribution {n : ℕ} {S : Type*} (ν : Finset (Fin n) → S → ℝ)
    (σ : Equiv.Perm (Fin n)) (sPrev sCurr : S) (i : Fin n) : ℝ :=
  ν (succeedingCoalition σ i) sCurr - ν (succeedingCoalition σ i) sPrev

lemma marginalContribution_def {n : ℕ} {S : Type*} (ν : Finset (Fin n) → S → ℝ)
    (σ : Equiv.Perm (Fin n)) (sPrev sCurr : S) (i : Fin n) :
    marginalContribution ν σ sPrev sCurr i =
      ν (succeedingCoalition σ i) sCurr - ν (succeedingCoalition σ i) sPrev := by
  unfold marginalContribution; rfl

/-- Intended Cooperation Value (ICV) $\Phi_i(\nu)$ of agent $i$ over horizon $T$:
$\Phi_i(\nu) \coloneqq \frac{1}{T} \sum_{t=0}^{T-1} \sum_{\sigma \in \Sigma_+^i}
w \cdot \Delta \nu(\mathcal{C}_\sigma^i, s_{t,(k)})$, where $k = \sigma^{-1}(i)$ is the
sub-step at which agent $i$ acts. -/
noncomputable def intendedCooperationValue {n T : ℕ} {S : Type*}
    (ν : Finset (Fin n) → S → ℝ)
    (sStep : Fin T → Equiv.Perm (Fin n) → Fin (n + 1) → S) (i : Fin n) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, ∑ σ ∈ activeOrders n i,
    activeOrderWeight n *
      marginalContribution ν σ
        (sStep t σ (σ.symm i).castSucc)
        (sStep t σ (σ.symm i).succ) i

lemma intendedCooperationValue_def {n T : ℕ} {S : Type*}
    (ν : Finset (Fin n) → S → ℝ)
    (sStep : Fin T → Equiv.Perm (Fin n) → Fin (n + 1) → S) (i : Fin n) :
    intendedCooperationValue ν sStep i =
      (1 / (T : ℝ)) * ∑ t : Fin T, ∑ σ ∈ activeOrders n i,
        activeOrderWeight n *
          marginalContribution ν σ
            (sStep t σ (σ.symm i).castSucc)
            (sStep t σ (σ.symm i).succ) i := by
  unfold intendedCooperationValue; rfl

/-- Additivity of Intended Cooperation Value in the characteristic function $\nu$. -/
theorem intendedCooperationValue_add {n T : ℕ} {S : Type*}
    (ν₁ ν₂ : Finset (Fin n) → S → ℝ)
    (sStep : Fin T → Equiv.Perm (Fin n) → Fin (n + 1) → S) (i : Fin n) :
    intendedCooperationValue (fun C s ↦ ν₁ C s + ν₂ C s) sStep i =
      intendedCooperationValue ν₁ sStep i + intendedCooperationValue ν₂ sStep i := by
  simp only [intendedCooperationValue_def, marginalContribution_def]
  have hterm : ∀ (t : Fin T) (σ : Equiv.Perm (Fin n)),
      activeOrderWeight n *
        ((ν₁ (succeedingCoalition σ i) (sStep t σ (σ.symm i).succ) +
          ν₂ (succeedingCoalition σ i) (sStep t σ (σ.symm i).succ)) -
         (ν₁ (succeedingCoalition σ i) (sStep t σ (σ.symm i).castSucc) +
          ν₂ (succeedingCoalition σ i) (sStep t σ (σ.symm i).castSucc))) =
      activeOrderWeight n *
        (ν₁ (succeedingCoalition σ i) (sStep t σ (σ.symm i).succ) -
         ν₁ (succeedingCoalition σ i) (sStep t σ (σ.symm i).castSucc)) +
      activeOrderWeight n *
        (ν₂ (succeedingCoalition σ i) (sStep t σ (σ.symm i).succ) -
         ν₂ (succeedingCoalition σ i) (sStep t σ (σ.symm i).castSucc)) := by
    intro t σ; ring
  simp_rw [hterm, Finset.sum_add_distrib, mul_add]

/-- Monte Carlo estimator $\hat{\Phi}_i(\nu) \coloneqq \frac{1}{T} \sum_{t=0}^{T-1}
\Delta \nu(\mathcal{C}_{\sigma_t}^i, s_{t,(k)})$ using sampled execution orders
$\sigma_t \in \Sigma^i_+$. -/
noncomputable def mcIntendedCooperationValue {n T : ℕ} {S : Type*}
    (ν : Finset (Fin n) → S → ℝ)
    (sStep : Fin T → Equiv.Perm (Fin n) → Fin (n + 1) → S)
    (σSamp : Fin T → Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T,
    marginalContribution ν (σSamp t)
      (sStep t (σSamp t) ((σSamp t).symm i).castSucc)
      (sStep t (σSamp t) ((σSamp t).symm i).succ) i

lemma mcIntendedCooperationValue_def {n T : ℕ} {S : Type*}
    (ν : Finset (Fin n) → S → ℝ)
    (sStep : Fin T → Equiv.Perm (Fin n) → Fin (n + 1) → S)
    (σSamp : Fin T → Equiv.Perm (Fin n)) (i : Fin n) :
    mcIntendedCooperationValue ν sStep σSamp i =
      (1 / (T : ℝ)) * ∑ t : Fin T,
        marginalContribution ν (σSamp t)
          (sStep t (σSamp t) ((σSamp t).symm i).castSucc)
          (sStep t (σSamp t) ((σSamp t).symm i).succ) i := by
  unfold mcIntendedCooperationValue; rfl

private def finConsEquiv (T : ℕ) (α : Type*) :
    (Fin (T + 1) → α) ≃ α × (Fin T → α) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := Prod.ext (by simp) (by ext j; simp)

private theorem sum_pi_eval {T : ℕ} {α : Type*} [Fintype α]
    (w : ℝ) (g : Fin T → α → ℝ) :
    (∑ f : Fin T → α, w ^ T * ∑ t : Fin T, g t (f t)) =
      ∑ t : Fin T, (w * (Fintype.card α : ℝ)) ^ (T - 1) * (w * ∑ a : α, g t a) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have heq :
        (∑ f : Fin (T + 1) → α, w ^ (T + 1) * ∑ t : Fin (T + 1), g t (f t)) =
        ∑ p : α × (Fin T → α),
          w ^ (T + 1) * (g 0 p.1 + ∑ t : Fin T, g t.succ (p.2 t)) := by
      refine Fintype.sum_equiv (finConsEquiv T α) _ _ fun f ↦ ?_
      simp only [finConsEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ]
      rfl
    rw [heq, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [Nat.add_sub_cancel]
    have hhead :
        (∑ a : α, ∑ _f : Fin T → α, w ^ (T + 1) * g 0 a) =
          (w * (Fintype.card α : ℝ)) ^ T * (w * ∑ a : α, g 0 a) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow]
      ring
    have htail :
        (∑ a : α, ∑ f : Fin T → α, w ^ (T + 1) * ∑ t : Fin T, g t.succ (f t)) =
          ∑ t : Fin T, (w * (Fintype.card α : ℝ)) ^ T * (w * ∑ a : α, g t.succ a) := by
      have hinner : ∀ a : α,
          (∑ f : Fin T → α, w ^ (T + 1) * ∑ t : Fin T, g t.succ (f t)) =
            w * ∑ t : Fin T, (w * (Fintype.card α : ℝ)) ^ (T - 1) *
              (w * ∑ b : α, g t.succ b) := by
        intro a
        have hmul : (∑ f : Fin T → α, w ^ (T + 1) * ∑ t : Fin T, g t.succ (f t)) =
            w * ∑ f : Fin T → α, w ^ T * ∑ t : Fin T, g t.succ (f t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          ring
        rw [hmul, ih (fun t b ↦ g t.succ b)]
      rw [Finset.sum_congr rfl fun a _ ↦ hinner a, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.mul_sum (R := ℝ), Finset.mul_sum (R := ℝ)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      cases T with
      | zero => exact t.elim0
      | succ T' =>
        change (Fintype.card α : ℝ) *
            (w * ((w * (Fintype.card α : ℝ)) ^ T' * (w * ∑ b : α, g t.succ b))) =
          (w * (Fintype.card α : ℝ)) ^ (T' + 1) * (w * ∑ a : α, g t.succ a)
        ring
    have hsplit :
        (∑ a : α, ∑ f : Fin T → α,
          w ^ (T + 1) * (g 0 a + ∑ t : Fin T, g t.succ (f t))) =
        (∑ a : α, ∑ _f : Fin T → α, w ^ (T + 1) * g 0 a) +
        (∑ a : α, ∑ f : Fin T → α, w ^ (T + 1) * ∑ t : Fin T, g t.succ (f t)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, hhead, htail]

/-- Unbiasedness of the Monte Carlo ICV estimator: when each $\sigma_t$ is sampled uniformly
from $\Sigma^i_+$ (for $n \ge 2$), the expectation of $\hat{\Phi}_i(\nu)$ equals
$\Phi_i(\nu)$. -/
theorem expected_mcIntendedCooperationValue_eq {n T : ℕ} {S : Type*} (hn : 2 ≤ n)
    (ν : Finset (Fin n) → S → ℝ)
    (sStep : Fin T → Equiv.Perm (Fin n) → Fin (n + 1) → S) (i : Fin n) :
    (∑ σSamp : Fin T → {σ : Equiv.Perm (Fin n) // σ ∈ activeOrders n i},
      (activeOrderWeight n) ^ T *
        mcIntendedCooperationValue ν sStep (fun t ↦ (σSamp t).1) i) =
      intendedCooperationValue ν sStep i := by
  have hne : Nonempty {σ : Equiv.Perm (Fin n) // σ ∈ activeOrders n i} :=
    (activeOrders_nonempty hn i).to_subtype
  have hcard : Fintype.card {σ : Equiv.Perm (Fin n) // σ ∈ activeOrders n i} =
      n.factorial - (n - 1).factorial := by
    rw [Fintype.card_coe, card_activeOrders]
  have hcard_ne : ((n.factorial - (n - 1).factorial : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < (activeOrders n i).card := (activeOrders_nonempty hn i).card_pos
    rw [card_activeOrders] at hpos
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  let g : Fin T → {σ : Equiv.Perm (Fin n) // σ ∈ activeOrders n i} → ℝ :=
    fun t σ ↦ marginalContribution ν σ.1
      (sStep t σ.1 (σ.1.symm i).castSucc)
      (sStep t σ.1 (σ.1.symm i).succ) i
  have hfactor :
      (∑ σSamp : Fin T → {σ : Equiv.Perm (Fin n) // σ ∈ activeOrders n i},
        (activeOrderWeight n) ^ T *
          mcIntendedCooperationValue ν sStep (fun t ↦ (σSamp t).1) i) =
      (1 / (T : ℝ)) *
        ∑ σSamp : Fin T → {σ : Equiv.Perm (Fin n) // σ ∈ activeOrders n i},
          (activeOrderWeight n) ^ T * ∑ t : Fin T, g t (σSamp t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σSamp _ ↦ ?_
    simp only [mcIntendedCooperationValue_def, g]
    ring
  rw [hfactor, sum_pi_eval, hcard, activeOrderWeight_def,
    one_div_mul_cancel hcard_ne, one_pow, intendedCooperationValue_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [one_mul, ← activeOrderWeight_def, Finset.mul_sum]
  exact Finset.sum_coe_sort (activeOrders n i) fun σ ↦
    activeOrderWeight n *
      marginalContribution ν σ
        (sStep t σ (σ.symm i).castSucc)
        (sStep t σ (σ.symm i).succ) i

end Papers.arxiv_2508_15652
