module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onrina Chandra, Min-ge Xie, "Finite-Sample
   Valid Rank Confidence Sets for a Broad Class of Statistical and Machine Learning Models",
   arXiv:2512.00316 (v2), https://arxiv.org/abs/2512.00316. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank Confidence Sets and Discordance: Core Definitions

Core combinatorial and set-theoretic definitions for finite-sample valid rank confidence sets from
Chandra and Xie (arXiv:2512.00316v2, Sections 1 and 2):

- Population rank operator `rankVector` (with `1`-indexed ranks in `{1, ..., K}` consistent with
  the paper's codomain `[K]^K` and bracket inequalities), subset restriction `rankSubset`,
  permutation equivalence `IsRankPerm`, and finite permutation-rank carrier `rankPermFinset`.
- Lower and upper neighborhood sets `lowerNeighborSet`, `upperNeighborSet`, and unconditional
  rank-bracket inequalities.
- Level `1 - α` rank confidence set `rankConfidenceSet`, fixed-pivot
  variant `rankConfidenceSetFixed`, and Algorithm 1 variant `algoRankConfidenceSet`.
- Pairwise discordance count `discordanceCount`, mismatch set `mismatchSet`, normalized
  discordance `normalizedDiscordance`, Monte Carlo candidate set `candidateRankSet`, and refined
  confidence set `refinedRankConfidenceSet`.

## Source correspondence

- `\label{eq:rank and theta}` (with `1 +` restoring codomain `[K]^K` as used in
  `\label{conf_set_final}`): `rankValue`, `rankVector`, `rankSubset`, `IsRankPerm`,
  `permToRank`, `rankPermFinset`.
- `\label{subsec:inversion}`, `\label{conf_set_final}`: `lowerNeighborSet`, `upperNeighborSet`,
  `SatisfiesRankBrackets`, `rankConfidenceSet`, `rankConfidenceSetFixed`.
- `\label{alg:construction}`, `\label{alg:candidate}`: `algoRankConfidenceSet`.
- `\label{eq:candidateset}`, `\label{subsec:refinedset}`: `discordanceCount`, `pairCount`,
  `mismatchSet`, `normalizedDiscordance`, `candidateRankSet`, `refinedRankConfidenceSet`.

## Formalization Notes

Equation `(1)` in `arXiv:2512.00316v2` omits the leading `1 +` in the displayed formula
`r_k = \sum_{i \ne k} \mathbf{1}(\theta_i \le \theta_k)` while simultaneously declaring codomain
`[K]^K = \{1,\dots,K\}^K` and proving `|\mathcal N_k^-| + 1 \le r_k^{(0)} \le K - |\mathcal N_k^+|`;
we formalize the intended `1`-based rank `1 + \sum_{i \ne k} \mathbf{1}(\theta_i \le \theta_k)`.
-/

open Finset

@[expose] public section

namespace Papers.arxiv_2512_00316

/-! ### Rank operator and permutation characterizations -/

section RankMap

variable {K : ℕ}

/-- The `1`-based rank of population `k : Fin K` induced by a score vector `θ : Fin K → ℝ`,
defined as `1 + #{i ≠ k | θ i ≤ θ k}`. -/
noncomputable def rankValue (θ : Fin K → ℝ) (k : Fin K) : ℕ :=
  1 + #(@Finset.filter (Fin K) (fun i : Fin K ↦ i ≠ k ∧ θ i ≤ θ k)
    (Classical.decPred _) Finset.univ)

/-- Definitional expansion of `rankValue`. -/
lemma rankValue_def (θ : Fin K → ℝ) (k : Fin K)
    [DecidablePred fun i : Fin K ↦ i ≠ k ∧ θ i ≤ θ k] :
    rankValue θ k = 1 + #(Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧ θ i ≤ θ k) := by
  refine congrArg (fun s ↦ 1 + #s) ?_
  exact congrArg (fun inst ↦ @Finset.filter _ _ inst (Finset.univ : Finset (Fin K)))
    (funext fun _ ↦ Subsingleton.elim _ _)

/-- The full rank vector `θ ↦ (rankValue θ 0, ..., rankValue θ (K - 1))`. -/
noncomputable def rankVector (θ : Fin K → ℝ) : Fin K → ℕ :=
  fun k ↦ rankValue θ k

/-- Definitional expansion of `rankVector`. -/
lemma rankVector_def (θ : Fin K → ℝ) : rankVector θ = fun k ↦ rankValue θ k := rfl

/-- Pointwise evaluation of `rankVector`. -/
@[simp, grind =]
lemma rankVector_apply (θ : Fin K → ℝ) (k : Fin K) :
    rankVector θ k = rankValue θ k := rfl

/-- Restriction of a full rank vector `R : Fin K → ℕ` to an index subset `I : Finset (Fin K)`. -/
def rankSubset (R : Fin K → ℕ) (I : Finset (Fin K)) : I → ℕ :=
  fun k ↦ R k.1

/-- Definitional expansion of `rankSubset`. -/
lemma rankSubset_def (R : Fin K → ℕ) (I : Finset (Fin K)) :
    rankSubset R I = fun k ↦ R k.1 := rfl

/-- Pointwise evaluation of `rankSubset`. -/
@[simp, grind =]
lemma rankSubset_apply (R : Fin K → ℕ) (I : Finset (Fin K)) (k : I) :
    rankSubset R I k = R k.1 := rfl

/-- Every `rankValue` is at least `1`. -/
lemma one_le_rankValue (θ : Fin K → ℝ) (k : Fin K) : 1 ≤ rankValue θ k := by
  classical
  rw [rankValue_def]
  omega

/-- Every `rankValue` is at most `K`. -/
lemma rankValue_le (θ : Fin K → ℝ) (k : Fin K) : rankValue θ k ≤ K := by
  classical
  rw [rankValue_def]
  have hsub : (Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧ θ i ≤ θ k) ⊆ Finset.univ.erase k := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_erase.mpr ⟨hi.2.1, Finset.mem_univ i⟩
  have hcard : #(Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧ θ i ≤ θ k) ≤ K - 1 := by
    calc #(Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧ θ i ≤ θ k)
        ≤ #(Finset.univ.erase k) := Finset.card_le_card hsub
      _ = K - 1 := by simp [Finset.card_erase_of_mem]
  have hk : 1 ≤ K := Nat.pos_of_ne_zero (Fin.pos k).ne'
  omega

/-- Every `rankValue` lies in `{1, ..., K}`. -/
lemma rankValue_mem_Icc (θ : Fin K → ℝ) (k : Fin K) : rankValue θ k ∈ Set.Icc 1 K :=
  ⟨one_le_rankValue θ k, rankValue_le θ k⟩

/-- Strict monotonicity of `rankValue` with respect to strict score inequalities, holding
unconditionally even when other coordinates are tied. -/
lemma rankValue_lt_of_lt {θ : Fin K → ℝ} {i j : Fin K} (hij : θ i < θ j) :
    rankValue θ i < rankValue θ j := by
  classical
  rw [rankValue_def, rankValue_def]
  let A := Finset.univ.filter fun l : Fin K ↦ l ≠ i ∧ θ l ≤ θ i
  let B := Finset.univ.filter fun l : Fin K ↦ l ≠ j ∧ θ l ≤ θ j
  have hsub : A ⊆ B := by
    intro l hl
    rw [Finset.mem_filter] at hl ⊢
    refine ⟨Finset.mem_univ l, ?_, hl.2.2.trans hij.le⟩
    intro hlj
    subst hlj
    linarith [hl.2.2]
  have hne : A ≠ B := by
    intro heq
    have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h ↦ (h ▸ hij).false, hij.le⟩
    rw [← heq, Finset.mem_filter] at hiB
    exact hiB.2.1 rfl
  have hcard : #A < #B := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  change 1 + #A < 1 + #B
  omega

/-- Equal scores receive equal ranks. -/
lemma rankValue_eq_of_eq {θ : Fin K → ℝ} {i j : Fin K} (hij : θ i = θ j) :
    rankValue θ i = rankValue θ j := by
  classical
  rw [rankValue_def, rankValue_def]
  congr 1
  refine Finset.card_bij (fun l _ ↦ if l = j then i else l) ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_filter] at hl ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · split_ifs with h
      · intro heq
        exact hl.2.1 (h ▸ heq.symm)
      · exact h
    · split_ifs
      · linarith
      · exact hl.2.2.trans hij.le
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [Finset.mem_filter] at hl₁ hl₂
    split_ifs at heq with h₁ h₂
    · exact h₁.trans h₂.symm
    · exfalso; exact hl₂.2.1 heq.symm
    · exfalso; exact hl₁.2.1 heq
    · exact heq
  · intro l hl
    rw [Finset.mem_filter] at hl
    by_cases hli : l = i
    · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, hij.symm.le⟩, ?_⟩
      · intro hji
        exact hl.2.1 (hli.trans hji.symm)
      · simp [hli]
    · refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hli, hl.2.2.trans hij.symm.le⟩, ?_⟩
      simp [hl.2.1]

/-- Strict order equivalence between `rankValue θ` and `θ`. -/
@[simp, grind =]
lemma rankValue_lt_iff {θ : Fin K → ℝ} {i j : Fin K} :
    rankValue θ i < rankValue θ j ↔ θ i < θ j := by
  constructor
  · intro hlt
    rcases lt_trichotomy (θ i) (θ j) with h | h | h
    · exact h
    · exfalso; exact hlt.ne (rankValue_eq_of_eq h)
    · exfalso; exact hlt.not_gt (rankValue_lt_of_lt h)
  · exact rankValue_lt_of_lt

/-- Rank equality holds if and only if the underlying scores are equal. -/
@[simp, grind =]
lemma rankValue_eq_iff {θ : Fin K → ℝ} {i j : Fin K} :
    rankValue θ i = rankValue θ j ↔ θ i = θ j := by
  rcases lt_trichotomy (θ i) (θ j) with h | h | h
  · exact ⟨fun heq ↦ (rankValue_lt_of_lt h).ne heq |>.elim, fun heq ↦ (h.ne heq).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rankValue_eq_of_eq h⟩
  · exact ⟨fun heq ↦ (rankValue_lt_of_lt h).ne heq.symm |>.elim, fun heq ↦ (h.ne' heq).elim⟩

/-- Rank vectors agree only if the two score vectors induce the exact same strict order. -/
lemma strictOrder_iff_of_rankVector_eq {θ θ' : Fin K → ℝ} (h : rankVector θ = rankVector θ')
    (i j : Fin K) : θ i < θ j ↔ θ' i < θ' j := by
  have hi : rankValue θ i = rankValue θ' i := congrFun h i
  have hj : rankValue θ j = rankValue θ' j := congrFun h j
  rw [← rankValue_lt_iff (θ := θ), ← rankValue_lt_iff (θ := θ'), hi, hj]

/-- Equal rank vectors preserve equality of coordinates. -/
lemma eq_iff_of_rankVector_eq {θ θ' : Fin K → ℝ} (h : rankVector θ = rankVector θ')
    (i j : Fin K) : θ i = θ j ↔ θ' i = θ' j := by
  have hi : rankValue θ i = rankValue θ' i := congrFun h i
  have hj : rankValue θ j = rankValue θ' j := congrFun h j
  rw [← rankValue_eq_iff (θ := θ), ← rankValue_eq_iff (θ := θ'), hi, hj]

/-- In particular, if `θ₀` has distinct coordinates and `rankVector θ = rankVector θ₀`, then `θ`
also has distinct coordinates. -/
lemma injective_of_rankVector_eq {θ θ₀ : Fin K → ℝ} (hinj : Function.Injective θ₀)
    (h : rankVector θ = rankVector θ₀) : Function.Injective θ := by
  intro i j hij
  exact hinj ((eq_iff_of_rankVector_eq h i j).mp hij)

/-- Predicate stating that `R : Fin K → ℕ` is a `1`-based permutation rank vector in `S_K`. -/
def IsRankPerm (R : Fin K → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin K), ∀ k : Fin K, R k = (σ k : ℕ) + 1

/-- Unfolding characterization of `IsRankPerm`. -/
lemma isRankPerm_iff (R : Fin K → ℕ) :
    IsRankPerm R ↔ ∃ σ : Equiv.Perm (Fin K), ∀ k : Fin K, R k = (σ k : ℕ) + 1 := Iff.rfl

/-- Map from a permutation `σ : Equiv.Perm (Fin K)` to its `1`-based rank vector in `Fin K → ℕ`. -/
def permToRank (σ : Equiv.Perm (Fin K)) : Fin K → ℕ :=
  fun k ↦ (σ k : ℕ) + 1

/-- Definitional expansion of `permToRank`. -/
lemma permToRank_def (σ : Equiv.Perm (Fin K)) :
    permToRank σ = fun k ↦ (σ k : ℕ) + 1 := rfl

/-- Pointwise evaluation of `permToRank`. -/
@[simp, grind =]
lemma permToRank_apply (σ : Equiv.Perm (Fin K)) (k : Fin K) :
    permToRank σ k = (σ k : ℕ) + 1 := rfl

/-- `permToRank` is injective on `Equiv.Perm (Fin K)`. -/
lemma permToRank_injective : Function.Injective (permToRank (K := K)) := by
  intro σ₁ σ₂ h
  ext k
  have hk := congrFun h k
  simp only [permToRank_apply] at hk
  omega

/-- Every `permToRank σ` satisfies `IsRankPerm`. -/
lemma isRankPerm_permToRank (σ : Equiv.Perm (Fin K)) : IsRankPerm (permToRank σ) :=
  ⟨σ, fun _ ↦ rfl⟩

/-- Every `IsRankPerm R` is injective on `Fin K`. -/
lemma IsRankPerm.injective {R : Fin K → ℕ} (hR : IsRankPerm R) : Function.Injective R := by
  obtain ⟨σ, hσ⟩ := hR
  intro i j hij
  have : (σ i : ℕ) + 1 = (σ j : ℕ) + 1 := (hσ i).symm.trans (hij.trans (hσ j))
  exact σ.injective (Fin.ext (by omega))

/-- For an injective score vector `θ`, `rankVector θ` is a `1`-based permutation rank vector. -/
lemma isRankPerm_rankVector_of_injective {θ : Fin K → ℝ} (hinj : Function.Injective θ) :
    IsRankPerm (rankVector θ) := by
  let f : Fin K → Fin K := fun k ↦ ⟨rankValue θ k - 1, by
    have h1 := one_le_rankValue θ k
    have h2 := rankValue_le θ k
    omega⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval : rankValue θ i - 1 = rankValue θ j - 1 := congrArg Fin.val hij
    have h1 := one_le_rankValue θ i
    have h2 := one_le_rankValue θ j
    have heq : rankValue θ i = rankValue θ j := by omega
    exact hinj ((rankValue_eq_iff).mp heq)
  let σ : Equiv.Perm (Fin K) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine ⟨σ, fun k ↦ ?_⟩
  have h1 := one_le_rankValue θ k
  change rankValue θ k = (f k).val + 1
  dsimp [f]
  omega

/-- `rankVector θ` is a permutation rank vector if and only if `θ` has distinct entries. -/
lemma isRankPerm_rankVector_iff (θ : Fin K → ℝ) :
    IsRankPerm (rankVector θ) ↔ Function.Injective θ := by
  constructor
  · intro hR i j hij
    exact hR.injective ((rankValue_eq_iff).mpr hij)
  · exact isRankPerm_rankVector_of_injective

/-- Finite set of all `1`-based permutation rank vectors in `Fin K → ℕ`. -/
def rankPermFinset (K : ℕ) : Finset (Fin K → ℕ) :=
  Finset.univ.image (permToRank (K := K))

/-- Definitional expansion of `rankPermFinset`. -/
lemma rankPermFinset_def (K : ℕ) :
    rankPermFinset K = Finset.univ.image (permToRank (K := K)) := rfl

/-- Membership in `rankPermFinset K` is equivalent to `IsRankPerm`. -/
@[simp, grind =]
lemma mem_rankPermFinset_iff {R : Fin K → ℕ} :
    R ∈ rankPermFinset K ↔ IsRankPerm R := by
  simp only [rankPermFinset_def, Finset.mem_image, Finset.mem_univ, true_and, isRankPerm_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, fun _ ↦ rfl⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, funext fun k ↦ (hσ k).symm⟩

/-- Cardinality of `rankPermFinset K` equals `K!`. -/
lemma card_rankPermFinset (K : ℕ) : #(rankPermFinset K) = Nat.factorial K := by
  rw [rankPermFinset_def, Finset.card_image_of_injective _ permToRank_injective, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- Permuting the coordinates of `θ` permutes `rankVector θ` by the same permutation. -/
lemma rankVector_comp_perm (θ : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    rankVector (θ ∘ σ) = rankVector θ ∘ σ := by
  classical
  ext k
  simp only [rankVector_apply, Function.comp_apply, rankValue_def]
  congr 1
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, fun h ↦ hi.2.1 (σ.injective h), hi.2.2⟩
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro i hi
    rw [Finset.mem_filter] at hi
    refine ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa using hi.2.2⟩,
      by simp⟩
    intro h
    exact hi.2.1 (by simpa using congrArg σ h)

end RankMap

/-! ### Neighborhood sets and rank confidence sets -/

section ConfidenceSet

variable {D U Θ Τ : Type*} {K : ℕ}

/-- Lower neighborhood set `\mathcal N_k^-(d, u) = {i ≠ k | H d u i < H d u k}`. -/
noncomputable def lowerNeighborSet (H : D → U → Fin K → ℝ) (d : D) (u : U) (k : Fin K) :
    Finset (Fin K) :=
  @Finset.filter (Fin K) (fun i : Fin K ↦ i ≠ k ∧ H d u i < H d u k)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `lowerNeighborSet`. -/
lemma lowerNeighborSet_def (H : D → U → Fin K → ℝ) (d : D) (u : U) (k : Fin K)
    [DecidablePred fun i : Fin K ↦ i ≠ k ∧ H d u i < H d u k] :
    lowerNeighborSet H d u k =
      Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧ H d u i < H d u k :=
  congrArg (fun inst ↦ @Finset.filter _ _ inst Finset.univ)
    (funext fun _ ↦ Subsingleton.elim _ _)

/-- Membership characterization for `lowerNeighborSet`. -/
@[simp, grind =]
lemma mem_lowerNeighborSet_iff {H : D → U → Fin K → ℝ} {d : D} {u : U} {k i : Fin K} :
    i ∈ lowerNeighborSet H d u k ↔ i ≠ k ∧ H d u i < H d u k := by
  classical
  simp [lowerNeighborSet_def]

/-- Upper neighborhood set `\mathcal N_k^+(d, u) = {i ≠ k | H d u k < H d u i}`. -/
noncomputable def upperNeighborSet (H : D → U → Fin K → ℝ) (d : D) (u : U) (k : Fin K) :
    Finset (Fin K) :=
  @Finset.filter (Fin K) (fun i : Fin K ↦ i ≠ k ∧ H d u k < H d u i)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `upperNeighborSet`. -/
lemma upperNeighborSet_def (H : D → U → Fin K → ℝ) (d : D) (u : U) (k : Fin K)
    [DecidablePred fun i : Fin K ↦ i ≠ k ∧ H d u k < H d u i] :
    upperNeighborSet H d u k =
      Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧ H d u k < H d u i :=
  congrArg (fun inst ↦ @Finset.filter _ _ inst Finset.univ)
    (funext fun _ ↦ Subsingleton.elim _ _)

/-- Membership characterization for `upperNeighborSet`. -/
@[simp, grind =]
lemma mem_upperNeighborSet_iff {H : D → U → Fin K → ℝ} {d : D} {u : U} {k i : Fin K} :
    i ∈ upperNeighborSet H d u k ↔ i ≠ k ∧ H d u k < H d u i := by
  classical
  simp [upperNeighborSet_def]

/-- General lower rank bracket bound: any subset `Nminus` of `{i ≠ k | θ i < θ k}` satisfies
`#Nminus + 1 ≤ rankValue θ k`. -/
lemma card_add_one_le_rankValue_of_subset {θ : Fin K → ℝ} {k : Fin K} {Nminus : Finset (Fin K)}
    (hsub : ∀ i ∈ Nminus, i ≠ k ∧ θ i < θ k) : #Nminus + 1 ≤ rankValue θ k := by
  classical
  rw [rankValue_def]
  have hfin : Nminus ⊆ Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧ θ i ≤ θ k := by
    intro i hi
    obtain ⟨hne, hlt⟩ := hsub i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne, hlt.le⟩
  have hcard := Finset.card_le_card hfin
  omega

/-- General upper rank bracket bound: any subset `Nplus` of `{i ≠ k | θ k < θ i}` satisfies
`rankValue θ k ≤ K - #Nplus`. -/
lemma rankValue_le_card_sub_of_subset {θ : Fin K → ℝ} {k : Fin K} {Nplus : Finset (Fin K)}
    (hsub : ∀ i ∈ Nplus, i ≠ k ∧ θ k < θ i) : rankValue θ k ≤ K - #Nplus := by
  classical
  rw [rankValue_def]
  let A := Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧ θ i ≤ θ k
  have hdisj : Disjoint A Nplus := by
    rw [Finset.disjoint_left]
    intro i hiA hiN
    rw [Finset.mem_filter] at hiA
    obtain ⟨_, hlt⟩ := hsub i hiN
    linarith [hiA.2.2]
  have hnotA : k ∉ A := by
    rw [Finset.mem_filter]
    rintro ⟨_, hne, _⟩
    exact hne rfl
  have hnotN : k ∉ Nplus := fun hk ↦ (hsub k hk).1 rfl
  have hsubU : insert k (A ∪ Nplus) ⊆ Finset.univ := Finset.subset_univ _
  have hcardU := Finset.card_le_card hsubU
  rw [Finset.card_insert_of_notMem (Finset.notMem_union.mpr ⟨hnotA, hnotN⟩),
    Finset.card_union_of_disjoint hdisj, Finset.card_fin] at hcardU
  have hle : 1 + #A ≤ K - #Nplus := Nat.le_sub_of_add_le (by omega)
  exact hle

/-- Lower bracket bound for `lowerNeighborSet`: `|N_k^-(d, u)| + 1 ≤ rankValue (H d u) k`. -/
lemma card_lowerNeighborSet_add_one_le_rankValue (H : D → U → Fin K → ℝ) (d : D) (u : U)
    (k : Fin K) : #(lowerNeighborSet H d u k) + 1 ≤ rankValue (H d u) k :=
  card_add_one_le_rankValue_of_subset fun _ hi ↦ (mem_lowerNeighborSet_iff).mp hi

/-- Upper bracket bound for `upperNeighborSet`: `rankValue (H d u) k ≤ K - |N_k^+(d, u)|`. -/
lemma rankValue_le_card_sub_card_upperNeighborSet (H : D → U → Fin K → ℝ) (d : D) (u : U)
    (k : Fin K) : rankValue (H d u) k ≤ K - #(upperNeighborSet H d u k) :=
  rankValue_le_card_sub_of_subset fun _ hi ↦ (mem_upperNeighborSet_iff).mp hi

/-- Ordering-consistent bracket validity when `θ` has the same rank vector as `H d u`. -/
lemma card_lowerNeighborSet_add_one_le_of_rankVector_eq {H : D → U → Fin K → ℝ} {d : D} {u : U}
    {θ : Fin K → ℝ} (hEq : rankVector θ = rankVector (H d u)) (k : Fin K) :
    #(lowerNeighborSet H d u k) + 1 ≤ rankValue θ k := by
  have hval : rankValue θ k = rankValue (H d u) k := by
    simpa [rankVector_apply] using congrFun hEq k
  rw [hval]
  exact card_lowerNeighborSet_add_one_le_rankValue H d u k

/-- Upper bracket bound transferred across equal rank vectors. -/
lemma rankValue_le_card_sub_card_upperNeighborSet_of_rankVector_eq {H : D → U → Fin K → ℝ}
    {d : D} {u : U} {θ : Fin K → ℝ} (hEq : rankVector θ = rankVector (H d u)) (k : Fin K) :
    rankValue θ k ≤ K - #(upperNeighborSet H d u k) := by
  have hval : rankValue θ k = rankValue (H d u) k := by
    simpa [rankVector_apply] using congrFun hEq k
  rw [hval]
  exact rankValue_le_card_sub_card_upperNeighborSet H d u k

/-- Predicate that a subset rank vector `r : I → ℕ` satisfies the neighborhood rank brackets
induced by `H d u` on every population `k ∈ I`. -/
def SatisfiesRankBrackets (H : D → U → Fin K → ℝ) (d : D) (u : U) (I : Finset (Fin K))
    (r : I → ℕ) : Prop :=
  ∀ k : I, #(lowerNeighborSet H d u k.1) + 1 ≤ r k ∧
    r k ≤ K - #(upperNeighborSet H d u k.1)

/-- Characterization of `SatisfiesRankBrackets`. -/
@[simp, grind =]
lemma satisfiesRankBrackets_iff {H : D → U → Fin K → ℝ} {d : D} {u : U} {I : Finset (Fin K)}
    {r : I → ℕ} :
    SatisfiesRankBrackets H d u I r ↔
      ∀ k : I, #(lowerNeighborSet H d u k.1) + 1 ≤ r k ∧
        r k ≤ K - #(upperNeighborSet H d u k.1) := Iff.rfl

/-- Level `1 - α` joint rank confidence set `\Gamma_\alpha^{\mathcal I}(d)`: subset rank vectors
`r = \mathcal S(\theta)|_{\mathcal I}` admitting a noise realization `u^\star` with
`T(u^\star, \theta) \in B(\theta)` and compatible neighborhood brackets on `I`. -/
def rankConfidenceSet (H : D → U → Fin K → ℝ) (S_param : Θ → Fin K → ℝ)
    (T : U → Θ → Τ) (B : Θ → Set Τ) (I : Finset (Fin K)) (d : D) : Set (I → ℕ) :=
  {r | ∃ θ : Θ, rankSubset (rankVector (S_param θ)) I = r ∧
    ∃ ustar : U, T ustar θ ∈ B θ ∧ SatisfiesRankBrackets H d ustar I r}

/-- Definitional expansion of `rankConfidenceSet`. -/
lemma rankConfidenceSet_def (H : D → U → Fin K → ℝ) (S_param : Θ → Fin K → ℝ)
    (T : U → Θ → Τ) (B : Θ → Set Τ) (I : Finset (Fin K)) (d : D) :
    rankConfidenceSet H S_param T B I d =
      {r | ∃ θ : Θ, rankSubset (rankVector (S_param θ)) I = r ∧
        ∃ ustar : U, T ustar θ ∈ B θ ∧ SatisfiesRankBrackets H d ustar I r} := rfl

/-- Membership characterization for `rankConfidenceSet`. -/
@[simp, grind =]
lemma mem_rankConfidenceSet_iff {H : D → U → Fin K → ℝ} {S_param : Θ → Fin K → ℝ}
    {T : U → Θ → Τ} {B : Θ → Set Τ} {I : Finset (Fin K)} {d : D} {r : I → ℕ} :
    r ∈ rankConfidenceSet H S_param T B I d ↔
      ∃ θ : Θ, rankSubset (rankVector (S_param θ)) I = r ∧
        ∃ ustar : U, T ustar θ ∈ B θ ∧ SatisfiesRankBrackets H d ustar I r := Iff.rfl

/-- Fixed-parameter variant of `rankConfidenceSet` where the Borel constraint
`T(u, θ₀) ∈ B(θ₀)` is evaluated at a fixed `θ₀`. -/
def rankConfidenceSetFixed (H : D → U → Fin K → ℝ) (T : U → Θ → Τ) (B : Θ → Set Τ)
    (θ₀ : Θ) (I : Finset (Fin K)) (d : D) : Set (I → ℕ) :=
  {r | ∃ ustar : U, T ustar θ₀ ∈ B θ₀ ∧ SatisfiesRankBrackets H d ustar I r}

/-- Definitional expansion of `rankConfidenceSetFixed`. -/
lemma rankConfidenceSetFixed_def (H : D → U → Fin K → ℝ) (T : U → Θ → Τ) (B : Θ → Set Τ)
    (θ₀ : Θ) (I : Finset (Fin K)) (d : D) :
    rankConfidenceSetFixed H T B θ₀ I d =
      {r | ∃ ustar : U, T ustar θ₀ ∈ B θ₀ ∧ SatisfiesRankBrackets H d ustar I r} := rfl

/-- Membership characterization for `rankConfidenceSetFixed`. -/
@[simp, grind =]
lemma mem_rankConfidenceSetFixed_iff {H : D → U → Fin K → ℝ} {T : U → Θ → Τ} {B : Θ → Set Τ}
    {θ₀ : Θ} {I : Finset (Fin K)} {d : D} {r : I → ℕ} :
    r ∈ rankConfidenceSetFixed H T B θ₀ I d ↔
      ∃ ustar : U, T ustar θ₀ ∈ B θ₀ ∧ SatisfiesRankBrackets H d ustar I r := Iff.rfl

/-- Global-screening rank confidence set checking the neighborhood brackets across all
`k : Fin K` before restricting `rankVector (S_param θ)` to `I`. -/
def algoRankConfidenceSet (H : D → U → Fin K → ℝ) (S_param : Θ → Fin K → ℝ)
    (T : U → Θ → Τ) (B : Θ → Set Τ) (I : Finset (Fin K)) (d : D) : Set (I → ℕ) :=
  {r | ∃ θ : Θ, rankSubset (rankVector (S_param θ)) I = r ∧
    ∃ ustar : U, T ustar θ ∈ B θ ∧
      SatisfiesRankBrackets H d ustar Finset.univ
        (rankSubset (rankVector (S_param θ)) Finset.univ)}

/-- Definitional expansion of `algoRankConfidenceSet`. -/
lemma algoRankConfidenceSet_def (H : D → U → Fin K → ℝ) (S_param : Θ → Fin K → ℝ)
    (T : U → Θ → Τ) (B : Θ → Set Τ) (I : Finset (Fin K)) (d : D) :
    algoRankConfidenceSet H S_param T B I d =
      {r | ∃ θ : Θ, rankSubset (rankVector (S_param θ)) I = r ∧
        ∃ ustar : U, T ustar θ ∈ B θ ∧
          SatisfiesRankBrackets H d ustar Finset.univ
            (rankSubset (rankVector (S_param θ)) Finset.univ)} := rfl

/-- Membership characterization for `algoRankConfidenceSet`. -/
@[simp, grind =]
lemma mem_algoRankConfidenceSet_iff {H : D → U → Fin K → ℝ} {S_param : Θ → Fin K → ℝ}
    {T : U → Θ → Τ} {B : Θ → Set Τ} {I : Finset (Fin K)} {d : D} {r : I → ℕ} :
    r ∈ algoRankConfidenceSet H S_param T B I d ↔
      ∃ θ : Θ, rankSubset (rankVector (S_param θ)) I = r ∧
        ∃ ustar : U, T ustar θ ∈ B θ ∧
          SatisfiesRankBrackets H d ustar Finset.univ
            (rankSubset (rankVector (S_param θ)) Finset.univ) := Iff.rfl

/-- Every vector in `algoRankConfidenceSet` also lies in `rankConfidenceSet`. -/
lemma algoRankConfidenceSet_subset_rankConfidenceSet (H : D → U → Fin K → ℝ)
    (S_param : Θ → Fin K → ℝ) (T : U → Θ → Τ) (B : Θ → Set Τ) (I : Finset (Fin K)) (d : D) :
    algoRankConfidenceSet H S_param T B I d ⊆ rankConfidenceSet H S_param T B I d := by
  rintro r ⟨θ, rfl, ustar, hT, hbr⟩
  refine ⟨θ, rfl, ustar, hT, fun k ↦ ?_⟩
  exact hbr ⟨k.1, Finset.mem_univ k.1⟩

end ConfidenceSet

/-! ### Discordance, candidate set, and refined confidence set -/

section DiscordanceAndCandidate

variable {D U Θ Τ : Type*} {K V : ℕ}

/-- Total number of unordered population pairs `K_{\mathrm{pairs}} = \binom{K}{2}`. -/
def pairCount (K : ℕ) : ℕ := K.choose 2

/-- Definitional expansion of `pairCount`. -/
lemma pairCount_def (K : ℕ) : pairCount K = K.choose 2 := rfl

/-- `pairCount K` is positive whenever `2 ≤ K`. -/
lemma pairCount_pos {K : ℕ} (hK : 2 ≤ K) : 0 < pairCount K := by
  rw [pairCount_def]
  exact Nat.choose_pos hK

/-- Pairwise discordance statistic
`\mathrm{Disc}(d, \theta) =`
`\sum_{i \ne j} \mathbf{1}((\hat\theta_i - \hat\theta_j)(\theta_i - \theta_j) < 0)`.
-/
noncomputable def discordanceCount (θhat : D → Fin K → ℝ) (d : D) (θ : Fin K → ℝ) : ℕ :=
  #(@Finset.filter (Fin K × Fin K)
    (fun p : Fin K × Fin K ↦ p.1 ≠ p.2 ∧ (θhat d p.1 - θhat d p.2) * (θ p.1 - θ p.2) < 0)
    (Classical.decPred _) Finset.univ)

/-- Definitional expansion of `discordanceCount`. -/
lemma discordanceCount_def (θhat : D → Fin K → ℝ) (d : D) (θ : Fin K → ℝ)
    [DecidablePred fun p : Fin K × Fin K ↦
      p.1 ≠ p.2 ∧ (θhat d p.1 - θhat d p.2) * (θ p.1 - θ p.2) < 0] :
    discordanceCount θhat d θ =
      #(Finset.univ.filter fun p : Fin K × Fin K ↦
        p.1 ≠ p.2 ∧ (θhat d p.1 - θhat d p.2) * (θ p.1 - θ p.2) < 0) := by
  refine congrArg Finset.card ?_
  exact congrArg (fun inst ↦ @Finset.filter _ _ inst (Finset.univ : Finset (Fin K × Fin K)))
    (funext fun _ ↦ Subsingleton.elim _ _)

private lemma sum_natCast_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∑ a ∈ s, f a : ℕ) : ℝ) = ∑ a ∈ s, (f a : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [ih]

/-- Real-valued sum expansion of `discordanceCount`. -/
lemma discordanceCount_eq_sum (θhat : D → Fin K → ℝ) (d : D) (θ : Fin K → ℝ)
    [DecidablePred fun p : Fin K × Fin K ↦
      (θhat d p.1 - θhat d p.2) * (θ p.1 - θ p.2) < 0] :
    (discordanceCount θhat d θ : ℝ) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        if (θhat d p.1 - θhat d p.2) * (θ p.1 - θ p.2) < 0 then (1 : ℝ) else 0 := by
  rw [discordanceCount_def, ← Finset.filter_filter, Finset.card_eq_sum_ones, Finset.sum_filter,
    sum_natCast_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- Ordered mismatch set
`M(\bm R) = \{(i, j) : i < j, (\hat\theta_i - \hat\theta_j)(r_i - r_j) < 0\}`. -/
noncomputable def mismatchSet (θhat : D → Fin K → ℝ) (d : D) (R : Fin K → ℕ) :
    Finset (Fin K × Fin K) :=
  @Finset.filter (Fin K × Fin K)
    (fun p : Fin K × Fin K ↦ p.1 < p.2 ∧ (θhat d p.1 - θhat d p.2) * ((R p.1 : ℝ) - R p.2) < 0)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `mismatchSet`. -/
lemma mismatchSet_def (θhat : D → Fin K → ℝ) (d : D) (R : Fin K → ℕ)
    [DecidablePred fun p : Fin K × Fin K ↦
      p.1 < p.2 ∧ (θhat d p.1 - θhat d p.2) * ((R p.1 : ℝ) - R p.2) < 0] :
    mismatchSet θhat d R =
      Finset.univ.filter fun p : Fin K × Fin K ↦
        p.1 < p.2 ∧ (θhat d p.1 - θhat d p.2) * ((R p.1 : ℝ) - R p.2) < 0 :=
  congrArg (fun inst ↦ @Finset.filter _ _ inst Finset.univ)
    (funext fun _ ↦ Subsingleton.elim _ _)

/-- Membership characterization for `mismatchSet`. -/
@[simp, grind =]
lemma mem_mismatchSet_iff {θhat : D → Fin K → ℝ} {d : D} {R : Fin K → ℕ} {p : Fin K × Fin K} :
    p ∈ mismatchSet θhat d R ↔
      p.1 < p.2 ∧ (θhat d p.1 - θhat d p.2) * ((R p.1 : ℝ) - (R p.2 : ℝ)) < 0 := by
  classical
  simp [mismatchSet_def]

/-- Ordered-pair normalized discordance
`g(\bm R) = (2 K_{\mathrm{pairs}})^{-1}`
`\sum_{i < j} \mathbf{1}\{(\hat\theta_i - \hat\theta_j)(r_i - r_j) < 0\}`.
-/
noncomputable def normalizedDiscordance (θhat : D → Fin K → ℝ) (d : D) (R : Fin K → ℕ) : ℝ :=
  (#(mismatchSet θhat d R) : ℝ) / (2 * (pairCount K : ℝ))

/-- Definitional expansion of `normalizedDiscordance`. -/
lemma normalizedDiscordance_def (θhat : D → Fin K → ℝ) (d : D) (R : Fin K → ℕ) :
    normalizedDiscordance θhat d R =
      (#(mismatchSet θhat d R) : ℝ) / (2 * (pairCount K : ℝ)) := rfl

/-- Direct sum formula matching the paper's display for `normalizedDiscordance`. -/
lemma normalizedDiscordance_eq_sum (θhat : D → Fin K → ℝ) (d : D) (R : Fin K → ℕ)
    [DecidablePred fun p : Fin K × Fin K ↦
      (θhat d p.1 - θhat d p.2) * ((R p.1 : ℝ) - R p.2) < 0] :
    normalizedDiscordance θhat d R =
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2),
        if (θhat d p.1 - θhat d p.2) * ((R p.1 : ℝ) - R p.2) < 0
        then (1 : ℝ) else 0) / (2 * (pairCount K : ℝ)) := by
  rw [normalizedDiscordance_def, mismatchSet_def, ← Finset.filter_filter, Finset.card_eq_sum_ones,
    Finset.sum_filter, sum_natCast_eq]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- `normalizedDiscordance` is always nonnegative. -/
lemma normalizedDiscordance_nonneg (θhat : D → Fin K → ℝ) (d : D) (R : Fin K → ℕ) :
    0 ≤ normalizedDiscordance θhat d R := by
  rw [normalizedDiscordance_def]
  positivity

/-- Every pair `(i, j)` with `i < j` belongs to `mismatchSet` of `rankVector θ` iff
`(θhat d i - θhat d j) * (θ i - θ j) < 0`. -/
lemma mem_mismatchSet_rankVector_iff {θhat : D → Fin K → ℝ} {d : D} {θ : Fin K → ℝ}
    {p : Fin K × Fin K} :
    p ∈ mismatchSet θhat d (rankVector θ) ↔
      p.1 < p.2 ∧ (θhat d p.1 - θhat d p.2) * (θ p.1 - θ p.2) < 0 := by
  rw [mem_mismatchSet_iff, rankVector_apply, rankVector_apply]
  refine and_congr_right fun _ ↦ ?_
  rcases lt_trichotomy (θ p.1) (θ p.2) with h | h | h
  · have hr : (rankValue θ p.1 : ℝ) < (rankValue θ p.2 : ℝ) :=
      Nat.cast_lt.mpr (rankValue_lt_of_lt h)
    have hθ : θ p.1 - θ p.2 < 0 := sub_neg.mpr h
    have hr' : (rankValue θ p.1 : ℝ) - (rankValue θ p.2 : ℝ) < 0 := sub_neg.mpr hr
    constructor <;> intro hmul
    · exact mul_neg_of_pos_of_neg (pos_of_mul_neg_left hmul hr'.le) hθ
    · exact mul_neg_of_pos_of_neg (pos_of_mul_neg_left hmul hθ.le) hr'
  · have hr : rankValue θ p.1 = rankValue θ p.2 := rankValue_eq_of_eq h
    simp [h, hr]
  · have hr : (rankValue θ p.2 : ℝ) < (rankValue θ p.1 : ℝ) :=
      Nat.cast_lt.mpr (rankValue_lt_of_lt h)
    have hθ : 0 < θ p.1 - θ p.2 := sub_pos.mpr h
    have hr' : 0 < (rankValue θ p.1 : ℝ) - (rankValue θ p.2 : ℝ) := sub_pos.mpr hr
    constructor <;> intro hmul
    · exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left hmul hr'.le) hθ
    · exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left hmul hθ.le) hr'

/-- For any score vector `θ`, `discordanceCount θhat d θ` equals twice the cardinality of
`mismatchSet θhat d (rankVector θ)`. -/
lemma discordanceCount_eq_two_mul_card_mismatchSet (θhat : D → Fin K → ℝ) (d : D)
    (θ : Fin K → ℝ) :
    discordanceCount θhat d θ = 2 * #(mismatchSet θhat d (rankVector θ)) := by
  classical
  rw [discordanceCount_def]
  let S := Finset.univ.filter fun p : Fin K × Fin K ↦
    p.1 ≠ p.2 ∧ (θhat d p.1 - θhat d p.2) * (θ p.1 - θ p.2) < 0
  let S₁ := S.filter fun p ↦ p.1 < p.2
  let S₂ := S.filter fun p ↦ p.2 < p.1
  have hpart : S = S₁ ∪ S₂ := by
    ext p
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hmul⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨hne, hmul⟩, h⟩
      · exact Or.inr ⟨⟨hne, hmul⟩, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact h₁.2.asymm h₂.2
  have hS₁ : S₁ = mismatchSet θhat d (rankVector θ) := by
    ext p
    rw [mem_mismatchSet_rankVector_iff]
    simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hm⟩, hl⟩ ↦ ⟨hl, hm⟩, fun ⟨hl, hm⟩ ↦ ⟨⟨hl.ne, hm⟩, hl⟩⟩
  have hS₂ : #S₂ = #S₁ := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨⟨hp.1.1.symm, ?_⟩, hp.2⟩
      have heq : (θhat d p.2 - θhat d p.1) * (θ p.2 - θ p.1) =
          (θhat d p.1 - θhat d p.2) * (θ p.1 - θ p.2) := by ring
      rw [heq]
      exact hp.1.2
    · intro p q _ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      simp only [S₁, S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨(p.2, p.1), ⟨⟨hp.1.1.symm, ?_⟩, hp.2⟩, rfl⟩
      have heq : (θhat d p.2 - θhat d p.1) * (θ p.2 - θ p.1) =
          (θhat d p.1 - θhat d p.2) * (θ p.1 - θ p.2) := by ring
      rw [heq]
      exact hp.1.2
  change #S = 2 * #(mismatchSet θhat d (rankVector θ))
  rw [hpart, Finset.card_union_of_disjoint hdisj, hS₂, hS₁, two_mul]

/-- Exact equivalence between `discordanceCount < c` and `normalizedDiscordance < c / (4 K_pairs)`
when `2 ≤ K`. -/
lemma discordanceCount_lt_iff_normalizedDiscordance_lt {θhat : D → Fin K → ℝ} {d : D}
    {θ : Fin K → ℝ} {c : ℝ} (hK : 2 ≤ K) :
    (discordanceCount θhat d θ : ℝ) < c ↔
      normalizedDiscordance θhat d (rankVector θ) < c / (4 * (pairCount K : ℝ)) := by
  have hpos : (0 : ℝ) < pairCount K := Nat.cast_pos.mpr (pairCount_pos hK)
  rw [discordanceCount_eq_two_mul_card_mismatchSet, normalizedDiscordance_def]
  push_cast
  have h4pos : (0 : ℝ) < 4 * (pairCount K : ℝ) := by positivity
  have h2pos : (0 : ℝ) < 2 * (pairCount K : ℝ) := by positivity
  constructor <;> intro h
  · rw [lt_div_iff₀ h4pos]
    calc (#(mismatchSet θhat d (rankVector θ)) : ℝ) / (2 * (pairCount K : ℝ)) *
          (4 * (pairCount K : ℝ))
        = 2 * (#(mismatchSet θhat d (rankVector θ)) : ℝ) := by field_simp; ring
      _ < c := h
  · have hmul : (#(mismatchSet θhat d (rankVector θ)) : ℝ) / (2 * (pairCount K : ℝ)) *
        (4 * (pairCount K : ℝ)) < c := (lt_div_iff₀ h4pos).mp h
    have hsimp : (#(mismatchSet θhat d (rankVector θ)) : ℝ) / (2 * (pairCount K : ℝ)) *
        (4 * (pairCount K : ℝ)) = 2 * (#(mismatchSet θhat d (rankVector θ)) : ℝ) := by
      field_simp; ring
    linarith

/-- Whenever two score vectors have the same rank vector, their discordance counts coincide. -/
lemma discordanceCount_eq_of_rankVector_eq {θhat : D → Fin K → ℝ} {d : D} {θ θ₀ : Fin K → ℝ}
    (hEq : rankVector θ = rankVector θ₀) :
    discordanceCount θhat d θ = discordanceCount θhat d θ₀ := by
  rw [discordanceCount_eq_two_mul_card_mismatchSet,
    discordanceCount_eq_two_mul_card_mismatchSet, hEq]

/-- Candidate rank set `\mathcal C_{\mathcal V}(d)` generated by Monte Carlo repro copies
`v : Fin V → U` passing the discordance budget `c`. -/
noncomputable def candidateRankSet (H : D → U → Fin K → ℝ) (θhat : D → Fin K → ℝ) (c : ℝ)
    (d : D) (v : Fin V → U) : Finset (Fin K → ℕ) :=
  (@Finset.filter (Fin V) (fun b : Fin V ↦ (discordanceCount θhat d (H d (v b)) : ℝ) < c)
    (Classical.decPred _) Finset.univ).image fun b ↦ rankVector (H d (v b))

/-- Definitional expansion of `candidateRankSet`. -/
lemma candidateRankSet_def (H : D → U → Fin K → ℝ) (θhat : D → Fin K → ℝ) (c : ℝ)
    (d : D) (v : Fin V → U)
    [DecidablePred fun b : Fin V ↦ (discordanceCount θhat d (H d (v b)) : ℝ) < c] :
    candidateRankSet H θhat c d v =
      (Finset.univ.filter fun b : Fin V ↦ (discordanceCount θhat d (H d (v b)) : ℝ) < c).image
        fun b ↦ rankVector (H d (v b)) := by
  refine congrArg (fun (s : Finset (Fin V)) ↦ s.image fun b ↦ rankVector (H d (v b))) ?_
  exact congrArg (fun inst ↦ @Finset.filter _ _ inst (Finset.univ : Finset (Fin V)))
    (funext fun _ ↦ Subsingleton.elim _ _)

/-- Membership characterization for `candidateRankSet`. -/
@[simp, grind =]
lemma mem_candidateRankSet_iff {H : D → U → Fin K → ℝ} {θhat : D → Fin K → ℝ} {c : ℝ}
    {d : D} {v : Fin V → U} {R : Fin K → ℕ} :
    R ∈ candidateRankSet H θhat c d v ↔
      ∃ b : Fin V, rankVector (H d (v b)) = R ∧
        (discordanceCount θhat d (H d (v b)) : ℝ) < c := by
  classical
  simp only [candidateRankSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, rfl, hb⟩
  · rintro ⟨b, rfl, hb⟩
    exact ⟨b, hb, rfl⟩

/-- If `2 ≤ K` and `R ∈ candidateRankSet H θhat c d v`, then `g(R) < c / (4 K_pairs)`. -/
lemma normalizedDiscordance_lt_of_mem_candidateRankSet {H : D → U → Fin K → ℝ}
    {θhat : D → Fin K → ℝ} {c : ℝ} {d : D} {v : Fin V → U} {R : Fin K → ℕ} (hK : 2 ≤ K)
    (hR : R ∈ candidateRankSet H θhat c d v) :
    normalizedDiscordance θhat d R < c / (4 * (pairCount K : ℝ)) := by
  obtain ⟨b, rfl, hdisc⟩ := mem_candidateRankSet_iff.mp hR
  exact (discordanceCount_lt_iff_normalizedDiscordance_lt hK).mp hdisc

/-- Refined rank confidence set `\tilde\Gamma_{\mathcal V_\alpha}^{\mathcal I}(d)` obtained by
intersecting `\Gamma_\alpha^{\mathcal I}(d)` with the `\mathcal I`-projections of the candidate
rank set `\mathcal C_{\mathcal V}(d)`. -/
def refinedRankConfidenceSet (H : D → U → Fin K → ℝ) (S_param : Θ → Fin K → ℝ)
    (T : U → Θ → Τ) (B : Θ → Set Τ) (θhat : D → Fin K → ℝ) (c : ℝ)
    (I : Finset (Fin K)) (d : D) (v : Fin V → U) : Set (I → ℕ) :=
  rankConfidenceSet H S_param T B I d ∩
    {r | ∃ R ∈ candidateRankSet H θhat c d v, rankSubset R I = r}

/-- Definitional expansion of `refinedRankConfidenceSet`. -/
lemma refinedRankConfidenceSet_def (H : D → U → Fin K → ℝ) (S_param : Θ → Fin K → ℝ)
    (T : U → Θ → Τ) (B : Θ → Set Τ) (θhat : D → Fin K → ℝ) (c : ℝ)
    (I : Finset (Fin K)) (d : D) (v : Fin V → U) :
    refinedRankConfidenceSet H S_param T B θhat c I d v =
      rankConfidenceSet H S_param T B I d ∩
        {r | ∃ R ∈ candidateRankSet H θhat c d v, rankSubset R I = r} := rfl

/-- Membership characterization for `refinedRankConfidenceSet`. -/
@[simp, grind =]
lemma mem_refinedRankConfidenceSet_iff {H : D → U → Fin K → ℝ} {S_param : Θ → Fin K → ℝ}
    {T : U → Θ → Τ} {B : Θ → Set Τ} {θhat : D → Fin K → ℝ} {c : ℝ}
    {I : Finset (Fin K)} {d : D} {v : Fin V → U} {r : I → ℕ} :
    r ∈ refinedRankConfidenceSet H S_param T B θhat c I d v ↔
      r ∈ rankConfidenceSet H S_param T B I d ∧
        ∃ R ∈ candidateRankSet H θhat c d v, rankSubset R I = r := Iff.rfl

/-- Fixed-parameter variant of `refinedRankConfidenceSet`. -/
def refinedRankConfidenceSetFixed (H : D → U → Fin K → ℝ) (T : U → Θ → Τ) (B : Θ → Set Τ)
    (θ₀ : Θ) (θhat : D → Fin K → ℝ) (c : ℝ) (I : Finset (Fin K)) (d : D)
    (v : Fin V → U) : Set (I → ℕ) :=
  rankConfidenceSetFixed H T B θ₀ I d ∩
    {r | ∃ R ∈ candidateRankSet H θhat c d v, rankSubset R I = r}

/-- Definitional expansion of `refinedRankConfidenceSetFixed`. -/
lemma refinedRankConfidenceSetFixed_def (H : D → U → Fin K → ℝ) (T : U → Θ → Τ) (B : Θ → Set Τ)
    (θ₀ : Θ) (θhat : D → Fin K → ℝ) (c : ℝ) (I : Finset (Fin K)) (d : D)
    (v : Fin V → U) :
    refinedRankConfidenceSetFixed H T B θ₀ θhat c I d v =
      rankConfidenceSetFixed H T B θ₀ I d ∩
        {r | ∃ R ∈ candidateRankSet H θhat c d v, rankSubset R I = r} := rfl

/-- Membership characterization for `refinedRankConfidenceSetFixed`. -/
@[simp, grind =]
lemma mem_refinedRankConfidenceSetFixed_iff {H : D → U → Fin K → ℝ} {T : U → Θ → Τ}
    {B : Θ → Set Τ} {θ₀ : Θ} {θhat : D → Fin K → ℝ} {c : ℝ}
    {I : Finset (Fin K)} {d : D} {v : Fin V → U} {r : I → ℕ} :
    r ∈ refinedRankConfidenceSetFixed H T B θ₀ θhat c I d v ↔
      r ∈ rankConfidenceSetFixed H T B θ₀ I d ∧
        ∃ R ∈ candidateRankSet H θhat c d v, rankSubset R I = r := Iff.rfl

end DiscordanceAndCandidate

end Papers.arxiv_2512_00316
