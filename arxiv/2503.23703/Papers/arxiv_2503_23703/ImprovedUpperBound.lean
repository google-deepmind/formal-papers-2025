module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Cristhian Garay López,
   "Minimal solutions of tropical linear differential systems", arXiv:2503.23703v1,
   https://arxiv.org/abs/2503.23703. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2503_23703.GeneralBounds
public import Papers.arxiv_2503_23703.PermutationInversionBound

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improved Asymptotic Upper Bound on Minimal Solutions of Tropical Linear Differential Systems

This module formalizes the tropical application in Section 6 of Grigoriev and Garay López,
*Minimal solutions of tropical linear differential systems* (`arXiv:2503.23703v1`), combining the
uniqueness and top-stratum structure from `Papers.arxiv_2503_23703.GeneralBounds` with the
permutation-family inversion bound from `Papers.arxiv_2503_23703.PermutationInversionBound`:

- Construction of the low-index rank permutation family $w_1, \dots, w_n \in
  \mathrm{Sym}(k_1 + \dots + k_n)$ (`sysRankPerm`) associated with the sequence Eq. (18) of
  pairwise distinct values $A_{\alpha, j}(P_l)$ ($\alpha < k_j$) of a regular square system.
- Top-stratum inversion property (Eq. (65)): for every minimal solution $S$ of a regular
  strongly-generic square system with $\sum_j |S_j| = 2n$ (equivalently `(lowFinset k S).card = n`),
  the encoded low-index set `lowFinImage k S` is a family inversion of `sysRankPerm sys hreg`.
- Stratification into top stratum (`(lowFinset k S).card = n`, bounded by
  `familyInvCount (sysRankPerm sys hreg)`) and lower strata (`(lowFinset k S).card < n`, bounded by
  $\sum_{r = 0}^{n - 1} \binom{K}{r}$), plus emptiness of `sysMinSolSet sys` when $K = 0$.
- Explicit non-asymptotic and `Asymptotics.IsBigO` forms of Theorem 6.5:
  for $n \ge 2$ and $K = \sum_j k_j$,
  `#μ(Sol(Σ)) ≤ 2 * K^n / (n * n!) + (2 * n - 1) * K^(n - 1)` (and `= 2 * K^n / (n * n!) +
  O(K^(n - 1))`).
- Remark 6.6 (i)–(ii): the leading-coefficient improvement factor $n / 2$ over Eq. (63),
  eventual strict dominance for $n \ge 3$, and the uniform $n = 3$ specialization
  `#μ(Sol(Σ)) ≤ 3 * m^3 + 45 * m^2 = 3 * m^3 + O(m^2)`.

## Main declarations

* `evalA_lowIdx_injective_of_sysIsRegular`, `sysLowSeq`, `sysRankPerm`, `sysRankPerm_le_iff`,
  `sysRankPerm_lt_iff`: low-index evaluation sequence Eq. (18) and its rank permutations.
* `lowFinImage`, `isFamilyInversion_sysRankPerm_of_card_low_eq`,
  `isFamilyInversion_sysRankPerm_of_sum_card_eq`, `ncard_topStratum_le_familyInvCount`:
  top-stratum inversion theorem (Eq. (65)) and top-stratum count bound.
* `ncard_lowerStrata_le_sum_choose`, `ncard_sysMinSolSet_le_familyInvCount_add_sum_choose`,
  `sysMinSolSet_eq_empty_of_sum_eq_zero`: lower-strata bound, full stratum split, and $K = 0$
  vanishing.
* `ncard_sysMinSolSet_le_improved`, `ncard_sysMinSolSet_two_le_improved`,
  `exists_isBigO_ncard_sysMinSolSet_le`: explicit and `IsBigO` forms of Theorem 6.5.
* `improved_bound_leading_ratio`, `improved_bound_leading_term_ratio`,
  `eventually_improved_bound_lt_choose`, `eventually_improved_bound_lt_leading_bound60`,
  `eventually_improved_bound_lt_sum_choose`, `ncard_sysMinSolSet_three_le_explicit`,
  `exists_isBigO_ncard_sysMinSolSet_three_le`: Remark 6.6 (i)–(ii).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.23703v1`), Section 6 (Theorem 6.5, Eq. (65), and
Remark 6.6 (i)–(ii)).

## Formalization Notes

Theorem 6.5 relies on Lemma 5.3 and therefore requires `SysIsStronglyGeneric` (extending the
pairwise difference condition of Definition 4.3 to alternating paths of length $r \ge 1$) for
$n \ge 3$; for $n = 2$ it coincides with `SysIsGeneric`
(`sysIsStronglyGeneric_iff_sysIsGeneric_two`).
-/

public section

namespace Papers.arxiv_2503_23703

open Equiv
open scoped Asymptotics

/-! ### Low-index rank permutations associated with a regular system -/

section SysRankPerm

/-- Under regularity of `sys`, for each equation `l : Fin n` the low-index evaluation map
`x ↦ evalA (sys l) x.1 x.2.1` on `Σ j : Fin n, Fin (k j)` is injective. -/
theorem evalA_lowIdx_injective_of_sysIsRegular {n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (l : Fin n) :
    Function.Injective (fun x : Σ j : Fin n, Fin (k j) ↦ evalA (sys l) x.1 x.2.1) :=
  (isRegular_iff.mp (sysIsRegular_iff.mp hreg l)).2

/-- The flattened low-index sequence Eq. (18) for equation `l`:
`A_{0, 1, l}, ..., A_{k_1 - 1, 1, l}, ..., A_{0, n, l}, ..., A_{k_n - 1, n, l}`,
indexed by `Fin (∑ j : Fin n, k j)` via `finSigmaFinEquiv`. -/
def sysLowSeq {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) (l : Fin n)
    (i : Fin (∑ j : Fin n, k j)) : ℤ :=
  let x := finSigmaFinEquiv.symm i
  evalA (sys l) x.1 x.2.1

/-- Definitional expansion of `sysLowSeq`. -/
theorem sysLowSeq_def {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) (l : Fin n)
    (i : Fin (∑ j : Fin n, k j)) :
    sysLowSeq sys l i =
      evalA (sys l) (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2.1 := by
  rfl

/-- Evaluating `sysLowSeq sys l` at `finSigmaFinEquiv x` recovers `evalA (sys l) x.1 x.2.1`. -/
@[simp, grind =]
theorem sysLowSeq_finSigmaFinEquiv {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) (l : Fin n)
    (x : Σ j : Fin n, Fin (k j)) :
    sysLowSeq sys l (finSigmaFinEquiv x) = evalA (sys l) x.1 x.2.1 := by
  rw [sysLowSeq_def, Equiv.symm_apply_apply]

/-- Under regularity of `sys`, the flattened sequence `sysLowSeq sys l` has pairwise distinct
entries. -/
theorem sysLowSeq_injective_of_sysIsRegular {n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (l : Fin n) :
    Function.Injective (sysLowSeq sys l) :=
  (evalA_lowIdx_injective_of_sysIsRegular hreg l).comp finSigmaFinEquiv.symm.injective

/-- The family of rank permutations $w_1, \dots, w_n \in \mathrm{Sym}(\sum_j k_j)$ ordering the
pairwise distinct low-index sequence `sysLowSeq sys l` in increasing order for each equation `l`
(proof of Theorem 6.5). -/
noncomputable def sysRankPerm {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k)
    (hreg : SysIsRegular sys) : Fin n → Perm (Fin (∑ j : Fin n, k j)) :=
  fun l ↦ rankPerm (sysLowSeq sys l) (sysLowSeq_injective_of_sysIsRegular hreg l)

/-- Definitional expansion of `sysRankPerm`. -/
theorem sysRankPerm_def {n : ℕ} {k : Fin n → ℕ} (sys : TLDESystem n k) (hreg : SysIsRegular sys)
    (l : Fin n) :
    sysRankPerm sys hreg l =
      rankPerm (sysLowSeq sys l) (sysLowSeq_injective_of_sysIsRegular hreg l) := by
  rfl

/-- `sysRankPerm sys hreg l` preserves and reflects non-strict order comparisons of
`sysLowSeq sys l`. -/
@[simp, grind =]
theorem sysRankPerm_le_iff {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (l : Fin n) (i₁ i₂ : Fin (∑ j : Fin n, k j)) :
    sysRankPerm sys hreg l i₁ ≤ sysRankPerm sys hreg l i₂ ↔
      sysLowSeq sys l i₁ ≤ sysLowSeq sys l i₂ := by
  rw [sysRankPerm_def]
  exact rankPerm_le_iff (sysLowSeq_injective_of_sysIsRegular hreg l)

/-- `sysRankPerm sys hreg l` preserves and reflects strict order comparisons of
`sysLowSeq sys l`. -/
@[simp, grind =]
theorem sysRankPerm_lt_iff {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (l : Fin n) (i₁ i₂ : Fin (∑ j : Fin n, k j)) :
    sysRankPerm sys hreg l i₁ < sysRankPerm sys hreg l i₂ ↔
      sysLowSeq sys l i₁ < sysLowSeq sys l i₂ := by
  rw [sysRankPerm_def]
  exact rankPerm_lt_iff (sysLowSeq_injective_of_sysIsRegular hreg l)

/-- Order-preservation of `sysRankPerm` directly on low-index pairs `x, y : Σ j, Fin (k j)`. -/
theorem sysRankPerm_finSigmaFinEquiv_le_iff {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (l : Fin n) (x y : Σ j : Fin n, Fin (k j)) :
    sysRankPerm sys hreg l (finSigmaFinEquiv x) ≤ sysRankPerm sys hreg l (finSigmaFinEquiv y) ↔
      evalA (sys l) x.1 x.2.1 ≤ evalA (sys l) y.1 y.2.1 := by
  simp

end SysRankPerm

/-! ### Top-stratum inversion property (Eq. (65)) -/

section TopStratum

/-- The image of `lowFinset k S` inside `Fin (∑ j : Fin n, k j)` under `finSigmaFinEquiv`. -/
noncomputable def lowFinImage {n : ℕ} (k : Fin n → ℕ) (S : Fin n → Set ℕ) :
    Finset (Fin (∑ j : Fin n, k j)) :=
  (lowFinset k S).image finSigmaFinEquiv

/-- Definitional expansion of `lowFinImage`. -/
theorem lowFinImage_def {n : ℕ} (k : Fin n → ℕ) (S : Fin n → Set ℕ) :
    lowFinImage k S = (lowFinset k S).image finSigmaFinEquiv := by
  rfl

/-- Membership characterization of `lowFinImage`. -/
@[simp, grind =]
theorem mem_lowFinImage_iff {n : ℕ} {k : Fin n → ℕ} {S : Fin n → Set ℕ}
    {i : Fin (∑ j : Fin n, k j)} :
    i ∈ lowFinImage k S ↔
      (finSigmaFinEquiv.symm i).2.1 ∈ S (finSigmaFinEquiv.symm i).1 := by
  rw [lowFinImage_def, Finset.mem_image]
  refine ⟨?_, fun hi ↦ ⟨finSigmaFinEquiv.symm i, mem_lowFinset_iff.mpr hi, by simp⟩⟩
  rintro ⟨x, hx, rfl⟩
  rw [Equiv.symm_apply_apply]
  exact mem_lowFinset_iff.mp hx

/-- `lowFinImage k S` has the same cardinality as `lowFinset k S`. -/
@[simp, grind =]
theorem card_lowFinImage {n : ℕ} (k : Fin n → ℕ) (S : Fin n → Set ℕ) :
    (lowFinImage k S).card = (lowFinset k S).card := by
  rw [lowFinImage_def, Finset.card_image_of_injective _ finSigmaFinEquiv.injective]

/-- On `sysMinSolSet sys`, the map `S ↦ lowFinImage k S` is injective for a regular
strongly-generic square system. -/
theorem lowFinImage_injOn_sysMinSolSet {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    Set.InjOn (lowFinImage k) (sysMinSolSet sys) := by
  intro S hS S' hS' heq
  have hlow : lowFinset k S = lowFinset k S' := by
    ext x
    have hmem := Finset.ext_iff.mp heq (finSigmaFinEquiv x)
    rw [mem_lowFinImage_iff, mem_lowFinImage_iff, Equiv.symm_apply_apply] at hmem
    simpa [mem_lowFinset_iff] using hmem
  exact minSol_eq_of_lowPart_eq hreg hsg hS hS' (lowFinset_eq_iff_lowPart_eq.mp hlow)

/-- Top-stratum inversion theorem (Eq. (65)): for a regular strongly-generic square system,
every minimal solution `S ∈ sysMinSolSet sys` with `(lowFinset k S).card = n` yields a family
inversion `lowFinImage k S` of `sysRankPerm sys hreg`. -/
theorem isFamilyInversion_sysRankPerm_of_card_low_eq {n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys) (hcard : (lowFinset k S).card = n) :
    IsFamilyInversion (sysRankPerm sys hreg) (lowFinImage k S) := by
  rw [show sysRankPerm sys hreg =
    fun l ↦ rankPerm (sysLowSeq sys l) (sysLowSeq_injective_of_sysIsRegular hreg l) from
      funext (sysRankPerm_def sys hreg),
    isFamilyInversion_rankPerm_iff]
  refine ⟨by rw [card_lowFinImage, hcard, Fintype.card_fin], ?_⟩
  obtain ⟨f, hf⟩ := minSol_forall_eq_activeLow_of_card_low_eq hreg hsg hS hcard
  intro i hi
  have hx : finSigmaFinEquiv.symm i ∈ lowFinset k S :=
    mem_lowFinset_iff.mpr (mem_lowFinImage_iff.mp hi)
  refine ⟨f.symm ⟨finSigmaFinEquiv.symm i, hx⟩, fun i' hi' ↦ ?_⟩
  have hy : finSigmaFinEquiv.symm i' ∈ lowFinset k S :=
    mem_lowFinset_iff.mpr (mem_lowFinImage_iff.mp hi')
  have hmin := (hf (f.symm ⟨finSigmaFinEquiv.symm i, hx⟩)).2.1 (finSigmaFinEquiv.symm i') hy
  rw [Equiv.apply_symm_apply] at hmin
  simpa [sysLowSeq_def] using hmin

/-- Equivalent form of the top-stratum inversion theorem (Eq. (65)) phrased via total solution
cardinality `∑ j, (S j).ncard = 2 * n`. -/
theorem isFamilyInversion_sysRankPerm_of_sum_card_eq {n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    {S : Fin n → Set ℕ} (hS : S ∈ sysMinSolSet sys)
    (hsum : ∑ j : Fin n, (S j).ncard = 2 * n) :
    IsFamilyInversion (sysRankPerm sys hreg) (lowFinImage k S) := by
  have hrel := minSol_sum_card_eq_card_low_add hreg hsg hS
  exact isFamilyInversion_sysRankPerm_of_card_low_eq hreg hsg hS (by omega)

/-- The top stratum `{S ∈ sysMinSolSet sys | (lowFinset k S).card = n}` has cardinality at most
`familyInvCount (sysRankPerm sys hreg)`. -/
theorem ncard_topStratum_le_familyInvCount {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    {S ∈ sysMinSolSet sys | (lowFinset k S).card = n}.ncard ≤
      familyInvCount (sysRankPerm sys hreg) := by
  let A : Set (Fin n → Set ℕ) := {S ∈ sysMinSolSet sys | (lowFinset k S).card = n}
  have hinj : Set.InjOn (lowFinImage k) A :=
    (lowFinImage_injOn_sysMinSolSet hreg hsg).mono fun _ h ↦ h.1
  have hsub : lowFinImage k '' A ⊆ (familyInvFinset (sysRankPerm sys hreg) : Set _) := by
    rintro _ ⟨S, ⟨hS, hcard⟩, rfl⟩
    exact Finset.mem_coe.mpr (mem_familyInvFinset.mpr
      (isFamilyInversion_sysRankPerm_of_card_low_eq hreg hsg hS hcard))
  calc A.ncard = (lowFinImage k '' A).ncard := hinj.ncard_image.symm
    _ ≤ (familyInvFinset (sysRankPerm sys hreg) : Set _).ncard :=
      Set.ncard_le_ncard hsub (familyInvFinset (sysRankPerm sys hreg)).finite_toSet
    _ = familyInvCount (sysRankPerm sys hreg) := by
      rw [Set.ncard_coe_finset, familyInvCount_def]

/-- Equivalent top-stratum bound for `{S ∈ sysMinSolSet sys | ∑ j, (S j).ncard = 2 * n}`. -/
theorem ncard_topStratum_sum_card_le_familyInvCount {n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    {S ∈ sysMinSolSet sys | ∑ j : Fin n, (S j).ncard = 2 * n}.ncard ≤
      familyInvCount (sysRankPerm sys hreg) := by
  have heq : {S ∈ sysMinSolSet sys | ∑ j : Fin n, (S j).ncard = 2 * n} =
      {S ∈ sysMinSolSet sys | (lowFinset k S).card = n} := by
    ext S
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hS, hsum⟩ ↦ ⟨hS, ?_⟩, fun ⟨hS, hcard⟩ ↦ ⟨hS, ?_⟩⟩
    · have hrel := minSol_sum_card_eq_card_low_add hreg hsg hS; omega
    · have hrel := minSol_sum_card_eq_card_low_add hreg hsg hS; omega
  rw [heq]
  exact ncard_topStratum_le_familyInvCount hreg hsg

end TopStratum

/-! ### Lower strata, stratum decomposition, and order-zero vanishing -/

section LowerStrataAndZeroOrder

/-- The lower strata `{S ∈ sysMinSolSet sys | (lowFinset k S).card < n}` have cardinality at most
`∑ r ∈ Finset.range n, (∑ j, k j).choose r`. -/
theorem ncard_lowerStrata_le_sum_choose {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    {S ∈ sysMinSolSet sys | (lowFinset k S).card < n}.ncard ≤
      ∑ r ∈ Finset.range n, (∑ j : Fin n, k j).choose r := by
  let A : Set (Fin n → Set ℕ) := {S ∈ sysMinSolSet sys | (lowFinset k S).card < n}
  let T : Finset (Finset (Σ j : Fin n, Fin (k j))) :=
    (Finset.univ : Finset (Finset (Σ j : Fin n, Fin (k j)))).filter (fun F ↦ F.card < n)
  have hinj : Set.InjOn (lowFinset k) A := fun S hS S' hS' h ↦
    minSol_eq_of_lowPart_eq hreg hsg hS.1 hS'.1 (lowFinset_eq_iff_lowPart_eq.mp h)
  have hsub : lowFinset k '' A ⊆ (T : Set _) := by
    rintro _ ⟨S, ⟨_, hlt⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hT_eq : T = (Finset.range n).biUnion
      (fun r ↦ (Finset.univ : Finset (Σ j : Fin n, Fin (k j))).powersetCard r) := by
    ext F
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨F.card, h, rfl⟩, fun ⟨r, hr, hcard⟩ ↦ by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ)
      (fun r ↦ (Finset.univ : Finset (Σ j : Fin n, Fin (k j))).powersetCard r) := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro F h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hT_card : T.card = ∑ r ∈ Finset.range n, (∑ j : Fin n, k j).choose r := by
    rw [hT_eq, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_sigma]
    simp
  calc A.ncard = (lowFinset k '' A).ncard := hinj.ncard_image.symm
    _ ≤ (T : Set _).ncard := Set.ncard_le_ncard hsub T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ = ∑ r ∈ Finset.range n, (∑ j : Fin n, k j).choose r := hT_card

/-- Exact combinatorial upper bound combining the top-stratum inversion count and lower-strata
binomial sum for any regular strongly-generic square system. -/
theorem ncard_sysMinSolSet_le_familyInvCount_add_sum_choose {n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    (sysMinSolSet sys).ncard ≤
      familyInvCount (sysRankPerm sys hreg) +
        ∑ r ∈ Finset.range n, (∑ j : Fin n, k j).choose r := by
  let A_top : Set (Fin n → Set ℕ) := {S ∈ sysMinSolSet sys | (lowFinset k S).card = n}
  let A_low : Set (Fin n → Set ℕ) := {S ∈ sysMinSolSet sys | (lowFinset k S).card < n}
  have hfin : (sysMinSolSet sys).Finite :=
    isHolonomic_of_sysIsRegular_of_sysIsStronglyGeneric hreg hsg
  have hsub : sysMinSolSet sys ⊆ A_top ∪ A_low := by
    intro S hS
    have hle := minSol_card_low_le hreg hsg hS
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inl ⟨hS, heq⟩
    · exact Or.inr ⟨hS, hlt⟩
  have hfin_top : A_top.Finite := hfin.subset fun _ h ↦ h.1
  have hfin_low : A_low.Finite := hfin.subset fun _ h ↦ h.1
  calc (sysMinSolSet sys).ncard
      ≤ (A_top ∪ A_low).ncard := Set.ncard_le_ncard hsub (hfin_top.union hfin_low)
    _ ≤ A_top.ncard + A_low.ncard := Set.ncard_union_le A_top A_low
    _ ≤ familyInvCount (sysRankPerm sys hreg) +
          ∑ r ∈ Finset.range n, (∑ j : Fin n, k j).choose r :=
      Nat.add_le_add (ncard_topStratum_le_familyInvCount hreg hsg)
        (ncard_lowerStrata_le_sum_choose hreg hsg)

/-- Shifting a set of natural numbers up by `1` increases `tropVal · 0` by `1`. -/
private lemma tropVal_image_succ_zero (A : Set ℕ) :
    tropVal (Nat.succ '' A) 0 = tropVal A 0 + (1 : WithTop ℤ) := by
  by_cases hA : tropVal A 0 = ⊤
  · rw [hA, WithTop.top_add]
    refine le_antisymm le_top (le_tropVal_iff.mpr fun s hs _ ↦ ?_)
    obtain ⟨a, ha, rfl⟩ := hs
    have hle := tropVal_le_of_mem ha (Nat.zero_le a)
    rw [hA] at hle
    exact (WithTop.coe_ne_top (top_le_iff.mp hle)).elim
  · obtain ⟨s, hsA, -, hval, hmin⟩ := exists_mem_tropVal_eq hA
    refine le_antisymm ?_ ?_
    · have hs_im : s + 1 ∈ Nat.succ '' A := ⟨s, hsA, rfl⟩
      have hle := tropVal_le_of_mem hs_im (Nat.zero_le (s + 1))
      rw [hval]
      refine le_trans hle ?_
      rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
      omega
    · refine le_tropVal_iff.mpr fun u hu _ ↦ ?_
      obtain ⟨t, htA, rfl⟩ := hu
      have hst : s ≤ t := hmin t htA (Nat.zero_le t)
      rw [hval, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
      omega

/-- Helper: adding `(1 : WithTop ℤ)` is injective on `WithTop ℤ`. -/
private lemma add_one_injective_withTop :
    Function.Injective (fun z : WithTop ℤ ↦ z + (1 : WithTop ℤ)) := by
  intro a b hab
  dsimp only at hab
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe b =>
      rw [WithTop.top_add, ← WithTop.coe_one, ← WithTop.coe_add] at hab
      exact (WithTop.coe_ne_top hab.symm).elim
  | coe a =>
    cases b with
    | top =>
      rw [WithTop.top_add, ← WithTop.coe_one, ← WithTop.coe_add] at hab
      exact (WithTop.coe_ne_top hab).elim
    | coe b =>
      rw [← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at hab
      exact congrArg WithTop.some (by omega)

/-- When a regular strongly-generic square system has total differential order `∑ j, k j = 0`,
it has no minimal nonzero solutions (`sysMinSolSet sys = ∅`). -/
theorem sysMinSolSet_eq_empty_of_sum_eq_zero {n : ℕ} {k : Fin n → ℕ} {sys : TLDESystem n k}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) (hK : ∑ j : Fin n, k j = 0) :
    sysMinSolSet sys = ∅ := by
  have hk0 : ∀ j : Fin n, k j = 0 := fun j ↦
    Finset.sum_eq_zero_iff.mp hK j (Finset.mem_univ j)
  ext S
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hS
  let shift : (Fin n → Set ℕ) → (Fin n → Set ℕ) := fun T j ↦ Nat.succ '' T j
  let unshift : (Fin n → Set ℕ) → (Fin n → Set ℕ) := fun T j ↦ Nat.succ ⁻¹' T j
  have hterm_shift : ∀ (P : TLDE k) (T : Fin n → Set ℕ) (idx : TermIdx k),
      tldeTerm P (shift T) idx = tldeTerm P T idx + (1 : WithTop ℤ) := by
    intro P T idx
    have hi0 : idx.2.1 = 0 := by
      have hlt : idx.2.1 < k idx.1 + 1 := idx.2.2
      have hk' : k idx.1 = 0 := hk0 idx.1
      omega
    rw [tldeTerm_def, tldeTerm_def, hi0, tropVal_image_succ_zero, add_assoc]
  have heval_shift : ∀ (P : TLDE k) (T : Fin n → Set ℕ),
      tropEval P (shift T) = tropEval P T + (1 : WithTop ℤ) := by
    intro P T
    rw [tropEval_def, tropEval_def]
    refine le_antisymm ?_ ?_
    · rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (TermIdx k)) with hempty | hne
      · simp [hempty]
      · obtain ⟨idx, -, hmin⟩ := Finset.exists_min_image Finset.univ (tldeTerm P T) hne
        have hinf : Finset.univ.inf (tldeTerm P T) = tldeTerm P T idx :=
          le_antisymm (Finset.inf_le (Finset.mem_univ idx))
            (Finset.le_inf fun i _ ↦ hmin i (Finset.mem_univ i))
        rw [hinf, ← hterm_shift P T idx]
        exact Finset.inf_le (Finset.mem_univ idx)
    · refine Finset.le_inf fun idx _ ↦ ?_
      rw [hterm_shift P T idx]
      exact add_le_add_left (Finset.inf_le (Finset.mem_univ idx)) _
  have hisSol_shift : ∀ (P : TLDE k) (T : Fin n → Set ℕ),
      IsSol P (shift T) ↔ IsSol P T := by
    intro P T
    rw [isSol_iff, isSol_iff, heval_shift]
    constructor
    · rintro (htop | ⟨i₁, i₂, h12, h1, h2⟩)
      · left
        have : tropEval P T + (1 : WithTop ℤ) = ⊤ + (1 : WithTop ℤ) := by
          simpa using htop
        exact add_one_injective_withTop this
      · right
        rw [hterm_shift P T i₁] at h1
        rw [hterm_shift P T i₂] at h2
        exact ⟨i₁, i₂, h12, add_one_injective_withTop h1, add_one_injective_withTop h2⟩
    · rintro (htop | ⟨i₁, i₂, h12, h1, h2⟩)
      · exact Or.inl (by rw [htop, WithTop.top_add])
      · refine Or.inr ⟨i₁, i₂, h12, ?_, ?_⟩
        · rw [hterm_shift P T i₁, h1]
        · rw [hterm_shift P T i₂, h2]
  have hisSysSol_shift : ∀ T : Fin n → Set ℕ, IsSysSol sys (shift T) ↔ IsSysSol sys T :=
    fun T ↦ forall_congr' fun l ↦ hisSol_shift (sys l) T
  have hS' : shift S ∈ sysMinSolSet sys := by
    obtain ⟨⟨hsol, hne⟩, hmin⟩ := mem_minNonzero_iff.mp hS
    change shift S ∈ minNonzero (sysSolSet sys)
    rw [mem_minNonzero_iff]
    refine ⟨⟨(hisSysSol_shift S).mpr hsol, ?_⟩, ?_⟩
    · intro hbot
      apply hne
      funext j
      ext a
      simp only [Pi.bot_apply, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
      intro ha
      have ha' : a + 1 ∈ shift S j := ⟨a, ha, rfl⟩
      rw [hbot] at ha'
      exact ha'
    · intro T hTsol hTne hTle
      have hsh : shift (unshift T) = T := by
        funext j
        ext y
        refine ⟨?_, fun hy ↦ ?_⟩
        · rintro ⟨x, hx, rfl⟩; exact hx
        · obtain ⟨x, -, rfl⟩ := hTle j hy
          exact ⟨x, hy, rfl⟩
      have hu_le : unshift T ≤ S := by
        intro j x hx
        obtain ⟨x', hx'S, heq⟩ := hTle j hx
        exact Nat.succ.inj heq ▸ hx'S
      have hu_ne : unshift T ≠ ⊥ := by
        intro hbot
        apply hTne
        rw [← hsh, hbot]
        funext j
        simp [shift]
      have hu_sol : IsSysSol sys (unshift T) := (hisSysSol_shift (unshift T)).mp (hsh.symm ▸ hTsol)
      have hS_le : S ≤ unshift T := hmin (unshift T) hu_sol hu_ne hu_le
      intro j y hy
      obtain ⟨x, hxS, rfl⟩ := hy
      exact hS_le j hxS
  have hlow : lowPart k S = lowPart k (shift S) := by
    ext ⟨j, α⟩
    exact (Nat.not_lt_zero α.1 (hk0 j ▸ α.2)).elim
  have hSeq : S = shift S := minSol_eq_of_lowPart_eq hreg hsg hS hS' hlow
  have hne : S ≠ ⊥ := (mem_minNonzero_iff.mp hS).1.2
  have hex : ∃ j : Fin n, (S j).Nonempty := by
    by_contra hall
    push Not at hall
    exact hne (funext fun j ↦ hall j)
  obtain ⟨j, hj⟩ := hex
  classical
  let m : ℕ := Nat.find hj
  have hm : m ∈ S j := Nat.find_spec hj
  have hm' : m ∈ shift S j := hSeq ▸ hm
  obtain ⟨a, haS, ham⟩ := hm'
  exact Nat.find_min hj (show a < m by omega) haS

/-- Cardinality corollary: when `∑ j, k j = 0`, a regular strongly-generic square system has
`(sysMinSolSet sys).ncard = 0`. -/
theorem ncard_sysMinSolSet_eq_zero_of_sum_eq_zero {n : ℕ} {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys)
    (hK : ∑ j : Fin n, k j = 0) :
    (sysMinSolSet sys).ncard = 0 := by
  rw [sysMinSolSet_eq_empty_of_sum_eq_zero hreg hsg hK, Set.ncard_empty]

/-- Elementary lower-strata binomial bound: for `1 ≤ K`,
`∑ r ∈ Finset.range n, K.choose r ≤ n * K ^ (n - 1)`. -/
theorem sum_choose_range_le_mul_pow {K n : ℕ} (hK : 1 ≤ K) :
    ∑ r ∈ Finset.range n, K.choose r ≤ n * K ^ (n - 1) := by
  calc ∑ r ∈ Finset.range n, K.choose r
      ≤ ∑ _r ∈ Finset.range n, K ^ (n - 1) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_lt : r < n := Finset.mem_range.mp hr
        have hch : K.choose r ≤ K ^ r := by
          have h1 : K.choose r ≤ r.factorial * K.choose r :=
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
          rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
          exact h1.trans (Nat.descFactorial_le_pow K r)
        exact hch.trans (Nat.pow_le_pow_right hK (by omega))
    _ = n * K ^ (n - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end LowerStrataAndZeroOrder

/-! ### Theorem 6.5: explicit and asymptotic forms -/

section ImprovedUpperBound

/-- Explicit non-asymptotic Theorem 6.5: for `2 ≤ n` and any regular
strongly-generic square system `sys : TLDESystem n k` with total order `K = ∑ j, k j`,
`((sysMinSolSet sys).ncard : ℝ) ≤ 2 * K ^ n / (n * n !) + (2 * n - 1) * K ^ (n - 1)`. -/
theorem ncard_sysMinSolSet_le_improved {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    {sys : TLDESystem n k} (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    ((sysMinSolSet sys).ncard : ℝ) ≤
      2 * ((∑ j : Fin n, k j : ℕ) : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) +
        ((2 * n - 1 : ℕ) : ℝ) * ((∑ j : Fin n, k j : ℕ) : ℝ) ^ (n - 1) := by
  set K : ℕ := ∑ j : Fin n, k j
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · rw [ncard_sysMinSolSet_eq_zero_of_sum_eq_zero hreg hsg hK0, Nat.cast_zero]
    positivity
  · have hsplit : ((sysMinSolSet sys).ncard : ℝ) ≤
        (familyInvCount (sysRankPerm sys hreg) : ℝ) +
          ((∑ r ∈ Finset.range n, K.choose r : ℕ) : ℝ) := by
      exact_mod_cast ncard_sysMinSolSet_le_familyInvCount_add_sum_choose hreg hsg
    have htop := familyInvCount_fin_le_explicit hn (sysRankPerm sys hreg)
    have hlow : ((∑ r ∈ Finset.range n, K.choose r : ℕ) : ℝ) ≤ (n : ℝ) * (K : ℝ) ^ (n - 1) := by
      exact_mod_cast sum_choose_range_le_mul_pow (n := n) hKpos
    have hcoef : ((n - 1 : ℕ) : ℝ) + (n : ℝ) = ((2 * n - 1 : ℕ) : ℝ) := by
      have hnat : (n - 1) + n = 2 * n - 1 := by omega
      exact_mod_cast hnat
    linarith [show ((n - 1 : ℕ) : ℝ) * (K : ℝ) ^ (n - 1) + (n : ℝ) * (K : ℝ) ^ (n - 1) =
      ((2 * n - 1 : ℕ) : ℝ) * (K : ℝ) ^ (n - 1) by rw [← add_mul, hcoef]]

/-- Explicit Theorem 6.5 for $n = 2$ under the original `SysIsGeneric`
condition (`sysIsStronglyGeneric_iff_sysIsGeneric_two`). -/
theorem ncard_sysMinSolSet_two_le_improved {k : Fin 2 → ℕ} {sys : TLDESystem 2 k}
    (hreg : SysIsRegular sys) (hgen : SysIsGeneric sys) :
    ((sysMinSolSet sys).ncard : ℝ) ≤
      ((∑ j : Fin 2, k j : ℕ) : ℝ) ^ 2 / 2 + 3 * ((∑ j : Fin 2, k j : ℕ) : ℝ) := by
  have h := ncard_sysMinSolSet_le_improved (by decide : 2 ≤ 2) hreg
    (sysIsStronglyGeneric_iff_sysIsGeneric_two.mpr hgen)
  set K : ℝ := ((∑ j : Fin 2, k j : ℕ) : ℝ)
  have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  have h21 : ((2 * 2 - 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [hfac, h21] at h
  change ((sysMinSolSet sys).ncard : ℝ) ≤ K ^ 2 / 2 + 3 * K
  linarith [show 2 * K ^ 2 / ((2 : ℝ) * 2) + 3 * K ^ (2 - 1) = K ^ 2 / 2 + 3 * K by ring]

/-- Asymptotic `IsBigO` formulation of Theorem 6.5: for every fixed `n ≥ 2`,
there exists `g = O(K ^ (n - 1))` as `K → ∞` such that every regular strongly-generic square system
`sys : TLDESystem n k` has at most `2 * K ^ n / (n * n !) + g K` minimal solutions, where
`K = ∑ j, k j`. -/
theorem exists_isBigO_ncard_sysMinSolSet_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ g : ℕ → ℝ, g =O[Filter.atTop] (fun K : ℕ ↦ (K : ℝ) ^ (n - 1)) ∧
      ∀ (k : Fin n → ℕ) (sys : TLDESystem n k),
        SysIsRegular sys → SysIsStronglyGeneric sys →
        ((sysMinSolSet sys).ncard : ℝ) ≤
          2 * ((∑ j : Fin n, k j : ℕ) : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) +
            g (∑ j : Fin n, k j) := by
  refine ⟨fun K ↦ ((2 * n - 1 : ℕ) : ℝ) * (K : ℝ) ^ (n - 1), ?_,
    fun _ _ hreg hsg ↦ ncard_sysMinSolSet_le_improved hn hreg hsg⟩
  refine Asymptotics.IsBigO.of_bound ((2 * n - 1 : ℕ) : ℝ) (Filter.Eventually.of_forall fun K ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

end ImprovedUpperBound

/-! ### Remark 6.6 (i)–(ii) -/

section Remarks

/-- Remark 6.6 (i): the ratio of the leading coefficient `1 / n !` of Eq. (63) to the leading
coefficient `2 / (n * n !)` of Theorem 6.5 is `n / 2`. -/
theorem improved_bound_leading_ratio {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n.factorial : ℝ)) / (2 / ((n : ℝ) * (n.factorial : ℝ))) = (n : ℝ) / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  field_simp [hn_pos.ne', hf_pos.ne']

/-- Remark 6.6 (i) leading-term ratio for any `n ≥ 1` and `K ≥ 1`:
`(K ^ n / n !) / (2 * K ^ n / (n * n !)) = n / 2`. -/
theorem improved_bound_leading_term_ratio {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) :
    ((K : ℝ) ^ n / (n.factorial : ℝ)) /
        (2 * (K : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ))) = (n : ℝ) / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < (K : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hK) n
  have hf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  field_simp [hn_pos.ne', hK_pos.ne', hf_pos.ne']

/-- Remark 6.6 (i): for `3 ≤ n`, the explicit upper bound of Theorem 6.5 is
strictly smaller than `K.choose n` for all sufficiently large `K`. -/
theorem eventually_improved_bound_lt_choose {n : ℕ} (hn : 3 ≤ n) :
    ∀ᶠ K : ℕ in Filter.atTop,
      2 * (K : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) +
        ((2 * n - 1 : ℕ) : ℝ) * (K : ℝ) ^ (n - 1) < (K.choose n : ℝ) := by
  obtain ⟨C, hC⟩ := (choose_sub_pow_div_factorial_isBigO n).bound
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let M : ℕ := Nat.ceil (((max C 0) + ((2 * n - 1 : ℕ) : ℝ)) * ((n : ℝ) * (n.factorial : ℝ))) + 1
  filter_upwards [hC, Filter.eventually_gt_atTop M] with K hKC hKM
  have hK_pos_nat : 0 < K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) ^ (n - 1) := pow_pos (Nat.cast_pos.mpr hK_pos_nat) _
  have hchoose_ge : (K : ℝ) ^ n / (n.factorial : ℝ) - C * (K : ℝ) ^ (n - 1) ≤ (K.choose n : ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hKC
    have hneg := neg_le_of_abs_le hKC
    linarith
  have hcoef_gap : 1 / ((n : ℝ) * (n.factorial : ℝ)) ≤
      1 / (n.factorial : ℝ) - 2 / ((n : ℝ) * (n.factorial : ℝ)) := by
    have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hid : 1 / (n.factorial : ℝ) - 2 / ((n : ℝ) * (n.factorial : ℝ)) -
        1 / ((n : ℝ) * (n.factorial : ℝ)) =
        ((n : ℝ) - 3) / ((n : ℝ) * (n.factorial : ℝ)) := by
      field_simp [hn_pos.ne', hf_pos.ne']
      ring
    linarith [div_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 3) (mul_pos hn_pos hf_pos).le]
  have hK_big : (C + ((2 * n - 1 : ℕ) : ℝ)) * ((n : ℝ) * (n.factorial : ℝ)) < (K : ℝ) := by
    have h1 : (C + ((2 * n - 1 : ℕ) : ℝ)) * ((n : ℝ) * (n.factorial : ℝ)) ≤
        (max C 0 + ((2 * n - 1 : ℕ) : ℝ)) * ((n : ℝ) * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) (mul_pos hn_pos hf_pos).le
    have h2 : (max C 0 + ((2 * n - 1 : ℕ) : ℝ)) * ((n : ℝ) * (n.factorial : ℝ)) ≤
        (Nat.ceil (((max C 0) + ((2 * n - 1 : ℕ) : ℝ)) * ((n : ℝ) * (n.factorial : ℝ))) : ℝ) :=
      Nat.le_ceil _
    have h3 : (M : ℝ) < (K : ℝ) := Nat.cast_lt.mpr hKM
    have hM_cast : (M : ℝ) =
        (Nat.ceil (((max C 0) + ((2 * n - 1 : ℕ) : ℝ)) * ((n : ℝ) * (n.factorial : ℝ))) : ℝ) +
          1 := by simp [M]
    linarith
  have hstep1 : C + ((2 * n - 1 : ℕ) : ℝ) < (K : ℝ) * (1 / ((n : ℝ) * (n.factorial : ℝ))) := by
    rw [mul_one_div, lt_div_iff₀ (mul_pos hn_pos hf_pos)]
    exact hK_big
  have hstep2 : (C + ((2 * n - 1 : ℕ) : ℝ)) * (K : ℝ) ^ (n - 1) <
      (K : ℝ) * (1 / (n.factorial : ℝ) - 2 / ((n : ℝ) * (n.factorial : ℝ))) *
        (K : ℝ) ^ (n - 1) := by
    have hmid : (K : ℝ) * (1 / ((n : ℝ) * (n.factorial : ℝ))) ≤
        (K : ℝ) * (1 / (n.factorial : ℝ) - 2 / ((n : ℝ) * (n.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left hcoef_gap (Nat.cast_nonneg K)
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hstep1 hmid) hK_pos
  have hK_split : (K : ℝ) ^ n = (K : ℝ) * (K : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hident : (K : ℝ) * (1 / (n.factorial : ℝ) - 2 / ((n : ℝ) * (n.factorial : ℝ))) *
      (K : ℝ) ^ (n - 1) =
      (K : ℝ) ^ n / (n.factorial : ℝ) - 2 * (K : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) := by
    rw [hK_split]; ring
  linarith

/-- Remark 6.6 (i): for `3 ≤ n`, the explicit upper bound of Theorem 6.5 is
eventually strictly smaller than the leading term `K ^ n / n !` of Eq. (63). -/
theorem eventually_improved_bound_lt_leading_bound60 {n : ℕ} (hn : 3 ≤ n) :
    ∀ᶠ K : ℕ in Filter.atTop,
      2 * (K : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) +
        ((2 * n - 1 : ℕ) : ℝ) * (K : ℝ) ^ (n - 1) < (K : ℝ) ^ n / (n.factorial : ℝ) := by
  filter_upwards [eventually_improved_bound_lt_choose hn] with K hK
  have hf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hle : (K.choose n : ℝ) ≤ (K : ℝ) ^ n / (n.factorial : ℝ) := by
    rw [le_div_iff₀ hf_pos]
    have hnat : K.choose n * n.factorial ≤ K ^ n := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow K n
    exact_mod_cast hnat
  exact lt_of_lt_of_le hK hle

/-- Remark 6.6 (i): for `3 ≤ n`, the explicit upper bound of Theorem 6.5 is
eventually strictly smaller than the full binomial bound `∑ r ≤ n, K.choose r` (and hence strictly
smaller than Eq. (63)). -/
theorem eventually_improved_bound_lt_sum_choose {n : ℕ} (hn : 3 ≤ n) :
    ∀ᶠ K : ℕ in Filter.atTop,
      2 * (K : ℝ) ^ n / ((n : ℝ) * (n.factorial : ℝ)) +
        ((2 * n - 1 : ℕ) : ℝ) * (K : ℝ) ^ (n - 1) <
          ((∑ r ∈ Finset.range (n + 1), K.choose r : ℕ) : ℝ) := by
  filter_upwards [eventually_improved_bound_lt_choose hn] with K hK
  have hle : K.choose n ≤ ∑ r ∈ Finset.range (n + 1), K.choose r :=
    Finset.single_le_sum (f := fun r ↦ K.choose r) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  exact lt_of_lt_of_le hK (Nat.cast_le.mpr hle)

/-- Remark 6.6 (ii) (explicit form): for `n = 3` and uniform
order `k = (m, m, m)`, every regular strongly-generic square system has at most
`3 * m ^ 3 + 45 * m ^ 2` minimal solutions. -/
theorem ncard_sysMinSolSet_three_le_explicit {m : ℕ} {sys : TLDESystem 3 (fun _ ↦ m)}
    (hreg : SysIsRegular sys) (hsg : SysIsStronglyGeneric sys) :
    ((sysMinSolSet sys).ncard : ℝ) ≤ 3 * (m : ℝ) ^ 3 + 45 * (m : ℝ) ^ 2 := by
  have h := ncard_sysMinSolSet_le_improved (by decide : 2 ≤ 3) hreg hsg
  have hsum : ∑ _j : Fin 3, m = 3 * m := by simp
  rw [hsum] at h
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [hfac] at h
  push_cast at h
  linarith

/-- Remark 6.6 (ii) (`IsBigO` form): for `n = 3` and uniform
order `k = (m, m, m)`, there exists `g = O(m ^ 2)` as `m → ∞` such that every regular
strongly-generic square system has at most `3 * m ^ 3 + g m` minimal solutions. -/
theorem exists_isBigO_ncard_sysMinSolSet_three_le :
    ∃ g : ℕ → ℝ, g =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 2) ∧
      ∀ (m : ℕ) (sys : TLDESystem 3 (fun _ ↦ m)),
        SysIsRegular sys → SysIsStronglyGeneric sys →
        ((sysMinSolSet sys).ncard : ℝ) ≤ 3 * (m : ℝ) ^ 3 + g m := by
  refine ⟨fun m ↦ 45 * (m : ℝ) ^ 2, ?_,
    fun _ _ hreg hsg ↦ ncard_sysMinSolSet_three_le_explicit hreg hsg⟩
  refine Asymptotics.IsBigO.of_bound 45 (Filter.Eventually.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

end Remarks

end Papers.arxiv_2503_23703
