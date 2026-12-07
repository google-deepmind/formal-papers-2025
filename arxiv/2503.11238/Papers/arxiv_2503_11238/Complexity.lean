module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lakshmanan, "Computational Complexity of
   Finding Subgroups of a Given Order", arXiv:2503.11238 (v2), https://arxiv.org/abs/2503.11238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11238.Algorithm

/-!
# Complexity Analysis of `FindSubgroup` in the Cayley Table Model

This module formalizes Section 4 (lines 250--262, the $O(n^2)$ running-time analysis of Algorithm 1
`FindSubgroup` and the $O(n \log n)$ final Euclidean gcd bound for computing the Section 3.4 cyclic
direct-sum exponents $m_j$) of K. Lakshmanan, *Computational Complexity of Finding Subgroups of a
Given Order* (`arXiv:2503.11238v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All loop-cost accumulators are parameterized over an arbitrary valid non-identity selection rule
`(pick, hpick)` mirroring `findSubgroupWithAux` branch-for-branch, with default specializations
matching `findSubgroup G m`.

## Main declarations

- `orderOf_le_card`: bound $|a| \le |G|$ on the group multiplications needed to generate
  $\langle a \rangle$.
- `findSubgroupStepsWith`, `findSubgroupSteps`, `findSubgroupStepsWith_le_card_sub_one`,
  `findSubgroupSteps_le_card_sub_one`: while-loop iteration counts bounded by $|G| - 1 \le |G|$.
- `cyclicMultiplicationsWith`, `cyclicMultiplications`, `cyclicMultiplicationsWith_le_card_sq`,
  `cyclicMultiplications_le_card_sq`: cyclic subgroup generation multiplications bounded by $|G|^2$.
- `subgroupGenerationWorkWith`, `subgroupGenerationWork`, `subgroupGenerationWorkWith_le_card_sq`,
  `subgroupGenerationWork_le_card_sq`: intermediate subgroup work bounded by $|G|^2$.
- `euclidSteps`, `euclidSteps_le_two_mul_log2_add_one`, `computeExponentsGcdSteps`,
  `computeExponentsGcdSteps_le_of_mulEquiv`, `constructSubgroupGcdSteps`,
  `finalExponentGcdStepsWith`, `finalExponentGcdSteps`: Euclidean gcd step counts for
  `computeExponents`, bounded by
  $\log_2 |G| \cdot (2 \log_2 |G| + 1) \le |G| \cdot (2 \log_2 |G| + 1) \le 2 |G|^2$.
- `totalAlgorithmWorkWith_le_four_mul_card_sq`, `totalAlgorithmWork_le_four_mul_card_sq`,
  `totalAlgorithmWork_le_two_mul_card_sq`: combined $O(n^2)$ running-time bounds.

## Source correspondence

- `recnew.tex` (`arXiv:2503.11238v2`), Section 4, lines 250--262:
  - Element-order bound (lines 252--254): `orderOf_le_card` (with `cayleyTable`,
    `card_cayleyTable_domain` in `Algorithm.lean`).
  - Loop iterations and cyclic generation work (lines 254--256): `findSubgroupStepsWith`,
    `findSubgroupSteps`, `cyclicMultiplicationsWith`, `cyclicMultiplications`, and their bounds.
  - Intermediate generated subgroup work (line 258): `subgroupGenerationWorkWith`,
    `subgroupGenerationWork`, and their $|G|^2$ bounds.
  - Final exponent Euclidean gcd work (lines 260--261): `euclidSteps`,
    `computeExponentsGcdSteps`, `constructSubgroupGcdSteps`, `finalExponentGcdStepsWith`,
    `finalExponentGcdSteps`, and their logarithmic and quadratic bounds.
  - Overall $O(n^2)$ running-time bound (line 262): `totalAlgorithmWorkWith_le_four_mul_card_sq`,
    `totalAlgorithmWork_le_four_mul_card_sq`, `totalAlgorithmWork_le_two_mul_card_sq`.
-/

public section

namespace Papers.arxiv_2503_11238

/-! ### 1. Cyclic Subgroup Order Bound -/

/-- Generating the cyclic subgroup $\langle a \rangle$ of any element $a$ in a finite group $G$
requires at most $|a| \le |G|$ group multiplications. -/
theorem orderOf_le_card {G : Type*} [Group G] [Finite G] (a : G) :
    orderOf a ≤ Nat.card G :=
  Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard a)

/-! ### 2. Loop Cost Accumulators for `FindSubgroup` -/

section LoopCostAux

variable {G : Type*} [CommGroup G]

/-- Generic cost accumulator mirroring `findSubgroupWithAux` branch-for-branch under an arbitrary
non-identity selection rule `(pick, hpick)`. -/
private noncomputable def findSubgroupCostWithAux
    (earlyCost : G → ℕ) (hitCost : G → Finset G → ℕ)
    (branchCost : G → Finset G → ℕ) (skipCost : G → ℕ) (endCost : Finset G → ℕ)
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) : ℕ := by
  classical
  exact if hU : ∃ a ∈ U, a ≠ 1 then
    let a := pick U hU
    let r := orderOf a
    if m ∣ r then
      earlyCost a
    else if 1 < Nat.gcd r m then
      let S' := insert a S
      let H' := Subgroup.closure (S' : Set G)
      if m ∣ Nat.card H' then
        hitCost a S'
      else
        have hcard_lt : (removeCyclic U a).card < U.card :=
          card_removeCyclic_lt (hpick U hU).1
        branchCost a S' +
          findSubgroupCostWithAux earlyCost hitCost branchCost skipCost endCost
            pick hpick m (removeCyclic U a) S'
    else
      have hcard_lt : (removeCyclic U a).card < U.card :=
        card_removeCyclic_lt (hpick U hU).1
      skipCost a +
        findSubgroupCostWithAux earlyCost hitCost branchCost skipCost endCost
          pick hpick m (removeCyclic U a) S
  else
    endCost S
termination_by U.card

/-- Number of while-loop iterations executed by `findSubgroupWithAux pick hpick m U S`. -/
noncomputable def findSubgroupStepsWithAux
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) : ℕ :=
  findSubgroupCostWithAux (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
    pick hpick m U S

/-- Number of while-loop iterations executed by `findSubgroupAux m U S`. -/
noncomputable def findSubgroupStepsAux (m : ℕ) (U S : Finset G) : ℕ :=
  findSubgroupStepsWithAux chooseNonOne chooseNonOne_spec m U S

/-- Total number of group multiplications spent computing cyclic subgroups $C = \langle a \rangle$
across all iterations of `findSubgroupWithAux pick hpick m U S`. -/
noncomputable def cyclicMultiplicationsWithAux
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) : ℕ :=
  findSubgroupCostWithAux orderOf (fun a _ ↦ orderOf a) (fun a _ ↦ orderOf a) orderOf
    (fun _ ↦ 0) pick hpick m U S

/-- Total number of group multiplications spent computing cyclic subgroups $C = \langle a \rangle$
across all iterations of `findSubgroupAux m U S`. -/
noncomputable def cyclicMultiplicationsAux (m : ℕ) (U S : Finset G) : ℕ :=
  cyclicMultiplicationsWithAux chooseNonOne chooseNonOne_spec m U S

/-- Cumulative order of intermediate generated subgroups $H' = \langle a_1, \dots, a_i \rangle$
constructed across all iterations of `findSubgroupWithAux pick hpick m U S`. -/
noncomputable def subgroupGenerationWorkWithAux
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) : ℕ :=
  findSubgroupCostWithAux (fun _ ↦ 0)
    (fun _ S' ↦ Nat.card (Subgroup.closure (S' : Set G)))
    (fun _ S' ↦ Nat.card (Subgroup.closure (S' : Set G)))
    (fun _ ↦ 0) (fun _ ↦ 0) pick hpick m U S

/-- Cumulative order of intermediate generated subgroups $H' = \langle a_1, \dots, a_i \rangle$
constructed across all iterations of `findSubgroupAux m U S`. -/
noncomputable def subgroupGenerationWorkAux (m : ℕ) (U S : Finset G) : ℕ :=
  subgroupGenerationWorkWithAux chooseNonOne chooseNonOne_spec m U S

private lemma findSubgroupCostWithAux_le_linear
    (earlyCost : G → ℕ) (hitCost : G → Finset G → ℕ)
    (branchCost : G → Finset G → ℕ) (skipCost : G → ℕ) (endCost : Finset G → ℕ) (B C : ℕ)
    (hearly : ∀ a, earlyCost a ≤ B + C)
    (hhit : ∀ a S', hitCost a S' ≤ B + C)
    (hbranch : ∀ a S', branchCost a S' ≤ B)
    (hskip : ∀ a, skipCost a ≤ B)
    (hend : ∀ S, endCost S ≤ C)
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) :
    findSubgroupCostWithAux earlyCost hitCost branchCost skipCost endCost pick hpick m U S ≤
      findSubgroupStepsWithAux pick hpick m U S * B + C := by
  classical
  rw [findSubgroupStepsWithAux]
  generalize hn : U.card = n
  induction n using Nat.strong_induction_on generalizing U S with
  | ind n ih =>
    rw [findSubgroupCostWithAux, findSubgroupCostWithAux]
    by_cases hU : ∃ a ∈ U, a ≠ 1
    · simp only [hU, ↓reduceDIte]
      let a := pick U hU
      have hlt_U : (removeCyclic U a).card < n := by
        rw [← hn]
        exact card_removeCyclic_lt (hpick U hU).1
      by_cases hmr : m ∣ orderOf (pick U hU)
      · simp only [hmr, ↓reduceIte, one_mul]
        exact hearly _
      · simp only [hmr, ↓reduceIte]
        by_cases hgcd : 1 < (orderOf (pick U hU)).gcd m
        · simp only [hgcd, ↓reduceIte]
          by_cases hmH' :
              m ∣ Nat.card
                (Subgroup.closure ((insert (pick U hU) S : Finset G) : Set G))
          · simp only [hmH', ↓reduceIte, one_mul]
            exact hhit _ _
          · simp only [hmH', ↓reduceIte, add_mul, one_mul]
            have hrec := ih _ hlt_U (removeCyclic U a) (insert a S) rfl
            have hb := hbranch a (insert a S)
            dsimp only [a] at hrec hb
            omega
        · simp only [hgcd, ↓reduceIte, add_mul, one_mul]
          have hrec := ih _ hlt_U (removeCyclic U a) S rfl
          have hs := hskip a
          dsimp only [a] at hrec hs
          omega
    · simp only [hU, ↓reduceDIte, zero_mul, zero_add]
      exact hend S

private noncomputable def eraseOne (U : Finset G) : Finset G := by
  classical
  exact U.erase 1

private lemma findSubgroupStepsWithAux_le_card_eraseOne
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) :
    findSubgroupStepsWithAux pick hpick m U S ≤ (eraseOne U).card := by
  classical
  change findSubgroupCostWithAux (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
      pick hpick m U S ≤ (U.erase 1).card
  generalize hn : U.card = n
  induction n using Nat.strong_induction_on generalizing U S with
  | ind n ih =>
    rw [findSubgroupCostWithAux]
    by_cases hU : ∃ a ∈ U, a ≠ 1
    · simp only [hU, ↓reduceDIte]
      let a := pick U hU
      have ha_erase : a ∈ U.erase 1 := Finset.mem_erase.mpr ⟨(hpick U hU).2, (hpick U hU).1⟩
      have hpos : 1 ≤ (U.erase 1).card := Finset.card_pos.mpr ⟨a, ha_erase⟩
      have hlt_U : (removeCyclic U a).card < n := by
        rw [← hn]
        exact card_removeCyclic_lt (hpick U hU).1
      have hlt_erase : ((removeCyclic U a).erase 1).card < (U.erase 1).card := by
        refine Finset.card_lt_card ⟨?_, fun hsub ↦ ?_⟩
        · intro x hx
          rw [Finset.mem_erase, mem_removeCyclic_iff] at hx
          exact Finset.mem_erase.mpr ⟨hx.1, hx.2.1⟩
        · exact not_mem_removeCyclic_self U a (Finset.mem_erase.mp (hsub ha_erase)).2
      by_cases hmr : m ∣ orderOf (pick U hU)
      · simp only [hmr, ↓reduceIte]
        exact hpos
      · simp only [hmr, ↓reduceIte]
        by_cases hgcd : 1 < (orderOf (pick U hU)).gcd m
        · simp only [hgcd, ↓reduceIte]
          by_cases hmH' :
              m ∣ Nat.card
                (Subgroup.closure ((insert (pick U hU) S : Finset G) : Set G))
          · simp only [hmH', ↓reduceIte]
            exact hpos
          · simp only [hmH', ↓reduceIte]
            have hrec := ih _ hlt_U (removeCyclic U a) (insert a S) rfl
            dsimp only [a] at hrec hlt_erase
            omega
        · simp only [hgcd, ↓reduceIte]
          have hrec := ih _ hlt_U (removeCyclic U a) S rfl
          dsimp only [a] at hrec hlt_erase
          omega
    · simp only [hU, ↓reduceDIte, zero_le]

/-- At each iteration of `findSubgroupWithAux`, at least one non-identity element is permanently
removed from $U$, so the remaining iteration count is at most $|U|$. -/
theorem findSubgroupStepsWithAux_le_card
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) :
    findSubgroupStepsWithAux pick hpick m U S ≤ U.card := by
  classical
  exact (findSubgroupStepsWithAux_le_card_eraseOne pick hpick m U S).trans Finset.card_erase_le

/-- At each iteration of `findSubgroupAux`, the remaining iteration count is at most $|U|$. -/
theorem findSubgroupStepsAux_le_card (m : ℕ) (U S : Finset G) :
    findSubgroupStepsAux m U S ≤ U.card :=
  findSubgroupStepsWithAux_le_card chooseNonOne chooseNonOne_spec m U S

end LoopCostAux

/-! ### 3. Top-Level Loop Cost Accumulators and $O(n^2)$ Loop Bounds -/

/-- Total number of while-loop iterations executed by `findSubgroupWith pick hpick m`. -/
noncomputable def findSubgroupStepsWith {G : Type*} [CommGroup G] [Finite G]
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) : ℕ :=
  let _ := Fintype.ofFinite G
  findSubgroupStepsWithAux pick hpick m Finset.univ ∅

/-- Total number of while-loop iterations executed by `findSubgroup G m`. -/
noncomputable def findSubgroupSteps (G : Type*) [CommGroup G] [Finite G] (m : ℕ) : ℕ :=
  findSubgroupStepsWith (G := G) chooseNonOne chooseNonOne_spec m

/-- Total number of group multiplications spent computing cyclic subgroups $\langle a \rangle$
across all iterations of `findSubgroupWith pick hpick m`. -/
noncomputable def cyclicMultiplicationsWith {G : Type*} [CommGroup G] [Finite G]
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) : ℕ :=
  let _ := Fintype.ofFinite G
  cyclicMultiplicationsWithAux pick hpick m Finset.univ ∅

/-- Total number of group multiplications spent computing cyclic subgroups $\langle a \rangle$
across all iterations of `findSubgroup G m`. -/
noncomputable def cyclicMultiplications (G : Type*) [CommGroup G] [Finite G] (m : ℕ) : ℕ :=
  cyclicMultiplicationsWith (G := G) chooseNonOne chooseNonOne_spec m

/-- Total work spent constructing intermediate generated subgroups
$\langle a_1, \dots, a_i \rangle$ across all iterations of `findSubgroupWith pick hpick m`. -/
noncomputable def subgroupGenerationWorkWith {G : Type*} [CommGroup G] [Finite G]
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) : ℕ :=
  let _ := Fintype.ofFinite G
  subgroupGenerationWorkWithAux pick hpick m Finset.univ ∅

/-- Total work spent constructing intermediate generated subgroups
$\langle a_1, \dots, a_i \rangle$ across all iterations of `findSubgroup G m`. -/
noncomputable def subgroupGenerationWork (G : Type*) [CommGroup G] [Finite G] (m : ℕ) : ℕ :=
  subgroupGenerationWorkWith (G := G) chooseNonOne chooseNonOne_spec m

section LoopBounds

variable {G : Type*} [CommGroup G] [Finite G]

/-- Under any valid selection rule, `findSubgroupWith pick hpick m` executes at most $|G| - 1$
while-loop iterations. -/
theorem findSubgroupStepsWith_le_card_sub_one
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) :
    findSubgroupStepsWith pick hpick m ≤ Nat.card G - 1 := by
  classical
  let _ := Fintype.ofFinite G
  have hle := findSubgroupStepsWithAux_le_card_eraseOne pick hpick m Finset.univ ∅
  change findSubgroupStepsWith pick hpick m ≤ ((Finset.univ : Finset G).erase 1).card at hle
  rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hle
  exact hle

/-- `findSubgroup G m` executes at most $|G| - 1$ while-loop iterations. -/
theorem findSubgroupSteps_le_card_sub_one (m : ℕ) :
    findSubgroupSteps G m ≤ Nat.card G - 1 :=
  findSubgroupStepsWith_le_card_sub_one chooseNonOne chooseNonOne_spec m

/-- Under any valid selection rule, `findSubgroupWith pick hpick m` executes at most $|G|$
while-loop iterations. -/
theorem findSubgroupStepsWith_le_card
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) :
    findSubgroupStepsWith pick hpick m ≤ Nat.card G :=
  (findSubgroupStepsWith_le_card_sub_one pick hpick m).trans (Nat.sub_le (Nat.card G) 1)

/-- `findSubgroup G m` executes at most $|G|$ while-loop iterations. -/
theorem findSubgroupSteps_le_card (m : ℕ) :
    findSubgroupSteps G m ≤ Nat.card G :=
  (findSubgroupSteps_le_card_sub_one m).trans (Nat.sub_le (Nat.card G) 1)

/-- At every state $(U, S)$, `cyclicMultiplicationsWithAux` is bounded by the remaining step count
times $|G|$. -/
theorem cyclicMultiplicationsWithAux_le_steps_mul_card
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) :
    cyclicMultiplicationsWithAux pick hpick m U S ≤
      findSubgroupStepsWithAux pick hpick m U S * Nat.card G := by
  rw [cyclicMultiplicationsWithAux]
  simpa using findSubgroupCostWithAux_le_linear orderOf (fun a _ ↦ orderOf a)
    (fun a _ ↦ orderOf a) orderOf (fun _ ↦ 0) (Nat.card G) 0
    orderOf_le_card (fun a _ ↦ orderOf_le_card a) (fun a _ ↦ orderOf_le_card a)
    orderOf_le_card (fun _ ↦ le_rfl) pick hpick m U S

/-- At every state $(U, S)$, `cyclicMultiplicationsAux` is bounded by the remaining step count
times $|G|$. -/
theorem cyclicMultiplicationsAux_le_steps_mul_card (m : ℕ) (U S : Finset G) :
    cyclicMultiplicationsAux m U S ≤ findSubgroupStepsAux m U S * Nat.card G :=
  cyclicMultiplicationsWithAux_le_steps_mul_card chooseNonOne chooseNonOne_spec m U S

/-- Under any valid selection rule, the total number of group multiplications spent computing
cyclic subgroups $\langle a \rangle$ across `findSubgroupWith pick hpick m` is at most $|G|^2$. -/
theorem cyclicMultiplicationsWith_le_card_sq
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) :
    cyclicMultiplicationsWith pick hpick m ≤ (Nat.card G) ^ 2 := by
  let _ := Fintype.ofFinite G
  calc
    cyclicMultiplicationsWith pick hpick m
      ≤ findSubgroupStepsWith pick hpick m * Nat.card G :=
        cyclicMultiplicationsWithAux_le_steps_mul_card pick hpick m Finset.univ ∅
    _ ≤ Nat.card G * Nat.card G :=
        Nat.mul_le_mul_right (Nat.card G) (findSubgroupStepsWith_le_card pick hpick m)
    _ = (Nat.card G) ^ 2 := (sq (Nat.card G)).symm

/-- The total number of group multiplications spent computing cyclic subgroups $\langle a \rangle$
across `findSubgroup G m` is at most $|G|^2$. -/
theorem cyclicMultiplications_le_card_sq (m : ℕ) :
    cyclicMultiplications G m ≤ (Nat.card G) ^ 2 :=
  cyclicMultiplicationsWith_le_card_sq chooseNonOne chooseNonOne_spec m

/-- At every state $(U, S)$, `subgroupGenerationWorkWithAux` is bounded by the remaining step count
times $|G|$. -/
theorem subgroupGenerationWorkWithAux_le_steps_mul_card
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) :
    subgroupGenerationWorkWithAux pick hpick m U S ≤
      findSubgroupStepsWithAux pick hpick m U S * Nat.card G := by
  rw [subgroupGenerationWorkWithAux]
  simpa using findSubgroupCostWithAux_le_linear (fun _ ↦ 0)
    (fun _ S' ↦ Nat.card (Subgroup.closure (S' : Set G)))
    (fun _ S' ↦ Nat.card (Subgroup.closure (S' : Set G)))
    (fun _ ↦ 0) (fun _ ↦ 0) (Nat.card G) 0
    (fun _ ↦ Nat.zero_le _)
    (fun _ _ ↦ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _))
    (fun _ _ ↦ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _))
    (fun _ ↦ Nat.zero_le _) (fun _ ↦ le_rfl) pick hpick m U S

/-- At every state $(U, S)$, `subgroupGenerationWorkAux` is bounded by the remaining step count
times $|G|$. -/
theorem subgroupGenerationWorkAux_le_steps_mul_card (m : ℕ) (U S : Finset G) :
    subgroupGenerationWorkAux m U S ≤ findSubgroupStepsAux m U S * Nat.card G :=
  subgroupGenerationWorkWithAux_le_steps_mul_card chooseNonOne chooseNonOne_spec m U S

/-- Under any valid selection rule, the total work spent constructing intermediate generated
subgroups $\langle a_1, \dots, a_i \rangle$ across `findSubgroupWith pick hpick m` is at most
$|G|^2$. -/
theorem subgroupGenerationWorkWith_le_card_sq
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) :
    subgroupGenerationWorkWith pick hpick m ≤ (Nat.card G) ^ 2 := by
  let _ := Fintype.ofFinite G
  calc
    subgroupGenerationWorkWith pick hpick m
      ≤ findSubgroupStepsWith pick hpick m * Nat.card G :=
        subgroupGenerationWorkWithAux_le_steps_mul_card pick hpick m Finset.univ ∅
    _ ≤ Nat.card G * Nat.card G :=
        Nat.mul_le_mul_right (Nat.card G) (findSubgroupStepsWith_le_card pick hpick m)
    _ = (Nat.card G) ^ 2 := (sq (Nat.card G)).symm

/-- The total work spent constructing intermediate generated subgroups
$\langle a_1, \dots, a_i \rangle$ across `findSubgroup G m` is at most $|G|^2$. -/
theorem subgroupGenerationWork_le_card_sq (m : ℕ) :
    subgroupGenerationWork G m ≤ (Nat.card G) ^ 2 :=
  subgroupGenerationWorkWith_le_card_sq chooseNonOne chooseNonOne_spec m

end LoopBounds

/-! ### 4. Euclidean GCD Step Count for Final Exponent Construction -/

section EuclideanGcdAnalysis

/-- Exact number of division-remainder iterations performed by the Euclidean algorithm to compute
$\gcd(a, b)$. -/
def euclidSteps : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, b + 1 => 1 + euclidSteps (b + 1) (a % (b + 1))
termination_by _ b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b)

/-- Evaluating `euclidSteps` when the second argument is `0`. -/
@[simp]
theorem euclidSteps_zero (a : ℕ) : euclidSteps a 0 = 0 := by
  rw [euclidSteps]

/-- Evaluating `euclidSteps` on a positive second argument `b + 1`. -/
@[simp]
theorem euclidSteps_succ (a b : ℕ) :
    euclidSteps a (b + 1) = 1 + euclidSteps (b + 1) (a % (b + 1)) := by
  rw [euclidSteps]

/-- Unfolding `euclidSteps a b` for any positive $b > 0$. -/
theorem euclidSteps_of_pos (a : ℕ) {b : ℕ} (hb : 0 < b) :
    euclidSteps a b = 1 + euclidSteps b (a % b) := by
  cases b with
  | zero => exact absurd hb (lt_irrefl 0)
  | succ b => exact euclidSteps_succ a b

/-- Every two consecutive Euclidean steps reduce the second argument by at least a factor of $2$,
yielding the logarithmic upper bound $\mathrm{euclidSteps}(a, b) \le 2 \log_2 b + 1$. -/
theorem euclidSteps_le_two_mul_log2_add_one (a b : ℕ) :
    euclidSteps a b ≤ 2 * Nat.log 2 b + 1 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rcases lt_trichotomy b 1 with hb0 | rfl | hb2
    · have hb : b = 0 := by omega
      subst hb
      simp
    · simp [Nat.mod_one]
    · rw [euclidSteps_of_pos a (by omega)]
      set r := a % b
      have hr_lt : r < b := Nat.mod_lt a (by omega)
      by_cases hr0 : r = 0
      · rw [hr0, euclidSteps_zero]
        omega
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        rw [euclidSteps_of_pos b hr_pos]
        set r' := b % r
        have h2r'_lt : 2 * r' < b := by
          by_cases h2r : 2 * r ≤ b
          · have hr'_lt : r' < r := Nat.mod_lt b hr_pos
            omega
          · have hmod : r' = b - r := by
              change b % r = b - r
              rw [Nat.mod_eq_sub_mod (le_of_lt hr_lt), Nat.mod_eq_of_lt (by omega)]
            omega
        have hr'_le_half : r' ≤ b / 2 := by omega
        have hr'_lt : r' < b := by omega
        have hlog_b : Nat.log 2 b = Nat.log 2 (b / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by decide) (by omega)
        have hlog_mono : Nat.log 2 r' ≤ Nat.log 2 (b / 2) :=
          Nat.log_mono_right hr'_le_half
        have hrec := ih r' hr'_lt r
        omega

/-- Total number of Euclidean gcd division steps executed by the greedy exponent computation
`computeExponents k m` across all cyclic factors $k_0, \dots, k_{r-1}$. -/
def computeExponentsGcdSteps : {r : ℕ} → (Fin r → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, k, m =>
    euclidSteps m (k 0) +
      computeExponentsGcdSteps (fun j ↦ k j.succ) (m / Nat.gcd (k 0) m)

/-- Evaluation of `computeExponentsGcdSteps` on zero cyclic factors. -/
@[simp]
theorem computeExponentsGcdSteps_zero (k : Fin 0 → ℕ) (m : ℕ) :
    computeExponentsGcdSteps k m = 0 := (rfl)

/-- Recursive evaluation of `computeExponentsGcdSteps` on $r + 1$ cyclic factors. -/
@[simp]
theorem computeExponentsGcdSteps_succ {r : ℕ} (k : Fin (r + 1) → ℕ) (m : ℕ) :
    computeExponentsGcdSteps k m =
      euclidSteps m (k 0) +
        computeExponentsGcdSteps (fun j ↦ k j.succ) (m / Nat.gcd (k 0) m) := (rfl)

/-- Summing the per-factor Euclidean gcd step bound across all $r$ cyclic factors bounds
`computeExponentsGcdSteps k m` by $\sum_{j=0}^{r-1} (2 \log_2 k_j + 1)$. -/
theorem computeExponentsGcdSteps_le_sum :
    ∀ {r : ℕ} (k : Fin r → ℕ) (m : ℕ),
      computeExponentsGcdSteps k m ≤ ∑ j : Fin r, (2 * Nat.log 2 (k j) + 1)
  | 0, _, _ => by simp
  | _ + 1, k, m => by
    rw [computeExponentsGcdSteps_succ, Fin.sum_univ_succ]
    exact add_le_add (euclidSteps_le_two_mul_log2_add_one m (k 0))
      (computeExponentsGcdSteps_le_sum (fun j ↦ k j.succ) _)

private lemma card_mul_two_log2_add_one_le (G : Type*) [Finite G] [Nonempty G] :
    Nat.card G * (2 * Nat.log 2 (Nat.card G) + 1) ≤ 2 * (Nat.card G) ^ 2 := by
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have hlog_lt : Nat.log 2 (Nat.card G) < Nat.card G := Nat.log_lt_self 2 hG_pos.ne'
  have hlin : 2 * Nat.log 2 (Nat.card G) + 1 ≤ 2 * Nat.card G := by omega
  calc
    Nat.card G * (2 * Nat.log 2 (Nat.card G) + 1)
      ≤ Nat.card G * (2 * Nat.card G) := Nat.mul_le_mul_left _ hlin
    _ = 2 * (Nat.card G) ^ 2 := by ring

/-- For any cyclic-factor decomposition $e : (\prod_{j=1}^r \mathbb{Z}_{k_j}) \simeq^* A$ of a
subgroup $A \le G$ with nontrivial factors $k_j \ge 2$, the total Euclidean gcd step count of
`computeExponents k m` is at most
$\log_2 |G| \cdot (2 \log_2 |G| + 1) \le |G| \cdot (2 \log_2 |G| + 1) \le 2 |G|^2$. -/
theorem computeExponentsGcdSteps_le_of_mulEquiv {G : Type*} [CommGroup G] [Finite G]
    {A : Subgroup G} {r : ℕ} {k : Fin r → ℕ}
    (hk : ∀ j, 2 ≤ k j)
    (e : (∀ j : Fin r, Multiplicative (ZMod (k j))) ≃* A) (m : ℕ) :
    computeExponentsGcdSteps k m ≤ Nat.log 2 (Nat.card G) * (2 * Nat.log 2 (Nat.card G) + 1) ∧
      computeExponentsGcdSteps k m ≤ Nat.card G * (2 * Nat.log 2 (Nat.card G) + 1) ∧
      Nat.card G * (2 * Nat.log 2 (Nat.card G) + 1) ≤ 2 * (Nat.card G) ^ 2 := by
  have hcardA : Nat.card A = ∏ j : Fin r, k j := natCard_eq_prod_of_mulEquiv_pi_zmod e
  have hA_le_G : Nat.card A ≤ Nat.card G :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card A)
  have h2r_le_G : 2 ^ r ≤ Nat.card G := by
    have h2r : 2 ^ r ≤ ∏ j : Fin r, k j := by
      simpa using (Finset.prod_le_prod (s := Finset.univ) fun j _ ↦ hk j)
    exact h2r.trans (hcardA ▸ hA_le_G)
  have hr_le_log : r ≤ Nat.log 2 (Nat.card G) :=
    Nat.le_log_of_pow_le (by decide) h2r_le_G
  have hlog_lt : Nat.log 2 (Nat.card G) < Nat.card G :=
    Nat.log_lt_self 2 (Nat.card_pos (α := G)).ne'
  have hkj_le_G : ∀ j : Fin r, k j ≤ Nat.card G := by
    intro j
    have hdvd : k j ∣ ∏ i : Fin r, k i := Finset.dvd_prod_of_mem k (Finset.mem_univ j)
    have hposA : 0 < ∏ i : Fin r, k i := Finset.prod_pos fun i _ ↦ by have := hk i; omega
    exact (Nat.le_of_dvd hposA hdvd).trans (hcardA ▸ hA_le_G)
  have h1 : computeExponentsGcdSteps k m ≤
      Nat.log 2 (Nat.card G) * (2 * Nat.log 2 (Nat.card G) + 1) := by
    calc
      computeExponentsGcdSteps k m
        ≤ ∑ j : Fin r, (2 * Nat.log 2 (k j) + 1) := computeExponentsGcdSteps_le_sum k m
      _ ≤ ∑ _ : Fin r, (2 * Nat.log 2 (Nat.card G) + 1) :=
          Finset.sum_le_sum fun j _ ↦
            Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.log_mono_right (hkj_le_G j))) 1
      _ = r * (2 * Nat.log 2 (Nat.card G) + 1) := by simp
      _ ≤ Nat.log 2 (Nat.card G) * (2 * Nat.log 2 (Nat.card G) + 1) :=
          Nat.mul_le_mul_right _ hr_le_log
  exact ⟨h1, h1.trans (Nat.mul_le_mul_right _ (le_of_lt hlog_lt)),
    card_mul_two_log2_add_one_le G⟩

/-- Number of Euclidean gcd steps executed by `constructSubgroupLe A m` on the canonical
invariant-factor decomposition `CommGroup.invariantFactors A` of a subgroup $A \le G$. -/
noncomputable def constructSubgroupGcdSteps {G : Type*} [CommGroup G] [Finite G]
    (A : Subgroup G) (m : ℕ) : ℕ :=
  computeExponentsGcdSteps
    (fun j : Fin (CommGroup.invariantFactors A).length ↦ (CommGroup.invariantFactors A)[j]) m

/-- For any subgroup $A \le G$ of a finite abelian group $G$, the Euclidean gcd step count of
`constructSubgroupLe A m` is at most $|G| \cdot (2 \log_2 |G| + 1)$. -/
theorem constructSubgroupGcdSteps_le_card_mul_log2 {G : Type*} [CommGroup G] [Finite G]
    (A : Subgroup G) (m : ℕ) :
    constructSubgroupGcdSteps A m ≤ Nat.card G * (2 * Nat.log 2 (Nat.card G) + 1) := by
  let d := CommGroup.invariantFactors A
  let k : Fin d.length → ℕ := fun j ↦ d[j]
  have hk_ge : ∀ j : Fin d.length, 2 ≤ k j := fun j ↦
    (CommGroup.isInvariantFactorChain_invariantFactors A).one_lt (List.getElem_mem j.2)
  obtain ⟨e₀⟩ := CommGroup.nonempty_mulEquiv_invariantFactors A
  exact (computeExponentsGcdSteps_le_of_mulEquiv hk_ge e₀.symm m).2.1

/-- For any subgroup $A \le G$ of a finite abelian group $G$, the Euclidean gcd step count of
`constructSubgroupLe A m` is at most $2 |G|^2$. -/
theorem constructSubgroupGcdSteps_le_two_mul_card_sq {G : Type*} [CommGroup G] [Finite G]
    (A : Subgroup G) (m : ℕ) :
    constructSubgroupGcdSteps A m ≤ 2 * (Nat.card G) ^ 2 :=
  (constructSubgroupGcdSteps_le_card_mul_log2 A m).trans (card_mul_two_log2_add_one_le G)

end EuclideanGcdAnalysis

/-! ### 5. Final Exponent GCD Cost Along `FindSubgroup` and Unified $O(n^2)$ Bounds -/

/-- Exact Euclidean gcd step count of the final `constructSubgroupLe` call executed by
`findSubgroupWithAux pick hpick m U S`: `0` on early cyclic exit ($m \mid |a|$), and
`constructSubgroupGcdSteps H' m` on early subgroup exit or post-loop termination. -/
noncomputable def finalExponentGcdStepsWithAux {G : Type*} [CommGroup G] [Finite G]
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) : ℕ :=
  findSubgroupCostWithAux (fun _ ↦ 0)
    (fun _ S' ↦ constructSubgroupGcdSteps (Subgroup.closure (S' : Set G)) m)
    (fun _ _ ↦ 0) (fun _ ↦ 0)
    (fun S ↦ constructSubgroupGcdSteps (Subgroup.closure (S : Set G)) m)
    pick hpick m U S

/-- Exact Euclidean gcd step count of the final `constructSubgroupLe` call executed by
`findSubgroupAux m U S`. -/
noncomputable def finalExponentGcdStepsAux {G : Type*} [CommGroup G] [Finite G]
    (m : ℕ) (U S : Finset G) : ℕ :=
  finalExponentGcdStepsWithAux chooseNonOne chooseNonOne_spec m U S

/-- Exact Euclidean gcd step count of the final `constructSubgroupLe` call executed by
`findSubgroupWith pick hpick m`. -/
noncomputable def finalExponentGcdStepsWith {G : Type*} [CommGroup G] [Finite G]
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) : ℕ :=
  let _ := Fintype.ofFinite G
  finalExponentGcdStepsWithAux pick hpick m Finset.univ ∅

/-- Exact Euclidean gcd step count of the final `constructSubgroupLe` call executed by
`findSubgroup G m`. -/
noncomputable def finalExponentGcdSteps (G : Type*) [CommGroup G] [Finite G] (m : ℕ) : ℕ :=
  finalExponentGcdStepsWith (G := G) chooseNonOne chooseNonOne_spec m

section FinalGcdAndTotalBounds

variable {G : Type*} [CommGroup G] [Finite G]

/-- Under any valid selection rule, the final exponent gcd step count executed by
`findSubgroupWith pick hpick m` is at most $|G| \cdot (2 \log_2 |G| + 1)$. -/
theorem finalExponentGcdStepsWith_le_card_mul_log2
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) :
    finalExponentGcdStepsWith pick hpick m ≤ Nat.card G * (2 * Nat.log 2 (Nat.card G) + 1) := by
  rw [finalExponentGcdStepsWith, finalExponentGcdStepsWithAux]
  have h := findSubgroupCostWithAux_le_linear (G := G) (fun _ ↦ 0)
    (fun _ S' ↦ constructSubgroupGcdSteps (Subgroup.closure (S' : Set G)) m)
    (fun _ _ ↦ 0) (fun _ ↦ 0)
    (fun S ↦ constructSubgroupGcdSteps (Subgroup.closure (S : Set G)) m)
    0 (Nat.card G * (2 * Nat.log 2 (Nat.card G) + 1))
    (fun _ ↦ Nat.zero_le _)
    (fun _ S' ↦ by
      simpa using constructSubgroupGcdSteps_le_card_mul_log2 (Subgroup.closure (S' : Set G)) m)
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun S ↦ constructSubgroupGcdSteps_le_card_mul_log2 (Subgroup.closure (S : Set G)) m)
    pick hpick m (@Finset.univ G (Fintype.ofFinite G)) ∅
  simpa using h

/-- The final exponent gcd step count executed by `findSubgroup G m` is at most
$|G| \cdot (2 \log_2 |G| + 1)$. -/
theorem finalExponentGcdSteps_le_card_mul_log2 (m : ℕ) :
    finalExponentGcdSteps G m ≤ Nat.card G * (2 * Nat.log 2 (Nat.card G) + 1) :=
  finalExponentGcdStepsWith_le_card_mul_log2 chooseNonOne chooseNonOne_spec m

/-- Under any valid selection rule, the final exponent gcd step count executed by
`findSubgroupWith pick hpick m` is at most $2 |G|^2$. -/
theorem finalExponentGcdStepsWith_le_two_mul_card_sq
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) :
    finalExponentGcdStepsWith pick hpick m ≤ 2 * (Nat.card G) ^ 2 :=
  (finalExponentGcdStepsWith_le_card_mul_log2 pick hpick m).trans (card_mul_two_log2_add_one_le G)

/-- The final exponent gcd step count executed by `findSubgroup G m` is at most $2 |G|^2$. -/
theorem finalExponentGcdSteps_le_two_mul_card_sq (m : ℕ) :
    finalExponentGcdSteps G m ≤ 2 * (Nat.card G) ^ 2 :=
  finalExponentGcdStepsWith_le_two_mul_card_sq chooseNonOne chooseNonOne_spec m

/-- Under any valid selection rule, the combined work of cyclic subgroup generation and
intermediate generated subgroup computation in `findSubgroupWith pick hpick m` is at most
$2 |G|^2$. -/
theorem totalAlgorithmWorkWith_le_two_mul_card_sq
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) :
    cyclicMultiplicationsWith pick hpick m + subgroupGenerationWorkWith pick hpick m ≤
      2 * (Nat.card G) ^ 2 := by
  have h1 := cyclicMultiplicationsWith_le_card_sq pick hpick m
  have h2 := subgroupGenerationWorkWith_le_card_sq pick hpick m
  omega

/-- The combined work of cyclic subgroup generation and intermediate generated subgroup
computation in `findSubgroup G m` is at most $2 |G|^2$. -/
theorem totalAlgorithmWork_le_two_mul_card_sq (m : ℕ) :
    cyclicMultiplications G m + subgroupGenerationWork G m ≤ 2 * (Nat.card G) ^ 2 :=
  totalAlgorithmWorkWith_le_two_mul_card_sq chooseNonOne chooseNonOne_spec m

/-- Under any valid selection rule, the total work of `findSubgroupWith pick hpick m` across cyclic
subgroup generation, intermediate generated subgroup construction, and final Euclidean gcd
exponent computation is at most $4 |G|^2$. -/
theorem totalAlgorithmWorkWith_le_four_mul_card_sq
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) :
    cyclicMultiplicationsWith pick hpick m + subgroupGenerationWorkWith pick hpick m +
        finalExponentGcdStepsWith pick hpick m ≤
      4 * (Nat.card G) ^ 2 := by
  have h1 := cyclicMultiplicationsWith_le_card_sq pick hpick m
  have h2 := subgroupGenerationWorkWith_le_card_sq pick hpick m
  have h3 := finalExponentGcdStepsWith_le_two_mul_card_sq pick hpick m
  omega

/-- The total work of `findSubgroup G m` across cyclic subgroup generation, intermediate generated
subgroup construction, and final Euclidean gcd exponent computation is at most $4 |G|^2$. -/
theorem totalAlgorithmWork_le_four_mul_card_sq (m : ℕ) :
    cyclicMultiplications G m + subgroupGenerationWork G m + finalExponentGcdSteps G m ≤
      4 * (Nat.card G) ^ 2 :=
  totalAlgorithmWorkWith_le_four_mul_card_sq chooseNonOne chooseNonOne_spec m

end FinalGcdAndTotalBounds

end Papers.arxiv_2503_11238

end
