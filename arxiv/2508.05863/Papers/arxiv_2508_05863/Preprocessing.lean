module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Filipe Cabral, Xu Andy Sun,
   "Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction
   Heuristics", arXiv:2508.05863, https://arxiv.org/abs/2508.05863v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2508_05863.Model
public import Papers.arxiv_2508_05863.Properties

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Terminal Dominance Preprocessing and Dual Reductions (Proposition 4.1)

Formalizes Section 4.1.1 (Definition 4.1 and
Proposition 4.1, Eq. `(4)`, `main_revision_arxiv.tex:374-395, 954-958`) of Legault, Cabral, and Sun
(`arXiv:2508.05863v3`) under standard Lean axioms. Section 4.1.2 (fleet-size lower bounds and
convex-hull valid inequalities, Eqs. `(5)` and `(6)`) is formalized in `FleetSizeBounds.lean`.

The formal dual-reduction theorems `BFEPInstance.prop_bound_dominated_terminals` and
`BFEPInstance.bfepOptimalValue_eq_with_dominatedTerminalBounds` state explicitly the six
regularity and cost-invariance conditions under which Proposition 4.1 holds: positive integer
throughput sharing (`hRho`), zero initial terminal chargers (`hInitZero`), terminal-invariant
nonnegative marginal charger investment costs (`hInvestEq`, `hInvestNonneg`), terminal-invariant
marginal fixed maintenance costs (`hMaintEq`), and route-constant on-route operating costs
(`hOnRouteCost`). These hypotheses and five necessity counterexamples showing each condition is
required are formalized alongside `PreprocessingCounterexamples.lean`.

## Main declarations

- `BFEPInstance.IsDominatedTerminal`, `BFEPInstance.isStrictOrder_isDominatedTerminal`,
  `BFEPInstance.dominatedTerminals`.
- `BFEPInstance.peakTerminalRouteDemand`, `BFEPInstance.dominatedChargerBound`,
  `BFEPInstance.ImposesDominatedTerminalBounds`, `BFEPInstance.prop_bound_dominated_terminals`,
  `BFEPInstance.bfepOptimalValue_eq_with_dominatedTerminalBounds`.

## Source correspondence

- `main_revision_arxiv.tex:374-395, 954-958`: Definition 4.1, Proposition 4.1, Eq. `(4)`, and its
  proof.
-/

public section

namespace Papers.arxiv_2508_05863

/-! ### Private Combinatorial and Linear-Algebra Helpers -/

section Helpers

private lemma sum_update_nat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) (a : α)
    (v : ℕ) : (∑ x ∈ s, if x = a then v else f x) + (if a ∈ s then f a else 0) =
      (∑ x ∈ s, f x) + (if a ∈ s then v else 0) := by
  by_cases hm : a ∈ s
  · simp only [hm, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ f hm]
    have hc : ∑ x ∈ s.erase a, (if x = a then v else f x) = ∑ x ∈ s.erase a, f x :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]
    simp only [↓reduceIte, hc]; omega
  · simp only [hm, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun x hx ↦ by
      have hne : x ≠ a := fun h ↦ hm (h ▸ hx); simp [hne]

private lemma sum_sdiff_add_inter_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    (∑ x ∈ s \ t, f x) + (∑ x ∈ s ∩ t, f x) = ∑ x ∈ s, f x := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]

private lemma exists_sub_sum_eq {α : Type*} (s : Finset α) (f : α → ℕ) {k : ℕ}
    (hk : k ≤ ∑ a ∈ s, f a) :
    ∃ g : α → ℕ, (∀ a, g a ≤ f a) ∧ (∀ a ∉ s, g a = 0) ∧ ∑ a ∈ s, g a = k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at hk
    exact ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, by simp [hk]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hk
    obtain ⟨g', hle, hout, hsum⟩ := ih (k := k - min (f a) k) (by omega)
    refine ⟨fun x ↦ if x = a then min (f a) k else g' x, fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · dsimp only; split_ifs with hx <;> [exact hx ▸ min_le_left _ _; exact hle x]
    · have hne : x ≠ a := fun h ↦ hx (h ▸ Finset.mem_insert_self a s)
      simp [hne, hout x fun h ↦ hx (Finset.mem_insert_of_mem h)]
    · rw [Finset.sum_insert ha]; simp only [↓reduceIte]
      have hc : ∑ x ∈ s, (if x = a then min (f a) k else g' x) = ∑ x ∈ s, g' x :=
        Finset.sum_congr rfl fun x hx ↦ by have hne : x ≠ a := fun h ↦ ha (h ▸ hx); simp [hne]
      rw [hc, hsum]; omega

private lemma exists_bipartite_assignment {R J : Type*} [Fintype R] [DecidableEq J]
    (adj : R → Finset J) (req : R → ℕ) (cap : J → ℕ)
    (hHall : ∀ S : Finset R, ∑ r ∈ S, req r ≤ ∑ j ∈ S.biUnion adj, cap j) :
    ∃ w : R → J → ℕ, (∀ r j, j ∉ adj r → w r j = 0) ∧ (∀ r, ∑ j ∈ adj r, w r j = req r) ∧
      (∀ j, ∑ r ∈ Finset.univ.filter (fun r ↦ j ∈ adj r), w r j ≤ cap j) := by
  classical
  suffices h : ∀ M : ℕ, ∀ req : R → ℕ, ∀ cap : J → ℕ, ∑ r : R, req r = M →
      (∀ S : Finset R, ∑ r ∈ S, req r ≤ ∑ j ∈ S.biUnion adj, cap j) →
      ∃ w : R → J → ℕ, (∀ r j, j ∉ adj r → w r j = 0) ∧ (∀ r, ∑ j ∈ adj r, w r j = req r) ∧
        (∀ j, ∑ r ∈ Finset.univ.filter (fun r ↦ j ∈ adj r), w r j ≤ cap j) from
    h (∑ r : R, req r) req cap rfl hHall
  intro M; induction M using Nat.strongRecOn with
  | ind M ih =>
    intro req cap hM hHall
    by_cases hzero : ∀ r : R, req r = 0
    · exact ⟨fun _ _ ↦ 0, fun _ _ _ ↦ rfl, fun r ↦ by simp [hzero r], fun _ ↦ by simp⟩
    · push Not at hzero; obtain ⟨r₀, hr₀⟩ := hzero
      have hTight : ∀ A B : Finset R, ∑ r ∈ A, req r = ∑ k ∈ A.biUnion adj, cap k →
          ∑ r ∈ B, req r = ∑ k ∈ B.biUnion adj, cap k →
          ∑ r ∈ A ∪ B, req r = ∑ k ∈ (A ∪ B).biUnion adj, cap k := fun A B hA hB ↦ by
        have hsub : (A ∩ B).biUnion adj ⊆ A.biUnion adj ∩ B.biUnion adj := fun k hk ↦ by
          rcases Finset.mem_biUnion.mp hk with ⟨r, hr, hkr⟩
          rcases Finset.mem_inter.mp hr with ⟨h1, h2⟩
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨r, h1, hkr⟩, Finset.mem_biUnion.mpr ⟨r, h2, hkr⟩⟩
        have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := req)
        have h2 := Finset.sum_union_inter (s₁ := A.biUnion adj) (s₂ := B.biUnion adj) (f := cap)
        have h3 := Finset.sum_le_sum_of_subset (f := cap) hsub
        have h4 := hHall (A ∪ B); have h5 := hHall (A ∩ B)
        rw [Finset.union_biUnion] at h4 ⊢; omega
      let J₀ : Finset J := (adj r₀).filter fun j ↦ 0 < cap j
      have hexj : ∃ j₀ ∈ J₀, ∀ S : Finset R,
          ∑ r ∈ S, (if r = r₀ then req r₀ - 1 else req r) ≤
            ∑ k ∈ S.biUnion adj, (if k = j₀ then cap j₀ - 1 else cap k) := by
        by_contra hno; push Not at hno
        have hWit : ∀ j ∈ J₀, ∃ S : Finset R,
            r₀ ∉ S ∧ j ∈ S.biUnion adj ∧ ∑ r ∈ S, req r = ∑ k ∈ S.biUnion adj, cap k := by
          intro j hj; obtain ⟨S, hS⟩ := hno j hj
          have h1 := sum_update_nat S req r₀ (req r₀ - 1)
          have h2 := sum_update_nat (S.biUnion adj) cap j (cap j - 1)
          have hHS := hHall S; have hjc := (Finset.mem_filter.mp hj).2
          by_cases hrS : r₀ ∈ S
          · have hjS := Finset.mem_biUnion.mpr ⟨r₀, hrS, (Finset.mem_filter.mp hj).1⟩
            simp only [hrS, hjS, ↓reduceIte] at h1 h2; omega
          · by_cases hjS : j ∈ S.biUnion adj <;>
              (simp only [hrS, hjS, ↓reduceIte] at h1 h2; try omega)
            exact ⟨S, hrS, hjS, by omega⟩
        choose Sfun hSfun using hWit
        have hsub : ∀ U : Finset J, U ⊆ J₀ → ∃ T : Finset R, r₀ ∉ T ∧ U ⊆ T.biUnion adj ∧
            ∑ r ∈ T, req r = ∑ k ∈ T.biUnion adj, cap k := fun U ↦ by
          induction U using Finset.induction_on with
          | empty => exact fun _ ↦ ⟨∅, Finset.notMem_empty _, Finset.empty_subset _, by simp⟩
          | @insert j U _ ihU =>
            intro hU; have hjJ := hU (Finset.mem_insert_self j U)
            obtain ⟨T, hrT, hUT, htT⟩ := ihU ((Finset.subset_insert j U).trans hU)
            obtain ⟨hrS, hjS, htS⟩ := hSfun j hjJ
            refine ⟨T ∪ Sfun j hjJ, fun h ↦ (Finset.mem_union.mp h).elim hrT hrS, fun k hk ↦ ?_,
              hTight T _ htT htS⟩
            rw [Finset.union_biUnion]
            exact (Finset.mem_insert.mp hk).elim (fun h ↦ Finset.mem_union_right _ (h ▸ hjS))
              (fun h ↦ Finset.mem_union_left _ (hUT h))
        obtain ⟨T, hrT, hJ₀T, htT⟩ := hsub J₀ (Finset.Subset.refl _)
        have hViol := hHall (insert r₀ T)
        rw [Finset.sum_insert hrT, htT, Finset.biUnion_insert] at hViol
        have hs := sum_sdiff_add_inter_nat (adj r₀ ∪ T.biUnion adj) (T.biUnion adj) cap
        have hsd : ∑ k ∈ (adj r₀ ∪ T.biUnion adj) \ T.biUnion adj, cap k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rcases Finset.mem_sdiff.mp hk with ⟨h1, h2⟩; by_contra hne
            exact h2 (hJ₀T (Finset.mem_filter.mpr
              ⟨(Finset.mem_union.mp h1).resolve_right h2, Nat.pos_of_ne_zero hne⟩))
        rw [Finset.inter_eq_right.mpr Finset.subset_union_right, hsd, zero_add] at hs; omega
      obtain ⟨j₀, hj₀J₀, hHall'⟩ := hexj
      have hj₀adj := (Finset.mem_filter.mp hj₀J₀).1; have hj₀cap := (Finset.mem_filter.mp hj₀J₀).2
      let req' (r : R) : ℕ := if r = r₀ then req r₀ - 1 else req r
      let cap' (k : J) : ℕ := if k = j₀ then cap j₀ - 1 else cap k
      have hM' : ∑ r : R, req' r = M - 1 := by
        have h1 := sum_update_nat Finset.univ req r₀ (req r₀ - 1)
        simp only [Finset.mem_univ, ↓reduceIte, hM] at h1; dsimp only [req']; omega
      have hMpos : 0 < M := by
        rw [← hM, ← Finset.add_sum_erase _ req (Finset.mem_univ r₀)]; omega
      obtain ⟨w', hw'out, hw'req, hw'cap⟩ := ih (M - 1) (by omega) req' cap' hM' hHall'
      refine ⟨fun r j ↦ if r = r₀ ∧ j = j₀ then w' r j + 1 else w' r j, ?_, ?_, ?_⟩
      · intro r j hj; dsimp only; split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; exact absurd hj₀adj hj
        · exact hw'out r j hj
      · intro r; by_cases hr : r = r₀
        · subst hr
          have hc : ∑ j ∈ adj r, (if r = r ∧ j = j₀ then w' r j + 1 else w' r j) =
              ∑ j ∈ adj r, (if j = j₀ then w' r j₀ + 1 else w' r j) :=
            Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
          have h1 := sum_update_nat (adj r) (w' r) j₀ (w' r j₀ + 1)
          have h2 := hw'req r; simp only [req', hj₀adj, ↓reduceIte] at h1 h2; rw [hc]; omega
        · rw [show ∑ j ∈ adj r, (if r = r₀ ∧ j = j₀ then w' r j + 1 else w' r j) =
              ∑ j ∈ adj r, w' r j from Finset.sum_congr rfl fun j _ ↦ by simp [hr],
            hw'req r]; simp [req', hr]
      · intro j; by_cases hj : j = j₀
        · subst hj
          have hm : r₀ ∈ Finset.univ.filter (fun r ↦ j ∈ adj r) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀adj⟩
          have hc : ∑ r ∈ Finset.univ.filter (fun r ↦ j ∈ adj r),
              (if r = r₀ ∧ j = j then w' r j + 1 else w' r j) =
              ∑ r ∈ Finset.univ.filter (fun r ↦ j ∈ adj r),
                (if r = r₀ then w' r₀ j + 1 else w' r j) :=
            Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp_all
          have h1 := sum_update_nat (Finset.univ.filter fun r ↦ j ∈ adj r) (fun r ↦ w' r j) r₀
            (w' r₀ j + 1)
          have h2 := hw'cap j; simp only [cap', hm, ↓reduceIte] at h1 h2; rw [hc]; omega
        · rw [show ∑ r ∈ Finset.univ.filter (fun r ↦ j ∈ adj r),
              (if r = r₀ ∧ j = j₀ then w' r j + 1 else w' r j) =
              ∑ r ∈ Finset.univ.filter (fun r ↦ j ∈ adj r), w' r j from
            Finset.sum_congr rfl fun r _ ↦ by simp [hj]]
          simpa [cap', hj] using hw'cap j

private lemma linearMap_sub_eq_sum_termCharger {R B I J K : Type*} [Fintype J] [DecidableEq R]
    [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (L : (StrategicIdx R B I J K → ℝ) →ₗ[ℝ] ℝ) {u v : StrategicIdx R B I J K → ℝ}
    (hother : ∀ idx, (∀ j : J, idx ≠ .inr (.inl j)) → u idx = v idx) :
    L u - L v = ∑ j : J, (u (.inr (.inl j)) - v (.inr (.inl j))) *
      L (Pi.single (.inr (.inl j)) 1) := by
  have hdiff : u - v = ∑ j : J, (u (.inr (.inl j)) - v (.inr (.inl j))) •
      Pi.single (M := fun _ : StrategicIdx R B I J K ↦ ℝ) (.inr (.inl j)) (1 : ℝ) := by
    ext idx; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rcases idx with ⟨i, k⟩ | j | ⟨r, b⟩ | r | r
    · simp [hother (.inl (i, k)) fun _ ↦ by simp]
    · rw [Finset.sum_eq_single j (fun _ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
    · simp [hother (.inr (.inr (.inl (r, b)))) fun _ ↦ by simp]
    · simp [hother (.inr (.inr (.inr (.inl r)))) fun _ ↦ by simp]
    · simp [hother (.inr (.inr (.inr (.inr r)))) fun _ ↦ by simp]
  rw [← map_sub, hdiff, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

private lemma linearMap_sub_termCharger_pair {R B I J K : Type*} [Finite J] [DecidableEq R]
    [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (L : (StrategicIdx R B I J K → ℝ) →ₗ[ℝ] ℝ)
    (hEq : ∀ j₁ j₂ : J, L (Pi.single (.inr (.inl j₁)) 1) = L (Pi.single (.inr (.inl j₂)) 1))
    {u v : StrategicIdx R B I J K → ℝ} {j ja : J} (hne : j ≠ ja) (c : ℝ)
    (hother : ∀ idx, (∀ k : J, idx ≠ .inr (.inl k)) → u idx = v idx)
    (hterm : ∀ k : J, u (.inr (.inl k)) - v (.inr (.inl k)) =
      if k = ja then c else if k = j then -c else 0) : L u = L v := by
  have := Fintype.ofFinite J
  have h := linearMap_sub_eq_sum_termCharger L hother
  have hc : ∑ k : J, (u (.inr (.inl k)) - v (.inr (.inl k))) *
      L (Pi.single (.inr (.inl k)) 1) =
      ∑ k : J, (if k = ja then c * L (Pi.single (.inr (.inl ja)) 1)
        else if k = j then (-c) * L (Pi.single (.inr (.inl ja)) 1) else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hterm k, hEq k ja]; split_ifs <;> ring
  rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ ja),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)] at h
  have hr : ∑ k ∈ (Finset.univ.erase ja).erase j,
      (if k = ja then c * L (Pi.single (.inr (.inl ja)) 1)
        else if k = j then (-c) * L (Pi.single (.inr (.inl ja)) 1) else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
  simp only [↓reduceIte, hne, hr] at h; linarith

end Helpers

namespace BFEPInstance

/-! ### Terminal Dominance & Proposition 4.1 (`main_revision_arxiv.tex:374-395, 954-958`) -/

section TerminalBoundsDefs

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable (inst : BFEPInstance R B I J K)

/-- Peak combined service demand `\max_{p', t} \sum_{r \in \mathcal{R}(j)} d_r^{p't}` across
routes connected to terminal `j` (`main_revision_arxiv.tex:390`). -/
def peakTerminalRouteDemand (j : J) : ℕ :=
  have := inst.neZero_numIntervals
  Finset.univ.sup fun pt : Fin inst.numPeriods × ZMod inst.numIntervals ↦
    ∑ r ∈ inst.routesOf j, inst.demand pt.1 r pt.2

lemma peakTerminalRouteDemand_def (j : J) :
    inst.peakTerminalRouteDemand j =
      let _ := inst.neZero_numIntervals
      Finset.univ.sup fun pt : Fin inst.numPeriods × ZMod inst.numIntervals ↦
        ∑ r ∈ inst.routesOf j, inst.demand pt.1 r pt.2 := (rfl)

lemma sum_demand_le_peakTerminalRouteDemand (j : J) (p : Fin inst.numPeriods)
    (t : ZMod inst.numIntervals) :
    ∑ r ∈ inst.routesOf j, inst.demand p r t ≤ inst.peakTerminalRouteDemand j := by
  have := inst.neZero_numIntervals; rw [peakTerminalRouteDemand_def]
  exact Finset.le_sup (f := fun pt : Fin inst.numPeriods × ZMod inst.numIntervals ↦
    ∑ r ∈ inst.routesOf j, inst.demand pt.1 r pt.2) (Finset.mem_univ (p, t))

/-- Upper bound `\max\{0, \lceil \max_{p', t} \sum_{r \in \mathcal{R}(j)} d_r^{p't} / \rho \rceil
- \widetilde{\chi}_j^{\mathrm{UB}}\}` (eq. `(4)`, `main_revision_arxiv.tex:390`). -/
noncomputable def dominatedChargerBound (j : J) : ℕ :=
  Nat.ceil ((inst.peakTerminalRouteDemand j : ℝ) / inst.fastSharing) - inst.terminalCap j

lemma dominatedChargerBound_def (j : J) :
    inst.dominatedChargerBound j =
      Nat.ceil ((inst.peakTerminalRouteDemand j : ℝ) / inst.fastSharing) -
        inst.terminalCap j := (rfl)

private lemma isStrategicFeasible_of_termCharger {x : StrategicPlan R B I J K inst.numPeriods}
    (hx : inst.IsStrategicFeasible x) (tc' : Fin inst.numPeriods → J → ℕ)
    (hInv : ∀ p, inst.periodInvestCost (fun q ↦ { x q with termCharger := tc' q }) p ≤
      inst.periodInvestCost x p)
    (hMono : ∀ p j, (inst.prevState (fun q ↦ { x q with termCharger := tc' q }) p).termCharger j ≤
      tc' p j)
    (hCap : ∀ p j, tc' p j ≤ inst.terminalCap j) :
    inst.IsStrategicFeasible (fun q ↦ { x q with termCharger := tc' q }) := by
  let x' : StrategicPlan R B I J K inst.numPeriods := fun q ↦ { x q with termCharger := tc' q }
  have hx' := inst.isStrategicFeasible_iff.mp hx
  rw [isStrategicFeasible_iff]; intro p
  refine ⟨(hInv p).trans (hx' p).1, fun i k ↦ ?_, hMono p, fun b ↦ ?_, ?_, ?_,
    hx.beb_sum_ge_target p, hx.convBus_sum_le_retireCap p, (hx' p).2.2.2.2.2.2.2.2.1, hCap p⟩
  · have h := (hx' p).2.1 i k
    by_cases hp0 : p.1 = 0 <;> simpa only [prevState_def, hp0, ↓reduceDIte, x'] using h
  · have h := (hx' p).2.2.2.1 b
    by_cases hp0 : p.1 = 0 <;> simpa only [prevState_def, hp0, ↓reduceDIte, x'] using h
  · have h := (hx' p).2.2.2.2.1
    by_cases hp0 : p.1 = 0 <;> simpa only [prevState_def, hp0, ↓reduceDIte, x'] using h
  · have h := (hx' p).2.2.2.2.2.1
    by_cases hp0 : p.1 = 0 <;> simpa only [prevState_def, hp0, ↓reduceDIte, x'] using h

private lemma isOperationalFeasible_with_wTilde {p : Fin inst.numPeriods}
    {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy : inst.IsOperationalFeasible p xp y) {ρNat : ℕ} (hρ : inst.fastSharing = (ρNat : ℝ))
    (hOnRouteCost : ∀ r j₁ j₂ t, j₁ ∈ inst.terminalsOf r → j₂ ∈ inst.terminalsOf r →
      inst.onRouteCost p r j₁ t = inst.onRouteCost p r j₂ t)
    (tc' : J → ℕ) (wTilde' : R → J → ZMod inst.numIntervals → ℕ)
    (hcap : ∀ j t, ∑ r ∈ inst.routesOf j, wTilde' r j t ≤ ρNat * tc' j)
    (hdem : ∀ r t, (inst.demand p r t : ℝ) ≤
      (∑ b : B, ∑ s : Fin (inst.batteryCap b), y.toReal.w r b s t) +
      (∑ j ∈ inst.terminalsOf r, (wTilde' r j t : ℝ)) + y.toReal.wHat r t)
    (hsum : ∀ r t, ∑ j ∈ inst.terminalsOf r, wTilde' r j t ≤
      ∑ j ∈ inst.terminalsOf r, y.wTilde r j t)
    (hout : ∀ r j, j ∉ inst.terminalsOf r → ∀ t, wTilde' r j t = 0) :
    inst.IsOperationalFeasible p { xp with termCharger := tc' } { y with wTilde := wTilde' } ∧
      inst.operationalCost p ({ y with wTilde := wTilde' } :
        OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ).toReal ≤
        inst.operationalCost p y.toReal := by
  let y' : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ :=
    { y with wTilde := wTilde' }
  change inst.IsOperationalFeasible p { xp with termCharger := tc' } y' ∧
    inst.operationalCost p y'.toReal ≤ inst.operationalCost p y.toReal
  have hw : ∀ r b s t, y'.toReal.w r b s t = y.toReal.w r b s t := fun _ _ _ _ ↦ by simp [y']
  have hv : ∀ r b s t, y'.toReal.v r b s t = y.toReal.v r b s t := fun _ _ _ _ ↦ by simp [y']
  have hz : ∀ r b i k s t, y'.toReal.z r b i k s t = y.toReal.z r b i k s t :=
    fun _ _ _ _ _ _ ↦ by simp [y']
  have hwh : ∀ r t, y'.toReal.wHat r t = y.toReal.wHat r t := fun _ _ ↦ by simp [y']
  have hwt : ∀ r j t, y'.toReal.wTilde r j t = (wTilde' r j t : ℝ) := fun _ _ _ ↦ by simp [y']
  constructor
  · rw [isOperationalFeasible_iff, isOperationalConstraints_def] at hy ⊢
    refine ⟨fun i k t ↦ by simpa only [hz] using hy.1 i k t, fun j t ↦ ?_,
      fun r t ↦ by simpa only [hw, hwt, hwh] using hdem r t,
      fun r b t ↦ by simpa only [hw, hv, hz] using hy.2.2.2.1 r b t,
      fun r b t s hs1 hs2 ↦ by simpa only [hw, hv, hz] using hy.2.2.2.2.1 r b t s hs1 hs2,
      fun r b t ↦ by simpa only [hw, hv, hz] using hy.2.2.2.2.2.1 r b t,
      fun r b ↦ by simpa only [hw, hv, hz] using hy.2.2.2.2.2.2.1 r b, fun r t ↦ ?_,
      fun r t ↦ by simpa only [hwh] using hy.2.2.2.2.2.2.2.2.1 r t,
      fun r j hj t ↦ by rw [hwt]; simp [hout r j hj t]⟩
    · have hc := Nat.cast_le (α := ℝ).mpr (hcap j t)
      rw [Nat.cast_sum, Nat.cast_mul] at hc; simpa only [hwt, hρ] using hc
    · have h1 := Nat.cast_le (α := ℝ).mpr (hsum r t)
      rw [Nat.cast_sum, Nat.cast_sum] at h1
      have h2 := hy.2.2.2.2.2.2.2.1 r t; simp only [OperationalVars.map_wTilde] at h2
      simpa only [hwt] using h1.trans h2
  · rw [operationalCost_apply, operationalCost_apply]
    refine Finset.sum_le_sum fun r _ ↦ ?_; simp only [hw, hv, hz, hwh]
    have hor : ∑ j ∈ inst.terminalsOf r, ∑ t : ZMod inst.numIntervals,
          inst.onRouteCost p r j t * y'.toReal.wTilde r j t ≤
        ∑ j ∈ inst.terminalsOf r, ∑ t : ZMod inst.numIntervals,
          inst.onRouteCost p r j t * y.toReal.wTilde r j t := by
      rw [Finset.sum_comm, Finset.sum_comm (s := inst.terminalsOf r)]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases hemp : (inst.terminalsOf r).Nonempty
      · obtain ⟨j₀, hj₀⟩ := hemp
        have h1 : ∀ f : J → ℝ, ∑ j ∈ inst.terminalsOf r, inst.onRouteCost p r j t * f j =
            inst.onRouteCost p r j₀ t * ∑ j ∈ inst.terminalsOf r, f j := fun f ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [hOnRouteCost r j j₀ t hj hj₀]
        rw [h1, h1]; refine mul_le_mul_of_nonneg_left ?_ (inst.onRouteCost_nonneg p r j₀ t)
        have hle := Nat.cast_le (α := ℝ).mpr (hsum r t)
        rw [Nat.cast_sum, Nat.cast_sum] at hle
        simpa only [hwt, OperationalVars.map_wTilde] using hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
    linarith

end TerminalBoundsDefs

section TerminalDominance

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [LinearOrder J]
variable (inst : BFEPInstance R B I J K)

/-- Terminal dominance relation of Definition 4.1 (`main_revision_arxiv.tex:377-384`). -/
def IsDominatedTerminal (jb ja : J) : Prop :=
  inst.routesOf jb ⊂ inst.routesOf ja ∨ (inst.routesOf jb = inst.routesOf ja ∧
    (inst.terminalCap jb < inst.terminalCap ja ∨
      (inst.terminalCap jb = inst.terminalCap ja ∧ jb < ja)))

lemma isDominatedTerminal_def (jb ja : J) :
    inst.IsDominatedTerminal jb ja =
      (inst.routesOf jb ⊂ inst.routesOf ja ∨ (inst.routesOf jb = inst.routesOf ja ∧
        (inst.terminalCap jb < inst.terminalCap ja ∨
          (inst.terminalCap jb = inst.terminalCap ja ∧ jb < ja)))) := (rfl)

@[simp] lemma isDominatedTerminal_iff {jb ja : J} :
    inst.IsDominatedTerminal jb ja ↔
      inst.routesOf jb ⊂ inst.routesOf ja ∨ (inst.routesOf jb = inst.routesOf ja ∧
        (inst.terminalCap jb < inst.terminalCap ja ∨
          (inst.terminalCap jb = inst.terminalCap ja ∧ jb < ja))) := Iff.rfl

lemma routesOf_subset_of_isDominatedTerminal {jb ja : J}
    (h : inst.IsDominatedTerminal jb ja) : inst.routesOf jb ⊆ inst.routesOf ja := by
  rcases inst.isDominatedTerminal_iff.mp h with hsub | ⟨heq, _⟩
  · exact hsub.subset
  · exact heq.subset

/-- The terminal dominance relation of Definition 4.1 is a strict partial order
(`main_revision_arxiv.tex:955`). -/
theorem isStrictOrder_isDominatedTerminal : IsStrictOrder J inst.IsDominatedTerminal where
  irrefl j h := by
    rcases inst.isDominatedTerminal_iff.mp h with h1 | ⟨_, h2 | ⟨_, h3⟩⟩
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
    · exact lt_irrefl _ h3
  trans a b c hab hbc := by
    rw [isDominatedTerminal_iff] at hab hbc ⊢
    rcases hab with h1 | ⟨e1, c1 | ⟨ce1, l1⟩⟩
    · rcases hbc with h2 | ⟨e2, _⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (e2 ▸ h1)
    · rcases hbc with h2 | ⟨e2, c2 | ⟨ce2, _⟩⟩
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, Or.inl (lt_trans c1 c2)⟩
      · exact Or.inr ⟨e1.trans e2, Or.inl (ce2 ▸ c1)⟩
    · rcases hbc with h2 | ⟨e2, c2 | ⟨ce2, l2⟩⟩
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, Or.inl (ce1.symm ▸ c2)⟩
      · exact Or.inr ⟨e1.trans e2, Or.inr ⟨ce1.trans ce2, lt_trans l1 l2⟩⟩

/-- Set `\mathcal{J}(j)` of terminals dominated by terminal `j`
(`main_revision_arxiv.tex:388`). -/
noncomputable def dominatedTerminals (j : J) : Finset J := by
  classical exact Finset.univ.filter fun j' ↦ inst.IsDominatedTerminal j' j

lemma dominatedTerminals_def (j : J) :
    inst.dominatedTerminals j =
      @Finset.filter J (fun j' ↦ inst.IsDominatedTerminal j' j)
        (Classical.decPred _) Finset.univ := (rfl)

@[simp] lemma mem_dominatedTerminals_iff {j j' : J} :
    j' ∈ inst.dominatedTerminals j ↔ inst.IsDominatedTerminal j' j := by
  classical simp [dominatedTerminals_def]

/-- Dual-reduction inequalities `(4)` of Proposition 4.1 (`main_revision_arxiv.tex:390`). -/
def ImposesDominatedTerminalBounds (x : StrategicPlan R B I J K inst.numPeriods) : Prop :=
  ∀ j : J, ∀ j' ∈ inst.dominatedTerminals j, ∀ p : Fin inst.numPeriods,
    (x p).termCharger j' ≤ inst.dominatedChargerBound j

lemma imposesDominatedTerminalBounds_def (x : StrategicPlan R B I J K inst.numPeriods) :
    inst.ImposesDominatedTerminalBounds x =
      (∀ j : J, ∀ j' ∈ inst.dominatedTerminals j, ∀ p : Fin inst.numPeriods,
        (x p).termCharger j' ≤ inst.dominatedChargerBound j) := (rfl)

@[simp] lemma imposesDominatedTerminalBounds_iff {x : StrategicPlan R B I J K inst.numPeriods} :
    inst.ImposesDominatedTerminalBounds x ↔
      ∀ j : J, ∀ j' ∈ inst.dominatedTerminals j, ∀ p : Fin inst.numPeriods,
        (x p).termCharger j' ≤ inst.dominatedChargerBound j := Iff.rfl

private noncomputable def domPotential (x : StrategicPlan R B I J K inst.numPeriods) : ℕ := by
  classical
  exact ∑ p : Fin inst.numPeriods, ∑ j : J,
    (x p).termCharger j * (Finset.univ.filter fun k ↦ inst.IsDominatedTerminal j k).card

private lemma domRank_lt_of_isDominatedTerminal {j' j : J}
    (hdom : inst.IsDominatedTerminal j' j) :
    by classical
      exact (Finset.univ.filter fun k ↦ inst.IsDominatedTerminal j k).card <
        (Finset.univ.filter fun k ↦ inst.IsDominatedTerminal j' k).card := by
  classical
  have hord := inst.isStrictOrder_isDominatedTerminal
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩)
  · rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ _, hord.trans j' j k hdom hk.2⟩
  · have hjmem : j ∈ Finset.univ.filter fun k ↦ inst.IsDominatedTerminal j' k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom⟩
    rw [← heq, Finset.mem_filter] at hjmem; exact hord.irrefl j hjmem.2

private lemma step1_one_push {ρNat : ℕ} (hρ : inst.fastSharing = (ρNat : ℝ))
    (hInitZero : ∀ k, inst.initialState.termCharger k = 0)
    (hInvestEq : ∀ p j₁ j₂, inst.investCost p (Pi.single (.inr (.inl j₁)) 1) =
      inst.investCost p (Pi.single (.inr (.inl j₂)) 1))
    (hMaintEq : ∀ p j₁ j₂, inst.maintCost p (Pi.single (.inr (.inl j₁)) 1) =
      inst.maintCost p (Pi.single (.inr (.inl j₂)) 1))
    (hOnRouteCost : ∀ p r j₁ j₂ t, j₁ ∈ inst.terminalsOf r → j₂ ∈ inst.terminalsOf r →
      inst.onRouteCost p r j₁ t = inst.onRouteCost p r j₂ t)
    {x : StrategicPlan R B I J K inst.numPeriods} (hx : inst.IsStrategicFeasible x)
    {p₀ : Fin inst.numPeriods} {j j' : J} (hdom : inst.IsDominatedTerminal j' j)
    (hlt : (x p₀).termCharger j < inst.terminalCap j) (hpos : 0 < (x p₀).termCharger j') :
    ∃ x' : StrategicPlan R B I J K inst.numPeriods, inst.IsStrategicFeasible x' ∧
      inst.domPotential x' < inst.domPotential x ∧
      (∀ p, inst.periodInvestCost x' p = inst.periodInvestCost x p) ∧
      (∀ p, inst.maintCost p (x' p).toRealVec = inst.maintCost p (x p).toRealVec) ∧
      (∀ p y, inst.IsOperationalFeasible p (x p) y →
        ∃ y', inst.IsOperationalFeasible p (x' p) y' ∧
          inst.operationalCost p y'.toReal ≤ inst.operationalCost p y.toReal) := by
  classical
  have hne : j' ≠ j := fun h ↦ inst.isStrictOrder_isDominatedTerminal.irrefl j (h ▸ hdom)
  let active (q : Fin inst.numPeriods) : Prop :=
    (x q).termCharger j < inst.terminalCap j ∧ 0 < (x q).termCharger j'
  let tc' (q : Fin inst.numPeriods) (k : J) : ℕ :=
    if active q then if k = j then (x q).termCharger j + 1
      else if k = j' then (x q).termCharger j' - 1 else (x q).termCharger k
    else (x q).termCharger k
  let x' : StrategicPlan R B I J K inst.numPeriods := fun q ↦ { x q with termCharger := tc' q }
  have hx' := inst.isStrategicFeasible_iff.mp hx
  have hstep : ∀ q k, (x' q).toRealVec (.inr (.inl k)) - (x q).toRealVec (.inr (.inl k)) =
      if k = j then (if active q then (1 : ℝ) else 0)
      else if k = j' then -(if active q then (1 : ℝ) else 0) else 0 := fun q k ↦ by
    simp only [StrategicState.toRealVec_termCharger, x', tc']
    by_cases ha : active q
    · simp only [ha, ↓reduceIte]; by_cases hkj : k = j
      · rw [hkj]; simp
      · by_cases hkj' : k = j'
        · rw [hkj']; simp [hne, Nat.cast_sub (show 1 ≤ (x q).termCharger j' from ha.2)]
        · simp [hkj, hkj']
    · simp [ha]
  have hInv : ∀ q, inst.periodInvestCost x' q = inst.periodInvestCost x q := fun q ↦ by
    rw [periodInvestCost_apply, periodInvestCost_apply]
    let d1 : ℝ := if active q then 1 else 0
    let d0 : ℝ := if _hq : q.1 = 0 then 0 else if active ⟨q.1 - 1, by omega⟩ then 1 else 0
    refine linearMap_sub_termCharger_pair (inst.investCost q) (hInvestEq q) hne (d1 - d0)
      (fun idx hidx ↦ by
        simp only [Pi.sub_apply]; rcases idx with ⟨i, k⟩ | k | ⟨r, b⟩ | r | r
        · simp only [StrategicState.toRealVec_depotCharger, prevState_def, x']; split_ifs <;> rfl
        · exact absurd rfl (hidx k)
        · simp only [StrategicState.toRealVec_depotBeb, prevState_def, x']; split_ifs <;> rfl
        · simp only [StrategicState.toRealVec_onRouteBeb, prevState_def, x']; split_ifs <;> rfl
        · simp only [StrategicState.toRealVec_convBus, prevState_def, x']; split_ifs <;> rfl)
      (fun k ↦ by
        have hp : (inst.prevState x' q).toRealVec (.inr (.inl k)) -
            (inst.prevState x q).toRealVec (.inr (.inl k)) =
            if k = j then d0 else if k = j' then -d0 else 0 := by
          simp only [prevState_def, d0]; by_cases hq : q.1 = 0
          · simp [hq]
          · simp only [hq, ↓reduceDIte]; exact hstep ⟨q.1 - 1, by omega⟩ k
        have hq' := hstep q k; simp only [Pi.sub_apply]
        have hr : ((x' q).toRealVec (.inr (.inl k)) -
              (inst.prevState x' q).toRealVec (.inr (.inl k))) -
            ((x q).toRealVec (.inr (.inl k)) - (inst.prevState x q).toRealVec (.inr (.inl k))) =
            ((x' q).toRealVec (.inr (.inl k)) - (x q).toRealVec (.inr (.inl k))) -
            ((inst.prevState x' q).toRealVec (.inr (.inl k)) -
              (inst.prevState x q).toRealVec (.inr (.inl k))) := by ring
        rw [hr, hq', hp]; dsimp only [d1, d0]; split_ifs <;> ring)
  have hMaint : ∀ q, inst.maintCost q (x' q).toRealVec = inst.maintCost q (x q).toRealVec :=
    fun q ↦ linearMap_sub_termCharger_pair (inst.maintCost q) (hMaintEq q) hne
      (if active q then 1 else 0) (fun idx hidx ↦ by
        rcases idx with ⟨i, k⟩ | k | ⟨r, b⟩ | r | r
        · simp only [StrategicState.toRealVec_depotCharger, x']
        · exact absurd rfl (hidx k)
        · simp only [StrategicState.toRealVec_depotBeb, x']
        · simp only [StrategicState.toRealVec_onRouteBeb, x']
        · simp only [StrategicState.toRealVec_convBus, x']) (hstep q)
  have hFeas : inst.IsStrategicFeasible x' :=
    inst.isStrategicFeasible_of_termCharger hx tc' (fun q ↦ (hInv q).le) (fun q k ↦ by
      by_cases hq0 : q.1 = 0
      · simp [prevState_def, hq0, hInitZero k]
      · have hpm : inst.prevState x q = x ⟨q.1 - 1, by omega⟩ := by simp [prevState_def, hq0]
        have hmk : (x ⟨q.1 - 1, by omega⟩).termCharger k ≤ (x q).termCharger k :=
          hpm ▸ (hx' q).2.2.1 k
        have hmj : (x ⟨q.1 - 1, by omega⟩).termCharger j ≤ (x q).termCharger j :=
          hpm ▸ (hx' q).2.2.1 j
        have hmj' : (x ⟨q.1 - 1, by omega⟩).termCharger j' ≤ (x q).termCharger j' :=
          hpm ▸ (hx' q).2.2.1 j'
        have hcj := hx.termCharger_le q j
        simp only [prevState_def, hq0, ↓reduceDIte, tc']
        by_cases ha1 : active ⟨q.1 - 1, by omega⟩ <;> by_cases ha2 : active q <;>
          simp only [ha1, ha2, ↓reduceIte]
        · by_cases hkj : k = j
          · rw [hkj]; simp only [↓reduceIte]; omega
          · by_cases hkj' : k = j' <;> [rw [hkj']; skip] <;> simp only [hne, hkj, hkj', ↓reduceIte]
            · omega
            · exact hmk
        · by_cases hkj : k = j
          · rw [hkj]; simp only [↓reduceIte]
            have : ¬ (x q).termCharger j < inst.terminalCap j :=
              fun h ↦ ha2 ⟨h, lt_of_lt_of_le ha1.2 hmj'⟩
            omega
          · by_cases hkj' : k = j' <;> [rw [hkj']; skip] <;> simp only [hne, hkj, hkj', ↓reduceIte]
            · omega
            · exact hmk
        · by_cases hkj : k = j
          · rw [hkj]; simp only [↓reduceIte]; omega
          · by_cases hkj' : k = j' <;> [rw [hkj']; skip] <;> simp only [hne, hkj, hkj', ↓reduceIte]
            · have : ¬ 0 < (x ⟨q.1 - 1, by omega⟩).termCharger j' :=
                fun h ↦ ha1 ⟨lt_of_le_of_lt hmj ha2.1, h⟩
              omega
            · exact hmk
        · exact hmk) (fun q k ↦ by
      simp only [tc']; by_cases ha : active q
      · simp only [ha, ↓reduceIte]; split_ifs with hkj hkj'
        · rw [hkj]; have := ha.1; omega
        · rw [hkj']; have := hx.termCharger_le q j'; omega
        · exact hx.termCharger_le q k
      · simp only [ha, ↓reduceIte]; exact hx.termCharger_le q k)
  have hPot : inst.domPotential x' < inst.domPotential x := by
    simp only [domPotential]
    let rk (k : J) : ℕ := (Finset.univ.filter fun m ↦ inst.IsDominatedTerminal k m).card
    have hrk : rk j < rk j' := inst.domRank_lt_of_isDominatedTerminal hdom
    have hlt_a : ∀ q, active q →
        ∑ k : J, (x' q).termCharger k * rk k < ∑ k : J, (x q).termCharger k * rk k := fun q ha ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun k ↦ (x q).termCharger k * rk k) (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩),
        ← Finset.add_sum_erase _ (fun k ↦ (x q).termCharger k * rk k)
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩)]
      have hr : ∑ k ∈ (Finset.univ.erase j).erase j', (x' q).termCharger k * rk k =
          ∑ k ∈ (Finset.univ.erase j).erase j', (x q).termCharger k * rk k :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp [x', tc', ha, (Finset.mem_erase.mp hk).1,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
      have hxj : (x' q).termCharger j = (x q).termCharger j + 1 := by simp [x', tc', ha]
      have hxj' : (x' q).termCharger j' = (x q).termCharger j' - 1 := by simp [x', tc', ha, hne]
      have hm1 : ((x q).termCharger j' - 1) * rk j' + rk j' = (x q).termCharger j' * rk j' := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel ha.2]
      have hm2 : ((x q).termCharger j + 1) * rk j = (x q).termCharger j * rk j + rk j :=
        Nat.add_one_mul _ _
      rw [hr, hxj, hxj']; omega
    refine Finset.sum_lt_sum (fun q _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, hlt_a p₀ ⟨hlt, hpos⟩⟩
    by_cases ha : active q
    · exact (hlt_a q ha).le
    · exact Finset.sum_le_sum fun k _ ↦ by simp [x', tc', ha]
  have hOp : ∀ q y, inst.IsOperationalFeasible q (x q) y →
      ∃ y', inst.IsOperationalFeasible q (x' q) y' ∧
        inst.operationalCost q y'.toReal ≤ inst.operationalCost q y.toReal := fun q y hy ↦ by
    by_cases ha : active q
    · have hsub := inst.routesOf_subset_of_isDominatedTerminal hdom
      choose g hg_le hg_out hg_sum using fun t : ZMod inst.numIntervals ↦
        exists_sub_sum_eq (inst.routesOf j') (fun r ↦ y.wTilde r j' t) (min_le_right ρNat _)
      let wTilde' (r : R) (k : J) (t : ZMod inst.numIntervals) : ℕ :=
        if k = j then y.wTilde r j t + g t r
        else if k = j' then y.wTilde r j' t - g t r else y.wTilde r k t
      have hsum_eq : ∀ r t, ∑ k ∈ inst.terminalsOf r, wTilde' r k t =
          ∑ k ∈ inst.terminalsOf r, y.wTilde r k t := fun r t ↦ by
        by_cases hr : r ∈ inst.routesOf j'
        · have hj'r := inst.mem_routesOf_iff.mp hr
          have hjr := inst.mem_routesOf_iff.mp (hsub hr)
          rw [← Finset.add_sum_erase _ _ hjr, ← Finset.add_sum_erase _ _ hjr,
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, hj'r⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, hj'r⟩)]
          have hr' : ∑ k ∈ ((inst.terminalsOf r).erase j).erase j', wTilde' r k t =
              ∑ k ∈ ((inst.terminalsOf r).erase j).erase j', y.wTilde r k t :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp [wTilde', (Finset.mem_erase.mp hk).1,
                (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
          have hle := hg_le t r; simp only [wTilde', ↓reduceIte, hne, hr']; omega
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [wTilde', hg_out t r hr, add_zero, Nat.sub_zero]
          split_ifs with h1 h2 <;> [rw [h1]; rw [h2]; rfl]
      have hyc := isOperationalConstraints_def inst q (x q) y.toReal ▸
        (inst.isOperationalFeasible_iff.mp hy)
      refine ⟨{ y with wTilde := wTilde' },
        inst.isOperationalFeasible_with_wTilde hy hρ (hOnRouteCost q) (tc' q) wTilde'
          (fun k t ↦ ?_) (fun r t ↦ ?_) (fun r t ↦ (hsum_eq r t).le) (fun r k hk t ↦ ?_)⟩
      · have hcap_y : ∀ k', ∑ r ∈ inst.routesOf k', y.wTilde r k' t ≤
            ρNat * (x q).termCharger k' := fun k' ↦ by
          have hc := hyc.2.1 k' t; simp only [OperationalVars.map_wTilde, hρ] at hc
          exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_sum, Nat.cast_mul]; exact hc)
        by_cases hkj : k = j
        · rw [hkj]
          have h1 : ∑ r ∈ inst.routesOf j, wTilde' r j t =
              (∑ r ∈ inst.routesOf j, y.wTilde r j t) + ∑ r ∈ inst.routesOf j', g t r := by
            rw [show ∑ r ∈ inst.routesOf j, wTilde' r j t =
                ∑ r ∈ inst.routesOf j, (y.wTilde r j t + g t r) from
              Finset.sum_congr rfl fun r _ ↦ by simp [wTilde'], Finset.sum_add_distrib]
            congr 1; symm; exact Finset.sum_subset hsub fun r _ hnot ↦ hg_out t r hnot
          have h2 := hcap_y j; have h3 : tc' q j = (x q).termCharger j + 1 := by simp [tc', ha]
          have hml := min_le_left ρNat (∑ r ∈ inst.routesOf j', y.wTilde r j' t)
          rw [h1, hg_sum t, h3, Nat.mul_add_one]; omega
        · by_cases hkj' : k = j'
          · rw [hkj']
            have h1 : (∑ r ∈ inst.routesOf j', wTilde' r j' t) + ∑ r ∈ inst.routesOf j', g t r =
                ∑ r ∈ inst.routesOf j', y.wTilde r j' t := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ ↦ by
                simp only [wTilde', hne, ↓reduceIte]; exact Nat.sub_add_cancel (hg_le t r)
            have h2 := hcap_y j'; have h3 : tc' q j' = (x q).termCharger j' - 1 := by
              simp [tc', ha, hne]
            have hmul : ρNat * ((x q).termCharger j' - 1) + ρNat =
                ρNat * (x q).termCharger j' := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel ha.2]
            rw [hg_sum t] at h1; rw [h3]
            rcases le_total ρNat (∑ r ∈ inst.routesOf j', y.wTilde r j' t) with hle | hle
            · rw [min_eq_left hle] at h1; omega
            · rw [min_eq_right hle] at h1; omega
          · rw [show ∑ r ∈ inst.routesOf k, wTilde' r k t =
                ∑ r ∈ inst.routesOf k, y.wTilde r k t from
              Finset.sum_congr rfl fun r _ ↦ by simp [wTilde', hkj, hkj'],
              show tc' q k = (x q).termCharger k by simp [tc', ha, hkj, hkj']]; exact hcap_y k
      · have hcast : ∑ k ∈ inst.terminalsOf r, (wTilde' r k t : ℝ) =
            ∑ k ∈ inst.terminalsOf r, y.toReal.wTilde r k t := by
          have := congrArg (Nat.cast (R := ℝ)) (hsum_eq r t)
          rw [Nat.cast_sum, Nat.cast_sum] at this
          simpa only [OperationalVars.map_wTilde] using this
        rw [hcast]; exact hyc.2.2.1 r t
      · have h0 : y.wTilde r k t = 0 := Nat.cast_eq_zero.mp
          (by simpa only [OperationalVars.map_wTilde] using hyc.2.2.2.2.2.2.2.2.2 r k hk t)
        dsimp only [wTilde']; split_ifs with hkj hkj'
        · rw [hkj] at hk h0
          simp [h0, hg_out t r fun hr ↦ hk (inst.mem_routesOf_iff.mp (hsub hr))]
        · rw [hkj'] at h0; simp [h0]
        · exact h0
    · have hxeq : x' q = x q := by ext k l <;> [rfl; (simp [x', tc', ha]); rfl; rfl; rfl]
      exact ⟨y, hxeq ▸ hy, le_rfl⟩
  exact ⟨x', hFeas, hPot, hInv, hMaint, hOp⟩

private lemma step1_eliminate_dominated_under_cap {ρNat : ℕ} (hρ : inst.fastSharing = (ρNat : ℝ))
    (hInitZero : ∀ k, inst.initialState.termCharger k = 0)
    (hInvestEq : ∀ p j₁ j₂, inst.investCost p (Pi.single (.inr (.inl j₁)) 1) =
      inst.investCost p (Pi.single (.inr (.inl j₂)) 1))
    (hMaintEq : ∀ p j₁ j₂, inst.maintCost p (Pi.single (.inr (.inl j₁)) 1) =
      inst.maintCost p (Pi.single (.inr (.inl j₂)) 1))
    (hOnRouteCost : ∀ p r j₁ j₂ t, j₁ ∈ inst.terminalsOf r → j₂ ∈ inst.terminalsOf r →
      inst.onRouteCost p r j₁ t = inst.onRouteCost p r j₂ t)
    {x : StrategicPlan R B I J K inst.numPeriods} (hx : inst.IsStrategicFeasible x) :
    ∃ x₁ : StrategicPlan R B I J K inst.numPeriods, inst.IsStrategicFeasible x₁ ∧
      (∀ p j j', inst.IsDominatedTerminal j' j →
        (x₁ p).termCharger j < inst.terminalCap j → (x₁ p).termCharger j' = 0) ∧
      (∀ p, inst.periodInvestCost x₁ p = inst.periodInvestCost x p) ∧
      (∀ p, inst.maintCost p (x₁ p).toRealVec = inst.maintCost p (x p).toRealVec) ∧
      (∀ p y, inst.IsOperationalFeasible p (x p) y →
        ∃ y₁, inst.IsOperationalFeasible p (x₁ p) y₁ ∧
          inst.operationalCost p y₁.toReal ≤ inst.operationalCost p y.toReal) := by
  suffices h : ∀ N : ℕ, ∀ x, inst.domPotential x = N → inst.IsStrategicFeasible x →
      ∃ x₁, inst.IsStrategicFeasible x₁ ∧
        (∀ p j j', inst.IsDominatedTerminal j' j →
          (x₁ p).termCharger j < inst.terminalCap j → (x₁ p).termCharger j' = 0) ∧
        (∀ p, inst.periodInvestCost x₁ p = inst.periodInvestCost x p) ∧
        (∀ p, inst.maintCost p (x₁ p).toRealVec = inst.maintCost p (x p).toRealVec) ∧
        (∀ p y, inst.IsOperationalFeasible p (x p) y →
          ∃ y₁, inst.IsOperationalFeasible p (x₁ p) y₁ ∧
            inst.operationalCost p y₁.toReal ≤ inst.operationalCost p y.toReal) from
    h (inst.domPotential x) x rfl hx
  intro N; induction N using Nat.strongRecOn with
  | ind N ih =>
    intro x hN hx
    by_cases hdone : ∀ p j j', inst.IsDominatedTerminal j' j →
        (x p).termCharger j < inst.terminalCap j → (x p).termCharger j' = 0
    · exact ⟨x, hx, hdone, fun _ ↦ rfl, fun _ ↦ rfl, fun _ y hy ↦ ⟨y, hy, le_rfl⟩⟩
    · push Not at hdone; obtain ⟨p₀, j, j', hdom, hlt, hne0⟩ := hdone
      obtain ⟨x', hx', hpot, hInv', hMaint', hOp'⟩ := inst.step1_one_push hρ hInitZero
        hInvestEq hMaintEq hOnRouteCost hx hdom hlt (Nat.pos_of_ne_zero hne0)
      obtain ⟨x₁, hx₁, hdone₁, hInv₁, hMaint₁, hOp₁⟩ :=
        ih (inst.domPotential x') (hN ▸ hpot) x' rfl hx'
      exact ⟨x₁, hx₁, hdone₁, fun p ↦ (hInv₁ p).trans (hInv' p),
        fun p ↦ (hMaint₁ p).trans (hMaint' p), fun p y hy ↦ by
          obtain ⟨y', hy', hc'⟩ := hOp' p y hy; obtain ⟨y₁, hy₁, hc₁⟩ := hOp₁ p y' hy'
          exact ⟨y₁, hy₁, hc₁.trans hc'⟩⟩

private noncomputable def clampedTermCharger
    (x : StrategicPlan R B I J K inst.numPeriods) (p : Fin inst.numPeriods) (j' : J) : ℕ := by
  classical
  let doms : Finset J := Finset.univ.filter fun j ↦ inst.IsDominatedTerminal j' j
  exact if h : doms.Nonempty then
    min ((x p).termCharger j') (doms.inf' h inst.dominatedChargerBound)
  else (x p).termCharger j'

private lemma clampedTermCharger_le (x : StrategicPlan R B I J K inst.numPeriods)
    (p : Fin inst.numPeriods) (j' : J) :
    inst.clampedTermCharger x p j' ≤ (x p).termCharger j' := by
  classical simp only [clampedTermCharger]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

private lemma clampedTermCharger_le_bound (x : StrategicPlan R B I J K inst.numPeriods)
    (p : Fin inst.numPeriods) {j' j : J} (hdom : inst.IsDominatedTerminal j' j) :
    inst.clampedTermCharger x p j' ≤ inst.dominatedChargerBound j := by
  classical
  simp only [clampedTermCharger]
  have hjmem : j ∈ Finset.univ.filter fun k ↦ inst.IsDominatedTerminal j' k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom⟩
  have hne : (Finset.univ.filter fun k ↦ inst.IsDominatedTerminal j' k).Nonempty := ⟨j, hjmem⟩
  simp only [hne, ↓reduceDIte]
  exact (min_le_right _ _).trans (Finset.inf'_le _ hjmem)

private lemma exists_unclamped_top_pair {x₁ : StrategicPlan R B I J K inst.numPeriods}
    (hx₁ : inst.IsStrategicFeasible x₁)
    (hStep1 : ∀ p j j', inst.IsDominatedTerminal j' j →
      (x₁ p).termCharger j < inst.terminalCap j → (x₁ p).termCharger j' = 0)
    {p : Fin inst.numPeriods} {j₀ : J}
    (hclamped : inst.clampedTermCharger x₁ p j₀ < (x₁ p).termCharger j₀) :
    ∃ u v : J, (u = j₀ ∨ inst.IsDominatedTerminal j₀ u) ∧ inst.IsDominatedTerminal u v ∧
      inst.clampedTermCharger x₁ p u = inst.dominatedChargerBound v ∧
      inst.clampedTermCharger x₁ p v = inst.terminalCap v := by
  classical
  let rk (a : J) : ℕ := (Finset.univ.filter fun k ↦ inst.IsDominatedTerminal a k).card
  suffices h : ∀ n : ℕ, ∀ a : J, rk a = n → (a = j₀ ∨ inst.IsDominatedTerminal j₀ a) →
      inst.clampedTermCharger x₁ p a < (x₁ p).termCharger a →
      ∃ u v : J, (u = j₀ ∨ inst.IsDominatedTerminal j₀ u) ∧ inst.IsDominatedTerminal u v ∧
        inst.clampedTermCharger x₁ p u = inst.dominatedChargerBound v ∧
        inst.clampedTermCharger x₁ p v = inst.terminalCap v from
    h (rk j₀) j₀ rfl (Or.inl rfl) hclamped
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a ha hreach hlt
    have hex : ∃ b : J, inst.IsDominatedTerminal a b ∧
        inst.clampedTermCharger x₁ p a = inst.dominatedChargerBound b := by
      simp only [clampedTermCharger] at hlt ⊢
      split_ifs at hlt with h
      · simp only [h, ↓reduceDIte]
        obtain ⟨b, hbm, hbmin⟩ := Finset.exists_mem_eq_inf' h inst.dominatedChargerBound
        rw [hbmin] at hlt ⊢; exact ⟨b, (Finset.mem_filter.mp hbm).2, by omega⟩
      · exact absurd hlt (lt_irrefl _)
    obtain ⟨b, hab, hcb⟩ := hex
    have hb_ge : ¬ (x₁ p).termCharger b < inst.terminalCap b :=
      fun hltb ↦ (by omega : (x₁ p).termCharger a ≠ 0) (hStep1 p b a hab hltb)
    have hb_le := hx₁.termCharger_le p b
    by_cases hbc : inst.clampedTermCharger x₁ p b < (x₁ p).termCharger b
    · exact ih (rk b) (ha ▸ inst.domRank_lt_of_isDominatedTerminal hab) b rfl
        (hreach.elim (fun h ↦ Or.inr (h ▸ hab))
          (fun h ↦ Or.inr (inst.isStrictOrder_isDominatedTerminal.trans j₀ a b h hab))) hbc
    · exact ⟨a, b, hreach, hab, hcb,
        (le_antisymm (inst.clampedTermCharger_le x₁ p b) (not_lt.mp hbc)).trans (by omega)⟩

private lemma step2_hall_condition {ρNat : ℕ} (hρpos : 0 < ρNat)
    (hρ : inst.fastSharing = (ρNat : ℝ))
    {x₁ : StrategicPlan R B I J K inst.numPeriods} (hx₁ : inst.IsStrategicFeasible x₁)
    (hStep1 : ∀ p j j', inst.IsDominatedTerminal j' j →
      (x₁ p).termCharger j < inst.terminalCap j → (x₁ p).termCharger j' = 0)
    {p : Fin inst.numPeriods}
    {y₁ : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hy₁ : inst.IsOperationalFeasible p (x₁ p) y₁) (t : ZMod inst.numIntervals)
    (S : Finset R) :
    ∑ r ∈ S, min (∑ j ∈ inst.terminalsOf r, y₁.wTilde r j t) (inst.demand p r t) ≤
      ∑ j ∈ S.biUnion inst.terminalsOf, ρNat * inst.clampedTermCharger x₁ p j := by
  let req (r : R) : ℕ := min (∑ j ∈ inst.terminalsOf r, y₁.wTilde r j t) (inst.demand p r t)
  suffices h : ∀ m : ℕ, ∀ S : Finset R, S.card = m →
      ∑ r ∈ S, req r ≤
        ∑ j ∈ S.biUnion inst.terminalsOf, ρNat * inst.clampedTermCharger x₁ p j from
    h S.card S rfl
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S hcard
    by_cases hall : ∀ j ∈ S.biUnion inst.terminalsOf,
        inst.clampedTermCharger x₁ p j = (x₁ p).termCharger j
    · have h1 : ∑ r ∈ S, req r ≤ ∑ r ∈ S, ∑ j ∈ inst.terminalsOf r, y₁.wTilde r j t :=
        Finset.sum_le_sum fun r _ ↦ min_le_left _ _
      have hswap : ∑ r ∈ S, ∑ j ∈ inst.terminalsOf r, y₁.wTilde r j t =
          ∑ j ∈ S.biUnion inst.terminalsOf,
            ∑ r ∈ S.filter (fun r ↦ j ∈ inst.terminalsOf r), y₁.wTilde r j t := by
        calc ∑ r ∈ S, ∑ j ∈ inst.terminalsOf r, y₁.wTilde r j t
            = ∑ r ∈ S, ∑ j ∈ S.biUnion inst.terminalsOf,
                if j ∈ inst.terminalsOf r then y₁.wTilde r j t else 0 :=
              Finset.sum_congr rfl fun r hr ↦ by
                rw [← Finset.sum_filter]; congr 1; ext j
                simp only [Finset.mem_filter, Finset.mem_biUnion]
                exact ⟨fun h ↦ ⟨⟨r, hr, h⟩, h⟩, fun h ↦ h.2⟩
          _ = ∑ j ∈ S.biUnion inst.terminalsOf, ∑ r ∈ S,
                if j ∈ inst.terminalsOf r then y₁.wTilde r j t else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter]
      have h2 : ∑ r ∈ S, ∑ j ∈ inst.terminalsOf r, y₁.wTilde r j t ≤
          ∑ j ∈ S.biUnion inst.terminalsOf, ρNat * inst.clampedTermCharger x₁ p j := by
        rw [hswap]; refine Finset.sum_le_sum fun j hj ↦ ?_
        have hs : ∑ r ∈ S.filter (fun r ↦ j ∈ inst.terminalsOf r), y₁.wTilde r j t ≤
            ∑ r ∈ inst.routesOf j, y₁.wTilde r j t := Finset.sum_le_sum_of_subset fun r hr ↦
          inst.mem_routesOf_iff.mpr (Finset.mem_filter.mp hr).2
        have hc := (isOperationalConstraints_def inst p (x₁ p) y₁.toReal ▸
          (inst.isOperationalFeasible_iff.mp hy₁)).2.1 j t
        simp only [OperationalVars.map_wTilde, hρ] at hc
        rw [hall j hj]
        exact hs.trans (Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_sum, Nat.cast_mul]; exact hc))
      exact h1.trans h2
    · push Not at hall; obtain ⟨j₀, hj₀m, hj₀ne⟩ := hall
      obtain ⟨u, v, hreach, huv, hcu, hcv⟩ := inst.exists_unclamped_top_pair hx₁ hStep1
        (lt_of_le_of_ne (inst.clampedTermCharger_le x₁ p j₀) hj₀ne)
      obtain ⟨r₀, hr₀S, hj₀r₀⟩ := Finset.mem_biUnion.mp hj₀m
      have hsub_0u : inst.routesOf j₀ ⊆ inst.routesOf u :=
        hreach.elim (fun h ↦ h ▸ Finset.Subset.refl _) inst.routesOf_subset_of_isDominatedTerminal
      have hsub_uv := inst.routesOf_subset_of_isDominatedTerminal huv
      have hr₀v : r₀ ∈ inst.routesOf v := hsub_uv (hsub_0u (inst.mem_routesOf_iff.mpr hj₀r₀))
      have huv_ne : u ≠ v := fun h ↦ inst.isStrictOrder_isDominatedTerminal.irrefl v (h ▸ huv)
      let S' : Finset R := S \ inst.routesOf v
      have hcard_lt : S'.card < m := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
        intro heq; exact (Finset.mem_sdiff.mp (heq.symm ▸ hr₀S)).2 hr₀v
      have hIH := ih S'.card hcard_lt S' rfl
      have hsplit := sum_sdiff_add_inter_nat S (inst.routesOf v) req
      have hcap_uv : ∑ r ∈ S ∩ inst.routesOf v, req r ≤
          ρNat * inst.clampedTermCharger x₁ p u + ρNat * inst.clampedTermCharger x₁ p v := by
        have h1 : ∑ r ∈ S ∩ inst.routesOf v, req r ≤ inst.peakTerminalRouteDemand v :=
          ((Finset.sum_le_sum fun r _ ↦ min_le_right _ _).trans
            (Finset.sum_le_sum_of_subset Finset.inter_subset_right)).trans
            (inst.sum_demand_le_peakTerminalRouteDemand v p t)
        have hceil : (inst.peakTerminalRouteDemand v : ℝ) ≤
            (ρNat : ℝ) *
              (Nat.ceil ((inst.peakTerminalRouteDemand v : ℝ) / inst.fastSharing) : ℝ) := by
          have hρR : (0 : ℝ) < (ρNat : ℝ) := Nat.cast_pos.mpr hρpos
          rw [hρ]
          calc (inst.peakTerminalRouteDemand v : ℝ)
              = (ρNat : ℝ) * ((inst.peakTerminalRouteDemand v : ℝ) / (ρNat : ℝ)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hρR.le
        have hcn : inst.peakTerminalRouteDemand v ≤
            ρNat * Nat.ceil ((inst.peakTerminalRouteDemand v : ℝ) / inst.fastSharing) :=
          Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_mul]; exact hceil)
        have hcl : Nat.ceil ((inst.peakTerminalRouteDemand v : ℝ) / inst.fastSharing) ≤
            inst.clampedTermCharger x₁ p u + inst.clampedTermCharger x₁ p v := by
          rw [hcu, hcv, dominatedChargerBound_def]; omega
        calc ∑ r ∈ S ∩ inst.routesOf v, req r
            ≤ ρNat * Nat.ceil ((inst.peakTerminalRouteDemand v : ℝ) / inst.fastSharing) :=
              h1.trans hcn
          _ ≤ ρNat * (inst.clampedTermCharger x₁ p u + inst.clampedTermCharger x₁ p v) :=
              Nat.mul_le_mul_left ρNat hcl
          _ = _ := Nat.mul_add _ _ _
      have hu_not : u ∉ S'.biUnion inst.terminalsOf := fun hm ↦ by
        rcases Finset.mem_biUnion.mp hm with ⟨r, hrS', hur⟩
        exact (Finset.mem_sdiff.mp hrS').2 (hsub_uv (inst.mem_routesOf_iff.mpr hur))
      have hv_not : v ∉ S'.biUnion inst.terminalsOf := fun hm ↦ by
        rcases Finset.mem_biUnion.mp hm with ⟨r, hrS', hvr⟩
        exact (Finset.mem_sdiff.mp hrS').2 (inst.mem_routesOf_iff.mpr hvr)
      have h2 := Finset.sum_le_sum_of_subset
        (f := fun j ↦ ρNat * inst.clampedTermCharger x₁ p j)
        (show insert u (insert v (S'.biUnion inst.terminalsOf)) ⊆ S.biUnion inst.terminalsOf by
          intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk1
          · exact Finset.mem_biUnion.mpr
              ⟨r₀, hr₀S, inst.mem_routesOf_iff.mp (hsub_0u (inst.mem_routesOf_iff.mpr hj₀r₀))⟩
          · rcases Finset.mem_insert.mp hk1 with rfl | hk2
            · exact Finset.mem_biUnion.mpr ⟨r₀, hr₀S, inst.mem_routesOf_iff.mp hr₀v⟩
            · exact Finset.biUnion_subset_biUnion_of_subset_left inst.terminalsOf
                Finset.sdiff_subset hk2)
      rw [Finset.sum_insert (by simp [huv_ne, hu_not]), Finset.sum_insert hv_not] at h2
      dsimp only [S'] at hIH h2; omega

/-- Proposition 4.1 (`main_revision_arxiv.tex:387-392, 954-958`): imposing the
dominated-terminal charger bounds `(4)` is a valid dual reduction for the BFEP. -/
theorem prop_bound_dominated_terminals
    (hRho : ∃ ρNat : ℕ, 0 < ρNat ∧ inst.fastSharing = (ρNat : ℝ))
    (hInitZero : ∀ j, inst.initialState.termCharger j = 0)
    (hInvestEq : ∀ p j₁ j₂, inst.investCost p (Pi.single (.inr (.inl j₁)) 1) =
      inst.investCost p (Pi.single (.inr (.inl j₂)) 1))
    (hInvestNonneg : ∀ p j, 0 ≤ inst.investCost p (Pi.single (.inr (.inl j)) 1))
    (hMaintEq : ∀ p j₁ j₂, inst.maintCost p (Pi.single (.inr (.inl j₁)) 1) =
      inst.maintCost p (Pi.single (.inr (.inl j₂)) 1))
    (hOnRouteCost : ∀ p r j₁ j₂ t, j₁ ∈ inst.terminalsOf r → j₂ ∈ inst.terminalsOf r →
      inst.onRouteCost p r j₁ t = inst.onRouteCost p r j₂ t)
    {x : StrategicPlan R B I J K inst.numPeriods} (hx : inst.IsStrategicFeasible x) :
    ∃ x' : StrategicPlan R B I J K inst.numPeriods, inst.IsStrategicFeasible x' ∧
      inst.ImposesDominatedTerminalBounds x' ∧
      (∀ p y, inst.IsOperationalFeasible p (x p) y →
        ∃ y', inst.IsOperationalFeasible p (x' p) y' ∧
          inst.operationalCost p y'.toReal ≤ inst.operationalCost p y.toReal) ∧
      inst.bfepTotalCost x' ≤ inst.bfepTotalCost x := by
  classical
  obtain ⟨ρNat, hρpos, hρ⟩ := hRho
  obtain ⟨x₁, hx₁, hStep1, hInv₁, hMaint₁, hOp₁⟩ :=
    inst.step1_eliminate_dominated_under_cap hρ hInitZero hInvestEq hMaintEq hOnRouteCost hx
  let x₂ : StrategicPlan R B I J K inst.numPeriods :=
    fun p ↦ { x₁ p with termCharger := fun j ↦ inst.clampedTermCharger x₁ p j }
  have hx₁' := inst.isStrategicFeasible_iff.mp hx₁
  have hIncLe : ∀ p j, ((x₂ p).termCharger j : ℝ) - ((inst.prevState x₂ p).termCharger j : ℝ) ≤
      ((x₁ p).termCharger j : ℝ) - ((inst.prevState x₁ p).termCharger j : ℝ) := fun p j ↦ by
    have hm1 := (hx₁' p).2.2.1 j
    by_cases hp0 : p.1 = 0
    · simp only [prevState_def, hp0, ↓reduceDIte, hInitZero j, Nat.cast_zero, sub_zero, x₂]
      exact Nat.cast_le.mpr (inst.clampedTermCharger_le x₁ p j)
    · let pm : Fin inst.numPeriods := ⟨p.1 - 1, by omega⟩
      have hp1 : inst.prevState x₁ p = x₁ pm := by simp [prevState_def, hp0, pm]
      have hp2 : inst.prevState x₂ p = x₂ pm := by simp [prevState_def, hp0, pm]
      rw [hp1] at hm1; rw [hp1, hp2]; simp only [x₂, clampedTermCharger]
      split_ifs with h
      · set c := (Finset.univ.filter fun k ↦ inst.IsDominatedTerminal j k).inf' h
          inst.dominatedChargerBound
        have hr : ((min ((x₁ p).termCharger j) c + (x₁ pm).termCharger j : ℕ) : ℝ) ≤
            (((x₁ p).termCharger j + min ((x₁ pm).termCharger j) c : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega)
        rw [Nat.cast_add, Nat.cast_add] at hr; linarith
      · exact le_rfl
  have hInv₂ : ∀ p, inst.periodInvestCost x₂ p ≤ inst.periodInvestCost x₁ p := fun p ↦ by
    rw [periodInvestCost_apply, periodInvestCost_apply]
    have hd := linearMap_sub_eq_sum_termCharger (inst.investCost p)
      (u := (x₂ p).toRealVec - (inst.prevState x₂ p).toRealVec)
      (v := (x₁ p).toRealVec - (inst.prevState x₁ p).toRealVec) (fun idx hidx ↦ by
        simp only [Pi.sub_apply]; rcases idx with ⟨i, k⟩ | k | ⟨r, b⟩ | r | r
        · simp only [StrategicState.toRealVec_depotCharger, prevState_def, x₂]; split_ifs <;> rfl
        · exact absurd rfl (hidx k)
        · simp only [StrategicState.toRealVec_depotBeb, prevState_def, x₂]; split_ifs <;> rfl
        · simp only [StrategicState.toRealVec_onRouteBeb, prevState_def, x₂]; split_ifs <;> rfl
        · simp only [StrategicState.toRealVec_convBus, prevState_def, x₂]; split_ifs <;> rfl)
    have hnp : ∑ j : J, (((x₂ p).toRealVec - (inst.prevState x₂ p).toRealVec) (.inr (.inl j)) -
          ((x₁ p).toRealVec - (inst.prevState x₁ p).toRealVec) (.inr (.inl j))) *
        inst.investCost p (Pi.single (.inr (.inl j)) 1) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg
        (by simpa [Pi.sub_apply, StrategicState.toRealVec_termCharger] using
          sub_nonpos.mpr (hIncLe p j)) (hInvestNonneg p j)
    linarith
  have hMaint₂ : ∀ p, inst.maintCost p (x₂ p).toRealVec ≤ inst.maintCost p (x₁ p).toRealVec :=
    fun p ↦ inst.maintCost_mono p (x₂ p).toRealVec (x₁ p).toRealVec
      (strategicState_le_iff_toRealVec.mp ⟨fun _ _ ↦ le_rfl,
        fun j ↦ inst.clampedTermCharger_le x₁ p j, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl,
        fun _ ↦ le_rfl⟩)
  have hFeas₂ : inst.IsStrategicFeasible x₂ :=
    inst.isStrategicFeasible_of_termCharger hx₁ (fun p j ↦ inst.clampedTermCharger x₁ p j) hInv₂
      (fun p j ↦ by
        by_cases hp0 : p.1 = 0
        · simp [prevState_def, hp0, hInitZero j]
        · have hm : (x₁ ⟨p.1 - 1, by omega⟩).termCharger j ≤ (x₁ p).termCharger j := by
            simpa [prevState_def, hp0] using (hx₁' p).2.2.1 j
          simp only [prevState_def, hp0, ↓reduceDIte, clampedTermCharger]
          split_ifs <;> [exact min_le_min_right _ hm; exact hm])
      (fun p j ↦ (inst.clampedTermCharger_le x₁ p j).trans (hx₁.termCharger_le p j))
  have hBnd₂ : inst.ImposesDominatedTerminalBounds x₂ := fun j j' hj' p ↦
    inst.clampedTermCharger_le_bound x₁ p (inst.mem_dominatedTerminals_iff.mp hj')
  have hOp₂ : ∀ p y₁, inst.IsOperationalFeasible p (x₁ p) y₁ →
      ∃ y₂, inst.IsOperationalFeasible p (x₂ p) y₂ ∧
        inst.operationalCost p y₂.toReal ≤ inst.operationalCost p y₁.toReal := fun p y₁ hy₁ ↦ by
    choose wF hw_out hw_req hw_cap using fun t : ZMod inst.numIntervals ↦
      exists_bipartite_assignment inst.terminalsOf
        (fun r ↦ min (∑ j ∈ inst.terminalsOf r, y₁.wTilde r j t) (inst.demand p r t))
        (fun j ↦ ρNat * inst.clampedTermCharger x₁ p j)
        (inst.step2_hall_condition hρpos hρ hx₁ hStep1 hy₁ t)
    refine ⟨{ y₁ with wTilde := fun r j t ↦ wF t r j },
      inst.isOperationalFeasible_with_wTilde hy₁ hρ (hOnRouteCost p)
        (fun j ↦ inst.clampedTermCharger x₁ p j) (fun r j t ↦ wF t r j)
        (fun j t ↦ by rw [routesOf_def]; exact hw_cap t j) (fun r t ↦ ?_)
        (fun r t ↦ (hw_req t r).le.trans (min_le_left _ _)) (fun r j hj t ↦ hw_out t r j hj)⟩
    have hcast : ∑ j ∈ inst.terminalsOf r, (wF t r j : ℝ) =
        ((min (∑ j ∈ inst.terminalsOf r, y₁.wTilde r j t) (inst.demand p r t) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; exact congrArg (Nat.cast (R := ℝ)) (hw_req t r)
    rw [hcast]
    by_cases hle : ∑ j ∈ inst.terminalsOf r, y₁.wTilde r j t ≤ inst.demand p r t
    · rw [min_eq_left hle, Nat.cast_sum]
      have hd := (isOperationalConstraints_def inst p (x₁ p) y₁.toReal ▸
        (inst.isOperationalFeasible_iff.mp hy₁)).2.2.1 r t
      simpa only [OperationalVars.map_wTilde] using hd
    · rw [min_eq_right (le_of_not_ge hle)]
      have hwn : 0 ≤ ∑ b : B, ∑ s : Fin (inst.batteryCap b), y₁.toReal.w r b s t :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          simp only [OperationalVars.map_w]; exact Nat.cast_nonneg _
      have hwhn : 0 ≤ y₁.toReal.wHat r t := by
        simp only [OperationalVars.map_wHat]; exact Nat.cast_nonneg _
      linarith
  have hOpAll : ∀ p y, inst.IsOperationalFeasible p (x p) y →
      ∃ y₂, inst.IsOperationalFeasible p (x₂ p) y₂ ∧
        inst.operationalCost p y₂.toReal ≤ inst.operationalCost p y.toReal := fun p y hy ↦ by
    obtain ⟨y₁, hy₁, hc₁⟩ := hOp₁ p y hy; obtain ⟨y₂, hy₂, hc₂⟩ := hOp₂ p y₁ hy₁
    exact ⟨y₂, hy₂, hc₂.trans hc₁⟩
  have hTotal : inst.bfepTotalCost x₂ ≤ inst.bfepTotalCost x := by
    rw [bfepTotalCost_def, bfepTotalCost_def]
    refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_
      (EReal.coe_nonneg.mpr (pow_nonneg inst.discountFactor_pos.le _))
    rw [periodOperCost_def, periodOperCost_def]
    have hq : inst.operationalValue p (x₂ p) ≤ inst.operationalValue p (x p) := by
      rw [operationalValue_def (xp := x p)]; refine le_sInf ?_; rintro _ ⟨y, hy, rfl⟩
      obtain ⟨y₂, hy₂, hc⟩ := hOpAll p y hy
      exact (inst.operationalValue_le_cost hy₂).trans (EReal.coe_le_coe_iff.mpr hc)
    exact add_le_add (EReal.coe_le_coe_iff.mpr ((hInv₂ p).trans_eq (hInv₁ p)))
      (add_le_add (EReal.coe_le_coe_iff.mpr ((hMaint₂ p).trans_eq (hMaint₁ p))) hq)
  exact ⟨x₂, hFeas₂, hBnd₂, hOpAll, hTotal⟩

/-- Optimal-value corollary of Proposition 4.1 (`main_revision_arxiv.tex:387-392, 954-958`). -/
theorem bfepOptimalValue_eq_with_dominatedTerminalBounds
    (hRho : ∃ ρNat : ℕ, 0 < ρNat ∧ inst.fastSharing = (ρNat : ℝ))
    (hInitZero : ∀ j, inst.initialState.termCharger j = 0)
    (hInvestEq : ∀ p j₁ j₂, inst.investCost p (Pi.single (.inr (.inl j₁)) 1) =
      inst.investCost p (Pi.single (.inr (.inl j₂)) 1))
    (hInvestNonneg : ∀ p j, 0 ≤ inst.investCost p (Pi.single (.inr (.inl j)) 1))
    (hMaintEq : ∀ p j₁ j₂, inst.maintCost p (Pi.single (.inr (.inl j₁)) 1) =
      inst.maintCost p (Pi.single (.inr (.inl j₂)) 1))
    (hOnRouteCost : ∀ p r j₁ j₂ t, j₁ ∈ inst.terminalsOf r → j₂ ∈ inst.terminalsOf r →
      inst.onRouteCost p r j₁ t = inst.onRouteCost p r j₂ t) :
    sInf (inst.bfepTotalCost ''
        {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x}) =
      inst.bfepOptimalValue := by
  rw [bfepOptimalValue_def]
  refine le_antisymm ?_ (sInf_le_sInf fun _ ⟨x, ⟨hx, _⟩, h⟩ ↦ ⟨x, hx, h⟩)
  refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x', hx', hb', _, hle⟩ := inst.prop_bound_dominated_terminals
    hRho hInitZero hInvestEq hInvestNonneg hMaintEq hOnRouteCost hx
  exact (sInf_le (show inst.bfepTotalCost x' ∈ inst.bfepTotalCost ''
    {x | inst.IsStrategicFeasible x ∧ inst.ImposesDominatedTerminalBounds x} from
    ⟨x', ⟨hx', hb'⟩, rfl⟩)).trans hle

end TerminalDominance

end BFEPInstance

end Papers.arxiv_2508_05863
