module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Andrea Pietracaprina,
   Geppino Pucci, Francesco VisonÃ, "Fair Center Clustering in Sliding Windows",
   arXiv:2503.05260, https://arxiv.org/abs/2503.05260. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05260.Approximation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Working Memory and Running Time Bounds (Facts 1–2 and Repaired Theorems 2–3)

Formalizes Facts 1–2 and the repaired working-memory and running-time bounds of Section 3.2
(`sec-analysis`) of Ceccarello, Pietracaprina, Pucci, and Visonà, *"Fair Center Clustering in
Sliding Windows"* (`arXiv:2503.05260`):

* **Fact 1 (`fact1`)**: `|AV_{γ,t}| ≤ k + 1` and `|RV_{γ,t}| ≤ 2(k + 1)`.
* **Fact 2 (`fact2`)**: `|A_{γ,t}| ≤ 2(k + 1)(32 / δ)^{D_{W_t}}` literally with the
  current-window doubling dimension `D_{W_t}`.
* **Theorem 2 (`thm:space`, repaired)**: under the sharp repaired bound
  `D ≥ max_{t' ∈ W_t} D_{W_{t'}}`, proves `|R_{γ,t}| ≤ 4 k (k + 1) (32 / δ)^D` and total
  working memory `≤ 18 k^2 (log (dmax / dmin) / log (1 + β) + 3) (c / ε)^D` with
  `c = 32 (1 + β) (1 + 2α)`. (See `SpaceCounterexample.lean` for an unconditional Euclidean
  disproof showing that the literal current-window `D_{W_t}` bound in `main.tex:587-618` fails.)
* **Theorem 3 (`thm:time`, repaired)**: proves `Update` time
  `≤ 114 k^2 (log (dmax / dmin) / log (1 + β) + 3) (c / ε)^D` and `Query` time
  `≤ 9 k^2 (log (dmax / dmin) / log (1 + β) + 3) + T_alg ⌊8 k^2 (c / ε)^D⌋₊`.

## Main definitions

* `Papers.arxiv_2503_05260.windowPoints`: finite metric point set `{stream s | s ∈ W_t}` of
  the sliding window `W_t`.

## Main results

* `fact_validation_sizes`: **Fact 1 (`fact1`)**.
* `fact_coreset_attractors_card`: **Fact 2 (`fact2`)**.
* `coreset_reps_card_le`: per-guess coreset bound `|R_{γ,t}| ≤ 4 k (k + 1) (32 / δ)^D`.
* `guess_memSize_le`: per-guess working memory bound `≤ 18 k^2 (32 / δ)^D`.
* `theorem_space`: **Theorem 2 (`thm:space`, repaired)**.
* `theorem_time_update`: **Theorem 3 (`thm:time`, repaired — `Update` time)**.
* `theorem_time_query`: **Theorem 3 (`thm:time`, repaired — `Query` time)**.
-/

public section

namespace Papers.arxiv_2503_05260

/-! ### Suffix and eviction-dominance invariants for orphan counting -/

section OrphanBounds

/-- Combined suffix and eviction-dominance invariant for both `v`-attractors (`AV`) and
`c`-attractors (`A`), enabling a unified proof of both Fact 1 and Theorem 2. -/
private structure SuffixEvictionInv {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) (t : ℕ) : Prop where
  av_suffix : ∀ u w, 1 ≤ u → u ≤ w → w ≤ t →
    psiAt d col cap n k δ γ u = u → psiAt d col cap n k δ γ w = w →
    u ∈ (runGuess d col cap n k δ γ t).av → w ∈ (runGuess d col cap n k δ γ t).av
  av_evict_lt : ∀ v, 1 ≤ v → v ≤ t → psiAt d col cap n k δ γ v = v →
    v ∉ (runGuess d col cap n k δ γ t).av →
    ∀ x ∈ (runGuess d col cap n k δ γ t).rv, v < x
  a_suffix : ∀ u w, 1 ≤ u → u ≤ w → w ≤ t →
    phiAt d col cap n k δ γ u = u → phiAt d col cap n k δ γ w = w →
    u ∈ (runGuess d col cap n k δ γ t).a → w ∈ (runGuess d col cap n k δ γ t).a
  a_evict_lt : ∀ a, 1 ≤ a → a ≤ t → phiAt d col cap n k δ γ a = a →
    a ∉ (runGuess d col cap n k δ γ t).a →
    ∀ x ∈ (runGuess d col cap n k δ γ t).r, a < x

private lemma psiAt_mem_av_at_arrival {ι : Type*} {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    {x : ℕ} (hx : 1 ≤ x) :
    psiAt d col cap n k δ γ x ∈ (runGuess d col cap n k δ γ x).av := by
  classical
  cases x with
  | zero => omega
  | succ t =>
    set st := runGuess d col cap n k δ γ t
    set st1 := (expireState n (t + 1) st).1
    set valRes := updateValidationStep d k γ st1 (t + 1)
    set st2 := valRes.1
    have hinv := runGuess_invariant hself hsymm col cap hcap hn k hδ hγ t
    have hst3_av : (runGuess d col cap n k δ γ (t + 1)).av = st2.av := by
      rw [runGuess_succ]
      exact (updateCoresetStep_preserves_val d col cap δ γ st2 (t + 1)).1
    rw [hst3_av, psiAt_succ]
    change valRes.2.1 ∈ st2.av
    by_cases hEV : (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
        (fun _ ↦ Classical.propDecidable _) st1.av).Nonempty
    · obtain ⟨hst2_eq, hpsi_v⟩ := updateValidationStep_of_nonempty d k γ st1 (t + 1) hEV
      change valRes.2.1 ∈ valRes.1.av
      rw [hpsi_v, hst2_eq]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hEV)).1
    · obtain ⟨hst2_eq, hpsi_t1⟩ := updateValidationStep_of_empty d k γ st1 (t + 1) hEV
      change valRes.2.1 ∈ valRes.1.av
      rw [hpsi_t1, hst2_eq]
      let stAdd : GuessState :=
        { st1 with
            av := insert (t + 1) st1.av
            rv := insert (t + 1) st1.rv
            repV := Function.update st1.repV (t + 1) (some (t + 1)) }
      change t + 1 ∈ (cleanupState k stAdd).1.av
      have hcl := cleanupState_cases k stAdd
      dsimp only at hcl
      rw [hcl]
      by_cases h2 : stAdd.av.card = k + 2
      · simp only [h2, ↓reduceDIte]
        have hne : stAdd.av.Nonempty := Finset.card_pos.mp (by omega)
        have hmin_ne : t + 1 ≠ stAdd.av.min' hne := by
          intro hEq
          have hsub : st1.av.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have : stAdd.av.card = 1 := by change (insert (t + 1) st1.av).card = 1; simp [hempty]
            omega
          obtain ⟨w, hw⟩ := hsub
          have hw_le : w ≤ t := by
            have := (expireState_fields n (t + 1) st).1
            exact (mem_window_iff.mp (hinv.av_sub (Finset.erase_subset _ _ (this ▸ hw)))).2
          have hmin_le := Finset.min'_le stAdd.av w (Finset.mem_insert_of_mem hw)
          omega
        have hcard1 : (stAdd.av.erase (stAdd.av.min' hne)).card = k + 1 := by
          rw [Finset.card_erase_of_mem (Finset.min'_mem _ hne)]; omega
        simp only [hcard1, ↓reduceDIte]
        exact Finset.mem_erase.mpr ⟨hmin_ne, Finset.mem_insert_self _ _⟩
      · simp only [h2, ↓reduceDIte]
        by_cases h1 : stAdd.av.card = k + 1
        · simp only [h1, ↓reduceDIte]
          exact Finset.mem_insert_self _ _
        · simp only [h1, ↓reduceDIte]
          exact Finset.mem_insert_self _ _

private lemma phiAt_mem_a_at_arrival {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) {x : ℕ} (hx : 1 ≤ x) :
    phiAt d col cap n k δ γ x ∈ (runGuess d col cap n k δ γ x).a := by
  classical
  cases x with
  | zero => omega
  | succ t =>
    set st := runGuess d col cap n k δ γ t
    set st1 := (expireState n (t + 1) st).1
    set st2 := (updateValidationStep d k γ st1 (t + 1)).1
    set corRes := updateCoresetStep d col cap δ γ st2 (t + 1)
    rw [runGuess_succ, phiAt_succ]
    change corRes.2.1 ∈ corRes.1.a
    by_cases hE : (@Finset.filter ℕ (fun a ↦ d (t + 1) a ≤ δ * γ / 2)
        (fun _ ↦ Classical.propDecidable _) st2.a).Nonempty
    · obtain ⟨hphi_eq, hst3_a, _, _⟩ := updateCoresetStep_of_nonempty d col cap δ γ st2 (t + 1) hE
      rw [hst3_a, hphi_eq]
      exact (Finset.mem_filter.mp (pickMinColorAttractor_spec col st2.repsC _ hE (col (t + 1))).1).1
    · obtain ⟨hst3_eq, hphi_eq⟩ := updateCoresetStep_of_empty d col cap δ γ st2 (t + 1) hE
      rw [hst3_eq, hphi_eq]
      exact Finset.mem_insert_self _ _

private lemma runGuess_suffix_eviction {ι : Type*} {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (t : ℕ) :
    SuffixEvictionInv d col cap n k δ γ t := by
  classical
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ <;> omega
  | succ t ih =>
    set st := runGuess d col cap n k δ γ t
    set st1 := (expireState n (t + 1) st).1
    set valRes := updateValidationStep d k γ st1 (t + 1)
    set st2 := valRes.1
    set corRes := updateCoresetStep d col cap δ γ st2 (t + 1)
    set st3 := corRes.1
    have hinv1 := runGuess_invariant hself hsymm col cap hcap hn k hδ hγ (t + 1)
    have hrun : runGuess d col cap n k δ γ (t + 1) = st3 := runGuess_succ d col cap n k δ γ t
    have hexp_av : st1.av = st.av.erase (expiredPoint n (t + 1)) :=
      (expireState_fields n (t + 1) st).1
    have hexp_rv : st1.rv = st.rv.erase (expiredPoint n (t + 1)) :=
      (expireState_fields n (t + 1) st).2.1
    have hexp_a : st1.a = st.a.erase (expiredPoint n (t + 1)) :=
      (expireState_fields n (t + 1) st).2.2.1
    have hexp_r : st1.r = st.r.erase (expiredPoint n (t + 1)) :=
      (expireState_fields n (t + 1) st).2.2.2.1
    have hst3_av : st3.av = st2.av :=
      (updateCoresetStep_preserves_val d col cap δ γ st2 (t + 1)).1
    have hst3_rv : st3.rv = st2.rv :=
      (updateCoresetStep_preserves_val d col cap δ γ st2 (t + 1)).2.1
    have hval_trans :
        (∀ u, u ∈ st2.av → u ≤ t → u ∈ st1.av) ∧
        (∀ u w, u ∈ st2.av → u ≤ w → w ∈ st1.av → w ∈ st2.av) ∧
        (∀ v, v ∈ st1.av → v ∉ st2.av → ∀ x ∈ st2.rv, v < x) ∧
        (∀ x ∈ st2.rv, x = t + 1 ∨ x ∈ st1.rv) ∧
        (∀ u, u ∈ st2.a → u ∈ st1.a) ∧
        (∀ u w, u ∈ st2.a → u ≤ w → w ∈ st1.a → w ∈ st2.a) ∧
        (∀ a, a ∈ st1.a → a ∉ st2.a → ∀ x ∈ st2.r, a < x) ∧
        (∀ x ∈ st2.r, x ∈ st1.r) := by
      by_cases hEV : (@Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
          (fun _ ↦ Classical.propDecidable _) st1.av).Nonempty
      · obtain ⟨hst2_eq, _⟩ := updateValidationStep_of_nonempty d k γ st1 (t + 1) hEV
        have hav : st2.av = st1.av := by
          rw [show st2 = (updateValidationStep d k γ st1 (t + 1)).1 from rfl, hst2_eq]
        have ha : st2.a = st1.a := by
          rw [show st2 = (updateValidationStep d k γ st1 (t + 1)).1 from rfl, hst2_eq]
        have hr : st2.r = st1.r := by
          rw [show st2 = (updateValidationStep d k γ st1 (t + 1)).1 from rfl, hst2_eq]
        have hrv : ∀ x ∈ st2.rv, x = t + 1 ∨ x ∈ st1.rv := by
          intro x hx
          have hrv_eq := congrArg GuessState.rv hst2_eq
          rw [show st2.rv = (updateValidationStep d k γ st1 (t + 1)).1.rv from rfl, hrv_eq] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inl rfl
          · cases hrep : st1.repV _ with
            | none => rw [hrep] at hx'; exact Or.inr hx'
            | some old => rw [hrep] at hx'; exact Or.inr (Finset.erase_subset _ _ hx')
        refine ⟨fun u hu _ ↦ hav ▸ hu, fun _ w _ _ hw ↦ hav.symm ▸ hw,
          fun v hv hnot ↦ absurd (hav.symm ▸ hv) hnot, hrv,
          fun u hu ↦ ha ▸ hu, fun _ w _ _ hw ↦ ha.symm ▸ hw,
          fun a ha' hnot ↦ absurd (ha.symm ▸ ha') hnot, fun x hx ↦ hr ▸ hx⟩
      · obtain ⟨hst2_eq, _⟩ := updateValidationStep_of_empty d k γ st1 (t + 1) hEV
        let stAdd : GuessState :=
          { st1 with
              av := insert (t + 1) st1.av
              rv := insert (t + 1) st1.rv
              repV := Function.update st1.repV (t + 1) (some (t + 1)) }
        have hst2_cl : st2 = (cleanupState k stAdd).1 := hst2_eq
        have hcl := cleanupState_cases k stAdd
        dsimp only at hcl
        rw [hcl] at hst2_cl
        by_cases h2 : stAdd.av.card = k + 2
        · simp only [h2, ↓reduceDIte] at hst2_cl
          have hne2 : stAdd.av.Nonempty := Finset.card_pos.mp (by omega)
          let vOld := stAdd.av.min' hne2
          have hcard1 : (stAdd.av.erase (stAdd.av.min' hne2)).card = k + 1 := by
            rw [Finset.card_erase_of_mem (Finset.min'_mem _ hne2)]; omega
          simp only [hcard1, ↓reduceDIte] at hst2_cl
          have hne1 : (stAdd.av.erase vOld).Nonempty := Finset.card_pos.mp (by
            change 0 < (stAdd.av.erase (stAdd.av.min' hne2)).card; omega)
          let tMin := (stAdd.av.erase vOld).min' hne1
          have hvOld_lt : vOld < tMin := by
            have hmem := Finset.min'_mem _ hne1
            have hne' := (Finset.mem_erase.mp hmem).1
            have hle' := Finset.min'_le _ _ (Finset.mem_erase.mp hmem).2
            exact lt_of_le_of_ne hle' hne'.symm
          have hav : st2.av = stAdd.av.erase vOld := by rw [hst2_cl]
          have hrv : st2.rv = stAdd.rv.filter fun q ↦ tMin ≤ q := by rw [hst2_cl]
          have ha : st2.a = st1.a.filter fun q ↦ tMin ≤ q := by rw [hst2_cl]
          have hr : st2.r = st1.r.filter fun q ↦ tMin ≤ q := by rw [hst2_cl]
          refine ⟨fun u hu hut ↦ ?_, fun u w hu huw hw ↦ ?_, fun v hv hnot x hx ↦ ?_,
            fun x hx ↦ Finset.mem_insert.mp (Finset.mem_filter.mp (hrv ▸ hx)).1,
            fun u hu ↦ (Finset.mem_filter.mp (ha ▸ hu)).1,
            fun u w hu huw hw ↦ ha.symm ▸ Finset.mem_filter.mpr
              ⟨hw, (Finset.mem_filter.mp (ha ▸ hu)).2.trans huw⟩,
            fun a ha' hnot x hx ↦ ?_,
            fun x hx ↦ (Finset.mem_filter.mp (hr ▸ hx)).1⟩
          · exact (Finset.mem_insert.mp
              (Finset.erase_subset _ _ (hav ▸ hu))).resolve_left (by omega)
          · rw [hav]
            have hw_add : w ∈ stAdd.av := Finset.mem_insert_of_mem hw
            have hu_min : tMin ≤ u := Finset.min'_le _ u (hav ▸ hu)
            have hw_ne : w ≠ vOld := by omega
            exact Finset.mem_erase.mpr ⟨hw_ne, hw_add⟩
          · have hv_eq : v = vOld := by
              by_contra hne'
              exact hnot (hav.symm ▸ Finset.mem_erase.mpr ⟨hne', Finset.mem_insert_of_mem hv⟩)
            have hxtMin : tMin ≤ x := (Finset.mem_filter.mp (hrv ▸ hx)).2
            omega
          · have ha_lt : a < tMin := by
              by_contra hge; push Not at hge
              exact hnot (ha.symm ▸ Finset.mem_filter.mpr ⟨ha', hge⟩)
            have hxtMin : tMin ≤ x := (Finset.mem_filter.mp (hr ▸ hx)).2
            omega
        · simp only [h2, ↓reduceDIte] at hst2_cl
          by_cases h1 : stAdd.av.card = k + 1
          · simp only [h1, ↓reduceDIte] at hst2_cl
            have hne1 : stAdd.av.Nonempty := Finset.card_pos.mp (by omega)
            let tMin := stAdd.av.min' hne1
            have hav : st2.av = insert (t + 1) st1.av := by rw [hst2_cl]
            have hrv : st2.rv = stAdd.rv.filter fun q ↦ tMin ≤ q := by rw [hst2_cl]
            have ha : st2.a = st1.a.filter fun q ↦ tMin ≤ q := by rw [hst2_cl]
            have hr : st2.r = st1.r.filter fun q ↦ tMin ≤ q := by rw [hst2_cl]
            refine ⟨fun u hu hut ↦ (Finset.mem_insert.mp (hav ▸ hu)).resolve_left (by omega),
              fun _ w _ _ hw ↦ hav.symm ▸ Finset.mem_insert_of_mem hw,
              fun v hv hnot ↦ absurd (hav.symm ▸ Finset.mem_insert_of_mem hv) hnot,
              fun x hx ↦ Finset.mem_insert.mp (Finset.mem_filter.mp (hrv ▸ hx)).1,
              fun u hu ↦ (Finset.mem_filter.mp (ha ▸ hu)).1,
              fun u w hu huw hw ↦ ha.symm ▸ Finset.mem_filter.mpr
                ⟨hw, (Finset.mem_filter.mp (ha ▸ hu)).2.trans huw⟩,
              fun a ha' hnot x hx ↦ ?_,
              fun x hx ↦ (Finset.mem_filter.mp (hr ▸ hx)).1⟩
            · have ha_lt : a < tMin := by
                by_contra hge; push Not at hge
                exact hnot (ha.symm ▸ Finset.mem_filter.mpr ⟨ha', hge⟩)
              have hxtMin : tMin ≤ x := (Finset.mem_filter.mp (hr ▸ hx)).2
              omega
          · simp only [h1, ↓reduceDIte] at hst2_cl
            have hav : st2.av = insert (t + 1) st1.av := by rw [hst2_cl]
            have hrv : st2.rv = insert (t + 1) st1.rv := by rw [hst2_cl]
            have ha : st2.a = st1.a := by rw [hst2_cl]
            have hr : st2.r = st1.r := by rw [hst2_cl]
            refine ⟨fun u hu hut ↦ (Finset.mem_insert.mp (hav ▸ hu)).resolve_left (by omega),
              fun _ w _ _ hw ↦ hav.symm ▸ Finset.mem_insert_of_mem hw,
              fun v hv hnot ↦ absurd (hav.symm ▸ Finset.mem_insert_of_mem hv) hnot,
              fun x hx ↦ Finset.mem_insert.mp (hrv ▸ hx),
              fun u hu ↦ ha ▸ hu, fun _ w _ _ hw ↦ ha.symm ▸ hw,
              fun a ha' hnot ↦ absurd (ha.symm ▸ ha') hnot, fun x hx ↦ hr ▸ hx⟩
    have hcor_trans :
        (∀ u, u ∈ st3.a → u ≤ t → u ∈ st2.a) ∧
        (∀ u, u ∈ st2.a → u ∈ st3.a) ∧
        (∀ x ∈ st3.r, x = t + 1 ∨ x ∈ st2.r) := by
      by_cases hE : (@Finset.filter ℕ (fun a ↦ d (t + 1) a ≤ δ * γ / 2)
          (fun _ ↦ Classical.propDecidable _) st2.a).Nonempty
      · obtain ⟨_, hst3_a, hov, hnoov⟩ :=
          updateCoresetStep_of_nonempty d col cap δ γ st2 (t + 1) hE
        refine ⟨fun u hu _ ↦ hst3_a ▸ hu, fun u hu ↦ hst3_a.symm ▸ hu, fun x hx ↦ ?_⟩
        by_cases hOv : cap (col (t + 1)) < (@Finset.filter ℕ (fun q ↦ col q = col (t + 1))
            (fun _ ↦ Classical.propDecidable _)
            (insert (t + 1) (st2.repsC (pickMinColorAttractor col st2.repsC _ hE
              (col (t + 1)))))).card
        · obtain ⟨hr, _⟩ := hov hOv
          exact Finset.mem_insert.mp (Finset.erase_subset _ _ (hr ▸ hx))
        · obtain ⟨hr, _⟩ := hnoov hOv
          exact Finset.mem_insert.mp (hr ▸ hx)
      · obtain ⟨hst3_eq, _⟩ := updateCoresetStep_of_empty d col cap δ γ st2 (t + 1) hE
        have ha : st3.a = insert (t + 1) st2.a := by simp [st3, corRes, hst3_eq]
        have hr : st3.r = insert (t + 1) st2.r := by simp [st3, corRes, hst3_eq]
        refine ⟨fun u hu hut ↦ (Finset.mem_insert.mp (ha ▸ hu)).resolve_left (by omega),
          fun u hu ↦ ha.symm ▸ Finset.mem_insert_of_mem hu,
          fun x hx ↦ Finset.mem_insert.mp (hr ▸ hx)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u w hu huw hwt hpsiu hpsiw hu_av
      rw [hrun] at hu_av ⊢
      by_cases hwt1 : w = t + 1
      · subst hwt1
        have hmem := psiAt_mem_av_at_arrival hself hsymm col cap hcap hn k hδ hγ (Nat.succ_pos t)
        rw [hpsiw, hrun] at hmem
        exact hmem
      · have hwt' : w ≤ t := by omega
        have hu1 : u ∈ st1.av := hval_trans.1 u (hst3_av ▸ hu_av) (by omega)
        have hu_st : u ∈ st.av := Finset.erase_subset _ _ (hexp_av ▸ hu1)
        have hw_st : w ∈ st.av := ih.av_suffix u w hu huw hwt' hpsiu hpsiw hu_st
        have hu_gt : expiredPoint n (t + 1) < u :=
          expiredPoint_lt_of_mem_window_succ (hinv1.av_sub (hrun ▸ hu_av))
        have hw1 : w ∈ st1.av := hexp_av.symm ▸ Finset.mem_erase.mpr ⟨by omega, hw_st⟩
        exact hst3_av.symm ▸ hval_trans.2.1 u w (hst3_av ▸ hu_av) huw hw1
    · intro v hv hvt hpsiv hv_not x hx
      rw [hrun] at hv_not hx
      have hv_ne_t1 : v ≠ t + 1 := by
        intro hEq; subst hEq
        have hmem := psiAt_mem_av_at_arrival hself hsymm col cap hcap hn k hδ hγ (Nat.succ_pos t)
        rw [hpsiv, hrun] at hmem
        exact hv_not hmem
      have hvt' : v ≤ t := by omega
      have hx2 : x ∈ st2.rv := hst3_rv ▸ hx
      by_cases hv_st : v ∈ st.av
      · by_cases hv1 : v ∈ st1.av
        · exact hval_trans.2.2.1 v hv1 (fun h ↦ hv_not (hst3_av.symm ▸ h)) x hx2
        · have hv_exp : v = expiredPoint n (t + 1) := by
            by_contra hne
            exact hv1 (hexp_av.symm ▸ Finset.mem_erase.mpr ⟨hne, hv_st⟩)
          rw [hv_exp]
          exact expiredPoint_lt_of_mem_window_succ (hinv1.rv_sub (hrun ▸ hx))
      · rcases hval_trans.2.2.2.1 x hx2 with rfl | hx1
        · omega
        · exact ih.av_evict_lt v hv hvt' hpsiv hv_st x (Finset.erase_subset _ _ (hexp_rv ▸ hx1))
    · intro u w hu huw hwt hphiu hphiw hu_a
      rw [hrun] at hu_a ⊢
      by_cases hwt1 : w = t + 1
      · subst hwt1
        have hmem := phiAt_mem_a_at_arrival d col cap n k δ γ (Nat.succ_pos t)
        rw [hphiw, hrun] at hmem
        exact hmem
      · have hwt' : w ≤ t := by omega
        have hu2 : u ∈ st2.a := hcor_trans.1 u hu_a (by omega)
        have hu1 : u ∈ st1.a := hval_trans.2.2.2.2.1 u hu2
        have hu_st : u ∈ st.a := Finset.erase_subset _ _ (hexp_a ▸ hu1)
        have hw_st : w ∈ st.a := ih.a_suffix u w hu huw hwt' hphiu hphiw hu_st
        have hu_gt : expiredPoint n (t + 1) < u :=
          expiredPoint_lt_of_mem_window_succ (hinv1.a_sub (hrun ▸ hu_a))
        have hw1 : w ∈ st1.a := hexp_a.symm ▸ Finset.mem_erase.mpr ⟨by omega, hw_st⟩
        exact hcor_trans.2.1 w (hval_trans.2.2.2.2.2.1 u w hu2 huw hw1)
    · intro a ha hat hphia ha_not x hx
      rw [hrun] at ha_not hx
      have ha_ne_t1 : a ≠ t + 1 := by
        intro hEq; subst hEq
        have hmem := phiAt_mem_a_at_arrival d col cap n k δ γ (Nat.succ_pos t)
        rw [hphia, hrun] at hmem
        exact ha_not hmem
      have hat' : a ≤ t := by omega
      have ha_not2 : a ∉ st2.a := fun h ↦ ha_not (hcor_trans.2.1 a h)
      rcases hcor_trans.2.2 x hx with rfl | hx2
      · omega
      · by_cases ha_st : a ∈ st.a
        · by_cases ha1 : a ∈ st1.a
          · exact hval_trans.2.2.2.2.2.2.1 a ha1 ha_not2 x hx2
          · have ha_exp : a = expiredPoint n (t + 1) := by
              by_contra hne
              exact ha1 (hexp_a.symm ▸ Finset.mem_erase.mpr ⟨hne, ha_st⟩)
            rw [ha_exp]
            exact expiredPoint_lt_of_mem_window_succ (hinv1.r_sub (hrun ▸ hx))
        · exact ih.a_evict_lt a ha hat' hphia ha_st x
            (Finset.erase_subset _ _ (hexp_r ▸ hval_trans.2.2.2.2.2.2.2 x hx2))

/-- **Fact 1 (`fact1`)**: at every time `t`, `|AV_{γ,t}| ≤ k + 1` and `|RV_{γ,t}| ≤ 2(k + 1)`. -/
theorem fact_validation_sizes {ι : Type*} {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (t : ℕ) :
    (runGuess d col cap n k δ γ t).av.card ≤ k + 1 ∧
      (runGuess d col cap n k δ γ t).rv.card ≤ 2 * (k + 1) := by
  classical
  have hinv := runGuess_invariant hself hsymm col cap hcap hn k hδ hγ t
  have hse := runGuess_suffix_eviction hself hsymm col cap hcap hn k hδ hγ t
  refine ⟨hinv.av_card_le, ?_⟩
  set st := runGuess d col cap n k δ γ t
  set ψ := psiAt d col cap n k δ γ
  have hrv_card : st.rv.card = (st.rv.image ψ).card :=
    (Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ hEq ↦ hinv.rv_inj_psi u₁ hu₁ u₂ hu₂ hEq).symm
  let orphV : Finset ℕ := (st.rv.image ψ).filter fun v ↦ v ∉ st.av
  have himg_sub : st.rv.image ψ ⊆ st.av ∪ orphV := by
    intro v hv
    by_cases hvav : v ∈ st.av
    · exact Finset.mem_union_left _ hvav
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hvav⟩)
  have horph_le : orphV.card ≤ k + 1 := by
    by_cases hne : orphV.Nonempty
    · let uMin := orphV.min' hne
      let uMax := orphV.max' hne
      have huMin_mem : uMin ∈ orphV := Finset.min'_mem _ hne
      have huMax_mem : uMax ∈ orphV := Finset.max'_mem _ hne
      obtain ⟨x, hxrv, hpsix⟩ := Finset.mem_image.mp (Finset.mem_filter.mp huMin_mem).1
      have hxW : x ∈ window n t := hinv.rv_sub hxrv
      have hx_pos : 1 ≤ x := pos_of_mem_window hxW
      have hspec_orph : ∀ w ∈ orphV, 1 ≤ w ∧ w ≤ t ∧ ψ w = w ∧ w ∉ st.av := by
        intro w hw
        obtain ⟨himg, hnot⟩ := Finset.mem_filter.mp hw
        obtain ⟨y, hyrv, rfl⟩ := Finset.mem_image.mp himg
        have hyW := hinv.rv_sub hyrv
        have hs := hinv.psi_spec y (pos_of_mem_window hyW) (mem_window_iff.mp hyW).2
        exact ⟨hs.1, hs.2.1.trans (mem_window_iff.mp hyW).2, hs.2.2.2, hnot⟩
      have huMax_spec := hspec_orph uMax huMax_mem
      have huMax_lt_x : uMax < x :=
        hse.av_evict_lt uMax huMax_spec.1 huMax_spec.2.1 huMax_spec.2.2.1 huMax_spec.2.2.2 x hxrv
      have huMin_av_x : uMin ∈ (runGuess d col cap n k δ γ x).av := by
        rw [← hpsix]
        exact psiAt_mem_av_at_arrival hself hsymm col cap hcap hn k hδ hγ hx_pos
      have hse_x := runGuess_suffix_eviction hself hsymm col cap hcap hn k hδ hγ x
      have hinv_x := runGuess_invariant hself hsymm col cap hcap hn k hδ hγ x
      have hsub_x : orphV ⊆ (runGuess d col cap n k δ γ x).av := by
        intro w hw
        have hw_spec := hspec_orph w hw
        have huMin_spec := hspec_orph uMin huMin_mem
        have h1 : uMin ≤ w := Finset.min'_le _ w hw
        have h2 : w ≤ uMax := Finset.le_max' _ w hw
        exact hse_x.av_suffix uMin w huMin_spec.1 h1 (by omega)
          huMin_spec.2.2.1 hw_spec.2.2.1 huMin_av_x
      exact (Finset.card_le_card hsub_x).trans hinv_x.av_card_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have h1 : (st.rv.image ψ).card ≤ st.av.card + orphV.card :=
    (Finset.card_le_card himg_sub).trans (Finset.card_union_le _ _)
  have hav_le : st.av.card ≤ k + 1 := hinv.av_card_le
  omega

end OrphanBounds

/-! ### Fact 2 and Repaired Theorems 2 and 3 -/

section SpaceAndTimeBounds

/-- The finite metric point set `{stream s | s ∈ W_t}` active in the sliding window `W_t`. -/
@[nolint defsWithUnderscore]
noncomputable def windowPoints {X : Type*} (stream : ℕ → X) (n t : ℕ) : Finset X := by
  classical
  exact (window n t).image stream

/-- Membership characterization for `windowPoints`. -/
theorem mem_windowPoints_iff {X : Type*} {stream : ℕ → X} {n t : ℕ} {p : X} :
    p ∈ windowPoints stream n t ↔ ∃ s ∈ window n t, stream s = p := by
  classical
  simp [windowPoints]

/-- **Fact 2 (`fact2`)**: for any stream in a pseudometric space `X` with `0 < δ ≤ 16` and `γ > 0`,
at every time `t` the number of active `c`-attractors satisfies
`|A_{γ,t}| ≤ 2(k + 1)(32 / δ)^{D_{W_t}}`, where `D_{W_t}` is the doubling dimension of the
current window `W_t`. -/
theorem fact_coreset_attractors_card {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (stream : ℕ → X) (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {δ γ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 16) (hγ : 0 < γ) (t : ℕ) :
    let d : ℕ → ℕ → ℝ := fun u v ↦ dist (stream u) (stream v)
    ((runGuess d col cap n k δ γ t).a.card : ℝ) ≤
      2 * (k + 1 : ℝ) * (32 / δ) ^ doublingDim (windowPoints stream n t) := by
  classical
  intro d
  set W_t := windowPoints stream n t
  have hself : ∀ x, d x x = 0 := fun x ↦ dist_self (stream x)
  have hsymm : ∀ x y, d x y = d y x := fun x y ↦ dist_comm (stream x) (stream y)
  have htri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z ↦ dist_triangle _ _ _
  have hinv := runGuess_invariant hself hsymm col cap hcap hn k hδ0.le hγ.le t
  have hfact1 := fact_validation_sizes hself hsymm col cap hcap hn k hδ0.le hγ.le t
  set st := runGuess d col cap n k δ γ t
  have hcov : st.a ⊆ st.rv.biUnion fun x ↦ st.a.filter fun a ↦ d x a ≤ 4 * γ := by
    intro a ha
    have hrel := hinv.all_relevant a (Or.inr (Or.inr (Or.inl ha)))
    obtain ⟨x, hxrv, hpsix, _⟩ := hinv.rv_covers a hrel
    have haW := hinv.a_sub ha
    have hxW := hinv.rv_sub hxrv
    have hda := (hinv.psi_spec a (pos_of_mem_window haW) (mem_window_iff.mp haW).2).2.2.1
    have hdx := (hinv.psi_spec x (pos_of_mem_window hxW) (mem_window_iff.mp hxW).2).2.2.1
    have hdist : d x a ≤ 4 * γ := by
      have h1 : d x a ≤ d x (psiAt d col cap n k δ γ a) + d (psiAt d col cap n k δ γ a) a :=
        htri _ _ _
      rw [hsymm (psiAt d col cap n k δ γ a) a] at h1
      rw [hpsix] at hdx
      linarith
    exact Finset.mem_biUnion.mpr ⟨x, hxrv, Finset.mem_filter.mpr ⟨ha, hdist⟩⟩
  have hball_le : ∀ x ∈ st.rv,
      (((st.a.filter fun a ↦ d x a ≤ 4 * γ).card : ℝ)) ≤ (32 / δ) ^ doublingDim W_t := by
    intro x hxrv
    let Ax : Finset ℕ := st.a.filter fun a ↦ d x a ≤ 4 * γ
    let Y : Finset X := Ax.image stream
    have hinj : Set.InjOn stream (Ax : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ hEq
      by_contra hne
      have hgt := hinv.a_pairwise a₁ (Finset.mem_filter.mp ha₁).1
        a₂ (Finset.mem_filter.mp ha₂).1 hne
      have hzero : d a₁ a₂ = 0 := by simp [d, hEq]
      have hpos : 0 < δ * γ / 2 := by positivity
      linarith
    have hcard_eq : Ax.card = Y.card := (Finset.card_image_of_injOn hinj).symm
    have hYW : Y ⊆ W_t := by
      intro y hy
      obtain ⟨a, haAx, rfl⟩ := Finset.mem_image.mp hy
      exact mem_windowPoints_iff.mpr ⟨a, hinv.a_sub (Finset.mem_filter.mp haAx).1, rfl⟩
    have hxW : stream x ∈ W_t := mem_windowPoints_iff.mpr ⟨x, hinv.rv_sub hxrv, rfl⟩
    have hRatio : 1 ≤ 2 * (4 * γ) / (δ * γ / 2) := by
      have hsimp : 2 * (4 * γ) / (δ * γ / 2) = 16 / δ := by field_simp; ring
      rw [hsimp, one_le_div hδ0]
      exact hδ16
    have hBall : ∀ y ∈ Y, dist (stream x) y ≤ 4 * γ := by
      intro y hy
      obtain ⟨a, haAx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp haAx).2
    have hSep : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → δ * γ / 2 < dist y₁ y₂ := by
      intro y₁ hy₁ y₂ hy₂ hne
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hy₂
      have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg stream h)
      exact hinv.a_pairwise a₁ (Finset.mem_filter.mp ha₁).1
        a₂ (Finset.mem_filter.mp ha₂).1 ha_ne
    have hpack := doubling_packing_card_le (hasDoublingDim_doublingDim W_t) hYW hxW
      (by positivity : 0 < 4 * γ) (by positivity : 0 < δ * γ / 2) hRatio hBall hSep
    have hratio4 : 4 * (4 * γ) / (δ * γ / 2) = 32 / δ := by field_simp; ring
    rw [hratio4] at hpack
    simpa only [Ax, hcard_eq] using hpack
  have h1 : (st.a.card : ℝ) ≤ ∑ x ∈ st.rv, ((st.a.filter fun a ↦ d x a ≤ 4 * γ).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have h2 : ∑ x ∈ st.rv, ((st.a.filter fun a ↦ d x a ≤ 4 * γ).card : ℝ) ≤
      ∑ _x ∈ st.rv, (32 / δ) ^ doublingDim W_t :=
    Finset.sum_le_sum hball_le
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hrv_cast : (st.rv.card : ℝ) ≤ 2 * (k + 1 : ℝ) := by exact_mod_cast hfact1.2
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hrv_cast (by positivity))

/-- Per-guess coreset cardinality bound (`|R_{γ,t}| ≤ 2 k · k' = 4 k (k + 1) (32 / δ)^D`)
under the repaired doubling-dimension bound `D` uniform over all windows `W_{t'}` with
`t' ∈ window n t`. -/
theorem coreset_reps_card_le {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι]
    (stream : ℕ → X) (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) {δ γ D : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 16) (hγ : 0 < γ)
    {t : ℕ} (hD : ∀ t' ∈ window n t, doublingDim (windowPoints stream n t') ≤ D) :
    let k := ∑ i : ι, cap i
    let d : ℕ → ℕ → ℝ := fun u v ↦ dist (stream u) (stream v)
    ((runGuess d col cap n k δ γ t).r.card : ℝ) ≤
      4 * (k : ℝ) * (k + 1 : ℝ) * (32 / δ) ^ D := by
  classical
  intro k d
  have hself : ∀ x, d x x = 0 := fun x ↦ dist_self (stream x)
  have hsymm : ∀ x y, d x y = d y x := fun x y ↦ dist_comm (stream x) (stream y)
  have hinv := runGuess_invariant hself hsymm col cap hcap hn k hδ0.le hγ.le t
  have hse := runGuess_suffix_eviction hself hsymm col cap hcap hn k hδ0.le hγ.le t
  set st := runGuess d col cap n k δ γ t
  set φ := phiAt d col cap n k δ γ
  have hbase_ge : (1 : ℝ) ≤ 32 / δ := by rw [one_le_div hδ0]; linarith
  have hper_a : ∀ a ∈ st.r.image φ, (st.r.filter fun x ↦ φ x = a).card ≤ k := by
    intro a ha
    obtain ⟨x₀, hx₀r, rfl⟩ := Finset.mem_image.mp ha
    have hx₀W := hinv.r_sub hx₀r
    have hsp := hinv.phi_spec x₀ (pos_of_mem_window hx₀W) (mem_window_iff.mp hx₀W).2
    have hpart : (st.r.filter fun x ↦ φ x = φ x₀) ⊆
        Finset.univ.biUnion fun i : ι ↦ st.r.filter fun x ↦ φ x = φ x₀ ∧ col x = i := by
      intro x hx
      obtain ⟨hxr, hxphi⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr
        ⟨col x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hxr, hxphi, rfl⟩⟩
    have hle1 := (Finset.card_le_card hpart).trans Finset.card_biUnion_le
    refine hle1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact (hinv.r_top_ki (φ x₀) hsp.1 (hsp.2.1.trans (mem_window_iff.mp hx₀W).2) i).1
  let orphA : Finset ℕ := (st.r.image φ).filter fun a ↦ a ∉ st.a
  have hcov_r : st.r ⊆ (st.r.image φ).biUnion fun a ↦ st.r.filter fun x ↦ φ x = a := by
    intro x hxr
    exact Finset.mem_biUnion.mpr ⟨φ x, Finset.mem_image_of_mem φ hxr,
      Finset.mem_filter.mpr ⟨hxr, rfl⟩⟩
  have hr_le : st.r.card ≤ (st.r.image φ).card * k := by
    have h1 := (Finset.card_le_card hcov_r).trans Finset.card_biUnion_le
    have h2 : ∑ a ∈ st.r.image φ, (st.r.filter fun x ↦ φ x = a).card ≤
        ∑ _a ∈ st.r.image φ, k := Finset.sum_le_sum hper_a
    rw [Finset.sum_const, smul_eq_mul] at h2
    exact h1.trans h2
  have himg_le : (st.r.image φ).card ≤ st.a.card + orphA.card := by
    have hsub : st.r.image φ ⊆ st.a ∪ orphA := by
      intro a ha
      by_cases haa : a ∈ st.a
      · exact Finset.mem_union_left _ haa
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, haa⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have ha_le : (st.a.card : ℝ) ≤ 2 * (k + 1 : ℝ) * (32 / δ) ^ D := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have : st.a = ∅ := by simp [st]
      rw [this]; simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
    · have hfact2 := fact_coreset_attractors_card stream col cap hcap hn k hδ0 hδ16 hγ t
      have hDt := hD t (self_mem_window hn ht)
      exact hfact2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hbase_ge hDt) (by positivity))
  have horph_le : (orphA.card : ℝ) ≤ 2 * (k + 1 : ℝ) * (32 / δ) ^ D := by
    by_cases hne : orphA.Nonempty
    · let uMin := orphA.min' hne
      let uMax := orphA.max' hne
      have huMin_mem : uMin ∈ orphA := Finset.min'_mem _ hne
      have huMax_mem : uMax ∈ orphA := Finset.max'_mem _ hne
      obtain ⟨x, hxr, hphix⟩ := Finset.mem_image.mp (Finset.mem_filter.mp huMin_mem).1
      have hxW : x ∈ window n t := hinv.r_sub hxr
      have hx_pos : 1 ≤ x := pos_of_mem_window hxW
      have hspec_orph : ∀ w ∈ orphA, 1 ≤ w ∧ w ≤ t ∧ φ w = w ∧ w ∉ st.a := by
        intro w hw
        obtain ⟨himg, hnot⟩ := Finset.mem_filter.mp hw
        obtain ⟨y, hyr, rfl⟩ := Finset.mem_image.mp himg
        have hyW := hinv.r_sub hyr
        have hs := hinv.phi_spec y (pos_of_mem_window hyW) (mem_window_iff.mp hyW).2
        exact ⟨hs.1, hs.2.1.trans (mem_window_iff.mp hyW).2, hs.2.2.2, hnot⟩
      have huMax_spec := hspec_orph uMax huMax_mem
      have huMax_lt_x : uMax < x :=
        hse.a_evict_lt uMax huMax_spec.1 huMax_spec.2.1 huMax_spec.2.2.1 huMax_spec.2.2.2 x hxr
      have huMin_a_x : uMin ∈ (runGuess d col cap n k δ γ x).a := by
        rw [← hphix]
        exact phiAt_mem_a_at_arrival d col cap n k δ γ hx_pos
      have hse_x := runGuess_suffix_eviction hself hsymm col cap hcap hn k hδ0.le hγ.le x
      have hsub_x : orphA ⊆ (runGuess d col cap n k δ γ x).a := by
        intro w hw
        have hw_spec := hspec_orph w hw
        have huMin_spec := hspec_orph uMin huMin_mem
        have h1 : uMin ≤ w := Finset.min'_le _ w hw
        have h2 : w ≤ uMax := Finset.le_max' _ w hw
        exact hse_x.a_suffix uMin w huMin_spec.1 h1 (by omega)
          huMin_spec.2.2.1 hw_spec.2.2.1 huMin_a_x
      have hfact2_x := fact_coreset_attractors_card stream col cap hcap hn k hδ0 hδ16 hγ x
      have hDx := hD x hxW
      have hcard_x : (orphA.card : ℝ) ≤ ((runGuess d col cap n k δ γ x).a.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_x
      exact hcard_x.trans (hfact2_x.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hbase_ge hDx) (by positivity)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  have hr_cast : (st.r.card : ℝ) ≤ ((st.a.card : ℝ) + (orphA.card : ℝ)) * (k : ℝ) := by
    have h1 : st.r.card ≤ (st.a.card + orphA.card) * k :=
      hr_le.trans (Nat.mul_le_mul_right k himg_le)
    exact_mod_cast h1
  have hsum : (st.a.card : ℝ) + (orphA.card : ℝ) ≤ 4 * (k + 1 : ℝ) * (32 / δ) ^ D := by
    linarith
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc
    (st.r.card : ℝ) ≤ ((st.a.card : ℝ) + (orphA.card : ℝ)) * (k : ℝ) := hr_cast
    _ ≤ (4 * (k + 1 : ℝ) * (32 / δ) ^ D) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hsum hk_nonneg
    _ = 4 * (k : ℝ) * (k + 1 : ℝ) * (32 / δ) ^ D := by ring

private lemma sum_cap_pos {ι : Type*} [Fintype ι] [Nonempty ι] {cap : ι → ℕ}
    (hcap : ∀ i, 0 < cap i) : 1 ≤ ∑ i : ι, cap i := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hle : cap i0 ≤ ∑ i : ι, cap i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
  have := hcap i0
  omega

/-- Per-guess working memory bound `memSize ≤ 18 k^2 (32 / δ)^D`. -/
theorem guess_memSize_le {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]
    (stream : ℕ → X) (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) {δ γ D : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 16) (hγ : 0 < γ) (hD0 : 0 ≤ D)
    {t : ℕ} (hD : ∀ t' ∈ window n t, doublingDim (windowPoints stream n t') ≤ D) :
    let k := ∑ i : ι, cap i
    let d : ℕ → ℕ → ℝ := fun u v ↦ dist (stream u) (stream v)
    ((runGuess d col cap n k δ γ t).memSize : ℝ) ≤ 18 * (k : ℝ) ^ 2 * (32 / δ) ^ D := by
  classical
  intro k d
  have hk_pos : 1 ≤ k := sum_cap_pos hcap
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
  have hself : ∀ x, d x x = 0 := fun x ↦ dist_self (stream x)
  have hsymm : ∀ x y, d x y = d y x := fun x y ↦ dist_comm (stream x) (stream y)
  have hf1 := fact_validation_sizes hself hsymm col cap hcap hn k hδ0.le hγ.le t
  have hr := coreset_reps_card_le stream col cap hcap hn hδ0 hδ16 hγ hD
  have hbase_ge : (1 : ℝ) ≤ 32 / δ := by rw [one_le_div hδ0]; linarith
  have hpow_ge1 : (1 : ℝ) ≤ (32 / δ) ^ D := Real.one_le_rpow hbase_ge hD0
  have ha : ((runGuess d col cap n k δ γ t).a.card : ℝ) ≤ 2 * (k + 1 : ℝ) * (32 / δ) ^ D := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have : (runGuess d col cap n k δ γ 0).a = ∅ := by simp
      rw [this]; simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
    · have hf2 := fact_coreset_attractors_card stream col cap hcap hn k hδ0 hδ16 hγ t
      exact hf2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hbase_ge (hD t (self_mem_window hn ht))) (by positivity))
  have hav : ((runGuess d col cap n k δ γ t).av.card : ℝ) ≤ (k + 1 : ℝ) := by
    exact_mod_cast hf1.1
  have hrv : ((runGuess d col cap n k δ γ t).rv.card : ℝ) ≤ 2 * (k + 1 : ℝ) := by
    exact_mod_cast hf1.2
  have hmem : ((runGuess d col cap n k δ γ t).memSize : ℝ) =
      ((runGuess d col cap n k δ γ t).av.card : ℝ) +
      ((runGuess d col cap n k δ γ t).rv.card : ℝ) +
      ((runGuess d col cap n k δ γ t).a.card : ℝ) +
      ((runGuess d col cap n k δ γ t).r.card : ℝ) := by
    rw [GuessState.memSize_eq_card_sum]; push_cast; rfl
  rw [hmem]
  have h1 : (k + 1 : ℝ) ≤ 2 * (k : ℝ) ^ 2 * (32 / δ) ^ D := by nlinarith
  have h2 : 2 * (k + 1 : ℝ) * (32 / δ) ^ D ≤ 4 * (k : ℝ) ^ 2 * (32 / δ) ^ D := by
    have : 2 * (k + 1 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h3 : 4 * (k : ℝ) * (k + 1 : ℝ) * (32 / δ) ^ D ≤ 8 * (k : ℝ) ^ 2 * (32 / δ) ^ D := by
    have : 4 * (k : ℝ) * (k + 1 : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  nlinarith

private lemma delta_param_props {β ε α : ℝ} (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα : 0 ≤ α) :
    let δ := ε / ((1 + β) * (1 + 2 * α))
    let c := 32 * (1 + β) * (1 + 2 * α)
    0 < δ ∧ δ ≤ 16 ∧ 32 / δ = c / ε := by
  intro δ c
  have hden : 0 < (1 + β) * (1 + 2 * α) := by nlinarith
  have hδ0 : 0 < δ := div_pos hε0 hden
  have hδ16 : δ ≤ 16 := by
    have h1 : 1 ≤ (1 + β) * (1 + 2 * α) := by nlinarith
    have h2 : δ ≤ ε := div_le_self hε0.le h1
    linarith
  have hratio : 32 / δ = c / ε := by simp only [δ, c]; field_simp
  exact ⟨hδ0, hδ16, hratio⟩

/-- **Theorem 2 (`thm:space`, repaired)**: under the parameter configuration of Theorem 1
(`δ = ε / ((1 + β)(1 + 2α))`, `c = 32(1 + β)(1 + 2α)`), if `D ≥ 0` uniformly bounds the doubling
dimension of all recent windows `W_{t'}` for `t' ∈ W_t`, then the total working memory across all
guesses `γ ∈ Γ` is at most `18 k^2 (log (dmax / dmin) / log (1 + β) + 3) (c / ε)^D`. -/
theorem theorem_space {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]
    (stream : ℕ → X) (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n t : ℕ} (hn : 0 < n)
    {dmin dmax β ε α D : ℝ} (hdmin : 0 < dmin) (hdle : dmin ≤ dmax)
    (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 ≤ α) (hD0 : 0 ≤ D)
    (hD : ∀ t' ∈ window n t, doublingDim (windowPoints stream n t') ≤ D) :
    let k := ∑ i : ι, cap i
    let δ := ε / ((1 + β) * (1 + 2 * α))
    let c := 32 * (1 + β) * (1 + 2 * α)
    let d : ℕ → ℕ → ℝ := fun u v ↦ dist (stream u) (stream v)
    (totalWorkingMemory d col cap n k dmin dmax β δ t : ℝ) ≤
      18 * (k : ℝ) ^ 2 * (Real.log (dmax / dmin) / Real.log (1 + β) + 3) * (c / ε) ^ D := by
  classical
  intro k δ c d
  obtain ⟨hδ0, hδ16, hratio⟩ := delta_param_props hβ hε0 hε1 hα
  rw [totalWorkingMemory_eq_sum]
  push_cast
  have hterm : ∀ i ∈ guessExponents dmin dmax β,
      ((runGuess d col cap n k δ (guessVal β i) t).memSize : ℝ) ≤
        18 * (k : ℝ) ^ 2 * (c / ε) ^ D := by
    intro i _
    rw [← hratio]
    exact guess_memSize_le stream col cap hcap hn hδ0 hδ16 (guessVal_pos hβ i) hD0 hD
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard := card_guessExponents_le hdmin hdle hβ
  have hfac_nonneg : 0 ≤ 18 * (k : ℝ) ^ 2 * (c / ε) ^ D := by
    have : 0 < c / ε := by rw [← hratio]; positivity
    positivity
  calc
    ∑ i ∈ guessExponents dmin dmax β,
        ((runGuess d col cap n k δ (guessVal β i) t).memSize : ℝ)
      ≤ ((guessExponents dmin dmax β).card : ℝ) * (18 * (k : ℝ) ^ 2 * (c / ε) ^ D) := hsum
    _ ≤ (Real.log (dmax / dmin) / Real.log (1 + β) + 3) *
        (18 * (k : ℝ) ^ 2 * (c / ε) ^ D) :=
      mul_le_mul_of_nonneg_right hcard hfac_nonneg
    _ = 18 * (k : ℝ) ^ 2 * (Real.log (dmax / dmin) / Real.log (1 + β) + 3) * (c / ε) ^ D := by
      ring

/-- **Theorem 3, Part 1 (`thm:time`, repaired — `Update` running time)**: at arrival time `t > 0`,
under the same parameter configuration as Theorem 2 and a uniform bound `D ≥ 0` on
`doublingDim W_{t'}` for `t' ∈ W_{t - 1}`, the aggregate cost of `Update` across all guesses is
at most `114 k^2 (log (dmax / dmin) / log (1 + β) + 3) (c / ε)^D`. -/
theorem theorem_time_update {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]
    (stream : ℕ → X) (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    {dmin dmax β ε α D : ℝ} (hdmin : 0 < dmin) (hdle : dmin ≤ dmax)
    (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 ≤ α) (hD0 : 0 ≤ D)
    (hD : ∀ t' ∈ window n (t - 1), doublingDim (windowPoints stream n t') ≤ D) :
    let k := ∑ i : ι, cap i
    let δ := ε / ((1 + β) * (1 + 2 * α))
    let c := 32 * (1 + β) * (1 + 2 * α)
    let d : ℕ → ℕ → ℝ := fun u v ↦ dist (stream u) (stream v)
    (totalUpdateCost d col cap n k dmin dmax β δ t : ℝ) ≤
      114 * (k : ℝ) ^ 2 * (Real.log (dmax / dmin) / Real.log (1 + β) + 3) * (c / ε) ^ D := by
  classical
  intro k δ c d
  have hk_pos : 1 ≤ k := sum_cap_pos hcap
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
  obtain ⟨hδ0, hδ16, hratio⟩ := delta_param_props hβ hε0 hε1 hα
  have hpow_ge1 : (1 : ℝ) ≤ (c / ε) ^ D := by
    rw [← hratio]
    exact Real.one_le_rpow (by rw [one_le_div hδ0]; linarith) hD0
  have hself : ∀ x, d x x = 0 := fun x ↦ dist_self (stream x)
  have hsymm : ∀ x y, d x y = d y x := fun x y ↦ dist_comm (stream x) (stream y)
  have hcost_sum :
      (totalUpdateCost d col cap n k dmin dmax β δ t : ℝ) ≤
        6 * (totalWorkingMemory d col cap n k dmin dmax β δ (t - 1) : ℝ) +
          6 * ((guessExponents dmin dmax β).card : ℝ) := by
    rw [totalUpdateCost_eq_sum, totalWorkingMemory_eq_sum]
    push_cast
    rw [Finset.mul_sum]
    have hsum6 : (6 : ℝ) * ((guessExponents dmin dmax β).card : ℝ) =
        ∑ _i ∈ guessExponents dmin dmax β, (6 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum6, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have hinv := runGuess_invariant hself hsymm col cap hcap hn k hδ0.le
      (guessVal_pos hβ i).le t'
    have hrepsSub : ∀ a ∈ (runGuess d col cap n k δ (guessVal β i) t').a,
        (runGuess d col cap n k δ (guessVal β i) t').repsC a ⊆
          (runGuess d col cap n k δ (guessVal β i) t').r := fun a ha x hx ↦
      ((hinv.repsC_eq a ha x).mp hx).1
    have hstep := updateGuessStep_cost_le d col cap n k δ (guessVal β i)
      (runGuess d col cap n k δ (guessVal β i) t') (t' + 1) hrepsSub
    have hstep' : updateGuessCostAt d col cap n k δ (guessVal β i) (t' + 1) ≤
        6 * (runGuess d col cap n k δ (guessVal β i) t').memSize + 6 := by
      rw [updateGuessCostAt_succ]; exact hstep
    exact_mod_cast hstep'
  have hspace := theorem_space stream col cap hcap hn hdmin hdle hβ hε0 hε1 hα hD0 hD
  have hcard := card_guessExponents_le hdmin hdle hβ
  have hlog_nonneg : 0 ≤ Real.log (dmax / dmin) / Real.log (1 + β) + 3 := by
    have h1 : 1 ≤ dmax / dmin := (one_le_div hdmin).mpr hdle
    have h2 : 0 ≤ Real.log (dmax / dmin) := Real.log_nonneg h1
    have h3 : 0 < Real.log (1 + β) := Real.log_pos (by linarith)
    have h4 : 0 ≤ Real.log (dmax / dmin) / Real.log (1 + β) := div_nonneg h2 h3.le
    linarith
  have h6le : 6 * (Real.log (dmax / dmin) / Real.log (1 + β) + 3) ≤
      6 * (k : ℝ) ^ 2 * (Real.log (dmax / dmin) / Real.log (1 + β) + 3) * (c / ε) ^ D := by
    have hkp : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (c / ε) ^ D := by nlinarith
    have := mul_le_mul_of_nonneg_right hkp hlog_nonneg
    nlinarith
  have h6card : 6 * ((guessExponents dmin dmax β).card : ℝ) ≤
      6 * (Real.log (dmax / dmin) / Real.log (1 + β) + 3) := by linarith
  linarith

/-- **Theorem 3, Part 2 (`thm:time`, repaired — `Query` running time)**: at time `t`, under the
same parameter configuration as Theorem 2, a uniform bound `D ≥ 0` on `doublingDim W_{t'}` for
`t' ∈ W_t`, and any monotone sequential running-time function `T_alg : ℕ → ℕ`, the total cost of
`Query` is at most
`9 k^2 (log (dmax / dmin) / log (1 + β) + 3) + T_alg ⌊8 k^2 (c / ε)^D⌋₊`. -/
theorem theorem_time_query {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]
    (stream : ℕ → X) (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n t : ℕ} (hn : 0 < n)
    {dmin dmax β ε α D : ℝ} (hdmin : 0 < dmin) (hdle : dmin ≤ dmax)
    (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 ≤ α)
    (hD : ∀ t' ∈ window n t, doublingDim (windowPoints stream n t') ≤ D)
    {T_alg : ℕ → ℕ} (hTmono : Monotone T_alg) :
    let k := ∑ i : ι, cap i
    let δ := ε / ((1 + β) * (1 + 2 * α))
    let c := 32 * (1 + β) * (1 + 2 * α)
    let d : ℕ → ℕ → ℝ := fun u v ↦ dist (stream u) (stream v)
    let stOf : ℤ → GuessState := fun i ↦ runGuess d col cap n k δ (guessVal β i) t
    (queryTotalCost d k dmin dmax β stOf T_alg : ℝ) ≤
      9 * (k : ℝ) ^ 2 * (Real.log (dmax / dmin) / Real.log (1 + β) + 3) +
        (T_alg ⌊8 * (k : ℝ) ^ 2 * (c / ε) ^ D⌋₊ : ℝ) := by
  classical
  intro k δ c d stOf
  have hk_pos : 1 ≤ k := sum_cap_pos hcap
  obtain ⟨hδ0, hδ16, hratio⟩ := delta_param_props hβ hε0 hε1 hα
  have hself : ∀ x, d x x = 0 := fun x ↦ dist_self (stream x)
  have hsymm : ∀ x y, d x y = d y x := fun x y ↦ dist_comm (stream x) (stream y)
  set exps := (guessExponents dmin dmax β).sort (· ≤ ·)
  have hsel_le : (querySelectExp d k β stOf exps).2 ≤
      (guessExponents dmin dmax β).card * (9 * k ^ 2) := by
    have hM : ∀ i ∈ exps, (stOf i).rv.card ≤ 2 * (k + 1) := fun i _ ↦
      (fact_validation_sizes hself hsymm col cap hcap hn k hδ0.le (guessVal_pos hβ i).le t).2
    have h1 := querySelectExp_cost_le (d := d) (k := k) (β := β) hM
    rw [Finset.length_sort] at h1
    have h2 : 1 + 2 * (k + 1) * (k + 1) ≤ 9 * k ^ 2 := by nlinarith
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  have hsel_real : ((querySelectExp d k β stOf exps).2 : ℝ) ≤
      9 * (k : ℝ) ^ 2 * (Real.log (dmax / dmin) / Real.log (1 + β) + 3) := by
    have h1 : ((querySelectExp d k β stOf exps).2 : ℝ) ≤
        ((guessExponents dmin dmax β).card : ℝ) * (9 * (k : ℝ) ^ 2) := by exact_mod_cast hsel_le
    have hcard := card_guessExponents_le hdmin hdle hβ
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 9 * (k : ℝ) ^ 2)
    linarith
  cases hres : (querySelectExp d k β stOf exps).1 with
  | none =>
    rw [queryTotalCost_eq_of_none hres]
    have hT0 : (0 : ℝ) ≤ T_alg ⌊8 * (k : ℝ) ^ 2 * (c / ε) ^ D⌋₊ := Nat.cast_nonneg _
    linarith
  | some iHat =>
    rw [queryTotalCost_eq_of_select hres]
    push_cast
    have hr_le := coreset_reps_card_le stream col cap hcap hn hδ0 hδ16 (guessVal_pos hβ iHat) hD
    rw [hratio] at hr_le
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    have hpow_nonneg : 0 ≤ (c / ε) ^ D := by rw [← hratio]; positivity
    have hr_le8 : ((stOf iHat).r.card : ℝ) ≤ 8 * (k : ℝ) ^ 2 * (c / ε) ^ D := by
      have : 4 * (k : ℝ) * (k + 1 : ℝ) ≤ 8 * (k : ℝ) ^ 2 := by nlinarith
      exact hr_le.trans (mul_le_mul_of_nonneg_right this hpow_nonneg)
    have hr_nat : (stOf iHat).r.card ≤ ⌊8 * (k : ℝ) ^ 2 * (c / ε) ^ D⌋₊ := Nat.le_floor hr_le8
    have hTle : (T_alg (stOf iHat).r.card : ℝ) ≤
        (T_alg ⌊8 * (k : ℝ) ^ 2 * (c / ε) ^ D⌋₊ : ℝ) := by
      exact_mod_cast hTmono hr_nat
    linarith

end SpaceAndTimeBounds

end Papers.arxiv_2503_05260
