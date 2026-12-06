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

public import Papers.arxiv_2503_05260.Algorithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inductive Invariants and Lemma 1 (`lem:invariants`)

Establishes the full inductive invariant `GuessInvariant` maintained by Algorithm 1 (`Update`)
and Algorithm 2 (`Cleanup`), and derives **Lemma 1 (`lem:invariants`)** of Section 3.2
(`sec-analysis`) of Ceccarello, Pietracaprina, Pucci, and Visonà,
*"Fair Center Clustering in Sliding Windows"* (`arXiv:2503.05260`).

## Main definitions

* `Papers.arxiv_2503_05260.IsRelevant`: relevance predicate for `q ∈ W_t` with respect to
  guess `γ` and time `t`.
* `Papers.arxiv_2503_05260.GuessInvariant`: complete inductive invariant maintained by
  `runGuess`, including `|AV_{γ,t}| ≤ k + 1`, pairwise separations, `repV`/`repsC` consistency,
  injectivity of `ψ_γ` on `RV_{γ,t}`, relevant-point coverage, and the top-`k_i` invariant on
  `R_{γ,t}`.

## Main results

* `runGuess_invariant`: inductive proof of `GuessInvariant` for every `t : ℕ`.
* `lemma_invariants`: **Lemma 1 (`lem:invariants`)**, proving `d(q, RV_{γ,t}) ≤ 4γ` and
  `d(q, R_{γ,t}) ≤ δγ` for all relevant points `q ∈ W_t`.
-/

public section

namespace Papers.arxiv_2503_05260

open Cslib.Algorithms.Lean.KCenter

/-- A point `q ∈ W_t` is *relevant* for guess `γ` and time `t` if either `|AV_{γ,t}| ≤ k` or
`q ≥ min_{v ∈ AV_{γ,t}} v` (equivalently `∃ v ∈ AV_{γ,t}, v ≤ q`). -/
@[expose, nolint defsWithUnderscore] def IsRelevant (k : ℕ) (st : GuessState) (n t q : ℕ) : Prop :=
  q ∈ window n t ∧ (st.av.card ≤ k ∨ ∃ v ∈ st.av, v ≤ q)

/-- Complete inductive invariant maintained by `runGuess d col cap n k δ γ t`. -/
structure GuessInvariant {ι : Type*} [DecidableEq ι] (d : ℕ → ℕ → ℝ) (col : ℕ → ι)
    (cap : ι → ℕ) (n k : ℕ) (δ γ : ℝ) (t : ℕ) : Prop where
  /-- Active `v`-attractors lie in the current window `W_t`. -/
  av_sub : (runGuess d col cap n k δ γ t).av ⊆ window n t
  /-- Active `v`-representatives lie in `W_t`. -/
  rv_sub : (runGuess d col cap n k δ γ t).rv ⊆ window n t
  /-- Active `c`-attractors lie in `W_t`. -/
  a_sub : (runGuess d col cap n k δ γ t).a ⊆ window n t
  /-- Active `c`-representatives lie in `W_t`. -/
  r_sub : (runGuess d col cap n k δ γ t).r ⊆ window n t
  /-- `|AV_{γ,t}| ≤ k + 1`. -/
  av_card_le : (runGuess d col cap n k δ γ t).av.card ≤ k + 1
  /-- Distinct `v`-attractors are pairwise farther than `2γ` apart. -/
  av_pairwise : ∀ u ∈ (runGuess d col cap n k δ γ t).av,
    ∀ v ∈ (runGuess d col cap n k δ γ t).av, u ≠ v → 2 * γ < d u v
  /-- Distinct `c`-attractors are pairwise farther than `δγ / 2` apart. -/
  a_pairwise : ∀ u ∈ (runGuess d col cap n k δ γ t).a,
    ∀ v ∈ (runGuess d col cap n k δ γ t).a, u ≠ v → δ * γ / 2 < d u v
  /-- Every active `v ∈ AV_{γ,t}` has a stored representative `repV(v) = some u` with `u ∈ RV`
  and `ψ(u) = v`. -/
  repV_of_av : ∀ v ∈ (runGuess d col cap n k δ γ t).av,
    ∃ u ∈ (runGuess d col cap n k δ γ t).rv,
      (runGuess d col cap n k δ γ t).repV v = some u ∧ v ≤ u ∧
      psiAt d col cap n k δ γ u = v
  /-- Every stored `repV(v) = some u` links an active `v ∈ AV` to `u ∈ RV` with `ψ(u) = v`. -/
  repV_sound : ∀ v u, (runGuess d col cap n k δ γ t).repV v = some u →
    v ∈ (runGuess d col cap n k δ γ t).av ∧
    u ∈ (runGuess d col cap n k δ γ t).rv ∧
    psiAt d col cap n k δ γ u = v
  /-- At most one representative per `v`-attractor is stored in `RV_{γ,t}`. -/
  rv_inj_psi : ∀ u₁ ∈ (runGuess d col cap n k δ γ t).rv,
    ∀ u₂ ∈ (runGuess d col cap n k δ γ t).rv,
      psiAt d col cap n k δ γ u₁ = psiAt d col cap n k δ γ u₂ → u₁ = u₂
  /-- For every active `a ∈ A_{γ,t}`, `repsC(a) = {x ∈ R_{γ,t} | φ(x) = a}`. -/
  repsC_eq : ∀ a ∈ (runGuess d col cap n k δ γ t).a,
    ∀ x, x ∈ (runGuess d col cap n k δ γ t).repsC a ↔
      x ∈ (runGuess d col cap n k δ γ t).r ∧ phiAt d col cap n k δ γ x = a
  /-- Every stored point in `AV ∪ RV ∪ A ∪ R` is relevant for `γ` and `t`. -/
  all_relevant : ∀ q,
    (q ∈ (runGuess d col cap n k δ γ t).av ∨
      q ∈ (runGuess d col cap n k δ γ t).rv ∨
      q ∈ (runGuess d col cap n k δ γ t).a ∨
      q ∈ (runGuess d col cap n k δ γ t).r) →
    IsRelevant k (runGuess d col cap n k δ γ t) n t q
  /-- Attractor bounds for `ψ_γ(s)` (`1 ≤ s ≤ t`). -/
  psi_spec : ∀ s, 1 ≤ s → s ≤ t →
    1 ≤ psiAt d col cap n k δ γ s ∧ psiAt d col cap n k δ γ s ≤ s ∧
    d s (psiAt d col cap n k δ γ s) ≤ 2 * γ ∧
    psiAt d col cap n k δ γ (psiAt d col cap n k δ γ s) = psiAt d col cap n k δ γ s
  /-- Attractor bounds for `φ_γ(s)` (`1 ≤ s ≤ t`). -/
  phi_spec : ∀ s, 1 ≤ s → s ≤ t →
    1 ≤ phiAt d col cap n k δ γ s ∧ phiAt d col cap n k δ γ s ≤ s ∧
    d s (phiAt d col cap n k δ γ s) ≤ δ * γ / 2 ∧
    phiAt d col cap n k δ γ (phiAt d col cap n k δ γ s) = phiAt d col cap n k δ γ s
  /-- Active `v`-attractors satisfy `ψ_γ(v) = v`. -/
  av_fixed : ∀ v ∈ (runGuess d col cap n k δ γ t).av, psiAt d col cap n k δ γ v = v
  /-- Active `c`-attractors satisfy `φ_γ(a) = a`. -/
  a_fixed : ∀ a ∈ (runGuess d col cap n k δ γ t).a, phiAt d col cap n k δ γ a = a
  /-- Every relevant point `q ∈ W_t` has a same-`ψ` representative `x ∈ RV_{γ,t}` with `q ≤ x`. -/
  rv_covers : ∀ q, IsRelevant k (runGuess d col cap n k δ γ t) n t q →
    ∃ x ∈ (runGuess d col cap n k δ γ t).rv,
      psiAt d col cap n k δ γ x = psiAt d col cap n k δ γ q ∧ q ≤ x
  /-- Top-`k_i` invariant on `R_{γ,t}` for every `c`-attractor `a` and color `i`. -/
  r_top_ki : ∀ a, 1 ≤ a → a ≤ t → ∀ i : ι,
    ((runGuess d col cap n k δ γ t).r.filter fun x ↦
      phiAt d col cap n k δ γ x = a ∧ col x = i).card ≤ cap i ∧
    (∀ x ∈ (runGuess d col cap n k δ γ t).r,
      phiAt d col cap n k δ γ x = a → col x = i →
      ∀ y, IsRelevant k (runGuess d col cap n k δ γ t) n t y →
        phiAt d col cap n k δ γ y = a → col y = i → x ≤ y →
        y ∈ (runGuess d col cap n k δ γ t).r) ∧
    (((runGuess d col cap n k δ γ t).r.filter fun x ↦
      phiAt d col cap n k δ γ x = a ∧ col x = i).card < cap i →
      ∀ y, IsRelevant k (runGuess d col cap n k δ γ t) n t y →
        phiAt d col cap n k δ γ y = a → col y = i →
        y ∈ (runGuess d col cap n k δ γ t).r)

/-- `IsRelevant` is upward-closed on timestamps within `window n t`. -/
private theorem isRelevant_of_le {k n t x y : ℕ} {st : GuessState}
    (hx : IsRelevant k st n t x) (hy : y ∈ window n t) (hxy : x ≤ y) :
    IsRelevant k st n t y := by
  refine ⟨hy, ?_⟩
  rcases hx.2 with hcard | ⟨v, hv, hvx⟩
  · exact Or.inl hcard
  · exact Or.inr ⟨v, hv, hvx.trans hxy⟩

/-- Second phase of `cleanupState`: filtering `< tMin` when `av.card = k + 1`. -/
private theorem cleanupFilter_spec {k n t : ℕ} {s1 : GuessState}
    (hs1_card : s1.av.card ≤ k + 1) (hs1_av : s1.av ⊆ window n (t + 1))
    (hs1_rv : s1.rv ⊆ window n (t + 1)) (hs1_a : s1.a ⊆ window n (t + 1))
    (hs1_r : s1.r ⊆ window n (t + 1))
    (hs1_reps : ∀ a ∈ s1.a, s1.repsC a ⊆ s1.r) :
    let cl : GuessState :=
      if h1 : s1.av.card = k + 1 then
        let tMin := s1.av.min' (Finset.card_pos.mp (by omega))
        { av := s1.av
          rv := s1.rv.filter fun q ↦ tMin ≤ q
          repV := s1.repV
          a := s1.a.filter fun q ↦ tMin ≤ q
          r := s1.r.filter fun q ↦ tMin ≤ q
          repsC := fun u ↦ if tMin ≤ u then (s1.repsC u).filter fun q ↦ tMin ≤ q else ∅ }
      else s1
    cl.av = s1.av ∧ cl.rv ⊆ s1.rv ∧ cl.a ⊆ s1.a ∧ cl.r ⊆ s1.r ∧ cl.repV = s1.repV ∧
    (∀ q, (q ∈ cl.av ∨ q ∈ cl.rv ∨ q ∈ cl.a ∨ q ∈ cl.r) → IsRelevant k cl n (t + 1) q) ∧
    (∀ q, IsRelevant k cl n (t + 1) q →
      (q ∈ s1.rv → q ∈ cl.rv) ∧ (q ∈ s1.a → q ∈ cl.a) ∧ (q ∈ s1.r → q ∈ cl.r)) ∧
    (∀ a ∈ cl.a, ∀ x, x ∈ cl.repsC a ↔ x ∈ s1.repsC a ∧ IsRelevant k cl n (t + 1) x) := by
  intro cl
  by_cases h1 : s1.av.card = k + 1
  · have hne : s1.av.Nonempty := Finset.card_pos.mp (by omega)
    let tMin := s1.av.min' hne
    have hcl_eq : cl =
        { av := s1.av
          rv := s1.rv.filter fun q ↦ tMin ≤ q
          repV := s1.repV
          a := s1.a.filter fun q ↦ tMin ≤ q
          r := s1.r.filter fun q ↦ tMin ≤ q
          repsC := fun u ↦ if tMin ≤ u then (s1.repsC u).filter fun q ↦ tMin ≤ q else ∅ } := by
      simp only [cl, h1, ↓reduceDIte, tMin]
    rw [hcl_eq]
    refine ⟨rfl, Finset.filter_subset _ _, Finset.filter_subset _ _,
      Finset.filter_subset _ _, rfl, ?_, ?_, ?_⟩
    · intro q hq
      rcases hq with h | h | h | h
      · exact ⟨hs1_av h, Or.inr ⟨q, h, le_rfl⟩⟩
      · obtain ⟨hqrv, hmin⟩ := Finset.mem_filter.mp h
        exact ⟨hs1_rv hqrv, Or.inr ⟨tMin, Finset.min'_mem _ hne, hmin⟩⟩
      · obtain ⟨hqa, hmin⟩ := Finset.mem_filter.mp h
        exact ⟨hs1_a hqa, Or.inr ⟨tMin, Finset.min'_mem _ hne, hmin⟩⟩
      · obtain ⟨hqr, hmin⟩ := Finset.mem_filter.mp h
        exact ⟨hs1_r hqr, Or.inr ⟨tMin, Finset.min'_mem _ hne, hmin⟩⟩
    · intro q hrel
      have hmin : tMin ≤ q := by
        rcases hrel.2 with hle | ⟨v, hv, hvq⟩
        · change s1.av.card ≤ k at hle; omega
        · exact (Finset.min'_le _ v hv).trans hvq
      exact ⟨fun h ↦ Finset.mem_filter.mpr ⟨h, hmin⟩,
        fun h ↦ Finset.mem_filter.mpr ⟨h, hmin⟩,
        fun h ↦ Finset.mem_filter.mpr ⟨h, hmin⟩⟩
    · intro a ha x
      obtain ⟨haS, hamin⟩ := Finset.mem_filter.mp ha
      dsimp only
      simp only [hamin, ↓reduceIte, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hle⟩
        exact ⟨hx, hs1_r (hs1_reps a haS hx), Or.inr ⟨tMin, Finset.min'_mem _ hne, hle⟩⟩
      · rintro ⟨hx, hrel⟩
        refine ⟨hx, ?_⟩
        rcases hrel.2 with hle | ⟨v, hv, hvx⟩
        · change s1.av.card ≤ k at hle; omega
        · exact (Finset.min'_le _ v hv).trans hvx
  · have hcl_eq : cl = s1 := by simp only [cl, h1, ↓reduceDIte]
    have hle : s1.av.card ≤ k := by omega
    rw [hcl_eq]
    refine ⟨rfl, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, rfl, ?_, ?_, ?_⟩
    · intro q hq
      rcases hq with h | h | h | h
      · exact ⟨hs1_av h, Or.inl hle⟩
      · exact ⟨hs1_rv h, Or.inl hle⟩
      · exact ⟨hs1_a h, Or.inl hle⟩
      · exact ⟨hs1_r h, Or.inl hle⟩
    · intro _ _; exact ⟨id, id, id⟩
    · intro a ha x
      exact ⟨fun hx ↦ ⟨hx, hs1_r (hs1_reps a ha hx), Or.inl hle⟩, fun ⟨hx, _⟩ ↦ hx⟩

/-- Full structural specification of `cleanupState k st` for `st.av.card ≤ k + 2`. -/
private theorem cleanupState_spec {k n t : ℕ} {st : GuessState}
    (hav_card : st.av.card ≤ k + 2) (hav_sub : st.av ⊆ window n (t + 1))
    (hrv_sub : st.rv ⊆ window n (t + 1)) (ha_sub : st.a ⊆ window n (t + 1))
    (hr_sub : st.r ⊆ window n (t + 1))
    (hrepV_sound : ∀ v u, st.repV v = some u → v ∈ st.av)
    (hreps_sub : ∀ a ∈ st.a, st.repsC a ⊆ st.r) :
    let cl := (cleanupState k st).1
    cl.av ⊆ st.av ∧ cl.av.card ≤ k + 1 ∧
    cl.rv ⊆ st.rv ∧ cl.a ⊆ st.a ∧ cl.r ⊆ st.r ∧
    (∀ v ∈ cl.av, cl.repV v = st.repV v) ∧
    (∀ v u, cl.repV v = some u → v ∈ cl.av ∧ st.repV v = some u) ∧
    (∀ q, (q ∈ cl.av ∨ q ∈ cl.rv ∨ q ∈ cl.a ∨ q ∈ cl.r) → IsRelevant k cl n (t + 1) q) ∧
    (∀ q, IsRelevant k cl n (t + 1) q →
      (q ∈ st.rv → q ∈ cl.rv) ∧ (q ∈ st.a → q ∈ cl.a) ∧ (q ∈ st.r → q ∈ cl.r)) ∧
    (∀ a ∈ cl.a, ∀ x, x ∈ cl.repsC a ↔ x ∈ st.repsC a ∧ IsRelevant k cl n (t + 1) x) ∧
    (st.av.card = k + 2 → cl.av.card = k + 1) := by
  intro cl
  have hcases := cleanupState_cases k st
  by_cases h2 : st.av.card = k + 2
  · have hne : st.av.Nonempty := Finset.card_pos.mp (by omega)
    let vOld := st.av.min' hne
    let s1 : GuessState :=
      { st with av := st.av.erase vOld, repV := Function.update st.repV vOld none }
    have hs1_card : s1.av.card = k + 1 := by
      have : (st.av.erase vOld).card = st.av.card - 1 :=
        Finset.card_erase_of_mem (Finset.min'_mem _ hne)
      change (st.av.erase vOld).card = k + 1
      omega
    have hs1_sound : ∀ v u, s1.repV v = some u → v ∈ s1.av := by
      intro v u hvu
      by_cases hv : v = vOld
      · subst hv; simp [s1] at hvu
      · simp only [s1, Function.update_of_ne hv] at hvu
        exact Finset.mem_erase.mpr ⟨hv, hrepV_sound v u hvu⟩
    have hstep := cleanupFilter_spec (k := k) (n := n) (t := t) (s1 := s1) hs1_card.le
      ((Finset.erase_subset _ _).trans hav_sub) hrv_sub ha_sub hr_sub hreps_sub
    have hcl_eq : cl = (if h1 : s1.av.card = k + 1 then
        let tMin := s1.av.min' (Finset.card_pos.mp (by omega))
        { av := s1.av
          rv := s1.rv.filter fun q ↦ tMin ≤ q
          repV := s1.repV
          a := s1.a.filter fun q ↦ tMin ≤ q
          r := s1.r.filter fun q ↦ tMin ≤ q
          repsC := fun u ↦ if tMin ≤ u then (s1.repsC u).filter fun q ↦ tMin ≤ q else ∅ }
      else s1) := by
      simpa only [cl, h2, ↓reduceDIte, s1, vOld] using hcases
    rw [← hcl_eq] at hstep
    obtain ⟨hav_eq, hrv_s, ha_s, hr_s, hrep_eq, hall, hkeep, hreps⟩ := hstep
    refine ⟨hav_eq.subset.trans (Finset.erase_subset _ _), by rw [hav_eq, hs1_card],
      hrv_s, ha_s, hr_s, ?_, ?_, hall, hkeep, hreps, fun _ ↦ by rw [hav_eq, hs1_card]⟩
    · intro v hv
      rw [hrep_eq]
      have hne' : v ≠ vOld := (Finset.mem_erase.mp (hav_eq ▸ hv)).1
      simp only [s1, Function.update_of_ne hne']
    · intro v u hvu
      rw [hrep_eq] at hvu
      have hv1 := hs1_sound v u hvu
      have hne' : v ≠ vOld := (Finset.mem_erase.mp hv1).1
      simp only [s1, Function.update_of_ne hne'] at hvu
      exact ⟨hav_eq.symm ▸ hv1, hvu⟩
  · have hle : st.av.card ≤ k + 1 := by omega
    have hstep := cleanupFilter_spec (k := k) (n := n) (t := t) (s1 := st) hle
      hav_sub hrv_sub ha_sub hr_sub hreps_sub
    have hcl_eq : cl = (if h1 : st.av.card = k + 1 then
        let tMin := st.av.min' (Finset.card_pos.mp (by omega))
        { av := st.av
          rv := st.rv.filter fun q ↦ tMin ≤ q
          repV := st.repV
          a := st.a.filter fun q ↦ tMin ≤ q
          r := st.r.filter fun q ↦ tMin ≤ q
          repsC := fun u ↦ if tMin ≤ u then (st.repsC u).filter fun q ↦ tMin ≤ q else ∅ }
      else st) := by
      simpa only [cl, h2, ↓reduceDIte] using hcases
    rw [← hcl_eq] at hstep
    obtain ⟨hav_eq, hrv_s, ha_s, hr_s, hrep_eq, hall, hkeep, hreps⟩ := hstep
    refine ⟨hav_eq.subset, by rw [hav_eq]; exact hle, hrv_s, ha_s, hr_s,
      fun _ _ ↦ by rw [hrep_eq], ?_, hall, hkeep, hreps, fun h ↦ absurd h h2⟩
    intro v u hvu
    rw [hrep_eq] at hvu
    exact ⟨hav_eq.symm ▸ hrepV_sound v u hvu, hvu⟩

/-- **Inductive invariant theorem**: `GuessInvariant` holds at every discrete time `t : ℕ`
whenever `d` is reflexive/symmetric, `∀ i, 0 < cap i`, `0 < n`, `0 ≤ δ`, and `0 ≤ γ`. -/
theorem runGuess_invariant {ι : Type*} [DecidableEq ι] {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (t : ℕ) :
    GuessInvariant d col cap n k δ γ t := by
  induction t with
  | zero =>
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp,
      fun _ h1 h0 ↦ by omega, fun _ h1 h0 ↦ by omega,
      by simp, by simp,
      fun q hq ↦ by simpa using hq.1, fun _ h1 h0 ↦ by omega⟩
  | succ t ih =>
    set st := runGuess d col cap n k δ γ t
    set st1 := (expireState n (t + 1) st).1
    set valRes := updateValidationStep d k γ st1 (t + 1)
    set st2 := valRes.1
    set corRes := updateCoresetStep d col cap δ γ st2 (t + 1)
    set st3 := corRes.1
    have hrun : runGuess d col cap n k δ γ (t + 1) = st3 := runGuess_succ _ _ _ _ _ _ _ t
    have hpsi_t1 : psiAt d col cap n k δ γ (t + 1) = valRes.2.1 := psiAt_succ _ _ _ _ _ _ _ t
    have hphi_t1 : phiAt d col cap n k δ γ (t + 1) = corRes.2.1 := phiAt_succ _ _ _ _ _ _ _ t
    have hst3_val := updateCoresetStep_preserves_val d col cap δ γ st2 (t + 1)
    have hst3_av : st3.av = st2.av := hst3_val.1
    have hst3_rv : st3.rv = st2.rv := hst3_val.2.1
    have hst3_repV : st3.repV = st2.repV := hst3_val.2.2
    have hwin_t1 : t + 1 ∈ window n (t + 1) := self_mem_window hn (Nat.succ_pos t)
    have hsub_win : ∀ S : Finset ℕ, S ⊆ window n t →
        S.erase (expiredPoint n (t + 1)) ⊆ window n (t + 1) := by
      intro S hS q hq
      rw [window_succ hn t]
      exact Finset.mem_insert_of_mem (Finset.erase_subset_erase _ hS hq)
    have hlt_t1 : ∀ q ∈ window n t, q ≤ t := fun q hq ↦ (mem_window_iff.mp hq).2
    have hnot_in_t : ∀ S : Finset ℕ, S ⊆ window n t → t + 1 ∉ S := fun S hS hmem ↦ by
      have := hlt_t1 (t + 1) (hS hmem); omega
    -- Stage 1 (`expireState`) properties
    obtain ⟨hexp_av, hexp_rv, hexp_a, hexp_r, hexp_repV, hexp_repsC⟩ :=
      expireState_fields n (t + 1) st
    have hst1_av_sub : st1.av ⊆ window n (t + 1) := hexp_av ▸ hsub_win st.av ih.av_sub
    have hst1_rv_sub : st1.rv ⊆ window n (t + 1) := hexp_rv ▸ hsub_win st.rv ih.rv_sub
    have hst1_a_sub : st1.a ⊆ window n (t + 1) := hexp_a ▸ hsub_win st.a ih.a_sub
    have hst1_r_sub : st1.r ⊆ window n (t + 1) := hexp_r ▸ hsub_win st.r ih.r_sub
    have hst1_av_card : st1.av.card ≤ k + 1 := by
      rw [hexp_av]; exact Finset.card_erase_le.trans ih.av_card_le
    have hst1_repV_sound : ∀ v u, st1.repV v = some u →
        v ∈ st1.av ∧ u ∈ st1.rv ∧ psiAt d col cap n k δ γ u = v := by
      intro v u hvu
      rw [hexp_repV] at hvu
      by_cases hvx : v = expiredPoint n (t + 1)
      · simp [hvx] at hvu
      · simp only [hvx, ↓reduceIte] at hvu
        cases hold : st.repV v with
        | none => simp [hold] at hvu
        | some u0 =>
          simp only [hold] at hvu
          by_cases hu0x : u0 = expiredPoint n (t + 1)
          · simp [hu0x] at hvu
          · simp only [hu0x, ↓reduceIte, Option.some.injEq] at hvu
            subst hvu
            obtain ⟨hvav, hurv, hpsi⟩ := ih.repV_sound v u0 hold
            exact ⟨hexp_av ▸ Finset.mem_erase.mpr ⟨hvx, hvav⟩,
              hexp_rv ▸ Finset.mem_erase.mpr ⟨hu0x, hurv⟩, hpsi⟩
    have hst1_repV_av : ∀ v ∈ st1.av, ∃ u ∈ st1.rv,
        st1.repV v = some u ∧ v ≤ u ∧ psiAt d col cap n k δ γ u = v := by
      intro v hv
      have hv' : v ∈ st.av.erase (expiredPoint n (t + 1)) := hexp_av ▸ hv
      obtain ⟨hvx, hvav⟩ := Finset.mem_erase.mp hv'
      obtain ⟨u, hurv, hrep, hvu, hpsi⟩ := ih.repV_of_av v hvav
      change st.repV v = some u at hrep
      have hux : u ≠ expiredPoint n (t + 1) := by
        have hvlt := expiredPoint_lt_of_mem_window_succ (hst1_av_sub hv); omega
      refine ⟨u, hexp_rv ▸ Finset.mem_erase.mpr ⟨hux, hurv⟩, ?_, hvu, hpsi⟩
      rw [hexp_repV]
      simp only [hvx, ↓reduceIte, hrep, hux]
    have hst1_repsC_eq : ∀ a ∈ st1.a, ∀ x, x ∈ st1.repsC a ↔
        x ∈ st1.r ∧ phiAt d col cap n k δ γ x = a := by
      intro a ha x
      have ha' : a ∈ st.a.erase (expiredPoint n (t + 1)) := hexp_a ▸ ha
      obtain ⟨hax, haold⟩ := Finset.mem_erase.mp ha'
      rw [hexp_repsC, hexp_r]
      simp only [hax, ↓reduceIte, Finset.mem_erase]
      rw [ih.repsC_eq a haold x]
      tauto
    have hst1_repsC_sub : ∀ a ∈ st1.a, st1.repsC a ⊆ st1.r := fun a ha x hx ↦
      (hst1_repsC_eq a ha x).mp hx |>.1
    -- Stage 2 (`updateValidationStep`) unified properties
    have hstage2 :
        st2.av ⊆ window n (t + 1) ∧
        st2.rv ⊆ window n (t + 1) ∧
        st2.a ⊆ st1.a ∧
        st2.r ⊆ st1.r ∧
        st2.av.card ≤ k + 1 ∧
        (∀ u ∈ st2.av, ∀ v ∈ st2.av, u ≠ v → 2 * γ < d u v) ∧
        (1 ≤ valRes.2.1 ∧ valRes.2.1 ≤ t + 1 ∧ d (t + 1) valRes.2.1 ≤ 2 * γ ∧
          psiAt d col cap n k δ γ valRes.2.1 = valRes.2.1) ∧
        (∀ v ∈ st2.av, psiAt d col cap n k δ γ v = v) ∧
        (∀ v ∈ st2.av, ∃ u ∈ st2.rv, st2.repV v = some u ∧ v ≤ u ∧
          psiAt d col cap n k δ γ u = v) ∧
        (∀ v u, st2.repV v = some u → v ∈ st2.av ∧ u ∈ st2.rv ∧
          psiAt d col cap n k δ γ u = v) ∧
        (∀ u₁ ∈ st2.rv, ∀ u₂ ∈ st2.rv,
          psiAt d col cap n k δ γ u₁ = psiAt d col cap n k δ γ u₂ → u₁ = u₂) ∧
        (∀ q, (q ∈ st2.av ∨ q ∈ st2.rv ∨ q ∈ st2.a ∨ q ∈ st2.r) →
          IsRelevant k st2 n (t + 1) q) ∧
        (∀ q ∈ window n (t + 1), q ≤ t → IsRelevant k st2 n (t + 1) q →
          IsRelevant k st n t q) ∧
        (∀ q, IsRelevant k st2 n (t + 1) q →
          (q ∈ st1.a → q ∈ st2.a) ∧ (q ∈ st1.r → q ∈ st2.r)) ∧
        (∀ a ∈ st2.a, ∀ x, x ∈ st2.repsC a ↔ x ∈ st2.r ∧ phiAt d col cap n k δ γ x = a) ∧
        (∀ q, IsRelevant k st2 n (t + 1) q → ∃ x ∈ st2.rv,
          psiAt d col cap n k δ γ x = psiAt d col cap n k δ γ q ∧ q ≤ x) := by
      let ev := @Finset.filter ℕ (fun v ↦ d (t + 1) v ≤ 2 * γ)
        (fun v ↦ Classical.propDecidable _) st1.av
      by_cases hEV : ev.Nonempty
      · obtain ⟨hst2_eq, hpsi_val⟩ := updateValidationStep_of_nonempty d k γ st1 (t + 1) hEV
        let v := ev.min' hEV
        have hv_mem : v ∈ ev := Finset.min'_mem ev hEV
        have hv_av1 : v ∈ st1.av := (Finset.mem_filter.mp hv_mem).1
        have hv_dist : d (t + 1) v ≤ 2 * γ := (Finset.mem_filter.mp hv_mem).2
        have hv_av : v ∈ st.av := Finset.erase_subset _ _ (hexp_av ▸ hv_av1)
        have hv_win : v ∈ window n t := ih.av_sub hv_av
        have hv_le : v ≤ t := (mem_window_iff.mp hv_win).2
        have hv_pos : 1 ≤ v := pos_of_mem_window hv_win
        have hv_fixed : psiAt d col cap n k δ γ v = v := ih.av_fixed v hv_av
        obtain ⟨uOld, huOld_rv1, huOld_rep, _, huOld_psi⟩ := hst1_repV_av v hv_av1
        have hst2_av_eq : st2.av = st1.av := by rw [show st2 = valRes.1 from rfl, hst2_eq]
        have hst2_rv_eq : st2.rv = insert (t + 1) (st1.rv.erase uOld) := by
          rw [show st2 = valRes.1 from rfl, hst2_eq]
          change insert (t + 1) (match st1.repV v with
            | some old => st1.rv.erase old | none => st1.rv) = _
          rw [huOld_rep]
        have hst2_repV_eq : st2.repV = Function.update st1.repV v (some (t + 1)) := by
          rw [show st2 = valRes.1 from rfl, hst2_eq]
        have hst2_a_eq : st2.a = st1.a := by rw [show st2 = valRes.1 from rfl, hst2_eq]
        have hst2_r_eq : st2.r = st1.r := by rw [show st2 = valRes.1 from rfl, hst2_eq]
        have hst2_repsC_eq : st2.repsC = st1.repsC := by rw [show st2 = valRes.1 from rfl, hst2_eq]
        have hpsi_t1_v : psiAt d col cap n k δ γ (t + 1) = v := hpsi_t1.trans hpsi_val
        have hrel_back : ∀ q ∈ window n (t + 1), q ≤ t → IsRelevant k st2 n (t + 1) q →
            IsRelevant k st n t q := by
          intro q hqW hqt hrel
          refine ⟨mem_window_of_mem_window_succ hqW hqt, ?_⟩
          by_contra hnot
          push Not at hnot
          obtain ⟨hcard_gt, hlt_all⟩ := hnot
          have hx_not_av : expiredPoint n (t + 1) ∉ st.av := by
            intro hx
            have h1 := hlt_all _ hx
            have h2 := expiredPoint_lt_of_mem_window_succ hqW
            omega
          have hav_same : st2.av = st.av := by
            rw [hst2_av_eq, hexp_av]
            exact Finset.erase_eq_of_notMem hx_not_av
          rcases hrel.2 with hle | ⟨w, hw, hwq⟩
          · rw [hav_same] at hle; omega
          · rw [hav_same] at hw; exact (hlt_all w hw).not_ge hwq
        have hall_rel2 : ∀ q, (q ∈ st2.av ∨ q ∈ st2.rv ∨ q ∈ st2.a ∨ q ∈ st2.r) →
            IsRelevant k st2 n (t + 1) q := by
          intro q hq
          have hqW : q ∈ window n (t + 1) := by
            rcases hq with h | h | h | h
            · exact hst1_av_sub (hst2_av_eq ▸ h)
            · rw [hst2_rv_eq] at h
              rcases Finset.mem_insert.mp h with rfl | h'
              · exact hwin_t1
              · exact hst1_rv_sub (Finset.erase_subset _ _ h')
            · exact hst1_a_sub (hst2_a_eq ▸ h)
            · exact hst1_r_sub (hst2_r_eq ▸ h)
          by_cases hcard : st2.av.card ≤ k
          · exact ⟨hqW, Or.inl hcard⟩
          · have hav_same : st2.av = st.av := by
              rw [hst2_av_eq, hexp_av]
              have hle1 : (st.av.erase (expiredPoint n (t + 1))).card ≤ st.av.card :=
                Finset.card_erase_le
              have heq_card : (st.av.erase (expiredPoint n (t + 1))).card = st.av.card := by
                have hav_ih : st.av.card ≤ k + 1 := ih.av_card_le
                rw [hst2_av_eq, hexp_av] at hcard; omega
              exact Finset.eq_of_subset_of_card_le (Finset.erase_subset _ _) heq_card.ge
            by_cases hqt1 : q = t + 1
            · subst hqt1
              obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < st2.av.card)
              exact ⟨hqW, Or.inr ⟨w, hw, by have := hlt_t1 w (ih.av_sub (hav_same ▸ hw)); omega⟩⟩
            · have hqold : q ∈ st.av ∨ q ∈ st.rv ∨ q ∈ st.a ∨ q ∈ st.r := by
                rcases hq with h | h | h | h
                · exact Or.inl (hav_same ▸ h)
                · rw [hst2_rv_eq] at h
                  rcases Finset.mem_insert.mp h with rfl | h'
                  · exact absurd rfl hqt1
                  · exact Or.inr (Or.inl (Finset.erase_subset _ _
                      (hexp_rv ▸ Finset.erase_subset _ _ h')))
                · exact Or.inr (Or.inr (Or.inl (Finset.erase_subset _ _ (hexp_a ▸ hst2_a_eq ▸ h))))
                · exact Or.inr (Or.inr (Or.inr (Finset.erase_subset _ _ (hexp_r ▸ hst2_r_eq ▸ h))))
              have hrel_old : IsRelevant k st n t q := ih.all_relevant q hqold
              rcases hrel_old.2 with hle | ⟨w, hw, hwq⟩
              · exact ⟨hqW, Or.inl (hav_same.symm ▸ hle)⟩
              · exact ⟨hqW, Or.inr ⟨w, hav_same.symm ▸ hw, hwq⟩⟩
        refine ⟨hst2_av_eq ▸ hst1_av_sub, ?_, hst2_a_eq.subset, hst2_r_eq.subset,
          hst2_av_eq ▸ hst1_av_card, ?_, ?_, ?_, ?_, ?_, ?_, hall_rel2, hrel_back, ?_, ?_, ?_⟩
        · rw [hst2_rv_eq]
          exact Finset.insert_subset hwin_t1 ((Finset.erase_subset _ _).trans hst1_rv_sub)
        · intro u hu w hw hne
          rw [hst2_av_eq, hexp_av] at hu hw
          exact ih.av_pairwise u (Finset.erase_subset _ _ hu) w (Finset.erase_subset _ _ hw) hne
        · rw [hpsi_val]
          exact ⟨hv_pos, Nat.le_succ_of_le hv_le, hv_dist, hv_fixed⟩
        · intro w hw
          rw [hst2_av_eq, hexp_av] at hw
          exact ih.av_fixed w (Finset.erase_subset _ _ hw)
        · intro w hw
          rw [hst2_av_eq] at hw
          by_cases hwv : w = v
          · subst hwv
            refine ⟨t + 1, by rw [hst2_rv_eq]; exact Finset.mem_insert_self _ _, ?_,
              by omega, hpsi_t1_v⟩
            rw [hst2_repV_eq, Function.update_self]
          · obtain ⟨u, hurv1, hrep, hwu, hpsi⟩ := hst1_repV_av w hw
            have hu_ne : u ≠ uOld := fun hEq ↦ hwv (hpsi.symm.trans (hEq ▸ huOld_psi))
            refine ⟨u, ?_, ?_, hwu, hpsi⟩
            · rw [hst2_rv_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu_ne, hurv1⟩)
            · rw [hst2_repV_eq, Function.update_of_ne hwv]
              exact hrep
        · intro w u hwu
          rw [hst2_repV_eq] at hwu
          by_cases hwv : w = v
          · subst hwv
            simp only [Function.update_self, Option.some.injEq] at hwu
            subst hwu
            exact ⟨hst2_av_eq ▸ hv_av1, by rw [hst2_rv_eq]; exact Finset.mem_insert_self _ _,
              hpsi_t1_v⟩
          · rw [Function.update_of_ne hwv] at hwu
            obtain ⟨hwav1, hurv1, hpsi⟩ := hst1_repV_sound w u hwu
            have hu_ne : u ≠ uOld := fun hEq ↦ hwv (hpsi.symm.trans (hEq ▸ huOld_psi))
            exact ⟨hst2_av_eq ▸ hwav1,
              by rw [hst2_rv_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu_ne,
                hurv1⟩),
              hpsi⟩
        · intro u₁ hu₁ u₂ hu₂ hpsi
          rw [hst2_rv_eq] at hu₁ hu₂
          rcases Finset.mem_insert.mp hu₁ with rfl | hu₁' <;>
            rcases Finset.mem_insert.mp hu₂ with rfl | hu₂'
          · rfl
          · obtain ⟨hu₂_ne, hu₂_rv1⟩ := Finset.mem_erase.mp hu₂'
            rw [hpsi_t1_v] at hpsi
            have hEq := ih.rv_inj_psi uOld (Finset.erase_subset _ _ (hexp_rv ▸ huOld_rv1))
              u₂ (Finset.erase_subset _ _ (hexp_rv ▸ hu₂_rv1)) (huOld_psi.trans hpsi)
            exact absurd hEq.symm hu₂_ne
          · obtain ⟨hu₁_ne, hu₁_rv1⟩ := Finset.mem_erase.mp hu₁'
            rw [hpsi_t1_v] at hpsi
            have hEq := ih.rv_inj_psi u₁ (Finset.erase_subset _ _ (hexp_rv ▸ hu₁_rv1))
              uOld (Finset.erase_subset _ _ (hexp_rv ▸ huOld_rv1)) (hpsi.trans huOld_psi.symm)
            exact absurd hEq hu₁_ne
          · exact ih.rv_inj_psi u₁
              (Finset.erase_subset _ _ (hexp_rv ▸ Finset.erase_subset _ _ hu₁'))
              u₂ (Finset.erase_subset _ _ (hexp_rv ▸ Finset.erase_subset _ _ hu₂')) hpsi
        · intro _ _; exact ⟨by rw [hst2_a_eq]; exact id, by rw [hst2_r_eq]; exact id⟩
        · intro a ha x
          rw [hst2_a_eq] at ha; rw [hst2_repsC_eq, hst2_r_eq]
          exact hst1_repsC_eq a ha x
        · intro q hrel
          by_cases hqt1 : q = t + 1
          · subst hqt1
            exact ⟨t + 1, by rw [hst2_rv_eq]; exact Finset.mem_insert_self _ _, rfl, le_rfl⟩
          · have hqt : q ≤ t := by have := (mem_window_iff.mp hrel.1).2; omega
            have hrel_old := hrel_back q hrel.1 hqt hrel
            obtain ⟨x, hxrv, hxpsi, hqx⟩ := ih.rv_covers q hrel_old
            have hx_ne_exp : x ≠ expiredPoint n (t + 1) := by
              have := expiredPoint_lt_of_mem_window_succ hrel.1; omega
            have hxrv1 : x ∈ st1.rv := hexp_rv ▸ Finset.mem_erase.mpr ⟨hx_ne_exp, hxrv⟩
            by_cases hxu : x = uOld
            · subst hxu
              refine ⟨t + 1, by rw [hst2_rv_eq]; exact Finset.mem_insert_self _ _,
                hpsi_t1_v.trans (huOld_psi.symm.trans hxpsi), by omega⟩
            · refine ⟨x, ?_, hxpsi, hqx⟩
              rw [hst2_rv_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hxrv1⟩)
      · -- Branch `ev = ∅`
        obtain ⟨hst2_eq, hpsi_val⟩ := updateValidationStep_of_empty d k γ st1 (t + 1) hEV
        let stAdd : GuessState :=
          { st1 with
              av := insert (t + 1) st1.av
              rv := insert (t + 1) st1.rv
              repV := Function.update st1.repV (t + 1) (some (t + 1)) }
        have hst2_cl : st2 = (cleanupState k stAdd).1 := hst2_eq
        have hpsi_t1_self : psiAt d col cap n k δ γ (t + 1) = t + 1 := hpsi_t1.trans hpsi_val
        have hnot_av1 : t + 1 ∉ st1.av :=
          hnot_in_t _ (hexp_av ▸ (Finset.erase_subset _ _).trans ih.av_sub)
        have hadd_card : stAdd.av.card ≤ k + 2 := by
          simp only [stAdd, Finset.card_insert_of_notMem hnot_av1]; omega
        have hadd_sound : ∀ v u, stAdd.repV v = some u → v ∈ stAdd.av := by
          intro v u hvu
          by_cases hvt : v = t + 1
          · subst hvt; exact Finset.mem_insert_self _ _
          · simp only [stAdd, Function.update_of_ne hvt] at hvu
            exact Finset.mem_insert_of_mem (hst1_repV_sound v u hvu).1
        have hcl := cleanupState_spec hadd_card
          (Finset.insert_subset hwin_t1 hst1_av_sub)
          (Finset.insert_subset hwin_t1 hst1_rv_sub)
          hst1_a_sub hst1_r_sub hadd_sound hst1_repsC_sub
        rw [← hst2_cl] at hcl
        have hrel_back : ∀ q ∈ window n (t + 1), q ≤ t → IsRelevant k st2 n (t + 1) q →
            IsRelevant k st n t q := by
          intro q hqW hqt hrel
          refine ⟨mem_window_of_mem_window_succ hqW hqt, ?_⟩
          by_contra hnot
          push Not at hnot
          obtain ⟨hcard_gt, hlt_all⟩ := hnot
          have hav_ih : st.av.card ≤ k + 1 := ih.av_card_le
          have hav_card_eq : st.av.card = k + 1 := by omega
          have hx_not_av : expiredPoint n (t + 1) ∉ st.av := by
            intro hx
            have h1 := hlt_all _ hx
            have h2 := expiredPoint_lt_of_mem_window_succ hqW
            omega
          have hst1_eq_st : st1.av = st.av := hexp_av ▸ Finset.erase_eq_of_notMem hx_not_av
          have hadd_eq : stAdd.av.card = k + 2 := by
            change (insert (t + 1) st1.av).card = k + 2
            rw [Finset.card_insert_of_notMem hnot_av1, hst1_eq_st, hav_card_eq]
          have hst2_card_eq : st2.av.card = k + 1 := hcl.2.2.2.2.2.2.2.2.2.2 hadd_eq
          rcases hrel.2 with hle | ⟨w, hw, hwq⟩
          · omega
          · rcases Finset.mem_insert.mp (hcl.1 hw) with rfl | hw1
            · omega
            · rw [hst1_eq_st] at hw1
              exact (hlt_all w hw1).not_ge hwq
        refine ⟨hcl.1.trans (Finset.insert_subset hwin_t1 hst1_av_sub),
          hcl.2.2.1.trans (Finset.insert_subset hwin_t1 hst1_rv_sub),
          hcl.2.2.2.1, hcl.2.2.2.2.1, hcl.2.1, ?_, ?_, ?_, ?_, ?_, ?_,
          hcl.2.2.2.2.2.2.2.1, hrel_back, ?_, ?_, ?_⟩
        · intro u hu w hw hne
          have hgt_ev : ∀ v ∈ st1.av, 2 * γ < d (t + 1) v := by
            intro v hv
            by_contra hle
            push Not at hle
            exact hEV ⟨v, Finset.mem_filter.mpr ⟨hv, hle⟩⟩
          rcases Finset.mem_insert.mp (hcl.1 hu) with rfl | hu1 <;>
            rcases Finset.mem_insert.mp (hcl.1 hw) with rfl | hw1
          · exact absurd rfl hne
          · exact hgt_ev w hw1
          · rw [hsymm]; exact hgt_ev u hu1
          · exact ih.av_pairwise u (Finset.erase_subset _ _ (hexp_av ▸ hu1))
              w (Finset.erase_subset _ _ (hexp_av ▸ hw1)) hne
        · rw [hpsi_val]
          exact ⟨Nat.succ_pos t, le_rfl, by rw [hself]; linarith, hpsi_t1_self⟩
        · intro v hv
          rcases Finset.mem_insert.mp (hcl.1 hv) with rfl | hv1
          · exact hpsi_t1_self
          · exact ih.av_fixed v (Finset.erase_subset _ _ (hexp_av ▸ hv1))
        · intro v hv
          have hrep_eq := hcl.2.2.2.2.2.1 v hv
          rcases Finset.mem_insert.mp (hcl.1 hv) with rfl | hv1
          · have hrel_t1 : IsRelevant k st2 n (t + 1) (t + 1) :=
              hcl.2.2.2.2.2.2.2.1 (t + 1) (Or.inl hv)
            refine ⟨t + 1, (hcl.2.2.2.2.2.2.2.2.1 (t + 1) hrel_t1).1 (Finset.mem_insert_self _ _),
              ?_, le_rfl, hpsi_t1_self⟩
            rw [hrep_eq]; simp [stAdd]
          · have hvt : v ≠ t + 1 := fun h ↦ hnot_av1 (h ▸ hv1)
            obtain ⟨u, hurv1, hrep1, hvu, hpsi⟩ := hst1_repV_av v hv1
            have hrel_v : IsRelevant k st2 n (t + 1) v := hcl.2.2.2.2.2.2.2.1 v (Or.inl hv)
            have hrel_u : IsRelevant k st2 n (t + 1) u :=
              isRelevant_of_le hrel_v (hst1_rv_sub hurv1) hvu
            refine ⟨u, (hcl.2.2.2.2.2.2.2.2.1 u hrel_u).1 (Finset.mem_insert_of_mem hurv1),
              ?_, hvu, hpsi⟩
            rw [hrep_eq]; simp only [stAdd, Function.update_of_ne hvt]; exact hrep1
        · intro v u hvu
          obtain ⟨hvav2, hadd_vu⟩ := hcl.2.2.2.2.2.2.1 v u hvu
          by_cases hvt : v = t + 1
          · subst hvt
            simp only [stAdd, Function.update_self, Option.some.injEq] at hadd_vu
            subst hadd_vu
            have hrel_t1 : IsRelevant k st2 n (t + 1) (t + 1) :=
              hcl.2.2.2.2.2.2.2.1 (t + 1) (Or.inl hvav2)
            exact ⟨hvav2, (hcl.2.2.2.2.2.2.2.2.1 (t + 1) hrel_t1).1 (Finset.mem_insert_self _ _),
              hpsi_t1_self⟩
          · simp only [stAdd, Function.update_of_ne hvt] at hadd_vu
            obtain ⟨hv1, hu1, hpsi⟩ := hst1_repV_sound v u hadd_vu
            obtain ⟨u', _, hrep', hvu', _⟩ := hst1_repV_av v hv1
            have hu_eq : u' = u := Option.some.inj (hrep'.symm.trans hadd_vu)
            subst hu_eq
            have hrel_v : IsRelevant k st2 n (t + 1) v := hcl.2.2.2.2.2.2.2.1 v (Or.inl hvav2)
            have hrel_u : IsRelevant k st2 n (t + 1) u' :=
              isRelevant_of_le hrel_v (hst1_rv_sub hu1) hvu'
            exact ⟨hvav2, (hcl.2.2.2.2.2.2.2.2.1 u' hrel_u).1 (Finset.mem_insert_of_mem hu1), hpsi⟩
        · intro u₁ hu₁ u₂ hu₂ hpsi
          rcases Finset.mem_insert.mp (hcl.2.2.1 hu₁) with rfl | hu₁1 <;>
            rcases Finset.mem_insert.mp (hcl.2.2.1 hu₂) with rfl | hu₂1
          · rfl
          · have hu₂W := ih.rv_sub (Finset.erase_subset _ _ (hexp_rv ▸ hu₂1))
            have hle := (ih.psi_spec u₂ (pos_of_mem_window hu₂W) (hlt_t1 u₂ hu₂W)).2.1
            rw [hpsi_t1_self] at hpsi
            have := hlt_t1 u₂ hu₂W; omega
          · have hu₁W := ih.rv_sub (Finset.erase_subset _ _ (hexp_rv ▸ hu₁1))
            have hle := (ih.psi_spec u₁ (pos_of_mem_window hu₁W) (hlt_t1 u₁ hu₁W)).2.1
            rw [hpsi_t1_self] at hpsi
            have := hlt_t1 u₁ hu₁W; omega
          · exact ih.rv_inj_psi u₁ (Finset.erase_subset _ _ (hexp_rv ▸ hu₁1))
              u₂ (Finset.erase_subset _ _ (hexp_rv ▸ hu₂1)) hpsi
        · intro q hrel
          exact ⟨(hcl.2.2.2.2.2.2.2.2.1 q hrel).2.1, (hcl.2.2.2.2.2.2.2.2.1 q hrel).2.2⟩
        · intro a ha x
          rw [hcl.2.2.2.2.2.2.2.2.2.1 a ha x, hst1_repsC_eq a (hcl.2.2.2.1 ha) x]
          constructor
          · rintro ⟨⟨hxr1, hphi⟩, hrel⟩
            exact ⟨(hcl.2.2.2.2.2.2.2.2.1 x hrel).2.2 hxr1, hphi⟩
          · rintro ⟨hxr2, hphi⟩
            exact ⟨⟨hcl.2.2.2.2.1 hxr2, hphi⟩,
              hcl.2.2.2.2.2.2.2.1 x (Or.inr (Or.inr (Or.inr hxr2)))⟩
        · intro q hrel
          by_cases hqt1 : q = t + 1
          · subst hqt1
            exact ⟨t + 1, (hcl.2.2.2.2.2.2.2.2.1 (t + 1) hrel).1 (Finset.mem_insert_self _ _),
              rfl, le_rfl⟩
          · have hqt : q ≤ t := by have := (mem_window_iff.mp hrel.1).2; omega
            have hrel_old := hrel_back q hrel.1 hqt hrel
            obtain ⟨x, hxrv, hxpsi, hqx⟩ := ih.rv_covers q hrel_old
            have hx_ne_exp : x ≠ expiredPoint n (t + 1) := by
              have := expiredPoint_lt_of_mem_window_succ hrel.1; omega
            have hxrv1 : x ∈ st1.rv := hexp_rv ▸ Finset.mem_erase.mpr ⟨hx_ne_exp, hxrv⟩
            have hrel_x : IsRelevant k st2 n (t + 1) x :=
              isRelevant_of_le hrel (hst1_rv_sub hxrv1) hqx
            exact ⟨x, (hcl.2.2.2.2.2.2.2.2.1 x hrel_x).1 (Finset.mem_insert_of_mem hxrv1),
              hxpsi, hqx⟩
    obtain ⟨hst2_av_sub, hst2_rv_sub, hst2_a_sub1, hst2_r_sub1, hst2_av_card, hst2_av_pair,
      hpsi_t1_spec, hst2_av_fixed, hst2_repV_av, hst2_repV_sound, hst2_rv_inj, hst2_all_rel,
      hrel_back, hrel_keep2, hst2_repsC_eq, hst2_rv_cov⟩ := hstage2
    have hst2_a_sub : st2.a ⊆ window n (t + 1) := hst2_a_sub1.trans hst1_a_sub
    have hst2_r_sub : st2.r ⊆ window n (t + 1) := hst2_r_sub1.trans hst1_r_sub
    have hst2_a_sub_t : st2.a ⊆ window n t :=
      hst2_a_sub1.trans (hexp_a ▸ (Finset.erase_subset _ _).trans ih.a_sub)
    have hst2_r_sub_t : st2.r ⊆ window n t :=
      hst2_r_sub1.trans (hexp_r ▸ (Finset.erase_subset _ _).trans ih.r_sub)
    -- Preserve `r_top_ki` from `st` to `st2`
    have hr_top2 : ∀ a, 1 ≤ a → a ≤ t → ∀ i : ι,
        (st2.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i).card ≤ cap i ∧
        (∀ x ∈ st2.r, phiAt d col cap n k δ γ x = a → col x = i →
          ∀ y, IsRelevant k st2 n (t + 1) y → y ≤ t →
            phiAt d col cap n k δ γ y = a → col y = i → x ≤ y → y ∈ st2.r) ∧
        ((st2.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i).card < cap i →
          ∀ y, IsRelevant k st2 n (t + 1) y → y ≤ t →
            phiAt d col cap n k δ γ y = a → col y = i → y ∈ st2.r) := by
      intro a ha1 hat i
      obtain ⟨hcap_old, hup_old, hmax_old⟩ := ih.r_top_ki a ha1 hat i
      have hsub_r : st2.r ⊆ st.r := hst2_r_sub1.trans (hexp_r ▸ Finset.erase_subset _ _)
      have hfilt_sub :
          (st2.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i) ⊆
          (st.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i) :=
        Finset.filter_subset_filter _ hsub_r
      have hkeep_r : ∀ y, IsRelevant k st2 n (t + 1) y → y ∈ st.r → y ∈ st2.r := by
        intro y hyrel hyr
        have hy_ne : y ≠ expiredPoint n (t + 1) := by
          have := expiredPoint_lt_of_mem_window_succ hyrel.1; omega
        exact (hrel_keep2 y hyrel).2 (hexp_r ▸ Finset.mem_erase.mpr ⟨hy_ne, hyr⟩)
      refine ⟨(Finset.card_le_card hfilt_sub).trans hcap_old, ?_, ?_⟩
      · intro x hxr2 hxa hxi y hyrel hyt hya hyi hxy
        exact hkeep_r y hyrel
          (hup_old x (hsub_r hxr2) hxa hxi y (hrel_back y hyrel.1 hyt hyrel) hya hyi hxy)
      · intro hlt y hyrel hyt hya hyi
        by_contra hy_not
        have hy_not_old : y ∉ st.r := fun h ↦ hy_not (hkeep_r y hyrel h)
        have hcard_old_eq : (st.r.filter fun x ↦
            phiAt d col cap n k δ γ x = a ∧ col x = i).card = cap i := by
          change (st.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i).card ≤ cap i
            at hcap_old
          by_contra hne
          have hlt_old : ((runGuess d col cap n k δ γ t).r.filter fun x ↦
              phiAt d col cap n k δ γ x = a ∧ col x = i).card < cap i := by
            change (st.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i).card < cap i
            omega
          exact hy_not_old (hmax_old hlt_old y (hrel_back y hyrel.1 hyt hyrel) hya hyi)
        have hssub : (st2.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i) ⊂
            (st.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨hfilt_sub, fun hEq ↦ by rw [hEq, hcard_old_eq] at hlt; exact lt_irrefl _ hlt⟩
        obtain ⟨x, hxOld, hxNot2⟩ := Finset.exists_of_ssubset hssub
        obtain ⟨hxr_old, hxa, hxi⟩ := Finset.mem_filter.mp hxOld
        have hxr_not2 : x ∉ st2.r := fun h ↦ hxNot2 (Finset.mem_filter.mpr ⟨h, hxa, hxi⟩)
        have hy_lt_x : y < x := by
          by_contra hle; push Not at hle
          exact hy_not_old (hup_old x hxr_old hxa hxi y (hrel_back y hyrel.1 hyt hyrel) hya hyi hle)
        have hxW_t1 : x ∈ window n (t + 1) := by
          have hyW := mem_window_iff.mp hyrel.1
          have hxW := mem_window_iff.mp (ih.r_sub hxr_old)
          rw [mem_window_iff]; omega
        exact hxr_not2 (hkeep_r x (isRelevant_of_le hyrel hxW_t1 hy_lt_x.le) hxr_old)
    -- Stage 3 (`updateCoresetStep`)
    have hrel_t1 : IsRelevant k st2 n (t + 1) (t + 1) := by
      refine ⟨hwin_t1, ?_⟩
      by_cases hcard : st2.av.card ≤ k
      · exact Or.inl hcard
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < st2.av.card)
        exact Or.inr ⟨w, hw, (mem_window_iff.mp (hst2_av_sub hw)).2⟩
    have hstage3 :
        st3.a ⊆ window n (t + 1) ∧
        st3.r ⊆ window n (t + 1) ∧
        (∀ u ∈ st3.a, ∀ v ∈ st3.a, u ≠ v → δ * γ / 2 < d u v) ∧
        (∀ a ∈ st3.a, ∀ x, x ∈ st3.repsC a ↔ x ∈ st3.r ∧ phiAt d col cap n k δ γ x = a) ∧
        (∀ q, (q ∈ st3.a ∨ q ∈ st3.r) → IsRelevant k st2 n (t + 1) q) ∧
        (1 ≤ corRes.2.1 ∧ corRes.2.1 ≤ t + 1 ∧ d (t + 1) corRes.2.1 ≤ δ * γ / 2 ∧
          phiAt d col cap n k δ γ corRes.2.1 = corRes.2.1) ∧
        (∀ a ∈ st3.a, phiAt d col cap n k δ γ a = a) ∧
        (∀ a, 1 ≤ a → a ≤ t + 1 → ∀ i : ι,
          (st3.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i).card ≤ cap i ∧
          (∀ x ∈ st3.r, phiAt d col cap n k δ γ x = a → col x = i →
            ∀ y, IsRelevant k st2 n (t + 1) y →
              phiAt d col cap n k δ γ y = a → col y = i → x ≤ y → y ∈ st3.r) ∧
          ((st3.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i).card < cap i →
            ∀ y, IsRelevant k st2 n (t + 1) y →
              phiAt d col cap n k δ γ y = a → col y = i → y ∈ st3.r)) := by
      let eSet := @Finset.filter ℕ (fun a ↦ d (t + 1) a ≤ δ * γ / 2)
        (fun a ↦ Classical.propDecidable _) st2.a
      by_cases hE : eSet.Nonempty
      · obtain ⟨hphi_val, hst3_a_eq, hOv_branch, hNoOv_branch⟩ :=
          updateCoresetStep_of_nonempty d col cap δ γ st2 (t + 1) hE
        let i0 := col (t + 1)
        let aStar := pickMinColorAttractor col st2.repsC eSet hE i0
        have haStar_mem : aStar ∈ eSet := (pickMinColorAttractor_spec col st2.repsC eSet hE i0).1
        have haStar_a2 : aStar ∈ st2.a := (Finset.mem_filter.mp haStar_mem).1
        have haStar_dist : d (t + 1) aStar ≤ δ * γ / 2 := (Finset.mem_filter.mp haStar_mem).2
        have haStar_a : aStar ∈ st.a := Finset.erase_subset _ _ (hexp_a ▸ hst2_a_sub1 haStar_a2)
        have haStar_win : aStar ∈ window n t := ih.a_sub haStar_a
        have haStar_pos : 1 ≤ aStar := pos_of_mem_window haStar_win
        have haStar_le : aStar ≤ t := (mem_window_iff.mp haStar_win).2
        have haStar_fixed : phiAt d col cap n k δ γ aStar = aStar := ih.a_fixed aStar haStar_a
        have hphi_t1_eq : phiAt d col cap n k δ γ (t + 1) = aStar := hphi_t1.trans hphi_val
        let newReps := insert (t + 1) (st2.repsC aStar)
        let colorBucket := @Finset.filter ℕ (fun q ↦ col q = i0)
          (fun q ↦ Classical.propDecidable _) newReps
        let F2 := st2.r.filter fun x ↦ phiAt d col cap n k δ γ x = aStar ∧ col x = i0
        have hbucket_eq : colorBucket = insert (t + 1) F2 := by
          ext x
          simp only [colorBucket, newReps, F2, Finset.mem_filter, Finset.mem_insert]
          rw [hst2_repsC_eq aStar haStar_a2 x]
          constructor
          · rintro ⟨rfl | ⟨hxr, hphi⟩, hcol⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxr, hphi, hcol⟩
          · rintro (rfl | ⟨hxr, hphi, hcol⟩)
            · exact ⟨Or.inl rfl, rfl⟩
            · exact ⟨Or.inr ⟨hxr, hphi⟩, hcol⟩
        have ht1_not_F2 : t + 1 ∉ F2 := fun h ↦
          hnot_in_t st2.r hst2_r_sub_t (Finset.mem_filter.mp h).1
        have hbucket_card : colorBucket.card = F2.card + 1 := by
          rw [hbucket_eq, Finset.card_insert_of_notMem ht1_not_F2]
        have hst3_a_pair : ∀ u ∈ st3.a, ∀ v ∈ st3.a, u ≠ v → δ * γ / 2 < d u v := by
          intro u hu v hv hne
          rw [show st3.a = st2.a from hst3_a_eq] at hu hv
          exact ih.a_pairwise u (Finset.erase_subset _ _ (hexp_a ▸ hst2_a_sub1 hu))
            v (Finset.erase_subset _ _ (hexp_a ▸ hst2_a_sub1 hv)) hne
        have hst3_a_fixed : ∀ a ∈ st3.a, phiAt d col cap n k δ γ a = a := fun a ha ↦
          ih.a_fixed a (Finset.erase_subset _ _ (hexp_a ▸ hst2_a_sub1 (hst3_a_eq ▸ ha)))
        have hnone_t1 : ∀ y ∈ window n (t + 1), phiAt d col cap n k δ γ y ≠ t + 1 := by
          intro y hyW hphi
          by_cases hyt1 : y = t + 1
          · subst hyt1; rw [hphi_t1_eq] at hphi; omega
          · have hyt : y ≤ t := by have := (mem_window_iff.mp hyW).2; omega
            have := (ih.phi_spec y (pos_of_mem_window hyW) hyt).2.1; omega
        by_cases hOv : cap i0 < colorBucket.card
        · obtain ⟨hst3_r_eq, hst3_repsC_eq⟩ := hOv_branch hOv
          have hBne : colorBucket.Nonempty := Finset.card_pos.mp (by omega)
          let oRem := colorBucket.min' hBne
          have hF2_le : F2.card ≤ cap i0 := (hr_top2 aStar haStar_pos haStar_le i0).1
          have hF2_card : F2.card = cap i0 := by omega
          have hF2_ne : F2.Nonempty := Finset.card_pos.mp (by have := hcap i0; omega)
          have hoRem_in_F2 : oRem ∈ F2 := by
            have hmem : oRem ∈ insert (t + 1) F2 :=
              hbucket_eq ▸ Finset.min'_mem colorBucket hBne
            rcases Finset.mem_insert.mp hmem with hEq | hF
            · obtain ⟨w, hw⟩ := hF2_ne
              have hw_le : w ≤ t := hlt_t1 w (hst2_r_sub_t (Finset.mem_filter.mp hw).1)
              have hle_w : oRem ≤ w :=
                Finset.min'_le colorBucket w (by rw [hbucket_eq]; exact Finset.mem_insert_of_mem hw)
              omega
            · exact hF
          have hoRem_lt_t1 : oRem < t + 1 := by
            have := hlt_t1 oRem (hst2_r_sub_t (Finset.mem_filter.mp hoRem_in_F2).1); omega
          have hoRem_min : ∀ x ∈ F2, oRem ≤ x := fun x hx ↦
            Finset.min'_le colorBucket x (by rw [hbucket_eq]; exact Finset.mem_insert_of_mem hx)
          have hoRem_phi : phiAt d col cap n k δ γ oRem = aStar :=
            (Finset.mem_filter.mp hoRem_in_F2).2.1
          have hoRem_col : col oRem = i0 := (Finset.mem_filter.mp hoRem_in_F2).2.2
          refine ⟨hst3_a_eq ▸ hst2_a_sub,
            hst3_r_eq ▸ (Finset.erase_subset _ _).trans (Finset.insert_subset hwin_t1 hst2_r_sub),
            hst3_a_pair, ?_, ?_,
            by rw [hphi_val]; exact ⟨haStar_pos, Nat.le_succ_of_le haStar_le, haStar_dist,
              haStar_fixed⟩,
            hst3_a_fixed, ?_⟩
          · intro a ha x
            rw [show st3.a = st2.a from hst3_a_eq] at ha
            rw [show st3.repsC = Function.update st2.repsC aStar (newReps.erase oRem) from
              hst3_repsC_eq, show st3.r = (insert (t + 1) st2.r).erase oRem from hst3_r_eq]
            by_cases haa : a = aStar
            · subst haa
              simp only [Function.update_self, newReps, Finset.mem_erase, Finset.mem_insert]
              rw [hst2_repsC_eq aStar ha x]
              constructor
              · rintro ⟨hne, rfl | ⟨hxr, hphi⟩⟩
                · exact ⟨⟨hne, Or.inl rfl⟩, hphi_t1_eq⟩
                · exact ⟨⟨hne, Or.inr hxr⟩, hphi⟩
              · rintro ⟨⟨hne, rfl | hxr⟩, hphi⟩
                · exact ⟨hne, Or.inl rfl⟩
                · exact ⟨hne, Or.inr ⟨hxr, hphi⟩⟩
            · simp only [Function.update_of_ne haa, Finset.mem_erase, Finset.mem_insert]
              rw [hst2_repsC_eq a ha x]
              constructor
              · rintro ⟨hxr, hphi⟩
                have hx_ne : x ≠ oRem := fun hEq ↦ haa (hphi.symm.trans (hEq ▸ hoRem_phi))
                exact ⟨⟨hx_ne, Or.inr hxr⟩, hphi⟩
              · rintro ⟨⟨_, rfl | hxr⟩, hphi⟩
                · exact absurd (hphi_t1_eq.symm.trans hphi) (Ne.symm haa)
                · exact ⟨hxr, hphi⟩
          · intro q hq
            rcases hq with ha | hr
            · exact hst2_all_rel q (Or.inr (Or.inr (Or.inl (hst3_a_eq ▸ ha))))
            · rw [show st3.r = (insert (t + 1) st2.r).erase oRem from hst3_r_eq] at hr
              rcases Finset.mem_insert.mp (Finset.erase_subset _ _ hr) with rfl | hr2
              · exact hrel_t1
              · exact hst2_all_rel q (Or.inr (Or.inr (Or.inr hr2)))
          · intro a ha1 hat1 i
            by_cases hmatch : a = aStar ∧ i = i0
            · rcases hmatch with ⟨rfl, rfl⟩
              have hF3_eq : (st3.r.filter fun x ↦ phiAt d col cap n k δ γ x = aStar ∧ col x = i0) =
                  (insert (t + 1) F2).erase oRem := by
                ext x
                simp only [show st3.r = (insert (t + 1) st2.r).erase oRem from hst3_r_eq, F2,
                  Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
                constructor
                · rintro ⟨⟨hne, rfl | hxr⟩, hphi, hcol⟩
                  · exact ⟨hne, Or.inl rfl⟩
                  · exact ⟨hne, Or.inr ⟨hxr, hphi, hcol⟩⟩
                · rintro ⟨hne, rfl | ⟨hxr, hphi, hcol⟩⟩
                  · exact ⟨⟨hne, Or.inl rfl⟩, hphi_t1_eq, rfl⟩
                  · exact ⟨⟨hne, Or.inr hxr⟩, hphi, hcol⟩
              have hF3_card : (st3.r.filter fun x ↦
                  phiAt d col cap n k δ γ x = aStar ∧ col x = i0).card = cap i0 := by
                rw [hF3_eq, Finset.card_erase_of_mem (Finset.mem_insert_of_mem hoRem_in_F2),
                  Finset.card_insert_of_notMem ht1_not_F2, hF2_card]; omega
              refine ⟨hF3_card.le, ?_, fun hlt ↦ by omega⟩
              intro x hxr3 hxa hxi y hyrel hya hyi hxy
              by_cases hyt1 : y = t + 1
              · subst hyt1
                rw [show st3.r = (insert (t + 1) st2.r).erase oRem from hst3_r_eq]
                exact Finset.mem_erase.mpr ⟨hoRem_lt_t1.ne', Finset.mem_insert_self _ _⟩
              · have hyt : y ≤ t := by have := (mem_window_iff.mp hyrel.1).2; omega
                rw [show st3.r = (insert (t + 1) st2.r).erase oRem from hst3_r_eq] at hxr3 ⊢
                obtain ⟨hx_ne, hxins⟩ := Finset.mem_erase.mp hxr3
                have hxr2 : x ∈ st2.r := (Finset.mem_insert.mp hxins).resolve_left (by omega)
                have hyr2 := (hr_top2 aStar haStar_pos haStar_le i0).2.1 x hxr2 hxa hxi y hyrel
                  hyt hya hyi hxy
                have ho_lt_x : oRem < x :=
                  lt_of_le_of_ne (hoRem_min x (Finset.mem_filter.mpr ⟨hxr2, hxa, hxi⟩)) hx_ne.symm
                exact Finset.mem_erase.mpr ⟨(ho_lt_x.trans_le hxy).ne',
                  Finset.mem_insert_of_mem hyr2⟩
            · have hfilt_eq : (st3.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i) =
                  (st2.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i) := by
                ext x
                simp only [show st3.r = (insert (t + 1) st2.r).erase oRem from hst3_r_eq,
                  Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
                constructor
                · rintro ⟨⟨_, rfl | hxr⟩, hphi, hcol⟩
                  · exact absurd ⟨hphi.symm.trans hphi_t1_eq, hcol.symm⟩ hmatch
                  · exact ⟨hxr, hphi, hcol⟩
                · rintro ⟨hxr, hphi, hcol⟩
                  have hx_ne : x ≠ oRem := fun hEq ↦
                    hmatch ⟨hphi.symm.trans (hEq ▸ hoRem_phi), hcol.symm.trans (hEq ▸ hoRem_col)⟩
                  exact ⟨⟨hx_ne, Or.inr hxr⟩, hphi, hcol⟩
              by_cases hat : a ≤ t
              · obtain ⟨hcap2, hup2, hmax2⟩ := hr_top2 a ha1 hat i
                rw [hfilt_eq]
                refine ⟨hcap2, ?_, ?_⟩
                · intro x hxr3 hxa hxi y hyrel hya hyi hxy
                  have hyt1 : y ≠ t + 1 := fun hEq ↦
                    hmatch ⟨hya.symm.trans (hEq ▸ hphi_t1_eq), hyi.symm.trans (by subst hEq; rfl)⟩
                  have hyt : y ≤ t := by have := (mem_window_iff.mp hyrel.1).2; omega
                  have hxr2 : x ∈ st2.r := by
                    have hm : x ∈ st3.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i :=
                      Finset.mem_filter.mpr ⟨hxr3, hxa, hxi⟩
                    rw [hfilt_eq] at hm; exact (Finset.mem_filter.mp hm).1
                  have hm : y ∈ st2.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i :=
                    Finset.mem_filter.mpr ⟨hup2 x hxr2 hxa hxi y hyrel hyt hya hyi hxy, hya, hyi⟩
                  rw [← hfilt_eq] at hm; exact (Finset.mem_filter.mp hm).1
                · intro hlt y hyrel hya hyi
                  have hyt1 : y ≠ t + 1 := fun hEq ↦
                    hmatch ⟨hya.symm.trans (hEq ▸ hphi_t1_eq), hyi.symm.trans (by subst hEq; rfl)⟩
                  have hyt : y ≤ t := by have := (mem_window_iff.mp hyrel.1).2; omega
                  have hm : y ∈ st2.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i :=
                    Finset.mem_filter.mpr ⟨hmax2 hlt y hyrel hyt hya hyi, hya, hyi⟩
                  rw [← hfilt_eq] at hm; exact (Finset.mem_filter.mp hm).1
              · have ha_eq : a = t + 1 := by omega
                subst ha_eq
                have hempty : (st3.r.filter fun x ↦
                    phiAt d col cap n k δ γ x = t + 1 ∧ col x = i) = ∅ := by
                  rw [hfilt_eq, Finset.filter_eq_empty_iff]
                  intro x hxr2 ⟨hphi, _⟩; exact hnone_t1 x (hst2_r_sub hxr2) hphi
                rw [hempty, Finset.card_empty]
                exact ⟨Nat.zero_le _, fun _ _ _ _ y hyrel hya _ _ ↦ absurd hya (hnone_t1 y hyrel.1),
                  fun _ y hyrel hya _ ↦ absurd hya (hnone_t1 y hyrel.1)⟩
        · -- No overflow (`F2.card < cap i0`)
          obtain ⟨hst3_r_eq, hst3_repsC_eq⟩ := hNoOv_branch hOv
          have hF2_lt : F2.card < cap i0 := by omega
          refine ⟨hst3_a_eq ▸ hst2_a_sub,
            hst3_r_eq ▸ Finset.insert_subset hwin_t1 hst2_r_sub, hst3_a_pair, ?_, ?_,
            by rw [hphi_val]; exact ⟨haStar_pos, Nat.le_succ_of_le haStar_le, haStar_dist,
              haStar_fixed⟩,
            hst3_a_fixed, ?_⟩
          · intro a ha x
            rw [show st3.a = st2.a from hst3_a_eq] at ha
            rw [show st3.repsC = Function.update st2.repsC aStar newReps from hst3_repsC_eq,
              show st3.r = insert (t + 1) st2.r from hst3_r_eq]
            by_cases haa : a = aStar
            · subst haa
              simp only [Function.update_self, newReps, Finset.mem_insert]
              rw [hst2_repsC_eq aStar ha x]
              constructor
              · rintro (rfl | ⟨hxr, hphi⟩)
                · exact ⟨Or.inl rfl, hphi_t1_eq⟩
                · exact ⟨Or.inr hxr, hphi⟩
              · rintro ⟨rfl | hxr, hphi⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hxr, hphi⟩
            · simp only [Function.update_of_ne haa, Finset.mem_insert]
              rw [hst2_repsC_eq a ha x]
              constructor
              · rintro ⟨hxr, hphi⟩; exact ⟨Or.inr hxr, hphi⟩
              · rintro ⟨rfl | hxr, hphi⟩
                · exact absurd (hphi_t1_eq.symm.trans hphi) (Ne.symm haa)
                · exact ⟨hxr, hphi⟩
          · intro q hq
            rcases hq with ha | hr
            · exact hst2_all_rel q (Or.inr (Or.inr (Or.inl (hst3_a_eq ▸ ha))))
            · rw [show st3.r = insert (t + 1) st2.r from hst3_r_eq] at hr
              rcases Finset.mem_insert.mp hr with rfl | hr2
              · exact hrel_t1
              · exact hst2_all_rel q (Or.inr (Or.inr (Or.inr hr2)))
          · intro a ha1 hat1 i
            by_cases hmatch : a = aStar ∧ i = i0
            · rcases hmatch with ⟨rfl, rfl⟩
              have hF3_eq : (st3.r.filter fun x ↦ phiAt d col cap n k δ γ x = aStar ∧ col x = i0) =
                  insert (t + 1) F2 := by
                ext x
                simp only [show st3.r = insert (t + 1) st2.r from hst3_r_eq, F2,
                  Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hxr, hphi, hcol⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hxr, hphi, hcol⟩
                · rintro (rfl | ⟨hxr, hphi, hcol⟩)
                  · exact ⟨Or.inl rfl, hphi_t1_eq, rfl⟩
                  · exact ⟨Or.inr hxr, hphi, hcol⟩
              have hF3_card : (st3.r.filter fun x ↦
                  phiAt d col cap n k δ γ x = aStar ∧ col x = i0).card = F2.card + 1 := by
                rw [hF3_eq, Finset.card_insert_of_notMem ht1_not_F2]
              have hall_in : ∀ y, IsRelevant k st2 n (t + 1) y →
                  phiAt d col cap n k δ γ y = aStar → col y = i0 → y ∈ st3.r := by
                intro y hyrel hya hyi
                rw [show st3.r = insert (t + 1) st2.r from hst3_r_eq]
                by_cases hyt1 : y = t + 1
                · subst hyt1; exact Finset.mem_insert_self _ _
                · have hyt : y ≤ t := by have := (mem_window_iff.mp hyrel.1).2; omega
                  exact Finset.mem_insert_of_mem
                    ((hr_top2 aStar haStar_pos haStar_le i0).2.2 hF2_lt y hyrel hyt hya hyi)
              exact ⟨by omega, fun _ _ _ _ y hyrel hya hyi _ ↦ hall_in y hyrel hya hyi,
                fun _ y hyrel hya hyi ↦ hall_in y hyrel hya hyi⟩
            · have hfilt_eq : (st3.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i) =
                  (st2.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i) := by
                ext x
                simp only [show st3.r = insert (t + 1) st2.r from hst3_r_eq,
                  Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hxr, hphi, hcol⟩
                  · exact absurd ⟨hphi.symm.trans hphi_t1_eq, hcol.symm⟩ hmatch
                  · exact ⟨hxr, hphi, hcol⟩
                · rintro ⟨hxr, hphi, hcol⟩; exact ⟨Or.inr hxr, hphi, hcol⟩
              by_cases hat : a ≤ t
              · obtain ⟨hcap2, hup2, hmax2⟩ := hr_top2 a ha1 hat i
                rw [hfilt_eq]
                refine ⟨hcap2, ?_, ?_⟩
                · intro x hxr3 hxa hxi y hyrel hya hyi hxy
                  have hyt1 : y ≠ t + 1 := fun hEq ↦
                    hmatch ⟨hya.symm.trans (hEq ▸ hphi_t1_eq), hyi.symm.trans (by subst hEq; rfl)⟩
                  have hyt : y ≤ t := by have := (mem_window_iff.mp hyrel.1).2; omega
                  have hxr2 : x ∈ st2.r := by
                    have hm : x ∈ st3.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i :=
                      Finset.mem_filter.mpr ⟨hxr3, hxa, hxi⟩
                    rw [hfilt_eq] at hm; exact (Finset.mem_filter.mp hm).1
                  exact hst3_r_eq ▸ Finset.mem_insert_of_mem
                    (hup2 x hxr2 hxa hxi y hyrel hyt hya hyi hxy)
                · intro hlt y hyrel hya hyi
                  have hyt1 : y ≠ t + 1 := fun hEq ↦
                    hmatch ⟨hya.symm.trans (hEq ▸ hphi_t1_eq), hyi.symm.trans (by subst hEq; rfl)⟩
                  have hyt : y ≤ t := by have := (mem_window_iff.mp hyrel.1).2; omega
                  exact hst3_r_eq ▸ Finset.mem_insert_of_mem (hmax2 hlt y hyrel hyt hya hyi)
              · have ha_eq : a = t + 1 := by omega
                subst ha_eq
                have hempty : (st3.r.filter fun x ↦
                    phiAt d col cap n k δ γ x = t + 1 ∧ col x = i) = ∅ := by
                  rw [hfilt_eq, Finset.filter_eq_empty_iff]
                  intro x hxr2 ⟨hphi, _⟩; exact hnone_t1 x (hst2_r_sub hxr2) hphi
                rw [hempty, Finset.card_empty]
                exact ⟨Nat.zero_le _, fun _ _ _ _ y hyrel hya _ _ ↦ absurd hya (hnone_t1 y hyrel.1),
                  fun _ y hyrel hya _ ↦ absurd hya (hnone_t1 y hyrel.1)⟩
      · -- Branch `eSet = ∅`
        obtain ⟨hst3_eq, hphi_val⟩ := updateCoresetStep_of_empty d col cap δ γ st2 (t + 1) hE
        have hst3_a_eq : st3.a = insert (t + 1) st2.a := by
          rw [show st3 = corRes.1 from rfl, hst3_eq]
        have hst3_r_eq : st3.r = insert (t + 1) st2.r := by
          rw [show st3 = corRes.1 from rfl, hst3_eq]
        have hst3_repsC_eq : st3.repsC = Function.update st2.repsC (t + 1) {t + 1} := by
          rw [show st3 = corRes.1 from rfl, hst3_eq]
        have hphi_t1_self : phiAt d col cap n k δ γ (t + 1) = t + 1 := hphi_t1.trans hphi_val
        have hgt_e : ∀ a ∈ st2.a, δ * γ / 2 < d (t + 1) a := by
          intro a ha
          by_contra hle; push Not at hle
          exact hE ⟨a, Finset.mem_filter.mpr ⟨ha, hle⟩⟩
        refine ⟨hst3_a_eq ▸ Finset.insert_subset hwin_t1 hst2_a_sub,
          hst3_r_eq ▸ Finset.insert_subset hwin_t1 hst2_r_sub, ?_, ?_, ?_,
          by rw [hphi_val]; exact ⟨Nat.succ_pos t, le_rfl, by rw [hself]; positivity, hphi_t1_self⟩,
          ?_, ?_⟩
        · intro u hu v hv hne
          rw [hst3_a_eq] at hu hv
          rcases Finset.mem_insert.mp hu with rfl | hu2 <;>
            rcases Finset.mem_insert.mp hv with rfl | hv2
          · exact absurd rfl hne
          · exact hgt_e v hv2
          · rw [hsymm]; exact hgt_e u hu2
          · exact ih.a_pairwise u (Finset.erase_subset _ _ (hexp_a ▸ hst2_a_sub1 hu2))
              v (Finset.erase_subset _ _ (hexp_a ▸ hst2_a_sub1 hv2)) hne
        · intro a ha x
          rw [hst3_a_eq] at ha; rw [hst3_repsC_eq, hst3_r_eq]
          rcases Finset.mem_insert.mp ha with rfl | ha2
          · simp only [Function.update_self, Finset.mem_singleton, Finset.mem_insert]
            constructor
            · rintro rfl; exact ⟨Or.inl rfl, hphi_t1_self⟩
            · rintro ⟨rfl | hxr2, hphi⟩
              · rfl
              · have hxW := hst2_r_sub_t hxr2
                have := (ih.phi_spec x (pos_of_mem_window hxW) (hlt_t1 x hxW)).2.1
                have := hlt_t1 x hxW; omega
          · have ha_ne : a ≠ t + 1 := fun hEq ↦ hnot_in_t st2.a hst2_a_sub_t (hEq ▸ ha2)
            simp only [Function.update_of_ne ha_ne, Finset.mem_insert]
            rw [hst2_repsC_eq a ha2 x]
            constructor
            · rintro ⟨hxr2, hphi⟩; exact ⟨Or.inr hxr2, hphi⟩
            · rintro ⟨rfl | hxr2, hphi⟩
              · exact absurd (hphi_t1_self.symm.trans hphi) (Ne.symm ha_ne)
              · exact ⟨hxr2, hphi⟩
        · intro q hq
          rcases hq with ha | hr
          · rw [hst3_a_eq] at ha
            rcases Finset.mem_insert.mp ha with rfl | ha2
            · exact hrel_t1
            · exact hst2_all_rel q (Or.inr (Or.inr (Or.inl ha2)))
          · rw [hst3_r_eq] at hr
            rcases Finset.mem_insert.mp hr with rfl | hr2
            · exact hrel_t1
            · exact hst2_all_rel q (Or.inr (Or.inr (Or.inr hr2)))
        · intro a ha
          rw [hst3_a_eq] at ha
          rcases Finset.mem_insert.mp ha with rfl | ha2
          · exact hphi_t1_self
          · exact ih.a_fixed a (Finset.erase_subset _ _ (hexp_a ▸ hst2_a_sub1 ha2))
        · intro a ha1 hat1 i
          by_cases hat : a ≤ t
          · have hfilt_eq : (st3.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i) =
                (st2.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i) := by
              ext x
              simp only [hst3_r_eq, Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxr2, hphi, hcol⟩
                · rw [hphi_t1_self] at hphi; omega
                · exact ⟨hxr2, hphi, hcol⟩
              · rintro ⟨hxr2, hphi, hcol⟩; exact ⟨Or.inr hxr2, hphi, hcol⟩
            obtain ⟨hcap2, hup2, hmax2⟩ := hr_top2 a ha1 hat i
            rw [hfilt_eq]
            refine ⟨hcap2, ?_, ?_⟩
            · intro x hxr3 hxa hxi y hyrel hya hyi hxy
              have hyt1 : y ≠ t + 1 := fun hEq ↦ by subst hEq; rw [hphi_t1_self] at hya; omega
              have hyt : y ≤ t := by have := (mem_window_iff.mp hyrel.1).2; omega
              have hxr2 : x ∈ st2.r := by
                have hm : x ∈ st3.r.filter fun x ↦ phiAt d col cap n k δ γ x = a ∧ col x = i :=
                  Finset.mem_filter.mpr ⟨hxr3, hxa, hxi⟩
                rw [hfilt_eq] at hm; exact (Finset.mem_filter.mp hm).1
              exact hst3_r_eq ▸ Finset.mem_insert_of_mem
                (hup2 x hxr2 hxa hxi y hyrel hyt hya hyi hxy)
            · intro hlt y hyrel hya hyi
              have hyt1 : y ≠ t + 1 := fun hEq ↦ by subst hEq; rw [hphi_t1_self] at hya; omega
              have hyt : y ≤ t := by have := (mem_window_iff.mp hyrel.1).2; omega
              exact hst3_r_eq ▸ Finset.mem_insert_of_mem (hmax2 hlt y hyrel hyt hya hyi)
          · have ha_eq : a = t + 1 := by omega
            subst ha_eq
            have honly : ∀ y ∈ window n (t + 1), phiAt d col cap n k δ γ y = t + 1 → y = t + 1 := by
              intro y hyW hphi
              by_contra hne
              have hyt : y ≤ t := by have := (mem_window_iff.mp hyW).2; omega
              have := (ih.phi_spec y (pos_of_mem_window hyW) hyt).2.1; omega
            have hsub_sing : (st3.r.filter fun x ↦
                phiAt d col cap n k δ γ x = t + 1 ∧ col x = i) ⊆ {t + 1} := by
              intro x hx
              obtain ⟨hxr3, hphi, _⟩ := Finset.mem_filter.mp hx
              have hxW : x ∈ window n (t + 1) := by
                rw [hst3_r_eq] at hxr3
                rcases Finset.mem_insert.mp hxr3 with rfl | hxr2
                · exact hwin_t1
                · exact hst2_r_sub hxr2
              exact Finset.mem_singleton.mpr (honly x hxW hphi)
            refine ⟨(Finset.card_le_card hsub_sing).trans
                (by simpa using Nat.succ_le_of_lt (hcap i)), ?_, ?_⟩
            · intro _ _ _ _ y hyrel hya _ _
              rw [honly y hyrel.1 hya, hst3_r_eq]; exact Finset.mem_insert_self _ _
            · intro _ y hyrel hya _
              rw [honly y hyrel.1 hya, hst3_r_eq]; exact Finset.mem_insert_self _ _
    -- Assemble all 18 fields at `t + 1`
    obtain ⟨hst3_a_sub, hst3_r_sub, hst3_a_pair, hst3_repsC_eq, hst3_all_rel_ar, hphi_t1_spec,
      hst3_a_fixed, hst3_r_top⟩ := hstage3
    have hrel_eq : ∀ q, IsRelevant k st3 n (t + 1) q ↔ IsRelevant k st2 n (t + 1) q := fun q ↦ by
      simp only [IsRelevant, hst3_av]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun, hst3_av]; exact hst2_av_sub
    · rw [hrun, hst3_rv]; exact hst2_rv_sub
    · rw [hrun]; exact hst3_a_sub
    · rw [hrun]; exact hst3_r_sub
    · rw [hrun, hst3_av]; exact hst2_av_card
    · rw [hrun, hst3_av]; exact hst2_av_pair
    · rw [hrun]; exact hst3_a_pair
    · rw [hrun, hst3_av, hst3_rv, hst3_repV]; exact hst2_repV_av
    · rw [hrun, hst3_av, hst3_rv, hst3_repV]; exact hst2_repV_sound
    · rw [hrun, hst3_rv]; exact hst2_rv_inj
    · rw [hrun]; exact hst3_repsC_eq
    · intro q hq
      rw [hrun, hrel_eq]
      rw [hrun, hst3_av, hst3_rv] at hq
      rcases hq with hav | hrv | ha | hr
      · exact hst2_all_rel q (Or.inl hav)
      · exact hst2_all_rel q (Or.inr (Or.inl hrv))
      · exact hst3_all_rel_ar q (Or.inl ha)
      · exact hst3_all_rel_ar q (Or.inr hr)
    · intro s hs1 hst1
      by_cases hst : s ≤ t
      · exact ih.psi_spec s hs1 hst
      · have hs_eq : s = t + 1 := by omega
        subst hs_eq; rw [hpsi_t1]; exact hpsi_t1_spec
    · intro s hs1 hst1
      by_cases hst : s ≤ t
      · exact ih.phi_spec s hs1 hst
      · have hs_eq : s = t + 1 := by omega
        subst hs_eq; rw [hphi_t1]; exact hphi_t1_spec
    · rw [hrun, hst3_av]; exact hst2_av_fixed
    · rw [hrun]; exact hst3_a_fixed
    · intro q hrel
      rw [hrun, hst3_rv]
      exact hst2_rv_cov q ((hrel_eq q).mp (hrun ▸ hrel))
    · intro a ha1 hat1 i
      obtain ⟨h1, h2, h3⟩ := hst3_r_top a ha1 hat1 i
      refine ⟨hrun.symm ▸ h1, fun x hxr hxa hxi y hyrel hya hyi hxy ↦ ?_,
        fun hlt y hyrel hya hyi ↦ ?_⟩
      · rw [hrun] at hxr hyrel ⊢
        exact h2 x hxr hxa hxi y ((hrel_eq y).mp hyrel) hya hyi hxy
      · rw [hrun] at hlt hyrel ⊢
        exact h3 hlt y ((hrel_eq y).mp hyrel) hya hyi

/-- **Lemma 1 (`lem:invariants`)**: for every guess `γ ≥ 0`, precision `δ ≥ 0`, and time `t : ℕ`,
after executing `Update` up to time `t`:
1. If `|AV_{γ,t}| ≤ k`, then every `q ∈ W_t` satisfies `(a) d(q, RV_{γ,t}) ≤ 4γ` and
   `(b) d(q, R_{γ,t}) ≤ δγ`.
2. If `|AV_{γ,t}| > k`, then every `q ∈ W_t` with `min_{v ∈ AV_{γ,t}} v ≤ q` satisfies
   `(a) d(q, RV_{γ,t}) ≤ 4γ` and `(b) d(q, R_{γ,t}) ≤ δγ`. -/
theorem lemma_invariants {ι : Type*} {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (t : ℕ) :
    let st := runGuess d col cap n k δ γ t
    (st.av.card ≤ k → ∀ q ∈ window n t,
      centerDist d st.rv q ≤ ((4 * γ : ℝ) : WithTop ℝ) ∧
      centerDist d st.r q ≤ ((δ * γ : ℝ) : WithTop ℝ)) ∧
    (∀ hgt : k < st.av.card, ∀ q ∈ window n t,
      st.av.min' (Finset.card_pos.mp (by omega)) ≤ q →
      centerDist d st.rv q ≤ ((4 * γ : ℝ) : WithTop ℝ) ∧
      centerDist d st.r q ≤ ((δ * γ : ℝ) : WithTop ℝ)) := by
  classical
  have hinv := runGuess_invariant hself hsymm col cap hcap hn k hδ hγ t
  have hcore : ∀ q, IsRelevant k (runGuess d col cap n k δ γ t) n t q →
      centerDist d (runGuess d col cap n k δ γ t).rv q ≤ ((4 * γ : ℝ) : WithTop ℝ) ∧
      centerDist d (runGuess d col cap n k δ γ t).r q ≤ ((δ * γ : ℝ) : WithTop ℝ) := by
    intro q hrel
    have hq1 : 1 ≤ q := pos_of_mem_window hrel.1
    have hqt : q ≤ t := (mem_window_iff.mp hrel.1).2
    constructor
    · rw [centerDist_le_coe_iff]
      obtain ⟨x, hxrv, hxpsi, _⟩ := hinv.rv_covers q hrel
      have hxW := hinv.rv_sub hxrv
      have hqpsi := (hinv.psi_spec q hq1 hqt).2.2.1
      have hxpsi_d := (hinv.psi_spec x (pos_of_mem_window hxW) (mem_window_iff.mp hxW).2).2.2.1
      refine ⟨x, hxrv, ?_⟩
      have h1 : d q x ≤ d q (psiAt d col cap n k δ γ q) +
          d (psiAt d col cap n k δ γ q) x := htri _ _ _
      have h2 : d (psiAt d col cap n k δ γ q) x = d x (psiAt d col cap n k δ γ x) := by
        rw [hxpsi, hsymm]
      linarith
    · rw [centerDist_le_coe_iff]
      set a := phiAt d col cap n k δ γ q
      have ha_spec := hinv.phi_spec q hq1 hqt
      have htop := hinv.r_top_ki a ha_spec.1 (ha_spec.2.1.trans hqt) (col q)
      have hex_y : ∃ y ∈ (runGuess d col cap n k δ γ t).r,
          phiAt d col cap n k δ γ y = a := by
        by_cases hlt : ((runGuess d col cap n k δ γ t).r.filter fun x ↦
            phiAt d col cap n k δ γ x = a ∧ col x = col q).card < cap (col q)
        · exact ⟨q, htop.2.2 hlt q hrel rfl rfl, rfl⟩
        · have hpos : 0 < ((runGuess d col cap n k δ γ t).r.filter fun x ↦
              phiAt d col cap n k δ γ x = a ∧ col x = col q).card := by
            have := hcap (col q); omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.1⟩
      obtain ⟨y, hyr, hyphi⟩ := hex_y
      have hyW := hinv.r_sub hyr
      have hy_d := (hinv.phi_spec y (pos_of_mem_window hyW) (mem_window_iff.mp hyW).2).2.2.1
      refine ⟨y, hyr, ?_⟩
      have h1 : d q y ≤ d q a + d a y := htri _ _ _
      have h2 : d a y = d y (phiAt d col cap n k δ γ y) := by rw [hyphi, hsymm]
      linarith [ha_spec.2.2.1]
  refine ⟨fun hle q hqW ↦ hcore q ⟨hqW, Or.inl hle⟩, fun hgt q hqW hmin ↦
    hcore q ⟨hqW, Or.inr ⟨_, Finset.min'_mem _ (Finset.card_pos.mp (by omega)), hmin⟩⟩⟩

end Papers.arxiv_2503_05260
