module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen,
   "Traffic-Oblivious Multi-Commodity Flow Network Design", arXiv:2504.16744,
   https://arxiv.org/abs/2504.16744, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2025.32. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16744.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Excess

/-!
# Structural Results for MMCFS (Section 3 of arXiv:2504.16744)

Formalizes Section 3 (`sec:structural`, `main.tex:556-744`):

- **Theorem 1 (`th:super_t`)**: `isMMCFSFeasible_iff_fullTrafficMatrix` — an edge set `A ⊆ E` is
  a feasible MMCFS solution iff `α • T_E` is routable in `A`.
- **Observation 3 (`th:direct_flow`)**: `exists_direct_edgeMCF` (for general multidigraphs with
  edge-indexed commodities) and `exists_direct_mcf_of_isSimple` (for simple digraphs with
  vertex-pair commodities) — there exists a routing in `A` sending `T(e)` directly along every
  edge `e ∈ A`.
- **Theorem 2 (`main.tex:681-726`)**: `card_div_opt_le_min_meanCap` — upper bound on `|A| / |O|`
  in terms of mean edge capacities with parallel-edge factor `θ ∈ {1, 2}`.
- **Corollary 1 (`th:mcfs_trivial_approx`)**: `trivial_approx_ratio` and tightness on a bundle
  of parallel edges (`exists_parallel_bundle_tight_ratio`, `main.tex:734-737`).
- **Corollary 2 (`th:mcfs_unit_cap_approx`)**: `unit_cap_approx_ratio` for uniform capacities.
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti

namespace CapacitatedDigraph

variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype V] [DecidableEq V]

/-! ### Theorem 1 (`th:super_t`): Reduction to the single traffic matrix `T_E` -/

/-- The full-capacity traffic matrix `T_E` is always routable in `E` (`Set.univ`). -/
theorem isRoutableIn_univ_fullTrafficMatrix (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] :
    G.IsRoutableIn Set.univ G.fullTrafficMatrix := by
  classical
  have h1 : G.fullTrafficMatrix = G.fullTrafficMatrix.scale (zero_le_one : (0 : K) ≤ 1) := by
    ext s t
    simp
  rw [h1, G.isRoutableIn_fullTrafficMatrix_iff_isEdgeRoutableIn zero_le_one Set.univ]
  refine ⟨fun c ↦ singleEdgeFlow c (G.ecap c),
    fun c e ↦ singleEdgeFlow_nonneg (G.ecap_pos c).le e,
    fun c ↦ by dsimp only; rw [one_mul]; exact G.flowConserves_singleEdgeFlow c (G.ecap c),
    fun e ↦ by rw [sum_singleEdgeFlow],
    fun _ h _ ↦ absurd (Set.mem_univ _) h⟩

/-- **Theorem 1 (`th:super_t`, `main.tex:580-626`)**: An edge set `A ⊆ E` is a feasible MMCFS
solution for `(G, cap, α)` if and only if `α • T_E` is routable in `A`. -/
theorem isMMCFSFeasible_iff_fullTrafficMatrix (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα : 0 ≤ α) (A : Set G.Edge) :
    G.IsMMCFSFeasible hα A ↔ G.IsRoutableIn A (G.fullTrafficMatrix.scale hα) := by
  constructor
  · intro hfeas
    exact hfeas G.fullTrafficMatrix G.isRoutableIn_univ_fullTrafficMatrix
  · intro hrout T ⟨fT, hfT_nn, hfT_cons, hfT_cap, _⟩
    obtain ⟨g, hg_nn, hg_cons, hg_cap, hg_supp⟩ :=
      (G.isRoutableIn_fullTrafficMatrix_iff_isEdgeRoutableIn hα A).1 hrout
    let f : V → V → G.Edge → K := fun s t e ↦ ∑ c : G.Edge, (fT s t c / G.ecap c) * g c e
    refine ⟨f,
      fun s t e ↦ Finset.sum_nonneg fun c _ ↦
        mul_nonneg (div_nonneg (hfT_nn s t c) (G.ecap_pos c).le) (hg_nn c e),
      fun s t v ↦ ?_,
      fun e ↦ ?_,
      fun e he s t ↦ Finset.sum_eq_zero fun c _ ↦ by rw [hg_supp e he c, mul_zero]⟩
    · -- Flow conservation: sum scaled excesses over all edges `c`.
      have hex := G.excessAt_toAssignment_sum Finset.univ
        (fun c e ↦ (fT s t c / G.ecap c) * g c e) v
      change excessAt (G.toAssignment (fun e ↦ ∑ c : G.Edge, (fT s t c / G.ecap c) * g c e)) v = _
      rw [hex]
      have hterm : ∀ c : G.Edge,
          excessAt (G.toAssignment (fun e ↦ (fT s t c / G.ecap c) * g c e)) v =
            α * ((if v = c.2.1 then fT s t c else 0) - (if v = c.1 then fT s t c else 0)) := by
        intro c
        have hsc := G.flowConserves_smul (fT s t c / G.ecap c) (hg_cons c) v
        change excessAt (G.toAssignment ((fT s t c / G.ecap c) • g c)) v = _
        rw [hsc]
        dsimp only
        have hne : G.ecap c ≠ 0 := (G.ecap_pos c).ne'
        have hmul : fT s t c / G.ecap c * (α * G.ecap c) = α * fT s t c := by
          field_simp [hne]
        rw [hmul]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hin : ∑ c : G.Edge, (if v = c.2.1 then fT s t c else 0) =
          ∑ w : V, ∑ a : G.Hom w v, fT s t ⟨w, v, a⟩ := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Fintype.sum_sigma]
        have hinner : ∀ u : V,
            (∑ a : G.Hom w u, if v = u then fT s t ⟨w, u, a⟩ else 0) =
              if u = v then ∑ a : G.Hom w u, fT s t ⟨w, u, a⟩ else 0 := by
          intro u
          by_cases huv : u = v
          · subst huv; simp
          · have hvu : v ≠ u := Ne.symm huv
            simp [huv, hvu]
        rw [Finset.sum_congr rfl fun u _ ↦ hinner u, Finset.sum_ite_eq' Finset.univ v]
        simp
      have hout : ∑ c : G.Edge, (if v = c.1 then fT s t c else 0) =
          ∑ w : V, ∑ a : G.Hom v w, fT s t ⟨v, w, a⟩ := by
        rw [Fintype.sum_sigma]
        have houter : ∀ u : V,
            (∑ x : Σ w : V, G.Hom u w, if v = u then fT s t ⟨u, x.1, x.2⟩ else 0) =
              if u = v then ∑ w : V, ∑ a : G.Hom u w, fT s t ⟨u, w, a⟩ else 0 := by
          intro u
          by_cases huv : u = v
          · subst huv; simp [Fintype.sum_sigma]
          · have hvu : v ≠ u := Ne.symm huv
            simp [huv, hvu]
        rw [Finset.sum_congr rfl fun u _ ↦ houter u, Finset.sum_ite_eq' Finset.univ v]
        simp
      rw [hin, hout]
      have hcons := hfT_cons s t v
      rw [excessAt_def] at hcons
      change α * (∑ w : V, ∑ a : G.Hom w v, G.toAssignment (fT s t) a -
        ∑ w : V, ∑ a : G.Hom v w, G.toAssignment (fT s t) a) = _
      rw [hcons, mul_sub]
      simp only [TrafficMatrix.scale_demand]
      split_ifs <;> ring
    · -- Capacity constraint: swap sums and bound `(∑ s t fT s t c) / cap c ≤ 1`.
      calc ∑ s : V, ∑ t : V, f s t e
          = ∑ s : V, ∑ t : V, ∑ c : G.Edge, (fT s t c / G.ecap c) * g c e := rfl
        _ = ∑ c : G.Edge, ((∑ s : V, ∑ t : V, fT s t c) / G.ecap c) * g c e := by
            rw [Finset.sum_comm]
            trans ∑ s : V, ∑ c : G.Edge, ∑ t : V, (fT s t c / G.ecap c) * g c e
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              simp_rw [← Finset.sum_mul, ← Finset.sum_div]
        _ ≤ ∑ c : G.Edge, 1 * g c e := by
            refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right ?_ (hg_nn c e)
            exact (div_le_one (G.ecap_pos c)).2 (hfT_cap c)
        _ = ∑ c : G.Edge, g c e := by simp
        _ ≤ G.ecap e := hg_cap e

/-- Corollary of Theorem 1: MMCFS feasibility is equivalent to edge-indexed routability of
`fun e ↦ α * cap e`. -/
theorem isMMCFSFeasible_iff_isEdgeRoutableIn (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα : 0 ≤ α) (A : Set G.Edge) :
    G.IsMMCFSFeasible hα A ↔ G.IsEdgeRoutableIn A (fun e ↦ α * G.ecap e) :=
  (G.isMMCFSFeasible_iff_fullTrafficMatrix hα A).trans
    (G.isRoutableIn_fullTrafficMatrix_iff_isEdgeRoutableIn hα A)

/-! ### Observation 3 (`th:direct_flow`): Direct-flow routing on edges in `A` -/

/-- Generic algebraic induction proving Observation 3 (`th:direct_flow`, `main.tex:640-670`):
for any finite commodity index type `ι` with an injection `emb : G.Edge → ι` on `A`, any routing
of demands `d` in `A` (with `d (emb e) ≤ cap e` for `e ∈ A`) can be transformed into one sending
`d (emb e)` directly along every edge `e ∈ A`. -/
private theorem exists_direct_mcf_generic {ι : Type*} [Fintype ι]
    (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)] [DecidableEq G.Edge]
    (s₀ t₀ : ι → V) (d : ι → K) (A : Finset G.Edge)
    (emb : G.Edge → ι)
    (hemb_inj : ∀ e₁ ∈ A, ∀ e₂ ∈ A, emb e₁ = emb e₂ → e₁ = e₂)
    (hemb_src : ∀ e ∈ A, s₀ (emb e) = e.1)
    (hemb_tgt : ∀ e ∈ A, t₀ (emb e) = e.2.1)
    (hd_nn : ∀ i, 0 ≤ d i)
    (hd_le : ∀ e ∈ A, d (emb e) ≤ G.ecap e)
    (f₀ : ι → G.Edge → K)
    (hf₀_nn : ∀ i e, 0 ≤ f₀ i e)
    (hf₀_cons : ∀ i, G.FlowConserves (s₀ i) (t₀ i) (d i) (f₀ i))
    (hf₀_cap : ∀ e : G.Edge, ∑ i : ι, f₀ i e ≤ G.ecap e)
    (hf₀_supp : ∀ e : G.Edge, e ∉ (A : Set G.Edge) → ∀ i, f₀ i e = 0) :
    ∃ f : ι → G.Edge → K,
      (∀ i e, 0 ≤ f i e) ∧
      (∀ i, G.FlowConserves (s₀ i) (t₀ i) (d i) (f i)) ∧
      (∀ e : G.Edge, ∑ i : ι, f i e ≤ G.ecap e) ∧
      (∀ e : G.Edge, e ∉ (A : Set G.Edge) → ∀ i, f i e = 0) ∧
      (∀ e ∈ A, f (emb e) = singleEdgeFlow e (d (emb e))) := by
  classical
  suffices h : ∀ S : Finset G.Edge, S ⊆ A →
      ∃ f : ι → G.Edge → K,
        (∀ i e, 0 ≤ f i e) ∧
        (∀ i, G.FlowConserves (s₀ i) (t₀ i) (d i) (f i)) ∧
        (∀ e : G.Edge, ∑ i : ι, f i e ≤ G.ecap e) ∧
        (∀ e : G.Edge, e ∉ (A : Set G.Edge) → ∀ i, f i e = 0) ∧
        (∀ e ∈ S, f (emb e) = singleEdgeFlow e (d (emb e))) by
    exact h A Finset.Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨f₀, hf₀_nn, hf₀_cons, hf₀_cap, hf₀_supp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert e' S he' ih =>
    intro hSA
    have he'A : e' ∈ A := hSA (Finset.mem_insert_self e' S)
    have hSsub : S ⊆ A := fun x hx ↦ hSA (Finset.mem_insert_of_mem hx)
    obtain ⟨f, hf_nn, hf_cons, hf_cap, hf_supp, hf_dir⟩ := ih hSsub
    let i₀ : ι := emb e'
    have hs₀_i₀ : s₀ i₀ = e'.1 := hemb_src e' he'A
    have ht₀_i₀ : t₀ i₀ = e'.2.1 := hemb_tgt e' he'A
    have hcons_i₀ : G.FlowConserves e'.1 e'.2.1 (d i₀) (f i₀) := by
      have h := hf_cons i₀
      rw [hs₀_i₀, ht₀_i₀] at h
      exact h
    have hS_ne : ∀ e ∈ S, emb e ≠ i₀ := fun e he hEq ↦
      he' (hemb_inj e (hSsub he) e' he'A hEq ▸ he)
    have hS_zero : ∀ e ∈ S, f (emb e) e' = 0 := by
      intro e he
      rw [hf_dir e he]
      have hne : e' ≠ e := fun hEq ↦ he' (hEq ▸ he)
      simp [hne]
    by_cases hge : d i₀ ≤ f i₀ e'
    · let f' : ι → G.Edge → K := Function.update f i₀ (singleEdgeFlow e' (d i₀))
      refine ⟨f', fun i a ↦ ?_, fun i ↦ ?_, fun a ↦ ?_, fun a ha i ↦ ?_, fun e he ↦ ?_⟩
      · by_cases hi : i = i₀
        · subst hi
          simp only [f', Function.update_self]
          exact singleEdgeFlow_nonneg (hd_nn _) a
        · simp only [f', Function.update_of_ne hi]; exact hf_nn i a
      · by_cases hi : i = i₀
        · subst hi
          simp only [f', Function.update_self]
          rw [hs₀_i₀, ht₀_i₀]
          exact G.flowConserves_singleEdgeFlow e' (d i₀)
        · simp only [f', Function.update_of_ne hi]; exact hf_cons i
      · refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (hf_cap a)
        by_cases hi : i = i₀
        · subst hi
          simp only [f', Function.update_self, singleEdgeFlow_eq_ite]
          split_ifs with hae
          · subst hae; exact hge
          · exact hf_nn i₀ a
        · simp only [f', Function.update_of_ne hi, le_refl]
      · by_cases hi : i = i₀
        · subst hi
          have hne : a ≠ e' := fun hEq ↦ ha (hEq ▸ he'A)
          simp [f', hne]
        · simp only [f', Function.update_of_ne hi]; exact hf_supp a ha i
      · rcases Finset.mem_insert.1 he with rfl | heS
        · simp [f', i₀]
        · simp only [f', Function.update_of_ne (hS_ne e heS)]; exact hf_dir e heS
    · push Not at hge
      let Δ : K := d i₀ - f i₀ e'
      have hΔ_pos : 0 < Δ := sub_pos.2 hge
      let M : K := ∑ i ∈ Finset.univ.erase i₀, f i e'
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hf_nn i e'
      have hsum_split : ∑ i : ι, f i e' = f i₀ e' + M := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f i e') (Finset.mem_univ i₀)]
      let r : K := G.ecap e' - (f i₀ e' + M)
      have hr_nn : 0 ≤ r := sub_nonneg.2 (hsum_split ▸ hf_cap e')
      have hΔ_le_rM : Δ ≤ r + M := by
        have := hd_le e' he'A
        dsimp [Δ, r]
        linarith
      by_cases hΔ_le_r : Δ ≤ r
      · let f' : ι → G.Edge → K := Function.update f i₀ (singleEdgeFlow e' (d i₀))
        refine ⟨f', fun i a ↦ ?_, fun i ↦ ?_, fun a ↦ ?_, fun a ha i ↦ ?_, fun e he ↦ ?_⟩
        · by_cases hi : i = i₀
          · subst hi
            simp only [f', Function.update_self]
            exact singleEdgeFlow_nonneg (hd_nn _) a
          · simp only [f', Function.update_of_ne hi]; exact hf_nn i a
        · by_cases hi : i = i₀
          · subst hi
            simp only [f', Function.update_self]
            rw [hs₀_i₀, ht₀_i₀]
            exact G.flowConserves_singleEdgeFlow e' (d i₀)
          · simp only [f', Function.update_of_ne hi]; exact hf_cons i
        · by_cases ha : a = e'
          · subst a
            rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f' i e') (Finset.mem_univ i₀)]
            have herase : ∑ i ∈ Finset.univ.erase i₀, f' i e' = M := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp [f', (Finset.mem_erase.1 hi).1]
            rw [herase]
            simp only [f', Function.update_self, singleEdgeFlow_self]
            dsimp [Δ, r] at hΔ_le_r
            linarith
          · refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (hf_cap a)
            by_cases hi : i = i₀
            · subst hi
              simp only [f', Function.update_self, singleEdgeFlow_of_ne _ ha]
              exact hf_nn i₀ a
            · simp only [f', Function.update_of_ne hi, le_refl]
        · by_cases hi : i = i₀
          · subst hi
            have hne : a ≠ e' := fun hEq ↦ ha (hEq ▸ he'A)
            simp [f', hne]
          · simp only [f', Function.update_of_ne hi]; exact hf_supp a ha i
        · rcases Finset.mem_insert.1 he with rfl | heS
          · simp [f', i₀]
          · simp only [f', Function.update_of_ne (hS_ne e heS)]; exact hf_dir e heS
      · push Not at hΔ_le_r
        let lam : K := Δ - r
        have hlam_pos : 0 < lam := sub_pos.2 hΔ_le_r
        have hlam_le_Δ : lam ≤ Δ := by dsimp [lam]; linarith
        have hlam_le_M : lam ≤ M := by dsimp [lam]; linarith
        have hM_pos : 0 < M := lt_of_lt_of_le hlam_pos hlam_le_M
        let g : G.Edge → K := fun a ↦ if a = e' then 0 else f i₀ a
        have hg_nn : ∀ a, 0 ≤ g a := fun a ↦ by
          dsimp [g]; split_ifs
          · exact le_rfl
          · exact hf_nn i₀ a
        have hg_eq : f i₀ = g + singleEdgeFlow e' (f i₀ e') := by
          ext a; simp only [Pi.add_apply, g, singleEdgeFlow_eq_ite]; split_ifs with h <;> simp [h]
        have hg_cons : G.FlowConserves e'.1 e'.2.1 Δ g := by
          intro v
          have h1 := hcons_i₀ v
          rw [hg_eq] at h1
          have hadd : G.toAssignment (g + singleEdgeFlow e' (f i₀ e')) =
              G.toAssignment g + G.toAssignment (singleEdgeFlow e' (f i₀ e')) := rfl
          rw [hadd, excessAt_add, G.flowConserves_singleEdgeFlow e' (f i₀ e') v] at h1
          dsimp [Δ]
          split_ifs at h1 ⊢ <;> linarith
        let circ : G.Edge → K := fun a ↦ (lam / Δ) * g a - singleEdgeFlow e' lam a
        have hcirc_cons : ∀ v, excessAt (G.toAssignment circ) v = 0 := by
          intro v
          have hsub : G.toAssignment circ =
              G.toAssignment ((lam / Δ) • g) - G.toAssignment (singleEdgeFlow e' lam) := rfl
          rw [hsub, excessAt_sub, G.flowConserves_smul (lam / Δ) hg_cons v,
            G.flowConserves_singleEdgeFlow e' lam v, div_mul_cancel₀ _ hΔ_pos.ne']
          ring
        let f' : ι → G.Edge → K := fun i a ↦
          if i = i₀ then singleEdgeFlow e' (d i₀) a
          else f i a + (f i e' / M) * circ a
        refine ⟨f', fun i a ↦ ?_, fun i v ↦ ?_, fun a ↦ ?_, fun a ha i ↦ ?_, fun e he ↦ ?_⟩
        · by_cases hi : i = i₀
          · simp only [f', hi, ↓reduceIte]
            exact singleEdgeFlow_nonneg (hd_nn _) a
          · simp only [f', hi, ↓reduceIte]
            by_cases ha : a = e'
            · subst a
              simp only [circ, g, singleEdgeFlow_self, ↓reduceIte, mul_zero, zero_sub]
              have hle : f i e' * (lam / M) ≤ f i e' * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one hM_pos).2 hlam_le_M) (hf_nn i e')
              have heq : f i e' + f i e' / M * -lam = f i e' - f i e' * (lam / M) := by ring
              rw [heq]; linarith
            · simp only [circ, g, singleEdgeFlow_of_ne _ ha, ha, ↓reduceIte, sub_zero]
              exact add_nonneg (hf_nn i a)
                (mul_nonneg (div_nonneg (hf_nn i e') hM_pos.le)
                  (mul_nonneg (div_nonneg hlam_pos.le hΔ_pos.le) (hf_nn i₀ a)))
        · by_cases hi : i = i₀
          · subst hi
            have hf'i : f' i₀ = singleEdgeFlow e' (d i₀) := by ext a; simp [f']
            rw [hf'i, hs₀_i₀, ht₀_i₀]
            exact G.flowConserves_singleEdgeFlow e' (d i₀) v
          · have hf'i : f' i = f i + (f i e' / M) • circ := by ext a; simp [f', hi]
            rw [hf'i]
            have hadd : G.toAssignment (f i + (f i e' / M) • circ) =
                G.toAssignment (f i) +
                  (G.toAssignment circ).map (AddMonoidHom.mulLeft (f i e' / M)) := rfl
            rw [hadd, excessAt_add, ← map_excessAt, hcirc_cons v, map_zero, add_zero]
            exact hf_cons i v
        · rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f' i a) (Finset.mem_univ i₀)]
          have hfirst : f' i₀ a = singleEdgeFlow e' (d i₀) a := by simp [f']
          have hrest : ∑ i ∈ Finset.univ.erase i₀, f' i a =
              (∑ i ∈ Finset.univ.erase i₀, f i a) + circ a := by
            have hcongr : ∑ i ∈ Finset.univ.erase i₀, f' i a =
                ∑ i ∈ Finset.univ.erase i₀, (f i a + (f i e' / M) * circ a) :=
              Finset.sum_congr rfl fun i hi ↦ by simp [f', (Finset.mem_erase.1 hi).1]
            rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
            change (∑ i ∈ Finset.univ.erase i₀, f i a) + (M / M) * circ a = _
            rw [div_self hM_pos.ne', one_mul]
          rw [hfirst, hrest]
          by_cases ha : a = e'
          · subst a
            simp only [singleEdgeFlow_self, circ, g, ↓reduceIte, mul_zero, zero_sub]
            change d i₀ + (M + -lam) ≤ G.ecap e'
            dsimp [lam, Δ, r]
            linarith
          · simp only [singleEdgeFlow_of_ne _ ha, circ, g, ha, ↓reduceIte, zero_add, sub_zero]
            have hle1 : (lam / Δ) * f i₀ a ≤ f i₀ a := by
              have h1 : lam / Δ ≤ 1 := (div_le_one hΔ_pos).2 hlam_le_Δ
              calc (lam / Δ) * f i₀ a ≤ 1 * f i₀ a :=
                    mul_le_mul_of_nonneg_right h1 (hf_nn i₀ a)
                _ = f i₀ a := one_mul _
            have hsum_a := hf_cap a
            rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f i a) (Finset.mem_univ i₀)] at hsum_a
            linarith
        · by_cases hi : i = i₀
          · have hne : a ≠ e' := fun hEq ↦ ha (hEq ▸ he'A)
            simp [f', hi, hne]
          · simp only [f', hi, ↓reduceIte]
            have hfa : f i a = 0 := hf_supp a ha i
            have hf0a : f i₀ a = 0 := hf_supp a ha i₀
            have hne : a ≠ e' := fun hEq ↦ ha (hEq ▸ he'A)
            simp [hfa, circ, g, hne, hf0a]
        · rcases Finset.mem_insert.1 he with rfl | heS
          · ext a; simp [f', i₀]
          · ext a
            simp only [f', hS_ne e heS, ↓reduceIte, hS_zero e heS, zero_div, zero_mul, add_zero]
            exact congrFun (hf_dir e heS) a

/-- **Observation 3 (`th:direct_flow`, `main.tex:640-670`, general multidigraph edge-indexed
form)**: if edge demands `d` (with `0 ≤ d c` and `d e ≤ cap e` for `e ∈ A`) are routable in `A`,
there exists an edge-indexed MCF routing `d` in `A` such that `f e e = d e` for every `e ∈ A`. -/
theorem exists_direct_edgeMCF (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {A : Finset G.Edge} {d : G.Edge → K}
    (hd_nn : ∀ c, 0 ≤ d c) (hd_le : ∀ e ∈ A, d e ≤ G.ecap e)
    (hrout : G.IsEdgeRoutableIn (A : Set G.Edge) d) :
    ∃ f : G.Edge → G.Edge → K, G.IsEdgeMCF (A : Set G.Edge) d f ∧
      ∀ e ∈ A, f e e = d e := by
  classical
  rcases hrout with ⟨f₀, hf₀_nn, hf₀_cons, hf₀_cap, hf₀_supp⟩
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_direct_mcf_generic G (fun c ↦ c.1) (fun c ↦ c.2.1)
    d A id (fun _ _ _ _ h ↦ h) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hd_nn hd_le f₀ hf₀_nn hf₀_cons hf₀_cap hf₀_supp
  refine ⟨f, ⟨h1, h2, h3, h4⟩, fun e he ↦ ?_⟩
  have := congrFun (h5 e he) e
  simpa using this

/-- **Observation 3 (`th:direct_flow`, `main.tex:640-670`, simple-digraph vertex-pair form)**:
for a simple digraph `G` and traffic matrix `T` routable in `A ⊆ E` with `T(e) ≤ cap(e)` for all
`e ∈ A`, there exists an MCF `f` in `(V, A)` routing `T` with `f e.1 e.2.1 e = T(e.1, e.2.1)` for
every edge `e ∈ A`. -/
theorem exists_direct_mcf_of_isSimple (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    (hsimp : G.IsSimple) {A : Finset G.Edge} {T : TrafficMatrix K V}
    (hT_le : ∀ e ∈ A, T.demand e.1 e.2.1 ≤ G.ecap e)
    (hrout : G.IsRoutableIn (A : Set G.Edge) T) :
    ∃ f : V → V → G.Edge → K, G.IsMCF (A : Set G.Edge) T f ∧
      ∀ e ∈ A, f e.1 e.2.1 e = T.demand e.1 e.2.1 := by
  classical
  rcases hrout with ⟨f₀, hf₀_nn, hf₀_cons, hf₀_cap, hf₀_supp⟩
  have hemb_inj : ∀ e₁ ∈ A, ∀ e₂ ∈ A, (e₁.1, e₁.2.1) = (e₂.1, e₂.2.1) → e₁ = e₂ := by
    rintro ⟨u₁, v₁, a₁⟩ _ ⟨u₂, v₂, a₂⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact congrArg (fun a ↦ (⟨u₁, v₁, a⟩ : G.Edge)) ((hsimp u₁ v₁).elim a₁ a₂)
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_direct_mcf_generic G Prod.fst Prod.snd
    (fun p : V × V ↦ T.demand p.1 p.2) A (fun e ↦ (e.1, e.2.1))
    hemb_inj (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun p ↦ T.nonneg p.1 p.2) hT_le
    (fun p ↦ f₀ p.1 p.2) (fun p ↦ hf₀_nn p.1 p.2) (fun p ↦ hf₀_cons p.1 p.2)
    (fun e ↦ by simpa [Fintype.sum_prod_type] using hf₀_cap e)
    (fun e he p ↦ hf₀_supp e he p.1 p.2)
  refine ⟨fun s t ↦ f (s, t),
    ⟨fun s t ↦ h1 (s, t), fun s t ↦ h2 (s, t),
     fun e ↦ by simpa [Fintype.sum_prod_type] using h3 e,
     fun e he s t ↦ h4 e he (s, t)⟩,
    fun e he ↦ ?_⟩
  have := congrFun (h5 e he) e
  simpa using this

/-! ### Theorem 2 & Corollaries 1–2: Mean-Capacity Ratio Bounds -/

/-- The parallel-edge factor `θ`: `2` if `G` is simple (no parallel edges), `1` otherwise. -/
@[expose] noncomputable def parallelFactor (G : CapacitatedDigraph K V) : K :=
  @ite K G.IsSimple (Classical.propDecidable G.IsSimple) 2 1

omit [IsStrictOrderedRing K] [Fintype V] [DecidableEq V] in
/-- For a simple digraph `G`, `G.parallelFactor = 2`. -/
@[simp]
theorem parallelFactor_of_isSimple (G : CapacitatedDigraph K V) (hsimp : G.IsSimple) :
    G.parallelFactor = 2 := by
  change @ite K G.IsSimple (Classical.propDecidable G.IsSimple) 2 1 = 2
  split_ifs
  rfl

omit [IsStrictOrderedRing K] [Fintype V] [DecidableEq V] in
/-- For a non-simple digraph `G` (containing parallel edges), `G.parallelFactor = 1`. -/
@[simp]
theorem parallelFactor_of_not_isSimple (G : CapacitatedDigraph K V) (hnsimp : ¬ G.IsSimple) :
    G.parallelFactor = 1 := by
  change @ite K G.IsSimple (Classical.propDecidable G.IsSimple) 2 1 = 1
  split_ifs
  rfl

omit [Fintype V] [DecidableEq V] in
theorem parallelFactor_pos (G : CapacitatedDigraph K V) : 0 < G.parallelFactor := by
  by_cases hsimp : G.IsSimple
  · rw [G.parallelFactor_of_isSimple hsimp]; norm_num
  · rw [G.parallelFactor_of_not_isSimple hsimp]; norm_num

/-- Mean edge capacity `\overline{cap_A} = (∑ e ∈ A, cap e) / |A|` of an edge set `A`. -/
@[expose] def meanCap (G : CapacitatedDigraph K V) (A : Finset G.Edge) : K :=
  (∑ e ∈ A, G.ecap e) / (A.card : K)

omit [Fintype V] [DecidableEq V] in
theorem meanCap_pos (G : CapacitatedDigraph K V) {A : Finset G.Edge} (hA : A.Nonempty) :
    0 < G.meanCap A := by
  unfold meanCap
  have hcard : (0 : K) < (A.card : K) := Nat.cast_pos.2 hA.card_pos
  have hsum : 0 < ∑ e ∈ A, G.ecap e :=
    Finset.sum_pos (fun e _ ↦ G.ecap_pos e) hA
  exact div_pos hsum hcard

omit [Fintype V] [DecidableEq V] in
theorem card_mul_meanCap (G : CapacitatedDigraph K V) {A : Finset G.Edge} (hA : A.Nonempty) :
    (A.card : K) * G.meanCap A = ∑ e ∈ A, G.ecap e := by
  change (A.card : K) * ((∑ e ∈ A, G.ecap e) / (A.card : K)) = _
  have hne : (A.card : K) ≠ 0 := (Nat.cast_pos.2 hA.card_pos).ne'
  exact mul_div_cancel₀ _ hne

/-- Any non-negative flow `f` routing demand `d` from `s` to `t` (`s ≠ t`) has total flow on all
edges at least `d`. -/
theorem demand_le_sum_flow (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {s t : V} (hst : s ≠ t) {d : K} {f : G.Edge → K}
    (hf_nn : ∀ e, 0 ≤ f e) (hf_cons : G.FlowConserves s t d f) :
    d ≤ ∑ e : G.Edge, f e := by
  have hcons_s := hf_cons s
  simp only [hst, ↓reduceIte, zero_sub, excessAt_def] at hcons_s
  have hin_nn : 0 ≤ ∑ w : V, ∑ a : G.Hom w s, f ⟨w, s, a⟩ :=
    Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun a _ ↦ hf_nn _
  have hout_ge : d ≤ ∑ w : V, ∑ a : G.Hom s w, f ⟨s, w, a⟩ := by
    change ∑ w : V, ∑ a : G.Hom w s, f ⟨w, s, a⟩ -
      ∑ w : V, ∑ a : G.Hom s w, f ⟨s, w, a⟩ = -d at hcons_s
    linarith
  have hout_le : ∑ w : V, ∑ a : G.Hom s w, f ⟨s, w, a⟩ ≤ ∑ e : G.Edge, f e := by
    rw [Fintype.sum_sigma]
    have hinner : ∑ w : V, ∑ a : G.Hom s w, f ⟨s, w, a⟩ =
        ∑ x : Σ w : V, G.Hom s w, f ⟨s, x.1, x.2⟩ :=
      (Fintype.sum_sigma (fun x : Σ w : V, G.Hom s w ↦ f ⟨s, x.1, x.2⟩)).symm
    rw [hinner]
    exact Finset.single_le_sum (f := fun u : V ↦ ∑ y : Σ w : V, G.Hom u w, f ⟨u, y⟩)
      (fun u _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _) (Finset.mem_univ s)
  exact le_trans hout_ge hout_le

/-- If `f` is a non-negative `s`-`t` flow of demand `d` supported on `O`, `G` is simple, and no
edge of `O` goes directly from `s` to `t`, then total flow on `O` is at least `2 * d`. -/
theorem two_mul_demand_le_sum_flow_of_notMem (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)]
    {O : Finset G.Edge} {s t : V} (hst : s ≠ t) {d : K} {f : G.Edge → K}
    (hf_nn : ∀ e, 0 ≤ f e) (hf_cons : G.FlowConserves s t d f)
    (hf_supp : ∀ e, e ∉ (O : Set G.Edge) → f e = 0)
    (hno_direct : ∀ a : G.Hom s t, (⟨s, t, a⟩ : G.Edge) ∉ O) :
    2 * d ≤ ∑ e ∈ O, f e := by
  classical
  let OutS : Finset G.Edge := O.filter (fun e ↦ e.1 = s)
  let InT : Finset G.Edge := O.filter (fun e ↦ e.2.1 = t)
  have hdisj : Disjoint OutS InT := by
    rw [Finset.disjoint_left]
    intro e heO heI
    have he1 : e ∈ O := (Finset.mem_filter.1 heO).1
    have hs : e.1 = s := (Finset.mem_filter.1 heO).2
    have ht : e.2.1 = t := (Finset.mem_filter.1 heI).2
    rcases e with ⟨u, v, a⟩
    dsimp only at hs ht
    subst hs; subst ht
    exact hno_direct a he1
  have hsub : OutS ∪ InT ⊆ O :=
    Finset.union_subset (Finset.filter_subset _ O) (Finset.filter_subset _ O)
  have hOut_ge : d ≤ ∑ e ∈ OutS, f e := by
    have hcons_s := hf_cons s
    simp only [hst, ↓reduceIte, zero_sub, excessAt_def] at hcons_s
    have hin_nn : 0 ≤ ∑ w : V, ∑ a : G.Hom w s, f ⟨w, s, a⟩ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _
    have hout_eq : ∑ w : V, ∑ a : G.Hom s w, f ⟨s, w, a⟩ = ∑ e ∈ OutS, f e := by
      have h1 : ∑ e ∈ OutS, f e = ∑ e : G.Edge, if e.1 = s then f e else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_subset (Finset.subset_univ O) ?_
        intro e _ heO
        by_cases h : e.1 = s
        · simp [h, hf_supp e heO]
        · simp [h]
      rw [h1, Fintype.sum_sigma]
      have h2 : ∀ u : V, (∑ x : Σ w : V, G.Hom u w, if u = s then f ⟨u, x.1, x.2⟩ else 0) =
          if u = s then ∑ w : V, ∑ a : G.Hom u w, f ⟨u, w, a⟩ else 0 := by
        intro u; split_ifs
        · rw [Fintype.sum_sigma]
        · simp
      rw [Finset.sum_congr rfl fun u _ ↦ h2 u, Finset.sum_ite_eq' Finset.univ s]
      simp
    change ∑ w : V, ∑ a : G.Hom w s, f ⟨w, s, a⟩ -
      ∑ w : V, ∑ a : G.Hom s w, f ⟨s, w, a⟩ = -d at hcons_s
    linarith
  have hIn_ge : d ≤ ∑ e ∈ InT, f e := by
    have hcons_t := hf_cons t
    simp only [hst.symm, ↓reduceIte, sub_zero, excessAt_def] at hcons_t
    have hout_nn : 0 ≤ ∑ w : V, ∑ a : G.Hom t w, f ⟨t, w, a⟩ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _
    have hin_eq : ∑ w : V, ∑ a : G.Hom w t, f ⟨w, t, a⟩ = ∑ e ∈ InT, f e := by
      have h1 : ∑ e ∈ InT, f e = ∑ e : G.Edge, if e.2.1 = t then f e else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_subset (Finset.subset_univ O) ?_
        intro e _ heO
        by_cases h : e.2.1 = t
        · simp [h, hf_supp e heO]
        · simp [h]
      rw [h1, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Fintype.sum_sigma]
      have h2 : ∀ u : V, (∑ a : G.Hom w u, if u = t then f ⟨w, u, a⟩ else 0) =
          if u = t then ∑ a : G.Hom w u, f ⟨w, u, a⟩ else 0 := by
        intro u; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun u _ ↦ h2 u, Finset.sum_ite_eq' Finset.univ t]
      simp
    change ∑ w : V, ∑ a : G.Hom w t, f ⟨w, t, a⟩ -
      ∑ w : V, ∑ a : G.Hom t w, f ⟨t, w, a⟩ = d at hcons_t
    linarith
  calc 2 * d = d + d := two_mul d
    _ ≤ ∑ e ∈ OutS, f e + ∑ e ∈ InT, f e := add_le_add hOut_ge hIn_ge
    _ = ∑ e ∈ OutS ∪ InT, f e := (Finset.sum_union hdisj).symm
    _ ≤ ∑ e ∈ O, f e := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ hf_nn e)

/-- **Equation (1) (`eq:capacity_relation`, `main.tex:703-706`)**: for any feasible MMCFS solution
`O` and any edge set `X` disjoint from `O`,
`θ * α * ∑ e ∈ X, cap e ≤ (1 - α) * ∑ e ∈ O, cap e`. -/
theorem capacity_relation (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α : K} (hα : 0 ≤ α) {O X : Finset G.Edge} (hdisj : Disjoint O X)
    (hO : G.IsMMCFSFeasible hα (O : Set G.Edge)) :
    G.parallelFactor * α * ∑ e ∈ X, G.ecap e ≤ (1 - α) * ∑ e ∈ O, G.ecap e := by
  classical
  obtain ⟨f, hf_nn, hf_cons, hf_cap, hf_supp⟩ :=
    (G.isMMCFSFeasible_iff_isEdgeRoutableIn hα (O : Set G.Edge)).1 hO
  have hsum_O : ∀ c : G.Edge, ∑ e ∈ O, f c e = ∑ e : G.Edge, f c e := fun c ↦
    Finset.sum_subset (Finset.subset_univ O) fun e _ heO ↦ hf_supp e heO c
  have hO_bound : ∀ c ∈ O, α * G.ecap c ≤ ∑ e ∈ O, f c e := fun c _ ↦ by
    rw [hsum_O c]
    exact G.demand_le_sum_flow (G.src_ne_tgt c) (hf_nn c) (hf_cons c)
  have hX_bound : ∀ c ∈ X, G.parallelFactor * (α * G.ecap c) ≤ ∑ e ∈ O, f c e := by
    intro c hcX
    have hc_notO : c ∉ O := Finset.disjoint_right.1 hdisj hcX
    unfold parallelFactor
    split_ifs with hsimp
    · refine G.two_mul_demand_le_sum_flow_of_notMem (G.src_ne_tgt c) (hf_nn c) (hf_cons c)
        (fun e heO ↦ hf_supp e heO c) (fun a ha ↦ ?_)
      have heq : (⟨c.1, c.2.1, a⟩ : G.Edge) = c := by
        rcases c with ⟨u, v, b⟩
        exact congrArg (fun x ↦ (⟨u, v, x⟩ : G.Edge)) ((hsimp u v).elim a b)
      exact hc_notO (heq ▸ ha)
    · rw [one_mul, hsum_O c]
      exact G.demand_le_sum_flow (G.src_ne_tgt c) (hf_nn c) (hf_cons c)
  have htot : α * ∑ c ∈ O, G.ecap c + G.parallelFactor * α * ∑ c ∈ X, G.ecap c ≤
      ∑ e ∈ O, G.ecap e := by
    calc α * ∑ c ∈ O, G.ecap c + G.parallelFactor * α * ∑ c ∈ X, G.ecap c
        = ∑ c ∈ O, α * G.ecap c + ∑ c ∈ X, G.parallelFactor * (α * G.ecap c) := by
          simp_rw [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ c ∈ O, ∑ e ∈ O, f c e + ∑ c ∈ X, ∑ e ∈ O, f c e :=
          add_le_add (Finset.sum_le_sum hO_bound) (Finset.sum_le_sum hX_bound)
      _ = ∑ c ∈ O ∪ X, ∑ e ∈ O, f c e := (Finset.sum_union hdisj).symm
      _ ≤ ∑ c : G.Edge, ∑ e ∈ O, f c e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun c _ _ ↦ Finset.sum_nonneg fun e _ ↦ hf_nn c e)
      _ = ∑ e ∈ O, ∑ c : G.Edge, f c e := Finset.sum_comm
      _ ≤ ∑ e ∈ O, G.ecap e := Finset.sum_le_sum fun e _ ↦ hf_cap e
  linarith

/-- Any feasible MMCFS solution on a non-empty graph is non-empty. -/
theorem nonempty_of_isMMCFSFeasible (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α : K} (hα : 0 < α) {A : Finset G.Edge}
    (hA : G.IsMMCFSFeasible hα.le (A : Set G.Edge)) (hE : Nonempty G.Edge) :
    A.Nonempty := by
  rcases hE with ⟨e₀⟩
  obtain ⟨f, hf_nn, hf_cons, _, hf_supp⟩ :=
    (G.isMMCFSFeasible_iff_isEdgeRoutableIn hα.le (A : Set G.Edge)).1 hA
  have hreach : ReachableIn (A : Set G.Edge) e₀.1 e₀.2.1 :=
    G.reachableIn_of_flowConserves_pos (mul_pos hα (G.ecap_pos e₀)) (hf_nn e₀) (hf_cons e₀)
      (fun e he ↦ hf_supp e he e₀)
  obtain ⟨p, hp⟩ := reachableIn_iff_exists_arrowWalk.1 hreach
  have hne : p.arrows ≠ [] := ArrowWalk.arrows_ne_nil p (G.src_ne_tgt e₀)
  rcases List.exists_mem_of_ne_nil p.arrows hne with ⟨a, ha⟩
  exact ⟨a, hp a ha⟩

/-- **Theorem 2 (`main.tex:681-726`)**: Let `O` be an optimal solution and `A ≠ O` a feasible
solution for an MMCFS instance `(G, cap, α)` with `α ∈ (0, 1)`. Then
`|A| / |O| ≤ min ((1 + (1 - α) / (θ * α)) * (meanCap O / meanCap A),`
`                  1 + (1 - α) / (θ * α) * (meanCap O / meanCap (A \ O)))`. -/
theorem card_div_opt_le_min_meanCap (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    [DecidableEq G.Edge] {α : K} (hα0 : 0 < α)
    {O A : Finset G.Edge} (hO : G.IsMMCFSOptimal hα0.le O)
    (hA : G.IsMMCFSFeasible hα0.le (A : Set G.Edge)) (hAO : A ≠ O) :
    (A.card : K) / (O.card : K) ≤
      min ((1 + (1 - α) / (G.parallelFactor * α)) * (G.meanCap O / G.meanCap A))
          (1 + (1 - α) / (G.parallelFactor * α) * (G.meanCap O / G.meanCap (A \ O))) := by
  let X : Finset G.Edge := A \ O
  let Y : Finset G.Edge := A ∩ O
  have hX_ne : X.Nonempty := by
    by_contra hX_emp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hX_emp
    have hcard_le : O.card ≤ A.card := hO.2 A hA
    exact hAO (Finset.eq_of_subset_of_card_le hX_emp hcard_le)
  have hE_ne : Nonempty G.Edge := ⟨hX_ne.choose⟩
  have hO_ne : O.Nonempty := G.nonempty_of_isMMCFSFeasible hα0 hO.1 hE_ne
  have hA_ne : A.Nonempty := G.nonempty_of_isMMCFSFeasible hα0 hA hE_ne
  have hθ : 0 < G.parallelFactor := G.parallelFactor_pos
  have hθα : 0 < G.parallelFactor * α := mul_pos hθ hα0
  have hO_card : (0 : K) < (O.card : K) := Nat.cast_pos.2 hO_ne.card_pos
  have hA_card : (0 : K) < (A.card : K) := Nat.cast_pos.2 hA_ne.card_pos
  have hX_card : (0 : K) < (X.card : K) := Nat.cast_pos.2 hX_ne.card_pos
  have hmO : 0 < G.meanCap O := G.meanCap_pos hO_ne
  have hmA : 0 < G.meanCap A := G.meanCap_pos hA_ne
  have hmX : 0 < G.meanCap X := G.meanCap_pos hX_ne
  have hcap_rel : G.parallelFactor * α * ∑ e ∈ X, G.ecap e ≤ (1 - α) * ∑ e ∈ O, G.ecap e :=
    G.capacity_relation hα0.le Finset.disjoint_sdiff hO.1
  refine le_min ?_ ?_
  · -- First bound: `(1 + (1 - α) / (θ * α)) * (meanCap O / meanCap A)`.
    have hY_le_O : ∑ e ∈ Y, G.ecap e ≤ ∑ e ∈ O, G.ecap e :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun e _ _ ↦ (G.ecap_pos e).le)
    have hA_split : ∑ e ∈ A, G.ecap e = ∑ e ∈ Y, G.ecap e + ∑ e ∈ X, G.ecap e := by
      have hdisj : Disjoint Y X := Finset.disjoint_left.2 fun e h1 h2 ↦
        (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
      have hYX : Y ∪ X = A := by
        ext e; by_cases h : e ∈ O <;> simp [X, Y]
      rw [← Finset.sum_union hdisj, hYX]
    have hstep1 : G.parallelFactor * α * ∑ e ∈ A, G.ecap e ≤
        (1 - α + G.parallelFactor * α) * ∑ e ∈ O, G.ecap e := by
      rw [hA_split, mul_add]
      have hYmul := mul_le_mul_of_nonneg_left hY_le_O hθα.le
      linarith
    rw [← G.card_mul_meanCap hA_ne, ← G.card_mul_meanCap hO_ne] at hstep1
    have hdiv : (A.card : K) / (O.card : K) ≤
        ((1 - α + G.parallelFactor * α) / (G.parallelFactor * α)) *
          (G.meanCap O / G.meanCap A) := by
      rw [div_le_iff₀ hO_card]
      have h1 : (A.card : K) * G.meanCap A ≤
          ((1 - α + G.parallelFactor * α) / (G.parallelFactor * α)) *
            ((O.card : K) * G.meanCap O) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hθα]
        linarith
      have h2 := (le_div_iff₀ hmA).2 h1
      calc (A.card : K) ≤ ((1 - α + G.parallelFactor * α) / (G.parallelFactor * α) *
              ((O.card : K) * G.meanCap O)) / G.meanCap A := h2
        _ = (1 - α + G.parallelFactor * α) / (G.parallelFactor * α) *
              (G.meanCap O / G.meanCap A) * (O.card : K) := by ring
    have hcoef : (1 - α + G.parallelFactor * α) / (G.parallelFactor * α) =
        1 + (1 - α) / (G.parallelFactor * α) := by
      field_simp [hθα.ne']
      ring
    rwa [hcoef] at hdiv
  · -- Second bound: `1 + (1 - α) / (θ * α) * (meanCap O / meanCap X)`.
    rw [← G.card_mul_meanCap hX_ne, ← G.card_mul_meanCap hO_ne] at hcap_rel
    have hX_div : (X.card : K) / (O.card : K) ≤
        (1 - α) / (G.parallelFactor * α) * (G.meanCap O / G.meanCap X) := by
      rw [div_le_iff₀ hO_card]
      have h1 : (X.card : K) * G.meanCap X ≤
          ((1 - α) / (G.parallelFactor * α)) * ((O.card : K) * G.meanCap O) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hθα]
        linarith
      have h2 := (le_div_iff₀ hmX).2 h1
      calc (X.card : K) ≤ ((1 - α) / (G.parallelFactor * α) *
              ((O.card : K) * G.meanCap O)) / G.meanCap X := h2
        _ = (1 - α) / (G.parallelFactor * α) * (G.meanCap O / G.meanCap X) * (O.card : K) := by
            ring
    have hA_le_OX : A.card ≤ O.card + X.card := by
      have hsub : A ⊆ O ∪ X := by
        intro e he
        by_cases h : e ∈ O
        · exact Finset.mem_union_left X h
        · exact Finset.mem_union_right O (Finset.mem_sdiff.2 ⟨he, h⟩)
      calc A.card ≤ (O ∪ X).card := Finset.card_le_card hsub
        _ ≤ O.card + X.card := Finset.card_union_le O X
    have hA_div_le : (A.card : K) / (O.card : K) ≤ 1 + (X.card : K) / (O.card : K) := by
      rw [div_le_iff₀ hO_card]
      have hcast : (A.card : K) ≤ (O.card : K) + (X.card : K) := by exact_mod_cast hA_le_OX
      calc (A.card : K) ≤ (O.card : K) + (X.card : K) := hcast
        _ = (1 + (X.card : K) / (O.card : K)) * (O.card : K) := by
            field_simp [hO_card.ne']
    linarith

/-- **Corollary 1 (`th:mcfs_trivial_approx`, `main.tex:728-732`)**: Any feasible MMCFS solution
`A` satisfies `|A| / |O| ≤ 1 + ((1 - α) / (θ * α)) * (cmax / cmin)` for any bounds
`0 < cmin ≤ cap e ≤ cmax` on all edges `e ∈ E`. -/
theorem trivial_approx_ratio (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α cmin cmax : K} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hcmin_pos : 0 < cmin) (hmin : ∀ e : G.Edge, cmin ≤ G.ecap e)
    (hmax : ∀ e : G.Edge, G.ecap e ≤ cmax)
    {O A : Finset G.Edge} (hE : Nonempty G.Edge)
    (hO : G.IsMMCFSOptimal hα0.le O) (hA : G.IsMMCFSFeasible hα0.le (A : Set G.Edge)) :
    (A.card : K) / (O.card : K) ≤
      1 + (1 - α) / (G.parallelFactor * α) * (cmax / cmin) := by
  classical
  have hO_ne : O.Nonempty := G.nonempty_of_isMMCFSFeasible hα0 hO.1 hE
  have hO_card : (0 : K) < (O.card : K) := Nat.cast_pos.2 hO_ne.card_pos
  have hθ : 0 < G.parallelFactor := G.parallelFactor_pos
  have hθα : 0 < G.parallelFactor * α := mul_pos hθ hα0
  have hcmax_pos : 0 < cmax := lt_of_lt_of_le hcmin_pos ((hmin hE.some).trans (hmax hE.some))
  by_cases hAO : A = O
  · subst hAO
    rw [div_self hO_card.ne']
    have hnn : 0 ≤ (1 - α) / (G.parallelFactor * α) * (cmax / cmin) :=
      mul_nonneg (div_nonneg (sub_nonneg.2 hα1) hθα.le) (div_nonneg hcmax_pos.le hcmin_pos.le)
    linarith
  · have hthm := (G.card_div_opt_le_min_meanCap hα0 hO hA hAO).trans (min_le_right _ _)
    have hX_ne : (A \ O).Nonempty := by
      by_contra hX_emp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hX_emp
      exact hAO (Finset.eq_of_subset_of_card_le hX_emp (hO.2 A hA))
    have hmO_le : G.meanCap O ≤ cmax := by
      unfold meanCap
      rw [div_le_iff₀ hO_card]
      calc ∑ e ∈ O, G.ecap e ≤ ∑ _e ∈ O, cmax := Finset.sum_le_sum fun e _ ↦ hmax e
        _ = (O.card : K) * cmax := by simp
        _ = cmax * (O.card : K) := mul_comm _ _
    have hmX_ge : cmin ≤ G.meanCap (A \ O) := by
      unfold meanCap
      have hX_card : (0 : K) < ((A \ O).card : K) := Nat.cast_pos.2 hX_ne.card_pos
      rw [le_div_iff₀ hX_card]
      calc cmin * ((A \ O).card : K) = ((A \ O).card : K) * cmin := mul_comm _ _
        _ = ∑ _e ∈ A \ O, cmin := by simp
        _ ≤ ∑ e ∈ A \ O, G.ecap e := Finset.sum_le_sum fun e _ ↦ hmin e
    have hratio : G.meanCap O / G.meanCap (A \ O) ≤ cmax / cmin :=
      div_le_div₀ hcmax_pos.le hmO_le hcmin_pos hmX_ge
    have hstep := mul_le_mul_of_nonneg_left hratio (div_nonneg (sub_nonneg.2 hα1) hθα.le)
    linarith

/-- **Corollary 2 (`th:mcfs_unit_cap_approx`, `main.tex:739-743`)**: For uniform edge capacities
`cap e = c`, any feasible MMCFS solution `A` satisfies
`|A| / |O| ≤ 1 + (1 - α) / (θ * α)`. -/
theorem unit_cap_approx_ratio (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α c : K} (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c)
    (hunif : ∀ e : G.Edge, G.ecap e = c)
    {O A : Finset G.Edge} (hE : Nonempty G.Edge)
    (hO : G.IsMMCFSOptimal hα0.le O) (hA : G.IsMMCFSFeasible hα0.le (A : Set G.Edge)) :
    (A.card : K) / (O.card : K) ≤ 1 + (1 - α) / (G.parallelFactor * α) := by
  have h := G.trivial_approx_ratio hα0 hα1 hc (fun e ↦ (hunif e).ge) (fun e ↦ (hunif e).le)
    hE hO hA
  rwa [div_self hc.ne', mul_one] at h

/-- Tightness example for Corollary 1 (`main.tex:734-737`): a bundle of `ℓ = (1/α - 1) * k`
parallel edges of capacity `1` and one parallel edge of capacity `k ≥ 1` meets the ratio
`1 + ((1 - α) / α) * (k / 1)` with equality for `O = {big}` and `A = E`. -/
theorem exists_parallel_bundle_tight_ratio {α k : K} (hα0 : 0 < α) (hα1 : α < 1)
    (hk : 1 ≤ k) (ℓ : ℕ) (hℓ : (ℓ : K) = (1 / α - 1) * k) (hℓ_pos : 0 < ℓ) :
    ∃ (G : CapacitatedDigraph.{_, 0, 0} K Bool) (_ : ∀ u v, Fintype (G.Hom u v))
      (O A : Finset G.Edge),
      ¬ G.IsSimple ∧
      (∀ e : G.Edge, (1 : K) ≤ G.ecap e ∧ G.ecap e ≤ k) ∧
      G.IsMMCFSOptimal hα0.le O ∧
      G.IsMMCFSFeasible hα0.le (A : Set G.Edge) ∧
      (A.card : K) / (O.card : K) =
        1 + (1 - α) / (G.parallelFactor * α) * (k / 1) := by
  classical
  -- Arrows: `Fin (ℓ + 1)` from `false` to `true`, empty elsewhere.
  let Hom : Bool → Bool → Type := fun u v ↦
    match u, v with
    | false, true => Fin (ℓ + 1)
    | _, _ => PEmpty
  let instFinHom : ∀ u v, Fintype (Hom u v) := fun u v ↦ by
    cases u <;> cases v <;> dsimp only [Hom] <;> infer_instance
  let capFn : TauCeti.Assignment Hom K := fun {u v} e ↦
    match u, v, e with
    | false, true, i => if i.1 = 0 then k else 1
    | false, false, e => PEmpty.elim e
    | true, false, e => PEmpty.elim e
    | true, true, e => PEmpty.elim e
  let G : CapacitatedDigraph.{_, 0, 0} K Bool :=
    { Hom := Hom
      loopless := fun v ↦ by
        cases v <;> exact ⟨fun e ↦ PEmpty.elim e⟩
      cap := capFn
      cap_pos := fun {u v} e ↦ by
        cases u <;> cases v
        · exact PEmpty.elim e
        · dsimp only [capFn]
          split_ifs
          · linarith
          · norm_num
        · exact PEmpty.elim e
        · exact PEmpty.elim e }
  have hnot_simp : ¬ G.IsSimple := by
    intro hsimp
    have h01 : (⟨0, Nat.succ_pos ℓ⟩ : Fin (ℓ + 1)) = ⟨1, Nat.succ_lt_succ hℓ_pos⟩ :=
      (hsimp false true).elim _ _
    have hval := congrArg Fin.val h01
    dsimp only at hval
    omega
  have hθ : G.parallelFactor = 1 := by
    unfold parallelFactor
    exact ite_eq_right_iff.2 fun h ↦ absurd h hnot_simp
  let eBig : G.Edge := ⟨false, true, (⟨0, Nat.succ_pos ℓ⟩ : Fin (ℓ + 1))⟩
  let O : Finset G.Edge := {eBig}
  let A : Finset G.Edge := Finset.univ
  let edgeEquiv : G.Edge ≃ Fin (ℓ + 1) :=
    { toFun := fun ⟨u, v, e⟩ ↦
        match u, v, e with
        | false, true, i => i
        | false, false, e => PEmpty.elim e
        | true, false, e => PEmpty.elim e
        | true, true, e => PEmpty.elim e
      invFun := fun i ↦ ⟨false, true, i⟩
      left_inv := fun ⟨u, v, e⟩ ↦ by
        cases u <;> cases v
        · exact PEmpty.elim e
        · rfl
        · exact PEmpty.elim e
        · exact PEmpty.elim e
      right_inv := fun _ ↦ rfl }
  have hsum_cap : ∑ e : G.Edge, G.ecap e = k + (ℓ : K) := by
    have hEdge : ∑ e : G.Edge, G.ecap e =
        ∑ i : Fin (ℓ + 1), (if i.1 = 0 then k else (1 : K)) := by
      refine Fintype.sum_equiv edgeEquiv _ _ fun ⟨u, v, e⟩ ↦ ?_
      cases u <;> cases v
      · exact PEmpty.elim e
      · rfl
      · exact PEmpty.elim e
      · exact PEmpty.elim e
    rw [hEdge, Fin.sum_univ_succ]
    simp
  have hO_feas : G.IsMMCFSFeasible hα0.le (O : Set G.Edge) := by
    rw [G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le (O : Set G.Edge)]
    refine ⟨fun c ↦ singleEdgeFlow eBig (α * G.ecap c),
      fun c e ↦ singleEdgeFlow_nonneg (mul_nonneg hα0.le (G.ecap_pos c).le) e,
      fun c ↦ ?_, fun e ↦ ?_, fun e he c ↦ ?_⟩
    · rcases c with ⟨u, v, a⟩
      cases u <;> cases v
      · exact PEmpty.elim a
      · exact G.flowConserves_singleEdgeFlow eBig (α * G.ecap ⟨false, true, a⟩)
      · exact PEmpty.elim a
      · exact PEmpty.elim a
    · by_cases he : e = eBig
      · subst he
        simp only [singleEdgeFlow_self, ← Finset.mul_sum, hsum_cap]
        have hcap_big : G.ecap eBig = k := rfl
        rw [hcap_big, hℓ]
        have hval : α * (k + (1 / α - 1) * k) = k := by
          field_simp [hα0.ne']
          ring
        exact le_of_eq hval
      · simp [he, (G.ecap_pos e).le]
    · have hne : e ≠ eBig := fun hEq ↦ he (hEq ▸ Finset.mem_singleton_self eBig)
      simp [hne]
  have hO_opt : G.IsMMCFSOptimal hα0.le O := by
    refine ⟨hO_feas, fun B hB ↦ ?_⟩
    have hB_ne : B.Nonempty := G.nonempty_of_isMMCFSFeasible hα0 hB ⟨eBig⟩
    simpa [O] using hB_ne.card_pos
  have hA_feas : G.IsMMCFSFeasible hα0.le (A : Set G.Edge) := by
    intro T hT
    have hcoe : (A : Set G.Edge) = Set.univ := Finset.coe_univ
    rw [hcoe]
    obtain ⟨f, hf_nn, hf_cons, hf_cap, _⟩ := hT
    refine ⟨fun s t e ↦ α * f s t e,
      fun s t e ↦ mul_nonneg hα0.le (hf_nn s t e),
      fun s t ↦ G.flowConserves_smul α (hf_cons s t),
      fun e ↦ ?_,
      fun _ h ↦ absurd (Set.mem_univ _) h⟩
    calc ∑ s : Bool, ∑ t : Bool, α * f s t e
        = α * ∑ s : Bool, ∑ t : Bool, f s t e := by simp_rw [← Finset.mul_sum]
      _ ≤ α * G.ecap e := mul_le_mul_of_nonneg_left (hf_cap e) hα0.le
      _ ≤ 1 * G.ecap e := mul_le_mul_of_nonneg_right hα1.le (G.ecap_pos e).le
      _ = G.ecap e := one_mul _
  have hA_card : A.card = ℓ + 1 := by
    change Fintype.card G.Edge = ℓ + 1
    rw [Fintype.card_congr edgeEquiv, Fintype.card_fin]
  refine ⟨G, instFinHom, O, A, hnot_simp, fun e ↦ ?_, hO_opt, hA_feas, ?_⟩
  · rcases e with ⟨u, v, a⟩
    cases u <;> cases v
    · exact PEmpty.elim a
    · change 1 ≤ (if a.1 = 0 then k else (1 : K)) ∧ (if a.1 = 0 then k else (1 : K)) ≤ k
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    · exact PEmpty.elim a
    · exact PEmpty.elim a
  · rw [hA_card, hθ]
    have hO_card : O.card = 1 := Finset.card_singleton eBig
    rw [hO_card]
    push_cast
    rw [hℓ]
    field_simp [hα0.ne']
    ring

end CapacitatedDigraph

end Papers.arxiv_2504_16744
