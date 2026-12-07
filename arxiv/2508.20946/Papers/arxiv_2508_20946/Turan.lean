module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Localization: A Framework to Generalize Extremal Graph Problems", arXiv:2508.20946v4,
   https://arxiv.org/abs/2508.20946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2508_20946.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Localized Turán Theorem and Turán's Theorem

Formalizes the localized Turán theorem of Bradač and Malec–Tompkins (Theorem 6) via
Motzkin–Straus simplex optimization, together with its equality characterization and the
deduction of Turán's theorem (Theorem 1).

## Main declarations

* `Papers.arxiv_2508_20946.localized_turan`: Bradač / Malec–Tompkins localized Turán bound
  `∑ e ∈ E(G), w(e) / (w(e) - 1) ≤ n² / 2`.
* `Papers.arxiv_2508_20946.localized_turan_eq_iff`: equality holds iff `G` is a regular Turán
  graph (`∃ r ≥ 2, r ∣ n ∧ Nonempty (G ≃g turanGraph n r)`).
* `Papers.arxiv_2508_20946.turan_theorem`: classical Turán bound `|E(G)| ≤ n² (r - 1) / (2r)`
  for `1 ≤ r` and `G.cliqueNum ≤ r`, proved from `localized_turan`.
* `Papers.arxiv_2508_20946.turan_theorem_eq_iff`: equality holds iff `r ∣ n` and `G` is
  isomorphic to `turanGraph n r`.

## Source correspondence

Corresponds to Section 1 (Theorem 1) and Section 1.1 (Theorem 6) of Rajat Adak and L. Sunil
Chandran, *Localization: A Framework to Generalize Extremal Graph Problems*,
`arXiv:2508.20946v4`.
-/

@[expose] public section

namespace Papers.arxiv_2508_20946

open Finset SimpleGraph

section TuranTheorems

variable {V : Type*}

private def simplexSet (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1}

private lemma isCompact_simplexSet (V : Type*) [Fintype V] : IsCompact (simplexSet V) := by
  have hsub : simplexSet V ⊆ Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1 := by
    intro x ⟨h0, hsum⟩ v _
    refine ⟨h0 v, ?_⟩
    have hle : x v ≤ ∑ u : V, x u :=
      Finset.single_le_sum (fun u _ ↦ h0 u) (Finset.mem_univ v)
    linarith
  have hclosed_nonneg : IsClosed {x : V → ℝ | ∀ v, 0 ≤ x v} := by
    have : {x : V → ℝ | ∀ v, 0 ≤ x v} = ⋂ v : V, {x : V → ℝ | 0 ≤ x v} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)
  have hclosed_sum : IsClosed {x : V → ℝ | ∑ v : V, x v = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hclosed : IsClosed (simplexSet V) := hclosed_nonneg.inter hclosed_sum
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

private lemma sum_adj_symm_eq_two_mul_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] (f : Sym2 V → ℝ) :
    ∑ u : V, ∑ v : V, (if G.Adj u v then f s(u, v) else 0) =
      2 * ∑ e ∈ G.edgeFinset, f e := by
  classical
  have hL : (∑ u : V, ∑ v : V, if G.Adj u v then f s(u, v) else 0) =
      ∑ d : G.Dart, f d.edge := by
    let φ : (Σ u : V, {v : V // G.Adj u v}) ≃ G.Dart :=
      { toFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
        invFun := fun d ↦ ⟨d.fst, ⟨d.snd, d.adj⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hL' : ∑ d : G.Dart, f d.edge =
        ∑ p : (Σ u : V, {v : V // G.Adj u v}), f s(p.1, p.2.1) :=
      (Fintype.sum_equiv φ (fun p ↦ f s(p.1, p.2.1)) (fun d ↦ f d.edge) (fun _ ↦ rfl)).symm
    rw [hL', Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsub : (∑ v : {v : V // G.Adj u v}, f s(u, v.1)) =
        ∑ v ∈ Finset.univ.filter (fun v ↦ G.Adj u v), f s(u, v) := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun v ↦ G.Adj u v) (fun v ↦ f s(u, v))]
      let e : {v : V // v ∈ Finset.univ.filter (fun v ↦ G.Adj u v)} ≃ {v : V // G.Adj u v} :=
        { toFun := fun v ↦ ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
          invFun := fun v ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Fintype.sum_equiv e (fun v ↦ f s(u, v.1)) (fun v ↦ f s(u, v.1)) fun _ ↦ rfl).symm
    rw [hsub, Finset.sum_filter]
  have hR : ∑ d : G.Dart, f d.edge = 2 * ∑ e ∈ G.edgeFinset, f e := by
    rw [Finset.mul_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
      (g := fun d : G.Dart ↦ d.edge) (fun d _ ↦ G.mem_edgeFinset.mpr d.adj) (fun d ↦ f d.edge)
    rw [← hfib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    let d₁ : G.Dart := ⟨(u, v), huv⟩
    let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
    have hset : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) = {d₁, d₂} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Dart.ext_iff, Prod.ext_iff, d₁, d₂]
      change s(d.fst, d.snd) = s(u, v) ↔ (d.fst = u ∧ d.snd = v) ∨ (d.fst = v ∧ d.snd = u)
      exact Sym2.eq_iff
    have hd12 : d₁ ≠ d₂ := fun h ↦ huv.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
    rw [Finset.sum_congr rfl fun d hd ↦
      by rw [(Finset.mem_filter.mp hd).2], hset, Finset.sum_pair hd12, ← two_mul]
  exact hL.trans hR

private lemma ratio_antitone_real {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    b / (b - 1) ≤ a / (a - 1) := by
  have hb : 1 < b := ha.trans_le hab
  have ha0 : 0 < a - 1 := sub_pos.mpr ha
  have hb0 : 0 < b - 1 := sub_pos.mpr hb
  rw [div_le_div_iff₀ hb0 ha0]
  nlinarith

private lemma edgeMaxCliqueOrder_iso_turanGraph [Fintype V] (G : SimpleGraph V)
    {r : ℕ} (hr : 2 ≤ r) (hdvd : r ∣ Fintype.card V)
    (iso : G ≃g turanGraph (Fintype.card V) r) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    edgeMaxCliqueOrder G e = r := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  apply le_antisymm
  · refine csSup_le' ?_
    rintro k ⟨K, hK, _⟩
    by_contra hlt
    have hc : r + 1 ≤ K.card := by rw [hK.card_eq]; omega
    obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hc
    have hcl : (turanGraph (Fintype.card V) r).IsNClique (r + 1)
        (s.map iso.toEquiv.toEmbedding) :=
      ⟨fun a ha b hb hab ↦ by
        rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        exact (iso.map_rel_iff).mpr (hK.1 (hs ha') (hs hb')
          (fun h ↦ hab (congrArg iso h))),
       by rw [Finset.card_map, hsc]⟩
    exact (turanGraph_cliqueFree (n := Fintype.card V) (by omega : 0 < r)) _ hcl
  · have hmod : (iso u).val % r ≠ (iso v).val % r := (iso.map_rel_iff).mpr huv
    let pick : Fin r → V := fun i ↦
      if i.val = (iso u).val % r then u
      else if i.val = (iso v).val % r then v
      else iso.symm ⟨i.val, by
        obtain ⟨k, hk⟩ := hdvd
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          have hV0 : Fintype.card V = 0 := by rw [hk, hk0, mul_zero]
          exact (Fintype.card_eq_zero_iff.mp hV0).false u
        nlinarith [i.isLt]⟩
    have hpick_mod : ∀ i : Fin r, (iso (pick i)).val % r = i.val := fun i ↦ by
      dsimp only [pick]
      split_ifs with h1 h2
      · exact h1.symm
      · exact h2.symm
      · simp [Nat.mod_eq_of_lt i.isLt]
    have hpick_inj : Function.Injective pick := fun i j h ↦
      Fin.ext ((hpick_mod i).symm.trans ((congrArg (fun x ↦ (iso x).val % r) h).trans
        (hpick_mod j)))
    let K : Finset V := Finset.univ.image pick
    refine le_csSup (bddAbove_edgeMaxCliqueOrder G s(u, v)) ⟨K, ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      rw [← iso.map_rel_iff, turanGraph_adj, hpick_mod i, hpick_mod j]
      exact fun h ↦ hab (congrArg pick (Fin.ext h))
    · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
    · rcases Sym2.mem_iff.mp hx with hxu | hxv
      · rw [hxu]
        refine Finset.mem_image.mpr ⟨⟨(iso u).val % r, Nat.mod_lt _ (by omega)⟩,
          Finset.mem_univ _, ?_⟩
        simp [pick]
      · rw [hxv]
        refine Finset.mem_image.mpr ⟨⟨(iso v).val % r, Nat.mod_lt _ (by omega)⟩,
          Finset.mem_univ _, ?_⟩
        have hne : (iso v).val % r ≠ (iso u).val % r := hmod.symm
        simp [pick, hne]

private lemma quadratic_simplex_max_aux [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    let A : V → V → ℝ := fun u v ↦ by
      classical
      exact if G.Adj u v then
        (edgeMaxCliqueOrder G s(u, v) : ℝ) / ((edgeMaxCliqueOrder G s(u, v) : ℝ) - 1) else 0
    let Q : (V → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, A u v * (x u * x v)
    (∀ x ∈ simplexSet V, Q x ≤ 1 / 2) ∧
      ((∀ x ∈ simplexSet V, Q x ≤ Q (fun _ ↦ (Fintype.card V : ℝ)⁻¹)) →
        Q (fun _ ↦ (Fintype.card V : ℝ)⁻¹) = 1 / 2 →
          Equivalence (fun a b : V ↦ ¬ G.Adj a b)) := by
  classical
  intro A Q
  have hA_symm : ∀ u v, A u v = A v u := fun u v ↦ by
    simp only [A, G.adj_comm u v, Sym2.eq_swap]
  have hA_pos : ∀ {u v}, G.Adj u v → 0 < A u v := fun {u v} huv ↦ by
    have h2 : (2 : ℝ) ≤ edgeMaxCliqueOrder G s(u, v) := by
      exact_mod_cast two_le_edgeMaxCliqueOrder (G.mem_edgeSet.mpr huv)
    simp only [A, huv, ↓reduceIte]
    exact div_pos (by linarith) (by linarith)
  have hA_nonneg : ∀ u v, 0 ≤ A u v := fun u v ↦ by
    by_cases huv : G.Adj u v
    · exact (hA_pos huv).le
    · simp [A, huv]
  have hQ_polar : ∀ x δ : V → ℝ,
      Q (x + δ) = Q x + (∑ u : V, δ u * ∑ v : V, A u v * x v) + Q δ := by
    intro x δ
    have hcross : ∑ u : V, ∑ v : V, A u v * (x u * δ v) =
        ∑ u : V, ∑ v : V, A u v * (δ u * x v) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hA_symm u v]; ring
    have h1 : (∑ u : V, ∑ v : V, A u v * ((x u + δ u) * (x v + δ v))) =
        (∑ u : V, ∑ v : V, A u v * (x u * x v)) +
        2 * (∑ u : V, ∑ v : V, A u v * (δ u * x v)) +
        (∑ u : V, ∑ v : V, A u v * (δ u * δ v)) := by
      calc
        ∑ u : V, ∑ v : V, A u v * ((x u + δ u) * (x v + δ v))
          = ∑ u : V, ∑ v : V, (A u v * (x u * x v) + A u v * (δ u * x v) +
              A u v * (x u * δ v) + A u v * (δ u * δ v)) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
        _ = (∑ u : V, ∑ v : V, A u v * (x u * x v)) +
            (∑ u : V, ∑ v : V, A u v * (δ u * x v)) +
            (∑ u : V, ∑ v : V, A u v * (x u * δ v)) +
            (∑ u : V, ∑ v : V, A u v * (δ u * δ v)) := by
            simp only [Finset.sum_add_distrib]
        _ = _ := by rw [hcross]; ring
    have h2 : ∑ u : V, ∑ v : V, A u v * (δ u * x v) =
        ∑ u : V, δ u * ∑ v : V, A u v * x v := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    change (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, A u v * ((x u + δ u) * (x v + δ v)) =
      (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, A u v * (x u * x v)) +
        (∑ u : V, δ u * ∑ v : V, A u v * x v) +
        (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, A u v * (δ u * δ v))
    rw [h1, h2]; ring
  have hQ_single : ∀ (u w : V) (t : ℝ),
      Q (fun v ↦ t * ((if v = w then 1 else 0) - (if v = u then 1 else 0))) =
        - (t ^ 2 * A u w) := by
    intro u w t
    have hA_diag : ∀ z : V, A z z = 0 := fun z ↦ by simp [A]
    by_cases huw : u = w
    · subst huw; simp [Q, hA_diag]
    · have hsum : ∀ x : V, ∑ y : V, A x y *
          (t * ((if y = w then 1 else 0) - (if y = u then 1 else 0))) =
          t * (A x w - A x u) := fun x ↦ by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      change (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, A x y *
          ((t * ((if x = w then 1 else 0) - (if x = u then 1 else 0))) *
            (t * ((if y = w then 1 else 0) - (if y = u then 1 else 0)))) = - (t ^ 2 * A u w)
      have hinner : ∀ x : V,
          ∑ y : V, A x y * ((t * ((if x = w then 1 else 0) - (if x = u then 1 else 0))) *
            (t * ((if y = w then 1 else 0) - (if y = u then 1 else 0)))) =
          (t * ((if x = w then 1 else 0) - (if x = u then 1 else 0))) *
            (t * (A x w - A x u)) := fun x ↦ by
        calc
          ∑ y : V, A x y * ((t * ((if x = w then 1 else 0) - (if x = u then 1 else 0))) *
              (t * ((if y = w then 1 else 0) - (if y = u then 1 else 0))))
            = (t * ((if x = w then 1 else 0) - (if x = u then 1 else 0))) *
                ∑ y : V, A x y * (t * ((if y = w then 1 else 0) - (if y = u then 1 else 0))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ by ring
          _ = _ := by rw [hsum x]
      simp_rw [hinner]
      calc
        (1 / 2 : ℝ) * ∑ x : V, (t * ((if x = w then 1 else 0) - (if x = u then 1 else 0))) *
            (t * (A x w - A x u))
          = (1 / 2 : ℝ) * (∑ x : V, (if x = w then t * (t * (A x w - A x u)) else 0) -
              ∑ x : V, (if x = u then t * (t * (A x w - A x u)) else 0)) := by
            congr 1; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> ring
        _ = (1 / 2 : ℝ) * (t * (t * (A w w - A w u)) - t * (t * (A u w - A u u))) := by simp
        _ = - (t ^ 2 * A u w) := by rw [hA_diag w, hA_diag u, hA_symm w u]; ring
  have hmax : ∀ x ∈ simplexSet V, Q x ≤ 1 / 2 := by
    have hcont : ContinuousOn Q (simplexSet V) :=
      Continuous.continuousOn (by fun_prop)
    have hne : (simplexSet V).Nonempty := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      exact ⟨fun v ↦ if v = v₀ then 1 else 0,
        fun v ↦ by dsimp only; split_ifs <;> positivity, by simp⟩
    obtain ⟨x_top, hx_top_mem, hx_top_max⟩ :=
      (isCompact_simplexSet V).exists_isMaxOn hne hcont
    let M : ℝ := Q x_top
    have hM_max : ∀ y ∈ simplexSet V, Q y ≤ M := fun y hy ↦ hx_top_max hy
    let P : ℕ → Prop := fun k ↦ ∃ x ∈ simplexSet V, Q x = M ∧
      (Finset.univ.filter fun v ↦ x v ≠ 0).card = k
    have hP_ne : ∃ k, P k := ⟨_, x_top, hx_top_mem, rfl, rfl⟩
    let k₀ := Nat.find hP_ne
    obtain ⟨x₀, hx₀_mem, hx₀_eq, hx₀_card⟩ := Nat.find_spec hP_ne
    let K : Finset V := Finset.univ.filter fun v ↦ x₀ v ≠ 0
    have hK_cl : G.IsClique (K : Set V) := by
      intro u hu w hw huw
      by_contra hnadj
      have hu0 : 0 < x₀ u := lt_of_le_of_ne (hx₀_mem.1 u) (Finset.mem_filter.mp hu).2.symm
      have hw0 : 0 < x₀ w := lt_of_le_of_ne (hx₀_mem.1 w) (Finset.mem_filter.mp hw).2.symm
      let L : V → ℝ := fun a ↦ ∑ b : V, A a b * x₀ b
      let δ₁ : V → ℝ := fun v ↦ x₀ u * ((if v = w then 1 else 0) - (if v = u then 1 else 0))
      let δ₂ : V → ℝ := fun v ↦ x₀ w * ((if v = u then 1 else 0) - (if v = w then 1 else 0))
      have hAuw : A u w = 0 := by simp [A, hnadj]
      have hAwu : A w u = 0 := (hA_symm w u).trans hAuw
      have hy1_mem : x₀ + δ₁ ∈ simplexSet V := by
        refine ⟨fun v ↦ ?_, ?_⟩
        · dsimp only [δ₁]
          by_cases hvw : v = w <;> by_cases hvu : v = u
          · exact (huw (hvu.symm.trans hvw)).elim
          · subst hvw
            simp only [Pi.add_apply, ↓reduceIte, hvu, sub_zero, mul_one]
            linarith
          · subst hvu
            simp only [Pi.add_apply, hvw, ↓reduceIte, zero_sub, mul_neg, mul_one]
            linarith
          · simp only [Pi.add_apply, hvw, ↓reduceIte, hvu, sub_self, mul_zero, add_zero]
            exact hx₀_mem.1 v
        · simp only [Pi.add_apply, Finset.sum_add_distrib, hx₀_mem.2, δ₁, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self,
            mul_zero, add_zero]
      have hy2_mem : x₀ + δ₂ ∈ simplexSet V := by
        refine ⟨fun v ↦ ?_, ?_⟩
        · dsimp only [δ₂]
          by_cases hvu : v = u <;> by_cases hvw : v = w
          · exact (huw (hvu.symm.trans hvw)).elim
          · subst hvu
            simp only [Pi.add_apply, ↓reduceIte, hvw, sub_zero, mul_one]
            linarith
          · subst hvw
            simp only [Pi.add_apply, hvu, ↓reduceIte, zero_sub, mul_neg, mul_one]
            linarith
          · simp only [Pi.add_apply, hvu, ↓reduceIte, hvw, sub_self, mul_zero, add_zero]
            exact hx₀_mem.1 v
        · simp only [Pi.add_apply, Finset.sum_add_distrib, hx₀_mem.2, δ₂, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self,
            mul_zero, add_zero]
      have hQ1 : Q (x₀ + δ₁) = M + x₀ u * (L w - L u) := by
        rw [hQ_polar, hQ_single, hAuw, mul_zero, neg_zero, add_zero, hx₀_eq]
        congr 1
        calc
          (∑ x : V, δ₁ x * L x) = ∑ x : V,
              ((if x = w then x₀ u * L x else 0) - (if x = u then x₀ u * L x else 0)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only [δ₁]
            split_ifs <;> ring
          _ = x₀ u * (L w - L u) := by simp [Finset.sum_sub_distrib]; ring
      have hQ2 : Q (x₀ + δ₂) = M + x₀ w * (L u - L w) := by
        rw [hQ_polar, hQ_single, hAwu, mul_zero, neg_zero, add_zero, hx₀_eq]
        congr 1
        calc
          (∑ x : V, δ₂ x * L x) = ∑ x : V,
              ((if x = u then x₀ w * L x else 0) - (if x = w then x₀ w * L x else 0)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only [δ₂]
            split_ifs <;> ring
          _ = x₀ w * (L u - L w) := by simp [Finset.sum_sub_distrib]; ring
      have hL_le1 : x₀ u * (L w - L u) ≤ 0 := by linarith [hM_max _ hy1_mem]
      have hL_le2 : x₀ w * (L u - L w) ≤ 0 := by linarith [hM_max _ hy2_mem]
      have hLw_le : L w ≤ L u := by nlinarith
      have hLu_le : L u ≤ L w := by nlinarith
      have hQ1_eq : Q (x₀ + δ₁) = M := by
        rw [hQ1, show L w - L u = 0 by linarith, mul_zero, add_zero]
      have hsupp_sub : (Finset.univ.filter fun v ↦ (x₀ + δ₁) v ≠ 0) ⊆ K.erase u := by
        intro v hv
        rw [Finset.mem_filter] at hv
        rw [Finset.mem_erase, Finset.mem_filter]
        refine ⟨fun hvu ↦ hv.2 ?_, Finset.mem_univ v, fun hx0 ↦ hv.2 ?_⟩
        · subst hvu; simp [δ₁, huw]
        · have hvw : v ≠ w := by
            rintro rfl; exact (Finset.mem_filter.mp hw).2 hx0
          have hvu : v ≠ u := by
            rintro rfl; exact (Finset.mem_filter.mp hu).2 hx0
          simp [δ₁, hx0, hvw, hvu]
      have hcard_lt : (Finset.univ.filter fun v ↦ (x₀ + δ₁) v ≠ 0).card < k₀ := by
        calc
          (Finset.univ.filter fun v ↦ (x₀ + δ₁) v ≠ 0).card ≤ (K.erase u).card :=
            Finset.card_le_card hsupp_sub
          _ = K.card - 1 := Finset.card_erase_of_mem hu
          _ < k₀ := by
            change K.card = k₀ at hx₀_card
            rw [← hx₀_card]
            have hKpos : 0 < K.card := Finset.card_pos.mpr ⟨u, hu⟩
            omega
      exact Nat.find_min hP_ne hcard_lt ⟨x₀ + δ₁, hy1_mem, hQ1_eq, rfl⟩
    have hQx0_le : Q x₀ ≤ 1 / 2 := by
      have hK_sum : ∑ u ∈ K, x₀ u = 1 := by
        rw [← hx₀_mem.2]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
        rw [Finset.mem_filter, not_and_or, not_not] at hv
        exact hv.resolve_left (fun h ↦ h (Finset.mem_univ v))
      rcases Nat.lt_trichotomy K.card 1 with hK0 | hK1 | hK2
      · have hKe : K = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hKe, Finset.sum_empty] at hK_sum
        linarith
      · obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hK1
        have hzero : ∀ u v : V, A u v * (x₀ u * x₀ v) = 0 := fun u v ↦ by
          by_cases hu : u = u₀ <;> by_cases hv : v = u₀
          · subst hu; subst hv; simp [A]
          · have : x₀ v = 0 := by
              by_contra hne
              have hmem : v ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
              rw [hu₀_eq, Finset.mem_singleton] at hmem
              exact hv hmem
            simp [this]
          · have : x₀ u = 0 := by
              by_contra hne
              have hmem : u ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
              rw [hu₀_eq, Finset.mem_singleton] at hmem
              exact hu hmem
            simp [this]
          · have : x₀ u = 0 := by
              by_contra hne
              have hmem : u ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
              rw [hu₀_eq, Finset.mem_singleton] at hmem
              exact hu hmem
            simp [this]
        have hQ0 : Q x₀ = 0 := by simp [Q, hzero]
        linarith
      · have hK_le : ∀ u ∈ K, ∀ v ∈ K, A u v * (x₀ u * x₀ v) ≤
            ((K.card : ℝ) / ((K.card : ℝ) - 1)) * (if u = v then 0 else x₀ u * x₀ v) := by
          intro u hu v hv
          by_cases huv : u = v
          · subst huv; simp [A]
          · have hadj : G.Adj u v := hK_cl hu hv huv
            have hKle : (K.card : ℝ) ≤ edgeMaxCliqueOrder G s(u, v) := by
              exact_mod_cast card_le_edgeMaxCliqueOrder_of_isClique hK_cl hu hv
            have hK1 : (1 : ℝ) < K.card := by exact_mod_cast (by omega : 1 < K.card)
            have hrat := ratio_antitone_real hK1 hKle
            have hxy0 : 0 ≤ x₀ u * x₀ v := mul_nonneg (hx₀_mem.1 u) (hx₀_mem.1 v)
            simp only [A, hadj, ↓reduceIte, huv]
            exact mul_le_mul_of_nonneg_right hrat hxy0
        have hQ_K : Q x₀ = (1 / 2 : ℝ) * ∑ u ∈ K, ∑ v ∈ K, A u v * (x₀ u * x₀ v) := by
          dsimp only [Q]
          congr 1
          rw [← Finset.sum_subset (Finset.filter_subset (fun v ↦ x₀ v ≠ 0) Finset.univ)]
          · refine Finset.sum_congr rfl fun u _ ↦ ?_
            refine (Finset.sum_subset
              (Finset.filter_subset (fun v ↦ x₀ v ≠ 0) Finset.univ) fun v _ hv ↦ ?_).symm
            have : x₀ v = 0 := by
              by_contra hne
              exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            simp [this]
          · intro u _ hu
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            have : x₀ u = 0 := by
              by_contra hne
              exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            simp [this]
        have hcs : 1 ≤ (K.card : ℝ) * ∑ u ∈ K, x₀ u ^ 2 := by
          have := Finset.sum_mul_sq_le_sq_mul_sq K (fun _ ↦ (1 : ℝ)) x₀
          simpa [hK_sum] using this
        have hsum_off : ∑ u ∈ K, ∑ v ∈ K, (if u = v then 0 else x₀ u * x₀ v) =
            1 - ∑ u ∈ K, x₀ u ^ 2 := by
          have hsq : ∑ u ∈ K, ∑ v ∈ K, x₀ u * x₀ v = 1 := by
            rw [← Finset.sum_mul_sum, hK_sum, one_mul]
          have hdiag : ∑ u ∈ K, ∑ v ∈ K, (if u = v then x₀ u * x₀ v else 0) =
              ∑ u ∈ K, x₀ u ^ 2 := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            simp [hu, sq]
          have hadd : (∑ u ∈ K, ∑ v ∈ K, (if u = v then 0 else x₀ u * x₀ v)) +
              (∑ u ∈ K, ∑ v ∈ K, (if u = v then x₀ u * x₀ v else 0)) =
              ∑ u ∈ K, ∑ v ∈ K, x₀ u * x₀ v := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
          linarith
        have hsum_le : ∑ u ∈ K, ∑ v ∈ K, A u v * (x₀ u * x₀ v) ≤
            ((K.card : ℝ) / ((K.card : ℝ) - 1)) * (1 - ∑ u ∈ K, x₀ u ^ 2) := by
          rw [← hsum_off, Finset.mul_sum]
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun v hv ↦ hK_le u hu v hv
        have hKpos : (0 : ℝ) < K.card := by exact_mod_cast (by omega : 0 < K.card)
        have hKm1 : (0 : ℝ) < (K.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ K.card := by exact_mod_cast hK2
          linarith
        have h1_sub : 1 - ∑ u ∈ K, x₀ u ^ 2 ≤ ((K.card : ℝ) - 1) / (K.card : ℝ) := by
          rw [le_div_iff₀ hKpos]
          linarith
        calc
          Q x₀ = (1 / 2 : ℝ) * ∑ u ∈ K, ∑ v ∈ K, A u v * (x₀ u * x₀ v) := hQ_K
          _ ≤ (1 / 2 : ℝ) * (((K.card : ℝ) / ((K.card : ℝ) - 1)) * (1 - ∑ u ∈ K, x₀ u ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by norm_num)
          _ ≤ (1 / 2 : ℝ) * (((K.card : ℝ) / ((K.card : ℝ) - 1)) *
              (((K.card : ℝ) - 1) / (K.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1_sub (by positivity))
              (by norm_num)
          _ = 1 / 2 := by field_simp
    intro x hx
    exact (hM_max x hx).trans (hx₀_eq ▸ hQx0_le)
  refine ⟨hmax, fun hmax_unif hQ_unif ↦ ?_⟩
  let x_unif : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let L : V → ℝ := fun a ↦ ∑ b : V, A a b * x_unif b
  have hL_eq : ∀ a b : V, L a = L b := by
    have hL_le : ∀ a b : V, L a ≤ L b := fun a b ↦ by
      by_contra hlt
      push Not at hlt
      let ε : ℝ := min ((2 * (Fintype.card V : ℝ))⁻¹) ((L a - L b) / (2 * (A a b + 1)))
      have hε_pos : 0 < ε := by
        have h1 : (0 : ℝ) < (2 * (Fintype.card V : ℝ))⁻¹ := by positivity
        have h2 : 0 < (L a - L b) / (2 * (A a b + 1)) := by
          have : 0 ≤ A a b := hA_nonneg a b
          positivity
        exact lt_min h1 h2
      have hε_le_n : ε ≤ (Fintype.card V : ℝ)⁻¹ := by
        have h1 : ε ≤ (2 * (Fintype.card V : ℝ))⁻¹ := min_le_left _ _
        have h2 : (2 * (Fintype.card V : ℝ))⁻¹ ≤ (Fintype.card V : ℝ)⁻¹ := by
          rw [inv_le_inv₀ (by positivity) hn_pos]; linarith
        exact h1.trans h2
      have hε_lt_diff : ε * A a b < L a - L b := by
        have h1 : ε ≤ (L a - L b) / (2 * (A a b + 1)) := min_le_right _ _
        have h2 : 0 ≤ A a b := hA_nonneg a b
        have h3 : ε * (2 * (A a b + 1)) ≤ L a - L b := (le_div_iff₀ (by positivity)).mp h1
        nlinarith
      let δ : V → ℝ := fun v ↦ ε * ((if v = a then 1 else 0) - (if v = b then 1 else 0))
      have hy_mem : x_unif + δ ∈ simplexSet V := by
        refine ⟨fun v ↦ ?_, ?_⟩
        · by_cases hva : v = a <;> by_cases hvb : v = b
          · subst hva
            simp only [Pi.add_apply, δ, hvb, sub_self, mul_zero, add_zero, x_unif]
            positivity
          · subst hva
            simp only [Pi.add_apply, δ, hvb, ↓reduceIte, sub_zero, mul_one, x_unif]
            positivity
          · subst hvb
            simp only [Pi.add_apply, δ, hva, ↓reduceIte, zero_sub, mul_neg, mul_one, x_unif]
            linarith
          · simp only [Pi.add_apply, δ, hva, ↓reduceIte, hvb, sub_self, mul_zero, add_zero, x_unif]
            positivity
        · simp only [Pi.add_apply, Finset.sum_add_distrib, δ, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self,
            mul_zero, add_zero, x_unif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
      have hQy : Q (x_unif + δ) = Q x_unif + ε * (L a - L b - ε * A a b) := by
        rw [hQ_polar, hQ_single b a ε, hA_symm b a]
        have hlin : (∑ u : V, δ u * ∑ v : V, A u v * x_unif v) = ε * (L a - L b) := by
          calc
            (∑ u : V, δ u * L u) = ∑ u : V,
                ((if u = a then ε * L u else 0) - (if u = b then ε * L u else 0)) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              dsimp only [δ]
              split_ifs <;> ring
            _ = ε * (L a - L b) := by simp [Finset.sum_sub_distrib]; ring
        rw [hlin]; ring
      have hgt : Q x_unif < Q (x_unif + δ) := by
        rw [hQy]; have : 0 < ε * (L a - L b - ε * A a b) := mul_pos hε_pos (by linarith); linarith
      exact not_le_of_gt hgt (hmax_unif _ hy_mem)
    exact fun a b ↦ le_antisymm (hL_le a b) (hL_le b a)
  refine ⟨fun a ↦ G.loopless.irrefl a, fun h ↦ mt Adj.symm h, fun {u w v} huw hwv ↦ ?_⟩
  by_contra huv
  have hu_ne_w : u ≠ w := by rintro rfl; exact hwv huv
  have hv_ne_w : v ≠ w := by rintro rfl; exact huw huv
  have hu_ne_v : u ≠ v := G.ne_of_adj huv
  let t : ℝ := (2 * (Fintype.card V : ℝ))⁻¹
  have ht_pos : 0 < t := by positivity
  let δ : V → ℝ := fun z ↦
    t * ((if z = u then 1 else 0) + (if z = v then 1 else 0) - 2 * (if z = w then 1 else 0))
  have hy_mem : x_unif + δ ∈ simplexSet V := by
    refine ⟨fun z ↦ ?_, ?_⟩
    · by_cases hzu : z = u <;> by_cases hzv : z = v <;> by_cases hzw : z = w
      · exact (hu_ne_w (hzu.symm.trans hzw)).elim
      · exact (hu_ne_v (hzu.symm.trans hzv)).elim
      · exact (hu_ne_w (hzu.symm.trans hzw)).elim
      · subst hzu
        simp only [Pi.add_apply, δ, hzv, ↓reduceIte, hzw, x_unif]
        linarith [ht_pos, inv_pos.mpr hn_pos]
      · exact (hv_ne_w (hzv.symm.trans hzw)).elim
      · subst hzv
        simp only [Pi.add_apply, δ, hzu, ↓reduceIte, hzw, x_unif]
        linarith [ht_pos, inv_pos.mpr hn_pos]
      · subst hzw
        have hcalc : x_unif z + δ z = 0 := by
          simp only [x_unif, δ, hu_ne_w.symm, hv_ne_w.symm, ↓reduceIte, t]
          field_simp
          ring
        change 0 ≤ x_unif z + δ z
        rw [hcalc]
      · simp only [Pi.add_apply, δ, hzu, ↓reduceIte, hzv, hzw, x_unif]
        linarith [inv_pos.mpr hn_pos]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, δ, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, x_unif,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
  have hQδ : Q δ = t ^ 2 * A u v := by
    have hdiag : ∀ z : V, A z z = 0 := fun z ↦ by simp [A]
    have hAuw : A u w = 0 := by simp [A, huw]
    have hAwu : A w u = 0 := (hA_symm w u).trans hAuw
    have hAwv : A w v = 0 := by simp [A, hwv]
    have hAvw : A v w = 0 := (hA_symm v w).trans hAwv
    have hinner : ∀ x : V, ∑ y : V, A x y * δ y = t * (A x u + A x v - 2 * A x w) := fun x ↦ by
      have hmul : ∀ y : V, A x y * δ y = t * (if y = u then A x y else 0) +
          t * (if y = v then A x y else 0) - 2 * t * (if y = w then A x y else 0) := fun y ↦ by
        dsimp only [δ]
        split_ifs <;> ring
      simp_rw [hmul]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    change (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, A x y * (δ x * δ y) = t ^ 2 * A u v
    have hfactor : ∀ x : V, ∑ y : V, A x y * (δ x * δ y) = δ x * ∑ y : V, A x y * δ y := fun x ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [hfactor, hinner]
    have hsplit : ∑ x : V, δ x * (t * (A x u + A x v - 2 * A x w)) =
        t * (t * (A u u + A u v - 2 * A u w)) + t * (t * (A v u + A v v - 2 * A v w)) -
          2 * t * (t * (A w u + A w v - 2 * A w w)) := by
      have hterm : ∀ x : V, δ x * (t * (A x u + A x v - 2 * A x w)) =
          (if x = u then t * (t * (A x u + A x v - 2 * A x w)) else 0) +
          (if x = v then t * (t * (A x u + A x v - 2 * A x w)) else 0) -
          (if x = w then 2 * t * (t * (A x u + A x v - 2 * A x w)) else 0) := fun x ↦ by
        dsimp only [δ]
        split_ifs <;> ring
      simp_rw [hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hsplit, hdiag u, hdiag v, hdiag w, hAuw, hAwu, hAvw, hAwv, hA_symm v u]
    ring
  have hlin0 : ∑ z : V, δ z * L z = 0 := by
    have hconst : ∀ z : V, L z = L w := fun z ↦ hL_eq z w
    simp_rw [hconst, ← Finset.sum_mul]
    have hδ0 : ∑ z : V, δ z = 0 := by
      simp only [δ, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hδ0, zero_mul]
  have hQy : Q (x_unif + δ) = 1 / 2 + t ^ 2 * A u v := by
    rw [hQ_polar, hQδ, hQ_unif]
    change 1 / 2 + (∑ z : V, δ z * L z) + t ^ 2 * A u v = 1 / 2 + t ^ 2 * A u v
    rw [hlin0, add_zero]
  have hgt : 1 / 2 < Q (x_unif + δ) := by
    have hpos : 0 < t ^ 2 * A u v := mul_pos (sq_pos_of_pos ht_pos) (hA_pos huv)
    linarith
  exact not_le_of_gt hgt (hQ_unif ▸ hmax_unif _ hy_mem)

private lemma quadForm_unif_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      (if G.Adj u v then
        (edgeMaxCliqueOrder G s(u, v) : ℝ) / ((edgeMaxCliqueOrder G s(u, v) : ℝ) - 1) else 0) *
        ((Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹) =
      (∑ e ∈ G.edgeFinset,
        (edgeMaxCliqueOrder G e : ℝ) / ((edgeMaxCliqueOrder G e : ℝ) - 1)) /
        (Fintype.card V : ℝ) ^ 2 := by
  let f : Sym2 V → ℝ := fun e ↦
    ((edgeMaxCliqueOrder G e : ℝ) / ((edgeMaxCliqueOrder G e : ℝ) - 1)) *
      ((Fintype.card V : ℝ) ^ 2)⁻¹
  have hterm : ∀ u v : V,
      (if G.Adj u v then
        (edgeMaxCliqueOrder G s(u, v) : ℝ) / ((edgeMaxCliqueOrder G s(u, v) : ℝ) - 1) else 0) *
        ((Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹) =
      (if G.Adj u v then f s(u, v) else 0) := fun u v ↦ by
    dsimp only [f]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [sum_adj_symm_eq_two_mul_edgeFinset G f]
  simp only [f, ← Finset.sum_mul]
  ring

/-- **Localized Turán theorem (Bradač / Malec–Tompkins)**: for any finite simple graph `G` on `n`
vertices, `∑ e ∈ E(G), w(e) / (w(e) - 1) ≤ n² / 2`, where `w(e)` is the order of the largest
clique containing `e`. -/
theorem localized_turan [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∑ e ∈ G.edgeFinset,
        (edgeMaxCliqueOrder G e : ℝ) / ((edgeMaxCliqueOrder G e : ℝ) - 1) ≤
      (Fintype.card V : ℝ) ^ 2 / 2 := by
  classical
  by_cases hn : Fintype.card V = 0
  · have hE : G.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e _
      induction e using Sym2.ind with | _ u _ =>
      exact (Fintype.card_eq_zero_iff.mp hn).false u
    simp [hn, hE]
  · have : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hmax := (quadratic_simplex_max_aux G).1
    let x_unif : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
    have hx_mem : x_unif ∈ simplexSet V := ⟨fun _ ↦ by positivity, by
      simp [x_unif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]⟩
    have hQ : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        (if G.Adj u v then
          (edgeMaxCliqueOrder G s(u, v) : ℝ) / ((edgeMaxCliqueOrder G s(u, v) : ℝ) - 1) else 0) *
          (x_unif u * x_unif v) ≤ 1 / 2 := hmax x_unif hx_mem
    have hQ' : (∑ e ∈ G.edgeFinset,
        (edgeMaxCliqueOrder G e : ℝ) / ((edgeMaxCliqueOrder G e : ℝ) - 1)) /
        (Fintype.card V : ℝ) ^ 2 ≤ 1 / 2 := by
      rwa [← quadForm_unif_eq G]
    rw [div_le_iff₀ (sq_pos_of_pos hn_pos)] at hQ'
    linarith

/-- Equality holds in `localized_turan` if and only if `G` is a regular Turán graph on
`Fintype.card V` vertices (`∃ r ≥ 2, r ∣ n ∧ Nonempty (G ≃g turanGraph n r)`). -/
theorem localized_turan_eq_iff [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    (∑ e ∈ G.edgeFinset,
        (edgeMaxCliqueOrder G e : ℝ) / ((edgeMaxCliqueOrder G e : ℝ) - 1) =
      (Fintype.card V : ℝ) ^ 2 / 2) ↔
      ∃ r : ℕ, 2 ≤ r ∧ r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  classical
  constructor
  · intro heq
    by_cases hn : Fintype.card V = 0
    · refine ⟨2, le_rfl, hn ▸ dvd_zero 2, ⟨{
        toEquiv := Fintype.equivFin V
        map_rel_iff' := fun {a _} ↦ (Fintype.card_eq_zero_iff.mp hn).elim a }⟩⟩
    have : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨hmax, heqv_of⟩ := quadratic_simplex_max_aux G
    let x_unif : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
    have hQ_eq := quadForm_unif_eq G
    have hQ_half : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        (if G.Adj u v then
          (edgeMaxCliqueOrder G s(u, v) : ℝ) / ((edgeMaxCliqueOrder G s(u, v) : ℝ) - 1) else 0) *
          (x_unif u * x_unif v) = 1 / 2 := by
      change (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        (if G.Adj u v then
          (edgeMaxCliqueOrder G s(u, v) : ℝ) / ((edgeMaxCliqueOrder G s(u, v) : ℝ) - 1) else 0) *
          ((Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹) = 1 / 2
      rw [hQ_eq, heq]
      field_simp
    have heqv := heqv_of (fun x hx ↦ (hmax x hx).trans hQ_half.symm.le) hQ_half
    let S : Setoid V := ⟨fun a b ↦ ¬ G.Adj a b, heqv⟩
    let Q_parts := Quotient S
    let r : ℕ := Fintype.card Q_parts
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hsub : Subsingleton Q_parts := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hE0 : G.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        have hq : Quotient.mk S u = Quotient.mk S v := Subsingleton.elim _ _
        exact Quotient.exact hq huv
      rw [hE0, Finset.sum_empty] at heq
      have : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 / 2 := by positivity
      linarith
    have hr_clique : ∀ e ∈ G.edgeFinset, edgeMaxCliqueOrder G e = r := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      apply le_antisymm
      · refine csSup_le' ?_
        rintro k ⟨K, hK, _⟩
        have hinj : ∀ a ∈ K, ∀ b ∈ K, Quotient.mk S a = Quotient.mk S b → a = b := by
          intro a ha b hb hq
          by_contra hab
          exact Quotient.exact hq (hK.1 ha hb hab)
        rw [← hK.card_eq]
        exact Finset.card_le_card_of_injOn (Quotient.mk S)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ ha _ hb hq ↦ hinj _ ha _ hb hq)
      · have hquv : Quotient.mk S u ≠ Quotient.mk S v := fun h ↦ Quotient.exact h huv
        let pick : Q_parts → V := fun q ↦
          if hq : q = Quotient.mk S u then u
          else if hq' : q = Quotient.mk S v then v
          else Quotient.out q
        have hpick_mk : ∀ q, Quotient.mk S (pick q) = q := fun q ↦ by
          dsimp only [pick]
          split_ifs with h1 h2
          · exact h1.symm
          · exact h2.symm
          · exact Quotient.out_eq q
        have hpick_inj : Function.Injective pick := fun q₁ q₂ h ↦ by
          rw [← hpick_mk q₁, ← hpick_mk q₂, h]
        let K : Finset V := Finset.univ.image pick
        refine le_csSup (bddAbove_edgeMaxCliqueOrder G s(u, v)) ⟨K, ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
        · intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨q₁, _, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨q₂, _, rfl⟩
          by_contra hnadj
          have hqeq : q₁ = q₂ := by
            rw [← hpick_mk q₁, ← hpick_mk q₂]
            exact Quotient.sound (show S.r (pick q₁) (pick q₂) from hnadj)
          exact hab (congrArg pick hqeq)
        · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ]
        · rcases Sym2.mem_iff.mp hx with hxu | hxv
          · rw [hxu]
            refine Finset.mem_image.mpr ⟨Quotient.mk S u, Finset.mem_univ _, ?_⟩
            simp [pick]
          · rw [hxv]
            refine Finset.mem_image.mpr ⟨Quotient.mk S v, Finset.mem_univ _, ?_⟩
            have hne : Quotient.mk S v ≠ Quotient.mk S u := hquv.symm
            simp [pick, hne]
    have hE_eq : (G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) =
        (Fintype.card V : ℝ) ^ 2 / 2 := by
      rw [← heq, Finset.sum_congr rfl fun e he ↦ by rw [hr_clique e he],
        Finset.sum_const, nsmul_eq_mul]
    let part : Q_parts → Finset V := fun q ↦ Finset.univ.filter fun v ↦ Quotient.mk S v = q
    have hsum_part : ∑ q : Q_parts, (part q).card = Fintype.card V := by
      simpa [part] using
        (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V)
          (Finset.univ : Finset Q_parts) (Quotient.mk S)).trans (by simp)
    have htwoE : 2 * (G.edgeFinset.card : ℝ) =
        (Fintype.card V : ℝ) ^ 2 - ∑ q : Q_parts, ((part q).card : ℝ) ^ 2 := by
      have hnat : 2 * G.edgeFinset.card + ∑ q : Q_parts, (part q).card ^ 2 =
          (Fintype.card V) ^ 2 := by
        have hcount : ∑ u : V, ∑ v : V, (if G.Adj u v then 1 else 0) +
            ∑ u : V, ∑ v : V, (if ¬ G.Adj u v then 1 else 0) = (Fintype.card V) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          calc
            ∑ u : V, ((∑ v : V, if G.Adj u v then 1 else 0) +
                ∑ v : V, if ¬ G.Adj u v then 1 else 0)
              = ∑ u : V, ∑ v : V, 1 := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
            _ = (Fintype.card V) ^ 2 := by simp [sq]
        have h1 : ∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) = 2 * G.edgeFinset.card := by
          have := sum_adj_symm_eq_two_mul_edgeFinset G (fun _ ↦ 1)
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
          exact_mod_cast this
        have h2 : ∑ u : V, ∑ v : V, (if ¬ G.Adj u v then (1 : ℕ) else 0) =
            ∑ q : Q_parts, (part q).card ^ 2 := by
          have hfiber : ∑ u : V, ∑ v : V, (if ¬ G.Adj u v then (1 : ℕ) else 0) =
              ∑ q : Q_parts, ∑ u ∈ part q, (part q).card := by
            rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := Quotient.mk S) (fun _ _ ↦ Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have huq : Quotient.mk S u = q := (Finset.mem_filter.mp hu).2
            rw [← Finset.card_filter (p := fun v : V ↦ ¬ G.Adj u v) (s := Finset.univ)]
            congr 1
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, part]
            exact ⟨fun h ↦ (Quotient.sound h).symm.trans huq,
              fun hv ↦ Quotient.exact (huq.trans hv.symm)⟩
          rw [hfiber]
          refine Finset.sum_congr rfl fun q _ ↦ by simp [sq]
        linarith
      have hcast : ((2 * G.edgeFinset.card + ∑ q : Q_parts, (part q).card ^ 2 : ℕ) : ℝ) =
          ((Fintype.card V ^ 2 : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast at hcast
      linarith
    have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      linarith
    have hcs_eq : ∑ q : Q_parts, ((part q).card : ℝ) ^ 2 = (Fintype.card V : ℝ) ^ 2 / r := by
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have h1 : (r : ℝ) * ((Fintype.card V : ℝ) ^ 2 - ∑ q : Q_parts, ((part q).card : ℝ) ^ 2) =
          ((r : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 := by
        calc
          (r : ℝ) * ((Fintype.card V : ℝ) ^ 2 - ∑ q : Q_parts, ((part q).card : ℝ) ^ 2)
            = 2 * ((G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1))) * ((r : ℝ) - 1) := by
              rw [← htwoE]; field_simp [hr1.ne']
          _ = 2 * ((Fintype.card V : ℝ) ^ 2 / 2) * ((r : ℝ) - 1) := by rw [hE_eq]
          _ = ((r : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 := by ring
      field_simp [hr0]
      linarith
    have hvar : ∑ q : Q_parts, ((part q).card - (Fintype.card V : ℝ) / r) ^ 2 = 0 := by
      have hsumR : ∑ q : Q_parts, ((part q).card : ℝ) = Fintype.card V := by
        exact_mod_cast hsum_part
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hcardQ : (Finset.univ : Finset Q_parts).card = r := Finset.card_univ
      calc
        ∑ q : Q_parts, ((part q).card - (Fintype.card V : ℝ) / r) ^ 2
          = ∑ q : Q_parts, (((part q).card : ℝ) ^ 2 -
              2 * ((Fintype.card V : ℝ) / r) * ((part q).card : ℝ) +
              ((Fintype.card V : ℝ) / r) ^ 2) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            ring
        _ = ∑ q : Q_parts, ((part q).card : ℝ) ^ 2 -
              2 * ((Fintype.card V : ℝ) / r) * ∑ q : Q_parts, ((part q).card : ℝ) +
              r * ((Fintype.card V : ℝ) / r) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, hcardQ, nsmul_eq_mul]
        _ = 0 := by rw [hcs_eq, hsumR]; field_simp [hr0]; ring
    have hpart_eq : ∀ q : Q_parts, ((part q).card : ℝ) = (Fintype.card V : ℝ) / r := fun q ↦ by
      have hsq0 : ((part q).card - (Fintype.card V : ℝ) / r) ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hvar q (Finset.mem_univ q)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    obtain ⟨q₀⟩ : Nonempty Q_parts := ⟨Quotient.mk S (Classical.arbitrary V)⟩
    let k : ℕ := (part q₀).card
    have hk_nat : ∀ q : Q_parts, (part q).card = k := fun q ↦ by
      exact_mod_cast (hpart_eq q).trans (hpart_eq q₀).symm
    have hsum_rk : r * k = Fintype.card V := by
      rw [← hsum_part, Finset.sum_congr rfl fun q _ ↦ hk_nat q, Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
    have hdvd : r ∣ Fintype.card V := ⟨k, hsum_rk.symm⟩
    have hk_eq : k = Fintype.card V / r := by
      rw [hsum_rk.symm, Nat.mul_div_cancel_left k (by omega)]
    let hfib : V ≃ (q : Q_parts) × (part q) :=
      { toFun := fun v ↦ ⟨Quotient.mk S v, ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨q, ⟨v, hv⟩⟩ ↦ by
          have hq : Quotient.mk S v = q := (Finset.mem_filter.mp hv).2
          subst hq
          rfl }
    let eQ : Q_parts ≃ Fin r := Fintype.equivFin Q_parts
    let eP : ∀ q : Q_parts, (part q) ≃ Fin k := fun q ↦
      Fintype.equivFinOfCardEq (by simp [hk_nat q])
    let eFin : (Q_parts × Fin k) ≃ Fin (Fintype.card V) :=
      (Equiv.prodCongrLeft fun _ ↦ eQ).trans
        { toFun := fun p ↦ ⟨p.1.val + r * p.2.val, by
            nlinarith [p.1.isLt, p.2.isLt, hsum_rk]⟩
          invFun := fun x ↦
            (⟨x.val % r, Nat.mod_lt _ (by omega)⟩,
             ⟨x.val / r, by
               have h1 : r * (Fintype.card V / r) = Fintype.card V := Nat.mul_div_cancel' hdvd
               rw [hk_eq]
               exact Nat.div_lt_of_lt_mul (h1.symm ▸ x.isLt)⟩)
          left_inv := fun ⟨a, b⟩ ↦ by
            ext
            · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
            · simp [Nat.add_mul_div_left _ _ (by omega : 0 < r), Nat.div_eq_of_lt a.isLt]
          right_inv := fun x ↦ by
            ext; simp [Nat.mod_add_div] }
    let eV : V ≃ Fin (Fintype.card V) :=
      hfib.trans ((Equiv.sigmaEquivProdOfEquiv eP).trans eFin)
    have heV_mod : ∀ w : V, (eV w).val % r = (eQ (Quotient.mk S w)).val := fun w ↦ by
      change ((eQ (Quotient.mk S w)).val +
          r * (eP (Quotient.mk S w) ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val) %
          r = (eQ (Quotient.mk S w)).val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (eQ _).isLt]
    refine ⟨r, hr2, hdvd, ⟨{
      toEquiv := eV
      map_rel_iff' := fun {u v} ↦ by
        rw [turanGraph_adj, heV_mod u, heV_mod v, Fin.val_inj.ne, eQ.injective.ne_iff]
        exact ⟨fun h ↦ by
          by_contra hnadj
          exact h (Quotient.sound (show S.r u v from hnadj)),
          fun h hq ↦ (Quotient.exact hq : ¬ G.Adj u v) h⟩ }⟩⟩
  · rintro ⟨r, hr2, hdvd, ⟨iso⟩⟩
    have hcard_E : G.edgeFinset.card = (turanGraph (Fintype.card V) r).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, G.coe_edgeFinset,
        ← Set.ncard_coe_finset, (turanGraph (Fintype.card V) r).coe_edgeFinset,
        ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr iso.mapEdgeSet
    have hr_clique : ∀ e ∈ G.edgeFinset, edgeMaxCliqueOrder G e = r := fun e he ↦
      edgeMaxCliqueOrder_iso_turanGraph G hr2 hdvd iso (G.mem_edgeFinset.mp he)
    have hE_real : ((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) =
        (1 - 1 / (r : ℝ)) * ((Fintype.card V : ℝ) ^ 2 / 2) :=
      (card_edgeFinset_turanGraph_eq_iff_dvd (Fintype.card V) r (by omega)).mpr hdvd
    rw [Finset.sum_congr rfl fun e he ↦ by rw [hr_clique e he],
      Finset.sum_const, nsmul_eq_mul, hcard_E, hE_real]
    have hr1 : (r : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      linarith
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    field_simp [hr0, hr1]

/-- **Turán's theorem**: for `1 ≤ r`, any finite simple graph `G` with `G.cliqueNum ≤ r` satisfies
`|E(G)| ≤ n² * (r - 1) / (2 * r)`. -/
theorem turan_theorem [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {r : ℕ} (hr : 1 ≤ r) (hcliq : G.cliqueNum ≤ r) :
    (G.edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1) / (2 * (r : ℝ)) := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hE0 : G.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have h2 : 2 ≤ G.cliqueNum :=
        IsClique.card_le_cliqueNum (t := {u, v}) (by
          simp only [Finset.coe_insert, Finset.coe_singleton, isClique_iff, Set.Pairwise,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro a (rfl | rfl) b (rfl | rfl) hab
          · exact (hab rfl).elim
          · exact huv
          · exact huv.symm
          · exact (hab rfl).elim)
          |>.trans' (by rw [Finset.card_pair huv.ne])
      omega
    simp [hE0]
  · have hloc := localized_turan G
    have hle : ∀ e ∈ G.edgeFinset,
        (r : ℝ) / ((r : ℝ) - 1) ≤
          (edgeMaxCliqueOrder G e : ℝ) / ((edgeMaxCliqueOrder G e : ℝ) - 1) := by
      intro e he
      have h2 : 2 ≤ edgeMaxCliqueOrder G e :=
        two_le_edgeMaxCliqueOrder (G.mem_edgeFinset.mp he)
      have hwer : edgeMaxCliqueOrder G e ≤ r := by
        refine (csSup_le' ?_).trans hcliq
        rintro k ⟨s, hs, _⟩
        exact hs.card_eq ▸ hs.isClique.card_le_cliqueNum
      exact ratio_antitone_real (by exact_mod_cast (by omega : 1 < edgeMaxCliqueOrder G e))
        (by exact_mod_cast hwer)
    have hsum : (G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) ≤
        (Fintype.card V : ℝ) ^ 2 / 2 := by
      calc
        (G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1))
          = ∑ _e ∈ G.edgeFinset, (r : ℝ) / ((r : ℝ) - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ G.edgeFinset,
              (edgeMaxCliqueOrder G e : ℝ) / ((edgeMaxCliqueOrder G e : ℝ) - 1) :=
            Finset.sum_le_sum hle
        _ ≤ (Fintype.card V : ℝ) ^ 2 / 2 := hloc
    have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      linarith
    have hr0 : (0 : ℝ) < r := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hmul : (G.edgeFinset.card : ℝ) * (r : ℝ) ≤
        ((Fintype.card V : ℝ) ^ 2 / 2) * ((r : ℝ) - 1) := by
      rw [← mul_div_assoc] at hsum
      exact (div_le_iff₀ hr1).mp hsum
    linarith

/-- Equality holds in `turan_theorem` (for `1 ≤ r` and `G.cliqueNum ≤ r`) if and only if `G` is a
regular Turán graph on `Fintype.card V` vertices with `r` classes. -/
theorem turan_theorem_eq_iff [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {r : ℕ} (hr : 1 ≤ r) (hcliq : G.cliqueNum ≤ r) :
    ((G.edgeFinset.card : ℝ) =
        (Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1) / (2 * (r : ℝ))) ↔
      r ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hE0 : G.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have h2 : 2 ≤ G.cliqueNum :=
        IsClique.card_le_cliqueNum (t := {u, v}) (by
          simp only [Finset.coe_insert, Finset.coe_singleton, isClique_iff, Set.Pairwise,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro a (rfl | rfl) b (rfl | rfl) hab
          · exact (hab rfl).elim
          · exact huv
          · exact huv.symm
          · exact (hab rfl).elim)
          |>.trans' (by rw [Finset.card_pair huv.ne])
      omega
    have hGbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
      rw [hE0] at this
      exact Finset.notMem_empty _ this
    simp only [hE0, Finset.card_empty, Nat.cast_zero, Nat.cast_one, sub_self, mul_zero, zero_div,
      one_dvd, true_and, true_iff]
    exact ⟨{
      toEquiv := Fintype.equivFin V
      map_rel_iff' := fun {u v} ↦ by simp [hGbot] }⟩
  · constructor
    · intro heq
      by_cases hE0 : G.edgeFinset = ∅
      · rw [hE0, Finset.card_empty, Nat.cast_zero] at heq
        have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
          have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
          linarith
        have hr0 : (0 : ℝ) < r := by positivity
        have hn0' : (Fintype.card V : ℝ) ^ 2 = 0 := by
          have : (Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1) = 0 := by
            linarith [(eq_div_iff (by positivity : (2 * (r : ℝ)) ≠ 0)).mp heq]
          exact (mul_eq_zero.mp this).resolve_right hr1.ne'
        have hn0 : Fintype.card V = 0 := by exact_mod_cast sq_eq_zero_iff.mp hn0'
        refine ⟨hn0 ▸ dvd_zero r, ⟨{
          toEquiv := Fintype.equivFin V
          map_rel_iff' := fun {a _} ↦ (Fintype.card_eq_zero_iff.mp hn0).elim a }⟩⟩
      · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
        have hloc := localized_turan G
        have hle : ∀ e ∈ G.edgeFinset,
            (r : ℝ) / ((r : ℝ) - 1) ≤
              (edgeMaxCliqueOrder G e : ℝ) / ((edgeMaxCliqueOrder G e : ℝ) - 1) := fun e he ↦ by
          have h2 : 2 ≤ edgeMaxCliqueOrder G e :=
            two_le_edgeMaxCliqueOrder (G.mem_edgeFinset.mp he)
          have hwer : edgeMaxCliqueOrder G e ≤ r := by
            refine (csSup_le' ?_).trans hcliq
            rintro k ⟨s, hs, _⟩
            exact hs.card_eq ▸ hs.isClique.card_le_cliqueNum
          exact ratio_antitone_real (by exact_mod_cast (by omega : 1 < edgeMaxCliqueOrder G e))
            (by exact_mod_cast hwer)
        have hsum_eq :
            (∑ e ∈ G.edgeFinset,
              (edgeMaxCliqueOrder G e : ℝ) / ((edgeMaxCliqueOrder G e : ℝ) - 1)) =
            (Fintype.card V : ℝ) ^ 2 / 2 := by
          have h1 : (G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) =
              (Fintype.card V : ℝ) ^ 2 / 2 := by
            rw [heq]
            have hr1 : (r : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
              linarith
            have hr0 : (r : ℝ) ≠ 0 := by positivity
            field_simp [hr0, hr1]
          have h2 : (G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) ≤
              ∑ e ∈ G.edgeFinset,
                (edgeMaxCliqueOrder G e : ℝ) / ((edgeMaxCliqueOrder G e : ℝ) - 1) := by
            calc
              (G.edgeFinset.card : ℝ) * ((r : ℝ) / ((r : ℝ) - 1))
                = ∑ _e ∈ G.edgeFinset, (r : ℝ) / ((r : ℝ) - 1) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum hle
          linarith
        have hterm_eq : ∀ e ∈ G.edgeFinset,
            (edgeMaxCliqueOrder G e : ℝ) / ((edgeMaxCliqueOrder G e : ℝ) - 1) =
              (r : ℝ) / ((r : ℝ) - 1) := fun e he ↦ by
          have hsum_pair : ∑ e' ∈ G.edgeFinset, (r : ℝ) / ((r : ℝ) - 1) =
              ∑ e' ∈ G.edgeFinset,
                (edgeMaxCliqueOrder G e' : ℝ) / ((edgeMaxCliqueOrder G e' : ℝ) - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hsum_eq, heq]
            have hr1 : (r : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
              linarith
            have hr0 : (r : ℝ) ≠ 0 := by positivity
            field_simp [hr0, hr1]
          exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum_pair e he).symm
        obtain ⟨r', hr'2, hdvd', ⟨iso'⟩⟩ := (localized_turan_eq_iff G).mp hsum_eq
        have hr'_clique : edgeMaxCliqueOrder G e₀ = r' :=
          edgeMaxCliqueOrder_iso_turanGraph G hr'2 hdvd' iso' (G.mem_edgeFinset.mp he₀)
        have hrat0 := hterm_eq e₀ he₀
        rw [hr'_clique] at hrat0
        have hr'1 : (r' : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ r' := by exact_mod_cast hr'2
          linarith
        have hr1 : (r : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
          linarith
        have hrr' : r' = r := by
          have : (r' : ℝ) * ((r : ℝ) - 1) = (r : ℝ) * ((r' : ℝ) - 1) :=
            (div_eq_div_iff hr'1 hr1).mp hrat0
          exact_mod_cast (by linarith : (r' : ℝ) = r)
        subst hrr'
        exact ⟨hdvd', ⟨iso'⟩⟩
    · rintro ⟨hdvd, ⟨iso⟩⟩
      have hcard_E : G.edgeFinset.card = (turanGraph (Fintype.card V) r).edgeFinset.card := by
        rw [← Set.ncard_coe_finset, G.coe_edgeFinset,
          ← Set.ncard_coe_finset, (turanGraph (Fintype.card V) r).coe_edgeFinset,
          ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr iso.mapEdgeSet
      have hE_real := (card_edgeFinset_turanGraph_eq_iff_dvd (Fintype.card V) r
        (by omega)).mpr hdvd
      rw [hcard_E, hE_real]
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      field_simp [hr0]

end TuranTheorems

end Papers.arxiv_2508_20946
