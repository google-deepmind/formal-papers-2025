module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v1), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2509_00913.SurveyAdvantage

import Mathlib.Algebra.Order.Chebyshev

/-!
# Universal Lipschitz Rayleigh Bounds, Walk-Diameter Bounds, and Table III Advantage Helpers

This module establishes universal Rayleigh bounds for algebraic connectivity `a(G)` together with
asymptotic condition-number/sparsity criteria used across the Table III classifications from Shetty
et al., *"Do quantum linear solvers offer advantage for networks-based system of linear equations?"*
(`arXiv:2509.00913v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00913.algebraicConnectivity_le_of_lipschitz`:
  universal 1-Lipschitz Rayleigh upper bound on algebraic connectivity across vertex cuts.
* `Papers.arxiv_2509_00913.algebraicConnectivity_ge_of_bounded_walk`:
  universal walk-diameter Rayleigh lower bound `2 / (|V| * D) ≤ G.algebraicConnectivity`.
* `Papers.arxiv_2509_00913.finiteConditionNumber_ge_quad_of_lipschitz`:
  $\Omega(N^2)$ condition-number lower bound from bounded degree and a linear-width 1-Lipschitz
  potential.
* `Papers.arxiv_2509_00913.no_advantage_of_bounded_sparsity_and_quad_kappa`,
  `Papers.arxiv_2509_00913.nil_exp_exp_of_subquad_bounded_kappa`:
  Table III `Nil, Nil, Nil` and `Nil, Exp, Exp` asymptotic criteria.

## Source correspondence

* Section II.C (`main.tex:299`) and Table III.

## Formalization notes

None.
-/

public section

open scoped Matrix
open Filter SimpleGraph

namespace Papers.arxiv_2509_00913

/-! ### 1. Universal Lipschitz and Walk-Diameter Spectral Bounds -/

section UniversalSpectralBounds

private lemma abs_min_sub_min_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  have h1 : x ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
  have h2 : y ≤ x + |x - y| := by linarith [neg_le_abs (x - y)]
  exact abs_sub_le_iff.mpr
    ⟨by linarith [min_le_min_left c h1,
        show min c (y + |x - y|) ≤ min c y + |x - y| by
          rw [← min_add_add_right]; exact min_le_min (by linarith [abs_nonneg (x - y)]) le_rfl],
     by linarith [min_le_min_left c h2,
        show min c (x + |x - y|) ≤ min c x + |x - y| by
          rw [← min_add_add_right]; exact min_le_min (by linarith [abs_nonneg (x - y)]) le_rfl]⟩

private lemma abs_max_sub_max_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  have h1 : x ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
  have h2 : y ≤ x + |x - y| := by linarith [neg_le_abs (x - y)]
  exact abs_sub_le_iff.mpr
    ⟨by linarith [max_le_max_left c h1,
        show max c (y + |x - y|) ≤ max c y + |x - y| by
          rw [← max_add_add_right]; exact max_le_max (by linarith [abs_nonneg (x - y)]) le_rfl],
     by linarith [max_le_max_left c h2,
        show max c (x + |x - y|) ≤ max c x + |x - y| by
          rw [← max_add_add_right]; exact max_le_max (by linarith [abs_nonneg (x - y)]) le_rfl]⟩

/-- **1-Lipschitz Rayleigh upper bound**: if `f : V → ℝ` varies by at most `1` across every edge
of `G`, vertex degrees are bounded by `d`, and nonempty vertex subsets `S₁, S₂` lie on `f ≤ a`
and `b ≤ f` (`a < b`), then `G.algebraicConnectivity ≤ d * |V|^2 / (2 * |S₁| * |S₂| * (b - a)^2)`.
-/
theorem algebraicConnectivity_le_of_lipschitz {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : V → ℝ} (hf : ∀ u v, G.Adj u v → |f u - f v| ≤ 1)
    {d : ℕ} (hd : ∀ v, G.degree v ≤ d) {a b : ℝ} (hab : a < b) {S₁ S₂ : Finset V}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hf₁ : ∀ v ∈ S₁, f v ≤ a)
    (hf₂ : ∀ v ∈ S₂, b ≤ f v) :
    G.algebraicConnectivity ≤ (d : ℝ) * (Fintype.card V : ℝ) ^ 2 /
      (2 * (S₁.card : ℝ) * (S₂.card : ℝ) * (b - a) ^ 2) := by
  classical
  let g : V → ℝ := fun x ↦ max a (min b (f x))
  have hg₁ : ∀ v ∈ S₁, g v = a := fun v hv ↦ by
    have hfv : f v ≤ b := (hf₁ v hv).trans hab.le
    simp [g, min_eq_right hfv, max_eq_left (hf₁ v hv)]
  have hg₂ : ∀ v ∈ S₂, g v = b := fun v hv ↦ by
    simp [g, min_eq_left (hf₂ v hv), max_eq_right hab.le]
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    linarith [hf₁ v hv₁, hf₂ v hv₂]
  let N : ℝ := Fintype.card V
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨hS₁.choose, Finset.mem_univ _⟩)
  let μ : ℝ := (∑ x : V, g x) / N
  let y : V → ℝ := fun x ↦ g x - μ
  have hy_sum : ∑ x : V, y x = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
    field_simp [hN_pos.ne']
    ring
  have hy_sq_ge : (S₁.card : ℝ) * (S₂.card : ℝ) * (b - a) ^ 2 / N ≤ ∑ x : V, y x ^ 2 := by
    have hsub : ∑ x ∈ S₁ ∪ S₂, y x ^ 2 ≤ ∑ x : V, y x ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg (y x)
    have hunion : ∑ x ∈ S₁ ∪ S₂, y x ^ 2 =
        (S₁.card : ℝ) * (a - μ) ^ 2 + (S₂.card : ℝ) * (b - μ) ^ 2 := by
      rw [Finset.sum_union hdisj]
      have h1 : ∑ x ∈ S₁, y x ^ 2 = (S₁.card : ℝ) * (a - μ) ^ 2 :=
        calc ∑ x ∈ S₁, y x ^ 2 = ∑ _x ∈ S₁, (a - μ) ^ 2 :=
              Finset.sum_congr rfl fun x hx ↦ by simp [y, hg₁ x hx]
          _ = (S₁.card : ℝ) * (a - μ) ^ 2 := by simp
      have h2 : ∑ x ∈ S₂, y x ^ 2 = (S₂.card : ℝ) * (b - μ) ^ 2 :=
        calc ∑ x ∈ S₂, y x ^ 2 = ∑ _x ∈ S₂, (b - μ) ^ 2 :=
              Finset.sum_congr rfl fun x hx ↦ by simp [y, hg₂ x hx]
          _ = (S₂.card : ℝ) * (b - μ) ^ 2 := by simp
      rw [h1, h2]
    have hcard : (S₁.card : ℝ) + (S₂.card : ℝ) ≤ N := by
      have hc : S₁.card + S₂.card = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
      dsimp [N]
      exact_mod_cast hc ▸ (S₁ ∪ S₂).card_le_univ
    have hcs : (S₁.card : ℝ) * (S₂.card : ℝ) * (b - a) ^ 2 ≤
        ((S₁.card : ℝ) + (S₂.card : ℝ)) *
          ((S₁.card : ℝ) * (a - μ) ^ 2 + (S₂.card : ℝ) * (b - μ) ^ 2) := by
      nlinarith [sq_nonneg ((S₁.card : ℝ) * (a - μ) + (S₂.card : ℝ) * (b - μ))]
    have hnn : 0 ≤ (S₁.card : ℝ) * (a - μ) ^ 2 + (S₂.card : ℝ) * (b - μ) ^ 2 := by positivity
    rw [div_le_iff₀ hN_pos]
    calc (S₁.card : ℝ) * (S₂.card : ℝ) * (b - a) ^ 2
        ≤ ((S₁.card : ℝ) + (S₂.card : ℝ)) *
            ((S₁.card : ℝ) * (a - μ) ^ 2 + (S₂.card : ℝ) * (b - μ) ^ 2) := hcs
      _ ≤ N * ((S₁.card : ℝ) * (a - μ) ^ 2 + (S₂.card : ℝ) * (b - μ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard hnn
      _ ≤ N * ∑ x : V, y x ^ 2 := mul_le_mul_of_nonneg_left (hunion ▸ hsub) hN_pos.le
      _ = (∑ x : V, y x ^ 2) * N := mul_comm _ _
  have hlip : ∀ u v, G.Adj u v → (y u - y v) ^ 2 ≤ 1 := fun u v huv ↦ by
    have hdiff : |y u - y v| ≤ 1 := by
      have : y u - y v = g u - g v := by dsimp [y]; ring
      rw [this]
      exact (abs_max_sub_max_le a _ _).trans ((abs_min_sub_min_le b _ _).trans (hf u v huv))
    rw [← sq_abs]
    nlinarith [abs_nonneg (y u - y v)]
  have hray_num :
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (if G.Adj u v then (y u - y v) ^ 2 else 0) ≤
        N * (d : ℝ) / 2 := by
    have hrow : ∀ u : V,
        (∑ v : V, if G.Adj u v then (y u - y v) ^ 2 else 0) ≤ (d : ℝ) := fun u ↦ by
      calc ∑ v : V, (if G.Adj u v then (y u - y v) ^ 2 else 0)
          ≤ ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun v _ ↦ by
              split_ifs with h
              · exact hlip u v h
              · exact le_rfl
        _ = (G.degree u : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; rw [← G.card_neighborFinset_eq_degree]
            congr 1; ext v; simp [G.mem_neighborFinset]
        _ ≤ (d : ℝ) := Nat.cast_le.mpr (hd u)
    have htot :
        ∑ u : V, ∑ v : V, (if G.Adj u v then (y u - y v) ^ 2 else 0) ≤ N * (d : ℝ) := by
      calc ∑ u : V, ∑ v : V, (if G.Adj u v then (y u - y v) ^ 2 else 0)
          ≤ ∑ _u : V, (d : ℝ) := Finset.sum_le_sum fun u _ ↦ hrow u
        _ = N * (d : ℝ) := by simp [N]
    linarith
  have hray := (G.algebraicConnectivity_mul_sum_sq_le hy_sum).trans hray_num
  have hac_nn := G.algebraicConnectivity_nonneg
  have hs1 : (0 : ℝ) < S₁.card := Nat.cast_pos.mpr hS₁.card_pos
  have hs2 : (0 : ℝ) < S₂.card := Nat.cast_pos.mpr hS₂.card_pos
  have hba : (0 : ℝ) < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
  have hden : 0 < 2 * (S₁.card : ℝ) * (S₂.card : ℝ) * (b - a) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hmul : G.algebraicConnectivity * ((S₁.card : ℝ) * (S₂.card : ℝ) * (b - a) ^ 2 / N) ≤
      N * (d : ℝ) / 2 :=
    (mul_le_mul_of_nonneg_left hy_sq_ge hac_nn).trans hray
  have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ 2 * N)
  have hNne : N ≠ 0 := hN_pos.ne'
  calc G.algebraicConnectivity * (2 * (S₁.card : ℝ) * (S₂.card : ℝ) * (b - a) ^ 2)
      = G.algebraicConnectivity * ((S₁.card : ℝ) * (S₂.card : ℝ) * (b - a) ^ 2 / N) * (2 * N) := by
        field_simp [hNne]
    _ ≤ (N * (d : ℝ) / 2) * (2 * N) := hmul2
    _ = (d : ℝ) * N ^ 2 := by ring

private lemma abs_sub_le_walk_edges_sum {V : Type*} {G : SimpleGraph V} (u : V → ℝ) :
    ∀ {a b : V} (w : G.Walk a b),
      |u a - u b| ≤
        (w.edges.map
          (Sym2.lift ⟨fun x y ↦ |u x - u y|, fun x y ↦ abs_sub_comm (u x) (u y)⟩)).sum
  | _, _, .nil => by simp
  | a, b, .cons (v := x) _ w' => by
    simp only [Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]
    have htri : |u a - u b| ≤ |u a - u x| + |u x - u b| := abs_sub_le (u a) (u x) (u b)
    linarith [abs_sub_le_walk_edges_sum u w']

/-- **Walk-diameter Rayleigh lower bound**: if every pair of vertices in a finite nontrivial graph
`G` is joined by a walk of length at most `D` (`0 < D`), then
`2 / (|V| * D) ≤ G.algebraicConnectivity`. -/
theorem algebraicConnectivity_ge_of_bounded_walk {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) {D : ℕ} (hD : 0 < D)
    (hwalk : ∀ a b : V, ∃ w : G.Walk a b, w.length ≤ D) :
    (2 : ℝ) / ((Fintype.card V : ℝ) * (D : ℝ)) ≤ G.algebraicConnectivity := by
  classical
  obtain ⟨u, hu1, hu0, hueig⟩ := G.exists_unit_eigenvector_algebraicConnectivity
  let N : ℝ := Fintype.card V
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsum_all : ∑ a : V, ∑ b : V, (u a - u b) ^ 2 = 2 * N := by
    calc ∑ a : V, ∑ b : V, (u a - u b) ^ 2
        = ∑ a : V, ∑ b : V, (u a ^ 2 + u b ^ 2 - 2 * (u a * u b)) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ a : V, (N * u a ^ 2 + 1 - 2 * (u a * 0)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, hu1, ← Finset.mul_sum, ← Finset.mul_sum, hu0]
      _ = N * (∑ a : V, u a ^ 2) + ∑ _a : V, (1 : ℝ) := by
            simp only [mul_zero, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = N * 1 + N := by
            rw [hu1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ = 2 * N := by ring
  let gsq : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y ↦ (u x - u y) ^ 2, fun x y ↦ by ring⟩
  let gabs : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y ↦ |u x - u y|, fun x y ↦ abs_sub_comm (u x) (u y)⟩
  have hgabs_sq : ∀ e : Sym2 V, gabs e ^ 2 = gsq e := fun e ↦ by
    induction e using Sym2.inductionOn with
    | _ x y => simp [gabs, gsq]
  have hgsq_nn : ∀ e : Sym2 V, 0 ≤ gsq e := fun e ↦ by
    rw [← hgabs_sq e]; exact sq_nonneg _
  have hedge_sum : ∑ e ∈ G.edgeFinset, gsq e = G.algebraicConnectivity := by
    have hdot := G.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset (R := ℝ) u
    have huu : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
    have hleft : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = G.algebraicConnectivity := by
      rw [hueig, dotProduct_smul, smul_eq_mul, huu, mul_one]
    exact hdot.symm.trans hleft
  have hpair_le : ∀ a b : V, (u a - u b) ^ 2 ≤ (D : ℝ) * G.algebraicConnectivity := by
    intro a b
    obtain ⟨w, hw⟩ := hwalk a b
    let p : G.Walk a b := w.bypass
    have hp_path : p.IsPath := w.bypass_isPath
    have hp_len : p.length ≤ D := (w.length_bypass_le_length).trans hw
    have hp_nodup : p.edges.Nodup := hp_path.isTrail.edges_nodup
    have h1 : |u a - u b| ≤ ∑ e ∈ p.edges.toFinset, gabs e :=
      (abs_sub_le_walk_edges_sum u p).trans_eq (List.sum_toFinset gabs hp_nodup).symm
    have h2 : (u a - u b) ^ 2 ≤ (∑ e ∈ p.edges.toFinset, gabs e) ^ 2 := by
      rw [← sq_abs (u a - u b)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := p.edges.toFinset) (f := gabs)
    have hcard : (p.edges.toFinset.card : ℝ) ≤ (D : ℝ) := by
      rw [List.toFinset_card_of_nodup hp_nodup, Walk.length_edges]
      exact_mod_cast hp_len
    have hsum_sub : ∑ e ∈ p.edges.toFinset, gabs e ^ 2 ≤ ∑ e ∈ G.edgeFinset, gsq e := by
      simp_rw [hgabs_sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun e he ↦ G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he)))
        fun e _ _ ↦ hgsq_nn e
    have hsum_nn : 0 ≤ ∑ e ∈ p.edges.toFinset, gabs e ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (u a - u b) ^ 2
        ≤ (p.edges.toFinset.card : ℝ) * ∑ e ∈ p.edges.toFinset, gabs e ^ 2 := h2.trans hcs
      _ ≤ (D : ℝ) * ∑ e ∈ G.edgeFinset, gsq e :=
            mul_le_mul hcard hsum_sub hsum_nn hD_pos.le
      _ = (D : ℝ) * G.algebraicConnectivity := by rw [hedge_sum]
  have hsum_le : 2 * N ≤ N ^ 2 * ((D : ℝ) * G.algebraicConnectivity) := by
    rw [← hsum_all]
    calc ∑ a : V, ∑ b : V, (u a - u b) ^ 2
        ≤ ∑ _a : V, ∑ _b : V, ((D : ℝ) * G.algebraicConnectivity) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpair_le a b
      _ = N ^ 2 * ((D : ℝ) * G.algebraicConnectivity) := by
          simp [N]; ring
  rw [div_le_iff₀ (mul_pos hN_pos hD_pos)]
  have hmul : N * 2 ≤ N * (G.algebraicConnectivity * (N * (D : ℝ))) := by
    linarith [hsum_le]
  exact le_of_mul_le_mul_left hmul hN_pos

/-- Bounded sparsity (`s ≤ C`) and quadratic condition number (`c * N^2 ≤ κ`) imply
`HasNoHhlAdvantage`, `HasNoCksOneAdvantage`, and `HasNoDreamQlsAdvantage`. -/
theorem no_advantage_of_bounded_sparsity_and_quad_kappa {N s κ : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hN : Tendsto N atTop atTop) (hs1 : ∀ᶠ n in atTop, 1 ≤ s n)
    (hs_bd : ∀ᶠ n in atTop, s n ≤ C) (hκ_bd : ∀ᶠ n in atTop, c * N n ^ 2 ≤ κ n) :
    HasNoHhlAdvantage N s κ ∧ HasNoCksOneAdvantage N s κ ∧ HasNoDreamQlsAdvantage N s κ := by
  have hκ_pos : ∀ᶠ n in atTop, 0 < κ n := by
    filter_upwards [hN.eventually_gt_atTop 0, hκ_bd] with n hNn hκn
    exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos hNn)) hκn
  have h_hhl_bd : ∀ᶠ n in atTop, c * N n ≤ κ n ^ (5 / 2 : ℝ) * s n := by
    have hcN1 : ∀ᶠ n in atTop, 1 ≤ c * N n ^ 2 := by
      filter_upwards [hN.eventually_ge_atTop (max 1 (Real.sqrt c⁻¹))] with n hn
      have h2 : Real.sqrt c⁻¹ ≤ N n := (le_max_right _ _).trans hn
      have hNn0 : 0 ≤ N n := (Real.sqrt_nonneg _).trans h2
      have hsq : c⁻¹ ≤ N n ^ 2 := by
        have := mul_le_mul h2 h2 (Real.sqrt_nonneg _) hNn0
        rwa [Real.mul_self_sqrt (inv_nonneg.mpr hc.le), ← sq] at this
      calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
        _ ≤ c * N n ^ 2 := mul_le_mul_of_nonneg_left hsq hc.le
    filter_upwards [hN.eventually_ge_atTop 1, hs1, hκ_bd, hcN1] with n hNn hsn hκb hcn
    have hκ1 : 1 ≤ κ n := hcn.trans hκb
    have h52 : κ n ^ 2 ≤ κ n ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (κ n) 2]
      exact Real.rpow_le_rpow_of_exponent_le hκ1 (by norm_num)
    have hN2 : N n ≤ N n ^ 2 := by nlinarith
    have hκ_ge : c * N n ≤ κ n ^ 2 := by
      have hcn_le : c * N n ≤ κ n := (mul_le_mul_of_nonneg_left hN2 hc.le).trans hκb
      exact hcn_le.trans (by nlinarith)
    calc c * N n ≤ κ n ^ (5 / 2 : ℝ) * 1 := by linarith [hκ_ge.trans h52]
      _ ≤ κ n ^ (5 / 2 : ℝ) * s n := mul_le_mul_of_nonneg_left hsn (by positivity)
  refine ⟨hasNoHhlAdvantage_of_ge hc hN (hs1.mono fun _ h ↦ zero_lt_one.trans_le h) hκ_pos
      h_hhl_bd,
    hasNoCksOneAdvantage_of_quad_le hc hN hs1 hκ_bd,
    hasNoDreamQlsAdvantage_of_quad_le hc hN (hs1.mono fun _ h ↦ zero_le_one.trans h) hs_bd hκ_bd⟩

/-- Sub-quadratic bounded condition number (`c * N ≤ κ ≤ C * N^(2 - δ)`) and bounded/polynomial
sparsity (`s ≤ C * N^α`) yield Table III `Nil, Exp, Exp`. -/
theorem nil_exp_exp_of_subquad_bounded_kappa {N s κ : ℕ → ℝ} {c δ α C : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hα : 0 ≤ α) (hC : 0 < C)
    (hN : Tendsto N atTop atTop) (hs1 : ∀ᶠ n in atTop, 1 ≤ s n)
    (hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n) (hs_bd : ∀ᶠ n in atTop, s n ≤ C * N n ^ α)
    (hκ_lo : ∀ᶠ n in atTop, c * N n ≤ κ n)
    (hκ_hi : ∀ᶠ n in atTop, κ n ≤ C * N n ^ (2 - δ)) :
    HasNoHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ := by
  have hs_pos : ∀ᶠ n in atTop, 0 < s n := hs1.mono fun _ h ↦ zero_lt_one.trans_le h
  have hκ_pos : ∀ᶠ n in atTop, 0 < κ n := hκ1.mono fun _ h ↦ zero_lt_one.trans_le h
  have hno_bd : ∀ᶠ n in atTop, c * N n ≤ κ n ^ (5 / 2 : ℝ) * s n := by
    filter_upwards [hs1, hκ1, hκ_lo] with n hsn hκn hlo
    have h52 : κ n ≤ κ n ^ (5 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (κ n)]
      exact Real.rpow_le_rpow_of_exponent_le hκn (by norm_num)
    calc c * N n ≤ κ n ^ (5 / 2 : ℝ) * 1 := by linarith
      _ ≤ κ n ^ (5 / 2 : ℝ) * s n := mul_le_mul_of_nonneg_left hsn (by positivity)
  have hdrm_bd : ∀ᶠ n in atTop, κ n / s n ≤ C * N n ^ (2 - δ) := by
    filter_upwards [hs1, hκ1, hκ_hi] with n hsn hκn hhi
    exact (div_le_self (zero_le_one.trans hκn) hsn).trans hhi
  exact ⟨hasNoHhlAdvantage_of_ge hc hN hs_pos hκ_pos hno_bd,
    hasCksOneAdvantage_of_subquad hδ hα hC hN hs1 hκ1 hs_bd hκ_hi,
    hasDreamQlsAdvantage_of_div_subquad hδ hC hN hs_pos hκ_pos hdrm_bd⟩

/-- Quadratic condition-number lower bound from bounded vertex degrees and a 1-Lipschitz potential
separating linear-size subsets `S₁, S₂` by a linear gap `b - a`. -/
theorem finiteConditionNumber_ge_quad_of_lipschitz {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {u₀ v₀ : V}
    (hadj : G.Adj u₀ v₀) {f : V → ℝ} (hf : ∀ u v, G.Adj u v → |f u - f v| ≤ 1)
    {d : ℕ} (hd1 : 1 ≤ d) (hd : ∀ v, G.degree v ≤ d) {a b : ℝ} (hab : a < b)
    {S₁ S₂ : Finset V} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hf₁ : ∀ v ∈ S₁, f v ≤ a) (hf₂ : ∀ v ∈ S₂, b ≤ f v)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (h1 : c₁ * (Fintype.card V : ℝ) ≤ (S₁.card : ℝ))
    (h2 : c₂ * (Fintype.card V : ℝ) ≤ (S₂.card : ℝ))
    (h3 : c₃ * (Fintype.card V : ℝ) ≤ b - a) :
    ((4 * c₁ * c₂ * c₃ ^ 2) / (d : ℝ)) * (Fintype.card V : ℝ) ^ 2 ≤
      finiteConditionNumber (G.lapMatrix ℝ) := by
  have hnt : Nontrivial V := ⟨⟨u₀, v₀, G.ne_of_adj hadj⟩⟩
  have hM : 2 ≤ G.maxLapEigenvalue := two_le_maxLapEigenvalue_of_adj G hadj
  have ha_pos : 0 < G.algebraicConnectivity :=
    (@algebraicConnectivity_pos_iff_connected _ _ hnt G).mpr hconn
  let N : ℝ := Fintype.card V
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u₀, Finset.mem_univ _⟩)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hden_ge : 2 * c₁ * c₂ * c₃ ^ 2 * N ^ 4 ≤
      2 * (S₁.card : ℝ) * (S₂.card : ℝ) * (b - a) ^ 2 := by
    have hsq : (c₃ * N) ^ 2 ≤ (b - a) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have hmul : 2 * (c₁ * N) * (c₂ * N) * (c₃ * N) ^ 2 ≤
        2 * (S₁.card : ℝ) * (S₂.card : ℝ) * (b - a) ^ 2 := by
      gcongr
    linarith [hmul, show 2 * (c₁ * N) * (c₂ * N) * (c₃ * N) ^ 2 =
      2 * c₁ * c₂ * c₃ ^ 2 * N ^ 4 by ring]
  have hac_le : G.algebraicConnectivity ≤
      (d : ℝ) * N ^ 2 / (2 * (S₁.card : ℝ) * (S₂.card : ℝ) * (b - a) ^ 2) :=
    algebraicConnectivity_le_of_lipschitz G hf hd hab hS₁ hS₂ hf₁ hf₂
  have hac_bd : G.algebraicConnectivity ≤ (d : ℝ) / (2 * c₁ * c₂ * c₃ ^ 2 * N ^ 2) := by
    have hsub := hac_le.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
    refine hsub.trans_eq ?_
    have hNne : N ≠ 0 := hN_pos.ne'
    field_simp [hNne, hc₁.ne', hc₂.ne', hc₃.ne']
  rw [@finiteConditionNumber_lapMatrix_of_connected _ _ _ hnt G _ hconn]
  refine (div_le_div₀ (by positivity) hM ha_pos hac_bd).trans_eq' ?_
  have hNne : N ≠ 0 := hN_pos.ne'
  field_simp [hNne, hc₁.ne', hc₂.ne', hc₃.ne', hd_pos.ne']
  ring

end UniversalSpectralBounds

end Papers.arxiv_2509_00913

end
