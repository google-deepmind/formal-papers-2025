module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.NonseparableLemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Regular Pentagon Support Helpers and Center Chamber (Section 3.1)

Planar simplex and separation helpers, regular-pentagon vertex geometry, triangle enumeration
(Example 3.3), and the central pentagon cell `D`
from Figure 3.1 top-left of Feliu, Ferrer, and Telek
(`arXiv:2512.07373v3`, `main.tex:898-950, 1259-1267`), proved
under standard Lean axioms. Remaining Figure 3.1 panels live in
`Papers.arxiv_2512_07373.PentagonExamples` and `Papers.arxiv_2512_07373.PentagonSubfigures`.

## Main declarations

- **Example 3.3 & Figure 3.1 top-left**: `pentagonVertex`, `pentagonPosSupport`,
  `supportDim_pentagonPosSupport`, `card_dSimplices_pentagonPosSupport`, `pentagonCenterCell`,
  `pentagonCenterCell_mem_topRegularCells`, and `isNonseparable_pentagon_origin`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`).

- Figure 3.1 top-left (`main.tex:898-950`) & Example 3.3 (`main.tex:1259-1267`): `pentagonVertex`,
  `pentagonPosSupport`,
  `card_dSimplices_pentagonPosSupport`, `pentagonCenterCell`,
  `pentagonCenterCell_mem_topRegularCells`, `isNonseparable_pentagon_origin`.
-/

public section

open Set Filter Topology
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Planar simplex and hyperplane helpers -/

section SimplexHelpers

lemma interior_eq_intrinsicInterior_local {n : ℕ} {P : Set (Fin n → ℝ)} (hPne : P.Nonempty)
    (hdim : Convex.affineDim P = n) : interior P = intrinsicInterior ℝ P := by
  ext x
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  have htop : affineSpan ℝ P = ⊤ := by
    obtain ⟨y, hy⟩ := hPne
    refine AffineSubspace.ext_of_direction_eq ?_ ⟨y, subset_affineSpan ℝ P hy, trivial⟩
    rw [direction_affineSpan, AffineSubspace.direction_top]
    exact Submodule.eq_top_of_finrank_eq
      (by rw [← Convex.affineDim_def, Module.finrank_fin_fun]; exact hdim)
  rw [htop, mem_interior_iff_mem_nhds]
  exact ⟨fun hx ↦ ⟨trivial, Filter.Eventually.mono hx fun _ hy _ ↦ hy⟩,
    fun ⟨_, hev⟩ ↦ Filter.Eventually.mono hev fun _ hy ↦ hy trivial⟩

lemma sum_coe_triple {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : ↥({a, b, c} : Finset α) → M) :
    ∑ x : ↥({a, b, c} : Finset α), f x =
      f ⟨a, by simp⟩ + f ⟨b, by simp⟩ + f ⟨c, by simp⟩ := by
  let g : α → M := fun y ↦ if hy : y ∈ ({a, b, c} : Finset α) then f ⟨y, hy⟩ else 0
  have heq : ∑ x : ↥({a, b, c} : Finset α), f x = ∑ y ∈ ({a, b, c} : Finset α), g y := by
    rw [← Finset.sum_coe_sort ({a, b, c} : Finset α)]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [g, x.2, ↓reduceDIte]
  rw [heq, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  simp only [g, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceDIte]
  abel

/-- Oriented 2D cross product `(b - a) × (p - a)` in `ℝ²`. -/
noncomputable def cross2 (a b p : Fin 2 → ℝ) : ℝ :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

lemma cross2_def (a b p : Fin 2 → ℝ) :
    cross2 a b p = (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0) := by rfl

lemma cross2_self (a p : Fin 2 → ℝ) : cross2 a a p = 0 := by
  simp [cross2_def]

lemma cross2_sum (a b c p : Fin 2 → ℝ) :
    cross2 b c p + cross2 c a p + cross2 a b p = cross2 a b c := by
  dsimp [cross2]; ring

lemma cross2_barycentric_lincomb {a b c p : Fin 2 → ℝ} (hc : cross2 a b c ≠ 0) :
    let D := -cross2 a b c
    (-cross2 b c p / D) • a + (-cross2 c a p / D) • b + (-cross2 a b p / D) • c = p := by
  intro D
  have hD : D ≠ 0 := neg_ne_zero.mpr hc
  ext i
  have hi : i = 0 ∨ i = 1 := by revert i; decide
  rcases hi with rfl | rfl <;>
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hD]
      dsimp only [cross2, D]; ring

lemma affineIndependent_triple_of_cross2_ne_zero {a b c : Fin 2 → ℝ}
    (h : cross2 a b c ≠ 0) :
    AffineIndependent ℝ (Subtype.val : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → (Fin 2 → ℝ)) := by
  have hab : a ≠ b := fun heq ↦ h (by subst heq; dsimp [cross2]; ring)
  have hac : a ≠ c := fun heq ↦ h (by subst heq; dsimp [cross2]; ring)
  have hbc : b ≠ c := fun heq ↦ h (by subst heq; dsimp [cross2]; ring)
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_comb x
  rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_comb
  rw [sum_coe_triple hab hac hbc] at hw_sum hw_comb
  have h0 : w ⟨b, by simp⟩ * (b 0 - a 0) + w ⟨c, by simp⟩ * (c 0 - a 0) = 0 := by
    have := congrFun hw_comb 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this - a 0 * hw_sum
  have h1 : w ⟨b, by simp⟩ * (b 1 - a 1) + w ⟨c, by simp⟩ * (c 1 - a 1) = 0 := by
    have := congrFun hw_comb 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this - a 1 * hw_sum
  have hb0 : w ⟨b, by simp⟩ * cross2 a b c = 0 := by
    dsimp [cross2]; linear_combination (c 1 - a 1) * h0 - (c 0 - a 0) * h1
  have hc0 : w ⟨c, by simp⟩ * cross2 a b c = 0 := by
    dsimp [cross2]; linear_combination (b 0 - a 0) * h1 - (b 1 - a 1) * h0
  have hwb : w ⟨b, by simp⟩ = 0 := (mul_eq_zero.mp hb0).resolve_right h
  have hwc : w ⟨c, by simp⟩ = 0 := (mul_eq_zero.mp hc0).resolve_right h
  have hwa : w ⟨a, by simp⟩ = 0 := by linarith
  rcases x with ⟨y, hy⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> assumption

lemma cross2_le_convex {a b : Fin 2 → ℝ} :
    Convex ℝ {x : Fin 2 → ℝ | cross2 a b x ≤ 0} := fun x hx y hy u v hu hv huv ↦ by
  simp only [Set.mem_ofPred_eq, cross2_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have hlin : (b 0 - a 0) * (u * x 1 + v * y 1 - a 1) -
      (b 1 - a 1) * (u * x 0 + v * y 0 - a 0) =
      u * ((b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)) +
        v * ((b 0 - a 0) * (y 1 - a 1) - (b 1 - a 1) * (y 0 - a 0)) := by
    linear_combination -((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1) * huv
  rw [hlin]; nlinarith

lemma cross2_ge_convex {a b : Fin 2 → ℝ} :
    Convex ℝ {x : Fin 2 → ℝ | 0 ≤ cross2 a b x} := by
  have h : {x : Fin 2 → ℝ | 0 ≤ cross2 a b x} = {x : Fin 2 → ℝ | cross2 b a x ≤ 0} := by
    ext x; simp only [Set.mem_ofPred_eq, cross2_def]; constructor <;> intro <;> linarith
  rw [h]; exact cross2_le_convex

lemma mem_supportHull_triple_iff_of_cross2_neg {a b c p : Fin 2 → ℝ}
    (h : cross2 a b c < 0) :
    p ∈ supportHull {a, b, c} ↔ cross2 a b p ≤ 0 ∧ cross2 b c p ≤ 0 ∧ cross2 c a p ≤ 0 := by
  have hab : a ≠ b := fun heq ↦ h.ne (by subst heq; dsimp [cross2]; ring)
  have hac : a ≠ c := fun heq ↦ h.ne (by subst heq; dsimp [cross2]; ring)
  have hbc : b ≠ c := fun heq ↦ h.ne (by subst heq; dsimp [cross2]; ring)
  have hD : 0 < -cross2 a b c := neg_pos.mpr h
  refine ⟨fun hp ↦ ?_, fun ⟨habp, hbcp, hcap⟩ ↦ ?_⟩
  · rw [supportHull_def] at hp
    refine ⟨?_, ?_, ?_⟩
    · exact convexHull_min (fun x hx ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · dsimp [cross2]; ring_nf; exact le_rfl
        · dsimp [cross2]; ring_nf; exact le_rfl
        · exact h.le) cross2_le_convex hp
    · exact convexHull_min (fun x hx ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · rw [show cross2 b c x = cross2 x b c by dsimp [cross2]; ring]; exact h.le
        · dsimp [cross2]; ring_nf; exact le_rfl
        · dsimp [cross2]; ring_nf; exact le_rfl) cross2_le_convex hp
    · exact convexHull_min (fun x hx ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · dsimp [cross2]; ring_nf; exact le_rfl
        · rw [show cross2 c a x = cross2 a x c by dsimp [cross2]; ring]; exact h.le
        · dsimp [cross2]; ring_nf; exact le_rfl) cross2_le_convex hp
  · let D := -cross2 a b c
    let w : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → ℝ := fun v ↦
      if v.1 = a then -cross2 b c p / D
      else if v.1 = b then -cross2 c a p / D
      else -cross2 a b p / D
    have hw_nn : ∀ v : ↥({a, b, c} : Finset (Fin 2 → ℝ)), 0 ≤ w v := fun v ↦ by
      dsimp [w]; split_ifs
      · exact div_nonneg (neg_nonneg.mpr hbcp) hD.le
      · exact div_nonneg (neg_nonneg.mpr hcap) hD.le
      · exact div_nonneg (neg_nonneg.mpr habp) hD.le
    have hw_sum : ∑ v : ↥({a, b, c} : Finset (Fin 2 → ℝ)), w v = 1 := by
      rw [sum_coe_triple hab hac hbc]
      simp only [w, ↓reduceIte, hab.symm, hac.symm, hbc.symm]
      dsimp [D]
      rw [← add_div, ← add_div, ← neg_add, ← neg_add, cross2_sum, neg_div_neg_eq, div_self h.ne]
    have hw_comb : Finset.univ.affineCombination ℝ
        (Subtype.val : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → (Fin 2 → ℝ)) w = p := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum,
        sum_coe_triple hab hac hbc]
      simp only [w, ↓reduceIte, hab.symm, hac.symm, hbc.symm]
      exact cross2_barycentric_lincomb h.ne
    rw [supportHull_def, ← hw_comb, ← show Set.range
      (Subtype.val : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → (Fin 2 → ℝ)) =
      (({a, b, c} : Finset (Fin 2 → ℝ)) : Set _) from Subtype.range_coe]
    exact affineCombination_mem_convexHull (fun v _ ↦ hw_nn v) hw_sum

lemma mem_interior_supportHull_triple_of_cross2_neg {a b c p : Fin 2 → ℝ}
    (h : cross2 a b c < 0)
    (habp : cross2 a b p < 0) (hbcp : cross2 b c p < 0) (hcap : cross2 c a p < 0) :
    p ∈ interior (supportHull {a, b, c}) := by
  have hab : a ≠ b := fun heq ↦ h.ne (by subst heq; dsimp [cross2]; ring)
  have hac : a ≠ c := fun heq ↦ h.ne (by subst heq; dsimp [cross2]; ring)
  have hbc : b ≠ c := fun heq ↦ h.ne (by subst heq; dsimp [cross2]; ring)
  have haff : AffineIndependent ℝ
      (Subtype.val : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → (Fin 2 → ℝ)) :=
    affineIndependent_triple_of_cross2_ne_zero h.ne
  have hcard : ({a, b, c} : Finset (Fin 2 → ℝ)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hdim : Convex.affineDim (supportHull ({a, b, c} : Finset (Fin 2 → ℝ))) = 2 := by
    rw [← supportDim_def, supportDim_eq_affineDim_coe, Convex.affineDim_def,
      ← show Set.range (Subtype.val : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → (Fin 2 → ℝ)) =
        (({a, b, c} : Finset (Fin 2 → ℝ)) : Set _) from Subtype.range_coe]
    exact AffineIndependent.finrank_vectorSpan haff (n := 2) (by simp [hcard])
  rw [interior_eq_intrinsicInterior_local ⟨a, subset_supportHull _ (by simp)⟩ hdim, supportHull_def,
    ← show Set.range (Subtype.val : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → (Fin 2 → ℝ)) =
      (({a, b, c} : Finset (Fin 2 → ℝ)) : Set _) from Subtype.range_coe,
    AffineIndependent.mem_intrinsicInterior_convexHull_iff haff]
  let D := -cross2 a b c
  have hD : 0 < D := neg_pos.mpr h
  let w : ↥({a, b, c} : Finset (Fin 2 → ℝ)) → ℝ := fun v ↦
    if v.1 = a then -cross2 b c p / D
    else if v.1 = b then -cross2 c a p / D
    else -cross2 a b p / D
  have hw_pos : ∀ v : ↥({a, b, c} : Finset (Fin 2 → ℝ)), 0 < w v := fun v ↦ by
    dsimp [w]; split_ifs
    · exact div_pos (neg_pos.mpr hbcp) hD
    · exact div_pos (neg_pos.mpr hcap) hD
    · exact div_pos (neg_pos.mpr habp) hD
  have hw_sum : ∑ v : ↥({a, b, c} : Finset (Fin 2 → ℝ)), w v = 1 := by
    rw [sum_coe_triple hab hac hbc]
    simp only [w, ↓reduceIte, hab.symm, hac.symm, hbc.symm]
    dsimp [D]
    rw [← add_div, ← add_div, ← neg_add, ← neg_add, cross2_sum, neg_div_neg_eq, div_self h.ne]
  refine ⟨w, hw_pos, hw_sum, ?_⟩
  rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum,
    sum_coe_triple hab hac hbc]
  simp only [w, ↓reduceIte, hab.symm, hac.symm, hbc.symm]
  exact cross2_barycentric_lincomb h.ne

lemma sep_of_cross2_sign {a b : Fin 2 → ℝ} (hab : a ≠ b) {D Δ : Set (Fin 2 → ℝ)}
    (hD : ∀ x ∈ D, cross2 a b x ≤ 0) (hΔ : ∀ y ∈ Δ, 0 ≤ cross2 a b y) :
    ∃ (v : Fin 2 → ℝ) (α : ℝ), v ≠ 0 ∧
      (∀ x ∈ D, ∑ i : Fin 2, x i * v i ≤ α) ∧ (∀ y ∈ Δ, α ≤ ∑ i : Fin 2, y i * v i) := by
  let v : Fin 2 → ℝ := ![-(b 1 - a 1), b 0 - a 0]
  let α : ℝ := b 0 * a 1 - a 0 * b 1
  have hv : v ≠ 0 := fun hv0 ↦ hab (funext fun i ↦ by
    have h0 := congrFun hv0 0; have h1 := congrFun hv0 1
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    have hi : i = 0 ∨ i = 1 := by revert i; decide
    rcases hi with rfl | rfl <;> linarith)
  have heq (x : Fin 2 → ℝ) : cross2 a b x = (∑ i : Fin 2, x i * v i) - α := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, v, α, cross2_def]; ring
  exact ⟨v, α, hv, fun x hx ↦ by linarith [heq x, hD x hx],
    fun y hy ↦ by linarith [heq y, hΔ y hy]⟩

lemma sep_of_cross2_sign_opp {a b : Fin 2 → ℝ} (hab : a ≠ b) {D Δ : Set (Fin 2 → ℝ)}
    (hD : ∀ x ∈ D, 0 ≤ cross2 a b x) (hΔ : ∀ y ∈ Δ, cross2 a b y ≤ 0) :
    ∃ (v : Fin 2 → ℝ) (α : ℝ), v ≠ 0 ∧
      (∀ x ∈ D, ∑ i : Fin 2, x i * v i ≤ α) ∧ (∀ y ∈ Δ, α ≤ ∑ i : Fin 2, y i * v i) := by
  obtain ⟨v, α, hv, hΔ', hD'⟩ := sep_of_cross2_sign hab hΔ hD
  exact ⟨-v, -α, neg_ne_zero.mpr hv,
    fun x hx ↦ by simpa [Finset.sum_neg_distrib] using neg_le_neg (hD' x hx),
    fun y hy ↦ by simpa [Finset.sum_neg_distrib] using neg_le_neg (hΔ' y hy)⟩

lemma dot_lt_of_mem_interior_le {n : ℕ} {S : Set (Fin n → ℝ)} {v : Fin n → ℝ}
    {α : ℝ} (hv : v ≠ 0) (hS : ∀ x ∈ S, ∑ i, x i * v i ≤ α)
    {y : Fin n → ℝ} (hy : y ∈ interior S) : ∑ i, y i * v i < α := by
  refine lt_of_le_of_ne (hS y (interior_subset hy)) fun heq ↦ ?_
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy)
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let z : Fin n → ℝ := y + ((r / 2) / ‖v‖) • v
  have hz_mem : z ∈ S := interior_subset <| hr <| by
    rw [Metric.mem_ball, dist_eq_norm, show z - y = ((r / 2) / ‖v‖) • v by simp [z],
      norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (half_pos hr0) hnorm),
      div_mul_cancel₀ _ hnorm.ne']
    linarith
  have hz_le := hS z hz_mem
  have hv_sq : 0 < ∑ i : Fin n, v i * v i := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have h0 : v i₀ ≠ 0 := by simpa using hi₀
    exact lt_of_lt_of_le (mul_self_pos.mpr h0)
      (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀))
  have hsum : ∑ i : Fin n, z i * v i =
      (∑ i : Fin n, y i * v i) + ((r / 2) / ‖v‖) * ∑ i : Fin n, v i * v i := by
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hsum, heq] at hz_le
  have hpos : 0 < ((r / 2) / ‖v‖) * ∑ i : Fin n, v i * v i :=
    mul_pos (div_pos (half_pos hr0) hnorm) hv_sq
  linarith

lemma cross2_lt_of_mem_interior_le {a b : Fin 2 → ℝ} (hab : a ≠ b)
    {S : Set (Fin 2 → ℝ)} (hS : ∀ x ∈ S, cross2 a b x ≤ 0)
    {y : Fin 2 → ℝ} (hy : y ∈ interior S) : cross2 a b y < 0 := by
  let v : Fin 2 → ℝ := ![-(b 1 - a 1), b 0 - a 0]
  let α : ℝ := b 0 * a 1 - a 0 * b 1
  have hv : v ≠ 0 := fun hv0 ↦ hab (funext fun i ↦ by
    have h0 := congrFun hv0 0; have h1 := congrFun hv0 1
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    have hi : i = 0 ∨ i = 1 := by revert i; decide
    rcases hi with rfl | rfl <;> linarith)
  have heq (x : Fin 2 → ℝ) : cross2 a b x = (∑ i : Fin 2, x i * v i) - α := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, v, α, cross2_def]; ring
  have hS' : ∀ x ∈ S, ∑ i : Fin 2, x i * v i ≤ α := fun x hx ↦ by linarith [heq x, hS x hx]
  linarith [heq y, dot_lt_of_mem_interior_le hv hS' hy]

end SimplexHelpers

/-! ### 2. Regular pentagon vertices, triangles, and center cell (Example 3.3, Figure 3.1) -/

section PentagonExampleBase

/-- Clockwise regular-pentagon vertices on the unit circle (`i = 0` at `(0, 1)`), corresponding
to 1-based labels `1, 2, 3, 4, 5` in Example 3.3 (`main.tex:1260`). -/
noncomputable def pentagonVertex (i : Fin 5) : Fin 2 → ℝ :=
  ![Real.cos (Real.pi / 2 - 2 * Real.pi * (i : ℝ) / 5),
    Real.sin (Real.pi / 2 - 2 * Real.pi * (i : ℝ) / 5)]

theorem pentagonVertex_def (i : Fin 5) : pentagonVertex i =
    ![Real.cos (Real.pi / 2 - 2 * Real.pi * (i : ℝ) / 5),
      Real.sin (Real.pi / 2 - 2 * Real.pi * (i : ℝ) / 5)] := by rfl

lemma pentagonVertex_norm_sq (i : Fin 5) :
    pentagonVertex i 0 ^ 2 + pentagonVertex i 1 ^ 2 = 1 := by
  simp only [pentagonVertex_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Real.cos_sq_add_sin_sq _

lemma sqrt5_bounds : (2236 / 1000 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

lemma sin_pi_div_five_sq :
    Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
  have hcos := Real.cos_pi_div_five
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [hcos] at h1
  nlinarith

private lemma sin_pi_div_five_pos : 0 < Real.sin (Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

lemma sin_pi_div_five_bounds :
    (587 / 1000 : ℝ) < Real.sin (Real.pi / 5) ∧ Real.sin (Real.pi / 5) < 588 / 1000 := by
  have hs := sin_pi_div_five_sq
  have hpos := sin_pi_div_five_pos
  obtain ⟨hl, hu⟩ := sqrt5_bounds
  constructor <;> nlinarith

lemma pentagonVertex_zero : pentagonVertex 0 = ![0, 1] := by
  simp [pentagonVertex_def]

lemma pentagonVertex_one : pentagonVertex 1 =
    ![2 * Real.sin (Real.pi / 5) * ((1 + Real.sqrt 5) / 4), (Real.sqrt 5 - 1) / 4] := by
  have h1 : Real.pi / 2 - 2 * Real.pi * ((1 : Fin 5) : ℝ) / 5 =
      Real.pi / 2 - 2 * (Real.pi / 5) := by norm_num; ring
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [pentagonVertex_def, h1, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.sin_two_mul, Real.cos_two_mul, Real.cos_pi_div_five]
  ext i
  have hi : i = 0 ∨ i = 1 := by revert i; decide
  rcases hi with rfl | rfl
  · simp only [Fin.isValue, Matrix.cons_val_zero]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring_nf; rw [hsq5]; ring

lemma pentagonVertex_two : pentagonVertex 2 =
    ![Real.sin (Real.pi / 5), -((1 + Real.sqrt 5) / 4)] := by
  have h2 : Real.pi / 2 - 2 * Real.pi * ((2 : Fin 5) : ℝ) / 5 =
      -(Real.pi / 2 - Real.pi / 5) := by norm_num; ring
  simp only [pentagonVertex_def, h2, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub, Real.cos_pi_div_five]

lemma pentagonVertex_three : pentagonVertex 3 =
    ![-Real.sin (Real.pi / 5), -((1 + Real.sqrt 5) / 4)] := by
  have h3 : Real.pi / 2 - 2 * Real.pi * ((3 : Fin 5) : ℝ) / 5 =
      -(Real.pi / 2 + Real.pi / 5) := by norm_num; ring
  simp only [pentagonVertex_def, h3, Real.cos_neg, Real.sin_neg, Real.cos_add, Real.sin_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_five]
  ext i
  have hi : i = 0 ∨ i = 1 := by revert i; decide
  rcases hi with rfl | rfl <;> simp

lemma pentagonVertex_four : pentagonVertex 4 =
    ![-(2 * Real.sin (Real.pi / 5) * ((1 + Real.sqrt 5) / 4)), (Real.sqrt 5 - 1) / 4] := by
  have h4 : Real.pi / 2 - 2 * Real.pi * ((4 : Fin 5) : ℝ) / 5 =
      (Real.pi / 2 + 2 * (Real.pi / 5)) - 2 * Real.pi := by norm_num; ring
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [pentagonVertex_def, h4, Real.cos_sub_two_pi, Real.sin_sub_two_pi,
    Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sin_two_mul, Real.cos_two_mul, Real.cos_pi_div_five]
  ext i
  have hi : i = 0 ∨ i = 1 := by revert i; decide
  rcases hi with rfl | rfl
  · simp only [Fin.isValue, Matrix.cons_val_zero]; ring
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring_nf; rw [hsq5]; ring

lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

lemma fin5_lt3_cases {i j k : Fin 5} (hij : i < j) (hjk : j < k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨ (i = 0 ∧ j = 1 ∧ k = 4) ∨
    (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 0 ∧ j = 2 ∧ k = 4) ∨ (i = 0 ∧ j = 3 ∧ k = 4) ∨
    (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 4) ∨ (i = 1 ∧ j = 3 ∧ k = 4) ∨
    (i = 2 ∧ j = 3 ∧ k = 4) := by
  revert i j k hij hjk; decide

lemma pentagonVertex_injective : Function.Injective pentagonVertex := by
  intro i j hij
  obtain ⟨hl, hu⟩ := sqrt5_bounds
  obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have h0 := congrFun hij 0; have h1 := congrFun hij 1
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
      pentagonVertex_three, pentagonVertex_four, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1 <;>
    first | rfl | nlinarith

/-- Positive vertex set $\mathcal{A}_+ = \{v_0, v_1, v_2, v_3, v_4\}$ of the regular pentagon. -/
noncomputable def pentagonPosSupport : Finset (Fin 2 → ℝ) := Finset.univ.image pentagonVertex

theorem pentagonPosSupport_def :
    pentagonPosSupport = Finset.univ.image pentagonVertex := by rfl

lemma mem_pentagonPosSupport_iff {a : Fin 2 → ℝ} :
    a ∈ pentagonPosSupport ↔ ∃ i : Fin 5, pentagonVertex i = a := by
  simp [pentagonPosSupport_def]

lemma cross2_pentagonVertex_neg {i j k : Fin 5} (hij : i < j) (hjk : j < k) :
    cross2 (pentagonVertex i) (pentagonVertex j) (pentagonVertex k) < 0 := by
  obtain ⟨hl, hu⟩ := sqrt5_bounds
  obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hssq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := sin_pi_div_five_sq
  rcases fin5_lt3_cases hij hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one,
        pentagonVertex_two, pentagonVertex_three, pentagonVertex_four, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith

private lemma cross2_pentagonVertex_perm_neg {i j k : Fin 5} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    cross2 (pentagonVertex i) (pentagonVertex j) (pentagonVertex k) ≠ 0 := by
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjk with h2 | h2
  · exact (cross2_pentagonVertex_neg h1 h2).ne
  · rcases lt_or_gt_of_ne hik with h3 | h3
    · have := cross2_pentagonVertex_neg h3 h2
      intro heq; apply this.ne; dsimp [cross2] at heq ⊢; linear_combination -heq
    · have := cross2_pentagonVertex_neg h3 h1
      intro heq; apply this.ne; dsimp [cross2] at heq ⊢; linear_combination heq
  · rcases lt_or_gt_of_ne hik with h3 | h3
    · have := cross2_pentagonVertex_neg h1 h3
      intro heq; apply this.ne; dsimp [cross2] at heq ⊢; linear_combination -heq
    · have := cross2_pentagonVertex_neg h2 h3
      intro heq; apply this.ne; dsimp [cross2] at heq ⊢; linear_combination heq
  · have := cross2_pentagonVertex_neg h2 h1
    intro heq; apply this.ne; dsimp [cross2] at heq ⊢; linear_combination -heq

/-- Triangle spanned by three pentagon vertices `{pentagonVertex i, pentagonVertex j,
pentagonVertex k}`. -/
noncomputable def pentagonTri (i j k : Fin 5) : Set (Fin 2 → ℝ) :=
  supportHull {pentagonVertex i, pentagonVertex j, pentagonVertex k}

theorem pentagonTri_def (i j k : Fin 5) :
    pentagonTri i j k = supportHull {pentagonVertex i, pentagonVertex j, pentagonVertex k} := by rfl

lemma pentagonTri_subset_posSupport (i j k : Fin 5) :
    pentagonTri i j k ⊆ supportHull pentagonPosSupport := by
  rw [pentagonTri_def, supportHull_def, supportHull_def]
  exact convexHull_mono (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;>
      exact Finset.mem_coe.mpr (mem_pentagonPosSupport_iff.mpr ⟨_, rfl⟩))

lemma pentagonTri_perm_240 : pentagonTri 2 4 0 = pentagonTri 0 2 4 := by
  simp only [pentagonTri_def, supportHull_def]; congr 2; ext x; simp; tauto

lemma pentagonTri_perm_301 : pentagonTri 3 0 1 = pentagonTri 0 1 3 := by
  simp only [pentagonTri_def, supportHull_def]; congr 2; ext x; simp; tauto

lemma pentagonTri_perm_412 : pentagonTri 4 1 2 = pentagonTri 1 2 4 := by
  simp only [pentagonTri_def, supportHull_def]; congr 2; ext x; simp; tauto

lemma pentagonTri_affineIndependent {i j k : Fin 5} (hij : i < j) (hjk : j < k) :
    AffineIndependent ℝ (Subtype.val : ↥({pentagonVertex i, pentagonVertex j,
      pentagonVertex k} : Finset (Fin 2 → ℝ)) → (Fin 2 → ℝ)) :=
  affineIndependent_triple_of_cross2_ne_zero (cross2_pentagonVertex_neg hij hjk).ne

/-- Dimension of the regular pentagon convex hull equals `2`, under standard Lean axioms. -/
theorem supportDim_pentagonPosSupport : supportDim pentagonPosSupport = 2 := by
  refine le_antisymm (supportDim_le 2 pentagonPosSupport) ?_
  have hsub : ({pentagonVertex 0, pentagonVertex 2, pentagonVertex 3} : Finset (Fin 2 → ℝ)) ⊆
      pentagonPosSupport := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_pentagonPosSupport_iff.mpr ⟨0, rfl⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_pentagonPosSupport_iff.mpr ⟨2, rfl⟩
      · rw [Finset.mem_singleton.mp hx]; exact mem_pentagonPosSupport_iff.mpr ⟨3, rfl⟩
  have haff := pentagonTri_affineIndependent
    (by decide : (0 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3)
  have hcard : ({pentagonVertex 0, pentagonVertex 2, pentagonVertex 3} :
      Finset (Fin 2 → ℝ)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
        simp [pentagonVertex_injective.ne (by decide : (0 : Fin 5) ≠ 2),
          pentagonVertex_injective.ne (by decide : (0 : Fin 5) ≠ 3)]),
      Finset.card_insert_of_notMem (by
        simp [pentagonVertex_injective.ne (by decide : (2 : Fin 5) ≠ 3)]),
      Finset.card_singleton]
  have hdim := affineDim_supportHull_of_affineIndependent haff hcard
  rw [supportDim_def]
  calc 2 = Convex.affineDim (supportHull {pentagonVertex 0, pentagonVertex 2, pentagonVertex 3}) :=
        hdim.symm
    _ ≤ Convex.affineDim (supportHull pentagonPosSupport) :=
        Convex.affineDim_mono (by rw [supportHull_def, supportHull_def]; exact convexHull_mono hsub)

lemma pentagonTri_mem_dSimplices {i j k : Fin 5} (hij : i < j) (hjk : j < k) :
    pentagonTri i j k ∈ dSimplices pentagonPosSupport := by
  rw [pentagonTri_def, mem_dSimplices_iff]
  refine ⟨{pentagonVertex i, pentagonVertex j, pentagonVertex k}, ?_,
    pentagonTri_affineIndependent hij hjk, ?_, rfl⟩
  · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_pentagonPosSupport_iff.mpr ⟨i, rfl⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_pentagonPosSupport_iff.mpr ⟨j, rfl⟩
      · rw [Finset.mem_singleton.mp hx]; exact mem_pentagonPosSupport_iff.mpr ⟨k, rfl⟩
  · rw [supportDim_pentagonPosSupport,
      Finset.card_insert_of_notMem (by
        simp [pentagonVertex_injective.ne hij.ne, pentagonVertex_injective.ne (hij.trans hjk).ne]),
      Finset.card_insert_of_notMem (by simp [pentagonVertex_injective.ne hjk.ne]),
      Finset.card_singleton]

/-- All 10 index triples `{i, j, k} ⊆ Fin 5` defining triangles of the regular pentagon. -/
def pentagonIndexTriples : Finset (Finset (Fin 5)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
   {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}}

lemma fin5_card_three_mem {T : Finset (Fin 5)} (h : T.card = 3) :
    T ∈ pentagonIndexTriples := by
  revert T h; decide

lemma mem_pentagonIndexTriples_iff {T : Finset (Fin 5)} :
    T ∈ pentagonIndexTriples → ∃ i j k : Fin 5, i < j ∧ j < k ∧ T = {i, j, k} := by
  revert T; decide

lemma dSimplices_pentagonPosSupport_eq :
    dSimplices pentagonPosSupport =
      pentagonIndexTriples.image (fun T ↦ supportHull (T.image pentagonVertex)) := by
  ext Δ; rw [mem_dSimplices_iff, Finset.mem_image]
  constructor
  · rintro ⟨V, hVA, _, hVc, rfl⟩
    let T := Finset.univ.filter fun i : Fin 5 ↦ pentagonVertex i ∈ V
    have hVT : V = T.image pentagonVertex := by
      ext x; simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ by
          obtain ⟨i, hi⟩ := mem_pentagonPosSupport_iff.mp (hVA hx)
          exact ⟨i, hi ▸ hx, hi⟩,
        fun ⟨i, hi, heq⟩ ↦ heq ▸ hi⟩
    have hTc : T.card = 3 := by
      rw [hVT, Finset.card_image_of_injective T pentagonVertex_injective] at hVc
      rw [supportDim_pentagonPosSupport] at hVc; exact hVc
    exact ⟨T, fin5_card_three_mem hTc, hVT ▸ rfl⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨i, j, k, hij, hjk, rfl⟩ := mem_pentagonIndexTriples_iff hT
    have himg : ({i, j, k} : Finset (Fin 5)).image pentagonVertex =
        {pentagonVertex i, pentagonVertex j, pentagonVertex k} := by
      simp [Finset.image_insert, Finset.image_singleton]
    rw [himg, ← pentagonTri_def]
    exact mem_dSimplices_iff.mp (pentagonTri_mem_dSimplices hij hjk)

/-- **Example 3.3 (`main.tex:1259-1264`)**: the regular
pentagon has `#Λ(A_+) = 10` full-dimensional simplices, under standard Lean axioms. -/
theorem card_dSimplices_pentagonPosSupport : (dSimplices pentagonPosSupport).card = 10 := by
  rw [dSimplices_pentagonPosSupport_eq, Finset.card_image_of_injOn]
  · decide
  · intro T₁ hT₁ T₂ hT₂ heq
    obtain ⟨i₁, j₁, k₁, hij₁, hjk₁, rfl⟩ := mem_pentagonIndexTriples_iff hT₁
    obtain ⟨i₂, j₂, k₂, hij₂, hjk₂, rfl⟩ := mem_pentagonIndexTriples_iff hT₂
    have himg (i j k : Fin 5) : ({i, j, k} : Finset (Fin 5)).image pentagonVertex =
        {pentagonVertex i, pentagonVertex j, pentagonVertex k} := by
      simp [Finset.image_insert, Finset.image_singleton]
    dsimp only at heq
    rw [himg, himg] at heq
    have hverts := congrArg polytopeVertices heq
    rw [polytopeVertices_supportHull_of_affineIndependent (pentagonTri_affineIndependent hij₁ hjk₁),
      polytopeVertices_supportHull_of_affineIndependent (pentagonTri_affineIndependent hij₂ hjk₂),
      Finset.coe_inj, ← himg, ← himg] at hverts
    exact Finset.image_injective pentagonVertex_injective hverts

/-- The 5 simplices `{1,3,4}, {2,4,5}, {3,5,1}, {4,1,2}, {5,2,3}` (0-based `{0,2,3}, {1,3,4},
{2,4,0}, {3,0,1}, {4,1,2}`) containing the central pentagon cell `D` (`main.tex:1262`). -/
noncomputable def pentagonCenterSimplices : Finset (Set (Fin 2 → ℝ)) :=
  {pentagonTri 0 2 3, pentagonTri 1 3 4, pentagonTri 2 4 0, pentagonTri 3 0 1, pentagonTri 4 1 2}
theorem pentagonCenterSimplices_def : pentagonCenterSimplices =
    {pentagonTri 0 2 3, pentagonTri 1 3 4, pentagonTri 2 4 0, pentagonTri 3 0 1,
      pentagonTri 4 1 2} := by rfl
/-- Central regular-pentagon chamber $D \in \mathcal{F}_2(\mathcal{A}_+)$ (`main.tex:950`). -/
noncomputable def pentagonCenterCell : Set (Fin 2 → ℝ) :=
  ⋂ Δ ∈ pentagonCenterSimplices, Δ
theorem pentagonCenterCell_def : pentagonCenterCell = ⋂ Δ ∈ pentagonCenterSimplices, Δ := by rfl

private lemma pentagonCenter_origin_in_interior :
    (![0, 0] : Fin 2 → ℝ) ∈ ⋂ Δ ∈ pentagonCenterSimplices, interior Δ := by
  obtain ⟨hl, hu⟩ := sqrt5_bounds
  obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hssq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := sin_pi_div_five_sq
  have htri (i j k : Fin 5) (hij : i < j) (hjk : j < k)
      (h1 : cross2 (pentagonVertex i) (pentagonVertex j) ![0, 0] < 0)
      (h2 : cross2 (pentagonVertex j) (pentagonVertex k) ![0, 0] < 0)
      (h3 : cross2 (pentagonVertex k) (pentagonVertex i) ![0, 0] < 0) :
      (![0, 0] : Fin 2 → ℝ) ∈ interior (pentagonTri i j k) :=
    mem_interior_supportHull_triple_of_cross2_neg (cross2_pentagonVertex_neg hij hjk) h1 h2 h3
  rw [mem_iInter₂]
  intro Δ hΔ
  simp only [pentagonCenterSimplices, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl
  · refine htri 0 2 3 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, pentagonVertex_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · refine htri 1 3 4 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_one, pentagonVertex_three, pentagonVertex_four,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · rw [pentagonTri_perm_240]
    refine htri 0 2 4 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, pentagonVertex_four,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · rw [pentagonTri_perm_301]
    refine htri 0 1 3 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · rw [pentagonTri_perm_412]
    refine htri 1 2 4 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_one, pentagonVertex_two, pentagonVertex_four,
          Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith

/-- **Example 3.3 (center cell)**:
`pentagonCenterCell ∈ topRegularCells pentagonPosSupport` and
`containingSimplices pentagonPosSupport pentagonCenterCell = pentagonCenterSimplices`,
under standard Lean axioms. -/
theorem pentagonCenterCell_mem_topRegularCells :
    pentagonCenterCell ∈ topRegularCells pentagonPosSupport ∧
      containingSimplices pentagonPosSupport pentagonCenterCell = pentagonCenterSimplices := by
  have hSsub : pentagonCenterSimplices ⊆ dSimplices pentagonPosSupport := by
    intro Δ hΔ
    simp only [pentagonCenterSimplices, Finset.mem_insert, Finset.mem_singleton] at hΔ
    rcases hΔ with rfl | rfl | rfl | rfl | rfl
    · exact pentagonTri_mem_dSimplices (by decide) (by decide)
    · exact pentagonTri_mem_dSimplices (by decide) (by decide)
    · rw [pentagonTri_perm_240]; exact pentagonTri_mem_dSimplices (by decide) (by decide)
    · rw [pentagonTri_perm_301]; exact pentagonTri_mem_dSimplices (by decide) (by decide)
    · rw [pentagonTri_perm_412]; exact pentagonTri_mem_dSimplices (by decide) (by decide)
  refine topRegularCell_of_simplex_set (by simp [pentagonCenterSimplices]) hSsub
    supportDim_pentagonPosSupport pentagonCenter_origin_in_interior fun Δ hΔ hnot ↦ ?_
  rw [dSimplices_pentagonPosSupport_eq, Finset.mem_image] at hΔ
  obtain ⟨T, hT, rfl⟩ := hΔ
  obtain ⟨i, j, k, hij, hjk, rfl⟩ := mem_pentagonIndexTriples_iff hT
  have himg : ({i, j, k} : Finset (Fin 5)).image pentagonVertex =
      {pentagonVertex i, pentagonVertex j, pentagonVertex k} := by
    simp [Finset.image_insert, Finset.image_singleton]
  rw [himg] at hnot ⊢
  obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hssq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := sin_pi_div_five_sq
  have hsep_chord (u w : Fin 5) (huw : u ≠ w) (Γ : Set (Fin 2 → ℝ))
      (hΓ : Γ ∈ pentagonCenterSimplices)
      (hΓc : ∀ x ∈ Γ, cross2 (pentagonVertex u) (pentagonVertex w) x ≤ 0)
      (hva : 0 ≤ cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex i))
      (hvb : 0 ≤ cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex j))
      (hvc : 0 ≤ cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex k)) :
      ∃ (v : Fin 2 → ℝ) (α : ℝ), v ≠ 0 ∧
        (∀ x ∈ pentagonCenterCell, ∑ l, x l * v l ≤ α) ∧
        (∀ y ∈ supportHull {pentagonVertex i, pentagonVertex j, pentagonVertex k},
          α ≤ ∑ l, y l * v l) := by
    refine sep_of_cross2_sign (pentagonVertex_injective.ne huw)
      (fun x hx ↦ hΓc x (mem_iInter₂.mp hx Γ hΓ)) fun y hy ↦ ?_
    rw [supportHull_def] at hy
    exact convexHull_min (fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption)
      cross2_ge_convex hy
  rcases fin5_lt3_cases hij hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine hsep_chord 0 2 (by decide) (pentagonTri 0 2 3)
      (by simp [pentagonCenterSimplices]) ?_ ?_ ?_ ?_
    · intro x hx
      exact ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide))).mp hx).1
    all_goals simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · exact absurd (by rw [pentagonCenterSimplices, pentagonTri_perm_301]; simp [pentagonTri_def])
      hnot
  · refine hsep_chord 4 1 (by decide) (pentagonTri 4 1 2)
      (by simp [pentagonCenterSimplices]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pentagonTri_perm_412, pentagonTri_def, mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (1 : Fin 5) < 2) (by decide))] at hx
      exact hx.2.2
    all_goals simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_four,
      Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · exact absurd (by simp [pentagonCenterSimplices, pentagonTri_def]) hnot
  · exact absurd (by rw [pentagonCenterSimplices, pentagonTri_perm_240]; simp [pentagonTri_def])
      hnot
  · refine hsep_chord 3 0 (by decide) (pentagonTri 3 0 1)
      (by simp [pentagonCenterSimplices]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pentagonTri_perm_301, pentagonTri_def, mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 1) (by decide))] at hx
      exact hx.2.2
    all_goals simp only [cross2_def, pentagonVertex_zero, pentagonVertex_three, pentagonVertex_four,
      Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · refine hsep_chord 1 3 (by decide) (pentagonTri 1 3 4)
      (by simp [pentagonCenterSimplices]) ?_ ?_ ?_ ?_
    · intro x hx
      exact ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (1 : Fin 5) < 3) (by decide))).mp hx).1
    all_goals simp only [cross2_def, pentagonVertex_one, pentagonVertex_two, pentagonVertex_three,
      Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · exact absurd (by rw [pentagonCenterSimplices, pentagonTri_perm_412]; simp [pentagonTri_def])
      hnot
  · exact absurd (by simp [pentagonCenterSimplices, pentagonTri_def]) hnot
  · refine hsep_chord 2 4 (by decide) (pentagonTri 2 4 0)
      (by simp [pentagonCenterSimplices]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pentagonTri_perm_240, pentagonTri_def, mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide))] at hx
      exact hx.2.1
    all_goals simp only [cross2_def, pentagonVertex_two, pentagonVertex_three, pentagonVertex_four,
      Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith

/-- The top-left pentagon `(pentagonPosSupport, {![0, 0]})` of Figure 3.1 (`main.tex:946`)
is nonseparable, under standard Lean axioms. -/
theorem isNonseparable_pentagon_origin :
    IsNonseparable pentagonPosSupport {![0, 0]} := by
  refine isNonseparable_iff.mpr ⟨Finset.disjoint_singleton_right.mpr fun h ↦ ?_, ?_,
    pentagonCenterCell, pentagonCenterCell_mem_topRegularCells.1, ?_⟩
  · obtain ⟨i, hi⟩ := mem_pentagonPosSupport_iff.mp h
    have hsq := pentagonVertex_norm_sq i
    rw [hi] at hsq; norm_num at hsq
  · intro b hb; rw [Finset.mem_coe, Finset.mem_singleton] at hb; subst hb
    exact pentagonTri_subset_posSupport 0 2 3
      (interior_subset (mem_iInter₂.mp pentagonCenter_origin_in_interior (pentagonTri 0 2 3)
        (by simp [pentagonCenterSimplices])))
  · intro b hb; rw [Finset.mem_coe, Finset.mem_singleton] at hb; subst hb
    exact mem_iInter₂.mpr fun Δ hΔ ↦ interior_subset (mem_iInter₂.mp
      pentagonCenter_origin_in_interior Δ hΔ)

end PentagonExampleBase

end Papers.arxiv_2512_07373
