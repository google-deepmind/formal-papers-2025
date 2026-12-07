module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.Defs
public import Papers.arxiv_2506_02982.RayleighAndProbRefutations
public import Papers.arxiv_2506_02982.LukasiewiczAndHermite
public import Papers.arxiv_2506_02982.UnboundedBridges
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# v3 Updates: Keller et al. Walk, Bernoulli Reflection, and Gamma Tail Limits

This module formalizes the v3 Section 1 updates and central-binomial/Gamma tail asymptotics of
Pierre Nicodème, *Bounded Discrete Bridges* (`arXiv:2506.02982v3`, `rhbridge.tex`), using only
standard Lean axioms:

1. The Keller et al. (2007) GSEA random walk `kellerWalk` (`def:gG`, `def:Kel`), its probability,
   zero-drift, and variance properties (`Var = G g`), i.i.d. partial-sum moments, and word-bridge
   return non-almost-sureness.
2. The probability Dyck walk `dyckProbWalk`, Désiré André reflection identity `dyck_bridge_ge_prob`,
   and central-binomial and Gamma tail asymptotics (`central_binomial_ratio_sqrt_tendsto`,
   `gamma_ratio_sqrt_tendsto` via Gautschi's inequality). Limit repairs and disproofs for
   `eq:limdesire`, `eq:getorder3He`, `eq:ucond`, and `rhbridge.tex:2590` live in
   `V3LimitRefutations.lean`.
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators
open Finset Filter

/-! ### Part 1: Keller et al. GSEA Walk (`def:gG`, `def:Kel`) -/

/-- The Keller et al. (2007) gene set enrichment analysis walk with upward jump `+G` of weight
`g / (G + g)` and downward jump `-g` of weight `G / (G + g)` (`def:gG`, `rhbridge.tex:183-187`). -/
def kellerWalk (g G : ℕ) (hg : 0 < g) (hG : 0 < G) : DirectedWalk where
  c := g
  d := G
  hc := hg
  hd := hG
  weight j :=
    if j = (G : ℤ) then (g : ℚ) / ((G : ℚ) + (g : ℚ))
    else if j = -(g : ℤ) then (G : ℚ) / ((G : ℚ) + (g : ℚ))
    else 0
  weight_nonneg j := by split_ifs <;> positivity
  weight_eq_zero_of_lt j hj := by
    have h1 : j ≠ (G : ℤ) := by omega
    have h2 : j ≠ -(g : ℤ) := by omega
    simp [h1, h2]
  weight_eq_zero_of_gt j hj := by
    have h1 : j ≠ (G : ℤ) := by omega
    have h2 : j ≠ -(g : ℤ) := by omega
    simp [h1, h2]
  weight_neg_c_pos := by
    have hne : -(g : ℤ) ≠ (G : ℤ) := by omega
    simp only [hne, ↓reduceIte]
    positivity
  weight_d_pos := by
    simp only [↓reduceIte]
    positivity

lemma kellerWalk_c (g G : ℕ) (hg : 0 < g) (hG : 0 < G) :
    (kellerWalk g G hg hG).c = g := by
  unfold kellerWalk; rfl

lemma kellerWalk_d (g G : ℕ) (hg : 0 < g) (hG : 0 < G) :
    (kellerWalk g G hg hG).d = G := by
  unfold kellerWalk; rfl

lemma kellerWalk_weight (g G : ℕ) (hg : 0 < g) (hG : 0 < G) (j : ℤ) :
    (kellerWalk g G hg hG).weight j =
      if j = (G : ℤ) then (g : ℚ) / ((G : ℚ) + (g : ℚ))
      else if j = -(g : ℤ) then (G : ℚ) / ((G : ℚ) + (g : ℚ))
      else 0 := by
  unfold kellerWalk; rfl

private lemma sum_kellerWalk_jumpRange {M : Type*} [AddCommMonoid M]
    (g G : ℕ) (hg : 0 < g) (hG : 0 < G) (f : ℤ → M)
    (hf0 : ∀ j, j ≠ (G : ℤ) → j ≠ -(g : ℤ) → f j = 0) :
    (∑ j ∈ (kellerWalk g G hg hG).jumpRange, f j) = f (G : ℤ) + f (-(g : ℤ)) := by
  set W := kellerWalk g G hg hG
  have hG_mem : (G : ℤ) ∈ W.jumpRange := by
    rw [W.mem_jumpRange_iff, kellerWalk_c, kellerWalk_d]; omega
  have hg_mem : -(g : ℤ) ∈ W.jumpRange.erase (G : ℤ) := by
    rw [Finset.mem_erase, W.mem_jumpRange_iff, kellerWalk_c, kellerWalk_d]; omega
  rw [← Finset.add_sum_erase _ f hG_mem, ← Finset.add_sum_erase _ f hg_mem]
  have hzero : ∑ j ∈ (W.jumpRange.erase (G : ℤ)).erase (-(g : ℤ)), f j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      simp only [Finset.mem_erase] at hj
      exact hf0 j hj.2.1 hj.1
  rw [hzero, add_zero]

/-- The Keller et al. walk is a probability walk (`P(1) = 1`). -/
theorem kellerWalk_isProbabilityWalk (g G : ℕ) (hg : 0 < g) (hG : 0 < G) :
    (kellerWalk g G hg hG).IsProbabilityWalk := by
  rw [(kellerWalk g G hg hG).isProbabilityWalk_iff]
  rw [sum_kellerWalk_jumpRange g G hg hG _ fun j h1 h2 => by
    rw [kellerWalk_weight]; simp [h1, h2]]
  have hne : -(g : ℤ) ≠ (G : ℤ) := by omega
  have hden : ((G : ℚ) + (g : ℚ)) ≠ 0 := by positivity
  simp only [kellerWalk_weight, ↓reduceIte, hne]
  field_simp [hden]
  ring

/-- The Keller et al. walk has zero drift (`P'(1) = 0`). -/
theorem kellerWalk_derivPReal_one (g G : ℕ) (hg : 0 < g) (hG : 0 < G) :
    (kellerWalk g G hg hG).derivPReal 1 = 0 := by
  rw [(kellerWalk g G hg hG).derivPReal_def]
  rw [sum_kellerWalk_jumpRange g G hg hG _ fun j h1 h2 => by
    rw [kellerWalk_weight]; simp [h1, h2]]
  have hne : -(g : ℤ) ≠ (G : ℤ) := by omega
  have hden : ((G : ℝ) + (g : ℝ)) ≠ 0 := by positivity
  simp only [kellerWalk_weight, ↓reduceIte, hne, one_zpow, mul_one, Int.cast_natCast,
    Int.cast_neg, Rat.cast_div, Rat.cast_natCast, Rat.cast_add]
  field_simp [hden]
  ring

/-- The Keller et al. walk satisfies `P''(1) = G * g` (`Var(X_j) = G g`, `def:Kel`). -/
theorem kellerWalk_deriv2PReal_one (g G : ℕ) (hg : 0 < g) (hG : 0 < G) :
    (kellerWalk g G hg hG).deriv2PReal 1 = (G : ℝ) * (g : ℝ) := by
  rw [(kellerWalk g G hg hG).deriv2PReal_def]
  rw [sum_kellerWalk_jumpRange g G hg hG _ fun j h1 h2 => by
    rw [kellerWalk_weight]; simp [h1, h2]]
  have hne : -(g : ℤ) ≠ (G : ℤ) := by omega
  have hden : ((G : ℝ) + (g : ℝ)) ≠ 0 := by positivity
  simp only [kellerWalk_weight, ↓reduceIte, hne, one_zpow, mul_one, Int.cast_natCast,
    Int.cast_neg, Rat.cast_div, Rat.cast_natCast, Rat.cast_add]
  field_simp [hden]
  ring

private lemma sum_walkWeight_factor_one (W : DirectedWalk) (hprob : W.IsProbabilityWalk)
    (n : ℕ) (i : Fin n) (f : W.jumpRange → ℝ) :
    (∑ s : Fin n → W.jumpRange, (W.walkWeight s : ℝ) * f (s i)) =
      ∑ x : W.jumpRange, (W.weight x.1 : ℝ) * f x := by
  classical
  let g : Fin n → W.jumpRange → ℝ := fun m x =>
    if m = i then (W.weight x.1 : ℝ) * f x else (W.weight x.1 : ℝ)
  have heq : ∀ s : Fin n → W.jumpRange,
      (W.walkWeight s : ℝ) * f (s i) = ∏ m : Fin n, g m (s m) := by
    intro s
    rw [W.walkWeight_def, Rat.cast_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ i)]
    simp only [g, ↓reduceIte]
    have hrest : ∏ m ∈ Finset.univ.erase i,
        (if m = i then (W.weight (s m).1 : ℝ) * f (s m) else (W.weight (s m).1 : ℝ)) =
        ∏ m ∈ Finset.univ.erase i, (W.weight (s m).1 : ℝ) :=
      Finset.prod_congr rfl fun m hm => ite_eq_right_iff.mpr fun h =>
        absurd h (Finset.mem_erase.mp hm).1
    rw [hrest]; ring
  simp_rw [heq]
  rw [← Fintype.prod_sum g]
  have hsum1 : ∑ x : W.jumpRange, (W.weight x.1 : ℝ) = 1 := by
    have h1 := W.isProbabilityWalk_iff.mp hprob
    rw [Finset.sum_coe_sort W.jumpRange (fun j => (W.weight j : ℝ))]
    exact_mod_cast h1
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ i)]
  simp only [g, ↓reduceIte]
  have hprod : ∏ m ∈ Finset.univ.erase i,
      ∑ x : W.jumpRange,
        (if m = i then (W.weight x.1 : ℝ) * f x else (W.weight x.1 : ℝ)) = 1 :=
    Finset.prod_eq_one fun m hm => by
      have hne : m ≠ i := (Finset.mem_erase.mp hm).1
      rw [Finset.sum_congr rfl fun x _ => ite_eq_right_iff.mpr fun h => absurd h hne, hsum1]
  rw [hprod, mul_one]

private lemma sum_walkWeight_factor_two (W : DirectedWalk) (hprob : W.IsProbabilityWalk)
    (n : ℕ) {i j : Fin n} (hij : i ≠ j) (f : W.jumpRange → ℝ) :
    (∑ s : Fin n → W.jumpRange, (W.walkWeight s : ℝ) * f (s i) * f (s j)) =
      (∑ x : W.jumpRange, (W.weight x.1 : ℝ) * f x) ^ 2 := by
  classical
  let g : Fin n → W.jumpRange → ℝ := fun m x =>
    if m = i ∨ m = j then (W.weight x.1 : ℝ) * f x else (W.weight x.1 : ℝ)
  have heq : ∀ s : Fin n → W.jumpRange,
      (W.walkWeight s : ℝ) * f (s i) * f (s j) = ∏ m : Fin n, g m (s m) := by
    intro s
    have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [W.walkWeight_def, Rat.cast_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ hji,
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ hji]
    simp only [g, ↓reduceIte, or_true, true_or]
    have hrest : ∏ m ∈ (Finset.univ.erase i).erase j,
        (if m = i ∨ m = j then (W.weight (s m).1 : ℝ) * f (s m) else (W.weight (s m).1 : ℝ)) =
        ∏ m ∈ (Finset.univ.erase i).erase j, (W.weight (s m).1 : ℝ) :=
      Finset.prod_congr rfl fun m hm => by
        simp only [Finset.mem_erase] at hm
        exact ite_eq_right_iff.mpr fun h =>
          h.elim (fun h1 => (hm.2.1 h1).elim) (fun h2 => (hm.1 h2).elim)
    rw [hrest]; ring
  simp_rw [heq]
  rw [← Fintype.prod_sum g]
  have hsum1 : ∑ x : W.jumpRange, (W.weight x.1 : ℝ) = 1 := by
    have h1 := W.isProbabilityWalk_iff.mp hprob
    rw [Finset.sum_coe_sort W.jumpRange (fun k => (W.weight k : ℝ))]
    exact_mod_cast h1
  have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hji]
  simp only [g, true_or, or_true, ↓reduceIte]
  have hprod : ∏ m ∈ (Finset.univ.erase i).erase j,
      ∑ x : W.jumpRange,
        (if m = i ∨ m = j then (W.weight x.1 : ℝ) * f x else (W.weight x.1 : ℝ)) = 1 :=
    Finset.prod_eq_one fun m hm => by
      simp only [Finset.mem_erase] at hm
      rw [Finset.sum_congr rfl fun x _ => ite_eq_right_iff.mpr
        (fun h => h.elim (fun h1 => (hm.2.1 h1).elim) (fun h2 => (hm.1 h2).elim)), hsum1]
  rw [hprod, mul_one, sq]

/-- Under the i.i.d. weights `kellerWalk.walkWeight`, the running sum `RS_k` (`k ≤ n`) has
mean `0` and variance `k * G * g` (`def:Kel`, `rhbridge.tex:189-190`). -/
theorem kellerWalk_iid_mean_and_variance (g G : ℕ) (hg : 0 < g) (hG : 0 < G)
    {n k : ℕ} (hk : k ≤ n) :
    (∑ s : Fin n → (kellerWalk g G hg hG).jumpRange,
      ((kellerWalk g G hg hG).walkWeight s : ℝ) *
        (partialSum s ⟨k, Nat.lt_succ_of_le hk⟩ : ℝ)) = 0 ∧
    (∑ s : Fin n → (kellerWalk g G hg hG).jumpRange,
      ((kellerWalk g G hg hG).walkWeight s : ℝ) *
        (partialSum s ⟨k, Nat.lt_succ_of_le hk⟩ : ℝ) ^ 2) =
      (k : ℝ) * (G : ℝ) * (g : ℝ) := by
  set W := kellerWalk g G hg hG
  have hprob := kellerWalk_isProbabilityWalk g G hg hG
  have hmean1 : ∑ x : W.jumpRange, (W.weight x.1 : ℝ) * (x.1 : ℝ) = 0 := by
    rw [Finset.sum_coe_sort W.jumpRange (fun j => (W.weight j : ℝ) * (j : ℝ))]
    have h1 := kellerWalk_derivPReal_one g G hg hG
    rw [DirectedWalk.derivPReal_def] at h1
    simpa [W] using h1
  have hvar1 : ∑ x : W.jumpRange, (W.weight x.1 : ℝ) * (x.1 : ℝ) ^ 2 = (G : ℝ) * (g : ℝ) := by
    rw [Finset.sum_coe_sort W.jumpRange (fun j => (W.weight j : ℝ) * (j : ℝ) ^ 2)]
    have h2 : ∑ j ∈ W.jumpRange, (W.weight j : ℝ) * (j : ℝ) ^ 2 =
        W.deriv2PReal 1 + W.derivPReal 1 := by
      rw [W.deriv2PReal_def, W.derivPReal_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp only [one_zpow, mul_one]; ring
    rw [h2]
    change (kellerWalk g G hg hG).deriv2PReal 1 + (kellerWalk g G hg hG).derivPReal 1 = _
    rw [kellerWalk_deriv2PReal_one, kellerWalk_derivPReal_one, add_zero]
  set I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < k)
  have hI_card : I.card = k := by
    have hbij : I = Finset.univ.image (fun m : Fin k => ⟨m.1, lt_of_lt_of_le m.2 hk⟩) := by
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨m, hm⟩ => by rw [← hm]; exact m.2⟩
    rw [hbij, Finset.card_image_of_injective _
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)),
      Finset.card_univ, Fintype.card_fin]
  have hps : ∀ s : Fin n → W.jumpRange,
      (partialSum s ⟨k, Nat.lt_succ_of_le hk⟩ : ℝ) = ∑ i ∈ I, ((s i).1 : ℝ) := fun s => by
    rw [partialSum_def]
    change ((∑ i ∈ I, (s i).1 : ℤ) : ℝ) = _
    push_cast; rfl
  refine ⟨?_, ?_⟩
  · have hstep : ∀ s : Fin n → W.jumpRange,
        (W.walkWeight s : ℝ) * (partialSum s ⟨k, Nat.lt_succ_of_le hk⟩ : ℝ) =
          ∑ i ∈ I, (W.walkWeight s : ℝ) * ((s i).1 : ℝ) := fun s => by
      rw [hps, Finset.mul_sum]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sum_walkWeight_factor_one W hprob n i (fun x => (x.1 : ℝ)), hmean1]
  · have hsq : ∀ s : Fin n → W.jumpRange,
        (W.walkWeight s : ℝ) * (partialSum s ⟨k, Nat.lt_succ_of_le hk⟩ : ℝ) ^ 2 =
          ∑ i ∈ I, ∑ j ∈ I, (W.walkWeight s : ℝ) * ((s i).1 : ℝ) * ((s j).1 : ℝ) := fun s => by
      have hss : (∑ i ∈ I, ((s i).1 : ℝ)) ^ 2 =
          ∑ i ∈ I, ∑ j ∈ I, ((s i).1 : ℝ) * ((s j).1 : ℝ) := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => Finset.mul_sum I _ _
      rw [hps, hss, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hsum_i : ∑ i ∈ I, ∑ s : Fin n → W.jumpRange,
        ∑ j ∈ I, (W.walkWeight s : ℝ) * ((s i).1 : ℝ) * ((s j).1 : ℝ) =
        ∑ i ∈ I, (G : ℝ) * (g : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hi]
      have hdiag : (∑ s : Fin n → W.jumpRange,
          (W.walkWeight s : ℝ) * ((s i).1 : ℝ) * ((s i).1 : ℝ)) = (G : ℝ) * (g : ℝ) := by
        have hrew : ∀ s : Fin n → W.jumpRange,
            (W.walkWeight s : ℝ) * ((s i).1 : ℝ) * ((s i).1 : ℝ) =
              (W.walkWeight s : ℝ) * ((s i).1 : ℝ) ^ 2 := fun s => by ring
        simp_rw [hrew]
        rw [sum_walkWeight_factor_one W hprob n i (fun x => (x.1 : ℝ) ^ 2), hvar1]
      have hoff : ∑ j ∈ I.erase i, ∑ s : Fin n → W.jumpRange,
          (W.walkWeight s : ℝ) * ((s i).1 : ℝ) * ((s j).1 : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [sum_walkWeight_factor_two W hprob n (Finset.mem_erase.mp hj).1.symm
            (fun x => (x.1 : ℝ)), hmean1, zero_pow two_ne_zero]
      rw [hdiag, hoff, add_zero]
    rw [hsum_i, Finset.sum_const, nsmul_eq_mul, hI_card]; ring

/-- Any `g + G`-step word path with `g` upward jumps `+G` and `G` downward jumps `-g` is a bridge,
whereas under i.i.d. weights `kellerWalk.unboundedBridgeCount (g + G) < 1` (bridge return is not
almost sure). -/
theorem kellerWalk_word_bridge (g G : ℕ) (hg : 0 < g) (hG : 0 < G) :
    (∀ s : Fin (g + G) → (kellerWalk g G hg hG).jumpRange,
      (Finset.univ.filter (fun i => (s i).1 = (G : ℤ))).card = g →
      (Finset.univ.filter (fun i => (s i).1 = -(g : ℤ))).card = G →
      IsBridge s) ∧
    (kellerWalk g G hg hG).unboundedBridgeCount (g + G) < 1 := by
  set W := kellerWalk g G hg hG
  refine ⟨?_, ?_⟩
  · intro s hcg hcG
    set A := Finset.univ.filter (fun i : Fin (g + G) => (s i).1 = (G : ℤ))
    set B := Finset.univ.filter (fun i : Fin (g + G) => (s i).1 = -(g : ℤ))
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
    have hcard : (A ∪ B).card = (Finset.univ : Finset (Fin (g + G))).card := by
      rw [Finset.card_union_of_disjoint hdisj, hcg, hcG, Finset.card_univ, Fintype.card_fin]
    have hunion : A ∪ B = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
    rw [isBridge_iff, partialSum_last, ← hunion, Finset.sum_union hdisj]
    have hA : ∑ i ∈ A, (s i).1 = (g : ℤ) * (G : ℤ) := by
      rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, hcg,
        nsmul_eq_mul]
    have hB : ∑ i ∈ B, (s i).1 = (G : ℤ) * -(g : ℤ) := by
      rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, hcG,
        nsmul_eq_mul]
    rw [hA, hB]; ring
  · classical
    have hprob : (∑ s : Fin (g + G) → W.jumpRange, W.walkWeight s) = 1 := by
      have h1 : (∑ j : W.jumpRange, W.weight j.1) = 1 := by
        rw [Finset.sum_coe_sort W.jumpRange W.weight]
        exact W.isProbabilityWalk_iff.mp (kellerWalk_isProbabilityWalk g G hg hG)
      simp_rw [W.walkWeight_def]
      rw [← Fintype.prod_sum (fun (_ : Fin (g + G)) (x : W.jumpRange) => W.weight x.1),
        h1, Finset.prod_const_one]
    have hG_mem : (G : ℤ) ∈ W.jumpRange := by
      rw [W.mem_jumpRange_iff, kellerWalk_c, kellerWalk_d]; omega
    let s₀ : Fin (g + G) → W.jumpRange := fun _ => ⟨(G : ℤ), hG_mem⟩
    have hnot : ¬ IsBridge s₀ := by
      rw [isBridge_iff, partialSum_last]
      simp only [s₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : 0 < ((g + G : ℕ) : ℤ) * (G : ℤ) := by positivity
      omega
    have hpos : 0 < W.walkWeight s₀ := by
      rw [W.walkWeight_def]
      exact Finset.prod_pos fun _ _ => W.weight_d_pos
    rw [W.unboundedBridgeCount_def, ← hprob]
    refine Finset.sum_lt_sum
      (fun s _ => by split_ifs <;> [exact le_rfl; exact W.walkWeight_nonneg s])
      ⟨s₀, Finset.mem_univ s₀, ?_⟩
    simpa [hnot] using hpos

/-! ### Part 2: Bernoulli Reflection, Central Binomial / Gamma Ratios, and `eq:limdesire` -/

/-- Probability Dyck walk `P(u) = (u + u⁻¹) / 2` (`c = 1, d = 1`, period `2`, variance `1`). -/
def dyckProbWalk : DirectedWalk where
  c := 1
  d := 1
  hc := by omega
  hd := by omega
  weight j := if j = -1 ∨ j = 1 then (1 : ℚ) / 2 else 0
  weight_nonneg j := by split_ifs <;> norm_num
  weight_eq_zero_of_lt j hj := by
    have : ¬ (j = -1 ∨ j = 1) := by omega
    simp [this]
  weight_eq_zero_of_gt j hj := by
    have : ¬ (j = -1 ∨ j = 1) := by omega
    simp [this]
  weight_neg_c_pos := by norm_num
  weight_d_pos := by norm_num

private lemma dyckProbWalk_c : dyckProbWalk.c = 1 := by unfold dyckProbWalk; rfl
private lemma dyckProbWalk_d : dyckProbWalk.d = 1 := by unfold dyckProbWalk; rfl
private lemma dyckProbWalk_weight (j : ℤ) :
    dyckProbWalk.weight j = if j = -1 ∨ j = 1 then (1 : ℚ) / 2 else 0 := by
  unfold dyckProbWalk; rfl
private lemma dyckProbWalk_jumpRange : dyckProbWalk.jumpRange = {-1, 0, 1} := by
  rw [dyckProbWalk.jumpRange_def, dyckProbWalk_c, dyckProbWalk_d]; decide
private lemma dyckProbWalk_jumpSet : dyckProbWalk.jumpSet = {-1, 1} := by
  ext j
  simp only [DirectedWalk.mem_jumpSet_iff, dyckProbWalk_weight, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs with h <;> simp_all

/-- Public non-vacuity theorem: `dyckProbWalk` satisfies pre-v3 Assumption 1, period `2`,
reducedness, probability normalization, zero drift, and unit variance `P''(1) = 1`. -/
theorem dyckProbWalk_standing_hypotheses :
    dyckProbWalk.SatisfiesAssumption1 ∧ dyckProbWalk.fundamentalPeriod = 2 ∧
      dyckProbWalk.IsReduced ∧ dyckProbWalk.IsProbabilityWalk ∧
      dyckProbWalk.derivPReal 1 = 0 ∧ dyckProbWalk.deriv2PReal 1 = 1 := by
  rw [dyckProbWalk.satisfiesAssumption1_iff, dyckProbWalk.noRepeatedCriticalPoints_iff,
    dyckProbWalk.squarefreeShiftedPoly_iff, dyckProbWalk.fundamentalPeriod_def,
    dyckProbWalk.isReduced_iff, dyckProbWalk.isProbabilityWalk_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu _
    have hd2 : dyckProbWalk.deriv2P u = u ^ (-3 : ℤ) := by
      rw [dyckProbWalk.deriv2P_def, dyckProbWalk_jumpRange]
      simp [dyckProbWalk_weight]; ring
    rw [hd2]
    exact zpow_ne_zero _ hu
  · have hs : dyckProbWalk.shiftedPoly = Polynomial.C (1 / 2 : ℚ) * (1 + Polynomial.X ^ 2) := by
      rw [dyckProbWalk.shiftedPoly_def, dyckProbWalk_c, dyckProbWalk_d]
      simp [dyckProbWalk_weight, Finset.sum_range_succ]; ring
    rw [hs]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_pow, Polynomial.map_X, eq_ratCast]
    have hc : Polynomial.C ((1 / 2 : ℚ) : ℂ) = Polynomial.C (2 : ℂ)⁻¹ := by
      congr 1; norm_num
    rw [hc]
    intro q hq
    rcases hq with ⟨r, hr⟩
    have hqd : q ∣ Polynomial.derivative (Polynomial.C (2 : ℂ)⁻¹ * (1 + Polynomial.X ^ 2)) := by
      rw [hr, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_mul]
      exact ⟨2 * Polynomial.derivative q * r + q * Polynomial.derivative r, by ring⟩
    have hq0 : q ∣ Polynomial.C (2 : ℂ)⁻¹ * (1 + Polynomial.X ^ 2) := ⟨q * r, by rw [hr]; ring⟩
    have hab : 2 * (Polynomial.C (2 : ℂ)⁻¹ * (1 + Polynomial.X ^ 2)) +
        -Polynomial.X * Polynomial.derivative (Polynomial.C (2 : ℂ)⁻¹ * (1 + Polynomial.X ^ 2)) =
        1 := by
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_pow,
        Polynomial.derivative_X, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat]
      have hinv : Polynomial.C (2 : ℂ)⁻¹ * Polynomial.C (2 : ℂ) = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ (by norm_num), map_one]
      calc
        2 * (Polynomial.C (2 : ℂ)⁻¹ * (1 + Polynomial.X ^ 2)) +
            -Polynomial.X * (Polynomial.C (2 : ℂ)⁻¹ * (2 * Polynomial.X * 1))
            = Polynomial.C (2 : ℂ)⁻¹ * 2 := by ring
        _ = Polynomial.C (2 : ℂ)⁻¹ * Polynomial.C (2 : ℂ) := by rw [map_ofNat]
        _ = 1 := hinv
    exact isUnit_of_dvd_one (hab ▸ dvd_add (dvd_mul_of_dvd_right hq0 2)
      (dvd_mul_of_dvd_right hqd (-Polynomial.X)))
  · rw [dyckProbWalk_jumpSet, dyckProbWalk_c]; decide
  · rw [dyckProbWalk_jumpSet]; decide
  · rw [dyckProbWalk_jumpRange]; norm_num [dyckProbWalk_weight]
  · rw [dyckProbWalk.derivPReal_def, dyckProbWalk_jumpRange]
    simp [dyckProbWalk_weight]
  · rw [dyckProbWalk.deriv2PReal_def, dyckProbWalk_jumpRange]
    simp [dyckProbWalk_weight]; norm_num

private lemma walkWeight_scale_counts (W₁ W₂ : DirectedWalk) (hr : W₁.jumpRange = W₂.jumpRange)
    (c : ℚ) (hc : (c : ℝ) ≠ 0) (hw : ∀ j, W₁.weight j = W₂.weight j / c) (h : ℝ) (n : ℕ) :
    W₁.unboundedBridgeCount n = W₂.unboundedBridgeCount n / c ^ n ∧
    W₁.bridgeExceedingCount h n = W₂.bridgeExceedingCount h n / c ^ n ∧
    W₁.bridgeExceedanceProb h n = W₂.bridgeExceedanceProb h n := by
  classical
  let e : (Fin n → W₁.jumpRange) ≃ (Fin n → W₂.jumpRange) :=
    Equiv.piCongrRight fun _ =>
      { toFun := fun x => ⟨x.1, hr ▸ x.2⟩
        invFun := fun x => ⟨x.1, hr.symm ▸ x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hwt : ∀ s : Fin n → W₁.jumpRange, W₁.walkWeight s = W₂.walkWeight (e s) / c ^ n := by
    intro s
    rw [W₁.walkWeight_def, W₂.walkWeight_def]
    have hprod : (∏ i : Fin n, W₁.weight (s i).1) = ∏ i : Fin n, (W₂.weight (e s i).1 / c) :=
      Finset.prod_congr rfl fun i _ => hw (s i).1
    rw [hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb : ∀ s, IsBridge s ↔ IsBridge (e s) := fun s => by
    simp only [isBridge_iff, partialSum_last]; rfl
  have he : ∀ s, ExceedsHeight h s ↔ ExceedsHeight h (e s) := fun s => by
    simp only [exceedsHeight_iff, partialSum_def]; rfl
  have h1 : W₁.unboundedBridgeCount n = W₂.unboundedBridgeCount n / c ^ n := by
    rw [W₁.unboundedBridgeCount_def, W₂.unboundedBridgeCount_def, Finset.sum_div]
    refine Fintype.sum_equiv e _ _ fun s => ?_
    by_cases hs : IsBridge s <;> simp [hs, (hb s).mp, mt (hb s).mpr, hwt s]
  have h2 : W₁.bridgeExceedingCount h n = W₂.bridgeExceedingCount h n / c ^ n := by
    rw [W₁.bridgeExceedingCount_def, W₂.bridgeExceedingCount_def, Finset.sum_div]
    refine Fintype.sum_equiv e _ _ fun s => ?_
    by_cases hs : IsBridge s ∧ ExceedsHeight h s
    · simp [hs, (hb s).mp hs.1, (he s).mp hs.2, hwt s]
    · have hs' : ¬ (IsBridge (e s) ∧ ExceedsHeight h (e s)) :=
        fun h' => hs ⟨(hb s).mpr h'.1, (he s).mpr h'.2⟩
      simp [hs, hs']
  refine ⟨h1, h2, ?_⟩
  rw [W₁.bridgeExceedanceProb_def, W₂.bridgeExceedanceProb_def, h1, h2]
  push_cast
  have hpow : (c : ℝ) ^ n ≠ 0 := pow_ne_zero n hc
  field_simp [hpow]

private lemma dyckProbWalk_scale (h : ℝ) (n : ℕ) :
    dyckProbWalk.unboundedBridgeCount n = dyckWalk.unboundedBridgeCount n / 2 ^ n ∧
    dyckProbWalk.bridgeExceedanceProb h n = dyckWalk.bridgeExceedanceProb h n := by
  have hsc := walkWeight_scale_counts dyckProbWalk dyckWalk
    (dyckProbWalk_jumpRange.trans dyckWalk_jumpRange.symm) 2 (by norm_num)
    (fun j => by rw [dyckProbWalk_weight, dyckWalk_weight]; split_ifs <;> norm_num) h n
  exact ⟨hsc.1, hsc.2.2⟩

private lemma probMotzkinWalk_scale (h : ℝ) (n : ℕ) :
    probMotzkinWalk.unboundedBridgeCount n = motzkinWalk.unboundedBridgeCount n / 3 ^ n ∧
    probMotzkinWalk.bridgeExceedanceProb h n = motzkinWalk.bridgeExceedanceProb h n := by
  have hsc := walkWeight_scale_counts probMotzkinWalk motzkinWalk
    (probMotzkinWalk_jumpRange.trans motzkinWalk_jumpRange.symm) 3 (by norm_num)
    (fun j => by rw [probMotzkinWalk_weight, motzkinWalk_weight]; split_ifs <;> norm_num) h n
  exact ⟨hsc.1, hsc.2.2⟩

/-- Désiré André reflection identity (`rhbridge.tex:236-237`): for any `h ≥ 1`, the conditional
probability that a Dyck bridge of length `2n` reaches height `≥ h` equals
`C(2n, n + h) / C(2n, n)`. -/
theorem dyck_bridge_ge_prob (h n : ℕ) (hh : 1 ≤ h) :
    dyckWalk.bridgeExceedanceProb ((h : ℝ) - 1) (2 * n) =
      (Nat.choose (2 * n) (n + h) : ℝ) / (Nat.choose (2 * n) n : ℝ) := by
  have hcast : (h : ℝ) - 1 = ((h - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hh, Nat.cast_one]
  rw [hcast, dyck_bridgeExceedanceProb (h - 1) n,
    show n + (h - 1) + 1 = n + h by omega]

private lemma central_binomial_ratio_eq_prod_aux (m : ℕ) :
    ∀ k ≤ m,
      (Nat.choose (2 * m) (m + k) : ℝ) / (Nat.choose (2 * m) m : ℝ) =
        ∏ j ∈ Finset.range k, ((m - j : ℝ) / (m + j + 1 : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hc : (Nat.choose (2 * m) m : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : m ≤ 2 * m))
    simp [div_self hc]
  | succ k ih =>
    intro hk
    rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hk)]
    have hstep_nat := Nat.choose_succ_right_eq (2 * m) (m + k)
    rw [show 2 * m - (m + k) = m - k by omega] at hstep_nat
    have hstep_real :
        (Nat.choose (2 * m) (m + (k + 1)) : ℝ) * ((m : ℝ) + (k : ℝ) + 1) =
          (Nat.choose (2 * m) (m + k) : ℝ) * ((m : ℝ) - (k : ℝ)) := by
      rw [show m + (k + 1) = m + k + 1 by omega, ← Nat.cast_sub (show k ≤ m by omega)]
      exact_mod_cast hstep_nat
    have hden1 : (Nat.choose (2 * m) m : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : m ≤ 2 * m))
    have hden2 : ((m : ℝ) + (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden1, hden2]; linarith [hstep_real]

private lemma central_binomial_choose_mono_right (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Nat.choose (2 * m) (m + k₂) ≤ Nat.choose (2 * m) (m + k₁) := by
  induction hk with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ?_ ih
    by_cases hkm : k ≤ m
    · have hstep := Nat.choose_succ_right_eq (2 * m) (m + k)
      rw [show 2 * m - (m + k) = m - k by omega] at hstep
      rw [show m + k.succ = m + k + 1 by omega]
      have hle : Nat.choose (2 * m) (m + k + 1) * (m + k + 1) ≤
          Nat.choose (2 * m) (m + k) * (m + k + 1) := by
        rw [hstep]; exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right hle (by omega)
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

private lemma sum_range_two_mul_add_one_aux (k : ℕ) :
    (∑ j ∈ Finset.range k, (2 * (j : ℝ) + 1)) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma log_one_sub_bounds {u : ℝ} (hu1 : u ≤ 1 / 2) :
    -u - 2 * u ^ 2 ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ -u := by
  have h1u : 0 < 1 - u := by linarith
  refine ⟨?_, by simpa using Real.log_le_sub_one_of_pos h1u⟩
  have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hle
  have hdiff : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [ne_of_gt h1u]; ring
  have hbound : u / (1 - u) ≤ u + 2 * u ^ 2 := by rw [div_le_iff₀ h1u]; nlinarith
  linarith

private lemma log_central_binomial_ratio_bounds {m k : ℕ} (hm1 : 1 ≤ m) (h4k : 4 * k ≤ m) :
    0 < (Nat.choose (2 * m) (m + k) : ℝ) / (Nat.choose (2 * m) m : ℝ) ∧
    -((k : ℝ) ^ 2 / (m : ℝ)) - 8 * (k : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤
      Real.log ((Nat.choose (2 * m) (m + k) : ℝ) / (Nat.choose (2 * m) m : ℝ)) ∧
    Real.log ((Nat.choose (2 * m) (m + k) : ℝ) / (Nat.choose (2 * m) m : ℝ)) ≤
      -((k : ℝ) ^ 2 / ((m : ℝ) + (k : ℝ))) := by
  have hkm : k ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hprod_pos : ∀ j ∈ Finset.range k, (0 : ℝ) < ((m - j : ℝ) / (m + j + 1 : ℝ)) :=
    fun j hj => by
      have : (j : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hj) hkm
      exact div_pos (by linarith) (by positivity)
  have hrat : (Nat.choose (2 * m) (m + k) : ℝ) / (Nat.choose (2 * m) m : ℝ) =
      ∏ j ∈ Finset.range k, ((m - j : ℝ) / (m + j + 1 : ℝ)) :=
    central_binomial_ratio_eq_prod_aux m k hkm
  have hpos : 0 < (Nat.choose (2 * m) (m + k) : ℝ) / (Nat.choose (2 * m) m : ℝ) := by
    rw [hrat]; exact Finset.prod_pos hprod_pos
  refine ⟨hpos, ?_, ?_⟩
  · rw [hrat, Real.log_prod (fun j hj => ne_of_gt (hprod_pos j hj))]
    have hsum_eq : -((k : ℝ) ^ 2 / (m : ℝ)) - 8 * (k : ℝ) ^ 3 / (m : ℝ) ^ 2 =
        ∑ j ∈ Finset.range k, (-((2 * (j : ℝ) + 1) / (m : ℝ)) - 8 * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
        sum_range_two_mul_add_one_aux, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsum_eq]
    refine Finset.sum_le_sum fun j hj => ?_
    have hden_pos : (0 : ℝ) < (m : ℝ) + (j : ℝ) + 1 := by positivity
    have hrew : ((m : ℝ) - (j : ℝ)) / ((m : ℝ) + (j : ℝ) + 1) =
        1 - (2 * (j : ℝ) + 1) / ((m : ℝ) + (j : ℝ) + 1) := by
      field_simp [ne_of_gt hden_pos]; ring
    set u : ℝ := (2 * (j : ℝ) + 1) / ((m : ℝ) + (j : ℝ) + 1)
    have hj_lt : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    have hu_le : u ≤ 2 * (k : ℝ) / (m : ℝ) := calc
      u ≤ (2 * (k : ℝ)) / ((m : ℝ) + (j : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_pos)
      _ ≤ (2 * (k : ℝ)) / (m : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hm_pos (by linarith)
    have hu1 : u ≤ 1 / 2 := le_trans hu_le (by
      have : 4 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4k
      rw [div_le_iff₀ hm_pos]; linarith)
    have hlog := (log_one_sub_bounds hu1).1
    have hu_m : u ≤ (2 * (j : ℝ) + 1) / (m : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hm_pos (by linarith)
    have hu2 : 2 * u ^ 2 ≤ 8 * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      calc 2 * u ^ 2 ≤ 2 * (2 * (k : ℝ) / (m : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu_le 2) (by norm_num)
        _ = 8 * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 := by ring
    rw [hrew]; linarith
  · rw [hrat, Real.log_prod (fun j hj => ne_of_gt (hprod_pos j hj))]
    have hsum_eq : -((k : ℝ) ^ 2 / ((m : ℝ) + (k : ℝ))) =
        ∑ j ∈ Finset.range k, -((2 * (j : ℝ) + 1) / ((m : ℝ) + (k : ℝ))) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_range_two_mul_add_one_aux]
    rw [hsum_eq]
    refine Finset.sum_le_sum fun j hj => ?_
    have hden_pos : (0 : ℝ) < (m : ℝ) + (j : ℝ) + 1 := by positivity
    have hrew : ((m : ℝ) - (j : ℝ)) / ((m : ℝ) + (j : ℝ) + 1) =
        1 - (2 * (j : ℝ) + 1) / ((m : ℝ) + (j : ℝ) + 1) := by
      field_simp [ne_of_gt hden_pos]; ring
    have hj_lt : (j : ℝ) < (m : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hj) hkm
    have hpos : 0 < 1 - (2 * (j : ℝ) + 1) / ((m : ℝ) + (j : ℝ) + 1) := by
      rw [← hrew]; exact div_pos (by linarith) hden_pos
    have hle1 := Real.log_le_sub_one_of_pos hpos
    have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    have hfrac : (2 * (j : ℝ) + 1) / ((m : ℝ) + (k : ℝ)) ≤
        (2 * (j : ℝ) + 1) / ((m : ℝ) + (j : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
    rw [hrew]; linarith

private lemma tendsto_floor_add_one_div_sqrt (c : ℝ) (hc : 0 ≤ c) :
    Filter.Tendsto
      (fun m : ℕ => ((Nat.floor (c * Real.sqrt (m : ℝ)) + 1 : ℕ) : ℝ) / Real.sqrt (m : ℝ))
      Filter.atTop (nhds c) := by
  have hsqrt : Filter.Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hinv.const_add c) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    rw [le_div_iff₀ hm_pos]; push_cast
    linarith [Nat.lt_floor_add_one (c * Real.sqrt (m : ℝ))]
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    rw [div_le_iff₀ hm_pos, add_mul, inv_mul_cancel₀ (ne_of_gt hm_pos)]; push_cast
    linarith [Nat.floor_le (mul_nonneg hc (Real.sqrt_nonneg (m : ℝ)))]

/-- Gaussian limit of the central binomial tail ratio: for every `c ≥ 0`,
`C(2m, m + ⌊c √m⌋ + 1) / C(2m, m) → exp(-c^2)` as `m → ∞`. -/
theorem central_binomial_ratio_sqrt_tendsto (c : ℝ) (hc : 0 ≤ c) :
    Filter.Tendsto
      (fun m : ℕ =>
        (Nat.choose (2 * m) (m + Nat.floor (c * Real.sqrt (m : ℝ)) + 1) : ℝ) /
          (Nat.choose (2 * m) m : ℝ))
      Filter.atTop (nhds (Real.exp (-c ^ 2))) := by
  let k : ℕ → ℕ := fun m => Nat.floor (c * Real.sqrt (m : ℝ)) + 1
  have hk_div_sqrt : Filter.Tendsto (fun m : ℕ => (k m : ℝ) / Real.sqrt (m : ℝ))
      Filter.atTop (nhds c) := tendsto_floor_add_one_div_sqrt c hc
  have hsqrt_top : Filter.Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_sqrt : Filter.Tendsto (fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hk_div_m : Filter.Tendsto (fun m : ℕ => (k m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
    have hmul := hk_div_sqrt.mul hinv_sqrt
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m _
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m),
      ← div_eq_mul_inv]
  have hev_k : ∀ᶠ m : ℕ in Filter.atTop, 4 * k m ≤ m := by
    have hlt := hk_div_m.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hlt, Filter.eventually_ge_atTop 1] with m hm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    exact_mod_cast le_of_lt (by linarith [(div_lt_iff₀ hm_pos).mp hm] : 4 * (k m : ℝ) < (m : ℝ))
  let ratio : ℕ → ℝ := fun m => (Nat.choose (2 * m) (m + k m) : ℝ) / (Nat.choose (2 * m) m : ℝ)
  have hk_sq : Filter.Tendsto (fun m : ℕ => (k m : ℝ) ^ 2 / (m : ℝ)) Filter.atTop (nhds (c ^ 2)) :=
    (hk_div_sqrt.pow 2).congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with m _
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)])
  have hlow : Filter.Tendsto
      (fun m : ℕ => -((k m : ℝ) ^ 2 / (m : ℝ)) - 8 * (k m : ℝ) ^ 3 / (m : ℝ) ^ 2)
      Filter.atTop (nhds (-c ^ 2)) := by
    have herr : Filter.Tendsto (fun m : ℕ => 8 * (k m : ℝ) ^ 3 / (m : ℝ) ^ 2)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun m : ℕ => 8 * ((k m : ℝ) / Real.sqrt (m : ℝ)) ^ 3 * (Real.sqrt (m : ℝ))⁻¹)
          Filter.atTop (nhds 0) := by
        simpa using ((hk_div_sqrt.pow 3).const_mul 8).mul hinv_sqrt
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
      have hsq_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm1)
      have hsq_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt hsq_pos
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsq : Real.sqrt (m : ℝ) ^ 4 = (m : ℝ) ^ 2 := by
        calc Real.sqrt (m : ℝ) ^ 4 = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by ring
          _ = (m : ℝ) ^ 2 := by rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]
      rw [div_pow]; field_simp [hm_ne, hsq_ne]; rw [hsq]
    simpa using hk_sq.neg.sub herr
  have hhigh : Filter.Tendsto (fun m : ℕ => -((k m : ℝ) ^ 2 / ((m : ℝ) + (k m : ℝ))))
      Filter.atTop (nhds (-c ^ 2)) := by
    have hdiv := (hk_sq.div (by simpa using hk_div_m.const_add 1) one_ne_zero).neg
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]
    field_simp [hm_ne]
  have hlog_lim : Filter.Tendsto (fun m : ℕ => Real.log (ratio m))
      Filter.atTop (nhds (-c ^ 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      (by filter_upwards [hev_k, Filter.eventually_ge_atTop 1] with m hm4 hm1
          exact (log_central_binomial_ratio_bounds hm1 hm4).2.1)
      (by filter_upwards [hev_k, Filter.eventually_ge_atTop 1] with m hm4 hm1
          exact (log_central_binomial_ratio_bounds hm1 hm4).2.2)
  refine ((Real.continuous_exp.tendsto (-c ^ 2)).comp hlog_lim).congr' ?_
  filter_upwards [hev_k, Filter.eventually_ge_atTop 1] with m hm4 hm1
  dsimp only [Function.comp_apply]
  rw [Real.exp_log (log_central_binomial_ratio_bounds hm1 hm4).1]
  simp [k, add_assoc]

private lemma integrableOn_gamma_kern {s : ℝ} (hs : 0 < s) :
    MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) := by
  have hint := integrableOn_rpow_mul_exp_neg_rpow (s := s - 1) (p := 1) (by linarith) one_pos
  refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [mul_comm]

private lemma gamma_convex_mul {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.Gamma ((1 - θ) * a + θ * b) ≤ Real.Gamma a ^ (1 - θ) * Real.Gamma b ^ θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
  · simp
  rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
  · simp
  have hga : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hgb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hc : 0 < (1 - θ) * a + θ * b := by nlinarith
  let f : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (a - 1) / Real.Gamma a
  let g : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (b - 1) / Real.Gamma b
  let h : ℝ → ℝ := fun t =>
    Real.exp (-t) * t ^ ((1 - θ) * a + θ * b - 1) / (Real.Gamma a ^ (1 - θ) * Real.Gamma b ^ θ)
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi 0) := (integrableOn_gamma_kern ha).div_const _
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi 0) := (integrableOn_gamma_kern hb).div_const _
  have hh_int : MeasureTheory.IntegrableOn h (Set.Ioi 0) := (integrableOn_gamma_kern hc).div_const _
  have hle_on : ∀ t ∈ Set.Ioi (0 : ℝ), h t ≤ (1 - θ) * f t + θ * g t := fun t ht => by
    have ht_pos : 0 < t := ht
    have hf_nn : 0 ≤ f t := by dsimp [f]; positivity
    have hg_nn : 0 ≤ g t := by dsimp [g]; positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - θ by linarith) hθ0
      hf_nn hg_nn (by ring)
    have hpow_eq : f t ^ (1 - θ) * g t ^ θ = h t := by
      simp only [f, g, h]
      rw [Real.div_rpow (by positivity) (le_of_lt hga),
        Real.div_rpow (by positivity) (le_of_lt hgb),
        Real.mul_rpow (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt ht_pos) _),
        Real.mul_rpow (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt ht_pos) _),
        ← Real.rpow_mul (le_of_lt ht_pos), ← Real.rpow_mul (le_of_lt ht_pos), div_mul_div_comm]
      congr 1
      calc
        (Real.exp (-t) ^ (1 - θ) * t ^ ((a - 1) * (1 - θ))) *
            (Real.exp (-t) ^ θ * t ^ ((b - 1) * θ))
            = (Real.exp (-t) ^ (1 - θ) * Real.exp (-t) ^ θ) *
                (t ^ ((a - 1) * (1 - θ)) * t ^ ((b - 1) * θ)) := by ring
        _ = Real.exp (-t) ^ ((1 - θ) + θ) * t ^ ((a - 1) * (1 - θ) + (b - 1) * θ) := by
            rw [← Real.rpow_add (Real.exp_pos _), ← Real.rpow_add ht_pos]
        _ = Real.exp (-t) * t ^ ((1 - θ) * a + θ * b - 1) := by
            rw [show (1 - θ) + θ = (1 : ℝ) by ring, Real.rpow_one]; congr 2; ring
    rwa [← hpow_eq]
  have hint_le := MeasureTheory.setIntegral_mono_on hh_int
    ((hf_int.const_mul (1 - θ)).add (hg_int.const_mul θ)) measurableSet_Ioi hle_on
  have hf_eq : ∫ t in Set.Ioi (0 : ℝ), f t = 1 := by
    simp only [f, MeasureTheory.integral_div, ← Real.Gamma_eq_integral ha, div_self (ne_of_gt hga)]
  have hg_eq : ∫ t in Set.Ioi (0 : ℝ), g t = 1 := by
    simp only [g, MeasureTheory.integral_div, ← Real.Gamma_eq_integral hb, div_self (ne_of_gt hgb)]
  have hh_eq : ∫ t in Set.Ioi (0 : ℝ), h t =
      Real.Gamma ((1 - θ) * a + θ * b) / (Real.Gamma a ^ (1 - θ) * Real.Gamma b ^ θ) := by
    simp only [h, MeasureTheory.integral_div, ← Real.Gamma_eq_integral hc]
  have hrhs : ∫ t in Set.Ioi (0 : ℝ), ((fun x => (1 - θ) * f x) + (fun x => θ * g x)) t = 1 := by
    change ∫ t in Set.Ioi (0 : ℝ), ((1 - θ) * f t + θ * g t) = 1
    rw [MeasureTheory.integral_add (hf_int.const_mul _) (hg_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hf_eq, hg_eq]
    ring
  rw [hh_eq, hrhs, div_le_one (mul_pos (Real.rpow_pos_of_pos hga _) (Real.rpow_pos_of_pos hgb _))]
    at hint_le
  exact hint_le

private lemma gautschi_ineq {x θ : ℝ} (hx : 1 < x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (x - 1 + θ) ^ θ * Real.Gamma x ≤ Real.Gamma (x + θ) ∧
      Real.Gamma (x + θ) ≤ x ^ θ * Real.Gamma x := by
  have hx0 : 0 < x := by linarith
  have hxθ : 0 < x + θ - 1 := by linarith
  have hg_x : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
  have hg_xθ : 0 < Real.Gamma (x + θ) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨?_, ?_⟩
  · have hconv := gamma_convex_mul hxθ (by linarith : 0 < x + θ)
      (show 0 ≤ 1 - θ by linarith) (show 1 - θ ≤ 1 by linarith)
    have harg : (1 - (1 - θ)) * (x + θ - 1) + (1 - θ) * (x + θ) = x := by ring
    have hrec : Real.Gamma (x + θ) = (x + θ - 1) * Real.Gamma (x + θ - 1) := by
      have h1 := Real.Gamma_add_one (ne_of_gt hxθ)
      rwa [show x + θ - 1 + 1 = x + θ by ring] at h1
    rw [harg, sub_sub_cancel] at hconv
    have hdiv : Real.Gamma (x + θ - 1) = Real.Gamma (x + θ) / (x + θ - 1) := by
      field_simp [ne_of_gt hxθ]; linarith
    rw [hdiv, Real.div_rpow (le_of_lt hg_xθ) (le_of_lt hxθ)] at hconv
    have hmul : (Real.Gamma (x + θ) ^ θ / (x + θ - 1) ^ θ) * Real.Gamma (x + θ) ^ (1 - θ) =
        Real.Gamma (x + θ) / (x + θ - 1) ^ θ := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hg_xθ, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
    rw [hmul, le_div_iff₀ (Real.rpow_pos_of_pos hxθ _)] at hconv
    simpa [sub_add_eq_add_sub, mul_comm] using hconv
  · have hconv := gamma_convex_mul hx0 (by linarith : 0 < x + 1) hθ0 hθ1
    rw [show (1 - θ) * x + θ * (x + 1) = x + θ by ring, Real.Gamma_add_one (ne_of_gt hx0),
      Real.mul_rpow (le_of_lt hx0) (le_of_lt hg_x)] at hconv
    calc
      Real.Gamma (x + θ) ≤ Real.Gamma x ^ (1 - θ) * (x ^ θ * Real.Gamma x ^ θ) := hconv
      _ = x ^ θ * (Real.Gamma x ^ (1 - θ) * Real.Gamma x ^ θ) := by ring
      _ = x ^ θ * Real.Gamma x := by
          rw [← Real.rpow_add hg_x, show (1 - θ) + θ = 1 by ring, Real.rpow_one]

private lemma rpow_le_one_of_le_one {a θ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) : a ≤ a ^ θ ∧ a ^ θ ≤ 1 := by
  refine ⟨?_, Real.rpow_le_one (le_of_lt ha0) ha1 hθ0⟩
  conv_lhs => rw [← Real.rpow_one a]
  exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hθ1

private lemma gamma_bin_ratio_eq (n k : ℕ) (hkn : k ≤ n) :
    (Nat.choose (2 * n) (n + k) : ℝ) / (Nat.choose (2 * n) n : ℝ) =
      (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) /
        (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : n + k ≤ 2 * n)
  rw [show 2 * n - (n + k) = n - k by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  rw [show 2 * n - n = n by omega] at h2
  have h1r : (Nat.choose (2 * n) (n + k) : ℝ) * ((n + k).factorial : ℝ) *
      ((n - k).factorial : ℝ) = ((2 * n).factorial : ℝ) := by exact_mod_cast h1
  have h2r : (Nat.choose (2 * n) n : ℝ) * (n.factorial : ℝ) *
      (n.factorial : ℝ) = ((2 * n).factorial : ℝ) := by exact_mod_cast h2
  rw [show (n : ℝ) - (k : ℝ) + 1 = ((n - k : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hkn],
    show (n : ℝ) + (k : ℝ) + 1 = ((n + k : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hne1 : (Nat.choose (2 * n) n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : n ≤ 2 * n))
  have hne2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have hne3 : ((n + k).factorial : ℝ) ≠ 0 := by positivity
  have hne4 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3, hne4]
  linarith [h1r, h2r]

private lemma gamma_ratio_simplify (n : ℕ) (y : ℝ)
    (h1 : Real.Gamma ((n : ℝ) - y + 1) ≠ 0) (h2 : Real.Gamma ((n : ℝ) + y + 1) ≠ 0) :
    (Real.Gamma (2 * (n : ℝ) + 1) /
      (Real.Gamma ((n : ℝ) - y + 1) * Real.Gamma ((n : ℝ) + y + 1))) /
      (Nat.choose (2 * n) n : ℝ) =
      (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) /
        (Real.Gamma ((n : ℝ) - y + 1) * Real.Gamma ((n : ℝ) + y + 1)) := by
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  rw [show 2 * n - n = n by omega] at hch
  have hchr : (Nat.choose (2 * n) n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
      ((2 * n).factorial : ℝ) := by exact_mod_cast hch
  rw [show 2 * (n : ℝ) + 1 = ((2 * n : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hne1 : (Nat.choose (2 * n) n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : n ≤ 2 * n))
  field_simp [hne1, h1, h2]
  linarith [hchr]

private lemma gamma_prod_sandwich {n k : ℕ} {θ : ℝ} (hk : 4 * k + 8 ≤ n)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (((n : ℝ) - (k : ℝ) - 1) / ((n : ℝ) - (k : ℝ))) *
        (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1)) ≤
      Real.Gamma ((n : ℝ) - (k : ℝ) + (1 - θ)) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1 + θ) ∧
    Real.Gamma ((n : ℝ) - (k : ℝ) + (1 - θ)) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1 + θ) ≤
      (((n : ℝ) + (k : ℝ) + 1) / ((n : ℝ) - (k : ℝ))) ^ θ *
        (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1)) := by
  have hnk_gt1 : (1 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
    linarith
  have hnk1_gt1 : (1 : ℝ) < (n : ℝ) + (k : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hg1 := gautschi_ineq hnk_gt1 (show 0 ≤ 1 - θ by linarith) (show 1 - θ ≤ 1 by linarith)
  have hg2 := gautschi_ineq hnk1_gt1 hθ0 hθ1
  have hG_rec : Real.Gamma ((n : ℝ) - (k : ℝ) + 1) =
      ((n : ℝ) - (k : ℝ)) * Real.Gamma ((n : ℝ) - (k : ℝ)) := Real.Gamma_add_one (by linarith)
  have hG_nk1 : 0 < Real.Gamma ((n : ℝ) - (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG_nkp1 : 0 < Real.Gamma ((n : ℝ) + (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG_sub_pos : 0 < Real.Gamma ((n : ℝ) - (k : ℝ) + (1 - θ)) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hG_div : Real.Gamma ((n : ℝ) - (k : ℝ)) =
      Real.Gamma ((n : ℝ) - (k : ℝ) + 1) / ((n : ℝ) - (k : ℝ)) := by
    rw [hG_rec]; field_simp [show (n : ℝ) - (k : ℝ) ≠ 0 by linarith]
  refine ⟨?_, ?_⟩
  · have hlow1 : ((n : ℝ) - (k : ℝ) - θ) ^ (1 - θ) / ((n : ℝ) - (k : ℝ)) *
        Real.Gamma ((n : ℝ) - (k : ℝ) + 1) ≤ Real.Gamma ((n : ℝ) - (k : ℝ) + (1 - θ)) := by
      have h1 := hg1.1
      rw [show (n : ℝ) - (k : ℝ) - 1 + (1 - θ) = (n : ℝ) - (k : ℝ) - θ by ring, hG_div] at h1
      linarith [show ((n : ℝ) - (k : ℝ) - θ) ^ (1 - θ) *
        (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) / ((n : ℝ) - (k : ℝ))) =
        ((n : ℝ) - (k : ℝ) - θ) ^ (1 - θ) / ((n : ℝ) - (k : ℝ)) *
          Real.Gamma ((n : ℝ) - (k : ℝ) + 1) by ring]
    have hlow2 : ((n : ℝ) + (k : ℝ) + θ) ^ θ * Real.Gamma ((n : ℝ) + (k : ℝ) + 1) ≤
        Real.Gamma ((n : ℝ) + (k : ℝ) + 1 + θ) := by
      simpa [add_sub_assoc, add_assoc] using hg2.1
    have hbase : 0 < (n : ℝ) - (k : ℝ) - θ := by linarith
    have hadd : ((n : ℝ) - (k : ℝ) - θ) ^ (1 - θ) * ((n : ℝ) - (k : ℝ) - θ) ^ θ =
        (n : ℝ) - (k : ℝ) - θ := by
      rw [← Real.rpow_add hbase, show 1 - θ + θ = 1 by ring, Real.rpow_one]
    have hle_b : ((n : ℝ) - (k : ℝ) - θ) ^ θ ≤ ((n : ℝ) + (k : ℝ) + θ) ^ θ :=
      Real.rpow_le_rpow (le_of_lt hbase) (by linarith [Nat.cast_nonneg (α := ℝ) k]) hθ0
    have hmul_b : (n : ℝ) - (k : ℝ) - 1 ≤
        ((n : ℝ) - (k : ℝ) - θ) ^ (1 - θ) * ((n : ℝ) + (k : ℝ) + θ) ^ θ := by
      have hmul := mul_le_mul_of_nonneg_left hle_b (Real.rpow_nonneg (le_of_lt hbase) (1 - θ))
      linarith
    have hge1 : ((n : ℝ) - (k : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) ≤
        ((n : ℝ) - (k : ℝ) - θ) ^ (1 - θ) / ((n : ℝ) - (k : ℝ)) *
          ((n : ℝ) + (k : ℝ) + θ) ^ θ := by
      calc
        ((n : ℝ) - (k : ℝ) - 1) / ((n : ℝ) - (k : ℝ))
            ≤ (((n : ℝ) - (k : ℝ) - θ) ^ (1 - θ) * ((n : ℝ) + (k : ℝ) + θ) ^ θ) /
                ((n : ℝ) - (k : ℝ)) := div_le_div_of_nonneg_right hmul_b (by linarith)
        _ = ((n : ℝ) - (k : ℝ) - θ) ^ (1 - θ) / ((n : ℝ) - (k : ℝ)) *
              ((n : ℝ) + (k : ℝ) + θ) ^ θ := by ring
    calc
      (((n : ℝ) - (k : ℝ) - 1) / ((n : ℝ) - (k : ℝ))) *
          (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1))
          ≤ (((n : ℝ) - (k : ℝ) - θ) ^ (1 - θ) / ((n : ℝ) - (k : ℝ)) *
              ((n : ℝ) + (k : ℝ) + θ) ^ θ) *
              (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hge1 (by positivity)
      _ = (((n : ℝ) - (k : ℝ) - θ) ^ (1 - θ) / ((n : ℝ) - (k : ℝ)) *
            Real.Gamma ((n : ℝ) - (k : ℝ) + 1)) *
            (((n : ℝ) + (k : ℝ) + θ) ^ θ * Real.Gamma ((n : ℝ) + (k : ℝ) + 1)) := by ring
      _ ≤ Real.Gamma ((n : ℝ) - (k : ℝ) + (1 - θ)) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1 + θ) :=
            mul_le_mul hlow1 hlow2 (by positivity) (by positivity)
  · have hup1 : Real.Gamma ((n : ℝ) - (k : ℝ) + (1 - θ)) ≤
        ((n : ℝ) - (k : ℝ)) ^ (-θ) * Real.Gamma ((n : ℝ) - (k : ℝ) + 1) := by
      have h1 := hg1.2
      rw [hG_div] at h1
      calc
        Real.Gamma ((n : ℝ) - (k : ℝ) + (1 - θ))
            ≤ ((n : ℝ) - (k : ℝ)) ^ (1 - θ) *
                (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) / ((n : ℝ) - (k : ℝ))) := h1
        _ = (((n : ℝ) - (k : ℝ)) ^ (1 - θ) / ((n : ℝ) - (k : ℝ))) *
              Real.Gamma ((n : ℝ) - (k : ℝ) + 1) := by ring
        _ = ((n : ℝ) - (k : ℝ)) ^ (-θ) * Real.Gamma ((n : ℝ) - (k : ℝ) + 1) := by
            congr 1
            have hne : (n : ℝ) - (k : ℝ) ≠ 0 := by linarith
            rw [Real.rpow_sub (by linarith), Real.rpow_one, Real.rpow_neg (by linarith)]
            field_simp [hne]
    have hmul := mul_le_mul hup1 hg2.2 (le_of_lt (Real.Gamma_pos_of_pos (by linarith)))
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (le_of_lt hG_nk1))
    rw [Real.div_rpow (by linarith) (by linarith)]
    calc
      Real.Gamma ((n : ℝ) - (k : ℝ) + (1 - θ)) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1 + θ)
          ≤ (((n : ℝ) - (k : ℝ)) ^ (-θ) * Real.Gamma ((n : ℝ) - (k : ℝ) + 1)) *
              (((n : ℝ) + (k : ℝ) + 1) ^ θ * Real.Gamma ((n : ℝ) + (k : ℝ) + 1)) := hmul
      _ = (((n : ℝ) + (k : ℝ) + 1) ^ θ / ((n : ℝ) - (k : ℝ)) ^ θ) *
            (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1)) := by
          rw [Real.rpow_neg (by linarith), div_eq_mul_inv]; ring

private lemma gamma_ratio_bin_sandwich {n k : ℕ} {θ : ℝ} (hk : 4 * k + 8 ≤ n)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (((n : ℝ) - (k : ℝ)) / ((n : ℝ) + (k : ℝ) + 1)) *
        ((Nat.choose (2 * n) (n + k) : ℝ) / (Nat.choose (2 * n) n : ℝ)) ≤
      (Real.Gamma (2 * (n : ℝ) + 1) /
        (Real.Gamma ((n : ℝ) - ((k : ℝ) + θ) + 1) *
          Real.Gamma ((n : ℝ) + ((k : ℝ) + θ) + 1))) /
        (Nat.choose (2 * n) n : ℝ) ∧
    (Real.Gamma (2 * (n : ℝ) + 1) /
      (Real.Gamma ((n : ℝ) - ((k : ℝ) + θ) + 1) *
        Real.Gamma ((n : ℝ) + ((k : ℝ) + θ) + 1))) /
      (Nat.choose (2 * n) n : ℝ) ≤
      (((n : ℝ) - (k : ℝ)) / ((n : ℝ) - (k : ℝ) - 1)) *
        ((Nat.choose (2 * n) (n + k) : ℝ) / (Nat.choose (2 * n) n : ℝ)) := by
  have hkn : k ≤ n := by omega
  have hnk_gt1 : (1 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
    linarith
  have hleft_eq : (n : ℝ) - ((k : ℝ) + θ) + 1 = (n : ℝ) - (k : ℝ) + (1 - θ) := by ring
  have hright_eq : (n : ℝ) + ((k : ℝ) + θ) + 1 = (n : ℝ) + (k : ℝ) + 1 + θ := by ring
  have hG_sub : 0 < Real.Gamma ((n : ℝ) - ((k : ℝ) + θ) + 1) := by
    rw [hleft_eq]; exact Real.Gamma_pos_of_pos (by linarith)
  have hG_add : 0 < Real.Gamma ((n : ℝ) + ((k : ℝ) + θ) + 1) := by
    rw [hright_eq]; exact Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hG_nk1 : 0 < Real.Gamma ((n : ℝ) - (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG_nkp1 : 0 < Real.Gamma ((n : ℝ) + (k : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hsand := gamma_prod_sandwich hk hθ0 hθ1
  rw [← hleft_eq, ← hright_eq] at hsand
  rw [gamma_ratio_simplify n _ (ne_of_gt hG_sub) (ne_of_gt hG_add), gamma_bin_ratio_eq n k hkn]
  refine ⟨?_, ?_⟩
  · have hpow_le : (((n : ℝ) - (k : ℝ)) / ((n : ℝ) + (k : ℝ) + 1)) ≤
        (((n : ℝ) - (k : ℝ)) / ((n : ℝ) + (k : ℝ) + 1)) ^ θ :=
      (rpow_le_one_of_le_one (div_pos (by linarith) (by positivity))
        ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        hθ0 hθ1).1
    have hinv_pow : (((n : ℝ) - (k : ℝ)) / ((n : ℝ) + (k : ℝ) + 1)) ^ θ =
        ((((n : ℝ) + (k : ℝ) + 1) / ((n : ℝ) - (k : ℝ))) ^ θ)⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    calc
      (((n : ℝ) - (k : ℝ)) / ((n : ℝ) + (k : ℝ) + 1)) *
          ((Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) /
            (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1)))
          ≤ ((((n : ℝ) + (k : ℝ) + 1) / ((n : ℝ) - (k : ℝ))) ^ θ)⁻¹ *
              ((Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) /
                (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1))) := by
            rw [← hinv_pow]; exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) /
            ((((n : ℝ) + (k : ℝ) + 1) / ((n : ℝ) - (k : ℝ))) ^ θ *
              (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1))) := by
            rw [inv_mul_eq_div, div_div, mul_comm (Real.Gamma _ * _)]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos hG_sub hG_add) hsand.2
  · have hden_pos : 0 < (((n : ℝ) - (k : ℝ) - 1) / ((n : ℝ) - (k : ℝ))) *
        (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1)) :=
      mul_pos (div_pos (by linarith) (by linarith)) (mul_pos hG_nk1 hG_nkp1)
    calc
      _ ≤ (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) /
            ((((n : ℝ) - (k : ℝ) - 1) / ((n : ℝ) - (k : ℝ))) *
              (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1))) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hsand.1
      _ = (((n : ℝ) - (k : ℝ)) / ((n : ℝ) - (k : ℝ) - 1)) *
            ((Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) /
              (Real.Gamma ((n : ℝ) - (k : ℝ) + 1) * Real.Gamma ((n : ℝ) + (k : ℝ) + 1))) := by
          have hne1 : (n : ℝ) - (k : ℝ) ≠ 0 := by linarith
          have hne2 : (n : ℝ) - (k : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hne1, hne2]

/-- Gaussian limit of the Gamma-function ratio (`eq:limdesire`): for every `c ≥ 0`,
`(Γ(2n + 1) / (Γ(n - c √n + 1) Γ(n + c √n + 1))) / C(2n, n) → exp(-c^2)` as `n → ∞`. -/
theorem gamma_ratio_sqrt_tendsto (c : ℝ) (hc : 0 ≤ c) :
    Filter.Tendsto
      (fun n : ℕ =>
        (Real.Gamma (2 * (n : ℝ) + 1) /
          (Real.Gamma ((n : ℝ) - c * Real.sqrt (n : ℝ) + 1) *
            Real.Gamma ((n : ℝ) + c * Real.sqrt (n : ℝ) + 1))) /
          (Nat.choose (2 * n) n : ℝ))
      Filter.atTop (nhds (Real.exp (-c ^ 2))) := by
  let k : ℕ → ℕ := fun n => Nat.floor (c * Real.sqrt (n : ℝ))
  let θ : ℕ → ℝ := fun n => c * Real.sqrt (n : ℝ) - (k n : ℝ)
  have hk_div : Filter.Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Filter.Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) (by simpa using hinv.const_mul c)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [k]
    · have hm_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsq : Real.sqrt (n : ℝ) / (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
        calc Real.sqrt (n : ℝ) / (n : ℝ)
              = Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
                rw [Real.mul_self_sqrt (le_of_lt hm_pos)]
          _ = (Real.sqrt (n : ℝ))⁻¹ :=
                div_mul_cancel_left₀ (ne_of_gt (Real.sqrt_pos.mpr hm_pos)) _
      calc (k n : ℝ) / (n : ℝ) ≤ (c * Real.sqrt (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (le_of_lt hm_pos)
        _ = c * (Real.sqrt (n : ℝ))⁻¹ := by rw [mul_div_assoc, hsq]
  have hev_k : ∀ᶠ n : ℕ in Filter.atTop, 4 * k n + 8 ≤ n := by
    have hlt := hk_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
    filter_upwards [hlt, Filter.eventually_ge_atTop 16] with n hn hn16
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h8n : 8 * k n ≤ n := by
      exact_mod_cast le_of_lt (by linarith [(div_lt_iff₀ hn_pos).mp hn] : 8 * (k n : ℝ) < (n : ℝ))
    omega
  have hinv_n : Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hstep_lim : Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) - (k n : ℝ)) / ((n : ℝ) + (k n : ℝ) + 1)) Filter.atTop (nhds 1) := by
    have hdiv := (hk_div.const_sub 1).div ((hk_div.const_add 1).add hinv_n) (by norm_num)
    rw [sub_zero, add_zero, add_zero, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]
    field_simp [hn_ne]
  have hbin_k : Filter.Tendsto
      (fun n : ℕ => (Nat.choose (2 * n) (n + k n) : ℝ) / (Nat.choose (2 * n) n : ℝ))
      Filter.atTop (nhds (Real.exp (-c ^ 2))) := by
    have hdiv := (central_binomial_ratio_sqrt_tendsto c hc).div hstep_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hev_k] with n hn
    have hkn : k n + 1 ≤ n := by omega
    have hstep := Nat.choose_succ_right_eq (2 * n) (n + k n)
    rw [show 2 * n - (n + k n) = n - k n by omega, show n + k n + 1 = n + (k n + 1) by omega]
      at hstep
    have hstep_r : (Nat.choose (2 * n) (n + (k n + 1)) : ℝ) * ((n : ℝ) + (k n : ℝ) + 1) =
        (Nat.choose (2 * n) (n + k n) : ℝ) * ((n : ℝ) - (k n : ℝ)) := by
      rw [← Nat.cast_sub (show k n ≤ n by omega)]; exact_mod_cast hstep
    have hc_ne : (Nat.choose (2 * n) n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : n ≤ 2 * n))
    have hden1 : (n : ℝ) + (k n : ℝ) + 1 ≠ 0 := by positivity
    have hden2 : (n : ℝ) - (k n : ℝ) ≠ 0 := by
      have : (k n : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
      linarith
    simp only [Pi.div_apply]
    rw [show Nat.floor (c * Real.sqrt (n : ℝ)) = k n by rfl, add_assoc]
    field_simp [hc_ne, hden1, hden2]; linarith [hstep_r]
  have hup_lim : Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) - (k n : ℝ)) / ((n : ℝ) - (k n : ℝ) - 1)) Filter.atTop (nhds 1) := by
    have hdiv := (hk_div.const_sub 1).div ((hk_div.const_sub 1).sub hinv_n) (by norm_num)
    rw [sub_zero, sub_zero, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]
    field_simp [hn_ne]
  have hsand_all : ∀ᶠ n : ℕ in Filter.atTop,
      (((n : ℝ) - (k n : ℝ)) / ((n : ℝ) + (k n : ℝ) + 1)) *
          ((Nat.choose (2 * n) (n + k n) : ℝ) / (Nat.choose (2 * n) n : ℝ)) ≤
        (Real.Gamma (2 * (n : ℝ) + 1) /
          (Real.Gamma ((n : ℝ) - c * Real.sqrt (n : ℝ) + 1) *
            Real.Gamma ((n : ℝ) + c * Real.sqrt (n : ℝ) + 1))) /
          (Nat.choose (2 * n) n : ℝ) ∧
      (Real.Gamma (2 * (n : ℝ) + 1) /
        (Real.Gamma ((n : ℝ) - c * Real.sqrt (n : ℝ) + 1) *
          Real.Gamma ((n : ℝ) + c * Real.sqrt (n : ℝ) + 1))) /
        (Nat.choose (2 * n) n : ℝ) ≤
        (((n : ℝ) - (k n : ℝ)) / ((n : ℝ) - (k n : ℝ) - 1)) *
          ((Nat.choose (2 * n) (n + k n) : ℝ) / (Nat.choose (2 * n) n : ℝ)) := by
    filter_upwards [hev_k] with n hn
    have hθ0 : 0 ≤ θ n := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hθ1 : θ n ≤ 1 := le_of_lt (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _))
    have hkt : (k n : ℝ) + θ n = c * Real.sqrt (n : ℝ) := by dsimp [θ]; ring
    simpa [hkt] using gamma_ratio_bin_sandwich hn hθ0 hθ1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hstep_lim.mul hbin_k)
    (by simpa using hup_lim.mul hbin_k)
    (hsand_all.mono fun _ h => h.1) (hsand_all.mono fun _ h => h.2)


end

end Papers.arxiv_2506_02982
