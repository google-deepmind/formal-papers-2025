module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lindermayr, Kirk Pruhs, Andréa W.
   Richa, Tegan Wilson, "Indirect Coflow Scheduling", arXiv:2511.12854,
   https://arxiv.org/abs/2511.12854. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12854.MixedRadixConfig
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Radix Uniform Routing Upper Bounds (Section 4)

This module proves edge-load feasibility for the mixed-radix routing `MRConfig.routing` and
instantiates it to establish the upper bounds for the small- and medium-bandwidth regimes of
Section 4 of *Indirect Coflow Scheduling* (`arXiv:2511.12854`):

- **Lemma S4.2 upper bound (`uniform_small_B_upper`)**: for `2 ≤ n` and `0 < B ≤ 2`, a schedule
  of makespan `4 * Nat.log 2 n + 4 ≤ 8 * log₂ n` supporting an integral feasible routing for
  `uniformDemand n B`.
- **Lemma S4.3 upper bound (`uniform_mid_B_upper`)**: for `2 ≤ n` and `2 ≤ B ≤ n`, a schedule
  of makespan `≤ 26 * B * log₂ n / log₂ B` supporting an integral feasible routing for
  `uniformDemand n B`.
-/

namespace Papers.arxiv_2511_12854

public section

namespace MRConfig

/-- Tuple index type for the `c.n * c.n * c.copies` canonical mixed-radix paths. -/
public abbrev Tuple (c : MRConfig) : Type :=
  Fin c.n × Fin c.n × Fin c.mf × Fin c.mr × Fin c.mb × Fin c.mf

/-- Path associated to a 6-tuple `(u, v, cf, cr, cb, cu)`. -/
@[expose] public def tuplePath (c : MRConfig) (q : c.Tuple) : TimePath c.n c.T :=
  c.mrPath q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2

/-- Expansion of `c.tuplePath` in terms of `c.mrPath`. -/
public theorem tuplePath_eq_mrPath (c : MRConfig) (q : c.Tuple) :
    c.tuplePath q = c.mrPath q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := rfl

/-- Uniform mixed-radix routing assigning weight `(B / n) / c.copies` to every canonical path. -/
@[expose] public noncomputable def routing (c : MRConfig) (B : ℝ) (P : TimePath c.n c.T) : ℝ :=
  ∑ q : c.Tuple,
    if P = c.tuplePath q then (B / (c.n : ℝ)) / (c.copies : ℝ) else 0

/-- Helper: rewriting `physEdgeFlow` of `c.routing B` as a tuple-count times per-path weight. -/
private theorem physEdgeFlow_routing (c : MRConfig) (B : ℝ) (t : Fin c.T) (x y : Fin c.n) :
    physEdgeFlow (c.routing B) t x y =
      ((Finset.univ.filter fun q : c.Tuple ↦ (c.tuplePath q).usesPhysEdge t x y).card : ℝ) *
        ((B / (c.n : ℝ)) / (c.copies : ℝ)) := by
  rw [physEdgeFlow_eq_sum]
  dsimp only [routing]
  rw [Finset.sum_comm]
  have hinner : ∀ q : c.Tuple,
      ∑ P : TimePath c.n c.T with P.usesPhysEdge t x y,
        (if P = c.tuplePath q then (B / (c.n : ℝ)) / (c.copies : ℝ) else 0) =
      if (c.tuplePath q).usesPhysEdge t x y then (B / (c.n : ℝ)) / (c.copies : ℝ) else 0 := by
    intro q
    by_cases huse : (c.tuplePath q).usesPhysEdge t x y
    · simp only [huse, ↓reduceIte]
      rw [Finset.sum_eq_single (c.tuplePath q)]
      · simp
      · intro P _ hne; simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huse⟩))
    · simp only [huse, ↓reduceIte]
      apply Finset.sum_eq_zero; intro P hP
      rw [Finset.mem_filter] at hP
      have hne : P ≠ c.tuplePath q := fun heq ↦ huse (heq ▸ hP.2)
      simp only [hne, ↓reduceIte]
  simp only [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Cardinality bound on tuples using a fixed physical edge `(t, x, y)` in each of the 4 blocks. -/
private theorem card_tuples_using_edge (c : MRConfig) {B : ℝ} (hB : 0 ≤ B)
    (hmf_cap : B ≤ (c.mf : ℝ))
    (hmr_cap : 4 * B ≤ (c.r : ℝ) * (c.mr : ℝ))
    (hmb_cap : 4 * B ≤ (c.b : ℝ) * (c.mb : ℝ))
    (t : Fin c.T) (x y : Fin c.n) :
    physEdgeFlow (c.routing B) t x y ≤ 1 := by
  rw [c.physEdgeFlow_routing]
  have hn_pos : (0 : ℝ) < (c.n : ℝ) := by have := c.hn; positivity
  have hmf_pos : (0 : ℝ) < (c.mf : ℝ) := by have := c.hmf; positivity
  have hmr_pos : (0 : ℝ) < (c.mr : ℝ) := by have := c.hmr; positivity
  have hmb_pos : (0 : ℝ) < (c.mb : ℝ) := by have := c.hmb; positivity
  have hcop_eq : (c.copies : ℝ) = (c.mf : ℝ) * (c.mr : ℝ) * (c.mb : ℝ) * (c.mf : ℝ) := by
    rw [c.copies_eq]; push_cast; ring
  have hw_nonneg : 0 ≤ (B / (c.n : ℝ)) / (c.copies : ℝ) := by
    have := c.copies_pos; positivity
  let S := Finset.univ.filter fun q : c.Tuple ↦ (c.tuplePath q).usesPhysEdge t x y
  by_cases h0 : t.val < c.len0
  · let f0 : c.Tuple → Fin c.n × Fin c.mr × Fin c.mb × Fin c.mf :=
      fun q ↦ (q.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2)
    have hinj : Set.InjOn f0 S := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hp₁ := c.block0_use_props h0 (Finset.mem_filter.mp hq₁).2
      have hp₂ := c.block0_use_props h0 (Finset.mem_filter.mp hq₂).2
      rcases q₁ with ⟨u₁, v₁, cf₁, cr₁, cb₁, cu₁⟩
      rcases q₂ with ⟨u₂, v₂, cf₂, cr₂, cb₂, cu₂⟩
      dsimp only [f0] at heq
      have hv : v₁ = v₂ := congrArg Prod.fst heq
      have hcr : cr₁ = cr₂ := congrArg (fun z ↦ z.2.1) heq
      have hcb : cb₁ = cb₂ := congrArg (fun z ↦ z.2.2.1) heq
      have hcu : cu₁ = cu₂ := congrArg (fun z ↦ z.2.2.2) heq
      have hu : u₁ = u₂ := hp₁.2.trans hp₂.2.symm
      have hcf : cf₁ = cf₂ := Fin.ext (hp₁.1.trans hp₂.1.symm)
      subst hu; subst hv; subst hcf; subst hcr; subst hcb; subst hcu; rfl
    have hcard : S.card ≤ c.n * c.mr * c.mb * c.mf := by
      have hle := Finset.card_le_card_of_injOn f0 (fun _ _ ↦ Finset.mem_univ _) hinj
      simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc] using hle
    have hcard_r : (S.card : ℝ) ≤ (c.n : ℝ) * (c.mr : ℝ) * (c.mb : ℝ) * (c.mf : ℝ) := by
      exact_mod_cast hcard
    calc
      (S.card : ℝ) * ((B / (c.n : ℝ)) / (c.copies : ℝ))
        ≤ ((c.n : ℝ) * (c.mr : ℝ) * (c.mb : ℝ) * (c.mf : ℝ)) *
            ((B / (c.n : ℝ)) / (c.copies : ℝ)) := mul_le_mul_of_nonneg_right hcard_r hw_nonneg
      _ = B / (c.mf : ℝ) := by rw [hcop_eq]; field_simp
      _ ≤ 1 := (div_le_one hmf_pos).mpr hmf_cap
  · by_cases h1 : t.val < c.len0 + c.len1
    · have hbk_pos : 0 < c.b ^ c.k := Nat.pow_pos (by have := c.hb; omega)
      let f1 : c.Tuple → Bool × Bool × Fin (c.b ^ c.k) × Fin c.mf × Fin c.mb × Fin c.mf :=
        fun q ↦ (decide (q.1.val < c.M), decide (q.2.1.val < c.M),
          ⟨c.foldIdx q.2.1 % c.b ^ c.k, Nat.mod_lt _ hbk_pos⟩,
          q.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2)
      have hinj : Set.InjOn f1 S := by
        intro q₁ hq₁ q₂ hq₂ heq
        have hp₁ := c.block1_use_props h0 h1 (Finset.mem_filter.mp hq₁).2
        have hp₂ := c.block1_use_props h0 h1 (Finset.mem_filter.mp hq₂).2
        rcases q₁ with ⟨u₁, v₁, cf₁, cr₁, cb₁, cu₁⟩
        rcases q₂ with ⟨u₂, v₂, cf₂, cr₂, cb₂, cu₂⟩
        dsimp only [f1] at heq
        have hbu : decide (u₁.val < c.M) = decide (u₂.val < c.M) := congrArg Prod.fst heq
        have hbv : decide (v₁.val < c.M) = decide (v₂.val < c.M) := congrArg (fun z ↦ z.2.1) heq
        have hmodv : c.foldIdx v₁ % c.b ^ c.k = c.foldIdx v₂ % c.b ^ c.k :=
          congrArg (fun z ↦ z.2.2.1.val) heq
        have hcf : cf₁ = cf₂ := congrArg (fun z ↦ z.2.2.2.1) heq
        have hcb : cb₁ = cb₂ := congrArg (fun z ↦ z.2.2.2.2.1) heq
        have hcu : cu₁ = cu₂ := congrArg (fun z ↦ z.2.2.2.2.2) heq
        have hu : u₁ = u₂ := c.eq_of_foldIdx_eq (hp₁.2.1.trans hp₂.2.1.symm) hbu
        have hfv : c.foldIdx v₁ = c.foldIdx v₂ := by
          rw [← Nat.div_add_mod (c.foldIdx v₁) (c.b ^ c.k),
            ← Nat.div_add_mod (c.foldIdx v₂) (c.b ^ c.k),
            hp₁.2.2.trans hp₂.2.2.symm, hmodv]
        have hv : v₁ = v₂ := c.eq_of_foldIdx_eq hfv hbv
        have hcr : cr₁ = cr₂ := Fin.ext (hp₁.1.trans hp₂.1.symm)
        subst hu; subst hv; subst hcf; subst hcr; subst hcb; subst hcu; rfl
      have hcard : S.card ≤ 4 * c.b ^ c.k * c.mf * c.mb * c.mf := by
        have hle := Finset.card_le_card_of_injOn f1 (fun _ _ ↦ Finset.mem_univ _) hinj
        have hc : Fintype.card (Bool × Bool × Fin (c.b ^ c.k) × Fin c.mf × Fin c.mb × Fin c.mf) =
            4 * c.b ^ c.k * c.mf * c.mb * c.mf := by
          simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
        exact le_trans hle (by rw [Finset.card_univ]; exact le_of_eq hc)
      have hcard_r : (S.card : ℝ) ≤
          4 * ((c.b ^ c.k : ℕ) : ℝ) * (c.mf : ℝ) * (c.mb : ℝ) * (c.mf : ℝ) := by
        exact_mod_cast hcard
      have hr_pos : (0 : ℝ) < (c.r : ℝ) := by have := c.hr_pos; positivity
      have hM_r : (c.r : ℝ) * ((c.b ^ c.k : ℕ) : ℝ) ≤ (c.n : ℝ) := by exact_mod_cast c.hM_le
      have hbk_le : ((c.b ^ c.k : ℕ) : ℝ) / (c.n : ℝ) ≤ 1 / (c.r : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hr_pos]; linarith
      calc
        (S.card : ℝ) * ((B / (c.n : ℝ)) / (c.copies : ℝ))
          ≤ (4 * ((c.b ^ c.k : ℕ) : ℝ) * (c.mf : ℝ) * (c.mb : ℝ) * (c.mf : ℝ)) *
              ((B / (c.n : ℝ)) / (c.copies : ℝ)) := mul_le_mul_of_nonneg_right hcard_r hw_nonneg
        _ = (4 * B / (c.mr : ℝ)) * (((c.b ^ c.k : ℕ) : ℝ) / (c.n : ℝ)) := by
            rw [hcop_eq]; field_simp
        _ ≤ (4 * B / (c.mr : ℝ)) * (1 / (c.r : ℝ)) :=
            mul_le_mul_of_nonneg_left hbk_le (by positivity)
        _ = 4 * B / ((c.r : ℝ) * (c.mr : ℝ)) := by ring
        _ ≤ 1 := (div_le_one (mul_pos hr_pos hmr_pos)).mpr hmr_cap
    · by_cases h2 : t.val < c.len0 + c.len1 + c.len2
      · let t' := t.val - (c.len0 + c.len1)
        let i := t' / c.digitLen
        have hi : i < c.k := Nat.div_lt_of_lt_mul (by
          have hlt : t' < c.k * c.digitLen := by
            rw [c.len2_eq] at h2; dsimp only [t']; omega
          rwa [Nat.mul_comm])
        let j := c.k - 1 - i
        have hj : j < c.k :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt c.hk Nat.one_pos)
        have hb_pos : 0 < c.b := by have := c.hb; omega
        have hbj_pos : 0 < c.b ^ j := Nat.pow_pos hb_pos
        have hbj1_pos : 0 < c.b ^ (j + 1) := Nat.pow_pos hb_pos
        have hM_eq : c.M = (c.r * c.b ^ (c.k - (j + 1))) * c.b ^ (j + 1) := by
          rw [c.M_eq, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hj]
        let f2 : c.Tuple → Bool × Bool × Fin (c.r * c.b ^ (c.k - (j + 1))) ×
            Fin (c.b ^ j) × Fin c.mf × Fin c.mr × Fin c.mf :=
          fun q ↦ (decide (q.1.val < c.M), decide (q.2.1.val < c.M),
            ⟨c.foldIdx q.1 / c.b ^ (j + 1), by
              rw [Nat.div_lt_iff_lt_mul hbj1_pos, ← hM_eq]; exact c.foldIdx_lt_M q.1⟩,
            ⟨c.foldIdx q.2.1 % c.b ^ j, Nat.mod_lt _ hbj_pos⟩,
            q.2.2.1, q.2.2.2.1, q.2.2.2.2.2)
        have hinj : Set.InjOn f2 S := by
          intro q₁ hq₁ q₂ hq₂ heq
          have hp₁ := c.block2_use_props h0 h1 h2 (Finset.mem_filter.mp hq₁).2
          have hp₂ := c.block2_use_props h0 h1 h2 (Finset.mem_filter.mp hq₂).2
          rcases q₁ with ⟨u₁, v₁, cf₁, cr₁, cb₁, cu₁⟩
          rcases q₂ with ⟨u₂, v₂, cf₂, cr₂, cb₂, cu₂⟩
          dsimp only [f2] at heq
          have hbu : decide (u₁.val < c.M) = decide (u₂.val < c.M) := congrArg Prod.fst heq
          have hbv : decide (v₁.val < c.M) = decide (v₂.val < c.M) := congrArg (fun z ↦ z.2.1) heq
          have hdivu : c.foldIdx u₁ / c.b ^ (j + 1) = c.foldIdx u₂ / c.b ^ (j + 1) :=
            congrArg (fun z ↦ z.2.2.1.val) heq
          have hmodv : c.foldIdx v₁ % c.b ^ j = c.foldIdx v₂ % c.b ^ j :=
            congrArg (fun z ↦ z.2.2.2.1.val) heq
          have hcf : cf₁ = cf₂ := congrArg (fun z ↦ z.2.2.2.2.1) heq
          have hcr : cr₁ = cr₂ := congrArg (fun z ↦ z.2.2.2.2.2.1) heq
          have hcu : cu₁ = cu₂ := congrArg (fun z ↦ z.2.2.2.2.2.2) heq
          have hfu : c.foldIdx u₁ = c.foldIdx u₂ := by
            rw [← Nat.div_add_mod (c.foldIdx u₁) (c.b ^ (j + 1)),
              ← Nat.div_add_mod (c.foldIdx u₂) (c.b ^ (j + 1)),
              hdivu, hp₁.2.1.trans hp₂.2.1.symm]
          have hfv : c.foldIdx v₁ = c.foldIdx v₂ := by
            rw [← Nat.div_add_mod (c.foldIdx v₁) (c.b ^ j),
              ← Nat.div_add_mod (c.foldIdx v₂) (c.b ^ j),
              hp₁.2.2.trans hp₂.2.2.symm, hmodv]
          have hu : u₁ = u₂ := c.eq_of_foldIdx_eq hfu hbu
          have hv : v₁ = v₂ := c.eq_of_foldIdx_eq hfv hbv
          have hcb : cb₁ = cb₂ := Fin.ext (hp₁.1.trans hp₂.1.symm)
          subst hu; subst hv; subst hcf; subst hcr; subst hcb; subst hcu; rfl
        have hpow_prod : c.r * c.b ^ (c.k - (j + 1)) * c.b ^ j = c.r * c.b ^ (c.k - 1) := by
          rw [Nat.mul_assoc, ← Nat.pow_add]
          congr 2; omega
        have hcard : S.card ≤ 4 * (c.r * c.b ^ (c.k - 1)) * c.mf * c.mr * c.mf := by
          have hle := Finset.card_le_card_of_injOn f2 (fun _ _ ↦ Finset.mem_univ _) hinj
          have hc : Fintype.card (Bool × Bool × Fin (c.r * c.b ^ (c.k - (j + 1))) ×
              Fin (c.b ^ j) × Fin c.mf × Fin c.mr × Fin c.mf) =
              4 * (c.r * c.b ^ (c.k - 1)) * c.mf * c.mr * c.mf := by
            simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
            have : 2 * (2 * (c.r * c.b ^ (c.k - (j + 1)) * (c.b ^ j * (c.mf * (c.mr * c.mf))))) =
                4 * (c.r * c.b ^ (c.k - (j + 1)) * c.b ^ j) * c.mf * c.mr * c.mf := by ring
            rw [this, hpow_prod]
          exact le_trans hle (by rw [Finset.card_univ]; exact le_of_eq hc)
        have hcard_r : (S.card : ℝ) ≤
            4 * ((c.r * c.b ^ (c.k - 1) : ℕ) : ℝ) * (c.mf : ℝ) * (c.mr : ℝ) * (c.mf : ℝ) := by
          exact_mod_cast hcard
        have hb_r : (0 : ℝ) < (c.b : ℝ) := by exact_mod_cast hb_pos
        have hM_mul : c.b * (c.r * c.b ^ (c.k - 1)) ≤ c.n := by
          have h1m : c.b * (c.r * c.b ^ (c.k - 1)) = c.r * c.b ^ c.k := by
            have hk1 : c.k - 1 + 1 = c.k := Nat.sub_add_cancel c.hk
            calc
              c.b * (c.r * c.b ^ (c.k - 1)) = c.r * (c.b ^ (c.k - 1) * c.b) := by ring
              _ = c.r * c.b ^ (c.k - 1 + 1) := by rw [pow_succ]
              _ = c.r * c.b ^ c.k := by rw [hk1]
          rw [h1m]; exact c.hM_le
        have hM_r : (c.b : ℝ) * ((c.r * c.b ^ (c.k - 1) : ℕ) : ℝ) ≤ (c.n : ℝ) := by
          exact_mod_cast hM_mul
        have hfrac_le : ((c.r * c.b ^ (c.k - 1) : ℕ) : ℝ) / (c.n : ℝ) ≤ 1 / (c.b : ℝ) := by
          rw [div_le_div_iff₀ hn_pos hb_r]; linarith
        calc
          (S.card : ℝ) * ((B / (c.n : ℝ)) / (c.copies : ℝ))
            ≤ (4 * ((c.r * c.b ^ (c.k - 1) : ℕ) : ℝ) * (c.mf : ℝ) * (c.mr : ℝ) * (c.mf : ℝ)) *
                ((B / (c.n : ℝ)) / (c.copies : ℝ)) := mul_le_mul_of_nonneg_right hcard_r hw_nonneg
          _ = (4 * B / (c.mb : ℝ)) * (((c.r * c.b ^ (c.k - 1) : ℕ) : ℝ) / (c.n : ℝ)) := by
              rw [hcop_eq]; field_simp
          _ ≤ (4 * B / (c.mb : ℝ)) * (1 / (c.b : ℝ)) :=
              mul_le_mul_of_nonneg_left hfrac_le (by positivity)
          _ = 4 * B / ((c.b : ℝ) * (c.mb : ℝ)) := by ring
          _ ≤ 1 := (div_le_one (mul_pos hb_r hmb_pos)).mpr hmb_cap
      · let f3 : c.Tuple → Fin c.n × Fin c.mf × Fin c.mr × Fin c.mb :=
          fun q ↦ (q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1)
        have hinj : Set.InjOn f3 S := by
          intro q₁ hq₁ q₂ hq₂ heq
          have hp₁ := c.block3_use_props h0 h1 h2 (Finset.mem_filter.mp hq₁).2
          have hp₂ := c.block3_use_props h0 h1 h2 (Finset.mem_filter.mp hq₂).2
          rcases q₁ with ⟨u₁, v₁, cf₁, cr₁, cb₁, cu₁⟩
          rcases q₂ with ⟨u₂, v₂, cf₂, cr₂, cb₂, cu₂⟩
          dsimp only [f3] at heq
          have hu : u₁ = u₂ := congrArg Prod.fst heq
          have hcf : cf₁ = cf₂ := congrArg (fun z ↦ z.2.1) heq
          have hcr : cr₁ = cr₂ := congrArg (fun z ↦ z.2.2.1) heq
          have hcb : cb₁ = cb₂ := congrArg (fun z ↦ z.2.2.2) heq
          have hv : v₁ = v₂ := hp₁.2.trans hp₂.2.symm
          have hcu : cu₁ = cu₂ := Fin.ext (hp₁.1.trans hp₂.1.symm)
          subst hu; subst hv; subst hcf; subst hcr; subst hcb; subst hcu; rfl
        have hcard : S.card ≤ c.n * c.mf * c.mr * c.mb := by
          have hle := Finset.card_le_card_of_injOn f3 (fun _ _ ↦ Finset.mem_univ _) hinj
          simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc] using hle
        have hcard_r : (S.card : ℝ) ≤ (c.n : ℝ) * (c.mf : ℝ) * (c.mr : ℝ) * (c.mb : ℝ) := by
          exact_mod_cast hcard
        calc
          (S.card : ℝ) * ((B / (c.n : ℝ)) / (c.copies : ℝ))
            ≤ ((c.n : ℝ) * (c.mf : ℝ) * (c.mr : ℝ) * (c.mb : ℝ)) *
                ((B / (c.n : ℝ)) / (c.copies : ℝ)) := mul_le_mul_of_nonneg_right hcard_r hw_nonneg
          _ = B / (c.mf : ℝ) := by rw [hcop_eq]; field_simp
          _ ≤ 1 := (div_le_one hmf_pos).mpr hmf_cap

/-- Master specification for `c.routing B`: feasibility, integrality, exact uniform pair flows,
and exact makespan/average-completion-time bounds. -/
public theorem routing_spec (c : MRConfig) {B : ℝ} (hB : 0 < B)
    (hmf_cap : B ≤ (c.mf : ℝ))
    (hmr_cap : 4 * B ≤ (c.r : ℝ) * (c.mr : ℝ))
    (hmb_cap : 4 * B ≤ (c.b : ℝ) * (c.mb : ℝ)) :
    IsFeasibleRouting (uniformDemand c.n B) (c.routing B) ∧
    UsesSchedule (c.routing B) c.schedule ∧
    IsIntegral (c.routing B) ∧
    (∀ u v, pairFlow (c.routing B) u v = B / (c.n : ℝ)) ∧
    avgCompletionTime (uniformDemand c.n B) (c.routing B) ≤ (c.T : ℝ) := by
  have hn_pos : (0 : ℝ) < (c.n : ℝ) := by have := c.hn; positivity
  have hcop_pos : (0 : ℝ) < (c.copies : ℝ) := by exact_mod_cast c.copies_pos
  have hw_nonneg : 0 ≤ (B / (c.n : ℝ)) / (c.copies : ℝ) := by positivity
  have hnonneg : ∀ P, 0 ≤ c.routing B P := fun P ↦ by
    apply Finset.sum_nonneg; intro q _
    split_ifs
    · exact hw_nonneg
    · exact le_rfl
  have huses : UsesSchedule (c.routing B) c.schedule := by
    intro P hpos t x y huse
    have hex : ∃ q : c.Tuple, P = c.tuplePath q := by
      by_contra hno
      push Not at hno
      have h0 : c.routing B P = 0 := by
        apply Finset.sum_eq_zero; intro q _
        simp [hno q]
      linarith
    rcases hex with ⟨q, rfl⟩
    exact c.mrPath_usesSchedule q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 t x y huse
  have hcap : ∀ t x y, physEdgeFlow (c.routing B) t x y ≤ 1 :=
    c.card_tuples_using_edge (le_of_lt hB) hmf_cap hmr_cap hmb_cap
  have hpair : ∀ u v, pairFlow (c.routing B) u v = B / (c.n : ℝ) := by
    intro u v
    rw [pairFlow_eq_sum]
    dsimp only [routing]
    rw [Finset.sum_comm]
    have hinner : ∀ q : c.Tuple,
        ∑ P : TimePath c.n c.T with P.src = u ∧ P.dst = v,
          (if P = c.tuplePath q then (B / (c.n : ℝ)) / (c.copies : ℝ) else 0) =
        if q.1 = u ∧ q.2.1 = v then (B / (c.n : ℝ)) / (c.copies : ℝ) else 0 := by
      intro q
      have hsrc : (c.tuplePath q).src = q.1 := c.mrPath_src _ _ _ _ _ _
      have hdst : (c.tuplePath q).dst = q.2.1 := c.mrPath_dst _ _ _ _ _ _
      by_cases huv : q.1 = u ∧ q.2.1 = v
      · simp only [huv, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (c.tuplePath q)]
        · simp
        · intro P _ hne; simp [hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hsrc.trans huv.1, hdst.trans huv.2⟩))
      · simp only [huv, ↓reduceIte]
        apply Finset.sum_eq_zero; intro P hP
        rw [Finset.mem_filter] at hP
        have hne : P ≠ c.tuplePath q := fun heq ↦ huv ⟨hsrc.symm.trans (heq ▸ hP.2.1),
          hdst.symm.trans (heq ▸ hP.2.2)⟩
        simp only [hne, ↓reduceIte]
    simp only [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    let e : (Fin c.mf × Fin c.mr × Fin c.mb × Fin c.mf) ↪ c.Tuple :=
      { toFun := fun z ↦ (u, v, z.1, z.2.1, z.2.2.1, z.2.2.2)
        inj' := fun z₁ z₂ h ↦ by
          rcases z₁ with ⟨a1, b1, c1, d1⟩; rcases z₂ with ⟨a2, b2, c2, d2⟩
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨_, _, h1, h2, h3, h4⟩
          subst h1; subst h2; subst h3; subst h4; rfl }
    have hset : (Finset.univ.filter fun q : c.Tuple ↦ q.1 = u ∧ q.2.1 = v) = Finset.univ.map e := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2), ?_⟩
        rcases q with ⟨qu, qv, cf, cr, cb, cu⟩
        dsimp only at h1 h2; subst h1; subst h2; rfl
      · rintro ⟨z, rfl⟩; exact ⟨rfl, rfl⟩
    rw [hset, Finset.card_map]
    have hcard : (Finset.univ : Finset (Fin c.mf × Fin c.mr × Fin c.mb × Fin c.mf)).card =
        c.copies := by
      rw [c.copies_eq]
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      ring
    rw [hcard]
    exact mul_div_cancel₀ _ (ne_of_gt hcop_pos)
  have hfeas : IsFeasibleRouting (uniformDemand c.n B) (c.routing B) :=
    ⟨hnonneg,
     outPhysFlow_le_one_of_usesSchedule hnonneg huses hcap,
     inPhysFlow_le_one_of_usesSchedule hnonneg huses hcap,
     fun u v ↦ by simpa only [uniformDemand_apply] using le_of_eq (hpair u v).symm⟩
  have havg : avgCompletionTime (uniformDemand c.n B) (c.routing B) ≤ (c.T : ℝ) := by
    have htot_pos : 0 < totalDemand (uniformDemand c.n B) := by
      rw [totalDemand_uniformDemand (by have := c.hn; omega) B]; positivity
    exact avgCompletionTime_le_makespan_of_exact hnonneg
      (fun u v ↦ by rw [uniformDemand_apply]; exact hpair u v) htot_pos
  exact ⟨hfeas, huses, isIntegral_of_usesSchedule hnonneg huses, hpair, havg⟩

/-- Every positive-flow path under `c.routing B` is one of the canonical paths `c.tuplePath q`. -/
public theorem routing_support (c : MRConfig) {B : ℝ} {P : TimePath c.n c.T}
    (hpos : 0 < c.routing B P) : ∃ q : c.Tuple, P = c.tuplePath q := by
  by_contra hno
  push Not at hno
  have h0 : c.routing B P = 0 := by
    apply Finset.sum_eq_zero; intro q _; simp [hno q]
  linarith

end MRConfig

/-! ### Lemma S4.2 Upper Bound (`0 < B ≤ 2`) -/

/-- Mixed-radix configuration for the small-bandwidth regime `0 < B ≤ 2` (`b = 2, r = 1`). -/
@[expose] public def smallBConfig (n : ℕ) (hn : 2 ≤ n) : MRConfig where
  n := n
  b := 2
  k := Nat.log 2 n
  r := 1
  mf := 2
  mr := 8
  mb := 4
  hn := hn
  hb := le_rfl
  hk := by
    have h1 : 1 = Nat.log 2 2 := by
      have := Nat.log_pow (b := 2) (by omega) 1
      simpa using this.symm
    rw [h1]
    exact Nat.log_mono_right hn
  hr_pos := le_rfl
  hr_lt := by omega
  hM_le := by
    rw [Nat.one_mul]
    exact Nat.pow_log_le_self 2 (by omega)
  hn_lt := by
    rw [Nat.one_mul, ← pow_succ']
    exact Nat.lt_pow_succ_log_self (by omega) n
  hmf := by omega
  hmr := by omega
  hmb := by omega

/-- Makespan of `smallBConfig n hn` is `4 * Nat.log 2 n + 4 ≤ 8 * Real.logb 2 n`. -/
public theorem smallBConfig_T_le {n : ℕ} (hn : 2 ≤ n) :
    ((smallBConfig n hn).T : ℝ) ≤ 8 * Real.logb 2 (n : ℝ) := by
  have hk_ge : 1 ≤ Nat.log 2 n := (smallBConfig n hn).hk
  have hT_eq : (smallBConfig n hn).T = 4 * Nat.log 2 n + 4 := by
    rw [MRConfig.T_eq, MRConfig.len0_eq, MRConfig.len1_eq, MRConfig.len2_eq, MRConfig.len3_eq,
      MRConfig.digitLen_eq]
    dsimp only [smallBConfig]
    ring
  have hpow_le : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n) := by positivity
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hpow_le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hmono
    exact hmono
  have hk_r : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hk_ge
  rw [hT_eq]
  push_cast
  linarith

/-- **Lemma S4.2 (Upper Bound, `main.tex:897`)**: for every `2 ≤ n` and `0 < B ≤ 2`, there is
a connection schedule of makespan `≤ 8 * log₂ n` supporting an integral feasible routing for
`uniformDemand n B` with exact uniform pair flows and average completion time `≤ 8 * log₂ n`. -/
public theorem uniform_small_B_upper {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B) (hB2 : B ≤ 2) :
    let c := smallBConfig n hn
    IsFeasibleRouting (uniformDemand n B) (c.routing B) ∧
    UsesSchedule (c.routing B) c.schedule ∧
    IsIntegral (c.routing B) ∧
    (∀ u v, pairFlow (c.routing B) u v = B / (n : ℝ)) ∧
    (c.T : ℝ) ≤ 8 * Real.logb 2 (n : ℝ) ∧
    avgCompletionTime (uniformDemand n B) (c.routing B) ≤ 8 * Real.logb 2 (n : ℝ) := by
  let c := smallBConfig n hn
  have hspec := c.routing_spec hB (by dsimp only [c, smallBConfig]; norm_num; linarith)
    (by dsimp only [c, smallBConfig]; norm_num; linarith)
    (by dsimp only [c, smallBConfig]; norm_num; linarith)
  have hT := smallBConfig_T_le hn
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hT, le_trans hspec.2.2.2.2 hT⟩

/-! ### Lemma S4.3 Upper Bound (`2 ≤ B ≤ n`) -/

/-- Mixed-radix configuration for the medium-bandwidth regime `2 ≤ B ≤ n`, with base
`b = ⌊B⌋` and top radix `r = n / b ^ (Nat.log b n)`. -/
@[expose] public noncomputable def midBConfig (n : ℕ) (B : ℝ)
    (hn : 2 ≤ n) (hB2 : 2 ≤ B) (hBn : B ≤ (n : ℝ)) : MRConfig where
  n := n
  b := Nat.floor B
  k := Nat.log (Nat.floor B) n
  r := n / (Nat.floor B) ^ (Nat.log (Nat.floor B) n)
  mf := Nat.ceil B
  mr := Nat.ceil (4 * B / ((n / (Nat.floor B) ^ (Nat.log (Nat.floor B) n) : ℕ) : ℝ))
  mb := Nat.ceil (4 * B / ((Nat.floor B : ℕ) : ℝ))
  hn := hn
  hb := Nat.le_floor (by exact_mod_cast hB2)
  hk := by
    have hb2 : 2 ≤ Nat.floor B := Nat.le_floor (by exact_mod_cast hB2)
    have hbn : Nat.floor B ≤ n := Nat.floor_le_of_le hBn
    have h1 : 1 = Nat.log (Nat.floor B) (Nat.floor B) := by
      have := Nat.log_pow (b := Nat.floor B) (by omega) 1
      simpa using this.symm
    rw [h1]
    exact Nat.log_mono_right hbn
  hr_pos := by
    have hb2 : 2 ≤ Nat.floor B := Nat.le_floor (by exact_mod_cast hB2)
    have hpow : (Nat.floor B) ^ (Nat.log (Nat.floor B) n) ≤ n :=
      Nat.pow_log_le_self _ (by omega)
    have hpow_pos : 0 < (Nat.floor B) ^ (Nat.log (Nat.floor B) n) := Nat.pow_pos (by omega)
    exact (Nat.le_div_iff_mul_le hpow_pos).mpr (by simpa using hpow)
  hr_lt := by
    have hb2 : 2 ≤ Nat.floor B := Nat.le_floor (by exact_mod_cast hB2)
    have hpow_pos : 0 < (Nat.floor B) ^ (Nat.log (Nat.floor B) n) := Nat.pow_pos (by omega)
    rw [Nat.div_lt_iff_lt_mul hpow_pos, Nat.mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by omega) n
  hM_le := Nat.div_mul_le_self n _
  hn_lt := by
    have hb2 : 2 ≤ Nat.floor B := Nat.le_floor (by exact_mod_cast hB2)
    have hpow : (Nat.floor B) ^ (Nat.log (Nat.floor B) n) ≤ n :=
      Nat.pow_log_le_self _ (by omega)
    have hpow_pos : 0 < (Nat.floor B) ^ (Nat.log (Nat.floor B) n) := Nat.pow_pos (by omega)
    set d := (Nat.floor B) ^ (Nat.log (Nat.floor B) n)
    have hr1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le hpow_pos).mpr (by simpa using hpow)
    have hdm : n = (n / d) * d + n % d := by rw [Nat.mul_comm]; exact (Nat.div_add_mod n d).symm
    have hmod : n % d < d := Nat.mod_lt n hpow_pos
    have hd_le : d ≤ (n / d) * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  hmf := by
    have : 0 < Nat.ceil B := Nat.ceil_pos.mpr (by linarith)
    omega
  hmr := by
    have hb2 : 2 ≤ Nat.floor B := Nat.le_floor (by exact_mod_cast hB2)
    have hpow : (Nat.floor B) ^ (Nat.log (Nat.floor B) n) ≤ n :=
      Nat.pow_log_le_self _ (by omega)
    have hpow_pos : 0 < (Nat.floor B) ^ (Nat.log (Nat.floor B) n) := Nat.pow_pos (by omega)
    have hr_pos : 0 < n / (Nat.floor B) ^ (Nat.log (Nat.floor B) n) :=
      (Nat.le_div_iff_mul_le hpow_pos).mpr (by simpa using hpow)
    have hpos : 0 < 4 * B / ((n / (Nat.floor B) ^ (Nat.log (Nat.floor B) n) : ℕ) : ℝ) := by
      positivity
    have : 0 < Nat.ceil (4 * B / ((n / (Nat.floor B) ^ (Nat.log (Nat.floor B) n) : ℕ) : ℝ)) :=
      Nat.ceil_pos.mpr hpos
    omega
  hmb := by
    have hb2 : 2 ≤ Nat.floor B := Nat.le_floor (by exact_mod_cast hB2)
    have hpos : 0 < 4 * B / ((Nat.floor B : ℕ) : ℝ) := by positivity
    have : 0 < Nat.ceil (4 * B / ((Nat.floor B : ℕ) : ℝ)) := Nat.ceil_pos.mpr hpos
    omega

/-- Makespan of `midBConfig n B hn hB2 hBn` is at most `26 * B * log₂ n / log₂ B`. -/
public theorem midBConfig_T_le {n : ℕ} {B : ℝ}
    (hn : 2 ≤ n) (hB2 : 2 ≤ B) (hBn : B ≤ (n : ℝ)) :
    ((midBConfig n B hn hB2 hBn).T : ℝ) ≤
      26 * (B * Real.logb 2 (n : ℝ) / Real.logb 2 B) := by
  let c := midBConfig n B hn hB2 hBn
  have hb_ge : 2 ≤ c.b := c.hb
  have hb_r_ge : (2 : ℝ) ≤ (c.b : ℝ) := by exact_mod_cast hb_ge
  have hb_le_B : (c.b : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hB_lt_b1 : B < (c.b : ℝ) + 1 := Nat.lt_floor_add_one B
  have hr_pos : (0 : ℝ) < (c.r : ℝ) := by have := c.hr_pos; positivity
  have hr_le_B : (c.r : ℝ) ≤ B := by
    have : (c.r : ℝ) < (c.b : ℝ) := by exact_mod_cast c.hr_lt
    linarith
  have hk_ge : (1 : ℝ) ≤ (c.k : ℝ) := by exact_mod_cast c.hk
  have hmf_lt : (c.mf : ℝ) < B + 1 := Nat.ceil_lt_add_one (by linarith)
  have hmr_lt : (c.mr : ℝ) < 4 * B / (c.r : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmb_lt : (c.mb : ℝ) < 4 * B / (c.b : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlen1_le : (c.len1 : ℝ) ≤ 5 * B := by
    rw [c.len1_eq]
    have hr1 : ((c.r - 1 : ℕ) : ℝ) ≤ (c.r : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    calc
      ((c.mr * (c.r - 1) : ℕ) : ℝ)
        = (c.mr : ℝ) * ((c.r - 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (c.mr : ℝ) * (c.r : ℝ) := mul_le_mul_of_nonneg_left hr1 (Nat.cast_nonneg _)
      _ ≤ (4 * B / (c.r : ℝ) + 1) * (c.r : ℝ) :=
          mul_le_mul_of_nonneg_right (le_of_lt hmr_lt) (le_of_lt hr_pos)
      _ = 4 * B + (c.r : ℝ) := by field_simp
      _ ≤ 5 * B := by linarith
  have hdig_le : (c.digitLen : ℝ) ≤ 5 * B := by
    rw [c.digitLen_eq]
    have hb1 : ((c.b - 1 : ℕ) : ℝ) ≤ (c.b : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    calc
      ((c.mb * (c.b - 1) : ℕ) : ℝ)
        = (c.mb : ℝ) * ((c.b - 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (c.mb : ℝ) * (c.b : ℝ) := mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)
      _ ≤ (4 * B / (c.b : ℝ) + 1) * (c.b : ℝ) :=
          mul_le_mul_of_nonneg_right (le_of_lt hmb_lt) (by positivity)
      _ = 4 * B + (c.b : ℝ) := by field_simp
      _ ≤ 5 * B := by linarith
  have hT_le_kB : (c.T : ℝ) ≤ 13 * (c.k : ℝ) * B := by
    have hT_cast : (c.T : ℝ) =
        (c.mf : ℝ) + (c.len1 : ℝ) + (c.k : ℝ) * (c.digitLen : ℝ) + (c.mf : ℝ) := by
      rw [c.T_eq, c.len0_eq, c.len2_eq, c.len3_eq]
      push_cast; ring
    have h2 : (c.k : ℝ) * (c.digitLen : ℝ) ≤ (c.k : ℝ) * (5 * B) :=
      mul_le_mul_of_nonneg_left hdig_le (Nat.cast_nonneg _)
    rw [hT_cast]
    nlinarith
  have hB_le_sq : B ≤ (c.b : ℝ) ^ (2 : ℕ) := by nlinarith
  have hlogB_pos : 0 < Real.logb 2 B := by
    have h1 : Real.logb 2 2 ≤ Real.logb 2 B :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hB2
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
    linarith
  have hlogB_le : Real.logb 2 B ≤ 2 * Real.logb 2 (c.b : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hB_le_sq
    rw [Real.logb_pow] at h1
    push_cast at h1
    exact h1
  have hbk_le_n : ((c.b : ℝ) ^ c.k) ≤ (n : ℝ) := by
    have h1 : c.b ^ c.k ≤ n := by
      calc
        c.b ^ c.k ≤ c.r * c.b ^ c.k := Nat.le_mul_of_pos_left _ c.hr_pos
        _ ≤ n := c.hM_le
    exact_mod_cast h1
  have hk_logb : (c.k : ℝ) * Real.logb 2 (c.b : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpos : (0 : ℝ) < (c.b : ℝ) ^ c.k := by positivity
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hbk_le_n
    rw [Real.logb_pow] at h1
    exact h1
  have hk_le : (c.k : ℝ) ≤ 2 * (Real.logb 2 (n : ℝ) / Real.logb 2 B) := by
    have h1 : (c.k : ℝ) * Real.logb 2 B ≤ 2 * Real.logb 2 (n : ℝ) := by
      have h2 : (c.k : ℝ) * Real.logb 2 B ≤ (c.k : ℝ) * (2 * Real.logb 2 (c.b : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogB_le (Nat.cast_nonneg _)
      linarith
    rw [mul_div_assoc', le_div_iff₀ hlogB_pos]
    linarith
  calc
    (c.T : ℝ) ≤ 13 * (c.k : ℝ) * B := hT_le_kB
    _ ≤ 13 * (2 * (Real.logb 2 (n : ℝ) / Real.logb 2 B)) * B := by
        have hB0 : 0 ≤ B := by linarith
        nlinarith
    _ = 26 * (B * Real.logb 2 (n : ℝ) / Real.logb 2 B) := by ring

/-- **Lemma S4.3 (Upper Bound, `main.tex:930`)**: for every `2 ≤ n` and `2 ≤ B ≤ n`,
`midBConfig n B hn hB2 hBn` yields a connection schedule of makespan
`≤ 26 * B * log₂ n / log₂ B` supporting an integral feasible routing for `uniformDemand n B`
with exact uniform pair flows and average completion time `≤ 26 * B * log₂ n / log₂ B`. -/
public theorem uniform_mid_B_upper {n : ℕ} {B : ℝ}
    (hn : 2 ≤ n) (hB2 : 2 ≤ B) (hBn : B ≤ (n : ℝ)) :
    let c := midBConfig n B hn hB2 hBn
    IsFeasibleRouting (uniformDemand n B) (c.routing B) ∧
    UsesSchedule (c.routing B) c.schedule ∧
    IsIntegral (c.routing B) ∧
    (∀ u v, pairFlow (c.routing B) u v = B / (n : ℝ)) ∧
    (c.T : ℝ) ≤ 26 * (B * Real.logb 2 (n : ℝ) / Real.logb 2 B) ∧
    avgCompletionTime (uniformDemand n B) (c.routing B) ≤
      26 * (B * Real.logb 2 (n : ℝ) / Real.logb 2 B) := by
  let c := midBConfig n B hn hB2 hBn
  have hB : 0 < B := by linarith
  have hmf_cap : B ≤ (c.mf : ℝ) := Nat.le_ceil B
  have hr_pos : (0 : ℝ) < (c.r : ℝ) := by have := c.hr_pos; positivity
  have hb_pos : (0 : ℝ) < (c.b : ℝ) := by have := c.hb; positivity
  have hmr_cap : 4 * B ≤ (c.r : ℝ) * (c.mr : ℝ) := by
    have h1 : 4 * B / (c.r : ℝ) ≤ (c.mr : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀' hr_pos).mp h1
  have hmb_cap : 4 * B ≤ (c.b : ℝ) * (c.mb : ℝ) := by
    have h1 : 4 * B / (c.b : ℝ) ≤ (c.mb : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀' hb_pos).mp h1
  have hspec := c.routing_spec hB hmf_cap hmr_cap hmb_cap
  have hT := midBConfig_T_le hn hB2 hBn
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hT, le_trans hspec.2.2.2.2 hT⟩

end

end Papers.arxiv_2511_12854
