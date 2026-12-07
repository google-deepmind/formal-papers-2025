module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.BinarySearchAlg

import all Papers.arxiv_2507_19290.BinarySearchAlg
import all Papers.arxiv_2507_19290.CoarseSketching
import all Papers.arxiv_2507_19290.HutchinsonSketching
import all Papers.arxiv_2507_19290.QueryModel
import all Papers.arxiv_2507_19290.TwoSidedSimParams
import all Papers.arxiv_2507_19290.TwoSidedSimulation

/-!
# Binary Search Execution Trace Equivalence

Proves that executing `binSearchAlg` on `ω : BinarySearchSpace F ε δ` and matrix `A` matches the
idealized binary-search state machine `binSearchIdealLoop` (`binSearchAlg_run_eq_ideal`,
`binSearchAlg_run_le_one`), decoupling the query-transcript simulation from the probabilistic
window-invariant analysis of `\label{thm:robust}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. Idealized Binary Search Loop and Execution Correspondence -/

section Trace

/-- Idealized binary-search loop state evaluated directly on `k_init`, checking sketch `sketch`,
and pre-computed candidate outputs `B_cand z = (twoSidedSimAlg ... (M_z z)).run (ω.2.2 z) A`. -/
def binSearchIdealLoop {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ)
    (k_init : Bool × ℤ) (A : Matrix (Fin n) (Fin n) ℝ)
    (sketch : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (B_cand : Fin (binSearchMaxIdx F ε + 1) → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → (Bool × ℕ × ℕ) × (Bool × Matrix (Fin n) (Fin n) ℝ)
  | 0 => ((true, 0, binSearchMaxIdx F ε), (false, 0))
  | t + 1 =>
    let st := binSearchIdealLoop F ε δ k_init A sketch B_cand t
    let w := st.1; let best := st.2
    if !w.1 then st
    else
      let z := binSearchMid w.2.1 w.2.2 (binSearchMaxIdx F ε)
      let M_z := binSearchBound F ε k_init z.1
      let B_z := B_cand z
      let ok : Bool := by
        classical
        exact decide ((open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_z * sketch‖) ≤
          (3 + ε / 6) * M_z)
      let best' : Bool × Matrix (Fin n) (Fin n) ℝ :=
        if ok then
          if !best.1 then (true, B_z)
          else if (open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_z * sketch‖) <
              (open scoped Matrix.Norms.Frobenius in ‖A * sketch - best.2 * sketch‖) then
            (true, B_z)
          else best
        else best
      (binSearchNextWin (binSearchMaxIdx F ε) w ok, best')

/-- Base case `t = 0` of `binSearchIdealLoop`. -/
lemma binSearchIdealLoop_zero {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ)
    (k_init : Bool × ℤ) (A : Matrix (Fin n) (Fin n) ℝ)
    (sketch : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (B_cand : Fin (binSearchMaxIdx F ε + 1) → Matrix (Fin n) (Fin n) ℝ) :
    binSearchIdealLoop F ε δ k_init A sketch B_cand 0 =
      ((true, 0, binSearchMaxIdx F ε), (false, 0)) := by rfl

/-- Step case `t + 1` of `binSearchIdealLoop`. -/
lemma binSearchIdealLoop_succ {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ)
    (k_init : Bool × ℤ) (A : Matrix (Fin n) (Fin n) ℝ)
    (sketch : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ)
    (B_cand : Fin (binSearchMaxIdx F ε + 1) → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    binSearchIdealLoop F ε δ k_init A sketch B_cand (t + 1) =
      let st := binSearchIdealLoop F ε δ k_init A sketch B_cand t
      let w := st.1; let best := st.2
      if !w.1 then st
      else
        let z := binSearchMid w.2.1 w.2.2 (binSearchMaxIdx F ε)
        let M_z := binSearchBound F ε k_init z.1
        let B_z := B_cand z
        let ok : Bool := by
          classical
          exact decide ((open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_z * sketch‖) ≤
            (3 + ε / 6) * M_z)
        let best' : Bool × Matrix (Fin n) (Fin n) ℝ :=
          if ok then
            if !best.1 then (true, B_z)
            else if (open scoped Matrix.Norms.Frobenius in ‖A * sketch - B_z * sketch‖) <
                (open scoped Matrix.Norms.Frobenius in ‖A * sketch - best.2 * sketch‖) then
              (true, B_z)
            else best
          else best
        (binSearchNextWin (binSearchMaxIdx F ε) w ok, best') := by rfl

private lemma step_congr {n m : ℕ} {Ω Out : Type*} (alg : AdaptiveMatvecAlg n m Ω Out)
    (ω : Ω) {j₁ j₂ : ℕ} (hj : j₁ = j₂) (h1 : j₁ < m) (h2 : j₂ < m)
    (p₁ : Fin j₁ → Fin n → ℝ) (p₂ : Fin j₂ → Fin n → ℝ)
    (hp : ∀ a : Fin j₁, p₁ a = p₂ ⟨a.1, hj ▸ a.isLt⟩) :
    alg.step ⟨j₁, h1⟩ ω p₁ = alg.step ⟨j₂, h2⟩ ω p₂ := by
  subst hj; congr 1; exact funext hp

private lemma binSearchWindowAt_prefix_eq {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (ω : BinarySearchSpace F ε δ)
    (k_init : Bool × ℤ) (W_chk : Matrix (Fin n) (Fin (binSearchCheckCols F ε δ)) ℝ) :
    ∀ (t : ℕ) {k₁ k₂ : ℕ}
      (hk₁0 : coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ ≤ k₁)
      (hk₂0 : coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ ≤ k₂)
      (hk₁ : coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
        t * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) ≤ k₁)
      (hk₂ : coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
        t * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) ≤ k₂)
      (p₁ : Fin k₁ → Fin n → ℝ) (p₂ : Fin k₂ → Fin n → ℝ)
      (_hagree : ∀ i (hi : i < coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
        t * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)),
        p₁ ⟨i, lt_of_lt_of_le hi hk₁⟩ = p₂ ⟨i, lt_of_lt_of_le hi hk₂⟩),
      binSearchWindowAt F hF ε δ ω k_init W_chk hk₁0 p₁ t hk₁ =
        binSearchWindowAt F hF ε δ ω k_init W_chk hk₂0 p₂ t hk₂
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | t + 1, k₁, k₂, hk₁0, hk₂0, hk₁, hk₂, p₁, p₂, hagree => by
    let q₀ := coarseOptQueries (δ / 2); let ℓ := binSearchCheckCols F ε δ
    let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
    have ih := binSearchWindowAt_prefix_eq F hF ε δ ω k_init W_chk t hk₁0 hk₂0
      (hk₁.trans' (by nlinarith)) (hk₂.trans' (by nlinarith)) p₁ p₂
      (fun i hi ↦ hagree i (lt_of_lt_of_le hi (by nlinarith)))
    simp_rw [binSearchWindowAt_succ]
    rw [ih]
    congr 1
    funext j
    exact hagree (q₀ + ℓ + t * q_sim + j.1) (by
      calc q₀ + ℓ + t * q_sim + j.1 < q₀ + ℓ + t * q_sim + q_sim := Nat.add_lt_add_left j.isLt _
        _ = q₀ + ℓ + (t + 1) * q_sim := by ring)

private lemma binSearchCoreAlg_step_phase2 {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (ω : BinarySearchSpace F ε δ)
    (k : Fin (coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
      binSearchIters F ε * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)))
    (prev : Fin k.1 → Fin n → ℝ)
    (hk0 : ¬ k.1 < coarseOptQueries (δ / 2))
    (hk1 : ¬ k.1 < coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ) :
    let q₀ := coarseOptQueries (δ / 2)
    let ℓ := binSearchCheckCols F ε δ
    let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
    have hq_pos : 0 < q_sim := by
      by_contra h0
      have hq0 : twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) = 0 := by omega
      have hk : k.1 < q₀ + ℓ := calc
        k.1 < q₀ + ℓ + binSearchIters F ε *
            twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) := k.isLt
        _ = q₀ + ℓ := by rw [hq0, mul_zero, add_zero]
      exact hk1 hk
    have hk_ge : q₀ + ℓ ≤ k.1 := by omega
    let t := (k.1 - (q₀ + ℓ)) / q_sim
    let j := (k.1 - (q₀ + ℓ)) % q_sim
    have hdiv_eq : t * q_sim + j = k.1 - (q₀ + ℓ) := by
      dsimp only [t, j]; rw [mul_comm]; exact Nat.div_add_mod _ _
    have ht_bnd : q₀ + ℓ + t * q_sim ≤ k.1 := by omega
    have hj_lt : j < q_sim := Nat.mod_lt _ hq_pos
    let k_init := binSearchInitKey ε
      ((coarseOptAlg F hF (δ / 2)).output ω.1 (extractSub (m := q₀) 0 (by omega) prev))
    let W_chk := matFromCols (extractSub (m := ℓ) q₀ hk_ge prev)
    let w := binSearchWindowAt F hF ε δ ω k_init W_chk hk_ge prev t ht_bnd
    (binSearchCoreAlg F hF ε δ).step k ω prev =
      if !w.1 then (false, 0)
      else
        let z := binSearchMid w.2.1 w.2.2 (binSearchMaxIdx F ε)
        let M_z := binSearchBound F ε k_init z.1
        (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).step ⟨j, hj_lt⟩
          (ω.2.2 z) (fun a ↦ prev ⟨q₀ + ℓ + t * q_sim + a.1, by
            calc q₀ + ℓ + t * q_sim + a.1
                < q₀ + ℓ + t * q_sim + j := Nat.add_lt_add_left a.isLt _
              _ = q₀ + ℓ + (k.1 - (q₀ + ℓ)) := by rw [add_assoc (q₀ + ℓ), hdiv_eq]
              _ = k.1 := by omega⟩) :=
  binSearchCoreAlg_step_phase2_def F hF ε δ ω k prev hk0 hk1

private lemma binSearchCoreAlg_run_eq_ideal {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (ε δ : ℝ) (ω : BinarySearchSpace F ε δ) (A : Matrix (Fin n) (Fin n) ℝ) :
    let alg := binSearchCoreAlg F hF ε δ
    let M_init := (coarseOptAlg F hF (δ / 2)).run ω.1 A
    let k_init := binSearchInitKey ε M_init
    let sketch := scaledRademacherSketch n (binSearchCheckCols F ε δ) fun c r ↦ ω.2.1 (c, r)
    let B_cand (z : Fin (binSearchMaxIdx F ε + 1)) : Matrix (Fin n) (Fin n) ℝ :=
      (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ)
        (binSearchBound F ε k_init z.1)).run (ω.2.2 z) A
    let st := binSearchIdealLoop F ε δ k_init A sketch B_cand (binSearchIters F ε)
    alg.run ω A = if st.2.1 then st.2.2 else (finsetIdx F ⟨0, hF.card_pos⟩).1 := by
  let alg := binSearchCoreAlg F hF ε δ
  let q₀ := coarseOptQueries (δ / 2); let ℓ := binSearchCheckCols F ε δ
  let q_sim := twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)
  let K := binSearchIters F ε; let m := q₀ + ℓ + K * q_sim
  have hphase0 : ∀ (k : ℕ) (hk : k ≤ q₀) (j : Fin k),
      alg.evalPrefix ω A k (by omega) j =
        (coarseOptAlg F hF (δ / 2)).evalPrefix ω.1 A k hk j := by
    intro k; induction k with
    | zero => intro _ j; exact Fin.elim0 j
    | succ k ih =>
      intro hk j
      have ih' := ih (Nat.le_of_succ_le hk)
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [alg.evalPrefix_last, AdaptiveMatvecAlg.evalPrefix_last]
        have hstep : alg.step ⟨k, by omega⟩ ω
            (alg.evalPrefix ω A k (by omega)) = (coarseOptAlg F hF (δ / 2)).step ⟨k, hk⟩ ω.1
            ((coarseOptAlg F hF (δ / 2)).evalPrefix ω.1 A k (Nat.le_of_succ_le hk)) := by
          dsimp only [alg]
          rw [binSearchCoreAlg_step_phase0 F hF ε δ _
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)]
          congr 1; funext a; exact ih' a
        rw [hstep]
      · rw [alg.evalPrefix_castSucc, AdaptiveMatvecAlg.evalPrefix_castSucc]; exact ih' i
  have hans0_eq : extractSub 0 (by omega) (alg.evalAnswers ω A) =
      (coarseOptAlg F hF (δ / 2)).evalAnswers ω.1 A := by
    funext j
    simp only [extractSub_apply, AdaptiveMatvecAlg.evalAnswers_def, zero_add]
    exact (evalPrefix_eq_of_le alg ω A (by omega : q₀ ≤ m) le_rfl j).trans
      (hphase0 q₀ le_rfl j)
  have hM_init : (coarseOptAlg F hF (δ / 2)).output ω.1
      (extractSub 0 (by omega) (alg.evalAnswers ω A)) =
      (coarseOptAlg F hF (δ / 2)).run ω.1 A := by
    rw [hans0_eq, AdaptiveMatvecAlg.run_def]
  let k_init := binSearchInitKey ε ((coarseOptAlg F hF (δ / 2)).run ω.1 A)
  have hphase1 (c : Fin ℓ) : alg.evalAnswers ω A ⟨q₀ + c.1, by
      calc q₀ + c.1 < q₀ + ℓ := Nat.add_lt_add_left c.isLt _
        _ ≤ m := by omega⟩ =
      A *ᵥ fun row ↦ ω.2.1 (c, row) / √(ℓ : ℝ) := by
    have hk_lt : q₀ + c.1 + 1 ≤ m := by
      calc q₀ + c.1 + 1 ≤ q₀ + ℓ := Nat.add_le_add_left c.isLt _
        _ ≤ m := by omega
    have hprefix : alg.evalAnswers ω A ⟨q₀ + c.1, hk_lt⟩ =
        alg.evalPrefix ω A (q₀ + c.1 + 1) hk_lt (Fin.last (q₀ + c.1)) :=
      evalPrefix_eq_of_le alg ω A hk_lt le_rfl (Fin.last (q₀ + c.1))
    rw [hprefix, alg.evalPrefix_last]
    have hstep : alg.step ⟨q₀ + c.1, hk_lt⟩ ω (alg.evalPrefix ω A (q₀ + c.1) (by omega)) =
        (false, fun row ↦ ω.2.1 (c, row) / √(ℓ : ℝ)) := by
      dsimp only [alg]
      have hn0 : ¬ q₀ + c.1 < q₀ := by omega
      have h1 : q₀ + c.1 < q₀ + ℓ := Nat.add_lt_add_left c.isLt _
      rw [binSearchCoreAlg_step_phase1 F hF ε δ _ hn0 h1]
      have hcol : (⟨q₀ + c.1 - q₀, by omega⟩ : Fin ℓ) = c :=
        Fin.ext (Nat.add_sub_cancel_left q₀ c.1)
      congr 1; funext row; rw [hcol]
    rw [hstep]; rfl
  let sketch := scaledRademacherSketch n ℓ fun c r ↦ ω.2.1 (c, r)
  have hW_chk : matFromCols (extractSub q₀ (by omega)
      (alg.evalAnswers ω A)) = A * sketch := by
    have hext : extractSub q₀ (by omega) (alg.evalAnswers ω A) =
        fun c ↦ A *ᵥ fun row ↦ ω.2.1 (c, row) / √(ℓ : ℝ) :=
      funext fun c ↦ hphase1 c
    rw [hext]; exact matFromCols_mulVec_sketch A fun c row ↦ ω.2.1 (c, row)
  let B_cand (z : Fin (binSearchMaxIdx F ε + 1)) : Matrix (Fin n) (Fin n) ℝ :=
    (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ)
      (binSearchBound F ε k_init z.1)).run (ω.2.2 z) A
  have hloop : ∀ (t : ℕ) (ht : t ≤ K),
      let st_alg := binSearchFinalLoop F hF ε δ ω k_init (A * sketch) (alg.evalAnswers ω A) t ht
      let st_id := binSearchIdealLoop F ε δ k_init A sketch B_cand t
      st_alg = st_id ∧
      binSearchWindowAt F hF ε δ ω k_init (A * sketch) (by omega)
        (alg.evalAnswers ω A) t (Nat.add_le_add_left (Nat.mul_le_mul_right q_sim ht) _) =
        st_id.1 := by
    intro t; induction t with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨ih_loop, ih_win⟩ := ih (Nat.le_of_succ_le ht)
      rw [binSearchFinalLoop_succ, binSearchIdealLoop_succ, binSearchWindowAt_succ]
      rw [ih_loop]
      have hwin_eq : binSearchWindowAt F hF ε δ ω k_init (A * sketch)
          (by omega) (alg.evalAnswers ω A) t
          (Nat.add_le_add_left (Nat.mul_le_mul_right q_sim (Nat.le_of_succ_le ht)) _) =
          (binSearchIdealLoop F ε δ k_init A sketch B_cand t).1 := ih_win
      have hwin_eq' : ∀ hk_ge ht0, binSearchWindowAt F hF ε δ ω k_init (A * sketch)
          hk_ge (alg.evalAnswers ω A) t ht0 =
          (binSearchIdealLoop F ε δ k_init A sketch B_cand t).1 := fun _ _ ↦ ih_win
      dsimp only
      rw [hwin_eq' _ _]
      by_cases hstop : (!((binSearchIdealLoop F ε δ k_init A sketch B_cand t).1.1)) = true
      · rw [binSearchFullStep_def, binSearchWinStep_def]
        dsimp only
        simp only [hstop, ↓reduceIte, Prod.mk.eta]
        exact ⟨trivial, trivial⟩
      · let st_t := binSearchIdealLoop F ε δ k_init A sketch B_cand t
        let z := binSearchMid st_t.1.2.1 st_t.1.2.2 (binSearchMaxIdx F ε)
        let M_z := binSearchBound F ε k_init z.1
        let subAlg := twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z
        have hsub : ∀ (j : ℕ) (hj : j ≤ q_sim) (a : Fin j),
            alg.evalAnswers ω A ⟨q₀ + ℓ + t * q_sim + a.1, by
              calc q₀ + ℓ + t * q_sim + a.1 < q₀ + ℓ + t * q_sim + q_sim :=
                    Nat.add_lt_add_left (lt_of_lt_of_le a.isLt hj) _
                _ = q₀ + ℓ + (t + 1) * q_sim := by ring
                _ ≤ m := Nat.add_le_add_left (Nat.mul_le_mul_right q_sim ht) _⟩ =
              subAlg.evalPrefix (ω.2.2 z) A j hj a := by
          intro j; induction j with
          | zero => intro _ a; exact Fin.elim0 a
          | succ j ih_j =>
            intro hj a
            have ih_j' := ih_j (Nat.le_of_succ_le hj)
            refine Fin.lastCases ?_ (fun b ↦ ?_) a
            · simp only [Fin.val_last]
              have hk_idx_lt : q₀ + ℓ + t * q_sim + j < m := by
                calc q₀ + ℓ + t * q_sim + j < q₀ + ℓ + t * q_sim + q_sim :=
                      Nat.add_lt_add_left hj _
                  _ = q₀ + ℓ + (t + 1) * q_sim := by ring
                  _ ≤ m := Nat.add_le_add_left (Nat.mul_le_mul_right q_sim ht) _
              have hpre : alg.evalAnswers ω A ⟨q₀ + ℓ + t * q_sim + j, hk_idx_lt⟩ =
                  alg.evalPrefix ω A (q₀ + ℓ + t * q_sim + j + 1)
                    (Nat.succ_le_of_lt hk_idx_lt) (Fin.last (q₀ + ℓ + t * q_sim + j)) :=
                evalPrefix_eq_of_le alg ω A (Nat.succ_le_of_lt hk_idx_lt) le_rfl
                  (Fin.last (q₀ + ℓ + t * q_sim + j))
              rw [hpre, alg.evalPrefix_last, subAlg.evalPrefix_last]
              have hk_idx_le : q₀ + ℓ + t * q_sim + j ≤ m := Nat.le_of_lt hk_idx_lt
              have hstep_eq : alg.step ⟨q₀ + ℓ + t * q_sim + j, hk_idx_lt⟩ ω
                  (alg.evalPrefix ω A (q₀ + ℓ + t * q_sim + j) hk_idx_le) =
                  subAlg.step ⟨j, hj⟩ (ω.2.2 z)
                    (subAlg.evalPrefix (ω.2.2 z) A j (Nat.le_of_succ_le hj)) := by
                have hk0 : ¬ q₀ + ℓ + t * q_sim + j < q₀ := by omega
                have hk1 : ¬ q₀ + ℓ + t * q_sim + j < q₀ + ℓ := by omega
                have hq_pos : 0 < q_sim := lt_of_le_of_lt (Nat.zero_le j) hj
                have hsub_eq : q₀ + ℓ + t * q_sim + j - (q₀ + ℓ) = j + q_sim * t := by
                  rw [add_assoc (q₀ + ℓ), Nat.add_sub_cancel_left,
                    add_comm (t * q_sim) j, mul_comm t q_sim]
                have hdiv : (q₀ + ℓ + t * q_sim + j - (q₀ + ℓ)) / q_sim = t := by
                  rw [hsub_eq, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt hj, zero_add]
                have hmod : (q₀ + ℓ + t * q_sim + j - (q₀ + ℓ)) % q_sim = j := by
                  rw [hsub_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
                change (binSearchCoreAlg F hF ε δ).step ⟨q₀ + ℓ + t * q_sim + j, hk_idx_lt⟩ ω
                    (alg.evalPrefix ω A (q₀ + ℓ + t * q_sim + j) hk_idx_le) = _
                rw [binSearchCoreAlg_step_phase2 F hF ε δ ω
                  ⟨q₀ + ℓ + t * q_sim + j, hk_idx_lt⟩
                  (alg.evalPrefix ω A (q₀ + ℓ + t * q_sim + j) hk_idx_le) hk0 hk1]
                have hans0_pre : extractSub (m := q₀) 0 (by omega)
                    (alg.evalPrefix ω A (q₀ + ℓ + t * q_sim + j) hk_idx_le) =
                    extractSub (m := q₀) 0 (by omega) (alg.evalAnswers ω A) := by
                  funext x
                  simp only [extractSub_apply, AdaptiveMatvecAlg.evalAnswers_def, zero_add]
                  exact (evalPrefix_eq_of_le alg ω A hk_idx_le le_rfl ⟨x.1, by omega⟩).symm
                have hans1_pre : extractSub (m := ℓ) q₀ (Nat.le_add_right _ _ |>.trans
                      (Nat.le_add_right _ _))
                    (alg.evalPrefix ω A (q₀ + ℓ + t * q_sim + j) hk_idx_le) =
                    extractSub (m := ℓ) q₀ (by omega) (alg.evalAnswers ω A) := by
                  funext x
                  simp only [extractSub_apply, AdaptiveMatvecAlg.evalAnswers_def]
                  exact (evalPrefix_eq_of_le alg ω A hk_idx_le le_rfl ⟨q₀ + x.1, by omega⟩).symm
                have hwin_pre : binSearchWindowAt F hF ε δ ω k_init (A * sketch)
                    (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
                    (alg.evalPrefix ω A (q₀ + ℓ + t * q_sim + j) hk_idx_le) t
                    (Nat.le_add_right _ _) =
                    binSearchWindowAt F hF ε δ ω k_init (A * sketch)
                      (by omega) (alg.evalAnswers ω A) t
                      (Nat.add_le_add_left (Nat.mul_le_mul_right q_sim
                        (Nat.le_of_succ_le ht)) _) :=
                  binSearchWindowAt_prefix_eq F hF ε δ ω k_init (A * sketch) t _ _ _ _ _ _
                    fun i hi ↦ (evalPrefix_eq_of_le alg ω A hk_idx_le le_rfl
                      ⟨i, hi.trans_le (Nat.le_add_right _ _)⟩).symm
                have hwin_pre' : ∀ hk_ge' ht_bnd',
                    binSearchWindowAt F hF ε δ ω
                      (binSearchInitKey ε ((coarseOptAlg F hF (δ / 2)).output ω.1
                        (extractSub (m := q₀) 0 (by omega)
                          (alg.evalPrefix ω A (q₀ + ℓ + t * q_sim + j) hk_idx_le))))
                      (matFromCols (extractSub (m := ℓ) q₀ hk_ge'
                        (alg.evalPrefix ω A (q₀ + ℓ + t * q_sim + j) hk_idx_le))) hk_ge'
                      (alg.evalPrefix ω A (q₀ + ℓ + t * q_sim + j) hk_idx_le)
                      ((q₀ + ℓ + t * q_sim + j - (q₀ + ℓ)) / q_sim) ht_bnd' = st_t.1 := by
                  intro hk_ge' ht_bnd'
                  rw [hans0_pre, hM_init, hans1_pre, hW_chk]
                  simp_rw [hdiv]
                  exact hwin_pre.trans hwin_eq
                have hk_init_pre : binSearchInitKey ε ((coarseOptAlg F hF (δ / 2)).output ω.1
                    (extractSub (m := q₀) 0 (by omega)
                      (alg.evalPrefix ω A (q₀ + ℓ + t * q_sim + j) hk_idx_le))) =
                    k_init := by rw [hans0_pre, hM_init]
                dsimp only
                rw [hwin_pre']
                split_ifs with hbad
                · exact absurd hbad hstop
                rw [hk_init_pre]
                dsimp only [q₀, ℓ, q_sim] at hdiv hmod ⊢
                refine step_congr subAlg (ω.2.2 z) hmod _ hj _ _ fun b ↦ ?_
                have hb_lt : b.1 < j := lt_of_lt_of_eq b.isLt hmod
                refine (evalPrefix_eq_of_le alg ω A hk_idx_le le_rfl _).symm.trans ?_
                rw [← ih_j' ⟨b.1, hb_lt⟩]
                refine congrArg (alg.evalAnswers ω A) (Fin.ext ?_)
                change coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
                    ((coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
                        t * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) + j -
                      (coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ)) /
                        twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ)) *
                      twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) + b.1 =
                  coarseOptQueries (δ / 2) + binSearchCheckCols F ε δ +
                    t * twoSidedSimQueries F (binSearchEps ε) (binSearchDelta F ε δ) + b.1
                rw [hdiv]
              rw [hstep_eq]
            · simp only [Fin.val_castSucc]
              rw [subAlg.evalPrefix_castSucc]
              exact ih_j' b
        have hB_eq : (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ) M_z).output
            (ω.2.2 z) (fun j ↦ alg.evalAnswers ω A ⟨q₀ + ℓ + t * q_sim + j.1, by
              calc q₀ + ℓ + t * q_sim + j.1 < q₀ + ℓ + t * q_sim + q_sim :=
                    Nat.add_lt_add_left j.isLt _
                _ = q₀ + ℓ + (t + 1) * q_sim := by ring
                _ ≤ m := Nat.add_le_add_left (Nat.mul_le_mul_right q_sim ht) _⟩) =
            B_cand z := by
          have hans_t : (fun j : Fin q_sim ↦ alg.evalAnswers ω A ⟨q₀ + ℓ + t * q_sim + j.1, by
              calc q₀ + ℓ + t * q_sim + j.1 < q₀ + ℓ + t * q_sim + q_sim :=
                    Nat.add_lt_add_left j.isLt _
                _ = q₀ + ℓ + (t + 1) * q_sim := by ring
                _ ≤ m := Nat.add_le_add_left (Nat.mul_le_mul_right q_sim ht) _⟩) =
              subAlg.evalAnswers (ω.2.2 z) A :=
            funext fun a ↦ hsub q_sim le_rfl a
          rw [hans_t, ← AdaptiveMatvecAlg.run_def]
        dsimp only [q₀, ℓ, q_sim, B_cand, z, M_z, st_t] at hB_eq
        rw [binSearchFullStep_def, binSearchWinStep_def]
        dsimp only
        have hstop_f : (!((binSearchIdealLoop F ε δ k_init A sketch B_cand t).1.1)) = false :=
          Bool.eq_false_iff.mpr hstop
        simp only [hstop_f, Bool.false_eq_true, ↓reduceIte]
        rw [hB_eq]
        exact ⟨rfl, rfl⟩
  have hfinal := (hloop K le_rfl).1
  rw [AdaptiveMatvecAlg.run_def]
  change (if (binSearchFinalLoop F hF ε δ ω
      (binSearchInitKey ε ((coarseOptAlg F hF (δ / 2)).output ω.1
        (extractSub 0 (by omega) (alg.evalAnswers ω A))))
      (matFromCols (extractSub q₀ (by omega) (alg.evalAnswers ω A)))
      (alg.evalAnswers ω A) K le_rfl).2.1 then
    (binSearchFinalLoop F hF ε δ ω
      (binSearchInitKey ε ((coarseOptAlg F hF (δ / 2)).output ω.1
        (extractSub 0 (by omega) (alg.evalAnswers ω A))))
      (matFromCols (extractSub q₀ (by omega) (alg.evalAnswers ω A)))
      (alg.evalAnswers ω A) K le_rfl).2.2
    else (finsetIdx F ⟨0, hF.card_pos⟩).1) = _
  rw [hM_init, hW_chk, hfinal]
  rfl

/-- Execution of `binSearchAlg` agrees with `binSearchIdealLoop` when `2 ≤ |F|`. -/
theorem binSearchAlg_run_eq_ideal {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (h2 : 2 ≤ F.card) (ε δ : ℝ) (ω : BinarySearchSpace F ε δ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    let M_init := (coarseOptAlg F hF (δ / 2)).run ω.1 A
    let k_init := binSearchInitKey ε M_init
    let sketch := scaledRademacherSketch n (binSearchCheckCols F ε δ) fun c r ↦ ω.2.1 (c, r)
    let B_cand (z : Fin (binSearchMaxIdx F ε + 1)) : Matrix (Fin n) (Fin n) ℝ :=
      (twoSidedSimAlg F hF (binSearchEps ε) (binSearchDelta F ε δ)
        (binSearchBound F ε k_init z.1)).run (ω.2.2 z) A
    let st := binSearchIdealLoop F ε δ k_init A sketch B_cand (binSearchIters F ε)
    (binSearchAlg F hF ε δ).run ω A =
      if st.2.1 then st.2.2 else (finsetIdx F ⟨0, hF.card_pos⟩).1 := by
  have h1 : ¬ F.card ≤ 1 := by omega
  rw [binSearchAlg_of_one_lt_card F hF ε δ h1, AdaptiveMatvecAlg.run_castQueries]
  exact binSearchCoreAlg_run_eq_ideal F hF ε δ ω A

/-- When `|F| ≤ 1`, `binSearchAlg` returns the unique element of `F` in `0` queries. -/
theorem binSearchAlg_run_le_one {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ))
    (hF : F.Nonempty) (h1 : F.card ≤ 1) (ε δ : ℝ) (ω : BinarySearchSpace F ε δ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (binSearchAlg F hF ε δ).run ω A = (finsetIdx F ⟨0, hF.card_pos⟩).1 := by
  rw [binSearchAlg_of_card_le_one F hF ε δ h1, AdaptiveMatvecAlg.run_castQueries,
    AdaptiveMatvecAlg.run_def]

end Trace

end Papers.arxiv_2507_19290
