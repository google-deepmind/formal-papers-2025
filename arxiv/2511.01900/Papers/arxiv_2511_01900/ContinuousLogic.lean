module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Boris Zilber (B. Zilber), "Dirac - von Neumann axioms in the setting of Continuous
Model Theory", arXiv:2511.01900, https://arxiv.org/abs/2511.01900. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2511_01900.Ultraproduct

import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous Logic Formulas and Łoś Approximation Theorem (`arXiv:2511.01900`)

Formalizes the Continuous Logic syntax `CLFormula` over `(ℋ^Def, O)` (atomic continuous
predicates, variable reindexing, continuous connectives, bounded-window integration quantifiers,
compactly supported integral kernel operators `compactKernelOp`, and Weyl operators `weylU`,
`weylV`), continuous and discrete semantics `evalCont` and `evalDisc`, uniform convergence on
bounded coordinate boxes `tendsto_evalDisc_uniform_on_boxes`, Theorem 1
ultraproduct sentence approximation, and joint non-vacuity witnesses under standard Lean axioms,
following Section 4 (`afterDaxioms.tex`, lines 624–627, 747–783).
-/

public section

namespace Papers.arxiv_2511_01900

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### 1. Continuous Logic Syntax and Semantics over `(ℋ^Def, O)` -/

/-- Syntax of Continuous Logic formulas of arity `r` over the definable signature `(ℋ^Def, O)`. -/
inductive CLFormula : ℕ → Type where
  /-- Atomic `r`-ary continuous predicate `C(Fin r → ℝ, ℂ)`. -/
  | pred {r : ℕ} (φ : C(Fin r → ℝ, ℂ)) : CLFormula r
  /-- Reindexing of free variables along `σ : Fin r → Fin s`. -/
  | reindex {r s : ℕ} (σ : Fin r → Fin s) (φ : CLFormula r) : CLFormula s
  /-- Continuous `k`-ary connective `C(Fin k → ℂ, ℂ)` applied to `r`-ary formulas. -/
  | connective {r k : ℕ} (c : C(Fin k → ℂ, ℂ)) (fs : Fin k → CLFormula r) : CLFormula r
  /-- Bounded-window integration quantifier over `[m₁, m₂]` binding the head variable. -/
  | windowQuant {r : ℕ} (m₁ m₂ : ℝ) (hm : m₁ ≤ m₂) (φ : CLFormula (r + 1)) : CLFormula r
  /-- Integral kernel operator `L_κ` with compactly supported continuous kernel `κ` acting on the
  head coordinate of an `(r + 1)`-ary formula. -/
  | compactKernelOp {r : ℕ} (κ : C(Fin 2 → ℝ, ℂ)) (hκ : HasCompactSupport κ)
      (φ : CLFormula (r + 1)) : CLFormula (r + 1)
  /-- Unary Weyl modulation operator `U` applied to a unary formula. -/
  | weylU (φ : CLFormula 1) : CLFormula 1
  /-- Unary Weyl translation operator `V` applied to a unary formula. -/
  | weylV (φ : CLFormula 1) : CLFormula 1

/-- Closed Continuous Logic sentence (`0`-ary formula). -/
abbrev CLSentence : Type := CLFormula 0

/-- Continuous-universe semantics evaluating `φ : CLFormula r` on `Fin r → ℝ` at `ħ`. -/
noncomputable def evalCont (ħ : ℝ) : {r : ℕ} → CLFormula r → (Fin r → ℝ) → ℂ
  | _, .pred φ, x => φ x
  | _, .reindex σ φ, x => evalCont ħ φ (fun i ↦ x (σ i))
  | _, .connective c fs, x => c (fun j ↦ evalCont ħ (fs j) x)
  | r, .windowQuant m₁ m₂ _ φ, x => contWindowQuantifier r m₁ m₂ (evalCont ħ φ) x
  | _, .compactKernelOp (r := r) κ _ φ, x =>
      contKernelApply r (fun a b ↦ κ (Fin.cons a (fun _ ↦ b))) (evalCont ħ φ) x
  | _, .weylU φ, x => contWeylUFun (evalCont ħ φ) x
  | _, .weylV φ, x => contWeylVFun ħ (evalCont ħ φ) x

/-- Evaluation of `evalCont` on an atomic predicate. -/
@[simp] theorem evalCont_pred (ħ : ℝ) {r : ℕ} (φ : C(Fin r → ℝ, ℂ)) (x : Fin r → ℝ) :
    evalCont ħ (.pred φ) x = φ x := by rfl

/-- Evaluation of `evalCont` on a reindexed formula. -/
@[simp] theorem evalCont_reindex (ħ : ℝ) {r s : ℕ} (σ : Fin r → Fin s) (φ : CLFormula r)
    (x : Fin s → ℝ) : evalCont ħ (.reindex σ φ) x = evalCont ħ φ (fun i ↦ x (σ i)) := by rfl

/-- Evaluation of `evalCont` on a continuous connective. -/
@[simp] theorem evalCont_connective (ħ : ℝ) {r k : ℕ} (c : C(Fin k → ℂ, ℂ))
    (fs : Fin k → CLFormula r) (x : Fin r → ℝ) :
    evalCont ħ (.connective c fs) x = c (fun j ↦ evalCont ħ (fs j) x) := by rfl

/-- Evaluation of `evalCont` on a bounded-window quantifier. -/
@[simp] theorem evalCont_windowQuant (ħ : ℝ) {r : ℕ} (m₁ m₂ : ℝ) (hm : m₁ ≤ m₂)
    (φ : CLFormula (r + 1)) (x : Fin r → ℝ) :
    evalCont ħ (.windowQuant m₁ m₂ hm φ) x = contWindowQuantifier r m₁ m₂ (evalCont ħ φ) x := by
  rfl

/-- Evaluation of `evalCont` on a compactly supported integral kernel operator. -/
@[simp] theorem evalCont_compactKernelOp (ħ : ℝ) {r : ℕ} (κ : C(Fin 2 → ℝ, ℂ))
    (hκ : HasCompactSupport κ) (φ : CLFormula (r + 1)) (x : Fin (r + 1) → ℝ) :
    evalCont ħ (.compactKernelOp κ hκ φ) x =
      contKernelApply r (fun a b ↦ κ (Fin.cons a (fun _ ↦ b))) (evalCont ħ φ) x := by rfl

/-- Evaluation of `evalCont` on `weylU`. -/
@[simp] theorem evalCont_weylU (ħ : ℝ) (φ : CLFormula 1) (x : Fin 1 → ℝ) :
    evalCont ħ (.weylU φ) x = contWeylUFun (evalCont ħ φ) x := by rfl

/-- Evaluation of `evalCont` on `weylV`. -/
@[simp] theorem evalCont_weylV (ħ : ℝ) (φ : CLFormula 1) (x : Fin 1 → ℝ) :
    evalCont ħ (.weylV φ) x = contWeylVFun ħ (evalCont ħ φ) x := by rfl

/-- Finite-lattice semantics evaluating `φ : CLFormula r` on `FiniteLattice n` with shift `h`.
Uses `discCoordWeylU` (repaired coordinate-scaled modulation for Theorem 1). -/
noncomputable def evalDisc (n : ℕ) [NeZero n] (h : ℤ) :
    {r : ℕ} → CLFormula r → (Fin r → FiniteLattice n) → ℂ
  | _, .pred φ, p => φ (fun i ↦ latticeCoord n (p i))
  | _, .reindex σ φ, p => evalDisc n h φ (fun i ↦ p (σ i))
  | _, .connective c fs, p => c (fun j ↦ evalDisc n h (fs j) p)
  | r, .windowQuant m₁ m₂ _ φ, p => discWindowQuantifier r n m₁ m₂ (evalDisc n h φ) p
  | _, .compactKernelOp κ _ φ, p =>
      discKernelOp n (fun a b ↦ κ (Fin.cons (latticeCoord n a) (fun _ ↦ latticeCoord n b)))
        ⟨fun k ↦ evalDisc n h φ (Fin.cons k (Fin.tail p))⟩ (p 0)
  | _, .weylU φ, p => discCoordWeylU n ⟨fun k ↦ evalDisc n h φ (fun _ ↦ k)⟩ (p 0)
  | _, .weylV φ, p => discWeylV n h ⟨fun k ↦ evalDisc n h φ (fun _ ↦ k)⟩ (p 0)

/-- Evaluation of `evalDisc` on an atomic predicate. -/
@[simp] theorem evalDisc_pred (n : ℕ) [NeZero n] (h : ℤ) {r : ℕ} (φ : C(Fin r → ℝ, ℂ))
    (p : Fin r → FiniteLattice n) :
    evalDisc n h (.pred φ) p = φ (fun i ↦ latticeCoord n (p i)) := by rfl

/-- Evaluation of `evalDisc` on a reindexed formula. -/
@[simp] theorem evalDisc_reindex (n : ℕ) [NeZero n] (h : ℤ) {r s : ℕ} (σ : Fin r → Fin s)
    (φ : CLFormula r) (p : Fin s → FiniteLattice n) :
    evalDisc n h (.reindex σ φ) p = evalDisc n h φ (fun i ↦ p (σ i)) := by rfl

/-- Evaluation of `evalDisc` on a continuous connective. -/
@[simp] theorem evalDisc_connective (n : ℕ) [NeZero n] (h : ℤ) {r k : ℕ} (c : C(Fin k → ℂ, ℂ))
    (fs : Fin k → CLFormula r) (p : Fin r → FiniteLattice n) :
    evalDisc n h (.connective c fs) p = c (fun j ↦ evalDisc n h (fs j) p) := by rfl

/-- Evaluation of `evalDisc` on a bounded-window quantifier. -/
@[simp] theorem evalDisc_windowQuant (n : ℕ) [NeZero n] (h : ℤ) {r : ℕ} (m₁ m₂ : ℝ) (hm : m₁ ≤ m₂)
    (φ : CLFormula (r + 1)) (p : Fin r → FiniteLattice n) :
    evalDisc n h (.windowQuant m₁ m₂ hm φ) p =
      discWindowQuantifier r n m₁ m₂ (evalDisc n h φ) p := by rfl

/-- Evaluation of `evalDisc` on a compactly supported integral kernel operator. -/
@[simp] theorem evalDisc_compactKernelOp (n : ℕ) [NeZero n] (h : ℤ) {r : ℕ}
    (κ : C(Fin 2 → ℝ, ℂ)) (hκ : HasCompactSupport κ) (φ : CLFormula (r + 1))
    (p : Fin (r + 1) → FiniteLattice n) :
    evalDisc n h (.compactKernelOp κ hκ φ) p =
      discKernelOp n (fun a b ↦ κ (Fin.cons (latticeCoord n a) (fun _ ↦ latticeCoord n b)))
        ⟨fun k ↦ evalDisc n h φ (Fin.cons k (Fin.tail p))⟩ (p 0) := by rfl

/-- Evaluation of `evalDisc` on `weylU`. -/
@[simp] theorem evalDisc_weylU (n : ℕ) [NeZero n] (h : ℤ) (φ : CLFormula 1)
    (p : Fin 1 → FiniteLattice n) :
    evalDisc n h (.weylU φ) p = discCoordWeylU n ⟨fun k ↦ evalDisc n h φ (fun _ ↦ k)⟩ (p 0) := by
  rfl

/-- Evaluation of `evalDisc` on `weylV`. -/
@[simp] theorem evalDisc_weylV (n : ℕ) [NeZero n] (h : ℤ) (φ : CLFormula 1)
    (p : Fin 1 → FiniteLattice n) :
    evalDisc n h (.weylV φ) p = discWeylV n h ⟨fun k ↦ evalDisc n h φ (fun _ ↦ k)⟩ (p 0) := by
  rfl

/-! ### 2. Continuity, Box Uniformity, and Łoś Approximation -/

private lemma exists_kernel_support_bounds (κ : C(Fin 2 → ℝ, ℂ)) (hκ : HasCompactSupport κ) :
    ∃ Rκ : ℝ, 0 ≤ Rκ ∧ (∃ Mκ : ℝ, 0 ≤ Mκ ∧ ∀ z : Fin 2 → ℝ, ‖κ z‖ ≤ Mκ) ∧
      ∀ a b : ℝ, Rκ < |b| → κ (Fin.cons a (fun _ ↦ b)) = 0 := by
  obtain ⟨R₀, hR₀⟩ := (hκ.isBounded.subset (subset_tsupport κ)).subset_closedBall 0
  obtain ⟨C, hC⟩ := hκ.bddAbove_image κ.continuous.norm.continuousOn
  refine ⟨max R₀ 0, le_max_right _ _, ⟨max C 0, le_max_right _ _, fun z ↦ ?_⟩, fun a b hb ↦ ?_⟩
  · by_cases hz : z ∈ tsupport κ
    · exact (mem_upperBounds.1 hC _ (Set.mem_image_of_mem _ hz)).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · by_contra hne
    have hmem := (mem_closedBall.1 (hR₀ (Function.mem_support.2 hne))).trans (le_max_left R₀ 0)
    have hle : |b| ≤ max R₀ 0 := by
      simpa [Real.dist_eq] using
        (dist_le_pi_dist (Fin.cons a (fun _ ↦ b) : Fin 2 → ℝ) 0 1).trans hmem
    linarith

private noncomputable def kernelIntegrand {r : ℕ} (κ : C(Fin 2 → ℝ, ℂ))
    (f : (Fin (r + 1) → ℝ) → ℂ) (z : Fin (r + 2) → ℝ) : ℂ :=
  κ (Fin.cons (z 1) (fun _ ↦ z 0)) * f (Fin.cons (z 0) (Fin.tail (Fin.tail z)))

private lemma continuous_kernelIntegrand {r : ℕ} (κ : C(Fin 2 → ℝ, ℂ))
    {f : (Fin (r + 1) → ℝ) → ℂ} (hf : Continuous f) :
    Continuous (kernelIntegrand κ f) :=
  (κ.continuous.comp (continuous_pi fun i ↦
    Fin.cases (continuous_apply 1) (fun _ ↦ continuous_apply 0) i)).mul
    (hf.comp (continuous_pi fun i ↦
      Fin.cases (continuous_apply 0) (fun j ↦ continuous_apply j.succ.succ) i))

private lemma kernelIntegrand_cons {r : ℕ} (κ : C(Fin 2 → ℝ, ℂ))
    (f : (Fin (r + 1) → ℝ) → ℂ) (t : ℝ) (x : Fin (r + 1) → ℝ) :
    kernelIntegrand κ f (Fin.cons t x) =
      κ (Fin.cons (x 0) (fun _ ↦ t)) * f (Fin.cons t (Fin.tail x)) := by
  have h1 : (Fin.cons t x : Fin (r + 2) → ℝ) 0 = t := rfl
  have h2 : (Fin.cons t x : Fin (r + 2) → ℝ) 1 = x 0 := rfl
  simp [kernelIntegrand, h1, h2]

/-- Every Continuous Logic formula evaluates under `evalCont ħ` to a continuous map on `ℝ^r`. -/
theorem continuous_evalCont (ħ : ℝ) : ∀ {r : ℕ} (φ : CLFormula r), Continuous (evalCont ħ φ)
  | _, .pred φ => φ.continuous
  | _, .reindex σ φ =>
      (continuous_evalCont ħ φ).comp (continuous_pi fun i ↦ continuous_apply (σ i))
  | _, .connective c fs => c.continuous.comp (continuous_pi fun j ↦ continuous_evalCont ħ (fs j))
  | r, .windowQuant _ _ hm φ => continuous_contWindowQuantifier r hm (continuous_evalCont ħ φ)
  | _, .compactKernelOp (r := r) κ hκ φ => by
      obtain ⟨Rκ, hRκ0, _, hsupp⟩ := exists_kernel_support_bounds κ hκ
      have heq : evalCont ħ (.compactKernelOp κ hκ φ) =
          contWindowQuantifier (r + 1) (-Rκ) Rκ (kernelIntegrand κ (evalCont ħ φ)) := by
        ext x; rw [evalCont_compactKernelOp, contKernelApply_apply, contWindowQuantifier_apply]
        have hcompl : ∀ t ∉ Set.Icc (-Rκ) Rκ,
            κ (Fin.cons (x 0) (fun _ ↦ t)) * evalCont ħ φ (Fin.cons t (Fin.tail x)) = 0 := by
          intro t ht
          have hgt : Rκ < |t| := not_le.1 fun hle ↦ ht (abs_le.1 hle)
          simp [hsupp (x 0) t hgt]
        rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
        refine congrArg (fun g : ℝ → ℂ ↦ ∫ t in Set.Icc (-Rκ) Rκ, g t) (funext fun t ↦ ?_)
        exact (kernelIntegrand_cons κ (evalCont ħ φ) t x).symm
      rw [heq]
      exact continuous_contWindowQuantifier (r + 1) (by linarith)
        (continuous_kernelIntegrand κ (continuous_evalCont ħ φ))
  | _, .weylU φ => by
      rw [show evalCont ħ (.weylU φ) =
          fun x ↦ Complex.exp (Complex.I * (x 0 : ℂ)) * evalCont ħ φ x from
        funext fun x ↦ by rw [evalCont_weylU, contWeylUFun_apply]]
      exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0)))).mul
        (continuous_evalCont ħ φ)
  | _, .weylV φ => by
      rw [show evalCont ħ (.weylV φ) = fun x ↦ evalCont ħ φ (fun _ ↦ x 0 - ħ) from
        funext fun x ↦ by rw [evalCont_weylV, contWeylVFun_apply]]
      exact (continuous_evalCont ħ φ).comp
        (continuous_pi fun _ ↦ (continuous_apply (0 : Fin 1)).sub continuous_const)

private lemma mem_Icc_ceil_floor_iff' {dx m₁ m₂ : ℝ} (hdx : 0 < dx) (m : ℤ) :
    (m₁ ≤ dx * (m : ℝ) ∧ dx * (m : ℝ) ≤ m₂) ↔ m ∈ Finset.Icc ⌈m₁ / dx⌉ ⌊m₂ / dx⌋ := by
  rw [Finset.mem_Icc, ← div_le_iff₀' hdx, ← le_div_iff₀' hdx, Int.ceil_le, Int.le_floor]

private lemma card_window_mul_latticeStep_le (n : ℕ) [NeZero n] {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) :
    ((Finset.univ.filter fun k : FiniteLattice n ↦
      m₁ ≤ latticeCoord n k ∧ latticeCoord n k ≤ m₂).card : ℝ) * latticeStep n ≤
      (m₂ - m₁) + latticeStep n := by
  set dx := latticeStep n; have hdx : 0 < dx := latticeStep_pos (NeZero.pos n)
  let a : ℤ := ⌈m₁ / dx⌉; let b : ℤ := ⌊m₂ / dx⌋
  have hc : (Finset.univ.filter fun k : FiniteLattice n ↦
      m₁ ≤ latticeCoord n k ∧ latticeCoord n k ≤ m₂).card ≤ (Finset.Icc a b).card :=
    Finset.card_le_card_of_injOn FiniteLattice.val
      (fun k hk ↦ (mem_Icc_ceil_floor_iff' hdx k.val).1 (Finset.mem_filter.1 hk).2)
      (fun _ _ _ _ h ↦ FiniteLattice.ext h)
  have h1 : ((Finset.Icc a b).card : ℝ) * dx ≤ (m₂ - m₁) + dx := by
    rw [Int.card_Icc]; rcases le_or_gt 0 (b + 1 - a) with hnn | hneg
    · have hz : ((b + 1 - a).toNat : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hz, Int.cast_sub, Int.cast_add, Int.cast_one]
      have : ((b - a : ℤ) : ℝ) * dx ≤ m₂ - m₁ := by
        rw [Int.cast_sub, sub_mul, mul_comm (b : ℝ), mul_comm (a : ℝ)]
        linarith [(le_div_iff₀' hdx).1 (Int.floor_le (m₂ / dx)),
          (div_le_iff₀' hdx).1 (Int.le_ceil (m₁ / dx))]
      linarith [show ((b : ℝ) + 1 - a) * dx = ((b - a : ℤ) : ℝ) * dx + dx by push_cast; ring]
    · rw [Int.toNat_eq_zero.2 hneg.le, Nat.cast_zero, zero_mul]; linarith
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc) hdx.le).trans h1

/-- Uniform convergence on bounded coordinate boxes `[-R, R]^r` of discrete formula evaluations
`evalDisc` to `evalCont` along any filter where `nSeq → ∞` and `dx_{nSeq j} * hSeq j → ħ`. -/
theorem tendsto_evalDisc_uniform_on_boxes {l : Filter ℕ} {nSeq : ℕ → ℕ} [∀ j, NeZero (nSeq j)]
    {hSeq : ℕ → ℤ} {ħ : ℝ} (hn : Tendsto nSeq l atTop)
    (hħ : Tendsto (fun j ↦ latticeStep (nSeq j) * (hSeq j : ℝ)) l (𝓝 ħ)) :
    ∀ {r : ℕ} (φ : CLFormula r) {R : ℝ}, 0 ≤ R → ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ j in l, ∀ p : Fin r → FiniteLattice (nSeq j),
        (∀ i, |latticeCoord (nSeq j) (p i)| ≤ R) →
          ‖evalDisc (nSeq j) (hSeq j) φ p -
            evalCont ħ φ (fun i ↦ latticeCoord (nSeq j) (p i))‖ < ε
  | _, .pred _, _, _, _, hε => Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε
  | _, .reindex σ φ, R, hR, ε, hε => by
      filter_upwards [tendsto_evalDisc_uniform_on_boxes hn hħ φ hR hε] with j hj p hp
      exact hj (fun i ↦ p (σ i)) (fun i ↦ hp (σ i))
  | r, .connective (k := k) c fs, R, hR, ε, hε => by
      let F : (Fin r → ℝ) → Fin k → ℂ := fun x m ↦ evalCont ħ (fs m) x
      obtain ⟨M₀, hM₀⟩ := ((isCompact_boxSet (fun _ : Fin r ↦ -R) (fun _ ↦ R)).image
        (continuous_pi fun m ↦ continuous_evalCont ħ (fs m))).isBounded.subset_closedBall 0
      let M : ℝ := max M₀ 0 + 1
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
        ((isCompact_closedBall (0 : Fin k → ℂ) M).uniformContinuousOn_of_continuous
          c.continuous.continuousOn) ε hε
      filter_upwards [Filter.eventually_all.2 fun m ↦
        tendsto_evalDisc_uniform_on_boxes hn hħ (fs m) hR (lt_min hδ zero_lt_one)] with j hj p hp
      let u : Fin k → ℂ := fun m ↦ evalDisc (nSeq j) (hSeq j) (fs m) p
      let v : Fin k → ℂ := F (fun i ↦ latticeCoord (nSeq j) (p i))
      have hv0 : dist v 0 ≤ max M₀ 0 :=
        (mem_closedBall.1 (hM₀ ⟨_, fun i _ ↦ abs_le.1 (hp i), rfl⟩)).trans (le_max_left _ _)
      have hd : dist u v < min δ 1 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simpa [Subsingleton.elim u v] using lt_min hδ zero_lt_one
        · have : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk_pos
          exact (dist_pi_lt_iff (lt_min hδ zero_lt_one)).2 fun m ↦ by
            simpa [u, v, F, Complex.dist_eq] using hj m p hp
      have hu_b : u ∈ closedBall (0 : Fin k → ℂ) M := mem_closedBall.2 <|
        (dist_triangle u v 0).trans (by dsimp [M]; linarith [hd.le.trans (min_le_right δ 1)])
      have hv_b : v ∈ closedBall (0 : Fin k → ℂ) M := mem_closedBall.2 (by dsimp [M]; linarith)
      simpa [evalDisc_connective, evalCont_connective, Complex.dist_eq, u, v, F] using
        huc u hu_b v hv_b (hd.trans_le (min_le_left _ _))
  | r, .windowQuant m₁ m₂ hm φ, R, hR, ε, hε => by
      let R' : ℝ := max R (max |m₁| |m₂|); have hR' : 0 ≤ R' := hR.trans (le_max_left _ _)
      let δ₁ : ℝ := (ε / 2) / (m₂ - m₁ + 2)
      have hδ₁ : 0 < δ₁ := div_pos (half_pos hε) (by linarith)
      filter_upwards [tendsto_evalDisc_uniform_on_boxes hn hħ φ hR' hδ₁,
        (tendsto_latticeStep_atTop.comp hn).eventually (eventually_le_nhds zero_lt_one),
        hn.eventually (tendsto_discWindowQuantifier_uniform r hm
          (continuous_evalCont ħ φ) (R := R) (half_pos hε))] with j hjφ hjdx hjunif p hp
      have hjdx' : latticeStep (nSeq j) ≤ 1 := hjdx
      let mid : ℂ := discWindowQuantifier r (nSeq j) m₁ m₂
        (fun q ↦ evalCont ħ φ (fun i ↦ latticeCoord (nSeq j) (q i))) p
      have h1 : ‖discWindowQuantifier r (nSeq j) m₁ m₂ (evalDisc (nSeq j) (hSeq j) φ) p - mid‖ <
          ε / 2 := by
        dsimp [mid]; rw [discWindowQuantifier_apply, discWindowQuantifier_apply, ← mul_sub,
          ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (latticeStep_nonneg _)]
        let S := Finset.univ.filter fun k : FiniteLattice (nSeq j) ↦
          m₁ ≤ latticeCoord (nSeq j) k ∧ latticeCoord (nSeq j) k ≤ m₂
        have hsum_le : ‖∑ k ∈ S, (evalDisc (nSeq j) (hSeq j) φ (Fin.cons k p) -
            evalCont ħ φ (fun i ↦ latticeCoord (nSeq j)
              ((Fin.cons k p : Fin (r + 1) → FiniteLattice (nSeq j)) i)))‖ ≤
            (S.card : ℝ) * δ₁ := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ δ₁) fun k hk ↦
            ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
          rcases (Finset.mem_filter.1 hk).2 with ⟨hk1, hk2⟩
          refine (hjφ (Fin.cons k p) fun i ↦
            Fin.cases ?_ (fun i' ↦ (hp i').trans (le_max_left _ _)) i).le
          simp only [Fin.cons_zero]
          exact (abs_le.2 ⟨by linarith [neg_abs_le m₁, le_max_left |m₁| |m₂|],
            by linarith [le_abs_self m₂, le_max_right |m₁| |m₂|]⟩).trans (le_max_right _ _)
        have hcard := card_window_mul_latticeStep_le (nSeq j) hm
        have hprod : latticeStep (nSeq j) * ((S.card : ℝ) * δ₁) ≤ (m₂ - m₁ + 1) * δ₁ := by
          have : (S.card : ℝ) * latticeStep (nSeq j) ≤ m₂ - m₁ + 1 := by linarith
          nlinarith [hδ₁.le]
        have hstrict : (m₂ - m₁ + 1) * δ₁ < ε / 2 := by
          dsimp [δ₁]; rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; linarith
        exact (mul_le_mul_of_nonneg_left hsum_le (latticeStep_nonneg _)).trans_lt
          (hprod.trans_lt hstrict)
      simpa [evalDisc_windowQuant, evalCont_windowQuant] using
        (norm_sub_le_norm_sub_add_norm_sub _ mid _).trans_lt (add_lt_add h1 (hjunif p hp))
  | _, .compactKernelOp (r := r) κ hκ φ, R, hR, ε, hε => by
      obtain ⟨Rκ, hRκ0, ⟨Mκ, hMκ0, hMκ⟩, hsupp⟩ := exists_kernel_support_bounds κ hκ
      let R' : ℝ := max R Rκ; have hR' : 0 ≤ R' := hR.trans (le_max_left _ _)
      let Φ : (Fin (r + 2) → ℝ) → ℂ := kernelIntegrand κ (evalCont ħ φ)
      have hΦ_cont : Continuous Φ := continuous_kernelIntegrand κ (continuous_evalCont ħ φ)
      let δ₁ : ℝ := (ε / 2) / ((2 * Rκ + 2) * (Mκ + 1))
      have hδ₁ : 0 < δ₁ := div_pos (half_pos hε) (by positivity)
      filter_upwards [tendsto_evalDisc_uniform_on_boxes hn hħ φ hR' hδ₁,
        (tendsto_latticeStep_atTop.comp hn).eventually (eventually_le_nhds zero_lt_one),
        hn.eventually (tendsto_discWindowQuantifier_uniform (r + 1) (m₁ := -Rκ) (m₂ := Rκ)
          (by linarith) hΦ_cont (R := R) (half_pos hε))] with j hjφ hjdx hjunif p hp
      have hjdx' : latticeStep (nSeq j) ≤ 1 := hjdx
      let S := Finset.univ.filter fun k : FiniteLattice (nSeq j) ↦
        -Rκ ≤ latticeCoord (nSeq j) k ∧ latticeCoord (nSeq j) k ≤ Rκ
      have hdisc_eq : evalDisc (nSeq j) (hSeq j) (.compactKernelOp κ hκ φ) p =
          (latticeStep (nSeq j) : ℂ) * ∑ k ∈ S,
            κ (Fin.cons (latticeCoord (nSeq j) (p 0)) (fun _ ↦ latticeCoord (nSeq j) k)) *
              evalDisc (nSeq j) (hSeq j) φ (Fin.cons k (Fin.tail p)) := by
        rw [evalDisc_compactKernelOp, discKernelOp_apply]; congr 1
        exact (Finset.sum_filter_of_ne fun k _ hne ↦ abs_le.1 <| by
          by_contra hgt
          exact hne (by simp [hsupp (latticeCoord (nSeq j) (p 0))
            (latticeCoord (nSeq j) k) (not_le.1 hgt)])).symm
      have hcont_eq : evalCont ħ (.compactKernelOp κ hκ φ) (fun i ↦ latticeCoord (nSeq j) (p i)) =
          contWindowQuantifier (r + 1) (-Rκ) Rκ Φ (fun i ↦ latticeCoord (nSeq j) (p i)) := by
        rw [evalCont_compactKernelOp, contKernelApply_apply, contWindowQuantifier_apply]
        have hcompl : ∀ t ∉ Set.Icc (-Rκ) Rκ,
            κ (Fin.cons (latticeCoord (nSeq j) (p 0)) (fun _ ↦ t)) *
              evalCont ħ φ (Fin.cons t (Fin.tail fun i ↦ latticeCoord (nSeq j) (p i))) = 0 := by
          intro t ht
          have hgt : Rκ < |t| := not_le.1 fun hle ↦ ht (abs_le.1 hle)
          simp [hsupp (latticeCoord (nSeq j) (p 0)) t hgt]
        rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
        refine congrArg (fun g : ℝ → ℂ ↦ ∫ t in Set.Icc (-Rκ) Rκ, g t) (funext fun t ↦ ?_)
        exact (kernelIntegrand_cons κ (evalCont ħ φ) t
          (fun i ↦ latticeCoord (nSeq j) (p i))).symm
      let mid : ℂ := discWindowQuantifier (r + 1) (nSeq j) (-Rκ) Rκ
        (fun q ↦ Φ (fun i ↦ latticeCoord (nSeq j) (q i))) p
      have hmid_eq : mid = (latticeStep (nSeq j) : ℂ) * ∑ k ∈ S,
          κ (Fin.cons (latticeCoord (nSeq j) (p 0)) (fun _ ↦ latticeCoord (nSeq j) k)) *
            evalCont ħ φ (fun i ↦ latticeCoord (nSeq j)
              ((Fin.cons k (Fin.tail p) : Fin (r + 1) → FiniteLattice (nSeq j)) i)) := by
        dsimp [mid]; rw [discWindowQuantifier_apply]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcons_eq : (fun i : Fin (r + 2) ↦
            latticeCoord (nSeq j) ((Fin.cons k p : Fin (r + 2) → FiniteLattice (nSeq j)) i)) =
            Fin.cons (latticeCoord (nSeq j) k) (fun i ↦ latticeCoord (nSeq j) (p i)) :=
          funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        have hcons_tail : Fin.cons (latticeCoord (nSeq j) k)
              (Fin.tail fun i ↦ latticeCoord (nSeq j) (p i)) =
            fun i ↦ latticeCoord (nSeq j)
              ((Fin.cons k (Fin.tail p) : Fin (r + 1) → FiniteLattice (nSeq j)) i) :=
          funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        dsimp [Φ]; rw [hcons_eq, kernelIntegrand_cons, hcons_tail]
      have h1 : ‖evalDisc (nSeq j) (hSeq j) (.compactKernelOp κ hκ φ) p - mid‖ < ε / 2 := by
        rw [hdisc_eq, hmid_eq, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (latticeStep_nonneg _)]
        have hsum_le : ‖∑ k ∈ S,
            (κ (Fin.cons (latticeCoord (nSeq j) (p 0)) (fun _ ↦ latticeCoord (nSeq j) k)) *
              evalDisc (nSeq j) (hSeq j) φ (Fin.cons k (Fin.tail p)) -
             κ (Fin.cons (latticeCoord (nSeq j) (p 0)) (fun _ ↦ latticeCoord (nSeq j) k)) *
              evalCont ħ φ (fun i ↦ latticeCoord (nSeq j)
                ((Fin.cons k (Fin.tail p) : Fin (r + 1) → FiniteLattice (nSeq j)) i)))‖ ≤
            (S.card : ℝ) * (Mκ * δ₁) := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ Mκ * δ₁)
            fun k hk ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
          rw [← mul_sub, norm_mul]
          rcases (Finset.mem_filter.1 hk).2 with ⟨hk1, hk2⟩
          have hk_bd : ∀ i : Fin (r + 1),
              |latticeCoord (nSeq j) ((Fin.cons k (Fin.tail p)) i)| ≤ R' := fun i ↦
            Fin.cases
              (by
                simp only [Fin.cons_zero]
                exact (abs_le.2 ⟨hk1, hk2⟩).trans (le_max_right _ _))
              (fun i' ↦ (hp i'.succ).trans (le_max_left _ _)) i
          exact mul_le_mul (hMκ _) (hjφ (Fin.cons k (Fin.tail p)) hk_bd).le (norm_nonneg _) hMκ0
        have hcard := card_window_mul_latticeStep_le (nSeq j) (m₁ := -Rκ) (m₂ := Rκ) (by linarith)
        have hprod : latticeStep (nSeq j) * ((S.card : ℝ) * (Mκ * δ₁)) ≤
            (2 * Rκ + 1) * (Mκ * δ₁) := by
          have : (S.card : ℝ) * latticeStep (nSeq j) ≤ 2 * Rκ + 1 := by linarith
          nlinarith [mul_nonneg hMκ0 hδ₁.le]
        have hstrict : (2 * Rκ + 1) * (Mκ * δ₁) < ε / 2 := by
          have heq1 : (2 * Rκ + 1) * (Mκ * δ₁) = ((2 * Rκ + 1) * Mκ) * δ₁ := by ring
          have hlt1 : ((2 * Rκ + 1) * Mκ) * δ₁ < ((2 * Rκ + 2) * (Mκ + 1)) * δ₁ :=
            mul_lt_mul_of_pos_right (by nlinarith) hδ₁
          have hcancel : ((2 * Rκ + 2) * (Mκ + 1)) * δ₁ = ε / 2 := by
            dsimp [δ₁]; field_simp
          linarith
        exact (mul_le_mul_of_nonneg_left hsum_le (latticeStep_nonneg _)).trans_lt
          (hprod.trans_lt hstrict)
      rw [hcont_eq]
      have h2 : ‖mid - contWindowQuantifier (r + 1) (-Rκ) Rκ Φ
          (fun i ↦ latticeCoord (nSeq j) (p i))‖ < ε / 2 := hjunif p hp
      exact (norm_sub_le_norm_sub_add_norm_sub _ mid _).trans_lt (by linarith)
  | _, .weylU φ, R, hR, ε, hε => by
      filter_upwards [tendsto_evalDisc_uniform_on_boxes hn hħ φ hR hε] with j hj p hp
      have hp_eq : (fun _ : Fin 1 ↦ p 0) = p := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]
      simp only [evalDisc_weylU, discCoordWeylU_apply, hp_eq, evalCont_weylU, contWeylUFun_apply,
        ← mul_sub, norm_mul]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hj p hp
  | _, .weylV φ, R, hR, ε, hε => by
      let R' : ℝ := R + |ħ| + 1; have hR' : 0 ≤ R' := by positivity
      obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
        ((isCompact_boxSet (fun _ : Fin 1 ↦ -R') (fun _ ↦ R')).uniformContinuousOn_of_continuous
          (continuous_evalCont ħ φ).continuousOn) (ε / 2) (half_pos hε)
      filter_upwards [tendsto_evalDisc_uniform_on_boxes hn hħ φ hR' (half_pos hε),
        hn.eventually (eventually_lt_latticeStep_mul_half R'),
        Metric.tendsto_nhds.1 hħ (min η 1) (lt_min hη zero_lt_one)] with j hjφ ⟨_, hjM⟩ hjħ p hp
      rw [Real.dist_eq] at hjħ
      have hjħ1 : |latticeStep (nSeq j) * (hSeq j : ℝ) - ħ| < 1 := hjħ.trans_le (min_le_right _ _)
      set k' := (finiteLatticeEquivZMod (nSeq j)).symm
        (((p 0).val : ZMod (nSeq j)) - (hSeq j : ZMod (nSeq j)))
      have hk'_coord : latticeCoord (nSeq j) k' =
          latticeCoord (nSeq j) (p 0) - latticeStep (nSeq j) * (hSeq j : ℝ) :=
        latticeCoord_symm_sub_of_bounds (hp 0) hjħ1 hjM
      have hk'_R' : |latticeCoord (nSeq j) k'| ≤ R' := by
        rw [hk'_coord, abs_le]
        exact ⟨by linarith [(abs_le.1 (hp 0)).1, (abs_lt.1 hjħ1).2, le_abs_self ħ],
          by linarith [(abs_le.1 (hp 0)).2, (abs_lt.1 hjħ1).1, neg_abs_le ħ]⟩
      have hmem2 : (fun _ : Fin 1 ↦ latticeCoord (nSeq j) (p 0) - ħ) ∈
          boxSet (fun _ ↦ -R') (fun _ ↦ R') := fun _ _ ↦
        ⟨by dsimp [R']; linarith [(abs_le.1 (hp 0)).1, le_abs_self ħ],
          by dsimp [R']; linarith [(abs_le.1 (hp 0)).2, neg_abs_le ħ]⟩
      have hdist_uv : dist (fun _ : Fin 1 ↦ latticeCoord (nSeq j) k')
          (fun _ : Fin 1 ↦ latticeCoord (nSeq j) (p 0) - ħ) < η := by
        refine ((dist_pi_le_iff (abs_nonneg _)).2 fun _ ↦ ?_).trans_lt
          (hjħ.trans_le (min_le_left _ _))
        rw [Real.dist_eq, hk'_coord, show (latticeCoord (nSeq j) (p 0) -
          latticeStep (nSeq j) * (hSeq j : ℝ)) - (latticeCoord (nSeq j) (p 0) - ħ) =
          -(latticeStep (nSeq j) * (hSeq j : ℝ) - ħ) by ring, abs_neg]
      have h2 : ‖evalCont ħ φ (fun _ ↦ latticeCoord (nSeq j) k') -
          evalCont ħ φ (fun _ ↦ latticeCoord (nSeq j) (p 0) - ħ)‖ < ε / 2 := by
        simpa [Complex.dist_eq] using huc _ (fun _ _ ↦ abs_le.1 hk'_R') _ hmem2 hdist_uv
      simpa [evalDisc_weylV, discWeylV_apply, evalCont_weylV, contWeylVFun_apply, k'] using
        (norm_sub_le_norm_sub_add_norm_sub _
          (evalCont ħ φ (fun _ ↦ latticeCoord (nSeq j) k')) _).trans_lt
          (add_lt_add (hjφ (fun _ ↦ k') (fun _ ↦ hk'_R')) h2)

/-- Discrete evaluations of any Continuous Logic sentence converge to its continuous evaluation
when `nSeq → ∞` and `latticeStep (nSeq j) * hSeq j → ħ`. -/
theorem tendsto_evalDisc_clSentence {l : Filter ℕ} {nSeq : ℕ → ℕ} [∀ j, NeZero (nSeq j)]
    {hSeq : ℕ → ℤ} {ħ : ℝ} (hn : Tendsto nSeq l atTop)
    (hħ : Tendsto (fun j ↦ latticeStep (nSeq j) * (hSeq j : ℝ)) l (𝓝 ħ)) (σ : CLSentence) :
    Tendsto (fun j ↦ evalDisc (nSeq j) (hSeq j) σ Fin.elim0) l (𝓝 (evalCont ħ σ Fin.elim0)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [tendsto_evalDisc_uniform_on_boxes hn hħ σ le_rfl hε] with j hj
  simpa [Complex.dist_eq, Subsingleton.elim (fun i : Fin 0 ↦ latticeCoord (nSeq j) (Fin.elim0 i))
    Fin.elim0] using hj Fin.elim0 (fun i ↦ Fin.elim0 i)

/-- Łoś-style ultraproduct approximation for Continuous Logic sentences along any ultrafilter `𝒟`
with `nSeq → ∞` and `latticeStep (nSeq j) * hSeq j → ħ`. -/
theorem clSentence_ultraproduct_approx (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ} [∀ j, NeZero (nSeq j)]
    {hSeq : ℕ → ℤ} {ħ : ℝ} (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop)
    (hħ : Tendsto (fun j ↦ latticeStep (nSeq j) * (hSeq j : ℝ)) (𝒟 : Filter ℕ) (𝓝 ħ))
    (σ : CLSentence) {ε : ℝ} (hε : 0 < ε) :
    { j : ℕ | ‖evalDisc (nSeq j) (hSeq j) σ Fin.elim0 - evalCont ħ σ Fin.elim0‖ ≤ ε } ∈
      (𝒟 : Filter ℕ) := by
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_evalDisc_clSentence hn hħ σ) ε hε] with j hj
  exact (Complex.dist_eq _ _ ▸ hj).le

/-- Specialization of `clSentence_ultraproduct_approx` to `n ↦ n + 1` along any nonprincipal
ultrafilter `(𝒟 : Filter ℕ) ≤ Filter.cofinite`. -/
theorem clSentence_ultraproduct_approx_cofinite (𝒟 : Ultrafilter ℕ)
    (h𝒟 : (𝒟 : Filter ℕ) ≤ Filter.cofinite) {hSeq : ℕ → ℤ} {ħ : ℝ}
    (hħ : Tendsto (fun n : ℕ ↦ latticeStep (n + 1) * (hSeq n : ℝ)) (𝒟 : Filter ℕ) (𝓝 ħ))
    (σ : CLSentence) {ε : ℝ} (hε : 0 < ε) :
    { n : ℕ | ‖evalDisc (n + 1) (hSeq n) σ Fin.elim0 - evalCont ħ σ Fin.elim0‖ ≤ ε } ∈
      (𝒟 : Filter ℕ) :=
  clSentence_ultraproduct_approx 𝒟 (tendsto_add_one_of_le_cofinite h𝒟) hħ σ hε

/-- Joint non-vacuity witness on `Filter.hyperfilter ℕ` with `nSeq n = n + 1`, `ħ = 1`, and a
nontrivial Weyl-shifted norm-squared integral sentence in `CLSentence`. -/
theorem nonvacuous_clSentence_ultraproduct :
    ∃ (𝒟 : Ultrafilter ℕ) (hSeq : ℕ → ℤ) (σ : CLSentence),
      (𝒟 : Filter ℕ) ≤ Filter.cofinite ∧
      Tendsto (fun n : ℕ ↦ latticeStep (n + 1) * (hSeq n : ℝ)) (𝒟 : Filter ℕ) (𝓝 1) ∧
      evalCont 1 σ Fin.elim0 ≠ 0 ∧
      ∀ ε > 0, { n : ℕ | ‖evalDisc (n + 1) (hSeq n) σ Fin.elim0 - evalCont 1 σ Fin.elim0‖ ≤ ε } ∈
        (𝒟 : Filter ℕ) := by
  let 𝒟 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have h𝒟 : (𝒟 : Filter ℕ) ≤ Filter.cofinite := Filter.hyperfilter_le_cofinite
  obtain ⟨hSeq, hhSeq⟩ := exists_shiftSeq_tendsto_planck (tendsto_add_one_of_le_cofinite h𝒟) 1
  let φ₀ : C(Fin 1 → ℝ, ℂ) := ⟨fun x ↦ ((max (0 : ℝ) (2 - |x 0|) : ℝ) : ℂ), by fun_prop⟩
  let sqC : C(Fin 1 → ℂ, ℂ) := ⟨fun z ↦ z 0 * conj (z 0), by fun_prop⟩
  let σ : CLSentence := .windowQuant 0 1 (by norm_num)
    (.connective sqC fun _ ↦ .weylV (.pred φ₀))
  refine ⟨𝒟, hSeq, σ, h𝒟, hhSeq, ?_, fun ε hε ↦
    clSentence_ultraproduct_approx_cofinite 𝒟 h𝒟 hhSeq σ hε⟩
  intro hzero
  let f : ℝ → ℝ := fun x ↦ (max (0 : ℝ) (2 - |x - 1|)) ^ 2
  have hf_cont : Continuous f := by fun_prop
  have hf_eq : evalCont 1 σ Fin.elim0 = ((∫ x in Set.Icc (0 : ℝ) 1, f x : ℝ) : ℂ) := by
    simp only [σ, evalCont_windowQuant, contWindowQuantifier_apply, evalCont_connective,
      evalCont_weylV, contWeylVFun_apply, evalCont_pred, φ₀, sqC, Fin.cons_zero,
      ContinuousMap.coe_mk]
    exact (congrArg (fun g : ℝ → ℂ ↦ ∫ x in Set.Icc (0 : ℝ) 1, g x)
      (funext fun x ↦ by simp [f, sq])).trans (integral_ofReal (f := f))
  have hint0 : ∫ x in Set.Icc (0 : ℝ) 1, f x = 0 :=
    Complex.ofReal_eq_zero.1 (hf_eq.symm.trans hzero)
  have h1 : (1 : ℝ) = ∫ _x in Set.Icc (0 : ℝ) 1, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]; norm_num
  have hle : ∫ _x in Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, f x :=
    setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
      (hf_cont.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc fun x hx ↦ by
        have hge : (1 : ℝ) ≤ max (0 : ℝ) (2 - |x - 1|) := le_trans
          (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1]) (le_max_right _ _)
        dsimp [f]; nlinarith
  linarith

/-- Joint non-vacuity witness exercising `CLFormula.compactKernelOp` with a nonnegative box-tent
kernel on `Filter.hyperfilter ℕ`, showing `evalCont 1 σ Fin.elim0 ≠ 0` and ultrafilter
convergence. -/
theorem nonvacuous_kernel_clSentence_ultraproduct :
    ∃ (𝒟 : Ultrafilter ℕ) (hSeq : ℕ → ℤ) (σ : CLSentence),
      (𝒟 : Filter ℕ) ≤ Filter.cofinite ∧
      Tendsto (fun n : ℕ ↦ latticeStep (n + 1) * (hSeq n : ℝ)) (𝒟 : Filter ℕ) (𝓝 1) ∧
      evalCont 1 σ Fin.elim0 ≠ 0 ∧
      ∀ ε > 0, { n : ℕ | ‖evalDisc (n + 1) (hSeq n) σ Fin.elim0 - evalCont 1 σ Fin.elim0‖ ≤ ε } ∈
        (𝒟 : Filter ℕ) := by
  let 𝒟 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have h𝒟 : (𝒟 : Filter ℕ) ≤ Filter.cofinite := Filter.hyperfilter_le_cofinite
  obtain ⟨hSeq, hhSeq⟩ := exists_shiftSeq_tendsto_planck (tendsto_add_one_of_le_cofinite h𝒟) 1
  let κ : C(Fin 2 → ℝ, ℂ) :=
    ⟨fun z ↦ ((max (0 : ℝ) (1 - |z 0|) * max (0 : ℝ) (1 - |z 1|) : ℝ) : ℂ), by fun_prop⟩
  have hκ_supp : HasCompactSupport κ := by
    refine HasCompactSupport.intro (isCompact_boxSet (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) fun z hz ↦ ?_
    by_contra hne
    have hgt : 0 < max (0 : ℝ) (1 - |z 0|) * max (0 : ℝ) (1 - |z 1|) := by
      rcases lt_or_eq_of_le (mul_nonneg (le_max_left (0 : ℝ) _) (le_max_left (0 : ℝ) _)) with
          h | heq
      · exact h
      · exfalso; apply hne; change ((_ : ℝ) : ℂ) = 0; rw [← heq, Complex.ofReal_zero]
    have h0 : |z 0| ≤ 1 := by
      have hp : 0 < max (0 : ℝ) (1 - |z 0|) := by nlinarith [le_max_left (0 : ℝ) (1 - |z 1|)]
      by_contra hle; push Not at hle; rw [max_eq_left (by linarith)] at hp; linarith
    have h1 : |z 1| ≤ 1 := by
      have hp : 0 < max (0 : ℝ) (1 - |z 1|) := by nlinarith [le_max_left (0 : ℝ) (1 - |z 0|)]
      by_contra hle; push Not at hle; rw [max_eq_left (by linarith)] at hp; linarith
    exact hz fun i _ ↦ Fin.cases (abs_le.1 h0) (fun j ↦ Fin.fin_one_eq_zero j ▸ abs_le.1 h1) i
  let φ₀ : C(Fin 1 → ℝ, ℂ) := ⟨fun x ↦ ((max (0 : ℝ) (1 - |x 0|) : ℝ) : ℂ), by fun_prop⟩
  let σ : CLSentence := .windowQuant (-1) 1 (by norm_num) (.compactKernelOp κ hκ_supp (.pred φ₀))
  refine ⟨𝒟, hSeq, σ, h𝒟, hhSeq, ?_, fun ε hε ↦
    clSentence_ultraproduct_approx_cofinite 𝒟 h𝒟 hhSeq σ hε⟩
  intro hzero
  let k1 : ℝ → ℝ := fun t ↦ max 0 (1 - |t|)
  let C₀ : ℝ := ∫ y in Set.Icc (-1 : ℝ) 1, k1 y ^ 2
  let F : ℝ → ℝ := fun x ↦ k1 x * C₀
  have hF_cont : Continuous F := by dsimp [F, k1]; fun_prop
  have hf_eq : evalCont 1 σ Fin.elim0 = ((∫ x in Set.Icc (-1 : ℝ) 1, F x : ℝ) : ℂ) := by
    simp only [σ, evalCont_windowQuant, contWindowQuantifier_apply]
    have hinner : ∀ x : ℝ,
        evalCont 1 (.compactKernelOp κ hκ_supp (.pred φ₀))
          (Fin.cons x (Fin.elim0 : Fin 0 → ℝ)) = ((F x : ℝ) : ℂ) := fun x ↦ by
      let px : Fin 1 → ℝ := Fin.cons x Fin.elim0
      change evalCont 1 (.compactKernelOp κ hκ_supp (.pred φ₀)) px = ((F x : ℝ) : ℂ)
      rw [evalCont_compactKernelOp, contKernelApply_apply]
      have hcompl : ∀ y ∉ Set.Icc (-1 : ℝ) 1,
          κ (Fin.cons (px 0) (fun _ ↦ y)) *
            evalCont 1 (.pred φ₀) (Fin.cons y (Fin.tail px)) = 0 := fun y hy ↦ by
        have hgt : 1 < |y| := not_le.1 fun hle ↦ hy (abs_le.1 hle)
        simp [κ, max_eq_left (by linarith : 1 - |y| ≤ 0)]
      calc
        ∫ y : ℝ, κ (Fin.cons (px 0) (fun _ ↦ y)) *
            evalCont 1 (.pred φ₀) (Fin.cons y (Fin.tail px)) =
            ∫ y in Set.Icc (-1 : ℝ) 1,
              κ (Fin.cons (px 0) (fun _ ↦ y)) *
                evalCont 1 (.pred φ₀) (Fin.cons y (Fin.tail px)) :=
          (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
        _ = ∫ y in Set.Icc (-1 : ℝ) 1, ((k1 x * k1 y ^ 2 : ℝ) : ℂ) :=
          congrArg (fun g : ℝ → ℂ ↦ ∫ y in Set.Icc (-1 : ℝ) 1, g y) (funext fun y ↦ by
            simp [px, κ, φ₀, k1, sq]; ring)
        _ = ((∫ y in Set.Icc (-1 : ℝ) 1, k1 x * k1 y ^ 2 : ℝ) : ℂ) :=
          integral_ofReal (f := fun y ↦ k1 x * k1 y ^ 2)
        _ = ((F x : ℝ) : ℂ) := by
          rw [integral_const_mul]
    exact (congrArg (fun h : ℝ → ℂ ↦ ∫ x in Set.Icc (-1 : ℝ) 1, h x) (funext hinner)).trans
      (integral_ofReal (f := F))
  exact absurd (Complex.ofReal_eq_zero.1 (hf_eq.symm.trans hzero)) (by
    have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.Icc_subset_Icc (by norm_num) (by norm_num)
    have hk_cont : Continuous k1 := by dsimp [k1]; fun_prop
    have hC₀_low : (1 / 8 : ℝ) ≤ C₀ := by
      have hk2_int : IntegrableOn (fun y : ℝ ↦ k1 y ^ 2) (Set.Icc (-1 : ℝ) 1) volume :=
        (hk_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc
      have hc2 : (1 / 8 : ℝ) = ∫ _y in Set.Icc (0 : ℝ) (1 / 2), (1 / 4 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
      rw [hc2]
      refine (setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
        (hk2_int.mono_set hsub) measurableSet_Icc fun y hy ↦ ?_).trans
        (setIntegral_mono_set hk2_int (ae_of_all _ fun y ↦ sq_nonneg (k1 y)) hsub.eventuallySubset)
      have hy1 : 1 / 2 ≤ k1 y := le_trans (by rw [abs_of_nonneg hy.1]; linarith [hy.2])
        (le_max_right _ _)
      nlinarith
    have hF_int : IntegrableOn F (Set.Icc (-1 : ℝ) 1) volume :=
      hF_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hc1 : (1 / 32 : ℝ) = ∫ _x in Set.Icc (0 : ℝ) (1 / 2), (1 / 16 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    have hlow : (1 / 32 : ℝ) ≤ ∫ x in Set.Icc (-1 : ℝ) 1, F x := by
      rw [hc1]
      refine (setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
        (hF_int.mono_set hsub) measurableSet_Icc fun x hx ↦ ?_).trans
        (setIntegral_mono_set hF_int (ae_of_all _ fun x ↦
          mul_nonneg (le_max_left _ _) (by linarith)) hsub.eventuallySubset)
      have hx1 : 1 / 2 ≤ k1 x := le_trans (by rw [abs_of_nonneg hx.1]; linarith [hx.2])
        (le_max_right _ _)
      dsimp [F]; nlinarith
    linarith)

end Papers.arxiv_2511_01900
