module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martin, Ian R. Manchester, Luca
   Furieri, "Learning to optimize with guarantees: a complete characterization of linearly
   convergent algorithms", arXiv:2508.00775 (v2), https://arxiv.org/abs/2508.00775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearly Convergent Optimization Algorithms, Augmentations, and Regularity

This module formalizes the foundational objects, sequence spaces, causal history-dependent
algorithm dynamics, linear convergence classes, and update regularity theory from Andrea Martin,
Ian R. Manchester, and Luca Furieri, *Learning to Optimize with Guarantees: A Complete
Characterization of Linearly Convergent Algorithms* (`arXiv:2508.00775v2`), in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2508.00775».PolyClass`: the polynomial growth class $\mathcal{P}_m$ of real
  polynomials of degree at most $m$ that are strictly positive and monotonically non-decreasing
  on $[0, \infty)$ and satisfy $p(1) \ge 1$, together with closure under addition, positive
  affine combinations, multiplication by $X$, and variable rescaling $t \mapsto t / N$.
* `Papers.«arxiv-2508.00775».ExpDecaySeq`: the space $\ell_{\mathrm{exp}}(m, \gamma)$ of sequences
  in a seminormed group bounded by $p(t) \gamma^t$ for $\gamma \in (0, 1)$ and
  $p \in \mathcal{P}_m$, with algebraic closure, monotonicity in degree and rate, norm
  domination, convergence to zero, and a subsequence lower-bound refutation criterion.
* `Papers.«arxiv-2508.00775».fixedPointSet`, `Papers.«arxiv-2508.00775».Alg`,
  `Papers.«arxiv-2508.00775».ofBaseline`, `Papers.«arxiv-2508.00775».iterateHistory`,
  `Papers.«arxiv-2508.00775».iterates`, `Papers.«arxiv-2508.00775».augmentedAlg`,
  `Papers.«arxiv-2508.00775».constAug`, `Papers.«arxiv-2508.00775».periodicSignal`, and
  `Papers.«arxiv-2508.00775».matchingAug`: fixed-point sets $\mathrm{Fix}_\pi$, causal
  history-dependent update rules $\xi_{t+1} = \nu_t(F, \xi_{t:0})$, additive augmentations,
  $N$-periodic perturbations, stacked $N$-step recursions, and trajectory-matching augmentations.
* `Papers.«arxiv-2508.00775».CertifiesPExp`, `Papers.«arxiv-2508.00775».MemPExp`,
  `Papers.«arxiv-2508.00775».MemPExpHat`, and `Papers.«arxiv-2508.00775».MemExp`: the linear
  convergence classes $\mathtt{pExp}^\pi_{\mathcal{F}}(m, \gamma)$,
  $\widehat{\mathtt{pExp}}^\pi_{\mathcal{F}}(\gamma)$, and
  $\mathtt{Exp}^\pi_{\mathcal{F}}(\gamma)$, with the one-step contraction characterization
  `memExp_ofBaseline_iff` for stationary baseline operators.
* `Papers.«arxiv-2508.00775».updateSeq` and `Papers.«arxiv-2508.00775».IsRegularAlg`: the update
  sequence $u_t = \xi_{t+1} - \xi_t$ and regularity condition
  $u \in \ell_{\mathrm{exp}}(m, \gamma)$, automatic regularity of Lipschitz baselines
  (`isRegularAlg_ofBaseline_of_lipschitz`), and the cycling negation non-example
  (`negationAlg_memExp_and_not_isRegularAlg` and its `EuclideanSpace ℝ (Fin n)` specialization).

## Source correspondence

* Section 1, Notation (`main.tex`, lines 93–95): `PolyClass`, `ExpDecaySeq`, `fixedPointSet`.
* Section 2, equations (2)–(4), Definition 1, and Footnote 1 (`main.tex`, lines 113–143):
  `Alg`, `ofBaseline`, `iterateHistory`, `iterates`, `augmentedAlg`, `CertifiesPExp`, `MemPExp`,
  `MemPExpHat`, `MemExp`, `memExp_ofBaseline_iff`, `MemExp.memPExp_zero`, and
  `infDist_iterate_succ_le_of_memExp_ofBaseline`.
* Section 3, equation (5) and Appendix A stacked recursion (`main.tex`, lines 158–163, 534–554):
  `constAug`, `periodicSignal`, `iterates_periodicSignal_add_of_lt`, and
  `iterates_periodicSignal_mul_succ`.
* Section 3, Definition 2, cycling example, and Appendix B matching identity (`main.tex`,
  lines 177–183, 564–581): `updateSeq`, `IsRegularAlg`, `matchingAug`,
  `iterates_augmentedAlg_matchingAug`, `norm_apply_sub_self_le_of_lipschitzWith`,
  `isRegularAlg_ofBaseline_of_lipschitz`, `negationAlg_memExp_and_not_isRegularAlg`, and
  `negationAlg_memExp_and_not_isRegularAlg_euclideanSpace`.
-/

@[expose] public section

namespace Papers.arxiv_2508_00775

/-! ### Polynomial growth class $\mathcal{P}_m$ -/

/-- The polynomial growth class $\mathcal{P}_m$ of real polynomials $p$ of degree at most $m$ that
are strictly positive and monotonically non-decreasing on $[0, \infty)$ and satisfy $p(1) \ge 1$. -/
def PolyClass (m : ℕ) : Set (Polynomial ℝ) :=
  {p : Polynomial ℝ | p.natDegree ≤ m ∧ (∀ x : ℝ, 0 ≤ x → 0 < p.eval x) ∧
    MonotoneOn (fun x : ℝ ↦ p.eval x) (Set.Ici 0) ∧ 1 ≤ p.eval 1}

/-- Unfolding equation for `PolyClass`. -/
theorem polyClass_def (m : ℕ) :
    PolyClass m = {p : Polynomial ℝ | p.natDegree ≤ m ∧ (∀ x : ℝ, 0 ≤ x → 0 < p.eval x) ∧
      MonotoneOn (fun x : ℝ ↦ p.eval x) (Set.Ici 0) ∧ 1 ≤ p.eval 1} := rfl

/-- Membership characterization for `PolyClass`. -/
@[simp, grind =]
theorem mem_polyClass_iff {m : ℕ} {p : Polynomial ℝ} :
    p ∈ PolyClass m ↔ p.natDegree ≤ m ∧ (∀ x : ℝ, 0 ≤ x → 0 < p.eval x) ∧
      MonotoneOn (fun x : ℝ ↦ p.eval x) (Set.Ici 0) ∧ 1 ≤ p.eval 1 := Iff.rfl

/-- Every polynomial in `PolyClass m` has degree at most `m`. -/
theorem PolyClass.natDegree_le {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m) :
    p.natDegree ≤ m := hp.1

/-- Every polynomial in `PolyClass m` is strictly positive on `[0, ∞)`. -/
theorem PolyClass.eval_pos {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m)
    {x : ℝ} (hx : 0 ≤ x) : 0 < p.eval x := hp.2.1 x hx

/-- Every polynomial in `PolyClass m` is nonnegative on `[0, ∞)`. -/
theorem PolyClass.eval_nonneg {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p.eval x := (PolyClass.eval_pos hp hx).le

/-- Every polynomial in `PolyClass m` is monotonically non-decreasing on `[0, ∞)`. -/
theorem PolyClass.monotoneOn {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m) :
    MonotoneOn (fun x : ℝ ↦ p.eval x) (Set.Ici 0) := hp.2.2.1

/-- Pointwise monotonicity of `p.eval` on `[0, ∞)` for `p ∈ PolyClass m`. -/
theorem PolyClass.eval_mono {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : p.eval x ≤ p.eval y :=
  PolyClass.monotoneOn hp hx (hx.trans hxy) hxy

/-- Every polynomial in `PolyClass m` satisfies `1 ≤ p.eval 1`. -/
theorem PolyClass.one_le_eval_one {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m) :
    1 ≤ p.eval 1 := hp.2.2.2

/-- Every polynomial in `PolyClass m` is bounded below by `1` on `[1, ∞)`. -/
theorem PolyClass.one_le_eval {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m)
    {x : ℝ} (hx : 1 ≤ x) : 1 ≤ p.eval x :=
  (PolyClass.one_le_eval_one hp).trans (PolyClass.eval_mono hp zero_le_one hx)

/-- No polynomial in `PolyClass m` is the zero polynomial. -/
theorem PolyClass.ne_zero {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m) : p ≠ 0 := by
  intro hp0
  have hpos : 0 < p.eval 0 := PolyClass.eval_pos hp le_rfl
  simp [hp0] at hpos

/-- Any constant polynomial `C c` with `1 ≤ c` belongs to `PolyClass m`. -/
theorem const_mem_polyClass {m : ℕ} {c : ℝ} (hc : 1 ≤ c) : Polynomial.C c ∈ PolyClass m := by
  refine ⟨by simp, fun _ _ ↦ ?_, fun _ _ _ _ _ ↦ by simp, by simp [hc]⟩
  simp only [Polynomial.eval_C]
  linarith

/-- The constant polynomial `1` belongs to `PolyClass m` for every `m`. -/
theorem one_mem_polyClass (m : ℕ) : (1 : Polynomial ℝ) ∈ PolyClass m := by
  simpa using const_mem_polyClass (m := m) le_rfl

/-- `PolyClass` is monotone with respect to the degree bound `m`. -/
theorem PolyClass.mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : PolyClass m₁ ⊆ PolyClass m₂ :=
  fun _ hp ↦ ⟨hp.1.trans h, hp.2.1, hp.2.2.1, hp.2.2.2⟩

/-- `PolyClass m` is closed under addition. -/
theorem PolyClass.add {m : ℕ} {p q : Polynomial ℝ}
    (hp : p ∈ PolyClass m) (hq : q ∈ PolyClass m) : p + q ∈ PolyClass m := by
  refine ⟨(Polynomial.natDegree_add_le p q).trans (max_le hp.1 hq.1), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Polynomial.eval_add]
    exact add_pos (PolyClass.eval_pos hp hx) (PolyClass.eval_pos hq hx)
  · intro x hx y hy hxy
    change (p + q).eval x ≤ (p + q).eval y
    simp only [Polynomial.eval_add]
    exact add_le_add (PolyClass.monotoneOn hp hx hy hxy) (PolyClass.monotoneOn hq hx hy hxy)
  · simp only [Polynomial.eval_add]
    linarith [PolyClass.one_le_eval_one hp, PolyClass.one_le_eval_one hq]

/-- Positive affine combinations `C b + C a * p` with `0 ≤ b`, `0 < a`, and `1 ≤ b + a * p(1)`
preserve `PolyClass m`. -/
theorem PolyClass.const_add_mul_of_pos {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m)
    {b a : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (h1 : 1 ≤ b + a * p.eval 1) :
    Polynomial.C b + Polynomial.C a * p ∈ PolyClass m := by
  refine ⟨?_, ?_, ?_, by simpa using h1⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le a p).trans hp.1
  · intro x hx
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact add_pos_of_nonneg_of_pos hb (mul_pos ha (PolyClass.eval_pos hp hx))
  · intro x hx y hy hxy
    change (Polynomial.C b + Polynomial.C a * p).eval x ≤
      (Polynomial.C b + Polynomial.C a * p).eval y
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have hmul : a * p.eval x ≤ a * p.eval y :=
      mul_le_mul_of_nonneg_left (PolyClass.monotoneOn hp hx hy hxy) ha.le
    linarith

/-- If `p ∈ PolyClass m`, `1 ≤ c`, and `0 ≤ a`, then `C c + C a * X * p ∈ PolyClass (m + 1)`. -/
theorem PolyClass.const_add_mul_X_mul {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m)
    {c a : ℝ} (hc : 1 ≤ c) (ha : 0 ≤ a) :
    Polynomial.C c + Polynomial.C a * Polynomial.X * p ∈ PolyClass (m + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    calc (Polynomial.C a * Polynomial.X * p).natDegree
        ≤ (Polynomial.C a * Polynomial.X).natDegree + p.natDegree := Polynomial.natDegree_mul_le
      _ ≤ (Polynomial.C a).natDegree + Polynomial.X.natDegree + p.natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le p.natDegree
      _ ≤ 0 + 1 + m := by
          gcongr
          · simp
          · exact Polynomial.natDegree_X_le
          · exact hp.1
      _ = m + 1 := by omega
  · intro x hx
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hmul : 0 ≤ a * x * p.eval x :=
      mul_nonneg (mul_nonneg ha hx) (PolyClass.eval_nonneg hp hx)
    linarith
  · intro x hx y hy hxy
    change (Polynomial.C c + Polynomial.C a * Polynomial.X * p).eval x ≤
      (Polynomial.C c + Polynomial.C a * Polynomial.X * p).eval y
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hxp : x * p.eval x ≤ y * p.eval y :=
      mul_le_mul hxy (PolyClass.monotoneOn hp hx hy hxy) (PolyClass.eval_nonneg hp hx) hy
    have haxp : a * (x * p.eval x) ≤ a * (y * p.eval y) := mul_le_mul_of_nonneg_left hxp ha
    linarith
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one]
    have hpos : 0 ≤ a * p.eval 1 := mul_nonneg ha (PolyClass.eval_nonneg hp zero_le_one)
    linarith

/-- Evaluation formula for the rescaled polynomial `C K * q.comp (C (1 / N) * X)`. -/
theorem eval_C_mul_comp_div_nat (K : ℝ) (q : Polynomial ℝ) (N : ℕ) (x : ℝ) :
    (Polynomial.C K * q.comp (Polynomial.C (1 / (N : ℝ)) * Polynomial.X)).eval x =
      K * q.eval (x / (N : ℝ)) := by
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
  rw [one_div_mul_eq_div]

/-- Rescaling the variable of `q ∈ PolyClass m` by `1 / N` and multiplying by `K > 0` preserves
`PolyClass m` provided `1 ≤ K * q.eval (1 / N)`. -/
theorem PolyClass.comp_div_nat {m : ℕ} {q : Polynomial ℝ} (hq : q ∈ PolyClass m)
    {N : ℕ} (hN : 0 < N) {K : ℝ} (hK : 0 < K) (h1 : 1 ≤ K * q.eval (1 / (N : ℝ))) :
    Polynomial.C K * q.comp (Polynomial.C (1 / (N : ℝ)) * Polynomial.X) ∈ PolyClass m := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨?_, ?_, ?_, by rwa [eval_C_mul_comp_div_nat]⟩
  · calc (Polynomial.C K * q.comp (Polynomial.C (1 / (N : ℝ)) * Polynomial.X)).natDegree
        ≤ (q.comp (Polynomial.C (1 / (N : ℝ)) * Polynomial.X)).natDegree :=
          Polynomial.natDegree_C_mul_le K _
      _ ≤ q.natDegree * (Polynomial.C (1 / (N : ℝ)) * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ q.natDegree * 1 := by
          gcongr
          calc (Polynomial.C (1 / (N : ℝ)) * Polynomial.X).natDegree
              ≤ Polynomial.X.natDegree := Polynomial.natDegree_C_mul_le _ _
            _ ≤ 1 := Polynomial.natDegree_X_le
      _ ≤ m := by simpa using hq.1
  · intro x hx
    rw [eval_C_mul_comp_div_nat]
    exact mul_pos hK (PolyClass.eval_pos hq (div_nonneg hx hNR.le))
  · intro x hx y hy hxy
    change (Polynomial.C K * q.comp (Polynomial.C (1 / (N : ℝ)) * Polynomial.X)).eval x ≤
      (Polynomial.C K * q.comp (Polynomial.C (1 / (N : ℝ)) * Polynomial.X)).eval y
    rw [eval_C_mul_comp_div_nat, eval_C_mul_comp_div_nat]
    have hxN : (0 : ℝ) ≤ x / (N : ℝ) := div_nonneg hx hNR.le
    have hyN : (0 : ℝ) ≤ y / (N : ℝ) := div_nonneg hy hNR.le
    have hxyN : x / (N : ℝ) ≤ y / (N : ℝ) := div_le_div_of_nonneg_right hxy hNR.le
    exact mul_le_mul_of_nonneg_left (PolyClass.monotoneOn hq hxN hyN hxyN) hK.le

/-! ### Exponentially decaying sequences $\ell_{\mathrm{exp}}(m, \gamma)$ -/

/-- The class $\ell_{\mathrm{exp}}(m, \gamma)$ of sequences `x : ℕ → Ξ` bounded in norm by
`p.eval t * γ ^ t` for `γ ∈ (0, 1)` and some polynomial `p ∈ PolyClass m`. -/
def ExpDecaySeq (Ξ : Type*) [SeminormedAddCommGroup Ξ] (m : ℕ) (γ : ℝ) : Set (ℕ → Ξ) :=
  {x : ℕ → Ξ | γ ∈ Set.Ioo 0 1 ∧
    ∃ p ∈ PolyClass m, ∀ t : ℕ, ‖x t‖ ≤ p.eval (t : ℝ) * γ ^ t}

/-- Unfolding equation for `ExpDecaySeq`. -/
theorem expDecaySeq_def (Ξ : Type*) [SeminormedAddCommGroup Ξ] (m : ℕ) (γ : ℝ) :
    ExpDecaySeq Ξ m γ = {x : ℕ → Ξ | γ ∈ Set.Ioo 0 1 ∧
      ∃ p ∈ PolyClass m, ∀ t : ℕ, ‖x t‖ ≤ p.eval (t : ℝ) * γ ^ t} := rfl

/-- Membership characterization for `ExpDecaySeq`. -/
@[simp, grind =]
theorem mem_expDecaySeq_iff {Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {m : ℕ} {γ : ℝ} {x : ℕ → Ξ} :
    x ∈ ExpDecaySeq Ξ m γ ↔
      γ ∈ Set.Ioo 0 1 ∧ ∃ p ∈ PolyClass m, ∀ t : ℕ, ‖x t‖ ≤ p.eval (t : ℝ) * γ ^ t := Iff.rfl

/-- The zero sequence belongs to `ExpDecaySeq Ξ m γ` for every `m` and `γ ∈ (0, 1)`. -/
theorem zero_mem_expDecaySeq {Ξ : Type*} [SeminormedAddCommGroup Ξ] (m : ℕ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 1) : (0 : ℕ → Ξ) ∈ ExpDecaySeq Ξ m γ := by
  refine ⟨hγ, 1, one_mem_polyClass m, fun t ↦ ?_⟩
  simp only [Pi.zero_apply, norm_zero, Polynomial.eval_one, one_mul]
  exact pow_nonneg hγ.1.le t

/-- `ExpDecaySeq Ξ m γ` is closed under negation. -/
theorem neg_mem_expDecaySeq {Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {m : ℕ} {γ : ℝ} {x : ℕ → Ξ} (hx : x ∈ ExpDecaySeq Ξ m γ) :
    -x ∈ ExpDecaySeq Ξ m γ := by
  rcases hx with ⟨hγ, p, hp, hbound⟩
  exact ⟨hγ, p, hp, fun t ↦ by simpa using hbound t⟩

/-- `ExpDecaySeq Ξ m γ` is closed under addition. -/
theorem add_mem_expDecaySeq {Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {m : ℕ} {γ : ℝ} {x y : ℕ → Ξ}
    (hx : x ∈ ExpDecaySeq Ξ m γ) (hy : y ∈ ExpDecaySeq Ξ m γ) :
    x + y ∈ ExpDecaySeq Ξ m γ := by
  rcases hx with ⟨hγ, p, hp, hxp⟩
  rcases hy with ⟨_, q, hq, hyq⟩
  refine ⟨hγ, p + q, PolyClass.add hp hq, fun t ↦ ?_⟩
  calc ‖(x + y) t‖ = ‖x t + y t‖ := rfl
    _ ≤ ‖x t‖ + ‖y t‖ := norm_add_le (x t) (y t)
    _ ≤ p.eval (t : ℝ) * γ ^ t + q.eval (t : ℝ) * γ ^ t := add_le_add (hxp t) (hyq t)
    _ = (p + q).eval (t : ℝ) * γ ^ t := by simp [add_mul]

/-- `ExpDecaySeq Ξ m γ` is closed under subtraction. -/
theorem sub_mem_expDecaySeq {Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {m : ℕ} {γ : ℝ} {x y : ℕ → Ξ}
    (hx : x ∈ ExpDecaySeq Ξ m γ) (hy : y ∈ ExpDecaySeq Ξ m γ) :
    x - y ∈ ExpDecaySeq Ξ m γ := by
  rw [sub_eq_add_neg]
  exact add_mem_expDecaySeq hx (neg_mem_expDecaySeq hy)

/-- `ExpDecaySeq` is monotone in the polynomial degree `m`. -/
theorem ExpDecaySeq.mono_deg {Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {m₁ m₂ : ℕ} {γ : ℝ} (hm : m₁ ≤ m₂) :
    ExpDecaySeq Ξ m₁ γ ⊆ ExpDecaySeq Ξ m₂ γ :=
  fun _ ⟨hγ, p, hp, hbound⟩ ↦ ⟨hγ, p, PolyClass.mono hm hp, hbound⟩

/-- `ExpDecaySeq` is monotone in the exponential rate `γ` within `(0, 1)`. -/
theorem ExpDecaySeq.mono_rate {Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {m : ℕ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1) :
    ExpDecaySeq Ξ m γ₁ ⊆ ExpDecaySeq Ξ m γ₂ := by
  rintro x ⟨hγ₁, p, hp, hbound⟩
  refine ⟨⟨hγ₁.1.trans_le hγ, hγ₂⟩, p, hp, fun t ↦ (hbound t).trans ?_⟩
  have hpt : 0 ≤ p.eval (t : ℝ) := PolyClass.eval_nonneg hp (Nat.cast_nonneg t)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ₁.1.le hγ t) hpt

/-- Norm domination: if `y ∈ ExpDecaySeq Ξ' m γ` and `‖x t‖ ≤ C * ‖y t‖` with `0 ≤ C`, then
`x ∈ ExpDecaySeq Ξ m γ`. -/
theorem mem_expDecaySeq_of_norm_le {Ξ Ξ' : Type*}
    [SeminormedAddCommGroup Ξ] [SeminormedAddCommGroup Ξ']
    {m : ℕ} {γ C : ℝ} {x : ℕ → Ξ} {y : ℕ → Ξ'}
    (hy : y ∈ ExpDecaySeq Ξ' m γ) (hC : 0 ≤ C) (hle : ∀ t : ℕ, ‖x t‖ ≤ C * ‖y t‖) :
    x ∈ ExpDecaySeq Ξ m γ := by
  rcases hy with ⟨hγ, p, hp, hyp⟩
  let a : ℝ := max C 1
  have ha1 : 1 ≤ a := le_max_right C 1
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hCa : C ≤ a := le_max_left C 1
  have hp1 : 1 ≤ 0 + a * p.eval 1 := by
    have hmul : 1 * 1 ≤ a * p.eval 1 :=
      mul_le_mul ha1 (PolyClass.one_le_eval_one hp) zero_le_one ha0.le
    linarith
  refine ⟨hγ, Polynomial.C 0 + Polynomial.C a * p,
    PolyClass.const_add_mul_of_pos hp le_rfl ha0 hp1, fun t ↦ ?_⟩
  have hpt : 0 ≤ p.eval (t : ℝ) * γ ^ t :=
    mul_nonneg (PolyClass.eval_nonneg hp (Nat.cast_nonneg t)) (pow_nonneg hγ.1.le t)
  have heval : (Polynomial.C 0 + Polynomial.C a * p).eval (t : ℝ) * γ ^ t =
      a * (p.eval (t : ℝ) * γ ^ t) := by
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, zero_add]
    ring
  rw [heval]
  calc ‖x t‖ ≤ C * ‖y t‖ := hle t
    _ ≤ C * (p.eval (t : ℝ) * γ ^ t) := mul_le_mul_of_nonneg_left (hyp t) hC
    _ ≤ a * (p.eval (t : ℝ) * γ ^ t) := mul_le_mul_of_nonneg_right hCa hpt

/-- For any real polynomial `p` and `0 ≤ γ < 1`, `p.eval t * γ ^ t → 0` as `t → ∞`. -/
theorem tendsto_eval_mul_pow_atTop_zero (p : Polynomial ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    Filter.Tendsto (fun t : ℕ ↦ p.eval (t : ℝ) * γ ^ t) Filter.atTop (nhds 0) := by
  have hsum : ∀ n : ℕ, Filter.Tendsto
      (fun t : ℕ ↦ ∑ i ∈ Finset.range n, p.coeff i * ((t : ℝ) ^ i * γ ^ t))
      Filter.atTop (nhds 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hterm : Filter.Tendsto (fun t : ℕ ↦ p.coeff n * ((t : ℝ) ^ n * γ ^ t))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_const_mul_const_pow_of_lt_one n hγ₀ hγ₁).const_mul (p.coeff n)
      have hadd := ih.add hterm
      rw [add_zero] at hadd
      simpa only [Finset.sum_range_succ] using hadd
  have heq : (fun t : ℕ ↦ p.eval (t : ℝ) * γ ^ t) =
      fun t : ℕ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ((t : ℝ) ^ i * γ ^ t) := by
    ext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  exact hsum (p.natDegree + 1)

/-- Every sequence in `ExpDecaySeq Ξ m γ` converges to `0` as `t → ∞`. -/
theorem tendsto_zero_of_mem_expDecaySeq {Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {m : ℕ} {γ : ℝ} {x : ℕ → Ξ} (hx : x ∈ ExpDecaySeq Ξ m γ) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  rcases hx with ⟨hγ, p, _, hbound⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eval_mul_pow_atTop_zero p hγ.1.le hγ.2) (fun t ↦ norm_nonneg (x t)) hbound

/-- Lower-bound refutation criterion: if along a positive-period arithmetic subsequence
`N * (k + 1)` the norm `‖x (N * (k + 1))‖` is bounded below by `c * γ₂ ^ (N * (k + 1))` with
`0 < γ₁ < γ₂` and `0 < c`, then `x ∉ ExpDecaySeq Ξ m γ₁` for every degree `m`. -/
theorem not_mem_expDecaySeq_of_subseq_ge {Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {γ₁ γ₂ c : ℝ} {N : ℕ} {x : ℕ → Ξ}
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ < γ₂) (hc : 0 < c) (hN : 0 < N)
    (hsub : ∀ k : ℕ, c * γ₂ ^ (N * (k + 1)) ≤ ‖x (N * (k + 1))‖) (m : ℕ) :
    x ∉ ExpDecaySeq Ξ m γ₁ := by
  rintro ⟨_, p, _, hbound⟩
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγ₁₂
  have hdiv₀ : 0 ≤ γ₁ / γ₂ := div_nonneg hγ₁.le hγ₂.le
  have hdiv₁ : γ₁ / γ₂ < 1 := (div_lt_one hγ₂).mpr hγ₁₂
  have hsub_atTop : Filter.Tendsto (fun k : ℕ ↦ N * (k + 1)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun k hk ↦ ?_⟩
    calc b ≤ 1 * (k + 1) := by omega
      _ ≤ N * (k + 1) := Nat.mul_le_mul_right (k + 1) hN
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ p.eval ((N * (k + 1) : ℕ) : ℝ) * (γ₁ / γ₂) ^ (N * (k + 1)))
      Filter.atTop (nhds 0) :=
    (tendsto_eval_mul_pow_atTop_zero p hdiv₀ hdiv₁).comp hsub_atTop
  rcases (htend.eventually (gt_mem_nhds hc)).exists with ⟨k, hk⟩
  have hpow_pos : 0 < γ₂ ^ (N * (k + 1)) := pow_pos hγ₂ (N * (k + 1))
  have hle : c * γ₂ ^ (N * (k + 1)) ≤
      p.eval ((N * (k + 1) : ℕ) : ℝ) * γ₁ ^ (N * (k + 1)) :=
    (hsub k).trans (hbound (N * (k + 1)))
  have hcle : c ≤ p.eval ((N * (k + 1) : ℕ) : ℝ) * (γ₁ / γ₂) ^ (N * (k + 1)) := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hpow_pos]
    exact hle
  linarith

/-! ### Fixed-point sets, causal history-dependent algorithms, iterates, and augmentations -/

/-- The set $\mathrm{Fix}_\pi$ of fixed points of the baseline operator `π F`. -/
def fixedPointSet {Prob Ξ : Type*} (π : Prob → Ξ → Ξ) (F : Prob) : Set Ξ :=
  Function.fixedPoints (π F)

/-- Unfolding equation for `fixedPointSet`. -/
theorem fixedPointSet_def {Prob Ξ : Type*} (π : Prob → Ξ → Ξ) (F : Prob) :
    fixedPointSet π F = Function.fixedPoints (π F) := rfl

/-- Membership in `fixedPointSet π F` is fixed-point invariance `π F ξ = ξ`. -/
@[simp, grind =]
theorem mem_fixedPointSet_iff {Prob Ξ : Type*} {π : Prob → Ξ → Ξ} {F : Prob} {ξ : Ξ} :
    ξ ∈ fixedPointSet π F ↔ π F ξ = ξ := Iff.rfl

/-- Causal history-dependent optimization algorithms: at step `t`, an algorithm maps a problem
instance `F : Prob` and the state trajectory history `hist : Fin (t + 1) → Ξ` to the next state. -/
abbrev Alg (Prob Ξ : Type*) : Type _ := ∀ t : ℕ, Prob → (Fin (t + 1) → Ξ) → Ξ

/-- Embedding of a stationary Markovian baseline operator `π : Prob → Ξ → Ξ` as a causal
algorithm `ν_t(F, ξ_{t:0}) = π(F, ξ_t)`. -/
def ofBaseline {Prob Ξ : Type*} (π : Prob → Ξ → Ξ) : Alg Prob Ξ :=
  fun t F hist ↦ π F (hist (Fin.last t))

/-- Unfolding equation for `ofBaseline`. -/
theorem ofBaseline_def {Prob Ξ : Type*} (π : Prob → Ξ → Ξ) :
    ofBaseline π = fun t F hist ↦ π F (hist (Fin.last t)) := rfl

/-- Evaluation of `ofBaseline π` on a history tuple picks the latest iterate `hist (Fin.last t)`. -/
@[simp, grind =]
theorem ofBaseline_apply {Prob Ξ : Type*} (π : Prob → Ξ → Ξ) (t : ℕ) (F : Prob)
    (hist : Fin (t + 1) → Ξ) :
    ofBaseline π t F hist = π F (hist (Fin.last t)) := rfl

/-- The finite state history tuple `(ξ_0, ..., ξ_t) : Fin (t + 1) → Ξ` generated by running `ν`
on problem `F` from initial condition `ξ₀`. -/
def iterateHistory {Prob Ξ : Type*} (ν : Alg Prob Ξ) (F : Prob) (ξ₀ : Ξ) :
    ∀ t : ℕ, Fin (t + 1) → Ξ
  | 0 => fun _ ↦ ξ₀
  | t + 1 => Fin.snoc (iterateHistory ν F ξ₀ t) (ν t F (iterateHistory ν F ξ₀ t))

/-- The state sequence `ξ_t` generated by running algorithm `ν` on problem `F` from `ξ₀`. -/
def iterates {Prob Ξ : Type*} (ν : Alg Prob Ξ) (F : Prob) (ξ₀ : Ξ) (t : ℕ) : Ξ :=
  iterateHistory ν F ξ₀ t (Fin.last t)

/-- Unfolding equation for `iterates`. -/
theorem iterates_def {Prob Ξ : Type*} (ν : Alg Prob Ξ) (F : Prob) (ξ₀ : Ξ) (t : ℕ) :
    iterates ν F ξ₀ t = iterateHistory ν F ξ₀ t (Fin.last t) := rfl

/-- Initial condition of `iterates`. -/
@[simp, grind =]
theorem iterates_zero {Prob Ξ : Type*} (ν : Alg Prob Ξ) (F : Prob) (ξ₀ : Ξ) :
    iterates ν F ξ₀ 0 = ξ₀ := rfl

/-- One-step recursion `ξ_{t+1} = ν_t(F, ξ_{t:0})` for `iterates`. -/
@[simp, grind =]
theorem iterates_succ {Prob Ξ : Type*} (ν : Alg Prob Ξ) (F : Prob) (ξ₀ : Ξ) (t : ℕ) :
    iterates ν F ξ₀ (t + 1) = ν t F (iterateHistory ν F ξ₀ t) := by
  simp [iterates, iterateHistory]

/-- Every entry `i : Fin (t + 1)` of `iterateHistory ν F ξ₀ t` equals `iterates ν F ξ₀ i.1`. -/
@[simp, grind =]
theorem iterateHistory_apply {Prob Ξ : Type*} (ν : Alg Prob Ξ) (F : Prob) (ξ₀ : Ξ) :
    ∀ (t : ℕ) (i : Fin (t + 1)), iterateHistory ν F ξ₀ t i = iterates ν F ξ₀ i.1
  | 0, i => by
    have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
    rw [hi]
    rfl
  | t + 1, i => by
    refine Fin.lastCases (by simp [iterates, iterateHistory]) (fun j ↦ ?_) i
    rw [iterateHistory, Fin.snoc_castSucc, Fin.val_castSucc, iterateHistory_apply ν F ξ₀ t j]

/-- The iterates of a stationary baseline `ofBaseline π` coincide with `(π F)^[t] ξ₀`. -/
@[simp, grind =]
theorem iterates_ofBaseline {Prob Ξ : Type*} (π : Prob → Ξ → Ξ) (F : Prob) (ξ₀ : Ξ) :
    ∀ t : ℕ, iterates (ofBaseline π) F ξ₀ t = (π F)^[t] ξ₀
  | 0 => rfl
  | t + 1 => by
    rw [iterates_succ, ofBaseline_apply, iterateHistory_apply, Fin.val_last,
      iterates_ofBaseline π F ξ₀ t, Function.iterate_succ_apply']

/-- Augmented update rule `ν_t(F, ξ_{t:0}) = π(F, ξ_t) + v_t(F, ξ_{t:0})`. -/
def augmentedAlg {Prob Ξ : Type*} [Add Ξ] (π : Prob → Ξ → Ξ) (v : Alg Prob Ξ) : Alg Prob Ξ :=
  fun t F hist ↦ π F (hist (Fin.last t)) + v t F hist

/-- Unfolding equation for `augmentedAlg`. -/
theorem augmentedAlg_def {Prob Ξ : Type*} [Add Ξ] (π : Prob → Ξ → Ξ) (v : Alg Prob Ξ) :
    augmentedAlg π v = fun t F hist ↦ π F (hist (Fin.last t)) + v t F hist := rfl

/-- Pointwise evaluation of `augmentedAlg`. -/
@[simp, grind =]
theorem augmentedAlg_apply {Prob Ξ : Type*} [Add Ξ] (π : Prob → Ξ → Ξ) (v : Alg Prob Ξ)
    (t : ℕ) (F : Prob) (hist : Fin (t + 1) → Ξ) :
    augmentedAlg π v t F hist = π F (hist (Fin.last t)) + v t F hist := rfl

/-- One-step recursion `ξ_{t+1} = π(F, ξ_t) + v_t(F, ξ_{t:0})` for `augmentedAlg`. -/
theorem iterates_augmentedAlg_succ {Prob Ξ : Type*} [Add Ξ] (π : Prob → Ξ → Ξ) (v : Alg Prob Ξ)
    (F : Prob) (ξ₀ : Ξ) (t : ℕ) :
    iterates (augmentedAlg π v) F ξ₀ (t + 1) =
      π F (iterates (augmentedAlg π v) F ξ₀ t) +
        v t F (iterateHistory (augmentedAlg π v) F ξ₀ t) := by
  simp

/-- Open-loop (history- and problem-independent) augmentation built from a sequence `vSeq`. -/
def constAug {Prob Ξ : Type*} (vSeq : ℕ → Ξ) : Alg Prob Ξ := fun t _ _ ↦ vSeq t

/-- Unfolding equation for `constAug`. -/
theorem constAug_def {Prob Ξ : Type*} (vSeq : ℕ → Ξ) :
    constAug (Prob := Prob) vSeq = fun t _ _ ↦ vSeq t := rfl

/-- Pointwise evaluation of `constAug`. -/
@[simp, grind =]
theorem constAug_apply {Prob Ξ : Type*} (vSeq : ℕ → Ξ) (t : ℕ) (F : Prob)
    (hist : Fin (t + 1) → Ξ) : constAug vSeq t F hist = vSeq t := rfl

/-- Periodic zero-padded perturbation signal injecting `w ((t + 1) / N - 1)` whenever `N ≠ 0`
and `N` divides `t + 1`, and `0` otherwise. -/
def periodicSignal {Ξ : Type*} [Zero Ξ] (N : ℕ) (w : ℕ → Ξ) (t : ℕ) : Ξ :=
  if N ≠ 0 ∧ (t + 1) % N = 0 then w ((t + 1) / N - 1) else 0

/-- Unfolding equation for `periodicSignal`. -/
theorem periodicSignal_def {Ξ : Type*} [Zero Ξ] (N : ℕ) (w : ℕ → Ξ) (t : ℕ) :
    periodicSignal N w t = if N ≠ 0 ∧ (t + 1) % N = 0 then w ((t + 1) / N - 1) else 0 := rfl

/-- Evaluation of `periodicSignal` when `N ≠ 0` and `N ∣ t + 1`. -/
theorem periodicSignal_of_dvd {Ξ : Type*} [Zero Ξ] {N : ℕ} (w : ℕ → Ξ) {t : ℕ}
    (hN : N ≠ 0) (hdvd : N ∣ t + 1) :
    periodicSignal N w t = w ((t + 1) / N - 1) := by
  have hmod : (t + 1) % N = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp [periodicSignal, hN, hmod]

/-- Evaluation of `periodicSignal` when `N` does not divide `t + 1`. -/
theorem periodicSignal_of_not_dvd {Ξ : Type*} [Zero Ξ] {N : ℕ} (w : ℕ → Ξ) {t : ℕ}
    (hdvd : ¬ N ∣ t + 1) : periodicSignal N w t = 0 := by
  have hmod : (t + 1) % N ≠ 0 := fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)
  simp [periodicSignal, hmod]

/-- At `t = N * (k + 1) - 1` for `0 < N`, `periodicSignal N w t` equals `w k`. -/
@[simp, grind =]
theorem periodicSignal_mul_succ_sub_one {Ξ : Type*} [Zero Ξ] {N : ℕ} (hN : 0 < N)
    (w : ℕ → Ξ) (k : ℕ) : periodicSignal N w (N * (k + 1) - 1) = w k := by
  have hpos : 1 ≤ N * (k + 1) := Nat.mul_pos hN (Nat.succ_pos k)
  have hadd : N * (k + 1) - 1 + 1 = N * (k + 1) := Nat.sub_add_cancel hpos
  rw [periodicSignal_of_dvd w hN.ne' ⟨k + 1, hadd⟩, hadd,
    Nat.mul_div_right (k + 1) hN, Nat.add_sub_cancel]

/-- With period `N = 1`, `periodicSignal 1 w` injects `w t` at every step `t`. -/
@[simp, grind =]
theorem periodicSignal_one {Ξ : Type*} [Zero Ξ] (w : ℕ → Ξ) (t : ℕ) :
    periodicSignal 1 w t = w t := by simp [periodicSignal, Nat.mod_one]

/-- Between periodic perturbation instants (`s < N`), `iterates` along `periodicSignal N w`
evolves purely under unperturbed powers `(π F)^[s]` from `ξ (N * k)`. -/
theorem iterates_periodicSignal_add_of_lt {Prob Ξ : Type*} [AddZeroClass Ξ]
    (π : Prob → Ξ → Ξ) {N : ℕ} (w : ℕ → Ξ) (F : Prob) (ξ₀ : Ξ) (k : ℕ) :
    ∀ {s : ℕ}, s < N →
      iterates (augmentedAlg π (constAug (periodicSignal N w))) F ξ₀ (N * k + s) =
        (π F)^[s] (iterates (augmentedAlg π (constAug (periodicSignal N w))) F ξ₀ (N * k))
  | 0, _ => by simp
  | s + 1, hs => by
    have hs' : s < N := Nat.lt_of_succ_lt hs
    have hndvd : ¬ N ∣ (N * k + s) + 1 := by
      intro hdvd
      have hmod0 : (N * k + (s + 1)) % N = 0 := by
        simpa [Nat.add_assoc] using Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs] at hmod0
      omega
    rw [← Nat.add_assoc, iterates_augmentedAlg_succ, constAug_apply,
      periodicSignal_of_not_dvd w hndvd, add_zero,
      iterates_periodicSignal_add_of_lt π w F ξ₀ k hs', Function.iterate_succ_apply']

/-- At multiples `N * k` (`0 < N`), `iterates` along `periodicSignal N w` satisfies the stacked
`N`-step recursion `ζ (k + 1) = (π F)^[N] (ζ k) + w k`. -/
theorem iterates_periodicSignal_mul_succ {Prob Ξ : Type*} [AddZeroClass Ξ]
    (π : Prob → Ξ → Ξ) {N : ℕ} (hN : 0 < N) (w : ℕ → Ξ) (F : Prob) (ξ₀ : Ξ) (k : ℕ) :
    iterates (augmentedAlg π (constAug (periodicSignal N w))) F ξ₀ (N * (k + 1)) =
      (π F)^[N] (iterates (augmentedAlg π (constAug (periodicSignal N w))) F ξ₀ (N * k)) +
        w k := by
  let ζ₀ := iterates (augmentedAlg π (constAug (periodicSignal N w))) F ξ₀ (N * k)
  have hsub_lt : N - 1 < N := Nat.sub_lt hN zero_lt_one
  have hstep : N * (k + 1) = (N * k + (N - 1)) + 1 := by
    calc N * (k + 1) = N * k + N := Nat.mul_succ N k
      _ = N * k + (N - 1 + 1) := by rw [Nat.sub_add_cancel hN]
      _ = (N * k + (N - 1)) + 1 := (Nat.add_assoc _ _ _).symm
  have hidx : N * k + (N - 1) = N * (k + 1) - 1 := by omega
  have hiter : (π F) ((π F)^[N - 1] ζ₀) = (π F)^[N] ζ₀ := by
    have h := (Function.iterate_succ_apply' (π F) (N - 1) ζ₀).symm
    rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hN] at h
  rw [hstep, iterates_augmentedAlg_succ, constAug_apply,
    iterates_periodicSignal_add_of_lt π w F ξ₀ k hsub_lt, hiter, hidx,
    periodicSignal_mul_succ_sub_one hN w k]

/-- Equivalence between `N`-subsampled iterates under `periodicSignal N w` and the iterates of
the `N`-fold baseline `fun F ξ ↦ (π F)^[N] ξ` augmented by `constAug w`. -/
theorem iterates_periodicSignal_mul_eq_iterates_iterate {Prob Ξ : Type*} [AddZeroClass Ξ]
    (π : Prob → Ξ → Ξ) {N : ℕ} (hN : 0 < N) (w : ℕ → Ξ) (F : Prob) (ξ₀ : Ξ) :
    ∀ k : ℕ,
      iterates (augmentedAlg π (constAug (periodicSignal N w))) F ξ₀ (N * k) =
        iterates (augmentedAlg (fun F ξ ↦ (π F)^[N] ξ) (constAug w)) F ξ₀ k
  | 0 => by simp
  | k + 1 => by
    rw [iterates_periodicSignal_mul_succ π hN w F ξ₀ k, iterates_augmentedAlg_succ,
      constAug_apply, iterates_periodicSignal_mul_eq_iterates_iterate π hN w F ξ₀ k]

/-- Trajectory-matching augmentation `v_t(F, ξ_{t:0}) = -π(F, ξ_t) + σ_t(F, ξ_{t:0})` that
reproduces the target algorithm `σ` when added to `π`. -/
def matchingAug {Prob Ξ : Type*} [AddCommGroup Ξ] (π : Prob → Ξ → Ξ) (σ : Alg Prob Ξ) :
    Alg Prob Ξ := fun t F hist ↦ -π F (hist (Fin.last t)) + σ t F hist

/-- Unfolding equation for `matchingAug`. -/
theorem matchingAug_def {Prob Ξ : Type*} [AddCommGroup Ξ] (π : Prob → Ξ → Ξ) (σ : Alg Prob Ξ) :
    matchingAug π σ = fun t F hist ↦ -π F (hist (Fin.last t)) + σ t F hist := rfl

/-- Pointwise evaluation of `matchingAug`. -/
@[simp, grind =]
theorem matchingAug_apply {Prob Ξ : Type*} [AddCommGroup Ξ] (π : Prob → Ξ → Ξ)
    (σ : Alg Prob Ξ) (t : ℕ) (F : Prob) (hist : Fin (t + 1) → Ξ) :
    matchingAug π σ t F hist = -π F (hist (Fin.last t)) + σ t F hist := rfl

/-- Augmenting `π` by `matchingAug π σ` yields `σ` identically as a causal algorithm. -/
theorem augmentedAlg_matchingAug {Prob Ξ : Type*} [AddCommGroup Ξ]
    (π : Prob → Ξ → Ξ) (σ : Alg Prob Ξ) : augmentedAlg π (matchingAug π σ) = σ := by
  ext t F hist; simp

/-- The iterate trajectory of `augmentedAlg π (matchingAug π σ)` matches that of `σ` from any
initial state `ξ₀`. -/
@[simp, grind =]
theorem iterates_augmentedAlg_matchingAug {Prob Ξ : Type*} [AddCommGroup Ξ]
    (π : Prob → Ξ → Ξ) (σ : Alg Prob Ξ) (F : Prob) (ξ₀ : Ξ) :
    iterates (augmentedAlg π (matchingAug π σ)) F ξ₀ = iterates σ F ξ₀ := by
  rw [augmentedAlg_matchingAug]

/-! ### Linear convergence classes $\mathtt{pExp}$, $\widehat{\mathtt{pExp}}$, and $\mathtt{Exp}$ -/

/-- Explicit polynomial-exponential linear convergence certificate: `p ∈ PolyClass m` and
`γ ∈ (0, 1)` certify linear convergence of `ν` to `fixedPointSet π F` uniformly over `F ∈ ℱ`. -/
def CertifiesPExp {Prob Ξ : Type*} [PseudoMetricSpace Ξ] (π : Prob → Ξ → Ξ) (ℱ : Set Prob)
    (p : Polynomial ℝ) (m : ℕ) (γ : ℝ) (ν : Alg Prob Ξ) : Prop :=
  γ ∈ Set.Ioo 0 1 ∧ p ∈ PolyClass m ∧ (∀ F ∈ ℱ, (fixedPointSet π F).Nonempty) ∧
    ∀ F ∈ ℱ, ∀ ξ₀ : Ξ, ∀ t : ℕ,
      Metric.infDist (iterates ν F ξ₀ t) (fixedPointSet π F) ≤
        p.eval (t : ℝ) * γ ^ t * Metric.infDist ξ₀ (fixedPointSet π F)

/-- Unfolding equation for `CertifiesPExp`. -/
theorem certifiesPExp_def {Prob Ξ : Type*} [PseudoMetricSpace Ξ] (π : Prob → Ξ → Ξ)
    (ℱ : Set Prob) (p : Polynomial ℝ) (m : ℕ) (γ : ℝ) (ν : Alg Prob Ξ) :
    CertifiesPExp π ℱ p m γ ν =
      (γ ∈ Set.Ioo 0 1 ∧ p ∈ PolyClass m ∧ (∀ F ∈ ℱ, (fixedPointSet π F).Nonempty) ∧
        ∀ F ∈ ℱ, ∀ ξ₀ : Ξ, ∀ t : ℕ,
          Metric.infDist (iterates ν F ξ₀ t) (fixedPointSet π F) ≤
            p.eval (t : ℝ) * γ ^ t * Metric.infDist ξ₀ (fixedPointSet π F)) := rfl

/-- Characterization of `CertifiesPExp`. -/
@[simp, grind =]
theorem certifiesPExp_iff {Prob Ξ : Type*} [PseudoMetricSpace Ξ] {π : Prob → Ξ → Ξ}
    {ℱ : Set Prob} {p : Polynomial ℝ} {m : ℕ} {γ : ℝ} {ν : Alg Prob Ξ} :
    CertifiesPExp π ℱ p m γ ν ↔
      γ ∈ Set.Ioo 0 1 ∧ p ∈ PolyClass m ∧ (∀ F ∈ ℱ, (fixedPointSet π F).Nonempty) ∧
        ∀ F ∈ ℱ, ∀ ξ₀ : Ξ, ∀ t : ℕ,
          Metric.infDist (iterates ν F ξ₀ t) (fixedPointSet π F) ≤
            p.eval (t : ℝ) * γ ^ t * Metric.infDist ξ₀ (fixedPointSet π F) := Iff.rfl

/-- Membership in the polynomial-exponential linear convergence class
$\mathtt{pExp}^\pi_{\mathcal{F}}(m, \gamma)$. -/
def MemPExp {Prob Ξ : Type*} [PseudoMetricSpace Ξ] (π : Prob → Ξ → Ξ) (ℱ : Set Prob)
    (m : ℕ) (γ : ℝ) (ν : Alg Prob Ξ) : Prop := ∃ p, CertifiesPExp π ℱ p m γ ν

/-- Unfolding equation for `MemPExp`. -/
theorem memPExp_def {Prob Ξ : Type*} [PseudoMetricSpace Ξ] (π : Prob → Ξ → Ξ) (ℱ : Set Prob)
    (m : ℕ) (γ : ℝ) (ν : Alg Prob Ξ) : MemPExp π ℱ m γ ν = ∃ p, CertifiesPExp π ℱ p m γ ν := rfl

/-- Characterization of `MemPExp`. -/
@[simp, grind =]
theorem memPExp_iff {Prob Ξ : Type*} [PseudoMetricSpace Ξ] {π : Prob → Ξ → Ξ}
    {ℱ : Set Prob} {m : ℕ} {γ : ℝ} {ν : Alg Prob Ξ} :
    MemPExp π ℱ m γ ν ↔ ∃ p, CertifiesPExp π ℱ p m γ ν := Iff.rfl

/-- Membership in the rate-focused linear convergence class
$\widehat{\mathtt{pExp}}^\pi_{\mathcal{F}}(\gamma) =
\bigcup_{m \in \mathbb{N}} \mathtt{pExp}^\pi_{\mathcal{F}}(m, \gamma)$. -/
def MemPExpHat {Prob Ξ : Type*} [PseudoMetricSpace Ξ] (π : Prob → Ξ → Ξ) (ℱ : Set Prob)
    (γ : ℝ) (ν : Alg Prob Ξ) : Prop := ∃ m : ℕ, MemPExp π ℱ m γ ν

/-- Unfolding equation for `MemPExpHat`. -/
theorem memPExpHat_def {Prob Ξ : Type*} [PseudoMetricSpace Ξ] (π : Prob → Ξ → Ξ) (ℱ : Set Prob)
    (γ : ℝ) (ν : Alg Prob Ξ) : MemPExpHat π ℱ γ ν = ∃ m : ℕ, MemPExp π ℱ m γ ν := rfl

/-- Characterization of `MemPExpHat`. -/
@[simp, grind =]
theorem memPExpHat_iff {Prob Ξ : Type*} [PseudoMetricSpace Ξ] {π : Prob → Ξ → Ξ}
    {ℱ : Set Prob} {γ : ℝ} {ν : Alg Prob Ξ} :
    MemPExpHat π ℱ γ ν ↔ ∃ m : ℕ, MemPExp π ℱ m γ ν := Iff.rfl

/-- Membership in the monotonic linear convergence class $\mathtt{Exp}^\pi_{\mathcal{F}}(\gamma)$,
certified by a polynomial `p ∈ PolyClass m` satisfying `p.eval 1 = 1`. -/
def MemExp {Prob Ξ : Type*} [PseudoMetricSpace Ξ] (π : Prob → Ξ → Ξ) (ℱ : Set Prob)
    (γ : ℝ) (ν : Alg Prob Ξ) : Prop := ∃ m : ℕ, ∃ p, CertifiesPExp π ℱ p m γ ν ∧ p.eval 1 = 1

/-- Unfolding equation for `MemExp`. -/
theorem memExp_def {Prob Ξ : Type*} [PseudoMetricSpace Ξ] (π : Prob → Ξ → Ξ) (ℱ : Set Prob)
    (γ : ℝ) (ν : Alg Prob Ξ) :
    MemExp π ℱ γ ν = ∃ m : ℕ, ∃ p, CertifiesPExp π ℱ p m γ ν ∧ p.eval 1 = 1 := rfl

/-- Characterization of `MemExp`. -/
@[simp, grind =]
theorem memExp_iff {Prob Ξ : Type*} [PseudoMetricSpace Ξ] {π : Prob → Ξ → Ξ}
    {ℱ : Set Prob} {γ : ℝ} {ν : Alg Prob Ξ} :
    MemExp π ℱ γ ν ↔ ∃ m : ℕ, ∃ p, CertifiesPExp π ℱ p m γ ν ∧ p.eval 1 = 1 := Iff.rfl

/-- Every algorithm in `MemPExp π ℱ m γ ν` belongs to `MemPExpHat π ℱ γ ν`. -/
theorem MemPExp.memPExpHat {Prob Ξ : Type*} [PseudoMetricSpace Ξ] {π : Prob → Ξ → Ξ}
    {ℱ : Set Prob} {m : ℕ} {γ : ℝ} {ν : Alg Prob Ξ} (h : MemPExp π ℱ m γ ν) :
    MemPExpHat π ℱ γ ν := ⟨m, h⟩

/-- Every algorithm in `MemExp π ℱ γ ν` belongs to `MemPExpHat π ℱ γ ν`. -/
theorem MemExp.memPExpHat {Prob Ξ : Type*} [PseudoMetricSpace Ξ] {π : Prob → Ξ → Ξ}
    {ℱ : Set Prob} {γ : ℝ} {ν : Alg Prob Ξ} : MemExp π ℱ γ ν → MemPExpHat π ℱ γ ν
  | ⟨m, p, hcert, _⟩ => ⟨m, p, hcert⟩

/-- `MemPExp` is monotone in the polynomial degree `m`. -/
theorem MemPExp.mono_deg {Prob Ξ : Type*} [PseudoMetricSpace Ξ] {π : Prob → Ξ → Ξ}
    {ℱ : Set Prob} {m₁ m₂ : ℕ} {γ : ℝ} {ν : Alg Prob Ξ}
    (h : MemPExp π ℱ m₁ γ ν) (hm : m₁ ≤ m₂) : MemPExp π ℱ m₂ γ ν := by
  rcases h with ⟨p, hγ, hp, hne, hbound⟩
  exact ⟨p, hγ, PolyClass.mono hm hp, hne, hbound⟩

/-- `MemPExp` is monotone in the exponential convergence rate `γ` within `(0, 1)`. -/
theorem MemPExp.mono_rate {Prob Ξ : Type*} [PseudoMetricSpace Ξ] {π : Prob → Ξ → Ξ}
    {ℱ : Set Prob} {m : ℕ} {γ₁ γ₂ : ℝ} {ν : Alg Prob Ξ}
    (h : MemPExp π ℱ m γ₁ ν) (hγ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1) :
    MemPExp π ℱ m γ₂ ν := by
  rcases h with ⟨p, hγ₁, hp, hne, hbound⟩
  refine ⟨p, ⟨hγ₁.1.trans_le hγ, hγ₂⟩, hp, hne, fun F hF ξ₀ t ↦ (hbound F hF ξ₀ t).trans ?_⟩
  have hpt : 0 ≤ p.eval (t : ℝ) := PolyClass.eval_nonneg hp (Nat.cast_nonneg t)
  have hd : 0 ≤ Metric.infDist ξ₀ (fixedPointSet π F) := Metric.infDist_nonneg
  have hpow : γ₁ ^ t ≤ γ₂ ^ t := pow_le_pow_left₀ hγ₁.1.le hγ t
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hpt) hd

/-- One-step distance contraction characterization of `MemExp` for a stationary baseline operator
`ofBaseline π`: `ofBaseline π` lies in $\mathtt{Exp}^\pi_{\mathcal{F}}(\gamma)$ if and only if
`γ ∈ (0, 1)`, fixed-point sets are nonempty across `ℱ`, and each step shrinks distance to
`fixedPointSet π F` by at least the factor `γ`. -/
theorem memExp_ofBaseline_iff {Prob Ξ : Type*} [PseudoMetricSpace Ξ]
    (π : Prob → Ξ → Ξ) (ℱ : Set Prob) (γ : ℝ) :
    MemExp π ℱ γ (ofBaseline π) ↔
      γ ∈ Set.Ioo 0 1 ∧ (∀ F ∈ ℱ, (fixedPointSet π F).Nonempty) ∧
        ∀ F ∈ ℱ, ∀ ξ : Ξ,
          Metric.infDist (π F ξ) (fixedPointSet π F) ≤
            γ * Metric.infDist ξ (fixedPointSet π F) := by
  constructor
  · rintro ⟨_, p, ⟨hγ, _, hne, hbound⟩, hp1⟩
    exact ⟨hγ, hne, fun F hF ξ ↦ by simpa [hp1] using hbound F hF ξ 1⟩
  · rintro ⟨hγ, hne, hstep⟩
    refine ⟨0, 1, ⟨hγ, one_mem_polyClass 0, hne, fun F hF ξ₀ t ↦ ?_⟩, by simp⟩
    simp only [iterates_ofBaseline, Polynomial.eval_one, one_mul]
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hstep F hF ((π F)^[t] ξ₀)).trans (mul_le_mul_of_nonneg_left ih hγ.1.le)

/-- Every stationary baseline `ofBaseline π` in `MemExp π ℱ γ (ofBaseline π)` is certified by the
constant polynomial `1` of degree `0`, hence belongs to `MemPExp π ℱ 0 γ (ofBaseline π)`. -/
theorem MemExp.memPExp_zero {Prob Ξ : Type*} [PseudoMetricSpace Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {γ : ℝ} (h : MemExp π ℱ γ (ofBaseline π)) :
    MemPExp π ℱ 0 γ (ofBaseline π) := by
  rcases (memExp_ofBaseline_iff π ℱ γ).mp h with ⟨hγ, hne, hstep⟩
  refine ⟨1, hγ, one_mem_polyClass 0, hne, fun F hF ξ₀ t ↦ ?_⟩
  simp only [iterates_ofBaseline, Polynomial.eval_one, one_mul]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hstep F hF ((π F)^[t] ξ₀)).trans (mul_le_mul_of_nonneg_left ih hγ.1.le)

/-- Monotonic one-step contraction of the distance to `fixedPointSet π F` along trajectories of a
baseline operator `ofBaseline π` belonging to `MemExp π ℱ γ (ofBaseline π)`. -/
theorem infDist_iterate_succ_le_of_memExp_ofBaseline {Prob Ξ : Type*} [PseudoMetricSpace Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {γ : ℝ}
    (h : MemExp π ℱ γ (ofBaseline π)) {F : Prob} (hF : F ∈ ℱ) (ξ₀ : Ξ) (t : ℕ) :
    Metric.infDist (iterates (ofBaseline π) F ξ₀ (t + 1)) (fixedPointSet π F) ≤
      γ * Metric.infDist (iterates (ofBaseline π) F ξ₀ t) (fixedPointSet π F) := by
  rcases (memExp_ofBaseline_iff π ℱ γ).mp h with ⟨_, _, hstep⟩
  simpa [Function.iterate_succ_apply'] using hstep F hF ((π F)^[t] ξ₀)

/-- Perturbing a point `x` by `v` increases `Metric.infDist · s` by at most `‖v‖` when `s` is
nonempty. -/
theorem infDist_add_le {Ξ : Type*} [SeminormedAddCommGroup Ξ] (x v : Ξ) {s : Set Ξ}
    (hs : s.Nonempty) : Metric.infDist (x + v) s ≤ Metric.infDist x s + ‖v‖ := by
  have hle : Metric.infDist (x + v) s - ‖v‖ ≤ Metric.infDist x s := by
    refine (Metric.le_infDist hs).mpr fun c hc ↦ ?_
    have htri : Metric.infDist (x + v) s ≤ dist (x + v) c := Metric.infDist_le_dist_of_mem hc
    have hdist : dist (x + v) c ≤ dist x c + ‖v‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖x + v - c‖ = ‖(x - c) + v‖ := by abel_nf
        _ ≤ ‖x - c‖ + ‖v‖ := norm_add_le (x - c) v
    linarith
  linarith

/-! ### Update regularity and the cycling negation non-example -/

/-- The sequence of iterate updates `u_t = ξ_{t+1} - ξ_t` generated by `ν` on `(F, ξ₀)`. -/
def updateSeq {Prob Ξ : Type*} [Sub Ξ] (ν : Alg Prob Ξ) (F : Prob) (ξ₀ : Ξ) (t : ℕ) : Ξ :=
  iterates ν F ξ₀ (t + 1) - iterates ν F ξ₀ t

/-- Unfolding equation for `updateSeq`. -/
theorem updateSeq_def {Prob Ξ : Type*} [Sub Ξ] (ν : Alg Prob Ξ) (F : Prob) (ξ₀ : Ξ) (t : ℕ) :
    updateSeq ν F ξ₀ t = iterates ν F ξ₀ (t + 1) - iterates ν F ξ₀ t := rfl

/-- Pointwise evaluation of `updateSeq`. -/
@[simp, grind =]
theorem updateSeq_apply {Prob Ξ : Type*} [Sub Ξ] (ν : Alg Prob Ξ) (F : Prob) (ξ₀ : Ξ) (t : ℕ) :
    updateSeq ν F ξ₀ t = iterates ν F ξ₀ (t + 1) - iterates ν F ξ₀ t := rfl

/-- An algorithm `ν` is regular at `(m, γ)` over `ℱ` if its update sequence `u_t = ξ_{t+1} - ξ_t`
belongs to `ExpDecaySeq Ξ m γ` for every `F ∈ ℱ` and every initial condition `ξ₀ : Ξ`. -/
def IsRegularAlg {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ] (m : ℕ) (γ : ℝ) (ℱ : Set Prob)
    (ν : Alg Prob Ξ) : Prop :=
  ∀ F ∈ ℱ, ∀ ξ₀ : Ξ, updateSeq ν F ξ₀ ∈ ExpDecaySeq Ξ m γ

/-- Unfolding equation for `IsRegularAlg`. -/
theorem isRegularAlg_def {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ] (m : ℕ) (γ : ℝ)
    (ℱ : Set Prob) (ν : Alg Prob Ξ) :
    IsRegularAlg m γ ℱ ν = ∀ F ∈ ℱ, ∀ ξ₀ : Ξ, updateSeq ν F ξ₀ ∈ ExpDecaySeq Ξ m γ := rfl

/-- Characterization of `IsRegularAlg`. -/
@[simp, grind =]
theorem isRegularAlg_iff {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ] {m : ℕ} {γ : ℝ}
    {ℱ : Set Prob} {ν : Alg Prob Ξ} :
    IsRegularAlg m γ ℱ ν ↔ ∀ F ∈ ℱ, ∀ ξ₀ : Ξ, updateSeq ν F ξ₀ ∈ ExpDecaySeq Ξ m γ := Iff.rfl

/-- For any `K`-Lipschitz self-map `f` with nonempty fixed-point set, the displacement `‖f x - x‖`
is bounded by `((K : ℝ) + 1) * Metric.infDist x (Function.fixedPoints f)`. -/
theorem norm_apply_sub_self_le_of_lipschitzWith {Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {K : NNReal} {f : Ξ → Ξ} (hf : LipschitzWith K f) (hne : (Function.fixedPoints f).Nonempty)
    (x : Ξ) : ‖f x - x‖ ≤ ((K : ℝ) + 1) * Metric.infDist x (Function.fixedPoints f) := by
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  rw [← div_le_iff₀' hKpos]
  refine (Metric.le_infDist hne).mpr fun c hc ↦ ?_
  rw [div_le_iff₀' hKpos]
  have hfc : f c = c := hc
  calc ‖f x - x‖ = ‖(f x - f c) + (c - x)‖ := by rw [hfc]; abel_nf
    _ ≤ ‖f x - f c‖ + ‖c - x‖ := norm_add_le (f x - f c) (c - x)
    _ = dist (f x) (f c) + dist x c := by
        rw [dist_eq_norm (f x) (f c), dist_eq_norm x c, norm_sub_rev c x]
    _ ≤ (K : ℝ) * dist x c + dist x c := add_le_add (hf.dist_le_mul x c) le_rfl
    _ = ((K : ℝ) + 1) * dist x c := by ring

/-- Every stationary baseline operator `π` in `MemPExp π ℱ m γ (ofBaseline π)` that is Lipschitz
continuous in the state for each `F ∈ ℱ` automatically satisfies
`IsRegularAlg m γ ℱ (ofBaseline π)`. -/
theorem isRegularAlg_ofBaseline_of_lipschitz {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {m : ℕ} {γ : ℝ}
    (hPExp : MemPExp π ℱ m γ (ofBaseline π))
    (hLip : ∀ F ∈ ℱ, ∃ K : NNReal, LipschitzWith K (π F)) :
    IsRegularAlg m γ ℱ (ofBaseline π) := by
  intro F hF ξ₀
  rcases hPExp with ⟨p, hγ, hp, hne, hbound⟩
  rcases hLip F hF with ⟨K, hK⟩
  have href : (fun t : ℕ ↦ p.eval (t : ℝ) * γ ^ t) ∈ ExpDecaySeq ℝ m γ := by
    refine ⟨hγ, p, hp, fun t ↦ ?_⟩
    have hnonneg : 0 ≤ p.eval (t : ℝ) * γ ^ t :=
      mul_nonneg (PolyClass.eval_nonneg hp (Nat.cast_nonneg t)) (pow_nonneg hγ.1.le t)
    rw [Real.norm_of_nonneg hnonneg]
  have hC : 0 ≤ ((K : ℝ) + 1) * Metric.infDist ξ₀ (fixedPointSet π F) :=
    mul_nonneg (by positivity) Metric.infDist_nonneg
  refine mem_expDecaySeq_of_norm_le href hC fun t ↦ ?_
  have hnonneg : 0 ≤ p.eval (t : ℝ) * γ ^ t :=
    mul_nonneg (PolyClass.eval_nonneg hp (Nat.cast_nonneg t)) (pow_nonneg hγ.1.le t)
  rw [Real.norm_of_nonneg hnonneg]
  have hupd : updateSeq (ofBaseline π) F ξ₀ t = π F ((π F)^[t] ξ₀) - (π F)^[t] ξ₀ := by simp
  rw [hupd]
  calc ‖π F ((π F)^[t] ξ₀) - (π F)^[t] ξ₀‖
      ≤ ((K : ℝ) + 1) * Metric.infDist ((π F)^[t] ξ₀) (fixedPointSet π F) :=
        norm_apply_sub_self_le_of_lipschitzWith hK (hne F hF) ((π F)^[t] ξ₀)
    _ ≤ ((K : ℝ) + 1) * (p.eval (t : ℝ) * γ ^ t * Metric.infDist ξ₀ (fixedPointSet π F)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa using hbound F hF ξ₀ t
    _ = ((K : ℝ) + 1) * Metric.infDist ξ₀ (fixedPointSet π F) * (p.eval (t : ℝ) * γ ^ t) := by
        ring

/-- The cycling negation algorithm `ν_t(F, ξ_{t:0}) = -ξ_t`. -/
def negationAlg {Prob Ξ : Type*} [Neg Ξ] : Alg Prob Ξ := fun t _ hist ↦ -hist (Fin.last t)

/-- Unfolding equation for `negationAlg`. -/
theorem negationAlg_def {Prob Ξ : Type*} [Neg Ξ] :
    negationAlg (Prob := Prob) (Ξ := Ξ) = fun t _ hist ↦ -hist (Fin.last t) := rfl

/-- Pointwise evaluation of `negationAlg`. -/
@[simp, grind =]
theorem negationAlg_apply {Prob Ξ : Type*} [Neg Ξ] (t : ℕ) (F : Prob)
    (hist : Fin (t + 1) → Ξ) : negationAlg t F hist = -hist (Fin.last t) := rfl

/-- Every iterate of `negationAlg` has the same norm as the initial state `ξ₀`. -/
theorem norm_iterates_negationAlg {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    (F : Prob) (ξ₀ : Ξ) : ∀ t : ℕ, ‖iterates negationAlg F ξ₀ t‖ = ‖ξ₀‖
  | 0 => by simp
  | t + 1 => by simp [norm_iterates_negationAlg F ξ₀ t]

/-- Every update `u_t = ξ_{t+1} - ξ_t` of `negationAlg` on a real normed space has constant norm
`2 * ‖ξ₀‖`. -/
theorem norm_updateSeq_negationAlg {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (F : Prob) (ξ₀ : Ξ) (t : ℕ) : ‖updateSeq negationAlg F ξ₀ t‖ = 2 * ‖ξ₀‖ := by
  have heq : updateSeq negationAlg F ξ₀ t = -((2 : ℝ) • iterates negationAlg F ξ₀ t) := by
    rw [two_smul, updateSeq_apply, iterates_succ, negationAlg_apply, iterateHistory_apply,
      Fin.val_last]
    abel_nf
  rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_iterates_negationAlg F ξ₀ t]

/-- Cycling non-regularity example: for the trivial baseline `π _ ξ = ξ` (`fixedPointSet = univ`),
`negationAlg` (`ν_t(F, ξ_{t:0}) = -ξ_t`) belongs to `MemExp π {F₀} γ negationAlg` for every
`γ ∈ (0, 1)`, yet on any nontrivial real normed space it fails `IsRegularAlg m γ {F₀} negationAlg`
for every polynomial degree `m : ℕ`. -/
theorem negationAlg_memExp_and_not_isRegularAlg {Prob Ξ : Type*}
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [Nontrivial Ξ]
    (F₀ : Prob) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    fixedPointSet (fun (_ : Prob) (ξ : Ξ) ↦ ξ) F₀ = Set.univ ∧
      MemExp (fun (_ : Prob) (ξ : Ξ) ↦ ξ) {F₀} γ negationAlg ∧
      ∀ m : ℕ, ¬ IsRegularAlg m γ {F₀} (negationAlg (Prob := Prob) (Ξ := Ξ)) := by
  have hfix : fixedPointSet (fun (_ : Prob) (ξ : Ξ) ↦ ξ) F₀ = Set.univ := by ext; simp
  refine ⟨hfix, ?_, ?_⟩
  · refine ⟨0, 1, ⟨hγ, one_mem_polyClass 0, ?_, ?_⟩, by simp⟩
    · intro F hF
      rw [Set.mem_singleton_iff.mp hF, hfix]
      exact ⟨0, trivial⟩
    · intro F hF ξ₀ t
      rw [Set.mem_singleton_iff.mp hF, hfix,
        Metric.infDist_zero_of_mem (Set.mem_univ _),
        Metric.infDist_zero_of_mem (Set.mem_univ _)]
      simp
  · intro m hreg
    rcases exists_ne (0 : Ξ) with ⟨ξ₀, hξ₀⟩
    have hpos : 0 < 2 * ‖ξ₀‖ := mul_pos two_pos (norm_pos_iff.mpr hξ₀)
    have hnot : updateSeq (negationAlg (Prob := Prob) (Ξ := Ξ)) F₀ ξ₀ ∉ ExpDecaySeq Ξ m γ := by
      refine not_mem_expDecaySeq_of_subseq_ge hγ.1 hγ.2 hpos zero_lt_one (fun k ↦ ?_) m
      rw [one_mul, one_pow, mul_one, norm_updateSeq_negationAlg]
    exact hnot (hreg F₀ (Set.mem_singleton F₀) ξ₀)

/-- Concrete instantiation of the cycling non-regularity example on `EuclideanSpace ℝ (Fin n)`
for any positive dimension `0 < n`. -/
theorem negationAlg_memExp_and_not_isRegularAlg_euclideanSpace {Prob : Type*}
    {n : ℕ} (hn : 0 < n) (F₀ : Prob) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    fixedPointSet (fun (_ : Prob) (ξ : EuclideanSpace ℝ (Fin n)) ↦ ξ) F₀ = Set.univ ∧
      MemExp (fun (_ : Prob) (ξ : EuclideanSpace ℝ (Fin n)) ↦ ξ) {F₀} γ negationAlg ∧
      ∀ m : ℕ, ¬ IsRegularAlg m γ {F₀}
        (negationAlg (Prob := Prob) (Ξ := EuclideanSpace ℝ (Fin n))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact negationAlg_memExp_and_not_isRegularAlg F₀ hγ

end Papers.arxiv_2508_00775
