module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, M. Mursaleen,
   "Neural Network Operator-Based Fractal Approximation: Smoothness Preservation and Convergence
   Analysis", arXiv:2505.06229 (v2), https://arxiv.org/abs/2505.06229. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2505_06229.HolderVarRBOp

import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated Contraction and Fixed Point for Variable-Scaling Hölderian RB Operators

Completes the formalization of Section 4 (Theorem 4.1,
lines 533–581) of Bhat, Khan, and Mursaleen (`arXiv:2505.06229v2`) on top of
`HolderVarRBOp.lean`, establishing $k$-level cylinder representations for iterates $T^{[k]}$
(`holderVarRBOpIter`), supremum and Hölder seminorm contraction bounds for $T^{[k]}$, and
existence and uniqueness of the fixed point $f_n^\alpha \in \mathcal{H}^{0,\mu}_{f(p_0), f(p_N)}$
for all variable scaling functions $\alpha_i \in \mathcal{H}^{0,\mu}$ satisfying
$\max_i (\|\alpha_i\|_\infty / a_i^\mu) < 1$ (Eq. (26), line 543).

## Main declarations

- `Papers.arxiv_2505_06229.holderVarRBOpIter`,
  `Papers.arxiv_2505_06229.holderVarRBOpIter_zero`,
  `Papers.arxiv_2505_06229.holderVarRBOpIter_mem`,
  `Papers.arxiv_2505_06229.holderVarRBOpIter_succ_apply`.
- `Papers.arxiv_2505_06229.norm_toBoundedContinuousFunction_varRBOpIter_sub_le`,
  `Papers.arxiv_2505_06229.holderPaperSeminorm_varRBOpIter_sub_le`.
- `Papers.arxiv_2505_06229.existsUnique_holderNNAlphaFractal_fixedPoint`,
  `Papers.arxiv_2505_06229.existsUnique_holderNNAlphaFractal_functionalEq`,
  `Papers.arxiv_2505_06229.counterexample_theorem4_1_unrestricted_rbOp_discontinuous`,
  `Papers.arxiv_2505_06229.holderNNAlphaFractal`,
  `Papers.arxiv_2505_06229.holderNNAlphaFractal_mem_endpointInterpSpace`,
  `Papers.arxiv_2505_06229.holderNNAlphaFractal_fixedPoint`,
  `Papers.arxiv_2505_06229.holderNNAlphaFractal_eq_of_mem`.

## Source correspondence

- `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`, Section 4):
  - Theorem 4.1 (lines 533–581; Eq. (26) line 543, iterated
    contraction & fixed point):
    `Papers.arxiv_2505_06229.norm_toBoundedContinuousFunction_varRBOpIter_sub_le`,
    `Papers.arxiv_2505_06229.holderPaperSeminorm_varRBOpIter_sub_le`,
    `Papers.arxiv_2505_06229.existsUnique_holderNNAlphaFractal_fixedPoint`,
    `Papers.arxiv_2505_06229.existsUnique_holderNNAlphaFractal_functionalEq`,
    `Papers.arxiv_2505_06229.counterexample_theorem4_1_unrestricted_rbOp_discontinuous`,
    `Papers.arxiv_2505_06229.holderNNAlphaFractal`.

## Formalization Notes

- Whenever $M = \max_i (\|\alpha_i\|_\infty / a_i^\mu) < 1$ (Eq. (26), line 543),
  choosing $m \ge 1$ with $2 M^m < 1/2$ makes $T^{[m]}$ a strict contraction in the equivalent
  weighted norm $\max\{\|\phi\|_\infty, w |\phi|_\mu\}$, establishing existence and uniqueness of
  $f_n^\alpha \in \mathcal{H}^{0,\mu}_{f(p_0), f(p_N)}$ for all variable scaling functions
  $\alpha_i \in \mathcal{H}^{0,\mu}$ with $M < 1$ (without smallness restrictions on
  $|\alpha_i|_\mu$). Moreover, `existsUnique_holderNNAlphaFractal_functionalEq` establishes
  existence and uniqueness over the full unrestricted space $\mathcal{H}^{0,\mu}$, while
  `counterexample_theorem4_1_unrestricted_rbOp_discontinuous` shows that restricting the domain of
  $T$ to $\mathcal{H}^{0,\mu}_{f(p_0), f(p_N)}$ is necessary for continuity of $T\phi$ across
  interior nodes. See `Papers/arxiv_2505_06229/README.md` and `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2505_06229

section HolderVarRBOpIter

open NumericalAnalysis Dynamics Filter Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The $k$-th iterate $T^{[k]}$ of `holderVarRBOp` on `holderEndpointInterpSpace`. -/
@[expose] noncomputable def holderVarRBOpIter {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    ℕ → ∀ (φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ),
      φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
        (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
        (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩) →
      TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ
  | 0, φ, _ => φ
  | k + 1, φ, hφ =>
      holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k
        (holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ)
        (holderVarRBOp_mem hσ hσ_holder hμ0 hp α hn f φ hφ)

/-- Zero-th iterate of `holderVarRBOp` is the identity. -/
@[simp] theorem holderVarRBOpIter_zero {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)) :
    holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f 0 φ hφ = φ := rfl

/-- Invariance of `holderEndpointInterpSpace` under `holderVarRBOpIter`. -/
theorem holderVarRBOpIter_mem {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    ∀ (k : ℕ) (φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
      (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
        (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
        (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)),
      holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k φ hφ ∈
        holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
          (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
          (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
  | 0, _, hφ => hφ
  | k + 1, φ, hφ =>
      holderVarRBOpIter_mem hσ hσ_holder hμ0 hp α hn f k
        (holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ)
        (holderVarRBOp_mem hσ hσ_holder hμ0 hp α hn f φ hφ)

/-- Step identity $T^{[k+1]}\phi = T(T^{[k]}\phi)$ for `holderVarRBOpIter`. -/
theorem holderVarRBOpIter_succ_apply {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    ∀ (k : ℕ) (φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
      (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
        (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
        (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)),
      holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f (k + 1) φ hφ =
        holderVarRBOp hσ hσ_holder hμ0 hp α hn f
          (holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k φ hφ)
          (holderVarRBOpIter_mem hσ hσ_holder hμ0 hp α hn f k φ hφ)
  | 0, _, _ => rfl
  | k + 1, φ, hφ =>
      holderVarRBOpIter_succ_apply hσ hσ_holder hμ0 hp α hn f k
        (holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ)
        (holderVarRBOp_mem hσ hσ_holder hμ0 hp α hn f φ hφ)

private noncomputable def affineRescale (a b u v t : ℝ) : ℝ := u + (v - u) / (b - a) * (t - a)

private noncomputable def affineRescaleInv (a b u v x : ℝ) : ℝ := a + (b - a) / (v - u) * (x - u)

private lemma affineRescale_left (a b u v : ℝ) : affineRescale a b u v a = u := by
  simp [affineRescale]

private lemma affineRescale_right {a b : ℝ} (hab : a < b) (u v : ℝ) :
    affineRescale a b u v b = v := by
  simp [affineRescale, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']

private lemma affineRescale_strictMono {a b u v : ℝ} (hab : a < b) (huv : u < v) :
    StrictMono (affineRescale a b u v) := fun _ _ ht ↦ by
  dsimp [affineRescale]; have : 0 < (v - u) / (b - a) :=
    div_pos (sub_pos.mpr huv) (sub_pos.mpr hab); nlinarith

private lemma affineRescale_mem_Icc {a b u v : ℝ} (hab : a < b) (huv : u < v)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : affineRescale a b u v t ∈ Set.Icc u v :=
  ⟨(affineRescale_left a b u v).symm.trans_le ((affineRescale_strictMono hab huv).monotone ht.1),
   ((affineRescale_strictMono hab huv).monotone ht.2).trans_eq (affineRescale_right hab u v)⟩

private lemma affineRescaleInv_mem_Icc {a b u v : ℝ} (hab : a < b) (huv : u < v)
    {x : ℝ} (hx : x ∈ Set.Icc u v) : affineRescaleInv a b u v x ∈ Set.Icc a b :=
  affineRescale_mem_Icc huv hab hx

private lemma affineRescale_affineRescaleInv {a b u v : ℝ} (hab : a < b) (huv : u < v) (x : ℝ) :
    affineRescale a b u v (affineRescaleInv a b u v x) = x := by
  dsimp [affineRescale, affineRescaleInv]; field_simp [(sub_pos.mpr hab).ne',
    (sub_pos.mpr huv).ne']; ring

private lemma affineRescaleInv_affineRescale {a b u v : ℝ} (hab : a < b) (huv : u < v) (t : ℝ) :
    affineRescaleInv a b u v (affineRescale a b u v t) = t :=
  affineRescale_affineRescaleInv huv hab t

private lemma affineRescale_fifSubMap {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p) (i : Fin N) (u v t : ℝ) :
    affineRescale (p 0) (p (Fin.last N)) u v (fifSubMap p i t) =
      affineRescale (p 0) (p (Fin.last N))
        (affineRescale (p 0) (p (Fin.last N)) u v (p i.castSucc))
        (affineRescale (p 0) (p (Fin.last N)) u v (p i.succ)) t := by
  have hab : 0 < p (Fin.last N) - p 0 := sub_pos.mpr (hp (Fin.lt_def.mpr (NeZero.pos N)))
  rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply]
  dsimp [affineRescale]; field_simp [hab.ne']; ring

private lemma fifSubInvMap_affineRescaleInv {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    (hp : StrictMono p) (i : Fin N) {u v : ℝ} (huv : u < v) (x : ℝ) :
    fifSubInvMap p i (affineRescaleInv (p 0) (p (Fin.last N)) u v x) =
      affineRescaleInv (p 0) (p (Fin.last N))
        (affineRescale (p 0) (p (Fin.last N)) u v (p i.castSucc))
        (affineRescale (p 0) (p (Fin.last N)) u v (p i.succ)) x := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  let ui := affineRescale (p 0) (p (Fin.last N)) u v (p i.castSucc)
  let vi := affineRescale (p 0) (p (Fin.last N)) u v (p i.succ)
  have huvi : ui < vi := affineRescale_strictMono hab huv (hp i.castSucc_lt_succ)
  set t := affineRescaleInv (p 0) (p (Fin.last N)) ui vi x
  have h1 : affineRescale (p 0) (p (Fin.last N)) u v (fifSubMap p i t) = x := by
    rw [affineRescale_fifSubMap hp i u v t]; exact affineRescale_affineRescaleInv hab huvi x
  have h2 : fifSubMap p i t = affineRescaleInv (p 0) (p (Fin.last N)) u v x := by
    rw [← h1, affineRescaleInv_affineRescale hab huv]
  rw [← h2, fifSubInvMap_fifSubMap hp i t]

private lemma fifSubMap_mem_Icc {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : StrictMono p) (i : Fin N)
    {t : ℝ} (ht : t ∈ Set.Icc (p 0) (p (Fin.last N))) :
    fifSubMap p i t ∈ Set.Icc (p 0) (p (Fin.last N)) :=
  Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _))
    ((image_fifSubMap_Icc hp i) ▸ Set.mem_image_of_mem _ ht)

private noncomputable def subdividePartition {M N : ℕ} [NeZero N]
    (q : Fin (M + 1) → ℝ) (p : Fin (N + 1) → ℝ) (idx : Fin (M * N + 1)) : ℝ :=
  if h : idx.1 < M * N then
    have hr : idx.1 / N < M :=
      (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (by simp [h])
    affineRescale (p 0) (p (Fin.last N)) (q ⟨idx.1 / N, Nat.lt_succ_of_lt hr⟩)
      (q ⟨idx.1 / N + 1, Nat.succ_lt_succ hr⟩)
      (p ⟨idx.1 % N, Nat.lt_succ_of_lt (Nat.mod_lt _ (NeZero.pos N))⟩)
  else
    q (Fin.last M)

private lemma subdividePartition_zero {M N : ℕ} [NeZero M] [NeZero N]
    (q : Fin (M + 1) → ℝ) (p : Fin (N + 1) → ℝ) :
    subdividePartition q p 0 = q 0 := by
  simp [subdividePartition, Nat.mul_pos (NeZero.pos M) (NeZero.pos N), affineRescale_left]

private lemma subdividePartition_last {M N : ℕ} [NeZero N]
    (q : Fin (M + 1) → ℝ) (p : Fin (N + 1) → ℝ) :
    subdividePartition q p (Fin.last (M * N)) = q (Fin.last M) := by
  simp [subdividePartition]

private lemma subdividePartition_castSucc {M N : ℕ} [NeZero N]
    (q : Fin (M + 1) → ℝ) (p : Fin (N + 1) → ℝ) (idx : Fin (M * N)) :
    subdividePartition q p idx.castSucc =
      let hr : idx.1 / N < M :=
        (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (by simp [idx.2])
      affineRescale (p 0) (p (Fin.last N)) (q ⟨idx.1 / N, Nat.lt_succ_of_lt hr⟩)
        (q ⟨idx.1 / N + 1, Nat.succ_lt_succ hr⟩)
        (p ⟨idx.1 % N, Nat.lt_succ_of_lt (Nat.mod_lt _ (NeZero.pos N))⟩) := by
  simp [subdividePartition, idx.2]

private lemma subdividePartition_succ {M N : ℕ} [NeZero N]
    {p : Fin (N + 1) → ℝ} (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (idx : Fin (M * N)) :
    subdividePartition q p idx.succ =
      let hr : idx.1 / N < M :=
        (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (by simp [idx.2])
      affineRescale (p 0) (p (Fin.last N)) (q ⟨idx.1 / N, Nat.lt_succ_of_lt hr⟩)
        (q ⟨idx.1 / N + 1, Nat.succ_lt_succ hr⟩)
        (p ⟨idx.1 % N + 1, Nat.succ_lt_succ (Nat.mod_lt _ (NeZero.pos N))⟩) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  have hr : idx.1 / N < M :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (by simp [idx.2])
  have hmod_le : idx.1 % N + 1 ≤ N := Nat.mod_lt _ (NeZero.pos N)
  have hdm : idx.1 = N * (idx.1 / N) + idx.1 % N := (Nat.div_add_mod idx.1 N).symm
  rcases lt_or_eq_of_le hmod_le with hmod_lt | hmod_eq
  · have hsucc_eq : idx.succ.1 = (idx.1 % N + 1) + N * (idx.1 / N) := by rw [Fin.val_succ]; omega
    have hsucc_lt : idx.succ.1 < M * N := by nlinarith
    have hdiv : idx.succ.1 / N = idx.1 / N := by
      rw [hsucc_eq, Nat.add_mul_div_left _ _ (NeZero.pos N), Nat.div_eq_of_lt hmod_lt, zero_add]
    have hmod : idx.succ.1 % N = idx.1 % N + 1 := by
      rw [hsucc_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]
    have hq1 : (⟨idx.succ.1 / N, Nat.lt_succ_of_lt
        ((Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr hsucc_lt)⟩ : Fin (M + 1)) =
        ⟨idx.1 / N, Nat.lt_succ_of_lt hr⟩ := Fin.ext hdiv
    have hq2 : (⟨idx.succ.1 / N + 1, Nat.succ_lt_succ
        ((Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr hsucc_lt)⟩ : Fin (M + 1)) =
        ⟨idx.1 / N + 1, Nat.succ_lt_succ hr⟩ := Fin.ext (congrArg (· + 1) hdiv)
    have hp1 : (⟨idx.succ.1 % N, Nat.lt_succ_of_lt (Nat.mod_lt _ (NeZero.pos N))⟩ : Fin (N + 1)) =
        ⟨idx.1 % N + 1, Nat.succ_lt_succ (Nat.mod_lt _ (NeZero.pos N))⟩ := Fin.ext hmod
    rw [subdividePartition, dite_eq_left_of_eq_true (eq_true hsucc_lt)]
    dsimp only; rw [hq1, hq2, hp1]
  · have hsucc_eq : idx.succ.1 = (idx.1 / N + 1) * N := by rw [Fin.val_succ]; nlinarith
    have hplast : (⟨idx.1 % N + 1, Nat.succ_lt_succ (Nat.mod_lt _ (NeZero.pos N))⟩ : Fin (N + 1)) =
        Fin.last N := Fin.ext hmod_eq
    dsimp only; rw [hplast, affineRescale_right hab]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr) with hr1 | hr1_val
    · have hsucc_lt : idx.succ.1 < M * N := by
        rw [hsucc_eq]; exact Nat.mul_lt_mul_of_pos_right hr1 (NeZero.pos N)
      have hdiv : idx.succ.1 / N = idx.1 / N + 1 := by
        rw [hsucc_eq]; exact Nat.mul_div_cancel _ (NeZero.pos N)
      have hmod : idx.succ.1 % N = 0 := by rw [hsucc_eq]; exact Nat.mul_mod_left _ _
      rw [subdividePartition, dite_eq_left_of_eq_true (eq_true hsucc_lt)]
      have hp0 : (⟨idx.succ.1 % N, Nat.lt_succ_of_lt (Nat.mod_lt _ (NeZero.pos N))⟩ :
          Fin (N + 1)) = 0 := Fin.ext hmod
      dsimp only; rw [hp0, affineRescale_left]; congr 1; exact Fin.ext hdiv
    · have hnot : ¬ (idx.succ.1 < M * N) := by
        rw [hsucc_eq, show idx.1 / N + 1 = M from hr1_val]; exact lt_irrefl _
      rw [subdividePartition, dite_eq_right_of_eq_false (eq_false hnot)]
      congr 1; exact Fin.ext hr1_val.symm

private lemma subdividePartition_strictMono {M N : ℕ} [NeZero N]
    {q : Fin (M + 1) → ℝ} {p : Fin (N + 1) → ℝ} (hq : StrictMono q) (hp : StrictMono p) :
    StrictMono (subdividePartition q p) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun idx ↦ ?_
  rw [subdividePartition_castSucc, subdividePartition_succ hp]
  exact affineRescale_strictMono (hp (Fin.lt_def.mpr (NeZero.pos N)))
    (hq (Fin.lt_def.mpr (Nat.lt_succ_self _))) (hp (Fin.lt_def.mpr (Nat.lt_succ_self _)))

private lemma abs_mul_affineRescaleInv_sub_le {μ : ℝ≥0} {a b u v : ℝ} (hab : a < b) (huv : u < v)
    {A : ℝ → ℝ} {SupA SemA : ℝ} (hSupA : 0 ≤ SupA) (hSemA : 0 ≤ SemA)
    (hA_sup : ∀ t ∈ Set.Icc a b, |A t| ≤ SupA)
    (hA_sem : ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, |A t₁ - A t₂| ≤ SemA * |t₁ - t₂| ^ (μ : ℝ))
    (d : TauCeti.HolderSpace μ (Set.Icc a b) ℝ)
    {x y : ℝ} (hx : x ∈ Set.Icc u v) (hy : y ∈ Set.Icc u v) :
    let scale : ℝ := (v - u) / (b - a)
    let u' : Set.Icc a b := ⟨affineRescaleInv a b u v x, affineRescaleInv_mem_Icc hab huv hx⟩
    let v' : Set.Icc a b := ⟨affineRescaleInv a b u v y, affineRescaleInv_mem_Icc hab huv hy⟩
    |A u'.1 * d u' - A v'.1 * d v'| ≤
      ((SupA / scale ^ (μ : ℝ)) * holderPaperSeminorm μ d +
        (SemA / scale ^ (μ : ℝ)) * ‖d.toBoundedContinuousFunction‖) * |x - y| ^ (μ : ℝ) := by
  intro scale u' v'
  have hs_pos : 0 < scale := div_pos (sub_pos.mpr huv) (sub_pos.mpr hab)
  have hsr_pos : 0 < scale ^ (μ : ℝ) := Real.rpow_pos_of_pos hs_pos _
  have huv_eq : |u'.1 - v'.1| = |x - y| / scale := by
    have hsub : u'.1 - v'.1 = (x - y) / scale := by
      change (a + (b - a) / (v - u) * (x - u)) - (a + (b - a) / (v - u) * (y - u)) =
        (x - y) / ((v - u) / (b - a))
      field_simp [(sub_pos.mpr hab).ne', (sub_pos.mpr huv).ne']; ring
    rw [hsub, abs_div, abs_of_pos hs_pos]
  have huv_rpow : |u'.1 - v'.1| ^ (μ : ℝ) = |x - y| ^ (μ : ℝ) / scale ^ (μ : ℝ) := by
    rw [huv_eq, Real.div_rpow (abs_nonneg _) hs_pos.le]
  have hdv : |d v'| ≤ ‖d.toBoundedContinuousFunction‖ := by
    rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
    exact d.toBoundedContinuousFunction.norm_coe_le_norm v'
  have hd_inc := abs_sub_le_holderPaperSeminorm_mul μ d u' v'
  have hA_inc := hA_sem u'.1 u'.2 v'.1 v'.2
  have hA_nn : 0 ≤ SemA * |u'.1 - v'.1| ^ (μ : ℝ) :=
    mul_nonneg hSemA (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    |A u'.1 * d u' - A v'.1 * d v'| = |A u'.1 * (d u' - d v') + (A u'.1 - A v'.1) * d v'| := by
      ring_nf
    _ ≤ |A u'.1| * |d u' - d v'| + |A u'.1 - A v'.1| * |d v'| := by
      simpa [abs_mul] using abs_add_le (A u'.1 * (d u' - d v')) ((A u'.1 - A v'.1) * d v')
    _ ≤ SupA * (holderPaperSeminorm μ d * |u'.1 - v'.1| ^ (μ : ℝ)) +
          (SemA * |u'.1 - v'.1| ^ (μ : ℝ)) * ‖d.toBoundedContinuousFunction‖ := by
      have := hA_sup u'.1 u'.2; gcongr
    _ = ((SupA / scale ^ (μ : ℝ)) * holderPaperSeminorm μ d +
          (SemA / scale ^ (μ : ℝ)) * ‖d.toBoundedContinuousFunction‖) * |x - y| ^ (μ : ℝ) := by
      rw [huv_rpow]; field_simp

private lemma exists_cylinder_repr_varRBOpIter {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) (k : ℕ) :
    ∃ (q : Fin (N ^ k + 1) → ℝ) (A : Fin (N ^ k) → ℝ → ℝ)
      (hq : StrictMono q), q 0 = p 0 ∧ q (Fin.last (N ^ k)) = p (Fin.last N) ∧
      (∀ idx : Fin (N ^ k),
        let scale : ℝ := (q idx.succ - q idx.castSucc) / (p (Fin.last N) - p 0)
        ∃ SupA SemA : ℝ, 0 ≤ SupA ∧ 0 ≤ SemA ∧
          (∀ t ∈ Set.Icc (p 0) (p (Fin.last N)), |A idx t| ≤ SupA) ∧
          (∀ t₁ ∈ Set.Icc (p 0) (p (Fin.last N)), ∀ t₂ ∈ Set.Icc (p 0) (p (Fin.last N)),
            |A idx t₁ - A idx t₂| ≤ SemA * |t₁ - t₂| ^ (μ : ℝ)) ∧
          SupA / scale ^ (μ : ℝ) ≤ (holderVarScaleSupBound μ p α) ^ k ∧
          SemA / scale ^ (μ : ℝ) ≤
            (k : ℝ) * (holderVarScaleSupBound μ p α) ^ (k - 1) *
              holderVarScaleSeminormBound μ p α) ∧
      (∀ (φ ψ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
        (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
          (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
          (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
        (hψ : ψ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
          (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
          (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
        (idx : Fin (N ^ k)) {x : Set.Icc (p 0) (p (Fin.last N))}
        (hx : x.1 ∈ Set.Icc (q idx.castSucc) (q idx.succ)),
        (holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k φ hφ -
            holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k ψ hψ) x =
          A idx (affineRescaleInv (p 0) (p (Fin.last N)) (q idx.castSucc) (q idx.succ) x.1) *
            (φ - ψ) ⟨affineRescaleInv (p 0) (p (Fin.last N)) (q idx.castSucc) (q idx.succ) x.1,
              affineRescaleInv_mem_Icc (hp (Fin.lt_def.mpr (NeZero.pos N)))
                (hq idx.castSucc_lt_succ) hx⟩) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  let M := holderVarScaleSupBound μ p α
  let L := holderVarScaleSeminormBound μ p α
  have hM0 : 0 ≤ M := holderVarScaleSupBound_nonneg μ hp α
  have hL0 : 0 ≤ L := holderVarScaleSeminormBound_nonneg μ hp α
  induction k with
  | zero =>
    let q0 : Fin (1 + 1) → ℝ := ![p 0, p (Fin.last N)]
    let q : Fin (N ^ 0 + 1) → ℝ := fun j ↦ q0 (j.cast (congrArg (· + 1) (pow_zero N)))
    have hq_mono : StrictMono q := fun i j hij ↦ by
      have hq0_mono : StrictMono q0 := Fin.strictMono_iff_lt_succ.mpr fun idx ↦ by
        fin_cases idx; exact hab
      exact hq0_mono (Fin.lt_def.mpr (Fin.lt_def.mp hij))
    have hq_last : q (Fin.last (N ^ 0)) = p (Fin.last N) := by
      have hl : (Fin.last (N ^ 0)).cast (congrArg (· + 1) (pow_zero N)) = (1 : Fin (1 + 1)) :=
        Fin.ext (pow_zero N)
      change q0 ((Fin.last (N ^ 0)).cast (congrArg (· + 1) (pow_zero N))) = p (Fin.last N)
      rw [hl]; rfl
    have hidx_l : ∀ idx : Fin (N ^ 0), q idx.castSucc = p 0 := fun idx ↦ by
      have hlt : idx.1 < 1 := (pow_zero N) ▸ idx.isLt
      have hc : idx.castSucc.cast (congrArg (· + 1) (pow_zero N)) = (0 : Fin (1 + 1)) :=
        Fin.ext (by change idx.1 = 0; omega)
      change q0 (idx.castSucc.cast (congrArg (· + 1) (pow_zero N))) = p 0
      rw [hc]; rfl
    have hidx_r : ∀ idx : Fin (N ^ 0), q idx.succ = p (Fin.last N) := fun idx ↦ by
      have hlt : idx.1 < 1 := (pow_zero N) ▸ idx.isLt
      have hc : idx.succ.cast (congrArg (· + 1) (pow_zero N)) = (1 : Fin (1 + 1)) :=
        Fin.ext (by change idx.1 + 1 = 1; omega)
      change q0 (idx.succ.cast (congrArg (· + 1) (pow_zero N))) = p (Fin.last N)
      rw [hc]; rfl
    refine ⟨q, fun _ _ ↦ 1, hq_mono, rfl, hq_last, ?_, ?_⟩
    · intro idx
      have hscale : (q idx.succ - q idx.castSucc) / (p (Fin.last N) - p 0) = 1 := by
        rw [hidx_l, hidx_r]; exact div_self (sub_pos.mpr hab).ne'
      refine ⟨1, 0, zero_le_one, le_rfl, fun _ _ ↦ by norm_num, fun _ _ _ _ ↦ by simp, ?_, ?_⟩
      · rw [hscale, Real.one_rpow, div_one, pow_zero]
      · rw [hscale, Real.one_rpow, div_one, Nat.cast_zero, zero_mul, zero_mul]
    · intro φ ψ _ _ idx x hx
      have hinv : affineRescaleInv (p 0) (p (Fin.last N)) (q idx.castSucc) (q idx.succ) x.1 =
          x.1 := by
        rw [hidx_l, hidx_r]; dsimp [affineRescaleInv]; field_simp [(sub_pos.mpr hab).ne']; ring
      have hsub : (⟨affineRescaleInv (p 0) (p (Fin.last N)) (q idx.castSucc) (q idx.succ) x.1,
          affineRescaleInv_mem_Icc hab (hq_mono idx.castSucc_lt_succ) hx⟩ :
          Set.Icc (p 0) (p (Fin.last N))) = x := Subtype.ext hinv
      change (φ - ψ) x = 1 * (φ - ψ) _
      rw [hsub, one_mul]
  | succ k ih =>
    obtain ⟨qk, Ak, hqk_mono, hqk0, hqkN, hqk_bnds, hqk_eq⟩ := ih
    have hk_pow : N ^ (k + 1) = N ^ k * N := pow_succ N k
    let q : Fin (N ^ (k + 1) + 1) → ℝ := fun j ↦
      subdividePartition qk p (j.cast (congrArg (· + 1) hk_pow))
    have hq_mono : StrictMono q := fun _ _ hij ↦
      subdividePartition_strictMono hqk_mono hp (Fin.lt_def.mpr (Fin.lt_def.mp hij))
    have hq0 : q 0 = p 0 := (subdividePartition_zero qk p).trans hqk0
    have hqN : q (Fin.last (N ^ (k + 1))) = p (Fin.last N) :=
      (subdividePartition_last qk p).trans hqkN
    let A : Fin (N ^ (k + 1)) → ℝ → ℝ := fun idx t ↦
      let idx' := idx.cast hk_pow
      have hr : idx'.1 / N < N ^ k :=
        (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (by simpa [Nat.mul_comm] using idx'.2)
      let i : Fin N := ⟨idx'.1 % N, Nat.mod_lt _ (NeZero.pos N)⟩
      Ak ⟨idx'.1 / N, hr⟩ (fifSubMap p i t) * α i (clampIcc hab.le t)
    refine ⟨q, A, hq_mono, hq0, hqN, ?_, ?_⟩
    · intro idx
      let idx' := idx.cast hk_pow
      have hr : idx'.1 / N < N ^ k :=
        (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (by simpa [Nat.mul_comm] using idx'.2)
      let r : Fin (N ^ k) := ⟨idx'.1 / N, hr⟩
      let i : Fin N := ⟨idx'.1 % N, Nat.mod_lt _ (NeZero.pos N)⟩
      have hql : q idx.castSucc =
          affineRescale (p 0) (p (Fin.last N)) (qk r.castSucc) (qk r.succ) (p i.castSucc) :=
        subdividePartition_castSucc qk p idx'
      have hqr : q idx.succ =
          affineRescale (p 0) (p (Fin.last N)) (qk r.castSucc) (qk r.succ) (p i.succ) :=
        subdividePartition_succ hp qk idx'
      obtain ⟨SupAk, SemAk, hSupAk0, hSemAk0, hAk_sup, hAk_sem, hAk_sup_b, hAk_sem_b⟩ :=
        hqk_bnds r
      let scale_r : ℝ := (qk r.succ - qk r.castSucc) / (p (Fin.last N) - p 0)
      let scale_i : ℝ := fifScaleCoeff p i
      have hsr_pos : 0 < scale_r := div_pos (sub_pos.mpr (hqk_mono r.castSucc_lt_succ))
        (sub_pos.mpr hab)
      have hsi_pos : 0 < scale_i := fifScaleCoeff_pos hp i
      have hsr_rpos : 0 < scale_r ^ (μ : ℝ) := Real.rpow_pos_of_pos hsr_pos _
      have hsi_rpos : 0 < scale_i ^ (μ : ℝ) := Real.rpow_pos_of_pos hsi_pos _
      have hscale_rpow : ((q idx.succ - q idx.castSucc) / (p (Fin.last N) - p 0)) ^ (μ : ℝ) =
          scale_r ^ (μ : ℝ) * scale_i ^ (μ : ℝ) := by
        have hscale_eq : (q idx.succ - q idx.castSucc) / (p (Fin.last N) - p 0) =
            scale_r * scale_i := by
          rw [hql, hqr]; dsimp [scale_r, scale_i, affineRescale]
          field_simp [(sub_pos.mpr hab).ne']; ring
        rw [hscale_eq, Real.mul_rpow hsr_pos.le hsi_pos.le]
      let SupA : ℝ := SupAk * ‖(α i).toBoundedContinuousFunction‖
      let SemA : ℝ := SupAk * holderPaperSeminorm μ (α i) +
        SemAk * scale_i ^ (μ : ℝ) * ‖(α i).toBoundedContinuousFunction‖
      refine ⟨SupA, SemA, mul_nonneg hSupAk0 (norm_nonneg _),
        by have := holderPaperSeminorm_nonneg μ (α i); dsimp [SemA]; positivity, ?_, ?_, ?_, ?_⟩
      · intro t ht
        change |Ak r (fifSubMap p i t) * α i (clampIcc hab.le t)| ≤ SupA
        rw [clampIcc_of_mem hab.le ht, abs_mul]
        have h2 : |α i ⟨t, ht⟩| ≤ ‖(α i).toBoundedContinuousFunction‖ := by
          rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
          exact (α i).toBoundedContinuousFunction.norm_coe_le_norm ⟨t, ht⟩
        exact mul_le_mul (hAk_sup _ (fifSubMap_mem_Icc hp i ht)) h2 (abs_nonneg _) hSupAk0
      · intro t₁ ht₁ t₂ ht₂
        change |Ak r (fifSubMap p i t₁) * α i (clampIcc hab.le t₁) -
          Ak r (fifSubMap p i t₂) * α i (clampIcc hab.le t₂)| ≤ SemA * |t₁ - t₂| ^ (μ : ℝ)
        rw [clampIcc_of_mem hab.le ht₁, clampIcc_of_mem hab.le ht₂]
        have hs1 := fifSubMap_mem_Icc hp i ht₁
        have hs2 := fifSubMap_mem_Icc hp i ht₂
        have hs_rpow : |fifSubMap p i t₁ - fifSubMap p i t₂| ^ (μ : ℝ) =
            scale_i ^ (μ : ℝ) * |t₁ - t₂| ^ (μ : ℝ) := by
          have hs_dist : |fifSubMap p i t₁ - fifSubMap p i t₂| = scale_i * |t₁ - t₂| := by
            rw [fifSubMap_apply, fifSubMap_apply,
              show fifScaleCoeff p i * t₁ + fifShiftCoeff p i -
                (fifScaleCoeff p i * t₂ + fifShiftCoeff p i) = scale_i * (t₁ - t₂) by
                dsimp [scale_i]; ring, abs_mul, abs_of_pos hsi_pos]
          rw [hs_dist, Real.mul_rpow hsi_pos.le (abs_nonneg _)]
        have hαt2 : |α i ⟨t₂, ht₂⟩| ≤ ‖(α i).toBoundedContinuousFunction‖ := by
          rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
          exact (α i).toBoundedContinuousFunction.norm_coe_le_norm ⟨t₂, ht₂⟩
        have hα_inc := abs_sub_le_holderPaperSeminorm_mul μ (α i) ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        have hA_inc := hAk_sem _ hs1 _ hs2
        have hA_nn : 0 ≤ SemAk * |fifSubMap p i t₁ - fifSubMap p i t₂| ^ (μ : ℝ) :=
          mul_nonneg hSemAk0 (Real.rpow_nonneg (abs_nonneg _) _)
        calc
          |Ak r (fifSubMap p i t₁) * α i ⟨t₁, ht₁⟩ -
              Ak r (fifSubMap p i t₂) * α i ⟨t₂, ht₂⟩| =
              |Ak r (fifSubMap p i t₁) * (α i ⟨t₁, ht₁⟩ - α i ⟨t₂, ht₂⟩) +
                (Ak r (fifSubMap p i t₁) - Ak r (fifSubMap p i t₂)) * α i ⟨t₂, ht₂⟩| := by ring_nf
          _ ≤ |Ak r (fifSubMap p i t₁)| * |α i ⟨t₁, ht₁⟩ - α i ⟨t₂, ht₂⟩| +
                |Ak r (fifSubMap p i t₁) - Ak r (fifSubMap p i t₂)| * |α i ⟨t₂, ht₂⟩| := by
            simpa [abs_mul] using abs_add_le
              (Ak r (fifSubMap p i t₁) * (α i ⟨t₁, ht₁⟩ - α i ⟨t₂, ht₂⟩))
              ((Ak r (fifSubMap p i t₁) - Ak r (fifSubMap p i t₂)) * α i ⟨t₂, ht₂⟩)
          _ ≤ SupAk * (holderPaperSeminorm μ (α i) * |t₁ - t₂| ^ (μ : ℝ)) +
                (SemAk * |fifSubMap p i t₁ - fifSubMap p i t₂| ^ (μ : ℝ)) *
                  ‖(α i).toBoundedContinuousFunction‖ := by
            have := hAk_sup _ hs1; gcongr
          _ = SemA * |t₁ - t₂| ^ (μ : ℝ) := by dsimp [SemA]; rw [hs_rpow]; ring
      · rw [hscale_rpow, show SupA / (scale_r ^ (μ : ℝ) * scale_i ^ (μ : ℝ)) =
            (SupAk / scale_r ^ (μ : ℝ)) *
              (‖(α i).toBoundedContinuousFunction‖ / scale_i ^ (μ : ℝ)) by dsimp [SupA]; ring,
          pow_succ]
        exact mul_le_mul hAk_sup_b (le_holderVarScaleSupBound i)
          (div_nonneg (norm_nonneg _) hsi_rpos.le) (pow_nonneg hM0 k)
      · rw [hscale_rpow]
        have hterm1 : (SupAk * holderPaperSeminorm μ (α i)) /
            (scale_r ^ (μ : ℝ) * scale_i ^ (μ : ℝ)) ≤ M ^ k * L := by
          rw [show (SupAk * holderPaperSeminorm μ (α i)) /
              (scale_r ^ (μ : ℝ) * scale_i ^ (μ : ℝ)) =
              (SupAk / scale_r ^ (μ : ℝ)) *
                (holderPaperSeminorm μ (α i) / scale_i ^ (μ : ℝ)) by ring]
          exact mul_le_mul hAk_sup_b (le_holderVarScaleSeminormBound i)
            (div_nonneg (holderPaperSeminorm_nonneg μ _) hsi_rpos.le) (pow_nonneg hM0 k)
        have hterm2 : (SemAk * scale_i ^ (μ : ℝ) *
            ‖(α i).toBoundedContinuousFunction‖) /
            (scale_r ^ (μ : ℝ) * scale_i ^ (μ : ℝ)) ≤ ((k : ℝ) * M ^ (k - 1) * L) * M := by
          rw [show (SemAk * scale_i ^ (μ : ℝ) * ‖(α i).toBoundedContinuousFunction‖) /
              (scale_r ^ (μ : ℝ) * scale_i ^ (μ : ℝ)) =
              (SemAk / scale_r ^ (μ : ℝ)) * ‖(α i).toBoundedContinuousFunction‖ by
            field_simp [hsr_rpos.ne', hsi_rpos.ne']]
          exact mul_le_mul hAk_sem_b (norm_alpha_le_holderVarScaleSupBound μ hp α i)
            (norm_nonneg _) (by positivity)
        have hsum_alg : M ^ k * L + ((k : ℝ) * M ^ (k - 1) * L) * M =
            ((k + 1 : ℕ) : ℝ) * M ^ (k + 1 - 1) * L := by
          rcases k with _ | k'
          · simp
          · simp; ring
        calc
          SemA / (scale_r ^ (μ : ℝ) * scale_i ^ (μ : ℝ)) =
              (SupAk * holderPaperSeminorm μ (α i)) / (scale_r ^ (μ : ℝ) * scale_i ^ (μ : ℝ)) +
              (SemAk * scale_i ^ (μ : ℝ) * ‖(α i).toBoundedContinuousFunction‖) /
                (scale_r ^ (μ : ℝ) * scale_i ^ (μ : ℝ)) := by dsimp [SemA]; rw [add_div]
          _ ≤ M ^ k * L + ((k : ℝ) * M ^ (k - 1) * L) * M := add_le_add hterm1 hterm2
          _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1 - 1) * L := hsum_alg
    · intro φ ψ hφ hψ idx x hx
      let idx' := idx.cast hk_pow
      have hr : idx'.1 / N < N ^ k :=
        (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (by simpa [Nat.mul_comm] using idx'.2)
      let r : Fin (N ^ k) := ⟨idx'.1 / N, hr⟩
      let i : Fin N := ⟨idx'.1 % N, Nat.mod_lt _ (NeZero.pos N)⟩
      have hql : q idx.castSucc =
          affineRescale (p 0) (p (Fin.last N)) (qk r.castSucc) (qk r.succ) (p i.castSucc) :=
        subdividePartition_castSucc qk p idx'
      have hqr : q idx.succ =
          affineRescale (p 0) (p (Fin.last N)) (qk r.castSucc) (qk r.succ) (p i.succ) :=
        subdividePartition_succ hp qk idx'
      have hsc := affineRescale_strictMono hab (hqk_mono r.castSucc_lt_succ)
      have hx_r : x.1 ∈ Set.Icc (qk r.castSucc) (qk r.succ) :=
        ⟨((affineRescale_left _ _ _ _).symm.trans_le
            (hsc.monotone (hp.monotone (Fin.zero_le _)))).trans (hql ▸ hx.1),
         (hqr ▸ hx.2).trans ((hsc.monotone (hp.monotone (Fin.le_last _))).trans
            (le_of_eq (affineRescale_right hab _ _)))⟩
      let u : Set.Icc (p 0) (p (Fin.last N)) :=
        ⟨affineRescaleInv (p 0) (p (Fin.last N)) (qk r.castSucc) (qk r.succ) x.1,
          affineRescaleInv_mem_Icc hab (hqk_mono r.castSucc_lt_succ) hx_r⟩
      have hu_eq : affineRescale (p 0) (p (Fin.last N)) (qk r.castSucc) (qk r.succ) u.1 = x.1 :=
        affineRescale_affineRescaleInv hab (hqk_mono r.castSucc_lt_succ) x.1
      have hu_i : u.1 ∈ Set.Icc (p i.castSucc) (p i.succ) :=
        ⟨hsc.le_iff_le.mp (hu_eq.symm ▸ hql ▸ hx.1), hsc.le_iff_le.mp (hu_eq.symm ▸ hqr ▸ hx.2)⟩
      let t : Set.Icc (p 0) (p (Fin.last N)) :=
        ⟨affineRescaleInv (p 0) (p (Fin.last N)) (q idx.castSucc) (q idx.succ) x.1,
          affineRescaleInv_mem_Icc hab (hq_mono idx.castSucc_lt_succ) hx⟩
      have ht_eq : (⟨fifSubInvMap p i u.1, fifSubInvMap_mem_Icc hp i hu_i⟩ :
          Set.Icc (p 0) (p (Fin.last N))) = t := by
        ext; dsimp [t, u]
        rw [fifSubInvMap_affineRescaleInv hp i (hqk_mono r.castSucc_lt_succ) x.1, ← hql, ← hqr]
      have hT_sub : (holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ -
          holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ) u = α i t * (φ - ψ) t := by
        rw [TauCeti.HolderSpace.sub_apply,
          holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f φ hφ hu_i,
          holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f ψ hψ hu_i,
          ht_eq, TauCeti.HolderSpace.sub_apply]; ring
      have hA_eval : A idx t.1 = Ak r u.1 * α i t := by
        have hcl : clampIcc hab.le t.1 = t := clampIcc_of_mem hab.le t.2
        have htu : fifSubMap p i t.1 = u.1 := by
          rw [show t.1 = fifSubInvMap p i u.1 from congrArg Subtype.val ht_eq.symm,
            fifSubMap_fifSubInvMap hp i u.1]
        change Ak r (fifSubMap p i t.1) * α i (clampIcc hab.le t.1) = Ak r u.1 * α i t
        rw [htu, hcl]
      change (holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k
          (holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ)
          (holderVarRBOp_mem hσ hσ_holder hμ0 hp α hn f φ hφ) -
        holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k
          (holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ)
          (holderVarRBOp_mem hσ hσ_holder hμ0 hp α hn f ψ hψ)) x = A idx t.1 * (φ - ψ) t
      rw [hqk_eq _ _ _ _ r hx_r]
      change Ak r u.1 * (holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ -
        holderVarRBOp hσ hσ_holder hμ0 hp α hn f ψ hψ) u = A idx t.1 * (φ - ψ) t
      rw [hT_sub, hA_eval]; ring

/-- Supremum norm contraction bound for the $k$-th iterate:
$\|T^{[k]}\phi - T^{[k]}\psi\|_\infty \le M^k \|\phi - \psi\|_\infty$. -/
theorem norm_toBoundedContinuousFunction_varRBOpIter_sub_le {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) (k : ℕ)
    (φ ψ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
    (hψ : ψ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)) :
    ‖(holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k φ hφ -
        holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k ψ hψ).toBoundedContinuousFunction‖ ≤
      (holderVarScaleSupBound μ p α) ^ k * ‖(φ - ψ).toBoundedContinuousFunction‖ := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  have hM0 : 0 ≤ holderVarScaleSupBound μ p α := holderVarScaleSupBound_nonneg μ hp α
  obtain ⟨q, A, hq_mono, hq0, hqN, hq_bnds, hq_eq⟩ :=
    exists_cylinder_repr_varRBOpIter hσ hσ_holder hμ0 hp α hn f k
  rw [BoundedContinuousFunction.norm_le (mul_nonneg (pow_nonneg hM0 k) (norm_nonneg _))]
  intro x
  have hx_q : x.1 ∈ Set.Icc (q 0) (q (Fin.last (N ^ k))) := by rw [hq0, hqN]; exact x.2
  obtain ⟨idx, hidx⟩ := mem_iUnion.mp ((iUnion_Icc_eq_Icc hq_mono.monotone).symm ▸ hx_q)
  rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs,
    hq_eq φ ψ hφ hψ idx hidx, abs_mul]
  obtain ⟨SupA, _, _, _, hA_sup, _, hSupA_b, _⟩ := hq_bnds idx
  let scale : ℝ := (q idx.succ - q idx.castSucc) / (p (Fin.last N) - p 0)
  have hs_pos : 0 < scale := div_pos (sub_pos.mpr (hq_mono idx.castSucc_lt_succ)) (sub_pos.mpr hab)
  have hs_le : scale ≤ 1 := by
    dsimp [scale]; rw [div_le_one (sub_pos.mpr hab), ← hq0, ← hqN]
    exact sub_le_sub (hq_mono.monotone (Fin.le_last _)) (hq_mono.monotone (Fin.zero_le _))
  have hsr_pos : 0 < scale ^ (μ : ℝ) := Real.rpow_pos_of_pos hs_pos _
  have hA_pt : |A idx (affineRescaleInv (p 0) (p (Fin.last N)) (q idx.castSucc) (q idx.succ) x.1)| ≤
      (holderVarScaleSupBound μ p α) ^ k := by
    calc
      |A idx _| ≤ SupA :=
        hA_sup _ (affineRescaleInv_mem_Icc hab (hq_mono idx.castSucc_lt_succ) hidx)
      _ = (SupA / scale ^ (μ : ℝ)) * scale ^ (μ : ℝ) := (div_mul_cancel₀ _ hsr_pos.ne').symm
      _ ≤ (holderVarScaleSupBound μ p α) ^ k * 1 :=
        mul_le_mul hSupA_b (Real.rpow_le_one hs_pos.le hs_le (NNReal.coe_nonneg μ))
          hsr_pos.le (pow_nonneg hM0 k)
      _ = (holderVarScaleSupBound μ p α) ^ k := mul_one _
  have hd_pt : |(φ - ψ) ⟨affineRescaleInv (p 0) (p (Fin.last N)) (q idx.castSucc) (q idx.succ) x.1,
      affineRescaleInv_mem_Icc hab (hq_mono idx.castSucc_lt_succ) hidx⟩| ≤
      ‖(φ - ψ).toBoundedContinuousFunction‖ := by
    rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
    exact (φ - ψ).toBoundedContinuousFunction.norm_coe_le_norm _
  exact mul_le_mul hA_pt hd_pt (abs_nonneg _) (pow_nonneg hM0 k)

/-- Hölder seminorm contraction bound for the $k$-th iterate:
$|T^{[k]}\phi - T^{[k]}\psi|_\mu \le
2 M^k |\phi - \psi|_\mu + 2 k M^{k-1} L \|\phi - \psi\|_\infty$. -/
theorem holderPaperSeminorm_varRBOpIter_sub_le {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) (k : ℕ)
    (φ ψ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩))
    (hψ : ψ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)) :
    holderPaperSeminorm μ
        (holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k φ hφ -
          holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k ψ hψ) ≤
      2 * ((holderVarScaleSupBound μ p α) ^ k * holderPaperSeminorm μ (φ - ψ) +
        (k : ℝ) * (holderVarScaleSupBound μ p α) ^ (k - 1) *
          holderVarScaleSeminormBound μ p α * ‖(φ - ψ).toBoundedContinuousFunction‖) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  let M := holderVarScaleSupBound μ p α
  let L := holderVarScaleSeminormBound μ p α
  have hM0 : 0 ≤ M := holderVarScaleSupBound_nonneg μ hp α
  have hL0 : 0 ≤ L := holderVarScaleSeminormBound_nonneg μ hp α
  obtain ⟨q, A, hq_mono, hq0, hqN, hq_bnds, hq_eq⟩ :=
    exists_cylinder_repr_varRBOpIter hσ hσ_holder hμ0 hp α hn f k
  let diffk := holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k φ hφ -
    holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f k ψ hψ
  have hd_zero_l : (φ - ψ) ⟨p 0, left_mem_Icc.mpr hab.le⟩ = 0 := by
    rw [TauCeti.HolderSpace.sub_apply, hφ.1 _, hψ.1 _]; ring
  have hd_zero_r : (φ - ψ) ⟨p (Fin.last N), right_mem_Icc.mpr hab.le⟩ = 0 := by
    rw [TauCeti.HolderSpace.sub_apply, hφ.2 _, hψ.2 _]; ring
  let C1 : ℝ := M ^ k * holderPaperSeminorm μ (φ - ψ) +
    (k : ℝ) * M ^ (k - 1) * L * ‖(φ - ψ).toBoundedContinuousFunction‖
  have hC1_nn : 0 ≤ C1 := by
    have := holderPaperSeminorm_nonneg μ (φ - ψ); dsimp [C1]; positivity
  refine holderPaperSeminorm_le_two_mul_of_subinterval hq_mono hab.le hq0 hqN diffk hC1_nn
    (fun j ↦ by
      have hqj_dom : q j ∈ Set.Icc (p 0) (p (Fin.last N)) := by
        rw [← hq0, ← hqN]
        exact ⟨hq_mono.monotone (Fin.zero_le _), hq_mono.monotone (Fin.le_last _)⟩
      rw [clampIcc_of_mem hab.le hqj_dom]
      revert hqj_dom
      refine j.lastCases ?_ fun idx _ ↦ ?_
      · intro _
        let idxLast : Fin (N ^ k) := ⟨N ^ k - 1, Nat.sub_lt (NeZero.pos (N ^ k)) Nat.zero_lt_one⟩
        have hlast_eq : idxLast.succ = Fin.last (N ^ k) :=
          Fin.ext (Nat.sub_add_cancel (NeZero.pos (N ^ k)))
        have hmem : q (Fin.last (N ^ k)) ∈ Set.Icc (q idxLast.castSucc) (q idxLast.succ) := by
          rw [← hlast_eq]; exact ⟨(hq_mono idxLast.castSucc_lt_succ).le, le_rfl⟩
        rw [hq_eq φ ψ hφ hψ idxLast hmem]
        have hinv_r : (⟨affineRescaleInv (p 0) (p (Fin.last N))
            (q idxLast.castSucc) (q idxLast.succ) (q (Fin.last (N ^ k))),
            affineRescaleInv_mem_Icc hab (hq_mono idxLast.castSucc_lt_succ) hmem⟩ :
            Set.Icc (p 0) (p (Fin.last N))) = ⟨p (Fin.last N), right_mem_Icc.mpr hab.le⟩ := by
          ext; change affineRescaleInv (p 0) (p (Fin.last N))
            (q idxLast.castSucc) (q idxLast.succ) (q (Fin.last (N ^ k))) = p (Fin.last N)
          rw [congrArg q hlast_eq.symm]; dsimp [affineRescaleInv]
          field_simp [(sub_pos.mpr hab).ne', (sub_pos.mpr (hq_mono idxLast.castSucc_lt_succ)).ne']
          ring
        rw [hinv_r, hd_zero_r, mul_zero]
      · have hmem : q idx.castSucc ∈ Set.Icc (q idx.castSucc) (q idx.succ) :=
          ⟨le_rfl, (hq_mono idx.castSucc_lt_succ).le⟩
        rw [hq_eq φ ψ hφ hψ idx hmem]
        have hinv_l : (⟨affineRescaleInv (p 0) (p (Fin.last N))
            (q idx.castSucc) (q idx.succ) (q idx.castSucc),
            affineRescaleInv_mem_Icc hab (hq_mono idx.castSucc_lt_succ) hmem⟩ :
            Set.Icc (p 0) (p (Fin.last N))) = ⟨p 0, left_mem_Icc.mpr hab.le⟩ := by
          ext; simp [affineRescaleInv]
        rw [hinv_l, hd_zero_l, mul_zero])
    (fun idx u hu v hv ↦ by
      have hdom : Set.Icc (q idx.castSucc) (q idx.succ) ⊆ Set.Icc (p 0) (p (Fin.last N)) := by
        rw [← hq0, ← hqN]
        exact Icc_subset_Icc (hq_mono.monotone (Fin.zero_le _)) (hq_mono.monotone (Fin.le_last _))
      obtain ⟨SupA, SemA, hSupA0, hSemA0, hA_sup, hA_sem, hSupA_b, hSemA_b⟩ := hq_bnds idx
      rw [clampIcc_of_mem hab.le (hdom hu), clampIcc_of_mem hab.le (hdom hv),
        hq_eq φ ψ hφ hψ idx hu, hq_eq φ ψ hφ hψ idx hv]
      refine (abs_mul_affineRescaleInv_sub_le hab (hq_mono idx.castSucc_lt_succ)
        hSupA0 hSemA0 hA_sup hA_sem (φ - ψ) hu hv).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      exact add_le_add (mul_le_mul_of_nonneg_right hSupA_b (holderPaperSeminorm_nonneg μ _))
        (mul_le_mul_of_nonneg_right hSemA_b (norm_nonneg _)))

@[ext] private structure WeightedHolderPt (μ : ℝ≥0) (a b y₀ yN w : ℝ) where
  val : holderEndpointInterpSpace μ a b y₀ yN

private noncomputable def weightedHolderDist {μ : ℝ≥0} {a b y₀ yN w : ℝ}
    (u v : WeightedHolderPt μ a b y₀ yN w) : ℝ :=
  max ‖(u.val.1 - v.val.1).toBoundedContinuousFunction‖
    (w * holderPaperSeminorm μ (u.val.1 - v.val.1))

private noncomputable abbrev weightedHolderMetricSpace {μ : ℝ≥0} {a b y₀ yN w : ℝ} (hw : 0 < w) :
    MetricSpace (WeightedHolderPt μ a b y₀ yN w) where
  dist := weightedHolderDist
  dist_self u := by simp [weightedHolderDist, holderPaperSeminorm_zero]
  dist_comm u v := by
    have hneg : u.val.1 - v.val.1 = -(v.val.1 - u.val.1) := (neg_sub _ _).symm
    dsimp only [weightedHolderDist]
    rw [hneg, TauCeti.HolderSpace.toBoundedContinuousFunction_neg, norm_neg,
      holderPaperSeminorm_neg]
  dist_triangle u v z := by
    have hsplit : u.val.1 - z.val.1 = (u.val.1 - v.val.1) + (v.val.1 - z.val.1) := by abel
    dsimp only [weightedHolderDist]
    refine max_le ?_ ?_
    · rw [hsplit, TauCeti.HolderSpace.toBoundedContinuousFunction_add]
      exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · have hadd := holderPaperSeminorm_add_le μ (u.val.1 - v.val.1) (v.val.1 - z.val.1)
      rw [← hsplit] at hadd
      have hmul := mul_le_mul_of_nonneg_left hadd hw.le
      linarith [le_max_right ‖(u.val.1 - v.val.1).toBoundedContinuousFunction‖
        (w * holderPaperSeminorm μ (u.val.1 - v.val.1)),
        le_max_right ‖(v.val.1 - z.val.1).toBoundedContinuousFunction‖
          (w * holderPaperSeminorm μ (v.val.1 - z.val.1))]
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {u v} h := by
    have hsup : ‖(u.val.1 - v.val.1).toBoundedContinuousFunction‖ = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq h) (norm_nonneg _)
    have hs0 : w * holderPaperSeminorm μ (u.val.1 - v.val.1) = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq h)
        (mul_nonneg hw.le (holderPaperSeminorm_nonneg μ _))
    have hsub0 : u.val.1 - v.val.1 = 0 := (holderPaperNorm_eq_zero_iff μ _).mp (by
      rw [holderPaperNorm_apply, hsup, (mul_eq_zero.mp hs0).resolve_left hw.ne', max_self])
    exact WeightedHolderPt.ext (Subtype.ext (sub_eq_zero.mp hsub0))

private lemma weightedHolderCompleteSpace {μ : ℝ≥0} {a b y₀ yN w : ℝ} (hw : 0 < w) :
    @CompleteSpace (WeightedHolderPt μ a b y₀ yN w)
      (weightedHolderMetricSpace hw).toUniformSpace := by
  let instM : MetricSpace (WeightedHolderPt μ a b y₀ yN w) := weightedHolderMetricSpace hw
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let C1 : ℝ := max 1 w
  let C2 : ℝ := 2 * max 1 w⁻¹
  have hC1 : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_left 1 w)
  have hC2 : 0 < C2 := by
    have : 0 < max 1 w⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _); positivity
  have hlip_down : LipschitzWith (Real.toNNReal C2)
      (fun x : WeightedHolderPt μ a b y₀ yN w ↦ x.val) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal C2 hC2.le, Subtype.dist_eq, dist_eq_norm]
    change ‖x.val.1 - y.val.1‖ ≤ C2 * max ‖(x.val.1 - y.val.1).toBoundedContinuousFunction‖
      (w * holderPaperSeminorm μ (x.val.1 - y.val.1))
    have h1 : ‖(x.val.1 - y.val.1).toBoundedContinuousFunction‖ ≤
        max 1 w⁻¹ * max ‖(x.val.1 - y.val.1).toBoundedContinuousFunction‖
          (w * holderPaperSeminorm μ (x.val.1 - y.val.1)) :=
      (le_max_left _ _).trans (le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _))
        (le_max_left 1 _))
    have h2 : holderPaperSeminorm μ (x.val.1 - y.val.1) ≤
        max 1 w⁻¹ * max ‖(x.val.1 - y.val.1).toBoundedContinuousFunction‖
          (w * holderPaperSeminorm μ (x.val.1 - y.val.1)) := by
      calc
        holderPaperSeminorm μ (x.val.1 - y.val.1) =
            w⁻¹ * (w * holderPaperSeminorm μ (x.val.1 - y.val.1)) := by field_simp
        _ ≤ max 1 w⁻¹ * max ‖(x.val.1 - y.val.1).toBoundedContinuousFunction‖
              (w * holderPaperSeminorm μ (x.val.1 - y.val.1)) :=
          mul_le_mul (le_max_right 1 _) (le_max_right _ _)
            (mul_nonneg hw.le (holderPaperSeminorm_nonneg μ _)) (by positivity)
    have hpn : holderPaperNorm μ (x.val.1 - y.val.1) ≤
        max 1 w⁻¹ * max ‖(x.val.1 - y.val.1).toBoundedContinuousFunction‖
          (w * holderPaperSeminorm μ (x.val.1 - y.val.1)) := max_le h1 h2
    linarith [norm_le_two_mul_holderPaperNorm μ (x.val.1 - y.val.1)]
  obtain ⟨lim, hlim⟩ := cauchySeq_tendsto_of_complete (hlip_down.cauchySeq_comp hu)
  have hlip_up : LipschitzWith (Real.toNNReal C1)
      (fun y : holderEndpointInterpSpace μ a b y₀ yN ↦ (⟨y⟩ : WeightedHolderPt μ a b y₀ yN w)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal C1 hC1.le, Subtype.dist_eq, dist_eq_norm]
    have hpn := holderPaperNorm_le_norm μ (x.1 - y.1)
    refine max_le ?_ ?_
    · have := norm_toBoundedContinuousFunction_le_holderPaperNorm μ (x.1 - y.1)
      have : 1 ≤ C1 := le_max_left 1 w; nlinarith [norm_nonneg (x.1 - y.1)]
    · exact (mul_le_mul (le_max_right 1 w) (le_max_right _ _)
        (holderPaperSeminorm_nonneg μ _) hC1.le).trans (mul_le_mul_of_nonneg_left hpn hC1.le)
  exact ⟨⟨lim⟩, (hlip_up.continuous.tendsto lim).comp hlim⟩

/-- Existence and uniqueness of the neural network $\alpha$-fractal function
$f_n^\alpha \in \mathcal{H}^{0,\mu}_{f(p_0), f(p_N)}$ for variable scaling functions
$\alpha_i \in \mathcal{H}^{0,\mu}$ whenever
$\max_i (\|\alpha_i\|_\infty / a_i^\mu) < 1$ (Theorem 4.1). -/
theorem existsUnique_holderNNAlphaFractal_fixedPoint {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα : holderVarScaleSupBound μ p α < 1)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    ∃! φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ,
      ∃ hφ : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
          (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
          (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩),
        holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ = φ := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  let y₀ := f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩
  let yN := f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩
  let M := holderVarScaleSupBound μ p α
  let L := holderVarScaleSeminormBound μ p α
  have hM0 : 0 ≤ M := holderVarScaleSupBound_nonneg μ hp α
  have hL0 : 0 ≤ L := holderVarScaleSeminormBound_nonneg μ hp α
  have hpow_lim : Tendsto (fun k : ℕ ↦ 2 * M ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hM0 hα).const_mul 2
  obtain ⟨k₀, hk₀⟩ :=
    eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let k : ℕ := max k₀ 1
  have hk_lt : 2 * M ^ k < 1 / 2 := hk₀ k (le_max_left _ _)
  let Mk : ℝ := M ^ k
  let Lk : ℝ := (k : ℝ) * M ^ (k - 1) * L
  have hMk0 : 0 ≤ Mk := pow_nonneg hM0 k
  have hLk0 : 0 ≤ Lk := by dsimp [Lk]; positivity
  let w : ℝ := (1 - 2 * Mk) / (4 * (Lk + 1))
  have hw : 0 < w := div_pos (by dsimp [Mk]; linarith) (by linarith)
  let q : ℝ := (1 + 2 * Mk) / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q, Mk]; linarith
  let instM : MetricSpace (WeightedHolderPt μ (p 0) (p (Fin.last N)) y₀ yN w) :=
    weightedHolderMetricSpace hw
  have instC : CompleteSpace (WeightedHolderPt μ (p 0) (p (Fin.last N)) y₀ yN w) :=
    weightedHolderCompleteSpace hw
  have instN : Nonempty (WeightedHolderPt μ (p 0) (p (Fin.last N)) y₀ yN w) := by
    obtain ⟨φ₀, hφ₀⟩ := nonempty_holderEndpointInterpSpace hμ0 hμ1 hab y₀ yN
    exact ⟨⟨⟨φ₀, hφ₀⟩⟩⟩
  let Φ : WeightedHolderPt μ (p 0) (p (Fin.last N)) y₀ yN w →
      WeightedHolderPt μ (p 0) (p (Fin.last N)) y₀ yN w :=
    fun u ↦ ⟨⟨holderVarRBOp hσ hσ_holder hμ0 hp α hn f u.val.1 u.val.2,
      holderVarRBOp_mem hσ hσ_holder hμ0 hp α hn f u.val.1 u.val.2⟩⟩
  have hΦ_iter : ∀ (r : ℕ) (u : WeightedHolderPt μ (p 0) (p (Fin.last N)) y₀ yN w),
      (Φ^[r] u).val.1 = holderVarRBOpIter hσ hσ_holder hμ0 hp α hn f r u.val.1 u.val.2 := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ihr => intro u; rw [Function.iterate_succ_apply]; exact ihr (Φ u)
  have hcontr : ContractingWith (Real.toNNReal q) (Φ^[k]) := by
    refine ⟨Real.toNNReal_lt_one.mpr hq1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Real.coe_toNNReal q hq0]
    change weightedHolderDist (Φ^[k] u) (Φ^[k] v) ≤ q * weightedHolderDist u v
    have hsup := norm_toBoundedContinuousFunction_varRBOpIter_sub_le hσ hσ_holder hμ0 hp α hn f k
      u.val.1 v.val.1 u.val.2 v.val.2
    have hsem := holderPaperSeminorm_varRBOpIter_sub_le hσ hσ_holder hμ0 hp α hn f k
      u.val.1 v.val.1 u.val.2 v.val.2
    rw [← hΦ_iter k u, ← hΦ_iter k v] at hsup hsem
    refine max_le ?_ ?_
    · exact hsup.trans (mul_le_mul (by dsimp [q, Mk]; linarith)
        (le_max_left _ _) (norm_nonneg _) hq0)
    · have hwL : 2 * w * Lk ≤ (1 - 2 * Mk) / 2 := by
        rw [show 2 * w * Lk = ((1 - 2 * Mk) / 2) * (Lk / (Lk + 1)) by dsimp [w]; field_simp; ring]
        have h1 : Lk / (Lk + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have h2 : 0 ≤ (1 - 2 * Mk) / 2 := by dsimp [Mk]; linarith
        nlinarith
      have hds := le_max_right ‖(u.val.1 - v.val.1).toBoundedContinuousFunction‖
        (w * holderPaperSeminorm μ (u.val.1 - v.val.1))
      have hdn := le_max_left ‖(u.val.1 - v.val.1).toBoundedContinuousFunction‖
        (w * holderPaperSeminorm μ (u.val.1 - v.val.1))
      have hhalf : 0 ≤ (1 - 2 * Mk) / 2 := by dsimp [Mk]; linarith
      change w * holderPaperSeminorm μ ((Φ^[k] u).val.1 - (Φ^[k] v).val.1) ≤
        q * max ‖(u.val.1 - v.val.1).toBoundedContinuousFunction‖
          (w * holderPaperSeminorm μ (u.val.1 - v.val.1))
      calc
        w * holderPaperSeminorm μ ((Φ^[k] u).val.1 - (Φ^[k] v).val.1) ≤
            w * (2 * (Mk * holderPaperSeminorm μ (u.val.1 - v.val.1) +
              Lk * ‖(u.val.1 - v.val.1).toBoundedContinuousFunction‖)) :=
          mul_le_mul_of_nonneg_left hsem hw.le
        _ = 2 * Mk * (w * holderPaperSeminorm μ (u.val.1 - v.val.1)) +
              (2 * w * Lk) * ‖(u.val.1 - v.val.1).toBoundedContinuousFunction‖ := by ring
        _ ≤ 2 * Mk * max ‖(u.val.1 - v.val.1).toBoundedContinuousFunction‖
              (w * holderPaperSeminorm μ (u.val.1 - v.val.1)) +
            ((1 - 2 * Mk) / 2) * max ‖(u.val.1 - v.val.1).toBoundedContinuousFunction‖
              (w * holderPaperSeminorm μ (u.val.1 - v.val.1)) := by gcongr
        _ = q * max ‖(u.val.1 - v.val.1).toBoundedContinuousFunction‖
              (w * holderPaperSeminorm μ (u.val.1 - v.val.1)) := by dsimp [q]; ring
  let uStar := hcontr.fixedPoint (Φ^[k])
  have huStar_iter : Function.IsFixedPt (Φ^[k]) uStar := hcontr.fixedPoint_isFixedPt
  have huStar_fix : Function.IsFixedPt Φ uStar := by
    have hΦu : Function.IsFixedPt (Φ^[k]) (Φ uStar) := by
      change (Φ^[k]) (Φ uStar) = Φ uStar
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', huStar_iter.eq]
    exact hcontr.fixedPoint_unique hΦu
  refine ⟨uStar.val.1, ⟨uStar.val.2, congrArg (fun x ↦ x.val.1) huStar_fix.eq⟩, ?_⟩
  rintro ψ ⟨hψ, hfix⟩
  have hψ_fix : Function.IsFixedPt Φ ⟨⟨ψ, hψ⟩⟩ := WeightedHolderPt.ext (Subtype.ext hfix)
  exact congrArg (fun x ↦ x.val.1) (hcontr.fixedPoint_unique (hψ_fix.iterate k))

/-- The unique neural network $\alpha$-fractal function $f_n^\alpha \in \mathcal{H}^{0,\mu}([a,b])$
guaranteed by Theorem 4.1. -/
noncomputable def holderNNAlphaFractal {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα : holderVarScaleSupBound μ p α < 1)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ :=
  Classical.choose
    (existsUnique_holderNNAlphaFractal_fixedPoint hσ hσ_holder hμ0 hμ1 hp α hα hn f)

/-- Endpoint interpolation property $f_n^\alpha \in \mathcal{H}^{0,\mu}_{f(p_0), f(p_N)}$. -/
theorem holderNNAlphaFractal_mem_endpointInterpSpace {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα : holderVarScaleSupBound μ p α < 1)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα hn f ∈
      holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
        (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
        (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩) :=
  (Classical.choose_spec
    (existsUnique_holderNNAlphaFractal_fixedPoint hσ hσ_holder hμ0 hμ1 hp α hα hn f)).1.choose

/-- Fixed-point equation $T(f_n^\alpha) = f_n^\alpha$ in `TauCeti.HolderSpace`. -/
theorem holderNNAlphaFractal_fixedPoint {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα : holderVarScaleSupBound μ p α < 1)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    holderVarRBOp hσ hσ_holder hμ0 hp α hn f
      (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα hn f)
      (holderNNAlphaFractal_mem_endpointInterpSpace hσ hσ_holder hμ0 hμ1 hp α hα hn f) =
    holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα hn f :=
  (Classical.choose_spec
    (existsUnique_holderNNAlphaFractal_fixedPoint hσ hσ_holder hμ0 hμ1 hp α hα hn f)).1.choose_spec

/-- Pointwise self-referential functional equation on each subinterval $[p_i, p_{i+1}]$:
$f_n^\alpha(x) = f(x) +
\alpha_i(\mathcal{L}_i^{-1}(x))(f_n^\alpha - S_{n,\sigma} f)(\mathcal{L}_i^{-1}(x))$. -/
theorem holderNNAlphaFractal_eq_of_mem {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα : holderVarScaleSupBound μ p α < 1)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    {i : Fin N} {x : Set.Icc (p 0) (p (Fin.last N))}
    (hx : x.1 ∈ Set.Icc (p i.castSucc) (p i.succ)) :
    holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα hn f x =
      f x + α i ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩ *
        (holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα hn f
            ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩ -
          nnInterpHolder (m := m) hσ_holder hμ0 (hp (Fin.lt_def.mpr (NeZero.pos N))) n f
            ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩) := by
  conv_lhs => rw [← holderNNAlphaFractal_fixedPoint hσ hσ_holder hμ0 hμ1 hp α hα hn f]
  exact holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f _ _ hx

/-- Unrestricted full-space uniqueness and existence for Theorem 4.1: over the entire
Hölder space $\mathcal{H}^{0,\mu}([p_0, p_N])$ (with no `holderEndpointInterpSpace` hypothesis),
there exists a unique $\varphi \in \mathcal{H}^{0,\mu}([p_0, p_N])$ satisfying the variable-scaling
Read–Bajraktarević functional equation on all subintervals $[p_i, p_{i+1}]$. Any such $\varphi$
automatically interpolates $f$ at $p_0$ and $p_N$ because $|\alpha_0(p_0)| < 1$ and
$|\alpha_{N-1}(p_N)| < 1$. -/
theorem existsUnique_holderNNAlphaFractal_functionalEq {m : ℝ} {σ : ℝ → ℝ} {Kσ μ : ℝ≥0}
    (hσ : InSigmoidalClass m σ) (hσ_holder : HolderWith Kσ μ σ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} (hp : StrictMono p)
    (α : Fin N → TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ)
    (hα : holderVarScaleSupBound μ p α < 1)
    {n : ℕ} (hn : 0 < n)
    (f : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ) :
    ∃! φ : TauCeti.HolderSpace μ (Set.Icc (p 0) (p (Fin.last N))) ℝ,
      ∀ (i : Fin N) (x : Set.Icc (p 0) (p (Fin.last N))),
        ∀ hx : x.1 ∈ Set.Icc (p i.castSucc) (p i.succ),
          φ x = f x + α i ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩ *
            (φ ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩ -
              nnInterpHolder (m := m) hσ_holder hμ0
                (hp (Fin.lt_def.mpr (NeZero.pos N))) n f
                ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩) := by
  have hab : p 0 < p (Fin.last N) := hp (Fin.lt_def.mpr (NeZero.pos N))
  refine ⟨holderNNAlphaFractal hσ hσ_holder hμ0 hμ1 hp α hα hn f,
    fun i x hx ↦ holderNNAlphaFractal_eq_of_mem hσ hσ_holder hμ0 hμ1 hp α hα hn f hx, ?_⟩
  intro φ hφ_eq
  have ha : p 0 ∈ Set.Icc (p 0) (p (Fin.last N)) := left_mem_Icc.mpr hab.le
  have hb : p (Fin.last N) ∈ Set.Icc (p 0) (p (Fin.last N)) := right_mem_Icc.mpr hab.le
  have hφ_left : φ ⟨p 0, ha⟩ = f ⟨p 0, ha⟩ := by
    let i0 : Fin N := ⟨0, NeZero.pos N⟩
    have hi0_cast : p i0.castSucc = p 0 := rfl
    have hmem0 : p 0 ∈ Set.Icc (p i0.castSucc) (p i0.succ) := by
      rw [hi0_cast]
      exact ⟨le_rfl, (hp i0.castSucc_lt_succ).le⟩
    have hinv0 : (⟨fifSubInvMap p i0 (p 0), fifSubInvMap_mem_Icc hp i0 hmem0⟩ :
        Set.Icc (p 0) (p (Fin.last N))) = ⟨p 0, ha⟩ := by
      ext
      simpa [hi0_cast] using fifSubInvMap_castSucc p i0
    have hnn0 : nnInterpHolder (m := m) hσ_holder hμ0 hab n f ⟨p 0, ha⟩ = f ⟨p 0, ha⟩ := by
      rw [nnInterpHolder_apply, nnInterpMap_left hσ (hσ_holder.continuous hμ0) hab hn]
      exact TauCeti.HolderSpace.toBoundedContinuousFunction_apply f ⟨p 0, ha⟩
    have heq := hφ_eq i0 ⟨p 0, ha⟩ hmem0
    rw [hinv0, hnn0] at heq
    have hα0_lt : |α i0 ⟨p 0, ha⟩| < 1 := by
      have h1 : |α i0 ⟨p 0, ha⟩| ≤ ‖(α i0).toBoundedContinuousFunction‖ := by
        rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
        exact (α i0).toBoundedContinuousFunction.norm_coe_le_norm _
      exact (h1.trans (norm_alpha_le_holderVarScaleSupBound μ hp α i0)).trans_lt hα
    have hne : 1 - α i0 ⟨p 0, ha⟩ ≠ 0 := by linarith [(abs_lt.mp hα0_lt).2]
    have hprod : (1 - α i0 ⟨p 0, ha⟩) * (φ ⟨p 0, ha⟩ - f ⟨p 0, ha⟩) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)
  have hφ_right : φ ⟨p (Fin.last N), hb⟩ = f ⟨p (Fin.last N), hb⟩ := by
    let iN : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
    have hiN_succ : iN.succ = Fin.last N := Fin.ext (Nat.sub_add_cancel (NeZero.pos N))
    have hmemN : p (Fin.last N) ∈ Set.Icc (p iN.castSucc) (p iN.succ) := by
      rw [hiN_succ]
      exact ⟨(hp iN.castSucc_lt_succ).le.trans_eq (congrArg p hiN_succ), le_rfl⟩
    have hinvN : (⟨fifSubInvMap p iN (p (Fin.last N)), fifSubInvMap_mem_Icc hp iN hmemN⟩ :
        Set.Icc (p 0) (p (Fin.last N))) = ⟨p (Fin.last N), hb⟩ := by
      refine Subtype.ext ?_
      have harg : p (Fin.last N) = fifSubMap p iN (p (Fin.last N)) :=
        (congrArg p hiN_succ).symm.trans (fifSubMap_last hp iN).symm
      calc
        fifSubInvMap p iN (p (Fin.last N)) =
            fifSubInvMap p iN (fifSubMap p iN (p (Fin.last N))) := congrArg _ harg
        _ = p (Fin.last N) := fifSubInvMap_fifSubMap hp iN (p (Fin.last N))
    have hnnN : nnInterpHolder (m := m) hσ_holder hμ0 hab n f ⟨p (Fin.last N), hb⟩ =
        f ⟨p (Fin.last N), hb⟩ := by
      rw [nnInterpHolder_apply, nnInterpMap_right hσ (hσ_holder.continuous hμ0) hab hn]
      exact TauCeti.HolderSpace.toBoundedContinuousFunction_apply f ⟨p (Fin.last N), hb⟩
    have heq := hφ_eq iN ⟨p (Fin.last N), hb⟩ hmemN
    rw [hinvN, hnnN] at heq
    have hαN_lt : |α iN ⟨p (Fin.last N), hb⟩| < 1 := by
      have h1 : |α iN ⟨p (Fin.last N), hb⟩| ≤ ‖(α iN).toBoundedContinuousFunction‖ := by
        rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
        exact (α iN).toBoundedContinuousFunction.norm_coe_le_norm _
      exact (h1.trans (norm_alpha_le_holderVarScaleSupBound μ hp α iN)).trans_lt hα
    have hne : 1 - α iN ⟨p (Fin.last N), hb⟩ ≠ 0 := by linarith [(abs_lt.mp hαN_lt).2]
    have hprod : (1 - α iN ⟨p (Fin.last N), hb⟩) *
        (φ ⟨p (Fin.last N), hb⟩ - f ⟨p (Fin.last N), hb⟩) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)
  have hφ_mem : φ ∈ holderEndpointInterpSpace μ (p 0) (p (Fin.last N))
      (f ⟨p 0, left_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩)
      (f ⟨p (Fin.last N), right_mem_Icc.mpr (hp.monotone (Fin.zero_le _))⟩) :=
    ⟨fun _ ↦ hφ_left, fun _ ↦ hφ_right⟩
  have hfix : holderVarRBOp hσ hσ_holder hμ0 hp α hn f φ hφ_mem = φ := by
    refine TauCeti.HolderSpace.ext fun x ↦ ?_
    have hxU : x.1 ∈ ⋃ i : Fin N, Set.Icc (p i.castSucc) (p i.succ) := by
      rw [iUnion_Icc_eq_Icc hp.monotone]
      exact x.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    rw [holderVarRBOp_apply_of_mem hσ hσ_holder hμ0 hp α hn f φ hφ_mem hi]
    exact (hφ_eq i x hi).symm
  have hu := existsUnique_holderNNAlphaFractal_fixedPoint hσ hσ_holder hμ0 hμ1 hp α hα hn f
  have h1 : φ = Classical.choose hu := hu.unique ⟨hφ_mem, hfix⟩ (Classical.choose_spec hu).1
  exact h1

private lemma holderWith_rampSigmoidal_one_iter : HolderWith 2 1 (rampSigmoidal 1) := by
  let half : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hlin : LipschitzWith half (fun x : ℝ ↦ (x + 1) / (2 * (1 : ℝ))) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      change |(x + 1) / (2 * 1) - (y + 1) / (2 * 1)| ≤ (1 / 2 : ℝ) * |x - y|
      rw [show (x + 1) / (2 * 1) - (y + 1) / (2 * 1) = (x - y) / 2 by ring,
        abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
      linarith [abs_nonneg (x - y)]
  have hmin : LipschitzWith (1 * half) (fun x : ℝ ↦ min 1 ((x + 1) / (2 * (1 : ℝ)))) :=
    (LipschitzWith.id.const_min 1).comp hlin
  have hmax : LipschitzWith (1 * (1 * half)) (rampSigmoidal 1) :=
    (LipschitzWith.id.const_max 0).comp hmin
  exact (hmax.weaken (by
    rw [← NNReal.coe_le_coe]
    change (1 : ℝ) * (1 * (1 / 2)) ≤ 2
    norm_num)).holderWith

/-- Counterexample showing why the Read–Bajraktarević operator $T$ in Theorem 4.1
(`AA_AK_MI_Fractal_2026.tex`, lines 533–539) cannot be defined as a map on the unrestricted space
$\mathcal{H}^{0,\mu}([a, b])$: for $\mu = 1$ on $[0, 1]$ with $N = 2$ ($p = (0, 1/2, 1)$),
$f = 0$, $\alpha_0 \equiv 1/4$, $\alpha_1 \equiv 0$ ($M = 1/2 < 1$), and
$\phi \equiv 1 \in \mathcal{H}^{0,1}([0, 1])$ (outside $\mathcal{H}^{0,1}_{0,0}([0, 1])$),
no function $g : [0, 1] \to \mathbb{R}$ satisfies the piecewise Read–Bajraktarević branch formula
on both subintervals because the two branches disagree at the interior node $p_1 = 1/2$
($1/4 \ne 0$). -/
theorem counterexample_theorem4_1_unrestricted_rbOp_discontinuous :
    ∃ (p : Fin 3 → ℝ)
      (α : Fin 2 → TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 2))) ℝ)
      (f φ : TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 2))) ℝ)
      (hp : StrictMono p) (hσ_holder : HolderWith 2 1 (rampSigmoidal 1)),
      p 0 = 0 ∧ p 1 = 1 / 2 ∧ p (Fin.last 2) = 1 ∧
      holderVarScaleSupBound 1 p α = 1 / 2 ∧
      ¬ ∃ g : Set.Icc (p 0) (p (Fin.last 2)) → ℝ,
        ∀ (i : Fin 2) (x : Set.Icc (p 0) (p (Fin.last 2))),
          ∀ hx : x.1 ∈ Set.Icc (p i.castSucc) (p i.succ),
            g x = f x + α i ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩ *
              (φ ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩ -
                nnInterpHolder (m := 1) hσ_holder zero_lt_one
                  (hp (Fin.lt_def.mpr (by norm_num))) 1 f
                  ⟨fifSubInvMap p i x.1, fifSubInvMap_mem_Icc hp i hx⟩) := by
  let p : Fin 3 → ℝ := fun i ↦ (i : ℝ) / 2
  have hp : StrictMono p := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [p]
  have hσ_holder : HolderWith 2 1 (rampSigmoidal 1) := holderWith_rampSigmoidal_one_iter
  have hconst_lip : ∀ c : ℝ,
      HolderOnWith 0 1 (fun _ : ℝ ↦ c) (Set.Icc (p 0) (p (Fin.last 2))) :=
    fun c ↦ (LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by simp).holderOnWith
  let α : Fin 2 → TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 2))) ℝ :=
    fun i ↦ if i = 0 then holderSpaceOfHolderOnWith zero_lt_one (hconst_lip (1 / 4)) else 0
  let f : TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 2))) ℝ := 0
  let φ : TauCeti.HolderSpace 1 (Set.Icc (p 0) (p (Fin.last 2))) ℝ :=
    holderSpaceOfHolderOnWith zero_lt_one (hconst_lip 1)
  have ha_eq : ∀ i : Fin 2, fifScaleCoeff p i = 1 / 2 := fun i ↦ by
    fin_cases i <;> norm_num [fifScaleCoeff_apply, p]
  have hα0_norm : ‖(α 0).toBoundedContinuousFunction‖ = 1 / 4 := by
    refine le_antisymm ?_ ?_
    · rw [BoundedContinuousFunction.norm_le (by norm_num)]
      intro x
      rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs]
      simp only [α, ↓reduceIte, holderSpaceOfHolderOnWith_apply]
      norm_num
    · have h0 : (0 : ℝ) ∈ Set.Icc (p 0) (p (Fin.last 2)) := ⟨by norm_num [p], by norm_num [p]⟩
      have hval : (α 0) ⟨0, h0⟩ = 1 / 4 := by
        simp only [α, ↓reduceIte, holderSpaceOfHolderOnWith_apply]
      calc
        (1 / 4 : ℝ) = |(α 0) ⟨0, h0⟩| := by rw [hval]; norm_num
        _ ≤ ‖(α 0).toBoundedContinuousFunction‖ := by
          rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
          exact (α 0).toBoundedContinuousFunction.norm_coe_le_norm _
  have hα1_norm : ‖(α 1).toBoundedContinuousFunction‖ = 0 := by
    dsimp only [α]; simp
  have hM : holderVarScaleSupBound 1 p α = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [holderVarScaleSupBound_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [ha_eq i, NNReal.coe_one, Real.rpow_one]
      fin_cases i
      · change ‖(α 0).toBoundedContinuousFunction‖ / (1 / 2) ≤ 1 / 2
        rw [hα0_norm]; norm_num
      · change ‖(α 1).toBoundedContinuousFunction‖ / (1 / 2) ≤ 1 / 2
        rw [hα1_norm]; norm_num
    · calc
        (1 / 2 : ℝ) =
            ‖(α 0).toBoundedContinuousFunction‖ /
              (fifScaleCoeff p 0) ^ ((1 : ℝ≥0) : ℝ) := by
          rw [ha_eq 0, hα0_norm, NNReal.coe_one, Real.rpow_one]; norm_num
        _ ≤ holderVarScaleSupBound 1 p α := by
          rw [holderVarScaleSupBound_def]
          exact Finset.le_sup' (fun i : Fin 2 ↦
            ‖(α i).toBoundedContinuousFunction‖ / (fifScaleCoeff p i) ^ ((1 : ℝ≥0) : ℝ))
            (Finset.mem_univ 0)
  refine ⟨p, α, f, φ, hp, hσ_holder, by norm_num [p], by norm_num [p], by norm_num [p], hM, ?_⟩
  rintro ⟨g, hg⟩
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (p 0) (p (Fin.last 2)) :=
    ⟨by norm_num [p], by norm_num [p]⟩
  have hsub0 : (1 / 2 : ℝ) ∈ Set.Icc (p (0 : Fin 2).castSucc) (p (0 : Fin 2).succ) :=
    ⟨by norm_num [p], by norm_num [p]⟩
  have hsub1 : (1 / 2 : ℝ) ∈ Set.Icc (p (1 : Fin 2).castSucc) (p (1 : Fin 2).succ) :=
    ⟨by norm_num [p], by norm_num [p]⟩
  have hg0 := hg 0 ⟨1 / 2, hmid⟩ hsub0
  have hg1 := hg 1 ⟨1 / 2, hmid⟩ hsub1
  have hsn0 : ∀ u : Set.Icc (p 0) (p (Fin.last 2)),
      nnInterpHolder (m := 1) hσ_holder zero_lt_one (hp (Fin.lt_def.mpr (by norm_num))) 1 f u =
        0 := fun u ↦ by
    rw [nnInterpHolder_apply, nnInterpMap_apply, nnInterpEval_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp [f]; simp
  rw [hsn0] at hg0 hg1
  have hα0_val : α 0 ⟨fifSubInvMap p 0 (1 / 2), fifSubInvMap_mem_Icc hp 0 hsub0⟩ = 1 / 4 := by
    simp only [α, ↓reduceIte, holderSpaceOfHolderOnWith_apply]
  have hα1_val : α 1 ⟨fifSubInvMap p 1 (1 / 2), fifSubInvMap_mem_Icc hp 1 hsub1⟩ = 0 := by
    dsimp only [α]; simp
  have hφ_val : φ ⟨fifSubInvMap p 0 (1 / 2), fifSubInvMap_mem_Icc hp 0 hsub0⟩ = 1 := by
    dsimp only [φ]; rw [holderSpaceOfHolderOnWith_apply]
  have hf_val : f ⟨1 / 2, hmid⟩ = 0 := rfl
  rw [hα0_val, hφ_val, hf_val] at hg0
  rw [hα1_val, hf_val] at hg1
  linarith

end HolderVarRBOpIter

end Papers.arxiv_2505_06229
