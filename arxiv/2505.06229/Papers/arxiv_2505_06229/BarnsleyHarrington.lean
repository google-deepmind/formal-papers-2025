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

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Smoothness
public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import Papers.arxiv_2505_06229.FractalInterpolation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Barnsley–Harrington Smoothness Theorem for Fractal Interpolation Functions

Recalls and specializes Theorem 6.1 (lines 706–721) of Bhat, Khan, and
Mursaleen (`arXiv:2505.06229v2`, Section 6) from the canonical `PaperLib` formalization in
`PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Smoothness`
(`Dynamics.fifDerivScale`, `Dynamics.fifDerivVertical`, `Dynamics.IsFIFSmoothScale`,
`Dynamics.fifDerivNode`, `Dynamics.IsFIFSmoothJoined`, `Dynamics.contDiffOn_univariateFIF`, and
`Dynamics.iteratedDerivWithin_univariateFIF_eq`), along with corollaries for `alphaFractalFun` and a
non-degenerate $N = 3$, $r = 1$ witness.

## Main declarations

- `Papers.arxiv_2505_06229.isRBVerticallyContractive_of_isFIFSmoothScale`,
  `Papers.arxiv_2505_06229.barnsleyHarrington_contDiffOn`,
  `Papers.arxiv_2505_06229.barnsleyHarrington_iteratedDerivWithin_eq`,
  `Papers.arxiv_2505_06229.barnsleyHarrington_iteratedDerivWithin_node`,
  `Papers.arxiv_2505_06229.barnsleyHarrington_iteratedDerivWithin_fifSubMap_eq`.
- `Papers.arxiv_2505_06229.contDiffOn_alphaFractalVertical`,
  `Papers.arxiv_2505_06229.alphaFractalFun_contDiffOn`,
  `Papers.arxiv_2505_06229.alphaFractalFun_iteratedDerivWithin_eq`.
- `Papers.arxiv_2505_06229.exists_nondegenerate_barnsleyHarrington_witness`.

## Source correspondence

- `AA_AK_MI_Fractal_2026.tex` (`arXiv:2505.06229v2`, Section 6):
  - Derivative IFS scaling $\alpha_i / a_i^k$, vertical perturbation $q_i^{(k)} / a_i^k$, endpoint
    derivatives, nodal data, and interior join condition: canonical carriers
    `Dynamics.fifDerivScale`, `Dynamics.fifDerivVertical`, `Dynamics.IsFIFSmoothScale`,
    `Dynamics.fifDerivNodeLeft`, `Dynamics.fifDerivNodeRight`, `Dynamics.fifDerivNode`,
    `Dynamics.IsFIFSmoothJoined` in
    `PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Smoothness`.
  - Theorem 6.1 (lines 706–721):
    `Papers.arxiv_2505_06229.barnsleyHarrington_contDiffOn`,
    `Papers.arxiv_2505_06229.barnsleyHarrington_iteratedDerivWithin_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_06229

section BarnsleyHarringtonTheorem

open Dynamics Set

/-- Order-$r$ Barnsley–Harrington scaling `Dynamics.IsFIFSmoothScale r p α` implies vertical
contractivity `IsRBVerticallyContractive α`. -/
lemma isRBVerticallyContractive_of_isFIFSmoothScale {N r : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} (hp : StrictMono p) (hα : IsFIFSmoothScale r p α) :
    IsRBVerticallyContractive α := by
  simpa using isRBVerticallyContractive_fifDerivScale hp hα (Nat.zero_le r)

private lemma univariateFIF_fifDerivZero_eqOn {N : ℕ} [NeZero N] {p y : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} {q : Fin N → ℝ → ℝ} {r : ℕ} (hp : StrictMono p)
    (hα : IsFIFSmoothScale r p α)
    (hq : ∀ i : Fin N, ContDiffOn ℝ r (q i) (Icc (p 0) (p (Fin.last N))))
    (hjoin : IsFIFSmoothJoined r p y α q) :
    EqOn
      (univariateFIF hp (isRBVerticallyContractive_fifDerivScale hp hα (Nat.zero_le r))
        (continuousOn_fifDerivVertical hp hq (Nat.zero_le r))
        (isFIFEndpointJoined_fifDeriv hp hα hjoin (Nat.zero_le r)))
      (univariateFIF hp (isRBVerticallyContractive_of_isFIFSmoothScale hp hα)
        (fun i ↦ (hq i).continuousOn) hjoin.1)
      (Icc (p 0) (p (Fin.last N))) := by
  refine eqOn_univariateFIF_of_functional_eq hp _ _ _ (continuousOn_univariateFIF _ _ _ _)
    fun i t ht ↦ ?_
  rw [univariateFIF_fifSubMap_eq hp _ _ _ i ht, fifDerivScale_apply, fifDerivVertical_zero]
  simp

/-- **Barnsley–Harrington Theorem** (Theorem 6.1, $C^r$-regularity): under the
canonical scaling bound `Dynamics.IsFIFSmoothScale r p α`, $C^r$-regularity of each $q_i$, and the
derivative join-up condition `Dynamics.IsFIFSmoothJoined r p y α q`, the univariate fractal
interpolation function lies in $C^r[p_0,
  p_N]$. Recalled from `Dynamics.contDiffOn_univariateFIF`. -/
theorem barnsleyHarrington_contDiffOn {N : ℕ} [NeZero N] {p y : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    {q : Fin N → ℝ → ℝ} {r : ℕ} (hp : StrictMono p) (hα : IsFIFSmoothScale r p α)
    (hq : ∀ i : Fin N, ContDiffOn ℝ r (q i) (Icc (p 0) (p (Fin.last N))))
    (hjoin : IsFIFSmoothJoined r p y α q) :
    ContDiffOn ℝ r
      (univariateFIF hp (isRBVerticallyContractive_of_isFIFSmoothScale hp hα)
        (fun i ↦ (hq i).continuousOn) hjoin.1)
      (Icc (p 0) (p (Fin.last N))) :=
  (contDiffOn_univariateFIF hp hα hq hjoin).congr
    (fun _ hx ↦ (univariateFIF_fifDerivZero_eqOn hp hα hq hjoin hx).symm)

/-- **Barnsley–Harrington Theorem** (derivative IFS characterization): for every $0 \le k \le r$,
the $k$-th iterated derivative of `univariateFIF` within $[p_0, p_N]$ agrees on $[p_0, p_N]$
with the fractal interpolation function generated by `(fifDerivNode p y α q k, fifDerivScale p α k,
fifDerivVertical p q k)`. Recalled from `Dynamics.iteratedDerivWithin_univariateFIF_eq`. -/
theorem barnsleyHarrington_iteratedDerivWithin_eq {N : ℕ} [NeZero N] {p y : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} {q : Fin N → ℝ → ℝ} {r : ℕ} (hp : StrictMono p)
    (hα : IsFIFSmoothScale r p α)
    (hq : ∀ i : Fin N, ContDiffOn ℝ r (q i) (Icc (p 0) (p (Fin.last N))))
    (hjoin : IsFIFSmoothJoined r p y α q) {k : ℕ} (hk : k ≤ r) :
    Set.EqOn
      (iteratedDerivWithin k
        (univariateFIF hp (isRBVerticallyContractive_of_isFIFSmoothScale hp hα)
          (fun i ↦ (hq i).continuousOn) hjoin.1)
        (Icc (p 0) (p (Fin.last N))))
      (univariateFIF hp (isRBVerticallyContractive_fifDerivScale hp hα hk)
        (continuousOn_fifDerivVertical hp hq hk)
        (isFIFEndpointJoined_fifDeriv hp hα hjoin hk))
      (Icc (p 0) (p (Fin.last N))) := by
  intro x hx
  have hcongr := iteratedDerivWithin_congr (n := k)
    (fun z hz ↦ (univariateFIF_fifDerivZero_eqOn hp hα hq hjoin hz).symm) hx
  exact hcongr.trans (iteratedDerivWithin_univariateFIF_eq hp hα hq hjoin hk hx)

/-- Node values of the $k$-th derivative within $[p_0, p_N]$ of a Barnsley–Harrington FIF
match `Dynamics.fifDerivNode p y α q k`. -/
theorem barnsleyHarrington_iteratedDerivWithin_node {N : ℕ} [NeZero N] {p y : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} {q : Fin N → ℝ → ℝ} {r : ℕ} (hp : StrictMono p)
    (hα : IsFIFSmoothScale r p α)
    (hq : ∀ i : Fin N, ContDiffOn ℝ r (q i) (Icc (p 0) (p (Fin.last N))))
    (hjoin : IsFIFSmoothJoined r p y α q) {k : ℕ} (hk : k ≤ r) (m : Fin (N + 1)) :
    iteratedDerivWithin k
      (univariateFIF hp (isRBVerticallyContractive_of_isFIFSmoothScale hp hα)
        (fun i ↦ (hq i).continuousOn) hjoin.1)
      (Icc (p 0) (p (Fin.last N))) (p m) = fifDerivNode p y α q k m := by
  have hm : p m ∈ Icc (p 0) (p (Fin.last N)) :=
    ⟨hp.monotone (Fin.zero_le m), hp.monotone (Fin.le_last m)⟩
  rw [barnsleyHarrington_iteratedDerivWithin_eq hp hα hq hjoin hk hm, univariateFIF_node]

/-- Self-referential functional equation on $[p_0, p_N]$ for the $k$-th derivative within
$[p_0, p_N]$ of a Barnsley–Harrington FIF. -/
theorem barnsleyHarrington_iteratedDerivWithin_fifSubMap_eq {N : ℕ} [NeZero N]
    {p y : Fin (N + 1) → ℝ} {α : Fin N → ℝ} {q : Fin N → ℝ → ℝ} {r : ℕ} (hp : StrictMono p)
    (hα : IsFIFSmoothScale r p α)
    (hq : ∀ i : Fin N, ContDiffOn ℝ r (q i) (Icc (p 0) (p (Fin.last N))))
    (hjoin : IsFIFSmoothJoined r p y α q) {k : ℕ} (hk : k ≤ r) (i : Fin N)
    {t : ℝ} (ht : t ∈ Icc (p 0) (p (Fin.last N))) :
    iteratedDerivWithin k
      (univariateFIF hp (isRBVerticallyContractive_of_isFIFSmoothScale hp hα)
        (fun i ↦ (hq i).continuousOn) hjoin.1)
      (Icc (p 0) (p (Fin.last N))) (fifSubMap p i t) =
      fifDerivScale p α k i *
          iteratedDerivWithin k
            (univariateFIF hp (isRBVerticallyContractive_of_isFIFSmoothScale hp hα)
              (fun i ↦ (hq i).continuousOn) hjoin.1)
            (Icc (p 0) (p (Fin.last N))) t +
        fifDerivVertical p q k i t := by
  have him : fifSubMap p i t ∈ Icc (p 0) (p (Fin.last N)) :=
    Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _))
      ((image_fifSubMap_Icc hp i) ▸ Set.mem_image_of_mem _ ht)
  rw [barnsleyHarrington_iteratedDerivWithin_eq hp hα hq hjoin hk him,
    barnsleyHarrington_iteratedDerivWithin_eq hp hα hq hjoin hk ht,
    univariateFIF_fifSubMap_eq hp _ _ _ i ht]

/-- $C^r$-regularity of the $\alpha$-fractal vertical perturbation
$t \mapsto f(S_i(t)) - \alpha_i s(t)$ on $[p_0, p_N]$. -/
lemma contDiffOn_alphaFractalVertical {N : ℕ} {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    {s f : ℝ → ℝ} {r : ℕ} (hp : StrictMono p)
    (hs : ContDiffOn ℝ r s (Icc (p 0) (p (Fin.last N))))
    (hf : ContDiffOn ℝ r f (Icc (p 0) (p (Fin.last N)))) (i : Fin N) :
    ContDiffOn ℝ r (fun t ↦ f (fifSubMap p i t) - α i * s t) (Icc (p 0) (p (Fin.last N))) := by
  have hmaps : MapsTo (fifSubMap p i) (Icc (p 0) (p (Fin.last N)))
      (Icc (p 0) (p (Fin.last N))) := fun t ht ↦
    Icc_subset_Icc (hp.monotone (Fin.zero_le _)) (hp.monotone (Fin.le_last _))
      ((image_fifSubMap_Icc hp i) ▸ Set.mem_image_of_mem _ ht)
  have hS : ContDiffOn ℝ r (fifSubMap p i) (Icc (p 0) (p (Fin.last N))) := by
    rw [fifSubMap_def]; exact (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  exact (hf.comp hS hmaps).sub (contDiffOn_const.mul hs)

/-- Smoothness preservation for `alphaFractalFun` under the Barnsley–Harrington scaling and
derivative join-up hypotheses. -/
theorem alphaFractalFun_contDiffOn {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    {s f : ℝ → ℝ} {r : ℕ} (hp : StrictMono p) (hα : IsFIFSmoothScale r p α)
    (hs : ContDiffOn ℝ r s (Icc (p 0) (p (Fin.last N))))
    (hf : ContDiffOn ℝ r f (Icc (p 0) (p (Fin.last N))))
    (hs0 : s (p 0) = f (p 0)) (hsN : s (p (Fin.last N)) = f (p (Fin.last N)))
    (hjoin : IsFIFSmoothJoined r p (fun m ↦ f (p m)) α (fun i t ↦ f (fifSubMap p i t) -
      α i * s t)) :
    ContDiffOn ℝ r
      (alphaFractalFun hp (isRBVerticallyContractive_of_isFIFSmoothScale hp hα)
        hs.continuousOn hf.continuousOn hs0 hsN)
      (Icc (p 0) (p (Fin.last N))) := by
  rw [alphaFractalFun_def]
  exact barnsleyHarrington_contDiffOn hp hα (contDiffOn_alphaFractalVertical hp hs hf) hjoin

/-- Derivative FIF characterization for `alphaFractalFun` under the Barnsley–Harrington
scaling and derivative join-up hypotheses. -/
theorem alphaFractalFun_iteratedDerivWithin_eq {N : ℕ} [NeZero N] {p : Fin (N + 1) → ℝ}
    {α : Fin N → ℝ} {s f : ℝ → ℝ} {r : ℕ} (hp : StrictMono p) (hα : IsFIFSmoothScale r p α)
    (hs : ContDiffOn ℝ r s (Icc (p 0) (p (Fin.last N))))
    (hf : ContDiffOn ℝ r f (Icc (p 0) (p (Fin.last N))))
    (hs0 : s (p 0) = f (p 0)) (hsN : s (p (Fin.last N)) = f (p (Fin.last N)))
    (hjoin : IsFIFSmoothJoined r p (fun m ↦ f (p m)) α (fun i t ↦ f (fifSubMap p i t) - α i * s t))
    {k : ℕ} (hk : k ≤ r) :
    Set.EqOn
      (iteratedDerivWithin k
        (alphaFractalFun hp (isRBVerticallyContractive_of_isFIFSmoothScale hp hα)
          hs.continuousOn hf.continuousOn hs0 hsN)
        (Icc (p 0) (p (Fin.last N))))
      (univariateFIF hp (isRBVerticallyContractive_fifDerivScale hp hα hk)
        (continuousOn_fifDerivVertical hp (contDiffOn_alphaFractalVertical hp hs hf) hk)
        (isFIFEndpointJoined_fifDeriv hp hα hjoin hk))
      (Icc (p 0) (p (Fin.last N))) := by
  rw [alphaFractalFun_def]
  exact barnsleyHarrington_iteratedDerivWithin_eq hp hα
    (contDiffOn_alphaFractalVertical hp hs hf) hjoin hk

end BarnsleyHarringtonTheorem

section BarnsleyHarringtonWitness

open Dynamics Set

private def bhWitnessNodes : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3

private lemma strictMono_bhWitnessNodes : StrictMono bhWitnessNodes := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [bhWitnessNodes]; norm_num

private def bhWitnessValues : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 0

private noncomputable def bhWitnessScales : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 / 6
  | ⟨1, _⟩ => -(1 / 6)
  | ⟨2, _⟩ => 1 / 6

private noncomputable def bhWitnessPerturb : Fin 3 → ℝ → ℝ
  | ⟨0, _⟩, t => t ^ 2
  | ⟨1, _⟩, t => -(2 : ℝ) * t ^ 2 + 6 * t + 9
  | ⟨2, _⟩, t => (3 - t) ^ 2

private lemma iteratedDerivWithin_one_eq_of_hasDerivAt {a b x d : ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) {φ : ℝ → ℝ} (hd : HasDerivAt φ d x) :
    iteratedDerivWithin 1 φ (Icc a b) x = d := by
  rw [iteratedDerivWithin_one]
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Non-degenerate $N = 3$, $r = 1$ Barnsley–Harrington witness on $[0, 3]$ with
$\alpha = (1/6, -1/6, 1/6)$ and quadratic perturbations $q_0(t) = t^2$,
$q_1(t) = -2 t^2 + 6 t + 9$, and $q_2(t) = (3 - t)^2$, verifying $C^1[0, 3]$ regularity and exact
derivative value $f'(1) = 18$. -/
theorem exists_nondegenerate_barnsleyHarrington_witness :
    ∃ (p y : Fin 4 → ℝ) (α : Fin 3 → ℝ) (q : Fin 3 → ℝ → ℝ)
      (hp : StrictMono p) (hα : IsFIFSmoothScale 1 p α)
      (hq : ∀ i : Fin 3, ContDiffOn ℝ 1 (q i) (Icc (p 0) (p (Fin.last 3))))
      (hjoin : IsFIFSmoothJoined 1 p y α q),
      α 0 ≠ 0 ∧ α 1 ≠ 0 ∧ α 2 ≠ 0 ∧
      ContDiffOn ℝ 1
        (univariateFIF hp (isRBVerticallyContractive_of_isFIFSmoothScale hp hα)
          (fun i ↦ (hq i).continuousOn) hjoin.1)
        (Icc (p 0) (p (Fin.last 3))) ∧
      iteratedDerivWithin 1
        (univariateFIF hp (isRBVerticallyContractive_of_isFIFSmoothScale hp hα)
          (fun i ↦ (hq i).continuousOn) hjoin.1)
        (Icc (p 0) (p (Fin.last 3))) (p 1) = 18 := by
  have hp := strictMono_bhWitnessNodes
  have hI_eq : Icc (bhWitnessNodes 0) (bhWitnessNodes (Fin.last 3)) = Icc (0 : ℝ) 3 := by
    simp [bhWitnessNodes, Fin.last]
  have hscale0 : fifScaleCoeff bhWitnessNodes 0 = 1 / 3 := by
    norm_num [fifScaleCoeff_apply, bhWitnessNodes, Fin.last]
  have hscale1 : fifScaleCoeff bhWitnessNodes 1 = 1 / 3 := by
    norm_num [fifScaleCoeff_apply, bhWitnessNodes, Fin.last]
  have hscale2 : fifScaleCoeff bhWitnessNodes 2 = 1 / 3 := by
    norm_num [fifScaleCoeff_apply, bhWitnessNodes, Fin.last]
  have hα : IsFIFSmoothScale 1 bhWitnessNodes bhWitnessScales := by
    intro i
    fin_cases i <;> norm_num [fifScaleCoeff_apply, bhWitnessNodes, bhWitnessScales, Fin.last]
  have hq : ∀ i : Fin 3, ContDiffOn ℝ 1 (bhWitnessPerturb i)
      (Icc (bhWitnessNodes 0) (bhWitnessNodes (Fin.last 3))) := by
    intro i; fin_cases i
    · exact contDiffOn_id.pow 2
    · exact ((contDiffOn_const.mul (contDiffOn_id.pow 2)).add
        (contDiffOn_const.mul contDiffOn_id)).add contDiffOn_const
    · exact (contDiffOn_const.sub contDiffOn_id).pow 2
  have hjoin0 : IsFIFEndpointJoined bhWitnessNodes bhWitnessValues bhWitnessScales
      bhWitnessPerturb := by
    rw [isFIFEndpointJoined_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
      norm_num [bhWitnessNodes, bhWitnessValues, bhWitnessScales, bhWitnessPerturb, Fin.last]
  have hd0 : ∀ x : ℝ, HasDerivAt (bhWitnessPerturb 0) (2 * x) x := fun x ↦
    ((hasDerivAt_id x).pow 2).congr_deriv (by simp)
  have hd1 : ∀ x : ℝ, HasDerivAt (bhWitnessPerturb 1) (-4 * x + 6) x := fun x ↦
    (((HasDerivAt.const_mul (-(2 : ℝ)) ((hasDerivAt_id x).pow 2)).add
      (HasDerivAt.const_mul (6 : ℝ) (hasDerivAt_id x))).add_const (9 : ℝ)).congr_deriv
      (by simp; ring)
  have hd2 : ∀ x : ℝ, HasDerivAt (bhWitnessPerturb 2) (-2 * (3 - x)) x := fun x ↦
    ((HasDerivAt.sub (hasDerivAt_const x (3 : ℝ)) (hasDerivAt_id x)).pow 2).congr_deriv (by simp)
  have hab : (0 : ℝ) < 3 := by norm_num
  have h0_mem : (0 : ℝ) ∈ Icc 0 3 := by norm_num
  have h3_mem : (3 : ℝ) ∈ Icc 0 3 := by norm_num
  have hdq0_0 : iteratedDerivWithin 1 (bhWitnessPerturb 0) (Icc 0 3) 0 = 0 := by
    rw [iteratedDerivWithin_one_eq_of_hasDerivAt hab h0_mem (hd0 0)]; norm_num
  have hdq0_3 : iteratedDerivWithin 1 (bhWitnessPerturb 0) (Icc 0 3) 3 = 6 := by
    rw [iteratedDerivWithin_one_eq_of_hasDerivAt hab h3_mem (hd0 3)]; norm_num
  have hdq1_0 : iteratedDerivWithin 1 (bhWitnessPerturb 1) (Icc 0 3) 0 = 6 := by
    rw [iteratedDerivWithin_one_eq_of_hasDerivAt hab h0_mem (hd1 0)]; norm_num
  have hdq1_3 : iteratedDerivWithin 1 (bhWitnessPerturb 1) (Icc 0 3) 3 = -6 := by
    rw [iteratedDerivWithin_one_eq_of_hasDerivAt hab h3_mem (hd1 3)]; norm_num
  have hdq2_0 : iteratedDerivWithin 1 (bhWitnessPerturb 2) (Icc 0 3) 0 = -6 := by
    rw [iteratedDerivWithin_one_eq_of_hasDerivAt hab h0_mem (hd2 0)]; norm_num
  have hdq2_3 : iteratedDerivWithin 1 (bhWitnessPerturb 2) (Icc 0 3) 3 = 0 := by
    rw [iteratedDerivWithin_one_eq_of_hasDerivAt hab h3_mem (hd2 3)]; norm_num
  have hjoin : IsFIFSmoothJoined 1 bhWitnessNodes bhWitnessValues bhWitnessScales
      bhWitnessPerturb := by
    refine ⟨hjoin0, fun m hm1 hm2 r ↦ ?_⟩
    rcases (by omega : m = 1) with rfl
    have hp0 : bhWitnessNodes 0 = 0 := rfl
    have hp3 : bhWitnessNodes (Fin.last 3) = 3 := rfl
    simp only [fifDerivScale_apply, fifDerivVertical_apply, fifDerivNodeLeft_def,
      fifDerivNodeRight_def, hp0, hp3]
    fin_cases r <;> dsimp only
    · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
        show (⟨0 + 1, by omega⟩ : Fin 3) = 1 from rfl,
        show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl,
        hdq0_0, hdq0_3, hdq1_0, hdq2_3, hscale0, hscale1, hscale2]
      norm_num [bhWitnessScales]
    · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
        show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
        show (⟨1 + 1, by omega⟩ : Fin 3) = 2 from rfl,
        hdq0_0, hdq1_3, hdq2_0, hdq2_3, hscale0, hscale1, hscale2]
      norm_num [bhWitnessScales]
  refine ⟨bhWitnessNodes, bhWitnessValues, bhWitnessScales, bhWitnessPerturb, hp, hα, hq, hjoin,
    by norm_num [bhWitnessScales], by norm_num [bhWitnessScales], by norm_num [bhWitnessScales],
    barnsleyHarrington_contDiffOn hp hα hq hjoin, ?_⟩
  rw [barnsleyHarrington_iteratedDerivWithin_node hp hα hq hjoin le_rfl 1]
  have hcast : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  rw [hcast, fifDerivNode_succ_succ, fifDerivScale_apply, fifDerivVertical_apply,
    fifDerivNodeRight_def, hI_eq]
  simp only [show bhWitnessNodes (Fin.last 3) = 3 from rfl,
    show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, hdq0_3, hdq2_3, hscale0, hscale2]
  norm_num [bhWitnessScales]

end BarnsleyHarringtonWitness

end Papers.arxiv_2505_06229
