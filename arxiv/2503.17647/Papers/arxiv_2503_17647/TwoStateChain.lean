module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Pollett, "A note on the state
   occupancy distribution for Markov chains", arXiv:2503.17647,
   https://arxiv.org/abs/2503.17647v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17647.GeneralSetup
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# State Occupancy Distribution for the Two-State Markov Chain

Formalization under standard Lean axioms of Section 2 ("The two-state chain") of Phil Pollett,
"A note on the state occupancy distribution for Markov chains" (`arXiv:2503.17647`).

On the two-state space $S = \{0, 1\}$ (modeled as `Fin 2`) with transition matrix
$$P = \begin{pmatrix} 1 - p & p \\ q & 1 - q \end{pmatrix}, \qquad p, q \in (0, 1),$$
and target state $U = \{0\}$, we specialize the operator and generating-function machinery from
`GeneralSetup`, compute the explicit $2 \times 2$ restricted matrices $A$ and $B$, the resolvent
$(I - t B)^{-1}$ and step operator $(I - t B)^{-1} A$, and the generating functions $G_i(t, 0)$
and $G_i(t, k)$ for $|t| < 1$. Inverting these generating functions via the negative binomial
series, a binomial polynomial identity for $(1 - r t)(1 - p - r t)^{k-1}$ ($r = 1 - p - q$),
Cauchy power-series convolution, and state-relabeling symmetry yields the closed-form occupancy
probability distributions for both initial states $i \in \{0, 1\}$ in both the independent case
($p + q = 1$) and the general case.

## Main declarations

* `Papers.arxiv_2503_17647.twoStateMatrix`, `Papers.arxiv_2503_17647.twoStateKernel`,
  `Papers.arxiv_2503_17647.isStochasticMatrix_twoStateMatrix`,
  `Papers.arxiv_2503_17647.isMarkovKernel_twoStateKernel`: two-state transition matrix $P$ and
  associated Markov kernel on `Fin 2`.
* `Papers.arxiv_2503_17647.twoStateVisitMatrix`, `Papers.arxiv_2503_17647.twoStateAvoidMatrix`,
  `Papers.arxiv_2503_17647.twoStateAvoidResolventMatrix`,
  `Papers.arxiv_2503_17647.twoStateStepGenMatrix`: explicit $2 \times 2$ matrices for $A$, $B$,
  $(I - t B)^{-1}$, and $(I - t B)^{-1} A$, with coordinatewise agreement theorems for
  `visitOpCLM`, `avoidOpCLM`, `Ring.inverse (1 - t • avoidOpCLM ...)`, `subOpUU`, `subOpUUc`,
  `subOpUcU`, `subOpUcUc`, `schurOpV`, and `schurOpW`.
* `Papers.arxiv_2503_17647.twoState_occupancyGenFun_zero_zero`,
  `Papers.arxiv_2503_17647.twoState_occupancyGenFun_one_zero`,
  `Papers.arxiv_2503_17647.twoState_occupancyGenFun_zero_pos`,
  `Papers.arxiv_2503_17647.twoState_occupancyGenFun_zero_pos_pow`,
  `Papers.arxiv_2503_17647.twoState_occupancyGenFun_one_pos`,
  `Papers.arxiv_2503_17647.twoState_occupancyGenFun_of_add_eq_one`: closed rational formulas for
  the occupancy generating functions $G_i(t, 0)$ and $G_i(t, k)$ when $|t| < 1$.
* `Papers.arxiv_2503_17647.hasSum_negBinomial`, `Papers.arxiv_2503_17647.tsum_negBinomial`,
  `Papers.arxiv_2503_17647.eq_of_hasSum_pow_Ioo`, `Papers.arxiv_2503_17647.twoStatePolyCoeff`,
  `Papers.arxiv_2503_17647.twoState_poly_expansion`: negative binomial series, power-series
  coefficient uniqueness on $(-1, 1)$, and polynomial expansion of $(1 - r t)(1 - p - r t)^{k-1}$.
* `Papers.arxiv_2503_17647.twoState_occupancyProb_stateOne_eq_swap`,
  `Papers.arxiv_2503_17647.twoState_occupancyProb_zero_eq_swap_one`: state-relabeling and
  complement symmetries relating `{1}`-visits and `{0}`-visits under
  $(p, q) \leftrightarrow (q, p)$.
* `Papers.arxiv_2503_17647.twoState_occupancyProb_of_add_eq_one`,
  `Papers.arxiv_2503_17647.twoState_occupancyProb_zero_self`,
  `Papers.arxiv_2503_17647.twoState_occupancyProb_zero`,
  `Papers.arxiv_2503_17647.twoState_occupancyProb_zero_zero_pos`,
  `Papers.arxiv_2503_17647.twoState_occupancyProb_one_zero`,
  `Papers.arxiv_2503_17647.twoState_occupancyProb_one`,
  `Papers.arxiv_2503_17647.twoState_occupancyProb_theorem1`: main closed-form occupancy
  probability formulas for the two-state Markov chain, accompanied by concrete intended-domain
  checks at $(p, q) = (1/4, 1/2)$ ($p + q \ne 1$) and $(p, q) = (1/3, 2/3)$ ($p + q = 1$).

## Source correspondence

* Section 2 (`main.tex` lines 189–198, 227–244): `twoStateMatrix`,
  `isStochasticMatrix_twoStateMatrix`, `twoStateKernel`, `isMarkovKernel_twoStateKernel`,
  `twoStateVisitMatrix`, `twoStateAvoidMatrix`, `subOpUU_twoStateKernel_apply`,
  `subOpUUc_twoStateKernel_apply`, `subOpUcU_twoStateKernel_apply`,
  `subOpUcUc_twoStateKernel_apply`.
* Section 2, `\label{Gtk1}` (`main.tex` lines 245–313):
  `twoStateAvoidResolventMatrix`, `twoStateStepGenMatrix`, `twoState_occupancyGenFun_zero_zero`,
  `twoState_occupancyGenFun_one_zero`, `twoState_occupancyGenFun_zero_pos`,
  `twoState_occupancyGenFun_one_pos`, `twoState_occupancyGenFun_of_add_eq_one`.
* Section 2 (`main.tex` lines 296–385): `hasSum_negBinomial`, `eq_of_hasSum_pow_Ioo`,
  `twoStatePolyCoeff`, `twoState_poly_expansion`, `twoState_occupancyProb_one_add`.
* Section 2 (`main.tex` lines 200–201, 388–391): `twoState_occupancyProb_stateOne_eq_swap`,
  `twoState_occupancyProb_zero_eq_swap_one`.
* Section 2, Theorem 1 (`main.tex` lines 205–224, 314–400): `twoState_occupancyProb_of_add_eq_one`,
  `twoState_occupancyProb_zero_self`, `twoState_occupancyProb_zero`,
  `twoState_occupancyProb_zero_zero_pos`, `twoState_occupancyProb_one_zero`,
  `twoState_occupancyProb_one`, `twoState_occupancyProb_theorem1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology Ring

namespace Papers.arxiv_2503_17647

/-! ### 1. Two-state transition matrix, Markov kernel, and $2 \times 2$ operator matrices -/

section TwoStateSetup

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  match i with
  | 0 => exact h0
  | 1 => exact h1

private lemma sum_fin2 (f : Fin 2 → ℝ) : ∑ j : Fin 2, f j = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma tsum_fin2 (f : Fin 2 → ℝ) : ∑' j : Fin 2, f j = f 0 + f 1 := by
  rw [tsum_fintype, sum_fin2]

/-- Transition matrix $P = \begin{pmatrix} 1 - p & p \\ q & 1 - q \end{pmatrix}$ of a two-state
Markov chain on `Fin 2`. -/
def twoStateMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 - p
    | 0, 1 => p
    | 1, 0 => q
    | 1, 1 => 1 - q

/-- Defining equation for `twoStateMatrix`. -/
theorem twoStateMatrix_def (p q : ℝ) :
    twoStateMatrix p q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 - p
      | 0, 1 => p
      | 1, 0 => q
      | 1, 1 => 1 - q := by rfl

/-- `(0, 0)` entry of `twoStateMatrix`. -/
@[simp, grind =]
theorem twoStateMatrix_zero_zero (p q : ℝ) : twoStateMatrix p q 0 0 = 1 - p := by rfl

/-- `(0, 1)` entry of `twoStateMatrix`. -/
@[simp, grind =]
theorem twoStateMatrix_zero_one (p q : ℝ) : twoStateMatrix p q 0 1 = p := by rfl

/-- `(1, 0)` entry of `twoStateMatrix`. -/
@[simp, grind =]
theorem twoStateMatrix_one_zero (p q : ℝ) : twoStateMatrix p q 1 0 = q := by rfl

/-- `(1, 1)` entry of `twoStateMatrix`. -/
@[simp, grind =]
theorem twoStateMatrix_one_one (p q : ℝ) : twoStateMatrix p q 1 1 = 1 - q := by rfl

/-- For $p, q \in (0, 1)$, `twoStateMatrix p q` is a row-stochastic matrix on `Fin 2`. -/
theorem isStochasticMatrix_twoStateMatrix {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    Kernel.IsStochasticMatrix (twoStateMatrix p q) := by
  refine Kernel.isStochasticMatrix_iff.mpr ⟨?_, ?_⟩
  · refine fin2_cases ?_ ?_
    · refine fin2_cases ?_ ?_ <;> simp <;> linarith [hp.1, hp.2]
    · refine fin2_cases ?_ ?_ <;> simp <;> linarith [hq.1, hq.2]
  · refine fin2_cases ?_ ?_
    · exact ⟨(hasSum_fintype _).summable, by rw [tsum_fin2]; simp⟩
    · exact ⟨(hasSum_fintype _).summable, by rw [tsum_fin2]; simp⟩

/-- Markov transition kernel on `Fin 2` induced by `twoStateMatrix p q` for $p, q \in (0, 1)$. -/
def twoStateKernel (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    Kernel (Fin 2) (Fin 2) :=
  Kernel.transitionKernelOfMatrix fun i j ↦
    ((⟨twoStateMatrix p q i j, (isStochasticMatrix_twoStateMatrix hp hq).nonneg i j⟩ : ℝ≥0) : ℝ)

/-- Defining equation for `twoStateKernel`. -/
theorem twoStateKernel_def (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    twoStateKernel p q hp hq = Kernel.transitionKernelOfMatrix (twoStateMatrix p q) := by
  have h : (fun i j ↦ ((⟨twoStateMatrix p q i j,
      (isStochasticMatrix_twoStateMatrix hp hq).nonneg i j⟩ : ℝ≥0) : ℝ)) = twoStateMatrix p q := rfl
  exact congrArg Kernel.transitionKernelOfMatrix h

/-- `twoStateKernel p q hp hq` is a Markov kernel on `Fin 2`. -/
instance isMarkovKernel_twoStateKernel (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    IsMarkovKernel (twoStateKernel p q hp hq) :=
  Kernel.isMarkovKernel_transitionKernelOfMatrix (isStochasticMatrix_twoStateMatrix hp hq)

/-- Real singleton transition probability of `twoStateKernel` equals the corresponding matrix
entry of `twoStateMatrix`. -/
@[simp, grind =]
theorem twoStateKernel_real_singleton (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (i j : Fin 2) :
    (twoStateKernel p q hp hq i).real {j} = twoStateMatrix p q i j :=
  transitionKernelOfMatrix_real_singleton (isStochasticMatrix_twoStateMatrix hp hq) i j

/-- Restricted $2 \times 2$ matrix $A = \begin{pmatrix} 1 - p & 0 \\ q & 0 \end{pmatrix}$ recording
transitions into state `0`. -/
def twoStateVisitMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 - p
    | 0, 1 => 0
    | 1, 0 => q
    | 1, 1 => 0

/-- Defining equation for `twoStateVisitMatrix`. -/
theorem twoStateVisitMatrix_def (p q : ℝ) :
    twoStateVisitMatrix p q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 - p
      | 0, 1 => 0
      | 1, 0 => q
      | 1, 1 => 0 := by rfl

/-- `(0, 0)` entry of `twoStateVisitMatrix`. -/
@[simp, grind =]
theorem twoStateVisitMatrix_zero_zero (p q : ℝ) : twoStateVisitMatrix p q 0 0 = 1 - p := by rfl

/-- `(0, 1)` entry of `twoStateVisitMatrix`. -/
@[simp, grind =]
theorem twoStateVisitMatrix_zero_one (p q : ℝ) : twoStateVisitMatrix p q 0 1 = 0 := by rfl

/-- `(1, 0)` entry of `twoStateVisitMatrix`. -/
@[simp, grind =]
theorem twoStateVisitMatrix_one_zero (p q : ℝ) : twoStateVisitMatrix p q 1 0 = q := by rfl

/-- `(1, 1)` entry of `twoStateVisitMatrix`. -/
@[simp, grind =]
theorem twoStateVisitMatrix_one_one (p q : ℝ) : twoStateVisitMatrix p q 1 1 = 0 := by rfl

/-- Restricted $2 \times 2$ matrix $B = \begin{pmatrix} 0 & p \\ 0 & 1 - q \end{pmatrix}$ recording
transitions into state `1` (the complement of `{0}`). -/
def twoStateAvoidMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => p
    | 1, 0 => 0
    | 1, 1 => 1 - q

/-- Defining equation for `twoStateAvoidMatrix`. -/
theorem twoStateAvoidMatrix_def (p q : ℝ) :
    twoStateAvoidMatrix p q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => p
      | 1, 0 => 0
      | 1, 1 => 1 - q := by rfl

/-- `(0, 0)` entry of `twoStateAvoidMatrix`. -/
@[simp, grind =]
theorem twoStateAvoidMatrix_zero_zero (p q : ℝ) : twoStateAvoidMatrix p q 0 0 = 0 := by rfl

/-- `(0, 1)` entry of `twoStateAvoidMatrix`. -/
@[simp, grind =]
theorem twoStateAvoidMatrix_zero_one (p q : ℝ) : twoStateAvoidMatrix p q 0 1 = p := by rfl

/-- `(1, 0)` entry of `twoStateAvoidMatrix`. -/
@[simp, grind =]
theorem twoStateAvoidMatrix_one_zero (p q : ℝ) : twoStateAvoidMatrix p q 1 0 = 0 := by rfl

/-- `(1, 1)` entry of `twoStateAvoidMatrix`. -/
@[simp, grind =]
theorem twoStateAvoidMatrix_one_one (p q : ℝ) : twoStateAvoidMatrix p q 1 1 = 1 - q := by rfl

/-- Matrix decomposition $A + B = P$ on `Fin 2`. -/
theorem twoStateVisitMatrix_add_twoStateAvoidMatrix (p q : ℝ) :
    twoStateVisitMatrix p q + twoStateAvoidMatrix p q = twoStateMatrix p q := by
  ext i j
  revert i j
  refine fin2_cases ?_ ?_ <;> refine fin2_cases ?_ ?_ <;> simp

private lemma tsum_singleton_zero_fin2 (f : ({(0 : Fin 2)} : Set (Fin 2)) → ℝ) :
    ∑' j : ({(0 : Fin 2)} : Set (Fin 2)), f j = f ⟨0, rfl⟩ := by
  refine tsum_eq_single (⟨0, rfl⟩ : ({(0 : Fin 2)} : Set (Fin 2))) ?_
  rintro ⟨j, hj⟩ hne
  exact False.elim (hne (Subtype.ext hj))

private lemma compl_singleton_zero_fin2 :
    (({(0 : Fin 2)} : Set (Fin 2))ᶜ : Set (Fin 2)) = {(1 : Fin 2)} := by
  ext j
  revert j
  refine fin2_cases ?_ ?_ <;> decide

private lemma val_eq_one_of_mem_compl_zero (u : (({(0 : Fin 2)} : Set (Fin 2))ᶜ : Set (Fin 2))) :
    u.1 = 1 := by
  rcases u with ⟨u, hu⟩
  revert u
  refine fin2_cases ?_ ?_
  · intro h0; exact False.elim (h0 rfl)
  · intro _; rfl

private lemma tsum_compl_singleton_zero_fin2
    (f : (({(0 : Fin 2)} : Set (Fin 2))ᶜ : Set (Fin 2)) → ℝ) :
    ∑' j : (({(0 : Fin 2)} : Set (Fin 2))ᶜ : Set (Fin 2)), f j = f ⟨1, by decide⟩ := by
  refine tsum_eq_single (⟨1, by decide⟩ : (({(0 : Fin 2)} : Set (Fin 2))ᶜ : Set (Fin 2))) ?_
  rintro j hne
  exact False.elim (hne (Subtype.ext (val_eq_one_of_mem_compl_zero j)))

/-- Evaluation of the block sub-operator $P_{UU}$ ($U = \{0\}$) as scalar multiplication by
$1 - p$. -/
theorem subOpUU_twoStateKernel_apply {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (v : lp (fun _ : ({(0 : Fin 2)} : Set (Fin 2)) ↦ ℝ) ⊤)
    (u : ({(0 : Fin 2)} : Set (Fin 2))) :
    subOpUU (twoStateKernel p q hp hq) {(0 : Fin 2)} v u = (1 - p) * v ⟨0, rfl⟩ := by
  have hu : u = ⟨0, rfl⟩ := Subtype.ext u.2
  rw [hu, subOpUU_apply, tsum_singleton_zero_fin2, twoStateKernel_real_singleton,
    twoStateMatrix_zero_zero]

/-- Evaluation of the block sub-operator $P_{UU^c}$ ($U = \{0\}$) as scalar multiplication by
$p$. -/
theorem subOpUUc_twoStateKernel_apply {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (v : lp (fun _ : (({(0 : Fin 2)} : Set (Fin 2))ᶜ : Set (Fin 2)) ↦ ℝ) ⊤)
    (u : ({(0 : Fin 2)} : Set (Fin 2))) :
    subOpUUc (twoStateKernel p q hp hq) {(0 : Fin 2)} v u = p * v ⟨1, by decide⟩ := by
  have hu : u = ⟨0, rfl⟩ := Subtype.ext u.2
  rw [hu, subOpUUc_apply, tsum_compl_singleton_zero_fin2, twoStateKernel_real_singleton,
    twoStateMatrix_zero_one]

/-- Evaluation of the block sub-operator $P_{U^c U}$ ($U = \{0\}$) as scalar multiplication by
$q$. -/
theorem subOpUcU_twoStateKernel_apply {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (v : lp (fun _ : ({(0 : Fin 2)} : Set (Fin 2)) ↦ ℝ) ⊤)
    (u : (({(0 : Fin 2)} : Set (Fin 2))ᶜ : Set (Fin 2))) :
    subOpUcU (twoStateKernel p q hp hq) {(0 : Fin 2)} v u = q * v ⟨0, rfl⟩ := by
  rw [subOpUcU_apply, tsum_singleton_zero_fin2, val_eq_one_of_mem_compl_zero u,
    twoStateKernel_real_singleton, twoStateMatrix_one_zero]

/-- Evaluation of the block sub-operator $P_{U^c U^c}$ ($U = \{0\}$) as scalar multiplication by
$1 - q$. -/
theorem subOpUcUc_twoStateKernel_apply {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (v : lp (fun _ : (({(0 : Fin 2)} : Set (Fin 2))ᶜ : Set (Fin 2)) ↦ ℝ) ⊤)
    (u : (({(0 : Fin 2)} : Set (Fin 2))ᶜ : Set (Fin 2))) :
    subOpUcUc (twoStateKernel p q hp hq) {(0 : Fin 2)} v u = (1 - q) * v ⟨1, by decide⟩ := by
  rw [subOpUcUc_apply, tsum_compl_singleton_zero_fin2, val_eq_one_of_mem_compl_zero u,
    twoStateKernel_real_singleton, twoStateMatrix_one_one]

/-- Coordinatewise agreement between `visitOpCLM (twoStateKernel p q hp hq) {0}` and matrix-vector
multiplication by `twoStateVisitMatrix p q`. -/
theorem visitOpCLM_twoStateKernel_apply {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (v : lp (fun _ : Fin 2 ↦ ℝ) ⊤) (i : Fin 2) :
    visitOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)} v i =
      ∑ j : Fin 2, twoStateVisitMatrix p q i j * v j := by
  rw [visitOpCLM_apply, tsum_singleton_zero_fin2, sum_fin2, twoStateKernel_real_singleton]
  revert i
  refine fin2_cases ?_ ?_ <;> simp

/-- Action of `visitOpCLM (twoStateKernel p q hp hq) {0}` at coordinate `0`. -/
theorem visitOpCLM_twoStateKernel_apply_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (v : lp (fun _ : Fin 2 ↦ ℝ) ⊤) :
    visitOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)} v 0 = (1 - p) * v 0 := by
  rw [visitOpCLM_twoStateKernel_apply, sum_fin2]; simp

/-- Action of `visitOpCLM (twoStateKernel p q hp hq) {0}` at coordinate `1`. -/
theorem visitOpCLM_twoStateKernel_apply_one {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (v : lp (fun _ : Fin 2 ↦ ℝ) ⊤) :
    visitOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)} v 1 = q * v 0 := by
  rw [visitOpCLM_twoStateKernel_apply, sum_fin2]; simp

/-- Coordinatewise agreement between `avoidOpCLM (twoStateKernel p q hp hq) {0}` and matrix-vector
multiplication by `twoStateAvoidMatrix p q`. -/
theorem avoidOpCLM_twoStateKernel_apply {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (v : lp (fun _ : Fin 2 ↦ ℝ) ⊤) (i : Fin 2) :
    avoidOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)} v i =
      ∑ j : Fin 2, twoStateAvoidMatrix p q i j * v j := by
  rw [avoidOpCLM_apply, tsum_compl_singleton_zero_fin2, sum_fin2, twoStateKernel_real_singleton]
  revert i
  refine fin2_cases ?_ ?_ <;> simp

/-- Action of `avoidOpCLM (twoStateKernel p q hp hq) {0}` at coordinate `0`. -/
theorem avoidOpCLM_twoStateKernel_apply_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (v : lp (fun _ : Fin 2 ↦ ℝ) ⊤) :
    avoidOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)} v 0 = p * v 1 := by
  rw [avoidOpCLM_twoStateKernel_apply, sum_fin2]; simp

/-- Action of `avoidOpCLM (twoStateKernel p q hp hq) {0}` at coordinate `1`. -/
theorem avoidOpCLM_twoStateKernel_apply_one {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (v : lp (fun _ : Fin 2 ↦ ℝ) ⊤) :
    avoidOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)} v 1 = (1 - q) * v 1 := by
  rw [avoidOpCLM_twoStateKernel_apply, sum_fin2]; simp

/-- Positivity of $1 - (1 - q) t$ for $q \in (0, 1)$ and $|t| < 1$. -/
theorem one_sub_one_sub_mul_pos {q t : ℝ} (hq : q ∈ Set.Ioo 0 1) (ht : |t| < 1) :
    0 < 1 - (1 - q) * t := by
  have ht' := abs_lt.mp ht
  nlinarith [hq.1, hq.2, ht'.1, ht'.2]

/-- Nonvanishing of $1 - (1 - q) t$ for $q \in (0, 1)$ and $|t| < 1$. -/
theorem one_sub_one_sub_mul_ne_zero {q t : ℝ} (hq : q ∈ Set.Ioo 0 1) (ht : |t| < 1) :
    1 - (1 - q) * t ≠ 0 :=
  (one_sub_one_sub_mul_pos hq ht).ne'

/-- Explicit $2 \times 2$ resolvent matrix
$$\frac{1}{1 - (1 - q) t} \begin{pmatrix} 1 - (1 - q) t & p t \\ 0 & 1 \end{pmatrix}$$
representing $(I - t B)^{-1}$ on `Fin 2`. -/
def twoStateAvoidResolventMatrix (p q t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (1 - (1 - q) * t)) • Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 - (1 - q) * t
    | 0, 1 => p * t
    | 1, 0 => 0
    | 1, 1 => 1

/-- Defining equation for `twoStateAvoidResolventMatrix`. -/
theorem twoStateAvoidResolventMatrix_def (p q t : ℝ) :
    twoStateAvoidResolventMatrix p q t =
      (1 / (1 - (1 - q) * t)) • Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 1 - (1 - q) * t
        | 0, 1 => p * t
        | 1, 0 => 0
        | 1, 1 => 1 := by rfl

/-- Matrix right-inverse identity $(I - t B) (I - t B)^{-1} = I$ on `Matrix (Fin 2) (Fin 2) ℝ`
whenever $q \in (0, 1)$ and $|t| < 1$. -/
theorem mul_twoStateAvoidResolventMatrix {p q t : ℝ} (hq : q ∈ Set.Ioo 0 1) (ht : |t| < 1) :
    (1 - t • twoStateAvoidMatrix p q) * twoStateAvoidResolventMatrix p q t = 1 := by
  have hden := one_sub_one_sub_mul_ne_zero hq ht
  have hcomm : 1 - t * (1 - q) = 1 - (1 - q) * t := by ring
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i j
  rw [Matrix.mul_apply, sum_fin2]
  revert i j
  refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_)
  · simp only [twoStateAvoidResolventMatrix, twoStateAvoidMatrix, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h01, ↓reduceIte,
      mul_zero, sub_zero, one_mul, zero_sub, add_zero, one_div_mul_cancel hden]
  · simp only [twoStateAvoidResolventMatrix, twoStateAvoidMatrix, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h01, ↓reduceIte]
    ring
  · simp [twoStateAvoidResolventMatrix]
  · simp only [twoStateAvoidResolventMatrix, twoStateAvoidMatrix, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h10, ↓reduceIte,
      mul_zero, sub_zero, mul_one, zero_mul, zero_add, hcomm, mul_one_div_cancel hden]

/-- Coordinatewise agreement between `Ring.inverse (1 - t • avoidOpCLM ...)` and
`twoStateAvoidResolventMatrix p q t` for $|t| < 1$. -/
theorem inverse_one_sub_smul_avoidOpCLM_twoStateKernel_apply {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) {t : ℝ} (ht : |t| < 1)
    (v : lp (fun _ : Fin 2 ↦ ℝ) ⊤) (i : Fin 2) :
    Ring.inverse (1 - t • avoidOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)}) v i =
      ∑ j : Fin 2, twoStateAvoidResolventMatrix p q t i j * v j := by
  have hden := one_sub_one_sub_mul_ne_zero hq ht
  let B := avoidOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)}
  let w := Ring.inverse (1 - t • B) v
  have hmul : (1 - t • B) w = v :=
    congrArg (fun L ↦ L v)
      (mul_inverse_one_sub_smul_avoidOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)} ht)
  have hw1_eq : (1 - (1 - q) * t) * w 1 = v 1 := by
    have h1 : w 1 - t * B w 1 = v 1 := congrArg (fun u : lp (fun _ : Fin 2 ↦ ℝ) ⊤ ↦ u 1) hmul
    rw [avoidOpCLM_twoStateKernel_apply_one] at h1
    linarith
  have hw1 : w 1 = v 1 / (1 - (1 - q) * t) := by
    rw [eq_div_iff hden]; linarith
  have hw0 : w 0 = ((1 - (1 - q) * t) * v 0 + p * t * v 1) / (1 - (1 - q) * t) := by
    have h0 : w 0 - t * B w 0 = v 0 := congrArg (fun u : lp (fun _ : Fin 2 ↦ ℝ) ⊤ ↦ u 0) hmul
    rw [avoidOpCLM_twoStateKernel_apply_zero, hw1] at h0
    have hw0' : w 0 = v 0 + t * (p * (v 1 / (1 - (1 - q) * t))) := by linarith
    rw [hw0', eq_div_iff hden]
    calc (v 0 + t * (p * (v 1 / (1 - (1 - q) * t)))) * (1 - (1 - q) * t)
        = v 0 * (1 - (1 - q) * t) + t * p * (v 1 / (1 - (1 - q) * t) * (1 - (1 - q) * t)) := by
            ring
      _ = (1 - (1 - q) * t) * v 0 + p * t * v 1 := by
            rw [div_mul_cancel₀ _ hden]; ring
  change w i = ∑ j : Fin 2, twoStateAvoidResolventMatrix p q t i j * v j
  rw [sum_fin2]
  revert i
  refine fin2_cases ?_ ?_
  · rw [hw0]; simp [twoStateAvoidResolventMatrix]; ring
  · rw [hw1]; simp [twoStateAvoidResolventMatrix]; ring

/-- Explicit $2 \times 2$ matrix
$$\frac{1}{1 - (1 - q) t} \begin{pmatrix} 1 - p - (1 - p - q) t & 0 \\ q & 0 \end{pmatrix}$$
representing $(I - t B)^{-1} A$ on `Fin 2`. -/
def twoStateStepGenMatrix (p q t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (1 - (1 - q) * t)) • Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 - p - (1 - p - q) * t
    | 0, 1 => 0
    | 1, 0 => q
    | 1, 1 => 0

/-- Defining equation for `twoStateStepGenMatrix`. -/
theorem twoStateStepGenMatrix_def (p q t : ℝ) :
    twoStateStepGenMatrix p q t =
      (1 / (1 - (1 - q) * t)) • Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 1 - p - (1 - p - q) * t
        | 0, 1 => 0
        | 1, 0 => q
        | 1, 1 => 0 := by rfl

/-- Matrix product identity equating `twoStateAvoidResolventMatrix p q t * twoStateVisitMatrix p q`
to `twoStateStepGenMatrix p q t`. -/
theorem twoStateAvoidResolventMatrix_mul_visitMatrix (p q t : ℝ) :
    twoStateAvoidResolventMatrix p q t * twoStateVisitMatrix p q = twoStateStepGenMatrix p q t := by
  ext i j
  rw [Matrix.mul_apply, sum_fin2]
  revert i j
  refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_)
  · simp [twoStateAvoidResolventMatrix, twoStateStepGenMatrix]; ring
  · simp [twoStateAvoidResolventMatrix, twoStateStepGenMatrix]
  · simp [twoStateAvoidResolventMatrix, twoStateStepGenMatrix]
  · simp [twoStateAvoidResolventMatrix, twoStateStepGenMatrix]

/-- Coordinatewise agreement between `Ring.inverse (1 - t • avoidOpCLM ...) * visitOpCLM ...` and
`twoStateStepGenMatrix p q t` for $|t| < 1$. -/
theorem inverse_avoidOpCLM_mul_visitOpCLM_twoStateKernel_apply {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) {t : ℝ} (ht : |t| < 1)
    (v : lp (fun _ : Fin 2 ↦ ℝ) ⊤) (i : Fin 2) :
    (Ring.inverse (1 - t • avoidOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)}) *
        visitOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)}) v i =
      ∑ j : Fin 2, twoStateStepGenMatrix p q t i j * v j := by
  change Ring.inverse (1 - t • avoidOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)})
      (visitOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)} v) i = _
  rw [inverse_one_sub_smul_avoidOpCLM_twoStateKernel_apply hp hq ht, sum_fin2, sum_fin2,
    visitOpCLM_twoStateKernel_apply_zero, visitOpCLM_twoStateKernel_apply_one]
  revert i
  refine fin2_cases ?_ ?_ <;> simp [twoStateAvoidResolventMatrix, twoStateStepGenMatrix] <;> ring

/-- Scalar evaluation of the Schur-complement operator $V$ on $U = \{0\}$ for $|t| < 1$:
$V = (1 - p - (1 - p - q) t) / (1 - (1 - q) t)$. -/
theorem schurOpV_twoStateKernel_apply {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    {t : ℝ} (ht : |t| < 1) (v : lp (fun _ : ({(0 : Fin 2)} : Set (Fin 2)) ↦ ℝ) ⊤)
    (u : ({(0 : Fin 2)} : Set (Fin 2))) :
    schurOpV (twoStateKernel p q hp hq) {(0 : Fin 2)} t v u =
      (1 - p - (1 - p - q) * t) / (1 - (1 - q) * t) * v ⟨0, rfl⟩ := by
  let w : lp (fun _ : Fin 2 ↦ ℝ) ⊤ := (lpSplitCLM {(0 : Fin 2)}).symm (v, 0)
  have hw0 : w 0 = v ⟨0, rfl⟩ := lpSplitCLM_symm_apply_of_mem {(0 : Fin 2)} (v, 0) rfl
  have hw_split : lpSplitCLM {(0 : Fin 2)} w = (v, 0) :=
    (lpSplitCLM {(0 : Fin 2)}).apply_symm_apply (v, 0)
  have hblk := congrArg (fun L ↦ lpSplitCLM {(0 : Fin 2)} (L w))
    (inverse_avoidOpCLM_mul_visitOpCLM_eq_blockOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)} ht)
  rw [lpSplitCLM_blockOpCLM_apply, hw_split] at hblk
  have hfst := congrArg (fun z ↦ z.1 u) hblk.symm
  dsimp only at hfst
  rw [zero_apply, add_zero] at hfst
  have hu : u = ⟨0, rfl⟩ := Subtype.ext u.2
  rw [hu] at hfst ⊢
  rw [hfst, lpSplitCLM_fst_apply,
    inverse_avoidOpCLM_mul_visitOpCLM_twoStateKernel_apply hp hq ht, sum_fin2, hw0]
  simp only [twoStateStepGenMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero,
    zero_mul, add_zero]
  ring

/-- Scalar evaluation of the entrance-return operator $W$ on $U = \{0\}$ for $|t| < 1$:
$W = q / (1 - (1 - q) t)$. -/
theorem schurOpW_twoStateKernel_apply {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    {t : ℝ} (ht : |t| < 1) (v : lp (fun _ : ({(0 : Fin 2)} : Set (Fin 2)) ↦ ℝ) ⊤)
    (u : (({(0 : Fin 2)} : Set (Fin 2))ᶜ : Set (Fin 2))) :
    schurOpW (twoStateKernel p q hp hq) {(0 : Fin 2)} t v u =
      q / (1 - (1 - q) * t) * v ⟨0, rfl⟩ := by
  let w : lp (fun _ : Fin 2 ↦ ℝ) ⊤ := (lpSplitCLM {(0 : Fin 2)}).symm (v, 0)
  have hw0 : w 0 = v ⟨0, rfl⟩ := lpSplitCLM_symm_apply_of_mem {(0 : Fin 2)} (v, 0) rfl
  have hw_split : lpSplitCLM {(0 : Fin 2)} w = (v, 0) :=
    (lpSplitCLM {(0 : Fin 2)}).apply_symm_apply (v, 0)
  have hblk := congrArg (fun L ↦ lpSplitCLM {(0 : Fin 2)} (L w))
    (inverse_avoidOpCLM_mul_visitOpCLM_eq_blockOpCLM (twoStateKernel p q hp hq) {(0 : Fin 2)} ht)
  rw [lpSplitCLM_blockOpCLM_apply, hw_split] at hblk
  have hsnd := congrArg (fun z ↦ z.2 u) hblk.symm
  dsimp only at hsnd
  rw [zero_apply, add_zero] at hsnd
  rw [hsnd, lpSplitCLM_snd_apply, val_eq_one_of_mem_compl_zero u,
    inverse_avoidOpCLM_mul_visitOpCLM_twoStateKernel_apply hp hq ht, sum_fin2, hw0]
  simp only [twoStateStepGenMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero,
    zero_mul, add_zero]
  ring

end TwoStateSetup

/-! ### 2. Explicit generating functions $G_i(t, 0)$ and $G_i(t, k)$ -/

section GeneratingFunctions

/-- Zero-visits occupancy generating function from state `0`: for $|t| < 1$,
$$G_0(t, 0) = \frac{1 - (1 - p - q) t}{1 - (1 - q) t}.$$ -/
theorem twoState_occupancyGenFun_zero_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) {t : ℝ} (ht : |t| < 1) :
    occupancyGenFun (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 t 0 =
      (1 - (1 - p - q) * t) / (1 - (1 - q) * t) := by
  rw [← occupancyGenVec_apply (twoStateKernel p q hp hq) {(0 : Fin 2)} ht 0 0,
    occupancyGenVec_zero_eq_inverse (twoStateKernel p q hp hq) {(0 : Fin 2)} ht,
    inverse_one_sub_smul_avoidOpCLM_twoStateKernel_apply hp hq ht, sum_fin2]
  simp [twoStateAvoidResolventMatrix]
  ring

/-- Zero-visits occupancy generating function from state `1`: for $|t| < 1$,
$$G_1(t, 0) = \frac{1}{1 - (1 - q) t}.$$ -/
theorem twoState_occupancyGenFun_one_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) {t : ℝ} (ht : |t| < 1) :
    occupancyGenFun (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 t 0 =
      1 / (1 - (1 - q) * t) := by
  rw [← occupancyGenVec_apply (twoStateKernel p q hp hq) {(0 : Fin 2)} ht 0 1,
    occupancyGenVec_zero_eq_inverse (twoStateKernel p q hp hq) {(0 : Fin 2)} ht,
    inverse_one_sub_smul_avoidOpCLM_twoStateKernel_apply hp hq ht, sum_fin2]
  simp [twoStateAvoidResolventMatrix]

/-- Occupancy generating function from state `0` for all $k \ge 0$ and $|t| < 1$:
$$G_0(t, k) = \frac{(1 - (1 - p - q) t) (1 - p - (1 - p - q) t)^k}{(1 - (1 - q) t)^{k + 1}}.$$ -/
theorem twoState_occupancyGenFun_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) {t : ℝ} (ht : |t| < 1) (k : ℕ) :
    occupancyGenFun (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 t k =
      (1 - (1 - p - q) * t) * (1 - p - (1 - p - q) * t) ^ k / (1 - (1 - q) * t) ^ (k + 1) := by
  have hden := one_sub_one_sub_mul_ne_zero hq ht
  induction k with
  | zero =>
    simpa using twoState_occupancyGenFun_zero_zero hp hq ht
  | succ k ih =>
    rw [← occupancyGenVec_apply (twoStateKernel p q hp hq) {(0 : Fin 2)} ht (k + 1) 0,
      occupancyGenVec_rec (twoStateKernel p q hp hq) {(0 : Fin 2)} ht (Nat.le_add_left 1 k),
      Nat.add_sub_cancel, inverse_avoidOpCLM_mul_visitOpCLM_twoStateKernel_apply hp hq ht,
      sum_fin2, occupancyGenVec_apply (twoStateKernel p q hp hq) {(0 : Fin 2)} ht k 0, ih]
    simp only [twoStateStepGenMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero,
      zero_mul, add_zero]
    rw [pow_succ (1 - p - (1 - p - q) * t) k, pow_succ (1 - (1 - q) * t) (k + 1)]
    field_simp [hden]

/-- Occupancy generating function from state `0` for $k \ge 1$ and $|t| < 1$ in factored column
form:
$$G_0(t, k) = \frac{(1 - r t)(1 - p - r t)^{k - 1}(1 - p - r t)}{(1 - (1 - q) t)^{k + 1}},
\qquad r = 1 - p - q.$$ -/
theorem twoState_occupancyGenFun_zero_pos {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) {t : ℝ} (ht : |t| < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    occupancyGenFun (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 t k =
      (1 - (1 - p - q) * t) * (1 - p - (1 - p - q) * t) ^ (k - 1) *
        (1 - p - (1 - p - q) * t) / (1 - (1 - q) * t) ^ (k + 1) := by
  have hpow : (1 - p - (1 - p - q) * t) ^ k =
      (1 - p - (1 - p - q) * t) ^ (k - 1) * (1 - p - (1 - p - q) * t) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [twoState_occupancyGenFun_zero hp hq ht k, hpow, mul_assoc]

/-- Simplified numerator form of `twoState_occupancyGenFun_zero_pos` for $k \ge 1$. -/
theorem twoState_occupancyGenFun_zero_pos_pow {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) {t : ℝ} (ht : |t| < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    occupancyGenFun (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 t k =
      (1 - (1 - p - q) * t) * (1 - p - (1 - p - q) * t) ^ k / (1 - (1 - q) * t) ^ (k + 1) := by
  rw [twoState_occupancyGenFun_zero_pos hp hq ht hk, mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hk]

/-- Occupancy generating function from state `1` for $k \ge 1$ and $|t| < 1$:
$$G_1(t, k) =
  \frac{(1 - (1 - p - q) t)(1 - p - (1 - p - q) t)^{k - 1} q}{(1 - (1 - q) t)^{k + 1}}.$$ -/
theorem twoState_occupancyGenFun_one_pos {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) {t : ℝ} (ht : |t| < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    occupancyGenFun (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 t k =
      (1 - (1 - p - q) * t) * (1 - p - (1 - p - q) * t) ^ (k - 1) * q /
        (1 - (1 - q) * t) ^ (k + 1) := by
  have hden := one_sub_one_sub_mul_ne_zero hq ht
  rw [← occupancyGenVec_apply (twoStateKernel p q hp hq) {(0 : Fin 2)} ht k 1,
    occupancyGenVec_rec (twoStateKernel p q hp hq) {(0 : Fin 2)} ht hk,
    inverse_avoidOpCLM_mul_visitOpCLM_twoStateKernel_apply hp hq ht, sum_fin2,
    occupancyGenVec_apply (twoStateKernel p q hp hq) {(0 : Fin 2)} ht (k - 1) 0,
    twoState_occupancyGenFun_zero hp hq ht (k - 1)]
  simp only [twoStateStepGenMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_zero,
    zero_mul, add_zero]
  rw [Nat.sub_add_cancel hk, pow_succ (1 - (1 - q) * t) k]
  field_simp [hden]

/-- Independent-chain specialization ($p + q = 1$): for both states $i \in \{0, 1\}$, all $k \ge 0$,
and $|t| < 1$,
$$G_i(t, k) = \frac{q^k}{(1 - p t)^{k + 1}}.$$ -/
theorem twoState_occupancyGenFun_of_add_eq_one {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hpq : p + q = 1)
    {t : ℝ} (ht : |t| < 1) (i : Fin 2) (k : ℕ) :
    occupancyGenFun (twoStateKernel p q hp hq) {(0 : Fin 2)} i t k =
      q ^ k / (1 - p * t) ^ (k + 1) := by
  have hr : 1 - p - q = 0 := by linarith
  have h1p : 1 - p = q := by linarith
  have h1q : 1 - q = p := by linarith
  revert i
  refine fin2_cases ?_ ?_
  · rw [twoState_occupancyGenFun_zero hp hq ht k, hr, h1p, h1q]
    ring
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [twoState_occupancyGenFun_one_zero hp hq ht, h1q]
      ring
    · have hqpow : q ^ k = q ^ (k - 1) * q := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      rw [twoState_occupancyGenFun_one_pos hp hq ht hk, hr, h1p, h1q, hqpow]
      ring

end GeneratingFunctions

/-! ### 3. Negative binomial series, polynomial identity, and power-series inversion -/

section PowerSeriesInversion

/-- Negative binomial power-series expansion: for $k \ge 1$ and $|a| < 1$,
$$\sum_{i = 0}^\infty \binom{k + i - 1}{i} a^i = \frac{1}{(1 - a)^k}.$$ -/
theorem hasSum_negBinomial {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : |a| < 1) :
    HasSum (fun i : ℕ ↦ (Nat.choose (k + i - 1) i : ℝ) * a ^ i) (1 / (1 - a) ^ k) := by
  have hnorm : ‖a‖ < 1 := by rwa [Real.norm_eq_abs]
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (k - 1) hnorm
  rw [Nat.sub_add_cancel hk] at h
  refine h.congr_fun fun i ↦ ?_
  have hidx : k + i - 1 = i + (k - 1) := by omega
  rw [hidx, Nat.choose_symm_add]

/-- Infinite-sum form of the negative binomial series for $k \ge 1$ and $|a| < 1$. -/
theorem tsum_negBinomial {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : |a| < 1) :
    (∑' i : ℕ, (Nat.choose (k + i - 1) i : ℝ) * a ^ i) = 1 / (1 - a) ^ k :=
  (hasSum_negBinomial hk ha).tsum_eq

/-- Power-series coefficient uniqueness on $(-1, 1)$: if two real power series converge to the same
function $f(t)$ for all $|t| < 1$, then their coefficients coincide at every index. -/
theorem eq_of_hasSum_pow_Ioo {u v : ℕ → ℝ} {f : ℝ → ℝ}
    (hu : ∀ t : ℝ, |t| < 1 → HasSum (fun i : ℕ ↦ u i * t ^ i) (f t))
    (hv : ∀ t : ℝ, |t| < 1 → HasSum (fun i : ℕ ↦ v i * t ^ i) (f t)) :
    ∀ i : ℕ, u i = v i := by
  let p₁ := FormalMultilinearSeries.ofScalars ℝ u
  let p₂ := FormalMultilinearSeries.ofScalars ℝ v
  have hp₁ : HasFPowerSeriesAt f p₁ 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [zero_add]
    refine (hu t ht).congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  have hp₂ : HasFPowerSeriesAt f p₂ 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [zero_add]
    refine (hv t ht).congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  have hp : p₁ = p₂ := hp₁.eq_formalMultilinearSeries hp₂
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_iff ℝ u v).mp hp)

/-- Cauchy product of a degree-$k$ polynomial $\sum_{j=0}^k a_j t^j$ with a convergent power series
$\sum_{m=0}^\infty b_m t^m = S$. -/
private lemma hasSum_poly_mul_pow_series (a b : ℕ → ℝ) {t S : ℝ} (k : ℕ)
    (hb : HasSum (fun m : ℕ ↦ b m * t ^ m) S) :
    HasSum (fun i : ℕ ↦ (∑ j ∈ Finset.Icc 0 (min i k), a j * b (i - j)) * t ^ i)
      ((∑ j ∈ Finset.Icc 0 k, a j * t ^ j) * S) := by
  induction k with
  | zero =>
    simp only [Nat.min_zero, Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero, pow_zero,
      mul_one]
    exact (hb.mul_left (a 0)).congr_fun fun i ↦ by ring
  | succ k ih =>
    let tail : ℕ → ℝ := fun i ↦ if k + 1 ≤ i then a (k + 1) * b (i - (k + 1)) * t ^ i else 0
    have htail : HasSum tail ((a (k + 1) * t ^ (k + 1)) * S) := by
      rw [← hasSum_nat_add_iff' (k + 1)]
      have hpre : ∑ i ∈ Finset.range (k + 1), tail i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hlt : ¬ k + 1 ≤ i := not_le.mpr (Finset.mem_range.mp hi)
        exact ite_eq_right hlt
      rw [hpre, sub_zero]
      refine (hb.mul_left (a (k + 1) * t ^ (k + 1))).congr_fun fun m ↦ ?_
      have hle : k + 1 ≤ m + (k + 1) := Nat.le_add_left (k + 1) m
      simp only [tail, hle, ↓reduceIte, Nat.add_sub_cancel, pow_add]
      ring
    have hsum := ih.add htail
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (k + 1)), add_mul]
    refine hsum.congr_fun fun i ↦ ?_
    by_cases hik : k + 1 ≤ i
    · have hmin1 : min i k = k := Nat.min_eq_right (by omega)
      have hmin2 : min i (k + 1) = k + 1 := Nat.min_eq_right hik
      simp only [tail, hik, ↓reduceIte, hmin1, hmin2]
      rw [Finset.sum_Icc_succ_top (Nat.zero_le (k + 1)), add_mul]
    · have hmin1 : min i k = i := Nat.min_eq_left (by omega)
      have hmin2 : min i (k + 1) = i := Nat.min_eq_left (by omega)
      simp only [tail, hik, ↓reduceIte, add_zero, hmin1, hmin2]

/-- Coefficient $a_j(k) = \binom{k}{j}\left(1 - \frac{j}{k} p\right)(1 - p)^{k - 1 - j}(-r)^j$ in
the polynomial expansion of $(1 - r t)(1 - p - r t)^{k - 1}$, defined using integer exponentiation
`(1 - p) ^ ((k : ℤ) - 1 - (j : ℤ))` so the formula is valid uniformly for all $0 \le j \le k$. -/
def twoStatePolyCoeff (p r : ℝ) (k j : ℕ) : ℝ :=
  (Nat.choose k j : ℝ) * (1 - (j : ℝ) / (k : ℝ) * p) *
    (1 - p) ^ ((k : ℤ) - 1 - (j : ℤ)) * (-r) ^ j

/-- Defining equation for `twoStatePolyCoeff`. -/
theorem twoStatePolyCoeff_def (p r : ℝ) (k j : ℕ) :
    twoStatePolyCoeff p r k j =
      (Nat.choose k j : ℝ) * (1 - (j : ℝ) / (k : ℝ) * p) *
        (1 - p) ^ ((k : ℤ) - 1 - (j : ℤ)) * (-r) ^ j := by rfl

/-- Constant term $a_0(k) = (1 - p)^{k - 1}$ for $k \ge 1$. -/
theorem twoStatePolyCoeff_zero (p r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    twoStatePolyCoeff p r k 0 = (1 - p) ^ (k - 1) := by
  have hexp : (k : ℤ) - 1 - 0 = ((k - 1 : ℕ) : ℤ) := by omega
  rw [twoStatePolyCoeff_def, Nat.choose_zero_right]
  simp only [Nat.cast_one, Nat.cast_zero, zero_div, zero_mul, sub_zero, one_mul, pow_zero,
    mul_one, hexp, zpow_natCast]

/-- Top-degree coefficient $a_k(k) = (-r)^k$ for $k \ge 1$ and $1 - p \ne 0$, where the factor
$1 - \frac{k}{k} p = 1 - p$ cancels $(1 - p)^{-1}$. -/
theorem twoStatePolyCoeff_self {p : ℝ} (hp : 1 - p ≠ 0) (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    twoStatePolyCoeff p r k k = (-r) ^ k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (k : ℤ) - 1 - (k : ℤ) = -1 := by omega
  rw [twoStatePolyCoeff_def, Nat.choose_self, Nat.cast_one, div_self hk0, one_mul, hexp,
    zpow_neg_one, one_mul, mul_inv_cancel₀ hp, one_mul]

/-- Interior binomial identity for $1 \le j \le k - 1$:
$$a_j(k) = \left(\binom{k}{j} - p \binom{k - 1}{j - 1}\right) (1 - p)^{k - 1 - j} (-r)^j.$$ -/
theorem twoStatePolyCoeff_eq_sub_choose (p r : ℝ) {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k - 1) :
    twoStatePolyCoeff p r k j =
      ((Nat.choose k j : ℝ) - p * (Nat.choose (k - 1) (j - 1) : ℝ)) *
        (1 - p) ^ (k - 1 - j) * (-r) ^ j := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have habsorb_nat : k * Nat.choose (k - 1) (j - 1) = Nat.choose k j * j := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1]
    conv_rhs => rw [← Nat.sub_add_cancel hk1, ← Nat.sub_add_cancel hj]
    exact Nat.add_one_mul_choose_eq (k - 1) (j - 1)
  have habsorb : (Nat.choose (k - 1) (j - 1) : ℝ) = (Nat.choose k j : ℝ) * ((j : ℝ) / (k : ℝ)) := by
    have hcast : (k : ℝ) * (Nat.choose (k - 1) (j - 1) : ℝ) = (Nat.choose k j : ℝ) * (j : ℝ) := by
      exact_mod_cast habsorb_nat
    rw [mul_div_assoc', eq_div_iff hk0]
    linarith
  have hexp : (k : ℤ) - 1 - (j : ℤ) = ((k - 1 - j : ℕ) : ℤ) := by omega
  rw [twoStatePolyCoeff_def, hexp, zpow_natCast, habsorb]
  ring

/-- Polynomial identity expanding $(1 - r t)(1 - p - r t)^{k - 1}$ in powers of $t$ for $k \ge 1$
and $1 - p \ne 0$:
$$(1 - r t)(1 - p - r t)^{k - 1} = \sum_{j = 0}^k a_j(k) t^j.$$ -/
theorem twoState_poly_expansion {p : ℝ} (hp : 1 - p ≠ 0) (r t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (1 - r * t) * (1 - p - r * t) ^ (k - 1) =
      ∑ j ∈ Finset.Icc 0 k, twoStatePolyCoeff p r k j * t ^ j := by
  set m := k - 1
  have hkm : k = m + 1 := (Nat.sub_add_cancel hk).symm
  rw [hkm]
  have hbin : (1 - p - r * t) ^ m =
      ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * (1 - p) ^ (m - i) * (-r) ^ i * t ^ i := by
    have heq : 1 - p - r * t = (-r * t) + (1 - p) := by ring
    rw [heq, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow]
    ring
  let S₁ : ℕ → ℝ := fun j ↦ (Nat.choose m j : ℝ) * (1 - p) ^ (m - j) * (-r) ^ j * t ^ j
  let S₂ : ℕ → ℝ := fun j ↦
    if j = 0 then 0 else (Nat.choose m (j - 1) : ℝ) * (1 - p) ^ (m + 1 - j) * (-r) ^ j * t ^ j
  have h1 : (∑ i ∈ Finset.range (m + 1), S₁ i) = ∑ j ∈ Finset.range (m + 2), S₁ j := by
    rw [Finset.sum_range_succ S₁ (m + 1)]
    have htop : S₁ (m + 1) = 0 := by simp [S₁]
    rw [htop, add_zero]
  have h2 : (-r * t) * (∑ i ∈ Finset.range (m + 1), S₁ i) = ∑ j ∈ Finset.range (m + 2), S₂ j := by
    rw [Finset.mul_sum, Finset.sum_range_succ' S₂ (m + 1)]
    have h0 : S₂ 0 = 0 := rfl
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [S₁, S₂, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_sub_add_right,
      pow_succ]
    ring
  have hsplit : (1 - r * t) * (1 - p - r * t) ^ m =
      ∑ j ∈ Finset.range (m + 2), (S₁ j + S₂ j) := by
    rw [hbin, show (1 - r * t) = 1 + (-r * t) from by ring, add_mul, one_mul]
    change (∑ i ∈ Finset.range (m + 1), S₁ i) + (-r * t) * (∑ i ∈ Finset.range (m + 1), S₁ i) = _
    rw [h2, h1, ← Finset.sum_add_distrib]
  have hrange : Finset.range (m + 2) = Finset.Icc 0 (m + 1) := by
    ext j; simp [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hsplit, hrange]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m + 1 := (Finset.mem_Icc.mp hj).2
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp [S₁, S₂, twoStatePolyCoeff_zero p r (Nat.le_add_left 1 m)]
  · rcases eq_or_lt_of_le hjm with rfl | hjlt
    · have htop1 : S₁ (m + 1) = 0 := by simp [S₁]
      have htop2 : S₂ (m + 1) = (-r) ^ (m + 1) * t ^ (m + 1) := by simp [S₂]
      rw [htop1, htop2, zero_add, twoStatePolyCoeff_self hp r (Nat.le_add_left 1 m)]
    · have hjle : j ≤ m := Nat.lt_succ_iff.mp hjlt
      have hj0 : j ≠ 0 := Nat.pos_iff_ne_zero.mp hjpos
      have hpow : (1 - p) ^ (m + 1 - j) = (1 - p) * (1 - p) ^ (m - j) := by
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub, pow_succ']
      have hchoose : (Nat.choose m j : ℝ) + (Nat.choose m (j - 1) : ℝ) * (1 - p) =
          (Nat.choose (m + 1) j : ℝ) - p * (Nat.choose m (j - 1) : ℝ) := by
        have hpasc : Nat.choose (m + 1) j = Nat.choose m (j - 1) + Nat.choose m j := by
          conv_lhs => rw [← Nat.sub_add_cancel hjpos]
          conv_rhs => rw [← Nat.sub_add_cancel hjpos]
          simpa [Nat.sub_add_cancel hjpos] using Nat.choose_succ_succ m (j - 1)
        have hpascR : (Nat.choose (m + 1) j : ℝ) =
            (Nat.choose m (j - 1) : ℝ) + (Nat.choose m j : ℝ) := by exact_mod_cast hpasc
        linarith
      rw [twoStatePolyCoeff_eq_sub_choose p r hjpos (by simpa using hjle)]
      simp only [S₁, S₂, hj0, ↓reduceIte, Nat.add_sub_cancel, hpow]
      calc (Nat.choose m j : ℝ) * (1 - p) ^ (m - j) * (-r) ^ j * t ^ j +
            (Nat.choose m (j - 1) : ℝ) * ((1 - p) * (1 - p) ^ (m - j)) * (-r) ^ j * t ^ j
          = ((Nat.choose m j : ℝ) + (Nat.choose m (j - 1) : ℝ) * (1 - p)) *
              (1 - p) ^ (m - j) * (-r) ^ j * t ^ j := by ring
        _ = ((Nat.choose (m + 1) j : ℝ) - p * (Nat.choose m (j - 1) : ℝ)) *
              (1 - p) ^ (m - j) * (-r) ^ j * t ^ j := by rw [hchoose]

/-- Reindexed occupancy probability formula $g_1(i + k, k) = c_i(k)$ for $k \ge 1$ and $i \ge 0$,
obtained by convolving $(1 - r t)(1 - p - r t)^{k-1}$ with $q / (1 - (1 - q) t)^{k+1}$. -/
theorem twoState_occupancyProb_one_add {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 (i + k) k =
      q * (1 - p) ^ ((k : ℤ) - 1 - (i : ℤ)) *
        ∑ j ∈ Finset.Icc 0 (min i k),
          (Nat.choose k j : ℝ) * (Nat.choose (k + (i - j)) (i - j) : ℝ) *
            (1 - (j : ℝ) / (k : ℝ) * p) *
            (1 - p) ^ (i - j) * (1 - q) ^ (i - j) * (-(1 - p - q)) ^ j := by
  have hp1 : 1 - p ≠ 0 := by linarith [hp.2]
  let r := 1 - p - q
  let b : ℕ → ℝ := fun m ↦ (Nat.choose (k + m) m : ℝ) * q * (1 - q) ^ m
  let c : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.Icc 0 (min m k), twoStatePolyCoeff p r k j * b (m - j)
  have hc_eq : occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 (i + k) k = c i := by
    refine eq_of_hasSum_pow_Ioo
      (f := fun t ↦ occupancyGenFun (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 t k)
      (fun t ht ↦ hasSum_occupancyGenFun_add (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 ht k)
      (fun t ht ↦ ?_) i
    have h1qt : |(1 - q) * t| < 1 := by
      rw [abs_mul, abs_of_pos (by linarith [hq.2] : 0 < 1 - q)]
      have ht0 : 0 ≤ |t| := abs_nonneg t
      nlinarith [hq.1, hq.2, ht, ht0]
    have hb_sum : HasSum (fun m : ℕ ↦ b m * t ^ m) (q / (1 - (1 - q) * t) ^ (k + 1)) := by
      have hnb := (hasSum_negBinomial (Nat.le_add_left 1 k) h1qt).mul_left q
      rw [mul_one_div] at hnb
      refine hnb.congr_fun fun m ↦ ?_
      have hidx : k + 1 + m - 1 = k + m := by omega
      simp only [b, hidx, mul_pow]
      ring
    have hconv := hasSum_poly_mul_pow_series (twoStatePolyCoeff p r k) b k hb_sum
    rw [← twoState_poly_expansion hp1 r t hk] at hconv
    rw [twoState_occupancyGenFun_one_pos hp hq ht hk]
    convert hconv using 1
    dsimp only [r]
    ring
  rw [hc_eq]
  simp only [c, b, twoStatePolyCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := le_trans (Finset.mem_Icc.mp hj).2 (Nat.min_le_left i k)
  have hzpow : (1 - p) ^ ((k : ℤ) - 1 - (i : ℤ)) * (1 - p) ^ (i - j) =
      (1 - p) ^ ((k : ℤ) - 1 - (j : ℤ)) := by
    rw [← zpow_natCast (1 - p) (i - j), ← zpow_add₀ hp1]
    congr 1
    omega
  calc (Nat.choose k j : ℝ) * (1 - (j : ℝ) / (k : ℝ) * p) *
        (1 - p) ^ ((k : ℤ) - 1 - (j : ℤ)) * (-r) ^ j *
        ((Nat.choose (k + (i - j)) (i - j) : ℝ) * q * (1 - q) ^ (i - j))
      = q * ((1 - p) ^ ((k : ℤ) - 1 - (i : ℤ)) * (1 - p) ^ (i - j)) *
          ((Nat.choose k j : ℝ) * (Nat.choose (k + (i - j)) (i - j) : ℝ) *
            (1 - (j : ℝ) / (k : ℝ) * p) * (1 - q) ^ (i - j) * (-r) ^ j) := by
        rw [hzpow]; ring
    _ = q * (1 - p) ^ ((k : ℤ) - 1 - (i : ℤ)) *
          ((Nat.choose k j : ℝ) * (Nat.choose (k + (i - j)) (i - j) : ℝ) *
            (1 - (j : ℝ) / (k : ℝ) * p) *
            (1 - p) ^ (i - j) * (1 - q) ^ (i - j) * (-(1 - p - q)) ^ j) := by
        dsimp only [r]; ring

end PowerSeriesInversion

/-! ### 4. State-relabeling and complement symmetries -/

section StateRelabeling

private def swapFin2MeasurableEquiv : Fin 2 ≃ᵐ Fin 2 where
  toEquiv := Equiv.swap 0 1
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

private lemma swapFin2MeasurableEquiv_apply (i : Fin 2) :
    swapFin2MeasurableEquiv i = 1 - i := by
  revert i
  refine fin2_cases ?_ ?_ <;> decide

private lemma swapFin2MeasurableEquiv_preimage_zero :
    swapFin2MeasurableEquiv ⁻¹' ({(0 : Fin 2)} : Set (Fin 2)) = {(1 : Fin 2)} := by
  ext j
  simp only [mem_preimage, mem_singleton_iff, swapFin2MeasurableEquiv_apply]
  revert j
  refine fin2_cases ?_ ?_ <;> decide

private lemma map_twoStateKernel_swapFin2 {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (s : Fin 2) :
    (twoStateKernel p q hp hq s).map swapFin2MeasurableEquiv =
      twoStateKernel q p hq hp (swapFin2MeasurableEquiv s) := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.map_apply swapFin2MeasurableEquiv.measurable (measurableSet_singleton a)]
  have hpre : swapFin2MeasurableEquiv ⁻¹' ({a} : Set (Fin 2)) =
      {swapFin2MeasurableEquiv.symm a} := by
    ext x
    simp [MeasurableEquiv.eq_symm_apply]
  rw [hpre, twoStateKernel_def, twoStateKernel_def]
  refine (Kernel.transitionKernelOfMatrix_apply_singleton (twoStateMatrix p q) s
    (swapFin2MeasurableEquiv.symm a)).trans ?_
  refine (?_ : ENNReal.ofReal (twoStateMatrix p q s (swapFin2MeasurableEquiv.symm a)) =
    ENNReal.ofReal (twoStateMatrix q p (swapFin2MeasurableEquiv s) a)).trans
    (Kernel.transitionKernelOfMatrix_apply_singleton (twoStateMatrix q p)
      (swapFin2MeasurableEquiv s) a).symm
  congr 1
  revert s a
  refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_) <;> simp [swapFin2MeasurableEquiv]

/-- State-relabeling symmetry: the occupancy distribution of state `1` from initial state `i` for
parameters `(p, q)` equals the occupancy distribution of state `0` from initial state `1 - i` for
swapped parameters `(q, p)`. -/
theorem twoState_occupancyProb_stateOne_eq_swap {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (i : Fin 2) (n k : ℕ) :
    occupancyProb (twoStateKernel p q hp hq) {(1 : Fin 2)} i n k =
      occupancyProb (twoStateKernel q p hq hp) {(0 : Fin 2)} (1 - i) n k := by
  rw [← swapFin2MeasurableEquiv_preimage_zero,
    occupancyProb_preimage_measurableEquiv (twoStateKernel p q hp hq) (twoStateKernel q p hq hp)
      swapFin2MeasurableEquiv (map_twoStateKernel_swapFin2 hp hq) {(0 : Fin 2)} i n k,
    swapFin2MeasurableEquiv_apply]

/-- Combined complement and state-relabeling symmetry: for $k \le n$, the state-`0` occupancy
probability from initial state `0` with parameters `(p, q)` equals the state-`0` occupancy
probability at count `n - k` from initial state `1` with swapped parameters `(q, p)`:
$$g_0^{(p, q)}(n, k) = g_1^{(q, p)}(n, n - k).$$ -/
theorem twoState_occupancyProb_zero_eq_swap_one {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) {n k : ℕ} (hk : k ≤ n) :
    occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 n k =
      occupancyProb (twoStateKernel q p hq hp) {(0 : Fin 2)} 1 n (n - k) := by
  have hsub : n - (n - k) = k := Nat.sub_sub_self hk
  conv_lhs =>
    rw [← hsub,
      ← occupancyProb_compl (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 (Nat.sub_le n k)]
  rw [compl_singleton_zero_fin2, twoState_occupancyProb_stateOne_eq_swap hp hq 0 n (n - k)]
  simp

end StateRelabeling

/-! ### 5. Main closed-form occupancy distributions -/

section MainTheorem

/-- Reindexed binomial occupancy distribution in the independent case $p + q = 1$: for both initial
states $i \in \{0, 1\}$ and all $m, k \ge 0$,
$$g_i(m + k, k) = \binom{k + m}{m} q^k p^m.$$ -/
theorem twoState_occupancyProb_add_of_add_eq_one {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hpq : p + q = 1)
    (i : Fin 2) (m k : ℕ) :
    occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} i (m + k) k =
      (Nat.choose (k + m) m : ℝ) * q ^ k * p ^ m := by
  refine eq_of_hasSum_pow_Ioo
    (v := fun j ↦ (Nat.choose (k + j) j : ℝ) * q ^ k * p ^ j)
    (f := fun t ↦ occupancyGenFun (twoStateKernel p q hp hq) {(0 : Fin 2)} i t k)
    (fun t ht ↦ hasSum_occupancyGenFun_add (twoStateKernel p q hp hq) {(0 : Fin 2)} i ht k)
    (fun t ht ↦ ?_) m
  rw [twoState_occupancyGenFun_of_add_eq_one hp hq hpq ht i k]
  have hpt : |p * t| < 1 := by
    rw [abs_mul, abs_of_pos hp.1]
    have ht0 : 0 ≤ |t| := abs_nonneg t
    nlinarith [hp.1, hp.2, ht, ht0]
  have hnb := (hasSum_negBinomial (Nat.le_add_left 1 k) hpt).mul_left (q ^ k)
  rw [mul_one_div] at hnb
  refine hnb.congr_fun fun j ↦ ?_
  have hidx : k + 1 + j - 1 = k + j := by omega
  rw [hidx, mul_pow]
  ring

/-- **Independent case ($p + q = 1$)**: for both initial states $i \in \{0, 1\}$ and
$0 \le k \le n$,
$$g_i(n, k) = \binom{n}{k} q^k p^{n - k}.$$ -/
theorem twoState_occupancyProb_of_add_eq_one {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hpq : p + q = 1)
    (i : Fin 2) {n k : ℕ} (hk : k ≤ n) :
    occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} i n k =
      (Nat.choose n k : ℝ) * q ^ k * p ^ (n - k) := by
  have h := twoState_occupancyProb_add_of_add_eq_one hp hq hpq i (n - k) k
  rw [Nat.sub_add_cancel hk, Nat.add_sub_cancel' hk, Nat.choose_symm hk] at h
  exact h

/-- **Initial state `1`, boundary $k = 0$**: for all $n \ge 0$,
$$g_1(n, 0) = (1 - q)^n.$$ -/
theorem twoState_occupancyProb_one_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (n : ℕ) :
    occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 n 0 = (1 - q) ^ n := by
  have h := eq_of_hasSum_pow_Ioo
    (f := fun t ↦ occupancyGenFun (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 t 0)
    (fun t ht ↦ hasSum_occupancyGenFun_add (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 ht 0)
    (fun t ht ↦ by
      rw [twoState_occupancyGenFun_one_zero hp hq ht, one_div]
      have h1qt : |(1 - q) * t| < 1 := by
        rw [abs_mul, abs_of_pos (by linarith [hq.2] : 0 < 1 - q)]
        have ht0 : 0 ≤ |t| := abs_nonneg t
        nlinarith [hq.1, hq.2, ht, ht0]
      exact (hasSum_geometric_of_abs_lt_one h1qt).congr_fun fun m ↦ by rw [mul_pow]) n
  simpa using h

/-- **Initial state `0`, boundary $k = 0$ for $n \ge 1$**:
$$g_0(n, 0) = p (1 - q)^{n - 1}.$$ -/
theorem twoState_occupancyProb_zero_zero_pos {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n) :
    occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 n 0 =
      p * (1 - q) ^ (n - 1) := by
  let u : ℕ → ℝ := fun m ↦ if m = 0 then 1 else p * (1 - q) ^ (m - 1)
  have h := eq_of_hasSum_pow_Ioo
    (f := fun t ↦ occupancyGenFun (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 t 0)
    (fun t ht ↦ hasSum_occupancyGenFun_add (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 ht 0)
    (fun t ht ↦ by
      rw [twoState_occupancyGenFun_zero_zero hp hq ht]
      have hden := one_sub_one_sub_mul_ne_zero hq ht
      have h1qt : |(1 - q) * t| < 1 := by
        rw [abs_mul, abs_of_pos (by linarith [hq.2] : 0 < 1 - q)]
        have ht0 : 0 ≤ |t| := abs_nonneg t
        nlinarith [hq.1, hq.2, ht, ht0]
      rw [← hasSum_nat_add_iff' 1]
      have h0 : ∑ i ∈ Finset.range 1, u i * t ^ i = 1 := by simp [u]
      have hrhs : (1 - (1 - p - q) * t) / (1 - (1 - q) * t) - 1 =
          p * t * (1 - (1 - q) * t)⁻¹ := by
        rw [← div_eq_mul_inv, div_sub_one hden]
        congr 1
        ring
      rw [h0, hrhs]
      refine ((hasSum_geometric_of_abs_lt_one h1qt).mul_left (p * t)).congr_fun fun m ↦ ?_
      simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        mul_pow, pow_succ]
      ring) n
  have hn0 : n ≠ 0 := by omega
  simpa [u, hn0] using h

/-- **Initial state `1`, general $1 \le k \le n$**: for $n \ge 1$ and $1 \le k \le n$, with
$r = 1 - p - q$,
$$g_1(n, k) = q (1 - p)^{2 k - 1 - n} \sum_{j = 0}^{\min\{k, n - k\}}
  \binom{k}{j} \binom{n - j}{n - k - j} \left(1 - \frac{j}{k} p\right)
  (1 - p)^{n - k - j} (1 - q)^{n - k - j} (-r)^j.$$ -/
theorem twoState_occupancyProb_one {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 n k =
      q * (1 - p) ^ (2 * (k : ℤ) - 1 - (n : ℤ)) *
        ∑ j ∈ Finset.Icc 0 (min k (n - k)),
          (Nat.choose k j : ℝ) * (Nat.choose (n - j) (n - k - j) : ℝ) *
            (1 - (j : ℝ) / (k : ℝ) * p) *
            (1 - p) ^ (n - k - j) * (1 - q) ^ (n - k - j) * (-(1 - p - q)) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have h := twoState_occupancyProb_one_add hp hq hk1 (m + 1 - k)
  rw [Nat.sub_add_cancel hkn, Nat.min_comm (m + 1 - k) k] at h
  have hexp : (k : ℤ) - 1 - ((m + 1 - k : ℕ) : ℤ) = 2 * (k : ℤ) - 1 - ((m + 1 : ℕ) : ℤ) := by omega
  rw [h, hexp]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjnk : j ≤ m + 1 - k := le_trans (Finset.mem_Icc.mp hj).2 (Nat.min_le_right k (m + 1 - k))
  have htop : k + (m + 1 - k - j) = m + 1 - j := by omega
  rw [htop]

/-- **Initial state `0`, boundary $k = n$**: for all $n \ge 0$,
$$g_0(n, n) = (1 - p)^n.$$ -/
theorem twoState_occupancyProb_zero_self {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (n : ℕ) :
    occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 n n = (1 - p) ^ n := by
  rw [twoState_occupancyProb_zero_eq_swap_one hp hq le_rfl, Nat.sub_self,
    twoState_occupancyProb_one_zero hq hp n]

/-- **Initial state `0`, general $0 \le k \le n - 1$**: for $n \ge 1$ and $0 \le k \le n - 1$,
with $r = 1 - p - q$,
$$g_0(n, k) = p (1 - q)^{n - (2 k + 1)} \sum_{j = 0}^{\min\{k, n - k\}}
  \binom{n - k}{j} \binom{n - j}{k - j} \left(1 - \frac{j}{n - k} q\right)
  (1 - q)^{k - j} (1 - p)^{k - j} (-r)^j.$$ -/
theorem twoState_occupancyProb_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 n k =
      p * (1 - q) ^ ((n : ℤ) - (2 * (k : ℤ) + 1)) *
        ∑ j ∈ Finset.Icc 0 (min k (n - k)),
          (Nat.choose (n - k) j : ℝ) * (Nat.choose (n - j) (k - j) : ℝ) *
            (1 - (j : ℝ) / ((n : ℝ) - (k : ℝ)) * q) *
            (1 - q) ^ (k - j) * (1 - p) ^ (k - j) * (-(1 - p - q)) ^ j := by
  have hkn : k ≤ n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hnkn : n - k ≤ n := Nat.sub_le n k
  rw [twoState_occupancyProb_zero_eq_swap_one hp hq hkn,
    twoState_occupancyProb_one hq hp hn hnk1 hnkn]
  have hexp : 2 * ((n - k : ℕ) : ℤ) - 1 - (n : ℤ) = (n : ℤ) - (2 * (k : ℤ) + 1) := by omega
  have hsub : n - (n - k) = k := Nat.sub_sub_self hkn
  rw [hexp, hsub, Nat.min_comm (n - k) k]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_sub hkn]
  ring

/-- Complete closed-form state-`0` occupancy distribution for the two-state Markov chain,
combining the independent specialization ($p + q = 1$), both boundary cases $g_0(n, n) = (1 - p)^n$
and $g_1(n, 0) = (1 - q)^n$, and the closed finite sums for $g_0(n, k)$ ($0 \le k \le n - 1$) and
$g_1(n, k)$ ($1 \le k \le n$). -/
theorem twoState_occupancyProb_theorem1 {p q : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    (p + q = 1 → ∀ (i : Fin 2) {n k : ℕ}, k ≤ n →
      occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} i n k =
        (Nat.choose n k : ℝ) * q ^ k * p ^ (n - k)) ∧
    (∀ n : ℕ, occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 n n = (1 - p) ^ n) ∧
    (∀ {n k : ℕ}, 1 ≤ n → k ≤ n - 1 →
      occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 0 n k =
        p * (1 - q) ^ ((n : ℤ) - (2 * (k : ℤ) + 1)) *
          ∑ j ∈ Finset.Icc 0 (min k (n - k)),
            (Nat.choose (n - k) j : ℝ) * (Nat.choose (n - j) (k - j) : ℝ) *
              (1 - (j : ℝ) / ((n : ℝ) - (k : ℝ)) * q) *
              (1 - q) ^ (k - j) * (1 - p) ^ (k - j) * (-(1 - p - q)) ^ j) ∧
    (∀ n : ℕ, occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 n 0 = (1 - q) ^ n) ∧
    (∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k → k ≤ n →
      occupancyProb (twoStateKernel p q hp hq) {(0 : Fin 2)} 1 n k =
        q * (1 - p) ^ (2 * (k : ℤ) - 1 - (n : ℤ)) *
          ∑ j ∈ Finset.Icc 0 (min k (n - k)),
            (Nat.choose k j : ℝ) * (Nat.choose (n - j) (n - k - j) : ℝ) *
              (1 - (j : ℝ) / (k : ℝ) * p) *
              (1 - p) ^ (n - k - j) * (1 - q) ^ (n - k - j) * (-(1 - p - q)) ^ j) :=
  ⟨fun hpq i _ _ hk ↦ twoState_occupancyProb_of_add_eq_one hp hq hpq i hk,
   twoState_occupancyProb_zero_self hp hq,
   fun hn hk ↦ twoState_occupancyProb_zero hp hq hn hk,
   twoState_occupancyProb_one_zero hp hq,
   fun hn hk1 hkn ↦ twoState_occupancyProb_one hp hq hn hk1 hkn⟩

end MainTheorem

/-! ### 6. Concrete intended-domain benchmarks -/

section Benchmarks

/-- Non-degenerate non-independent benchmark at $(p, q) = (1/4, 1/2)$ ($p + q = 3/4 \ne 1$,
$r = 1/4$) and horizon $n = 2$, verifying all six conditional occupancy probabilities
$g_i(2, k)$ ($i \in \{0, 1\}$, $k \in \{0, 1, 2\}$) against exact path probabilities. -/
theorem twoState_occupancyProb_benchmark_quarter_half :
    ((1 / 4 : ℝ) + (1 / 2 : ℝ) ≠ 1) ∧
    occupancyProb (twoStateKernel (1 / 4) (1 / 2) (by norm_num) (by norm_num))
      {(0 : Fin 2)} 0 2 0 = 1 / 8 ∧
    occupancyProb (twoStateKernel (1 / 4) (1 / 2) (by norm_num) (by norm_num))
      {(0 : Fin 2)} 0 2 1 = 5 / 16 ∧
    occupancyProb (twoStateKernel (1 / 4) (1 / 2) (by norm_num) (by norm_num))
      {(0 : Fin 2)} 0 2 2 = 9 / 16 ∧
    occupancyProb (twoStateKernel (1 / 4) (1 / 2) (by norm_num) (by norm_num))
      {(0 : Fin 2)} 1 2 0 = 1 / 4 ∧
    occupancyProb (twoStateKernel (1 / 4) (1 / 2) (by norm_num) (by norm_num))
      {(0 : Fin 2)} 1 2 1 = 3 / 8 ∧
    occupancyProb (twoStateKernel (1 / 4) (1 / 2) (by norm_num) (by norm_num))
      {(0 : Fin 2)} 1 2 2 = 3 / 8 := by
  have hp : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hq : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hIcc00 : (Finset.Icc 0 0 : Finset ℕ) = {0} := rfl
  have hIcc01 : (Finset.Icc 0 1 : Finset ℕ) = {0, 1} := rfl
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [twoState_occupancyProb_zero hp hq (by omega) (by omega)]
    norm_num [hIcc00]
  · rw [twoState_occupancyProb_zero hp hq (by omega) (by omega)]
    simp only [Nat.min_self, hIcc01]
    rw [Finset.sum_pair (by decide)]
    norm_num
  · rw [twoState_occupancyProb_zero_self hp hq 2]
    norm_num
  · rw [twoState_occupancyProb_one_zero hp hq 2]
    norm_num
  · rw [twoState_occupancyProb_one hp hq (by omega) (by omega) (by omega)]
    simp only [Nat.min_self, hIcc01]
    rw [Finset.sum_pair (by decide)]
    norm_num
  · rw [twoState_occupancyProb_one hp hq (by omega) (by omega) (by omega)]
    simp only [Nat.sub_self, Nat.min_zero, hIcc00]
    norm_num

/-- Non-degenerate independent-chain benchmark at $(p, q) = (1/3, 2/3)$ ($p + q = 1$) and horizon
$n = 2$, verifying the binomial occupancy distribution $(1/9, 4/9, 4/9)$ from both states. -/
theorem twoState_occupancyProb_benchmark_third_two_thirds (i : Fin 2) :
    occupancyProb (twoStateKernel (1 / 3) (2 / 3) (by norm_num) (by norm_num))
      {(0 : Fin 2)} i 2 0 = 1 / 9 ∧
    occupancyProb (twoStateKernel (1 / 3) (2 / 3) (by norm_num) (by norm_num))
      {(0 : Fin 2)} i 2 1 = 4 / 9 ∧
    occupancyProb (twoStateKernel (1 / 3) (2 / 3) (by norm_num) (by norm_num))
      {(0 : Fin 2)} i 2 2 = 4 / 9 := by
  have hp : (1 / 3 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hq : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hpq : (1 / 3 : ℝ) + (2 / 3 : ℝ) = 1 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [twoState_occupancyProb_of_add_eq_one hp hq hpq i (by omega)]
    norm_num
  · rw [twoState_occupancyProb_of_add_eq_one hp hq hpq i (by omega)]
    norm_num
  · rw [twoState_occupancyProb_of_add_eq_one hp hq hpq i (by omega)]
    norm_num

end Benchmarks

end Papers.arxiv_2503_17647
