module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Quantum
   Knizhnik-Zamolodchikov Equations and Integrability of Quantum Field Theories with
   Time-dependent Interaction Strength", arXiv:2510.14764 (v1),
   https://arxiv.org/abs/2510.14764. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.XXXSpinChain
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Time-Dependent SU(2) Gross-Neveu Model: Definitions, Symmetries, and S-Matrices

Formalization of the model setup, coordinates, conserved charges, global symmetries, and
two-particle S-matrices from Sections 1 and 2.1-2.2 of P. R. Pasnoori, *Quantum
Knizhnik-Zamolodchikov Equations and Integrability of Quantum Field Theories with Time-dependent
Interaction Strength* (`arXiv:2510.14764v1`).

## Main declarations

- `Papers.«arxiv-2510.14764».Chirality`, `leftCount`, `rightCount`, `chiralityOf`,
  `leftCount_add_rightCount`, `leftCount_chiralityOf`, `rightCount_chiralityOf`:
  fermion chirality labels and canonical `(N_L, N_R)` particle ordering.
- `Papers.«arxiv-2510.14764».heaviside`, `intervalCutoff`, `lightConeR`, `lightConeL`,
  `dtPlusDx`, `dtMinusDx`, `dtPlusDx_comp_lightConeR`, `dtMinusDx_comp_lightConeL`:
  symmetric Heaviside step function, periodic interval cutoff, light-cone coordinates, and
  chiral derivative operators.
- `Papers.«arxiv-2510.14764».gnKineticAction`, `gnExchangeOp`, `gnExchangeKernel`,
  `chiralSector`, `gnExchangeFockOp`, `gnExchangeFockOp_mem_chiralSector`,
  `commute_gnExchangeOp_totalSpinX`, `commute_gnExchangeOp_totalSpinY`,
  `commute_gnExchangeOp_totalSpinZ`, `commute_gnExchangeOp_globalSpinFlipOp`:
  first-quantized Gross-Neveu operators, `(N_L, N_R)` sector conservation, and global
  $\mathrm{SU}(2)$ and $\mathbb{Z}_2$ symmetries.
- `Papers.«arxiv-2510.14764».gnCouplingParam`, `gnPhaseFactor`, `gnPhaseCircle`, `gnSMatrix`,
  `sameChiralitySMatrix`, `gnPhaseFactor_eq_cayley`, `gnSMatrix_eq_cayleyExchangeOp`,
  `gnSMatrix_eq_xxxRMatrix`, `sameChiralitySMatrix_eq_xxxRMatrix`, `gnSMatrix_mul_inv`,
  `gnSMatrix_unitarity`, `sameChiralitySMatrix_mul_swap`, `norm_gnSMatrix_apply`,
  `norm_sameChiralitySMatrix_real_apply`: opposite-chirality and same-chirality S-matrices,
  Cayley and XXX $R$-matrix identifications, and unitarity.

## Source correspondence

- `arXivversion.tex` (`arXiv:2510.14764v1`):
  - Section 1 (`eq:Hamiltonian` L131, `eq:pbc` L136, `eq:number` L138, `eq:Spin` L144, L147):
    `Chirality`, `leftCount`, `rightCount`, `chiralityOf`, `chiralSector`, `gnKineticAction`,
    `gnExchangeOp`, `gnExchangeKernel`, `gnExchangeFockOp`, `gnExchangeFockOp_mem_chiralSector`,
    `commute_gnExchangeOp_totalSpin*`, `commute_gnExchangeOp_globalSpinFlipOp`.
  - Section 2.1 (`eq:1pse` L191, `eq:1pansatz` L194, L195-L197): `heaviside`,
    `intervalCutoff`, `lightConeR`, `lightConeL`, `dtPlusDx`, `dtMinusDx`,
    `dtPlusDx_comp_lightConeR`, `dtMinusDx_comp_lightConeL`.
  - Section 2.2 (`eq:smatlr` L223): `gnCouplingParam`, `gnPhaseFactor`, `gnPhaseCircle`,
    `gnSMatrix`, `gnPhaseFactor_eq_cayley`, `norm_gnPhaseFactor_real`,
    `gnSMatrix_eq_cayleyExchangeOp`, `gnSMatrix_eq_xxxRMatrix`, `gnSMatrix_mul_inv`,
    `gnSMatrix_unitarity`, `norm_gnSMatrix_apply`.
  - Section 2.3 (`eq:intconst` L271, `eq:smatll` L285): `sameChiralitySMatrix`,
    `sameChiralitySMatrix_eq_xxxRMatrix`, `sameChiralitySMatrix_mul_swap`,
    `norm_sameChiralitySMatrix_real_apply`.

## Formalization notes

No discrepancies in the definitions and identities of this module (`gnExchangeKernel` uses the
`2 * g(t)` exchange coupling from `eq:Hamiltonian`, L131, consistent with `eq:smatlr`, L223).
-/

public section

namespace Papers.arxiv_2510_14764

open QuantumInformation XXXSpinChain
open scoped BigOperators InnerProductSpace Topology

section CoordinatesAndStep

/-- Fermion chirality label in the $1+1$-dimensional Gross-Neveu model (`arXiv:2510.14764v1`,
Section 1). -/
inductive Chirality : Type
  /-- Left-moving fermion chirality ($\chi = L$ or $-$). -/
  | left
  /-- Right-moving fermion chirality ($\chi = R$ or $+$). -/
  | right
  deriving DecidableEq, Repr

/-- Velocity / chiral sign associated with a `Chirality`: `-1` for left movers and `+1` for right
movers (`eq:1pse`, `eq:senp`). -/
def chiralitySign : Chirality → ℝ
  | .left => -1
  | .right => 1

lemma chiralitySign_def (c : Chirality) :
    chiralitySign c = match c with | .left => -1 | .right => 1 := by rfl

@[simp] lemma chiralitySign_left : chiralitySign .left = -1 := by rfl
@[simp] lemma chiralitySign_right : chiralitySign .right = 1 := by rfl

/-- Number of left-moving particles in a chirality configuration `χ : Fin N → Chirality`. -/
def leftCount {N : ℕ} (χ : Fin N → Chirality) : ℕ :=
  (Finset.univ.filter fun i ↦ χ i = .left).card

lemma leftCount_def {N : ℕ} (χ : Fin N → Chirality) :
    leftCount χ = (Finset.univ.filter fun i ↦ χ i = .left).card := by rfl

/-- Number of right-moving particles in a chirality configuration `χ : Fin N → Chirality`. -/
def rightCount {N : ℕ} (χ : Fin N → Chirality) : ℕ :=
  (Finset.univ.filter fun i ↦ χ i = .right).card

lemma rightCount_def {N : ℕ} (χ : Fin N → Chirality) :
    rightCount χ = (Finset.univ.filter fun i ↦ χ i = .right).card := by rfl

/-- Total particle count decomposition $N = N_L + N_R$ (`arXiv:2510.14764v1`, L139). -/
theorem leftCount_add_rightCount {N : ℕ} (χ : Fin N → Chirality) :
    leftCount χ + rightCount χ = N := by
  rw [leftCount_def, rightCount_def]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin N ↦ χ i = .left)
      (Finset.univ.filter fun i : Fin N ↦ χ i = .right) := by
    rw [Finset.disjoint_filter]
    intro i _ hL hR
    rw [hL] at hR
    cases hR
  have hunion : (Finset.univ.filter fun i : Fin N ↦ χ i = .left) ∪
      (Finset.univ.filter fun i : Fin N ↦ χ i = .right) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases χ i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Canonical particle chirality ordering placing the first $N_L$ particles in the left-moving
sector and the remaining $N - N_L$ particles in the right-moving sector (`arXiv:2510.14764v1`,
L339). -/
def chiralityOf (N_L N : ℕ) (j : Fin N) : Chirality :=
  if j.1 < N_L then .left else .right

lemma chiralityOf_def (N_L N : ℕ) (j : Fin N) :
    chiralityOf N_L N j = if j.1 < N_L then .left else .right := by rfl

@[simp] lemma chiralityOf_of_lt {N_L N : ℕ} {j : Fin N} (hj : j.1 < N_L) :
    chiralityOf N_L N j = .left := by simp [chiralityOf_def, hj]

@[simp] lemma chiralityOf_of_le {N_L N : ℕ} {j : Fin N} (hj : N_L ≤ j.1) :
    chiralityOf N_L N j = .right := by simp [chiralityOf_def, Nat.not_lt.mpr hj]

/-- Characterization of left-moving indices under `chiralityOf`. -/
lemma chiralityOf_eq_left_iff {N_L N : ℕ} (j : Fin N) :
    chiralityOf N_L N j = .left ↔ j.1 < N_L := by
  rw [chiralityOf_def]; split_ifs with h <;> simp [h]

/-- Characterization of right-moving indices under `chiralityOf`. -/
lemma chiralityOf_eq_right_iff {N_L N : ℕ} (j : Fin N) :
    chiralityOf N_L N j = .right ↔ N_L ≤ j.1 := by
  rw [chiralityOf_def]; split_ifs with h <;> simp <;> omega

/-- For $N_L \le N$, the canonical chirality ordering `chiralityOf N_L N` has $N_L$ left movers. -/
theorem leftCount_chiralityOf {N_L N : ℕ} (hN : N_L ≤ N) :
    leftCount (chiralityOf N_L N) = N_L := by
  rw [leftCount_def]
  have hcard : (Finset.univ.filter fun i : Fin N ↦ chiralityOf N_L N i = .left).card =
      (Finset.univ : Finset (Fin N_L)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, (chiralityOf_eq_left_iff i).mp
        (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ hab ↦ Fin.ext (Fin.mk.inj hab)) fun b _ ↦
        ⟨Fin.castLE hN b, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, chiralityOf_eq_left_iff,
      Fin.val_castLE, b.isLt]
  simpa using hcard

/-- For $N_L \le N$, the canonical chirality ordering `chiralityOf N_L N` has $N - N_L$ right
movers. -/
theorem rightCount_chiralityOf {N_L N : ℕ} (hN : N_L ≤ N) :
    rightCount (chiralityOf N_L N) = N - N_L := by
  have hsum := leftCount_add_rightCount (chiralityOf N_L N)
  rw [leftCount_chiralityOf hN] at hsum
  omega

/-- Symmetric Heaviside step function $\theta(x)$ taking values $1$ for $x > 0$, $1/2$ at $x = 0$,
and $0$ for $x < 0$ (`arXiv:2510.14764v1`, L195). -/
noncomputable def heaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x = 0 then 1 / 2 else 0

lemma heaviside_def (x : ℝ) :
    heaviside x = if 0 < x then 1 else if x = 0 then 1 / 2 else 0 := by rfl

@[simp] theorem heaviside_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := by
  simp [heaviside_def, hx]

@[simp] theorem heaviside_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 := by
  simp [heaviside_def, hx.not_gt, hx.ne]

@[simp] theorem heaviside_zero : heaviside 0 = 1 / 2 := by
  simp [heaviside_def]

@[simp] theorem heaviside_add_neg (x : ℝ) : heaviside x + heaviside (-x) = 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [heaviside_neg hx, heaviside_pos (neg_pos.mpr hx), zero_add]
  · rw [neg_zero, heaviside_zero]; norm_num
  · rw [heaviside_pos hx, heaviside_neg (neg_neg_of_pos hx), add_zero]

/-- Nonnegativity of `heaviside`. -/
theorem heaviside_nonneg (x : ℝ) : 0 ≤ heaviside x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [heaviside_neg hx]
  · rw [heaviside_zero]; norm_num
  · rw [heaviside_pos hx]; norm_num

/-- Upper bound `heaviside x ≤ 1`. -/
theorem heaviside_le_one (x : ℝ) : heaviside x ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [heaviside_neg hx]; norm_num
  · rw [heaviside_zero]; norm_num
  · rw [heaviside_pos hx]

/-- On $(0, \infty)$, `heaviside` is locally constant $1$ and has derivative $0$. -/
theorem hasDerivAt_heaviside_pos {x : ℝ} (hx : 0 < x) : HasDerivAt heaviside 0 x := by
  refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact heaviside_pos hy

/-- On $(-\infty, 0)$, `heaviside` is locally constant $0$ and has derivative $0$. -/
theorem hasDerivAt_heaviside_neg {x : ℝ} (hx : x < 0) : HasDerivAt heaviside 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hx] with y hy
  exact heaviside_neg hy

/-- Periodic-interval spatial cutoff $\theta(x)\theta(L - x)$ on $[0, L]$ (`eq:1pansatz`,
`eq:2pwf`, `eq:3pwf`). -/
noncomputable def intervalCutoff (L x : ℝ) : ℝ :=
  heaviside x * heaviside (L - x)

lemma intervalCutoff_def (L x : ℝ) :
    intervalCutoff L x = heaviside x * heaviside (L - x) := by rfl

/-- In the open interval $(0, L)$, `intervalCutoff L x = 1`. -/
theorem intervalCutoff_eq_one {L x : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    intervalCutoff L x = 1 := by
  rw [intervalCutoff_def, heaviside_pos hx0, heaviside_pos (sub_pos.mpr hxL), mul_one]

/-- For $x < 0$, `intervalCutoff L x = 0`. -/
theorem intervalCutoff_eq_zero_of_lt {L x : ℝ} (hx : x < 0) :
    intervalCutoff L x = 0 := by
  rw [intervalCutoff_def, heaviside_neg hx, zero_mul]

/-- For $x > L$, `intervalCutoff L x = 0`. -/
theorem intervalCutoff_eq_zero_of_gt {L x : ℝ} (hx : L < x) :
    intervalCutoff L x = 0 := by
  rw [intervalCutoff_def, heaviside_neg (sub_neg.mpr hx), mul_zero]

/-- In $(0, L)$, `intervalCutoff L` is locally constant $1$ and has derivative $0$. -/
theorem hasDerivAt_intervalCutoff_Ioo {L x : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    HasDerivAt (intervalCutoff L) 0 x := by
  refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx0 hxL] with y hy
  exact intervalCutoff_eq_one hy.1 hy.2

/-- Right-moving light-cone coordinate $z = x - t$ (`arXiv:2510.14764v1`, L195). -/
def lightConeR (x t : ℝ) : ℝ := x - t

@[simp, grind =] lemma lightConeR_apply (x t : ℝ) : lightConeR x t = x - t := by rfl

/-- Left-moving light-cone coordinate $\bar{z} = x + t$ (`arXiv:2510.14764v1`, L195). -/
def lightConeL (x t : ℝ) : ℝ := x + t

@[simp, grind =] lemma lightConeL_apply (x t : ℝ) : lightConeL x t = x + t := by rfl

lemma lightConeR_add_left (x L t : ℝ) : lightConeR (x + L) t = lightConeR x t + L := by
  simp only [lightConeR_apply]; ring

lemma lightConeL_add_left (x L t : ℝ) : lightConeL (x + L) t = lightConeL x t + L := by
  simp only [lightConeL_apply]; ring

lemma lightConeL_sub_lightConeR (x t : ℝ) : lightConeL x t - lightConeR x t = 2 * t := by
  simp only [lightConeL_apply, lightConeR_apply]; ring

/-- Periodic boundary relation for a periodic right-moving amplitude under spatial shift by $L$. -/
theorem periodic_comp_lightConeR {E : Type*} {f : ℝ → E} {L : ℝ} (hf : Function.Periodic f L)
    (x t : ℝ) : f (lightConeR (x + L) t) = f (lightConeR x t) := by
  rw [lightConeR_add_left, hf]

/-- Periodic boundary relation for a periodic left-moving amplitude under spatial shift by $L$. -/
theorem periodic_comp_lightConeL {E : Type*} {f : ℝ → E} {L : ℝ} (hf : Function.Periodic f L)
    (x t : ℝ) : f (lightConeL (x + L) t) = f (lightConeL x t) := by
  rw [lightConeL_add_left, hf]

section DifferentialOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-moving chiral differential operator $(\partial_t + \partial_x) F(x, t)$ (`eq:1pse`). -/
noncomputable def dtPlusDx (F : ℝ → ℝ → E) (x t : ℝ) : E :=
  deriv (fun s ↦ F x s) t + deriv (fun y ↦ F y t) x

lemma dtPlusDx_def (F : ℝ → ℝ → E) (x t : ℝ) :
    dtPlusDx F x t = deriv (fun s ↦ F x s) t + deriv (fun y ↦ F y t) x := by rfl

/-- Left-moving chiral differential operator $(\partial_t - \partial_x) F(x, t)$ (`eq:1pse`). -/
noncomputable def dtMinusDx (F : ℝ → ℝ → E) (x t : ℝ) : E :=
  deriv (fun s ↦ F x s) t - deriv (fun y ↦ F y t) x

lemma dtMinusDx_def (F : ℝ → ℝ → E) (x t : ℝ) :
    dtMinusDx F x t = deriv (fun s ↦ F x s) t - deriv (fun y ↦ F y t) x := by rfl

/-- Spatial derivative chain rule for $y \mapsto f(y - t)$ (`lightConeR`). -/
theorem hasDerivAt_comp_lightConeR_x {f : ℝ → E} {f' : E} {x t : ℝ}
    (hf : HasDerivAt f f' (lightConeR x t)) :
    HasDerivAt (fun y ↦ f (lightConeR y t)) f' x := by
  simpa only [lightConeR_apply] using hf.comp_sub_const x t

/-- Time derivative chain rule for $s \mapsto f(x - s)$ (`lightConeR`). -/
theorem hasDerivAt_comp_lightConeR_t {f : ℝ → E} {f' : E} {x t : ℝ}
    (hf : HasDerivAt f f' (lightConeR x t)) :
    HasDerivAt (fun s ↦ f (lightConeR x s)) (-f') t := by
  simpa only [lightConeR_apply] using hf.comp_const_sub x t

/-- Spatial derivative chain rule for $y \mapsto f(y + t)$ (`lightConeL`). -/
theorem hasDerivAt_comp_lightConeL_x {f : ℝ → E} {f' : E} {x t : ℝ}
    (hf : HasDerivAt f f' (lightConeL x t)) :
    HasDerivAt (fun y ↦ f (lightConeL y t)) f' x := by
  simpa only [lightConeL_apply] using hf.comp_add_const x t

/-- Time derivative chain rule for $s \mapsto f(x + s)$ (`lightConeL`). -/
theorem hasDerivAt_comp_lightConeL_t {f : ℝ → E} {f' : E} {x t : ℝ}
    (hf : HasDerivAt f f' (lightConeL x t)) :
    HasDerivAt (fun s ↦ f (lightConeL x s)) f' t := by
  simpa only [lightConeL_apply] using hf.comp_const_add x t

/-- Any differentiable function of $z = x - t$ solves $(\partial_t + \partial_x) f(x - t) = 0$
(`eq:1pse`). -/
theorem dtPlusDx_comp_lightConeR {f : ℝ → E} {x t : ℝ}
    (hf : DifferentiableAt ℝ f (lightConeR x t)) :
    dtPlusDx (fun y s ↦ f (lightConeR y s)) x t = 0 := by
  rw [dtPlusDx_def, (hasDerivAt_comp_lightConeR_t hf.hasDerivAt).deriv,
    (hasDerivAt_comp_lightConeR_x hf.hasDerivAt).deriv, neg_add_cancel]

/-- Any differentiable function of $\bar{z} = x + t$ solves $(\partial_t - \partial_x) f(x + t) =
0$ (`eq:1pse`). -/
theorem dtMinusDx_comp_lightConeL {f : ℝ → E} {x t : ℝ}
    (hf : DifferentiableAt ℝ f (lightConeL x t)) :
    dtMinusDx (fun y s ↦ f (lightConeL y s)) x t = 0 := by
  rw [dtMinusDx_def, (hasDerivAt_comp_lightConeL_t hf.hasDerivAt).deriv,
    (hasDerivAt_comp_lightConeL_x hf.hasDerivAt).deriv, sub_self]

/-- On $(0, L)$, the cutoff ansatz $\theta(x)\theta(L - x) f(x - t)$ solves
$(\partial_t + \partial_x) F = 0$ (`eq:1pansatz`, `eq:1pse`). -/
theorem dtPlusDx_intervalCutoff_lightConeR {f : ℝ → E} {L x t : ℝ}
    (hx0 : 0 < x) (hxL : x < L) (hf : DifferentiableAt ℝ f (lightConeR x t)) :
    dtPlusDx (fun y s ↦ intervalCutoff L y • f (lightConeR y s)) x t = 0 := by
  have hx : deriv (fun y ↦ intervalCutoff L y • f (lightConeR y t)) x =
      deriv (fun y ↦ f (lightConeR y t)) x := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hx0 hxL] with y hy
    rw [intervalCutoff_eq_one hy.1 hy.2, one_smul]
  have ht : deriv (fun s ↦ intervalCutoff L x • f (lightConeR x s)) t =
      deriv (fun s ↦ f (lightConeR x s)) t := by
    simp only [intervalCutoff_eq_one hx0 hxL, one_smul]
  have h0 := dtPlusDx_comp_lightConeR hf
  rw [dtPlusDx_def] at h0
  rw [dtPlusDx_def, ht, hx, h0]

/-- On $(0, L)$, the cutoff ansatz $\theta(x)\theta(L - x) f(x + t)$ solves
$(\partial_t - \partial_x) F = 0$ (`eq:1pansatz`, `eq:1pse`). -/
theorem dtMinusDx_intervalCutoff_lightConeL {f : ℝ → E} {L x t : ℝ}
    (hx0 : 0 < x) (hxL : x < L) (hf : DifferentiableAt ℝ f (lightConeL x t)) :
    dtMinusDx (fun y s ↦ intervalCutoff L y • f (lightConeL y s)) x t = 0 := by
  have hx : deriv (fun y ↦ intervalCutoff L y • f (lightConeL y t)) x =
      deriv (fun y ↦ f (lightConeL y t)) x := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hx0 hxL] with y hy
    rw [intervalCutoff_eq_one hy.1 hy.2, one_smul]
  have ht : deriv (fun s ↦ intervalCutoff L x • f (lightConeL x s)) t =
      deriv (fun s ↦ f (lightConeL x s)) t := by
    simp only [intervalCutoff_eq_one hx0 hxL, one_smul]
  have h0 := dtMinusDx_comp_lightConeL hf
  rw [dtMinusDx_def] at h0
  rw [dtMinusDx_def, ht, hx, h0]

end DifferentialOperators

end CoordinatesAndStep

section HamiltonianAndSymmetries

/-- First-quantized $N$-particle Gross-Neveu kinetic action
$-i\bigl(\partial_t + \sum_{j} \chi_j^{\mathrm{sgn}} \partial_{x_j}\bigr) F(x, t)$ (`eq:senp`,
L331) on wavefunctions valued in a complex normed space $E$. -/
noncomputable def gnKineticAction {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (χ : Fin N → Chirality) (F : (Fin N → ℝ) → ℝ → E) (x : Fin N → ℝ) (t : ℝ) : E :=
  -Complex.I • (deriv (fun s ↦ F x s) t +
    ∑ j : Fin N, (chiralitySign (χ j) : ℂ) •
      deriv (fun y ↦ F (Function.update x j y) t) (x j))

lemma gnKineticAction_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (χ : Fin N → Chirality) (F : (Fin N → ℝ) → ℝ → E) (x : Fin N → ℝ) (t : ℝ) :
    gnKineticAction χ F x t = -Complex.I • (deriv (fun s ↦ F x s) t +
      ∑ j : Fin N, (chiralitySign (χ j) : ℂ) •
        deriv (fun y ↦ F (Function.update x j y) t) (x j)) := by rfl

/-- For a single right-moving fermion ($N = 1$, $\chi_0 = \mathrm{right}$), `gnKineticAction`
reduces to $-i(\partial_t + \partial_x)$ (`eq:1pse`). -/
theorem gnKineticAction_single_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℝ → ℝ → E) (x t : ℝ) :
    gnKineticAction (fun _ : Fin 1 ↦ .right) (fun xs s ↦ F (xs 0) s) (fun _ ↦ x) t =
      -Complex.I • dtPlusDx F x t := by
  rw [gnKineticAction_def, dtPlusDx_def]; simp

/-- For a single left-moving fermion ($N = 1$, $\chi_0 = \mathrm{left}$), `gnKineticAction`
reduces to $-i(\partial_t - \partial_x)$ (`eq:1pse`). -/
theorem gnKineticAction_single_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℝ → ℝ → E) (x t : ℝ) :
    gnKineticAction (fun _ : Fin 1 ↦ .left) (fun xs s ↦ F (xs 0) s) (fun _ ↦ x) t =
      -Complex.I • dtMinusDx F x t := by
  rw [gnKineticAction_def, dtMinusDx_def]; simp [sub_eq_add_neg, neg_smul]

/-- Spin-space Gross-Neveu pairwise exchange operator
$2 g \sum_{\chi_i = L} \sum_{\chi_j = R} \boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j$ on
`QubitSpace N` (`eq:Hamiltonian`, L131). -/
noncomputable def gnExchangeOp {N : ℕ} (χ : Fin N → Chirality) (g : ℂ) :
    Module.End ℂ (QubitSpace N) :=
  (2 * g) • ∑ i ∈ Finset.univ.filter (fun i ↦ χ i = .left),
    ∑ j ∈ Finset.univ.filter (fun j ↦ χ j = .right), pauliDotOp i j

lemma gnExchangeOp_def {N : ℕ} (χ : Fin N → Chirality) (g : ℂ) :
    gnExchangeOp χ g = (2 * g) • ∑ i ∈ Finset.univ.filter (fun i ↦ χ i = .left),
      ∑ j ∈ Finset.univ.filter (fun j ↦ χ j = .right), pauliDotOp i j := by rfl

/-- Time-dependent pairwise exchange kernel in the canonical $(N_L, N - N_L)$ sector at time $t$
(`eq:Hamiltonian`, L131; `eq:senp`, L331). -/
noncomputable def gnExchangeKernel (g : ℝ → ℂ) (N_L N : ℕ) (t : ℝ) :
    Module.End ℂ (QubitSpace N) :=
  (2 * g t) • ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < N_L),
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N_L ≤ j.1), pauliDotOp i j

lemma gnExchangeKernel_def (g : ℝ → ℂ) (N_L N : ℕ) (t : ℝ) :
    gnExchangeKernel g N_L N t =
      (2 * g t) • ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < N_L),
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N_L ≤ j.1), pauliDotOp i j := by rfl

/-- `gnExchangeKernel g N_L N t` equals `gnExchangeOp (chiralityOf N_L N) (g t)`. -/
theorem gnExchangeKernel_eq_gnExchangeOp (g : ℝ → ℂ) (N_L N : ℕ) (t : ℝ) :
    gnExchangeKernel g N_L N t = gnExchangeOp (chiralityOf N_L N) (g t) := by
  simp only [gnExchangeKernel_def, gnExchangeOp_def, chiralityOf_eq_left_iff,
    chiralityOf_eq_right_iff]

/-- For $N_L \le N$, `gnExchangeKernel` sums explicitly over `Fin N_L` and `Fin (N - N_L)`. -/
theorem gnExchangeKernel_eq_sum_fin (g : ℝ → ℂ) {N_L N : ℕ} (hN : N_L ≤ N) (t : ℝ) :
    gnExchangeKernel g N_L N t = (2 * g t) • ∑ i : Fin N_L, ∑ j : Fin (N - N_L),
      pauliDotOp (Fin.castLE hN i) ⟨N_L + j.1, by omega⟩ := by
  rw [gnExchangeKernel_def]
  congr 1
  have hL : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < N_L),
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N_L ≤ j.1), pauliDotOp i j =
      ∑ i : Fin N_L, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N_L ≤ j.1),
        pauliDotOp (Fin.castLE hN i) j := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun a b _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
      (fun b _ ↦ ⟨Fin.castLE hN b, by simp, rfl⟩) fun _ _ ↦ rfl
  rw [hL]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_bij (fun j hj ↦ ⟨j.1 - N_L, by
      have hmem := (Finset.mem_filter.mp hj).2
      omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun a ha b hb hab ↦ ?_)
    (fun b _ ↦ ⟨⟨N_L + b.1, by omega⟩, by simp, by ext; simp⟩) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    ext; have := Fin.mk.inj hab; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    congr 1; ext; dsimp; omega

/-- Site-swap expansion of `gnExchangeOp` on opposite chiralities. -/
theorem gnExchangeOp_eq_siteSwapOp {N : ℕ} (χ : Fin N → Chirality) (g : ℂ) :
    gnExchangeOp χ g = (2 * g) • ∑ i ∈ Finset.univ.filter (fun i ↦ χ i = .left),
      ∑ j ∈ Finset.univ.filter (fun j ↦ χ j = .right),
        ((2 : ℂ) • siteSwapOp i j - 1) := by
  rw [gnExchangeOp_def]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact pauliDotOp_eq_two_smul_siteSwapOp_sub_one fun h ↦ by subst h; rw [hi] at hj; cases hj

/-- The $(N_L, N_R)$ chiral Fock sector inside `(Fin N → Chirality) → QubitSpace N`
(`eq:number`, L138). -/
def chiralSector {N : ℕ} (N_L N_R : ℕ) :
    Submodule ℂ ((Fin N → Chirality) → QubitSpace N) where
  carrier := {Ψ | ∀ χ : Fin N → Chirality, leftCount χ ≠ N_L ∨ rightCount χ ≠ N_R → Ψ χ = 0}
  zero_mem' _ _ := rfl
  add_mem' hΨ hΦ χ hχ := by simp [hΨ χ hχ, hΦ χ hχ]
  smul_mem' c _ hΨ χ hχ := by simp [hΨ χ hχ]

@[simp, grind =] theorem mem_chiralSector_iff {N N_L N_R : ℕ}
    {Ψ : (Fin N → Chirality) → QubitSpace N} :
    Ψ ∈ chiralSector N_L N_R ↔
      ∀ χ : Fin N → Chirality, leftCount χ ≠ N_L ∨ rightCount χ ≠ N_R → Ψ χ = 0 := by
  exact Iff.rfl

/-- Every admissible $(N_L, N - N_L)$ chiral Fock sector ($N_L \le N$) is nontrivial. -/
theorem chiralSector_ne_bot {N_L N : ℕ} (hN : N_L ≤ N) :
    chiralSector (N := N) N_L (N - N_L) ≠ ⊥ := by
  classical
  intro hbot
  let Ψ : (Fin N → Chirality) → QubitSpace N :=
    fun χ ↦ if χ = chiralityOf N_L N then ket (fun _ ↦ false) else 0
  have hmem : Ψ ∈ chiralSector N_L (N - N_L) := by
    rw [mem_chiralSector_iff]
    intro χ hχ
    have hne : χ ≠ chiralityOf N_L N := by
      intro heq; subst heq
      rcases hχ with hL | hR
      · exact hL (leftCount_chiralityOf hN)
      · exact hR (rightCount_chiralityOf hN)
    simp [Ψ, hne]
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 : ket (fun _ : Fin N ↦ false) = 0 := by
    simpa [Ψ] using congrFun hmem (chiralityOf N_L N)
  have h1 := congrArg (fun φ : QubitSpace N ↦ φ.ofLp (fun _ ↦ false)) h0
  simp at h1

/-- Distinct $(N_L, N_R)$ chiral Fock sectors are disjoint. -/
theorem disjoint_chiralSector {N N_L₁ N_R₁ N_L₂ N_R₂ : ℕ}
    (hne : N_L₁ ≠ N_L₂ ∨ N_R₁ ≠ N_R₂) :
    Disjoint (chiralSector (N := N) N_L₁ N_R₁) (chiralSector (N := N) N_L₂ N_R₂) := by
  rw [Submodule.disjoint_def]
  intro Ψ h1 h2
  ext χ x
  simp only [Pi.zero_apply, WithLp.ofLp_zero]
  by_cases hmatch : leftCount χ = N_L₁ ∧ rightCount χ = N_R₁
  · have hχ2 : leftCount χ ≠ N_L₂ ∨ rightCount χ ≠ N_R₂ := by
      rcases hne with hL | hR
      · exact Or.inl (fun h ↦ hL (hmatch.1.symm.trans h))
      · exact Or.inr (fun h ↦ hR (hmatch.2.symm.trans h))
    rw [mem_chiralSector_iff.mp h2 χ hχ2]; rfl
  · rw [not_and_or] at hmatch
    rw [mem_chiralSector_iff.mp h1 χ hmatch]; rfl

/-- Lift of `gnExchangeOp` to the full $N$-particle chirality-spin space. -/
noncomputable def gnExchangeFockOp (N : ℕ) (g : ℂ) :
    Module.End ℂ ((Fin N → Chirality) → QubitSpace N) where
  toFun Ψ χ := gnExchangeOp χ g (Ψ χ)
  map_add' _ _ := by ext χ x; simp
  map_smul' _ _ := by ext χ x; simp

@[simp, grind =] lemma gnExchangeFockOp_apply (N : ℕ) (g : ℂ)
    (Ψ : (Fin N → Chirality) → QubitSpace N) (χ : Fin N → Chirality) :
    gnExchangeFockOp N g Ψ χ = gnExchangeOp χ g (Ψ χ) := by rfl

/-- Conservation of $N_L$ and $N_R$: `gnExchangeFockOp` preserves every $(N_L, N_R)$ chiral
Fock sector (`eq:number`, L137-L138). -/
theorem gnExchangeFockOp_mem_chiralSector {N N_L N_R : ℕ} (g : ℂ)
    {Ψ : (Fin N → Chirality) → QubitSpace N} (hΨ : Ψ ∈ chiralSector N_L N_R) :
    gnExchangeFockOp N g Ψ ∈ chiralSector N_L N_R := by
  rw [mem_chiralSector_iff] at hΨ ⊢
  intro χ hχ
  rw [gnExchangeFockOp_apply, hΨ χ hχ, map_zero]

/-- Submodule invariance of `chiralSector N_L N_R` under `gnExchangeFockOp N g`. -/
theorem map_gnExchangeFockOp_chiralSector_le {N N_L N_R : ℕ} (g : ℂ) :
    Submodule.map (gnExchangeFockOp N g) (chiralSector N_L N_R) ≤ chiralSector N_L N_R := by
  rintro _ ⟨Ψ, hΨ, rfl⟩
  exact gnExchangeFockOp_mem_chiralSector g hΨ

private lemma commute_gnExchangeOp_of_commute {N : ℕ} (χ : Fin N → Chirality) (g : ℂ)
    {T : Module.End ℂ (QubitSpace N)} (hT : ∀ i j : Fin N, Commute (pauliDotOp i j) T) :
    Commute (gnExchangeOp χ g) T := by
  rw [gnExchangeOp_def]
  exact (Commute.sum_left _ _ T fun i _ ↦ Commute.sum_left _ _ T fun j _ ↦ hT i j).smul_left _

/-- Global $\mathrm{SU}(2)$ invariance: `gnExchangeOp` commutes with $S^x$ (`eq:Spin`). -/
theorem commute_gnExchangeOp_totalSpinX {N : ℕ} (χ : Fin N → Chirality) (g : ℂ) :
    Commute (gnExchangeOp χ g) (totalSpinX N) :=
  commute_gnExchangeOp_of_commute χ g commute_pauliDotOp_totalSpinX

/-- Global $\mathrm{SU}(2)$ invariance: `gnExchangeOp` commutes with $S^y$ (`eq:Spin`). -/
theorem commute_gnExchangeOp_totalSpinY {N : ℕ} (χ : Fin N → Chirality) (g : ℂ) :
    Commute (gnExchangeOp χ g) (totalSpinY N) :=
  commute_gnExchangeOp_of_commute χ g commute_pauliDotOp_totalSpinY

/-- Global $\mathrm{SU}(2)$ invariance: `gnExchangeOp` commutes with $S^z$ (`eq:Spin`). -/
theorem commute_gnExchangeOp_totalSpinZ {N : ℕ} (χ : Fin N → Chirality) (g : ℂ) :
    Commute (gnExchangeOp χ g) (totalSpinZ N) :=
  commute_gnExchangeOp_of_commute χ g commute_pauliDotOp_totalSpinZ

/-- Global $\mathbb{Z}_2$ spin-flip symmetry: `gnExchangeOp` commutes with `globalSpinFlipOp N`
(`arXiv:2510.14764v1`, L147). -/
theorem commute_gnExchangeOp_globalSpinFlipOp {N : ℕ} (χ : Fin N → Chirality) (g : ℂ) :
    Commute (gnExchangeOp χ g) (globalSpinFlipOp N) :=
  commute_gnExchangeOp_of_commute χ g commute_pauliDotOp_globalSpinFlipOp

/-- Global $\mathrm{SU}(2)$ $S^x$ invariance of `gnExchangeKernel`. -/
theorem commute_gnExchangeKernel_totalSpinX (g : ℝ → ℂ) (N_L N : ℕ) (t : ℝ) :
    Commute (gnExchangeKernel g N_L N t) (totalSpinX N) := by
  rw [gnExchangeKernel_eq_gnExchangeOp]; exact commute_gnExchangeOp_totalSpinX _ _

/-- Global $\mathrm{SU}(2)$ $S^y$ invariance of `gnExchangeKernel`. -/
theorem commute_gnExchangeKernel_totalSpinY (g : ℝ → ℂ) (N_L N : ℕ) (t : ℝ) :
    Commute (gnExchangeKernel g N_L N t) (totalSpinY N) := by
  rw [gnExchangeKernel_eq_gnExchangeOp]; exact commute_gnExchangeOp_totalSpinY _ _

/-- Global $\mathrm{SU}(2)$ $S^z$ invariance of `gnExchangeKernel`. -/
theorem commute_gnExchangeKernel_totalSpinZ (g : ℝ → ℂ) (N_L N : ℕ) (t : ℝ) :
    Commute (gnExchangeKernel g N_L N t) (totalSpinZ N) := by
  rw [gnExchangeKernel_eq_gnExchangeOp]; exact commute_gnExchangeOp_totalSpinZ _ _

/-- Global $\mathbb{Z}_2$ spin-flip invariance of `gnExchangeKernel`. -/
theorem commute_gnExchangeKernel_globalSpinFlipOp (g : ℝ → ℂ) (N_L N : ℕ) (t : ℝ) :
    Commute (gnExchangeKernel g N_L N t) (globalSpinFlipOp N) := by
  rw [gnExchangeKernel_eq_gnExchangeOp]; exact commute_gnExchangeOp_globalSpinFlipOp _ _

/-- Conjugating `gnExchangeOp` by the $\mathbb{Z}_2$ spin-flip involution leaves it invariant
($\tau^2 = 1$, $\tau H_{\mathrm{ex}} \tau = H_{\mathrm{ex}}$). -/
theorem globalSpinFlipOp_mul_gnExchangeOp_mul_self {N : ℕ} (χ : Fin N → Chirality) (g : ℂ) :
    globalSpinFlipOp N * gnExchangeOp χ g * globalSpinFlipOp N = gnExchangeOp χ g := by
  rw [mul_assoc, (commute_gnExchangeOp_globalSpinFlipOp χ g).eq, ← mul_assoc,
    globalSpinFlipOp_mul_self, one_mul]

end HamiltonianAndSymmetries

section TwoParticleSMatrices

/-- Gross-Neveu coupling parameter $f(x) = \frac{1 - 3 g(x/2)^2 / 4}{2 g(x/2)}$ (`eq:smatlr`,
L223). -/
noncomputable def gnCouplingParam (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 - 3 * g (x / 2) ^ 2 / 4) / (2 * g (x / 2))

lemma gnCouplingParam_def (g : ℝ → ℂ) (x : ℝ) :
    gnCouplingParam g x = (1 - 3 * g (x / 2) ^ 2 / 4) / (2 * g (x / 2)) := by rfl

/-- Negating the coupling $g \mapsto -g$ negates `gnCouplingParam`. -/
@[simp] theorem gnCouplingParam_neg (g : ℝ → ℂ) (x : ℝ) :
    gnCouplingParam (-g) x = -gnCouplingParam g x := by
  simp [gnCouplingParam_def, div_neg]

/-- For real-valued couplings $g$, `gnCouplingParam` has zero imaginary part. -/
theorem gnCouplingParam_real_im (g : ℝ → ℝ) (x : ℝ) :
    (gnCouplingParam (fun s ↦ (g s : ℂ)) x).im = 0 := by
  rw [gnCouplingParam_def, show (1 - 3 * (g (x / 2) : ℂ) ^ 2 / 4) / (2 * (g (x / 2) : ℂ)) =
      (((1 - 3 * g (x / 2) ^ 2 / 4) / (2 * g (x / 2)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_im]

/-- Gross-Neveu scalar scattering phase factor $e^{i\phi(x)}$ (`eq:smatlr`, L223). -/
noncomputable def gnPhaseFactor (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 * Complex.I * g (x / 2) - 1 + 3 * g (x / 2) ^ 2 / 4) /
    (Complex.I * g (x / 2) - (1 + 3 * g (x / 2) ^ 2 / 4))

lemma gnPhaseFactor_def (g : ℝ → ℂ) (x : ℝ) :
    gnPhaseFactor g x =
      (2 * Complex.I * g (x / 2) - 1 + 3 * g (x / 2) ^ 2 / 4) /
        (Complex.I * g (x / 2) - (1 + 3 * g (x / 2) ^ 2 / 4)) := by rfl

private lemma gnPhaseFactor_num_eq (γ : ℂ) :
    2 * Complex.I * γ - 1 + 3 * γ ^ 2 / 4 =
      -(1 / 4 : ℂ) * (2 - Complex.I * γ) * (2 - 3 * Complex.I * γ) := by
  apply Complex.ext <;> simp [sq] <;> ring

private lemma gnPhaseFactor_den_eq (γ : ℂ) :
    Complex.I * γ - (1 + 3 * γ ^ 2 / 4) =
      -(1 / 4 : ℂ) * (2 + Complex.I * γ) * (2 - 3 * Complex.I * γ) := by
  apply Complex.ext <;> simp [sq] <;> ring

/-- Cayley rationalization of the phase factor: away from $2 + i g(x/2) = 0$ and
$2 - 3 i g(x/2) = 0$, $e^{i\phi(x)} = \frac{2 - i g(x/2)}{2 + i g(x/2)}$. -/
theorem gnPhaseFactor_eq_cayley {g : ℝ → ℂ} {x : ℝ}
    (h1 : 2 + Complex.I * g (x / 2) ≠ 0) (h2 : 2 - 3 * Complex.I * g (x / 2) ≠ 0) :
    gnPhaseFactor g x = (2 - Complex.I * g (x / 2)) / (2 + Complex.I * g (x / 2)) := by
  have h2' : 2 - Complex.I * g (x / 2) * 3 ≠ 0 := by convert h2 using 1; ring
  have hc : -(1 / 4 : ℂ) ≠ 0 := by norm_num
  rw [gnPhaseFactor_def, gnPhaseFactor_num_eq, gnPhaseFactor_den_eq]
  field_simp [h1, h2', hc]

/-- Nonvanishing of `gnPhaseFactor` away from zeros and poles. -/
theorem gnPhaseFactor_ne_zero {g : ℝ → ℂ} {x : ℝ}
    (h1 : 2 + Complex.I * g (x / 2) ≠ 0) (h2 : 2 - 3 * Complex.I * g (x / 2) ≠ 0)
    (h3 : 2 - Complex.I * g (x / 2) ≠ 0) : gnPhaseFactor g x ≠ 0 := by
  rw [gnPhaseFactor_eq_cayley h1 h2]
  exact div_ne_zero h3 h1

/-- Negating the coupling inverts `gnPhaseFactor` away from poles. -/
theorem gnPhaseFactor_mul_neg {g : ℝ → ℂ} {x : ℝ}
    (h1 : 2 + Complex.I * g (x / 2) ≠ 0) (h2 : 2 - 3 * Complex.I * g (x / 2) ≠ 0)
    (h3 : 2 - Complex.I * g (x / 2) ≠ 0) (h4 : 2 + 3 * Complex.I * g (x / 2) ≠ 0) :
    gnPhaseFactor g x * gnPhaseFactor (-g) x = 1 := by
  have h1' : 2 + Complex.I * (-g) (x / 2) ≠ 0 := by
    simpa [Pi.neg_apply, mul_neg, ← sub_eq_add_neg] using h3
  have h2' : 2 - 3 * Complex.I * (-g) (x / 2) ≠ 0 := by
    simpa [Pi.neg_apply, mul_neg, sub_neg_eq_add] using h4
  rw [gnPhaseFactor_eq_cayley h1 h2, gnPhaseFactor_eq_cayley h1' h2']
  simp only [Pi.neg_apply, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp [h1, h3]

/-- For any real-valued coupling at $x / 2$, `gnPhaseFactor` lies on the unit circle. -/
theorem norm_gnPhaseFactor_of_im_eq_zero {g : ℝ → ℂ} {x : ℝ}
    (him : (g (x / 2)).im = 0) : ‖gnPhaseFactor g x‖ = 1 := by
  let r : ℝ := (g (x / 2)).re
  have hr : g (x / 2) = (r : ℂ) := by apply Complex.ext <;> simp [r, him]
  have h1 : 2 + Complex.I * g (x / 2) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hr] at this
  have h2 : 2 - 3 * Complex.I * g (x / 2) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hr] at this
  rw [gnPhaseFactor_eq_cayley h1 h2, hr, norm_div]
  have hconj : ‖(2 - Complex.I * (r : ℂ))‖ = ‖(2 + Complex.I * (r : ℂ))‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; simp
  have hpos : ‖(2 + Complex.I * (r : ℂ))‖ ≠ 0 := by
    simpa [hr] using norm_ne_zero_iff.mpr h1
  rw [hconj, div_self hpos]

/-- Unit modulus of `gnPhaseFactor` for a real-valued coupling `g : ℝ → ℝ`. -/
theorem norm_gnPhaseFactor_real (g : ℝ → ℝ) (x : ℝ) :
    ‖gnPhaseFactor (fun s ↦ (g s : ℂ)) x‖ = 1 :=
  norm_gnPhaseFactor_of_im_eq_zero (Complex.ofReal_im _)

/-- `gnPhaseFactor` of a real-valued coupling packaged on `Circle`. -/
noncomputable def gnPhaseCircle (g : ℝ → ℝ) (x : ℝ) : Circle :=
  ⟨gnPhaseFactor (fun s ↦ (g s : ℂ)) x,
    mem_sphere_zero_iff_norm.mpr (norm_gnPhaseFactor_real g x)⟩

@[simp] lemma coe_gnPhaseCircle (g : ℝ → ℝ) (x : ℝ) :
    (gnPhaseCircle g x : ℂ) = gnPhaseFactor (fun s ↦ (g s : ℂ)) x := by rfl

/-- Two-particle opposite-chirality Gross-Neveu S-matrix $S^{ij}(z_R, z_L)$ (`eq:smatlr`,
L223). -/
noncomputable def gnSMatrix {N : ℕ} (g : ℝ → ℂ) (zR zL : ℝ) (i j : Fin N) :
    Module.End ℂ (QubitSpace N) :=
  gnPhaseFactor g (zL - zR) •
    ((Complex.I * gnCouplingParam g (zL - zR) + 1)⁻¹ •
      ((Complex.I * gnCouplingParam g (zL - zR)) • (1 : Module.End ℂ (QubitSpace N)) +
        siteSwapOp i j))

lemma gnSMatrix_def {N : ℕ} (g : ℝ → ℂ) (zR zL : ℝ) (i j : Fin N) :
    gnSMatrix g zR zL i j = gnPhaseFactor g (zL - zR) •
      ((Complex.I * gnCouplingParam g (zL - zR) + 1)⁻¹ •
        ((Complex.I * gnCouplingParam g (zL - zR)) • (1 : Module.End ℂ (QubitSpace N)) +
          siteSwapOp i j)) := by rfl

/-- Same-chirality S-matrix $S'^{ij}(z_1, z_2)$ (`eq:smatll`, L285). -/
noncomputable def sameChiralitySMatrix {N : ℕ} (α : ℂ) (z₁ z₂ : ℝ) (i j : Fin N) :
    Module.End ℂ (QubitSpace N) :=
  (Complex.I * α * (z₂ - z₁ : ℂ) + 1)⁻¹ •
    ((Complex.I * α * (z₂ - z₁ : ℂ)) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp i j)

lemma sameChiralitySMatrix_def {N : ℕ} (α : ℂ) (z₁ z₂ : ℝ) (i j : Fin N) :
    sameChiralitySMatrix α z₁ z₂ i j = (Complex.I * α * (z₂ - z₁ : ℂ) + 1)⁻¹ •
      ((Complex.I * α * (z₂ - z₁ : ℂ)) • (1 : Module.End ℂ (QubitSpace N)) +
        siteSwapOp i j) := by rfl

/-- Index symmetry of `gnSMatrix`. -/
theorem gnSMatrix_comm_indices {N : ℕ} (g : ℝ → ℂ) (zR zL : ℝ) (i j : Fin N) :
    gnSMatrix g zR zL i j = gnSMatrix g zR zL j i := by
  simp only [gnSMatrix_def, siteSwapOp_comm_indices]

/-- Index symmetry of `sameChiralitySMatrix`. -/
theorem sameChiralitySMatrix_comm_indices {N : ℕ} (α : ℂ) (z₁ z₂ : ℝ) (i j : Fin N) :
    sameChiralitySMatrix α z₁ z₂ i j = sameChiralitySMatrix α z₁ z₂ j i := by
  simp only [sameChiralitySMatrix_def, siteSwapOp_comm_indices]

/-- Diagonal reduction of `gnSMatrix` at $i = j$ away from the denominator pole. -/
theorem gnSMatrix_self {N : ℕ} {g : ℝ → ℂ} {zR zL : ℝ} (i : Fin N)
    (hden : Complex.I * gnCouplingParam g (zL - zR) + 1 ≠ 0) :
    gnSMatrix g zR zL i i = gnPhaseFactor g (zL - zR) • 1 := by
  have hadd : (Complex.I * gnCouplingParam g (zL - zR)) • (1 : Module.End ℂ (QubitSpace N)) + 1 =
      (Complex.I * gnCouplingParam g (zL - zR) + 1) • 1 := by
    ext ψ x; simp; ring
  rw [gnSMatrix_def, siteSwapOp_self, hadd, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ hden, mul_one]

/-- At $z_1 = z_2$, `sameChiralitySMatrix` reduces to $P_{ij}$. -/
@[simp] theorem sameChiralitySMatrix_self {N : ℕ} (α : ℂ) (z : ℝ) (i j : Fin N) :
    sameChiralitySMatrix α z z i j = siteSwapOp i j := by
  simp [sameChiralitySMatrix_def]

/-- In the constant-coupling limit $\alpha = 0$, `sameChiralitySMatrix` reduces to $P_{ij}$
(`eq:rel3Nc`, L400). -/
@[simp] theorem sameChiralitySMatrix_zero {N : ℕ} (z₁ z₂ : ℝ) (i j : Fin N) :
    sameChiralitySMatrix 0 z₁ z₂ i j = siteSwapOp i j := by
  simp [sameChiralitySMatrix_def]

/-- Exact Cayley identification of `gnSMatrix g zR zL i j` with
`XXXSpinChain.cayleyExchangeOp (g ((zL - zR) / 2)) i j` for $i \ne j$ away from poles. -/
theorem gnSMatrix_eq_cayleyExchangeOp {N : ℕ} {g : ℝ → ℂ} {zR zL : ℝ} {i j : Fin N}
    (hij : i ≠ j) (hg0 : g ((zL - zR) / 2) ≠ 0)
    (hg1 : 2 + Complex.I * g ((zL - zR) / 2) ≠ 0)
    (hg2 : 2 - 3 * Complex.I * g ((zL - zR) / 2) ≠ 0)
    (hg3 : 2 - Complex.I * g ((zL - zR) / 2) ≠ 0) :
    gnSMatrix g zR zL i j = cayleyExchangeOp (g ((zL - zR) / 2)) i j := by
  rw [gnSMatrix_def, gnPhaseFactor_eq_cayley hg1 hg2,
    cayleyExchangeOp_eq_siteSwapOp hij hg0 hg1 hg2 hg3, gnCouplingParam_def]

/-- Real-coupling Cayley identification of `gnSMatrix` for $i \ne j$ and $g((z_L - z_R)/2) \ne 0$.
-/
theorem gnSMatrix_real_eq_cayleyExchangeOp {N : ℕ} {g : ℝ → ℝ} {zR zL : ℝ} {i j : Fin N}
    (hij : i ≠ j) (hg0 : g ((zL - zR) / 2) ≠ 0) :
    gnSMatrix (fun s ↦ (g s : ℂ)) zR zL i j =
      cayleyExchangeOp (g ((zL - zR) / 2) : ℂ) i j := by
  have h0 : (g ((zL - zR) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0
  have h1 : 2 + Complex.I * (g ((zL - zR) / 2) : ℂ) ≠ 0 := fun h ↦ by
    simpa using congrArg Complex.re h
  have h2 : 2 - 3 * Complex.I * (g ((zL - zR) / 2) : ℂ) ≠ 0 := fun h ↦ by
    simpa using congrArg Complex.re h
  have h3 : 2 - Complex.I * (g ((zL - zR) / 2) : ℂ) ≠ 0 := fun h ↦ by
    simpa using congrArg Complex.re h
  exact gnSMatrix_eq_cayleyExchangeOp hij h0 h1 h2 h3

private lemma linear_swap_eq_xxxRMatrix {N : ℕ} {α : ℂ} (hα : α ≠ 0) (u : ℂ) (i j : Fin N) :
    (Complex.I * α * u + 1)⁻¹ •
        ((Complex.I * α * u) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp i j) =
      xxxRMatrix u (Complex.I / α) i j := by
  rw [xxxRMatrix_def, xxxRPoly_def]
  have hden : u - Complex.I / α = (Complex.I * α * u + 1) / (Complex.I * α) := by
    field_simp [hα]; ring_nf; rw [Complex.I_sq]; ring
  rw [hden, inv_div, div_eq_mul_inv, smul_add, smul_smul, smul_sub, smul_smul, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  congr 1
  · congr 1; field_simp [hα]
  · congr 1; field_simp [hα]; rw [Complex.I_sq]; ring

/-- Exact XXX $R$-matrix identification of `sameChiralitySMatrix` for $\alpha \ne 0$:
$S'^{ij}(z_1, z_2) = R_{ij}(z_2 - z_1, i / \alpha)$ (`eq:smatll`, L285). -/
theorem sameChiralitySMatrix_eq_xxxRMatrix {N : ℕ} {α : ℂ} (hα : α ≠ 0) (z₁ z₂ : ℝ)
    (i j : Fin N) :
    sameChiralitySMatrix α z₁ z₂ i j = xxxRMatrix ((z₂ - z₁ : ℝ) : ℂ) (Complex.I / α) i j := by
  rw [sameChiralitySMatrix_def]
  push_cast
  exact linear_swap_eq_xxxRMatrix hα (z₂ - z₁ : ℂ) i j

/-- Exact XXX $R$-matrix identification of `gnSMatrix` when $f(z_L - z_R) = \alpha(z_L - z_R) +
\beta$ ($\alpha \ne 0$):
$S^{ij}(z_R, z_L) = e^{i\phi(z_L - z_R)} R_{ij}(z_L - z_R + \beta/\alpha, i / \alpha)$
(`eq:relsmatrmat`, L426-L427). -/
theorem gnSMatrix_eq_xxxRMatrix {N : ℕ} {g : ℝ → ℂ} {zR zL : ℝ} (i j : Fin N) {α β : ℂ}
    (hα : α ≠ 0) (hf : gnCouplingParam g (zL - zR) = α * (zL - zR : ℂ) + β) :
    gnSMatrix g zR zL i j =
      gnPhaseFactor g (zL - zR) •
        xxxRMatrix ((zL - zR : ℂ) + β / α) (Complex.I / α) i j := by
  rw [gnSMatrix_def, hf]
  have hpar : Complex.I * (α * (zL - zR : ℂ) + β) =
      Complex.I * α * ((zL - zR : ℂ) + β / α) := by
    field_simp [hα]
  rw [hpar, linear_swap_eq_xxxRMatrix hα ((zL - zR : ℂ) + β / α) i j]

private lemma linear_swap_mul_inv_one {N : ℕ} (i j : Fin N) (a b : ℂ)
    (ha : a + 1 ≠ 0) (hb : 1 - a ≠ 0) (hc : b ≠ 0) :
    (b • ((a + 1)⁻¹ • (a • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp i j))) *
      (b⁻¹ • ((1 - a)⁻¹ • ((-a) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp i j))) = 1 := by
  have hmul : (a • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp i j) *
      ((-a) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp i j) = (1 - a ^ 2) • 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      siteSwapOp_mul_self]
    ext ψ x; simp [sq]; ring
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hmul,
    smul_smul, smul_smul, smul_smul, smul_smul,
    show b * b⁻¹ * (a + 1)⁻¹ * (1 - a)⁻¹ * (1 - a ^ 2) = 1 by
      field_simp [ha, hb, hc]; ring,
    one_smul]

/-- Algebraic right-inverse identity for `gnSMatrix` away from poles. -/
theorem gnSMatrix_mul_inv {N : ℕ} {g : ℝ → ℂ} {zR zL : ℝ} (i j : Fin N)
    (hω : gnPhaseFactor g (zL - zR) ≠ 0)
    (h1 : Complex.I * gnCouplingParam g (zL - zR) + 1 ≠ 0)
    (h2 : 1 - Complex.I * gnCouplingParam g (zL - zR) ≠ 0) :
    gnSMatrix g zR zL i j *
      ((gnPhaseFactor g (zL - zR))⁻¹ •
        ((1 - Complex.I * gnCouplingParam g (zL - zR))⁻¹ •
          ((-Complex.I * gnCouplingParam g (zL - zR)) • (1 : Module.End ℂ (QubitSpace N)) +
            siteSwapOp i j))) = 1 := by
  rw [gnSMatrix_def]
  simpa only [neg_mul] using
    linear_swap_mul_inv_one i j (Complex.I * gnCouplingParam g (zL - zR))
      (gnPhaseFactor g (zL - zR)) h1 h2 hω

/-- Two-sided algebraic unitarity of `gnSMatrix` away from poles. -/
theorem gnSMatrix_unitarity {N : ℕ} {g : ℝ → ℂ} {zR zL : ℝ} (i j : Fin N)
    (hω : gnPhaseFactor g (zL - zR) ≠ 0)
    (h1 : Complex.I * gnCouplingParam g (zL - zR) + 1 ≠ 0)
    (h2 : 1 - Complex.I * gnCouplingParam g (zL - zR) ≠ 0) :
    let Sinv : Module.End ℂ (QubitSpace N) :=
      (gnPhaseFactor g (zL - zR))⁻¹ •
        ((1 - Complex.I * gnCouplingParam g (zL - zR))⁻¹ •
          ((-Complex.I * gnCouplingParam g (zL - zR)) • (1 : Module.End ℂ (QubitSpace N)) +
            siteSwapOp i j))
    gnSMatrix g zR zL i j * Sinv = 1 ∧ Sinv * gnSMatrix g zR zL i j = 1 := by
  refine ⟨gnSMatrix_mul_inv i j hω h1 h2, ?_⟩
  rw [gnSMatrix_def]
  have hswap := linear_swap_mul_inv_one i j (-Complex.I * gnCouplingParam g (zL - zR))
    (gnPhaseFactor g (zL - zR))⁻¹ (by convert h2 using 1; ring)
    (by convert h1 using 1; ring) (inv_ne_zero hω)
  simpa only [neg_mul, neg_neg, inv_inv,
    show -(Complex.I * gnCouplingParam g (zL - zR)) + 1 =
      1 - Complex.I * gnCouplingParam g (zL - zR) by ring,
    show 1 - -(Complex.I * gnCouplingParam g (zL - zR)) =
      Complex.I * gnCouplingParam g (zL - zR) + 1 by ring] using hswap

/-- Unitarity of `sameChiralitySMatrix` under rapidity swap $z_1 \leftrightarrow z_2$ away from
poles. -/
theorem sameChiralitySMatrix_mul_swap {N : ℕ} {α : ℂ} {z₁ z₂ : ℝ} (i j : Fin N)
    (h1 : Complex.I * α * (z₂ - z₁ : ℂ) + 1 ≠ 0)
    (h2 : Complex.I * α * (z₁ - z₂ : ℂ) + 1 ≠ 0) :
    sameChiralitySMatrix α z₁ z₂ i j * sameChiralitySMatrix α z₂ z₁ i j = 1 := by
  rw [sameChiralitySMatrix_def, sameChiralitySMatrix_def]
  have h1' : (1 : ℂ) • ((Complex.I * α * (z₂ - z₁ : ℂ) + 1)⁻¹ •
      ((Complex.I * α * (z₂ - z₁ : ℂ)) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp i j)) *
      ((1 : ℂ)⁻¹ • ((1 - Complex.I * α * (z₂ - z₁ : ℂ))⁻¹ •
        ((-(Complex.I * α * (z₂ - z₁ : ℂ))) • (1 : Module.End ℂ (QubitSpace N)) +
          siteSwapOp i j))) = 1 :=
    linear_swap_mul_inv_one i j (Complex.I * α * (z₂ - z₁ : ℂ)) 1 h1
      (by convert h2 using 1; ring) one_ne_zero
  simpa only [one_smul, inv_one, show Complex.I * α * ((z₁ : ℂ) - z₂) =
      -(Complex.I * α * ((z₂ : ℂ) - z₁)) by ring,
    show -(Complex.I * α * ((z₂ : ℂ) - z₁)) + 1 = 1 - Complex.I * α * ((z₂ : ℂ) - z₁) by ring]
    using h1'

private lemma norm_sq_I_real_smul_add_siteSwap {N : ℕ} (i j : Fin N) (r : ℝ)
    (ψ : QubitSpace N) :
    ‖(Complex.I * (r : ℂ)) • ψ + siteSwapOp i j ψ‖ ^ 2 = (1 + r ^ 2) * ‖ψ‖ ^ 2 := by
  have him : (⟪ψ, siteSwapOp i j ψ⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm, isSymmetric_siteSwapOp i j ψ ψ])
  have hre : RCLike.re ⟪(Complex.I * (r : ℂ)) • ψ, siteSwapOp i j ψ⟫_ℂ = 0 := by
    rw [RCLike.re_eq_complex_re, inner_smul_left]
    simp [Complex.conj_ofReal, Complex.mul_re, him]
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_siteSwapOp_apply, hre]
  simp only [mul_zero, add_zero, mul_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

private lemma norm_cayley_swap_real_apply {N : ℕ} (i j : Fin N) (r : ℝ) (ψ : QubitSpace N) :
    ‖((Complex.I * (r : ℂ) + 1)⁻¹ •
      ((Complex.I * (r : ℂ)) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp i j)) ψ‖ = ‖ψ‖ := by
  have hpos : 0 < 1 + r ^ 2 := by positivity
  have hden : ‖Complex.I * (r : ℂ) + 1‖ ^ 2 = 1 + r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hnum : ‖((Complex.I * (r : ℂ)) • (1 : Module.End ℂ (QubitSpace N)) +
      siteSwapOp i j) ψ‖ ^ 2 = (1 + r ^ 2) * ‖ψ‖ ^ 2 := by
    simpa [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply]
      using norm_sq_I_real_smul_add_siteSwap i j r ψ
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [LinearMap.smul_apply, norm_smul, mul_pow, norm_inv, inv_pow, hden, hnum, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul]

/-- Norm preservation (unitarity) of `gnSMatrix` for real-valued time-dependent couplings. -/
theorem norm_gnSMatrix_apply {N : ℕ} (g : ℝ → ℝ) (zR zL : ℝ) (i j : Fin N) (ψ : QubitSpace N) :
    ‖gnSMatrix (fun s ↦ (g s : ℂ)) zR zL i j ψ‖ = ‖ψ‖ := by
  let fR : ℝ := (1 - 3 * g ((zL - zR) / 2) ^ 2 / 4) / (2 * g ((zL - zR) / 2))
  have hf : gnCouplingParam (fun s ↦ (g s : ℂ)) (zL - zR) = (fR : ℂ) := by
    rw [gnCouplingParam_def]; push_cast [fR]; rfl
  rw [gnSMatrix_def, LinearMap.smul_apply, norm_smul, norm_gnPhaseFactor_real, one_mul, hf]
  exact norm_cayley_swap_real_apply i j fR ψ

/-- Norm preservation of `gnSMatrix` whenever `g ((zL - zR) / 2)` is real. -/
theorem norm_gnSMatrix_of_im_eq_zero {N : ℕ} {g : ℝ → ℂ} {zR zL : ℝ}
    (him : (g ((zL - zR) / 2)).im = 0) (i j : Fin N) (ψ : QubitSpace N) :
    ‖gnSMatrix g zR zL i j ψ‖ = ‖ψ‖ := by
  let r : ℝ := (g ((zL - zR) / 2)).re
  have hr : g ((zL - zR) / 2) = (r : ℂ) := by apply Complex.ext <;> simp [r, him]
  let fR : ℝ := (1 - 3 * r ^ 2 / 4) / (2 * r)
  have hf : gnCouplingParam g (zL - zR) = (fR : ℂ) := by
    rw [gnCouplingParam_def, hr]; push_cast [fR]; rfl
  rw [gnSMatrix_def, LinearMap.smul_apply, norm_smul, norm_gnPhaseFactor_of_im_eq_zero him, one_mul,
    hf]
  exact norm_cayley_swap_real_apply i j fR ψ

/-- Norm preservation (unitarity) of `sameChiralitySMatrix` for real slope parameter $\alpha$. -/
theorem norm_sameChiralitySMatrix_real_apply {N : ℕ} (α : ℝ) (z₁ z₂ : ℝ) (i j : Fin N)
    (ψ : QubitSpace N) :
    ‖sameChiralitySMatrix (α : ℂ) z₁ z₂ i j ψ‖ = ‖ψ‖ := by
  rw [sameChiralitySMatrix_def]
  have hmul : (α : ℂ) * (z₂ - z₁ : ℂ) = ((α * (z₂ - z₁) : ℝ) : ℂ) := by push_cast; ring
  rw [mul_assoc, hmul]
  exact norm_cayley_swap_real_apply i j (α * (z₂ - z₁)) ψ

private lemma commute_gnSMatrix_of_commute {N : ℕ} (g : ℝ → ℂ) (zR zL : ℝ) (i j : Fin N)
    {T : Module.End ℂ (QubitSpace N)} (hT : Commute (siteSwapOp i j) T) :
    Commute (gnSMatrix g zR zL i j) T := by
  rw [gnSMatrix_def]
  exact ((((Commute.one_left T).smul_left _).add_left hT).smul_left _).smul_left _

private lemma commute_sameChiralitySMatrix_of_commute {N : ℕ} (α : ℂ) (z₁ z₂ : ℝ) (i j : Fin N)
    {T : Module.End ℂ (QubitSpace N)} (hT : Commute (siteSwapOp i j) T) :
    Commute (sameChiralitySMatrix α z₁ z₂ i j) T := by
  rw [sameChiralitySMatrix_def]
  exact (((Commute.one_left T).smul_left _).add_left hT).smul_left _

/-- Global $\mathrm{SU}(2)$ $S^x$ invariance of `gnSMatrix`. -/
theorem commute_gnSMatrix_totalSpinX {N : ℕ} (g : ℝ → ℂ) (zR zL : ℝ) (i j : Fin N) :
    Commute (gnSMatrix g zR zL i j) (totalSpinX N) :=
  commute_gnSMatrix_of_commute g zR zL i j (commute_siteSwapOp_totalSpinX i j)

/-- Global $\mathrm{SU}(2)$ $S^y$ invariance of `gnSMatrix`. -/
theorem commute_gnSMatrix_totalSpinY {N : ℕ} (g : ℝ → ℂ) (zR zL : ℝ) (i j : Fin N) :
    Commute (gnSMatrix g zR zL i j) (totalSpinY N) :=
  commute_gnSMatrix_of_commute g zR zL i j (commute_siteSwapOp_totalSpinY i j)

/-- Global $\mathrm{SU}(2)$ $S^z$ invariance of `gnSMatrix`. -/
theorem commute_gnSMatrix_totalSpinZ {N : ℕ} (g : ℝ → ℂ) (zR zL : ℝ) (i j : Fin N) :
    Commute (gnSMatrix g zR zL i j) (totalSpinZ N) :=
  commute_gnSMatrix_of_commute g zR zL i j (commute_siteSwapOp_totalSpinZ i j)

/-- Global $\mathbb{Z}_2$ spin-flip invariance of `gnSMatrix`. -/
theorem commute_gnSMatrix_globalSpinFlipOp {N : ℕ} (g : ℝ → ℂ) (zR zL : ℝ) (i j : Fin N) :
    Commute (gnSMatrix g zR zL i j) (globalSpinFlipOp N) :=
  commute_gnSMatrix_of_commute g zR zL i j (commute_siteSwapOp_globalSpinFlipOp i j)

/-- Global $\mathrm{SU}(2)$ $S^x$ invariance of `sameChiralitySMatrix`. -/
theorem commute_sameChiralitySMatrix_totalSpinX {N : ℕ} (α : ℂ) (z₁ z₂ : ℝ) (i j : Fin N) :
    Commute (sameChiralitySMatrix α z₁ z₂ i j) (totalSpinX N) :=
  commute_sameChiralitySMatrix_of_commute α z₁ z₂ i j (commute_siteSwapOp_totalSpinX i j)

/-- Global $\mathrm{SU}(2)$ $S^y$ invariance of `sameChiralitySMatrix`. -/
theorem commute_sameChiralitySMatrix_totalSpinY {N : ℕ} (α : ℂ) (z₁ z₂ : ℝ) (i j : Fin N) :
    Commute (sameChiralitySMatrix α z₁ z₂ i j) (totalSpinY N) :=
  commute_sameChiralitySMatrix_of_commute α z₁ z₂ i j (commute_siteSwapOp_totalSpinY i j)

/-- Global $\mathrm{SU}(2)$ $S^z$ invariance of `sameChiralitySMatrix`. -/
theorem commute_sameChiralitySMatrix_totalSpinZ {N : ℕ} (α : ℂ) (z₁ z₂ : ℝ) (i j : Fin N) :
    Commute (sameChiralitySMatrix α z₁ z₂ i j) (totalSpinZ N) :=
  commute_sameChiralitySMatrix_of_commute α z₁ z₂ i j (commute_siteSwapOp_totalSpinZ i j)

/-- Global $\mathbb{Z}_2$ spin-flip invariance of `sameChiralitySMatrix`. -/
theorem commute_sameChiralitySMatrix_globalSpinFlipOp {N : ℕ} (α : ℂ) (z₁ z₂ : ℝ) (i j : Fin N) :
    Commute (sameChiralitySMatrix α z₁ z₂ i j) (globalSpinFlipOp N) :=
  commute_sameChiralitySMatrix_of_commute α z₁ z₂ i j (commute_siteSwapOp_globalSpinFlipOp i j)

end TwoParticleSMatrices

section FermionicAntisymmetrization

/-- Simultaneous permutation of fermion chirality, spatial position, and spin tensor site labels
(`eq:2pwf`, L210; `eq:npwf1`, L326). -/
def fermionPermAction {N : ℕ} (σ : Equiv.Perm (Fin N))
    (Φ : (Fin N → Chirality) → (Fin N → ℝ) → QubitSpace N)
    (χ : Fin N → Chirality) (x : Fin N → ℝ) : QubitSpace N :=
  WithLp.toLp 2 (fun s ↦ (Φ (χ ∘ σ) (x ∘ σ)).ofLp (s ∘ σ))

lemma fermionPermAction_def {N : ℕ} (σ : Equiv.Perm (Fin N))
    (Φ : (Fin N → Chirality) → (Fin N → ℝ) → QubitSpace N)
    (χ : Fin N → Chirality) (x : Fin N → ℝ) :
    fermionPermAction σ Φ χ x = WithLp.toLp 2 (fun s ↦ (Φ (χ ∘ σ) (x ∘ σ)).ofLp (s ∘ σ)) := by
  rfl

@[simp] lemma fermionPermAction_one {N : ℕ}
    (Φ : (Fin N → Chirality) → (Fin N → ℝ) → QubitSpace N) :
    fermionPermAction (1 : Equiv.Perm (Fin N)) Φ = Φ := by
  ext χ x s; rfl

theorem fermionPermAction_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N))
    (Φ : (Fin N → Chirality) → (Fin N → ℝ) → QubitSpace N) :
    fermionPermAction σ (fermionPermAction τ Φ) = fermionPermAction (σ * τ) Φ := by
  ext χ x s; rfl

/-- Fermionic antisymmetrization operator $\mathcal{A}$ (`eq:2pwf` L210, `eq:npwf1` L326) summing
signed simultaneous permutations over $S_N$. -/
def antisymmetrizeFock {N : ℕ} (Φ : (Fin N → Chirality) → (Fin N → ℝ) → QubitSpace N)
    (χ : Fin N → Chirality) (x : Fin N → ℝ) : QubitSpace N :=
  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPermAction σ Φ χ x

lemma antisymmetrizeFock_def {N : ℕ} (Φ : (Fin N → Chirality) → (Fin N → ℝ) → QubitSpace N)
    (χ : Fin N → Chirality) (x : Fin N → ℝ) :
    antisymmetrizeFock Φ χ x =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPermAction σ Φ χ x := by
  rfl

/-- Applying any particle permutation `τ` to `antisymmetrizeFock Φ` scales by `sign τ`. -/
theorem fermionPermAction_antisymmetrizeFock {N : ℕ} (τ : Equiv.Perm (Fin N))
    (Φ : (Fin N → Chirality) → (Fin N → ℝ) → QubitSpace N) :
    fermionPermAction τ (antisymmetrizeFock Φ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) • antisymmetrizeFock Φ := by
  ext χ x s
  simp only [fermionPermAction_def, antisymmetrizeFock_def, Pi.smul_apply,
    Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  dsimp only [Equiv.coe_mulLeft]
  rw [Equiv.Perm.sign_mul]
  have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  simp only [Units.val_mul, Int.cast_mul, Equiv.Perm.coe_mul]
  dsimp only [Function.comp_def]
  linear_combination ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (Φ (fun i ↦ χ (τ (σ i))) (fun i ↦ x (τ (σ i)))).ofLp (fun i ↦ s (τ (σ i))) * hsq.symm

/-- Exchanging two distinct fermions `i ≠ j` negates `antisymmetrizeFock Φ`. -/
theorem antisymmetrizeFock_swap {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (Φ : (Fin N → Chirality) → (Fin N → ℝ) → QubitSpace N) :
    fermionPermAction (Equiv.swap i j) (antisymmetrizeFock Φ) = -antisymmetrizeFock Φ := by
  rw [fermionPermAction_antisymmetrizeFock, Equiv.Perm.sign_swap hij]
  ext χ x s; simp

private lemma spinPerm_siteSwapOp {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N)
    (ψ : QubitSpace N) :
    (WithLp.toLp 2 (fun s ↦ (siteSwapOp i j ψ).ofLp (s ∘ σ)) : QubitSpace N) =
      siteSwapOp (σ i) (σ j) (WithLp.toLp 2 (fun s ↦ ψ.ofLp (s ∘ σ))) := by
  refine WithLp.ofLp_injective (p := 2) (funext fun s ↦ ?_)
  simp only [siteSwapOp_apply]
  refine congrArg ψ.ofLp (funext fun k ↦ ?_)
  by_cases h1 : k = i <;> by_cases h2 : k = j <;>
    simp [Equiv.swap_apply_def, h1, h2, σ.injective.eq_iff]

/-- `gnExchangeOp` commutes with simultaneous particle permutation `fermionPermAction`. -/
theorem gnExchangeOp_fermionPermAction {N : ℕ} (σ : Equiv.Perm (Fin N)) (g : ℂ)
    (Φ : (Fin N → Chirality) → (Fin N → ℝ) → QubitSpace N)
    (χ : Fin N → Chirality) (x : Fin N → ℝ) :
    gnExchangeOp χ g (fermionPermAction σ Φ χ x) =
      fermionPermAction σ (fun χ' x' ↦ gnExchangeOp χ' g (Φ χ' x')) χ x := by
  simp_rw [gnExchangeOp_eq_siteSwapOp]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    Module.End.one_eq_id, LinearMap.id_apply, fermionPermAction_def]
  have h1 : ∀ ψ : QubitSpace N,
      (2 * g) • ∑ i ∈ Finset.univ.filter (fun i ↦ χ i = .left),
        ∑ j ∈ Finset.univ.filter (fun j ↦ χ j = .right),
          ((2 : ℂ) • siteSwapOp i j ψ - ψ) =
      (2 * g) • ∑ i ∈ Finset.univ.filter (fun i ↦ (χ ∘ σ) i = .left),
        ∑ j ∈ Finset.univ.filter (fun j ↦ (χ ∘ σ) j = .right),
          ((2 : ℂ) • siteSwapOp (σ i) (σ j) ψ - ψ) := fun ψ ↦ by
    congr 1
    refine (Finset.sum_bij (fun i _ ↦ σ i)
      (fun i hi ↦ by simpa using hi)
      (fun a _ b _ hab ↦ σ.injective hab)
      (fun b hb ↦ ⟨σ.symm b, by simpa using hb, by simp⟩) fun i _ ↦ ?_).symm
    refine Finset.sum_bij (fun j _ ↦ σ j)
      (fun j hj ↦ by simpa using hj)
      (fun a _ b _ hab ↦ σ.injective hab)
      (fun b hb ↦ ⟨σ.symm b, by simpa using hb, by simp⟩) fun j _ ↦ rfl
  rw [h1]
  refine WithLp.ofLp_injective (p := 2) (funext fun s ↦ ?_)
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
    Finset.sum_apply, smul_eq_mul]
  refine congrArg (fun z ↦ 2 * g * z)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  have hsp := congrArg (fun v : QubitSpace N ↦ v.ofLp s)
    (spinPerm_siteSwapOp σ i j (Φ (χ ∘ σ) (x ∘ σ)))
  dsimp at hsp
  rw [hsp]

/-- `gnExchangeOp` commutes with fermionic antisymmetrization $\mathcal{A}$ (`eq:Hamiltonian`,
`eq:senp`). -/
theorem gnExchangeOp_antisymmetrizeFock {N : ℕ} (g : ℂ)
    (Φ : (Fin N → Chirality) → (Fin N → ℝ) → QubitSpace N)
    (χ : Fin N → Chirality) (x : Fin N → ℝ) :
    gnExchangeOp χ g (antisymmetrizeFock Φ χ x) =
      antisymmetrizeFock (fun χ' x' ↦ gnExchangeOp χ' g (Φ χ' x')) χ x := by
  rw [antisymmetrizeFock_def, antisymmetrizeFock_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, gnExchangeOp_fermionPermAction]

end FermionicAntisymmetrization

attribute [nolint defsWithUnderscore]
  instDecidableEqChirality instReprChirality instReprChirality.repr chiralitySign leftCount
  rightCount chiralityOf heaviside intervalCutoff lightConeR lightConeL dtPlusDx dtMinusDx
  gnKineticAction gnExchangeOp gnExchangeKernel chiralSector gnExchangeFockOp gnCouplingParam
  gnPhaseFactor gnPhaseCircle gnSMatrix sameChiralitySMatrix fermionPermAction antisymmetrizeFock

end Papers.arxiv_2510_14764

end
