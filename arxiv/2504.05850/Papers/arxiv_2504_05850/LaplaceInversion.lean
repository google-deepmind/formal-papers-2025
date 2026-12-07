module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.EffectiveLaplace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiffZPow

/-!
# Inverting the Spin Effective Laplace Operator

Formalizes Sections 8.1--8.3 (inversion theory and worked examples) of `arXiv:2504.05850v2`
(`gft2.tex`): the scalar and spin effective Laplace operators $\Box_\lambda$ (`\label{DeltaD}`) and
$\Box_\lambda^\alpha$ (`\label{boxalpha}`), operator splitting $\Box_\lambda^\alpha =
D_\lambda^\alpha + N^\alpha$ and nilpotency of $A = -(D_{\lambda,\mathrm{inv}}^\alpha \circ
N^\alpha)$ (`gft2.tex:1069--1075`), the truncated geometric-series inverse `spinBoxGeomInv`
(`gft2.tex:1074`), the bottom-up bootstrap algorithm (`\label{fF}`, `\label{eqfz2}`,
`\label{eqFz2}`, `\label{eqFf1}`), equivalence between the bootstrap solution and
`spinBoxGeomInv`, explicit spin-$1$ (`\label{matrix1}`, `\label{eqF1}`) and spin-$2$
(`\label{matrix2}`, `\label{eqF2}`) matrix/inversion formulas (`\label{exexplicit}`), the
invariant power identities (`\label{boxd1}`), and the regular-solution examples `\label{short}`
($D=4$, spin $1$) and `\label{exlong}` ($D=6$, spin $3$, `\label{eqresultlong}`).

## Main declarations

* `scalarBox`, `scalarBox_def`, `z1ContractZ2Deriv`, `z2LaplacianSlot`, `spinBox`,
  `spinBoxDiag`, `spinBoxNilp`, `spinBox_eq_diag_add_nilp`.
* `spinBoxNilp_eq_zero_of_support_lt`, `spinBoxNegInvNilp`,
  `spinBoxNegInvNilp_iterate_eq_zero`, `spinBoxGeomInv`, `spinBox_spinBoxGeomInv`.
* `slotSlice`, `bootstrapRem`, `bootstrapSlice`, `bootstrapSol`, `bootstrapRem_support_lt`,
  `spinBox_bootstrapSol`, `bootstrapSol_eq_spinBoxGeomInv`.
* `spin1BoxApply`, `spin1BoxInv`, `spin1BoxApply_spin1BoxInv`, `spinBox_fin1_eq_spin1BoxApply`,
  `bootstrapSol_fin1_eq_spin1BoxInv`.
* `spin2BoxApply`, `spin2BoxInv`, `spin2BoxApply_spin2BoxInv`, `spinBox_fin2_eq_spin2BoxApply`,
  `bootstrapSol_fin2_eq_spin2BoxInv`.
* `scalarBox_invPair_zpow`, `deltaOp_one_invPair_zpow`, `exampleShortSol`,
  `exampleShortRegSol`, `exampleShort_verify`, `exampleLongF3`, `exampleLongF2`,
  `exampleLongF1`, `exampleLongRegSol`, `exampleLong_verify`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`),
Section 8.1 (`\label{DeltaD}`, `\label{boxalpha}`, `\label{matrix1}`, `\label{matrix2}`,
lines 1014--1049) and Section 8.2 (`\label{fF}`, `\label{eqfz2}`, `\label{eqFz2}`,
`\label{eqFf1}`, `\label{exexplicit}`, `\label{eqF1}`, `\label{eqF2}`, `\label{short}`,
`\label{boxd1}`, `\label{exlong}`, `\label{eqresultlong}`, lines 1051--1122 & 1244--1336).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators Topology ContDiff
open Complex Finset

namespace Papers.arxiv_2504_05850

/-! ### Scalar and spin effective Laplace operators (`\label{DeltaD}`, `\label{boxalpha}`) -/

private lemma nonreal_open : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im

/-- Scalar effective Laplace operator $\Box_\lambda f(z) = \partial_z\partial_{\bar z} f(z) -
\lambda \delta_0 f(z)$ (`\label{DeltaD}`, `gft2.tex:1015`). -/
def scalarBox (lam : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := dz (dzBar f) z - lam * deltaOp 0 f z

theorem scalarBox_def (lam : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    scalarBox lam f z = dz (dzBar f) z - lam * deltaOp 0 f z := (rfl)

@[simp] theorem scalarBox_const (lam c z : ℂ) : scalarBox lam (fun _ ↦ c) z = 0 := by
  have h0 : dzBar (fun _ : ℂ ↦ c) = fun _ ↦ 0 := funext fun w ↦ dzBar_const c w
  simp [scalarBox_def, h0]

theorem scalarBox_congr {lam : ℂ} {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    scalarBox lam f z = scalarBox lam g z := by
  have hbar : dzBar f =ᶠ[𝓝 z] dzBar g := by
    filter_upwards [h.eventually_nhds] with w hw
    exact dzBar_congr hw
  rw [scalarBox_def, scalarBox_def, dz_congr hbar, deltaOp_congr h]

theorem scalarBox_const_mul (lam c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    scalarBox lam (fun w ↦ c * f w) z = c * scalarBox lam f z := by
  have hbar : dzBar (fun w ↦ c * f w) = fun w ↦ c * dzBar f w :=
    funext fun w ↦ dzBar_const_mul c f w
  simp only [scalarBox_def, hbar, dz_const_mul, deltaOp_const_mul]
  ring

theorem scalarBox_neg (lam : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    scalarBox lam (fun w ↦ -f w) z = -scalarBox lam f z := by
  simpa using scalarBox_const_mul lam (-1) f z

theorem scalarBox_add_of_contDiffOn_nonreal (lam : ℂ) {f g : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f {w : ℂ | w.im ≠ 0})
    (hg : ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0})
    {z : ℂ} (hz : z.im ≠ 0) :
    scalarBox lam (fun w ↦ f w + g w) z = scalarBox lam f z + scalarBox lam g z := by
  have hf2 := hf.contDiffAt (nonreal_open.mem_nhds hz)
  have hg2 := hg.contDiffAt (nonreal_open.mem_nhds hz)
  have hbar : dzBar (fun w ↦ f w + g w) =ᶠ[𝓝 z] fun w ↦ dzBar f w + dzBar g w := by
    filter_upwards [nonreal_open.mem_nhds hz] with w hw
    exact dzBar_add ((hf.contDiffAt (nonreal_open.mem_nhds hw)).differentiableAt (by norm_num))
      ((hg.contDiffAt (nonreal_open.mem_nhds hw)).differentiableAt (by norm_num))
  rw [scalarBox_def, scalarBox_def, scalarBox_def, dz_congr hbar,
    dz_add ((contDiffAt_dzBar hf2 (m := 1) (by norm_num)).differentiableAt (by norm_num))
      ((contDiffAt_dzBar hg2 (m := 1) (by norm_num)).differentiableAt (by norm_num)),
    deltaOp_add (hf2.differentiableAt (by norm_num)) (hg2.differentiableAt (by norm_num))]
  ring

theorem scalarBox_sub_of_contDiffOn_nonreal (lam : ℂ) {f g : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f {w : ℂ | w.im ≠ 0})
    (hg : ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0})
    {z : ℂ} (hz : z.im ≠ 0) :
    scalarBox lam (fun w ↦ f w - g w) z = scalarBox lam f z - scalarBox lam g z := by
  simpa [sub_eq_add_neg, scalarBox_neg] using
    scalarBox_add_of_contDiffOn_nonreal lam hf (ContDiffOn.neg hg) hz

/-! ### Component representation of $\Box_\lambda^\alpha$ and slot transitions -/

/-- Reassigns `x : I` from slot `1` ($\hat z_2$) to slot `0` ($\hat z_1$) (`gft2.tex:1023`). -/
def slot1ToSlot0 {I : Type*} [DecidableEq I] (ρ : PairPartition2 I) (x : I)
    (hx : ρ.slot x = some 1) : PairPartition2 I where
  pair := ρ.pair
  pair_involutive := ρ.pair_involutive
  slot y := if y = x then some 0 else ρ.slot y
  slot_isSome_iff y := by
    by_cases hy : y = x
    · subst hy; simp [ρ.pair_eq_self_of_slot_eq_some hx]
    · simp [hy, ρ.slot_isSome_iff y]

@[simp] theorem slot1ToSlot0_pair {I : Type*} [DecidableEq I] (ρ : PairPartition2 I) (x : I)
    (hx : ρ.slot x = some 1) : (slot1ToSlot0 ρ x hx).pair = ρ.pair := (rfl)

@[simp] theorem slot1ToSlot0_slot_self {I : Type*} [DecidableEq I] (ρ : PairPartition2 I) (x : I)
    (hx : ρ.slot x = some 1) : (slot1ToSlot0 ρ x hx).slot x = some 0 := by
  simp [slot1ToSlot0]

theorem slot1ToSlot0_slot_of_ne {I : Type*} [DecidableEq I] (ρ : PairPartition2 I) {x y : I}
    (hx : ρ.slot x = some 1) (hy : y ≠ x) : (slot1ToSlot0 ρ x hx).slot y = ρ.slot y := by
  simp [slot1ToSlot0, hy]

theorem slot1Count_slot1ToSlot0 {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : PairPartition2 I) (x : I) (hx : ρ.slot x = some 1) :
    (slot1ToSlot0 ρ x hx).slot1Count + 1 = ρ.slot1Count := by
  have hfilt : (Finset.univ.filter fun y : I ↦ (slot1ToSlot0 ρ x hx).slot y = some 1) =
      (Finset.univ.filter fun y : I ↦ ρ.slot y = some 1).erase x := by
    ext y
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
    by_cases hy : y = x
    · subst hy; rw [slot1ToSlot0_slot_self]; simp
    · rw [slot1ToSlot0_slot_of_ne ρ hx hy]; simp [hy]
  rw [PairPartition2.slot1Count_def, PairPartition2.slot1Count_def, hfilt]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

/-- Contracts `x ≠ y` in slot `1` of `ρ` into a new metric pair (`gft2.tex:1023`). -/
def pairSlot1Indices {I : Type*} [DecidableEq I] (ρ : PairPartition2 I) (x y : I)
    (hxy : x ≠ y) (hx : ρ.slot x = some 1) (hy : ρ.slot y = some 1) : PairPartition2 I where
  pair := Equiv.swap x y * ρ.pair
  pair_involutive w := by
    have hpx := ρ.pair_eq_self_of_slot_eq_some hx
    have hpy := ρ.pair_eq_self_of_slot_eq_some hy
    by_cases hwx : w = x
    · subst hwx; simp [hpx, hpy]
    · by_cases hwy : w = y
      · subst hwy; simp [hpx, hpy]
      · have hne_x : ρ.pair w ≠ x := fun h ↦ hwx (by simpa [hpx] using congrArg ρ.pair h)
        have hne_y : ρ.pair w ≠ y := fun h ↦ hwy (by simpa [hpy] using congrArg ρ.pair h)
        simp [Equiv.swap_apply_of_ne_of_ne hwx hwy, Equiv.swap_apply_of_ne_of_ne hne_x hne_y,
          ρ.apply_apply w]
  slot w := if w = x ∨ w = y then none else ρ.slot w
  slot_isSome_iff w := by
    have hpx := ρ.pair_eq_self_of_slot_eq_some hx
    have hpy := ρ.pair_eq_self_of_slot_eq_some hy
    by_cases hwx : w = x
    · subst hwx; simp [hpx, hxy.symm]
    · by_cases hwy : w = y
      · subst hwy; simp [hpy, hxy]
      · have hswap : Equiv.swap x y (ρ.pair w) = w ↔ ρ.pair w = w := by
          constructor
          · intro h
            by_cases hpx' : ρ.pair w = x
            · rw [hpx', Equiv.swap_apply_left] at h; exact False.elim (hwy h.symm)
            · by_cases hpy' : ρ.pair w = y
              · rw [hpy', Equiv.swap_apply_right] at h; exact False.elim (hwx h.symm)
              · rwa [Equiv.swap_apply_of_ne_of_ne hpx' hpy'] at h
          · intro h; rw [h, Equiv.swap_apply_of_ne_of_ne hwx hwy]
        simp [hwx, hwy, ρ.slot_isSome_iff w, hswap]

@[simp] theorem pairSlot1Indices_pair {I : Type*} [DecidableEq I] (ρ : PairPartition2 I) (x y : I)
    (hxy : x ≠ y) (hx : ρ.slot x = some 1) (hy : ρ.slot y = some 1) :
    (pairSlot1Indices ρ x y hxy hx hy).pair = Equiv.swap x y * ρ.pair := (rfl)

@[simp] theorem pairSlot1Indices_slot {I : Type*} [DecidableEq I] (ρ : PairPartition2 I) (x y : I)
    (hxy : x ≠ y) (hx : ρ.slot x = some 1) (hy : ρ.slot y = some 1) (w : I) :
    (pairSlot1Indices ρ x y hxy hx hy).slot w = if w = x ∨ w = y then none else ρ.slot w := (rfl)

theorem slot1Count_pairSlot1Indices {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : PairPartition2 I) {x y : I} (hxy : x ≠ y) (hx : ρ.slot x = some 1)
    (hy : ρ.slot y = some 1) :
    (pairSlot1Indices ρ x y hxy hx hy).slot1Count + 2 = ρ.slot1Count := by
  let s := Finset.univ.filter fun w : I ↦ ρ.slot w = some 1
  have h1 := Finset.card_erase_add_one
    (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩ :
      y ∈ s.erase x)
  have h2 := Finset.card_erase_add_one
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩ : x ∈ s)
  have hfilt : (Finset.univ.filter fun w : I ↦
      (pairSlot1Indices ρ x y hxy hx hy).slot w = some 1) = (s.erase x).erase y := by
    ext w
    by_cases hwx : w = x <;> by_cases hwy : w = y <;> simp [s, pairSlot1Indices, hwx, hwy]
  rw [PairPartition2.slot1Count_def, PairPartition2.slot1Count_def, hfilt]
  change ((s.erase x).erase y).card + 2 = s.card
  linarith [h1, h2]

/-- Component of $\hat z_1^\beta \partial_{\hat z_2^\beta} f^\alpha(z)$ along `π`. -/
def z1ContractZ2Deriv {I : Type*} [Fintype I] [DecidableEq I]
    (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) (z : ℂ) : ℂ :=
  ∑ ρ : PairPartition2 I, (Finset.univ.filter fun x : I ↦
    ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π).card * f ρ z

theorem z1ContractZ2Deriv_def {I : Type*} [Fintype I] [DecidableEq I]
    (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) (z : ℂ) :
    z1ContractZ2Deriv f π z = ∑ ρ : PairPartition2 I, (Finset.univ.filter fun x : I ↦
      ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π).card * f ρ z := (rfl)

/-- Component of $\partial_{\hat z_2^\beta}\partial_{\hat z_2^\beta} f^\alpha(z)$ along `π`. -/
def z2LaplacianSlot {I : Type*} [Fintype I] [DecidableEq I]
    (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) (z : ℂ) : ℂ :=
  ∑ ρ : PairPartition2 I, (Finset.univ.filter fun p : I × I ↦
    ∃ (hxy : p.1 ≠ p.2) (hx : ρ.slot p.1 = some 1) (hy : ρ.slot p.2 = some 1),
      pairSlot1Indices ρ p.1 p.2 hxy hx hy = π).card * f ρ z

theorem z2LaplacianSlot_def {I : Type*} [Fintype I] [DecidableEq I]
    (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) (z : ℂ) :
    z2LaplacianSlot f π z = ∑ ρ : PairPartition2 I, (Finset.univ.filter fun p : I × I ↦
      ∃ (hxy : p.1 ≠ p.2) (hx : ρ.slot p.1 = some 1) (hy : ρ.slot p.2 = some 1),
        pairSlot1Indices ρ p.1 p.2 hxy hx hy = π).card * f ρ z := (rfl)

/-- Diagonal part $D_\lambda^\alpha$ of $\Box_\lambda^\alpha$ (`gft2.tex:1023, 1070`). -/
def spinBoxDiag {I : Type*} [Fintype I] (lam : ℂ) (f : PairPartition2 I → ℂ → ℂ)
    (π : PairPartition2 I) (z : ℂ) : ℂ := scalarBox (lam + (π.slot1Count : ℂ)) (f π) z

theorem spinBoxDiag_def {I : Type*} [Fintype I] (lam : ℂ) (f : PairPartition2 I → ℂ → ℂ)
    (π : PairPartition2 I) (z : ℂ) :
    spinBoxDiag lam f π z = scalarBox (lam + (π.slot1Count : ℂ)) (f π) z := (rfl)

/-- Nilpotent part $N^\alpha = \delta_1\hat z_1^\beta\partial_{\hat z_2^\beta} +
\frac{1}{4}\partial_{\hat z_2^\beta}\partial_{\hat z_2^\beta}$ (`gft2.tex:1023, 1071`). -/
def spinBoxNilp {I : Type*} [Fintype I] [DecidableEq I] (f : PairPartition2 I → ℂ → ℂ)
    (π : PairPartition2 I) (z : ℂ) : ℂ :=
  deltaOp 1 (z1ContractZ2Deriv f π) z + (4 : ℂ)⁻¹ * z2LaplacianSlot f π z

theorem spinBoxNilp_def {I : Type*} [Fintype I] [DecidableEq I] (f : PairPartition2 I → ℂ → ℂ)
    (π : PairPartition2 I) (z : ℂ) :
    spinBoxNilp f π z =
      deltaOp 1 (z1ContractZ2Deriv f π) z + (4 : ℂ)⁻¹ * z2LaplacianSlot f π z := (rfl)

/-- Full spin effective Laplace operator $\Box_\lambda^\alpha$ (`\label{boxalpha}`,
`gft2.tex:1023`). -/
def spinBox {I : Type*} [Fintype I] [DecidableEq I] (lam : ℂ) (f : PairPartition2 I → ℂ → ℂ)
    (π : PairPartition2 I) (z : ℂ) : ℂ := spinBoxDiag lam f π z + spinBoxNilp f π z

theorem spinBox_def {I : Type*} [Fintype I] [DecidableEq I] (lam : ℂ)
    (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) (z : ℂ) :
    spinBox lam f π z = spinBoxDiag lam f π z + spinBoxNilp f π z := (rfl)

theorem spinBox_eq_diag_add_nilp {I : Type*} [Fintype I] [DecidableEq I] (lam : ℂ)
    (f : PairPartition2 I → ℂ → ℂ) :
    spinBox lam f = fun π z ↦ spinBoxDiag lam f π z + spinBoxNilp f π z :=
  funext fun π ↦ funext fun z ↦ spinBox_def lam f π z

/-! ### Linearity and slot-degree support lemmas -/

theorem spinBoxNilp_zero {I : Type*} [Fintype I] [DecidableEq I]
    (π : PairPartition2 I) (z : ℂ) : spinBoxNilp (fun _ _ ↦ 0) π z = 0 := by
  have h1 : z1ContractZ2Deriv (fun _ _ ↦ (0 : ℂ)) π = fun _ ↦ 0 :=
    funext fun w ↦ by simp [z1ContractZ2Deriv_def]
  have h2 : z2LaplacianSlot (fun _ _ ↦ (0 : ℂ)) π z = 0 := by simp [z2LaplacianSlot_def]
  rw [spinBoxNilp_def, h1, deltaOp_const, h2]; ring

theorem spinBox_zero {I : Type*} [Fintype I] [DecidableEq I] (lam : ℂ)
    (π : PairPartition2 I) (z : ℂ) : spinBox lam (fun _ _ ↦ 0) π z = 0 := by
  simp [spinBox_def, spinBoxDiag_def, spinBoxNilp_zero]

theorem z1ContractZ2Deriv_add {I : Type*} [Fintype I] [DecidableEq I]
    (f g : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) (z : ℂ) :
    z1ContractZ2Deriv (fun ρ w ↦ f ρ w + g ρ w) π z =
      z1ContractZ2Deriv f π z + z1ContractZ2Deriv g π z := by
  simp only [z1ContractZ2Deriv_def, mul_add, Finset.sum_add_distrib]

theorem z2LaplacianSlot_add {I : Type*} [Fintype I] [DecidableEq I]
    (f g : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) (z : ℂ) :
    z2LaplacianSlot (fun ρ w ↦ f ρ w + g ρ w) π z =
      z2LaplacianSlot f π z + z2LaplacianSlot g π z := by
  simp only [z2LaplacianSlot_def, mul_add, Finset.sum_add_distrib]

theorem spinBoxNilp_congr_fun {I : Type*} [Fintype I] [DecidableEq I]
    {f g : PairPartition2 I → ℂ → ℂ} (h : ∀ ρ w, f ρ w = g ρ w)
    (π : PairPartition2 I) (z : ℂ) : spinBoxNilp f π z = spinBoxNilp g π z := by
  have hfg : f = g := funext fun ρ ↦ funext fun w ↦ h ρ w; rw [hfg]

private lemma differentiableAt_z1ContractZ2Deriv {I : Type*} [Fintype I] [DecidableEq I]
    {f : PairPartition2 I → ℂ → ℂ} {z : ℂ} (hf : ∀ ρ, DifferentiableAt ℝ (f ρ) z)
    (π : PairPartition2 I) : DifferentiableAt ℝ (z1ContractZ2Deriv f π) z := by
  rw [show z1ContractZ2Deriv f π = fun w ↦ ∑ ρ : PairPartition2 I,
      ((Finset.univ.filter fun x : I ↦
        ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π).card : ℂ) * f ρ w from rfl]
  exact DifferentiableAt.fun_sum fun ρ _ ↦ DifferentiableAt.mul (differentiableAt_const _) (hf ρ)

theorem spinBoxNilp_add_of_differentiableOn_nonreal {I : Type*} [Fintype I] [DecidableEq I]
    {f g : PairPartition2 I → ℂ → ℂ}
    (hf : ∀ ρ, DifferentiableOn ℝ (f ρ) {w : ℂ | w.im ≠ 0})
    (hg : ∀ ρ, DifferentiableOn ℝ (g ρ) {w : ℂ | w.im ≠ 0})
    (π : PairPartition2 I) (z : ℂ) :
    spinBoxNilp (fun ρ w ↦ f ρ w + g ρ w) π z = spinBoxNilp f π z + spinBoxNilp g π z := by
  have hz1 : z1ContractZ2Deriv (fun ρ w ↦ f ρ w + g ρ w) π =
      fun w ↦ z1ContractZ2Deriv f π w + z1ContractZ2Deriv g π w :=
    funext fun w ↦ z1ContractZ2Deriv_add f g π w
  have hdf : DifferentiableOn ℝ (z1ContractZ2Deriv f π) {w : ℂ | w.im ≠ 0} := fun w hw ↦
    (differentiableAt_z1ContractZ2Deriv
      (fun ρ ↦ (hf ρ).differentiableAt (nonreal_open.mem_nhds hw)) π).differentiableWithinAt
  have hdg : DifferentiableOn ℝ (z1ContractZ2Deriv g π) {w : ℂ | w.im ≠ 0} := fun w hw ↦
    (differentiableAt_z1ContractZ2Deriv
      (fun ρ ↦ (hg ρ).differentiableAt (nonreal_open.mem_nhds hw)) π).differentiableWithinAt
  rw [spinBoxNilp_def, spinBoxNilp_def, spinBoxNilp_def, hz1,
    deltaOp_add_of_differentiableOn_nonreal 1 hdf hdg z, z2LaplacianSlot_add]
  ring

theorem spinBox_add_of_contDiffOn_nonreal {I : Type*} [Fintype I] [DecidableEq I] (lam : ℂ)
    {f g : PairPartition2 I → ℂ → ℂ}
    (hf : ∀ ρ, ContDiffOn ℝ 2 (f ρ) {w : ℂ | w.im ≠ 0})
    (hg : ∀ ρ, ContDiffOn ℝ 2 (g ρ) {w : ℂ | w.im ≠ 0})
    (π : PairPartition2 I) {z : ℂ} (hz : z.im ≠ 0) :
    spinBox lam (fun ρ w ↦ f ρ w + g ρ w) π z = spinBox lam f π z + spinBox lam g π z := by
  rw [spinBox_def, spinBox_def, spinBox_def, spinBoxDiag_def, spinBoxDiag_def, spinBoxDiag_def,
    scalarBox_add_of_contDiffOn_nonreal (lam + (π.slot1Count : ℂ)) (hf π) (hg π) hz,
    spinBoxNilp_add_of_differentiableOn_nonreal (fun ρ ↦ (hf ρ).differentiableOn (by norm_num))
      (fun ρ ↦ (hg ρ).differentiableOn (by norm_num)) π z]
  ring

theorem z1ContractZ2Deriv_eq_zero_of_support_le {I : Type*} [Fintype I] [DecidableEq I]
    {f : PairPartition2 I → ℂ → ℂ} {k : ℕ} (hf : ∀ ρ, k ≤ ρ.slot1Count → ∀ w, f ρ w = 0)
    {π : PairPartition2 I} (hπ : k ≤ π.slot1Count + 1) (z : ℂ) :
    z1ContractZ2Deriv f π z = 0 := by
  rw [z1ContractZ2Deriv_def]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  by_cases hc : (Finset.univ.filter fun x : I ↦
      ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π).card = 0
  · simp [hc]
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
    obtain ⟨hx1, rfl⟩ := (Finset.mem_filter.mp hx).2
    have := slot1Count_slot1ToSlot0 ρ x hx1; simp [hf ρ (by omega) z]

theorem z2LaplacianSlot_eq_zero_of_support_le {I : Type*} [Fintype I] [DecidableEq I]
    {f : PairPartition2 I → ℂ → ℂ} {k : ℕ} (hf : ∀ ρ, k ≤ ρ.slot1Count → ∀ w, f ρ w = 0)
    {π : PairPartition2 I} (hπ : k ≤ π.slot1Count + 2) (z : ℂ) :
    z2LaplacianSlot f π z = 0 := by
  rw [z2LaplacianSlot_def]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  by_cases hc : (Finset.univ.filter fun p : I × I ↦ ∃ (hxy : p.1 ≠ p.2) (hx : ρ.slot p.1 = some 1)
      (hy : ρ.slot p.2 = some 1), pairSlot1Indices ρ p.1 p.2 hxy hx hy = π).card = 0
  · simp [hc]
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
    obtain ⟨hxy, hx, hy, rfl⟩ := (Finset.mem_filter.mp hp).2
    have := slot1Count_pairSlot1Indices ρ hxy hx hy; simp [hf ρ (by omega) z]

/-- Strict slot-degree drop of $N^\alpha$ (`gft2.tex:1070`). -/
theorem spinBoxNilp_eq_zero_of_support_lt {I : Type*} [Fintype I] [DecidableEq I]
    {f : PairPartition2 I → ℂ → ℂ} {k : ℕ} (hf : ∀ ρ, k ≤ ρ.slot1Count → ∀ w, f ρ w = 0)
    {π : PairPartition2 I} (hπ : k ≤ π.slot1Count + 1) (z : ℂ) : spinBoxNilp f π z = 0 := by
  have hz1 : z1ContractZ2Deriv f π = fun _ ↦ 0 :=
    funext fun w ↦ z1ContractZ2Deriv_eq_zero_of_support_le hf hπ w
  rw [spinBoxNilp_def, hz1, deltaOp_const, z2LaplacianSlot_eq_zero_of_support_le hf (by omega) z]
  ring

theorem slot1Count_le_card {I : Type*} [Fintype I] (π : PairPartition2 I) :
    π.slot1Count ≤ Fintype.card I := by
  rw [PairPartition2.slot1Count_def]; exact Finset.card_filter_le _ _

/-! ### Operator splitting, nilpotency, and geometric-series inversion (`gft2.tex:1069-1075`) -/

/-- Family of right-inverses $R_j$ for $\Box_{\lambda + j}$ ($j \in \mathbb{N}$). -/
def spinBoxDiagInv {I : Type*} [Fintype I] (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) : ℂ → ℂ := R π.slot1Count (f π)

theorem spinBoxDiagInv_def {I : Type*} [Fintype I] (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) :
    spinBoxDiagInv R f π = R π.slot1Count (f π) := (rfl)

/-- Nilpotent step operator $A = -(D_{\lambda,\mathrm{inv}}^\alpha \circ N^\alpha)$
(`gft2.tex:1074`). -/
def spinBoxNegInvNilp {I : Type*} [Fintype I] [DecidableEq I] (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) (z : ℂ) : ℂ :=
  -spinBoxDiagInv R (spinBoxNilp f) π z

theorem spinBoxNegInvNilp_def {I : Type*} [Fintype I] [DecidableEq I]
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I)
    (z : ℂ) :
    spinBoxNegInvNilp R f π z = -R π.slot1Count (spinBoxNilp f π) z := (rfl)

theorem spinBoxNegInvNilp_iterate_support {I : Type*} [Fintype I] [DecidableEq I]
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (hR0 : ∀ j, R j 0 = 0) (f : PairPartition2 I → ℂ → ℂ) :
    ∀ k : ℕ, ∀ π : PairPartition2 I, Fintype.card I + 1 ≤ π.slot1Count + k →
      ∀ z : ℂ, ((spinBoxNegInvNilp R)^[k] f) π z = 0 := by
  intro k; induction k with
  | zero => intro π hπ _; have := slot1Count_le_card π; omega
  | succ k ih =>
    intro π hπ z; rw [Function.iterate_succ_apply', spinBoxNegInvNilp_def]
    have hnilp : spinBoxNilp ((spinBoxNegInvNilp R)^[k] f) π = 0 := funext fun w ↦
      spinBoxNilp_eq_zero_of_support_lt (k := Fintype.card I + 1 - k)
        (fun ρ hρ u ↦ ih ρ (by omega) u) (by omega) w
    rw [hnilp, hR0, Pi.zero_apply, neg_zero]

/-- Nilpotency $A^{|I| + 1} f = 0$ (`gft2.tex:1070--1075`). -/
theorem spinBoxNegInvNilp_iterate_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (hR0 : ∀ j, R j 0 = 0) (f : PairPartition2 I → ℂ → ℂ) :
    (spinBoxNegInvNilp R)^[Fintype.card I + 1] f = 0 :=
  funext fun π ↦ funext fun z ↦
    spinBoxNegInvNilp_iterate_support R hR0 f (Fintype.card I + 1) π (by omega) z

/-- Truncated geometric-series inverse (`gft2.tex:1074`). -/
def spinBoxGeomInv {I : Type*} [Fintype I] [DecidableEq I] (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (Fintype.card I + 1),
    ((spinBoxNegInvNilp R)^[k] (spinBoxDiagInv R f)) π z

theorem spinBoxGeomInv_def {I : Type*} [Fintype I] [DecidableEq I] (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) (z : ℂ) :
    spinBoxGeomInv R f π z = ∑ k ∈ Finset.range (Fintype.card I + 1),
      ((spinBoxNegInvNilp R)^[k] (spinBoxDiagInv R f)) π z := (rfl)

private lemma spinBox_sum_of_contDiffOn_nonreal {I ι : Type*} [Fintype I] [DecidableEq I]
    (s : Finset ι) (lam : ℂ) {g : ι → PairPartition2 I → ℂ → ℂ}
    (hg : ∀ i ∈ s, ∀ ρ, ContDiffOn ℝ 2 (g i ρ) {w : ℂ | w.im ≠ 0})
    (π : PairPartition2 I) {z : ℂ} (hz : z.im ≠ 0) :
    spinBox lam (fun ρ w ↦ ∑ i ∈ s, g i ρ w) π z = ∑ i ∈ s, spinBox lam (g i) π z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spinBox_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [spinBox_add_of_contDiffOn_nonreal lam (fun ρ ↦ hg a (Finset.mem_insert_self a s) ρ)
      (fun ρ ↦ ContDiffOn.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi) ρ) π hz,
      ih fun i hi ρ ↦ hg i (Finset.mem_insert_of_mem hi) ρ]

/-- Geometric-series inversion theorem (`gft2.tex:1074`). -/
theorem spinBox_spinBoxGeomInv {I : Type*} [Fintype I] [DecidableEq I] (lam : ℂ)
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (hR0 : ∀ j, R j 0 = 0)
    (hRinv : ∀ j : ℕ, ∀ g, ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0} → ∀ z : ℂ, z.im ≠ 0 →
      scalarBox (lam + (j : ℂ)) (R j g) z = g z)
    (f : PairPartition2 I → ℂ → ℂ) (hf : ∀ ρ, ContDiffOn ℝ 2 (f ρ) {w : ℂ | w.im ≠ 0})
    (hRsmooth_all : ∀ k ρ,
      ContDiffOn ℝ 2 (((spinBoxNegInvNilp R)^[k] (spinBoxDiagInv R f)) ρ) {w : ℂ | w.im ≠ 0})
    (hN_smooth : ∀ k ρ,
      ContDiffOn ℝ 2 (spinBoxNilp ((spinBoxNegInvNilp R)^[k] (spinBoxDiagInv R f)) ρ)
        {w : ℂ | w.im ≠ 0})
    (π : PairPartition2 I) {z : ℂ} (hz : z.im ≠ 0) :
    spinBox lam (spinBoxGeomInv R f) π z = f π z := by
  let g : ℕ → PairPartition2 I → ℂ → ℂ := fun k ↦ (spinBoxNegInvNilp R)^[k] (spinBoxDiagInv R f)
  have hAinv : ∀ k ρ, ∀ w : ℂ, w.im ≠ 0 →
      spinBoxDiag lam (g (k + 1)) ρ w = -spinBoxNilp (g k) ρ w := fun k ρ w hw ↦ by
    have hg_eq : g (k + 1) ρ = fun u ↦ -(R ρ.slot1Count (spinBoxNilp (g k) ρ) u) :=
      funext fun u ↦ by simp only [g, Function.iterate_succ_apply', spinBoxNegInvNilp_def]
    rw [spinBoxDiag_def, hg_eq, scalarBox_neg, hRinv ρ.slot1Count _ (hN_smooth k ρ) w hw]
  have hterm : spinBox lam (spinBoxGeomInv R f) π z =
      ∑ k ∈ Finset.range (Fintype.card I + 1), spinBox lam (g k) π z := by
    rw [show spinBoxGeomInv R f = fun ρ w ↦
      ∑ k ∈ Finset.range (Fintype.card I + 1), g k ρ w from funext fun ρ ↦ funext fun w ↦
      spinBoxGeomInv_def R f ρ w]
    exact spinBox_sum_of_contDiffOn_nonreal _ lam (fun k _ ρ ↦ hRsmooth_all k ρ) π hz
  have hnilp_top : spinBoxNilp (g (Fintype.card I)) π z = 0 := by
    have hrel := hAinv (Fintype.card I) π z hz
    rw [show g (Fintype.card I + 1) = 0 from
        spinBoxNegInvNilp_iterate_eq_zero R hR0 (spinBoxDiagInv R f),
      spinBoxDiag_def, show (0 : PairPartition2 I → ℂ → ℂ) π = fun _ ↦ 0 from rfl,
      scalarBox_const] at hrel
    exact neg_eq_zero.mp hrel.symm
  have htelescop : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (spinBoxDiag lam (g k) π z + spinBoxNilp (g k) π z) =
      spinBoxDiag lam (g 0) π z + spinBoxNilp (g n) π z := fun n ↦ by
    induction n with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; have hrel := hAinv N π z hz; linear_combination hrel
  rw [hterm, Finset.sum_congr rfl fun k _ ↦ spinBox_def lam (g k) π z, htelescop, hnilp_top,
    add_zero]
  exact hRinv π.slot1Count (f π) (hf π) z hz

/-! ### Bottom-up bootstrap (`\label{fF}`, `\label{eqfz2}`, `\label{eqFz2}`, `\label{eqFf1}`) -/

/-- Extracts the slot-`j` slice (`f_j^\alpha` in `\label{eqfz2}`, `gft2.tex:1084`). -/
def slotSlice {I : Type*} [Fintype I] (j : ℕ) (f : PairPartition2 I → ℂ → ℂ)
    (π : PairPartition2 I) (z : ℂ) : ℂ := if π.slot1Count = j then f π z else 0

theorem slotSlice_def {I : Type*} [Fintype I] (j : ℕ) (f : PairPartition2 I → ℂ → ℂ)
    (π : PairPartition2 I) (z : ℂ) :
    slotSlice j f π z = if π.slot1Count = j then f π z else 0 := (rfl)

@[simp] theorem slotSlice_of_eq {I : Type*} [Fintype I] {j : ℕ} {f : PairPartition2 I → ℂ → ℂ}
    {π : PairPartition2 I} (h : π.slot1Count = j) (z : ℂ) : slotSlice j f π z = f π z := by
  rw [slotSlice_def, ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h)]

@[simp] theorem slotSlice_of_ne {I : Type*} [Fintype I] {j : ℕ} {f : PairPartition2 I → ℂ → ℂ}
    {π : PairPartition2 I} (h : π.slot1Count ≠ j) (z : ℂ) : slotSlice j f π z = 0 := by
  rw [slotSlice_def, ite_eq_right_iff.mpr fun heq ↦ False.elim (h heq)]

/-- State of the descending-slot bootstrap algorithm at step `m`. -/
def bootstrapRec {I : Type*} [Fintype I] [DecidableEq I] (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (f : PairPartition2 I → ℂ → ℂ) :
    ℕ → (PairPartition2 I → ℂ → ℂ) × (ℕ → PairPartition2 I → ℂ → ℂ)
  | 0 => (f, fun _ _ _ ↦ 0)
  | m + 1 =>
    let prev := bootstrapRec R f m; let k := Fintype.card I - m
    let Fk : PairPartition2 I → ℂ → ℂ :=
      fun π z ↦ if π.slot1Count = k then R k (prev.1 π) z else 0
    (fun π z ↦ prev.1 π z - slotSlice k prev.1 π z - spinBoxNilp Fk π z,
     fun j ↦ if j = k then Fk else prev.2 j)

/-- Remaining RHS `g_k^\alpha` after processing down to `k` (`\label{eqFf1}`). -/
def bootstrapRem {I : Type*} [Fintype I] [DecidableEq I] (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (f : PairPartition2 I → ℂ → ℂ) (m : ℕ) : PairPartition2 I → ℂ → ℂ := (bootstrapRec R f m).1

/-- Slice solution `F_j^\alpha` produced at slot `j` (`\label{eqFz2}`). -/
def bootstrapSlice {I : Type*} [Fintype I] [DecidableEq I] (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (f : PairPartition2 I → ℂ → ℂ) (j : ℕ) : PairPartition2 I → ℂ → ℂ :=
  (bootstrapRec R f (Fintype.card I + 1)).2 j

/-- Total bootstrap solution $F^\alpha = \sum_{j=0}^{|I|} F_j^\alpha$ (`gft2.tex:1100`). -/
def bootstrapSol {I : Type*} [Fintype I] [DecidableEq I] (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (f : PairPartition2 I → ℂ → ℂ) (π : PairPartition2 I) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (Fintype.card I + 1), bootstrapSlice R f j π z

theorem bootstrapRem_zero {I : Type*} [Fintype I] [DecidableEq I]
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (f : PairPartition2 I → ℂ → ℂ) : bootstrapRem R f 0 = f := (rfl)

theorem bootstrapRem_succ {I : Type*} [Fintype I] [DecidableEq I]
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (f : PairPartition2 I → ℂ → ℂ) (m : ℕ)
    (π : PairPartition2 I) (z : ℂ) :
    bootstrapRem R f (m + 1) π z =
      bootstrapRem R f m π z - slotSlice (Fintype.card I - m) (bootstrapRem R f m) π z -
        spinBoxNilp (fun ρ w ↦ if ρ.slot1Count = Fintype.card I - m then
          R (Fintype.card I - m) (bootstrapRem R f m ρ) w else 0) π z := (rfl)

theorem bootstrapRem_support_lt {I : Type*} [Fintype I] [DecidableEq I]
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (f : PairPartition2 I → ℂ → ℂ) :
    ∀ m : ℕ, m ≤ Fintype.card I + 1 → ∀ π : PairPartition2 I,
      Fintype.card I + 1 - m ≤ π.slot1Count → ∀ z : ℂ, bootstrapRem R f m π z = 0 := by
  intro m hm; induction m with
  | zero => intro π hπ _; have := slot1Count_le_card π; omega
  | succ m ih =>
    intro π hπ z; rw [bootstrapRem_succ]; set k := Fintype.card I - m
    have hnilp : spinBoxNilp
        (fun ρ w ↦ if ρ.slot1Count = k then R k (bootstrapRem R f m ρ) w else 0) π z = 0 :=
      spinBoxNilp_eq_zero_of_support_lt (k := k + 1)
        (fun ρ hρ _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (by omega)) (by omega) z
    rw [hnilp, sub_zero]
    by_cases hpk : π.slot1Count = k
    · simp [slotSlice_of_eq hpk]
    · simp only [slotSlice_of_ne hpk, sub_zero]; exact ih (by omega) π (by omega) z

private lemma bootstrapSlice_eq_at_step {I : Type*} [Fintype I] [DecidableEq I]
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (f : PairPartition2 I → ℂ → ℂ)
    (m j : ℕ) (hm : m ≤ Fintype.card I + 1) (hj : Fintype.card I + 1 - m ≤ j) :
    (bootstrapRec R f (Fintype.card I + 1)).2 j = (bootstrapRec R f m).2 j := by
  have hstep : ∀ n, m ≤ n → n ≤ Fintype.card I + 1 →
      (bootstrapRec R f n).2 j = (bootstrapRec R f m).2 j := fun n hmn hn ↦ by
    induction n with
    | zero => rw [show m = 0 by omega]
    | succ n ihn =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · dsimp only [bootstrapRec]
        rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (by omega)]
        exact ihn (Nat.lt_succ_iff.mp hlt) (by omega)
  exact hstep (Fintype.card I + 1) hm le_rfl

theorem bootstrapSlice_eq {I : Type*} [Fintype I] [DecidableEq I]
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (f : PairPartition2 I → ℂ → ℂ) (j : ℕ)
    (hj : j ≤ Fintype.card I) :
    bootstrapSlice R f j = fun π z ↦
      if π.slot1Count = j then R j (bootstrapRem R f (Fintype.card I - j) π) z else 0 := by
  unfold bootstrapSlice
  rw [bootstrapSlice_eq_at_step R f (Fintype.card I - j + 1) j (by omega) (by omega)]
  dsimp only [bootstrapRec]
  have hk : Fintype.card I - (Fintype.card I - j) = j := by omega
  rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hk.symm), hk]
  rfl

theorem bootstrapSol_eq_slice_at {I : Type*} [Fintype I] [DecidableEq I]
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (f : PairPartition2 I → ℂ → ℂ)
    (π : PairPartition2 I) (z : ℂ) :
    bootstrapSol R f π z = bootstrapSlice R f π.slot1Count π z := by
  unfold bootstrapSol; have hle := slot1Count_le_card π
  refine Finset.sum_eq_single π.slot1Count (fun j hj hne ↦ ?_)
    (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega))))
  rw [bootstrapSlice_eq R f j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hne heq.symm)

private lemma spinBoxNilp_sum_nonreal {I ι : Type*} [Fintype I] [DecidableEq I] (s : Finset ι)
    (g : ι → PairPartition2 I → ℂ → ℂ)
    (hg : ∀ i ∈ s, ∀ ρ, DifferentiableOn ℝ (g i ρ) {w : ℂ | w.im ≠ 0})
    (π : PairPartition2 I) (z : ℂ) :
    spinBoxNilp (fun ρ w ↦ ∑ i ∈ s, g i ρ w) π z = ∑ i ∈ s, spinBoxNilp (g i) π z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spinBoxNilp_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [spinBoxNilp_add_of_differentiableOn_nonreal (hg a (Finset.mem_insert_self a s))
      (fun ρ ↦ DifferentiableOn.fun_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi) ρ) π z,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Bootstrap correctness (`gft2.tex:1091--1100`). -/
theorem spinBox_bootstrapSol {I : Type*} [Fintype I] [DecidableEq I] (lam : ℂ)
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (hRinv : ∀ j : ℕ, ∀ g, ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0} → ∀ z : ℂ, z.im ≠ 0 →
      scalarBox (lam + (j : ℂ)) (R j g) z = g z)
    (f : PairPartition2 I → ℂ → ℂ)
    (hrem_smooth : ∀ m ≤ Fintype.card I, ∀ ρ,
      ContDiffOn ℝ 2 (bootstrapRem R f m ρ) {w : ℂ | w.im ≠ 0})
    (hsol_smooth : ∀ j ≤ Fintype.card I, ∀ ρ,
      ContDiffOn ℝ 2 (bootstrapSlice R f j ρ) {w : ℂ | w.im ≠ 0})
    (π : PairPartition2 I) {z : ℂ} (hz : z.im ≠ 0) :
    spinBox lam (bootstrapSol R f) π z = f π z := by
  have hle := slot1Count_le_card π
  have hdiag : spinBoxDiag lam (bootstrapSol R f) π z =
      bootstrapRem R f (Fintype.card I - π.slot1Count) π z := by
    have hfn : bootstrapSol R f π = bootstrapSlice R f π.slot1Count π :=
      funext fun w ↦ bootstrapSol_eq_slice_at R f π w
    have hslice' : bootstrapSlice R f π.slot1Count π =
        R π.slot1Count (bootstrapRem R f (Fintype.card I - π.slot1Count) π) :=
      funext fun w ↦ by
        rw [congrFun (congrFun (bootstrapSlice_eq R f π.slot1Count hle) π) w]
        exact ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl)
    rw [spinBoxDiag_def, hfn, hslice']
    exact hRinv π.slot1Count _ (hrem_smooth _ (by omega) π) z hz
  have hnilp_sum := spinBoxNilp_sum_nonreal (Finset.range (Fintype.card I + 1))
    (bootstrapSlice R f) (fun j hj ρ ↦ (hsol_smooth j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ρ).differentiableOn (by norm_num)) π z
  have hrem_tele : ∀ m : ℕ, m ≤ Fintype.card I - π.slot1Count →
      bootstrapRem R f m π z +
        ∑ i ∈ Finset.range m, spinBoxNilp (bootstrapSlice R f (Fintype.card I - i)) π z =
      f π z := fun m hm ↦ by
    induction m with
    | zero => simp [bootstrapRem_zero]
    | succ m ih =>
      have hslice_eq := bootstrapSlice_eq R f (Fintype.card I - m) (by omega)
      rw [show Fintype.card I - (Fintype.card I - m) = m by omega] at hslice_eq
      rw [Finset.sum_range_succ, bootstrapRem_succ, ← hslice_eq,
        slotSlice_of_ne (by omega : π.slot1Count ≠ Fintype.card I - m), sub_zero]
      have ih' := ih (by omega); linear_combination ih'
  have hsplit : ∑ j ∈ Finset.range (Fintype.card I + 1), spinBoxNilp (bootstrapSlice R f j) π z =
      ∑ i ∈ Finset.range (Fintype.card I - π.slot1Count),
        spinBoxNilp (bootstrapSlice R f (Fintype.card I - i)) π z := by
    rw [show Fintype.card I + 1 = (π.slot1Count + 1) + (Fintype.card I - π.slot1Count) by omega,
      Finset.sum_range_add]
    have hlow : ∑ j ∈ Finset.range (π.slot1Count + 1),
        spinBoxNilp (bootstrapSlice R f j) π z = 0 :=
      Finset.sum_eq_zero fun j hj ↦ spinBoxNilp_eq_zero_of_support_lt (k := π.slot1Count + 1)
        (fun ρ hρ _ ↦ by
          have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [bootstrapSlice_eq R f j (by omega)]
          exact ite_eq_right_iff.mpr fun heq ↦ False.elim (by omega)) (by omega) z
    rw [hlow, zero_add]
    refine Finset.sum_bij (fun j _ ↦ Fintype.card I - (π.slot1Count + 1 + j))
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
      (fun i hi ↦ ⟨Fintype.card I - π.slot1Count - 1 - i,
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩)
      (fun j hj ↦ by have := Finset.mem_range.mp hj; congr 1; congr 1; omega)
  have hsol_eq : bootstrapSol R f = fun ρ w ↦
      ∑ i ∈ Finset.range (Fintype.card I + 1), bootstrapSlice R f i ρ w := by
    funext ρ w; unfold bootstrapSol; rfl
  rw [spinBox_def, hdiag, hsol_eq, hnilp_sum, hsplit]
  exact hrem_tele (Fintype.card I - π.slot1Count) le_rfl

private lemma r_sum_of_add {R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)}
    (hR0 : ∀ j, R j 0 = 0) (hR_add : ∀ j g₁ g₂, R j (g₁ + g₂) = R j g₁ + R j g₂)
    (s : Finset ℕ) (j : ℕ) (g : ℕ → ℂ → ℂ) :
    R j (fun w ↦ ∑ i ∈ s, g i w) = fun w ↦ ∑ i ∈ s, R j (g i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun w ↦ ∑ i ∈ (∅ : Finset ℕ), g i w) = 0 from funext fun _ ↦ Finset.sum_empty, hR0]
    ext _; simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show (fun w ↦ g a w + ∑ i ∈ s, g i w) = g a + fun w ↦ ∑ i ∈ s, g i w from rfl,
      hR_add, ih]
    rfl

private lemma bootstrapRem_eq_sub_sum {I : Type*} [Fintype I] [DecidableEq I]
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (f : PairPartition2 I → ℂ → ℂ) :
    ∀ m ≤ Fintype.card I + 1, ∀ ρ : PairPartition2 I, ρ.slot1Count < Fintype.card I + 1 - m →
      ∀ w : ℂ, bootstrapRem R f m ρ w =
        f ρ w - ∑ r ∈ Finset.range m, spinBoxNilp (bootstrapSlice R f (Fintype.card I - r)) ρ w
  | 0, _, _, _, _ => by simp [bootstrapRem_zero]
  | m + 1, hm, ρ, hρ, w => by
    have hslice := bootstrapSlice_eq R f (Fintype.card I - m) (by omega)
    rw [show Fintype.card I - (Fintype.card I - m) = m by omega] at hslice
    rw [Finset.sum_range_succ, bootstrapRem_succ, slotSlice_of_ne (by omega), sub_zero, ← hslice,
      bootstrapRem_eq_sub_sum R f m (by omega) ρ (by omega) w]
    ring

/-- Equivalence between `bootstrapSol` and `spinBoxGeomInv` (`gft2.tex:1074--1101`). -/
theorem bootstrapSol_eq_spinBoxGeomInv {I : Type*} [Fintype I] [DecidableEq I]
    (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ)) (hR0 : ∀ j, R j 0 = 0)
    (hR_add : ∀ j g₁ g₂, R j (g₁ + g₂) = R j g₁ + R j g₂) (hR_neg : ∀ j g, R j (-g) = -R j g)
    (f : PairPartition2 I → ℂ → ℂ)
    (hsol_diff : ∀ j ≤ Fintype.card I, ∀ ρ,
      DifferentiableOn ℝ (bootstrapSlice R f j ρ) {w : ℂ | w.im ≠ 0})
    (hA_diff : ∀ k ρ,
      DifferentiableOn ℝ (((spinBoxNegInvNilp R)^[k] (spinBoxDiagInv R f)) ρ) {w : ℂ | w.im ≠ 0})
    (π : PairPartition2 I) (z : ℂ) : bootstrapSol R f π z = spinBoxGeomInv R f π z := by
  let A := spinBoxNegInvNilp (I := I) R; let Dinv := spinBoxDiagInv R f
  have hmain : ∀ d : ℕ, d ≤ Fintype.card I → ∀ ρ : PairPartition2 I,
      Fintype.card I - ρ.slot1Count ≤ d → ∀ w : ℂ,
      bootstrapSlice R f ρ.slot1Count ρ w =
        ∑ k ∈ Finset.range (d + 1), (A^[k] Dinv) ρ w := fun d ↦ by
    induction d with
    | zero =>
      intro _ ρ hd w; rw [bootstrapSlice_eq R f ρ.slot1Count (slot1Count_le_card ρ)]
      simp [show Fintype.card I - ρ.slot1Count = 0 by omega, bootstrapRem_zero, Dinv,
        spinBoxDiagInv_def]
    | succ d ih =>
      intro hd_le ρ hρ w; have hle := slot1Count_le_card ρ
      have htail_eq : (fun σ u ↦ ∑ r ∈ Finset.range (Fintype.card I - ρ.slot1Count),
          bootstrapSlice R f (Fintype.card I - r) σ u) = fun σ u ↦
          if ρ.slot1Count < σ.slot1Count then
            ∑ k ∈ Finset.range (d + 1), (A^[k] Dinv) σ u
          else 0 := by
        funext σ u; by_cases hgt : ρ.slot1Count < σ.slot1Count
        · rw [ite_eq_left hgt]; have hle_σ := slot1Count_le_card σ
          rw [← ih (by omega) σ (by omega) u]
          have hs : ∑ r ∈ Finset.range (Fintype.card I - ρ.slot1Count),
              bootstrapSlice R f (Fintype.card I - r) σ u =
              bootstrapSlice R f (Fintype.card I - (Fintype.card I - σ.slot1Count)) σ u := by
            refine Finset.sum_eq_single (Fintype.card I - σ.slot1Count) (fun r hr hne ↦ ?_)
              (fun hn ↦ False.elim (hn (Finset.mem_range.mpr (by omega))))
            rw [bootstrapSlice_eq R f _ (by omega)]
            exact ite_eq_right (by have := Finset.mem_range.mp hr; omega)
          rwa [show Fintype.card I - (Fintype.card I - σ.slot1Count) = σ.slot1Count by omega]
            at hs
        · rw [ite_eq_right hgt]; exact Finset.sum_eq_zero fun r hr ↦ by
            rw [bootstrapSlice_eq R f _ (by omega)]
            exact ite_eq_right (by have := Finset.mem_range.mp hr; omega)
      have hnilp_eq : (fun u ↦ ∑ r ∈ Finset.range (Fintype.card I - ρ.slot1Count),
          spinBoxNilp (bootstrapSlice R f (Fintype.card I - r)) ρ u) =
          fun u ↦ ∑ k ∈ Finset.range (d + 1), spinBoxNilp (A^[k] Dinv) ρ u := funext fun u ↦ by
        let G : PairPartition2 I → ℂ → ℂ :=
          fun σ t ↦ ∑ k ∈ Finset.range (d + 1), (A^[k] Dinv) σ t
        let Gt : PairPartition2 I → ℂ → ℂ :=
          fun σ t ↦ if ρ.slot1Count < σ.slot1Count then G σ t else 0
        have hdiff1 : ∀ σ, DifferentiableOn ℝ (G σ) {w : ℂ | w.im ≠ 0} :=
          fun σ ↦ DifferentiableOn.fun_sum fun k _ ↦ hA_diff k σ
        have hdiff2 : ∀ σ, DifferentiableOn ℝ (Gt σ) {w : ℂ | w.im ≠ 0} := fun σ ↦ by
          by_cases hgt : ρ.slot1Count < σ.slot1Count
          · exact (hdiff1 σ).congr (fun _ _ ↦ ite_eq_left hgt)
          · exact (differentiableOn_const 0).congr (fun _ _ ↦ ite_eq_right hgt)
        have hnegGt : spinBoxNilp (fun σ ↦ -Gt σ) ρ u = -spinBoxNilp Gt ρ u := by
          rw [spinBoxNilp_def, spinBoxNilp_def,
            show z1ContractZ2Deriv (fun σ ↦ -Gt σ) ρ = fun t ↦ -z1ContractZ2Deriv Gt ρ t from
              funext fun t ↦ by simp [z1ContractZ2Deriv_def], deltaOp_neg,
            show z2LaplacianSlot (fun σ ↦ -Gt σ) ρ u = -z2LaplacianSlot Gt ρ u from by
              simp [z2LaplacianSlot_def]]
          ring
        have htr := spinBoxNilp_eq_zero_of_support_lt (k := ρ.slot1Count + 1)
          (f := fun σ t ↦ G σ t + (-Gt σ) t)
          (fun σ hσ t ↦ by have hlt : ρ.slot1Count < σ.slot1Count := hσ; simp [Gt, ite_eq_left hlt])
          (π := ρ) (le_rfl : ρ.slot1Count + 1 ≤ ρ.slot1Count + 1) u
        rw [spinBoxNilp_add_of_differentiableOn_nonreal hdiff1 (fun σ ↦ (hdiff2 σ).neg) ρ u,
          hnegGt, add_neg_eq_zero] at htr
        rw [← spinBoxNilp_sum_nonreal (Finset.range (Fintype.card I - ρ.slot1Count))
            (fun r ↦ bootstrapSlice R f (Fintype.card I - r))
            (fun r _ σ ↦ hsol_diff (Fintype.card I - r) (by omega) σ) ρ u, htail_eq,
          show (fun σ u ↦ if ρ.slot1Count < σ.slot1Count then G σ u else 0) = Gt from rfl,
          ← htr, spinBoxNilp_sum_nonreal (Finset.range (d + 1)) (fun k ↦ A^[k] Dinv)
            (fun k _ σ ↦ hA_diff k σ) ρ u]
      have hrem_fun : bootstrapRem R f (Fintype.card I - ρ.slot1Count) ρ =
          f ρ + -(fun u ↦ ∑ k ∈ Finset.range (d + 1), spinBoxNilp (A^[k] Dinv) ρ u) :=
        funext fun u ↦ by
          rw [bootstrapRem_eq_sub_sum R f (Fintype.card I - ρ.slot1Count) (by omega) ρ (by omega) u,
            congrFun hnilp_eq u]
          simp [sub_eq_add_neg]
      rw [bootstrapSlice_eq R f ρ.slot1Count hle]; dsimp only
      rw [ite_eq_left rfl, hrem_fun, hR_add, hR_neg, r_sum_of_add hR0 hR_add, Pi.add_apply,
        Pi.neg_apply]
      have hsucc : ∀ k ∈ Finset.range (d + 1),
          R ρ.slot1Count (spinBoxNilp (A^[k] Dinv) ρ) w = -(A^[k + 1] Dinv) ρ w := fun k _ ↦ by
        simp only [A, Function.iterate_succ_apply', spinBoxNegInvNilp_def, neg_neg]
      rw [Finset.sum_range_succ' (fun k ↦ (A^[k] Dinv) ρ w),
        show (A^[0] Dinv) ρ w = R ρ.slot1Count (f ρ) w by simp [Dinv, spinBoxDiagInv_def],
        Finset.sum_congr rfl hsucc, Finset.sum_neg_distrib]
      ring
  rw [bootstrapSol_eq_slice_at, hmain (Fintype.card I) le_rfl π (by omega) z, spinBoxGeomInv_def]

/-! ### Explicit spin-$1$ and spin-$2$ formulas (`\label{exexplicit}`, `\label{eqF1}`,
`\label{eqF2}`) -/

/-- Spin-$1$ pair-partition component `(∅, {0}, ∅)`. -/
def spin1Part1 : PairPartition2 (Fin 1) where
  pair := 1; pair_involutive _ := rfl; slot _ := some 0; slot_isSome_iff _ := by simp

/-- Spin-$1$ pair-partition component `(∅, ∅, {0})`. -/
def spin1Part2 : PairPartition2 (Fin 1) where
  pair := 1; pair_involutive _ := rfl; slot _ := some 1; slot_isSome_iff _ := by simp

private lemma fin1_partition_cases (ρ : PairPartition2 (Fin 1)) :
    ρ = spin1Part1 ∨ ρ = spin1Part2 := by
  have h1 : ρ.pair = 1 := Subsingleton.elim _ _
  rcases ρ.slot_eq_some_zero_or_one (x := 0) (by simp [h1]) with h | h
  · left; exact PairPartition2.ext h1 (funext fun x ↦ by fin_cases x; exact h)
  · right; exact PairPartition2.ext h1 (funext fun x ↦ by fin_cases x; exact h)

private lemma spin1Part_ne : spin1Part1 ≠ spin1Part2 := fun h ↦ by
  have := congrArg (fun ρ : PairPartition2 (Fin 1) ↦ ρ.slot 0) h
  simp [spin1Part1, spin1Part2] at this

private lemma spin1Part_counts : spin1Part1.slot1Count = 0 ∧ spin1Part2.slot1Count = 1 := by
  constructor <;> simp [PairPartition2.slot1Count_def, spin1Part1, spin1Part2]

private lemma spin1_z1_p2 :
    (Finset.univ.filter fun x : Fin 1 ↦
      ∃ hx : spin1Part2.slot x = some 1, slot1ToSlot0 spin1Part2 x hx = spin1Part1) = {0} := by
  ext x; fin_cases x; exact ⟨fun _ ↦ Finset.mem_singleton_self 0,
    fun _ ↦ Finset.mem_filter.mpr
      ⟨mem_univ 0, ⟨rfl, PairPartition2.ext rfl (funext fun y ↦ by fin_cases y; rfl)⟩⟩⟩

/-- Spin-$1$ effective Laplace operator (`\label{matrix1}`, `gft2.tex:1034`). -/
def spin1BoxApply (lam : ℂ) (F₁ F₂ : ℂ → ℂ) : (ℂ → ℂ) × (ℂ → ℂ) :=
  (fun z ↦ scalarBox lam F₁ z + deltaOp 1 F₂ z, scalarBox (lam + 1) F₂)

theorem spin1BoxApply_def (lam : ℂ) (F₁ F₂ : ℂ → ℂ) :
    spin1BoxApply lam F₁ F₂ =
      (fun z ↦ scalarBox lam F₁ z + deltaOp 1 F₂ z, scalarBox (lam + 1) F₂) := (rfl)

/-- Explicit spin-$1$ inverse formula (`\label{eqF1}`, `gft2.tex:1108`). -/
def spin1BoxInv (R₀ R₁ : (ℂ → ℂ) → (ℂ → ℂ)) (f₁ f₂ : ℂ → ℂ) : (ℂ → ℂ) × (ℂ → ℂ) :=
  let F₂ := R₁ f₂; (R₀ (fun z ↦ f₁ z - deltaOp 1 F₂ z), F₂)

theorem spin1BoxInv_def (R₀ R₁ : (ℂ → ℂ) → (ℂ → ℂ)) (f₁ f₂ : ℂ → ℂ) :
    spin1BoxInv R₀ R₁ f₁ f₂ = (R₀ (fun z ↦ f₁ z - deltaOp 1 (R₁ f₂) z), R₁ f₂) := (rfl)

theorem spin1BoxApply_spin1BoxInv (lam : ℂ) (R₀ R₁ : (ℂ → ℂ) → (ℂ → ℂ))
    (hR₀ : ∀ g, ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0} → ∀ z : ℂ, z.im ≠ 0 →
      scalarBox lam (R₀ g) z = g z)
    (hR₁ : ∀ g, ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0} → ∀ z : ℂ, z.im ≠ 0 →
      scalarBox (lam + 1) (R₁ g) z = g z)
    (hR₁_smooth : ∀ g, ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0} →
      ContDiffOn ℝ 3 (R₁ g) {w : ℂ | w.im ≠ 0})
    (f₁ f₂ : ℂ → ℂ) (hf₁ : ContDiffOn ℝ 2 f₁ {w : ℂ | w.im ≠ 0})
    (hf₂ : ContDiffOn ℝ 2 f₂ {w : ℂ | w.im ≠ 0}) {z : ℂ} (hz : z.im ≠ 0) :
    let res := spin1BoxInv R₀ R₁ f₁ f₂
    (spin1BoxApply lam res.1 res.2).1 z = f₁ z ∧ (spin1BoxApply lam res.1 res.2).2 z = f₂ z := by
  have hdF₂ : ContDiffOn ℝ 2 (deltaOp 1 (R₁ f₂)) {w : ℂ | w.im ≠ 0} :=
    contDiffOn_deltaOp_of_isOpen 1 (hR₁_smooth f₂ hf₂) nonreal_open (by norm_num) fun _ hw ↦ hw
  dsimp only; rw [spin1BoxInv_def, spin1BoxApply_def]
  exact ⟨by dsimp only; rw [hR₀ _ (ContDiffOn.sub hf₁ hdF₂) z hz]; ring, hR₁ f₂ hf₂ z hz⟩

private lemma z2Laplacian_fin1_eq_zero (F : PairPartition2 (Fin 1) → ℂ → ℂ)
    (π : PairPartition2 (Fin 1)) (z : ℂ) : z2LaplacianSlot F π z = 0 := by
  rw [z2LaplacianSlot_def]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  have he : (Finset.univ.filter fun p : Fin 1 × Fin 1 ↦ ∃ (hxy : p.1 ≠ p.2)
      (hx : ρ.slot p.1 = some 1) (hy : ρ.slot p.2 = some 1),
      pairSlot1Indices ρ p.1 p.2 hxy hx hy = π) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun p _ ⟨hxy, _⟩ ↦ hxy (Subsingleton.elim p.1 p.2)
  simp [he]

/-- Specialization of `spinBox` to `PairPartition2 (Fin 1)` reproduces `spin1BoxApply`. -/
theorem spinBox_fin1_eq_spin1BoxApply (lam : ℂ) (F : PairPartition2 (Fin 1) → ℂ → ℂ) (z : ℂ) :
    let app := spin1BoxApply lam (F spin1Part1) (F spin1Part2)
    spinBox lam F spin1Part1 z = app.1 z ∧ spinBox lam F spin1Part2 z = app.2 z := by
  have hdisj : ({spin1Part1, spin1Part2} : Finset (PairPartition2 (Fin 1))) = Finset.univ := by
    ext ρ; simp [fin1_partition_cases ρ]
  have hz1_p1 : z1ContractZ2Deriv F spin1Part1 = F spin1Part2 := by
    ext w; rw [z1ContractZ2Deriv_def, ← hdisj, Finset.sum_pair spin1Part_ne]
    have h0 : (Finset.univ.filter fun x : Fin 1 ↦
        ∃ hx : spin1Part1.slot x = some 1, slot1ToSlot0 spin1Part1 x hx = spin1Part1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ⟨hx, _⟩ ↦ by simp [spin1Part1] at hx
    rw [h0, spin1_z1_p2]; simp
  have hz1_p2 : z1ContractZ2Deriv F spin1Part2 = fun _ ↦ 0 := by
    ext w; rw [z1ContractZ2Deriv_def]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    have h0 : (Finset.univ.filter fun x : Fin 1 ↦
        ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = spin1Part2) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ⟨hx, htr⟩ ↦ by
        have hs0 := slot1ToSlot0_slot_self ρ x hx; rw [htr] at hs0; simp [spin1Part2] at hs0
    rw [h0]; simp
  rw [spin1BoxApply_def]; constructor
  · rw [spinBox_def, spinBoxDiag_def, spinBoxNilp_def, spin1Part_counts.1, hz1_p1,
      z2Laplacian_fin1_eq_zero]
    simp
  · rw [spinBox_def, spinBoxDiag_def, spinBoxNilp_def, spin1Part_counts.2, hz1_p2, deltaOp_const,
      z2Laplacian_fin1_eq_zero]
    simp

/-- Specialization of `bootstrapSol` to `PairPartition2 (Fin 1)` reproduces `spin1BoxInv`. -/
theorem bootstrapSol_fin1_eq_spin1BoxInv (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (f : PairPartition2 (Fin 1) → ℂ → ℂ) (z : ℂ) :
    let inv := spin1BoxInv (R 0) (R 1) (f spin1Part1) (f spin1Part2)
    bootstrapSol R f spin1Part1 z = inv.1 z ∧ bootstrapSol R f spin1Part2 z = inv.2 z := by
  have hdisj : ({spin1Part1, spin1Part2} : Finset (PairPartition2 (Fin 1))) = Finset.univ := by
    ext ρ; simp [fin1_partition_cases ρ]
  have hF1 : (fun ρ w ↦ if ρ.slot1Count = 1 then R 1 (bootstrapRem R f 0 ρ) w else 0) =
      fun ρ w ↦ if ρ = spin1Part2 then R 1 (f spin1Part2) w else 0 := by
    ext ρ w
    rcases fin1_partition_cases ρ with rfl | rfl <;>
      simp [spin1Part_counts, spin1Part_ne, bootstrapRem_zero]
  have hz1_f : z1ContractZ2Deriv
      (fun ρ w ↦ if ρ = spin1Part2 then R 1 (f spin1Part2) w else 0) spin1Part1 =
      fun w ↦ R 1 (f spin1Part2) w := by
    ext w
    rw [z1ContractZ2Deriv_def, ← hdisj, Finset.sum_pair spin1Part_ne, spin1_z1_p2]
    simp [spin1Part_ne]
  have hrem1 : bootstrapRem R f 1 spin1Part1 =
      fun w ↦ f spin1Part1 w - deltaOp 1 (R 1 (f spin1Part2)) w := by
    ext w; have hns1 : spin1Part1.slot1Count ≠ 1 := by rw [spin1Part_counts.1]; decide
    rw [bootstrapRem_succ, Fintype.card_fin, Nat.sub_zero, bootstrapRem_zero, slotSlice_of_ne hns1,
      sub_zero]
    change f spin1Part1 w -
      spinBoxNilp (fun ρ u ↦ if ρ.slot1Count = 1 then R 1 (bootstrapRem R f 0 ρ) u else 0)
        spin1Part1 w = _
    rw [hF1, spinBoxNilp_def, hz1_f, z2Laplacian_fin1_eq_zero]; ring
  rw [spin1BoxInv_def]
  constructor <;> rw [bootstrapSol_eq_slice_at, bootstrapSlice_eq R f _ (slot1Count_le_card _),
    Fintype.card_fin]
  · dsimp only; rw [ite_eq_left rfl, spin1Part_counts.1, Nat.sub_zero, hrem1]
  · dsimp only; rw [ite_eq_left rfl, spin1Part_counts.2, Nat.sub_self, bootstrapRem_zero]

/-- Spin-$2$ pair-partition basis element `F₀` (`({01}, ∅)` on `Fin 2`). -/
def spin2Part0 : PairPartition2 (Fin 2) where
  pair := Equiv.swap 0 1
  pair_involutive x := by fin_cases x <;> simp
  slot _ := none
  slot_isSome_iff x := by fin_cases x <;> simp

/-- Spin-$2$ pair-partition basis element `F₁` (`(∅, {0, 1}, ∅)` on `Fin 2`). -/
def spin2Part1 : PairPartition2 (Fin 2) where
  pair := 1; pair_involutive _ := rfl; slot _ := some 0; slot_isSome_iff _ := by simp

/-- Spin-$2$ pair-partition basis element `F₂` (`(∅, {0}, {1})` on `Fin 2`). -/
def spin2Part2 : PairPartition2 (Fin 2) where
  pair := 1; pair_involutive _ := rfl; slot i := if i = 0 then some 0 else some 1
  slot_isSome_iff i := by fin_cases i <;> simp

/-- Spin-$2$ pair-partition basis element `F₃` (`(∅, {1}, {0})` on `Fin 2`). -/
def spin2Part3 : PairPartition2 (Fin 2) where
  pair := 1; pair_involutive _ := rfl; slot i := if i = 0 then some 1 else some 0
  slot_isSome_iff i := by fin_cases i <;> simp

/-- Spin-$2$ pair-partition basis element `F₄` (`(∅, ∅, {0, 1})` on `Fin 2`). -/
def spin2Part4 : PairPartition2 (Fin 2) where
  pair := 1; pair_involutive _ := rfl; slot _ := some 1; slot_isSome_iff _ := by simp

private lemma fin2_partition_cases (ρ : PairPartition2 (Fin 2)) :
    ρ = spin2Part0 ∨ ρ = spin2Part1 ∨ ρ = spin2Part2 ∨ ρ = spin2Part3 ∨ ρ = spin2Part4 := by
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> [left; right] <;> rfl
  have hp : ρ.pair = 1 ∨ ρ.pair = Equiv.swap 0 1 := by
    rcases h01 (ρ.pair 0) with h0 | h0
    · left; refine Equiv.Perm.ext fun i ↦ ?_; fin_cases i
      · exact h0
      · rcases h01 (ρ.pair 1) with h1 | h1
        · exact absurd (by have h2 := congrArg ρ.pair h1; rwa [ρ.apply_apply, h0] at h2)
            (by decide)
        · exact h1
    · right; refine Equiv.Perm.ext fun i ↦ ?_; fin_cases i
      · exact h0
      · have h2 := congrArg ρ.pair h0; rw [ρ.apply_apply] at h2; exact h2.symm
  rcases hp with hp1 | hp01
  · right; rcases ρ.slot_eq_some_zero_or_one (x := 0) (by simp [hp1]) with h0 | h0 <;>
      rcases ρ.slot_eq_some_zero_or_one (x := 1) (by simp [hp1]) with h1 | h1
    · exact Or.inl (PairPartition2.ext hp1
        (funext fun i ↦ by fin_cases i <;> simp [spin2Part1, h0, h1]))
    · exact Or.inr (Or.inl (PairPartition2.ext hp1
        (funext fun i ↦ by fin_cases i <;> simp [spin2Part2, h0, h1])))
    · exact Or.inr (Or.inr (Or.inl (PairPartition2.ext hp1
        (funext fun i ↦ by fin_cases i <;> simp [spin2Part3, h0, h1]))))
    · exact Or.inr (Or.inr (Or.inr (PairPartition2.ext hp1
        (funext fun i ↦ by fin_cases i <;> simp [spin2Part4, h0, h1]))))
  · left; exact PairPartition2.ext hp01 (funext fun i ↦ by
      fin_cases i <;> simp [spin2Part0, ρ.slot_eq_none_of_pair_ne, hp01])

private lemma spin2Part_counts :
    spin2Part0.slot1Count = 0 ∧ spin2Part1.slot1Count = 0 ∧
      spin2Part2.slot1Count = 1 ∧ spin2Part3.slot1Count = 1 ∧ spin2Part4.slot1Count = 2 := by
  simp only [PairPartition2.slot1Count_def, spin2Part0, spin2Part1, spin2Part2, spin2Part3,
    spin2Part4]
  decide

private lemma spin2_univ : (Finset.univ : Finset (PairPartition2 (Fin 2))) =
    {spin2Part0, spin2Part1, spin2Part2, spin2Part3, spin2Part4} := by
  ext ρ; simp [fin2_partition_cases ρ]

private lemma spin2_pair_ne :
    spin2Part0 ≠ spin2Part1 ∧ spin2Part0 ≠ spin2Part2 ∧ spin2Part0 ≠ spin2Part3 ∧
    spin2Part0 ≠ spin2Part4 ∧ spin2Part1 ≠ spin2Part2 ∧ spin2Part1 ≠ spin2Part3 ∧
    spin2Part1 ≠ spin2Part4 ∧ spin2Part2 ≠ spin2Part3 ∧ spin2Part2 ≠ spin2Part4 ∧
    spin2Part3 ≠ spin2Part4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun h ↦ by
    have h' := congrArg (fun ρ : PairPartition2 (Fin 2) ↦ (ρ.pair 0, ρ.slot 0, ρ.slot 1)) h
    simp [spin2Part0, spin2Part1, spin2Part2, spin2Part3, spin2Part4] at h'

private lemma spin2_z1_eval (F : PairPartition2 (Fin 2) → ℂ → ℂ) :
    z1ContractZ2Deriv F spin2Part0 = (fun _ ↦ 0) ∧
    z1ContractZ2Deriv F spin2Part1 = (fun w ↦ F spin2Part2 w + F spin2Part3 w) ∧
    z1ContractZ2Deriv F spin2Part2 = F spin2Part4 ∧
    z1ContractZ2Deriv F spin2Part3 = F spin2Part4 ∧
    z1ContractZ2Deriv F spin2Part4 = (fun _ ↦ 0) := by
  have hp := spin2_pair_ne
  have h21 : slot1ToSlot0 spin2Part2 1 rfl = spin2Part1 :=
    PairPartition2.ext rfl (funext fun y ↦ by fin_cases y <;> rfl)
  have h30 : slot1ToSlot0 spin2Part3 0 rfl = spin2Part1 :=
    PairPartition2.ext rfl (funext fun y ↦ by fin_cases y <;> rfl)
  have h40 : slot1ToSlot0 spin2Part4 0 rfl = spin2Part2 :=
    PairPartition2.ext rfl (funext fun y ↦ by fin_cases y <;> rfl)
  have h41 : slot1ToSlot0 spin2Part4 1 rfl = spin2Part3 :=
    PairPartition2.ext rfl (funext fun y ↦ by fin_cases y <;> rfl)
  have hc0 : ∀ π, (Finset.univ.filter fun x : Fin 2 ↦
      ∃ hx : spin2Part0.slot x = some 1, slot1ToSlot0 spin2Part0 x hx = π).card = 0 := fun π ↦
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ ⟨hx, _⟩ ↦ by
      fin_cases x <;> simp [spin2Part0] at hx)
  have hc1 : ∀ π, (Finset.univ.filter fun x : Fin 2 ↦
      ∃ hx : spin2Part1.slot x = some 1, slot1ToSlot0 spin2Part1 x hx = π).card = 0 := fun π ↦
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ ⟨hx, _⟩ ↦ by
      fin_cases x <;> simp [spin2Part1] at hx)
  have hc2 : ∀ π, (Finset.univ.filter fun x : Fin 2 ↦
      ∃ hx : spin2Part2.slot x = some 1, slot1ToSlot0 spin2Part2 x hx = π).card =
      if spin2Part1 = π then 1 else 0 := fun π ↦ by
    rw [Finset.card_filter, Fin.sum_univ_two]
    have h0 : ¬∃ hx : spin2Part2.slot 0 = some 1, slot1ToSlot0 spin2Part2 0 hx = π := by
      rintro ⟨hx, _⟩; simp [spin2Part2] at hx
    have h1 : (∃ hx : spin2Part2.slot 1 = some 1, slot1ToSlot0 spin2Part2 1 hx = π) ↔
        spin2Part1 = π := ⟨fun ⟨_, h⟩ ↦ h21 ▸ h, fun h ↦ ⟨rfl, h21.trans h⟩⟩
    simp [h0, h1]
  have hc3 : ∀ π, (Finset.univ.filter fun x : Fin 2 ↦
      ∃ hx : spin2Part3.slot x = some 1, slot1ToSlot0 spin2Part3 x hx = π).card =
      if spin2Part1 = π then 1 else 0 := fun π ↦ by
    rw [Finset.card_filter, Fin.sum_univ_two]
    have h1 : ¬∃ hx : spin2Part3.slot 1 = some 1, slot1ToSlot0 spin2Part3 1 hx = π := by
      rintro ⟨hx, _⟩; simp [spin2Part3] at hx
    have h0 : (∃ hx : spin2Part3.slot 0 = some 1, slot1ToSlot0 spin2Part3 0 hx = π) ↔
        spin2Part1 = π := ⟨fun ⟨_, h⟩ ↦ h30 ▸ h, fun h ↦ ⟨rfl, h30.trans h⟩⟩
    simp [h0, h1]
  have hc4 : ∀ π, (Finset.univ.filter fun x : Fin 2 ↦
      ∃ hx : spin2Part4.slot x = some 1, slot1ToSlot0 spin2Part4 x hx = π).card =
      (if spin2Part2 = π then 1 else 0) + (if spin2Part3 = π then 1 else 0) := fun π ↦ by
    rw [Finset.card_filter, Fin.sum_univ_two]
    have h0 : (∃ hx : spin2Part4.slot 0 = some 1, slot1ToSlot0 spin2Part4 0 hx = π) ↔
        spin2Part2 = π := ⟨fun ⟨_, h⟩ ↦ h40 ▸ h, fun h ↦ ⟨rfl, h40.trans h⟩⟩
    have h1 : (∃ hx : spin2Part4.slot 1 = some 1, slot1ToSlot0 spin2Part4 1 hx = π) ↔
        spin2Part3 = π := ⟨fun ⟨_, h⟩ ↦ h41 ▸ h, fun h ↦ ⟨rfl, h41.trans h⟩⟩
    simp [h0, h1]
  have hf : ∀ π w, z1ContractZ2Deriv F π w =
      (if spin2Part1 = π then F spin2Part2 w else 0) +
        (if spin2Part1 = π then F spin2Part3 w else 0) +
        ((if spin2Part2 = π then F spin2Part4 w else 0) +
          (if spin2Part3 = π then F spin2Part4 w else 0)) := fun π w ↦ by
    rw [z1ContractZ2Deriv_def, spin2_univ, Finset.sum_insert (by simp [hp]),
      Finset.sum_insert (by simp [hp]), Finset.sum_insert (by simp [hp]),
      Finset.sum_insert (by simp [hp]), Finset.sum_singleton, hc0, hc1, hc2, hc3, hc4]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add]; split_ifs <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext w <;> rw [hf]
  · simp [hp.1.symm, hp.2.1.symm, hp.2.2.1.symm]
  · simp [hp.2.2.2.2.1.symm, hp.2.2.2.2.2.1.symm]
  · simp [hp.2.2.2.2.1, hp.2.2.2.2.2.2.2.1.symm]
  · simp [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1]
  · simp [hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2]

private lemma spin2_z2_eval (F : PairPartition2 (Fin 2) → ℂ → ℂ) (z : ℂ) :
    z2LaplacianSlot F spin2Part0 z = 2 * F spin2Part4 z ∧
      ∀ π : PairPartition2 (Fin 2), π ≠ spin2Part0 → z2LaplacianSlot F π z = 0 := by
  have he_lt2 : ∀ ρ : PairPartition2 (Fin 2), ρ ≠ spin2Part4 → ∀ π,
      (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ ∃ (hxy : p.1 ≠ p.2) (hx : ρ.slot p.1 = some 1)
        (hy : ρ.slot p.2 = some 1), pairSlot1Indices ρ p.1 p.2 hxy hx hy = π) = ∅ := by
    intro ρ hne π; rw [Finset.filter_eq_empty_iff]; intro ⟨a, b⟩ _ ⟨hxy, hx, hy, _⟩
    fin_cases a <;> fin_cases b <;> first | exact hxy rfl |
      (rcases fin2_partition_cases ρ with rfl | rfl | rfl | rfl | rfl <;> first | exact hne rfl |
        simp [spin2Part0, spin2Part1, spin2Part2, spin2Part3] at hx hy)
  have h4_eq_0 : ∀ (p : Fin 2 × Fin 2) (hxy : p.1 ≠ p.2) (hx : spin2Part4.slot p.1 = some 1)
      (hy : spin2Part4.slot p.2 = some 1),
      pairSlot1Indices spin2Part4 p.1 p.2 hxy hx hy = spin2Part0 := by
    rintro ⟨a, b⟩ hxy _ _
    refine PairPartition2.ext (Equiv.Perm.ext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hxy |
        (fin_cases i <;> simp [pairSlot1Indices, spin2Part0, spin2Part4])
  have hp := spin2_pair_ne; constructor
  · rw [z2LaplacianSlot_def, spin2_univ, Finset.sum_insert (by simp [hp]),
      Finset.sum_insert (by simp [hp]), Finset.sum_insert (by simp [hp]),
      Finset.sum_insert (by simp [hp]), Finset.sum_singleton, he_lt2 _ hp.2.2.2.1,
      he_lt2 _ hp.2.2.2.2.2.2.1, he_lt2 _ hp.2.2.2.2.2.2.2.2.1, he_lt2 _ hp.2.2.2.2.2.2.2.2.2]
    have hs4 : ∀ x : Fin 2, spin2Part4.slot x = some 1 := fun _ ↦ rfl
    have hf4 : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ ∃ (hxy : p.1 ≠ p.2)
        (hx : spin2Part4.slot p.1 = some 1) (hy : spin2Part4.slot p.2 = some 1),
        pairSlot1Indices spin2Part4 p.1 p.2 hxy hx hy = spin2Part0) = {(0, 1), (1, 0)} := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        simp [hs4, h4_eq_0 (0, 1) (by decide) rfl rfl, h4_eq_0 (1, 0) (by decide) rfl rfl]
    rw [hf4, Finset.card_pair (by decide)]; simp
  · intro π hne; rw [z2LaplacianSlot_def]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases hρ : ρ = spin2Part4
    · subst hρ
      have he : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ ∃ (hxy : p.1 ≠ p.2)
          (hx : spin2Part4.slot p.1 = some 1) (hy : spin2Part4.slot p.2 = some 1),
          pairSlot1Indices spin2Part4 p.1 p.2 hxy hx hy = π) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p _ ⟨hxy, hx, hy, hpi⟩ ↦
          hne (hpi.symm.trans (h4_eq_0 p hxy hx hy))
      simp [he]
    · simp [he_lt2 ρ hρ π]

/-- Spin-$2$ effective Laplace operator (`\label{matrix2}`, `gft2.tex:1042--1046`). -/
def spin2BoxApply (lam : ℂ) (F₀ F₁ F₂ F₃ F₄ : ℂ → ℂ) :
    (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ) :=
  (fun z ↦ scalarBox lam F₀ z + (2 : ℂ)⁻¹ * F₄ z,
   fun z ↦ scalarBox lam F₁ z + deltaOp 1 F₂ z + deltaOp 1 F₃ z,
   fun z ↦ scalarBox (lam + 1) F₂ z + deltaOp 1 F₄ z,
   fun z ↦ scalarBox (lam + 1) F₃ z + deltaOp 1 F₄ z, scalarBox (lam + 2) F₄)

theorem spin2BoxApply_def (lam : ℂ) (F₀ F₁ F₂ F₃ F₄ : ℂ → ℂ) :
    spin2BoxApply lam F₀ F₁ F₂ F₃ F₄ =
      (fun z ↦ scalarBox lam F₀ z + (2 : ℂ)⁻¹ * F₄ z,
       fun z ↦ scalarBox lam F₁ z + deltaOp 1 F₂ z + deltaOp 1 F₃ z,
       fun z ↦ scalarBox (lam + 1) F₂ z + deltaOp 1 F₄ z,
       fun z ↦ scalarBox (lam + 1) F₃ z + deltaOp 1 F₄ z, scalarBox (lam + 2) F₄) := (rfl)

/-- Explicit spin-$2$ inverse formula (`\label{eqF2}`, `gft2.tex:1113--1120`). -/
def spin2BoxInv (R₀ R₁ R₂ : (ℂ → ℂ) → (ℂ → ℂ)) (f₀ f₁ f₂ f₃ f₄ : ℂ → ℂ) :
    (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ) :=
  let F₄ := R₂ f₄
  (R₀ (fun z ↦ f₀ z - (2 : ℂ)⁻¹ * F₄ z),
   R₀ (fun z ↦ f₁ z - deltaOp 1 (fun w ↦ R₁ f₂ w + R₁ f₃ w) z +
     2 * deltaOp 1 (R₁ (deltaOp 1 F₄)) z),
   R₁ (fun z ↦ f₂ z - deltaOp 1 F₄ z), R₁ (fun z ↦ f₃ z - deltaOp 1 F₄ z), F₄)

theorem spin2BoxInv_def (R₀ R₁ R₂ : (ℂ → ℂ) → (ℂ → ℂ)) (f₀ f₁ f₂ f₃ f₄ : ℂ → ℂ) :
    spin2BoxInv R₀ R₁ R₂ f₀ f₁ f₂ f₃ f₄ =
      (R₀ (fun z ↦ f₀ z - (2 : ℂ)⁻¹ * R₂ f₄ z),
       R₀ (fun z ↦ f₁ z - deltaOp 1 (fun w ↦ R₁ f₂ w + R₁ f₃ w) z +
         2 * deltaOp 1 (R₁ (deltaOp 1 (R₂ f₄))) z),
       R₁ (fun z ↦ f₂ z - deltaOp 1 (R₂ f₄) z),
       R₁ (fun z ↦ f₃ z - deltaOp 1 (R₂ f₄) z), R₂ f₄) := (rfl)

/-- Direct verification of `\label{eqF2}` (`gft2.tex:1113--1120`). -/
theorem spin2BoxApply_spin2BoxInv (lam : ℂ) (R₀ R₁ R₂ : (ℂ → ℂ) → (ℂ → ℂ))
    (hR₁_sub : ∀ g₁ g₂, ContDiffOn ℝ 2 g₁ {w : ℂ | w.im ≠ 0} →
      ContDiffOn ℝ 2 g₂ {w : ℂ | w.im ≠ 0} → ∀ z : ℂ, z.im ≠ 0 →
      R₁ (fun w ↦ g₁ w - g₂ w) z = R₁ g₁ z - R₁ g₂ z)
    (hR₀ : ∀ g, ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0} → ∀ z : ℂ, z.im ≠ 0 →
      scalarBox lam (R₀ g) z = g z)
    (hR₁ : ∀ g, ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0} → ∀ z : ℂ, z.im ≠ 0 →
      scalarBox (lam + 1) (R₁ g) z = g z)
    (hR₂ : ∀ g, ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0} → ∀ z : ℂ, z.im ≠ 0 →
      scalarBox (lam + 2) (R₂ g) z = g z)
    (hR₁_smooth : ∀ g, ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0} →
      ContDiffOn ℝ 3 (R₁ g) {w : ℂ | w.im ≠ 0})
    (hR₂_smooth : ∀ g, ContDiffOn ℝ 2 g {w : ℂ | w.im ≠ 0} →
      ContDiffOn ℝ 4 (R₂ g) {w : ℂ | w.im ≠ 0})
    (f₀ f₁ f₂ f₃ f₄ : ℂ → ℂ) (hf₀ : ContDiffOn ℝ 2 f₀ {w : ℂ | w.im ≠ 0})
    (hf₁ : ContDiffOn ℝ 2 f₁ {w : ℂ | w.im ≠ 0}) (hf₂ : ContDiffOn ℝ 2 f₂ {w : ℂ | w.im ≠ 0})
    (hf₃ : ContDiffOn ℝ 2 f₃ {w : ℂ | w.im ≠ 0}) (hf₄ : ContDiffOn ℝ 2 f₄ {w : ℂ | w.im ≠ 0})
    {z : ℂ} (hz : z.im ≠ 0) :
    let res := spin2BoxInv R₀ R₁ R₂ f₀ f₁ f₂ f₃ f₄
    let out := spin2BoxApply lam res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2
    out.1 z = f₀ z ∧ out.2.1 z = f₁ z ∧ out.2.2.1 z = f₂ z ∧ out.2.2.2.1 z = f₃ z ∧
      out.2.2.2.2 z = f₄ z := by
  have hF₄ := hR₂_smooth f₄ hf₄
  have hdF₄_2 : ContDiffOn ℝ 2 (deltaOp 1 (R₂ f₄)) {w : ℂ | w.im ≠ 0} :=
    (contDiffOn_deltaOp_of_isOpen 1 hF₄ nonreal_open (by norm_num)
      (fun _ hw ↦ hw) : ContDiffOn ℝ 3 _ _).of_le (by norm_num)
  have hR₁d := hR₁_smooth _ hdF₄_2
  have hR₁f₂ := hR₁_smooth f₂ hf₂; have hR₁f₃ := hR₁_smooth f₃ hf₃
  have hsub₀ : ContDiffOn ℝ 2 (fun w ↦ f₀ w - (2 : ℂ)⁻¹ * R₂ f₄ w) {w : ℂ | w.im ≠ 0} :=
    hf₀.sub (contDiffOn_const.mul (hF₄.of_le (by norm_num)))
  have hsub₁ : ContDiffOn ℝ 2 (fun w ↦ f₁ w - deltaOp 1 (fun u ↦ R₁ f₂ u + R₁ f₃ u) w +
      2 * deltaOp 1 (R₁ (deltaOp 1 (R₂ f₄))) w) {w : ℂ | w.im ≠ 0} :=
    (hf₁.sub ((contDiffOn_deltaOp_of_isOpen 1 (hR₁f₂.add hR₁f₃) nonreal_open
      (by norm_num) fun _ hw ↦ hw) : ContDiffOn ℝ 2 _ _)).add
      (contDiffOn_const.mul ((contDiffOn_deltaOp_of_isOpen 1 hR₁d nonreal_open
        (by norm_num) fun _ hw ↦ hw) : ContDiffOn ℝ 2 _ _))
  have hF₂_eq : (fun w ↦ R₁ (fun u ↦ f₂ u - deltaOp 1 (R₂ f₄) u) w) =ᶠ[𝓝 z]
      fun w ↦ R₁ f₂ w - R₁ (deltaOp 1 (R₂ f₄)) w := by
    filter_upwards [nonreal_open.mem_nhds hz] with w hw
    exact hR₁_sub f₂ (deltaOp 1 (R₂ f₄)) hf₂ hdF₄_2 w hw
  have hF₃_eq : (fun w ↦ R₁ (fun u ↦ f₃ u - deltaOp 1 (R₂ f₄) u) w) =ᶠ[𝓝 z]
      fun w ↦ R₁ f₃ w - R₁ (deltaOp 1 (R₂ f₄)) w := by
    filter_upwards [nonreal_open.mem_nhds hz] with w hw
    exact hR₁_sub f₃ (deltaOp 1 (R₂ f₄)) hf₃ hdF₄_2 w hw
  have hd2 := (hR₁f₂.contDiffAt (nonreal_open.mem_nhds hz)).differentiableAt (by norm_num)
  have hd3 := (hR₁f₃.contDiffAt (nonreal_open.mem_nhds hz)).differentiableAt (by norm_num)
  have hdd := (hR₁d.contDiffAt (nonreal_open.mem_nhds hz)).differentiableAt (by norm_num)
  dsimp only; rw [spin2BoxInv_def, spin2BoxApply_def]; refine ⟨?_, ?_, ?_, ?_, hR₂ f₄ hf₄ z hz⟩
  · dsimp only; rw [hR₀ _ hsub₀ z hz]; ring
  · dsimp only
    rw [hR₀ _ hsub₁ z hz, deltaOp_congr hF₂_eq, deltaOp_congr hF₃_eq, deltaOp_sub hd2 hdd,
      deltaOp_sub hd3 hdd, deltaOp_add hd2 hd3]
    ring
  · dsimp only; rw [hR₁ _ (ContDiffOn.sub hf₂ hdF₄_2) z hz]; ring
  · dsimp only; rw [hR₁ _ (ContDiffOn.sub hf₃ hdF₄_2) z hz]; ring

/-- Specialization of `spinBox` to `PairPartition2 (Fin 2)` reproduces `spin2BoxApply`. -/
theorem spinBox_fin2_eq_spin2BoxApply (lam : ℂ) (F : PairPartition2 (Fin 2) → ℂ → ℂ) (z : ℂ)
    (hF₂ : DifferentiableAt ℝ (F spin2Part2) z) (hF₃ : DifferentiableAt ℝ (F spin2Part3) z) :
    let app := spin2BoxApply lam (F spin2Part0) (F spin2Part1) (F spin2Part2)
      (F spin2Part3) (F spin2Part4)
    spinBox lam F spin2Part0 z = app.1 z ∧ spinBox lam F spin2Part1 z = app.2.1 z ∧
      spinBox lam F spin2Part2 z = app.2.2.1 z ∧ spinBox lam F spin2Part3 z = app.2.2.2.1 z ∧
      spinBox lam F spin2Part4 z = app.2.2.2.2 z := by
  obtain ⟨hz1_0, hz1_1, hz1_2, hz1_3, hz1_4⟩ := spin2_z1_eval F
  obtain ⟨hz2_0, hz2_ne⟩ := spin2_z2_eval F z
  have hp := spin2_pair_ne; rw [spin2BoxApply_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [spinBox_def, spinBoxDiag_def, spinBoxNilp_def]
  · rw [spin2Part_counts.1, hz1_0, deltaOp_const, hz2_0]; simp; ring
  · rw [spin2Part_counts.2.1, hz1_1, deltaOp_add hF₂ hF₃, hz2_ne _ hp.1.symm]; simp; ring
  · rw [spin2Part_counts.2.2.1, hz1_2, hz2_ne _ hp.2.1.symm]; simp
  · rw [spin2Part_counts.2.2.2.1, hz1_3, hz2_ne _ hp.2.2.1.symm]; simp
  · rw [spin2Part_counts.2.2.2.2, hz1_4, deltaOp_const, hz2_ne _ hp.2.2.2.1.symm]; simp

/-- Specialization of `bootstrapSol` to `PairPartition2 (Fin 2)` reproduces `spin2BoxInv`. -/
theorem bootstrapSol_fin2_eq_spin2BoxInv (R : ℕ → (ℂ → ℂ) → (ℂ → ℂ))
    (hR₀_congr : ∀ g₁ g₂, (∀ w : ℂ, w.im ≠ 0 → g₁ w = g₂ w) → ∀ z : ℂ, z.im ≠ 0 →
      R 0 g₁ z = R 0 g₂ z)
    (hR₁_add : ∀ g₁ g₂, R 1 (g₁ + g₂) = R 1 g₁ + R 1 g₂) (hR₁_neg : ∀ g, R 1 (-g) = -R 1 g)
    (hR₁_diff : ∀ g, DifferentiableOn ℝ (R 1 g) {w : ℂ | w.im ≠ 0})
    (f : PairPartition2 (Fin 2) → ℂ → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    let inv := spin2BoxInv (R 0) (R 1) (R 2) (f spin2Part0) (f spin2Part1) (f spin2Part2)
      (f spin2Part3) (f spin2Part4)
    bootstrapSol R f spin2Part0 z = inv.1 z ∧ bootstrapSol R f spin2Part1 z = inv.2.1 z ∧
      bootstrapSol R f spin2Part2 z = inv.2.2.1 z ∧
      bootstrapSol R f spin2Part3 z = inv.2.2.2.1 z ∧
      bootstrapSol R f spin2Part4 z = inv.2.2.2.2 z := by
  let F₄ := R 2 (f spin2Part4); have hp := spin2_pair_ne
  let G₂ : PairPartition2 (Fin 2) → ℂ → ℂ := fun ρ w ↦ if ρ.slot1Count = 2 then F₄ w else 0
  have hcG₂ : (fun ρ w ↦ if ρ.slot1Count = 2 then R 2 (bootstrapRem R f 0 ρ) w else 0) = G₂ := by
    ext ρ w; rw [bootstrapRem_zero]
    rcases fin2_partition_cases ρ with rfl | rfl | rfl | rfl | rfl <;>
      simp [G₂, spin2Part_counts, F₄]
  have hz1_G₂ := spin2_z1_eval G₂; have hz2_G₂ := fun w ↦ spin2_z2_eval G₂ w
  have hG₂4 : G₂ spin2Part4 = F₄ := by ext w; simp [G₂, spin2Part_counts]
  have hG₂23 : G₂ spin2Part2 = 0 ∧ G₂ spin2Part3 = 0 := by
    constructor <;> ext w <;> simp [G₂, spin2Part_counts]
  have hrem1_step : ∀ π : PairPartition2 (Fin 2), π.slot1Count ≠ 2 → ∀ w,
      bootstrapRem R f 1 π w = f π w - spinBoxNilp G₂ π w := fun π hne w ↦ by
    rw [bootstrapRem_succ, Fintype.card_fin, Nat.sub_zero, slotSlice_of_ne hne, hcG₂,
      bootstrapRem_zero, sub_zero]
  have hrem1_0 : bootstrapRem R f 1 spin2Part0 = fun w ↦ f spin2Part0 w - (2 : ℂ)⁻¹ * F₄ w := by
    ext w
    rw [hrem1_step _ (by simp [spin2Part_counts]), spinBoxNilp_def, hz1_G₂.1, deltaOp_const,
      (hz2_G₂ w).1, hG₂4]
    ring
  have hrem1_2 : bootstrapRem R f 1 spin2Part2 = fun w ↦ f spin2Part2 w - deltaOp 1 F₄ w := by
    ext w
    rw [hrem1_step _ (by simp [spin2Part_counts]), spinBoxNilp_def, hz1_G₂.2.2.1,
      (hz2_G₂ w).2 _ hp.2.1.symm, hG₂4]
    ring
  have hrem1_3 : bootstrapRem R f 1 spin2Part3 = fun w ↦ f spin2Part3 w - deltaOp 1 F₄ w := by
    ext w
    rw [hrem1_step _ (by simp [spin2Part_counts]), spinBoxNilp_def, hz1_G₂.2.2.2.1,
      (hz2_G₂ w).2 _ hp.2.2.1.symm, hG₂4]
    ring
  have hrem1_1 : bootstrapRem R f 1 spin2Part1 = f spin2Part1 := by
    ext w
    rw [hrem1_step _ (by simp [spin2Part_counts]), spinBoxNilp_def, hz1_G₂.2.1,
      (hz2_G₂ w).2 _ hp.1.symm, hG₂23.1, hG₂23.2]
    simp
  let G₁ : PairPartition2 (Fin 2) → ℂ → ℂ :=
    fun ρ w ↦ if ρ.slot1Count = 1 then R 1 (bootstrapRem R f 1 ρ) w else 0
  have hrem2_0 : bootstrapRem R f 2 spin2Part0 = fun w ↦ f spin2Part0 w - (2 : ℂ)⁻¹ * F₄ w := by
    ext w
    rw [bootstrapRem_succ, Fintype.card_fin, show 2 - 1 = 1 by rfl,
      slotSlice_of_ne (by simp [spin2Part_counts] : spin2Part0.slot1Count ≠ 1), sub_zero]
    change bootstrapRem R f 1 spin2Part0 w - spinBoxNilp G₁ spin2Part0 w = _
    have hG₁4 : G₁ spin2Part4 = 0 := by ext u; simp [G₁, spin2Part_counts]
    rw [spinBoxNilp_def, (spin2_z1_eval G₁).1, deltaOp_const, (spin2_z2_eval G₁ w).1, hG₁4,
      hrem1_0]
    simp
  have hrem2_1 : ∀ w : ℂ, w.im ≠ 0 → bootstrapRem R f 2 spin2Part1 w =
      f spin2Part1 w - deltaOp 1 (fun u ↦ R 1 (f spin2Part2) u + R 1 (f spin2Part3) u) w +
        2 * deltaOp 1 (R 1 (deltaOp 1 F₄)) w := fun w hw ↦ by
    have hR_sub : ∀ g₁ g₂, R 1 (fun u ↦ g₁ u - g₂ u) = fun u ↦ R 1 g₁ u - R 1 g₂ u := fun g₁ g₂ ↦ by
      change R 1 (g₁ - g₂) = R 1 g₁ - R 1 g₂; rw [sub_eq_add_neg, hR₁_add, hR₁_neg, sub_eq_add_neg]
    have hd2 := (hR₁_diff (f spin2Part2)).differentiableAt (nonreal_open.mem_nhds hw)
    have hd3 := (hR₁_diff (f spin2Part3)).differentiableAt (nonreal_open.mem_nhds hw)
    have hdd := (hR₁_diff (deltaOp 1 F₄)).differentiableAt (nonreal_open.mem_nhds hw)
    rw [bootstrapRem_succ, Fintype.card_fin, show 2 - 1 = 1 by rfl,
      slotSlice_of_ne (by simp [spin2Part_counts] : spin2Part1.slot1Count ≠ 1), sub_zero]
    change bootstrapRem R f 1 spin2Part1 w - spinBoxNilp G₁ spin2Part1 w = _
    rw [spinBoxNilp_def, (spin2_z1_eval G₁).2.1, show (fun u ↦ G₁ spin2Part2 u + G₁ spin2Part3 u) =
        fun u ↦ (R 1 (f spin2Part2) u + R 1 (f spin2Part3) u) -
          (R 1 (deltaOp 1 F₄) u + R 1 (deltaOp 1 F₄) u) from funext fun u ↦ by
        simp [G₁, spin2Part_counts, hrem1_2, hrem1_3, hR_sub]; ring,
      (spin2_z2_eval G₁ w).2 _ hp.1.symm, mul_zero, add_zero,
      @deltaOp_sub 1 (fun u ↦ R 1 (f spin2Part2) u + R 1 (f spin2Part3) u)
        (fun u ↦ R 1 (deltaOp 1 F₄) u + R 1 (deltaOp 1 F₄) u) w (hd2.add hd3) (hdd.add hdd),
      @deltaOp_add 1 (R 1 (deltaOp 1 F₄)) (R 1 (deltaOp 1 F₄)) w hdd hdd, hrem1_1]
    ring
  rw [spin2BoxInv_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [bootstrapSol_eq_slice_at, bootstrapSlice_eq R f _ (slot1Count_le_card _), Fintype.card_fin]
  · dsimp only; rw [ite_eq_left rfl, spin2Part_counts.1, Nat.sub_zero, hrem2_0]
  · dsimp only; rw [ite_eq_left rfl, spin2Part_counts.2.1, Nat.sub_zero]
    exact hR₀_congr _ _ hrem2_1 z hz
  · dsimp only; rw [ite_eq_left rfl, spin2Part_counts.2.2.1, show 2 - 1 = 1 by rfl, hrem1_2]
  · dsimp only; rw [ite_eq_left rfl, spin2Part_counts.2.2.2.1, show 2 - 1 = 1 by rfl, hrem1_3]
  · dsimp only; rw [ite_eq_left rfl, spin2Part_counts.2.2.2.2, Nat.sub_self, bootstrapRem_zero]

/-! ### Invariant power formulas (`\label{boxd1}`) and Examples `\label{short}`, `\label{exlong}` -/

private lemma conj_sub_ofReal_ne_zero {s : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    starRingEnd ℂ z - (s : ℂ) ≠ 0 := fun h ↦ by
  have him : (starRingEnd ℂ z - (s : ℂ)).im = 0 := by rw [h, Complex.zero_im]
  simp only [Complex.sub_im, Complex.conj_im, Complex.ofReal_im, sub_zero, neg_eq_zero] at him
  exact hz him

private lemma sub_ofReal_ne_zero {s : ℝ} {z : ℂ} (hz : z.im ≠ 0) : z - (s : ℂ) ≠ 0 := fun h ↦ by
  have him : (z - (s : ℂ)).im = 0 := by rw [h, Complex.zero_im]
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him; exact hz him

private lemma dz_of_hol {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) : dz g z = deriv g z := by
  rw [dz_eq_fderiv, hg.fderiv_restrictScalars ℝ]
  have h1 : (fderiv ℂ g z).restrictScalars ℝ 1 = deriv g z := fderiv_apply_one_eq_deriv
  have hI : (fderiv ℂ g z).restrictScalars ℝ I = I * deriv g z := by
    change fderiv ℂ g z I = I * deriv g z; rw [fderiv_eq_smul_deriv, smul_eq_mul]
  rw [h1, hI]; linear_combination (2 : ℂ)⁻¹ * deriv g z * (-I_mul_I)

private lemma dzBar_of_hol {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) : dzBar g z = 0 := by
  rw [dzBar_def, hg.conjWirtingerDeriv_eq_zero, zero_apply]

private lemma fderiv_conj_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g (starRingEnd ℂ z)) :
    fderiv ℝ (fun w ↦ g (starRingEnd ℂ w)) z 1 = deriv g (starRingEnd ℂ z) ∧
      fderiv ℝ (fun w ↦ g (starRingEnd ℂ w)) z I = (-I) * deriv g (starRingEnd ℂ z) := by
  have hcomp : HasFDerivAt (fun w ↦ g (starRingEnd ℂ w))
      (((fderiv ℂ g (starRingEnd ℂ z)).restrictScalars ℝ).comp (conjCLE : ℂ →L[ℝ] ℂ)) z :=
    (hg.hasFDerivAt.restrictScalars ℝ).comp z (conjCLE.hasFDerivAt (x := z))
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  constructor
  · change fderiv ℂ g (starRingEnd ℂ z) (conjCLE (1 : ℂ)) = _
    rw [Complex.conjCLE_apply, map_one, fderiv_apply_one_eq_deriv]
  · change fderiv ℂ g (starRingEnd ℂ z) (conjCLE I) = _
    rw [Complex.conjCLE_apply, Complex.conj_I, fderiv_eq_smul_deriv, smul_eq_mul]

private lemma dz_of_conj_hol {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g (starRingEnd ℂ z)) :
    dz (fun w ↦ g (starRingEnd ℂ w)) z = 0 := by
  obtain ⟨h1, hI⟩ := fderiv_conj_comp hg
  rw [dz_eq_fderiv, h1, hI]
  linear_combination (2 : ℂ)⁻¹ * deriv g (starRingEnd ℂ z) * I_mul_I

private lemma dzBar_of_conj_hol {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g (starRingEnd ℂ z)) :
    dzBar (fun w ↦ g (starRingEnd ℂ w)) z = deriv g (starRingEnd ℂ z) := by
  obtain ⟨h1, hI⟩ := fderiv_conj_comp hg
  rw [dzBar_eq_fderiv, h1, hI]
  linear_combination (2 : ℂ)⁻¹ * deriv g (starRingEnd ℂ z) * (-I_mul_I)

private lemma deriv_sub_zpow (n : ℤ) {a z : ℂ} (ha : z - a ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ (w - a) ^ n) ((n : ℂ) * (z - a) ^ (n - 1)) z := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (hasDerivAt_zpow n (z - a) (Or.inl ha)).comp z ((hasDerivAt_id z).sub_const a)

private lemma diffAt_zpow_sub_ofReal (n : ℤ) {s : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ (w - (s : ℂ)) ^ n) z :=
  (deriv_sub_zpow n (sub_ofReal_ne_zero hz)).differentiableAt.restrictScalars ℝ

private lemma diffAt_zpow_conj_sub_ofReal (n : ℤ) {s : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ (starRingEnd ℂ w - (s : ℂ)) ^ n) z :=
  ((deriv_sub_zpow n (conj_sub_ofReal_ne_zero hz)).differentiableAt.restrictScalars ℝ).comp z
    conjCLE.differentiableAt

private lemma dz_invPair_zpow (n : ℤ) {s : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    dz (fun w ↦ ((w - (s : ℂ)) * (starRingEnd ℂ w - (s : ℂ))) ^ n) z =
      (n : ℂ) * (z - (s : ℂ)) ^ (n - 1) * (starRingEnd ℂ z - (s : ℂ)) ^ n := by
  have h1 := deriv_sub_zpow n (sub_ofReal_ne_zero (s := s) hz)
  have h2 := deriv_sub_zpow n (conj_sub_ofReal_ne_zero (s := s) hz)
  rw [show (fun w ↦ ((w - (s : ℂ)) * (starRingEnd ℂ w - (s : ℂ))) ^ n) =
      fun w ↦ (w - (s : ℂ)) ^ n * (starRingEnd ℂ w - (s : ℂ)) ^ n from
      funext fun w ↦ mul_zpow _ _ n,
    dz_mul (diffAt_zpow_sub_ofReal n hz) (diffAt_zpow_conj_sub_ofReal n hz),
    dz_of_hol h1.differentiableAt, h1.deriv, dz_of_conj_hol h2.differentiableAt]
  ring

private lemma dzBar_invPair_zpow (n : ℤ) {s : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    dzBar (fun w ↦ ((w - (s : ℂ)) * (starRingEnd ℂ w - (s : ℂ))) ^ n) z =
      (n : ℂ) * (z - (s : ℂ)) ^ n * (starRingEnd ℂ z - (s : ℂ)) ^ (n - 1) := by
  have h1 := deriv_sub_zpow n (sub_ofReal_ne_zero (s := s) hz)
  have h2 := deriv_sub_zpow n (conj_sub_ofReal_ne_zero (s := s) hz)
  rw [show (fun w ↦ ((w - (s : ℂ)) * (starRingEnd ℂ w - (s : ℂ))) ^ n) =
      fun w ↦ (w - (s : ℂ)) ^ n * (starRingEnd ℂ w - (s : ℂ)) ^ n from
      funext fun w ↦ mul_zpow _ _ n,
    dzBar_mul (diffAt_zpow_sub_ofReal n hz) (diffAt_zpow_conj_sub_ofReal n hz),
    dzBar_of_hol h1.differentiableAt, dzBar_of_conj_hol h2.differentiableAt, h2.deriv]
  ring

private lemma zpow_sub_one_mul_self {x : ℂ} (hx : x ≠ 0) (n : ℤ) : x ^ (n - 1) * x = x ^ n := by
  rw [← zpow_add_one₀ hx, sub_add_cancel]

/-- Invariant power formula for $\Box_\lambda$ (`\label{boxd1}`, `gft2.tex:1247`):
$\Box_\lambda (((z - s)(\bar z - s))^n) = n(n + \lambda) ((z - s)(\bar z - s))^{n - 1}$. -/
theorem scalarBox_invPair_zpow (lam : ℂ) {s : ℝ} (n : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    scalarBox lam (fun w ↦ ((w - s) * (starRingEnd ℂ w - s)) ^ n) z =
      (n : ℂ) * ((n : ℂ) + lam) * ((z - s) * (starRingEnd ℂ z - s)) ^ (n - 1) := by
  have hza := sub_ofReal_ne_zero (s := s) hz; have hzba := conj_sub_ofReal_ne_zero (s := s) hz
  have hne : z - starRingEnd ℂ z ≠ 0 := by rw [Complex.sub_conj]; simp [hz, Complex.I_ne_zero]
  have hbar : dzBar (fun w ↦ ((w - (s : ℂ)) * (starRingEnd ℂ w - (s : ℂ))) ^ n) =ᶠ[𝓝 z]
      fun w ↦ (n : ℂ) * ((w - (s : ℂ)) ^ n * (starRingEnd ℂ w - (s : ℂ)) ^ (n - 1)) := by
    filter_upwards [nonreal_open.mem_nhds hz] with w hw; rw [dzBar_invPair_zpow n hw]; ring
  have h1 := deriv_sub_zpow n hza; have h2 := deriv_sub_zpow (n - 1) hzba
  have hdz_bar : dz (dzBar (fun w ↦ ((w - (s : ℂ)) * (starRingEnd ℂ w - (s : ℂ))) ^ n)) z =
      (n : ℂ) ^ 2 * (z - (s : ℂ)) ^ (n - 1) * (starRingEnd ℂ z - (s : ℂ)) ^ (n - 1) := by
    rw [dz_congr hbar, dz_const_mul,
      dz_mul (diffAt_zpow_sub_ofReal n hz) (diffAt_zpow_conj_sub_ofReal (n - 1) hz),
      dz_of_hol h1.differentiableAt, h1.deriv, dz_of_conj_hol h2.differentiableAt]
    ring
  have hd0 : deltaOp 0 (fun w ↦ ((w - (s : ℂ)) * (starRingEnd ℂ w - (s : ℂ))) ^ n) z =
      -(n : ℂ) * (z - (s : ℂ)) ^ (n - 1) * (starRingEnd ℂ z - (s : ℂ)) ^ (n - 1) := by
    rw [deltaOp_def, dz_invPair_zpow n hz, dzBar_invPair_zpow n hz, pow_zero, one_mul,
      ← zpow_sub_one_mul_self hza n, ← zpow_sub_one_mul_self hzba n]
    field_simp [hne]; ring
  rw [scalarBox_def, hdz_bar, hd0, mul_zpow _ _ (n - 1)]; ring

/-- Invariant power formula for $\delta_1$ (`\label{boxd1}`, `gft2.tex:1248`). -/
theorem deltaOp_one_invPair_zpow {s : ℝ} (n : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    deltaOp 1 (fun w ↦ ((w - s) * (starRingEnd ℂ w - s)) ^ n) z =
      -(n : ℂ) * (s : ℂ) * ((z - s) * (starRingEnd ℂ z - s)) ^ (n - 1) := by
  have hza := sub_ofReal_ne_zero (s := s) hz; have hzba := conj_sub_ofReal_ne_zero (s := s) hz
  have hne : z - starRingEnd ℂ z ≠ 0 := by rw [Complex.sub_conj]; simp [hz, Complex.I_ne_zero]
  rw [deltaOp_def, dz_invPair_zpow n hz, dzBar_invPair_zpow n hz, mul_zpow _ _ (n - 1), pow_one,
    ← zpow_sub_one_mul_self hza n, ← zpow_sub_one_mul_self hzba n]
  field_simp [hne]; ring

/-- Example `\label{short}` (`gft2.tex:1250--1269`): $D=4$ ($\lambda=1$), spin $1$ solution. -/
def exampleShortSol : (ℂ → ℂ) × (ℂ → ℂ) :=
  (0, fun z ↦ -((z - 1) * (starRingEnd ℂ z - 1)) ^ (-1 : ℤ))
theorem exampleShortSol_def :
    exampleShortSol = (0, fun z ↦ -((z - 1) * (starRingEnd ℂ z - 1)) ^ (-1 : ℤ)) := (rfl)

/-- Regular solution $F_{\mathrm{reg}}^{\alpha_1}(z) =
-\frac{\hat z_2^{\alpha_1} - \hat z_1^{\alpha_1}}{(z - 1)(\bar z - 1)}$ (`gft2.tex:1267`). -/
def exampleShortRegSol : (ℂ → ℂ) × (ℂ → ℂ) :=
  (fun z ↦ ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-1 : ℤ),
   fun z ↦ -((z - 1) * (starRingEnd ℂ z - 1)) ^ (-1 : ℤ))

theorem exampleShortRegSol_def :
    exampleShortRegSol = (fun z ↦ ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-1 : ℤ),
      fun z ↦ -((z - 1) * (starRingEnd ℂ z - 1)) ^ (-1 : ℤ)) := (rfl)

theorem exampleShort_verify {z : ℂ} (hz : z.im ≠ 0) :
    let f₁ : ℂ → ℂ := fun w ↦ -((w - 1) * (starRingEnd ℂ w - 1)) ^ (-2 : ℤ)
    let f₂ : ℂ → ℂ := fun w ↦ ((w - 1) * (starRingEnd ℂ w - 1)) ^ (-2 : ℤ)
    ((spin1BoxApply 1 exampleShortSol.1 exampleShortSol.2).1 z = f₁ z ∧
      (spin1BoxApply 1 exampleShortSol.1 exampleShortSol.2).2 z = f₂ z) ∧
    ((spin1BoxApply 1 exampleShortRegSol.1 exampleShortRegSol.2).1 z = f₁ z ∧
      (spin1BoxApply 1 exampleShortRegSol.1 exampleShortRegSol.2).2 z = f₂ z) := by
  have h1 := scalarBox_invPair_zpow (1 : ℂ) (s := (1 : ℝ)) (-1 : ℤ) hz
  have h2 := scalarBox_invPair_zpow (2 : ℂ) (s := (1 : ℝ)) (-1 : ℤ) hz
  have hd := deltaOp_one_invPair_zpow (s := (1 : ℝ)) (-1 : ℤ) hz
  simp only [Int.cast_neg, Int.cast_one, Int.reduceNeg, Int.reduceSub, neg_add_cancel, mul_zero,
    zero_mul, one_mul, neg_mul, neg_neg, Complex.ofReal_one] at h1 h2 hd
  have hbox2 : scalarBox (1 + 1) (fun w ↦ -((w - 1) * (starRingEnd ℂ w - 1)) ^ (-1 : ℤ)) z =
      ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-2 : ℤ) := by
    rw [scalarBox_neg, show (1 + 1 : ℂ) = 2 by norm_num, h2]; ring
  have hdel : deltaOp 1 (fun w ↦ -((w - 1) * (starRingEnd ℂ w - 1)) ^ (-1 : ℤ)) z =
      -((z - 1) * (starRingEnd ℂ z - 1)) ^ (-2 : ℤ) := by rw [deltaOp_neg, hd]
  dsimp only
  rw [exampleShortSol_def, exampleShortRegSol_def, spin1BoxApply_def, spin1BoxApply_def]
  refine ⟨⟨?_, hbox2⟩, ⟨?_, hbox2⟩⟩
  · dsimp only; rw [show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl, scalarBox_const, zero_add, hdel]
  · dsimp only
    have h1' : scalarBox 1 (fun z ↦ ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-1 : ℤ)) z = 0 := h1
    rw [h1', hdel, zero_add]

end Papers.arxiv_2504_05850
