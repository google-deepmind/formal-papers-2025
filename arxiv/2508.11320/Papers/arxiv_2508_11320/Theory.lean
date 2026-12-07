module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Aydın, Mehmet Küçükaslan,
   Mokhwetha Mabula, "Rough convergence on Riesz spaces", arXiv:2508.11320v1,
   https://arxiv.org/abs/2508.11320v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLattice.LocallySolid.Basic
public import Mathlib.Algebra.Order.Group.PosPart
public import Papers.arxiv_2508_11320.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Algebraic and Lattice Continuity of Rough `c`-Convergence

Second part of Section 3 ("The theory of $\mathbb{rc}$-convergence") of Abdullah Aydın, Mehmet
Küçükaslan, and Mokhwetha Mabula, *Rough convergence on Riesz spaces* (`arXiv:2508.11320v1`),
proved under standard Lean axioms: pairwise selection stability, non-linearity on `ℝ`, sum/scalar
and `c`-convergence stability, recovery of `c`-convergence when `a + r ≤ x_α`, bounded-net
perturbation, lattice join/meet continuity, unary and binary `r`-stability, and sharpness
counterexamples.

## Main declarations

- `Papers.arxiv_2508_11320.RoughConverges.of_mem_pair`,
  `Papers.arxiv_2508_11320.RoughConverges.of_mem_pair_of_linear`,
  `Papers.arxiv_2508_11320.rough_of_mem_pair_fails_without_linearity`,
  `Papers.arxiv_2508_11320.rough_not_linear_real`
- `Papers.arxiv_2508_11320.rough_add_converges`, `Papers.arxiv_2508_11320.rough_smul_converges`,
  `Papers.arxiv_2508_11320.RoughConverges.of_converges`,
  `Papers.arxiv_2508_11320.sub_converges_zero_of_rough_of_ge`,
  `Papers.arxiv_2508_11320.converges_add_of_rough_of_ge`,
  `Papers.arxiv_2508_11320.converges_add_of_rough_of_ge_fails_without_additivity`
- `Papers.arxiv_2508_11320.RoughConverges.of_abs_sub_le`,
  `Papers.arxiv_2508_11320.rough_sup_converges`,
  `Papers.arxiv_2508_11320.rough_sup_converges_fails_without_additivity`
- `Papers.arxiv_2508_11320.rough_unary_lattice_properties`,
  `Papers.arxiv_2508_11320.rough_linear_lattice_properties`,
  `Papers.arxiv_2508_11320.rough_binary_lattice_properties_of_full`,
  `Papers.arxiv_2508_11320.rough_binary_lattice_properties_locallySolid`,
  `Papers.arxiv_2508_11320.IsLocallyFull`,
  `Papers.arxiv_2508_11320.rough_binary_lattice_properties_fails_locallyFull`

## Source correspondence

- `AKM_Manuscript.tex` (`arXiv:2508.11320v1`):
  - Section 3, Proposition (lines 258–270) & Example 3.7 (lines 273–281):
    `RoughConverges.of_mem_pair`, `RoughConverges.of_mem_pair_of_linear`,
    `rough_of_mem_pair_fails_without_linearity`, `rough_not_linear_real`
  - Section 3, Theorem 3.8 (lines 283–314) & Remark (lines 320–326):
    `rough_add_converges`, `rough_smul_converges`, `RoughConverges.of_converges`,
    `sub_converges_zero_of_rough_of_ge`, `converges_add_of_rough_of_ge`,
    `converges_add_of_rough_of_ge_fails_without_additivity`
  - Section 3, Proposition 3.11 (lines 328–338), Proposition 3.13 (lines 345–355),
    & Theorem 3.14 + Remark (lines 358–372): `RoughConverges.of_abs_sub_le`,
    `rough_sup_converges`, `rough_sup_converges_fails_without_additivity`,
    `rough_unary_lattice_properties`, `rough_linear_lattice_properties`,
    `rough_binary_lattice_properties_of_full`,
    `rough_binary_lattice_properties_locallySolid`, `IsLocallyFull`,
    `rough_binary_lattice_properties_fails_locallyFull`

## Formalization Notes

See `README.md#formalization-notes` for the unlabelled selection proposition (lines 258–270),
the unlabelled remark (lines 320–326), Proposition 3.13 (lines 345–355),
and the locally full linear topology remark following Theorem 3.14 (line 372).
-/

public section

namespace Papers.arxiv_2508_11320

open Filter Topology PaperLib
open scoped PaperLib.Order

universe u w

section OrderedProperties

variable {E : Type w} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- For an additive full lattice convergence `c` on `E`, if `x` and `y` both `rc`-converge to `a`,
then any net `z` choosing pointwise from `{x α, y α}` also `rc`-converges to `a`. -/
theorem RoughConverges.of_mem_pair {c : NetConvergence.{u} E}
    (hadd : IsAdditiveConvergence c) (hfull : IsFullConvergence c) (hlat : IsLatticeConvergence c)
    (r : E) {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x y z : A → E} {a : E} (hx : RoughConverges c r x a) (hy : RoughConverges c r y a)
    (hz : ∀ α : A, z α = x α ∨ z α = y α) : RoughConverges c r z a := by
  obtain ⟨u, hu, hxu⟩ := roughConverges_iff.mp hx
  obtain ⟨v, hv, hyv⟩ := roughConverges_iff.mp hy
  have habs_u : c.Converges (fun α : A ↦ |u α|) 0 := by
    simpa using (isLatticeConvergence_iff.mp hlat) hu
  have habs_v : c.Converges (fun α : A ↦ |v α|) 0 := by
    simpa using (isLatticeConvergence_iff.mp hlat) hv
  have hsum : c.Converges (fun α : A ↦ |u α| + |v α|) 0 := by
    simpa using hadd.add_converges_same habs_u habs_v
  have hsup_conv : c.Converges (fun α : A ↦ |u α| ⊔ |v α|) 0 :=
    (isFullConvergence_iff.mp hfull) hsum fun _ ↦ ⟨le_sup_of_le_left (abs_nonneg _),
      sup_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))⟩
  refine roughConverges_iff.mpr ⟨fun α ↦ |u α| ⊔ |v α|, hsup_conv, fun α ↦ ?_⟩
  rcases hz α with hzx | hzy
  · exact hzx ▸ (hxu α).trans (add_le_add ((le_abs_self _).trans le_sup_left) le_rfl)
  · exact hzy ▸ (hyv α).trans (add_le_add ((le_abs_self _).trans le_sup_right) le_rfl)

/-- Specialization of `RoughConverges.of_mem_pair` to linear full lattice convergences on Riesz
spaces. -/
theorem RoughConverges.of_mem_pair_of_linear [Module ℝ E] {c : NetConvergence.{u} E}
    (hlin : IsLinearConvergence c) (hfull : IsFullConvergence c) (hlat : IsLatticeConvergence c)
    (r : E) {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x y z : A → E} {a : E} (hx : RoughConverges c r x a) (hy : RoughConverges c r y a)
    (hz : ∀ α : A, z α = x α ∨ z α = y α) : RoughConverges c r z a :=
  hx.of_mem_pair hlin.isAdditiveConvergence hfull hlat r hy hz

/-- If `c` is a linear convergence on a Riesz space `E`, `x_α →^{rc} a`, and `y_β →^{sc} b`, then
`(x_α + y_β) →^{(r + s)c} a + b`. -/
theorem rough_add_converges [Module ℝ E] {c : NetConvergence.{u} E} (hlin : IsLinearConvergence c)
    (r s : E) {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B] {x : A → E} {y : B → E} {a b : E}
    (hx : RoughConverges c r x a) (hy : RoughConverges c s y b) :
    RoughConverges c (r + s) (fun p : A × B ↦ x p.1 + y p.2) (a + b) := by
  obtain ⟨z, hz, hxz⟩ := roughConverges_iff.mp hx
  obtain ⟨w, hw, hyw⟩ := roughConverges_iff.mp hy
  refine roughConverges_iff.mpr
    ⟨fun p : A × B ↦ z p.1 + w p.2, by simpa using hlin.add_converges hz hw, fun p ↦ ?_⟩
  calc |x p.1 + y p.2 - (a + b)| = |(x p.1 - a) + (y p.2 - b)| := by rw [add_sub_add_comm]
    _ ≤ (z p.1 + r) + (w p.2 + s) := (abs_add_le _ _).trans (add_le_add (hxz p.1) (hyw p.2))
    _ = (z p.1 + w p.2) + (r + s) := by ac_rfl

/-- If `c` is a linear convergence on a Riesz space `E`, `x_α →^{rc} a` (`0 ≤ r`), and `t_γ → t₀`
in `ℝ`, then there exists `0 < m` such that `(t_γ • x_α) →^{(m • r)c} t₀ • a`. -/
theorem rough_smul_converges [Module ℝ E] [PosSMulMono ℝ E] {c : NetConvergence.{u} E}
    (hlin : IsLinearConvergence c) {r : E} (hr : 0 ≤ r)
    {Γ A : Type u} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    [Preorder A] [Nonempty A] [IsDirectedOrder A] {t : Γ → ℝ} {x : A → E} {t₀ : ℝ} {a : E}
    (ht : Tendsto t atTop (𝓝 t₀)) (hx : RoughConverges c r x a) :
    ∃ m : ℝ, 0 < m ∧ RoughConverges c (m • r) (fun p : Γ × A ↦ t p.1 • x p.2) (t₀ • a) := by
  have : SMulPosMono ℝ E := ⟨fun z hz a b hab ↦ by
    have h0 : 0 ≤ (b - a) • z := smul_nonneg (sub_nonneg.mpr hab) hz
    rw [sub_smul, sub_nonneg] at h0; exact h0⟩
  obtain ⟨u, hu, hxu⟩ := roughConverges_iff.mp hx
  set m : ℝ := |t₀| + 1
  have hm_pos : 0 < m := by positivity
  have hm_nonneg : 0 ≤ m := hm_pos.le
  refine ⟨m, hm_pos, ?_⟩
  obtain ⟨γ₀, hγ₀⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) 1 zero_lt_one)
  let α₀ : A := Classical.arbitrary A
  have htail : RoughConverges c (m • r)
      (fun ξ : {ξ : Γ × A // (γ₀, α₀) ≤ ξ} ↦ t ξ.1.1 • x ξ.1.2) (t₀ • a) := by
    let w : Γ × A → E := fun p ↦ m • u p.2 + |t p.1 - t₀| • |a|
    have h1 : c.Converges (fun p : Γ × A ↦ m • u p.2) 0 := by
      simpa using hlin.smul_converges (t := fun _ : Γ ↦ m) tendsto_const_nhds hu
    have ht_abs : Tendsto (fun γ : Γ ↦ |t γ - t₀|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (ht.sub (tendsto_const_nhds (x := t₀))).abs
    have h2 : c.Converges (fun p : Γ × A ↦ |t p.1 - t₀| • |a|) 0 := by
      simpa using hlin.smul_converges ht_abs (c.converges_const |a|)
    have hw_conv : c.Converges w 0 := by
      simpa [w] using hlin.isAdditiveConvergence.add_converges_same h1 h2
    have hsub : IsSubnet (fun ξ : {ξ : Γ × A // (γ₀, α₀) ≤ ξ} ↦ w ξ.1) w Subtype.val := by
      rw [isSubnet_iff]; refine ⟨fun _ ↦ rfl, fun p ↦ ?_⟩
      obtain ⟨γ₁, hγ₁, hγ₂⟩ := directed_of (· ≤ ·) γ₀ p.1
      obtain ⟨α₁, hα₁, hα₂⟩ := directed_of (· ≤ ·) α₀ p.2
      exact ⟨⟨(γ₁, α₁), ⟨hγ₁, hα₁⟩⟩, fun _ hξ ↦ ⟨hγ₂.trans hξ.1, hα₂.trans hξ.2⟩⟩
    refine roughConverges_iff.mpr ⟨fun ξ ↦ w ξ.1, c.converges_subnet hw_conv hsub, fun ξ ↦ ?_⟩
    have hmem := hγ₀ ξ.1.1 ξ.2.1; rw [Real.dist_eq] at hmem
    have htγ : |t ξ.1.1| ≤ m := by
      calc |t ξ.1.1| = |(t ξ.1.1 - t₀) + t₀| := by ring_nf
        _ ≤ 1 + |t₀| := (abs_add_le _ _).trans (add_le_add hmem.le le_rfl)
        _ = m := by ring
    calc |t ξ.1.1 • x ξ.1.2 - t₀ • a|
        = |t ξ.1.1 • (x ξ.1.2 - a) + (t ξ.1.1 - t₀) • a| := by rw [smul_sub, sub_smul]; abel
      _ ≤ |t ξ.1.1| • |x ξ.1.2 - a| + |t ξ.1.1 - t₀| • |a| :=
            (abs_add_le _ _).trans_eq (by rw [VectorLattice.abs_smul, VectorLattice.abs_smul])
      _ ≤ m • (u ξ.1.2 + r) + |t ξ.1.1 - t₀| • |a| := add_le_add
            ((smul_le_smul_of_nonneg_right htγ (abs_nonneg _)).trans
              (smul_le_smul_of_nonneg_left (hxu ξ.1.2) hm_nonneg)) le_rfl
      _ = w ξ.1 + m • r := by dsimp only [w]; rw [smul_add]; ac_rfl
  have hmr : 0 ≤ m • r := smul_nonneg hm_nonneg hr
  exact (NetConvergence.rough_converges_iff hmr).mp
    ((NetConvergence.rough c hmr).converges_of_tail (γ₀, α₀)
      ((NetConvergence.rough_converges_iff hmr).mpr htail))

/-- If `c` is a linear lattice convergence on a Riesz space `E` and `0 ≤ r`, then `c`-convergence
implies `rc`-convergence to the same limit. -/
theorem RoughConverges.of_converges [Module ℝ E] {c : NetConvergence.{u} E}
    (hlin : IsLinearConvergence c) (hlat : IsLatticeConvergence c) {r : E} (hr : 0 ≤ r)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E} {a : E}
    (hx : c.Converges x a) : RoughConverges c r x a := by
  have hsub : c.Converges (fun α : A ↦ x α - a) 0 := by
    simpa using hlin.sub_converges_same hx (c.converges_const a)
  have habs : c.Converges (fun α : A ↦ |x α - a|) 0 := by
    simpa using (isLatticeConvergence_iff.mp hlat) hsub
  exact roughConverges_iff.mpr ⟨fun α : A ↦ |x α - a|, habs, fun _ ↦ le_add_of_nonneg_right hr⟩

/-- If `c` is a full convergence on `E`, `x_α →^{rc} a`, and `a + r ≤ x_α` for all `α`, then
`(x_α - (a + r)) →^c 0`. -/
theorem sub_converges_zero_of_rough_of_ge {c : NetConvergence.{u} E} (hfull : IsFullConvergence c)
    (r : E) {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x : A → E} {a : E} (hx : RoughConverges c r x a) (hge : ∀ α : A, a + r ≤ x α) :
    c.Converges (fun α : A ↦ x α - (a + r)) 0 := by
  obtain ⟨z, hz, hxz⟩ := roughConverges_iff.mp hx
  refine (isFullConvergence_iff.mp hfull) hz fun α ↦ ⟨sub_nonneg.mpr (hge α), ?_⟩
  exact (sub_add_eq_sub_sub _ _ _).trans_le
    ((sub_le_sub_right (le_abs_self _) r).trans (sub_le_iff_le_add.mpr (hxz α)))

/-- If `c` is an additive full convergence on `E`, `x_α →^{rc} a`, and `a + r ≤ x_α` for all `α`,
then `x_α →^c a + r`. -/
theorem converges_add_of_rough_of_ge {c : NetConvergence.{u} E}
    (hadd : IsAdditiveConvergence c) (hfull : IsFullConvergence c) (r : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x : A → E} {a : E} (hx : RoughConverges c r x a) (hge : ∀ α : A, a + r ≤ x α) :
    c.Converges x (a + r) := by
  simpa using hadd.add_converges_same (sub_converges_zero_of_rough_of_ge hfull r hx hge)
    (c.converges_const (a + r))

/-- If `z_α →^{rc} a` and `|x_α - z_α| ≤ t` for all `α`, then `x_α →^{(r + t)c} a`. -/
theorem RoughConverges.of_abs_sub_le {c : NetConvergence.{u} E} (r t : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x z : A → E} {a : E} (hz : RoughConverges c r z a) (hxz : ∀ α : A, |x α - z α| ≤ t) :
    RoughConverges c (r + t) x a := by
  obtain ⟨y, hy, hzy⟩ := roughConverges_iff.mp hz
  refine roughConverges_iff.mpr ⟨y, hy, fun α ↦ ?_⟩
  calc |x α - a| = |(x α - z α) + (z α - a)| := by rw [sub_add_sub_cancel]
    _ ≤ t + (y α + r) := (abs_add_le _ _).trans (add_le_add (hxz α) (hzy α))
    _ = y α + (r + t) := by ac_rfl

/-- If `c` is an additive convergence on `E`, `x_α →^{rc} a`, and `y_β →^{tc} b`, then
`(x_α ⊔ y_β) →^{(r + t)c} a ⊔ b`. -/
theorem rough_sup_converges {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c) (r t : E)
    {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B] {x : A → E} {y : B → E} {a b : E}
    (hx : RoughConverges c r x a) (hy : RoughConverges c t y b) :
    RoughConverges c (r + t) (fun p : A × B ↦ x p.1 ⊔ y p.2) (a ⊔ b) := by
  obtain ⟨z, hz, hxz⟩ := roughConverges_iff.mp hx
  obtain ⟨w, hw, hyw⟩ := roughConverges_iff.mp hy
  refine roughConverges_iff.mpr
    ⟨fun p : A × B ↦ z p.1 + w p.2, by simpa using hadd.add_converges hz hw, fun p ↦ ?_⟩
  have hstep : |(x p.1 ⊔ y p.2) - (a ⊔ b)| ≤ |x p.1 - a| + |y p.2 - b| := by
    rw [← sub_add_sub_cancel (x p.1 ⊔ y p.2) (a ⊔ y p.2) (a ⊔ b)]
    refine (abs_add_le _ _).trans (add_le_add (abs_sup_sub_sup_le_abs (x p.1) a (y p.2)) ?_)
    simpa only [sup_comm] using abs_sup_sub_sup_le_abs (y p.2) b a
  exact hstep.trans ((add_le_add (hxz p.1) (hyw p.2)).trans_eq (by ac_rfl))

/-! ### Unary and Binary Lattice Properties with Fixed Roughness `r` -/

private lemma abs_inf_sub_inf_le_abs (u v y : E) : |(u ⊓ y) - (v ⊓ y)| ≤ |u - v| := by
  have heq : (u ⊓ y) - (v ⊓ y) = ((-v) ⊔ (-y)) - ((-u) ⊔ (-y)) := by
    rw [show u ⊓ y = -((-u) ⊔ (-y)) by rw [neg_sup, neg_neg, neg_neg],
      show v ⊓ y = -((-v) ⊔ (-y)) by rw [neg_sup, neg_neg, neg_neg]]; abel
  exact heq ▸ (abs_sup_sub_sup_le_abs (-v) (-u) (-y)).trans_eq (by rw [neg_sub_neg, abs_sub_comm])

private lemma sup_sub_sup_le_sup_abs (u₁ u₂ v₁ v₂ : E) :
    (u₁ ⊔ v₁) - (u₂ ⊔ v₂) ≤ |u₁ - u₂| ⊔ |v₁ - v₂| :=
  sub_le_iff_le_add'.mpr <| sup_le
    ((show u₁ = u₂ + (u₁ - u₂) by abel).trans_le
      (add_le_add le_sup_left ((le_abs_self _).trans le_sup_left)))
    ((show v₁ = v₂ + (v₁ - v₂) by abel).trans_le
      (add_le_add le_sup_right ((le_abs_self _).trans le_sup_right)))

private lemma abs_sup_sub_sup_le_sup_abs (u₁ u₂ v₁ v₂ : E) :
    |(u₁ ⊔ v₁) - (u₂ ⊔ v₂)| ≤ |u₁ - u₂| ⊔ |v₁ - v₂| :=
  abs_le'.mpr ⟨sup_sub_sup_le_sup_abs u₁ u₂ v₁ v₂, by
    rw [neg_sub]
    simpa only [abs_sub_comm u₂ u₁, abs_sub_comm v₂ v₁] using sup_sub_sup_le_sup_abs u₂ u₁ v₂ v₁⟩

private lemma abs_inf_sub_inf_le_sup_abs (u₁ u₂ v₁ v₂ : E) :
    |(u₁ ⊓ v₁) - (u₂ ⊓ v₂)| ≤ |u₁ - u₂| ⊔ |v₁ - v₂| := by
  have heq : (u₁ ⊓ v₁) - (u₂ ⊓ v₂) = ((-u₂) ⊔ (-v₂)) - ((-u₁) ⊔ (-v₁)) := by
    rw [show u₁ ⊓ v₁ = -((-u₁) ⊔ (-v₁)) by rw [neg_sup, neg_neg, neg_neg],
      show u₂ ⊓ v₂ = -((-u₂) ⊔ (-v₂)) by rw [neg_sup, neg_neg, neg_neg]]; abel
  exact heq ▸ (abs_sup_sub_sup_le_sup_abs (-u₂) (-u₁) (-v₂) (-v₁)).trans_eq
    (by rw [neg_sub_neg, neg_sub_neg])

/-- For every net convergence `c` and roughness `r` on `E`, translation to zero, modulus of
differences, positive/negative parts, and unary join/meet preserve `rc`-convergence. -/
theorem rough_unary_lattice_properties (c : NetConvergence.{u} E) (r : E) :
    (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a : E),
      (RoughConverges c r x a ↔ RoughConverges c r (fun α ↦ x α - a) 0) ∧
      (RoughConverges c r (fun α ↦ x α - a) 0 ↔ RoughConverges c r (fun α ↦ |x α - a|) 0)) ∧
    (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a : E),
      RoughConverges c r x a → RoughConverges c r (fun α ↦ (x α)⁺) a⁺) ∧
    (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a : E),
      RoughConverges c r x a → RoughConverges c r (fun α ↦ (x α)⁻) a⁻) ∧
    (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a y : E),
      RoughConverges c r x a → RoughConverges c r (fun α ↦ x α ⊔ y) (a ⊔ y)) ∧
    (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a y : E),
      RoughConverges c r x a → RoughConverges c r (fun α ↦ x α ⊓ y) (a ⊓ y)) := by
  refine ⟨fun _ _ ↦ ⟨by simp only [roughConverges_iff, sub_zero],
    by simp only [roughConverges_iff, sub_zero, abs_abs]⟩, ?_, ?_, ?_, ?_⟩
  · intro A _ _ _ x a hx; obtain ⟨z, hz, hxz⟩ := roughConverges_iff.mp hx
    have hle : ∀ α, |(x α)⁺ - a⁺| ≤ |x α - a| := fun α ↦ by
      simpa only [posPart_def] using abs_sup_sub_sup_le_abs (x α) a 0
    exact roughConverges_iff.mpr ⟨z, hz, fun α ↦ (hle α).trans (hxz α)⟩
  · intro A _ _ _ x a hx; obtain ⟨z, hz, hxz⟩ := roughConverges_iff.mp hx
    refine roughConverges_iff.mpr ⟨z, hz, fun α ↦ ?_⟩
    have hle : |(x α)⁻ - a⁻| ≤ |x α - a| := by
      simpa only [negPart_def, neg_sub_neg, abs_sub_comm] using
        abs_sup_sub_sup_le_abs (-x α) (-a) 0
    exact hle.trans (hxz α)
  · intro A _ _ _ x a y hx; obtain ⟨z, hz, hxz⟩ := roughConverges_iff.mp hx
    exact roughConverges_iff.mpr ⟨z, hz, fun α ↦ (abs_sup_sub_sup_le_abs (x α) a y).trans (hxz α)⟩
  · intro A _ _ _ x a y hx; obtain ⟨z, hz, hxz⟩ := roughConverges_iff.mp hx
    exact roughConverges_iff.mpr ⟨z, hz, fun α ↦ (abs_inf_sub_inf_le_abs (x α) a y).trans (hxz α)⟩

/-- When `rc`-convergence is linear on a Riesz space `E` (`0 ≤ r`), all seven translation,
positive/negative part, unary join/meet, and product-net binary meet/join continuity properties
hold with the same roughness `r`. -/
theorem rough_linear_lattice_properties [Module ℝ E] {c : NetConvergence.{u} E} {r : E}
    (hr : 0 ≤ r) (hlin : IsLinearConvergence (NetConvergence.rough c hr)) :
    (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a : E),
      (RoughConverges c r x a ↔ RoughConverges c r (fun α ↦ x α - a) 0) ∧
      (RoughConverges c r (fun α ↦ x α - a) 0 ↔ RoughConverges c r (fun α ↦ |x α - a|) 0)) ∧
    (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a : E),
      RoughConverges c r x a → RoughConverges c r (fun α ↦ (x α)⁺) a⁺) ∧
    (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a : E),
      RoughConverges c r x a → RoughConverges c r (fun α ↦ (x α)⁻) a⁻) ∧
    (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a y : E),
      RoughConverges c r x a → RoughConverges c r (fun α ↦ x α ⊔ y) (a ⊔ y)) ∧
    (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) (a y : E),
      RoughConverges c r x a → RoughConverges c r (fun α ↦ x α ⊓ y) (a ⊓ y)) ∧
    (∀ {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
      [Preorder B] [Nonempty B] [IsDirectedOrder B] (x : A → E) (y : B → E) (a b : E),
      RoughConverges c r x a → RoughConverges c r y b →
        RoughConverges c r (fun p : A × B ↦ x p.1 ⊓ y p.2) (a ⊓ b)) ∧
    (∀ {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
      [Preorder B] [Nonempty B] [IsDirectedOrder B] (x : A → E) (y : B → E) (a b : E),
      RoughConverges c r x a → RoughConverges c r y b →
        RoughConverges c r (fun p : A × B ↦ x p.1 ⊔ y p.2) (a ⊔ b)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := rough_unary_lattice_properties c r
  have h2pos : ∀ w : E, (2 : ℝ) • w⁺ = |w| + w := fun w ↦ by
    rw [two_smul ℝ, ← two_nsmul, ← abs_add_eq_two_nsmul_posPart]
  have hsup_eq : ∀ u v : E, u ⊔ v = (1 / 2 : ℝ) • ((u + v) + |u - v|) := fun u v ↦ by
    have h : (2 : ℝ) • (u ⊔ v) = (u + v) + |u - v| := by
      rw [sup_eq_add_posPart_sub u v, smul_add, two_smul ℝ, h2pos]; abel
    rw [← h, smul_smul]; norm_num
  have hinf_eq : ∀ u v : E, u ⊓ v = (1 / 2 : ℝ) • ((u + v) - |u - v|) := fun u v ↦ by
    have h : (2 : ℝ) • (u ⊓ v) = (u + v) - |u - v| := by
      rw [inf_eq_sub_posPart_sub u v, smul_sub, two_smul ℝ, h2pos]; abel
    rw [← h, smul_smul]; norm_num
  have hhalf : ∀ {D : Type u} [Preorder D] [Nonempty D] [IsDirectedOrder D] (u : D → E) (d : E),
      (NetConvergence.rough c hr).Converges u d →
        (NetConvergence.rough c hr).Converges (fun p ↦ (1 / 2 : ℝ) • u p) ((1 / 2 : ℝ) • d) :=
    fun {_ _ _ _} u d hu ↦ (NetConvergence.rough c hr).converges_subnet
      (hlin.smul_converges (t := fun _ ↦ (1 / 2 : ℝ)) tendsto_const_nhds hu)
      (isSubnet_diag (fun q ↦ (1 / 2 : ℝ) • u q.2))
  refine ⟨h1, h2, h3, h4, h5, fun x y a b hx hy ↦ ?_, fun x y a b hx hy ↦ ?_⟩
  · have hx' := (NetConvergence.rough_converges_iff hr).mpr hx
    have hy' := (NetConvergence.rough_converges_iff hr).mpr hy
    simp_rw [hinf_eq]
    exact (NetConvergence.rough_converges_iff hr).mp (hhalf _ _ (hlin.sub_converges_same
      (hlin.add_converges hx' hy')
      ((isLatticeConvergence_iff.mp (isLatticeConvergence_rough c hr))
        (hlin.sub_converges hx' hy'))))
  · have hx' := (NetConvergence.rough_converges_iff hr).mpr hx
    have hy' := (NetConvergence.rough_converges_iff hr).mpr hy
    simp_rw [hsup_eq]
    exact (NetConvergence.rough_converges_iff hr).mp (hhalf _ _
      (hlin.isAdditiveConvergence.add_converges_same (hlin.add_converges hx' hy')
        ((isLatticeConvergence_iff.mp (isLatticeConvergence_rough c hr))
          (hlin.sub_converges hx' hy'))))

/-- For any additive full lattice convergence `c` on `E` and any roughness `r : E` (including
`r > 0`), product-net binary meet and join preserve `rc`-convergence with the same roughness `r`. -/
theorem rough_binary_lattice_properties_of_full {c : NetConvergence.{u} E}
    (hadd : IsAdditiveConvergence c) (hfull : IsFullConvergence c) (hlat : IsLatticeConvergence c)
    (r : E) {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B] {x : A → E} {y : B → E} {a b : E}
    (hx : RoughConverges c r x a) (hy : RoughConverges c r y b) :
    RoughConverges c r (fun p : A × B ↦ x p.1 ⊓ y p.2) (a ⊓ b) ∧
      RoughConverges c r (fun p : A × B ↦ x p.1 ⊔ y p.2) (a ⊔ b) := by
  obtain ⟨z, hz, hxz⟩ := roughConverges_iff.mp hx
  obtain ⟨w, hw, hyw⟩ := roughConverges_iff.mp hy
  have hza : c.Converges (fun α : A ↦ |z α|) 0 := by
    simpa using (isLatticeConvergence_iff.mp hlat) hz
  have hwa : c.Converges (fun β : B ↦ |w β|) 0 := by
    simpa using (isLatticeConvergence_iff.mp hlat) hw
  have hsum : c.Converges (fun p : A × B ↦ |z p.1| + |w p.2|) 0 := by
    simpa using hadd.add_converges hza hwa
  have hdom : c.Converges (fun p : A × B ↦ |z p.1| ⊔ |w p.2|) 0 :=
    (isFullConvergence_iff.mp hfull) hsum fun _ ↦ ⟨le_sup_of_le_left (abs_nonneg _),
      sup_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))⟩
  have hbd : ∀ p : A × B, |x p.1 - a| ⊔ |y p.2 - b| ≤ (|z p.1| ⊔ |w p.2|) + r := fun p ↦
    sup_le ((hxz p.1).trans (add_le_add ((le_abs_self _).trans le_sup_left) le_rfl))
      ((hyw p.2).trans (add_le_add ((le_abs_self _).trans le_sup_right) le_rfl))
  exact ⟨roughConverges_iff.mpr ⟨_, hdom, fun p ↦
      (abs_inf_sub_inf_le_sup_abs (x p.1) a (y p.2) b).trans (hbd p)⟩,
    roughConverges_iff.mpr ⟨_, hdom, fun p ↦
      (abs_sup_sub_sup_le_sup_abs (x p.1) a (y p.2) b).trans (hbd p)⟩⟩

/-- In any locally solid topological lattice-ordered group `E` and for any roughness `r : E`
(including `r > 0`), product-net binary meet and join preserve topological `rc`-convergence with
the same roughness `r`. -/
theorem rough_binary_lattice_properties_locallySolid [TopologicalSpace E] [IsTopologicalAddGroup E]
    [hLS : IsLocallySolid E] (r : E) {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B] {x : A → E} {y : B → E} {a b : E}
    (hx : RoughConverges (NetConvergence.ofTopologicalSpace.{u} E) r x a)
    (hy : RoughConverges (NetConvergence.ofTopologicalSpace.{u} E) r y b) :
    RoughConverges (NetConvergence.ofTopologicalSpace.{u} E) r
        (fun p : A × B ↦ x p.1 ⊓ y p.2) (a ⊓ b) ∧
      RoughConverges (NetConvergence.ofTopologicalSpace.{u} E) r
        (fun p : A × B ↦ x p.1 ⊔ y p.2) (a ⊔ b) := by
  let c := NetConvergence.ofTopologicalSpace.{u} E
  have hadd : IsAdditiveConvergence c :=
    ⟨fun hu hv ↦ by
      rw [NetConvergence.ofTopologicalSpace_converges_iff] at hu hv ⊢
      rw [← Filter.prod_atTop_atTop_eq]
      exact (hu.comp Filter.tendsto_fst).add (hv.comp Filter.tendsto_snd),
     fun hu hv ↦ by
      rw [NetConvergence.ofTopologicalSpace_converges_iff] at hu hv ⊢
      rw [← Filter.prod_atTop_atTop_eq]
      exact (hu.comp Filter.tendsto_fst).sub (hv.comp Filter.tendsto_snd)⟩
  have hfull : IsFullConvergence c := isFullConvergence_iff.mpr fun hu huv ↦ by
    rw [NetConvergence.ofTopologicalSpace_converges_iff, Filter.tendsto_def] at hu ⊢
    intro U hU; obtain ⟨V, hV, hVs, hVU⟩ := hLS.exists_isSolid_nhds_zero hU
    filter_upwards [hu V hV] with α hα; refine hVU (hVs hα ?_)
    rw [abs_of_nonneg (huv α).1, abs_of_nonneg ((huv α).1.trans (huv α).2)]; exact (huv α).2
  have hlat : IsLatticeConvergence c := isLatticeConvergence_iff.mpr fun {A' _ _ _ u d} hu ↦ by
    rw [NetConvergence.ofTopologicalSpace_converges_iff] at hu ⊢
    exact (IsLocallySolid.continuous_abs.tendsto d).comp hu
  exact rough_binary_lattice_properties_of_full hadd hfull hlat r hx hy

end OrderedProperties

/-! ### Non-Linearity and Sharpness Counterexamples on `ℝ` and `Fin 2 → ℝ` -/

/-- On `ℝ` with standard convergence, for `0 < x`, `0 < y`, and `r = 2 * max x y`, the alternating
sequences `xn n = (-1)^n x` and `yn n = (-1)^n y` satisfy `xn →^{rc} x` and `yn →^{rc} y`, yet
`xn + yn` fails to `rc`-converge to `x + y`. -/
theorem rough_not_linear_real {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let c := NetConvergence.ofTopologicalSpace.{0} ℝ
    let r := 2 * max x y
    let xn : ℕ → ℝ := fun n ↦ if Even n then x else -x
    let yn : ℕ → ℝ := fun n ↦ if Even n then y else -y
    RoughConverges c r xn x ∧ RoughConverges c r yn y ∧
      ¬ RoughConverges c r (fun n ↦ xn n + yn n) (x + y) := by
  intro c r xn yn
  have hc0 : c.Converges (fun _ : ℕ ↦ (0 : ℝ)) 0 :=
    NetConvergence.ofTopologicalSpace_converges_iff.mpr tendsto_const_nhds
  refine ⟨roughConverges_iff.mpr ⟨fun _ ↦ 0, hc0, fun n ↦ ?_⟩,
    roughConverges_iff.mpr ⟨fun _ ↦ 0, hc0, fun n ↦ ?_⟩, fun hsum ↦ ?_⟩
  · dsimp only [xn, r]; split_ifs
    · simp only [sub_self, abs_zero, zero_add]
      exact mul_nonneg (by norm_num) (hx.le.trans (le_max_left x y))
    · rw [show -x - x = -(2 * x) by ring, abs_neg, abs_of_pos (by positivity), zero_add]
      exact mul_le_mul_of_nonneg_left (le_max_left x y) (by norm_num)
  · dsimp only [yn, r]; split_ifs
    · simp only [sub_self, abs_zero, zero_add]
      exact mul_nonneg (by norm_num) (hy.le.trans (le_max_right x y))
    · rw [show -y - y = -(2 * y) by ring, abs_neg, abs_of_pos (by positivity), zero_add]
      exact mul_le_mul_of_nonneg_left (le_max_right x y) (by norm_num)
  · obtain ⟨z, hz, hbound⟩ := roughConverges_iff.mp hsum
    have hr_lt : r < 2 * (x + y) := by
      dsimp only [r]; rcases le_total x y with hxy | hyx <;>
        [rw [max_eq_right hxy]; rw [max_eq_left hyx]] <;> linarith
    rw [NetConvergence.ofTopologicalSpace_converges_iff, Metric.tendsto_atTop] at hz
    obtain ⟨n₀, hn₀⟩ := hz (2 * (x + y) - r) (sub_pos.mpr hr_lt)
    have hmem := hn₀ (2 * n₀ + 1) (by omega); rw [Real.dist_eq, sub_zero] at hmem
    have hzn : z (2 * n₀ + 1) < 2 * (x + y) - r := (le_abs_self _).trans_lt hmem
    have hbn := hbound (2 * n₀ + 1)
    simp only [xn, yn, Nat.not_even_bit1, ↓reduceIte] at hbn
    rw [show -x + -y - (x + y) = -(2 * (x + y)) by ring, abs_neg,
      abs_of_pos (by positivity)] at hbn
    linarith

private def axisConvergence : NetConvergence.{0} (Fin 2 → ℝ) where
  limits x := {a | Tendsto x atTop (𝓝 a) ∧
    ∃ α₀, (∀ α, α₀ ≤ α → (x α - a) 1 = 0) ∨ (∀ α, α₀ ≤ α → (x α - a) 0 = 0)}
  converges_const _ := ⟨tendsto_const_nhds, Classical.arbitrary _, Or.inl fun _ _ ↦ by simp⟩
  converges_subnet {_ _ _ _ _ _ _ _ _ _ φ _} := by
    rintro ⟨ht, α₀, hax⟩ hφ
    have ht' := NetConvergence.ofTopologicalSpace_converges_iff.mp
      ((NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)).converges_subnet
        (NetConvergence.ofTopologicalSpace_converges_iff.mpr ht) hφ)
    obtain ⟨β₀, hβ₀⟩ := (isSubnet_iff.mp hφ).2 α₀
    refine ⟨ht', β₀, hax.imp (fun h2 β hβ ↦ ?_) (fun h1 β hβ ↦ ?_)⟩
    · rw [(isSubnet_iff.mp hφ).1 β]; exact h2 (φ β) (hβ₀ β hβ)
    · rw [(isSubnet_iff.mp hφ).1 β]; exact h1 (φ β) (hβ₀ β hβ)
  converges_of_tail α₀ := by
    rintro ⟨ht, ξ₀, hax⟩
    have ht' := NetConvergence.ofTopologicalSpace_converges_iff.mp
      ((NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)).converges_of_tail α₀
        (NetConvergence.ofTopologicalSpace_converges_iff.mpr ht))
    exact ⟨ht', ξ₀.1, hax.imp (fun h2 α hα ↦ h2 ⟨α, ξ₀.2.trans hα⟩ hα)
      (fun h1 α hα ↦ h1 ⟨α, ξ₀.2.trans hα⟩ hα)⟩

private lemma isFullConvergence_axisConvergence : IsFullConvergence axisConvergence := by
  rw [isFullConvergence_iff]; intro A _ _ _ u v ⟨hu_tend, α₀, hax⟩ huv
  refine ⟨tendsto_pi_nhds.mpr fun i ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ((tendsto_pi_nhds.mp hu_tend) i)
    (fun α ↦ (huv α).1 i) (fun α ↦ (huv α).2 i), α₀, hax.imp (fun h2 α hα ↦ ?_) (fun h1 α hα ↦ ?_)⟩
  · have h2a : u α 1 = 0 := by simpa using h2 α hα
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
    linarith [show (0 : ℝ) ≤ v α 1 from (huv α).1 1, show v α 1 ≤ u α 1 from (huv α).2 1]
  · have h1a : u α 0 = 0 := by simpa using h1 α hα
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
    linarith [show (0 : ℝ) ≤ v α 0 from (huv α).1 0, show v α 0 ≤ u α 0 from (huv α).2 0]

private lemma isLatticeConvergence_axisConvergence : IsLatticeConvergence axisConvergence := by
  rw [isLatticeConvergence_iff]; intro A _ _ _ u a ⟨hu_tend, α₀, hax⟩
  refine ⟨tendsto_pi_nhds.mpr fun i ↦ ((tendsto_pi_nhds.mp hu_tend) i).abs, α₀,
    hax.imp (fun h2 α hα ↦ ?_) (fun h1 α hα ↦ ?_)⟩
  · have h2a := h2 α hα; simp only [Pi.sub_apply, Pi.abs_apply, sub_eq_zero] at h2a ⊢; rw [h2a]
  · have h1a := h1 α hα; simp only [Pi.sub_apply, Pi.abs_apply, sub_eq_zero] at h1a ⊢; rw [h1a]

private lemma axisRoughConverges_coord (j : Fin 2) (c₀ : ℝ) (hc₀ : 0 ≤ c₀) :
    RoughConverges axisConvergence (fun i ↦ if i = j then 1 else c₀)
      (fun n : ℕ ↦ fun i : Fin 2 ↦ if i = j then 1 + 1 / ((n : ℝ) + 1) else c₀) 0 := by
  refine roughConverges_iff.mpr ⟨fun n i ↦ if i = j then 1 / ((n : ℝ) + 1) else 0,
    ⟨tendsto_pi_nhds.mpr fun i ↦ ?_, 0, ?_⟩, fun n i ↦ ?_⟩
  · by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    · simp only [hij, ↓reduceIte]; exact tendsto_const_nhds
  · fin_cases j
    · exact Or.inl fun _ _ ↦ by simp
    · exact Or.inr fun _ _ ↦ by simp
  · by_cases hi : i = j
    · simp only [Pi.abs_apply, Pi.add_apply, sub_zero, hi, ↓reduceIte]
      rw [abs_of_pos (by positivity), add_comm]
    · simp only [Pi.abs_apply, Pi.add_apply, sub_zero, hi, ↓reduceIte, zero_add, abs_of_nonneg hc₀]
      exact le_rfl

/-- Fullness and the lattice property of `c` alone (without additivity or linearity) do not imply
pairwise selection stability for `rc`-convergence on `Fin 2 → ℝ`, even for strictly positive `r`. -/
theorem rough_of_mem_pair_fails_without_linearity :
    ∃ (c : NetConvergence.{0} (Fin 2 → ℝ)) (r : Fin 2 → ℝ) (xn yn zn : ℕ → Fin 2 → ℝ),
      0 < r ∧ IsFullConvergence c ∧ IsLatticeConvergence c ∧
        (∀ n, zn n = xn n ∨ zn n = yn n) ∧
        RoughConverges c r xn 0 ∧ RoughConverges c r yn 0 ∧ ¬ RoughConverges c r zn 0 := by
  let r : Fin 2 → ℝ := fun _ ↦ 1
  let xn : ℕ → Fin 2 → ℝ := fun n i ↦ if i = 0 then 1 + 1 / ((n : ℝ) + 1) else 1
  let yn : ℕ → Fin 2 → ℝ := fun n i ↦ if i = 1 then 1 + 1 / ((n : ℝ) + 1) else 1
  let zn : ℕ → Fin 2 → ℝ := fun n ↦ if Even n then xn n else yn n
  refine ⟨axisConvergence, r, xn, yn, zn, Pi.lt_def.mpr ⟨fun _ ↦ zero_le_one, 0, zero_lt_one⟩,
    isFullConvergence_axisConvergence, isLatticeConvergence_axisConvergence,
    fun n ↦ by dsimp only [zn]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl],
    by simpa [r, xn] using axisRoughConverges_coord 0 1 zero_le_one,
    by simpa [r, yn] using axisRoughConverges_coord 1 1 zero_le_one, fun hzn ↦ ?_⟩
  obtain ⟨w, ⟨_, n₀, hax⟩, hzw⟩ := roughConverges_iff.mp hzn
  rcases hax with h2 | h1
  · have hw2 : w (2 * n₀ + 1) 1 = 0 := by simpa using h2 (2 * n₀ + 1) (by omega)
    have hb := hzw (2 * n₀ + 1) 1
    simp only [Pi.abs_apply, Pi.add_apply, zn, xn, yn, r, Nat.not_even_bit1, ↓reduceIte,
      Fin.isValue, sub_zero, hw2, zero_add] at hb
    have hpos : (0 : ℝ) < 1 / (((2 * n₀ + 1 : ℕ) : ℝ) + 1) := by positivity
    rw [abs_of_pos (by linarith)] at hb; linarith
  · have hw1 : w (2 * n₀) 0 = 0 := by simpa using h1 (2 * n₀) (by omega)
    have hb := hzw (2 * n₀) 0
    simp only [Pi.abs_apply, Pi.add_apply, zn, xn, yn, r, even_two_mul, ↓reduceIte,
      Fin.isValue, sub_zero, hw1, zero_add] at hb
    have hpos : (0 : ℝ) < 1 / (((2 * n₀ : ℕ) : ℝ) + 1) := by positivity
    rw [abs_of_pos (by linarith)] at hb; linarith

/-- Without additivity of `c`, `IsFullConvergence c` and `IsLatticeConvergence c` do not guarantee
`x_α →^{rc} a` and `y_β →^{tc} b` imply `(x_α ⊔ y_β) →^{(r + t)c} a ⊔ b`, even for nonzero
nonnegative roughness vectors `r, t` on `Fin 2 → ℝ`. -/
theorem rough_sup_converges_fails_without_additivity :
    ∃ (c : NetConvergence.{0} (Fin 2 → ℝ)) (r t : Fin 2 → ℝ) (x y : ℕ → Fin 2 → ℝ),
      0 < r ∧ 0 < t ∧ IsFullConvergence c ∧ IsLatticeConvergence c ∧
        RoughConverges c r x 0 ∧ RoughConverges c t y 0 ∧
        ¬ RoughConverges c (r + t) (fun p : ℕ × ℕ ↦ x p.1 ⊔ y p.2) (0 ⊔ 0) := by
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let t : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  let x : ℕ → Fin 2 → ℝ := fun n i ↦ if i = 0 then 1 + 1 / ((n : ℝ) + 1) else 0
  let y : ℕ → Fin 2 → ℝ := fun m i ↦ if i = 1 then 1 + 1 / ((m : ℝ) + 1) else 0
  refine ⟨axisConvergence, r, t, x, y,
    Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> simp [r], 0, by simp [r]⟩,
    Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> simp [t], 1, by simp [t]⟩,
    isFullConvergence_axisConvergence, isLatticeConvergence_axisConvergence,
    axisRoughConverges_coord 0 0 le_rfl, axisRoughConverges_coord 1 0 le_rfl, fun hsup ↦ ?_⟩
  obtain ⟨q, ⟨_, p₀, hax⟩, hqp⟩ := roughConverges_iff.mp hsup
  rcases hax with h2 | h1
  · have hq1 : q p₀ 1 = 0 := by simpa using h2 p₀ le_rfl
    have hb := hqp p₀ 1
    simp only [sup_idem, Pi.abs_apply, Pi.add_apply, Pi.sup_apply, x, y, r, t, Fin.isValue,
      one_ne_zero, ↓reduceIte, sub_zero, zero_add, hq1] at hb
    have hpos : (0 : ℝ) < 1 / ((p₀.2 : ℝ) + 1) := by positivity
    rw [max_eq_right (by linarith), abs_of_pos (by linarith)] at hb; linarith
  · have hq0 : q p₀ 0 = 0 := by simpa using h1 p₀ le_rfl
    have hb := hqp p₀ 0
    simp only [sup_idem, Pi.abs_apply, Pi.add_apply, Pi.sup_apply, x, y, r, t, Fin.isValue,
      zero_ne_one, ↓reduceIte, sub_zero, add_zero, hq0] at hb
    have hpos : (0 : ℝ) < 1 / ((p₀.1 : ℝ) + 1) := by positivity
    rw [max_eq_left (by linarith), abs_of_pos (by linarith)] at hb; linarith

private def zeroTopDiscreteConvergence : NetConvergence.{0} ℝ where
  limits u := {b | (b = 0 ∧ Tendsto u atTop (𝓝 0)) ∨ (b ≠ 0 ∧ ∃ α₀, ∀ α, α₀ ≤ α → u α = b)}
  converges_const b := if hb : b = 0 then Or.inl ⟨hb, hb ▸ tendsto_const_nhds⟩
    else Or.inr ⟨hb, Classical.arbitrary _, fun _ _ ↦ rfl⟩
  converges_subnet {_ _ _ _ _ _ _ _ _ _ φ _} hx hφ := hx.imp
    (fun ⟨hb, ht⟩ ↦ ⟨hb, NetConvergence.ofTopologicalSpace_converges_iff.mp
      ((NetConvergence.ofTopologicalSpace.{0} ℝ).converges_subnet
        (NetConvergence.ofTopologicalSpace_converges_iff.mpr ht) hφ)⟩)
    (fun ⟨hb, α₀, hα₀⟩ ↦ let ⟨β₀, hβ₀⟩ := (isSubnet_iff.mp hφ).2 α₀
      ⟨hb, β₀, fun β hβ ↦ ((isSubnet_iff.mp hφ).1 β).trans (hα₀ (φ β) (hβ₀ β hβ))⟩)
  converges_of_tail α₀ htail := htail.imp
    (fun ⟨hb, ht⟩ ↦ ⟨hb, NetConvergence.ofTopologicalSpace_converges_iff.mp
      ((NetConvergence.ofTopologicalSpace.{0} ℝ).converges_of_tail α₀
        (NetConvergence.ofTopologicalSpace_converges_iff.mpr ht))⟩)
    (fun ⟨hb, ξ₀, hξ₀⟩ ↦ ⟨hb, ξ₀.1, fun α hα ↦ hξ₀ ⟨α, ξ₀.2.trans hα⟩ hα⟩)

/-- Without additivity of `c`, `IsFullConvergence c` and `IsLatticeConvergence c` do not imply
`x_α →^c a + r` when `x_α →^{rc} a` and `a + r ≤ x_α` on `ℝ`. -/
theorem converges_add_of_rough_of_ge_fails_without_additivity :
    ∃ (c : NetConvergence.{0} ℝ) (x : ℕ → ℝ),
      IsFullConvergence c ∧ IsLatticeConvergence c ∧
        (∀ n : ℕ, (0 : ℝ) + 1 ≤ x n) ∧ RoughConverges c 1 x 0 ∧
        ¬ c.Converges x ((0 : ℝ) + 1) := by
  let x : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  refine ⟨zeroTopDiscreteConvergence, x, isFullConvergence_iff.mpr fun hu huv ↦ ?_,
    isLatticeConvergence_iff.mpr fun hu ↦ ?_,
    fun n ↦ by dsimp only [x]; linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity],
    roughConverges_iff.mpr ⟨fun n ↦ 1 / ((n : ℝ) + 1),
      Or.inl ⟨rfl, tendsto_one_div_add_atTop_nhds_zero_nat⟩,
      fun n ↦ by dsimp only [x]; rw [sub_zero, abs_of_pos (by positivity), add_comm]⟩, ?_⟩
  · exact hu.elim (fun ⟨_, ht⟩ ↦ Or.inl ⟨rfl, tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ht (fun α ↦ (huv α).1) (fun α ↦ (huv α).2)⟩) fun ⟨h0, _⟩ ↦ (h0 rfl).elim
  · rcases hu with ⟨rfl, ht⟩ | ⟨hb, α₀, hα₀⟩
    · exact Or.inl ⟨abs_zero, by simpa using ht.abs⟩
    · exact Or.inr ⟨abs_ne_zero.mpr hb, α₀, fun α hα ↦ congrArg abs (hα₀ α hα)⟩
  · rintro (⟨h10, _⟩ | ⟨_, n₀, hn₀⟩)
    · norm_num at h10
    · have heq := hn₀ n₀ le_rfl; dsimp only [x] at heq
      linarith [show (0 : ℝ) < 1 / ((n₀ : ℝ) + 1) by positivity]

/-- A topological ordered space `(E, τ)` is *locally full* at `0` if every neighborhood of `0`
contains a neighborhood `V` of `0` that is order-full (`x, y ∈ V` and `x ≤ z ≤ y` imply `z ∈ V`). -/
def IsLocallyFull (E : Type w) [Zero E] [LE E] [TopologicalSpace E] : Prop :=
  ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) →
    ∃ V ∈ 𝓝 (0 : E), (∀ x ∈ V, ∀ y ∈ V, ∀ z : E, x ≤ z → z ≤ y → z ∈ V) ∧ V ⊆ U

lemma isLocallyFull_def (E : Type w) [Zero E] [LE E] [TopologicalSpace E] :
    IsLocallyFull E = ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) →
      ∃ V ∈ 𝓝 (0 : E), (∀ x ∈ V, ∀ y ∈ V, ∀ z : E, x ≤ z → z ≤ y → z ∈ V) ∧ V ⊆ U :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma isLocallyFull_iff {E : Type w} [Zero E] [LE E] [TopologicalSpace E] :
    IsLocallyFull E ↔ ∀ ⦃U : Set E⦄, U ∈ 𝓝 (0 : E) →
      ∃ V ∈ 𝓝 (0 : E), (∀ x ∈ V, ∀ y ∈ V, ∀ z : E, x ≤ z → z ≤ y → z ∈ V) ∧ V ⊆ U :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- On the Riesz space `ℝ × ℝ`, the locally full linear topology induced by `(q₁, q₂) ↦ q₁ + q₂`
satisfies `IsLinearConvergence` and `IsFullConvergence`, yet for `r = (1, 1) > 0` neither product
join nor product meet preserves topological `rc`-convergence with roughness `r`. -/
theorem rough_binary_lattice_properties_fails_locallyFull :
    let τ : TopologicalSpace (ℝ × ℝ) :=
      TopologicalSpace.induced (fun q : ℝ × ℝ ↦ q.1 + q.2) inferInstance
    let c : NetConvergence.{0} (ℝ × ℝ) := @NetConvergence.ofTopologicalSpace.{0} (ℝ × ℝ) τ
    let r : ℝ × ℝ := (1, 1)
    @IsTopologicalAddGroup (ℝ × ℝ) τ _ ∧ @ContinuousSMul ℝ (ℝ × ℝ) _ _ τ ∧
      @IsLocallyFull (ℝ × ℝ) _ _ τ ∧ IsLinearConvergence c ∧ IsFullConvergence c ∧ 0 < r ∧
      (∃ x y : ℕ → ℝ × ℝ, RoughConverges c r x 0 ∧ RoughConverges c r y 0 ∧
        ¬ RoughConverges c r (fun p : ℕ × ℕ ↦ x p.1 ⊔ y p.2) (0 ⊔ 0)) ∧
      (∃ x y : ℕ → ℝ × ℝ, RoughConverges c r x 0 ∧ RoughConverges c r y 0 ∧
        ¬ RoughConverges c r (fun p : ℕ × ℕ ↦ x p.1 ⊓ y p.2) (0 ⊓ 0)) := by
  let f : ℝ × ℝ → ℝ := fun q ↦ q.1 + q.2
  let τ : TopologicalSpace (ℝ × ℝ) := TopologicalSpace.induced f inferInstance
  let c : NetConvergence.{0} (ℝ × ℝ) := @NetConvergence.ofTopologicalSpace.{0} (ℝ × ℝ) τ
  have hind : @Topology.IsInducing (ℝ × ℝ) ℝ τ _ f := ⟨rfl⟩
  have haddG : @IsTopologicalAddGroup (ℝ × ℝ) τ _ := by
    let _ : TopologicalSpace (ℝ × ℝ) := τ
    have : ContinuousAdd (ℝ × ℝ) := ⟨hind.continuous_iff.mpr <| by
      have : f ∘ (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1 + p.2) = fun p ↦ f p.1 + f p.2 := by
        ext p; simp [f]; ring
      rw [this]
      exact (hind.continuous.comp continuous_fst).add (hind.continuous.comp continuous_snd)⟩
    have : ContinuousNeg (ℝ × ℝ) := ⟨hind.continuous_iff.mpr <| by
      have : f ∘ Neg.neg = Neg.neg ∘ f := by ext q; simp [f]; ring
      rw [this]; exact continuous_neg.comp hind.continuous⟩
    exact {}
  have hsmulG : @ContinuousSMul ℝ (ℝ × ℝ) _ _ τ := by
    let _ : TopologicalSpace (ℝ × ℝ) := τ
    refine ⟨hind.continuous_iff.mpr ?_⟩
    have : f ∘ (fun p : ℝ × (ℝ × ℝ) ↦ p.1 • p.2) = fun p ↦ p.1 * f p.2 := by
      ext p; simp [f, mul_add]
    rw [this]; exact continuous_fst.mul (hind.continuous.comp continuous_snd)
  have hLF : @IsLocallyFull (ℝ × ℝ) _ _ τ := by
    let _ : TopologicalSpace (ℝ × ℝ) := τ
    rw [isLocallyFull_iff]; intro U hU
    rw [nhds_induced, Filter.mem_comap] at hU
    obtain ⟨W, hW, hWU⟩ := hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (show W ∈ 𝓝 (0 : ℝ) by simpa [f] using hW)
    refine ⟨f ⁻¹' Metric.ball 0 ε, ?_, ?_, fun q hq ↦ hWU (hball hq)⟩
    · rw [nhds_induced]
      exact Filter.preimage_mem_comap (by simpa [f] using Metric.ball_mem_nhds 0 hε)
    · intro x hx y hy z hxz hzy
      simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, f] at hx hy ⊢
      exact ⟨by linarith [hxz.1, hxz.2], by linarith [hzy.1, hzy.2]⟩
  have hlin : IsLinearConvergence c := by
    let _ : TopologicalSpace (ℝ × ℝ) := τ
    refine ⟨fun {A B _ _ _ _ _ _ u v a b} hu hv ↦ ?_, fun {Γ A _ _ _ _ _ _ t u t₀ a} ht hu ↦ ?_⟩
    · rw [@NetConvergence.ofTopologicalSpace_converges_iff (ℝ × ℝ) τ, hind.tendsto_nhds_iff]
        at hu hv ⊢
      rw [← Filter.prod_atTop_atTop_eq]
      have hsum := (hu.comp Filter.tendsto_fst).add (hv.comp Filter.tendsto_snd)
      simpa only [Function.comp_def, f, Prod.fst_add, Prod.snd_add, add_add_add_comm] using hsum
    · rw [@NetConvergence.ofTopologicalSpace_converges_iff (ℝ × ℝ) τ, hind.tendsto_nhds_iff]
        at hu ⊢
      rw [← Filter.prod_atTop_atTop_eq]
      have hmul := (ht.comp Filter.tendsto_fst).mul (hu.comp Filter.tendsto_snd)
      simpa only [Function.comp_def, f, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add]
        using hmul
  have hfull : IsFullConvergence c := by
    let _ : TopologicalSpace (ℝ × ℝ) := τ
    rw [isFullConvergence_iff]; intro A _ _ _ u v hu huv
    rw [@NetConvergence.ofTopologicalSpace_converges_iff (ℝ × ℝ) τ, hind.tendsto_nhds_iff] at hu ⊢
    have hu' : Tendsto (fun α : A ↦ (u α).1 + (u α).2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, f, Prod.fst_zero, Prod.snd_zero, add_zero] using hu
    simpa only [Function.comp_def, f, Prod.fst_zero, Prod.snd_zero, add_zero] using
      squeeze_zero (fun α ↦ add_nonneg (huv α).1.1 (huv α).1.2)
        (fun α ↦ add_le_add (huv α).2.1 (huv α).2.2) hu'
  have habs_prod : ∀ q : ℝ × ℝ, |q| = (|q.1|, |q.2|) := fun _ ↦ rfl
  have hrc1 : ∀ s : ℝ, s = 2 ∨ s = -2 →
      RoughConverges c (1, 1) (fun _ : ℕ ↦ (s, (0 : ℝ))) 0 ∧
        RoughConverges c (1, 1) (fun _ : ℕ ↦ ((0 : ℝ), s)) 0 := by
    let _ : TopologicalSpace (ℝ × ℝ) := τ
    intro s hs
    have habs : |s| = 2 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨roughConverges_iff.mpr ⟨fun _ ↦ (1, -1), ?_, fun _ ↦ ?_⟩,
      roughConverges_iff.mpr ⟨fun _ ↦ (-1, 1), ?_, fun _ ↦ ?_⟩⟩
    · rw [@NetConvergence.ofTopologicalSpace_converges_iff (ℝ × ℝ) τ, hind.tendsto_nhds_iff]
      have hfn : f ∘ (fun _ : ℕ ↦ ((1 : ℝ), (-1 : ℝ))) = fun _ ↦ f 0 := by ext; simp [f]
      rw [hfn]; exact tendsto_const_nhds
    · rw [sub_zero, habs_prod]; change (|s|, |(0 : ℝ)|) ≤ ((1 : ℝ) + 1, (-1 : ℝ) + 1)
      rw [habs, abs_zero]; exact ⟨by norm_num, by norm_num⟩
    · rw [@NetConvergence.ofTopologicalSpace_converges_iff (ℝ × ℝ) τ, hind.tendsto_nhds_iff]
      have hfn : f ∘ (fun _ : ℕ ↦ ((-1 : ℝ), (1 : ℝ))) = fun _ ↦ f 0 := by ext; simp [f]
      rw [hfn]; exact tendsto_const_nhds
    · rw [sub_zero, habs_prod]; change (|(0 : ℝ)|, |s|) ≤ ((-1 : ℝ) + 1, (1 : ℝ) + 1)
      rw [habs, abs_zero]; exact ⟨by norm_num, by norm_num⟩
  have hnot22 : ∀ q : ℝ × ℝ, (q = (2, 2) ∨ q = (-2, -2)) →
      ¬ RoughConverges c (1, 1) (fun _ : ℕ × ℕ ↦ q) 0 := by
    let _ : TopologicalSpace (ℝ × ℝ) := τ
    rintro q hq hrc
    obtain ⟨w, hw, hqw⟩ := roughConverges_iff.mp hrc
    rw [@NetConvergence.ofTopologicalSpace_converges_iff (ℝ × ℝ) τ, hind.tendsto_nhds_iff,
      Metric.tendsto_nhds] at hw
    obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.mp (hw 1 zero_lt_one)
    have hbd := hqw p₀
    have hqabs : |q - 0| = ((2 : ℝ), (2 : ℝ)) := by
      rw [sub_zero, habs_prod]
      rcases hq with rfl | rfl <;> norm_num
    rw [hqabs] at hbd
    have hw1 : 1 ≤ (w p₀).1 := by have h1 : (2 : ℝ) ≤ (w p₀).1 + 1 := hbd.1; linarith
    have hw2 : 1 ≤ (w p₀).2 := by have h2 : (2 : ℝ) ≤ (w p₀).2 + 1 := hbd.2; linarith
    have hd := hp₀ p₀ le_rfl
    have hf0 : f 0 = 0 := by simp [f]
    rw [Function.comp_apply, hf0, Real.dist_eq, sub_zero] at hd
    dsimp only [f] at hd
    linarith [le_abs_self ((w p₀).1 + (w p₀).2)]
  refine ⟨haddG, hsmulG, hLF, hlin, hfull,
    Prod.lt_iff.mpr (Or.inl ⟨zero_lt_one, zero_le_one⟩), ?_, ?_⟩
  · refine ⟨fun _ ↦ (2, 0), fun _ ↦ (0, 2), (hrc1 2 (Or.inl rfl)).1, (hrc1 2 (Or.inl rfl)).2, ?_⟩
    have hsup : (fun _ : ℕ × ℕ ↦ ((2 : ℝ), (0 : ℝ)) ⊔ ((0 : ℝ), (2 : ℝ))) = fun _ ↦ (2, 2) := by
      ext p <;> simp
    rw [sup_idem, hsup]; exact hnot22 (2, 2) (Or.inl rfl)
  · refine ⟨fun _ ↦ (-2, 0), fun _ ↦ (0, -2),
      (hrc1 (-2) (Or.inr rfl)).1, (hrc1 (-2) (Or.inr rfl)).2, ?_⟩
    have hinf : (fun _ : ℕ × ℕ ↦ ((-2 : ℝ), (0 : ℝ)) ⊓ ((0 : ℝ), (-2 : ℝ))) =
        fun _ ↦ (-2, -2) := by ext p <;> simp
    rw [inf_idem, hinf]; exact hnot22 (-2, -2) (Or.inr rfl)

end Papers.arxiv_2508_11320
