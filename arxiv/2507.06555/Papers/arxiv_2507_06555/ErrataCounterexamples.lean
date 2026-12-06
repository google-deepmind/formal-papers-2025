module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoharu Kawana, "Landau theory for lattice
   higher gauge theory and Kramers-Wannier duality", arXiv:2507.06555 (v1),
   https://arxiv.org/abs/2507.06555. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2507_06555.ContinuumLandau
public import Papers.arxiv_2507_06555.DualityWeb
public import Papers.arxiv_2507_06555.GaugeTheory
public import Papers.arxiv_2507_06555.HubbardStratonovich
public import Papers.arxiv_2507_06555.LatticeComplex
public import Papers.arxiv_2507_06555.PhasesAndDefects
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
import TauCeti.Geometry.Sphere.Connected

/-!
# Errata Counterexamples and Non-Vacuity Witnesses

Explicit standard-Lean-axiom counterexamples and non-vacuity witnesses on genuine carriers for
statement discrepancies identified in `arXiv_ver1.tex`
(`arXiv:2507.06555v1`), complementing the sharp repairs proved in `HubbardStratonovich.lean`
and `PhasesAndDefects.lean`:

## Main declarations

- `surfaceOperator_not_unweighted_selfAdjoint`: explicit `(D = 2, L = 3, p = 1)` counterexample
  to unweighted $\ell^2(\Gamma_p)$ self-adjointness of $\hat{H}$ (Section 3.1, Eq. (25), lines
  636–649), showing `surfaceOperatorMatrix 2 3 1 C₁ C₂ = 1 / 8 ≠ 1 / 12 = ... C₂ C₁`.
- `disconnected_sharesLink_asymmetric`: explicit `(D = 2, L = 4, p = 1)` disconnected-surface
  counterexample showing `SharesLink C₁ P` and `C₂ = C₁ + P.toChain ∈ Γ₁` can hold while
  `¬ SharesLink C₂ P.rev`.
- `isNonBranching_figureEight_false`: explicit `(D = 2, L = 4, p = 1)` example of two plaquettes
  meeting at a vertex, illustrating the Figure 2 (`lattice.pdf`) self-avoiding vs.
  self-intersecting distinction.
- `two_cubes_vertex_touching_not_selfAvoiding`: explicit `(D = 3, L = 4, p = 2)` counterexample
  showing two vertex-touching cubes satisfy codimension-1 degree `≤ 2` everywhere yet fail
  lower-dimensional `q = 0` link connectivity (`¬ IsNonBranching C`, `¬ IsSelfAvoidingSurface C`).
- `discreteAreaDeriv_perm_nonlinear_counterexample` and
  `transversePlaquettePair_nonlinear_counterexample`: finite-`a = 1` counterexamples showing
  exact permutation antisymmetry and opposite-side cancellation require additivity (`a → 0`
  asymptotically for nonlinear functionals).
- `wilsonConeFactorPaperSign_gaugeTransform` and `wilsonConeFactor_paper_sign_witness`: proof
  and explicit smooth-chain witness on `ℝ` showing the paper's `exp(+I * ∫_M A)` sign in
  Section 5.2 fails gauge invariance with factor `exp(2 * I * ∫_{∂M} Λ)`.
- `bf_kinetic_paper_sign_negative` and `bf_kinetic_paper_sign_negative_sphere`: proof that the
  paper's `(-1)^(D - p)` kinetic sign in Section 4.2, compiled Eq. (94) (`arXiv_ver1.tex:1384-1387`)
  is strictly negative whenever `Odd (D - p)` and `dB ≠ 0`, together with a concrete `S^2` witness.
- `znDefectODE_paper_scaling_counterexample` and `znDefectODE_paper_scaling_no_factor`: proof
  that the Section 4.3 `N^{1/p} y → y` scaling claim (line 1731) fails at `p = 1, N = 2`.
- `monopoleGas_paper_factor_two_witness`: explicit finite-measure witness for the factor-`2`
  mismatch in Section 4.4, compiled Eq. (135) (`arXiv_ver1.tex:1843-1846`).
- `coulombPairKernel_eq`: exact 3D Coulomb pair prefactor `β / (4πr)` vs Appendix C compiled
  Eq. (205)'s `πβ / (4r)` (`arXiv_ver1.tex:2593-2605`).
-/

public section
noncomputable section

namespace Papers.arxiv_2507_06555

open Bundle Finset MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Matrix Topology

section Eq25Counterexample

private def plaqCell2 (L : ℕ) (x₀ x₁ : ZMod L) : HypercubicCell 2 L 2 :=
  ⟨![x₀, x₁], Finset.univ, by decide⟩

private def link2 (L : ℕ) (x₀ x₁ : ZMod L) (d : Fin 2) : HypercubicCell 2 L 1 :=
  ⟨![x₀, x₁], {d}, Finset.card_singleton d⟩

private lemma dirRank_univ_zero : dirRank (Finset.univ : Finset (Fin 2)) 0 = 0 := by
  rw [dirRank_def]; decide

private lemma dirRank_univ_one : dirRank (Finset.univ : Finset (Fin 2)) 1 = 1 := by
  rw [dirRank_def]; decide

private lemma dirRank_singleton_eq_zero (μ : Fin 2) :
    dirRank ({μ} : Finset (Fin 2)) μ = 0 := by
  fin_cases μ <;> (rw [dirRank_def]; decide)

private lemma vec2_add_unitVec_zero {L : ℕ} (a b : ZMod L) :
    ![a, b] + unitVec 2 L 0 = ![a + 1, b] := by
  ext i; fin_cases i
  · change a + unitVec 2 L 0 0 = a + 1; rw [unitVec_self]
  · change b + unitVec 2 L 0 1 = b; rw [unitVec_ne 2 L (by decide), add_zero]

private lemma vec2_add_unitVec_one {L : ℕ} (a b : ZMod L) :
    ![a, b] + unitVec 2 L 1 = ![a, b + 1] := by
  ext i; fin_cases i
  · change a + unitVec 2 L 1 0 = a; rw [unitVec_ne 2 L (by decide), add_zero]
  · change b + unitVec 2 L 1 1 = b + 1; rw [unitVec_self]

private lemma plaquette_2_eval {L : ℕ} [NeZero L] (a b c d : ZMod L) (μ : Fin 2) :
    plaquette (plaqCell2 L a b) (link2 L c d μ) =
      if μ = 0 then
        (if c = a ∧ d = b then -1 else 0) + (if c = a ∧ d = b + 1 then 1 else 0)
      else
        (if c = a ∧ d = b then 1 else 0) - (if c = a + 1 ∧ d = b then 1 else 0) := by
  rw [plaquette_apply, inc_def]
  change ∑ ν ∈ Finset.univ, _ = _
  rw [Fin.sum_univ_two]
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hpos0 : (link2 L c d μ).pos = ![a, b] ↔ c = a ∧ d = b := by
    rw [funext_iff, Fin.forall_fin_two]; rfl
  have hpos1 : (link2 L c d μ).pos = ![a, b] + unitVec 2 L 0 ↔
      c = a + 1 ∧ d = b := by
    change ![c, d] = ![a, b] + unitVec 2 L 0 ↔ _
    rw [vec2_add_unitVec_zero, funext_iff, Fin.forall_fin_two]; rfl
  have hpos2 : (link2 L c d μ).pos = ![a, b] + unitVec 2 L 1 ↔
      c = a ∧ d = b + 1 := by
    change ![c, d] = ![a, b] + unitVec 2 L 1 ↔ _
    rw [vec2_add_unitVec_one, funext_iff, Fin.forall_fin_two]; rfl
  have hμ_cases : μ = 0 ∨ μ = 1 := by fin_cases μ <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hμ_cases with rfl | rfl
  · have hd0 : (link2 L c d 0).dirs ≠ ({1} : Finset (Fin 2)) := by dsimp only [link2]; decide
    have hd1 : (link2 L c d 0).dirs = ({0} : Finset (Fin 2)) := rfl
    dsimp only [plaqCell2]
    simp only [he0, he1, eq_false hd0, eq_true hd1, dirRank_univ_one, hpos0, hpos2,
      ↓reduceIte, zero_add, pow_one]
    split_ifs <;> ring
  · have hd0 : (link2 L c d 1).dirs = ({1} : Finset (Fin 2)) := rfl
    have hd1 : (link2 L c d 1).dirs ≠ ({0} : Finset (Fin 2)) := by dsimp only [link2]; decide
    dsimp only [plaqCell2]
    simp only [he0, he1, eq_true hd0, eq_false hd1, dirRank_univ_zero, hpos0, hpos1,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, add_zero, pow_zero, one_mul]

private lemma link2_eta {L : ℕ} (c : HypercubicCell 2 L 1) :
    c = link2 L (c.pos 0) (c.pos 1) (if (0 : Fin 2) ∈ c.dirs then 0 else 1) := by
  have hpos : ![c.pos 0, c.pos 1] = c.pos := by ext i; fin_cases i <;> rfl
  have hdirs : ({if (0 : Fin 2) ∈ c.dirs then (0 : Fin 2) else 1} : Finset (Fin 2)) = c.dirs := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp c.card_eq
    rw [ha]; fin_cases a <;> decide
  exact HypercubicCell.ext hpos.symm hdirs.symm

private lemma link2_pos0 {L : ℕ} (x y : ZMod L) (μ : Fin 2) :
    (link2 L x y μ).pos 0 = x := rfl

private lemma link2_pos1 {L : ℕ} (x y : ZMod L) (μ : Fin 2) :
    (link2 L x y μ).pos 1 = y := rfl

private lemma link2_dir_flag {L : ℕ} (x y : ZMod L) (μ : Fin 2) :
    (if (0 : Fin 2) ∈ (link2 L x y μ).dirs then (0 : Fin 2) else 1) = μ := by
  fin_cases μ
  · change (if (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) then (0 : Fin 2) else 1) = 0; decide
  · change (if (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) then (0 : Fin 2) else 1) = 1; decide

private def cell2Equiv (L : ℕ) : HypercubicCell 2 L 1 ≃ ZMod L × ZMod L × Fin 2 where
  toFun c := (c.pos 0, c.pos 1, if (0 : Fin 2) ∈ c.dirs then 0 else 1)
  invFun t := link2 L t.1 t.2.1 t.2.2
  left_inv c := (link2_eta c).symm
  right_inv t := by rcases t with ⟨x, y, μ⟩; simp [link2_pos0, link2_pos1, link2_dir_flag]

private lemma plaqCell2_eta {L : ℕ} (c : HypercubicCell 2 L 2) :
    c = plaqCell2 L (c.pos 0) (c.pos 1) := by
  have hpos : ![c.pos 0, c.pos 1] = c.pos := by ext i; fin_cases i <;> rfl
  have hdirs : Finset.univ = c.dirs :=
    (Finset.eq_univ_of_card c.dirs (by rw [c.card_eq, Fintype.card_fin])).symm
  exact HypercubicCell.ext hpos.symm hdirs.symm

private def plaqModel2 (L : ℕ) (a b x y : ZMod L) (μ : Fin 2) : ℤ :=
  if μ = 0 then
    (if x = a ∧ y = b then -1 else 0) + (if x = a ∧ y = b + 1 then 1 else 0)
  else
    (if x = a ∧ y = b then 1 else 0) - (if x = a + 1 ∧ y = b then 1 else 0)

private lemma plaquette_2_eq_model {L : ℕ} [NeZero L] (a b x y : ZMod L) (μ : Fin 2) :
    plaquette (plaqCell2 L a b) (link2 L x y μ) = plaqModel2 L a b x y μ :=
  plaquette_2_eval a b x y μ

private lemma plaquette_2_eq_neg_plaquette_false {L : ℕ} (hL : 3 ≤ L) [NeZero L]
    (a b a' b' : ZMod L) : plaquette (plaqCell2 L a b) ≠ -plaquette (plaqCell2 L a' b') := by
  intro h
  have h1 := congrFun h (link2 L a b 0)
  rw [Pi.neg_apply, plaquette_2_eval, plaquette_2_eval] at h1
  have hb : ∀ z : ZMod L, z ≠ z + 1 := fun z heq ↦ by
    have h10 : (1 : ZMod L) = 0 := by linear_combination -heq
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero h10
  simp only [↓reduceIte, true_and, hb b, and_false] at h1
  by_cases h11 : a = a' ∧ b = b'
  · rcases h11 with ⟨rfl, rfl⟩
    simp [hb b] at h1
  · by_cases h12 : a = a' ∧ b = b' + 1
    · rcases h12 with ⟨rfl, rfl⟩
      have h2 := congrFun h (link2 L a (b' + 2) 0)
      rw [Pi.neg_apply, plaquette_2_eval, plaquette_2_eval] at h2
      have h20 : (2 : ZMod L) ≠ 0 := fun hz ↦ by
        have hz' : ((2 : ℕ) : ZMod L) = 0 := by simpa using hz
        have hval := congrArg ZMod.val hz'
        rw [ZMod.val_natCast_of_lt (by omega : 2 < L), ZMod.val_zero] at hval
        omega
      have h10 : (1 : ZMod L) ≠ 0 := by
        have : Fact (1 < L) := ⟨by omega⟩; exact one_ne_zero
      have hn3 : b' + 1 + 1 ≠ b' := fun heq ↦ h20 (by linear_combination heq)
      have heq3 : b' + 2 = b' + 1 + 1 := by ring
      rw [heq3] at h2
      norm_num at h2
      simp only [h10, hn3, ↓reduceIte] at h2
      norm_num at h2
    · simp [h11, h12] at h1

private lemma plaquette_2_inj {L : ℕ} (hL : 3 ≤ L) [NeZero L] (a b a' b' : ZMod L)
    (h : plaquette (plaqCell2 L a b) = plaquette (plaqCell2 L a' b')) :
    a = a' ∧ b = b' := by
  have h1 := congrFun h (link2 L a b 0)
  rw [plaquette_2_eval, plaquette_2_eval] at h1
  have hb : ∀ z : ZMod L, z ≠ z + 1 := fun z heq ↦ by
    have h10 : (1 : ZMod L) = 0 := by linear_combination -heq
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero h10
  simp only [↓reduceIte, true_and, hb b, and_false, add_zero] at h1
  by_cases h11 : a = a' ∧ b = b'
  · exact h11
  · exfalso
    by_cases h12 : a = a' ∧ b = b' + 1
    · rcases h12 with ⟨rfl, rfl⟩
      have h2 := congrFun h (link2 L a b' 0)
      rw [plaquette_2_eval, plaquette_2_eval] at h2
      have h20 : (2 : ZMod L) ≠ 0 := fun hz ↦ by
        have hz' : ((2 : ℕ) : ZMod L) = 0 := by simpa using hz
        have hval := congrArg ZMod.val hz'
        rw [ZMod.val_natCast_of_lt (by omega : 2 < L), ZMod.val_zero] at hval
        omega
      have h10 : (1 : ZMod L) ≠ 0 := by
        have : Fact (1 < L) := ⟨by omega⟩; exact one_ne_zero
      have hn2 : b' ≠ b' + 1 + 1 := fun heq ↦ h20 (by linear_combination -heq)
      norm_num at h2
      simp only [h10, hn2, ↓reduceIte] at h2
      norm_num at h2
    · simp [h11, h12] at h1

private lemma inc_link2_vertex {L : ℕ} (x y vx vy : ZMod L) (μ : Fin 2) :
    inc (link2 L x y μ) ⟨![vx, vy], ∅, by decide⟩ =
      (-1 : ℤ) ^ dirRank ({μ} : Finset (Fin 2)) μ *
        ((if ![vx, vy] = ![x, y] then (1 : ℤ) else 0) -
         if ![vx, vy] = ![x, y] + unitVec 2 L μ then 1 else 0) :=
  inc_eq_of_mem_erase (link2 L x y μ) ⟨![vx, vy], ∅, by decide⟩
    (Finset.mem_singleton_self μ) (Finset.erase_singleton μ).symm

private lemma isNonBranching_two_of_model {L : ℕ} [NeZero L]
    (C : HypercubicCell 2 L 1 → ℤ) (m : ZMod L → ZMod L → Fin 2 → ℤ)
    (hm : ∀ x y μ, C (link2 L x y μ) = m x y μ)
    (hcard : ∀ vx vy : ZMod L,
      (({(vx, vy, (0 : Fin 2)), (vx - 1, vy, 0), (vx, vy, 1), (vx, vy - 1, 1)} :
        Finset (ZMod L × ZMod L × Fin 2)).filter fun t ↦ m t.1 t.2.1 t.2.2 ≠ 0).card ≤ 2) :
    IsNonBranching C := by
  rw [isNonBranching_one_iff]
  intro e
  have hepos : e.dirs = ∅ := Finset.card_eq_zero.mp e.card_eq
  let vx : ZMod L := e.pos 0
  let vy : ZMod L := e.pos 1
  have hep : e = ⟨![vx, vy], ∅, by decide⟩ := by
    refine HypercubicCell.ext ?_ hepos
    ext i; fin_cases i <;> rfl
  let cand : Finset (ZMod L × ZMod L × Fin 2) :=
    {(vx, vy, 0), (vx - 1, vy, 0), (vx, vy, 1), (vx, vy - 1, 1)}
  refine Finset.card_le_card_of_injOn (fun c ↦ cell2Equiv L c) (fun c hc ↦ ?_)
    (fun c₁ _ c₂ _ h ↦ (cell2Equiv L).injective h) |>.trans (hcard vx vy)
  rw [Finset.mem_coe, Finset.mem_filter] at hc ⊢
  rcases hc with ⟨_, hcC, hci⟩
  have heq_m : m (cell2Equiv L c).1 (cell2Equiv L c).2.1 (cell2Equiv L c).2.2 ≠ 0 := by
    have hinv : link2 L (cell2Equiv L c).1 (cell2Equiv L c).2.1 (cell2Equiv L c).2.2 = c :=
      (cell2Equiv L).left_inv c
    rw [← hm, hinv]
    exact hcC
  refine ⟨?_, heq_m⟩
  have hc_eta := link2_eta (L := L) c
  set x := c.pos 0; set y := c.pos 1
  set μ := if (0 : Fin 2) ∈ c.dirs then (0 : Fin 2) else 1
  rw [hep, hc_eta, inc_link2_vertex] at hci
  have hnz : (if ![vx, vy] = ![x, y] then (1 : ℤ) else 0) -
      (if ![vx, vy] = ![x, y] + unitVec 2 L μ then 1 else 0) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hci; exact hci rfl
  have hpos : ![vx, vy] = ![x, y] ∨ ![vx, vy] = ![x, y] + unitVec 2 L μ := by
    by_contra hnot; push Not at hnot
    simp only [hnot.1, hnot.2, ↓reduceIte, sub_self, ne_eq, not_true_eq_false] at hnz
  change (x, y, μ) ∈ cand
  have hμ_cases : μ = 0 ∨ μ = 1 := by
    dsimp only [μ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hμ_cases with hμ | hμ
  · rw [hμ] at hpos ⊢
    rcases hpos with h | h
    · have hx : x = vx := by simpa using (congrFun h 0).symm
      have hy : y = vy := by simpa using (congrFun h 1).symm
      simp [cand, hx, hy]
    · rw [vec2_add_unitVec_zero] at h
      have hx : x = vx - 1 := eq_sub_of_add_eq (by simpa using (congrFun h 0).symm)
      have hy : y = vy := by simpa using (congrFun h 1).symm
      simp [cand, hx, hy]
  · rw [hμ] at hpos ⊢
    rcases hpos with h | h
    · have hx : x = vx := by simpa using (congrFun h 0).symm
      have hy : y = vy := by simpa using (congrFun h 1).symm
      simp [cand, hx, hy]
    · rw [vec2_add_unitVec_one] at h
      have hx : x = vx := by simpa using (congrFun h 0).symm
      have hy : y = vy - 1 := eq_sub_of_add_eq (by simpa using (congrFun h 1).symm)
      simp [cand, hx, hy]

private lemma chainWeight_two_eq_sum {L : ℕ} [NeZero L]
    (C : HypercubicCell 2 L 1 → ℤ) (m : ZMod L → ZMod L → Fin 2 → ℤ)
    (hm : ∀ x y μ, C (link2 L x y μ) = m x y μ) :
    chainWeight C = ∑ t : ZMod L × ZMod L × Fin 2, (m t.1 t.2.1 t.2.2).natAbs := by
  rw [chainWeight_def]
  exact Fintype.sum_equiv (cell2Equiv L) _ _ fun c ↦ by
    dsimp only [cell2Equiv, Equiv.coe_fn_mk]
    conv_lhs => rw [link2_eta c, hm]

/-- Explicit `(D = 2, L = 3, p = 1)` counterexample to Section 3.1 Eq. (25)
(`arXiv_ver1.tex:636-649`): for a single 1-plaquette `C₁` (`|C₁| = 4`) and an adjacent 2x1
rectangle `C₂ = C₁ + P` (`|C₂| = 6`), the surface operator matrix fails to be Hermitian
(`1/8 ≠ 1/12`) and fails unweighted `ℓ²(Γ₁)` self-adjointness. -/
theorem surfaceOperator_not_unweighted_selfAdjoint :
    ∃ (C₁ C₂ : SelfAvoidingSurface 2 3 1),
      chainWeight C₁.1 = 4 ∧ chainWeight C₂.1 = 6 ∧
      surfaceOperatorMatrix 2 3 1 C₁ C₂ = (1 / 8 : ℂ) ∧
      surfaceOperatorMatrix 2 3 1 C₂ C₁ = (1 / 12 : ℂ) ∧
      (surfaceOperatorMatrix 2 3 1)ᴴ ≠ surfaceOperatorMatrix 2 3 1 ∧
      ∃ (φ₁ φ₂ : SelfAvoidingSurface 2 3 1 → ℂ),
        (∑ C : SelfAvoidingSurface 2 3 1, star (φ₁ C) * surfaceOperator 2 3 1 φ₂ C) ≠
          (∑ C : SelfAvoidingSurface 2 3 1, star (surfaceOperator 2 3 1 φ₁ C) * φ₂ C) := by
  let c₀ := plaqCell2 3 0 0
  let c₁ := plaqCell2 3 1 0
  let P : OrientedPlaquette 2 3 1 := (c₁, false)
  let C₁raw := plaquette c₀
  let C₂raw := C₁raw + P.toChain
  let m₂ (x y : ZMod 3) (μ : Fin 2) : ℤ := plaqModel2 3 0 0 x y μ + plaqModel2 3 1 0 x y μ
  have hm₂ (x y : ZMod 3) (μ : Fin 2) : C₂raw (link2 3 x y μ) = m₂ x y μ := by
    dsimp only [C₂raw, C₁raw, P, m₂]
    rw [Pi.add_apply, OrientedPlaquette.toChain_false, plaquette_2_eq_model, plaquette_2_eq_model]
  have hC₁ : IsSelfAvoidingSurface C₁raw := isSelfAvoidingSurface_plaquette (by decide) c₀
  have hC₂ : IsSelfAvoidingSurface C₂raw := by
    rw [isSelfAvoidingSurface_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      have hv := congrFun h0 (link2 3 0 0 0)
      rw [hm₂] at hv; revert hv; decide
    · dsimp only [C₂raw, P]
      rw [OrientedPlaquette.toChain_false]
      exact isClosedChain_add hC₁.closed (isClosedChain_plaquette c₁)
    · intro c
      rw [link2_eta c, hm₂]
      generalize c.pos 0 = x; generalize c.pos 1 = y
      generalize (if (0 : Fin 2) ∈ c.dirs then (0 : Fin 2) else 1) = μ
      fin_cases x <;> fin_cases y <;> fin_cases μ <;> decide
    · exact isNonBranching_two_of_model C₂raw m₂ hm₂ (by decide)
  let s₁ : SelfAvoidingSurface 2 3 1 := ⟨C₁raw, hC₁⟩
  let s₂ : SelfAvoidingSurface 2 3 1 := ⟨C₂raw, hC₂⟩
  have hw₁ : chainWeight s₁.1 = 4 := by
    change chainWeight C₁raw = 4
    rw [chainWeight_two_eq_sum C₁raw (plaqModel2 3 0 0)
      (fun x y μ ↦ plaquette_2_eq_model 0 0 x y μ)]
    decide
  have hw₂ : chainWeight s₂.1 = 6 := by
    change chainWeight C₂raw = 6
    rw [chainWeight_two_eq_sum C₂raw m₂ hm₂]
    decide
  have hsh₁ : SharesLink s₁.1 P := by
    rw [sharesLink_iff]
    refine ⟨link2 3 1 0 1, ?_, ?_⟩
    · change plaquette c₀ (link2 3 1 0 1) ≠ 0; rw [plaquette_2_eval]; decide
    · dsimp only [P]; rw [OrientedPlaquette.toChain_false, plaquette_2_eval]; decide
  have hsh₂ : SharesLink s₂.1 P.rev := by
    rw [sharesLink_iff]
    refine ⟨link2 3 1 0 0, ?_, ?_⟩
    · change C₂raw (link2 3 1 0 0) ≠ 0; rw [hm₂]; decide
    · dsimp only [P]
      rw [OrientedPlaquette.toChain_rev, Pi.neg_apply, OrientedPlaquette.toChain_false,
        plaquette_2_eval]; decide
  have h12_uniq : ∀ Q : OrientedPlaquette 2 3 1,
      (SharesLink s₁.1 Q ∧ s₂.1 = s₁.1 + Q.toChain) ↔ Q = P := by
    intro Q; constructor
    · rintro ⟨_, hq⟩
      have hchain : Q.toChain = P.toChain := add_left_cancel hq.symm
      rcases Q with ⟨q, b⟩
      rw [plaqCell2_eta q] at hchain ⊢
      cases b
      · dsimp only [P] at hchain
        simp only [OrientedPlaquette.toChain_false] at hchain
        obtain ⟨h1, h2⟩ := plaquette_2_inj (by decide) _ _ _ _ hchain
        ext : 1
        · exact congrArg₂ (plaqCell2 3) h1 h2
        · rfl
      · dsimp only [P] at hchain
        simp only [OrientedPlaquette.toChain_true, OrientedPlaquette.toChain_false] at hchain
        exact absurd hchain.symm
          (plaquette_2_eq_neg_plaquette_false (by decide) 1 0 (q.pos 0) (q.pos 1))
    · intro h; subst h; exact ⟨hsh₁, rfl⟩
  have h21_uniq : ∀ Q : OrientedPlaquette 2 3 1,
      (SharesLink s₂.1 Q ∧ s₁.1 = s₂.1 + Q.toChain) ↔ Q = P.rev := by
    intro Q; constructor
    · rintro ⟨_, hq⟩
      have hchain : Q.toChain = -P.toChain := by
        apply add_left_cancel (a := s₁.1)
        calc s₁.1 + Q.toChain = (s₁.1 + P.toChain) + Q.toChain - P.toChain := by abel
          _ = s₁.1 - P.toChain := by rw [← hq]
          _ = s₁.1 + -P.toChain := by abel
      rcases Q with ⟨q, b⟩
      rw [plaqCell2_eta q] at hchain ⊢
      cases b
      · dsimp only [P] at hchain
        simp only [OrientedPlaquette.toChain_false] at hchain
        exact absurd hchain
          (plaquette_2_eq_neg_plaquette_false (by decide) (q.pos 0) (q.pos 1) 1 0)
      · dsimp only [P] at hchain
        simp only [OrientedPlaquette.toChain_true, OrientedPlaquette.toChain_false] at hchain
        obtain ⟨h1, h2⟩ := plaquette_2_inj (by decide) _ _ _ _ (neg_inj.mp hchain)
        ext : 1
        · rw [plaqCell2_eta q, h1, h2]; simp [P, OrientedPlaquette.rev_def]; rfl
        · simp [P, OrientedPlaquette.rev_def]
    · intro h; subst h
      refine ⟨hsh₂, ?_⟩
      change C₁raw = C₁raw + P.toChain + P.rev.toChain
      rw [OrientedPlaquette.toChain_rev]; abel
  have hm12 : surfaceOperatorMatrix 2 3 1 s₁ s₂ = (1 / 8 : ℂ) := by
    rw [surfaceOperatorMatrix_apply, hw₁]
    have hsum : (∑ Q : OrientedPlaquette 2 3 1,
        if SharesLink s₁.1 Q ∧ s₂.1 = s₁.1 + Q.toChain then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single P (fun Q _ hne ↦ by simp [(h12_uniq Q).not.mpr hne])
        (fun hn ↦ absurd (Finset.mem_univ _) hn)]
      simp [(h12_uniq P).mpr rfl]
    rw [hsum]; norm_num
  have hm21 : surfaceOperatorMatrix 2 3 1 s₂ s₁ = (1 / 12 : ℂ) := by
    rw [surfaceOperatorMatrix_apply, hw₂]
    have hsum : (∑ Q : OrientedPlaquette 2 3 1,
        if SharesLink s₂.1 Q ∧ s₁.1 = s₂.1 + Q.toChain then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single P.rev (fun Q _ hne ↦ by simp [(h21_uniq Q).not.mpr hne])
        (fun hn ↦ absurd (Finset.mem_univ _) hn)]
      simp [(h21_uniq P.rev).mpr rfl]
    rw [hsum]; norm_num
  have hnherm : (surfaceOperatorMatrix 2 3 1)ᴴ ≠ surfaceOperatorMatrix 2 3 1 := by
    intro heq
    have hij := congrFun (congrFun heq s₁) s₂
    rw [Matrix.conjTranspose_apply, hm21, hm12] at hij
    norm_num at hij
  let φ₁ : SelfAvoidingSurface 2 3 1 → ℂ := Pi.single s₁ 1
  let φ₂ : SelfAvoidingSurface 2 3 1 → ℂ := Pi.single s₂ 1
  have hinner_ne :
      (∑ C : SelfAvoidingSurface 2 3 1, star (φ₁ C) * surfaceOperator 2 3 1 φ₂ C) ≠
        (∑ C : SelfAvoidingSurface 2 3 1, star (surfaceOperator 2 3 1 φ₁ C) * φ₂ C) := by
    have hl : (∑ C : SelfAvoidingSurface 2 3 1, star (φ₁ C) * surfaceOperator 2 3 1 φ₂ C) =
        (1 / 8 : ℂ) := by
      rw [Finset.sum_eq_single s₁ (fun C _ hne ↦ by simp [φ₁, Pi.single_eq_of_ne hne])
        (fun hn ↦ absurd (Finset.mem_univ _) hn)]
      simp only [φ₁, Pi.single_eq_same, star_one, one_mul, ← surfaceOperatorMatrix_mulVec]
      rw [Matrix.mulVec_single]; simp [hm12]
    have hr : (∑ C : SelfAvoidingSurface 2 3 1, star (surfaceOperator 2 3 1 φ₁ C) * φ₂ C) =
        (1 / 12 : ℂ) := by
      rw [Finset.sum_eq_single s₂ (fun C _ hne ↦ by simp [φ₂, Pi.single_eq_of_ne hne])
        (fun hn ↦ absurd (Finset.mem_univ _) hn)]
      simp only [φ₂, Pi.single_eq_same, mul_one, ← surfaceOperatorMatrix_mulVec]
      rw [Matrix.mulVec_single]; simp [hm21]
    rw [hl, hr]; norm_num
  exact ⟨s₁, s₂, hw₁, hw₂, hm12, hm21, hnherm, φ₁, φ₂, hinner_ne⟩

/-- Explicit `(D = 2, L = 4, p = 1)` disconnected-surface counterexample to Section 3.1 Eq. (25)
symmetry of `SharesLink`: for `C₁ = Q - P` (`Q`, `P` disjoint squares) and `C₂ = Q`,
`SharesLink C₁ P` and `C₁ + P.toChain = C₂` hold, while `¬ SharesLink C₂ P.rev`, giving
`H C₁ C₂ ≠ 0 = H C₂ C₁`. -/
theorem disconnected_sharesLink_asymmetric :
    ∃ (C₁ C₂ : SelfAvoidingSurface 2 4 1) (P : OrientedPlaquette 2 4 1),
      SharesLink C₁.1 P ∧ C₁.1 + P.toChain = C₂.1 ∧ ¬ SharesLink C₂.1 P.rev ∧
      surfaceOperatorMatrix 2 4 1 C₁ C₂ ≠ 0 ∧ surfaceOperatorMatrix 2 4 1 C₂ C₁ = 0 := by
  let cQ := plaqCell2 4 0 0
  let cP := plaqCell2 4 2 0
  let P : OrientedPlaquette 2 4 1 := (cP, false)
  let C₁raw := plaquette cQ - plaquette cP
  let C₂raw := plaquette cQ
  let m₁ (x y : ZMod 4) (μ : Fin 2) : ℤ := plaqModel2 4 0 0 x y μ - plaqModel2 4 2 0 x y μ
  have hm₁ (x y : ZMod 4) (μ : Fin 2) : C₁raw (link2 4 x y μ) = m₁ x y μ := by
    dsimp only [C₁raw, m₁]
    rw [Pi.sub_apply, plaquette_2_eq_model, plaquette_2_eq_model]
  have hC₂ : IsSelfAvoidingSurface C₂raw := isSelfAvoidingSurface_plaquette (by decide) cQ
  have hC₁ : IsSelfAvoidingSurface C₁raw := by
    rw [isSelfAvoidingSurface_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      have hv := congrFun h0 (link2 4 0 0 0)
      rw [hm₁] at hv; revert hv; decide
    · dsimp only [C₁raw]; rw [sub_eq_add_neg]
      exact isClosedChain_add hC₂.closed (isClosedChain_neg (isClosedChain_plaquette cP))
    · intro c
      rw [link2_eta c, hm₁]
      generalize c.pos 0 = x; generalize c.pos 1 = y
      generalize (if (0 : Fin 2) ∈ c.dirs then (0 : Fin 2) else 1) = μ
      fin_cases x <;> fin_cases y <;> fin_cases μ <;> decide
    · exact isNonBranching_two_of_model C₁raw m₁ hm₁ (by decide)
  let s₁ : SelfAvoidingSurface 2 4 1 := ⟨C₁raw, hC₁⟩
  let s₂ : SelfAvoidingSurface 2 4 1 := ⟨C₂raw, hC₂⟩
  have hsh₁ : SharesLink s₁.1 P := by
    rw [sharesLink_iff]
    refine ⟨link2 4 2 0 0, ?_, ?_⟩
    · change C₁raw (link2 4 2 0 0) ≠ 0; rw [hm₁]; decide
    · dsimp only [P]; rw [OrientedPlaquette.toChain_false, plaquette_2_eval]; decide
  have hsum12 : s₁.1 + P.toChain = s₂.1 := by
    dsimp only [s₁, s₂, C₁raw, C₂raw, P]
    rw [OrientedPlaquette.toChain_false]; abel
  have hno2 : ¬ SharesLink s₂.1 P.rev := by
    rw [sharesLink_iff]
    rintro ⟨c, hc2, hcp⟩
    dsimp only [s₂, C₂raw, P] at hc2 hcp
    rw [OrientedPlaquette.toChain_rev, Pi.neg_apply, OrientedPlaquette.toChain_false,
      neg_ne_zero] at hcp
    rw [link2_eta c, plaquette_2_eq_model] at hc2 hcp
    generalize c.pos 0 = x at hc2 hcp; generalize c.pos 1 = y at hc2 hcp
    generalize (if (0 : Fin 2) ∈ c.dirs then (0 : Fin 2) else 1) = μ at hc2 hcp
    revert hc2 hcp
    fin_cases x <;> fin_cases y <;> fin_cases μ <;> decide
  have hm12_ne : surfaceOperatorMatrix 2 4 1 s₁ s₂ ≠ 0 := by
    rw [surfaceOperatorMatrix_apply]
    have hc_pos : 0 < chainWeight s₁.1 :=
      chainWeight_pos_of_ne_zero s₁.2.ne_zero
    have hcoeff_ne : ((2 * (2 - 1) * chainWeight s₁.1 : ℕ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hsum_pos : (∑ Q : OrientedPlaquette 2 4 1,
        if SharesLink s₁.1 Q ∧ s₂.1 = s₁.1 + Q.toChain then (1 : ℝ) else 0) ≠ 0 := by
      have hge : (1 : ℝ) ≤ ∑ Q : OrientedPlaquette 2 4 1,
          if SharesLink s₁.1 Q ∧ s₂.1 = s₁.1 + Q.toChain then (1 : ℝ) else 0 := by
        calc (1 : ℝ) = if SharesLink s₁.1 P ∧ s₂.1 = s₁.1 + P.toChain then (1 : ℝ) else 0 := by
              simp [hsh₁, hsum12]
          _ ≤ _ := Finset.single_le_sum (f := fun Q : OrientedPlaquette 2 4 1 ↦
                if SharesLink s₁.1 Q ∧ s₂.1 = s₁.1 + Q.toChain then (1 : ℝ) else 0)
              (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ P)
      linarith
    have hsum_c : (∑ Q : OrientedPlaquette 2 4 1,
        if SharesLink s₁.1 Q ∧ s₂.1 = s₁.1 + Q.toChain then (1 : ℂ) else 0) ≠ 0 := by
      intro hz; apply hsum_pos
      exact Complex.ofReal_injective (by simpa [apply_ite Complex.ofReal] using hz)
    exact mul_ne_zero hcoeff_ne hsum_c
  have hm21_zero : surfaceOperatorMatrix 2 4 1 s₂ s₁ = 0 := by
    rw [surfaceOperatorMatrix_apply]
    have hsum_z : (∑ Q : OrientedPlaquette 2 4 1,
        if SharesLink s₂.1 Q ∧ s₁.1 = s₂.1 + Q.toChain then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun Q _ ↦ ite_eq_right_iff.mpr fun ⟨hshq, hq⟩ ↦ ?_
      have hchain : Q.toChain = -P.toChain := by
        have : s₁.1 = s₂.1 + -P.toChain := by
          dsimp only [s₁, s₂, C₁raw, C₂raw, P]
          rw [OrientedPlaquette.toChain_false]; abel
        exact add_left_cancel (a := s₂.1) (hq.symm.trans this)
      rcases Q with ⟨q, b⟩
      cases b
      · dsimp only [P] at hchain
        simp only [OrientedPlaquette.toChain_false] at hchain
        rw [plaqCell2_eta q] at hchain
        exact absurd hchain
          (plaquette_2_eq_neg_plaquette_false (by decide) (q.pos 0) (q.pos 1) 2 0)
      · dsimp only [P] at hchain
        simp only [OrientedPlaquette.toChain_true, OrientedPlaquette.toChain_false] at hchain
        rw [plaqCell2_eta q] at hchain
        obtain ⟨h1, h2⟩ := plaquette_2_inj (by decide) _ _ _ _ (neg_inj.mp hchain)
        have hq_eq : (q, true) = P.rev := by
          ext : 1
          · rw [plaqCell2_eta q, h1, h2]; simp [P, OrientedPlaquette.rev_def]; rfl
          · simp [P, OrientedPlaquette.rev_def]
        exact absurd (hq_eq ▸ hshq) hno2
    rw [hsum_z, mul_zero]
  exact ⟨s₁, s₂, P, hsh₁, hsum12, hno2, hm12_ne, hm21_zero⟩

/-- Figure 2 (`lattice.pdf`) self-intersecting surface witness: in `D = 2, L = 4, p = 1`, the sum
of two diagonally adjacent plaquettes at `(0, 0)` and `(1, 1)` is closed and has unit coefficients
`{-1, 0, 1}`, yet fails `IsNonBranching` because 4 active links meet at the vertex `(1, 1)`. -/
theorem isNonBranching_figureEight_false :
    let c₀ : HypercubicCell 2 4 2 := ⟨![0, 0], Finset.univ, by decide⟩
    let c₁ : HypercubicCell 2 4 2 := ⟨![1, 1], Finset.univ, by decide⟩
    let C := plaquette c₀ + plaquette c₁
    C ≠ 0 ∧ IsClosedChain C ∧ (∀ c, C c = -1 ∨ C c = 0 ∨ C c = 1) ∧ ¬ IsNonBranching C := by
  intro c₀ c₁ C
  let m_fig (x y : ZMod 4) (μ : Fin 2) : ℤ := plaqModel2 4 0 0 x y μ + plaqModel2 4 1 1 x y μ
  have hm (x y : ZMod 4) (μ : Fin 2) : C (link2 4 x y μ) = m_fig x y μ := by
    have hc0 : c₀ = plaqCell2 4 0 0 := HypercubicCell.ext rfl rfl
    have hc1 : c₁ = plaqCell2 4 1 1 := HypercubicCell.ext rfl rfl
    dsimp only [C, m_fig]
    rw [hc0, hc1, Pi.add_apply, plaquette_2_eq_model, plaquette_2_eq_model]
  refine ⟨?_, isClosedChain_add (isClosedChain_plaquette _) (isClosedChain_plaquette _), ?_, ?_⟩
  · intro h0
    have hv := congrFun h0 (link2 4 0 0 0)
    rw [hm] at hv; revert hv; decide
  · intro c
    rw [link2_eta c, hm]
    generalize c.pos 0 = x; generalize c.pos 1 = y
    generalize (if (0 : Fin 2) ∈ c.dirs then (0 : Fin 2) else 1) = μ
    fin_cases x <;> fin_cases y <;> fin_cases μ <;> decide
  · rw [isNonBranching_one_iff]; push Not
    let e : HypercubicCell 2 4 0 := ⟨![1, 1], ∅, by decide⟩
    refine ⟨e, ?_⟩
    let S₄ : Finset (HypercubicCell 2 4 1) :=
      {link2 4 0 1 0, link2 4 1 0 1, link2 4 1 1 0, link2 4 1 1 1}
    have hcard4 : S₄.card = 4 := by
      have hne : (Finset.image (cell2Equiv 4) S₄).card = 4 := by
        simp only [S₄, Finset.image_insert, Finset.image_singleton, cell2Equiv, Equiv.coe_fn_mk,
          link2_pos0, link2_pos1, link2_dir_flag]
        decide
      rwa [Finset.card_image_of_injective _ (cell2Equiv 4).injective] at hne
    have hsub : S₄ ⊆ Finset.univ.filter fun c : HypercubicCell 2 4 1 ↦ C c ≠ 0 ∧ inc c e ≠ 0 := by
      intro c hc
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> rw [hm] <;> decide
      · simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · rw [inc_link2_vertex, dirRank_singleton_eq_zero, vec2_add_unitVec_zero]; decide
        · rw [inc_link2_vertex, dirRank_singleton_eq_zero, vec2_add_unitVec_one]; decide
        · rw [inc_link2_vertex, dirRank_singleton_eq_zero, vec2_add_unitVec_zero]; decide
        · rw [inc_link2_vertex, dirRank_singleton_eq_zero, vec2_add_unitVec_one]; decide
    have hle := Finset.card_le_card hsub
    exact Nat.lt_of_lt_of_le (by omega) (hcard4 ▸ hle)

end Eq25Counterexample

section Eq84Counterexample

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Section 4.2, compiled Eq. (94) (`arXiv_ver1.tex:1384-1387`) kinetic-sign counterexample:
whenever `Odd (D - p)`, `0 < N`, `0 < lam2`, and `dB ≠ 0`, the paper's `(-1)^(D - p)` kinetic factor
produces a strictly negative value, opposite in sign to the exact positive Villain/BF
elimination `+(N^2 / (8π^2 λ₂)) ∫ dB ∧ ⋆ dB` of `bf_kinetic_elim_pos`. -/
theorem bf_kinetic_paper_sign_negative {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [T2Space M] [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (N : ℕ) (hN : 0 < N) {lam2 : ℝ} (hlam : 0 < lam2) {s : ℝ} (hs : s ^ 2 = 1)
    {D p q : ℕ} (o : Manifold.Orientation I M (Fin D)) (hpq : p + (q + 1) = D)
    (hodd : Odd (D - p)) (A : SmoothForm I M ℝ p) {B : SmoothForm I M ℝ q}
    (hdB : mextDerivₗ I q B ≠ 0) :
    let hq1 : (q + 1) + p = D := by omega
    let dB := mextDerivₗ I q B
    let c := -s * (N : ℝ) * (-1 : ℝ) ^ (q + 1) / (2 * Real.pi * lam2)
    let fR := (N : ℝ) • A
    let fI := ((N : ℝ) * c) • SmoothForm.hodgeStar o hq1 dB
    let paperKinetic :=
      ((N : ℝ) ^ 2 * (-1 : ℝ) ^ (D - p) / (8 * Real.pi ^ 2 * lam2)) * formL2Pairing o hq1 dB dB
    paperKinetic < 0 ∧ 0 < (villainAuxAction N lam2 s o hpq A fR fI B).re := by
  intro hq1 dB c fR fI paperKinetic
  obtain ⟨hre, _, hpos⟩ := bf_kinetic_elim_pos N hN hlam hs o hpq A B
  have hpos_re : 0 < (villainAuxAction N lam2 s o hpq A fR fI B).re := hre ▸ hpos.mpr hdB
  have hneg : paperKinetic = -(villainAuxAction N lam2 s o hpq A fR fI B).re := by
    dsimp only [paperKinetic]
    rw [hre, hodd.neg_one_pow]
    ring
  rw [hneg]
  exact ⟨neg_lt_zero.mpr hpos_re, hpos_re⟩

/-- Concrete non-vacuity witness for `bf_kinetic_paper_sign_negative` on `S^2`
(`D = 2, p = 1, q = 0`, so `Odd (D - p)` holds), using the coordinate `0`-form
`B(x) = x₀` with `dB ≠ 0`. -/
theorem bf_kinetic_paper_sign_negative_sphere :
    ∃ (B : SmoothForm (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 0),
      let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
      let hq1 : (0 + 1) + 1 = 2 := rfl
      let hpq : 1 + (0 + 1) = 2 := rfl
      let dB := mextDerivₗ (𝓡 2) 0 B
      let c := -(1 : ℝ) * (2 : ℝ) * (-1 : ℝ) ^ (0 + 1) / (2 * Real.pi * 1)
      let fR := (2 : ℝ) • (0 : SmoothForm (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 1)
      let fI := ((2 : ℝ) * c) • SmoothForm.hodgeStar o hq1 dB
      let paperKinetic :=
        ((2 : ℝ) ^ 2 * (-1 : ℝ) ^ (2 - 1) / (8 * Real.pi ^ 2 * 1)) * formL2Pairing o hq1 dB dB
      dB ≠ 0 ∧ paperKinetic < 0 ∧ 0 < (villainAuxAction 2 1 1 o hpq 0 fR fI B).re := by
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let f : S2 → ℝ := fun x ↦ (x : EuclideanSpace ℝ (Fin 3)) 0
  have hf_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := by
    have hval : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Subtype.val : S2 → _) :=
      contMDiff_coe_sphere
    exact ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).contDiff.contMDiff).comp hval
  let fm : C^∞⟮(𝓡 2), S2; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f, hf_smooth⟩
  let B : SmoothForm (𝓡 2) S2 ℝ 0 := SmoothForm.ofFunction fm
  have hdB : mextDerivₗ (𝓡 2) 0 B ≠ 0 := by
    intro hz
    have hrough : mextDeriv (RoughForm.ofFunction (𝓡 2) f) = 0 := by
      have h1 := congrArg Subtype.val hz
      rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction] at h1
      exact h1
    have hloc : IsLocallyConstant f :=
      (mextDeriv_ofFunction_eq_zero_iff (hf_smooth.mdifferentiable (by simp))).mp hrough
    have : ConnectedSpace S2 := TauCeti.connectedSpace_euclideanSphere (m := 3) (by decide)
    let x₀ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
    let x₁ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]
    have hx₀ : x₀ ∈ S2 := by
      rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_three]
      norm_num [x₀]
    have hx₁ : x₁ ∈ S2 := by
      rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_three]
      norm_num [x₁]
    have heq := hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ ⟨x₀, hx₀⟩)
      (Set.mem_univ ⟨x₁, hx₁⟩)
    have hne : f ⟨x₀, hx₀⟩ ≠ f ⟨x₁, hx₁⟩ := by change (1 : ℝ) ≠ 0; norm_num
    exact hne heq
  let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
  obtain ⟨hneg, hpos⟩ := bf_kinetic_paper_sign_negative (M := S2) 2 (by decide)
    zero_lt_one (by norm_num : (1 : ℝ) ^ 2 = 1) o (show 1 + (0 + 1) = 2 by rfl)
    (by decide : Odd (2 - 1)) 0 hdB
  exact ⟨B, hdB, hneg, hpos⟩

end Eq84Counterexample

section Sec43Counterexample

private lemma deriv_znCos_id (N : ℕ) (f : ℝ → ℝ) (hf : ∀ y, f y = y) (y : ℝ) (hy : y ≠ 0) :
    znDefectODE 1 (znCosPotentialDeriv N 1) f y =
      -(y ^ (-3 : ℤ)) - (N : ℝ) * Real.sin ((N : ℝ) * y) := by
  have hfeq : f = id := funext hf
  subst hfeq
  have h1 : ∀ s : ℝ, s ≠ 0 → s ^ (-1 : ℤ) * deriv (id : ℝ → ℝ) s = s ^ (-1 : ℤ) := fun s _ ↦ by
    simp
  have hev : (fun s : ℝ ↦ s ^ (-1 : ℤ) * deriv (id : ℝ → ℝ) s) =ᶠ[𝓝 y]
      fun s : ℝ ↦ s ^ (-1 : ℤ) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with s hs
    exact h1 s hs
  have hd : deriv (fun s : ℝ ↦ s ^ (-1 : ℤ)) y = -(1 : ℝ) * y ^ (-2 : ℤ) := by
    convert (hasDerivAt_zpow (-1 : ℤ) y (Or.inl hy)).deriv using 1
    norm_num
  rw [znDefectODE_apply, Nat.cast_one, hev.deriv_eq, hd, znCosPotentialDeriv_apply, one_mul]
  rw [show y ^ (-1 : ℤ) * (-(1 : ℝ) * y ^ (-2 : ℤ)) = -(y ^ (-3 : ℤ)) by
    rw [neg_mul, one_mul, mul_neg, ← zpow_add₀ hy]; congr 2]
  rfl

/-- Explicit point counterexample to the Section 4.3 defect scaling claim (`arXiv_ver1.tex:1731`):
at `p = 1, N = 2, λ = 1, f = id, y = 1`, substituting `N f → f` and `N^{1/p} y → y` fails to match
the `(2 : ℝ)⁻¹`-rescaled `N = 2` ODE (`-1 - sin 1 ≠ -4 - sin 1`), whereas `N^{1/(p+1)}` works
identically (`znDefectODE_scale_elim`). -/
theorem znDefectODE_paper_scaling_counterexample :
    let α_paper : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))
    let g_paper : ℝ → ℝ := fun s ↦ (2 : ℝ) * id (α_paper * s)
    znDefectODE 1 (znCosPotentialDeriv 1 1) g_paper 1 ≠
      (2 : ℝ)⁻¹ * znDefectODE 1 (znCosPotentialDeriv 2 1) id (α_paper * 1) := by
  intro α_paper g_paper
  have hα : α_paper = 1 / 2 := by
    dsimp only [α_paper]; norm_num [Real.rpow_neg_one]
  have hg : ∀ y : ℝ, g_paper y = y := fun y ↦ by
    dsimp only [g_paper]; rw [hα]; simp
  have hl : znDefectODE 1 (znCosPotentialDeriv 1 1) g_paper 1 = -1 - Real.sin 1 := by
    rw [deriv_znCos_id 1 g_paper hg 1 one_ne_zero]; norm_num
  have hr : (2 : ℝ)⁻¹ * znDefectODE 1 (znCosPotentialDeriv 2 1) id (α_paper * 1) =
      -4 - Real.sin 1 := by
    rw [hα, mul_one, deriv_znCos_id 2 id (fun _ ↦ rfl) (1 / 2) (by norm_num)]
    norm_num
    ring
  rw [hl, hr]; linarith

/-- Strong form ruling out any constant rescaling factor `c : ℝ` for the Section 4.3 `N^{1/p}`
substitution (`p = 1, N = 2, λ = 1, f = id`). -/
theorem znDefectODE_paper_scaling_no_factor :
    ¬ ∃ c : ℝ, ∀ y : ℝ, 0 < y →
      znDefectODE 1 (znCosPotentialDeriv 1 1) (fun s ↦ (2 : ℝ) * id ((2 : ℝ)⁻¹ * s)) y =
        c * znDefectODE 1 (znCosPotentialDeriv 2 1) id ((2 : ℝ)⁻¹ * y) := by
  rintro ⟨c, hc⟩
  have hg : ∀ y : ℝ, (2 : ℝ) * id ((2 : ℝ)⁻¹ * y) = y := fun y ↦ by simp
  have hpi := hc Real.pi Real.pi_pos
  rw [deriv_znCos_id 1 _ hg Real.pi Real.pi_ne_zero,
    deriv_znCos_id 2 id (fun _ ↦ rfl) ((2 : ℝ)⁻¹ * Real.pi) (by positivity)] at hpi
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat,
    show (2 : ℝ) * ((2 : ℝ)⁻¹ * Real.pi) = Real.pi by ring, Real.sin_pi, mul_zero, sub_zero] at hpi
  have hpow_pi : ((2 : ℝ)⁻¹ * Real.pi) ^ (-3 : ℤ) = 8 * Real.pi ^ (-3 : ℤ) := by
    rw [mul_zpow, show ((2 : ℝ)⁻¹) ^ (-3 : ℤ) = 8 by norm_num]
  rw [hpow_pi] at hpi
  have hc_val : c = 1 / 8 := by
    have hnz : Real.pi ^ (-3 : ℤ) ≠ 0 := zpow_ne_zero (-3) Real.pi_ne_zero
    have heq : -(Real.pi ^ (-3 : ℤ)) = (-(8 * c)) * Real.pi ^ (-3 : ℤ) := by
      rw [hpi]; ring
    have h8c : -1 = -(8 * c) := mul_right_cancel₀ hnz (by simpa using heq)
    linarith
  have hpi2 := hc (Real.pi / 2) (by positivity)
  rw [deriv_znCos_id 1 _ hg (Real.pi / 2) (by positivity),
    deriv_znCos_id 2 id (fun _ ↦ rfl) ((2 : ℝ)⁻¹ * (Real.pi / 2)) (by positivity)] at hpi2
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat,
    show (2 : ℝ) * ((2 : ℝ)⁻¹ * (Real.pi / 2)) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hpi2
  have hpow_pi2 : ((2 : ℝ)⁻¹ * (Real.pi / 2)) ^ (-3 : ℤ) = 8 * (Real.pi / 2) ^ (-3 : ℤ) := by
    rw [mul_zpow, show ((2 : ℝ)⁻¹) ^ (-3 : ℤ) = 8 by norm_num]
  rw [hpow_pi2, hc_val] at hpi2
  linarith

end Sec43Counterexample

section Eq112AndAppCCounterexamples

/-- Concrete `[0, 1] ⊆ ℝ` Lebesgue-measure witness for the factor-`2` discrepancy in
Section 4.4, compiled Eq. (134) (`arXiv_ver1.tex:1843-1846`): the exact monopole-gas sum
equals `exp 1`, whereas the paper's formula evaluates to `exp 2 ≠ exp 1`. -/
theorem monopoleGas_paper_factor_two_witness :
    HasSum (fun N : ℕ ↦ ((1 / 2 : ℂ) ^ N / N.factorial) *
        (∑ q ∈ ({-1, 1} : Finset ℤ),
          ∫ _ : ℝ, Complex.exp (Complex.I * (q : ℂ) * ((0 : ℝ) : ℂ))
            ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ^ N)
      (Complex.exp 1) ∧
      Complex.exp 1 ≠ Complex.exp (2 : ℂ) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hres := monopoleGas_fugacity_resummation μ 1 (φ := fun _ ↦ 0) (by fun_prop)
  have hint : (∫ _ : ℝ, Real.cos 0 ∂μ) = 1 := by
    simp [μ, Measure.real_def]
  rw [hint, Complex.ofReal_one, mul_one] at hres
  have hm := monopoleGas_paper_factor_two_mismatch μ one_ne_zero (φ := fun _ ↦ 0)
    (by rw [hint]; exact one_ne_zero)
  simp only [hint, Complex.ofReal_one, mul_one] at hm
  exact ⟨hres, hm⟩

/-- Exact 3D Coulomb pair coefficient from Appendix C, compiled Eq. (205)
(`arXiv_ver1.tex:2593-2605`): doubling the distinct-pair sum `(i < j)` against the 3D Green's
function `1 / (4πr)` and exponent prefactor `β / 2` gives `β / (4πr)`, distinct from `πβ / (4r)`
whenever `β ≠ 0` and `r ≠ 0`. -/
theorem coulombPairKernel_eq {β r : ℝ} (hβ : β ≠ 0) (hr : r ≠ 0) :
    (β / 2) * (2 * (1 / (4 * Real.pi * r))) = β / (4 * Real.pi * r) ∧
      β / (4 * Real.pi * r) ≠ Real.pi * β / (4 * r) := by
  have h1 : (β / 2) * (2 * (1 / (4 * Real.pi * r))) = β / (4 * Real.pi * r) := by
    field_simp [Real.pi_ne_zero, hr]
  refine ⟨h1, fun heq ↦ ?_⟩
  have hpi : Real.pi ^ 2 = 1 := by
    field_simp [Real.pi_ne_zero, hr, hβ] at heq
    nlinarith
  have hlt : 2 ≤ Real.pi := Real.two_le_pi
  nlinarith

end Eq112AndAppCCounterexamples

section LowerDimBranchingCounterexample

private def twoCubesCell0 : HypercubicCell 3 4 3 := ⟨![0, 0, 0], Finset.univ, by decide⟩
private def twoCubesCell1 : HypercubicCell 3 4 3 := ⟨![1, 1, 1], Finset.univ, by decide⟩

private lemma twoCubesCell0_pos (μ : Fin 3) : twoCubesCell0.pos μ = 0 := by
  fin_cases μ <;> rfl

private lemma twoCubesCell1_pos (μ : Fin 3) : twoCubesCell1.pos μ = 1 := by
  fin_cases μ <;> rfl

private lemma twoCubes_ha₀ {a : HypercubicCell 3 4 2} (ha : plaquette twoCubesCell0 a ≠ 0) :
    (∀ μ : Fin 3, a.pos μ = 0 ∨ a.pos μ = 1) ∧ ∃ μ : Fin 3, a.pos μ = 0 := by
  rcases (inc_ne_zero_iff (by decide : 2 ≤ 4) twoCubesCell0 a).mp
      (by simpa [plaquette_apply] using ha) with ⟨α, _, _, hapos⟩
  refine ⟨fun μ ↦ ?_, ?_⟩
  · rcases hapos with h | h
    · left; exact (congrFun h μ).trans (twoCubesCell0_pos μ)
    · by_cases hμ : μ = α
      · right; rw [congrFun h μ, Pi.add_apply, twoCubesCell0_pos μ, hμ, unitVec_self]; decide
      · left; rw [congrFun h μ, Pi.add_apply, twoCubesCell0_pos μ, unitVec_ne 3 4 hμ]; decide
  · let μ₀ : Fin 3 := ⟨(α.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
    have hne : μ₀ ≠ α := fun heq ↦ by have hv : (α.1 + 1) % 3 = α.1 := congrArg Fin.val heq; omega
    refine ⟨μ₀, ?_⟩
    rcases hapos with h | h
    · exact (congrFun h μ₀).trans (twoCubesCell0_pos μ₀)
    · rw [congrFun h μ₀, Pi.add_apply, twoCubesCell0_pos μ₀, unitVec_ne 3 4 hne]; decide

private lemma twoCubes_hb₁ {b : HypercubicCell 3 4 2} (hb : plaquette twoCubesCell1 b ≠ 0) :
    ∀ μ : Fin 3, b.pos μ = 1 ∨ b.pos μ = 2 := by
  rcases (inc_ne_zero_iff (by decide : 2 ≤ 4) twoCubesCell1 b).mp
      (by simpa [plaquette_apply] using hb) with ⟨β, _, _, hbpos⟩
  intro μ
  rcases hbpos with h | h
  · left; exact (congrFun h μ).trans (twoCubesCell1_pos μ)
  · by_cases hμ : μ = β
    · right; rw [congrFun h μ, Pi.add_apply, twoCubesCell1_pos μ, hμ, unitVec_self]; decide
    · left; rw [congrFun h μ, Pi.add_apply, twoCubesCell1_pos μ, unitVec_ne 3 4 hμ]; decide

private lemma twoCubes_he₀ {a : HypercubicCell 3 4 2} {e : HypercubicCell 3 4 1}
    (ha : plaquette twoCubesCell0 a ≠ 0) (hae : inc a e ≠ 0) : ∃ μ : Fin 3, e.pos μ = 0 := by
  rcases (inc_ne_zero_iff (by decide : 2 ≤ 4) twoCubesCell0 a).mp
      (by simpa [plaquette_apply] using ha) with ⟨α, _, _, hapos⟩
  rcases (inc_ne_zero_iff (by decide : 2 ≤ 4) a e).mp hae with ⟨γ, _, _, hepos⟩
  have hex : ∃ μ : Fin 3, μ ∉ ({α, γ} : Finset (Fin 3)) := by
    by_contra h
    push Not at h
    have hcard : (Finset.univ : Finset (Fin 3)).card ≤ ({α, γ} : Finset (Fin 3)).card :=
      Finset.card_le_card fun x _ ↦ h x
    have hle : ({α, γ} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
    simp at hcard
    omega
  obtain ⟨μ, hμ⟩ := hex
  have hμα : μ ≠ α := fun heq ↦ hμ (by simp [heq])
  have hμγ : μ ≠ γ := fun heq ↦ hμ (by simp [heq])
  refine ⟨μ, ?_⟩
  have haμ : a.pos μ = 0 := by
    rcases hapos with h | h
    · exact (congrFun h μ).trans (twoCubesCell0_pos μ)
    · rw [congrFun h μ, Pi.add_apply, twoCubesCell0_pos μ, unitVec_ne 3 4 hμα]; decide
  rcases hepos with h | h
  · rw [h, haμ]
  · rw [h]; simp [haμ, unitVec_ne 3 4 hμγ]

private lemma twoCubes_he₁ {b : HypercubicCell 3 4 2} {e : HypercubicCell 3 4 1}
    (hb : plaquette twoCubesCell1 b ≠ 0) (hbe : inc b e ≠ 0) : ∀ μ : Fin 3, e.pos μ ≠ 0 := by
  rcases (inc_ne_zero_iff (by decide : 2 ≤ 4) twoCubesCell1 b).mp
      (by simpa [plaquette_apply] using hb) with ⟨β, _, hbdirs, hbpos⟩
  rcases (inc_ne_zero_iff (by decide : 2 ≤ 4) b e).mp hbe with ⟨γ, hγb, _, hepos⟩
  have hγβ : γ ≠ β := by rw [hbdirs] at hγb; exact (Finset.mem_erase.mp hγb).1
  intro μ
  have hne12 : ∀ z : ZMod 4, z = 1 ∨ z = 2 → z ≠ 0 := by decide
  rcases hbpos with hbp | hbp
  · have hbμ : b.pos μ = 1 := (congrFun hbp μ).trans (twoCubesCell1_pos μ)
    rcases hepos with hep | hep
    · exact hne12 _ (Or.inl (by rw [hep, hbμ]))
    · by_cases hμγ : μ = γ
      · exact hne12 _ (Or.inr
          (by rw [congrFun hep μ, Pi.add_apply, hbμ, hμγ, unitVec_self]; decide))
      · exact hne12 _ (Or.inl
          (by rw [congrFun hep μ, Pi.add_apply, hbμ, unitVec_ne 3 4 hμγ]; decide))
  · by_cases hμβ : μ = β
    · have hμγ : μ ≠ γ := hμβ ▸ hγβ.symm
      have hbμ : b.pos μ = 2 := by
        rw [congrFun hbp μ, Pi.add_apply, twoCubesCell1_pos μ, hμβ, unitVec_self]; decide
      rcases hepos with hep | hep
      · exact hne12 _ (Or.inr (by rw [hep, hbμ]))
      · exact hne12 _ (Or.inr
          (by rw [congrFun hep μ, Pi.add_apply, hbμ, unitVec_ne 3 4 hμγ]; decide))
    · have hbμ : b.pos μ = 1 := by
        rw [congrFun hbp μ, Pi.add_apply, twoCubesCell1_pos μ, unitVec_ne 3 4 hμβ]; decide
      rcases hepos with hep | hep
      · exact hne12 _ (Or.inl (by rw [hep, hbμ]))
      · by_cases hμγ : μ = γ
        · exact hne12 _ (Or.inr
            (by rw [congrFun hep μ, Pi.add_apply, hbμ, hμγ, unitVec_self]; decide))
        · exact hne12 _ (Or.inl
            (by rw [congrFun hep μ, Pi.add_apply, hbμ, unitVec_ne 3 4 hμγ]; decide))

private lemma twoCubes_disj {a : HypercubicCell 3 4 2} (ha : plaquette twoCubesCell0 a ≠ 0) :
    plaquette twoCubesCell1 a = 0 := by
  by_contra hb
  obtain ⟨μ, hμ⟩ := (twoCubes_ha₀ ha).2
  rcases twoCubes_hb₁ hb μ with h | h <;> rw [hμ] at h <;> revert h <;> decide

private def twoCubesChain : HypercubicCell 3 4 2 → ℤ :=
  plaquette twoCubesCell0 + plaquette twoCubesCell1

private def twoCubesF0 : HypercubicCell 3 4 2 := ⟨![0, 0, 1], {0, 1}, by decide⟩

private lemma twoCubesF0_c0 : plaquette twoCubesCell0 twoCubesF0 ≠ 0 := by
  rw [plaquette_apply, inc_ne_zero_iff (by decide : 2 ≤ 4)]
  refine ⟨2, Finset.mem_univ 2, by decide, Or.inr (funext fun i ↦ ?_)⟩
  fin_cases i
  · change (0 : ZMod 4) = twoCubesCell0.pos 0 + unitVec 3 4 2 0
    rw [twoCubesCell0_pos 0, unitVec_ne 3 4 (by decide)]; decide
  · change (0 : ZMod 4) = twoCubesCell0.pos 1 + unitVec 3 4 2 1
    rw [twoCubesCell0_pos 1, unitVec_ne 3 4 (by decide)]; decide
  · change (1 : ZMod 4) = twoCubesCell0.pos 2 + unitVec 3 4 2 2
    rw [twoCubesCell0_pos 2, unitVec_self]; decide

private lemma codim1_filter_card_le_of_imp {D L p : ℕ} [NeZero L]
    (C C₁ : HypercubicCell D L (p + 1) → ℤ) (e : HypercubicCell D L p)
    (h1 : ∀ c, C c ≠ 0 → inc c e ≠ 0 → C₁ c ≠ 0)
    (hb : (Finset.univ.filter fun c : HypercubicCell D L (p + 1) ↦
      C₁ c ≠ 0 ∧ inc c e ≠ 0).card ≤ 2) :
    (Finset.univ.filter fun c : HypercubicCell D L (p + 1) ↦ C c ≠ 0 ∧ inc c e ≠ 0).card ≤ 2 := by
  refine le_trans (Finset.card_le_card fun c hc ↦ ?_) hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact ⟨h1 c hc.1 hc.2, hc.2⟩

private lemma twoCubes_codim1 (e : HypercubicCell 3 4 1) :
    (Finset.univ.filter fun c : HypercubicCell 3 4 2 ↦
      twoCubesChain c ≠ 0 ∧ inc c e ≠ 0).card ≤ 2 := by
  by_cases he : ∃ μ : Fin 3, e.pos μ = 0
  · obtain ⟨μ, hμ⟩ := he
    have hsa₀ := (isSelfAvoidingSurface_plaquette (by decide) twoCubesCell0).nonBranching
    refine codim1_filter_card_le_of_imp twoCubesChain (plaquette twoCubesCell0) e
      (fun c hc hce ↦ by
        by_contra hc0
        have hc1 : plaquette twoCubesCell1 c ≠ 0 := fun h1 ↦
          hc (by dsimp [twoCubesChain]; rw [hc0, h1, add_zero])
        exact twoCubes_he₁ hc1 hce μ hμ)
      (((isNonBranching_succ_iff (plaquette twoCubesCell0)).mp hsa₀).1 e)
  · have hsa₁ := (isSelfAvoidingSurface_plaquette (by decide) twoCubesCell1).nonBranching
    refine codim1_filter_card_le_of_imp twoCubesChain (plaquette twoCubesCell1) e
      (fun c hc hce ↦ by
        by_contra hc1
        have hc0 : plaquette twoCubesCell0 c ≠ 0 := fun h0 ↦
          hc (by dsimp [twoCubesChain]; rw [h0, hc1, zero_add])
        exact he (twoCubes_he₀ hc0 hce))
      (((isNonBranching_succ_iff (plaquette twoCubesCell1)).mp hsa₁).1 e)

private lemma twoCubes_not_nonBranching : ¬ IsNonBranching twoCubesChain := by
  intro hC
  let v : HypercubicCell 3 4 0 := ⟨![1, 1, 1], ∅, by decide⟩
  let f₁ : HypercubicCell 3 4 2 := ⟨![1, 1, 1], {0, 1}, by decide⟩
  have hf₁_c1 : plaquette twoCubesCell1 f₁ ≠ 0 := by
    rw [plaquette_apply, inc_ne_zero_iff (by decide : 2 ≤ 4)]
    exact ⟨2, Finset.mem_univ 2, by decide, Or.inl rfl⟩
  have hf₁_c0 : plaquette twoCubesCell0 f₁ = 0 := by
    by_contra h0
    obtain ⟨μ, hμ⟩ := (twoCubes_ha₀ h0).2
    change (![1, 1, 1] : Fin 3 → ZMod 4) μ = 0 at hμ
    fin_cases μ <;> revert hμ <;> decide
  have hf₀_C : twoCubesChain twoCubesF0 ≠ 0 := by
    dsimp [twoCubesChain]; rw [twoCubes_disj twoCubesF0_c0, add_zero]
    exact twoCubesF0_c0
  have hf₁_C : twoCubesChain f₁ ≠ 0 := by
    dsimp [twoCubesChain]; rw [hf₁_c0, zero_add]; exact hf₁_c1
  have hvf₀ : IsCellFace v twoCubesF0 := by
    rw [isCellFace_iff_pos_dirs (by decide : 2 ≤ 4) (by decide : 0 ≤ 2)]
    refine ⟨by simp [v], fun _ hμ ↦ by simp [v] at hμ, fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
    · have hμ2 : μ = 2 := by fin_cases μ <;> simp_all [twoCubesF0]
      subst hμ2; decide
    · right; fin_cases μ <;> simp_all [v, twoCubesF0]
  have hvf₁ : IsCellFace v f₁ := by
    rw [isCellFace_iff_pos_dirs (by decide : 2 ≤ 4) (by decide : 0 ≤ 2)]
    exact ⟨by simp [v], fun _ hμ ↦ by simp [v] at hμ, fun μ _ ↦ rfl, fun μ _ ↦ Or.inl rfl⟩
  have hconn := ((isNonBranching_succ_iff twoCubesChain).mp hC).2 0 (by decide) v twoCubesF0 f₁
    hf₀_C hf₁_C hvf₀ hvf₁
  have hpres : ∀ {x y : HypercubicCell 3 4 2},
      Relation.ReflTransGen (LinkAdj twoCubesChain v) x y →
      plaquette twoCubesCell0 x ≠ 0 → plaquette twoCubesCell0 y ≠ 0 := by
    intro x y hxy hx
    induction hxy with
    | refl => exact hx
    | @tail z w _ hzw ih =>
        have hz0 : plaquette twoCubesCell0 z ≠ 0 := ih
        rw [linkAdj_iff] at hzw
        rcases hzw with ⟨_, hCw, _, _, e, _, hze, hwe⟩
        by_contra hw0
        have hw1 : plaquette twoCubesCell1 w ≠ 0 := fun h1 ↦
          hCw (by dsimp [twoCubesChain]; rw [hw0, h1, zero_add])
        obtain ⟨μ, hμ⟩ := twoCubes_he₀ hz0 hze
        exact twoCubes_he₁ hw1 hwe μ hμ
  exact (hpres hconn twoCubesF0_c0) hf₁_c0

/-- Two vertex-touching cubes in `D = 3, L = 4, p = 2` at `(0,0,0)` and `(1,1,1)`:
`C` is nonzero, closed, unit-valued `{-1, 0, 1}`, and satisfies the codimension-1 (`1`-cell)
degree bound `≤ 2` everywhere, yet fails `IsNonBranching` (and `IsSelfAvoidingSurface`) at the
shared `0`-cell `(1, 1, 1)` where the two cubes' `2`-faces are disconnected in `LinkAdj`. -/
theorem two_cubes_vertex_touching_not_selfAvoiding :
    let c₀ : HypercubicCell 3 4 3 := ⟨![0, 0, 0], Finset.univ, by decide⟩
    let c₁ : HypercubicCell 3 4 3 := ⟨![1, 1, 1], Finset.univ, by decide⟩
    let C : HypercubicCell 3 4 2 → ℤ := plaquette c₀ + plaquette c₁
    C ≠ 0 ∧ IsClosedChain C ∧ (∀ c, C c = -1 ∨ C c = 0 ∨ C c = 1) ∧
      (∀ e : HypercubicCell 3 4 1,
        (Finset.univ.filter fun c : HypercubicCell 3 4 2 ↦ C c ≠ 0 ∧ inc c e ≠ 0).card ≤ 2) ∧
      ¬ IsNonBranching C ∧ ¬ IsSelfAvoidingSurface C := by
  change twoCubesChain ≠ 0 ∧ IsClosedChain twoCubesChain ∧
      (∀ c, twoCubesChain c = -1 ∨ twoCubesChain c = 0 ∨ twoCubesChain c = 1) ∧
      (∀ e : HypercubicCell 3 4 1,
        (Finset.univ.filter fun c : HypercubicCell 3 4 2 ↦
          twoCubesChain c ≠ 0 ∧ inc c e ≠ 0).card ≤ 2) ∧
      ¬ IsNonBranching twoCubesChain ∧ ¬ IsSelfAvoidingSurface twoCubesChain
  have hC_ne : twoCubesChain ≠ 0 := fun hz ↦ twoCubesF0_c0 <| by
    have h0 := congrFun hz twoCubesF0
    dsimp only [twoCubesChain] at h0
    rw [Pi.add_apply, twoCubes_disj twoCubesF0_c0, add_zero] at h0
    exact h0
  have hclosed : IsClosedChain twoCubesChain :=
    isClosedChain_add (isClosedChain_plaquette twoCubesCell0)
      (isClosedChain_plaquette twoCubesCell1)
  have hunit : ∀ c, twoCubesChain c = -1 ∨ twoCubesChain c = 0 ∨ twoCubesChain c = 1 := fun c ↦ by
    dsimp only [twoCubesChain]
    by_cases hc0 : plaquette twoCubesCell0 c = 0
    · rw [Pi.add_apply, hc0, zero_add]
      exact (isSelfAvoidingSurface_plaquette (by decide) twoCubesCell1).unit c
    · rw [Pi.add_apply, twoCubes_disj hc0, add_zero]
      exact (isSelfAvoidingSurface_plaquette (by decide) twoCubesCell0).unit c
  exact ⟨hC_ne, hclosed, hunit, twoCubes_codim1, twoCubes_not_nonBranching,
    fun h ↦ twoCubes_not_nonBranching h.nonBranching⟩

end LowerDimBranchingCounterexample

section NonlinearAreaDerivCounterexample

/-- Finite-`a = 1` counterexample showing `discreteAreaDeriv_perm_linear` requires additivity
(or the asymptotic limit `a → 0` of `discreteAreaDeriv_perm_nonlinear_tendsto`): for quadratic
`ψ C' = (C' ⟨![0, 0], {0}, _⟩ : ℂ) ^ 2` on `D = 2, L = 3, p = 1`, swapping directions leaves
`discreteAreaDeriv` equal to `+1` rather than `-1`. -/
theorem discreteAreaDeriv_perm_nonlinear_counterexample :
    let e₀ : HypercubicCell 2 3 1 := ⟨![0, 0], {0}, Finset.card_singleton 0⟩
    let ψ : (HypercubicCell 2 3 1 → ℤ) → ℂ := fun C' ↦ (C' e₀ : ℂ) ^ 2
    let x : Fin 2 → ZMod 3 := ![0, 0]
    let μ : Fin 2 → Fin 2 := id
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    discreteAreaDeriv 1 ψ 0 x (μ ∘ σ) (Function.injective_id.comp σ.injective) ≠
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        discreteAreaDeriv 1 ψ 0 x μ Function.injective_id := by
  intro e₀ ψ x μ σ
  have he₀ : e₀ = link2 3 0 0 0 := rfl
  let P := orderedPlaquette (L := 3) x μ Function.injective_id
  have hcell : P.1 = plaqCell2 3 0 0 := by
    dsimp only [P]
    rw [orderedPlaquette_def]
    refine HypercubicCell.ext rfl ?_
    dsimp only [plaqCell2]
    ext k
    fin_cases k <;> simp [μ]
  have hsq_gen : ∀ (q : HypercubicCell 2 3 2) (b : Bool), q = plaqCell2 3 0 0 →
      (OrientedPlaquette.toChain (q, b) e₀ : ℂ) ^ 2 = 1 := by
    rintro q b rfl
    suffices hz : (OrientedPlaquette.toChain (plaqCell2 3 0 0, b) e₀ : ℤ) ^ 2 = 1 by
      exact_mod_cast hz
    cases b
    · rw [OrientedPlaquette.toChain_false, he₀, plaquette_2_eval]; decide
    · rw [OrientedPlaquette.toChain_true, Pi.neg_apply, he₀, plaquette_2_eval]; decide
  have hsq : (P.toChain e₀ : ℂ) ^ 2 = 1 := hsq_gen P.1 P.2 hcell
  have hsgn : Equiv.Perm.sign σ = -1 := by decide
  have hperm : orderedPlaquette (L := 3) x (μ ∘ σ) (Function.injective_id.comp σ.injective) =
      P.rev := by
    rw [orderedPlaquette_perm x μ Function.injective_id σ, hsgn]
    simp [P]
  have hl : discreteAreaDeriv 1 ψ 0 x (μ ∘ σ) (Function.injective_id.comp σ.injective) = 1 := by
    rw [discreteAreaDeriv_def, hperm, OrientedPlaquette.toChain_rev, zero_add]
    simp only [ψ, Pi.neg_apply, Int.cast_neg, neg_sq, Pi.zero_apply, Int.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Complex.ofReal_one, one_pow,
      div_one]
    exact hsq
  have hr : discreteAreaDeriv 1 ψ 0 x μ Function.injective_id = 1 := by
    rw [discreteAreaDeriv_def, zero_add]
    simp only [ψ, P] at hsq ⊢
    simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, Complex.ofReal_one, one_pow, div_one]
    exact hsq
  rw [hl, hr, hsgn]
  norm_num

/-- Finite-`a = 1` counterexample showing `transversePlaquettePair_linear_cancel` requires
additivity (or the `a → 0` scaling limit of
`transversePlaquettePair_nonlinear_firstOrder_tendsto`): for quadratic `ψ C' = (Φ C' : ℂ) ^ 2`
on `D = 2, L = 4, p = 1`, local translation invariance holds
(`ψ (plaquette c₁⁺) = ψ (plaquette c₁⁻)`) yet the finite-difference pair sum equals `2 ≠ 0`. -/
theorem transversePlaquettePair_nonlinear_counterexample :
    ∃ (C : SelfAvoidingSurface 2 4 1) (c₀ : HypercubicCell 2 4 1) (μ : Fin 2)
      (hμ : μ ∉ c₀.dirs) (ψ : (HypercubicCell 2 4 1 → ℤ) → ℂ),
      C.1 c₀ ≠ 0 ∧
      SharesLink C.1 (transversePairPos C c₀ μ hμ) ∧
      SharesLink C.1 (transversePairNeg C c₀ μ hμ) ∧
      IsSelfAvoidingSurface (C.1 + (transversePairPos C c₀ μ hμ).toChain) ∧
      IsSelfAvoidingSurface (C.1 + (transversePairNeg C c₀ μ hμ).toChain) ∧
      ψ (plaquette (transverseCofacePos c₀ μ hμ)) =
        ψ (plaquette (transverseCofaceNeg c₀ μ hμ)) ∧
      ψ (plaquette (transverseCofacePos c₀ μ hμ)) ≠ 0 ∧
      (plaquetteTrans (transversePairPos C c₀ μ hμ) (fun C' ↦ ψ C'.1) C - ψ C.1) +
        (plaquetteTrans (transversePairNeg C c₀ μ hμ) (fun C' ↦ ψ C'.1) C - ψ C.1) ≠ 0 := by
  let C₂raw : HypercubicCell 2 4 1 → ℤ :=
    plaquette (plaqCell2 4 0 0) + plaquette (plaqCell2 4 1 0)
  let m₂ (x y : ZMod 4) (μ : Fin 2) : ℤ := plaqModel2 4 0 0 x y μ + plaqModel2 4 1 0 x y μ
  have hm₂ (x y : ZMod 4) (μ : Fin 2) : C₂raw (link2 4 x y μ) = m₂ x y μ := by
    dsimp only [C₂raw, m₂]; rw [Pi.add_apply, plaquette_2_eq_model, plaquette_2_eq_model]
  have hC₂ : IsSelfAvoidingSurface C₂raw := by
    rw [isSelfAvoidingSurface_iff]
    refine ⟨fun h0 ↦ by have hv := congrFun h0 (link2 4 0 0 0); rw [hm₂] at hv; revert hv; decide,
      isClosedChain_add (isClosedChain_plaquette _) (isClosedChain_plaquette _), fun c ↦ ?_,
      isNonBranching_two_of_model C₂raw m₂ hm₂ (by decide)⟩
    rw [link2_eta c, hm₂]
    exact (by decide : ∀ x y μ, m₂ x y μ = -1 ∨ m₂ x y μ = 0 ∨ m₂ x y μ = 1) _ _ _
  let C : SelfAvoidingSurface 2 4 1 := ⟨C₂raw, hC₂⟩
  let c₀ : HypercubicCell 2 4 1 := link2 4 2 0 1
  have hμ : (0 : Fin 2) ∉ c₀.dirs := by dsimp only [c₀, link2]; decide
  have hc₀ : C.1 c₀ ≠ 0 := by change C₂raw (link2 4 2 0 1) ≠ 0; rw [hm₂]; decide
  have hc₁p : transverseCofacePos c₀ 0 hμ = plaqCell2 4 2 0 := by
    rw [transverseCofacePos_def]
    refine HypercubicCell.ext rfl ?_
    dsimp only [c₀, link2, plaqCell2]
    ext k; fin_cases k <;> simp
  have hc₁n : transverseCofaceNeg c₀ 0 hμ = plaqCell2 4 1 0 := by
    rw [transverseCofaceNeg_def]
    refine HypercubicCell.ext (funext fun i ↦ ?_) ?_
    · fin_cases i
      · change (2 : ZMod 4) - unitVec 2 4 0 0 = 1; rw [unitVec_self]; decide
      · change (0 : ZMod 4) - unitVec 2 4 0 1 = 0
        rw [unitVec_ne 2 4 (show (1 : Fin 2) ≠ 0 by decide)]; decide
    · dsimp only [c₀, link2, plaqCell2]
      ext k; fin_cases k <;> simp
  have hb : decide (C.1 c₀ = inc (transverseCofacePos c₀ 0 hμ) c₀) = false := by
    rw [hc₁p, decide_eq_false_iff_not, ← plaquette_apply]
    change C₂raw (link2 4 2 0 1) ≠ plaquette (plaqCell2 4 2 0) (link2 4 2 0 1)
    rw [hm₂, plaquette_2_eq_model]; decide
  have hp_chain : (transversePairPos C c₀ 0 hμ).toChain = plaquette (plaqCell2 4 2 0) := by
    rw [transversePairPos_def, hb, hc₁p, OrientedPlaquette.toChain_false]
  have hn_chain : (transversePairNeg C c₀ 0 hμ).toChain = -plaquette (plaqCell2 4 1 0) := by
    rw [transversePairNeg_def, hb, Bool.not_false, hc₁n, OrientedPlaquette.toChain_true]
  let C₃raw : HypercubicCell 2 4 1 → ℤ :=
    plaquette (plaqCell2 4 0 0) + plaquette (plaqCell2 4 1 0) + plaquette (plaqCell2 4 2 0)
  let m₃ (x y : ZMod 4) (μ : Fin 2) : ℤ :=
    plaqModel2 4 0 0 x y μ + plaqModel2 4 1 0 x y μ + plaqModel2 4 2 0 x y μ
  have hm₃ (x y : ZMod 4) (μ : Fin 2) : C₃raw (link2 4 x y μ) = m₃ x y μ := by
    dsimp only [C₃raw, m₃]
    rw [Pi.add_apply, Pi.add_apply, plaquette_2_eq_model, plaquette_2_eq_model,
      plaquette_2_eq_model]
  have h1 : IsSelfAvoidingSurface (C.1 + (transversePairPos C c₀ 0 hμ).toChain) := by
    rw [hp_chain]
    change IsSelfAvoidingSurface C₃raw
    rw [isSelfAvoidingSurface_iff]
    refine ⟨fun h0 ↦ by have hv := congrFun h0 (link2 4 0 0 0); rw [hm₃] at hv; revert hv; decide,
      isClosedChain_add (isClosedChain_add (isClosedChain_plaquette _) (isClosedChain_plaquette _))
        (isClosedChain_plaquette _),
      fun c ↦ ?_, isNonBranching_two_of_model C₃raw m₃ hm₃ (by decide)⟩
    rw [link2_eta c, hm₃]
    exact (by decide : ∀ x y μ, m₃ x y μ = -1 ∨ m₃ x y μ = 0 ∨ m₃ x y μ = 1) _ _ _
  have h2 : IsSelfAvoidingSurface (C.1 + (transversePairNeg C c₀ 0 hμ).toChain) := by
    rw [hn_chain]
    have heq : C.1 + -plaquette (plaqCell2 4 1 0) = plaquette (plaqCell2 4 0 0) := by
      change C₂raw + -plaquette (plaqCell2 4 1 0) = plaquette (plaqCell2 4 0 0)
      dsimp only [C₂raw]; abel
    rw [heq]
    exact isSelfAvoidingSurface_plaquette (by decide) (plaqCell2 4 0 0)
  let Φ : (HypercubicCell 2 4 1 → ℤ) →+ ℤ :=
    { toFun := fun f ↦ ∑ x : ZMod 4, f (link2 4 x 0 0)
      map_zero' := by simp
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib] }
  let ψ_nl : (HypercubicCell 2 4 1 → ℤ) → ℂ := fun f ↦ (Φ f : ℂ) ^ 2
  have hΦa (a : ZMod 4) : Φ (plaquette (plaqCell2 4 a 0)) = -1 := by
    change (∑ x : ZMod 4, plaquette (plaqCell2 4 a 0) (link2 4 x 0 0) : ℤ) = -1
    simp_rw [plaquette_2_eq_model]
    have h01 : (0 : ZMod 4) ≠ 1 := by decide
    rw [Finset.sum_eq_single a (fun x _ hne ↦ by simp [plaqModel2, hne, h01])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    simp [plaqModel2, h01]
  have hΦp : Φ (transversePairPos C c₀ 0 hμ).toChain = -1 := by rw [hp_chain, hΦa 2]
  have hΦn : Φ (transversePairNeg C c₀ 0 hμ).toChain = 1 := by
    rw [hn_chain, map_neg, hΦa 1]; norm_num
  have hsh1 : SharesLink C.1 (transversePairPos C c₀ 0 hμ) :=
    (sharesLink_iff _ _).mpr ⟨c₀, hc₀, by
      rw [hp_chain, plaquette_2_eq_model]; decide⟩
  have hsh2 : SharesLink C.1 (transversePairNeg C c₀ 0 hμ) :=
    (sharesLink_iff _ _).mpr ⟨c₀, hc₀, by
      rw [hn_chain, Pi.neg_apply, plaquette_2_eq_model]; decide⟩
  have hψ_eq : ψ_nl (plaquette (transverseCofacePos c₀ 0 hμ)) =
      ψ_nl (plaquette (transverseCofaceNeg c₀ 0 hμ)) := by
    dsimp only [ψ_nl]; rw [hc₁p, hc₁n, hΦa 2, hΦa 1]
  have hψ_nz : ψ_nl (plaquette (transverseCofacePos c₀ 0 hμ)) ≠ 0 := by
    dsimp only [ψ_nl]; rw [hc₁p, hΦa 2]; norm_num
  have hne_zero :
      (plaquetteTrans (transversePairPos C c₀ 0 hμ) (fun C' ↦ ψ_nl C'.1) C - ψ_nl C.1) +
        (plaquetteTrans (transversePairNeg C c₀ 0 hμ) (fun C' ↦ ψ_nl C'.1) C - ψ_nl C.1) ≠ 0 := by
    rw [plaquetteTrans_apply, dite_eq_left h1, plaquetteTrans_apply, dite_eq_left h2]
    dsimp only [ψ_nl]
    change (↑(Φ (C₂raw + (transversePairPos C c₀ 0 hμ).toChain)) : ℂ) ^ 2 -
        (↑(Φ C₂raw) : ℂ) ^ 2 +
      ((↑(Φ (C₂raw + (transversePairNeg C c₀ 0 hμ).toChain)) : ℂ) ^ 2 -
        (↑(Φ C₂raw) : ℂ) ^ 2) ≠ 0
    dsimp only [C₂raw]
    simp only [map_add, hΦa, hΦp, hΦn]
    norm_num
  exact ⟨C, c₀, 0, hμ, ψ_nl, hc₀, hsh1, hsh2, h1, h2, hψ_eq, hψ_nz, hne_zero⟩

end NonlinearAreaDerivCounterexample

section WilsonConeSignCounterexample

/-- Paper-sign Wilson-cone composite `exp(+I * ∫_M A) * Ψ[∂M]` (Section 5.2, compiled Eq. (170),
`arXiv_ver1.tex:2197, 2201`). -/
@[nolint defsWithUnderscore]
def wilsonConeFactorPaperSign {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ} (A : SmoothForm I M ℝ (q + 1))
    (Mchain : SmoothChain I M (q + 1)) (Ψ : SmoothChain I M q → ℂ) : ℂ :=
  Complex.exp (Complex.I * (chainPairing A Mchain : ℂ)) * Ψ (chainBdry I M q Mchain)

/-- Under the gauge transformation `Ψ[C] ↦ exp(+I ∫_C Λ) Ψ[C]` and `A ↦ A + dΛ`, the paper's
`+I` sign fails gauge invariance by an uncancelled phase `exp(2 * I * ∫_{∂M} Λ)`. -/
theorem wilsonConeFactorPaperSign_gaugeTransform {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ}
    (A : SmoothForm I M ℝ (q + 1)) (Λ : SmoothForm I M ℝ q) (Mchain : SmoothChain I M (q + 1))
    (Ψ : SmoothChain I M q → ℂ) :
    wilsonConeFactorPaperSign (A + mextDerivₗ I q Λ) Mchain
        (fun C' ↦ Complex.exp (Complex.I * (chainPairing Λ C' : ℂ)) * Ψ C') =
      Complex.exp (2 * Complex.I * (chainPairing Λ (chainBdry I M q Mchain) : ℂ)) *
        wilsonConeFactorPaperSign A Mchain Ψ := by
  rw [wilsonConeFactorPaperSign, wilsonConeFactorPaperSign, chainPairing_add_form,
    ← chainPairing_chainBdry Λ Mchain]
  push_cast
  rw [mul_add, Complex.exp_add,
    show 2 * Complex.I * (chainPairing Λ (chainBdry I M q Mchain) : ℂ) =
      Complex.I * ↑(chainPairing Λ (chainBdry I M q Mchain)) +
        Complex.I * ↑(chainPairing Λ (chainBdry I M q Mchain)) by ring,
    Complex.exp_add]
  ring

/-- Concrete witness on `M = ℝ` (`q = 0`) showing `wilsonConeFactorPaperSign` fails gauge
invariance (`-1 ≠ 1`) while the repaired `wilsonConeFactor` is gauge-invariant (`1 = 1`). -/
theorem wilsonConeFactor_paper_sign_witness :
    let fm : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ContMDiffMap.id
    let Λ : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 0 := SmoothForm.ofFunction fm
    let γ : ℝ → ℝ := fun t ↦ (Real.pi / 2) * t
    have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ γ :=
      (contDiff_const.mul contDiff_id).contMDiff
    let σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 := SmoothSimplex.ofCurve hγ
    let Mchain : SmoothChain 𝓘(ℝ, ℝ) ℝ 1 :=
      ((smoothSingularSubcomplex 𝓘(ℝ, ℝ) ℝ : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1
    let Ψ : SmoothChain 𝓘(ℝ, ℝ) ℝ 0 → ℂ := fun _ ↦ 1
    wilsonConeFactor (0 + mextDerivₗ 𝓘(ℝ, ℝ) 0 Λ) Mchain
        (fun C' ↦ Complex.exp (Complex.I * (chainPairing Λ C' : ℂ)) * Ψ C') =
      wilsonConeFactor 0 Mchain Ψ ∧
    wilsonConeFactorPaperSign (0 + mextDerivₗ 𝓘(ℝ, ℝ) 0 Λ) Mchain
        (fun C' ↦ Complex.exp (Complex.I * (chainPairing Λ C' : ℂ)) * Ψ C') ≠
      wilsonConeFactorPaperSign 0 Mchain Ψ := by
  intro fm Λ γ hγ σ Mchain Ψ
  refine ⟨wilsonConeFactor_gaugeTransform 0 Λ Mchain Ψ, ?_⟩
  rw [wilsonConeFactorPaperSign_gaugeTransform]
  have hbdry : chainPairing Λ (chainBdry 𝓘(ℝ, ℝ) ℝ 0 Mchain) = Real.pi / 2 := by
    rw [chainPairing_chainBdry, chainPairing_def, mextDerivₗ_apply,
      SmoothForm.coe_ofFunction]
    change (integrationCochain (mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℝ) id))).hom
      (((smoothSingularSubcomplex 𝓘(ℝ, ℝ) ℝ : SSet).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) σ).hom 1) = Real.pi / 2
    rw [integrationCochain_ιChainComplex, one_smul,
      SmoothSimplex.integral_mextDeriv_ofFunction σ (contMDiff_id (I := 𝓘(ℝ, ℝ)))]
    simp [σ, γ]
  have h0 : wilsonConeFactorPaperSign (0 : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) Mchain Ψ = 1 := by
    simp [wilsonConeFactorPaperSign, Ψ, chainPairing_def]
  rw [hbdry, h0, mul_one, show (2 : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  norm_num

end WilsonConeSignCounterexample

end Papers.arxiv_2507_06555
