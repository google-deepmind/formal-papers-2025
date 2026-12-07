module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, S. Nirmala Jenifer, Timoteo
   Carletti, "Turing patterns on adaptive networks", arXiv:2509.10124 (v2),
   https://arxiv.org/abs/2509.10124v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10124.TuringInstability
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Networked FitzHugh–Nagumo Adaptive Model and Turing Instability

Formalizes Appendix C (`MainDocument.tex:462–683`) of
*Turing patterns on adaptive networks* (`arXiv:2509.10124v2`) under standard Lean axioms.

## Source correspondence & errata

- `MainDocument.tex` Appendix C, Eqs. (S-1), (S-2), (S-3), (S-4), (S-5), (S-6), (S-7),
  (S-8), (S-9), (S-10), (S-12), (S-13), (S-17), and Fig. 10.
- See `ErrataCounterexamples.lean` (`erratum_fhn_nonedge_linearization_counterexample` and
  `erratum_fhn_edge_gated_linearization_repair`) for the adjacency gate `a_{ij}` in
  Eq. (S-1).
-/

namespace Papers.arxiv_2509_10124

open scoped BigOperators Kronecker
open Matrix

public section

section FHNModel

variable {V : Type*}

/-- FitzHugh–Nagumo activator reaction `f(u, v) = μ u - u³ - v`. -/
def fhnURHS (μ u v : ℝ) : ℝ := μ * u - u ^ 3 - v
theorem fhnURHS_def (μ u v : ℝ) : fhnURHS μ u v = μ * u - u ^ 3 - v := by unfold fhnURHS; rfl
@[simp] theorem fhnURHS_apply (μ u v : ℝ) :
    fhnURHS μ u v = μ * u - u ^ 3 - v := fhnURHS_def μ u v
theorem fhnURHS_zero (μ : ℝ) : fhnURHS μ 0 0 = 0 := by simp

/-- FitzHugh–Nagumo inhibitor reaction `g(u, v) = γ (u - α v)`. -/
def fhnVRHS (γ α u v : ℝ) : ℝ := γ * (u - α * v)
theorem fhnVRHS_def (γ α u v : ℝ) : fhnVRHS γ α u v = γ * (u - α * v) := by unfold fhnVRHS; rfl
@[simp] theorem fhnVRHS_apply (γ α u v : ℝ) :
    fhnVRHS γ α u v = γ * (u - α * v) := fhnVRHS_def γ α u v
theorem fhnVRHS_zero (γ α : ℝ) : fhnVRHS γ α 0 0 = 0 := by simp

/-- Pairwise adaptive link-weight right-hand side
`w_{ij} (a h(u_i - u_j, v_i - v_j) - b (w_{ij} + 1))`. -/
def fhnWeightRHS (a b : ℝ) (h : ℝ → ℝ → ℝ) (ui uj vi vj wij : ℝ) : ℝ :=
  wij * (a * h (ui - uj) (vi - vj) - b * (wij + 1))
theorem fhnWeightRHS_def (a b : ℝ) (h : ℝ → ℝ → ℝ) (ui uj vi vj wij : ℝ) :
    fhnWeightRHS a b h ui uj vi vj wij =
      wij * (a * h (ui - uj) (vi - vj) - b * (wij + 1)) := by unfold fhnWeightRHS; rfl
@[simp] theorem fhnWeightRHS_apply (a b : ℝ) (h : ℝ → ℝ → ℝ) (ui uj vi vj wij : ℝ) :
    fhnWeightRHS a b h ui uj vi vj wij = wij * (a * h (ui - uj) (vi - vj) - b * (wij + 1)) :=
  fhnWeightRHS_def a b h ui uj vi vj wij
theorem fhnWeightRHS_zero_weight (a b : ℝ) (h : ℝ → ℝ → ℝ) (ui uj vi vj : ℝ) :
    fhnWeightRHS a b h ui uj vi vj 0 = 0 := by simp

/-- Edge-gated adaptive link-weight right-hand side on `G`. -/
noncomputable def fhnEdgeWeightRHS (G : SimpleGraph V) (a b : ℝ) (h : ℝ → ℝ → ℝ)
    (u v : V → ℝ) (w : V → V → ℝ) (i j : V) : ℝ := by
  classical exact if G.Adj i j then fhnWeightRHS a b h (u i) (u j) (v i) (v j) (w i j) else 0
theorem fhnEdgeWeightRHS_def (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℝ) (h : ℝ → ℝ → ℝ)
    (u v : V → ℝ) (w : V → V → ℝ) (i j : V) :
    fhnEdgeWeightRHS G a b h u v w i j =
      if G.Adj i j then fhnWeightRHS a b h (u i) (u j) (v i) (v j) (w i j) else 0 := by
  unfold fhnEdgeWeightRHS; split_ifs <;> rfl
@[simp] theorem fhnEdgeWeightRHS_apply (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℝ)
    (h : ℝ → ℝ → ℝ) (u v : V → ℝ) (w : V → V → ℝ) (i j : V) :
    fhnEdgeWeightRHS G a b h u v w i j =
      if G.Adj i j then fhnWeightRHS a b h (u i) (u j) (v i) (v j) (w i j) else 0 :=
  fhnEdgeWeightRHS_def G a b h u v w i j

/-- Forward-time (`t ≥ 0`) solution trajectory predicate for the coupled FitzHugh–Nagumo adaptive
network ODE system. -/
def IsFHNAdaptiveTrajectory [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b : ℝ) (h : ℝ → ℝ → ℝ) (u v : ℝ → V → ℝ) (w : ℝ → V → V → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ i,
    HasDerivAt (fun s ↦ u s i) (speciesURHS G (fhnURHS μ) D_u (u t) (v t) (w t) i) t) ∧
  (∀ t ≥ 0, ∀ i,
    HasDerivAt (fun s ↦ v s i) (speciesVRHS G (fhnVRHS γ α) D_v (u t) (v t) (w t) i) t) ∧
  (∀ t ≥ 0, ∀ i j,
    HasDerivAt (fun s ↦ w s i j) (fhnEdgeWeightRHS G a b h (u t) (v t) (w t) i j) t)
theorem isFHNAdaptiveTrajectory_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b : ℝ) (h : ℝ → ℝ → ℝ) (u v : ℝ → V → ℝ) (w : ℝ → V → V → ℝ) :
    IsFHNAdaptiveTrajectory G μ γ α D_u D_v a b h u v w =
      ((∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ u s i)
          (speciesURHS G (fhnURHS μ) D_u (u t) (v t) (w t) i) t) ∧
       (∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ v s i)
         (speciesVRHS G (fhnVRHS γ α) D_v (u t) (v t) (w t) i) t) ∧
       (∀ t ≥ 0, ∀ i j, HasDerivAt (fun s ↦ w s i j)
         (fhnEdgeWeightRHS G a b h (u t) (v t) (w t) i j) t)) := by
  unfold IsFHNAdaptiveTrajectory; rfl

/-- Non-trivial homogeneous equilibrium link weight `w* = (a / b) h(0, 0) - 1`. -/
noncomputable def fhnEquilibriumWeight (a b : ℝ) (h : ℝ → ℝ → ℝ) : ℝ := (a / b) * h 0 0 - 1
theorem fhnEquilibriumWeight_def (a b : ℝ) (h : ℝ → ℝ → ℝ) :
    fhnEquilibriumWeight a b h = (a / b) * h 0 0 - 1 := by unfold fhnEquilibriumWeight; rfl

/-- Under `0 < b` and `b < a * h 0 0`, `w* = (a / b) h(0, 0) - 1 > 0`. -/
theorem fhnEquilibriumWeight_pos {a b : ℝ} {h : ℝ → ℝ → ℝ} (hb : 0 < b) (hah : b < a * h 0 0) :
    0 < fhnEquilibriumWeight a b h := by
  rw [fhnEquilibriumWeight_def, sub_pos, div_mul_eq_mul_div, lt_div_iff₀ hb]; linarith

theorem fhnWeightRHS_equilibrium {a b : ℝ} {h : ℝ → ℝ → ℝ} (hb : b ≠ 0) :
    fhnWeightRHS a b h 0 0 0 0 (fhnEquilibriumWeight a b h) = 0 := by
  rw [fhnWeightRHS_def, fhnEquilibriumWeight_def, sub_self,
    show a * h 0 0 - b * ((a / b) * h 0 0 - 1 + 1) = 0 by field_simp [hb]; ring, mul_zero]

/-- Stationary homogeneous equilibrium trajectory `u_i = 0`, `v_i = 0`, `w_{ij} = a_{ij} w*` for
the coupled FHN adaptive system. -/
theorem fhn_stationary_homogeneous_trajectory [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {μ γ α D_u D_v a b : ℝ} {h : ℝ → ℝ → ℝ} (hb : b ≠ 0) :
    let wStar := fhnEquilibriumWeight a b h
    IsFHNAdaptiveTrajectory G μ γ α D_u D_v a b h
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ i j ↦ if G.Adj i j then wStar else 0) := by
  intro wStar; refine ⟨fun t _ i ↦ ?_, fun t _ i ↦ ?_, fun t _ i j ↦ ?_⟩
  · simpa [speciesURHS_def] using hasDerivAt_const t (0 : ℝ)
  · simpa [speciesVRHS_def] using hasDerivAt_const t (0 : ℝ)
  · convert hasDerivAt_const t (if G.Adj i j then wStar else 0) using 1
    rw [fhnEdgeWeightRHS_def]; split_ifs with h0
    · simpa [h0] using (fhnWeightRHS_equilibrium (h := h) hb).symm
    · rfl

/-- Non-equilibrium forward-time (`[0, ∞)`) witness for the coupled FHN adaptive system:
for any `b > 0`, `a * h 0 0 > b` (`w* > 0`), and `δ > 0`, setting `u ≡ 0`, `v ≡ 0`, and
`w_{ij}(t) = a_{ij} · w* (w* + δ) / (w* + δ (1 - exp (-b w* t)))` yields a symmetric forward-time
trajectory on `[0, ∞)` with `w_{ij}(0) = w* + δ > w*` on adjacent nodes (whose finite blowup
lies in backward time). -/
theorem fhnAdaptiveTrajectory_forward_above_eq_witness [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ γ α D_u D_v a b δ : ℝ}
    {h : ℝ → ℝ → ℝ} (hb : 0 < b) (hah : b < a * h 0 0) (hδ : 0 < δ) :
    let wStar := fhnEquilibriumWeight a b h
    let w : ℝ → V → V → ℝ := fun t i j ↦
      if G.Adj i j then wStar * (wStar + δ) / (wStar + δ * (1 - Real.exp (-b * wStar * t))) else 0
    IsFHNAdaptiveTrajectory G μ γ α D_u D_v a b h (fun _ _ ↦ 0) (fun _ _ ↦ 0) w ∧
    (∀ i j, G.Adj i j → wStar < w 0 i j) ∧ (∀ t i j, w t i j = w t j i) := by
  intro wStar w
  have hwStar : 0 < wStar := fhnEquilibriumWeight_pos hb hah
  refine ⟨⟨fun t _ i ↦ ?_, fun t _ i ↦ ?_, fun t ht i j ↦ ?_⟩, fun i j hadj ↦ ?_,
    fun t i j ↦ by simp only [w, G.adj_comm]⟩
  · simpa [speciesURHS_def] using hasDerivAt_const t (0 : ℝ)
  · simpa [speciesVRHS_def] using hasDerivAt_const t (0 : ℝ)
  · by_cases hadj : G.Adj i j
    · have hfun : (fun s ↦ w s i j) = fun s ↦
          wStar * (wStar + δ) / (wStar + δ * (1 - Real.exp (-b * wStar * s))) := by
        ext s; simp [w, hadj]
      rw [hfun]
      have hexp_le : Real.exp (-b * wStar * t) ≤ 1 := Real.exp_le_one_iff.mpr (by
        rw [show -b * wStar * t = -(b * wStar * t) by ring]
        exact neg_nonpos.mpr (by positivity))
      have hden_pos : 0 < wStar + δ * (1 - Real.exp (-b * wStar * t)) :=
        add_pos_of_pos_of_nonneg hwStar (mul_nonneg hδ.le (sub_nonneg.mpr hexp_le))
      have hden_ne : wStar + δ * (1 - Real.exp (-b * wStar * t)) ≠ 0 := hden_pos.ne'
      have hlin : HasDerivAt (fun s : ℝ ↦ -b * wStar * s) (-b * wStar) t := by
        simpa using (hasDerivAt_id t).const_mul (-b * wStar)
      have hden : HasDerivAt
          (fun s : ℝ ↦ wStar + δ * (1 - Real.exp (-b * wStar * s)))
          (0 + δ * (0 - Real.exp (-b * wStar * t) * (-b * wStar))) t :=
        (hasDerivAt_const t wStar).add
          (((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).const_mul δ)
      have hq := (hasDerivAt_const t (wStar * (wStar + δ))).div hden hden_ne
      convert hq using 1
      rw [fhnEdgeWeightRHS_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hadj hnot, fhnWeightRHS_def]
      simp only [w, hadj, ↓reduceIte, sub_self]
      have hah_eq : a * h 0 0 = b * (wStar + 1) := by
        rw [show wStar = (a / b) * h 0 0 - 1 from rfl]; field_simp [hb.ne']; ring
      rw [hah_eq]
      set D := wStar + δ * (1 - Real.exp (-b * wStar * t))
      have hD : D ≠ 0 := hden_ne
      have hsub : D - (wStar + δ) = -δ * Real.exp (-b * wStar * t) := by simp [D]; ring
      calc
        wStar * (wStar + δ) / D * (b * (wStar + 1) - b * (wStar * (wStar + δ) / D + 1))
            = b * wStar * (wStar + δ) * (wStar * (D - (wStar + δ))) / D ^ 2 := by
              field_simp [hD]; ring
        _ = (0 * D - wStar * (wStar + δ) *
              (0 + δ * (0 - Real.exp (-b * wStar * t) * (-b * wStar)))) / D ^ 2 := by
              rw [hsub]; ring
    · have hfun : (fun s ↦ w s i j) = fun _ ↦ (0 : ℝ) := by ext s; simp [w, hadj]
      rw [hfun, fhnEdgeWeightRHS_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hadj]
      exact hasDerivAt_const t 0
  · simp [w, hadj, hwStar.ne', hδ]

end FHNModel

section SymmetryPersistence

variable {V : Type*}

/-- Algebraic skew-difference factorization for even response kernels `h(-x, -y) = h(x, y)`
(`MainDocument.tex:490–493`). -/
theorem fhnWeightRHS_sub_symm (a b : ℝ) {h : ℝ → ℝ → ℝ}
    (heven : ∀ x y, h (-x) (-y) = h x y) (ui uj vi vj wij wji : ℝ) :
    fhnWeightRHS a b h ui uj vi vj wij - fhnWeightRHS a b h uj ui vj vi wji =
      (wij - wji) * (a * h (ui - uj) (vi - vj) - b - b * (wij + wji)) := by
  simp only [fhnWeightRHS_def]
  have hsym := heven (ui - uj) (vi - vj); rw [neg_sub, neg_sub] at hsym; rw [hsym]; ring

private theorem fhn_weight_symmetry_persistent_of_weightRHS_on {a b : ℝ} {h : ℝ → ℝ → ℝ}
    (heven : ∀ x y, h (-x) (-y) = h x y) (hcont : Continuous fun p : ℝ × ℝ ↦ h p.1 p.2)
    {ui uj vi vj wij wji : ℝ → ℝ}
    (hui : ContinuousOn ui (Set.Ici 0)) (huj : ContinuousOn uj (Set.Ici 0))
    (hvi : ContinuousOn vi (Set.Ici 0)) (hvj : ContinuousOn vj (Set.Ici 0))
    (hwij : ∀ t ≥ 0, HasDerivAt wij (fhnWeightRHS a b h (ui t) (uj t) (vi t) (vj t) (wij t)) t)
    (hwji : ∀ t ≥ 0, HasDerivAt wji (fhnWeightRHS a b h (uj t) (ui t) (vj t) (vi t) (wji t)) t)
    (hw0 : wij 0 = wji 0) {t : ℝ} (ht : 0 ≤ t) : wij t = wji t := by
  let φ := fun s ↦ a * h (ui s - uj s) (vi s - vj s) - b - b * (wij s + wji s)
  have hc : ∀ (f f' : ℝ → ℝ), (∀ t ≥ 0, HasDerivAt f (f' t) t) → ContinuousOn f (Set.Icc 0 t) :=
    fun _ _ hf s hs ↦ (hf s hs.1).differentiableAt.continuousAt.continuousWithinAt
  have hwij_c := hc _ _ hwij; have hwji_c := hc _ _ hwji
  have hh_c : ContinuousOn (fun s ↦ h (ui s - uj s) (vi s - vj s)) (Set.Icc 0 t) :=
    hcont.comp_continuousOn
      (((hui.sub huj).mono (fun _ (hs : _ ∈ Set.Icc 0 t) ↦ hs.1)).prodMk
        ((hvi.sub hvj).mono (fun _ (hs : _ ∈ Set.Icc 0 t) ↦ hs.1)))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuousOn_const.mul hh_c).sub continuousOn_const).sub
      (continuousOn_const.mul (hwij_c.add hwji_c)) : ContinuousOn φ (Set.Icc 0 t))
  refine sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (f' := fun s ↦ (wij s - wji s) * φ s) (hwij_c.sub hwji_c) (fun s hs ↦ by
      have hd := (hwij s hs.1).sub (hwji s hs.1)
      rw [fhnWeightRHS_sub_symm a b heven] at hd; exact hd.hasDerivWithinAt)
    (sub_eq_zero.mpr hw0) (fun s hs ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using (mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using hK s ⟨hs.1, le_of_lt hs.2⟩)
        (abs_nonneg _)).trans_eq (mul_comm _ K))
    t ⟨ht, le_rfl⟩)

/-- **Grönwall symmetry persistence for pairwise weight ODEs (Eq. (S-3),
`MainDocument.tex:489–494`)**: if `h` is even and continuous and `w_{ij}(0) = w_{ji}(0)`, then
`w_{ij}(t) = w_{ji}(t)` for all `t ≥ 0`. -/
theorem fhn_weight_symmetry_persistent_of_weightRHS {a b : ℝ} {h : ℝ → ℝ → ℝ}
    (heven : ∀ x y, h (-x) (-y) = h x y) (hcont : Continuous fun p : ℝ × ℝ ↦ h p.1 p.2)
    {ui uj vi vj wij wji : ℝ → ℝ}
    (hui : Continuous ui) (huj : Continuous uj) (hvi : Continuous vi) (hvj : Continuous vj)
    (hwij : ∀ t ≥ 0, HasDerivAt wij (fhnWeightRHS a b h (ui t) (uj t) (vi t) (vj t) (wij t)) t)
    (hwji : ∀ t ≥ 0, HasDerivAt wji (fhnWeightRHS a b h (uj t) (ui t) (vj t) (vi t) (wji t)) t)
    (hw0 : wij 0 = wji 0) {t : ℝ} (ht : 0 ≤ t) : wij t = wji t :=
  fhn_weight_symmetry_persistent_of_weightRHS_on heven hcont
    hui.continuousOn huj.continuousOn hvi.continuousOn hvj.continuousOn hwij hwji hw0 ht

/-- **Grönwall symmetry persistence on coupled FHN adaptive trajectories**:
if `h` is even and continuous and `w 0 i j = w 0 j i`, then `w t i j = w t j i` for `t ≥ 0`. -/
theorem fhn_weight_symmetry_persistent [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {μ γ α D_u D_v a b : ℝ} {h : ℝ → ℝ → ℝ}
    (heven : ∀ x y, h (-x) (-y) = h x y) (hcont : Continuous fun p : ℝ × ℝ ↦ h p.1 p.2)
    {u v : ℝ → V → ℝ} {w : ℝ → V → V → ℝ}
    (htraj : IsFHNAdaptiveTrajectory G μ γ α D_u D_v a b h u v w)
    {i j : V} (hw0 : w 0 i j = w 0 j i) {t : ℝ} (ht : 0 ≤ t) : w t i j = w t j i := by
  classical
  obtain ⟨hu_d, hv_d, hw_d⟩ := (isFHNAdaptiveTrajectory_def G μ γ α D_u D_v a b h u v w).mp htraj
  by_cases hadj : G.Adj i j
  · have hc : ∀ (f : ℝ → V → ℝ) (f' : ℝ → V → ℝ),
        (∀ s ≥ 0, ∀ k, HasDerivAt (fun t ↦ f t k) (f' s k) s) →
        ∀ k, ContinuousOn (fun s ↦ f s k) (Set.Ici 0) :=
      fun _ _ hf k s hs ↦ (hf s hs k).differentiableAt.continuousAt.continuousWithinAt
    exact fhn_weight_symmetry_persistent_of_weightRHS_on (a := a) (b := b) heven hcont
      (hc _ _ hu_d i) (hc _ _ hu_d j) (hc _ _ hv_d i) (hc _ _ hv_d j)
      (fun s hs ↦ by simpa [fhnEdgeWeightRHS_def, hadj] using hw_d s hs i j)
      (fun s hs ↦ by simpa [fhnEdgeWeightRHS_def, G.adj_symm hadj] using hw_d s hs j i) hw0 ht
  · have hadj' : ¬ G.Adj j i := fun hji ↦ hadj (G.adj_symm hji)
    have hconst : ∀ k l : V, ¬ G.Adj k l → w t k l = w 0 k l := fun k l hkl ↦ by
      have hd0 : ∀ s ≥ 0, HasDerivAt (fun s ↦ w s k l - w 0 k l) 0 s := fun s hs ↦ by
        simpa [fhnEdgeWeightRHS_def, hkl] using (hw_d s hs k l).sub_const (w 0 k l)
      exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0)
        (f' := fun _ ↦ 0)
        (fun s hs ↦ (hd0 s hs.1).differentiableAt.continuousAt.continuousWithinAt)
        (fun s hs ↦ (hd0 s hs.1).hasDerivWithinAt)
        (sub_self _) (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩)
    rw [hconst i j hadj, hconst j i hadj', hw0]

end SymmetryPersistence

section GaussianKernel

/-- Gaussian adaptive response kernel `h(x, y) = exp(-c (x² + y²))`. -/
noncomputable def gaussianAdaptiveKernel (c x y : ℝ) : ℝ := Real.exp (-c * (x ^ 2 + y ^ 2))
theorem gaussianAdaptiveKernel_def (c x y : ℝ) :
    gaussianAdaptiveKernel c x y = Real.exp (-c * (x ^ 2 + y ^ 2)) := by
  unfold gaussianAdaptiveKernel; rfl
@[simp] theorem gaussianAdaptiveKernel_apply (c x y : ℝ) :
    gaussianAdaptiveKernel c x y = Real.exp (-c * (x ^ 2 + y ^ 2)) :=
  gaussianAdaptiveKernel_def c x y
theorem gaussianAdaptiveKernel_even (c x y : ℝ) :
    gaussianAdaptiveKernel c (-x) (-y) = gaussianAdaptiveKernel c x y := by simp
theorem gaussianAdaptiveKernel_zero_zero (c : ℝ) : gaussianAdaptiveKernel c 0 0 = 1 := by simp
theorem gaussianAdaptiveKernel_pos (c x y : ℝ) : 0 < gaussianAdaptiveKernel c x y := by
  rw [gaussianAdaptiveKernel_def]; exact Real.exp_pos _

/-- Large-deviation decay bound: for `c > 0` and
`R² ≤ x² + y²`, `gaussianAdaptiveKernel c x y ≤ exp(-c R²)`. -/
theorem gaussianAdaptiveKernel_le_of_sq_ge {c x y R : ℝ} (hc : 0 < c)
    (hR : R ^ 2 ≤ x ^ 2 + y ^ 2) : gaussianAdaptiveKernel c x y ≤ Real.exp (-c * R ^ 2) := by
  rw [gaussianAdaptiveKernel_def, Real.exp_le_exp]; nlinarith

theorem gaussianAdaptiveKernel_continuous (c : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ gaussianAdaptiveKernel c p.1 p.2 := by
  rw [show (fun p : ℝ × ℝ ↦ gaussianAdaptiveKernel c p.1 p.2) =
    fun p : ℝ × ℝ ↦ Real.exp (-c * (p.1 ^ 2 + p.2 ^ 2)) by ext p; simp]; fun_prop

theorem hasFDerivAt_gaussianAdaptiveKernel_zero (c : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ gaussianAdaptiveKernel c p.1 p.2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
  have hsq : ∀ (L : (ℝ × ℝ) →L[ℝ] ℝ), L (0, 0) = 0 →
      HasFDerivAt (fun p : ℝ × ℝ ↦ L p ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := fun L hL ↦
    (L.hasFDerivAt.pow 2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [hL])
  rw [show (fun p : ℝ × ℝ ↦ gaussianAdaptiveKernel c p.1 p.2) =
    fun p : ℝ × ℝ ↦ Real.exp (-c * (p.1 ^ 2 + p.2 ^ 2)) by ext p; simp]
  simpa using (((hsq (ContinuousLinearMap.fst ℝ ℝ ℝ) rfl).fun_add
    (hsq (ContinuousLinearMap.snd ℝ ℝ ℝ) rfl)).const_mul (-c)).exp

end GaussianKernel

section IsolatedFHNJacobian

/-- Isolated FitzHugh–Nagumo Jacobian matrix at `(0, 0)` (`MainDocument.tex:522–525`):
`J₀ = [[μ, -1], [γ, -α γ]]`. -/
def fhnJ0 (μ γ α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![μ, -1], ![γ, -α * γ]]
theorem fhnJ0_def (μ γ α : ℝ) :
    fhnJ0 μ γ α = Matrix.of ![![μ, -1], ![γ, -α * γ]] := by unfold fhnJ0; rfl
@[simp] theorem fhnJ0_zero_zero (μ γ α : ℝ) : fhnJ0 μ γ α 0 0 = μ := by simp [fhnJ0_def]
@[simp] theorem fhnJ0_zero_one (μ γ α : ℝ) : fhnJ0 μ γ α 0 1 = -1 := by simp [fhnJ0_def]
@[simp] theorem fhnJ0_one_zero (μ γ α : ℝ) : fhnJ0 μ γ α 1 0 = γ := by simp [fhnJ0_def]
@[simp] theorem fhnJ0_one_one (μ γ α : ℝ) : fhnJ0 μ γ α 1 1 = -α * γ := by simp [fhnJ0_def]
theorem fhnJ0_trace (μ γ α : ℝ) : (fhnJ0 μ γ α).trace = μ - α * γ := by
  simp [Matrix.trace_fin_two, sub_eq_add_neg]
theorem fhnJ0_det (μ γ α : ℝ) : (fhnJ0 μ γ α).det = γ * (1 - α * μ) := by
  simp [Matrix.det_fin_two]; ring

/-- Fréchet derivative of the isolated FitzHugh–Nagumo vector field `(f(u, v), g(u, v))` at
`![0, 0]` (`MainDocument.tex:522–525`). -/
theorem hasFDerivAt_fhn (μ γ α : ℝ) :
    HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![fhnURHS μ (p 0) (p 1), fhnVRHS γ α (p 0) (p 1)])
      (LinearMap.toContinuousLinearMap (fhnJ0 μ γ α).mulVecLin) ![0, 0] := by
  let p : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
  have hpi : HasFDerivAt
      (fun x : Fin 2 → ℝ ↦ ![fhnURHS μ (x 0) (x 1), fhnVRHS γ α (x 0) (x 1)])
      (ContinuousLinearMap.pi fun a : Fin 2 ↦
        (p a).comp (LinearMap.toContinuousLinearMap (fhnJ0 μ γ α).mulVecLin)) ![0, 0] := by
    refine hasFDerivAt_pi.mpr fun a ↦ ?_; fin_cases a
    · have hcub : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (x 0) ^ 3) 0 ![0, 0] :=
        ((p 0).hasFDerivAt.pow 3).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [p])
      dsimp; rw [show (fun x : Fin 2 → ℝ ↦ fhnURHS μ (x 0) (x 1)) =
        fun x : Fin 2 → ℝ ↦ μ * x 0 - (x 0) ^ 3 - x 1 by ext x; simp]
      refine ((((p 0).hasFDerivAt.const_mul μ).sub hcub).sub (p 1).hasFDerivAt).congr_fderiv ?_
      ext dp; simp [p, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    · dsimp; rw [show (fun x : Fin 2 → ℝ ↦ fhnVRHS γ α (x 0) (x 1)) =
        fun x : Fin 2 → ℝ ↦ γ * (x 0 - α * x 1) by ext x; simp]
      refine (((p 0).hasFDerivAt.sub ((p 1).hasFDerivAt.const_mul α)).const_mul γ).congr_fderiv
        ?_
      ext dp; simp [p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  exact hpi.congr_fderiv (by ext dp a; simp [p])

/-- **Isolated FHN Hurwitz stability equivalence**: for `γ > 0`,
`fhnJ0 μ γ α` is Hurwitz stable if and only if `α μ < 1` and `μ < α γ`. -/
theorem fhnJ0_isHurwitzStable_iff {μ γ α : ℝ} (hγ : 0 < γ) :
    (fhnJ0 μ γ α).IsHurwitzStable ↔ α * μ < 1 ∧ μ < α * γ := by
  have hm : modeMatrix (fhnJ0 μ γ α) 1 0 0 0 = fhnJ0 μ γ α := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [modeMatrix_apply]
  rw [← hm]; refine ⟨fun hst ↦ ?_, fun ⟨ham, hmag⟩ ↦ ?_⟩
  · have hp := Matrix.isHurwitzStable_iff.mp hst (charRootPlus (fhnJ0 μ γ α) 1 0 0 0)
      ((aeval_modeMatrix_charpoly_eq_zero_iff _ _ _ _ _ _).mpr (Or.inl rfl))
    rw [charRootPlus_re, modeTrace_apply, fhnJ0_trace] at hp
    have hsqrt := Real.sqrt_nonneg (max (modeDisc (fhnJ0 μ γ α) 1 0 0 0) 0)
    have htrm : modeTrace (fhnJ0 μ γ α) 1 0 0 0 < 0 := by
      simp [modeTrace_apply, fhnJ0_trace]; linarith
    have hdet := (modeMatrix_isHurwitzStable_iff_modeDet_pos htrm).mp hst
    simp only [modeDet_apply, fhnJ0_det, mul_zero, zero_mul, add_zero] at hdet
    have h1am : 0 < 1 - α * μ := (mul_pos_iff_of_pos_left hγ).mp hdet
    exact ⟨by linarith, by linarith⟩
  · exact (modeMatrix_isHurwitzStable_iff_modeDet_pos (by
      simp [modeTrace_apply, fhnJ0_trace]; linarith [hmag])).mpr (by
        simp only [modeDet_apply, fhnJ0_det, mul_zero, zero_mul, add_zero]
        exact mul_pos hγ (by linarith [ham]))

end IsolatedFHNJacobian

section CoupledFHNLinearization

variable {V : Type*}

/-- `n² × (2n)` weight-state coupling block `C` in the linearized FHN adaptive Jacobian. -/
noncomputable def fhnCouplingMatrix [DecidableEq V] (G : SimpleGraph V)
    (a wStar du_h dv_h : ℝ) : Matrix (V × V) (V × Fin 2) ℝ := by
  classical exact Matrix.of fun (p : V × V) (q : V × Fin 2) ↦
    if G.Adj p.1 p.2 then a * wStar * (if q.2 = 0 then du_h else dv_h) *
      ((if p.1 = q.1 then 1 else 0) - (if p.2 = q.1 then 1 else 0)) else 0
theorem fhnCouplingMatrix_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a wStar du_h dv_h : ℝ) :
    fhnCouplingMatrix G a wStar du_h dv_h = Matrix.of fun (p : V × V) (q : V × Fin 2) ↦
      if G.Adj p.1 p.2 then a * wStar * (if q.2 = 0 then du_h else dv_h) *
        ((if p.1 = q.1 then 1 else 0) - (if p.2 = q.1 then 1 else 0)) else 0 := by
  unfold fhnCouplingMatrix; ext p q; simp only [Matrix.of_apply]; split_ifs <;> rfl
@[simp] theorem fhnCouplingMatrix_apply_zero [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a wStar du_h dv_h : ℝ) (i j k : V) :
    fhnCouplingMatrix G a wStar du_h dv_h (i, j) (k, 0) = if G.Adj i j then
      a * wStar * du_h * ((if i = k then 1 else 0) - (if j = k then 1 else 0)) else 0 := by
  simp [fhnCouplingMatrix_def]
@[simp] theorem fhnCouplingMatrix_apply_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a wStar du_h dv_h : ℝ) (i j k : V) :
    fhnCouplingMatrix G a wStar du_h dv_h (i, j) (k, 1) = if G.Adj i j then
      a * wStar * dv_h * ((if i = k then 1 else 0) - (if j = k then 1 else 0)) else 0 := by
  simp [fhnCouplingMatrix_def]
@[simp] theorem fhnCouplingMatrix_zero_zero [DecidableEq V] (G : SimpleGraph V) (a wStar : ℝ) :
    fhnCouplingMatrix G a wStar 0 0 = 0 := by
  classical ext ⟨i, j⟩ ⟨k, b⟩; fin_cases b <;> simp

theorem fhnCouplingMatrix_mulVec [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a wStar du_h dv_h : ℝ) (dz : ((V × Fin 2) ⊕ (V × V)) → ℝ) (i j : V) :
    (fhnCouplingMatrix G a wStar du_h dv_h *ᵥ fun q : V × Fin 2 ↦ dz (Sum.inl q)) (i, j) =
      if G.Adj i j then a * wStar * (du_h * (dz (Sum.inl (i, 0)) - dz (Sum.inl (j, 0))) +
        dv_h * (dz (Sum.inl (i, 1)) - dz (Sum.inl (j, 1)))) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    fhnCouplingMatrix_apply_zero, fhnCouplingMatrix_apply_one]
  by_cases hadj : G.Adj i j
  · simp only [hadj, ↓reduceIte, mul_sub, mul_ite, mul_zero, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_add_distrib,
      mul_one]; ring
  · simp [hadj]

/-- Coupled `(2n + n²) × (2n + n²)` linearized Jacobian matrix `M` of the FitzHugh–Nagumo adaptive
network model at the homogeneous equilibrium. -/
noncomputable def fhnLinearizedMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b wStar du_h dv_h : ℝ) :
    Matrix ((V × Fin 2) ⊕ (V × V)) ((V × Fin 2) ⊕ (V × V)) ℝ :=
  linearizedBlockLowerMatrix G (fhnJ0 μ γ α) wStar D_u D_v
    (fhnCouplingMatrix G a wStar du_h dv_h) (-b * wStar)
theorem fhnLinearizedMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b wStar du_h dv_h : ℝ) :
    fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h =
      linearizedBlockLowerMatrix G (fhnJ0 μ γ α) wStar D_u D_v
        (fhnCouplingMatrix G a wStar du_h dv_h) (-b * wStar) := by unfold fhnLinearizedMatrix; rfl

/-- **Characteristic polynomial of `fhnLinearizedMatrix`**:
eigenvalues are those of `n` decoupled `2 × 2` mode matrices together with `-b w*` (multiplicity
`2E`) and `0` (multiplicity `n² - 2E`). -/
theorem fhnLinearizedMatrix_charpoly [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ γ α D_u D_v a b wStar du_h dv_h : ℝ) :
    (fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h).charpoly =
      (∏ x : V, (modeMatrix (fhnJ0 μ γ α) wStar D_u D_v
        ((unweightedLaplacian_isHermitian G).eigenvalues x)).charpoly) *
      (Polynomial.X - Polynomial.C (-b * wStar)) ^ (2 * G.edgeFinset.card) *
      Polynomial.X ^ (Fintype.card V ^ 2 - 2 * G.edgeFinset.card) := by
  rw [fhnLinearizedMatrix_def, charpoly_linearizedBlockLowerMatrix]

/-- Joint state vector field of the coupled FitzHugh–Nagumo adaptive network system on
`((V × Fin 2) ⊕ (V × V)) → ℝ`. -/
noncomputable def fhnAdaptiveSystemRHS [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b : ℝ) (h : ℝ → ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) : ((V × Fin 2) ⊕ (V × V)) → ℝ
  | Sum.inl (i, 0) => speciesURHS G (fhnURHS μ) D_u (fun j ↦ z (Sum.inl (j, 0)))
      (fun j ↦ z (Sum.inl (j, 1))) (fun x y ↦ z (Sum.inr (x, y))) i
  | Sum.inl (i, 1) => speciesVRHS G (fhnVRHS γ α) D_v (fun j ↦ z (Sum.inl (j, 0)))
      (fun j ↦ z (Sum.inl (j, 1))) (fun x y ↦ z (Sum.inr (x, y))) i
  | Sum.inr (i, j) => fhnEdgeWeightRHS G a b h (fun x ↦ z (Sum.inl (x, 0)))
      (fun x ↦ z (Sum.inl (x, 1))) (fun x y ↦ z (Sum.inr (x, y))) i j
theorem fhnAdaptiveSystemRHS_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b : ℝ) (h : ℝ → ℝ → ℝ) (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) :
    fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h z = fun idx ↦ match idx with
      | Sum.inl (i, 0) => speciesURHS G (fhnURHS μ) D_u (fun j ↦ z (Sum.inl (j, 0)))
          (fun j ↦ z (Sum.inl (j, 1))) (fun x y ↦ z (Sum.inr (x, y))) i
      | Sum.inl (i, 1) => speciesVRHS G (fhnVRHS γ α) D_v (fun j ↦ z (Sum.inl (j, 0)))
          (fun j ↦ z (Sum.inl (j, 1))) (fun x y ↦ z (Sum.inr (x, y))) i
      | Sum.inr (i, j) => fhnEdgeWeightRHS G a b h (fun x ↦ z (Sum.inl (x, 0)))
          (fun x ↦ z (Sum.inl (x, 1))) (fun x y ↦ z (Sum.inr (x, y))) i j := by
  ext idx
  rcases idx with ⟨i, c⟩ | ⟨i, j⟩
  · fin_cases c <;> rfl
  · rfl
@[simp] theorem fhnAdaptiveSystemRHS_inl_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b : ℝ) (h : ℝ → ℝ → ℝ) (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) (i : V) :
    fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h z (Sum.inl (i, 0)) =
      speciesURHS G (fhnURHS μ) D_u (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
        (fun x y ↦ z (Sum.inr (x, y))) i := by unfold fhnAdaptiveSystemRHS; rfl
@[simp] theorem fhnAdaptiveSystemRHS_inl_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b : ℝ) (h : ℝ → ℝ → ℝ) (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) (i : V) :
    fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h z (Sum.inl (i, 1)) =
      speciesVRHS G (fhnVRHS γ α) D_v (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
        (fun x y ↦ z (Sum.inr (x, y))) i := by unfold fhnAdaptiveSystemRHS; rfl
@[simp] theorem fhnAdaptiveSystemRHS_inr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b : ℝ) (h : ℝ → ℝ → ℝ) (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) (i j : V) :
    fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h z (Sum.inr (i, j)) =
      fhnEdgeWeightRHS G a b h (fun x ↦ z (Sum.inl (x, 0))) (fun x ↦ z (Sum.inl (x, 1)))
        (fun x y ↦ z (Sum.inr (x, y))) i j := by unfold fhnAdaptiveSystemRHS; rfl

/-- Homogeneous equilibrium state `u_i = 0`, `v_i = 0`, `w_{ij} = a_{ij} w*` in `((V × Fin 2) ⊕
(V × V)) → ℝ`. -/
noncomputable def fhnHomogEquilibriumState (G : SimpleGraph V) (wStar : ℝ) :
    ((V × Fin 2) ⊕ (V × V)) → ℝ := by
  classical exact fun idx ↦ match idx with
    | Sum.inl _ => 0
    | Sum.inr (i, j) => if G.Adj i j then wStar else 0
theorem fhnHomogEquilibriumState_def (G : SimpleGraph V) [DecidableRel G.Adj] (wStar : ℝ) :
    fhnHomogEquilibriumState G wStar = fun idx ↦ match idx with
      | Sum.inl _ => 0
      | Sum.inr (i, j) => if G.Adj i j then wStar else 0 := by
  ext idx
  rcases idx with p | ⟨i, j⟩
  · rfl
  · unfold fhnHomogEquilibriumState
    dsimp only
    split_ifs <;> rfl
@[simp] theorem fhnHomogEquilibriumState_inl (G : SimpleGraph V) (wStar : ℝ) (p : V × Fin 2) :
    fhnHomogEquilibriumState G wStar (Sum.inl p) = 0 := by unfold fhnHomogEquilibriumState; rfl
@[simp] theorem fhnHomogEquilibriumState_inr (G : SimpleGraph V) [DecidableRel G.Adj] (wStar : ℝ)
    (i j : V) :
    fhnHomogEquilibriumState G wStar (Sum.inr (i, j)) = if G.Adj i j then wStar else 0 := by
  unfold fhnHomogEquilibriumState; dsimp only; split_ifs <;> rfl

theorem fhnAdaptiveSystemRHS_fhnHomogEquilibriumState_eq_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {μ γ α D_u D_v a b : ℝ} {h : ℝ → ℝ → ℝ} (hb : b ≠ 0) :
    fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h
      (fhnHomogEquilibriumState G (fhnEquilibriumWeight a b h)) = 0 := by
  classical
  ext idx; rcases idx with ⟨i, c⟩ | ⟨i, j⟩
  · fin_cases c <;> simp [speciesURHS_def, speciesVRHS_def]
  · simp only [fhnAdaptiveSystemRHS_inr, fhnEdgeWeightRHS_def, fhnHomogEquilibriumState_inl,
      fhnHomogEquilibriumState_inr, Pi.zero_apply]
    split_ifs
    · simpa using fhnWeightRHS_equilibrium (h := h) hb
    · rfl

private abbrev fhnCoordProj (idx : (V × Fin 2) ⊕ (V × V)) :
    (((V × Fin 2) ⊕ (V × V)) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V × Fin 2) ⊕ (V × V) ↦ ℝ) idx

private lemma weightedLaplacian_mulVec_eq_sum_adj [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (u : V → ℝ) (i : V) :
    (weightedLaplacian G w *ᵥ u) i = ∑ j : V, if G.Adj i j then w i j * (u j - u i) else 0 := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    weightedLaplacian_apply_same, nodeStrength_def]
  have hdiag : (-∑ j : V, if G.Adj i j then w i j else 0) * u i =
      ∑ j : V, if G.Adj i j then -(w i j * u i) else 0 := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hoff : (∑ j ∈ Finset.univ.erase i, weightedLaplacian G w i j * u j) =
      ∑ j : V, if G.Adj i j then w i j * u j else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show (if G.Adj i i then w i i * u i else 0) = 0 by simp, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [weightedLaplacian_apply_of_ne G w (Finset.ne_of_mem_erase hj).symm]; split_ifs <;> ring
  rw [hdiag, hoff, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

private lemma unweightedLaplacian_mulVec_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → ℝ) (i : V) :
    (unweightedLaplacian G *ᵥ u) i = ∑ j : V, if G.Adj i j then u j - u i else 0 := by
  rw [← one_smul ℝ (unweightedLaplacian G), ← weightedLaplacian_const]
  simpa using weightedLaplacian_mulVec_eq_sum_adj G (fun _ _ ↦ 1) u i

private lemma hasFDerivAt_fhn_diffusion_term [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D wStar : ℝ) (a : Fin 2) (i : V) :
    HasFDerivAt (fun z : ((V × Fin 2) ⊕ (V × V)) → ℝ ↦ D * (weightedLaplacian G
        (fun x y ↦ z (Sum.inr (x, y))) *ᵥ (fun j ↦ z (Sum.inl (j, a)))) i)
      (D • ∑ j : V, if G.Adj i j then
        wStar • (fhnCoordProj (Sum.inl (j, a)) - fhnCoordProj (Sum.inl (i, a))) else 0)
      (fhnHomogEquilibriumState G wStar) := by
  rw [show (fun z : ((V × Fin 2) ⊕ (V × V)) → ℝ ↦ D * (weightedLaplacian G
      (fun x y ↦ z (Sum.inr (x, y))) *ᵥ (fun j ↦ z (Sum.inl (j, a)))) i) =
    fun z ↦ D * ∑ j : V, if G.Adj i j then
      z (Sum.inr (i, j)) * (z (Sum.inl (j, a)) - z (Sum.inl (i, a))) else 0 by
    ext z; congr 1; exact weightedLaplacian_mulVec_eq_sum_adj G _ _ i]
  refine (HasFDerivAt.fun_sum fun j _ ↦ ?_).const_mul D
  split_ifs with hadj
  · refine ((fhnCoordProj (Sum.inr (i, j))).hasFDerivAt.fun_mul
      ((fhnCoordProj (Sum.inl (j, a))).hasFDerivAt.sub
        (fhnCoordProj (Sum.inl (i, a))).hasFDerivAt)).congr_fderiv ?_
    ext dz; simp [fhnCoordProj, hadj]
  · exact hasFDerivAt_const 0 _

private lemma fhn_diffusion_deriv_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D wStar : ℝ) (a : Fin 2) (i : V) (dz : ((V × Fin 2) ⊕ (V × V)) → ℝ) :
    (D • ∑ j : V, if G.Adj i j then
        wStar • (fhnCoordProj (Sum.inl (j, a)) - fhnCoordProj (Sum.inl (i, a))) else 0) dz =
      D * wStar * (unweightedLaplacian G *ᵥ fun j ↦ dz (Sum.inl (j, a))) i := by
  rw [unweightedLaplacian_mulVec_apply]
  simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [fhnCoordProj, mul_assoc]

private lemma fhnLinearizedMatrix_mulVec_inl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b wStar du_h dv_h : ℝ) (dz : ((V × Fin 2) ⊕ (V × V)) → ℝ)
    (i : V) (c : Fin 2) :
    (fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h *ᵥ dz) (Sum.inl (i, c)) =
      (reactionDiffBlock G (fhnJ0 μ γ α) wStar D_u D_v *ᵥ
        fun p : V × Fin 2 ↦ ![dz (Sum.inl (p.1, 0)), dz (Sum.inl (p.1, 1))] p.2) (i, c) := by
  rw [fhnLinearizedMatrix_def, linearizedBlockLowerMatrix_def, Matrix.fromBlocks_mulVec,
    Sum.elim_inl, Matrix.zero_mulVec, add_zero]
  congr 1; ext ⟨q, b'⟩; fin_cases b' <;> rfl

private lemma fhnLinearizedMatrix_mulVec_inr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ γ α D_u D_v a b wStar du_h dv_h : ℝ)
    (dz : ((V × Fin 2) ⊕ (V × V)) → ℝ) (i j : V) :
    (fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h *ᵥ dz) (Sum.inr (i, j)) =
      if G.Adj i j then a * wStar * (du_h * (dz (Sum.inl (i, 0)) - dz (Sum.inl (j, 0))) +
        dv_h * (dz (Sum.inl (i, 1)) - dz (Sum.inl (j, 1)))) + (-b * wStar) * dz (Sum.inr (i, j))
      else 0 := by
  rw [fhnLinearizedMatrix_def, linearizedBlockLowerMatrix_def, Matrix.fromBlocks_mulVec,
    Sum.elim_inr, Pi.add_apply]
  change (fhnCouplingMatrix G a wStar du_h dv_h *ᵥ fun q ↦ dz (Sum.inl q)) (i, j) +
    (((-b * wStar) • adjDiagMatrix G) *ᵥ fun q ↦ dz (Sum.inr q)) (i, j) = _
  rw [fhnCouplingMatrix_mulVec, Matrix.smul_mulVec, Pi.smul_apply, adjDiagMatrix_mulVec,
    smul_eq_mul]; split_ifs <;> ring

/-- **Exact Fréchet derivative linearization**: at `(0, 0, a_{ij} w*)` with `w* = (a / b) h(0,
0) - 1`,
`fhnAdaptiveSystemRHS` has derivative `fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h`. -/
theorem hasFDerivAt_fhnAdaptiveSystem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {μ γ α D_u D_v a b wStar du_h dv_h : ℝ} {h : ℝ → ℝ → ℝ}
    (hb : b ≠ 0) (hw : wStar = fhnEquilibriumWeight a b h)
    (hhderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ h p.1 p.2)
      (du_h • ContinuousLinearMap.fst ℝ ℝ ℝ + dv_h • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0)) :
    HasFDerivAt (fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h)
      (LinearMap.toContinuousLinearMap
        (fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h).mulVecLin)
      (fhnHomogEquilibriumState G wStar) := by
  classical
  let z₀ := fhnHomogEquilibriumState G wStar
  have hpi : HasFDerivAt (fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h)
      (ContinuousLinearMap.pi fun idx ↦ (fhnCoordProj idx).comp (LinearMap.toContinuousLinearMap
        (fhnLinearizedMatrix G μ γ α D_u D_v a b wStar du_h dv_h).mulVecLin)) z₀ := by
    refine hasFDerivAt_pi.mpr fun idx ↦ ?_
    rcases idx with ⟨i, a'⟩ | ⟨i, j⟩
    · fin_cases a'
      · have hcub : HasFDerivAt (fun z : ((V × Fin 2) ⊕ (V × V)) → ℝ ↦
            z (Sum.inl (i, 0)) ^ 3) 0 z₀ :=
          ((fhnCoordProj (Sum.inl (i, 0))).hasFDerivAt.pow 3).congr_fderiv
            (ContinuousLinearMap.ext fun _ ↦ by simp [fhnCoordProj, z₀])
        dsimp
        rw [show (fun z ↦ fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h z (Sum.inl (i, 0))) =
          fun z ↦ μ * z (Sum.inl (i, 0)) - z (Sum.inl (i, 0)) ^ 3 - z (Sum.inl (i, 1)) +
            D_u * (weightedLaplacian G (fun x y ↦ z (Sum.inr (x, y))) *ᵥ
              (fun j ↦ z (Sum.inl (j, 0)))) i by ext z; simp [speciesURHS_def]]
        refine (((((fhnCoordProj (Sum.inl (i, 0))).hasFDerivAt.const_mul μ).sub hcub).sub
          (fhnCoordProj (Sum.inl (i, 1))).hasFDerivAt).fun_add
          (hasFDerivAt_fhn_diffusion_term G D_u wStar 0 i)).congr_fderiv ?_; ext dz
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.mulVecLin_apply, add_apply, sub_apply, zero_apply]
        rw [fhn_diffusion_deriv_apply]
        simp only [fhnCoordProj, ContinuousLinearMap.proj_apply, smul_apply, smul_eq_mul]
        rw [fhnLinearizedMatrix_mulVec_inl]; dsimp
        rw [reactionDiffBlock_mulVec_zero G (fhnJ0 μ γ α) wStar D_u D_v
          (fun p ↦ dz (Sum.inl (p, 0))) (fun p ↦ dz (Sum.inl (p, 1))) i]; simp; ring
      · dsimp
        rw [show (fun z ↦ fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h z (Sum.inl (i, 1))) =
          fun z ↦ γ * (z (Sum.inl (i, 0)) - α * z (Sum.inl (i, 1))) +
            D_v * (weightedLaplacian G (fun x y ↦ z (Sum.inr (x, y))) *ᵥ
              (fun j ↦ z (Sum.inl (j, 1)))) i by ext z; simp [speciesVRHS_def]]
        refine ((((fhnCoordProj (Sum.inl (i, 0))).hasFDerivAt.sub
          ((fhnCoordProj (Sum.inl (i, 1))).hasFDerivAt.const_mul α)).const_mul γ).fun_add
          (hasFDerivAt_fhn_diffusion_term G D_v wStar 1 i)).congr_fderiv ?_; ext dz
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.mulVecLin_apply, add_apply]
        rw [fhn_diffusion_deriv_apply]
        simp only [fhnCoordProj, ContinuousLinearMap.proj_apply, sub_apply, smul_apply,
          smul_eq_mul]
        rw [fhnLinearizedMatrix_mulVec_inl]; dsimp
        rw [reactionDiffBlock_mulVec_one G (fhnJ0 μ γ α) wStar D_u D_v
          (fun p ↦ dz (Sum.inl (p, 0))) (fun p ↦ dz (Sum.inl (p, 1))) i]; simp; ring
    · by_cases hadj : G.Adj i j
      · rw [show (fun z ↦ fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h z (Sum.inr (i, j))) =
          fun z ↦ z (Sum.inr (i, j)) * (a * h (z (Sum.inl (i, 0)) - z (Sum.inl (j, 0)))
            (z (Sum.inl (i, 1)) - z (Sum.inl (j, 1))) - b * (z (Sum.inr (i, j)) + 1)) by
          ext z; simp [hadj]]
        let diffMap := (fhnCoordProj (Sum.inl (i, 0)) - fhnCoordProj (Sum.inl (j, 0))).prod
          (fhnCoordProj (Sum.inl (i, 1)) - fhnCoordProj (Sum.inl (j, 1)))
        have hbr := (((by rwa [show diffMap z₀ = (0, 0) by
            ext <;> simp [diffMap, fhnCoordProj, z₀]] :
            HasFDerivAt (fun p : ℝ × ℝ ↦ h p.1 p.2) _ (diffMap z₀)).comp z₀
          diffMap.hasFDerivAt).const_mul a).sub
          (((fhnCoordProj (Sum.inr (i, j))).hasFDerivAt.add_const (1 : ℝ)).const_mul b)
        refine ((fhnCoordProj (Sum.inr (i, j))).hasFDerivAt.fun_mul hbr).congr_fderiv ?_; ext dz
        have heq_w : a * h 0 0 - b * (wStar + 1) = 0 := by
          rw [hw, fhnEquilibriumWeight_def]; field_simp [hb]; ring
        simp [fhnCoordProj, diffMap, LinearMap.coe_toContinuousLinearMap',
          z₀, hadj, heq_w, fhnLinearizedMatrix_mulVec_inr]; ring
      · rw [show (fun z ↦ fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h z (Sum.inr (i, j))) =
          fun _ ↦ 0 by ext z; simp [hadj]]
        refine (hasFDerivAt_const (0 : ℝ) z₀).congr_fderiv ?_; ext dz
        simp [fhnCoordProj, LinearMap.coe_toContinuousLinearMap',
          fhnLinearizedMatrix_mulVec_inr, hadj]
  exact hpi.congr_fderiv (by ext dz idx; simp)

/-- **Vanishing gradient of even adaptive kernels at `(0, 0)`**: if `h(-x, -y) = h(x, y)` for all
`x, y`, then any Fréchet derivative of `h` at `(0, 0)`
is identically `0` (so `fhnCouplingMatrix G a wStar 0 0 = 0`). -/
theorem fderiv_even_kernel_zero {h : ℝ → ℝ → ℝ} (heven : ∀ x y, h (-x) (-y) = h x y)
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hh : HasFDerivAt (fun p : ℝ × ℝ ↦ h p.1 p.2) L (0, 0)) : L = 0 := by
  let negMap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := -(ContinuousLinearMap.id ℝ (ℝ × ℝ))
  have hc := (by simpa [negMap] using hh :
    HasFDerivAt (fun p : ℝ × ℝ ↦ h p.1 p.2) L (negMap (0, 0))).comp (0, 0) negMap.hasFDerivAt
  rw [show (fun p : ℝ × ℝ ↦ h p.1 p.2) ∘ negMap = fun p : ℝ × ℝ ↦ h p.1 p.2 by
    ext p; simp [negMap, heven]] at hc
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have hp := congrFun (congrArg DFunLike.coe (hc.unique hh)) p
  simp only [negMap, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, zero_apply] at hp ⊢; linarith

/-- Active-edge restriction of `fhnCouplingMatrix` to `{p : V × V // G.Adj p.1 p.2}`. -/
noncomputable def fhnActiveCouplingMatrix [DecidableEq V] (G : SimpleGraph V)
    (a wStar du_h dv_h : ℝ) : Matrix {p : V × V // G.Adj p.1 p.2} (V × Fin 2) ℝ :=
  Matrix.of fun (p : {p : V × V // G.Adj p.1 p.2}) (q : V × Fin 2) ↦
    fhnCouplingMatrix G a wStar du_h dv_h p.1 q

theorem fhnActiveCouplingMatrix_def [DecidableEq V] (G : SimpleGraph V)
    (a wStar du_h dv_h : ℝ) :
    fhnActiveCouplingMatrix G a wStar du_h dv_h =
      Matrix.of fun (p : {p : V × V // G.Adj p.1 p.2}) (q : V × Fin 2) ↦
        fhnCouplingMatrix G a wStar du_h dv_h p.1 q := by
  unfold fhnActiveCouplingMatrix; rfl

/-- Homogeneous FHN equilibrium `(0, 0, w*)` on the `(2n + 2E)`-dimensional active-edge
subspace. -/
noncomputable def fhnHomogEquilibriumActiveState (G : SimpleGraph V) (wStar : ℝ) :
    ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ :=
  activeEdgeProj G (fhnHomogEquilibriumState G wStar)

theorem fhnHomogEquilibriumActiveState_def (G : SimpleGraph V) (wStar : ℝ) :
    fhnHomogEquilibriumActiveState G wStar =
      activeEdgeProj G (fhnHomogEquilibriumState G wStar) := by
  unfold fhnHomogEquilibriumActiveState; rfl

@[simp] theorem fhnHomogEquilibriumActiveState_inl (G : SimpleGraph V) (wStar : ℝ) (p : V × Fin 2) :
    fhnHomogEquilibriumActiveState G wStar (Sum.inl p) = 0 := by
  simp [fhnHomogEquilibriumActiveState_def]

@[simp] theorem fhnHomogEquilibriumActiveState_inr (G : SimpleGraph V) (wStar : ℝ)
    (p : {p : V × V // G.Adj p.1 p.2}) :
    fhnHomogEquilibriumActiveState G wStar (Sum.inr p) = wStar := by
  classical
  rcases p with ⟨⟨i, j⟩, hadj⟩
  simp [fhnHomogEquilibriumActiveState_def, hadj]

/-- Active-edge restriction of `fhnAdaptiveSystemRHS` on
`((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ`. -/
noncomputable def fhnAdaptiveSystemActiveRHS [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b : ℝ) (h : ℝ → ℝ → ℝ)
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) :
    ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ :=
  activeEdgeProj G (fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h (activeEdgeEmbed G y))

theorem fhnAdaptiveSystemActiveRHS_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (μ γ α D_u D_v a b : ℝ) (h : ℝ → ℝ → ℝ)
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) :
    fhnAdaptiveSystemActiveRHS G μ γ α D_u D_v a b h y =
      activeEdgeProj G (fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h (activeEdgeEmbed G y)) := by
  unfold fhnAdaptiveSystemActiveRHS; rfl

private lemma activeEdgeEmbed_fhnHomogEquilibriumActiveState (G : SimpleGraph V) (wStar : ℝ) :
    activeEdgeEmbed G (fhnHomogEquilibriumActiveState G wStar) =
      fhnHomogEquilibriumState G wStar := by
  classical
  ext idx
  rcases idx with p | ⟨i, j⟩
  · simp
  · by_cases hadj : G.Adj i j <;> simp [hadj]

theorem fhnAdaptiveSystemActiveRHS_eq_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {μ γ α D_u D_v a b : ℝ} {h : ℝ → ℝ → ℝ} (hb : b ≠ 0) :
    fhnAdaptiveSystemActiveRHS G μ γ α D_u D_v a b h
      (fhnHomogEquilibriumActiveState G (fhnEquilibriumWeight a b h)) = 0 := by
  rw [fhnAdaptiveSystemActiveRHS_def, activeEdgeEmbed_fhnHomogEquilibriumActiveState,
    fhnAdaptiveSystemRHS_fhnHomogEquilibriumState_eq_zero G hb]
  ext idx
  rcases idx with p | p <;> simp

/-- **Exact Fréchet derivative of `fhnAdaptiveSystemActiveRHS`** at
`fhnHomogEquilibriumActiveState G wStar`. -/
theorem hasFDerivAt_fhnAdaptiveSystemActive [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {μ γ α D_u D_v a b wStar du_h dv_h : ℝ} {h : ℝ → ℝ → ℝ}
    (hb : b ≠ 0) (hw : wStar = fhnEquilibriumWeight a b h)
    (hhderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ h p.1 p.2)
      (du_h • ContinuousLinearMap.fst ℝ ℝ ℝ + dv_h • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0)) :
    HasFDerivAt (fhnAdaptiveSystemActiveRHS G μ γ α D_u D_v a b h)
      (LinearMap.toContinuousLinearMap
        (activeEdgeMatrix G (fhnJ0 μ γ α) wStar D_u D_v
          (fhnActiveCouplingMatrix G a wStar du_h dv_h) (-b * wStar)).mulVecLin)
      (fhnHomogEquilibriumActiveState G wStar) := by
  have hsys := hasFDerivAt_fhnAdaptiveSystem G (μ := μ) (γ := γ) (α := α) (D_u := D_u)
    (D_v := D_v) hb hw hhderiv
  have hembed : HasFDerivAt (activeEdgeEmbed G) (activeEdgeEmbedCLM G)
      (fhnHomogEquilibriumActiveState G wStar) := by
    have hclm := (activeEdgeEmbedCLM G).hasFDerivAt
      (x := fhnHomogEquilibriumActiveState G wStar)
    rwa [show (⇑(activeEdgeEmbedCLM G)) = activeEdgeEmbed G from
      funext (activeEdgeEmbedCLM_apply G)] at hclm
  have hproj : HasFDerivAt (activeEdgeProj G) (activeEdgeProjCLM G)
      (fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h
        (activeEdgeEmbed G (fhnHomogEquilibriumActiveState G wStar))) := by
    have hclm := (activeEdgeProjCLM G).hasFDerivAt
      (x := fhnAdaptiveSystemRHS G μ γ α D_u D_v a b h
        (activeEdgeEmbed G (fhnHomogEquilibriumActiveState G wStar)))
    rwa [show (⇑(activeEdgeProjCLM G)) = activeEdgeProj G from
      funext (activeEdgeProjCLM_apply G)] at hclm
  rw [← activeEdgeEmbed_fhnHomogEquilibriumActiveState G wStar] at hsys
  have hcomp := hproj.comp (fhnHomogEquilibriumActiveState G wStar)
    (hsys.comp (fhnHomogEquilibriumActiveState G wStar) hembed)
  change HasFDerivAt (fhnAdaptiveSystemActiveRHS G μ γ α D_u D_v a b h) _ _ at hcomp
  refine hcomp.congr_fderiv ?_
  rw [fhnLinearizedMatrix_def,
    activeEdgeProjCLM_comp_linearizedBlockLowerMatrix_comp_activeEdgeEmbedCLM,
    ← fhnActiveCouplingMatrix_def]

/-- **Local exponential stability of the nonlinear FitzHugh–Nagumo active-edge ODE**
`fhnAdaptiveSystemActiveRHS` around `fhnHomogEquilibriumActiveState G wStar`. -/
theorem exists_ball_localExpDecay_fhnAdaptiveSystem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hedge : G.edgeFinset.Nonempty)
    {μ γ α D_u D_v a b wStar du_h dv_h : ℝ} {h : ℝ → ℝ → ℝ}
    (hb : 0 < b) (hah : b < a * h 0 0) (hw : wStar = fhnEquilibriumWeight a b h)
    (hhderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ h p.1 p.2)
      (du_h • ContinuousLinearMap.fst ℝ ℝ ℝ + dv_h • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (hmodes : ∀ m : V, (modeMatrix (fhnJ0 μ γ α) wStar D_u D_v
      ((unweightedLaplacian_isHermitian G).eigenvalues m)).IsHurwitzStable)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ c_exp > (0 : ℝ),
      ∀ y : ℝ → ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ,
        ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y
            (fhnAdaptiveSystemActiveRHS G μ γ α D_u D_v a b h (y t))
            (Set.Ici 0) t) →
        ‖y 0 - fhnHomogEquilibriumActiveState G wStar‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖y t - fhnHomogEquilibriumActiveState G wStar‖ < r ∧
          ‖y t - fhnHomogEquilibriumActiveState G wStar‖ ≤
            K * Real.exp (-c_exp * t) *
              ‖y 0 - fhnHomogEquilibriumActiveState G wStar‖ := by
  have hwStar_pos : 0 < wStar := hw ▸ fhnEquilibriumWeight_pos hb hah
  have hcw : -b * wStar < 0 := by nlinarith
  have hF0 : fhnAdaptiveSystemActiveRHS G μ γ α D_u D_v a b h
      (fhnHomogEquilibriumActiveState G wStar) = 0 := by
    rw [hw]
    exact fhnAdaptiveSystemActiveRHS_eq_zero G hb.ne'
  exact exists_ball_localExpDecay_activeEdge G hedge (fhnJ0 μ γ α) wStar D_u D_v
    (fhnActiveCouplingMatrix G a wStar du_h dv_h) (-b * wStar) hcw hmodes hr hF0
    (hasFDerivAt_fhnAdaptiveSystemActive G hb.ne' hw hhderiv)

end CoupledFHNLinearization

section FHNTuringCriteria

/-- **Continuous Turing instability conditions for FitzHugh–Nagumo**:
`IsContinuousTuringUnstable (fhnJ0 μ γ α) D_u D_v` holds if and only if
`α γ D_u < μ D_v` and `(1 - α μ) γ - (-α γ D_u + μ D_v)² / (4 D_u D_v) < 0`. -/
theorem fhn_isContinuousTuringUnstable_iff {μ γ α D_u D_v : ℝ} :
    IsContinuousTuringUnstable (fhnJ0 μ γ α) D_u D_v ↔ α * γ * D_u < μ * D_v ∧
      (1 - α * μ) * γ - (-α * γ * D_u + μ * D_v) ^ 2 / (4 * D_u * D_v) < 0 := by
  rw [isContinuousTuringUnstable_def, fhnJ0_det, fhnJ0_zero_zero, fhnJ0_one_one,
    show D_u * (-α * γ) + D_v * μ = -α * γ * D_u + μ * D_v by ring,
    show γ * (1 - α * μ) = (1 - α * μ) * γ by ring, and_comm]
  exact and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ Iff.rfl

/-- **Full continuous FHN Turing pattern conditions**: for `γ > 0`,
isolated Hurwitz stability together with `IsContinuousTuringUnstable` is equivalent to
`α μ < 1`, `μ < α γ`, `α γ D_u < μ D_v`, and
`(1 - α μ) γ - (-α γ D_u + μ D_v)² / (4 D_u D_v) < 0`. -/
theorem fhn_turing_conditions_iff {μ γ α D_u D_v : ℝ} (hγ : 0 < γ) :
    ((fhnJ0 μ γ α).IsHurwitzStable ∧ IsContinuousTuringUnstable (fhnJ0 μ γ α) D_u D_v) ↔
      α * μ < 1 ∧ μ < α * γ ∧ α * γ * D_u < μ * D_v ∧
        (1 - α * μ) * γ - (-α * γ * D_u + μ * D_v) ^ 2 / (4 * D_u * D_v) < 0 := by
  rw [fhnJ0_isHurwitzStable_iff hγ, fhn_isContinuousTuringUnstable_iff, and_assoc]

private lemma fhn_discriminant_factor {μ γ α D_u D_v : ℝ} (hDu : 0 < D_u) (hDv : 0 < D_v) :
    Real.sqrt ((D_u * fhnJ0 μ γ α 1 1 + D_v * fhnJ0 μ γ α 0 0) ^ 2 -
        4 * D_u * D_v * (fhnJ0 μ γ α).det) = (D_u * D_v) *
      Real.sqrt ((μ / D_u - α * γ / D_v) ^ 2 - 4 * γ * (1 - μ * α) / (D_u * D_v)) := by
  rw [fhnJ0_one_one, fhnJ0_zero_zero, fhnJ0_det,
    show (D_u * (-α * γ) + D_v * μ) ^ 2 - 4 * D_u * D_v * (γ * (1 - α * μ)) =
      (D_u * D_v) ^ 2 * ((μ / D_u - α * γ / D_v) ^ 2 - 4 * γ * (1 - μ * α) / (D_u * D_v)) by
      field_simp [hDu.ne', hDv.ne']; ring,
    Real.sqrt_mul (sq_nonneg (D_u * D_v)), Real.sqrt_sq (mul_pos hDu hDv).le]

/-- **Lower unstable Laplacian threshold `Λ_-` for FitzHugh–Nagumo**: matches Eq. (S-17). -/
theorem fhn_unstableBandLower_eq {μ γ α wStar D_u D_v : ℝ}
    (hw : 0 < wStar) (hDu : 0 < D_u) (hDv : 0 < D_v) :
    unstableBandLower (fhnJ0 μ γ α) wStar D_u D_v =
      -(1 / wStar) * (μ / (2 * D_u) - α * γ / (2 * D_v)) - (1 / (2 * wStar)) *
        Real.sqrt ((μ / D_u - α * γ / D_v) ^ 2 - 4 * γ * (1 - μ * α) / (D_u * D_v)) := by
  rw [unstableBandLower_def, fhn_discriminant_factor hDu hDv, fhnJ0_one_one, fhnJ0_zero_zero]
  field_simp [hw.ne', hDu.ne', hDv.ne']; ring

/-- **Upper unstable Laplacian threshold `Λ_+` for FitzHugh–Nagumo**: matches Eq. (S-17). -/
theorem fhn_unstableBandUpper_eq {μ γ α wStar D_u D_v : ℝ}
    (hw : 0 < wStar) (hDu : 0 < D_u) (hDv : 0 < D_v) :
    unstableBandUpper (fhnJ0 μ γ α) wStar D_u D_v =
      -(1 / wStar) * (μ / (2 * D_u) - α * γ / (2 * D_v)) + (1 / (2 * wStar)) *
        Real.sqrt ((μ / D_u - α * γ / D_v) ^ 2 - 4 * γ * (1 - μ * α) / (D_u * D_v)) := by
  rw [unstableBandUpper_def, fhn_discriminant_factor hDu hDv, fhnJ0_one_one, fhnJ0_zero_zero]
  field_simp [hw.ne', hDu.ne', hDv.ne']; ring

/-- **Nonlinear FHN local exponential stability outside `[Λ_-, Λ_+]`**: when `0 < b < a h(0, 0)`,
`μ < α γ`, `0 < D_u`, `0 < D_v`, and every Laplacian eigenvalue lies outside `[Λ_-, Λ_+]`,
the nonlinear active-edge ODE `fhnAdaptiveSystemActiveRHS` is locally exponentially stable around
`fhnHomogEquilibriumActiveState G wStar`. -/
theorem exists_ball_localExpDecay_fhnAdaptiveSystem_of_forall_eigenvalue_not_mem
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedge : G.edgeFinset.Nonempty)
    {μ γ α D_u D_v a b wStar du_h dv_h : ℝ} {h : ℝ → ℝ → ℝ}
    (hb : 0 < b) (hah : b < a * h 0 0) (hw : wStar = fhnEquilibriumWeight a b h)
    (hhderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ h p.1 p.2)
      (du_h • ContinuousLinearMap.fst ℝ ℝ ℝ + dv_h • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0))
    (htr : μ < α * γ) (hDu : 0 < D_u) (hDv : 0 < D_v)
    (hT : IsContinuousTuringUnstable (fhnJ0 μ γ α) D_u D_v)
    (hnot : ∀ m : V, (unweightedLaplacian_isHermitian G).eigenvalues m ∉
      Set.Icc (unstableBandLower (fhnJ0 μ γ α) wStar D_u D_v)
        (unstableBandUpper (fhnJ0 μ γ α) wStar D_u D_v))
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ c_exp > (0 : ℝ),
      ∀ y : ℝ → ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ,
        ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y
            (fhnAdaptiveSystemActiveRHS G μ γ α D_u D_v a b h (y t))
            (Set.Ici 0) t) →
        ‖y 0 - fhnHomogEquilibriumActiveState G wStar‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖y t - fhnHomogEquilibriumActiveState G wStar‖ < r ∧
          ‖y t - fhnHomogEquilibriumActiveState G wStar‖ ≤
            K * Real.exp (-c_exp * t) *
              ‖y 0 - fhnHomogEquilibriumActiveState G wStar‖ := by
  have hwStar_pos : 0 < wStar := hw ▸ fhnEquilibriumWeight_pos hb hah
  have hJ0_tr : (fhnJ0 μ γ α).trace < 0 := by
    rw [fhnJ0_trace]
    linarith
  exact exists_ball_localExpDecay_fhnAdaptiveSystem G hedge hb hah hw hhderiv
    ((isHurwitzStable_reactionDiffBlock_iff G (fhnJ0 μ γ α) wStar D_u D_v).mp
      (isHurwitzStable_reactionDiffBlock_of_forall_eigenvalue_not_mem G (fhnJ0 μ γ α)
        wStar D_u D_v hJ0_tr hwStar_pos hDu hDv hT hnot))
    hr

end FHNTuringCriteria

section CompleteGraphK15Witness

/-- **Concrete `K_{15}` FitzHugh–Nagumo Turing instability witness (`MainDocument.tex:664–667`,
Fig. 10)**: with `a = 1`, `b = 0.5`, `c = 12`, `α = 0.5`, `μ = 1.8`,
`γ = 4`, `D_u = 0.1`, `D_v = 1.0`, the equilibrium weight is `w* = 1`, the isolated equilibrium is
Hurwitz stable, continuous Turing instability holds, and the nontrivial Laplacian eigenvalue
`Λ = -15` of `K_{15}` (`⊤ : SimpleGraph (Fin 15)`) lies inside `(Λ_-, Λ_+)` with positive
dispersion relation `ρ(-15) > 0`. -/
theorem fhn_k15_turing_witness :
    let J₀ := fhnJ0 1.8 4 0.5
    let wStar := fhnEquilibriumWeight 1 0.5 (gaussianAdaptiveKernel 12)
    wStar = 1 ∧ J₀.IsHurwitzStable ∧ IsContinuousTuringUnstable J₀ 0.1 1.0 ∧
      (∃ α : Fin 15, (unweightedLaplacian_isHermitian (⊤ : SimpleGraph (Fin 15))).eigenvalues α =
        -(15 : ℝ)) ∧
      -(15 : ℝ) ∈ Set.Ioo (unstableBandLower J₀ wStar 0.1 1.0)
        (unstableBandUpper J₀ wStar 0.1 1.0) ∧
      0 < dispersionRel J₀ wStar 0.1 1.0 (-15) := by
  intro J₀ wStar
  have hw : wStar = 1 := by simp [wStar, fhnEquilibriumWeight_def]; norm_num
  have hstab : J₀.IsHurwitzStable := by
    rw [fhnJ0_isHurwitzStable_iff (by norm_num : (0 : ℝ) < 4)]; norm_num
  have hturing : IsContinuousTuringUnstable J₀ 0.1 1.0 := by
    rw [fhn_isContinuousTuringUnstable_iff]; norm_num
  have heig : ∃ α : Fin 15,
      (unweightedLaplacian_isHermitian (⊤ : SimpleGraph (Fin 15))).eigenvalues α = -(15 : ℝ) := by
    let hL := unweightedLaplacian_isHermitian (⊤ : SimpleGraph (Fin 15))
    rw [← Set.mem_range, ← hL.spectrum_real_eq_range_eigenvalues, spectrum.mem_iff]
    simp only [Algebra.algebraMap_eq_smul_one]; intro hu; obtain ⟨M, hM⟩ := hu.exists_left_inv
    let v : Fin 15 → ℝ := Pi.single 0 1 - Pi.single 1 1
    have hv_ne : v ≠ 0 := fun h0 ↦ by have hv0 : v 0 = 0 := congrFun h0 0; simp [v] at hv0
    have hLv : unweightedLaplacian (⊤ : SimpleGraph (Fin 15)) *ᵥ v = (-15 : ℝ) • v := by
      ext i; rw [unweightedLaplacian_mulVec_apply, show (∑ j : Fin 15,
          if (⊤ : SimpleGraph (Fin 15)).Adj i j then v j - v i else 0) =
          ∑ j : Fin 15, (v j - v i) from
        Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i = j <;> simp [hij],
        Finset.sum_sub_distrib, show ∑ j : Fin 15, v j = 0 by simp [v], Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp
    exact hv_ne (by
      have hc := congrArg (M *ᵥ ·) (show ((-(15 : ℝ)) • (1 : Matrix (Fin 15) (Fin 15) ℝ) -
          unweightedLaplacian (⊤ : SimpleGraph (Fin 15))) *ᵥ v = 0 by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hLv, sub_self])
      rwa [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, Matrix.mulVec_zero] at hc)
  have hband : -(15 : ℝ) ∈ Set.Ioo (unstableBandLower J₀ wStar 0.1 1.0)
      (unstableBandUpper J₀ wStar 0.1 1.0) :=
    (modeDet_neg_iff_mem_Ioo_unstableBand (hw ▸ zero_lt_one) (by norm_num) (by norm_num)
      hturing).mp (by rw [hw]; simp [J₀, modeDet_apply, fhnJ0_det]; norm_num)
  have hdisp : 0 < dispersionRel J₀ wStar 0.1 1.0 (-15) :=
    (dispersionRel_pos_iff_mem_Ioo_unstableBand (by simp [J₀, fhnJ0_trace]; norm_num)
      (hw ▸ zero_lt_one) (by norm_num) (by norm_num) hturing (by norm_num)).mpr hband
  exact ⟨hw, hstab, hturing, heig, hband, hdisp⟩

/-- **Positive real eigenvalue of `fhnLinearizedMatrix` on `K_{15}`**:
the `(30 + 225) × (30 + 225)` coupled FHN Jacobian on `K_{15}` admits `lam > 0`. -/
theorem fhn_k15_linearizedMatrix_exists_pos_eigenvalue :
    ∃ (lam : ℝ) (z : ((Fin 15 × Fin 2) ⊕ (Fin 15 × Fin 15)) → ℝ), 0 < lam ∧ z ≠ 0 ∧
      fhnLinearizedMatrix (⊤ : SimpleGraph (Fin 15)) 1.8 4 0.5 0.1 1.0 1 0.5 1 0 0 *ᵥ z =
        lam • z := by
  obtain ⟨hw, _, hturing, ⟨α, hα⟩, hband, _⟩ := fhn_k15_turing_witness
  rw [fhnLinearizedMatrix_def]
  exact exists_pos_eigenvalue_linearizedBlockLowerMatrix_of_eigenvalue_mem_unstableBand
    (⊤ : SimpleGraph (Fin 15)) (fhnJ0 1.8 4 0.5) 1 0.1 1.0
    (fhnCouplingMatrix (⊤ : SimpleGraph (Fin 15)) 1 1 0 0) (by norm_num)
    zero_lt_one (by norm_num) (by norm_num) hturing ⟨α, by rwa [hα, ← hw]⟩

end CompleteGraphK15Witness

end

end Papers.arxiv_2509_10124
