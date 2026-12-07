module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello, "Cheap
   and stable quadrature on polyhedral elements", arXiv:2502.03446 (v1),
   https://arxiv.org/abs/2502.03446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2502_03446.PolyhedralDomains
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.BoundedVariation.ReducedBoundary

/-!
# Un-Decomposed Multiply-Connected 3D Square-Torus Prism (`torusPrismDomain`)

Certifies an un-decomposed multiply-connected polyhedral Lipschitz domain in `ℝ³`
(`Section 3 Step (ii)` of Sommariva and Vianello, `arXiv:2502.03446v1`):

* `torusPrismDomain`: `(-1/2, 1/2)^3 ∩ {x | 1/4 < |x 0| ∨ 1/4 < |x 1|}`, a 3D square prism
  pierced by a central through-hole `|x₀| ≤ 1/4, |x₁| ≤ 1/4` (`torusPrismHoleDisjoint`,
  `not_convex_torusPrismDomain`, `volume_torusPrismDomain_pos`).
* `torusPrismFace : Fin 10 → Set (EuclideanSpace ℝ (Fin 3))` and `torusPrismNormal`: the 10
  exterior planar faces (4 outer walls, 4 inner hole walls, 2 annular top/bottom caps) and
  their outward unit normals.
* `isBoundedLipschitzDomain_torusPrismDomain`, `frontier_torusPrismDomain_eq_iUnion_torusPrismFace`,
  `pairwise_disjoint_ae_torusPrismFace`, and `ae_halfSpace_torusPrismFace`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_03446

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

private lemma lipschitz_coord_add' (k : Fin 3) (b : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    |(x k + b) - (y k + b)| ≤ 1 * ‖x - y‖ := by
  rw [one_mul, show (x k + b) - (y k + b) = (x - y) k by simp]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k

private lemma lipschitz_neg_coord_add' (k : Fin 3) (b : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    |(b - x k) - (b - y k)| ≤ 1 * ‖x - y‖ := by
  rw [one_mul, show (b - x k) - (b - y k) = -((x - y) k) by rw [PiLp.sub_apply]; ring, abs_neg]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k

private lemma lipschitz_min' {L : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) (x y : EuclideanSpace ℝ (Fin 3)) :
    |min (f x) (g x) - min (f y) (g y)| ≤ L * ‖x - y‖ := by
  rw [abs_le]
  have hfx := abs_le.mp (hf x y); have hgx := abs_le.mp (hg x y)
  rcases min_cases (f x) (g x) with ⟨hfx, _⟩ | ⟨hfx, _⟩ <;>
    rcases min_cases (f y) (g y) with ⟨hfy, _⟩ | ⟨hfy, _⟩ <;>
    rw [hfx, hfy] <;> constructor <;> linarith

private lemma lipschitz_max' {L : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) (x y : EuclideanSpace ℝ (Fin 3)) :
    |max (f x) (g x) - max (f y) (g y)| ≤ L * ‖x - y‖ := by
  rw [abs_le]
  have hfx := abs_le.mp (hf x y); have hgx := abs_le.mp (hg x y)
  rcases max_cases (f x) (g x) with ⟨hfx, _⟩ | ⟨hfx, _⟩ <;>
    rcases max_cases (f y) (g y) with ⟨hfy, _⟩ | ⟨hfy, _⟩ <;>
    rw [hfx, hfy] <;> constructor <;> linarith

/-- Un-decomposed multiply-connected open 3D square-torus prism in `EuclideanSpace ℝ (Fin 3)`
with through-hole `|x₀| ≤ 1/4, |x₁| ≤ 1/4`:
`(-1/2, 1/2)^3 ∩ {x | 1/4 < |x 0| ∨ 1/4 < |x 1|}`. -/
def torusPrismDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | -1 / 2 < x 0 ∧ x 0 < 1 / 2 ∧ -1 / 2 < x 1 ∧ x 1 < 1 / 2 ∧
    -1 / 2 < x 2 ∧ x 2 < 1 / 2 ∧ (1 / 4 < |x 0| ∨ 1 / 4 < |x 1|)}

@[grind =]
theorem mem_torusPrismDomain_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ torusPrismDomain ↔ -1 / 2 < x 0 ∧ x 0 < 1 / 2 ∧ -1 / 2 < x 1 ∧ x 1 < 1 / 2 ∧
      -1 / 2 < x 2 ∧ x 2 < 1 / 2 ∧ (1 / 4 < |x 0| ∨ 1 / 4 < |x 1|) := Iff.rfl

theorem isOpen_torusPrismDomain : IsOpen torusPrismDomain := by
  have hc : ∀ k : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) := fun k ↦
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
  refine (isOpen_lt continuous_const (hc 0)).inter
    ((isOpen_lt (hc 0) continuous_const).inter
    ((isOpen_lt continuous_const (hc 1)).inter
    ((isOpen_lt (hc 1) continuous_const).inter
    ((isOpen_lt continuous_const (hc 2)).inter
    ((isOpen_lt (hc 2) continuous_const).inter
    ((isOpen_lt continuous_const (hc 0).abs).union
      (isOpen_lt continuous_const (hc 1).abs)))))))

theorem isBounded_torusPrismDomain : Bornology.IsBounded torusPrismDomain := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun p hp ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg p) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, _⟩ := mem_torusPrismDomain_iff.mp hp
  nlinarith

theorem torusPrismDomain_subset_refCube :
    WithLp.ofLp '' torusPrismDomain ⊆
      {x : Fin 3 → ℝ | ∀ k : Fin 3, x k ∈ Set.Icc (-1) 1} := by
  rintro _ ⟨p, hp, rfl⟩ k
  obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, _⟩ := mem_torusPrismDomain_iff.mp hp
  fin_cases k <;> dsimp <;> constructor <;> linarith

theorem not_convex_torusPrismDomain : ¬ Convex ℝ torusPrismDomain := by
  intro hconv
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-3 / 8, 0, 0]
  let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 8, 0, 0]
  have hp1 : p₁ ∈ torusPrismDomain := mem_torusPrismDomain_iff.mpr (by norm_num [p₁])
  have hp2 : p₂ ∈ torusPrismDomain := mem_torusPrismDomain_iff.mpr (by norm_num [p₂])
  have hmid := hconv hp1 hp2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, _, _, h0 | h1⟩ := mem_torusPrismDomain_iff.mp hmid
  · norm_num [p₁, p₂] at h0
  · norm_num [p₁, p₂] at h1

theorem volume_torusPrismDomain_pos : 0 < volume.real (WithLp.ofLp '' torusPrismDomain) := by
  let B₀ : Set (Fin 3 → ℝ) := Set.univ.pi fun k : Fin 3 ↦
    if k = 0 then Set.Ioo (-1 / 2 : ℝ) (-1 / 4) else Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hB₀_sub : B₀ ⊆ WithLp.ofLp '' torusPrismDomain := fun x hx ↦ by
    rw [Set.mem_univ_pi] at hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1 h2
    refine ⟨WithLp.toLp 2 x, mem_torusPrismDomain_iff.mpr
      ⟨h0.1, by linarith [h0.2], h1.1, h1.2, h2.1, h2.2, Or.inl ?_⟩, rfl⟩
    rw [abs_of_neg (by linarith [h0.2])]; linarith [h0.2]
  have hB₀_pos : 0 < volume B₀ := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi, Fin.prod_univ_three]
    simp [Real.volume_Ioo]; norm_num
  have hsub_pi : {x : Fin 3 → ℝ | ∀ k : Fin 3, x k ∈ Set.Icc (-1 : ℝ) 1} =
      Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1 := Set.ext fun _ ↦ Set.mem_univ_pi.symm
  have hlt_top : volume (WithLp.ofLp '' torusPrismDomain) < ⊤ :=
    (measure_mono torusPrismDomain_subset_refCube).trans_lt
      (hsub_pi ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top)
  exact ENNReal.toReal_pos (hB₀_pos.trans_le (measure_mono hB₀_sub)).ne' hlt_top.ne

private def torusPrismClosure : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | -1 / 2 ≤ x 0 ∧ x 0 ≤ 1 / 2 ∧ -1 / 2 ≤ x 1 ∧ x 1 ≤ 1 / 2 ∧
    -1 / 2 ≤ x 2 ∧ x 2 ≤ 1 / 2 ∧ (1 / 4 ≤ |x 0| ∨ 1 / 4 ≤ |x 1|)}

private lemma isClosed_torusPrismClosure : IsClosed torusPrismClosure := by
  have hc : ∀ k : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) := fun k ↦
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
  refine (isClosed_le continuous_const (hc 0)).inter
    ((isClosed_le (hc 0) continuous_const).inter
    ((isClosed_le continuous_const (hc 1)).inter
    ((isClosed_le (hc 1) continuous_const).inter
    ((isClosed_le continuous_const (hc 2)).inter
    ((isClosed_le (hc 2) continuous_const).inter
    ((isClosed_le continuous_const (hc 0).abs).union
      (isClosed_le continuous_const (hc 1).abs)))))))

private def torusDir (z : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : ℝ :=
  if k = 2 then (if z 2 ≤ 0 then 1 else -1)
  else if z k ≤ -3 / 8 then 1
  else if z k ≤ 0 then -1
  else if z k ≤ 3 / 8 then 1
  else -1

private lemma closure_torusPrismDomain_eq : closure torusPrismDomain = torusPrismClosure := by
  refine Subset.antisymm (isClosed_torusPrismClosure.closure_subset_iff.mpr fun x hx ↦ ?_) ?_
  · obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, h01⟩ := mem_torusPrismDomain_iff.mp hx
    exact ⟨h0l.le, h0r.le, h1l.le, h1r.le, h2l.le, h2r.le,
      h01.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)⟩
  · intro z hz
    let sv : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (torusDir z)
    have hsv : ‖sv‖ = Real.sqrt 3 := by
      have hsq : ‖sv‖ ^ 2 = 3 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hs : ∀ k : Fin 3, (torusDir z k) ^ 2 = 1 := fun k ↦ by
          dsimp [torusDir]; split_ifs <;> norm_num
        simp only [sv, Real.norm_eq_abs, sq_abs]
        linarith [hs 0, hs 1, hs 2]
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), hsq, Real.sq_sqrt (by norm_num)]
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := min (1 / 32 : ℝ) (ε / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt : t < 1 / 16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨z + t • sv, ?_, ?_⟩
    · obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, h01⟩ := hz
      have hcoord : ∀ k : Fin 2, -1 / 2 ≤ z k.castSucc → z k.castSucc ≤ 1 / 2 →
          (-1 / 2 < (z + t • sv) k.castSucc ∧ (z + t • sv) k.castSucc < 1 / 2) ∧
          (1 / 4 ≤ |z k.castSucc| → 1 / 4 < |(z + t • sv) k.castSucc|) := fun k hkl hkr ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sv, torusDir]
        have hkne : k.castSucc ≠ 2 := by fin_cases k <;> decide
        simp only [hkne, ↓reduceIte]
        split_ifs with h1 h2 h3
        · refine ⟨⟨by linarith, by linarith⟩, fun _ ↦ ?_⟩
          rw [abs_of_neg (by linarith)]; linarith
        · refine ⟨⟨by linarith, by linarith⟩, fun hab ↦ ?_⟩
          have hzk : z k.castSucc ≤ -1 / 4 := by
            rcases le_abs.mp hab with h | h <;> linarith [abs_of_nonpos h2]
          rw [abs_of_neg (by linarith)]; linarith
        · refine ⟨⟨by linarith, by linarith⟩, fun hab ↦ ?_⟩
          have hzk : 1 / 4 ≤ z k.castSucc := by
            rcases abs_cases (z k.castSucc) with ⟨hpos, _⟩ | ⟨hneg, _⟩ <;> linarith
          rw [abs_of_pos (by linarith)]; linarith
        · refine ⟨⟨by linarith, by linarith⟩, fun _ ↦ ?_⟩
          rw [abs_of_pos (by linarith)]; linarith
      have hk0 := hcoord 0 h0l h0r; have hk1 := hcoord 1 h1l h1r
      have hk2 : -1 / 2 < (z + t • sv) 2 ∧ (z + t • sv) 2 < 1 / 2 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sv, torusDir, ↓reduceIte]
        split_ifs <;> constructor <;> linarith
      exact mem_torusPrismDomain_iff.mpr ⟨hk0.1.1, hk0.1.2, hk1.1.1, hk1.1.2, hk2.1, hk2.2,
        h01.elim (fun h ↦ Or.inl (hk0.2 h)) (fun h ↦ Or.inr (hk1.2 h))⟩
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hsv,
        Real.norm_of_nonneg ht_pos.le]
      have hs3 : Real.sqrt 3 < 2 := by
        rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      calc t * Real.sqrt 3 ≤ (ε / 4) * Real.sqrt 3 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
        _ < (ε / 4) * 2 := mul_lt_mul_of_pos_left hs3 (by positivity)
        _ < ε := by linarith

/-- Through-hole witness: the entire open center shaft `|x₀| < 1/4, |x₁| < 1/4` (in particular
the axis `(0, 0, t)`) is disjoint from `closure torusPrismDomain`, while all 4 quadrants around
the shaft belong to `torusPrismDomain`. -/
theorem torusPrismHoleDisjoint :
    Disjoint {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 1 / 4 ∧ |p 1| < 1 / 4}
      (closure torusPrismDomain) ∧
    WithLp.toLp 2 ![-3 / 8, 0, 0] ∈ torusPrismDomain ∧
    WithLp.toLp 2 ![3 / 8, 0, 0] ∈ torusPrismDomain ∧
    WithLp.toLp 2 ![0, -3 / 8, 0] ∈ torusPrismDomain ∧
    WithLp.toLp 2 ![0, 3 / 8, 0] ∈ torusPrismDomain := by
  refine ⟨?_, mem_torusPrismDomain_iff.mpr (by norm_num),
    mem_torusPrismDomain_iff.mpr (by norm_num), mem_torusPrismDomain_iff.mpr (by norm_num),
    mem_torusPrismDomain_iff.mpr (by norm_num)⟩
  rw [closure_torusPrismDomain_eq, Set.disjoint_left]
  rintro p ⟨hp0, hp1⟩ ⟨_, _, _, _, _, _, h0 | h1⟩ <;> linarith

/-- The 10 actual exterior planar faces of `torusPrismDomain` (4 outer side walls, 4 inner
through-hole walls, and 2 annular top/bottom caps). -/
def torusPrismFace (i : Fin 10) : Set (EuclideanSpace ℝ (Fin 3)) :=
  match i with
  | 0 => {p | p 0 = -1 / 2 ∧ -1 / 2 ≤ p 1 ∧ p 1 ≤ 1 / 2 ∧
      -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 1 => {p | p 0 = 1 / 2 ∧ -1 / 2 ≤ p 1 ∧ p 1 ≤ 1 / 2 ∧
      -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 2 => {p | p 1 = -1 / 2 ∧ -1 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2 ∧
      -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 3 => {p | p 1 = 1 / 2 ∧ -1 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2 ∧
      -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 4 => {p | p 0 = -1 / 4 ∧ -1 / 4 ≤ p 1 ∧ p 1 ≤ 1 / 4 ∧
      -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 5 => {p | p 0 = 1 / 4 ∧ -1 / 4 ≤ p 1 ∧ p 1 ≤ 1 / 4 ∧
      -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 6 => {p | p 1 = -1 / 4 ∧ -1 / 4 ≤ p 0 ∧ p 0 ≤ 1 / 4 ∧
      -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 7 => {p | p 1 = 1 / 4 ∧ -1 / 4 ≤ p 0 ∧ p 0 ≤ 1 / 4 ∧
      -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 8 => {p | p 2 = -1 / 2 ∧ -1 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2 ∧
      -1 / 2 ≤ p 1 ∧ p 1 ≤ 1 / 2 ∧ (1 / 4 ≤ |p 0| ∨ 1 / 4 ≤ |p 1|)}
  | 9 => {p | p 2 = 1 / 2 ∧ -1 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2 ∧
      -1 / 2 ≤ p 1 ∧ p 1 ≤ 1 / 2 ∧ (1 / 4 ≤ |p 0| ∨ 1 / 4 ≤ |p 1|)}

/-- Exterior unit outer normals for the 10 faces of `torusPrismDomain`. -/
def torusPrismNormal (i : Fin 10) : EuclideanSpace ℝ (Fin 3) :=
  match i with
  | 0 => -EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 0 1
  | 2 => -EuclideanSpace.single 1 1
  | 3 => EuclideanSpace.single 1 1
  | 4 => EuclideanSpace.single 0 1
  | 5 => -EuclideanSpace.single 0 1
  | 6 => EuclideanSpace.single 1 1
  | 7 => -EuclideanSpace.single 1 1
  | 8 => -EuclideanSpace.single 2 1
  | 9 => EuclideanSpace.single 2 1

theorem norm_torusPrismNormal (i : Fin 10) : ‖torusPrismNormal i‖ = 1 := by
  fin_cases i <;> simp [torusPrismNormal, PiLp.norm_single]

theorem measurableSet_torusPrismFace (i : Fin 10) : MeasurableSet (torusPrismFace i) := by
  have hc : ∀ k : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) := fun k ↦
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
  have hisc : ∀ k : Fin 3, ∀ c : ℝ,
      IsClosed {x : EuclideanSpace ℝ (Fin 3) | x k = c} := fun k c ↦
    isClosed_eq (hc k) continuous_const
  fin_cases i <;> dsimp [torusPrismFace] <;> first
    | exact ((hisc _ _).inter
        ((isClosed_le continuous_const (hc _)).inter
        ((isClosed_le (hc _) continuous_const).inter
        ((isClosed_le continuous_const (hc _)).inter
        (isClosed_le (hc _) continuous_const))))).measurableSet
    | exact ((hisc _ _).inter
        ((isClosed_le continuous_const (hc _)).inter
        ((isClosed_le (hc _) continuous_const).inter
        ((isClosed_le continuous_const (hc _)).inter
        ((isClosed_le (hc _) continuous_const).inter
        ((isClosed_le continuous_const (hc 0).abs).union
          (isClosed_le continuous_const (hc 1).abs))))))).measurableSet

theorem frontier_torusPrismDomain_eq_iUnion_torusPrismFace :
    frontier torusPrismDomain = ⋃ i : Fin 10, torusPrismFace i := by
  rw [frontier, closure_torusPrismDomain_eq, isOpen_torusPrismDomain.interior_eq]
  ext p
  simp only [mem_sdiff, mem_torusPrismDomain_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨h0l, h0r, h1l, h1r, h2l, h2r, h01⟩, hnot⟩
    by_cases h0e : p 0 = -1 / 2
    · exact ⟨0, h0e, h1l, h1r, h2l, h2r⟩
    by_cases h0f : p 0 = 1 / 2
    · exact ⟨1, h0f, h1l, h1r, h2l, h2r⟩
    by_cases h1e : p 1 = -1 / 2
    · exact ⟨2, h1e, h0l, h0r, h2l, h2r⟩
    by_cases h1f : p 1 = 1 / 2
    · exact ⟨3, h1f, h0l, h0r, h2l, h2r⟩
    by_cases h2e : p 2 = -1 / 2
    · exact ⟨8, h2e, h0l, h0r, h1l, h1r, h01⟩
    by_cases h2f : p 2 = 1 / 2
    · exact ⟨9, h2f, h0l, h0r, h1l, h1r, h01⟩
    have h0s : -1 / 2 < p 0 ∧ p 0 < 1 / 2 :=
      ⟨lt_of_le_of_ne h0l (Ne.symm h0e), lt_of_le_of_ne h0r h0f⟩
    have h1s : -1 / 2 < p 1 ∧ p 1 < 1 / 2 :=
      ⟨lt_of_le_of_ne h1l (Ne.symm h1e), lt_of_le_of_ne h1r h1f⟩
    have h2s : -1 / 2 < p 2 ∧ p 2 < 1 / 2 :=
      ⟨lt_of_le_of_ne h2l (Ne.symm h2e), lt_of_le_of_ne h2r h2f⟩
    have hle_abs : |p 0| ≤ 1 / 4 ∧ |p 1| ≤ 1 / 4 := by
      by_contra hlt
      apply hnot
      refine ⟨h0s.1, h0s.2, h1s.1, h1s.2, h2s.1, h2s.2, ?_⟩
      by_contra hneg; push Not at hneg; exact hlt ⟨hneg.1, hneg.2⟩
    rcases h01 with ha0 | ha1
    · have ha0eq : |p 0| = 1 / 4 := le_antisymm hle_abs.1 ha0
      have hp1b : -(1 / 4) ≤ p 1 ∧ p 1 ≤ 1 / 4 := abs_le.mp hle_abs.2
      rcases eq_or_eq_neg_of_abs_eq ha0eq with hp | hp
      · exact ⟨5, hp, by linarith [hp1b.1], hp1b.2, h2l, h2r⟩
      · exact ⟨4, by linarith [hp], by linarith [hp1b.1], hp1b.2, h2l, h2r⟩
    · have ha1eq : |p 1| = 1 / 4 := le_antisymm hle_abs.2 ha1
      have hp0b : -(1 / 4) ≤ p 0 ∧ p 0 ≤ 1 / 4 := abs_le.mp hle_abs.1
      rcases eq_or_eq_neg_of_abs_eq ha1eq with hp | hp
      · exact ⟨7, hp, by linarith [hp0b.1], hp0b.2, h2l, h2r⟩
      · exact ⟨6, by linarith [hp], by linarith [hp0b.1], hp0b.2, h2l, h2r⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> dsimp [torusPrismFace] at hi
    · exact ⟨⟨hi.1.symm.le, by linarith [hi.1], hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2,
        Or.inl (by rw [hi.1]; norm_num)⟩, fun h ↦ by linarith [h.1, hi.1]⟩
    · exact ⟨⟨by linarith [hi.1], hi.1.le, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2,
        Or.inl (by rw [hi.1]; norm_num)⟩, fun h ↦ by linarith [h.2.1, hi.1]⟩
    · exact ⟨⟨hi.2.1, hi.2.2.1, hi.1.symm.le, by linarith [hi.1], hi.2.2.2.1, hi.2.2.2.2,
        Or.inr (by rw [hi.1]; norm_num)⟩, fun h ↦ by linarith [h.2.2.1, hi.1]⟩
    · exact ⟨⟨hi.2.1, hi.2.2.1, by linarith [hi.1], hi.1.le, hi.2.2.2.1, hi.2.2.2.2,
        Or.inr (by rw [hi.1]; norm_num)⟩, fun h ↦ by linarith [h.2.2.2.1, hi.1]⟩
    · exact ⟨⟨by linarith [hi.1], by linarith [hi.1], by linarith [hi.2.1],
        by linarith [hi.2.2.1], hi.2.2.2.1, hi.2.2.2.2, Or.inl (by rw [hi.1]; norm_num)⟩,
        fun h ↦ by
          rcases h.2.2.2.2.2.2 with h0 | h1
          · rw [hi.1] at h0; norm_num at h0
          · rcases lt_abs.mp h1 with hr | hl <;> linarith [hi.2.1, hi.2.2.1]⟩
    · exact ⟨⟨by linarith [hi.1], by linarith [hi.1], by linarith [hi.2.1],
        by linarith [hi.2.2.1], hi.2.2.2.1, hi.2.2.2.2, Or.inl (by rw [hi.1]; norm_num)⟩,
        fun h ↦ by
          rcases h.2.2.2.2.2.2 with h0 | h1
          · rw [hi.1] at h0; norm_num at h0
          · rcases lt_abs.mp h1 with hr | hl <;> linarith [hi.2.1, hi.2.2.1]⟩
    · exact ⟨⟨by linarith [hi.2.1], by linarith [hi.2.2.1], by linarith [hi.1],
        by linarith [hi.1], hi.2.2.2.1, hi.2.2.2.2, Or.inr (by rw [hi.1]; norm_num)⟩,
        fun h ↦ by
          rcases h.2.2.2.2.2.2 with h0 | h1
          · rcases lt_abs.mp h0 with hr | hl <;> linarith [hi.2.1, hi.2.2.1]
          · rw [hi.1] at h1; norm_num at h1⟩
    · exact ⟨⟨by linarith [hi.2.1], by linarith [hi.2.2.1], by linarith [hi.1],
        by linarith [hi.1], hi.2.2.2.1, hi.2.2.2.2, Or.inr (by rw [hi.1]; norm_num)⟩,
        fun h ↦ by
          rcases h.2.2.2.2.2.2 with h0 | h1
          · rcases lt_abs.mp h0 with hr | hl <;> linarith [hi.2.1, hi.2.2.1]
          · rw [hi.1] at h1; norm_num at h1⟩
    · exact ⟨⟨hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.1.symm.le, by linarith [hi.1],
        hi.2.2.2.2.2⟩, fun h ↦ by linarith [h.2.2.2.2.1, hi.1]⟩
    · exact ⟨⟨hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, by linarith [hi.1], hi.1.le,
        hi.2.2.2.2.2⟩, fun h ↦ by linarith [h.2.2.2.2.2.1, hi.1]⟩

/-- The un-decomposed multiply-connected square-torus prism `torusPrismDomain` is a bounded
Lipschitz domain. -/
theorem isBoundedLipschitzDomain_torusPrismDomain :
    IsBoundedLipschitzDomain torusPrismDomain := by
  rw [isBoundedLipschitzDomain_iff]
  let M : ℝ := Real.sqrt 3 + 1
  let r₀ : ℝ := (1 / 32 : ℝ) / (2 * M + 4)
  have hM_pos : 0 < M := by positivity
  have hr₀_pos : 0 < r₀ := by positivity
  refine ⟨isBounded_torusPrismDomain, r₀, M, ?_⟩
  rw [hasLipschitzBoundary_iff]
  refine ⟨by omega, hr₀_pos, hM_pos, isOpen_torusPrismDomain, ?_⟩
  intro z hz
  have hz_cl : z ∈ torusPrismClosure :=
    closure_torusPrismDomain_eq ▸ frontier_subset_closure hz
  have hz_nmem : z ∉ torusPrismDomain := by
    intro hmem; exact hz.2 (isOpen_torusPrismDomain.interior_eq.symm ▸ hmem)
  let u : EuclideanSpace ℝ (Fin 3) := (Real.sqrt 3)⁻¹ • WithLp.toLp 2 (torusDir z)
  have hu : ‖u‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (torusDir z)‖ ^ 2 = 3 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hs : ∀ k : Fin 3, (torusDir z k) ^ 2 = 1 := fun k ↦ by
        dsimp [torusDir]; split_ifs <;> norm_num
      simp only [Real.norm_eq_abs, sq_abs]
      linarith [hs 0, hs 1, hs 2]
    have hnorm : ‖WithLp.toLp 2 (torusDir z)‖ = Real.sqrt 3 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), hsq, Real.sq_sqrt (by norm_num)]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).le,
      hnorm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  let b0 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    if z 0 ≤ -3 / 8 then fun x ↦ x 0 + 1 / 2 else fun x ↦ 1 / 2 - x 0
  let b1 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    if z 1 ≤ -3 / 8 then fun x ↦ x 1 + 1 / 2 else fun x ↦ 1 / 2 - x 1
  let b2 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    if z 2 ≤ 0 then fun x ↦ x 2 + 1 / 2 else fun x ↦ 1 / 2 - x 2
  let h0 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    if z 0 ≤ 0 then fun x ↦ -1 / 4 - x 0 else fun x ↦ x 0 - 1 / 4
  let h1 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    if z 1 ≤ 0 then fun x ↦ -1 / 4 - x 1 else fun x ↦ x 1 - 1 / 4
  let out0 : Prop := z 0 ≤ -3 / 8 ∨ 3 / 8 < z 0
  let out1 : Prop := z 1 ≤ -3 / 8 ∨ 3 / 8 < z 1
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    if out0 then
      (if out1 then fun x ↦ min (b0 x) (min (b1 x) (b2 x))
      else fun x ↦ min (b0 x) (b2 x))
    else
      (if out1 then fun x ↦ min (b1 x) (b2 x)
      else fun x ↦ min (b2 x) (max (h0 x) (h1 x)))
  have hc_pos : 0 < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hb0_lip : ∀ x y, |b0 x - b0 y| ≤ 1 * ‖x - y‖ := by
    dsimp [b0]; split_ifs
    · exact lipschitz_coord_add' 0 (1 / 2)
    · exact lipschitz_neg_coord_add' 0 (1 / 2)
  have hb1_lip : ∀ x y, |b1 x - b1 y| ≤ 1 * ‖x - y‖ := by
    dsimp [b1]; split_ifs
    · exact lipschitz_coord_add' 1 (1 / 2)
    · exact lipschitz_neg_coord_add' 1 (1 / 2)
  have hb2_lip : ∀ x y, |b2 x - b2 y| ≤ 1 * ‖x - y‖ := by
    dsimp [b2]; split_ifs
    · exact lipschitz_coord_add' 2 (1 / 2)
    · exact lipschitz_neg_coord_add' 2 (1 / 2)
  have hh0_lip : ∀ x y, |h0 x - h0 y| ≤ 1 * ‖x - y‖ := by
    dsimp [h0]; split_ifs
    · exact lipschitz_neg_coord_add' 0 (-1 / 4)
    · simpa [sub_eq_add_neg] using lipschitz_coord_add' 0 (-1 / 4)
  have hh1_lip : ∀ x y, |h1 x - h1 y| ≤ 1 * ‖x - y‖ := by
    dsimp [h1]; split_ifs
    · exact lipschitz_neg_coord_add' 1 (-1 / 4)
    · simpa [sub_eq_add_neg] using lipschitz_coord_add' 1 (-1 / 4)
  have hglip : ∀ x y, |g x - g y| ≤ 1 * ‖x - y‖ := by
    intro x y; dsimp [g]; split_ifs
    · exact lipschitz_min' hb0_lip (lipschitz_min' hb1_lip hb2_lip) x y
    · exact lipschitz_min' hb0_lip hb2_lip x y
    · exact lipschitz_min' hb1_lip hb2_lip x y
    · exact lipschitz_min' hb2_lip (lipschitz_max' hh0_lip hh1_lip) x y
  have hb0_tr : out0 → ∀ x (t : ℝ), b0 (x + t • u) = b0 x + (Real.sqrt 3)⁻¹ * t := by
    intro ho x t; dsimp [b0, u]
    rcases ho with hl | hr
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusDir, Fin.reduceEq, hl,
        ↓reduceIte]; ring
    · have hnl : ¬ z 0 ≤ -3 / 8 := by linarith
      have hn0 : ¬ z 0 ≤ 0 := by linarith
      have hn38 : ¬ z 0 ≤ 3 / 8 := by linarith
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusDir, Fin.reduceEq, ↓reduceIte,
        hnl, hn0, hn38]
      ring
  have hb1_tr : out1 → ∀ x (t : ℝ), b1 (x + t • u) = b1 x + (Real.sqrt 3)⁻¹ * t := by
    intro ho x t; dsimp [b1, u]
    rcases ho with hl | hr
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusDir, Fin.reduceEq, hl,
        ↓reduceIte]; ring
    · have hnl : ¬ z 1 ≤ -3 / 8 := by linarith
      have hn0 : ¬ z 1 ≤ 0 := by linarith
      have hn38 : ¬ z 1 ≤ 3 / 8 := by linarith
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusDir, Fin.reduceEq, ↓reduceIte,
        hnl, hn0, hn38]
      ring
  have hb2_tr : ∀ x (t : ℝ), b2 (x + t • u) = b2 x + (Real.sqrt 3)⁻¹ * t := fun x t ↦ by
    dsimp [b2, u]
    split_ifs <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusDir, ↓reduceIte,
      *] <;> ring
  have hh0_tr : ¬ out0 → ∀ x (t : ℝ), h0 (x + t • u) = h0 x + (Real.sqrt 3)⁻¹ * t := by
    intro hno x t
    have hbnd : -3 / 8 < z 0 ∧ z 0 ≤ 3 / 8 := by
      dsimp [out0] at hno; push Not at hno; exact hno
    dsimp [h0, u]
    have hnl : ¬ z 0 ≤ -3 / 8 := by linarith [hbnd.1]
    by_cases hz0 : z 0 ≤ 0
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusDir, Fin.reduceEq, ↓reduceIte,
        hnl, hz0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusDir, Fin.reduceEq, ↓reduceIte,
        hnl, hz0, hbnd.2]; ring
  have hh1_tr : ¬ out1 → ∀ x (t : ℝ), h1 (x + t • u) = h1 x + (Real.sqrt 3)⁻¹ * t := by
    intro hno x t
    have hbnd : -3 / 8 < z 1 ∧ z 1 ≤ 3 / 8 := by
      dsimp [out1] at hno; push Not at hno; exact hno
    dsimp [h1, u]
    have hnl : ¬ z 1 ≤ -3 / 8 := by linarith [hbnd.1]
    by_cases hz1 : z 1 ≤ 0
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusDir, Fin.reduceEq, ↓reduceIte,
        hnl, hz1]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusDir, Fin.reduceEq, ↓reduceIte,
        hnl, hz1, hbnd.2]; ring
  have hgtrans : ∀ x (t : ℝ), g (x + t • u) = g x + (Real.sqrt 3)⁻¹ * t := by
    intro x t; dsimp [g]; split_ifs with h_0 h_1 h_1'
    · simp_rw [hb0_tr h_0, hb1_tr h_1, hb2_tr, min_add_add_right]
    · simp_rw [hb0_tr h_0, hb2_tr, min_add_add_right]
    · simp_rw [hb1_tr h_1', hb2_tr, min_add_add_right]
    · simp_rw [hb2_tr, hh0_tr h_0, hh1_tr h_1', max_add_add_right, min_add_add_right]
  have hgΩ : torusPrismDomain ∩ ball z (1 / 32) = {x | x ∈ ball z (1 / 32) ∧ 0 < g x} := by
    ext x
    simp only [mem_inter_iff, mem_ball, dist_eq_norm, mem_ofPred_eq, mem_torusPrismDomain_iff]
    have hball_coord : ‖x - z‖ < 1 / 32 →
        |x 0 - z 0| < 1 / 32 ∧ |x 1 - z 1| < 1 / 32 ∧ |x 2 - z 2| < 1 / 32 := fun h ↦
      ⟨lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) 0) h,
       lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) 1) h,
       lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) 2) h⟩
    have hb0_iff : out0 → ‖x - z‖ < 1 / 32 → -1 / 2 ≤ z 0 → z 0 ≤ 1 / 2 →
        (0 < b0 x ↔ -1 / 2 < x 0 ∧ x 0 < 1 / 2) ∧ 1 / 4 < |x 0| := fun ho hd hl hr ↦ by
      have hn0 := (abs_lt.mp (hball_coord hd).1)
      rcases ho with hzl | hzr
      · refine ⟨⟨fun hp ↦ ⟨by dsimp [b0] at hp; simp [hzl] at hp; linarith, by linarith⟩,
          fun h ↦ by dsimp [b0]; simp [hzl]; linarith [h.1]⟩, ?_⟩
        rw [abs_of_neg (by linarith)]; linarith
      · have hnl : ¬ z 0 ≤ -3 / 8 := by linarith
        refine ⟨⟨fun hp ↦ ⟨by linarith, by dsimp [b0] at hp; simp [hnl] at hp; linarith⟩,
          fun h ↦ by dsimp [b0]; simp [hnl]; linarith [h.2]⟩, ?_⟩
        rw [abs_of_pos (by linarith)]; linarith
    have hb1_iff : out1 → ‖x - z‖ < 1 / 32 → -1 / 2 ≤ z 1 → z 1 ≤ 1 / 2 →
        (0 < b1 x ↔ -1 / 2 < x 1 ∧ x 1 < 1 / 2) ∧ 1 / 4 < |x 1| := fun ho hd hl hr ↦ by
      have hn1 := (abs_lt.mp (hball_coord hd).2.1)
      rcases ho with hzl | hzr
      · refine ⟨⟨fun hp ↦ ⟨by dsimp [b1] at hp; simp [hzl] at hp; linarith, by linarith⟩,
          fun h ↦ by dsimp [b1]; simp [hzl]; linarith [h.1]⟩, ?_⟩
        rw [abs_of_neg (by linarith)]; linarith
      · have hnl : ¬ z 1 ≤ -3 / 8 := by linarith
        refine ⟨⟨fun hp ↦ ⟨by linarith, by dsimp [b1] at hp; simp [hnl] at hp; linarith⟩,
          fun h ↦ by dsimp [b1]; simp [hnl]; linarith [h.2]⟩, ?_⟩
        rw [abs_of_pos (by linarith)]; linarith
    have hb2_iff :
        ‖x - z‖ < 1 / 32 → (0 < b2 x ↔ -1 / 2 < x 2 ∧ x 2 < 1 / 2) := fun hd ↦ by
      have hn2 := (abs_lt.mp (hball_coord hd).2.2)
      dsimp [b2]; split_ifs <;> constructor <;> intro h <;>
        first | exact ⟨by linarith, by linarith⟩ | linarith
    have hh0_iff : ¬ out0 → ‖x - z‖ < 1 / 32 →
        (-1 / 2 < x 0 ∧ x 0 < 1 / 2) ∧ (0 < h0 x ↔ 1 / 4 < |x 0|) := fun hno hd ↦ by
      dsimp [out0] at hno; push Not at hno
      have hn0 := (abs_lt.mp (hball_coord hd).1)
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      dsimp [h0]; split_ifs with hz0
      · constructor <;> intro hx
        · rw [abs_of_neg (by linarith)]; linarith
        · rcases abs_cases (x 0) with ⟨hp, ha⟩ | ⟨hn, ha⟩ <;> linarith
      · constructor <;> intro hx
        · rw [abs_of_pos (by linarith)]; linarith
        · rcases abs_cases (x 0) with ⟨hp, ha⟩ | ⟨hn, ha⟩ <;> linarith
    have hh1_iff : ¬ out1 → ‖x - z‖ < 1 / 32 →
        (-1 / 2 < x 1 ∧ x 1 < 1 / 2) ∧ (0 < h1 x ↔ 1 / 4 < |x 1|) := fun hno hd ↦ by
      dsimp [out1] at hno; push Not at hno
      have hn1 := (abs_lt.mp (hball_coord hd).2.1)
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      dsimp [h1]; split_ifs with hz1
      · constructor <;> intro hx
        · rw [abs_of_neg (by linarith)]; linarith
        · rcases abs_cases (x 1) with ⟨hp, ha⟩ | ⟨hn, ha⟩ <;> linarith
      · constructor <;> intro hx
        · rw [abs_of_pos (by linarith)]; linarith
        · rcases abs_cases (x 1) with ⟨hp, ha⟩ | ⟨hn, ha⟩ <;> linarith
    obtain ⟨h0l, h0r, h1l, h1r, _, _, _⟩ := hz_cl
    constructor
    · rintro ⟨⟨hx0l, hx0r, hx1l, hx1r, hx2l, hx2r, hx01⟩, hd⟩
      refine ⟨hd, ?_⟩
      dsimp [g]; split_ifs with h_0 h_1 h_1'
      · simp only [lt_min_iff]
        exact ⟨(hb0_iff h_0 hd h0l h0r).1.mpr ⟨hx0l, hx0r⟩,
          (hb1_iff h_1 hd h1l h1r).1.mpr ⟨hx1l, hx1r⟩, (hb2_iff hd).mpr ⟨hx2l, hx2r⟩⟩
      · simp only [lt_min_iff]
        exact ⟨(hb0_iff h_0 hd h0l h0r).1.mpr ⟨hx0l, hx0r⟩,
          (hb2_iff hd).mpr ⟨hx2l, hx2r⟩⟩
      · simp only [lt_min_iff]
        exact ⟨(hb1_iff h_1' hd h1l h1r).1.mpr ⟨hx1l, hx1r⟩,
          (hb2_iff hd).mpr ⟨hx2l, hx2r⟩⟩
      · simp only [lt_min_iff, lt_max_iff]
        exact ⟨(hb2_iff hd).mpr ⟨hx2l, hx2r⟩,
          hx01.elim (fun h ↦ Or.inl ((hh0_iff h_0 hd).2.mpr h))
            (fun h ↦ Or.inr ((hh1_iff h_1' hd).2.mpr h))⟩
    · rintro ⟨hd, hpos⟩
      refine ⟨?_, hd⟩
      dsimp [g] at hpos; split_ifs at hpos with h_0 h_1 h_1'
      · simp only [lt_min_iff] at hpos
        have k0 := hb0_iff h_0 hd h0l h0r; have k1 := hb1_iff h_1 hd h1l h1r
        have hx0 := k0.1.mp hpos.1; have hx1 := k1.1.mp hpos.2.1
        have hx2 := (hb2_iff hd).mp hpos.2.2
        exact ⟨hx0.1, hx0.2, hx1.1, hx1.2, hx2.1, hx2.2, Or.inl k0.2⟩
      · simp only [lt_min_iff] at hpos
        have k0 := hb0_iff h_0 hd h0l h0r
        have hx0 := k0.1.mp hpos.1; have hx1 := (hh1_iff h_1 hd).1
        have hx2 := (hb2_iff hd).mp hpos.2
        exact ⟨hx0.1, hx0.2, hx1.1, hx1.2, hx2.1, hx2.2, Or.inl k0.2⟩
      · simp only [lt_min_iff] at hpos
        have k1 := hb1_iff h_1' hd h1l h1r
        have hx0 := (hh0_iff h_0 hd).1; have hx1 := k1.1.mp hpos.1
        have hx2 := (hb2_iff hd).mp hpos.2
        exact ⟨hx0.1, hx0.2, hx1.1, hx1.2, hx2.1, hx2.2, Or.inr k1.2⟩
      · simp only [lt_min_iff, lt_max_iff] at hpos
        have k0 := hh0_iff h_0 hd; have k1 := hh1_iff h_1' hd
        have hx2 := (hb2_iff hd).mp hpos.1
        exact ⟨k0.1.1, k0.1.2, k1.1.1, k1.1.2, hx2.1, hx2.2,
          hpos.2.elim (fun h ↦ Or.inl (k0.2.mp h)) (fun h ↦ Or.inr (k1.2.mp h))⟩
  have hgz : g z = 0 := by
    obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, h01⟩ := hz_cl
    have hge : 0 ≤ g z := by
      have hb0_nn : out0 → 0 ≤ b0 z := fun _ ↦ by dsimp [b0]; split_ifs <;> linarith
      have hb1_nn : out1 → 0 ≤ b1 z := fun _ ↦ by dsimp [b1]; split_ifs <;> linarith
      have hb2_nn : 0 ≤ b2 z := by dsimp [b2]; split_ifs <;> linarith
      dsimp [g]; split_ifs with h_0 h_1 h_1'
      · exact le_min (hb0_nn h_0) (le_min (hb1_nn h_1) hb2_nn)
      · exact le_min (hb0_nn h_0) hb2_nn
      · exact le_min (hb1_nn h_1') hb2_nn
      · refine le_min hb2_nn ?_
        have ha : (1 / 4 ≤ |z 0| → 0 ≤ h0 z) ∧ (1 / 4 ≤ |z 1| → 0 ≤ h1 z) := by
          constructor <;> intro ha <;> [dsimp [h0]; dsimp [h1]] <;> split_ifs with hs
          · linarith [abs_of_nonpos hs]
          · have : ¬ z 0 < 0 := not_lt.mpr (lt_of_not_ge hs).le
            linarith [abs_of_nonneg (not_lt.mp this)]
          · linarith [abs_of_nonpos hs]
          · have : ¬ z 1 < 0 := not_lt.mpr (lt_of_not_ge hs).le
            linarith [abs_of_nonneg (not_lt.mp this)]
        exact le_max_iff.mpr (h01.elim (fun h ↦ Or.inl (ha.1 h)) (fun h ↦ Or.inr (ha.2 h)))
    have hle : g z ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hz_nmem ((hgΩ.symm ▸ ⟨mem_ball_self (by norm_num), hpos⟩ :
        z ∈ torusPrismDomain ∩ ball z (1 / 32)).1)
    exact le_antisymm hle hge
  have hM_le : (Real.sqrt 3)⁻¹⁻¹ * 1 ≤ M := by
    rw [inv_inv, mul_one]; dsimp [M]; linarith
  have hrR : (2 * M + 3) * r₀ ≤ 1 / 32 := by
    dsimp [r₀]
    have hpos24 : (0 : ℝ) < 2 * M + 4 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos24]
    linarith
  exact matchesCylinder_of_translating z hu (by norm_num) hc_pos zero_le_one g hgz
    hglip hgtrans hgΩ hr₀_pos hM_le hrR

private def torusPrismFaceCoord : Fin 10 → Fin 3
  | 0 | 1 | 4 | 5 => 0
  | 2 | 3 | 6 | 7 => 1
  | 8 | 9 => 2

private def torusPrismFaceVal : Fin 10 → ℝ
  | 0 | 2 | 8 => -1 / 2
  | 1 | 3 | 9 => 1 / 2
  | 4 | 6 => -1 / 4
  | 5 | 7 => 1 / 4

private lemma mem_torusPrismFace_coord {i : Fin 10} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ torusPrismFace i) : p (torusPrismFaceCoord i) = torusPrismFaceVal i := by
  fin_cases i <;> exact hp.1

private lemma torusPrismNormal_eq_single_or_neg (i : Fin 10) :
    torusPrismNormal i = EuclideanSpace.single (torusPrismFaceCoord i) 1 ∨
      torusPrismNormal i = -EuclideanSpace.single (torusPrismFaceCoord i) 1 := by
  fin_cases i <;> simp [torusPrismNormal, torusPrismFaceCoord]

private lemma torusPrism_inter_hyperplane_null {i : Fin 10} {k : Fin 3}
    (hk : k ≠ torusPrismFaceCoord i) (c₀ : ℝ) :
    μHE[2] (torusPrismFace i ∩ {p : EuclideanSpace ℝ (Fin 3) | p k = c₀}) = 0 := by
  have he : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [PiLp.norm_single]
  have hne1 : torusPrismNormal i ≠ EuclideanSpace.single k 1 := fun h ↦ by
    rcases torusPrismNormal_eq_single_or_neg i with hpos | hneg
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) (hpos.symm.trans h)
      simp [hk.symm] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) (hneg.symm.trans h)
      simp [hk.symm] at this
  have hne2 : torusPrismNormal i ≠ -EuclideanSpace.single k 1 := fun h ↦ by
    rcases torusPrismNormal_eq_single_or_neg i with hpos | hneg
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) (hpos.symm.trans h)
      simp [hk.symm] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) (hneg.symm.trans h)
      simp [hk.symm] at this
  have hplane : ∃ c₁ : ℝ, torusPrismFace i ⊆
      {p : EuclideanSpace ℝ (Fin 3) | ⟪p, torusPrismNormal i⟫_ℝ = c₁} := by
    fin_cases i
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [torusPrismNormal, EuclideanSpace.inner_single_right, hp.1]; norm_num⟩
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [torusPrismNormal, EuclideanSpace.inner_single_right, hp.1]⟩
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [torusPrismNormal, EuclideanSpace.inner_single_right, hp.1]; norm_num⟩
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [torusPrismNormal, EuclideanSpace.inner_single_right, hp.1]⟩
    · exact ⟨-1 / 4, fun p hp ↦ by
        simp [torusPrismNormal, EuclideanSpace.inner_single_right, hp.1]⟩
    · exact ⟨-1 / 4, fun p hp ↦ by
        simp [torusPrismNormal, EuclideanSpace.inner_single_right, hp.1]; norm_num⟩
    · exact ⟨-1 / 4, fun p hp ↦ by
        simp [torusPrismNormal, EuclideanSpace.inner_single_right, hp.1]⟩
    · exact ⟨-1 / 4, fun p hp ↦ by
        simp [torusPrismNormal, EuclideanSpace.inner_single_right, hp.1]; norm_num⟩
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [torusPrismNormal, EuclideanSpace.inner_single_right, hp.1]; norm_num⟩
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [torusPrismNormal, EuclideanSpace.inner_single_right, hp.1]⟩
  obtain ⟨c₁, hc₁⟩ := hplane
  refine measure_mono_null (fun p (hp : p ∈ _) ↦
      show p ∈ {p : EuclideanSpace ℝ (Fin 3) | ⟪p, torusPrismNormal i⟫_ℝ = c₁ ∧
        ⟪p, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = c₀} from ⟨hc₁ hp.1, ?_⟩)
    (euclideanHausdorffMeasure_two_inter_hyperplanes_eq_zero (norm_torusPrismNormal i) he
      hne1 hne2 c₁ c₀)
  simpa [EuclideanSpace.inner_single_right] using hp.2

theorem pairwise_disjoint_ae_torusPrismFace :
    Pairwise fun i j : Fin 10 ↦ μHE[2] (torusPrismFace i ∩ torusPrismFace j) = 0 := by
  intro i j hij
  by_cases hcoord : torusPrismFaceCoord i = torusPrismFaceCoord j
  · have hval : torusPrismFaceVal i ≠ torusPrismFaceVal j := by
      fin_cases i <;> fin_cases j <;>
        simp [torusPrismFaceCoord, torusPrismFaceVal] at hcoord hij ⊢ <;> norm_num
    have hemp : torusPrismFace i ∩ torusPrismFace j = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun p ⟨hp1, hp2⟩ ↦ by
        have h1 := mem_torusPrismFace_coord hp1
        have h2 := mem_torusPrismFace_coord hp2
        rw [← hcoord] at h2
        exact hval (h1.symm.trans h2)
    rw [hemp, measure_empty]
  · refine measure_mono_null (fun p (hp : p ∈ _) ↦
        show p ∈ torusPrismFace i ∩ {p : EuclideanSpace ℝ (Fin 3) |
          p (torusPrismFaceCoord j) = torusPrismFaceVal j} from
        ⟨hp.1, mem_torusPrismFace_coord hp.2⟩)
      (torusPrism_inter_hyperplane_null (Ne.symm hcoord) (torusPrismFaceVal j))

theorem ae_halfSpace_torusPrismFace (i : Fin 10) :
    ∀ᵐ p ∂(μHE[2].restrict (torusPrismFace i)),
      ∃ δ > 0, torusPrismDomain =ᵐ[volume.restrict (ball p δ)]
        {z | ⟪z, torusPrismNormal i⟫_ℝ < ⟪p, torusPrismNormal i⟫_ℝ} := by
  let bad : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ (k : Fin 3) (_ : k ≠ torusPrismFaceCoord i)
      (c₀ ∈ ({-1 / 2, -1 / 4, 1 / 4, 1 / 2} : Finset ℝ)),
      torusPrismFace i ∩ {p | p k = c₀}
  have hbad_null : μHE[2] bad = 0 :=
    measure_iUnion_null fun _ ↦ measure_iUnion_null fun hk ↦
      measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun c₀ _ ↦
        torusPrism_inter_hyperplane_null hk c₀
  have hae_not_bad :
      ∀ᵐ p ∂(μHE[2].restrict (torusPrismFace i)), p ∈ torusPrismFace i ∧ p ∉ bad := by
    rw [ae_restrict_iff' (measurableSet_torusPrismFace i)]
    filter_upwards [compl_mem_ae_iff.mpr hbad_null] with p hp hpF
    exact ⟨hpF, hp⟩
  filter_upwards [hae_not_bad] with p ⟨hpF, hp_nb⟩
  have hne : ∀ k : Fin 3, k ≠ torusPrismFaceCoord i →
      p k ≠ -1 / 2 ∧ p k ≠ -1 / 4 ∧ p k ≠ 1 / 4 ∧ p k ≠ 1 / 2 := fun k hk ↦ by
    have hm : ∀ c₀ ∈ ({-1 / 2, -1 / 4, 1 / 4, 1 / 2} : Finset ℝ), p k ≠ c₀ :=
      fun c₀ hc₀ heq ↦ hp_nb (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk,
        Set.mem_iUnion₂.mpr ⟨c₀, hc₀, hpF, heq⟩⟩⟩)
    exact ⟨hm _ (by simp), hm _ (by simp), hm _ (by simp), hm _ (by simp)⟩
  have hc : ∀ k : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) := fun k ↦
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
  have hlt : ∀ {k : Fin 3} {a : ℝ}, a < p k → ∀ᶠ z in 𝓝 p, a < z k := fun h ↦
    (isOpen_lt continuous_const (hc _)).mem_nhds h
  have hgt : ∀ {k : Fin 3} {b : ℝ}, p k < b → ∀ᶠ z in 𝓝 p, z k < b := fun h ↦
    (isOpen_lt (hc _) continuous_const).mem_nhds h
  have hnhds : ∀ᶠ z in 𝓝 p, z ∈ torusPrismDomain ↔
      ⟪z, torusPrismNormal i⟫_ℝ < ⟪p, torusPrismNormal i⟫_ℝ := by
    fin_cases i
    · have h1 := hne 1 (by simp [torusPrismFaceCoord])
      have h2 := hne 2 (by simp [torusPrismFaceCoord])
      dsimp [torusPrismFace] at hpF
      filter_upwards [hgt (by linarith [hpF.1] : p 0 < -1 / 4),
        hlt (lt_of_le_of_ne hpF.2.1 h1.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h1.2.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2.2)] with z h0r h1l h1r h2l h2r
      simp only [mem_torusPrismDomain_iff, torusPrismNormal, inner_neg_right,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor
      · intro ⟨h0l', _⟩; linarith [hpF.1]
      · intro hgt'; exact ⟨by linarith [hpF.1], by linarith, h1l, h1r, h2l, h2r, Or.inl (by
          rw [abs_of_neg (by linarith)]; linarith)⟩
    · have h1 := hne 1 (by simp [torusPrismFaceCoord])
      have h2 := hne 2 (by simp [torusPrismFaceCoord])
      dsimp [torusPrismFace] at hpF
      filter_upwards [hlt (by linarith [hpF.1] : 1 / 4 < p 0),
        hlt (lt_of_le_of_ne hpF.2.1 h1.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h1.2.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2.2)] with z h0l h1l h1r h2l h2r
      simp only [mem_torusPrismDomain_iff, torusPrismNormal,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor
      · intro ⟨_, h0r', _⟩; linarith [hpF.1]
      · intro hlt'; exact ⟨by linarith, by linarith [hpF.1], h1l, h1r, h2l, h2r, Or.inl (by
          rw [abs_of_pos (by linarith)]; linarith)⟩
    · have h0 := hne 0 (by simp [torusPrismFaceCoord])
      have h2 := hne 2 (by simp [torusPrismFaceCoord])
      dsimp [torusPrismFace] at hpF
      filter_upwards [hgt (by linarith [hpF.1] : p 1 < -1 / 4),
        hlt (lt_of_le_of_ne hpF.2.1 h0.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h0.2.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2.2)] with z h1r h0l h0r h2l h2r
      simp only [mem_torusPrismDomain_iff, torusPrismNormal, inner_neg_right,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor
      · intro ⟨_, _, h1l', _⟩; linarith [hpF.1]
      · intro hgt'; exact ⟨h0l, h0r, by linarith [hpF.1], by linarith, h2l, h2r, Or.inr (by
          rw [abs_of_neg (by linarith)]; linarith)⟩
    · have h0 := hne 0 (by simp [torusPrismFaceCoord])
      have h2 := hne 2 (by simp [torusPrismFaceCoord])
      dsimp [torusPrismFace] at hpF
      filter_upwards [hlt (by linarith [hpF.1] : 1 / 4 < p 1),
        hlt (lt_of_le_of_ne hpF.2.1 h0.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h0.2.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2.2)] with z h1l h0l h0r h2l h2r
      simp only [mem_torusPrismDomain_iff, torusPrismNormal,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor
      · intro ⟨_, _, _, h1r', _⟩; linarith [hpF.1]
      · intro hlt'; exact ⟨h0l, h0r, by linarith, by linarith [hpF.1], h2l, h2r, Or.inr (by
          rw [abs_of_pos (by linarith)]; linarith)⟩
    · have h1 := hne 1 (by simp [torusPrismFaceCoord])
      have h2 := hne 2 (by simp [torusPrismFaceCoord])
      dsimp [torusPrismFace] at hpF
      filter_upwards [hlt (by linarith [hpF.1] : -1 / 2 < p 0),
        hgt (by linarith [hpF.1] : p 0 < 1 / 4),
        hlt (lt_of_le_of_ne hpF.2.1 h1.2.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h1.2.2.1),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2.2)] with z h0l h0r h1l h1r h2l h2r
      simp only [mem_torusPrismDomain_iff, torusPrismNormal,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor
      · rintro ⟨_, _, _, _, _, _, ha0 | ha1⟩
        · rcases abs_cases (z 0) with ⟨hp0, _⟩ | ⟨hn0, _⟩ <;> linarith [hpF.1]
        · rcases abs_cases (z 1) with ⟨hp1, _⟩ | ⟨hn1, _⟩ <;> linarith
      · intro hlt'; exact ⟨h0l, by linarith [hpF.1], by linarith, by linarith, h2l, h2r,
          Or.inl (by rw [abs_of_neg (by linarith [hpF.1])]; linarith [hpF.1])⟩
    · have h1 := hne 1 (by simp [torusPrismFaceCoord])
      have h2 := hne 2 (by simp [torusPrismFaceCoord])
      dsimp [torusPrismFace] at hpF
      filter_upwards [hlt (by linarith [hpF.1] : -1 / 4 < p 0),
        hgt (by linarith [hpF.1] : p 0 < 1 / 2),
        hlt (lt_of_le_of_ne hpF.2.1 h1.2.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h1.2.2.1),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2.2)] with z h0l h0r h1l h1r h2l h2r
      simp only [mem_torusPrismDomain_iff, torusPrismNormal, inner_neg_right,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor
      · rintro ⟨_, _, _, _, _, _, ha0 | ha1⟩
        · rcases abs_cases (z 0) with ⟨hp0, _⟩ | ⟨hn0, _⟩ <;> linarith [hpF.1]
        · rcases abs_cases (z 1) with ⟨hp1, _⟩ | ⟨hn1, _⟩ <;> linarith
      · intro hgt'; exact ⟨by linarith [hpF.1], h0r, by linarith, by linarith, h2l, h2r,
          Or.inl (by rw [abs_of_pos (by linarith [hpF.1])]; linarith [hpF.1])⟩
    · have h0 := hne 0 (by simp [torusPrismFaceCoord])
      have h2 := hne 2 (by simp [torusPrismFaceCoord])
      dsimp [torusPrismFace] at hpF
      filter_upwards [hlt (by linarith [hpF.1] : -1 / 2 < p 1),
        hgt (by linarith [hpF.1] : p 1 < 1 / 4),
        hlt (lt_of_le_of_ne hpF.2.1 h0.2.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h0.2.2.1),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2.2)] with z h1l h1r h0l h0r h2l h2r
      simp only [mem_torusPrismDomain_iff, torusPrismNormal,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor
      · rintro ⟨_, _, _, _, _, _, ha0 | ha1⟩
        · rcases abs_cases (z 0) with ⟨hp0, _⟩ | ⟨hn0, _⟩ <;> linarith
        · rcases abs_cases (z 1) with ⟨hp1, _⟩ | ⟨hn1, _⟩ <;> linarith [hpF.1]
      · intro hlt'; exact ⟨by linarith, by linarith, h1l, by linarith [hpF.1], h2l, h2r,
          Or.inr (by rw [abs_of_neg (by linarith [hpF.1])]; linarith [hpF.1])⟩
    · have h0 := hne 0 (by simp [torusPrismFaceCoord])
      have h2 := hne 2 (by simp [torusPrismFaceCoord])
      dsimp [torusPrismFace] at hpF
      filter_upwards [hlt (by linarith [hpF.1] : -1 / 4 < p 1),
        hgt (by linarith [hpF.1] : p 1 < 1 / 2),
        hlt (lt_of_le_of_ne hpF.2.1 h0.2.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h0.2.2.1),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2.2)] with z h1l h1r h0l h0r h2l h2r
      simp only [mem_torusPrismDomain_iff, torusPrismNormal, inner_neg_right,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor
      · rintro ⟨_, _, _, _, _, _, ha0 | ha1⟩
        · rcases abs_cases (z 0) with ⟨hp0, _⟩ | ⟨hn0, _⟩ <;> linarith
        · rcases abs_cases (z 1) with ⟨hp1, _⟩ | ⟨hn1, _⟩ <;> linarith [hpF.1]
      · intro hgt'; exact ⟨by linarith, by linarith, by linarith [hpF.1], h1r, h2l, h2r,
          Or.inr (by rw [abs_of_pos (by linarith [hpF.1])]; linarith [hpF.1])⟩
    · have h0 := hne 0 (by simp [torusPrismFaceCoord])
      have h1 := hne 1 (by simp [torusPrismFaceCoord])
      dsimp [torusPrismFace] at hpF
      have hp01 : ∀ᶠ z in 𝓝 p, 1 / 4 < |z 0| ∨ 1 / 4 < |z 1| := by
        rcases hpF.2.2.2.2.2 with hp0 | hp1
        · rcases le_abs.mp hp0 with ha | ha
          · exact (hlt (lt_of_le_of_ne ha h0.2.2.1.symm)).mono fun z hz ↦
              Or.inl (lt_of_lt_of_le hz (le_abs_self _))
          · exact (hgt (lt_of_le_of_ne (by linarith) h0.2.1)).mono fun z hz ↦
              Or.inl (by rw [abs_of_neg (by linarith)]; linarith)
        · rcases le_abs.mp hp1 with ha | ha
          · exact (hlt (lt_of_le_of_ne ha h1.2.2.1.symm)).mono fun z hz ↦
              Or.inr (lt_of_lt_of_le hz (le_abs_self _))
          · exact (hgt (lt_of_le_of_ne (by linarith) h1.2.1)).mono fun z hz ↦
              Or.inr (by rw [abs_of_neg (by linarith)]; linarith)
      filter_upwards [hgt (by linarith [hpF.1] : p 2 < 1 / 2),
        hlt (lt_of_le_of_ne hpF.2.1 h0.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h0.2.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h1.1.symm), hgt (lt_of_le_of_ne hpF.2.2.2.2.1 h1.2.2.2),
        hp01] with z hz2 h0l h0r h1l h1r h01
      simp only [mem_torusPrismDomain_iff, torusPrismNormal, inner_neg_right,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor <;> intro h <;> [linarith [hpF.1];
        exact ⟨h0l, h0r, h1l, h1r, by linarith [hpF.1], hz2, h01⟩]
    · have h0 := hne 0 (by simp [torusPrismFaceCoord])
      have h1 := hne 1 (by simp [torusPrismFaceCoord])
      dsimp [torusPrismFace] at hpF
      have hp01 : ∀ᶠ z in 𝓝 p, 1 / 4 < |z 0| ∨ 1 / 4 < |z 1| := by
        rcases hpF.2.2.2.2.2 with hp0 | hp1
        · rcases le_abs.mp hp0 with ha | ha
          · exact (hlt (lt_of_le_of_ne ha h0.2.2.1.symm)).mono fun z hz ↦
              Or.inl (lt_of_lt_of_le hz (le_abs_self _))
          · exact (hgt (lt_of_le_of_ne (by linarith) h0.2.1)).mono fun z hz ↦
              Or.inl (by rw [abs_of_neg (by linarith)]; linarith)
        · rcases le_abs.mp hp1 with ha | ha
          · exact (hlt (lt_of_le_of_ne ha h1.2.2.1.symm)).mono fun z hz ↦
              Or.inr (lt_of_lt_of_le hz (le_abs_self _))
          · exact (hgt (lt_of_le_of_ne (by linarith) h1.2.1)).mono fun z hz ↦
              Or.inr (by rw [abs_of_neg (by linarith)]; linarith)
      filter_upwards [hlt (by linarith [hpF.1] : -1 / 2 < p 2),
        hlt (lt_of_le_of_ne hpF.2.1 h0.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h0.2.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h1.1.symm), hgt (lt_of_le_of_ne hpF.2.2.2.2.1 h1.2.2.2),
        hp01] with z hz2 h0l h0r h1l h1r h01
      simp only [mem_torusPrismDomain_iff, torusPrismNormal,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor <;> intro h <;> [linarith [hpF.1];
        exact ⟨h0l, h0r, h1l, h1r, hz2, by linarith [hpF.1], h01⟩]
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hnhds
  exact ⟨δ, hδ, by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hball hz⟩

end Papers.arxiv_2502_03446

end
