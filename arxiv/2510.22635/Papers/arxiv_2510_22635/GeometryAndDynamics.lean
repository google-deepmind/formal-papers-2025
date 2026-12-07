module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "A Sieve on
   Rational Imbalances and the First Appearance of Denominators", arXiv:2510.22635 (v2),
   https://arxiv.org/abs/2510.22635. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22635.CayleyExtension
public import PaperLib.Analysis.SpecialFunctions.Trigonometric.TanhCalculus
public import PaperLib.NumberTheory.ContinuedFractions.SpecialLinearNat.CalkinWilf
public import PaperLib.NumberTheory.ContinuedFractions.SternBrocot.Tree
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Symmetries, Hyperbolic Geometry, Classical Trees, and Dihedral Dynamics

Formalization of Sections 7, 8.1, 8.2, and 8.4 of Paul Alexander Bilokon,
*A Sieve on Rational Imbalances and the First Appearance of Denominators* (`arXiv:2510.22635v2`):
1. Sign and inversion involutions on $(-1, 1) \cap \mathbb{Q}$ and
   $(-1, 1) \cap \mathbb{Q} \setminus \{0\}$ (`main__8_.tex:208-212`).
2. Hyperbolic rapidity identity $\tanh(\tfrac{1}{2}\log(p/q)) = \delta(p,q)$, rational
   parametrization of the right branch of $x^2 - y^2 = 1$, stereographic projection, and
   light-cone coordinates (`main__8_.tex:239-245`).
3. Equivalences linking coprime positive pairs to $\mathbb{Q}_{>0}$, the Calkin–Wilf
   enumeration, and the Stern–Brocot tree via the Cayley transform (`main__8_.tex:247-254`).
4. Realization of $x \mapsto -x$, $x \mapsto 1/x$, and $x \mapsto (1+x)/(1-x)$ in
   $\mathrm{PGL}(2, \mathbb{Q})$, isomorphism of the generated subgroup with `DihedralGroup 4`
   of order $8$, orbit bounds on $\mathbb{P}^1(\mathbb{Q})$, and refutation of the
   $\mathrm{PSL}(2, \mathbb{Z})$ claim in Section 8.4 (`main__8_.tex:266-274`).
-/

public section

namespace Papers.arxiv_2510_22635

open scoped MatrixGroups OnePoint

/-! ### Section 7: Symmetries of $(-1, 1) \cap \mathbb{Q}$ -/

/-- Sign involution $N : x \mapsto -x$ on $(-1, 1) \cap \mathbb{Q}$ (`main__8_.tex:210`). -/
def negUnitSymmEquiv : {x : ℚ // -1 < x ∧ x < 1} ≃ {x : ℚ // -1 < x ∧ x < 1} where
  toFun x := ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  invFun x := ⟨-x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)

@[simp]
theorem negUnitSymmEquiv_apply (x : {x : ℚ // -1 < x ∧ x < 1}) :
    (negUnitSymmEquiv x : ℚ) = -x.1 := by unfold negUnitSymmEquiv; rfl

@[simp]
theorem negUnitSymmEquiv_symm_apply (x : {x : ℚ // -1 < x ∧ x < 1}) :
    (negUnitSymmEquiv.symm x : ℚ) = -x.1 := by unfold negUnitSymmEquiv; rfl

private theorem inv_lt_neg_one_or_one_lt_of_mem_punctured_unit
    {x : ℚ} (hlo : -1 < x) (hhi : x < 1) (hne : x ≠ 0) :
    x⁻¹ < -1 ∨ 1 < x⁻¹ := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · left
    have h1 : 1 < (-x)⁻¹ := (one_lt_inv₀ (neg_pos.mpr hneg)).mpr (by linarith)
    rw [inv_neg] at h1
    linarith
  · right
    exact (one_lt_inv₀ hpos).mpr hhi

private theorem inv_mem_punctured_unit_of_lt_neg_one_or_one_lt
    {r : ℚ} (hr : r < -1 ∨ 1 < r) :
    -1 < r⁻¹ ∧ r⁻¹ < 1 ∧ r⁻¹ ≠ 0 := by
  rcases hr with hlt | hgt
  · have hneg : r < 0 := by linarith
    have hpos : 0 < -r := neg_pos.mpr hneg
    have h1 : (-r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [inv_neg] at h1
    have h2 : 0 < -r⁻¹ := by rw [← inv_neg]; exact inv_pos.mpr hpos
    refine ⟨by linarith, by linarith, inv_ne_zero hneg.ne⟩
  · have hpos : 0 < r := by linarith
    refine ⟨by linarith [inv_pos.mpr hpos], inv_lt_one_of_one_lt₀ hgt, inv_ne_zero hpos.ne'⟩

/-- Inversion bijection $I : x \mapsto x^{-1}$ mapping $(-1, 1) \cap \mathbb{Q} \setminus \{0\}$
onto $\{r \in \mathbb{Q} : r < -1 \text{ or } r > 1\}$ (`main__8_.tex:210`). -/
def invPuncturedUnitEquiv :
    {x : ℚ // -1 < x ∧ x < 1 ∧ x ≠ 0} ≃ {r : ℚ // r < -1 ∨ 1 < r} where
  toFun x := ⟨x.1⁻¹, inv_lt_neg_one_or_one_lt_of_mem_punctured_unit x.2.1 x.2.2.1 x.2.2.2⟩
  invFun r := ⟨r.1⁻¹, inv_mem_punctured_unit_of_lt_neg_one_or_one_lt r.2⟩
  left_inv x := Subtype.ext (inv_inv x.1)
  right_inv r := Subtype.ext (inv_inv r.1)

@[simp]
theorem invPuncturedUnitEquiv_apply (x : {x : ℚ // -1 < x ∧ x < 1 ∧ x ≠ 0}) :
    (invPuncturedUnitEquiv x : ℚ) = x.1⁻¹ := by unfold invPuncturedUnitEquiv; rfl

@[simp]
theorem invPuncturedUnitEquiv_symm_apply (r : {r : ℚ // r < -1 ∨ 1 < r}) :
    (invPuncturedUnitEquiv.symm r : ℚ) = r.1⁻¹ := by unfold invPuncturedUnitEquiv; rfl

/-- Under $\delta(p, q) = (p - q)/(p + q)$, `negUnitSymmEquiv` corresponds to swapping
$(p, q) \mapsto (q, p)$ (`main__8_.tex:210`). -/
theorem negUnitSymmEquiv_imbalance {p q : ℤ} (hpq : p + q ≠ 0)
    (hlo : -1 < imbalance p q) (hhi : imbalance p q < 1) :
    (negUnitSymmEquiv ⟨imbalance p q, hlo, hhi⟩ : ℚ) = imbalance q p := by
  rw [negUnitSymmEquiv_apply]
  exact (imbalance_swap hpq).symm

/-- Under $\delta(p, q) = (p - q)/(p + q)$, `invPuncturedUnitEquiv` corresponds to negating the
second coordinate $(p, q) \mapsto (p, -q)$ (`main__8_.tex:210-212`). -/
theorem invPuncturedUnitEquiv_imbalance {p q : ℤ}
    (hlo : -1 < imbalance p q) (hhi : imbalance p q < 1) (hne : imbalance p q ≠ 0) :
    (invPuncturedUnitEquiv ⟨imbalance p q, hlo, hhi, hne⟩ : ℚ) = imbalance p (-q) := by
  have hpq : p + q ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hpq_sub : p - q ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [invPuncturedUnitEquiv_apply]
  exact (imbalance_neg_snd hpq hpq_sub).symm

/-- Refutation of Section 7 (`main__8_.tex:208-212`): $I : x \mapsto 1/x$ does not preserve
$(-1, 1) \cap \mathbb{Q}$ (it maps $(-1, 1) \cap \mathbb{Q} \setminus \{0\}$ onto
$\{r \in \mathbb{Q} : |r| > 1\}$). -/
theorem not_mapsTo_inv_Ioo_neg_one_one :
    ¬ Set.MapsTo (fun x : ℚ ↦ x⁻¹) {x : ℚ | -1 < x ∧ x < 1} {x : ℚ | -1 < x ∧ x < 1} := by
  intro hmaps
  have h := hmaps (x := 1 / 2) (by norm_num)
  norm_num at h

/-! ### Section 8.1: Geometric Interpretation and the Unit Hyperbola -/

/-- Exponential quotient formula for $\tanh \theta$ (`main__8_.tex:242`). -/
theorem tanh_eq_exp_sub_exp_div (θ : ℝ) :
    Real.tanh θ = (Real.exp θ - Real.exp (-θ)) / (Real.exp θ + Real.exp (-θ)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hden : Real.exp θ + Real.exp (-θ) ≠ 0 :=
    (add_pos (Real.exp_pos θ) (Real.exp_pos (-θ))).ne'
  field_simp

/-- Rapidity identity $\tanh(\tfrac{1}{2} \log(p/q)) = \delta(p, q)$ for positive integers
$p, q > 0$ (`main__8_.tex:240-244`). -/
theorem tanh_half_log_div_eq_imbalance {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    Real.tanh ((1 / 2 : ℝ) * Real.log ((p : ℝ) / (q : ℝ))) =
      ((imbalance p q : ℚ) : ℝ) := by
  have hp_r : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hp
  have hq_r : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  rw [Real.tanh_eq_exp_sub_div,
    show 2 * ((1 / 2 : ℝ) * Real.log ((p : ℝ) / (q : ℝ))) = Real.log ((p : ℝ) / (q : ℝ)) by ring,
    Real.exp_log (div_pos hp_r hq_r), imbalance_def]
  push_cast
  have hq_ne : (q : ℝ) ≠ 0 := hq_r.ne'
  have hpq_ne : (p : ℝ) + (q : ℝ) ≠ 0 := (add_pos hp_r hq_r).ne'
  field_simp

/-- Rational point on the unit hyperbola $x^2 - y^2 = 1$ associated to homogeneous coordinates
$(p, q)$ (`main__8_.tex:245`). -/
def hyperbolaPoint (p q : ℤ) : ℚ × ℚ :=
  (((p : ℚ) ^ 2 + (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ)),
    ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ)))

theorem hyperbolaPoint_def (p q : ℤ) :
    hyperbolaPoint p q =
      (((p : ℚ) ^ 2 + (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ)),
        ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ))) := by unfold hyperbolaPoint; rfl

@[simp]
theorem hyperbolaPoint_fst (p q : ℤ) :
    (hyperbolaPoint p q).1 = ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ)) := by
  unfold hyperbolaPoint; rfl

@[simp]
theorem hyperbolaPoint_snd (p q : ℤ) :
    (hyperbolaPoint p q).2 = ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ)) := by
  unfold hyperbolaPoint; rfl

/-- Every point `hyperbolaPoint p q` ($p, q \ne 0$) lies on the unit hyperbola $x^2 - y^2 = 1$. -/
theorem hyperbolaPoint_on_unit_hyperbola {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (hyperbolaPoint p q).1 ^ 2 - (hyperbolaPoint p q).2 ^ 2 = 1 := by
  simp only [hyperbolaPoint_fst, hyperbolaPoint_snd]
  have hp' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  field_simp; ring

/-- Stereographic projection from $(-1, 0)$ maps `hyperbolaPoint p q` to $\delta(p, q)$. -/
theorem hyperbolaPoint_stereographic {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0) :
    (hyperbolaPoint p q).2 / ((hyperbolaPoint p q).1 + 1) = imbalance p q := by
  have hp' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hpq' : (p : ℚ) + (q : ℚ) ≠ 0 := by exact_mod_cast hpq
  have h1 : (hyperbolaPoint p q).1 + 1 = ((p : ℚ) + (q : ℚ)) ^ 2 / (2 * (p : ℚ) * (q : ℚ)) := by
    rw [hyperbolaPoint_fst]; field_simp; ring
  rw [hyperbolaPoint_snd, h1, imbalance_def]
  push_cast
  field_simp; ring

/-- Light-cone coordinates $x + y = p/q$ and $x - y = q/p$ of `hyperbolaPoint p q`. -/
theorem hyperbolaPoint_lightcone {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (hyperbolaPoint p q).1 + (hyperbolaPoint p q).2 = (p : ℚ) / (q : ℚ) ∧
      (hyperbolaPoint p q).1 - (hyperbolaPoint p q).2 = (q : ℚ) / (p : ℚ) := by
  simp only [hyperbolaPoint_fst, hyperbolaPoint_snd]
  have hp' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  constructor <;> · field_simp; ring

theorem cosh_log_div_eq_hyperbolaPoint_fst {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    Real.cosh (Real.log ((p : ℝ) / (q : ℝ))) = ((hyperbolaPoint p q).1 : ℝ) := by
  have hp_r : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hp
  have hq_r : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (div_pos hp_r hq_r), hyperbolaPoint_fst]
  push_cast
  field_simp

theorem sinh_log_div_eq_hyperbolaPoint_snd {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    Real.sinh (Real.log ((p : ℝ) / (q : ℝ))) = ((hyperbolaPoint p q).2 : ℝ) := by
  have hp_r : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hp
  have hq_r : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos hp_r hq_r), hyperbolaPoint_snd]
  push_cast
  field_simp

private theorem hyperbola_add_pos {x y : ℚ} (hxy : x ^ 2 - y ^ 2 = 1) (hx : 0 < x) :
    0 < x + y := by
  by_contra hle
  push Not at hle
  have hdiff : 0 < x - y := by linarith
  have hprod : (x + y) * (x - y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hdiff.le
  linarith [show (x + y) * (x - y) = x ^ 2 - y ^ 2 by ring]

private theorem rat_div_nat_num_den {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    (((p : ℚ) / (q : ℚ)).num.natAbs, ((p : ℚ) / (q : ℚ)).den) = (p, q) := by
  have hq' : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hcop' : Nat.Coprime (p : ℤ).natAbs (q : ℤ).natAbs := by simpa using hcop
  have hnum : ((p : ℚ) / (q : ℚ)).num = (p : ℤ) := by
    simpa using Rat.num_div_eq_of_coprime hq' hcop'
  have hden : ((p : ℚ) / (q : ℚ)).den = q := by
    have hd : (((p : ℚ) / (q : ℚ)).den : ℤ) = (q : ℤ) := by
      simpa using Rat.den_div_eq_of_coprime hq' hcop'
    omega
  ext
  · simp [hnum]
  · exact hden

/-- Bijection between coprime positive pairs $(p, q)$ and rational points $(x, y)$ on the
right branch $\{x^2 - y^2 = 1, x > 0\}$ of the unit hyperbola (`main__8_.tex:245`). -/
def coprimePosPairEquivHyperbolaRightBranch :
    {pq : ℕ × ℕ // 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2} ≃
      {xy : ℚ × ℚ // xy.1 ^ 2 - xy.2 ^ 2 = 1 ∧ 0 < xy.1} where
  toFun pq := ⟨hyperbolaPoint (pq.1.1 : ℤ) (pq.1.2 : ℤ),
    hyperbolaPoint_on_unit_hyperbola (by omega) (by omega), by
      simp only [hyperbolaPoint_fst]
      have hp : (0 : ℚ) < (pq.1.1 : ℚ) := Nat.cast_pos.mpr pq.2.1
      have hq : (0 : ℚ) < (pq.1.2 : ℚ) := Nat.cast_pos.mpr pq.2.2.1
      exact div_pos (add_pos (sq_pos_of_pos hp) (sq_pos_of_pos hq))
        (mul_pos (mul_pos (by norm_num) hp) hq)⟩
  invFun xy :=
    let r := xy.1.1 + xy.1.2
    have hr : 0 < r := hyperbola_add_pos xy.2.1 xy.2.2
    ⟨(r.num.natAbs, r.den), Int.natAbs_pos.mpr (Rat.num_pos.mpr hr).ne', r.den_pos, r.reduced⟩
  left_inv pq := by
    apply Subtype.ext
    dsimp only
    rw [(hyperbolaPoint_lightcone (by omega) (by omega)).1]
    exact rat_div_nat_num_den pq.2.2.1 pq.2.2.2
  right_inv xy := by
    apply Subtype.ext
    dsimp only
    set r := xy.1.1 + xy.1.2
    have hr : 0 < r := hyperbola_add_pos xy.2.1 xy.2.2
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
    have hdiv : (((r.num.natAbs : ℕ) : ℤ) : ℚ) / (((r.den : ℕ) : ℤ) : ℚ) = r := by
      rw [Int.natAbs_of_nonneg hnum_pos.le, Int.cast_natCast]
      exact Rat.num_div_den r
    have hlc := hyperbolaPoint_lightcone
      (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hnum_pos.ne')).ne'
      (Int.natCast_pos.mpr r.den_pos).ne'
    have hsum : (hyperbolaPoint (r.num.natAbs : ℤ) (r.den : ℤ)).1 +
        (hyperbolaPoint (r.num.natAbs : ℤ) (r.den : ℤ)).2 = xy.1.1 + xy.1.2 :=
      hlc.1.trans hdiv
    have hdiff : (hyperbolaPoint (r.num.natAbs : ℤ) (r.den : ℤ)).1 -
        (hyperbolaPoint (r.num.natAbs : ℤ) (r.den : ℤ)).2 = xy.1.1 - xy.1.2 := by
      rw [hlc.2, ← inv_div, hdiv]
      refine inv_eq_of_mul_eq_one_right ?_
      calc r * (xy.1.1 - xy.1.2) = xy.1.1 ^ 2 - xy.1.2 ^ 2 := by simp [r]; ring
        _ = 1 := xy.2.1
    ext <;> linarith

@[simp]
theorem coprimePosPairEquivHyperbolaRightBranch_apply
    (pq : {pq : ℕ × ℕ // 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2}) :
    (coprimePosPairEquivHyperbolaRightBranch pq : ℚ × ℚ) =
      hyperbolaPoint (pq.1.1 : ℤ) (pq.1.2 : ℤ) := by
  unfold coprimePosPairEquivHyperbolaRightBranch; rfl

@[simp]
theorem coprimePosPairEquivHyperbolaRightBranch_symm_apply
    (xy : {xy : ℚ × ℚ // xy.1 ^ 2 - xy.2 ^ 2 = 1 ∧ 0 < xy.1}) :
    (coprimePosPairEquivHyperbolaRightBranch.symm xy : ℕ × ℕ) =
      ((xy.1.1 + xy.1.2).num.natAbs, (xy.1.1 + xy.1.2).den) := by
  unfold coprimePosPairEquivHyperbolaRightBranch; rfl

/-! ### Section 8.2: Relation to Calkin–Wilf and Stern–Brocot Enumerations -/

/-- Canonical bijection $(p, q) \mapsto p/q$ from coprime positive pairs to
$\mathbb{Q}_{>0}$ (`main__8_.tex:250`). -/
def coprimePosPairEquivPosRat :
    {pq : ℕ × ℕ // 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2} ≃ {r : ℚ // 0 < r} where
  toFun pq := ⟨(pq.1.1 : ℚ) / (pq.1.2 : ℚ),
    div_pos (Nat.cast_pos.mpr pq.2.1) (Nat.cast_pos.mpr pq.2.2.1)⟩
  invFun r := ⟨(r.1.num.natAbs, r.1.den),
    Int.natAbs_pos.mpr (Rat.num_pos.mpr r.2).ne', r.1.den_pos, r.1.reduced⟩
  left_inv pq := Subtype.ext (rat_div_nat_num_den pq.2.2.1 pq.2.2.2)
  right_inv r := by
    apply Subtype.ext
    dsimp only
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr r.2).le]
    exact Rat.num_div_den r.1

@[simp]
theorem coprimePosPairEquivPosRat_apply
    (pq : {pq : ℕ × ℕ // 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2}) :
    (coprimePosPairEquivPosRat pq : ℚ) = (pq.1.1 : ℚ) / (pq.1.2 : ℚ) := by
  unfold coprimePosPairEquivPosRat; rfl

@[simp]
theorem coprimePosPairEquivPosRat_symm_apply (r : {r : ℚ // 0 < r}) :
    (coprimePosPairEquivPosRat.symm r : ℕ × ℕ) = (r.1.num.natAbs, r.1.den) := by
  unfold coprimePosPairEquivPosRat; rfl

/-- Composition of the symmetric imbalance bijection with the Cayley transform sends
$(p, q)$ to $p/q$ (`main__8_.tex:250`). -/
theorem cayleyRatEquiv_comp_coprimePosPairEquivSymmetricRat
    (pq : {pq : ℕ × ℕ // 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2}) :
    cayleyRatEquiv (coprimePosPairEquivSymmetricRat pq) = coprimePosPairEquivPosRat pq := by
  apply Subtype.ext
  have hpq : ((pq.1.1 : ℤ) : ℚ) + ((pq.1.2 : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : (pq.1.1 : ℤ) + pq.1.2 ≠ 0)
  rw [cayleyRatEquiv_apply, coprimePosPairEquivSymmetricRat_apply,
    coprimePosPairEquivPosRat_apply,
    cayleyTransform_imbalance hpq (by exact_mod_cast pq.2.2.1.ne' : ((pq.1.2 : ℤ) : ℚ) ≠ 0)]
  push_cast
  rfl

section
open PaperLib

/-- Factorization of the Calkin–Wilf enumeration `Nat.calkinWilfRatEquiv` through the
imbalance bijection and the Cayley transform (`main__8_.tex:252`). -/
theorem calkinWilfRatEquiv_eq_comp :
    Nat.calkinWilfRatEquiv =
      (Nat.calkinWilfPairEquiv.trans coprimePosPairEquivSymmetricRat).trans cayleyRatEquiv := by
  ext k
  rw [Equiv.trans_apply, Equiv.trans_apply, cayleyRatEquiv_comp_coprimePosPairEquivSymmetricRat]
  simp [Nat.calkinWilfRatEquiv_apply, Nat.coe_calkinWilfRat, Nat.coe_calkinWilfPairEquiv,
    Nat.calkinWilfPair_fst, Nat.calkinWilfPair_snd]

/-- Parametrization of coprime positive pairs $(p, q)$ by Stern–Brocot tree paths via
$(p - q)/(p + q) \mapsto p/q$ (`main__8_.tex:252`). -/
noncomputable def sternBrocot_via_imbalance :
    List Bool ≃ {pq : ℕ × ℕ // 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2} :=
  Rat.sternBrocotEquiv.trans coprimePosPairEquivPosRat.symm

@[simp]
theorem sternBrocot_via_imbalance_apply (w : List Bool) :
    sternBrocot_via_imbalance w = coprimePosPairEquivPosRat.symm (Rat.sternBrocotVal w) := by
  unfold sternBrocot_via_imbalance; rfl

@[simp]
theorem sternBrocot_via_imbalance_symm_apply
    (pq : {pq : ℕ × ℕ // 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2}) :
    sternBrocot_via_imbalance.symm pq =
      Rat.sternBrocotEquiv.symm (coprimePosPairEquivPosRat pq) := by
  unfold sternBrocot_via_imbalance; rfl

theorem cayleyRatEquiv_coprimePosPairEquivSymmetricRat_sternBrocot (w : List Bool) :
    cayleyRatEquiv (coprimePosPairEquivSymmetricRat (sternBrocot_via_imbalance w)) =
      Rat.sternBrocotEquiv w := by
  rw [cayleyRatEquiv_comp_coprimePosPairEquivSymmetricRat, sternBrocot_via_imbalance_apply,
    coprimePosPairEquivPosRat.apply_symm_apply, Rat.sternBrocotEquiv_apply]

end

/-! ### Section 8.4: Dihedral Group Structure and Refutation of the $\mathrm{PSL}(2,
  \mathbb{Z})$ Claim -/

/-- Matrix in $\mathrm{GL}(2, \mathbb{Q})$ representing $x \mapsto -x$. -/
def symmNegGL : GL (Fin 2) ℚ where
  val := !![(-1 : ℚ), 0; 0, 1]
  inv := !![(-1 : ℚ), 0; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Matrix in $\mathrm{GL}(2, \mathbb{Q})$ representing $x \mapsto 1/x$. -/
def symmInvGL : GL (Fin 2) ℚ where
  val := !![(0 : ℚ), 1; 1, 0]
  inv := !![(0 : ℚ), 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Matrix in $\mathrm{GL}(2, \mathbb{Q})$ representing $x \mapsto (1 + x)/(1 - x)$. -/
def symmCayleyGL : GL (Fin 2) ℚ where
  val := !![(1 : ℚ), 1; -1, 1]
  inv := !![(1 / 2 : ℚ), -(1 / 2); 1 / 2, 1 / 2]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Class of `symmNegGL` in $\mathrm{PGL}(2, \mathbb{Q})$. -/
def symmNegPGL : PGL(2, ℚ) := Matrix.ProjGenLinGroup.mk symmNegGL

/-- Class of `symmInvGL` in $\mathrm{PGL}(2, \mathbb{Q})$. -/
def symmInvPGL : PGL(2, ℚ) := Matrix.ProjGenLinGroup.mk symmInvGL

/-- Class of `symmCayleyGL` in $\mathrm{PGL}(2, \mathbb{Q})$. -/
def symmCayleyPGL : PGL(2, ℚ) := Matrix.ProjGenLinGroup.mk symmCayleyGL

theorem symmNegPGL_def : symmNegPGL = Matrix.ProjGenLinGroup.mk symmNegGL := by
  unfold symmNegPGL; rfl

theorem symmInvPGL_def : symmInvPGL = Matrix.ProjGenLinGroup.mk symmInvGL := by
  unfold symmInvPGL; rfl

theorem symmCayleyPGL_def : symmCayleyPGL = Matrix.ProjGenLinGroup.mk symmCayleyGL := by
  unfold symmCayleyPGL; rfl

/-- `symmNegPGL` acts on $\mathbb{Q} \subset \mathbb{P}^1(\mathbb{Q})$ by $x \mapsto -x$. -/
theorem symmNegPGL_smul_coe (x : ℚ) :
    symmNegPGL • (x : OnePoint ℚ) = ((-x : ℚ) : OnePoint ℚ) := by
  rw [symmNegPGL_def, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [symmNegGL]

/-- `symmInvPGL` acts on $\mathbb{Q}^{\times} \subset \mathbb{P}^1(\mathbb{Q})$ by
$x \mapsto x^{-1}$. -/
theorem symmInvPGL_smul_coe {x : ℚ} (hx : x ≠ 0) :
    symmInvPGL • (x : OnePoint ℚ) = ((x⁻¹ : ℚ) : OnePoint ℚ) := by
  rw [symmInvPGL_def, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [symmInvGL, hx, one_div]

/-- `symmCayleyPGL` acts on $\mathbb{Q} \setminus \{1\} \subset \mathbb{P}^1(\mathbb{Q})$ by
$x \mapsto (1 + x)/(1 - x)$. -/
theorem symmCayleyPGL_smul_coe {x : ℚ} (hx : x ≠ 1) :
    symmCayleyPGL • (x : OnePoint ℚ) = (((1 + x) / (1 - x) : ℚ) : OnePoint ℚ) := by
  rw [symmCayleyPGL_def, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  have hden : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  simp only [symmCayleyGL, Units.val_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, neg_mul, one_mul, neg_add_eq_sub, hden,
    ↓reduceIte, OnePoint.coe_eq_coe]
  ring

theorem symmNegPGL_smul_infty : symmNegPGL • (∞ : OnePoint ℚ) = ∞ := by
  rw [symmNegPGL_def, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]; simp [symmNegGL]

theorem symmInvPGL_smul_zero : symmInvPGL • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
  rw [symmInvPGL_def, OnePoint.pglMk_smul, OnePoint.smul_some_eq_infty_iff]; simp [symmInvGL]

theorem symmInvPGL_smul_infty : symmInvPGL • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
  rw [symmInvPGL_def, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]; simp [symmInvGL]

theorem symmCayleyPGL_smul_one : symmCayleyPGL • ((1 : ℚ) : OnePoint ℚ) = ∞ := by
  rw [symmCayleyPGL_def, OnePoint.pglMk_smul, OnePoint.smul_some_eq_infty_iff]
  simp [symmCayleyGL]

theorem symmCayleyPGL_smul_infty :
    symmCayleyPGL • (∞ : OnePoint ℚ) = ((-1 : ℚ) : OnePoint ℚ) := by
  rw [symmCayleyPGL_def, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]
  simp [symmCayleyGL]

/-- Subgroup of $\mathrm{PGL}(2, \mathbb{Q})$ generated by $x \mapsto -x$, $x \mapsto 1/x$,
and $x \mapsto (1+x)/(1-x)$ (`main__8_.tex:267-271`). -/
def imbalanceSymmetryGroup : Subgroup PGL(2, ℚ) :=
  Subgroup.closure {symmNegPGL, symmInvPGL, symmCayleyPGL}

theorem imbalanceSymmetryGroup_def :
    imbalanceSymmetryGroup = Subgroup.closure {symmNegPGL, symmInvPGL, symmCayleyPGL} := by
  unfold imbalanceSymmetryGroup; rfl

private theorem symmNegPGL_mul_self : symmNegPGL * symmNegPGL = 1 := by
  rw [symmNegPGL_def, ← map_mul, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨1, Units.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmNegGL]

private theorem symmNeg_mul_cayley_sq :
    (symmNegPGL * symmCayleyPGL) * (symmNegPGL * symmCayleyPGL) = 1 := by
  rw [symmNegPGL_def, symmCayleyPGL_def, ← map_mul, ← map_mul, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨Units.mk0 2 (by norm_num), Units.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symmNegGL, symmCayleyGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] <;>
    norm_num

private theorem symmCayleyPGL_sq : symmCayleyPGL ^ 2 = symmNegPGL * symmInvPGL := by
  rw [sq, symmCayleyPGL_def, symmNegPGL_def, symmInvPGL_def, ← map_mul, ← map_mul,
    Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 (-(1 / 2)) (by norm_num), Units.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symmNegGL, symmInvGL, symmCayleyGL, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.scalar_apply] <;>
    norm_num

private theorem symmCayleyPGL_pow_four : symmCayleyPGL ^ 4 = 1 := by
  rw [show symmCayleyPGL ^ 4 = symmCayleyPGL ^ 2 * symmCayleyPGL ^ 2 by rw [← pow_add],
    symmCayleyPGL_sq, symmNegPGL_def, symmInvPGL_def, ← map_mul, ← map_mul,
    Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨Units.mk0 (-1) (by norm_num), Units.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symmNegGL, symmInvGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]

private theorem symmNegPGL_ne_one : symmNegPGL ≠ 1 := by
  intro h1
  have hsmul := congrArg (fun g : PGL(2, ℚ) ↦ g • ((1 : ℚ) : OnePoint ℚ)) h1
  rw [symmNegPGL_smul_coe, one_smul] at hsmul
  norm_num at hsmul

private theorem symmNeg_mul_cayley_ne_one : symmNegPGL * symmCayleyPGL ≠ 1 := by
  intro h1
  have hsmul := congrArg (fun g : PGL(2, ℚ) ↦ g • ((0 : ℚ) : OnePoint ℚ)) h1
  rw [mul_smul, symmCayleyPGL_smul_coe (by norm_num),
    show ((1 + (0 : ℚ)) / (1 - 0) : ℚ) = 1 by norm_num, symmNegPGL_smul_coe, one_smul] at hsmul
  norm_num at hsmul

private theorem orderOf_symmCayleyPGL : orderOf symmCayleyPGL = 4 := by
  have hne2 : symmCayleyPGL ^ 2 ≠ 1 := by
    intro h2
    have hsmul := congrArg (fun g : PGL(2, ℚ) ↦ g • ((0 : ℚ) : OnePoint ℚ)) h2
    rw [sq, mul_smul, symmCayleyPGL_smul_coe (by norm_num),
      show ((1 + (0 : ℚ)) / (1 - 0) : ℚ) = 1 by norm_num, one_smul,
      symmCayleyPGL_smul_one] at hsmul
    exact absurd hsmul (OnePoint.infty_ne_coe (0 : ℚ))
  have hdvd : orderOf symmCayleyPGL ∣ 4 := orderOf_dvd_of_pow_eq_one symmCayleyPGL_pow_four
  have hle : orderOf symmCayleyPGL ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  have hne0 : orderOf symmCayleyPGL ≠ 0 :=
    fun h0 ↦ by rw [h0] at hdvd; exact absurd hdvd (by decide)
  have hne1 : orderOf symmCayleyPGL ≠ 1 := fun h1 ↦ hne2 (by simp [orderOf_eq_one_iff.mp h1])
  have hne2' : orderOf symmCayleyPGL ≠ 2 := fun h2 ↦ by
    have hp := pow_orderOf_eq_one symmCayleyPGL; rw [h2] at hp; exact hne2 hp
  have hne3 : orderOf symmCayleyPGL ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; omega
  omega

/-- The subgroup generated by $x \mapsto -x$, $x \mapsto 1/x$, and $x \mapsto (1+x)/(1-x)$ in
$\mathrm{PGL}(2, \mathbb{Q})$ is isomorphic to the dihedral group $D_4$ of order $8$. -/
noncomputable def imbalanceSymmetryGroupEquivDihedral :
    imbalanceSymmetryGroup ≃* DihedralGroup 4 := by
  let s : imbalanceSymmetryGroup := ⟨symmNegPGL, Subgroup.subset_closure (by simp)⟩
  let c : imbalanceSymmetryGroup := ⟨symmCayleyPGL, Subgroup.subset_closure (by simp)⟩
  let t : imbalanceSymmetryGroup := s * c
  have hs : s * s = 1 := Subtype.ext symmNegPGL_mul_self
  have ht : t * t = 1 := Subtype.ext symmNeg_mul_cayley_sq
  have hs1 : s ≠ 1 := fun h ↦ symmNegPGL_ne_one (congrArg Subtype.val h)
  have ht1 : t ≠ 1 := fun h ↦ symmNeg_mul_cayley_ne_one (congrArg Subtype.val h)
  have hst : s * t = c := by change s * (s * c) = c; rw [← mul_assoc, hs, one_mul]
  have hn : orderOf (s * t) = 4 := by
    rw [hst, ← orderOf_injective imbalanceSymmetryGroup.subtype Subtype.coe_injective]
    exact orderOf_symmCayleyPGL
  have hgen : Subgroup.closure ({s, t} : Set imbalanceSymmetryGroup) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨g, hg⟩ _
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact Subgroup.subset_closure (by simp [s])
      · have hinv : (⟨symmInvPGL, Subgroup.subset_closure (by simp)⟩ : imbalanceSymmetryGroup) =
            s * (s * t) ^ 2 := by
          apply Subtype.ext
          rw [hst]
          change symmInvPGL = symmNegPGL * symmCayleyPGL ^ 2
          rw [symmCayleyPGL_sq, ← mul_assoc, symmNegPGL_mul_self, one_mul]
        rw [hinv]
        exact mul_mem (Subgroup.subset_closure (by simp [s]))
          (pow_mem (mul_mem (Subgroup.subset_closure (by simp [s]))
            (Subgroup.subset_closure (by simp [t]))) 2)
      · have hc : c = s * t := hst.symm
        change c ∈ Subgroup.closure {s, t}
        rw [hc]
        exact mul_mem (Subgroup.subset_closure (by simp [s]))
          (Subgroup.subset_closure (by simp [t]))
    | one => exact one_mem _
    | mul _ _ _ _ h1 h2 => exact mul_mem (h1 trivial) (h2 trivial)
    | inv _ _ h1 => exact inv_mem (h1 trivial)
  exact (TauCeti.dihedralGroupMulEquiv hs ht hs1 ht1 hn hgen).symm

/-- `imbalanceSymmetryGroup` has cardinality $8$. -/
theorem card_imbalanceSymmetryGroup : Nat.card imbalanceSymmetryGroup = 8 := by
  rw [Nat.card_congr imbalanceSymmetryGroupEquivDihedral.toEquiv, DihedralGroup.nat_card]

/-- Non-vacuity witness for `imbalanceSymmetryGroupEquivDihedral`. -/
theorem nonempty_imbalanceSymmetryGroup_mulEquiv_dihedral :
    Nonempty (imbalanceSymmetryGroup ≃* DihedralGroup 4) :=
  ⟨imbalanceSymmetryGroupEquivDihedral⟩

private theorem not_mem_toPGL_range_of_det_not_sq {g : GL (Fin 2) ℚ}
    (hdet : ∀ u : ℚ, g.det.val ≠ u ^ 2) :
    Matrix.ProjGenLinGroup.mk g ∉
      (Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℚ) →* PGL(2, ℚ)).range := by
  rintro ⟨x, hx⟩
  induction x using QuotientGroup.induction_on with
  | H A =>
    rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hx
    rcases hx with ⟨u, hu⟩
    have hdet_eq : ((Matrix.SpecialLinearGroup.toGL A *
        Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ).det = (g : Matrix (Fin 2) (Fin 2) ℚ).det :=
      congrArg Matrix.det (congrArg Units.val hu)
    simp only [Units.val_mul, Matrix.det_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hdet_eq
    have hA : ((Matrix.SpecialLinearGroup.toGL A : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ).det = 1 := A.2
    rw [hA, one_mul] at hdet_eq
    exact hdet u.val hdet_eq.symm

/-- Refutation of Section 8.4 (`main__8_.tex:267-271`): $x \mapsto -x$ has determinant $-1$
and therefore does not lie in the image of $\mathrm{PSL}(2, \mathbb{Q}) \to \mathrm{PGL}(2,
  \mathbb{Q})$. -/
theorem symmNegPGL_not_mem_toPGL_range :
    symmNegPGL ∉
      (Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℚ) →* PGL(2, ℚ)).range :=
  not_mem_toPGL_range_of_det_not_sq fun u hu ↦ by
    have hdet : symmNegGL.det.val = -1 := by simp [symmNegGL, Matrix.det_fin_two]
    rw [hdet] at hu; linarith [sq_nonneg u]

/-- Refutation of Section 8.4 (`main__8_.tex:267-271`): $x \mapsto 1/x$ has determinant $-1$
and therefore does not lie in the image of $\mathrm{PSL}(2, \mathbb{Q}) \to \mathrm{PGL}(2,
  \mathbb{Q})$. -/
theorem symmInvPGL_not_mem_toPGL_range :
    symmInvPGL ∉
      (Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℚ) →* PGL(2, ℚ)).range :=
  not_mem_toPGL_range_of_det_not_sq fun u hu ↦ by
    have hdet : symmInvGL.det.val = -1 := by simp [symmInvGL, Matrix.det_fin_two]
    rw [hdet] at hu; linarith [sq_nonneg u]

/-- Refutation of Section 8.4 (`main__8_.tex:267-271`): $x \mapsto (1+x)/(1-x)$ has
determinant $2 \notin (\mathbb{Q}^\times)^2$ and therefore does not lie in the image of
$\mathrm{PSL}(2, \mathbb{Q}) \to \mathrm{PGL}(2, \mathbb{Q})$. -/
theorem symmCayleyPGL_not_mem_toPGL_range :
    symmCayleyPGL ∉
      (Matrix.ProjectiveSpecialLinearGroup.toPGL : PSL(2, ℚ) →* PGL(2, ℚ)).range := by
  refine not_mem_toPGL_range_of_det_not_sq fun u hu ↦ ?_
  have hdet : symmCayleyGL.det.val = 2 := by simp [symmCayleyGL, Matrix.det_fin_two]; norm_num
  rw [hdet, ← Rat.num_div_den u] at hu
  have hden_ne : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_pos.ne'
  have hsq_q : (u.num : ℚ) ^ 2 = 2 * (u.den : ℚ) ^ 2 := by field_simp at hu; linarith
  have hsq_z : u.num ^ 2 = 2 * (u.den : ℤ) ^ 2 := by exact_mod_cast hsq_q
  have hsq_nat : u.num.natAbs ^ 2 = 2 * u.den ^ 2 := by zify; simpa [sq_abs] using hsq_z
  rcases Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨u.den ^ 2, hsq_nat⟩ with ⟨k, hk⟩
  have hden_sq : u.den ^ 2 = 2 * k ^ 2 := by
    have : 2 * u.den ^ 2 = 2 * (2 * k ^ 2) := by
      calc 2 * u.den ^ 2 = u.num.natAbs ^ 2 := hsq_nat.symm
        _ = (2 * k) ^ 2 := by rw [hk]
        _ = 2 * (2 * k ^ 2) := by ring
    omega
  have hdvd_den : 2 ∣ u.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hden_sq⟩
  have hg := Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  rw [u.reduced.gcd_eq_one] at hg
  omega

/-- Refutation of Section 8.4 (`main__8_.tex:271-273`): `imbalanceSymmetryGroup` is not
isomorphic to $\mathrm{PSL}(2, \mathbb{Z})$, as `Nat.card imbalanceSymmetryGroup = 8` whereas
$\mathrm{PSL}(2, \mathbb{Z})$ is infinite. -/
theorem isEmpty_imbalanceSymmetryGroup_mulEquiv_PSL2Z :
    IsEmpty (imbalanceSymmetryGroup ≃* PSL(2, ℤ)) := by
  refine ⟨fun e ↦ ?_⟩
  have hfin_G : Finite imbalanceSymmetryGroup :=
    Nat.finite_of_card_ne_zero (by rw [card_imbalanceSymmetryGroup]; omega)
  have hfin_PSL : Finite PSL(2, ℤ) := Finite.of_equiv _ e.toEquiv
  have hinf_PSL : Infinite PSL(2, ℤ) :=
    Infinite.of_injective _ Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective
  exact not_finite_iff_infinite.mpr hinf_PSL hfin_PSL

/-- Every orbit of `imbalanceSymmetryGroup` on $\mathbb{P}^1(\mathbb{Q})$ has size dividing
$8$. -/
theorem card_orbit_imbalanceSymmetryGroup_dvd (x : OnePoint ℚ) :
    Nat.card (MulAction.orbit imbalanceSymmetryGroup x) ∣ 8 := by
  refine ⟨Nat.card (MulAction.stabilizer imbalanceSymmetryGroup x), ?_⟩
  rw [← card_imbalanceSymmetryGroup,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer imbalanceSymmetryGroup x),
    ← Subgroup.index_eq_card, mul_comm, Subgroup.card_mul_index]

/-- Every orbit of `imbalanceSymmetryGroup` on $\mathbb{P}^1(\mathbb{Q})$ has at most $8$
elements (`main__8_.tex:272`). -/
theorem card_orbit_imbalanceSymmetryGroup_le (x : OnePoint ℚ) :
    Nat.card (MulAction.orbit imbalanceSymmetryGroup x) ≤ 8 :=
  Nat.le_of_dvd (by omega) (card_orbit_imbalanceSymmetryGroup_dvd x)

/-- Sharp orbit-size witness (`main__8_.tex:272`): the orbit of $2 \in \mathbb{Q} \subset
\mathbb{P}^1(\mathbb{Q})$ under `imbalanceSymmetryGroup` consists of the $8$ distinct points
$2, -2, 1/2, -1/2, -3, 3, -1/3, 1/3$ and hence has cardinality $8$. -/
theorem card_orbit_imbalanceSymmetryGroup_two :
    Nat.card (MulAction.orbit imbalanceSymmetryGroup ((2 : ℚ) : OnePoint ℚ)) = 8 := by
  let x₀ : OnePoint ℚ := ((2 : ℚ) : OnePoint ℚ)
  let gNeg : imbalanceSymmetryGroup := ⟨symmNegPGL, Subgroup.subset_closure (by simp)⟩
  let gInv : imbalanceSymmetryGroup := ⟨symmInvPGL, Subgroup.subset_closure (by simp)⟩
  let gCay : imbalanceSymmetryGroup := ⟨symmCayleyPGL, Subgroup.subset_closure (by simp)⟩
  let g : Fin 8 → imbalanceSymmetryGroup
    | 0 => 1
    | 1 => gNeg
    | 2 => gInv
    | 3 => gNeg * gInv
    | 4 => gCay
    | 5 => gNeg * gCay
    | 6 => gInv * gCay
    | 7 => gNeg * (gInv * gCay)
  let val : Fin 8 → ℚ
    | 0 => 2
    | 1 => -2
    | 2 => 1 / 2
    | 3 => -1 / 2
    | 4 => -3
    | 5 => 3
    | 6 => -1 / 3
    | 7 => 1 / 3
  have hneg3 : ((1 + (2 : ℚ)) / (1 - 2) : ℚ) = -3 := by norm_num
  have hg_smul : ∀ i : Fin 8, g i • x₀ = ((val i : ℚ) : OnePoint ℚ) := by
    intro i; fin_cases i
    · simp [g, val, x₀]
    · change symmNegPGL • ((2 : ℚ) : OnePoint ℚ) = ((-2 : ℚ) : OnePoint ℚ)
      rw [symmNegPGL_smul_coe]
    · change symmInvPGL • ((2 : ℚ) : OnePoint ℚ) = ((1 / 2 : ℚ) : OnePoint ℚ)
      rw [symmInvPGL_smul_coe (by norm_num)]; norm_num
    · change (symmNegPGL * symmInvPGL) • ((2 : ℚ) : OnePoint ℚ) = ((-1 / 2 : ℚ) : OnePoint ℚ)
      rw [mul_smul, symmInvPGL_smul_coe (by norm_num), symmNegPGL_smul_coe]; norm_num
    · change symmCayleyPGL • ((2 : ℚ) : OnePoint ℚ) = ((-3 : ℚ) : OnePoint ℚ)
      rw [symmCayleyPGL_smul_coe (by norm_num)]; norm_num
    · change (symmNegPGL * symmCayleyPGL) • ((2 : ℚ) : OnePoint ℚ) = ((3 : ℚ) : OnePoint ℚ)
      rw [mul_smul, symmCayleyPGL_smul_coe (by norm_num), hneg3, symmNegPGL_smul_coe]; norm_num
    · change (symmInvPGL * symmCayleyPGL) • ((2 : ℚ) : OnePoint ℚ) = ((-1 / 3 : ℚ) : OnePoint ℚ)
      rw [mul_smul, symmCayleyPGL_smul_coe (by norm_num), hneg3,
        symmInvPGL_smul_coe (by norm_num)]; norm_num
    · change (symmNegPGL * (symmInvPGL * symmCayleyPGL)) • ((2 : ℚ) : OnePoint ℚ) =
          ((1 / 3 : ℚ) : OnePoint ℚ)
      rw [mul_smul, mul_smul, symmCayleyPGL_smul_coe (by norm_num), hneg3,
        symmInvPGL_smul_coe (by norm_num), show ((-3 : ℚ)⁻¹ : ℚ) = -1 / 3 by norm_num,
        symmNegPGL_smul_coe]; norm_num
  have hval_inj : ∀ i j : Fin 8, val i = val j → i = j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [val] at hij <;> first | rfl | norm_num at hij
  let f : Fin 8 → MulAction.orbit imbalanceSymmetryGroup x₀ :=
    fun i ↦ ⟨g i • x₀, ⟨g i, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : g i • x₀ = g j • x₀ := congrArg Subtype.val hij
    rw [hg_smul i, hg_smul j] at h1
    exact hval_inj i j (OnePoint.coe_eq_coe.mp h1)
  have hfin_G : Finite imbalanceSymmetryGroup :=
    Nat.finite_of_card_ne_zero (by rw [card_imbalanceSymmetryGroup]; omega)
  have hfin_orbit : Finite (MulAction.orbit imbalanceSymmetryGroup x₀) :=
    Finite.of_surjective
      (fun h : imbalanceSymmetryGroup ↦
        (⟨h • x₀, ⟨h, rfl⟩⟩ : MulAction.orbit imbalanceSymmetryGroup x₀))
      (fun ⟨_, h, rfl⟩ ↦ ⟨h, rfl⟩)
  have hge : 8 ≤ Nat.card (MulAction.orbit imbalanceSymmetryGroup x₀) := by
    simpa using Nat.card_le_card_of_injective f hf_inj
  exact Nat.le_antisymm (card_orbit_imbalanceSymmetryGroup_le x₀) hge

/-- Subgroup of `Equiv.Perm (OnePoint ℚ)` generated by the Möbius transformations $x \mapsto -x$,
$x \mapsto 1/x$, and $x \mapsto (1 + x)/(1 - x)$ on $\mathbb{P}^1(\mathbb{Q})$. -/
def imbalancePermGroup : Subgroup (Equiv.Perm (OnePoint ℚ)) :=
  Subgroup.closure
    {MulAction.toPerm symmNegPGL, MulAction.toPerm symmInvPGL, MulAction.toPerm symmCayleyPGL}

theorem imbalancePermGroup_def :
    imbalancePermGroup =
      Subgroup.closure
        {MulAction.toPerm symmNegPGL, MulAction.toPerm symmInvPGL,
          MulAction.toPerm symmCayleyPGL} := by
  unfold imbalancePermGroup; rfl

private theorem map_imbalanceSymmetryGroup_toPermHom :
    imbalanceSymmetryGroup.map (MulAction.toPermHom PGL(2, ℚ) (OnePoint ℚ)) =
      imbalancePermGroup := by
  rw [imbalanceSymmetryGroup_def, imbalancePermGroup_def, MonoidHom.map_closure]
  simp [Set.image_insert_eq, Set.image_singleton]

/-- Faithful Möbius-transformation permutation subgroup on $\mathbb{P}^1(\mathbb{Q})$ generated by
$x \mapsto -x$, $x \mapsto 1/x$, and $x \mapsto (1 + x)/(1 - x)$ is isomorphic to the dihedral
group $D_4$ of order $8$. -/
noncomputable def imbalancePermGroupEquivDihedral :
    imbalancePermGroup ≃* DihedralGroup 4 :=
  (MulEquiv.subgroupCongr map_imbalanceSymmetryGroup_toPermHom).symm.trans
    ((Subgroup.equivMapOfInjective imbalanceSymmetryGroup
      (MulAction.toPermHom PGL(2, ℚ) (OnePoint ℚ))
      MulAction.toPerm_injective).symm.trans imbalanceSymmetryGroupEquivDihedral)

/-- `imbalancePermGroup` has cardinality $8$. -/
theorem card_imbalancePermGroup : Nat.card imbalancePermGroup = 8 := by
  rw [Nat.card_congr imbalancePermGroupEquivDihedral.toEquiv, DihedralGroup.nat_card]

/-- `imbalancePermGroup` is not isomorphic to $\mathrm{PSL}(2, \mathbb{Z})$, as
`Nat.card imbalancePermGroup = 8` whereas $\mathrm{PSL}(2, \mathbb{Z})$ is infinite. -/
theorem isEmpty_imbalancePermGroup_mulEquiv_PSL2Z :
    IsEmpty (imbalancePermGroup ≃* PSL(2, ℤ)) := by
  refine ⟨fun e ↦ ?_⟩
  have hfin_G : Finite imbalancePermGroup :=
    Nat.finite_of_card_ne_zero (by rw [card_imbalancePermGroup]; omega)
  have hfin_PSL : Finite PSL(2, ℤ) := Finite.of_equiv _ e.toEquiv
  have hinf_PSL : Infinite PSL(2, ℤ) :=
    Infinite.of_injective _ Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective
  exact not_finite_iff_infinite.mpr hinf_PSL hfin_PSL

end Papers.arxiv_2510_22635
