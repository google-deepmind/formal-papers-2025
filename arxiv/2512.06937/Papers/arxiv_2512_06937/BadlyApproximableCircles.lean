module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Dani and Ojas Sahasrabudhe,
   "Continued fraction expansions of complex numbers, Lagrange's theorem, and badly approximable
   numbers", arXiv:2512.06937 (v1, Lagrange.tex), https://arxiv.org/abs/2512.06937v1.
   Original paper copyright (c) 2025 S. G. Dani and Ojas Sahasrabudhe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Papers.arxiv_2512_06937.EuclideanSubringNorms
public import Papers.arxiv_2512_06937.SigmaForms
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Circles of Badly Approximable Complex Numbers and Total Disconnectedness

This module formalizes badly approximable and well-approximable complex numbers with respect to a
discrete Euclidean subring $\Gamma \le \mathbb{C}$, Euclidean circles $C(\zeta, r)$ in
$\mathbb{C}$, rationality of squared radii and density of $K$-rational points on degenerate affine
lines for Hermitian quadratic polynomials over $\Gamma$, the norm-representation criterion
characterizing when every point of a rational-radius circle $C(\zeta, r)$ centered in the quotient
subfield $K$ is badly approximable, explicit congruence families of badly approximable circles
modulo $1848$, separation of distinct complex numbers by badly approximable circles, and the total
disconnectedness of the set of well-approximable complex numbers.

## Main declarations

* `Papers.arxiv_2512_06937.IsBadlyApproximable`: Diophantine badly approximable predicate
  asserting the existence of $\delta > 0$ such that $\delta / \|q^2\| \le \|z - p / q\|$ for all
  $p, q \in \Gamma$ with $q \ne 0$, together with
  `Papers.arxiv_2512_06937.IsBadlyApproximable.not_mem_quotientSubfield` and translation
  invariance `Papers.arxiv_2512_06937.isBadlyApproximable_add_iff_of_mem_quotientSubfield`.
* `Papers.arxiv_2512_06937.IsWellApproximable`: complementary predicate `¬IsBadlyApproximable Γ z`
  and `Papers.arxiv_2512_06937.mem_quotientSubfield_imp_isWellApproximable`.
* `Papers.arxiv_2512_06937.complexCircle`: the circle $C(\zeta, r) = \{z \in \mathbb{C} \mid \|z -
  \zeta\|^2 = r^2\}$, `Papers.arxiv_2512_06937.exists_hermitianQuadPoly_complexCircle` realizing
  rational-radius circles centered in $K$ as zero loci of Hermitian quadratic polynomials over
  $\Gamma$, `Papers.arxiv_2512_06937.exists_rat_hermitianQuadPoly_radius_sq` proving rationality
  of $(\|b\|^2 - \mathrm{Re}(a)\mathrm{Re}(c)) / \mathrm{Re}(a)^2$, and
  `Papers.arxiv_2512_06937.dense_quotientSubfield_inter_hermitianQuadPoly_zero_left` proving
  density of $K$-rational points on the affine line locus when $a = 0$ and $b \ne 0$.
* `Papers.arxiv_2512_06937.forall_mem_complexCircle_isBadlyApproximable_iff_disjoint`: Liouville
  dichotomy showing that for $\zeta \in K$, $r > 0$, and $r^2 \in \mathbb{Q}$, every point of
  $C(\zeta, r)$ is badly approximable if and only if $C(\zeta, r) \cap K = \emptyset$.
* `Papers.arxiv_2512_06937.exists_not_isBadlyApproximable_mem_complexCircle_iff` and
  `Papers.arxiv_2512_06937.forall_mem_complexCircle_isBadlyApproximable_iff`: norm-representation
  criterion characterizing badly approximable circles via coprime rational representations
  $r^2 = m / n$.
* `Papers.arxiv_2512_06937.isBadlyApproximable_of_norm_sq_eq_of_mod_1848`,
  `Papers.arxiv_2512_06937.isBadlyApproximable_of_norm_sq_eq_inv_of_mod_1848`,
  `Papers.arxiv_2512_06937.forall_mem_complexCircle_sqrt_three_gaussianInt`, and
  `Papers.arxiv_2512_06937.forall_mem_complexCircle_sqrt_1847`: explicit families and concrete
  witnesses of circles consisting entirely of badly approximable complex numbers.
* `Papers.arxiv_2512_06937.exists_separating_badlyApproximable_complexCircle`: separation of any
  two distinct complex numbers into distinct connected components of $\mathbb{C} \setminus C(\zeta,
  r)$
  by a badly approximable circle $C(\zeta, r)$ with $\zeta \in K$ and $r > 0$.
* `Papers.arxiv_2512_06937.isTotallyDisconnected_setOf_isWellApproximable`: total disconnectedness
  of the set of well-approximable complex numbers with respect to $\Gamma$.

## Source correspondence

Coverage of Remark 3.8 (lines 468–470) and Section 3.4
(`Circles of badly approximable numbers`, lines 500–544) of
`Lagrange.tex` (`arXiv:2512.06937v1`):
* Remark 3.8 (lines 468–470):
  `Papers.arxiv_2512_06937.exists_rat_hermitianQuadPoly_radius_sq`,
  `Papers.arxiv_2512_06937.dense_quotientSubfield_inter_hermitianQuadPoly_zero_left`.
* Badly approximable numbers, $z \in \mathbb{C} \setminus K$, circles $C(\zeta, r)$, and
  realization via Hermitian quadratic polynomials over $\Gamma$ (lines 501–504):
  `Papers.arxiv_2512_06937.IsBadlyApproximable`,
  `Papers.arxiv_2512_06937.IsBadlyApproximable.not_mem_quotientSubfield`,
  `Papers.arxiv_2512_06937.complexCircle`,
  `Papers.arxiv_2512_06937.exists_hermitianQuadPoly_complexCircle`.
* Corollary 3.11 (lines 506–520):
  `Papers.arxiv_2512_06937.forall_mem_complexCircle_isBadlyApproximable_iff_disjoint`,
  `Papers.arxiv_2512_06937.exists_not_isBadlyApproximable_mem_complexCircle_iff`,
  `Papers.arxiv_2512_06937.forall_mem_complexCircle_isBadlyApproximable_iff`.
* Remark 3.12 (lines 523–527):
  `Papers.arxiv_2512_06937.isBadlyApproximable_of_norm_sq_eq_of_mod_1848`,
  `Papers.arxiv_2512_06937.isBadlyApproximable_of_norm_sq_eq_inv_of_mod_1848`,
  `Papers.arxiv_2512_06937.forall_mem_complexCircle_sqrt_1847`.
* Remark 3.13 (lines 529–533):
  `Papers.arxiv_2512_06937.exists_separating_badlyApproximable_complexCircle`.
* Well-approximable numbers and Corollary 3.14 (lines 535–543):
  `Papers.arxiv_2512_06937.IsWellApproximable`,
  `Papers.arxiv_2512_06937.isTotallyDisconnected_setOf_isWellApproximable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06937

open Complex Matrix

/-! ### 1. Badly approximable and well-approximable numbers, and circles in $\mathbb{C}$ -/

/-- A complex number $z \in \mathbb{C}$ is badly approximable with respect to a subring
$\Gamma \le \mathbb{C}$ if there exists $\delta > 0$ such that
$\delta / \|q^2\| \le \|z - p / q\|$ for all $p, q \in \Gamma$ with $q \ne 0$. -/
def IsBadlyApproximable (Γ : Subring ℂ) (z : ℂ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ p q : Γ, q ≠ 0 → δ / ‖(q : ℂ) ^ 2‖ ≤ ‖z - (p : ℂ) / (q : ℂ)‖

/-- Definitional equation for `IsBadlyApproximable`. -/
theorem isBadlyApproximable_def (Γ : Subring ℂ) (z : ℂ) :
    IsBadlyApproximable Γ z =
      (∃ δ > (0 : ℝ), ∀ p q : Γ, q ≠ 0 → δ / ‖(q : ℂ) ^ 2‖ ≤ ‖z - (p : ℂ) / (q : ℂ)‖) := by
  rfl

/-- Logical characterization of `IsBadlyApproximable`. -/
@[grind =]
theorem isBadlyApproximable_iff {Γ : Subring ℂ} {z : ℂ} :
    IsBadlyApproximable Γ z ↔
      ∃ δ > (0 : ℝ), ∀ p q : Γ, q ≠ 0 → δ / ‖(q : ℂ) ^ 2‖ ≤ ‖z - (p : ℂ) / (q : ℂ)‖ := by
  rfl

/-- Characterization of `IsBadlyApproximable` written in terms of $\|q\|^2$. -/
theorem isBadlyApproximable_iff_norm_sq {Γ : Subring ℂ} {z : ℂ} :
    IsBadlyApproximable Γ z ↔
      ∃ δ > (0 : ℝ), ∀ p q : Γ, q ≠ 0 → δ / ‖(q : ℂ)‖ ^ 2 ≤ ‖z - (p : ℂ) / (q : ℂ)‖ := by
  simp_rw [isBadlyApproximable_iff, norm_pow]

/-- Every complex number that is badly approximable with respect to $\Gamma$ lies outside the
quotient subfield $K$ of $\Gamma$. -/
theorem IsBadlyApproximable.not_mem_quotientSubfield {Γ : Subring ℂ} {z : ℂ}
    (h : IsBadlyApproximable Γ z) :
    z ∉ quotientSubfield Γ := by
  intro hz
  obtain ⟨p, q, hq, rfl⟩ := mem_quotientSubfield_iff.mp hz
  obtain ⟨δ, hδ, hbound⟩ := isBadlyApproximable_iff_norm_sq.mp h
  have hle := hbound p q hq
  rw [sub_self, norm_zero] at hle
  have hq_pos : 0 < ‖(q : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hq))
  linarith [div_pos hδ hq_pos]

/-- No element of the quotient subfield $K$ of $\Gamma$ is badly approximable with respect to
$\Gamma$. -/
theorem not_isBadlyApproximable_of_mem_quotientSubfield {Γ : Subring ℂ} {z : ℂ}
    (hz : z ∈ quotientSubfield Γ) :
    ¬IsBadlyApproximable Γ z :=
  fun h ↦ h.not_mem_quotientSubfield hz

private lemma isBadlyApproximable_add_of_mem_quotientSubfield {Γ : Subring ℂ} {z ζ : ℂ}
    (hz : IsBadlyApproximable Γ z) (hζ : ζ ∈ quotientSubfield Γ) :
    IsBadlyApproximable Γ (z + ζ) := by
  obtain ⟨a, b, hb, rfl⟩ := mem_quotientSubfield_iff.mp hζ
  obtain ⟨δ, hδ, hbound⟩ := isBadlyApproximable_iff_norm_sq.mp hz
  have hb_ne : (b : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hb
  have hb_sq_pos : 0 < ‖(b : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb_ne)
  refine isBadlyApproximable_iff_norm_sq.mpr ⟨δ / ‖(b : ℂ)‖ ^ 2, div_pos hδ hb_sq_pos, ?_⟩
  intro p q hq
  have hq_ne : (q : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hq
  have hstep := hbound (p * b - a * q) (q * b) (mul_ne_zero hq hb)
  have hcoe_q : ‖((q * b : Γ) : ℂ)‖ ^ 2 = ‖(b : ℂ)‖ ^ 2 * ‖(q : ℂ)‖ ^ 2 := by
    rw [Subring.coe_mul, norm_mul]
    ring
  have hdiff : z - (((p * b - a * q : Γ) : ℂ) / ((q * b : Γ) : ℂ)) =
      z + (a : ℂ) / (b : ℂ) - (p : ℂ) / (q : ℂ) := by
    push_cast
    field_simp [hb_ne, hq_ne]
    ring
  rw [hcoe_q, ← div_div, hdiff] at hstep
  exact hstep

/-- Translating $z \in \mathbb{C}$ by an element $\zeta$ of the quotient subfield $K$ preserves
`IsBadlyApproximable`. -/
theorem isBadlyApproximable_add_iff_of_mem_quotientSubfield {Γ : Subring ℂ} {z ζ : ℂ}
    (hζ : ζ ∈ quotientSubfield Γ) :
    IsBadlyApproximable Γ (z + ζ) ↔ IsBadlyApproximable Γ z := by
  refine ⟨fun h ↦ ?_, fun h ↦ isBadlyApproximable_add_of_mem_quotientSubfield h hζ⟩
  simpa using isBadlyApproximable_add_of_mem_quotientSubfield h ((quotientSubfield Γ).neg_mem hζ)

/-- A complex number $z \in \mathbb{C}$ is well-approximable with respect to a subring
$\Gamma \le \mathbb{C}$ if it is not badly approximable with respect to $\Gamma$. -/
def IsWellApproximable (Γ : Subring ℂ) (z : ℂ) : Prop :=
  ¬IsBadlyApproximable Γ z

/-- Definitional equation for `IsWellApproximable`. -/
theorem isWellApproximable_def (Γ : Subring ℂ) (z : ℂ) :
    IsWellApproximable Γ z = ¬IsBadlyApproximable Γ z := by
  rfl

/-- Logical characterization of `IsWellApproximable`. -/
@[grind =]
theorem isWellApproximable_iff {Γ : Subring ℂ} {z : ℂ} :
    IsWellApproximable Γ z ↔ ¬IsBadlyApproximable Γ z := by
  rfl

/-- Every element of the quotient subfield $K$ of $\Gamma$ is well-approximable with respect to
$\Gamma$. -/
theorem mem_quotientSubfield_imp_isWellApproximable {Γ : Subring ℂ} {z : ℂ}
    (hz : z ∈ quotientSubfield Γ) :
    IsWellApproximable Γ z :=
  not_isBadlyApproximable_of_mem_quotientSubfield hz

/-- The circle $C(\zeta, r) = \{z \in \mathbb{C} \mid \|z - \zeta\|^2 = r^2\}$ in $\mathbb{C}$
with center $\zeta$ and radius parameter $r$. -/
def complexCircle (ζ : ℂ) (r : ℝ) : Set ℂ :=
  {z : ℂ | ‖z - ζ‖ ^ 2 = r ^ 2}

/-- Definitional equation for `complexCircle`. -/
theorem complexCircle_def (ζ : ℂ) (r : ℝ) :
    complexCircle ζ r = {z : ℂ | ‖z - ζ‖ ^ 2 = r ^ 2} := by
  rfl

/-- Membership characterization for `complexCircle`. -/
@[simp, grind =]
theorem mem_complexCircle_iff {ζ z : ℂ} {r : ℝ} :
    z ∈ complexCircle ζ r ↔ ‖z - ζ‖ ^ 2 = r ^ 2 := by
  rfl

/-- For $0 \le r$, a point $z \in \mathbb{C}$ lies on `complexCircle ζ r` if and only if
$\|z - \zeta\| = r$. -/
theorem mem_complexCircle_iff_norm_eq {ζ z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ complexCircle ζ r ↔ ‖z - ζ‖ = r := by
  rw [mem_complexCircle_iff, sq_eq_sq₀ (norm_nonneg _) hr]

/-- For every $\zeta \in \mathbb{C}$ and $0 \le r$, the circle `complexCircle ζ r` is nonempty. -/
theorem complexCircle_nonempty {ζ : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    (complexCircle ζ r).Nonempty :=
  ⟨ζ + (r : ℂ), by simp [mem_complexCircle_iff_norm_eq hr, abs_of_nonneg hr]⟩

private lemma exists_pos_nat_div_of_pos_sq_eq_rat {r : ℝ} (hr : 0 < r) {q : ℚ}
    (hr2 : r ^ 2 = (q : ℝ)) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ r ^ 2 = (u : ℝ) / (v : ℝ) := by
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := hr2 ▸ sq_pos_of_pos hr
  have hq_pos : 0 < q := Rat.cast_pos.mp hq_real_pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let u : ℕ := q.num.natAbs
  have hu_pos : 0 < u := Int.natAbs_pos.mpr hnum_pos.ne'
  have hu_int : (u : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hu_cast : (u : ℝ) = (q.num : ℝ) := by exact_mod_cast hu_int
  refine ⟨u, q.den, hu_pos, q.den_pos, q.reduced, ?_⟩
  rw [hr2, Rat.cast_def, hu_cast]

/-- Every circle $C(\zeta, r)$ with center $\zeta \in K$, radius $r > 0$, and $r^2 \in \mathbb{Q}$
is the zero set of a Hermitian quadratic polynomial $a z \bar{z} + b \bar{z} + \bar{b} z + c$ with
coefficients $a, b, c \in \Gamma$, $\mathrm{Im}(a) = \mathrm{Im}(c) = 0$, and $a \ne 0$. -/
theorem exists_hermitianQuadPoly_complexCircle {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {ζ : ℂ} (hζ : ζ ∈ quotientSubfield Γ) {r : ℝ} (hr : 0 < r)
    (hr2 : ∃ q : ℚ, r ^ 2 = (q : ℝ)) :
    ∃ a b c : Γ, (a : ℂ).im = 0 ∧ (c : ℂ).im = 0 ∧ a ≠ 0 ∧
      complexCircle ζ r = {z : ℂ | hermitianQuadPoly (a : ℂ) (b : ℂ) (c : ℂ) z = 0} := by
  obtain ⟨α, β, hβ, rfl⟩ := mem_quotientSubfield_iff.mp hζ
  obtain ⟨q, hq⟩ := hr2
  obtain ⟨u, v, -, hv, -, huv⟩ := exists_pos_nat_div_of_pos_sq_eq_rat hr hq
  have hβ_ne : (β : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hβ
  have hconj_β_ne : starRingEnd ℂ (β : ℂ) ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hβ_ne
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hv_c_ne : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  let a_val : ℂ := (v : ℂ) * ((β : ℂ) * starRingEnd ℂ (β : ℂ))
  let b_val : ℂ := -((v : ℂ) * (α : ℂ) * starRingEnd ℂ (β : ℂ))
  let c_val : ℂ :=
    (v : ℂ) * ((α : ℂ) * starRingEnd ℂ (α : ℂ)) - (u : ℂ) * ((β : ℂ) * starRingEnd ℂ (β : ℂ))
  have ha_mem : a_val ∈ Γ :=
    Γ.mul_mem (natCast_mem Γ v) (Γ.mul_mem β.2 (star_mem Γ β.2))
  have hb_mem : b_val ∈ Γ :=
    Γ.neg_mem (Γ.mul_mem (Γ.mul_mem (natCast_mem Γ v) α.2) (star_mem Γ β.2))
  have hc_mem : c_val ∈ Γ :=
    Γ.sub_mem (Γ.mul_mem (natCast_mem Γ v) (Γ.mul_mem α.2 (star_mem Γ α.2)))
      (Γ.mul_mem (natCast_mem Γ u) (Γ.mul_mem β.2 (star_mem Γ β.2)))
  have ha_real : a_val = ((v : ℝ) * ‖(β : ℂ)‖ ^ 2 : ℝ) := by
    dsimp only [a_val]
    rw [mul_conj, normSq_eq_norm_sq]
    push_cast
    rfl
  have hc_real : c_val = ((v : ℝ) * ‖(α : ℂ)‖ ^ 2 - (u : ℝ) * ‖(β : ℂ)‖ ^ 2 : ℝ) := by
    dsimp only [c_val]
    rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq]
    push_cast
    rfl
  have ha_im : a_val.im = 0 := by rw [ha_real, ofReal_im]
  have hc_im : c_val.im = 0 := by rw [hc_real, ofReal_im]
  have ha_ne : a_val ≠ 0 := mul_ne_zero hv_c_ne (mul_ne_zero hβ_ne hconj_β_ne)
  refine ⟨⟨a_val, ha_mem⟩, ⟨b_val, hb_mem⟩, ⟨c_val, hc_mem⟩, ha_im, hc_im,
    Subtype.coe_ne_coe.mp ha_ne, ?_⟩
  have hba : b_val / a_val = -((α : ℂ) / (β : ℂ)) := by
    dsimp only [a_val, b_val]
    field_simp [hv_c_ne, hβ_ne, hconj_β_ne]
  have hβ_sq_ne : ‖(β : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ_ne)
  have hrad : (‖b_val‖ ^ 2 - a_val.re * c_val.re) / a_val.re ^ 2 = r ^ 2 := by
    have hb_sq : ‖b_val‖ ^ 2 = (v : ℝ) ^ 2 * ‖(α : ℂ)‖ ^ 2 * ‖(β : ℂ)‖ ^ 2 := by
      dsimp only [b_val]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_natCast, norm_conj]
      ring
    have hare : a_val.re = (v : ℝ) * ‖(β : ℂ)‖ ^ 2 := by rw [ha_real, ofReal_re]
    have hcre : c_val.re = (v : ℝ) * ‖(α : ℂ)‖ ^ 2 - (u : ℝ) * ‖(β : ℂ)‖ ^ 2 := by
      rw [hc_real, ofReal_re]
    rw [hb_sq, hare, hcre, huv]
    field_simp [hv_ne, hβ_sq_ne]
    ring
  ext z
  rw [mem_complexCircle_iff, Set.mem_ofPred_eq,
    hermitianQuadPoly_eq_zero_iff_of_ne_zero ha_im hc_im ha_ne, hba, ← sub_eq_add_neg, hrad]

/-- For any discrete Euclidean subring $\Gamma \le \mathbb{C}$ and coefficients $a, b, c \in \Gamma$
with $\mathrm{Im}(a) = \mathrm{Im}(c) = 0$, the squared radius
$(\|b\|^2 - \mathrm{Re}(a)\mathrm{Re}(c)) / \mathrm{Re}(a)^2$ is rational. -/
theorem exists_rat_hermitianQuadPoly_radius_sq {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {a b c : Γ} (ha_im : (a : ℂ).im = 0) (hc_im : (c : ℂ).im = 0) :
    ∃ q : ℚ, (‖(b : ℂ)‖ ^ 2 - (a : ℂ).re * (c : ℂ).re) / (a : ℂ).re ^ 2 = (q : ℝ) := by
  have ha_eq : (((a : ℂ).re : ℝ) : ℂ) = (a : ℂ) := Complex.ext rfl ha_im.symm
  have hc_eq : (((c : ℂ).re : ℝ) : ℂ) = (c : ℂ) := Complex.ext rfl hc_im.symm
  obtain ⟨ma, hma⟩ := (ofReal_mem_iff_exists_int Γ (a : ℂ).re).mp (ha_eq ▸ a.2)
  obtain ⟨mc, hmc⟩ := (ofReal_mem_iff_exists_int Γ (c : ℂ).re).mp (hc_eq ▸ c.2)
  obtain ⟨nb, hnb⟩ := exists_nat_normSq Γ b
  have hb_sq : ‖(b : ℂ)‖ ^ 2 = (nb : ℝ) := by rw [← normSq_eq_norm_sq, hnb]
  exact ⟨((nb : ℚ) - (ma : ℚ) * (mc : ℚ)) / (ma : ℚ) ^ 2,
    by rw [hb_sq, hma, hmc]; push_cast; rfl⟩

/-- For any discrete Euclidean subring $\Gamma \le \mathbb{C}$ and $b, c \in \Gamma$ with $b \ne 0$
and $\mathrm{Im}(c) = 0$, the $K$-rational points on the affine line
$\{z \in \mathbb{C} \mid b \bar{z} + \bar{b} z + c = 0\}$ are dense in that line. -/
theorem dense_quotientSubfield_inter_hermitianQuadPoly_zero_left {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {b c : Γ} (hb : b ≠ 0) (hc_im : (c : ℂ).im = 0) :
    {z : ℂ | hermitianQuadPoly 0 (b : ℂ) (c : ℂ) z = 0} ⊆
      closure ({z : ℂ | hermitianQuadPoly 0 (b : ℂ) (c : ℂ) z = 0} ∩
        (quotientSubfield Γ : Set ℂ)) := by
  have hb_ne : (b : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hb
  have hconj_b_ne : starRingEnd ℂ (b : ℂ) ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hb_ne
  obtain ⟨ω, hω_mem, hω_im⟩ : ∃ ω : ℂ, ω ∈ Γ ∧ ω.im ≠ 0 := by
    by_contra! h
    have hle : Submodule.span ℝ (Γ : Set ℂ) ≤ LinearMap.ker imLm :=
      Submodule.span_le.mpr fun z hz ↦ h z hz
    have hI : Complex.I ∈ Submodule.span ℝ (Γ : Set ℂ) := by
      simp [IsDiscreteEuclideanSubring.span_eq_top]
    have hI0 : Complex.I.im = 0 := hle hI
    simp at hI0
  let y : ℝ := 2 * ω.im
  have hy_ne : y ≠ 0 := mul_ne_zero two_ne_zero hω_im
  have hyI_K : (y : ℂ) * Complex.I ∈ quotientSubfield Γ := by
    have hyI_eq : ω - starRingEnd ℂ ω = (y : ℂ) * Complex.I :=
      Complex.ext (by simp) (by simp [y]; ring)
    rw [← hyI_eq]
    exact subring_le_quotientSubfield Γ (Γ.sub_mem hω_mem (star_mem Γ hω_mem))
  let z₀ : ℂ := (-(((c : ℂ).re / (2 * ‖(b : ℂ)‖ ^ 2) : ℝ) : ℂ)) * (b : ℂ)
  have hz₀_K : z₀ ∈ quotientSubfield Γ := by
    have hc_eq : (((c : ℂ).re : ℝ) : ℂ) = (c : ℂ) := Complex.ext rfl hc_im.symm
    have hb_mul : (b : ℂ) * starRingEnd ℂ (b : ℂ) = ((‖(b : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
    have hb2_ne : ((‖(b : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := hb_mul ▸ mul_ne_zero hb_ne hconj_b_ne
    have hz₀_eq : z₀ = -(((c : ℂ) * (b : ℂ)) / (2 * ((b : ℂ) * starRingEnd ℂ (b : ℂ)))) := by
      dsimp only [z₀]; rw [hb_mul]; push_cast; rw [hc_eq]; field_simp [hb2_ne]
    rw [hz₀_eq]
    exact (quotientSubfield Γ).neg_mem ((quotientSubfield Γ).div_mem
      ((quotientSubfield Γ).mul_mem (coe_mem_quotientSubfield Γ c) (coe_mem_quotientSubfield Γ b))
      ((quotientSubfield Γ).mul_mem (by simp)
        ((quotientSubfield Γ).mul_mem (coe_mem_quotientSubfield Γ b)
          (subring_le_quotientSubfield Γ (star_mem Γ b.2)))))
  intro z hz
  have hz_range : z ∈ Set.range (fun t : ℝ ↦ z₀ + (t : ℂ) * (Complex.I * (b : ℂ))) := by
    simpa only [z₀, setOf_hermitianQuadPoly_zero_left_eq_affineLine hb_ne hc_im] using hz
  obtain ⟨t, rfl⟩ := hz_range
  rw [Metric.mem_closure_iff]
  intro ε hε
  let C : ℝ := |y| * ‖(b : ℂ)‖
  have hC_pos : 0 < C := mul_pos (abs_pos.mpr hy_ne) (norm_pos_iff.mpr hb_ne)
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (t / y) (ε / C) (div_pos hε hC_pos)
  let z' : ℂ := z₀ + (((q : ℝ) * y : ℝ) : ℂ) * (Complex.I * (b : ℂ))
  refine ⟨z', ⟨?_, ?_⟩, ?_⟩
  · rw [setOf_hermitianQuadPoly_zero_left_eq_affineLine hb_ne hc_im]; exact ⟨(q : ℝ) * y, rfl⟩
  · rw [show z' = z₀ + (q : ℂ) * (((y : ℂ) * Complex.I) * (b : ℂ)) by
      dsimp only [z']; push_cast; ring]
    exact (quotientSubfield Γ).add_mem hz₀_K
      ((quotientSubfield Γ).mul_mem (by simp)
        ((quotientSubfield Γ).mul_mem hyI_K (coe_mem_quotientSubfield Γ b)))
  · have hdiff : z₀ + (t : ℂ) * (Complex.I * (b : ℂ)) - z' =
        (((t - (q : ℝ) * y : ℝ)) : ℂ) * (Complex.I * (b : ℂ)) := by
      dsimp only [z']; push_cast; ring
    rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_I, one_mul]
    have habs_eq : |t - (q : ℝ) * y| = |y| * dist (t / y) (q : ℝ) := by
      rw [Real.dist_eq, ← abs_mul, mul_sub, mul_div_cancel₀ t hy_ne, mul_comm y]
    rw [habs_eq, mul_assoc]
    calc |y| * (dist (t / y) (q : ℝ) * ‖(b : ℂ)‖) = dist (t / y) (q : ℝ) * C := by
          dsimp only [C]; ring
      _ < (ε / C) * C := mul_lt_mul_of_pos_right hq hC_pos
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-! ### 2. Hermitian Liouville dichotomy and norm-ratio characterization of circles -/

private lemma disjoint_complexCircle_zero_iff {Γ : Subring ℂ} {ζ : ℂ}
    (hζ : ζ ∈ quotientSubfield Γ) (r : ℝ) :
    Disjoint (complexCircle ζ r) (quotientSubfield Γ : Set ℂ) ↔
      Disjoint (complexCircle 0 r) (quotientSubfield Γ : Set ℂ) := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h w hw hK
    have hw' : w + ζ ∈ complexCircle ζ r := by simpa [mem_complexCircle_iff] using hw
    exact h hw' ((quotientSubfield Γ).add_mem hK hζ)
  · intro h z hz hK
    have hz' : z - ζ ∈ complexCircle 0 r := by simpa [mem_complexCircle_iff] using hz
    exact h hz' ((quotientSubfield Γ).sub_mem hK hζ)

private lemma isBadlyApproximable_of_mem_complexCircle_zero_disjoint {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {r : ℝ} (hr : 0 < r) (hr2 : ∃ q : ℚ, r ^ 2 = (q : ℝ))
    (hdisj : Disjoint (complexCircle 0 r) (quotientSubfield Γ : Set ℂ))
    {z : ℂ} (hz : z ∈ complexCircle 0 r) :
    IsBadlyApproximable Γ z := by
  obtain ⟨q₀, hq₀⟩ := hr2
  obtain ⟨u, v, -, hv, -, huv⟩ := exists_pos_nat_div_of_pos_sq_eq_rat hr hq₀
  have hz_norm : ‖z‖ = r := by
    simpa using (mem_complexCircle_iff_norm_eq hr.le).mp hz
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  let c : ℝ := (3 * r * (v : ℝ))⁻¹
  have hc_pos : 0 < c := by positivity
  refine isBadlyApproximable_iff_norm_sq.mpr ⟨min r c, lt_min hr hc_pos, ?_⟩
  intro p q hq
  have hq_ge : 1 ≤ ‖(q : ℂ)‖ := one_le_norm_of_ne_zero hq
  have hq_sq_ge : 1 ≤ ‖(q : ℂ)‖ ^ 2 := by nlinarith
  have hq_sq_pos : 0 < ‖(q : ℂ)‖ ^ 2 := by linarith
  by_cases hfar : r ≤ ‖z - (p : ℂ) / (q : ℂ)‖
  · calc
      min r c / ‖(q : ℂ)‖ ^ 2 ≤ r / ‖(q : ℂ)‖ ^ 2 :=
        div_le_div_of_nonneg_right (min_le_left r c) hq_sq_pos.le
      _ ≤ r := div_le_self hr.le hq_sq_ge
      _ ≤ ‖z - (p : ℂ) / (q : ℂ)‖ := hfar
  · push Not at hfar
    let w : ℂ := (p : ℂ) / (q : ℂ)
    obtain ⟨np, hnp⟩ := exists_nat_normSq Γ p
    obtain ⟨nq, hnq⟩ := exists_nat_normSq Γ q
    have hp_sq : ‖(p : ℂ)‖ ^ 2 = (np : ℝ) := by rw [← normSq_eq_norm_sq, hnp]
    have hq_sq : ‖(q : ℂ)‖ ^ 2 = (nq : ℝ) := by rw [← normSq_eq_norm_sq, hnq]
    let D : ℤ := (v : ℤ) * (np : ℤ) - (u : ℤ) * (nq : ℤ)
    have hD_cast : (D : ℝ) = (v : ℝ) * ‖(p : ℂ)‖ ^ 2 - (u : ℝ) * ‖(q : ℂ)‖ ^ 2 := by
      dsimp only [D]
      rw [hp_sq, hq_sq]
      push_cast
      rfl
    have hD_ne : D ≠ 0 := by
      intro hD0
      have hD_real : (v : ℝ) * ‖(p : ℂ)‖ ^ 2 - (u : ℝ) * ‖(q : ℂ)‖ ^ 2 = 0 := by
        rw [← hD_cast, hD0, Int.cast_zero]
      have hw_circ : w ∈ complexCircle 0 r := by
        rw [mem_complexCircle_iff, sub_zero]
        dsimp only [w]
        rw [norm_div, div_pow, huv, div_eq_div_iff hq_sq_pos.ne' hv_pos.ne']
        linarith
      have hw_K : w ∈ quotientSubfield Γ := mem_quotientSubfield_iff.mpr ⟨p, q, hq, rfl⟩
      exact Set.disjoint_left.mp hdisj hw_circ hw_K
    have hD_abs : (1 : ℝ) ≤ |(D : ℝ)| := by
      exact_mod_cast Int.one_le_abs hD_ne
    have hdiff_sq : ‖w‖ ^ 2 - r ^ 2 = (D : ℝ) / ((v : ℝ) * ‖(q : ℂ)‖ ^ 2) := by
      dsimp only [w]
      rw [norm_div, div_pow, huv, hD_cast]
      field_simp [hv_pos.ne', hq_sq_pos.ne']
    have hlow : 1 / ((v : ℝ) * ‖(q : ℂ)‖ ^ 2) ≤ |‖w‖ ^ 2 - r ^ 2| := by
      rw [hdiff_sq, abs_div, abs_of_pos (mul_pos hv_pos hq_sq_pos)]
      exact div_le_div_of_nonneg_right hD_abs (mul_pos hv_pos hq_sq_pos).le
    have hw_sum : ‖w‖ + r ≤ 3 * r := by
      have hw_lt : ‖w‖ < 2 * r := by
        calc
          ‖w‖ = ‖z - (z - w)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖z - w‖ := norm_sub_le z (z - w)
          _ < r + r := by linarith [hz_norm, hfar]
          _ = 2 * r := by ring
      linarith
    have hup : |‖w‖ ^ 2 - r ^ 2| ≤ 3 * r * ‖z - w‖ := by
      have hfac : ‖w‖ ^ 2 - r ^ 2 = (‖w‖ - r) * (‖w‖ + r) := by ring
      have hpos_sum : 0 ≤ ‖w‖ + r := add_nonneg (norm_nonneg w) hr.le
      have habs_sub : |‖w‖ - r| ≤ ‖z - w‖ := by
        rw [← hz_norm, abs_sub_comm]
        exact abs_norm_sub_norm_le z w
      calc
        |‖w‖ ^ 2 - r ^ 2| = |‖w‖ - r| * (‖w‖ + r) := by
          rw [hfac, abs_mul, abs_of_nonneg hpos_sum]
        _ ≤ ‖z - w‖ * (3 * r) :=
          mul_le_mul habs_sub hw_sum hpos_sum (norm_nonneg (z - w))
        _ = 3 * r * ‖z - w‖ := mul_comm _ _
    have hc_le : c / ‖(q : ℂ)‖ ^ 2 ≤ ‖z - w‖ := by
      have hcomb : 1 / ((v : ℝ) * ‖(q : ℂ)‖ ^ 2) ≤ 3 * r * ‖z - w‖ := hlow.trans hup
      have h3r : 0 < 3 * r := by positivity
      have hceq : c / ‖(q : ℂ)‖ ^ 2 = (1 / ((v : ℝ) * ‖(q : ℂ)‖ ^ 2)) / (3 * r) := by
        dsimp only [c]
        field_simp [h3r.ne', hv_pos.ne', hq_sq_pos.ne']
      rw [hceq]
      exact (div_le_iff₀ h3r).mpr (by linarith)
    calc
      min r c / ‖(q : ℂ)‖ ^ 2 ≤ c / ‖(q : ℂ)‖ ^ 2 :=
        div_le_div_of_nonneg_right (min_le_right r c) hq_sq_pos.le
      _ ≤ ‖z - w‖ := hc_le

/-- For any discrete Euclidean subring $\Gamma \le \mathbb{C}$, center $\zeta \in K$, and radius
$r > 0$ with $r^2 \in \mathbb{Q}$, every point of $C(\zeta, r)$ is badly approximable with respect
to $\Gamma$ if and only if $C(\zeta, r)$ is disjoint from the quotient subfield $K$. -/
theorem forall_mem_complexCircle_isBadlyApproximable_iff_disjoint
    {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ] {ζ : ℂ}
    (hζ : ζ ∈ quotientSubfield Γ) {r : ℝ} (hr : 0 < r)
    (hr2 : ∃ q : ℚ, r ^ 2 = (q : ℝ)) :
    (∀ z ∈ complexCircle ζ r, IsBadlyApproximable Γ z) ↔
      Disjoint (complexCircle ζ r) (quotientSubfield Γ : Set ℂ) := by
  constructor
  · intro hall
    exact Set.disjoint_left.mpr fun z hz hzK ↦
      not_isBadlyApproximable_of_mem_quotientSubfield hzK (hall z hz)
  · intro hdisj z hz
    have hdisj0 := (disjoint_complexCircle_zero_iff hζ r).mp hdisj
    have hz0 : z - ζ ∈ complexCircle 0 r := by simpa [mem_complexCircle_iff] using hz
    have hbad0 := isBadlyApproximable_of_mem_complexCircle_zero_disjoint hr hr2 hdisj0 hz0
    simpa using (isBadlyApproximable_add_iff_of_mem_quotientSubfield hζ).mpr hbad0

/-- Norm-representation characterization of circles with non-badly-approximable points: for
$\zeta \in K$ and $r > 0$ with $r^2 \in \mathbb{Q}$, there exists $z \in C(\zeta, r)$ which is not
badly approximable with respect to $\Gamma$ if and only if whenever $r^2 = m / n$ in lowest terms
($\gcd(m, n) = 1$), both $m$ and $n$ are squared norms of elements of $\Gamma$. -/
theorem exists_not_isBadlyApproximable_mem_complexCircle_iff
    {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ] {ζ : ℂ}
    (hζ : ζ ∈ quotientSubfield Γ) {r : ℝ} (hr : 0 < r)
    (hr2 : ∃ q : ℚ, r ^ 2 = (q : ℝ)) :
    (∃ z ∈ complexCircle ζ r, ¬IsBadlyApproximable Γ z) ↔
      ∀ m n : ℕ, Nat.Coprime m n → r ^ 2 = (m : ℝ) / (n : ℝ) →
        (∃ α : Γ, Complex.normSq (α : ℂ) = m) ∧ (∃ β : Γ, Complex.normSq (β : ℂ) = n) := by
  have hnot_all :
      (∃ z ∈ complexCircle ζ r, ¬IsBadlyApproximable Γ z) ↔
        ¬Disjoint (complexCircle 0 r) (quotientSubfield Γ : Set ℂ) := by
    rw [← disjoint_complexCircle_zero_iff hζ r,
      ← forall_mem_complexCircle_isBadlyApproximable_iff_disjoint hζ hr hr2]
    push Not
    rfl
  rw [hnot_all, Set.not_disjoint_iff_nonempty_inter]
  constructor
  · rintro ⟨w, hw_circ, hw_K⟩ m n hcop hmn
    obtain ⟨p, q, hq, rfl⟩ := mem_quotientSubfield_iff.mp hw_K
    have hr2_pos : 0 < (m : ℝ) / (n : ℝ) := hmn ▸ sq_pos_of_pos hr
    have hm : 0 < m := by
      refine Nat.pos_of_ne_zero fun hm0 ↦ ?_
      simp [hm0] at hr2_pos
    have hn : 0 < n := by
      refine Nat.pos_of_ne_zero fun hn0 ↦ ?_
      simp [hn0] at hr2_pos
    have hratio : ‖(p : ℂ)‖ ^ 2 / ‖(q : ℂ)‖ ^ 2 = (m : ℝ) / (n : ℝ) := by
      rw [mem_complexCircle_iff, sub_zero, norm_div, div_pow] at hw_circ
      exact hw_circ.trans hmn
    exact exists_mem_normSq_eq_of_coprime_div hq hm hn hcop hratio
  · intro hnorms
    obtain ⟨q₀, hq₀⟩ := hr2
    obtain ⟨u, v, -, hv, hcop, huv⟩ := exists_pos_nat_div_of_pos_sq_eq_rat hr hq₀
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := hnorms u v hcop huv
    have hβ_ne : β ≠ 0 := by
      intro h0
      have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
      rw [h0, Subring.coe_zero, normSq_zero] at hβ
      linarith
    refine ⟨(α : ℂ) / (β : ℂ), ?_, mem_quotientSubfield_iff.mpr ⟨α, β, hβ_ne, rfl⟩⟩
    rw [mem_complexCircle_iff, sub_zero, norm_div, div_pow, ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, hα, hβ, huv]

/-- All-points badly approximable circle criterion: for $\zeta \in K$ and $r > 0$ with
$r^2 \in \mathbb{Q}$, every point of $C(\zeta, r)$ is badly approximable with respect to $\Gamma$
if and only if $r^2 = m / n$ for coprime natural numbers $m, n$ such that either $m$ or $n$ is not
the squared norm of any element of $\Gamma$. -/
theorem forall_mem_complexCircle_isBadlyApproximable_iff
    {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ] {ζ : ℂ}
    (hζ : ζ ∈ quotientSubfield Γ) {r : ℝ} (hr : 0 < r)
    (hr2 : ∃ q : ℚ, r ^ 2 = (q : ℝ)) :
    (∀ z ∈ complexCircle ζ r, IsBadlyApproximable Γ z) ↔
      ∃ m n : ℕ, Nat.Coprime m n ∧ r ^ 2 = (m : ℝ) / (n : ℝ) ∧
        ((¬∃ α : Γ, Complex.normSq (α : ℂ) = m) ∨ (¬∃ β : Γ, Complex.normSq (β : ℂ) = n)) := by
  rw [← not_iff_not]
  convert exists_not_isBadlyApproximable_mem_complexCircle_iff hζ hr hr2 using 1
  · push Not; rfl
  · push Not; rfl

/-! ### 3. Congruence families modulo $1848$ and concrete circle witnesses -/

/-- If $n \equiv 1847 \pmod{1848}$, every complex number $z \in \mathbb{C}$ satisfying
$\|z\|^2 = n$ is badly approximable with respect to every discrete Euclidean subring
$\Gamma \le \mathbb{C}$. -/
theorem isBadlyApproximable_of_norm_sq_eq_of_mod_1848
    (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] {n : ℕ} (hn : n % 1848 = 1847)
    {z : ℂ} (hz : ‖z‖ ^ 2 = (n : ℝ)) :
    IsBadlyApproximable Γ z := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hr_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hall : ∀ ξ ∈ complexCircle 0 (Real.sqrt (n : ℝ)), IsBadlyApproximable Γ ξ := by
    refine (forall_mem_complexCircle_isBadlyApproximable_iff
      (quotientSubfield Γ).zero_mem hr_pos ⟨n, by rw [hr_sq]; push_cast; rfl⟩).mpr ?_
    exact ⟨n, 1, Nat.coprime_one_right n, by rw [hr_sq]; simp,
      Or.inl (not_exists_normSq_eq_of_mod_1848 Γ hn)⟩
  exact hall z (by rw [mem_complexCircle_iff, sub_zero, hz, hr_sq])

/-- If $n \equiv 1847 \pmod{1848}$, every complex number $z \in \mathbb{C}$ satisfying
$\|z\|^2 = n^{-1}$ is badly approximable with respect to every discrete Euclidean subring
$\Gamma \le \mathbb{C}$. -/
theorem isBadlyApproximable_of_norm_sq_eq_inv_of_mod_1848
    (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] {n : ℕ} (hn : n % 1848 = 1847)
    {z : ℂ} (hz : ‖z‖ ^ 2 = (n : ℝ)⁻¹) :
    IsBadlyApproximable Γ z := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hr_pos : 0 < Real.sqrt ((n : ℝ)⁻¹) := Real.sqrt_pos.mpr hinv_pos
  have hr_sq : Real.sqrt ((n : ℝ)⁻¹) ^ 2 = (n : ℝ)⁻¹ := Real.sq_sqrt hinv_pos.le
  have hall : ∀ ξ ∈ complexCircle 0 (Real.sqrt ((n : ℝ)⁻¹)), IsBadlyApproximable Γ ξ := by
    refine (forall_mem_complexCircle_isBadlyApproximable_iff
      (quotientSubfield Γ).zero_mem hr_pos ⟨(n : ℚ)⁻¹, by rw [hr_sq]; push_cast; rfl⟩).mpr ?_
    exact ⟨1, n, Nat.coprime_one_left n, by rw [hr_sq]; simp [one_div],
      Or.inr (not_exists_normSq_eq_of_mod_1848 Γ hn)⟩
  exact hall z (by rw [mem_complexCircle_iff, sub_zero, hz, hr_sq])

private lemma not_exists_gaussianIntSubring_normSq_eq_three :
    ¬∃ α : gaussianIntSubring, Complex.normSq (α : ℂ) = (3 : ℕ) := by
  rintro ⟨α, hα⟩
  obtain ⟨a, b, hα_eq⟩ := mem_gaussianIntSubring_iff.mp α.2
  have hsq_real : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) = ((3 : ℕ) : ℝ) := by
    rw [← hα, hα_eq, normSq_apply]
    simp [sq]
  have hsq : a ^ 2 + b ^ 2 = 3 := by exact_mod_cast hsq_real
  have ha_mod : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    rw [sq, Int.mul_emod]
    have h0 : 0 ≤ a % 4 := Int.emod_nonneg a (by decide)
    have h4 : a % 4 < 4 := Int.emod_lt_of_pos a (by decide)
    rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega) with h | h | h | h <;>
      (rw [h]; decide)
  have hb_mod : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
    rw [sq, Int.mul_emod]
    have h0 : 0 ≤ b % 4 := Int.emod_nonneg b (by decide)
    have h4 : b % 4 < 4 := Int.emod_lt_of_pos b (by decide)
    rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with h | h | h | h <;>
      (rw [h]; decide)
  omega

/-- Every point on the circle $C(0, \sqrt{3})$ of radius $\sqrt{3}$ centered at the origin is badly
approximable with respect to the Gaussian integers $\mathbb{Z}[i]$. -/
theorem forall_mem_complexCircle_sqrt_three_gaussianInt :
    ∀ z ∈ complexCircle 0 (Real.sqrt 3), IsBadlyApproximable gaussianIntSubring z := by
  have hr_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine (forall_mem_complexCircle_isBadlyApproximable_iff
    (quotientSubfield gaussianIntSubring).zero_mem hr_pos ⟨3, by norm_num [hr_sq]⟩).mpr ?_
  exact ⟨3, 1, Nat.coprime_one_right 3, by norm_num [hr_sq],
    Or.inl not_exists_gaussianIntSubring_normSq_eq_three⟩

/-- Every point on the circle $C(0, \sqrt{1847})$ is badly approximable with respect to every
discrete Euclidean subring $\Gamma \le \mathbb{C}$. -/
theorem forall_mem_complexCircle_sqrt_1847
    (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] :
    ∀ z ∈ complexCircle 0 (Real.sqrt 1847), IsBadlyApproximable Γ z := by
  intro z hz
  have hz_sq : ‖z‖ ^ 2 = ((1847 : ℕ) : ℝ) := by
    rw [mem_complexCircle_iff, sub_zero, Real.sq_sqrt (by norm_num)] at hz
    exact_mod_cast hz
  exact isBadlyApproximable_of_norm_sq_eq_of_mod_1848 Γ (by decide) hz_sq

/-! ### 4. Separation by badly approximable circles and total disconnectedness -/

private lemma nat_cast_le_pow_1848 (s : ℕ) : (s : ℝ) ≤ (1848 : ℝ) ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (1848 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

private lemma coprime_1848_mul_add_1847_pow (u s : ℕ) :
    Nat.Coprime (1848 * u + 1847) (1848 ^ s) := by
  have hbase : Nat.Coprime (1848 * u + 1847) 1848 := by
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have hd1 : Nat.gcd (1848 * u + 1847) 1848 ∣ 1848 * u + 1847 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (1848 * u + 1847) 1848 ∣ 1848 * (u + 1) :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) (u + 1)
    have heq : 1848 * (u + 1) = (1848 * u + 1847) + 1 := by ring
    rw [heq] at hd2
    exact (Nat.dvd_add_right hd1).mp hd2
  exact hbase.pow_right s

private lemma connectedComponentIn_compl_complexCircle_ne {ζ z w : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hz : ‖z - ζ‖ < r) (hw : r < ‖w - ζ‖) :
    connectedComponentIn (complexCircle ζ r)ᶜ z ≠
      connectedComponentIn (complexCircle ζ r)ᶜ w := by
  intro heq
  let U : Set ℂ := {ξ : ℂ | ‖ξ - ζ‖ < r}
  let V : Set ℂ := {ξ : ℂ | r < ‖ξ - ζ‖}
  have hcont : Continuous fun ξ : ℂ ↦ ‖ξ - ζ‖ :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hU_open : IsOpen U := isOpen_lt hcont continuous_const
  have hV_open : IsOpen V := isOpen_lt continuous_const hcont
  have hz_mem : z ∈ (complexCircle ζ r)ᶜ := by
    rw [Set.mem_compl_iff, mem_complexCircle_iff_norm_eq hr]
    exact hz.ne
  have hw_mem : w ∈ (complexCircle ζ r)ᶜ := by
    rw [Set.mem_compl_iff, mem_complexCircle_iff_norm_eq hr]
    exact hw.ne'
  have hcov : (complexCircle ζ r)ᶜ ⊆ U ∪ V := by
    intro ξ hξ
    rw [Set.mem_compl_iff, mem_complexCircle_iff_norm_eq hr] at hξ
    exact lt_or_gt_of_ne hξ
  let S : Set ℂ := connectedComponentIn (complexCircle ζ r)ᶜ z
  have hS_sub : S ⊆ U ∪ V := (connectedComponentIn_subset _ _).trans hcov
  have hzS : z ∈ S := mem_connectedComponentIn hz_mem
  have hwS : w ∈ S := by
    dsimp only [S]
    rw [heq]
    exact mem_connectedComponentIn hw_mem
  obtain ⟨ξ, -, hξU, hξV⟩ :=
    isPreconnected_connectedComponentIn U V hU_open hV_open hS_sub ⟨z, hzS, hz⟩ ⟨w, hwS, hw⟩
  have h1 : ‖ξ - ζ‖ < r := hξU
  have h2 : r < ‖ξ - ζ‖ := hξV
  linarith

/-- For any discrete Euclidean subring $\Gamma \le \mathbb{C}$ and any two distinct complex numbers
$z \ne w$, there exist $\zeta \in K$ and $r > 0$ such that $z$ and $w$ lie in distinct connected
components of $\mathbb{C} \setminus C(\zeta, r)$ and every point of $C(\zeta, r)$ is badly
approximable with respect to $\Gamma$. -/
theorem exists_separating_badlyApproximable_complexCircle
    (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] {z w : ℂ} (hzw : z ≠ w) :
    ∃ ζ ∈ quotientSubfield Γ, ∃ r > (0 : ℝ),
      z ∉ complexCircle ζ r ∧ w ∉ complexCircle ζ r ∧
      connectedComponentIn (complexCircle ζ r)ᶜ z ≠
        connectedComponentIn (complexCircle ζ r)ᶜ w ∧
      (∀ ξ ∈ complexCircle ζ r, IsBadlyApproximable Γ ξ) := by
  let d : ℝ := ‖z - w‖
  have hd : 0 < d := norm_sub_pos_iff.mpr hzw
  obtain ⟨ζ, hζ_ball, hζ_K⟩ :=
    Metric.dense_iff.mp (dense_quotientSubfield Γ) z (d / 3) (by positivity)
  have hzζ : ‖z - ζ‖ < d / 3 := by
    simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hζ_ball
  have hwζ : 2 * d / 3 < ‖w - ζ‖ := by
    have htri : d ≤ ‖z - ζ‖ + ‖w - ζ‖ := by
      calc
        d = ‖(z - ζ) - (w - ζ)‖ := by dsimp only [d]; ring_nf
        _ ≤ ‖z - ζ‖ + ‖w - ζ‖ := norm_sub_le (z - ζ) (w - ζ)
    linarith
  let A : ℝ := (d / 3) ^ 2
  let B : ℝ := (2 * d / 3) ^ 2
  have hA_pos : 0 < A := by positivity
  have hBA_pos : 0 < B - A := by
    have hdiff : B - A = d ^ 2 / 3 := by dsimp only [A, B]; ring
    rw [hdiff]
    positivity
  obtain ⟨s, hs⟩ := exists_nat_gt (3696 / (B - A))
  have hpow_pos : 0 < (1848 : ℝ) ^ s := by positivity
  have hgap : 3696 < (B - A) * (1848 : ℝ) ^ s := by
    have hs' : 3696 / (B - A) < (1848 : ℝ) ^ s := hs.trans_le (nat_cast_le_pow_1848 s)
    linarith [(div_lt_iff₀ hBA_pos).mp hs']
  let X : ℝ := A * (1848 : ℝ) ^ s / 1848
  have hX_nonneg : 0 ≤ X := by positivity
  let u : ℕ := ⌊X⌋₊ + 1
  let m : ℕ := 1848 * u + 1847
  let n : ℕ := 1848 ^ s
  have hm_cast : (m : ℝ) = 1848 * ((⌊X⌋₊ : ℝ) + 1) + 1847 := by
    dsimp only [m, u]
    push_cast
    ring
  have hn_cast : (n : ℝ) = (1848 : ℝ) ^ s := by
    dsimp only [n]
    push_cast
    rfl
  have hm_gt : A * (1848 : ℝ) ^ s < (m : ℝ) := by
    have hlt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
    have hAX : A * (1848 : ℝ) ^ s = 1848 * X := by dsimp only [X]; ring
    linarith
  have hm_lt : (m : ℝ) < B * (1848 : ℝ) ^ s := by
    have hle : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_nonneg
    have hAX : 1848 * X = A * (1848 : ℝ) ^ s := by dsimp only [X]; ring
    linarith
  let q : ℚ := (m : ℚ) / (n : ℚ)
  have hq_cast : (q : ℝ) = (m : ℝ) / (n : ℝ) := by push_cast [q]; rfl
  have hA_lt_q : A < (q : ℝ) := by
    rw [hq_cast, hn_cast, lt_div_iff₀ hpow_pos]
    exact hm_gt
  have hq_lt_B : (q : ℝ) < B := by
    rw [hq_cast, hn_cast, div_lt_iff₀ hpow_pos]
    exact hm_lt
  have hq_pos : 0 < (q : ℝ) := hA_pos.trans hA_lt_q
  let r : ℝ := Real.sqrt (q : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hr_sq : r ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  have hz_lt_r : ‖z - ζ‖ < r := by
    have h1 : ‖z - ζ‖ < d / 3 := hzζ
    have h2 : d / 3 < r := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ d / 3)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hA_lt_q
    exact h1.trans h2
  have hr_lt_w : r < ‖w - ζ‖ := by
    have h1 : r < 2 * d / 3 := by
      have h2d3 : 2 * d / 3 = Real.sqrt B := (Real.sqrt_sq (by positivity)).symm
      rw [h2d3]
      exact Real.sqrt_lt_sqrt hq_pos.le hq_lt_B
    exact h1.trans hwζ
  have hz_not_mem : z ∉ complexCircle ζ r := by
    rw [mem_complexCircle_iff_norm_eq hr_pos.le]
    exact hz_lt_r.ne
  have hw_not_mem : w ∉ complexCircle ζ r := by
    rw [mem_complexCircle_iff_norm_eq hr_pos.le]
    exact hr_lt_w.ne'
  refine ⟨ζ, hζ_K, r, hr_pos, hz_not_mem, hw_not_mem,
    connectedComponentIn_compl_complexCircle_ne hr_pos.le hz_lt_r hr_lt_w, ?_⟩
  refine (forall_mem_complexCircle_isBadlyApproximable_iff hζ_K hr_pos ⟨q, hr_sq⟩).mpr ?_
  exact ⟨m, n, coprime_1848_mul_add_1847_pow u s, hr_sq.trans hq_cast,
    Or.inl (not_exists_normSq_eq_of_mod_1848 Γ (by dsimp only [m]; omega))⟩

/-- For any discrete Euclidean subring $\Gamma \le \mathbb{C}$, the set of complex numbers that are
well-approximable with respect to $\Gamma$ is totally disconnected. -/
theorem isTotallyDisconnected_setOf_isWellApproximable
    (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] :
    IsTotallyDisconnected {z : ℂ | IsWellApproximable Γ z} := by
  intro t ht hpre z hz w hw
  by_contra hzw
  obtain ⟨ζ, -, r, -, -, -, hcomp_ne, hbad⟩ :=
    exists_separating_badlyApproximable_complexCircle Γ hzw
  have ht_compl : t ⊆ (complexCircle ζ r)ᶜ :=
    fun ξ hξ hcirc ↦ isWellApproximable_iff.mp (ht hξ) (hbad ξ hcirc)
  have hw_mem : w ∈ connectedComponentIn (complexCircle ζ r)ᶜ z :=
    hpre.subset_connectedComponentIn hz ht_compl hw
  exact hcomp_ne (connectedComponentIn_eq hw_mem)

end Papers.arxiv_2512_06937

end
