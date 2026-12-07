module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550, https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15550.SimpleCurveWords

import PaperLib.Topology.SurfaceMappingClass.IdealBoundaryMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Geometric-Combinatorial Simple Curve Bridge on the Modular Torus

This module establishes the geometric-combinatorial bridge between simple closed geodesics on the
modular torus `ℳ = ℍ / Γ_ℳ` (`IsSimpleHyperbolicElem`) and primitive non-linking cyclically reduced
words (`w.IsPrimitive ∧ IsNonLinkingWord w`), building on the free-group combinatorics and Klein
ping-pong Möbius action in `SimpleCurveWords`:

1. **Boundary fixed points and ray coding**: attracting and repelling fixed points of hyperbolic
   elements in `SL(2, ℤ)` are irrational real numbers coded by `forwardRay` and `backwardRay`, and
   `rayLt` preserves the real linear order on these fixed points.
2. **Semicircles, `fundQuad` reduction, and main bridge**
   (`isSimpleHyperbolicElem_iff_isPrimitive_and_isNonLinkingWord`): translating axes into
   `fundQuad` and comparing boundary linking of semicircles with combinatorial `RaysLink` proves
   that a hyperbolic cyclically reduced word represents a simple closed geodesic on `ℳ` iff
   `w.IsPrimitive ∧ IsNonLinkingWord w`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

open Matrix.SpecialLinearGroup UpperHalfPlane Filter Topology
open scoped MatrixGroups OnePoint Pointwise

public section

/-! ### 1. Boundary fixed points, irrationality, ray coding, and order preservation -/

private theorem attractingFixedPoint_congr {g₁ g₂ : PSL(2, ℝ)}
    (h₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁) (h₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂)
    (heq : g₁ = g₂) :
    TauCeti.UpperHalfPlane.attractingFixedPoint h₁ =
      TauCeti.UpperHalfPlane.attractingFixedPoint h₂ := by
  subst heq; rfl

private theorem repellingFixedPoint_congr {g₁ g₂ : PSL(2, ℝ)}
    (h₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁) (h₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂)
    (heq : g₁ = g₂) :
    TauCeti.UpperHalfPlane.repellingFixedPoint h₁ =
      TauCeti.UpperHalfPlane.repellingFixedPoint h₂ := by
  subst heq; rfl

private theorem hyperbolicAxis_congr {g₁ g₂ : PSL(2, ℝ)}
    (h₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁) (h₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂)
    (heq : g₁ = g₂) :
    TauCeti.UpperHalfPlane.hyperbolicAxis h₁ = TauCeti.UpperHalfPlane.hyperbolicAxis h₂ := by
  subst heq; rfl

private theorem trace_sq_sub_four_not_rat_sq {t : ℤ} (ht : 2 < |t|)
    (u q : ℤ) (hq : q ≠ 0) : u ^ 2 ≠ (t ^ 2 - 4) * q ^ 2 := by
  intro heq
  set a : ℕ := u.natAbs; set b : ℕ := q.natAbs; set T : ℕ := t.natAbs
  have hT : 3 ≤ T := by
    have h2T : (2 : ℤ) < (T : ℤ) := by simpa [T, Int.natCast_natAbs] using ht
    omega
  have hN : a ^ 2 = (T ^ 2 - 4) * b ^ 2 := by
    exact_mod_cast (by
      rw [Nat.cast_sub (by nlinarith), Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
      simpa [a, b, T, Int.natAbs_sq] using heq :
        ((a ^ 2 : ℕ) : ℤ) = ((T ^ 2 - 4 : ℕ) : ℤ) * ((b ^ 2 : ℕ) : ℤ))
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a (Int.natAbs_pos.mpr hq)
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b; obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
  have hcop : Nat.Coprime a' b' := by
    have h1 : Nat.gcd (g * a') (g * b') = g := by rw [← ha', ← hb']
    rw [Nat.gcd_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans (mul_one g).symm)
  have hN' : a' ^ 2 = (T ^ 2 - 4) * b' ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g ^ 2) (by
      calc g ^ 2 * a' ^ 2 = (g * a') ^ 2 := by ring
        _ = (T ^ 2 - 4) * (g * b') ^ 2 := by rw [← ha', ← hb', hN]
        _ = g ^ 2 * ((T ^ 2 - 4) * b' ^ 2) := by ring)
  have hb'1 : b' = 1 :=
    Nat.eq_one_of_dvd_one ((hcop.symm.pow_right 2).dvd_of_dvd_mul_right
      (by rw [one_mul]; exact ⟨(T ^ 2 - 4) * b', by rw [hN']; ring⟩))
  rw [hb'1, one_pow, mul_one] at hN'
  by_cases hT3 : T = 3
  · rw [hT3] at hN'; norm_num at hN'; have : a' ≤ 2 := by nlinarith
    interval_cases a' <;> omega
  · have hadd : a' ^ 2 + 4 = T ^ 2 := by
      have : 4 ≤ T ^ 2 := by nlinarith
      omega
    have hlt : a' < T := by nlinarith
    have hsq : a' ^ 2 ≤ (T - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : (T - 1) ^ 2 + 2 * T = T ^ 2 + 1 := by zify [show 1 ≤ T by omega]; ring
    omega

private theorem two_lt_abs_trace_of_isHyperbolic_sl2z {A : SL(2, ℤ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R A)) :
    2 < |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
  let AR : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A
  have hcosh := TauCeti.UpperHalfPlane.abs_trace_eq_two_mul_cosh_half_translationLength hg
    (sl2zToPSL2R_apply A).symm
  have hpos :=
    (TauCeti.UpperHalfPlane.translationLength_pos_iff_isHyperbolic (sl2zToPSL2R A)).mpr hg
  have hgt : 1 < Real.cosh ((sl2zToPSL2R A).translationLength / 2) :=
    Real.one_lt_cosh.mpr (half_pos hpos).ne'
  have htrR : |(AR : Matrix (Fin 2) (Fin 2) ℝ).trace| =
      ((|(A : Matrix (Fin 2) (Fin 2) ℤ).trace| : ℤ) : ℝ) := by
    rw [show (AR : Matrix (Fin 2) (Fin 2) ℝ).trace = ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) by
      simp [AR, Matrix.trace_fin_two], Int.cast_abs]
  exact_mod_cast (by rw [← htrR, hcosh]; linarith :
    (2 : ℝ) < ((|(A : Matrix (Fin 2) (Fin 2) ℤ).trace| : ℤ) : ℝ))

private theorem smul_ne_infty_of_isHyperbolic_sl2z {A : SL(2, ℤ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R A)) :
    sl2zToPSL2R A • (∞ : OnePoint ℝ) ≠ ∞ := by
  rw [ne_eq, TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff]
  intro hc0
  have hdet : A 0 0 * A 1 1 = 1 := by
    have h := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one A
    rw [hc0, mul_zero, sub_zero] at h; exact h
  have htr := two_lt_abs_trace_of_isHyperbolic_sl2z hg
  rw [Matrix.trace_fin_two] at htr
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h1 | hm1
  · have : A 1 1 = 1 := by nlinarith
    rw [h1, this] at htr; norm_num at htr
  · have : A 1 1 = -1 := by nlinarith
    rw [hm1, this] at htr; norm_num at htr

private theorem fixedPoint_irrational_of_isHyperbolic_sl2z {A : SL(2, ℤ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R A)) {x : ℝ}
    (hx : sl2zToPSL2R A • (x : OnePoint ℝ) = (x : OnePoint ℝ)) :
    ∀ q : ℚ, (q : ℝ) ≠ x := by
  have htr := two_lt_abs_trace_of_isHyperbolic_sl2z hg
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one A
  rw [sl2zToPSL2R_apply, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite] at hx
  have hm : ∀ i j : Fin 2, ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) i j = ((A i j : ℤ) : ℝ) := fun i j ↦ by simp
  rw [hm 0 0, hm 0 1, hm 1 0, hm 1 1] at hx
  split_ifs at hx with hden
  · exact absurd hx.symm (OnePoint.coe_ne_infty x)
  · have hquad : ((A 1 0 : ℤ) : ℝ) * x ^ 2 +
        (((A 1 1 : ℤ) : ℝ) - (A 0 0 : ℤ)) * x - (A 0 1 : ℤ) = 0 := by
      have := OnePoint.coe_eq_coe.mp hx; rw [div_eq_iff hden] at this; linarith
    intro q hqx; rw [← hqx, Rat.cast_def] at hquad
    have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hZ : A 1 0 * q.num ^ 2 + (A 1 1 - A 0 0) * q.num * (q.den : ℤ) -
        A 0 1 * (q.den : ℤ) ^ 2 = 0 := by
      have hZR : ((A 1 0 * q.num ^ 2 + (A 1 1 - A 0 0) * q.num * (q.den : ℤ) -
          A 0 1 * (q.den : ℤ) ^ 2 : ℤ) : ℝ) = 0 := by
        have hmul := congrArg ((q.den : ℝ) ^ 2 * ·) hquad
        rw [mul_zero] at hmul; push_cast
        have : (q.den : ℝ) ^ 2 * (((A 1 0 : ℤ) : ℝ) * ((q.num : ℝ) / (q.den : ℝ)) ^ 2 +
            (((A 1 1 : ℤ) : ℝ) - (A 0 0 : ℤ)) * ((q.num : ℝ) / (q.den : ℝ)) -
            (A 0 1 : ℤ)) =
            (A 1 0 : ℝ) * (q.num : ℝ) ^ 2 +
              ((A 1 1 : ℝ) - (A 0 0 : ℝ)) * (q.num : ℝ) * (q.den : ℝ) -
              (A 0 1 : ℝ) * (q.den : ℝ) ^ 2 := by field_simp [hqden]
        linarith
      exact_mod_cast hZR
    have hsq : (2 * A 1 0 * q.num + (A 1 1 - A 0 0) * (q.den : ℤ)) ^ 2 =
        ((A : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 - 4) * (q.den : ℤ) ^ 2 := by
      rw [Matrix.trace_fin_two]
      calc (2 * A 1 0 * q.num + (A 1 1 - A 0 0) * (q.den : ℤ)) ^ 2
          = 4 * A 1 0 * (A 1 0 * q.num ^ 2 + (A 1 1 - A 0 0) * q.num * (q.den : ℤ) -
              A 0 1 * (q.den : ℤ) ^ 2) +
            ((A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0)) * (q.den : ℤ) ^ 2 := by
              ring
        _ = ((A 0 0 + A 1 1) ^ 2 - 4) * (q.den : ℤ) ^ 2 := by rw [hZ, hdet]; ring
    exact trace_sq_sub_four_not_rat_sq htr (2 * A 1 0 * q.num + (A 1 1 - A 0 0) * (q.den : ℤ))
      (q.den : ℤ) (Int.natCast_ne_zero.mpr q.den_nz) hsq

private theorem exists_real_fixedPoints_of_isHyperbolic_sl2z {A : SL(2, ℤ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R A)) :
    ∃ xPlus xMinus : ℝ,
      TauCeti.UpperHalfPlane.attractingFixedPoint hg = (xPlus : OnePoint ℝ) ∧
      TauCeti.UpperHalfPlane.repellingFixedPoint hg = (xMinus : OnePoint ℝ) ∧
      (∀ q : ℚ, (q : ℝ) ≠ xPlus) ∧ (∀ q : ℚ, (q : ℝ) ≠ xMinus) := by
  have hinf := smul_ne_infty_of_isHyperbolic_sl2z hg
  cases h1 : TauCeti.UpperHalfPlane.attractingFixedPoint hg with
  | infty =>
    exfalso; have := TauCeti.UpperHalfPlane.smul_attractingFixedPoint hg; rw [h1] at this
    exact hinf this
  | coe xPlus =>
    cases h2 : TauCeti.UpperHalfPlane.repellingFixedPoint hg with
    | infty =>
      exfalso; have := TauCeti.UpperHalfPlane.smul_repellingFixedPoint hg; rw [h2] at this
      exact hinf this
    | coe xMinus =>
      exact ⟨xPlus, xMinus, rfl, rfl,
        fixedPoint_irrational_of_isHyperbolic_sl2z hg
          (by rw [← h1]; exact TauCeti.UpperHalfPlane.smul_attractingFixedPoint hg),
        fixedPoint_irrational_of_isHyperbolic_sl2z hg
          (by rw [← h2]; exact TauCeti.UpperHalfPlane.smul_repellingFixedPoint hg)⟩

private theorem sl2zToPSL2R_smul_irrat (A : SL(2, ℤ)) {x : ℝ} (hx : ∀ q : ℚ, (q : ℝ) ≠ x) :
    ((A 1 0 : ℤ) : ℝ) * x + (A 1 1 : ℤ) ≠ 0 ∧
    sl2zToPSL2R A • (x : OnePoint ℝ) = (mobiusReal A x : OnePoint ℝ) ∧
    (∀ q : ℚ, (q : ℝ) ≠ mobiusReal A x) := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one A
  have hden : ((A 1 0 : ℤ) : ℝ) * x + (A 1 1 : ℤ) ≠ 0 := by
    intro h0
    by_cases hc : A 1 0 = 0
    · rw [hc, Int.cast_zero, zero_mul, zero_add] at h0
      have : A 1 1 = 0 := by exact_mod_cast h0
      rw [hc, this] at hdet; norm_num at hdet
    · exact hx (-(A 1 1 : ℚ) / (A 1 0 : ℚ))
        (by push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr hc)]; linarith)
  refine ⟨hden, sl2zToPSL2R_smul_coe_of_denom_ne_zero A hden, fun q hq ↦ ?_⟩
  rw [mobiusReal_def, eq_div_iff hden] at hq
  have hcoeff : ((A 0 0 : ℤ) : ℝ) - (q : ℝ) * (A 1 0 : ℤ) ≠ 0 := by
    intro hc0
    have ha : ((A 0 0 : ℤ) : ℝ) = (q : ℝ) * (A 1 0 : ℤ) := by linarith
    have hb : ((A 0 1 : ℤ) : ℝ) = (q : ℝ) * (A 1 1 : ℤ) := by rw [ha] at hq; linarith
    have hdetR : ((A 1 0 : ℤ) : ℝ) * (A 0 1 : ℤ) - (A 0 0 : ℤ) * (A 1 1 : ℤ) = -1 := by
      exact_mod_cast (by linarith : (A 1 0 * A 0 1 - A 0 0 * A 1 1 : ℤ) = -1)
    rw [ha, hb] at hdetR; linarith
  exact hx ((q * (A 1 1 : ℚ) - (A 0 1 : ℚ)) / ((A 0 0 : ℚ) - q * (A 1 0 : ℚ)))
    (by push_cast; rw [div_eq_iff hcoeff]; linarith)

private theorem mobiusReal_mul_irrat (A B : SL(2, ℤ)) {x : ℝ} (hx : ∀ q : ℚ, (q : ℝ) ≠ x) :
    mobiusReal (A * B) x = mobiusReal A (mobiusReal B x) := by
  obtain ⟨_, hB, hBi⟩ := sl2zToPSL2R_smul_irrat B hx
  obtain ⟨_, hA, _⟩ := sl2zToPSL2R_smul_irrat A hBi
  obtain ⟨_, hAB, _⟩ := sl2zToPSL2R_smul_irrat (A * B) hx
  exact OnePoint.coe_eq_coe.mp (by rw [← hAB, map_mul, mul_smul, hB, hA])

private def seedRat : Letter → ℚ
  | (0, true)  => 1 / 2
  | (0, false) => -2
  | (1, true)  => -1 / 2
  | (1, false) => 2

private theorem seedRat_mem_pingPongInterval (ℓ : Letter) :
    (seedRat ℓ : ℝ) ∈ pingPongInterval ℓ.1 ℓ.2 := by
  rcases letter_cases ℓ with rfl | rfl | rfl | rfl <;>
    simp [seedRat, letA_def, letAInv_def, letB_def, letBInv_def] <;> norm_num

private theorem attractingFixedPoint_mem_pingPongInterval_head {w : List Letter}
    (hw : IsCycReduced w)
    (hhyp : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL w)))
    {xPlus : ℝ}
    (hx : TauCeti.UpperHalfPlane.attractingFixedPoint hhyp = (xPlus : OnePoint ℝ)) :
    xPlus ∈ pingPongInterval (w[0]'(List.length_pos_of_ne_nil hw.ne_nil)).1
      (w[0]'(List.length_pos_of_ne_nil hw.ne_nil)).2 := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw.ne_nil
  set ℓ₀ := w[0]'hpos
  obtain ⟨xPlus', xMinus, hx', hxm, hirrPlus, hirrMinus⟩ :=
    exists_real_fixedPoints_of_isHyperbolic_sl2z hhyp
  have hx_eq : xPlus = xPlus' := OnePoint.coe_eq_coe.mp (hx.symm.trans hx')
  subst hx_eq
  have hlast_ne : ℓ₀ ≠ letterInv (w.getLast hw.ne_nil) := by
    have hcyc := (isCycReduced_iff.mp hw).2 (w.length - 1)
    have hmod : (w.length - 1 + 1) % w.length = 0 := by rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    rw [List.getLast_eq_getElem]
    simp only [forwardRay_apply, Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.one_pos), hmod] at hcyc
    exact fun heq ↦ hcyc heq.symm
  have hiter : ∀ n : ℕ, ∃ y : ℝ,
      ((sl2zToPSL2R (wordSL w)) ^ n) • ((seedRat ℓ₀ : ℝ) : OnePoint ℝ) = (y : OnePoint ℝ) ∧
      y ∈ pingPongInterval ℓ₀.1 ℓ₀.2 := by
    intro n; induction n with
    | zero => exact ⟨seedRat ℓ₀, by simp, seedRat_mem_pingPongInterval ℓ₀⟩
    | succ n ih =>
      obtain ⟨y, hy_eq, hy_mem⟩ := ih
      obtain ⟨y', hy'_eq, hy'_mem⟩ :=
        wordSL_smul_mem_pingPongInterval w (isReduced_of_isCycReduced hw) hw.ne_nil hlast_ne hy_mem
      exact ⟨y', by rw [pow_succ', mul_smul, hy_eq, hy'_eq],
        by simpa [ℓ₀, List.head_eq_getElem] using hy'_mem⟩
  choose seq hseq_eq hseq_mem using hiter
  have hne_rep : ((seedRat ℓ₀ : ℝ) : OnePoint ℝ) ≠
      TauCeti.UpperHalfPlane.repellingFixedPoint hhyp := by
    rw [hxm]; exact fun h ↦ hirrMinus (seedRat ℓ₀) (OnePoint.coe_eq_coe.mp h)
  have htend : Tendsto seq atTop (𝓝 xPlus) :=
    (OnePoint.isOpenEmbedding_coe (X := ℝ)).isInducing.tendsto_nhds_iff.mpr
      (by
        have hcomp : ((↑· : ℝ → OnePoint ℝ) ∘ seq) =
            fun n ↦ (sl2zToPSL2R (wordSL w)) ^ n • ((seedRat ℓ₀ : ℝ) : OnePoint ℝ) :=
          funext fun n ↦ (hseq_eq n).symm
        rw [hcomp, ← hx]
        exact TauCeti.UpperHalfPlane.tendsto_pow_smul_attractingFixedPoint hhyp hne_rep)
  have hmem_clos := mem_closure_of_tendsto htend (Filter.Eventually.of_forall hseq_mem)
  have hne0 : xPlus ≠ 0 := fun h ↦ hirrPlus 0 (by simpa using h.symm)
  have hne1 : xPlus ≠ 1 := fun h ↦ hirrPlus 1 (by simpa using h.symm)
  have hnem1 : xPlus ≠ -1 := fun h ↦ hirrPlus (-1) (by simpa using h.symm)
  rcases letter_cases ℓ₀ with hℓ | hℓ | hℓ | hℓ
  · rw [hℓ, letA_def, pingPongInterval_zero_true, closure_Ioo (by norm_num)] at hmem_clos
    rw [hℓ, letA_def, pingPongInterval_zero_true]
    exact ⟨lt_of_le_of_ne hmem_clos.1 hne0.symm, lt_of_le_of_ne hmem_clos.2 hne1⟩
  · rw [hℓ, letAInv_def, pingPongInterval_zero_false, closure_Iio] at hmem_clos
    rw [hℓ, letAInv_def, pingPongInterval_zero_false]; exact lt_of_le_of_ne hmem_clos hnem1
  · rw [hℓ, letB_def, pingPongInterval_one_true, closure_Ioo (by norm_num)] at hmem_clos
    rw [hℓ, letB_def, pingPongInterval_one_true]
    exact ⟨lt_of_le_of_ne hmem_clos.1 hnem1.symm, lt_of_le_of_ne hmem_clos.2 hne0⟩
  · rw [hℓ, letBInv_def, pingPongInterval_one_false, closure_Ioi] at hmem_clos
    rw [hℓ, letBInv_def, pingPongInterval_one_false]; exact lt_of_le_of_ne hmem_clos hne1.symm

private def rayPrefix (α : ℕ → Letter) : ℕ → SL(2, ℤ)
  | 0 => 1
  | n + 1 => rayPrefix α n * letterSL (α n)

private theorem rayPrefix_conj_wordSL {w : List Letter} (hw : w ≠ []) (n : ℕ) :
    (rayPrefix (forwardRay w hw) n)⁻¹ * wordSL w * rayPrefix (forwardRay w hw) n =
      wordSL (w.rotate n) := by
  induction n with
  | zero => simp [rayPrefix]
  | succ n ih =>
    have hne : w.rotate n ≠ [] := by simpa [List.rotate_eq_nil_iff] using hw
    have hhead : (w.rotate n)[0]'(List.length_pos_of_ne_nil hne) = forwardRay w hw n := by
      simp [forwardRay_apply, List.getElem_rotate]
    have hstep : (letterSL (forwardRay w hw n))⁻¹ * wordSL (w.rotate n) *
        letterSL (forwardRay w hw n) = wordSL ((w.rotate n).rotate 1) := by
      cases hcons : w.rotate n with
      | nil => exact absurd hcons hne
      | cons a t =>
        have ha : a = forwardRay w hw n := by rw [← hhead]; simp [hcons]
        rw [show (a :: t).rotate 1 = t ++ [a] by simp, wordSL_cons, wordSL_append, wordSL_cons,
          wordSL_nil, mul_one, ha]; group
    rw [rayPrefix,
      show w.rotate (n + 1) = (w.rotate n).rotate 1 from (List.rotate_rotate w n 1).symm,
      ← hstep, ← ih]; group

private def CodedByRay (x : ℝ) (α : ℕ → Letter) : Prop :=
  (∀ q : ℚ, (q : ℝ) ≠ x) ∧
    ∀ n : ℕ, mobiusReal (rayPrefix α n)⁻¹ x ∈ pingPongInterval (α n).1 (α n).2

private theorem codedByRay_forwardRay {w : List Letter} (hw : IsCycReduced w)
    (hhyp : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL w)))
    {xPlus : ℝ}
    (hx : TauCeti.UpperHalfPlane.attractingFixedPoint hhyp = (xPlus : OnePoint ℝ)) :
    CodedByRay xPlus (forwardRay w hw.ne_nil) := by
  obtain ⟨xPlus', _, hx', _, hirr, _⟩ := exists_real_fixedPoints_of_isHyperbolic_sl2z hhyp
  have hx_eq : xPlus = xPlus' := OnePoint.coe_eq_coe.mp (hx.symm.trans hx')
  subst hx_eq
  refine ⟨hirr, fun n ↦ ?_⟩
  set P := rayPrefix (forwardRay w hw.ne_nil) n
  have hconj : sl2zToPSL2R (wordSL (w.rotate n)) =
      (sl2zToPSL2R P)⁻¹ * sl2zToPSL2R (wordSL w) * ((sl2zToPSL2R P)⁻¹)⁻¹ := by
    rw [← rayPrefix_conj_wordSL hw.ne_nil n, map_mul, map_mul, map_inv, inv_inv]
  have hhyp_n : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL (w.rotate n))) := by
    rw [hconj]; exact TauCeti.UpperHalfPlane.isHyperbolic_conj _ hhyp
  have hfp_n : TauCeti.UpperHalfPlane.attractingFixedPoint hhyp_n =
      (mobiusReal P⁻¹ xPlus : OnePoint ℝ) := by
    rw [attractingFixedPoint_congr hhyp_n
        (TauCeti.UpperHalfPlane.isHyperbolic_conj (sl2zToPSL2R P)⁻¹ hhyp) hconj,
      TauCeti.UpperHalfPlane.attractingFixedPoint_conj (sl2zToPSL2R P)⁻¹ hhyp, hx, ← map_inv]
    exact (sl2zToPSL2R_smul_irrat P⁻¹ hirr).2.1
  have hhead : (w.rotate n)[0]'(List.length_pos_of_ne_nil
      (by simpa [List.rotate_eq_nil_iff] using hw.ne_nil)) = forwardRay w hw.ne_nil n := by
    simp [forwardRay_apply, List.getElem_rotate]
  simpa [hhead] using attractingFixedPoint_mem_pingPongInterval_head
    ((isCycReduced_rotate w n).mpr hw) hhyp_n hfp_n

private theorem codedByRay_backwardRay {w : List Letter} (hw : IsCycReduced w)
    (hhyp : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL w)))
    {xMinus : ℝ}
    (hx : TauCeti.UpperHalfPlane.repellingFixedPoint hhyp = (xMinus : OnePoint ℝ)) :
    CodedByRay xMinus (backwardRay w hw.ne_nil) := by
  have hinv_eq : sl2zToPSL2R (wordSL (wordInv w)) = (sl2zToPSL2R (wordSL w))⁻¹ := by
    rw [wordSL_wordInv, map_inv]
  have hhyp_inv : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL (wordInv w))) := by
    rw [hinv_eq]; exact TauCeti.UpperHalfPlane.isHyperbolic_inv_iff.mpr hhyp
  have hfp_inv : TauCeti.UpperHalfPlane.attractingFixedPoint hhyp_inv = (xMinus : OnePoint ℝ) := by
    rw [attractingFixedPoint_congr hhyp_inv
        (TauCeti.UpperHalfPlane.isHyperbolic_inv_iff.mpr hhyp) hinv_eq,
      TauCeti.UpperHalfPlane.attractingFixedPoint_inv hhyp, hx]
  rw [backwardRay_def]
  exact codedByRay_forwardRay ((isCycReduced_wordInv w).mpr hw) hhyp_inv hfp_inv

private theorem lt_of_rayLt_of_codedByRay {α β : ℕ → Letter} {x y : ℝ}
    (hα : IsReducedRay α) (hβ : IsReducedRay β)
    (hx : CodedByRay x α) (hy : CodedByRay y β) (hlt : rayLt α β) : x < y := by
  rw [isReducedRay_def] at hα hβ
  rw [rayLt_def] at hlt
  rcases hlt with ⟨n, hpre, hcmp⟩
  cases n with
  | zero =>
    simp only [↓reduceIte] at hcmp
    exact lt_of_letterRank_lt hcmp
      (by simpa [rayPrefix] using hx.2 0)
      (by simpa [rayPrefix] using hy.2 0)
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hcmp
    have hstep_val : ∀ (γ : ℕ → Letter) (z : ℝ), (∀ q : ℚ, (q : ℝ) ≠ z) → ∀ k : ℕ,
        mobiusReal (rayPrefix γ k)⁻¹ z =
          mobiusReal (letterSL (γ k)) (mobiusReal (rayPrefix γ (k + 1))⁻¹ z) := fun γ z hz k ↦ by
      rw [← mobiusReal_mul_irrat _ _ hz, rayPrefix, mul_inv_rev, ← mul_assoc, mul_inv_cancel,
        one_mul]
    have hlt_m : mobiusReal (rayPrefix α m)⁻¹ x < mobiusReal (rayPrefix β m)⁻¹ y := by
      rw [hstep_val α x hx.1 m, hstep_val β y hy.1 m, ← hpre m (by omega)]
      exact letterSL_mobiusReal_lt_of_stepRank_lt (fun h ↦ hα m h.symm)
        (fun h ↦ by rw [hpre m (by omega)] at h; exact hβ m h.symm)
        (by rwa [← hpre m (by omega)] at hcmp) (hx.2 (m + 1)) (hy.2 (m + 1))
    suffices hdown : ∀ d ≤ m,
        mobiusReal (rayPrefix α (m - d))⁻¹ x < mobiusReal (rayPrefix β (m - d))⁻¹ y by
      simpa [Nat.sub_self, rayPrefix] using hdown m le_rfl
    intro d; induction d with
    | zero => intro _; simpa using hlt_m
    | succ d ih =>
      intro hd; have hprev := ih (by omega); set k := m - (d + 1)
      rw [show m - d = k + 1 by omega] at hprev
      rw [hstep_val α x hx.1 k, hstep_val β y hy.1 k, ← hpre k (by omega)]
      exact letterSL_mobiusReal_strictMono (fun h ↦ hα k h.symm) (hx.2 (k + 1))
        ((hpre (k + 1) (by omega)).symm ▸ hy.2 (k + 1)) hprev

private theorem eq_of_forwardRay_eq_of_length_eq {u v : List Letter}
    (hu : u ≠ []) (hv : v ≠ []) (hlen : u.length = v.length)
    (heq : forwardRay u hu = forwardRay v hv) : u = v :=
  List.ext_getElem hlen fun i hi₁ hi₂ ↦ by
    simpa [forwardRay_apply, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] using congrFun heq i

private theorem rayLt_iff_lt_of_same_len {u v : List Letter}
    (hu : IsCycReduced u) (hv : IsCycReduced v) (hlen : u.length = v.length)
    (hhyp_u : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL u)))
    (hhyp_v : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL v)))
    {xu xv : ℝ}
    (hxu : TauCeti.UpperHalfPlane.attractingFixedPoint hhyp_u = (xu : OnePoint ℝ))
    (hxv : TauCeti.UpperHalfPlane.attractingFixedPoint hhyp_v = (xv : OnePoint ℝ)) :
    rayLt (forwardRay u hu.ne_nil) (forwardRay v hv.ne_nil) ↔ xu < xv := by
  have hcu := codedByRay_forwardRay hu hhyp_u hxu
  have hcv := codedByRay_forwardRay hv hhyp_v hxv
  refine ⟨lt_of_rayLt_of_codedByRay (isReducedRay_forwardRay hu) (isReducedRay_forwardRay hv)
    hcu hcv, fun hlt ↦ ?_⟩
  rcases rayLt_trichotomous (forwardRay u hu.ne_nil) (forwardRay v hv.ne_nil) with h | h | h
  · exact h
  · exfalso; have huv := eq_of_forwardRay_eq_of_length_eq hu.ne_nil hv.ne_nil hlen h
    subst huv; exact lt_irrefl _ (OnePoint.coe_eq_coe.mp (hxu.symm.trans hxv) ▸ hlt)
  · exact absurd (lt_of_rayLt_of_codedByRay (isReducedRay_forwardRay hv)
      (isReducedRay_forwardRay hu) hcv hcu h) (lt_asymm hlt)

/-! ### 2. Semicircles, `fundQuad` reduction, and the main simple-curve bridge -/

private def semicircleEq (a b : ℝ) (z : ℍ) : Prop :=
  z.re ^ 2 + z.im ^ 2 - (a + b) * z.re + a * b = 0

private theorem semicircleEq_comm (a b : ℝ) (z : ℍ) :
    semicircleEq a b z ↔ semicircleEq b a z := by simp only [semicircleEq, add_comm, mul_comm]

private theorem semicircleEq_min_max (a b : ℝ) (z : ℍ) :
    semicircleEq (min a b) (max a b) z ↔ semicircleEq a b z := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, semicircleEq_comm]

private theorem mem_range_hyperbolicAxis_iff_semicircle {g : PSL(2, ℝ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic g) {r₀ r₁ : ℝ}
    (hr₀ : TauCeti.UpperHalfPlane.repellingFixedPoint hg = (r₀ : OnePoint ℝ))
    (hr₁ : TauCeti.UpperHalfPlane.attractingFixedPoint hg = (r₁ : OnePoint ℝ)) (z : ℍ) :
    z ∈ Set.range
        (TauCeti.UpperHalfPlane.geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis hg)) ↔
      semicircleEq r₀ r₁ z := by
  have hne : r₀ ≠ r₁ := fun h ↦
    TauCeti.UpperHalfPlane.attractingFixedPoint_ne_repellingFixedPoint hg
      (hr₁.trans (by rw [← h, ← hr₀]))
  obtain ⟨κ, hκ, hsf⟩ :=
    TauCeti.UpperHalfPlane.exists_sideForm_eq_of_smul_zero_of_smul_infty
      (by rw [TauCeti.UpperHalfPlane.hyperbolicAxis_smul_zero hg, hr₀])
      (by rw [TauCeti.UpperHalfPlane.hyperbolicAxis_smul_infty hg, hr₁])
  rw [TauCeti.UpperHalfPlane.mem_range_geodesicLine_iff_sideForm_eq_zero, hsf (z : ℂ),
    mul_eq_zero, mul_eq_zero]
  simp only [hκ.ne', sub_ne_zero.mpr hne.symm, false_or, sub_eq_zero]
  have hns : Complex.normSq ((z : ℂ) - (((r₀ + r₁) / 2 : ℝ) : ℂ)) =
      (z.re - (r₀ + r₁) / 2) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, UpperHalfPlane.coe_re, Complex.sub_im,
      Complex.ofReal_im, UpperHalfPlane.coe_im, sub_zero, sq]
  rw [hns, semicircleEq]; constructor <;> intro h <;> linarith

private theorem linear_neg_between {a b x c d : ℝ} (hbet : (a < x ∧ x < b) ∨ (b < x ∧ x < a))
    (ha : c * a + d < 0) (hb : c * b + d < 0) : c * x + d < 0 := by
  rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : (b - a) * (c * x + d) = (x - a) * (c * b + d) + (b - x) * (c * a + d) := by ring
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr h1) hb,
      mul_neg_of_pos_of_neg (sub_pos.mpr h2) ha]
  · have : (a - b) * (c * x + d) = (x - b) * (c * a + d) + (a - x) * (c * b + d) := by ring
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr h1) ha,
      mul_neg_of_pos_of_neg (sub_pos.mpr h2) hb]

private theorem notMem_fundQuad_of_semicircle_pingPongInterval {i : Fin 2} {s : Bool}
    {r₀ r₁ : ℝ} (h0 : r₀ ∈ pingPongInterval i s) (h1 : r₁ ∈ pingPongInterval i s)
    {z : ℍ} (hz : semicircleEq r₀ r₁ z) : z ∉ fundQuad := by
  intro hfq; rw [mem_fundQuad_iff] at hfq
  have him : 0 < z.im ^ 2 := sq_pos_of_pos z.im_pos
  have hprod : (z.re - r₀) * (z.re - r₁) < 0 := by unfold semicircleEq at hz; nlinarith
  have hbet : (r₀ < z.re ∧ z.re < r₁) ∨ (r₁ < z.re ∧ z.re < r₀) := by
    rcases lt_or_ge z.re r₀ with h | h
    · exact Or.inr ⟨by nlinarith, h⟩
    · exact Or.inl ⟨lt_of_le_of_ne h (by rintro rfl; nlinarith), by nlinarith⟩
  fin_cases i <;> cases s
  · simp only [Fin.zero_eta, pingPongInterval_zero_false, Set.mem_Iio] at h0 h1
    rcases hbet with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hfq.1]
  · simp only [Fin.zero_eta, pingPongInterval_zero_true, Set.mem_Ioo] at h0 h1
    have hneg := linear_neg_between hbet (c := r₀ + r₁ - 1) (d := -r₀ * r₁)
      (by nlinarith) (by nlinarith)
    unfold semicircleEq at hz; linarith [hfq.2.2.1]
  · simp only [Fin.mk_one, pingPongInterval_one_false, Set.mem_Ioi] at h0 h1
    rcases hbet with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hfq.2.1]
  · simp only [Fin.mk_one, pingPongInterval_one_true, Set.mem_Ioo] at h0 h1
    have hneg := linear_neg_between hbet (c := r₀ + r₁ + 1) (d := -r₀ * r₁)
      (by nlinarith) (by nlinarith)
    unfold semicircleEq at hz; linarith [hfq.2.2.2]

private theorem semicircle_inter_of_link {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) :
    ∃ z : ℍ, semicircleEq a₁ b₁ z ∧ semicircleEq a₂ b₂ z := by
  set d := (a₂ + b₂) - (a₁ + b₁)
  have hd : 0 < d := by dsimp [d]; linarith
  set x := (a₂ * b₂ - a₁ * b₁) / d
  have hdx : d * x = a₂ * b₂ - a₁ * b₁ := mul_div_cancel₀ _ hd.ne'
  have hx1 : 0 < x - a₁ := by
    have : d * (x - a₁) = (a₂ - a₁) * (b₂ - a₁) := by dsimp [d] at hdx ⊢; nlinarith
    nlinarith [mul_pos (show 0 < a₂ - a₁ by linarith) (show 0 < b₂ - a₁ by linarith)]
  have hx2 : 0 < b₁ - x := by
    have : d * (b₁ - x) = (b₁ - a₂) * (b₂ - b₁) := by dsimp [d] at hdx ⊢; nlinarith
    nlinarith [mul_pos (show 0 < b₁ - a₂ by linarith) (show 0 < b₂ - b₁ by linarith)]
  have hy2 : 0 < (x - a₁) * (b₁ - x) := mul_pos hx1 hx2
  refine ⟨UpperHalfPlane.mk ⟨x, Real.sqrt ((x - a₁) * (b₁ - x))⟩
    (Real.sqrt_pos.mpr hy2), ?_, ?_⟩
  · unfold semicircleEq; simp only [UpperHalfPlane.re, UpperHalfPlane.im]
    linarith [Real.sq_sqrt hy2.le]
  · unfold semicircleEq; simp only [UpperHalfPlane.re, UpperHalfPlane.im]
    dsimp [d] at hdx; linarith [Real.sq_sqrt hy2.le, hdx]

private theorem semicircle_inter_iff {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ < b₁) (h2 : a₂ < b₂) :
    (∃ z : ℍ, semicircleEq a₁ b₁ z ∧ semicircleEq a₂ b₂ z) ↔
      (a₁ = a₂ ∧ b₁ = b₂) ∨
      (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨
      (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁) := by
  have hpos_case : ∀ {p₁ q₁ p₂ q₂ x : ℝ}, p₁ < x → x < q₁ → p₂ < x → x < q₂ →
      0 < (p₂ + q₂) - (p₁ + q₁) → ((p₂ + q₂) - (p₁ + q₁)) * x = p₂ * q₂ - p₁ * q₁ →
      p₁ < p₂ ∧ p₂ < q₁ ∧ q₁ < q₂ := by
    intro p₁ q₁ p₂ q₂ x hp1 hq1 hp2 hq2 hd hdx
    have : ((p₂ + q₂) - (p₁ + q₁)) * (x - p₁) = (p₂ - p₁) * (q₂ - p₁) := by nlinarith
    have : ((p₂ + q₂) - (p₁ + q₁)) * (x - p₂) = (p₂ - p₁) * (q₁ - p₂) := by nlinarith
    have : ((p₂ + q₂) - (p₁ + q₁)) * (q₁ - x) = (q₁ - p₂) * (q₂ - q₁) := by nlinarith
    have ha : p₁ < p₂ := by
      nlinarith [mul_pos hd (sub_pos.mpr hp1), show 0 < q₂ - p₁ by linarith]
    exact ⟨ha, by nlinarith [mul_pos hd (sub_pos.mpr hp2)],
      by nlinarith [mul_pos hd (sub_pos.mpr hq1)]⟩
  constructor
  · rintro ⟨z, hz1, hz2⟩
    have him : 0 < z.im ^ 2 := sq_pos_of_pos z.im_pos
    set x := z.re
    have hx1 : a₁ < x ∧ x < b₁ := by
      have : (x - a₁) * (b₁ - x) > 0 := by unfold semicircleEq at hz1; nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
    have hx2 : a₂ < x ∧ x < b₂ := by
      have : (x - a₂) * (b₂ - x) > 0 := by unfold semicircleEq at hz2; nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
    have hdx : ((a₂ + b₂) - (a₁ + b₁)) * x = a₂ * b₂ - a₁ * b₁ := by
      unfold semicircleEq at hz1 hz2; linarith
    rcases lt_trichotomy ((a₂ + b₂) - (a₁ + b₁)) 0 with hd | hd | hd
    · exact Or.inr (Or.inr (hpos_case hx2.1 hx2.2 hx1.1 hx1.2 (by linarith) (by linarith)))
    · left
      have hsum : a₂ + b₂ = a₁ + b₁ := by linarith
      have hmul : a₂ * b₂ = a₁ * b₁ := by rw [hd, zero_mul] at hdx; linarith
      rcases mul_eq_zero.mp (by nlinarith : (a₁ - a₂) * (a₁ - b₂) = 0) with ha | hb
      · exact ⟨by linarith, by linarith⟩
      · exfalso; linarith [hx1.1, hx2.2]
    · exact Or.inr (Or.inl (hpos_case hx1.1 hx1.2 hx2.1 hx2.2 hd hdx))
  · rintro (⟨rfl, rfl⟩ | ⟨ha, hm, hb⟩ | ⟨ha, hm, hb⟩)
    · refine ⟨UpperHalfPlane.mk ⟨(a₁ + b₁) / 2, (b₁ - a₁) / 2⟩ (by linarith), ?_, ?_⟩ <;>
        (unfold semicircleEq; simp only [UpperHalfPlane.re, UpperHalfPlane.im]; ring)
    · exact semicircle_inter_of_link ha hm hb
    · obtain ⟨z, hz2, hz1⟩ := semicircle_inter_of_link ha hm hb; exact ⟨z, hz1, hz2⟩

private def RealCycLt (a b c : ℝ) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

private def RealLink (u₁ v₁ u₂ v₂ : ℝ) : Prop :=
  (RealCycLt u₁ u₂ v₁ ∧ RealCycLt v₁ v₂ u₁) ∨ (RealCycLt u₁ v₂ v₁ ∧ RealCycLt v₁ u₂ u₁)

private theorem realLink_iff_min_max {u₁ v₁ u₂ v₂ : ℝ} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) :
    RealLink u₁ v₁ u₂ v₂ ↔
      (min u₁ v₁ < min u₂ v₂ ∧ min u₂ v₂ < max u₁ v₁ ∧ max u₁ v₁ < max u₂ v₂) ∨
      (min u₂ v₂ < min u₁ v₁ ∧ min u₁ v₁ < max u₂ v₂ ∧ max u₂ v₂ < max u₁ v₁) := by
  have hcomm1 : ∀ a b c d, RealLink a b c d ↔ RealLink b a c d := fun _ _ _ _ ↦ by
    unfold RealLink; tauto
  have hcomm2 : ∀ a b c d, RealLink a b c d ↔ RealLink a b d c := fun _ _ _ _ ↦ by
    unfold RealLink; tauto
  have hlt : ∀ a b c d : ℝ, a < b → c < d →
      (RealLink a b c d ↔ (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)) := by
    intro a b c d hab hcd; unfold RealLink RealCycLt
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        first | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
              | exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    · rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩
      · exact Or.inl
          ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩
      · exact Or.inr
          ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inr (Or.inl ⟨by linarith, by linarith⟩)⟩
  rcases lt_or_gt_of_ne h1 with h1' | h1' <;> rcases lt_or_gt_of_ne h2 with h2' | h2'
  · rw [min_eq_left h1'.le, max_eq_right h1'.le, min_eq_left h2'.le, max_eq_right h2'.le]
    exact hlt u₁ v₁ u₂ v₂ h1' h2'
  · rw [min_eq_left h1'.le, max_eq_right h1'.le, min_eq_right h2'.le, max_eq_left h2'.le, hcomm2]
    exact hlt u₁ v₁ v₂ u₂ h1' h2'
  · rw [min_eq_right h1'.le, max_eq_left h1'.le, min_eq_left h2'.le, max_eq_right h2'.le, hcomm1]
    exact hlt v₁ u₁ u₂ v₂ h1' h2'
  · rw [min_eq_right h1'.le, max_eq_left h1'.le, min_eq_right h2'.le, max_eq_left h2'.le,
      hcomm1, hcomm2]
    exact hlt v₁ u₁ v₂ u₂ h1' h2'

private theorem not_conj_inv_of_isHyperbolic {γ : modularTorusGroup}
    (hhyp : TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ))) (g : modularTorusGroup) :
    g * γ * g⁻¹ ≠ γ⁻¹ := by
  intro hconj
  set a := TauCeti.UpperHalfPlane.hyperbolicAxis hhyp
  set s := TauCeti.UpperHalfPlane.translationLength hhyp
  have hs : 0 < s := TauCeti.UpperHalfPlane.translationLength_pos hhyp
  set k : PSL(2, ℝ) := a⁻¹ * (g : PSL(2, ℝ)) * a
  have hγ_eq : (γ : PSL(2, ℝ)) = a * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * a⁻¹ :=
    TauCeti.UpperHalfPlane.eq_conj_dilation_translationLength hhyp
  have hk_conj : k * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * k⁻¹ =
      ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ := by
    have h1 := congrArg (fun x : modularTorusGroup ↦ (x : PSL(2, ℝ))) hconj
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h1
    calc k * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * k⁻¹
        = a⁻¹ * ((g : PSL(2, ℝ)) * (a * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * a⁻¹) *
            (g : PSL(2, ℝ))⁻¹) * a := by simp only [k]; group
      _ = a⁻¹ * ((g : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) * (g : PSL(2, ℝ))⁻¹) * a := by rw [← hγ_eq]
      _ = a⁻¹ * (γ : PSL(2, ℝ))⁻¹ * a := by rw [h1]
      _ = a⁻¹ * (a * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * a⁻¹)⁻¹ * a := by rw [hγ_eq]
      _ = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ := by group
  rcases TauCeti.UpperHalfPlane.exists_eq_dilation_or_antidiag_of_conj_dilation hs.ne'
      (Or.inr hk_conj) with ⟨t, ht⟩ | ⟨X, hX_eq, hX00, hX11⟩
  · rw [ht] at hk_conj
    have hcomm : ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((dilation t : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ = ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        Matrix.SpecialLinearGroup.dilation_inv, ← Matrix.SpecialLinearGroup.dilation_add,
        ← Matrix.SpecialLinearGroup.dilation_add]; congr 2; ring
    rw [hcomm, ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv] at hk_conj
    have h1 := congrArg (fun u : PSL(2, ℝ) ↦ u • ((1 : ℝ) : OnePoint ℝ)) hk_conj
    rw [TauCeti.UpperHalfPlane.dilation_smul_coe, TauCeti.UpperHalfPlane.dilation_smul_coe] at h1
    linarith [Real.exp_injective (by simpa using OnePoint.coe_eq_coe.mp h1)]
  · have hX2 : X * X = -1 := by
      have hdet : -(X 0 1 * X 1 0) = 1 := by
        have h := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one X
        rw [hX00, zero_mul, zero_sub] at h; exact h
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hX00, hX11] <;> linarith
    have hk2 : k ^ 2 = 1 := by
      rw [← hX_eq, sq, ← QuotientGroup.mk_mul, hX2, Matrix.ProjectiveSpecialLinearGroup.mk_neg,
        QuotientGroup.mk_one]
    have hg2 : g ^ 2 = 1 := by
      apply Subtype.ext; rw [Subgroup.coe_pow, Subgroup.coe_one]
      have h1 : a⁻¹ * (g : PSL(2, ℝ)) ^ 2 * a = 1 := by
        rw [← (by simp only [k, sq]; group : k ^ 2 = a⁻¹ * (g : PSL(2, ℝ)) ^ 2 * a), hk2]
      calc (g : PSL(2, ℝ)) ^ 2 = a * (a⁻¹ * (g : PSL(2, ℝ)) ^ 2 * a) * a⁻¹ := by group
        _ = 1 := by rw [h1]; group
    have hg1 : g = 1 := modularTorusGroup_torsionFree (by decide) hg2
    rw [hg1, one_mul, inv_one, mul_one] at hconj
    have hγ2 : γ ^ 2 = 1 := by
      calc γ ^ 2 = γ * γ := sq γ
        _ = γ⁻¹ * γ := congrArg (· * γ) hconj
        _ = 1 := inv_mul_cancel γ
    have hγ1 : γ = 1 := modularTorusGroup_torsionFree (by decide) hγ2
    exact Matrix.ProjectiveSpecialLinearGroup.not_isHyperbolic_one
      ((TauCeti.UpperHalfPlane.isHyperbolic_iff_pslIsHyperbolic 1).mp (by simpa [hγ1] using hhyp))

private theorem exists_rotate_of_axis_inter_fundQuad {w : List Letter} (hw : IsCycReduced w)
    (hhyp : TauCeti.UpperHalfPlane.IsHyperbolic
      ((freeGroupEquivModularTorus (evalFreeWord w) : modularTorusGroup) : PSL(2, ℝ)))
    {g : modularTorusGroup}
    (hinter : ((g : PSL(2, ℝ)) •
      Set.range (TauCeti.UpperHalfPlane.geodesicLine
        (TauCeti.UpperHalfPlane.hyperbolicAxis hhyp)) ∩ fundQuad).Nonempty) :
    ∃ k : ℕ, g * freeGroupEquivModularTorus (evalFreeWord w) * g⁻¹ =
      freeGroupEquivModularTorus (evalFreeWord (w.rotate k)) := by
  set c := freeGroupEquivModularTorus.symm g
  have hc : freeGroupEquivModularTorus c = g := freeGroupEquivModularTorus.apply_symm_apply g
  obtain ⟨k, L, hLeq, hLred⟩ := exists_reduced_conj_evalFreeWord hw c
  cases L with
  | nil =>
    simp only [List.nil_append, wordInv_def, List.map_nil, List.reverse_nil,
      List.append_nil] at hLeq
    exact ⟨k, by rw [← hc, ← map_inv, ← map_mul, ← map_mul, hLeq]⟩
  | cons a t =>
    exfalso
    set M := a :: t; have hMne : M ≠ [] := List.cons_ne_nil a t
    set u := w.rotate k; have hu : IsCycReduced u := (isCycReduced_rotate w k).mpr hw
    have hM_red : FreeGroup.IsReduced M :=
      hLred.infix ⟨[], u ++ wordInv M, by simp [List.append_assoc]⟩
    have hhyp_u : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL u)) := by
      rw [sl2zToPSL2R_wordSL, evalFreeWord_rotate, map_mul, map_mul, map_inv, Subgroup.coe_mul,
        Subgroup.coe_mul, Subgroup.coe_inv]
      simpa [inv_inv] using TauCeti.UpperHalfPlane.isHyperbolic_conj
        ((freeGroupEquivModularTorus (evalFreeWord (w.take (k % w.length))) :
          modularTorusGroup) : PSL(2, ℝ))⁻¹ hhyp
    obtain ⟨xu, xum, hxu, hxum, _, _⟩ := exists_real_fixedPoints_of_isHyperbolic_sl2z hhyp_u
    have hxu_mem := attractingFixedPoint_mem_pingPongInterval_head hu hhyp_u hxu
    have hne_uinv : wordInv u ≠ [] := by simpa [wordInv_eq_nil_iff] using hu.ne_nil
    have hxum_mem : xum ∈ pingPongInterval
        ((wordInv u)[0]'(List.length_pos_of_ne_nil hne_uinv)).1
        ((wordInv u)[0]'(List.length_pos_of_ne_nil hne_uinv)).2 := by
      simpa [backwardRay_def, forwardRay_apply, rayPrefix] using
        (codedByRay_backwardRay hu hhyp_u hxum).2 0
    have hlast1 : u[0]'(List.length_pos_of_ne_nil hu.ne_nil) ≠ letterInv (M.getLast hMne) := by
      have hlen_Mu : M.length - 1 + 1 < (M ++ u).length := by
        rw [List.length_append]; have := List.length_pos_of_ne_nil hu.ne_nil; simp [M]; omega
      have hne := (isReduced_iff_forall_ne_inv.mp (hLred.infix ⟨[], wordInv M, by simp⟩))
        (M.length - 1) hlen_Mu
      rw [List.getElem_append_left (by simp [M]), ← List.getLast_eq_getElem hMne] at hne
      have h2 : (M ++ u)[M.length - 1 + 1]'hlen_Mu =
          u[0]'(List.length_pos_of_ne_nil hu.ne_nil) := by
        rw [List.getElem_append_right (by simp [M])]; congr 1; simp [M]
      rw [h2] at hne; exact fun h ↦ hne h.symm
    have hlast2 : (wordInv u)[0]'(List.length_pos_of_ne_nil hne_uinv) ≠
        letterInv (M.getLast hMne) := by
      have hulen := List.length_pos_of_ne_nil hu.ne_nil
      have hlen_uM : u.length - 1 + 1 < (u ++ wordInv M).length := by
        rw [List.length_append, length_wordInv]; simp [M]; omega
      have hne := (isReduced_iff_forall_ne_inv.mp
        (hLred.infix ⟨M, [], by simp [List.append_assoc]⟩)) (u.length - 1) hlen_uM
      rw [List.getElem_append_left (Nat.sub_lt hulen Nat.one_pos)] at hne
      have h2 : (u ++ wordInv M)[u.length - 1 + 1]'hlen_uM =
          letterInv (M.getLast hMne) := by
        rw [List.getElem_append_right (by omega), getElem_wordInv, List.getLast_eq_getElem hMne]
        congr 2; omega
      rw [h2] at hne; rw [getElem_wordInv]; simpa using hne
    obtain ⟨yp, hyp_eq, hyp_mem⟩ :=
      wordSL_smul_mem_pingPongInterval M hM_red hMne hlast1 hxu_mem
    obtain ⟨ym, hym_eq, hym_mem⟩ :=
      wordSL_smul_mem_pingPongInterval M hM_red hMne hlast2 hxum_mem
    have hpsl_eq : (g : PSL(2, ℝ)) * (freeGroupEquivModularTorus (evalFreeWord w) : PSL(2, ℝ)) *
        (g : PSL(2, ℝ))⁻¹ =
        sl2zToPSL2R (wordSL M) * sl2zToPSL2R (wordSL u) * (sl2zToPSL2R (wordSL M))⁻¹ := by
      have hconj_g : g * freeGroupEquivModularTorus (evalFreeWord w) * g⁻¹ =
          freeGroupEquivModularTorus (evalFreeWord M) *
            freeGroupEquivModularTorus (evalFreeWord u) *
            (freeGroupEquivModularTorus (evalFreeWord M))⁻¹ := by
        rw [← hc, ← map_inv, ← map_mul, ← map_mul, hLeq, evalFreeWord_append, evalFreeWord_append,
          evalFreeWord_wordInv, map_mul, map_mul, map_inv]
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, sl2zToPSL2R_wordSL] using
        congrArg (fun x : modularTorusGroup ↦ (x : PSL(2, ℝ))) hconj_g
    have hhyp_g := TauCeti.UpperHalfPlane.isHyperbolic_conj (g : PSL(2, ℝ)) hhyp
    have hhyp_M := TauCeti.UpperHalfPlane.isHyperbolic_conj (sl2zToPSL2R (wordSL M)) hhyp_u
    have hfp_p : TauCeti.UpperHalfPlane.attractingFixedPoint hhyp_g = (yp : OnePoint ℝ) := by
      rw [attractingFixedPoint_congr hhyp_g hhyp_M hpsl_eq,
        TauCeti.UpperHalfPlane.attractingFixedPoint_conj (sl2zToPSL2R (wordSL M)) hhyp_u,
        hxu, hyp_eq]
    have hfp_m : TauCeti.UpperHalfPlane.repellingFixedPoint hhyp_g = (ym : OnePoint ℝ) := by
      rw [repellingFixedPoint_congr hhyp_g hhyp_M hpsl_eq,
        TauCeti.UpperHalfPlane.repellingFixedPoint_conj (sl2zToPSL2R (wordSL M)) hhyp_u,
        hxum, hym_eq]
    obtain ⟨z, hz_ax, hz_fq⟩ := hinter
    rw [← TauCeti.UpperHalfPlane.range_geodesicLine_hyperbolicAxis_conj (g : PSL(2, ℝ)) hhyp,
      mem_range_hyperbolicAxis_iff_semicircle hhyp_g hfp_m hfp_p] at hz_ax
    exact notMem_fundQuad_of_semicircle_pingPongInterval hym_mem hyp_mem hz_ax hz_fq

/-- A hyperbolic cyclically reduced word `w` evaluates to a simple closed geodesic element of
`modularTorusGroup` if and only if `w` is primitive and non-linking. -/
theorem isSimpleHyperbolicElem_iff_isPrimitive_and_isNonLinkingWord
    {w : List Letter} (hw : IsCycReduced w)
    (hhyp : TauCeti.UpperHalfPlane.IsHyperbolic
      ((freeGroupEquivModularTorus (evalFreeWord w) : modularTorusGroup) : PSL(2, ℝ))) :
    IsSimpleHyperbolicElem (freeGroupEquivModularTorus (evalFreeWord w)) ↔
      w.IsPrimitive ∧ IsNonLinkingWord w := by
  set γ : modularTorusGroup := freeGroupEquivModularTorus (evalFreeWord w)
  have hrot_conj : ∀ i : ℕ, ∃ p : modularTorusGroup,
      p⁻¹ * γ * p = freeGroupEquivModularTorus (evalFreeWord (w.rotate i)) := fun i ↦
    ⟨freeGroupEquivModularTorus (evalFreeWord (w.take (i % w.length))), by
      rw [← map_inv, ← map_mul, ← map_mul, evalFreeWord_rotate]⟩
  have hhyp_rot : ∀ i : ℕ,
      TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL (w.rotate i))) := fun i ↦ by
    obtain ⟨p, hp⟩ := hrot_conj i
    rw [sl2zToPSL2R_wordSL, ← hp, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    simpa [inv_inv] using TauCeti.UpperHalfPlane.isHyperbolic_conj (p : PSL(2, ℝ))⁻¹ hhyp
  have hhyp_rot_inv : ∀ i : ℕ,
      TauCeti.UpperHalfPlane.IsHyperbolic
        (sl2zToPSL2R (wordSL (wordInv (w.rotate i)))) := fun i ↦ by
    rw [wordSL_wordInv, map_inv]
    exact TauCeti.UpperHalfPlane.isHyperbolic_inv_iff.mpr (hhyp_rot i)
  have hfp_rot : ∀ i : ℕ, ∃ xp xm : ℝ, xm ≠ xp ∧
      TauCeti.UpperHalfPlane.attractingFixedPoint (hhyp_rot i) = (xp : OnePoint ℝ) ∧
      TauCeti.UpperHalfPlane.repellingFixedPoint (hhyp_rot i) = (xm : OnePoint ℝ) ∧
      TauCeti.UpperHalfPlane.attractingFixedPoint (hhyp_rot_inv i) = (xm : OnePoint ℝ) := fun i ↦ by
    obtain ⟨xp, xm, hxp, hxm, _, _⟩ := exists_real_fixedPoints_of_isHyperbolic_sl2z (hhyp_rot i)
    refine ⟨xp, xm, fun h ↦ TauCeti.UpperHalfPlane.attractingFixedPoint_ne_repellingFixedPoint
      (hhyp_rot i) (hxp.trans (by rw [← h, ← hxm])), hxp, hxm, ?_⟩
    rw [attractingFixedPoint_congr (hhyp_rot_inv i)
        (TauCeti.UpperHalfPlane.isHyperbolic_inv_iff.mpr (hhyp_rot i))
        (by rw [wordSL_wordInv, map_inv]),
      TauCeti.UpperHalfPlane.attractingFixedPoint_inv (hhyp_rot i), hxm]
  have hne_rot : ∀ i : ℕ, w.rotate i ≠ [] := fun i ↦ by
    simpa [List.rotate_eq_nil_iff] using hw.ne_nil
  have hne_rot_inv : ∀ i : ℕ, wordInv (w.rotate i) ≠ [] := fun i ↦ by
    simpa [wordInv_eq_nil_iff] using hne_rot i
  have hlink_iff : ∀ (i j : ℕ) {xpi xmi xpj xmj : ℝ},
      TauCeti.UpperHalfPlane.attractingFixedPoint (hhyp_rot i) = (xpi : OnePoint ℝ) →
      TauCeti.UpperHalfPlane.attractingFixedPoint (hhyp_rot_inv i) = (xmi : OnePoint ℝ) →
      TauCeti.UpperHalfPlane.attractingFixedPoint (hhyp_rot j) = (xpj : OnePoint ℝ) →
      TauCeti.UpperHalfPlane.attractingFixedPoint (hhyp_rot_inv j) = (xmj : OnePoint ℝ) →
      (RaysLink (backwardRay (w.rotate i) (hne_rot i)) (forwardRay (w.rotate i) (hne_rot i))
        (backwardRay (w.rotate j) (hne_rot j)) (forwardRay (w.rotate j) (hne_rot j)) ↔
        RealLink xmi xpi xmj xpj) := by
    intro i j xpi xmi xpj xmj hxpi hxmi hxpj hxmj
    have hci := (isCycReduced_rotate w i).mpr hw; have hcj := (isCycReduced_rotate w j).mpr hw
    have hci' := (isCycReduced_wordInv _).mpr hci; have hcj' := (isCycReduced_wordInv _).mpr hcj
    have hcyc : ∀ (u₁ u₂ u₃ : List Letter) (h1 : IsCycReduced u₁) (h2 : IsCycReduced u₂)
        (h3 : IsCycReduced u₃) (hl12 : u₁.length = u₂.length) (hl23 : u₂.length = u₃.length)
        (hh1 : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL u₁)))
        (hh2 : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL u₂)))
        (hh3 : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL u₃))) {x₁ x₂ x₃ : ℝ},
        TauCeti.UpperHalfPlane.attractingFixedPoint hh1 = (x₁ : OnePoint ℝ) →
        TauCeti.UpperHalfPlane.attractingFixedPoint hh2 = (x₂ : OnePoint ℝ) →
        TauCeti.UpperHalfPlane.attractingFixedPoint hh3 = (x₃ : OnePoint ℝ) →
        (rayCycLt (forwardRay u₁ h1.ne_nil) (forwardRay u₂ h2.ne_nil)
          (forwardRay u₃ h3.ne_nil) ↔ RealCycLt x₁ x₂ x₃) := by
      intro u₁ u₂ u₃ h1 h2 h3 hl12 hl23 hh1 hh2 hh3 _ _ _ hx1 hx2 hx3
      rw [rayCycLt_def, RealCycLt, rayLt_iff_lt_of_same_len h1 h2 hl12 hh1 hh2 hx1 hx2,
        rayLt_iff_lt_of_same_len h2 h3 hl23 hh2 hh3 hx2 hx3,
        rayLt_iff_lt_of_same_len h3 h1 (hl12.trans hl23).symm hh3 hh1 hx3 hx1]
    rw [raysLink_def, RealLink, backwardRay_def, backwardRay_def,
      hcyc _ _ _ hci' hcj' hci (by simp) (by simp) _ _ _ hxmi hxmj hxpi,
      hcyc _ _ _ hci hcj hci' (by simp) (by simp) _ _ _ hxpi hxpj hxmi,
      hcyc _ _ _ hci' hcj hci (by simp) (by simp) _ _ _ hxmi hxpj hxpi,
      hcyc _ _ _ hci hcj' hci' (by simp) (by simp) _ _ _ hxpi hxmj hxmi]
  have hax_conj : ∀ (k : ℕ) (h : modularTorusGroup),
      h * γ * h⁻¹ = freeGroupEquivModularTorus (evalFreeWord (w.rotate k)) →
      Set.range (TauCeti.UpperHalfPlane.geodesicLine
        (TauCeti.UpperHalfPlane.hyperbolicAxis (hhyp_rot k))) =
      (h : PSL(2, ℝ)) • Set.range (TauCeti.UpperHalfPlane.geodesicLine
        (TauCeti.UpperHalfPlane.hyperbolicAxis hhyp)) := by
    intro k h heq
    have h2 : sl2zToPSL2R (wordSL (w.rotate k)) =
        (h : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) * (h : PSL(2, ℝ))⁻¹ := by
      rw [sl2zToPSL2R_wordSL, ← heq, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [hyperbolicAxis_congr (hhyp_rot k)
        (TauCeti.UpperHalfPlane.isHyperbolic_conj (h : PSL(2, ℝ)) hhyp) h2,
      TauCeti.UpperHalfPlane.range_geodesicLine_hyperbolicAxis_conj]
  rw [isSimpleHyperbolicElem_def, isPrimitiveElem_evalFreeWord_iff hw]
  constructor
  · rintro ⟨hprim, _, haxis⟩
    refine ⟨hprim, isNonLinkingWord_def w ▸ ⟨hw, fun i j hlink ↦ ?_⟩⟩
    obtain ⟨xpi, xmi, hne_i, hxpi, hxmi, hxmi'⟩ := hfp_rot i
    obtain ⟨xpj, xmj, hne_j, hxpj, hxmj, hxmj'⟩ := hfp_rot j
    have hrl :=
      (realLink_iff_min_max hne_i hne_j).mp ((hlink_iff i j hxpi hxmi' hxpj hxmj').mp hlink)
    have hlt_mm : ∀ {a b : ℝ}, a ≠ b → min a b < max a b := fun h ↦ by
      rcases lt_or_gt_of_ne h with h' | h' <;> simp [h'.le, h']
    obtain ⟨z, hzi, hzj⟩ :=
      (semicircle_inter_iff (hlt_mm hne_i) (hlt_mm hne_j)).mpr (Or.inr hrl)
    rw [semicircleEq_min_max,
      ← mem_range_hyperbolicAxis_iff_semicircle (hhyp_rot i) hxmi hxpi] at hzi
    rw [semicircleEq_min_max,
      ← mem_range_hyperbolicAxis_iff_semicircle (hhyp_rot j) hxmj hxpj] at hzj
    obtain ⟨pi, hpi⟩ := hrot_conj i; obtain ⟨pj, hpj⟩ := hrot_conj j
    rw [hax_conj i pi⁻¹ (by simpa [inv_inv] using hpi)] at hzi
    rw [hax_conj j pj⁻¹ (by simpa [inv_inv] using hpj)] at hzj
    obtain ⟨zi, hzi_mem, hzi_eq⟩ := hzi; obtain ⟨zj, hzj_mem, hzj_eq⟩ := hzj
    dsimp only at hzi_eq hzj_eq
    have hinter : (((pj * pi⁻¹ : modularTorusGroup) : PSL(2, ℝ)) •
        Set.range (TauCeti.UpperHalfPlane.geodesicLine
          (TauCeti.UpperHalfPlane.hyperbolicAxis hhyp)) ∩
        Set.range (TauCeti.UpperHalfPlane.geodesicLine
          (TauCeti.UpperHalfPlane.hyperbolicAxis hhyp))).Nonempty :=
      ⟨zj, ⟨zi, hzi_mem, by
        dsimp only
        rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, ← Subgroup.coe_inv, hzi_eq, ← hzj_eq,
          Subgroup.coe_inv, smul_inv_smul]⟩, hzj_mem⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (haxis (pj * pi⁻¹) hinter)
    have hcomm_γ : (pj * pi⁻¹) * γ * (pj * pi⁻¹)⁻¹ = γ := by
      rw [← hn, ← zpow_neg, ← zpow_add_one, ← zpow_add, show n + 1 + -n = 1 by ring, zpow_one]
    have hγij : freeGroupEquivModularTorus (evalFreeWord (w.rotate i)) =
        freeGroupEquivModularTorus (evalFreeWord (w.rotate j)) := by
      rw [← hpi, ← hpj]
      calc pi⁻¹ * γ * pi = pj⁻¹ * ((pj * pi⁻¹) * γ * (pj * pi⁻¹)⁻¹) * pj := by group
        _ = pj⁻¹ * γ * pj := by rw [hcomm_γ]
    have heq_rot : w.rotate i = w.rotate j := by
      have htw := congrArg FreeGroup.toWord (freeGroupEquivModularTorus.injective hγij)
      rwa [toWord_evalFreeWord_of_isCycReduced ((isCycReduced_rotate w i).mpr hw),
        toWord_evalFreeWord_of_isCycReduced ((isCycReduced_rotate w j).mpr hw)] at htw
    have hxp_eq : xpi = xpj := OnePoint.coe_eq_coe.mp (hxpi.symm.trans
      ((attractingFixedPoint_congr (hhyp_rot i) (hhyp_rot j) (by rw [heq_rot])).trans hxpj))
    have hxm_eq : xmi = xmj := OnePoint.coe_eq_coe.mp (hxmi.symm.trans
      ((repellingFixedPoint_congr (hhyp_rot i) (hhyp_rot j) (by rw [heq_rot])).trans hxmj))
    rcases hrl with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> simp [hxp_eq, hxm_eq] at h1
  · rintro ⟨hprim, hnl⟩
    refine ⟨hprim, hhyp, fun g ⟨z, hz1, hz2⟩ ↦ ?_⟩
    obtain ⟨h, hh_mem, hhz⟩ := exists_smul_mem_fundQuad z
    let hG : modularTorusGroup := ⟨h, hh_mem⟩
    have hz1' : (((hG * g : modularTorusGroup) : PSL(2, ℝ)) •
        Set.range (TauCeti.UpperHalfPlane.geodesicLine
          (TauCeti.UpperHalfPlane.hyperbolicAxis hhyp)) ∩ fundQuad).Nonempty := by
      obtain ⟨w1, hw1, rfl⟩ := hz1
      exact ⟨h • ((g : PSL(2, ℝ)) • w1),
        ⟨w1, hw1, by dsimp only; rw [Subgroup.coe_mul, mul_smul]⟩, hhz⟩
    obtain ⟨i, hi⟩ :=
      exists_rotate_of_axis_inter_fundQuad hw hhyp (g := hG) ⟨h • z, ⟨z, hz2, rfl⟩, hhz⟩
    obtain ⟨j, hj⟩ := exists_rotate_of_axis_inter_fundQuad hw hhyp hz1'
    obtain ⟨xpi, xmi, hne_i, hxpi, hxmi, hxmi'⟩ := hfp_rot i
    obtain ⟨xpj, xmj, hne_j, hxpj, hxmj, hxmj'⟩ := hfp_rot j
    have hzi : semicircleEq xmi xpi (h • z) := by
      rw [← mem_range_hyperbolicAxis_iff_semicircle (hhyp_rot i) hxmi hxpi, hax_conj i hG hi]
      exact ⟨z, hz2, rfl⟩
    have hzj : semicircleEq xmj xpj (h • z) := by
      rw [← mem_range_hyperbolicAxis_iff_semicircle (hhyp_rot j) hxmj hxpj,
        hax_conj j (hG * g) hj]
      obtain ⟨w1, hw1, rfl⟩ := hz1
      exact ⟨w1, hw1, by dsimp only; rw [Subgroup.coe_mul, mul_smul]⟩
    have hlt_mm : ∀ {a b : ℝ}, a ≠ b → min a b < max a b := fun h ↦ by
      rcases lt_or_gt_of_ne h with h' | h' <;> simp [h'.le, h']
    have hcases := (semicircle_inter_iff (hlt_mm hne_i) (hlt_mm hne_j)).mp
      ⟨h • z, (semicircleEq_min_max _ _ _).mpr hzi, (semicircleEq_min_max _ _ _).mpr hzj⟩
    have heq_ends : min xmi xpi = min xmj xpj ∧ max xmi xpi = max xmj xpj := by
      rcases hcases with heq | hlinkR | hlinkR
      · exact heq
      · exact absurd ((hlink_iff i j hxpi hxmi' hxpj hxmj').mpr
          ((realLink_iff_min_max hne_i hne_j).mpr (Or.inl hlinkR)))
          ((isNonLinkingWord_def w ▸ hnl).2 i j)
      · exact absurd ((hlink_iff i j hxpi hxmi' hxpj hxmj').mpr
          ((realLink_iff_min_max hne_i hne_j).mpr (Or.inr hlinkR)))
          ((isNonLinkingWord_def w ▸ hnl).2 i j)
    have hpair : xpi = xpj ∨ xpi = xmj := by
      rcases lt_or_gt_of_ne hne_i with hli | hli <;> rcases lt_or_gt_of_ne hne_j with hlj | hlj <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hli.le, hlj.le] at heq_ends
      · exact Or.inl heq_ends.2
      · exact Or.inr heq_ends.2
      · exact Or.inr heq_ends.1
      · exact Or.inl heq_ends.1
    have hci := (isCycReduced_rotate w i).mpr hw; have hcj := (isCycReduced_rotate w j).mpr hw
    have hcj' := (isCycReduced_wordInv _).mpr hcj
    have heq_of_fp : ∀ {u v : List Letter} (hu : IsCycReduced u) (hv : IsCycReduced v)
        (hl : u.length = v.length)
        (hhu : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL u)))
        (hhv : TauCeti.UpperHalfPlane.IsHyperbolic (sl2zToPSL2R (wordSL v))) {xu xv : ℝ},
        TauCeti.UpperHalfPlane.attractingFixedPoint hhu = (xu : OnePoint ℝ) →
        TauCeti.UpperHalfPlane.attractingFixedPoint hhv = (xv : OnePoint ℝ) →
        xu = xv → u = v := fun {u v} hu hv hl hhu hhv {_ _} hxu hxv heq ↦ by
      refine eq_of_forwardRay_eq_of_length_eq hu.ne_nil hv.ne_nil hl ?_
      rcases rayLt_trichotomous (forwardRay u hu.ne_nil) (forwardRay v hv.ne_nil) with h | h | h
      · exact absurd (heq ▸ (rayLt_iff_lt_of_same_len hu hv hl hhu hhv hxu hxv).mp h) (lt_irrefl _)
      · exact h
      · exact absurd (heq ▸ (rayLt_iff_lt_of_same_len hv hu hl.symm hhv hhu hxv hxu).mp h)
          (lt_irrefl _)
    rcases hpair with hpp | hpm
    · have hrot_eq := heq_of_fp hci hcj (by simp) _ _ hxpi hxpj hpp
      have hconj_eq : g * γ * g⁻¹ = γ := by
        have h1 : (hG * g) * γ * (hG * g)⁻¹ = hG * γ * hG⁻¹ := by rw [hj, hi, hrot_eq]
        calc g * γ * g⁻¹ = hG⁻¹ * ((hG * g) * γ * (hG * g)⁻¹) * hG := by group
          _ = γ := by rw [h1]; group
      have hc_eq : freeGroupEquivModularTorus.symm g * evalFreeWord w *
          (freeGroupEquivModularTorus.symm g)⁻¹ = evalFreeWord w :=
        freeGroupEquivModularTorus.injective (by simpa [map_mul, map_inv, γ] using hconj_eq)
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
        (mem_zpowers_of_conj_eq_evalFreeWord hw hprim hc_eq)
      exact Subgroup.mem_zpowers_iff.mpr ⟨n, by
        simpa [map_zpow, γ] using congrArg freeGroupEquivModularTorus hn⟩
    · exfalso
      have hrot_eq := heq_of_fp hci hcj' (by simp) _ _ hxpi hxmj' hpm
      have hconj_inv : g * γ * g⁻¹ = γ⁻¹ := by
        have h1 : (hG * g) * γ * (hG * g)⁻¹ = (hG * γ * hG⁻¹)⁻¹ := by
          rw [hj, hi, hrot_eq, evalFreeWord_wordInv, map_inv, inv_inv]
        calc g * γ * g⁻¹ = hG⁻¹ * ((hG * g) * γ * (hG * g)⁻¹) * hG := by group
          _ = γ⁻¹ := by rw [h1]; group
      exact not_conj_inv_of_isHyperbolic hhyp g hconj_inv

end

end Papers.arxiv_2501_15550
