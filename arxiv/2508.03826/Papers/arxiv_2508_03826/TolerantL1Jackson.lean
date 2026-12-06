module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Analysis.Approximation.ChebyshevJackson
import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis

/-!
# Weighted Chebyshev–Jackson Approximation of `|x - q|`

Polynomial approximation primitives used by the sublinear `O(k / (ε² log k))` finite-domain
tolerant `ℓ₁` identity tester in `Papers.arxiv_2508_03826.TolerantL1`:

- `Papers.arxiv_2508_03826.exists_abs_sub_poly_small`: Chebyshev–Jackson polynomial approximation of
  `x ↦ |x - q|` on `[0, 4 Δ]` (`0 ≤ q ≤ Δ`) with weighted uniform error `≤ 64 √(q Δ) / m` and
  power-basis coefficient bound `|P.coeff j| * (2 Δ)^j ≤ 40 Δ * 6^m`.
- `Papers.arxiv_2508_03826.exists_abs_poly_unit`: Chebyshev–Jackson polynomial approximation of
  `t ↦ |t|` on `[-1, 1]` with error `≤ 16 / m` and coefficient bound `|P.coeff j| ≤ 3 * 3^m`.
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators Polynomial Real
open MeasureTheory Metric Polynomial.Chebyshev Set

public section

section WeightedJacksonApprox

private local instance instFactTwoPiPosApprox : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma max_sub_phi_lipschitz {Δ q : ℝ} (hΔ : 0 < Δ) (hq0 : 0 ≤ q) :
    ∀ θ₁ θ₂ : ℝ,
      |max (q - 2 * Δ * (1 - Real.cos θ₁)) 0 - max (q - 2 * Δ * (1 - Real.cos θ₂)) 0| ≤
        Real.sqrt (4 * q * Δ) * |θ₁ - θ₂| := by
  let f : ℝ → ℝ := fun θ ↦ q - 2 * Δ * (1 - Real.cos θ)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hboth_nonneg : ∀ θ₁ θ₂ : ℝ, 0 ≤ f θ₁ → 0 ≤ f θ₂ →
      |f θ₁ - f θ₂| ≤ Real.sqrt (4 * q * Δ) * |θ₁ - θ₂| := by
    intro θ₁ θ₂ h1 h2
    have hcos_eq : ∀ θ : ℝ, 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := fun θ ↦ by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hid := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    have hsin_bd : ∀ θ : ℝ, 0 ≤ f θ → |Real.sin (θ / 2)| ≤ Real.sqrt (q / (4 * Δ)) := by
      intro θ hθ
      dsimp only [f] at hθ
      rw [hcos_eq] at hθ
      have hsq : (Real.sin (θ / 2)) ^ 2 ≤ q / (4 * Δ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hs1 := hsin_bd θ₁ h1
    have hs2 := hsin_bd θ₂ h2
    have hdiff_f : f θ₁ - f θ₂ =
        4 * Δ * (Real.sin (θ₂ / 2) - Real.sin (θ₁ / 2)) *
          (Real.sin (θ₂ / 2) + Real.sin (θ₁ / 2)) := by
      dsimp only [f]
      rw [hcos_eq θ₁, hcos_eq θ₂]
      ring
    have hsin_lip : |Real.sin (θ₂ / 2) - Real.sin (θ₁ / 2)| ≤ |θ₁ - θ₂| / 2 := by
      have h := Real.abs_sin_sub_sin_le (θ₂ / 2) (θ₁ / 2)
      rw [abs_sub_comm (θ₂ / 2) (θ₁ / 2), ← sub_div, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      exact h
    have hsum_sin : |Real.sin (θ₂ / 2) + Real.sin (θ₁ / 2)| ≤ 2 * Real.sqrt (q / (4 * Δ)) :=
      (abs_add_le _ _).trans (by linarith)
    rw [hdiff_f, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Δ)]
    have hsqrt_eq : 4 * Δ * Real.sqrt (q / (4 * Δ)) = Real.sqrt (4 * q * Δ) := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * q),
        show Real.sqrt (4 * q) = 2 * Real.sqrt q by
          rw [Real.sqrt_mul (by norm_num), h4]]
      have hsqd : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ.le
      have hne : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
      field_simp
      rw [show Real.sqrt Δ ^ 2 = Δ by rw [sq, hsqd]]
      ring
    calc 4 * Δ * |Real.sin (θ₂ / 2) - Real.sin (θ₁ / 2)| *
          |Real.sin (θ₂ / 2) + Real.sin (θ₁ / 2)|
        ≤ 4 * Δ * (|θ₁ - θ₂| / 2) * (2 * Real.sqrt (q / (4 * Δ))) := by gcongr
      _ = (4 * Δ * Real.sqrt (q / (4 * Δ))) * |θ₁ - θ₂| := by ring
      _ = Real.sqrt (4 * q * Δ) * |θ₁ - θ₂| := by rw [hsqrt_eq]
  intro θ₁ θ₂
  by_cases h1 : 0 ≤ f θ₁ <;> by_cases h2 : 0 ≤ f θ₂
  · rw [max_eq_left h1, max_eq_left h2]
    exact hboth_nonneg θ₁ θ₂ h1 h2
  · have h2' : f θ₂ ≤ 0 := le_of_not_ge h2
    rw [max_eq_left h1, max_eq_right h2', sub_zero]
    by_cases hord : θ₁ ≤ θ₂
    · obtain ⟨θ₃, hθ3_mem, hθ3_eq⟩ :=
        intermediate_value_Icc' hord hf_cont.continuousOn ⟨h2', h1⟩
      have hle := hboth_nonneg θ₁ θ₃ h1 (le_of_eq hθ3_eq.symm)
      rw [hθ3_eq, sub_zero] at hle
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rw [abs_of_nonpos (sub_nonpos.mpr hθ3_mem.1), abs_of_nonpos (sub_nonpos.mpr hord)]
      linarith [hθ3_mem.2]
    · have hord' : θ₂ ≤ θ₁ := le_of_not_ge hord
      obtain ⟨θ₃, hθ3_mem, hθ3_eq⟩ :=
        intermediate_value_Icc hord' hf_cont.continuousOn ⟨h2', h1⟩
      have hle := hboth_nonneg θ₁ θ₃ h1 (le_of_eq hθ3_eq.symm)
      rw [hθ3_eq, sub_zero] at hle
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rw [abs_of_nonneg (sub_nonneg.mpr hθ3_mem.2), abs_of_nonneg (sub_nonneg.mpr hord')]
      linarith [hθ3_mem.1]
  · have h1' : f θ₁ ≤ 0 := le_of_not_ge h1
    rw [max_eq_right h1', max_eq_left h2, zero_sub, abs_neg]
    by_cases hord : θ₁ ≤ θ₂
    · obtain ⟨θ₃, hθ3_mem, hθ3_eq⟩ :=
        intermediate_value_Icc hord hf_cont.continuousOn ⟨h1', h2⟩
      have hle := hboth_nonneg θ₂ θ₃ h2 (le_of_eq hθ3_eq.symm)
      rw [hθ3_eq, sub_zero] at hle
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rw [abs_of_nonneg (sub_nonneg.mpr hθ3_mem.2), abs_sub_comm θ₁ θ₂,
        abs_of_nonneg (sub_nonneg.mpr hord)]
      linarith [hθ3_mem.1]
    · have hord' : θ₂ ≤ θ₁ := le_of_not_ge hord
      obtain ⟨θ₃, hθ3_mem, hθ3_eq⟩ :=
        intermediate_value_Icc' hord' hf_cont.continuousOn ⟨h1', h2⟩
      have hle := hboth_nonneg θ₂ θ₃ h2 (le_of_eq hθ3_eq.symm)
      rw [hθ3_eq, sub_zero] at hle
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rw [abs_of_nonpos (sub_nonpos.mpr hθ3_mem.1), abs_sub_comm θ₁ θ₂,
        abs_of_nonpos (sub_nonpos.mpr hord')]
      linarith [hθ3_mem.2]
  · have h1' : f θ₁ ≤ 0 := le_of_not_ge h1
    have h2' : f θ₂ ≤ 0 := le_of_not_ge h2
    rw [max_eq_right h1', max_eq_right h2', sub_self, abs_zero]
    positivity

private lemma fourier_two_pi_add_neg_approx (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * π) k (θ : AddCircle (2 * π)) +
        fourier (T := 2 * π) k ((-θ : ℝ) : AddCircle (2 * π)) =
      ((2 * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  have h1 : 2 * ↑π * Complex.I * ↑k * ↑θ / ↑(2 * π) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    have h2pi : (2 * (π : ℂ)) ≠ 0 := by norm_cast; exact Real.two_pi_pos.ne'
    push_cast; field_simp
  have h2 : 2 * ↑π * Complex.I * ↑k * ↑(-θ) / ↑(2 * π) =
      (((-((k : ℝ) * θ) : ℝ) : ℂ)) * Complex.I := by
    have h2pi : (2 * (π : ℂ)) ≠ 0 := by norm_cast; exact Real.two_pi_pos.ne'
    push_cast; field_simp
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

private lemma sum_Icc_eq_sum_range_approx (m : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-(m : ℤ)) m, f k =
      ∑ r ∈ Finset.range (m + 1), if r = 0 then f 0 else f r + f (-r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmem1 : -((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) m := by simp
    have hmem2 : ((m + 1 : ℕ) : ℤ) ∉ insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) m) := by
      simp; omega
    have hIcc : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert hmem2, Finset.sum_insert hmem1, ih]
    rw [Finset.sum_range_succ (n := m + 1)]
    have hite : (if m + 1 = 0 then f 0 else f ↑(m + 1) + f (-↑(m + 1))) =
        f ↑(m + 1) + f (-↑(m + 1)) := by
      rw [ite_eq_right]
      intro h; omega
    rw [hite]
    ring

private lemma geom_sum_three_le_approx (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), (3 : ℝ) ^ r ≤ (3 / 2 : ℝ) * (3 : ℝ) ^ m := by
  have h := geom_sum_mul (3 : ℝ) (m + 1)
  have h2 : (∑ i ∈ Finset.range (m + 1), (3 : ℝ) ^ i) * 2 = (3 : ℝ) ^ (m + 1) - 1 := by linarith
  rw [pow_succ] at h2
  linarith

private lemma coeff_comp_one_sub_X (p : ℝ[X]) (j : ℕ) :
    |(p.comp (Polynomial.C 1 - Polynomial.X)).coeff j| ≤
      ∑ r ∈ Finset.range (p.natDegree + 1), |p.coeff r| * (Nat.choose r j : ℝ) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  have hcomp : (∑ r ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff r) * Polynomial.X ^ r).comp (Polynomial.C 1 - Polynomial.X) =
      ∑ r ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff r) * (1 - Polynomial.X) ^ r := by
    simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
  rw [hcomp, ← Polynomial.lcoeff_apply, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hpow : (1 - Polynomial.X : ℝ[X]) ^ r =
      ∑ i ∈ Finset.range (r + 1), Polynomial.C ((Nat.choose r i : ℝ) * (-1) ^ i) *
        Polynomial.X ^ i := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_pow, one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hpow, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  by_cases hj : j ∈ Finset.range (r + 1)
  · rw [Finset.sum_eq_single j]
    · simp [abs_mul]
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact absurd hj h
  · rw [Finset.sum_eq_zero]
    · simp [Nat.choose_eq_zero_of_lt (not_lt.mp (Finset.mem_range.not.mp hj))]
    · intro i hi
      have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
      simp [hne]

/-- **Weighted Chebyshev–Jackson Approximation of `|x - q|` on `[0, 4 Δ]`**:
for `Δ > 0`, `0 ≤ q ≤ Δ`, and `m ≥ 1`, there exists `P : ℝ[X]` of degree `≤ m` such that
`| |x - q| - P.eval x | ≤ 64 * √(q * Δ) / m` on `[0, 4 Δ]` and
`|P.coeff j| * (2 * Δ)^j ≤ 40 * Δ * 6^m` for all `j : ℕ`. -/
theorem exists_abs_sub_poly_small {Δ q : ℝ} (hΔ : 0 < Δ) (hq0 : 0 ≤ q) (hqΔ : q ≤ Δ)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ P : ℝ[X], P.natDegree ≤ m ∧
      (∀ x ∈ Set.Icc 0 (4 * Δ), |(|x - q|) - P.eval x| ≤ 64 * Real.sqrt (q * Δ) / (m : ℝ)) ∧
      (∀ j : ℕ, |P.coeff j| * (2 * Δ) ^ j ≤ 40 * Δ * (6 : ℝ) ^ m) := by
  let L : ℝ := Real.sqrt (4 * q * Δ)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  let g : ℝ → ℝ := fun u ↦ max (q - 2 * Δ * (1 - u)) 0
  let G : ℝ → ℂ := fun θ ↦ (g (Real.cos θ) : ℂ)
  have hG_per : Function.Periodic G (2 * π) := fun θ ↦ by simp [G, Real.cos_add_two_pi]
  have hG_cont : Continuous G := by dsimp only [G, g]; fun_prop
  let G_lift : C(AddCircle (2 * π), ℂ) := AddCircle.liftPeriodic G hG_per hG_cont
  have hG_coe : ∀ θ : ℝ, G_lift (θ : AddCircle (2 * π)) = G θ :=
    AddCircle.liftPeriodic_coe G hG_per hG_cont
  have hG_lip : ∀ u v : AddCircle (2 * π), ‖G_lift u - G_lift v‖ ≤ L * dist u v := by
    intro u v
    obtain ⟨θ, rfl⟩ := Quot.exists_rep v
    change ‖G_lift u - G_lift (θ : AddCircle (2 * π))‖ ≤ L * dist u (θ : AddCircle (2 * π))
    obtain ⟨w, hw_coe, hw_norm, _⟩ :=
      AddCircle.exists_coe_eq_and_abs_eq_norm (u - (θ : AddCircle (2 * π)))
    have hu_eq : u = ((θ + w : ℝ) : AddCircle (2 * π)) := by
      rw [AddCircle.coe_add, hw_coe, add_sub_cancel]
    rw [hu_eq, hG_coe, hG_coe]
    dsimp only [G, g]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (max_sub_phi_lipschitz hΔ hq0 (θ + w) θ).trans_eq ?_
    rw [add_sub_cancel_left, hw_norm, dist_eq_norm, AddCircle.coe_add, add_sub_cancel_left, hw_coe]
  have hG_neg : ∀ u : AddCircle (2 * π), G_lift (-u) = G_lift u := by
    intro u
    obtain ⟨θ, rfl⟩ := Quot.exists_rep u
    change G_lift (-(θ : AddCircle (2 * π))) = G_lift (θ : AddCircle (2 * π))
    rw [← AddCircle.coe_neg, hG_coe, hG_coe]
    simp [G, Real.cos_neg]
  have hG_norm : ‖G_lift‖ ≤ q := by
    rw [ContinuousMap.norm_le _ hq0]
    intro u
    obtain ⟨θ, rfl⟩ := Quot.exists_rep u
    change ‖G_lift (θ : AddCircle (2 * π))‖ ≤ q
    rw [hG_coe]
    dsimp only [G, g]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have hcos : 0 ≤ 2 * Δ * (1 - Real.cos θ) := by nlinarith [Real.cos_le_one θ]
    exact max_le (by linarith) hq0
  let N : ℕ := m / 2 + 1
  have hN_one : 1 ≤ N := Nat.le_add_left 1 _
  have hdeg_le : 2 * N - 2 ≤ m := by omega
  let Q : C(AddCircle (2 * π), ℂ) := AddCircle.circleJacksonMean N G_lift
  have hQ_mem : Q ∈ AddCircle.trigPolySubspace (2 * π) m :=
    AddCircle.trigPolySubspace_mono hdeg_le
      (AddCircle.circleJacksonMean_mem_trigPolySubspace (T := 2 * π) hN_one G_lift)
  have hQ_err : ‖G_lift - Q‖ ≤ 16 * L / (m : ℝ) := by
    let δ : ℝ := π / (N : ℝ)
    have hδ : 0 < δ := by positivity
    have hmod : AddCircle.supModulus G_lift δ ≤ L * δ := by
      simpa only [Real.rpow_one] using
        AddCircle.supModulus_le_of_norm_sub_le_mul_dist_rpow zero_le_one hL
          (fun x y ↦ by simpa only [Real.rpow_one] using hG_lip x y) hδ.le
    have hj := AddCircle.norm_sub_circleJacksonMean_le (T := 2 * π) hN_one hδ G_lift
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hconst : 1 + (2 * π) / (Real.sqrt 2 * (N : ℝ) * δ) = 1 + Real.sqrt 2 := by
      dsimp only [δ]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      field_simp [Real.pi_ne_zero, hN_ne, hs2_ne]
      linear_combination -hsq
    have hs2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * N)
    have hdiv_N : L / (N : ℝ) ≤ 2 * L / (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      nlinarith
    calc ‖G_lift - Q‖
        ≤ (1 + (2 * π) / (Real.sqrt 2 * (N : ℝ) * δ)) * AddCircle.supModulus G_lift δ := hj
      _ = (1 + Real.sqrt 2) * AddCircle.supModulus G_lift δ := by rw [hconst]
      _ ≤ (1 + Real.sqrt 2) * (L * δ) := mul_le_mul_of_nonneg_left hmod (by positivity)
      _ = (1 + Real.sqrt 2) * π * (L / (N : ℝ)) := by dsimp only [δ]; ring
      _ ≤ (1 + 3 / 2) * 3.15 * (2 * L / (m : ℝ)) := by gcongr
      _ = ((1 + 3 / 2) * 3.15 * 2) * (L / (m : ℝ)) := by ring
      _ ≤ 16 * (L / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hL hm_pos.le)
      _ = 16 * L / (m : ℝ) := by ring
  have hQ_neg : ∀ u : AddCircle (2 * π), Q (-u) = Q u := by
    intro u
    rw [AddCircle.circleJacksonMean_apply, AddCircle.circleJacksonMean_apply,
      ← integral_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [AddCircle.circleJacksonKernel_neg]
    congr 1
    rw [← hG_neg (u - y)]
    congr 1; abel
  have hQ_norm : ‖Q‖ ≤ q := (AddCircle.norm_circleJacksonMean_le _ G_lift).trans hG_norm
  let α : ℤ → ℂ := fun r ↦ fourierCoeff (⇑Q) r
  have hα_norm : ∀ r : ℤ, ‖α r‖ ≤ q := fun r ↦ by
    dsimp only [α, fourierCoeff]
    refine (norm_integral_le_of_norm_le (integrable_const q)
      (Filter.Eventually.of_forall fun u ↦ ?_)).trans_eq (by simp)
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact (Q.norm_coe_le_norm u).trans hQ_norm
  let a : ℕ → ℝ := fun r ↦ if r = 0 then (α 0).re else (α r).re + (α (-r)).re
  have ha_norm : ∀ r : ℕ, |a r| ≤ 2 * q := fun r ↦ by
    dsimp only [a]
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans ((hα_norm 0).trans (by linarith))
    · exact (abs_add_le _ _).trans (by
        linarith [(Complex.abs_re_le_norm (α r)).trans (hα_norm r),
          (Complex.abs_re_le_norm (α (-r))).trans (hα_norm (-r))])
  have hQ_cos : ∀ θ : ℝ, (Q (θ : AddCircle (2 * π))).re =
      ∑ r ∈ Finset.range (m + 1), a r * Real.cos ((r : ℝ) * θ) := by
    intro θ
    let B := AddCircle.trigPolyBasis (T := 2 * π) m
    have hexp (φ : ℝ) :
        Q (φ : AddCircle (2 * π)) =
          ∑ r ∈ Finset.Icc (-(m : ℤ)) m,
            α r * fourier (T := 2 * π) r (φ : AddCircle (2 * π)) := by
      have h := congrArg
        (fun f : AddCircle.trigPolySubspace (2 * π) m ↦
          (f : C(AddCircle (2 * π), ℂ)) (φ : AddCircle (2 * π)))
        (B.sum_repr ⟨Q, hQ_mem⟩).symm
      rw [Submodule.coe_sum, ContinuousMap.coe_sum, Finset.sum_apply] at h
      refine h.trans ?_
      have hterm :
          (∑ r : Finset.Icc (-(m : ℤ)) m,
            ((B.repr ⟨Q, hQ_mem⟩ r • B r : AddCircle.trigPolySubspace (2 * π) m) :
              C(AddCircle (2 * π), ℂ)) (φ : AddCircle (2 * π))) =
          ∑ r : Finset.Icc (-(m : ℤ)) m,
            α r.1 * fourier (T := 2 * π) r.1 (φ : AddCircle (2 * π)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Submodule.coe_smul, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
          AddCircle.coe_trigPolyBasis, AddCircle.trigPolyBasis_repr_apply]
      exact hterm.trans (Finset.sum_coe_sort (Finset.Icc (-(m : ℤ)) m)
        fun r ↦ α r * fourier (T := 2 * π) r (φ : AddCircle (2 * π)))
    have h2Q : (2 : ℂ) * Q (θ : AddCircle (2 * π)) =
        ∑ r ∈ Finset.Icc (-(m : ℤ)) m, α r * ((2 * Real.cos ((r : ℝ) * θ) : ℝ) : ℂ) := by
      have hsym : Q ((-θ : ℝ) : AddCircle (2 * π)) = Q (θ : AddCircle (2 * π)) := by
        rw [AddCircle.coe_neg]; exact hQ_neg _
      calc (2 : ℂ) * Q (θ : AddCircle (2 * π))
          = Q (θ : AddCircle (2 * π)) + Q ((-θ : ℝ) : AddCircle (2 * π)) := by
            rw [hsym]; ring
        _ = ∑ r ∈ Finset.Icc (-(m : ℤ)) m,
              α r * (fourier (T := 2 * π) r (θ : AddCircle (2 * π)) +
                fourier (T := 2 * π) r ((-θ : ℝ) : AddCircle (2 * π))) := by
              rw [hexp θ, hexp (-θ), ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ r ∈ Finset.Icc (-(m : ℤ)) m, α r * ((2 * Real.cos ((r : ℝ) * θ) : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun r _ ↦ by rw [fourier_two_pi_add_neg_approx]
    have h2Q_re : 2 * (Q (θ : AddCircle (2 * π))).re =
        2 * ∑ r ∈ Finset.Icc (-(m : ℤ)) m, (α r).re * Real.cos ((r : ℝ) * θ) := by
      have h := congrArg Complex.re h2Q
      rw [show ((2 : ℂ) * Q (θ : AddCircle (2 * π))).re = 2 * (Q (θ : AddCircle (2 * π))).re by
        simp, Complex.re_sum] at h
      refine h.trans ((Finset.sum_congr rfl fun r _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm)
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    have hQ_icc : (Q (θ : AddCircle (2 * π))).re =
        ∑ r ∈ Finset.Icc (-(m : ℤ)) m, (α r).re * Real.cos ((r : ℝ) * θ) :=
      mul_left_cancel₀ two_ne_zero h2Q_re
    rw [hQ_icc, sum_Icc_eq_sum_range_approx]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [a]
    split_ifs with hr
    · subst hr; simp
    · rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]; ring
  let Pu : ℝ[X] := ∑ r ∈ Finset.range (m + 1), Polynomial.C (a r) * T ℝ r
  have hPu_deg : Pu.natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range (m + 1)) _ fun r hr ↦ ?_
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_le_of_degree_le (degree_T_le r)).trans hr_le)
  have hPu_coeff : ∀ j : ℕ, |Pu.coeff j| ≤ 3 * q * (3 : ℝ) ^ m := fun j ↦ by
    have hcoeff_eq : Pu.coeff j = ∑ r ∈ Finset.range (m + 1), a r * (T ℝ r).coeff j := by
      dsimp only [Pu]
      rw [← Polynomial.lcoeff_apply, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    rw [hcoeff_eq]
    calc |∑ r ∈ Finset.range (m + 1), a r * (T ℝ r).coeff j|
        ≤ ∑ r ∈ Finset.range (m + 1), |a r| * |(T ℝ r).coeff j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ (abs_mul _ _).le)
      _ ≤ ∑ r ∈ Finset.range (m + 1), (2 * q) * (3 : ℝ) ^ r :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul (ha_norm r)
              (PaperLib.Analysis.Approximation.ChebyshevJackson.abs_coeff_T_le_three_pow r j)
              (abs_nonneg _) (by positivity)
      _ = (2 * q) * ∑ r ∈ Finset.range (m + 1), (3 : ℝ) ^ r := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * q) * ((3 / 2 : ℝ) * (3 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (geom_sum_three_le_approx m) (by positivity)
      _ = 3 * q * (3 : ℝ) ^ m := by ring
  let Py : ℝ[X] := Pu.comp (Polynomial.C 1 - Polynomial.X)
  let P : ℝ[X] :=
    Polynomial.C 2 * Py.comp (Polynomial.C (2 * Δ)⁻¹ * Polynomial.X) +
      Polynomial.X - Polynomial.C q
  have hPy_deg : Py.natDegree ≤ m := by
    have hlin : (Polynomial.C 1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    exact Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ hlin).trans (by simpa using hPu_deg))
  have hP_deg : P.natDegree ≤ m := by
    have hlin : (Polynomial.C (2 * Δ)⁻¹ * Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have h1 : (Polynomial.C 2 * Py.comp (Polynomial.C (2 * Δ)⁻¹ * Polynomial.X)).natDegree ≤ m :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_comp_le.trans
          ((Nat.mul_le_mul_left _ hlin).trans (by simpa using hPy_deg)))
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans
        (max_le h1 (Polynomial.natDegree_X_le.trans hm))) (by simp))
  refine ⟨P, hP_deg, ?_, ?_⟩
  · intro x hx
    set u : ℝ := 1 - x / (2 * Δ)
    have hu : u ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc] at hx ⊢
      have h1 : x / (2 * Δ) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [hx.2]
      have h0 : 0 ≤ x / (2 * Δ) := div_nonneg hx.1 (by positivity)
      refine ⟨by linarith, by linarith⟩
    set θ : ℝ := Real.arccos u
    have hPu_eval : Pu.eval u = (Q (θ : AddCircle (2 * π))).re := by
      dsimp only [Pu]
      rw [← Polynomial.coe_evalRingHom, map_sum, hQ_cos θ]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        eval_T_eq_cos_arccos r hu]
    have hg_eval : g u = (G_lift (θ : AddCircle (2 * π))).re := by
      rw [hG_coe θ]
      dsimp only [G, θ]
      rw [Real.cos_arccos hu.1 hu.2, Complex.ofReal_re]
    have hPy_eval : Py.eval (x / (2 * Δ)) = Pu.eval u := by
      dsimp only [Py, u]
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    have hP_eval : P.eval x = 2 * Pu.eval u + x - q := by
      dsimp only [P]
      rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C, show (2 * Δ)⁻¹ * x = x / (2 * Δ) by ring, hPy_eval]
    have hgu_eq : g u = max (q - x) 0 := by
      dsimp only [g, u]
      have h2 : 2 * Δ * (1 - (1 - x / (2 * Δ))) = x := by
        field_simp
        ring
      rw [h2]
    have habs_eq : |x - q| = 2 * g u + x - q := by
      rw [hgu_eq]
      by_cases hxq : q ≤ x
      · rw [max_eq_right (sub_nonpos.mpr hxq), abs_of_nonneg (sub_nonneg.mpr hxq)]; ring
      · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hxq)),
          abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hxq))]; ring
    rw [habs_eq, hP_eval,
      show 2 * g u + x - q - (2 * Pu.eval u + x - q) = 2 * (g u - Pu.eval u) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hPu_eval, hg_eval, ← Complex.sub_re]
    have hnorm_sub : |(G_lift (θ : AddCircle (2 * π)) - Q (θ : AddCircle (2 * π))).re| ≤
        16 * L / (m : ℝ) :=
      (Complex.abs_re_le_norm _).trans (((G_lift - Q).norm_coe_le_norm _).trans hQ_err)
    have hL_eq : 2 * (16 * L / (m : ℝ)) = 64 * Real.sqrt (q * Δ) / (m : ℝ) := by
      dsimp only [L]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show 4 * q * Δ = 4 * (q * Δ) by ring, Real.sqrt_mul (by norm_num), h4]
      ring
    linarith [hnorm_sub, hL_eq]
  · intro j
    have hPy_coeff : |Py.coeff j| ≤ 6 * Δ * (6 : ℝ) ^ m := by
      refine (coeff_comp_one_sub_X Pu j).trans ?_
      calc ∑ r ∈ Finset.range (Pu.natDegree + 1), |Pu.coeff r| * (Nat.choose r j : ℝ)
          ≤ ∑ r ∈ Finset.range (m + 1), (3 * Δ * (3 : ℝ) ^ m) * (2 : ℝ) ^ r := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.add_le_add_right hPu_deg 1))
              (fun _ _ _ ↦ by positivity)).trans (Finset.sum_le_sum fun r _ ↦ ?_)
            refine mul_le_mul ((hPu_coeff r).trans (by gcongr)) ?_ (Nat.cast_nonneg _)
              (by positivity)
            have hch : Nat.choose r j ≤ 2 ^ r := by
              by_cases hjr : j ≤ r
              · simpa [← Nat.sum_range_choose r] using
                  Finset.single_le_sum (f := fun i ↦ Nat.choose r i)
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjr))
              · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hjr)]
            exact_mod_cast hch
        _ = (3 * Δ * (3 : ℝ) ^ m) * ∑ r ∈ Finset.range (m + 1), (2 : ℝ) ^ r :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (3 * Δ * (3 : ℝ) ^ m) * (2 : ℝ) ^ (m + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h := geom_sum_mul (2 : ℝ) (m + 1)
            linarith
        _ = 6 * Δ * (6 : ℝ) ^ m := by
            rw [pow_succ, show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]; ring
    have hcomp_coeff : (Py.comp (Polynomial.C (2 * Δ)⁻¹ * Polynomial.X)).coeff j =
        Py.coeff j * ((2 * Δ)⁻¹) ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow Py]
      have hcomp : (∑ i ∈ Finset.range (Py.natDegree + 1),
          Polynomial.C (Py.coeff i) * Polynomial.X ^ i).comp
            (Polynomial.C (2 * Δ)⁻¹ * Polynomial.X) =
          ∑ i ∈ Finset.range (Py.natDegree + 1),
            Polynomial.C (Py.coeff i * ((2 * Δ)⁻¹) ^ i) * Polynomial.X ^ i := by
        simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
      rw [hcomp, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hj : j ∈ Finset.range (Py.natDegree + 1)
      · simp [hj]
      · simp [hj, Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp (Finset.mem_range.not.mp hj))]
    have hP_coeff : P.coeff j =
        2 * Py.coeff j * ((2 * Δ)⁻¹) ^ j + (Polynomial.X : ℝ[X]).coeff j -
          (if j = 0 then q else 0) := by
      dsimp only [P]
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, hcomp_coeff,
        Polynomial.coeff_C]
      ring
    rw [hP_coeff]
    have h2Δ_ne : 2 * Δ ≠ 0 := by positivity
    have hcancel : (2 * Δ)⁻¹ ^ j * (2 * Δ) ^ j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ h2Δ_ne, one_pow]
    have h1 : |2 * Py.coeff j * ((2 * Δ)⁻¹) ^ j| * (2 * Δ) ^ j ≤ 12 * Δ * (6 : ℝ) ^ m := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
        abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) hΔ)), mul_assoc, hcancel, mul_one]
      linarith [hPy_coeff]
    have h2 : |(Polynomial.X : ℝ[X]).coeff j - (if j = 0 then q else 0)| * (2 * Δ) ^ j ≤
        2 * Δ := by
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [Polynomial.coeff_X_zero, zero_sub, ↓reduceIte, abs_neg,
          abs_of_nonneg hq0, pow_zero, mul_one]
        linarith
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp [hj0]
        · simp only [Polynomial.coeff_X, Ne.symm hj1, ↓reduceIte, hj0, sub_zero, abs_zero, zero_mul]
          positivity
    have h6m : (1 : ℝ) ≤ (6 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    calc |2 * Py.coeff j * ((2 * Δ)⁻¹) ^ j + (Polynomial.X : ℝ[X]).coeff j -
            (if j = 0 then q else 0)| * (2 * Δ) ^ j
        = |(2 * Py.coeff j * ((2 * Δ)⁻¹) ^ j) +
            ((Polynomial.X : ℝ[X]).coeff j - (if j = 0 then q else 0))| * (2 * Δ) ^ j := by
          ring_nf
      _ ≤ (|2 * Py.coeff j * ((2 * Δ)⁻¹) ^ j| +
            |(Polynomial.X : ℝ[X]).coeff j - (if j = 0 then q else 0)|) * (2 * Δ) ^ j := by
          gcongr; exact abs_add_le _ _
      _ = |2 * Py.coeff j * ((2 * Δ)⁻¹) ^ j| * (2 * Δ) ^ j +
            |(Polynomial.X : ℝ[X]).coeff j - (if j = 0 then q else 0)| * (2 * Δ) ^ j := by
          ring
      _ ≤ 12 * Δ * (6 : ℝ) ^ m + 2 * Δ * (6 : ℝ) ^ m := by nlinarith [h1, h2, h6m]
      _ ≤ 40 * Δ * (6 : ℝ) ^ m := by nlinarith [hΔ, h6m]

/-- Unit-interval Chebyshev–Jackson polynomial approximation of `|t|` on `[-1, 1]`. -/
theorem exists_abs_poly_unit {m : ℕ} (hm : 1 ≤ m) :
    ∃ P : ℝ[X], P.natDegree ≤ m ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |(|t|) - P.eval t| ≤ 16 / (m : ℝ)) ∧
      (∀ j : ℕ, |P.coeff j| ≤ 3 * (3 : ℝ) ^ m) := by
  have hlip : LipschitzOnWith (1 : ℝ).toNNReal (fun t : ℝ ↦ |t|) (Set.Icc (-1) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  obtain ⟨P, hdeg, herr, hcoeff⟩ :=
    PaperLib.Analysis.Approximation.ChebyshevJackson.exists_chebyshevJackson_poly_unit
      zero_le_one hm hlip
  refine ⟨P, hdeg, ?_, ?_⟩
  · intro t ht; simpa using herr t ht
  · intro j; simpa using hcoeff j

end WeightedJacksonApprox

end

end Papers.arxiv_2508_03826
