module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. E. M. Janssen, "Analysis of
   quantities determining the critical inverse temperature in the annealed Potts model with
   Pareto vertex weights", arXiv:2508.21409 (v3), https://arxiv.org/abs/2508.21409. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21409.Homogeneous

/-!
# Small-$(q - 2)$ and Large-$q$ Asymptotics of $T(q) = t_{H,c}'$

Formalization of the small-$(q - 2)$ expansion (`\ref{e140}`, `\ref{e171}`–`\ref{e182}`) and
large-$q$ expansion (`\ref{e142}`, `\ref{e183}`–`\ref{e195}`) in Section 9 of A. J. E. M. Janssen,
*Analysis of quantities determining the critical inverse temperature in the annealed Potts model
with Pareto vertex weights* (`arXiv:2508.21409v3`).
-/

@[expose] public section

open scoped Topology
open Asymptotics Real Set Filter

namespace Papers.arxiv_2508_21409

private lemma nonneg_on_Icc_of_deriv {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf0 : 0 ≤ f 0)
    (hd : ∀ x ∈ Icc 0 b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Ioo 0 b, 0 ≤ f' x) :
    ∀ x ∈ Icc 0 b, 0 ≤ f x := by
  have hmono : MonotoneOn f (Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hd x (interior_subset hx)).deriv]
        rw [interior_Icc] at hx
        exact hf' x hx)
  intro x hx; linarith [hmono ⟨le_rfl, hb⟩ hx hx.1]

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := 1) (n := 3) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    one_pow, Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at hb
  norm_num at hb; rw [abs_le] at hb; linarith

private lemma exp_taylor5_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    0 ≤ Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) ∧
      Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) ≤
        (1 / 80) * x ^ 6 := by
  constructor
  · have hsum := Real.sum_le_exp_of_nonneg hx0 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum; linarith
  · let r0 : ℝ → ℝ := fun u ↦ 9 - Real.exp u
    let r1 : ℝ → ℝ := fun u ↦ 9 * u - (Real.exp u - 1)
    let r2 : ℝ → ℝ := fun u ↦ (9 / 2) * u ^ 2 - (Real.exp u - 1 - u)
    let r3 : ℝ → ℝ := fun u ↦ (3 / 2) * u ^ 3 - (Real.exp u - 1 - u - u ^ 2 / 2)
    let r4 : ℝ → ℝ := fun u ↦ (3 / 8) * u ^ 4 - (Real.exp u - 1 - u - u ^ 2 / 2 - u ^ 3 / 6)
    let r5 : ℝ → ℝ := fun u ↦
      (3 / 40) * u ^ 5 - (Real.exp u - 1 - u - u ^ 2 / 2 - u ^ 3 / 6 - u ^ 4 / 24)
    let r6 : ℝ → ℝ := fun u ↦
      (1 / 80) * u ^ 6 -
        (Real.exp u - 1 - u - u ^ 2 / 2 - u ^ 3 / 6 - u ^ 4 / 24 - u ^ 5 / 120)
    have hr0 : ∀ u ∈ Icc (0 : ℝ) 2, 0 ≤ r0 u := fun u hu ↦ by
      have h1 : Real.exp u ≤ Real.exp 2 := Real.exp_le_exp.mpr hu.2
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 : Real.exp 1 < 3 := exp_one_lt_three
      have h4 : 0 < Real.exp 1 := Real.exp_pos 1
      dsimp [r0]; nlinarith
    have hr1 : ∀ u ∈ Icc (0 : ℝ) 2, 0 ≤ r1 u :=
      nonneg_on_Icc_of_deriv (by norm_num) (by simp [r1])
        (fun u _ ↦ (((hasDerivAt_id u).const_mul 9).sub
          ((Real.hasDerivAt_exp u).sub_const 1)).congr_deriv (by dsimp [r0]; ring))
        (fun u hu ↦ hr0 u (Ioo_subset_Icc_self hu))
    have hr2 : ∀ u ∈ Icc (0 : ℝ) 2, 0 ≤ r2 u :=
      nonneg_on_Icc_of_deriv (by norm_num) (by simp [r2])
        (fun u _ ↦ (((hasDerivAt_pow 2 u).const_mul (9 / 2)).sub
          (((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u))).congr_deriv
          (by dsimp [r1]; ring))
        (fun u hu ↦ hr1 u (Ioo_subset_Icc_self hu))
    have hr3 : ∀ u ∈ Icc (0 : ℝ) 2, 0 ≤ r3 u :=
      nonneg_on_Icc_of_deriv (by norm_num) (by simp [r3])
        (fun u _ ↦ (((hasDerivAt_pow 3 u).const_mul (3 / 2)).sub
          ((((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)).sub
            ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv (by dsimp [r2]; ring))
        (fun u hu ↦ hr2 u (Ioo_subset_Icc_self hu))
    have hr4 : ∀ u ∈ Icc (0 : ℝ) 2, 0 ≤ r4 u :=
      nonneg_on_Icc_of_deriv (by norm_num) (by simp [r4])
        (fun u _ ↦ (((hasDerivAt_pow 4 u).const_mul (3 / 8)).sub
          (((((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)).sub
            ((hasDerivAt_pow 2 u).div_const 2)).sub
              ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv (by dsimp [r3]; ring))
        (fun u hu ↦ hr3 u (Ioo_subset_Icc_self hu))
    have hr5 : ∀ u ∈ Icc (0 : ℝ) 2, 0 ≤ r5 u :=
      nonneg_on_Icc_of_deriv (by norm_num) (by simp [r5])
        (fun u _ ↦ (((hasDerivAt_pow 5 u).const_mul (3 / 40)).sub
          ((((((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)).sub
            ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)).sub
              ((hasDerivAt_pow 4 u).div_const 24))).congr_deriv (by dsimp [r4]; ring))
        (fun u hu ↦ hr4 u (Ioo_subset_Icc_self hu))
    have hr6 : ∀ u ∈ Icc (0 : ℝ) 2, 0 ≤ r6 u :=
      nonneg_on_Icc_of_deriv (by norm_num) (by simp [r6])
        (fun u _ ↦ (((hasDerivAt_pow 6 u).const_mul (1 / 80)).sub
          (((((((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)).sub
            ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)).sub
              ((hasDerivAt_pow 4 u).div_const 24)).sub
                ((hasDerivAt_pow 5 u).div_const 120))).congr_deriv (by dsimp [r5]; ring))
        (fun u hu ↦ hr5 u (Ioo_subset_Icc_self hu))
    have hres := hr6 x ⟨hx0, hx2⟩; dsimp [r6] at hres; linarith

private noncomputable def homogQPolyTaylor5 (v t : ℝ) : ℝ :=
  -(1 / 2) * v * t ^ 2 + (1 / 3 - (1 / 3) * v) * t ^ 3 +
    (1 / 3 - (1 / 8) * v) * t ^ 4 + (11 / 60 - (1 / 30) * v) * t ^ 5

private lemma mul_homogQPoly_approx {v t : ℝ} (hv0 : 0 < v) (hv_small : v < 1 / 10 ^ 16)
    (ht0 : 0 ≤ t) (ht_le : t ≤ 3 * v) :
    |((2 + v) * homogQPoly (2 + v) t) - homogQPolyTaylor5 v t| ≤ 700 * v ^ 6 := by
  have hv_le1 : v ≤ 1 := by linarith
  have ht2 : t ≤ 2 := by linarith
  have h2t2 : 2 * t ≤ 2 := by linarith
  obtain ⟨he1_lo, he1_hi⟩ := exp_taylor5_bounds ht0 ht2
  obtain ⟨he2_lo, he2_hi⟩ := exp_taylor5_bounds (by linarith : 0 ≤ 2 * t) h2t2
  set E1 : ℝ := Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)
  set E2 : ℝ := Real.exp (2 * t) -
    (1 + 2 * t + (2 * t) ^ 2 / 2 + (2 * t) ^ 3 / 6 + (2 * t) ^ 4 / 24 + (2 * t) ^ 5 / 120)
  have hq_ne : 2 + v ≠ 0 := by linarith
  have hexp2 : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; norm_num
  have hid : (2 + v) * homogQPoly (2 + v) t - homogQPolyTaylor5 v t =
      E2 - (-v + (2 + v) * t) * E1 - ((1 / 60) * t ^ 6 + (1 / 120) * v * t ^ 6) := by
    rw [homogQPoly_def]
    have hmul : (2 + v) * ((1 / (2 + v)) * (Real.exp t - 1) ^ 2 - (t - 1) * Real.exp t - 1) =
        Real.exp t ^ 2 - (-v + (2 + v) * t) * Real.exp t - (1 + v) := by
      field_simp; ring
    rw [hmul, hexp2]
    have hexp_eq :
        Real.exp t = E1 + (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) := by
      dsimp [E1]; ring
    have hexp2_eq : Real.exp (2 * t) = E2 +
        (1 + 2 * t + (2 * t) ^ 2 / 2 + (2 * t) ^ 3 / 6 + (2 * t) ^ 4 / 24 + (2 * t) ^ 5 / 120) := by
      dsimp [E2]; ring
    rw [hexp_eq, hexp2_eq]; dsimp [homogQPolyTaylor5]; ring
  have ht6 : t ^ 6 ≤ 729 * v ^ 6 := by
    calc t ^ 6 ≤ (3 * v) ^ 6 := pow_le_pow_left₀ ht0 ht_le 6
      _ = 729 * v ^ 6 := by ring
  have hv6_nonneg : 0 ≤ v ^ 6 := pow_nonneg hv0.le 6
  have hE2_le : E2 ≤ (2916 / 5) * v ^ 6 := by
    have : E2 ≤ (1 / 80) * (2 * t) ^ 6 := he2_hi
    linarith [show (1 / 80) * (2 * t) ^ 6 = (4 / 5) * t ^ 6 by ring]
  have hfac_abs : |-v + (2 + v) * t| ≤ 10 * v := by
    rw [abs_le]; constructor <;> nlinarith
  have hE1_prod : |-v + (2 + v) * t| * E1 ≤ (729 / 8) * v ^ 6 := by
    calc |-v + (2 + v) * t| * E1 ≤ (10 * v) * ((1 / 80) * t ^ 6) :=
          mul_le_mul hfac_abs he1_hi he1_lo (by positivity)
      _ ≤ (10 * 1) * ((1 / 80) * (729 * v ^ 6)) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      _ = (729 / 8) * v ^ 6 := by ring
  have hE1_abs : |(-v + (2 + v) * t) * E1| ≤ (729 / 8) * v ^ 6 := by
    rwa [abs_mul, abs_of_nonneg he1_lo]
  have ht6_rem : 0 ≤ (1 / 60) * t ^ 6 + (1 / 120) * v * t ^ 6 ∧
      (1 / 60) * t ^ 6 + (1 / 120) * v * t ^ 6 ≤ (729 / 40) * v ^ 6 := by
    have ht6_0 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
    have hvt6_le : v * t ^ 6 ≤ 1 * (729 * v ^ 6) :=
      mul_le_mul hv_le1 ht6 ht6_0 zero_le_one
    refine ⟨by positivity, ?_⟩
    linarith
  rw [hid, abs_le]; constructor <;> linarith [abs_le.mp hE1_abs]

private lemma homogQPolyTaylor5_eval_bounds {v : ℝ} (hv0 : 0 < v) (hv_small : v < 1 / 10 ^ 16) :
    740 * v ^ 6 ≤
        homogQPolyTaylor5 v
          ((3 / 2) * v - (3 / 4) * v ^ 2 + (39 / 80) * v ^ 3 + 1000 * v ^ 4) ∧
      homogQPolyTaylor5 v
          ((3 / 2) * v - (3 / 4) * v ^ 2 + (39 / 80) * v ^ 3 - 1000 * v ^ 4) ≤
        -740 * v ^ 6 := by
  have hv_le1 : v ≤ 1 := by linarith
  have hv6_nonneg : 0 ≤ v ^ 6 := pow_nonneg hv0.le 6
  have hpow_le : ∀ n : ℕ, 0 ≤ v ^ (n + 7) ∧ v ^ (n + 7) ≤ (1 / 10 ^ 16) * v ^ 6 :=
    fun n ↦ by
    have hvn : v ^ n ≤ 1 := pow_le_one₀ hv0.le hv_le1
    refine ⟨pow_nonneg hv0.le _, ?_⟩
    calc v ^ (n + 7) = (v ^ n * v) * v ^ 6 := by ring
      _ ≤ (1 * (1 / 10 ^ 16)) * v ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hvn hv_small.le hv0.le zero_le_one) hv6_nonneg
      _ = (1 / 10 ^ 16) * v ^ 6 := by ring
  have hterm {c : ℝ} {m : ℕ} (hc1 : -(10 ^ 15) ≤ c) (hc2 : c ≤ 10 ^ 15) :
      -(1 / 10) * v ^ 6 ≤ c * v ^ (m + 7) ∧ c * v ^ (m + 7) ≤ (1 / 10) * v ^ 6 := by
    obtain ⟨h0, h1⟩ := hpow_le m
    constructor <;> nlinarith
  have p0 := hterm (c := 19256799 / 25600) (m := 0) (by norm_num) (by norm_num)
  have p1 := hterm (c := -335931 / 25600) (m := 1) (by norm_num) (by norm_num)
  have p2 := hterm (c := 510677377883 / 512000) (m := 2) (by norm_num) (by norm_num)
  have p3 := hterm (c := 462394539873 / 204800) (m := 3) (by norm_num) (by norm_num)
  have p4 := hterm (c := 5029525130391 / 4096000) (m := 4) (by norm_num) (by norm_num)
  have p5 := hterm (c := 40327403056662871 / 122880000) (m := 5) (by norm_num) (by norm_num)
  have p6 := hterm (c := 164761600436016781 / 98304000) (m := 6) (by norm_num) (by norm_num)
  have p7 := hterm (c := 62056794981594473 / 26214400) (m := 7) (by norm_num) (by norm_num)
  have p8 := hterm (c := -252016882033286489737 / 65536000000) (m := 8)
    (by norm_num) (by norm_num)
  have p9 := hterm (c := 33182561639584103975801 / 98304000000) (m := 9)
    (by norm_num) (by norm_num)
  have p10 := hterm (c := 102234912001068853 / 81920) (m := 10) (by norm_num) (by norm_num)
  have p11 := hterm (c := -59956517471625 / 64) (m := 11) (by norm_num) (by norm_num)
  have p12 := hterm (c := 571795781250 / 1) (m := 12) (by norm_num) (by norm_num)
  have p13 := hterm (c := 549756250000000 / 3) (m := 13) (by norm_num) (by norm_num)
  have p14 := hterm (c := -100000000000000 / 3) (m := 14) (by norm_num) (by norm_num)
  have m0 := hterm (c := -19143201 / 25600) (m := 0) (by norm_num) (by norm_num)
  have m1 := hterm (c := 144069 / 25600) (m := 1) (by norm_num) (by norm_num)
  have m2 := hterm (c := 513326977883 / 512000) (m := 2) (by norm_num) (by norm_num)
  have m3 := hterm (c := 459204075873 / 204800) (m := 3) (by norm_num) (by norm_num)
  have m4 := hterm (c := 5108091530391 / 4096000) (m := 4) (by norm_num) (by norm_num)
  have m5 := hterm (c := -41594603280937129 / 122880000) (m := 5) (by norm_num) (by norm_num)
  have m6 := hterm (c := -162917478774991219 / 98304000) (m := 6) (by norm_num) (by norm_num)
  have m7 := hterm (c := -62461709161509527 / 26214400) (m := 7) (by norm_num) (by norm_num)
  have m8 := hterm (c := 252610392434873510263 / 65536000000) (m := 8)
    (by norm_num) (by norm_num)
  have m9 := hterm (c := 32353121618015715575801 / 98304000000) (m := 9)
    (by norm_num) (by norm_num)
  have m10 := hterm (c := 102565152002611147 / 81920) (m := 10) (by norm_num) (by norm_num)
  have m11 := hterm (c := -60043487471625 / 64) (m := 11) (by norm_num) (by norm_num)
  have m12 := hterm (c := 571954218750 / 1) (m := 12) (by norm_num) (by norm_num)
  have m13 := hterm (c := -550243750000000 / 3) (m := 13) (by norm_num) (by norm_num)
  have m14 := hterm (c := 100000000000000 / 3) (m := 14) (by norm_num) (by norm_num)
  have hplus : homogQPolyTaylor5 v
      ((3 / 2) * v - (3 / 4) * v ^ 2 + (39 / 80) * v ^ 3 + 1000 * v ^ 4) =
      (959289 / 1280) * v ^ 6 + (19256799 / 25600) * v ^ (0 + 7) +
      (-335931 / 25600) * v ^ (1 + 7) + (510677377883 / 512000) * v ^ (2 + 7) +
      (462394539873 / 204800) * v ^ (3 + 7) + (5029525130391 / 4096000) * v ^ (4 + 7) +
      (40327403056662871 / 122880000) * v ^ (5 + 7) +
      (164761600436016781 / 98304000) * v ^ (6 + 7) +
      (62056794981594473 / 26214400) * v ^ (7 + 7) +
      (-252016882033286489737 / 65536000000) * v ^ (8 + 7) +
      (33182561639584103975801 / 98304000000) * v ^ (9 + 7) +
      (102234912001068853 / 81920) * v ^ (10 + 7) + (-59956517471625 / 64) * v ^ (11 + 7) +
      (571795781250 / 1) * v ^ (12 + 7) + (549756250000000 / 3) * v ^ (13 + 7) +
      (-100000000000000 / 3) * v ^ (14 + 7) := by
    dsimp [homogQPolyTaylor5]; ring
  have hminus : homogQPolyTaylor5 v
      ((3 / 2) * v - (3 / 4) * v ^ 2 + (39 / 80) * v ^ 3 - 1000 * v ^ 4) =
      (-960711 / 1280) * v ^ 6 + (-19143201 / 25600) * v ^ (0 + 7) +
      (144069 / 25600) * v ^ (1 + 7) + (513326977883 / 512000) * v ^ (2 + 7) +
      (459204075873 / 204800) * v ^ (3 + 7) + (5108091530391 / 4096000) * v ^ (4 + 7) +
      (-41594603280937129 / 122880000) * v ^ (5 + 7) +
      (-162917478774991219 / 98304000) * v ^ (6 + 7) +
      (-62461709161509527 / 26214400) * v ^ (7 + 7) +
      (252610392434873510263 / 65536000000) * v ^ (8 + 7) +
      (32353121618015715575801 / 98304000000) * v ^ (9 + 7) +
      (102565152002611147 / 81920) * v ^ (10 + 7) + (-60043487471625 / 64) * v ^ (11 + 7) +
      (571954218750 / 1) * v ^ (12 + 7) + (-550243750000000 / 3) * v ^ (13 + 7) +
      (100000000000000 / 3) * v ^ (14 + 7) := by
    dsimp [homogQPolyTaylor5]; ring
  rw [hplus, hminus]
  constructor <;> linarith

/-- Small-$(q - 2)$ three-term asymptotic expansion of $T(q) = t_{H,c}'$ (`\ref{e140}`,
`\ref{e171}`–`\ref{e182}`):
$$T(q) = \frac{3}{2}(q - 2) - \frac{3}{4}(q - 2)^2 + \frac{39}{80}(q - 2)^3 + O((q - 2)^4)
\quad (q \downarrow 2).$$ -/
theorem homogCriticalTempPrime_small_q :
    (fun q : ℝ ↦ homogCriticalTempPrime q -
      ((3 / 2) * (q - 2) - (3 / 4) * (q - 2) ^ 2 + (39 / 80) * (q - 2) ^ 3))
      =O[𝓝[>] 2] fun q : ℝ ↦ (q - 2) ^ 4 := by
  rw [isBigO_iff]; refine ⟨1000, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (2 : ℝ) < 2 + 1 / 10 ^ 16))] with q hq1 hq2
  have hq : 2 < q := mem_Ioi.mp hq1
  have hq_hi : q < 2 + 1 / 10 ^ 16 := mem_Iio.mp hq2
  set v : ℝ := q - 2
  have hv0 : 0 < v := by dsimp [v]; linarith
  have hv_small : v < 1 / 10 ^ 16 := by dsimp [v]; linarith
  have hv_le1 : v ≤ 1 := by linarith
  have hq_eq : q = 2 + v := by dsimp [v]; ring
  set t0 : ℝ := (3 / 2) * v - (3 / 4) * v ^ 2 + (39 / 80) * v ^ 3
  set t_plus : ℝ := t0 + 1000 * v ^ 4
  set t_minus : ℝ := t0 - 1000 * v ^ 4
  have hv2_le : v ^ 2 ≤ v := by nlinarith
  have hv4_le : 1000 * v ^ 4 ≤ v := by
    have hv3 : v ^ 3 ≤ 1 / 10 ^ 16 := by
      calc v ^ 3 = v ^ 2 * v := by ring
        _ ≤ 1 * (1 / 10 ^ 16) :=
            mul_le_mul (pow_le_one₀ hv0.le hv_le1) hv_small.le hv0.le zero_le_one
        _ = 1 / 10 ^ 16 := one_mul _
    calc 1000 * v ^ 4 = (1000 * v ^ 3) * v := by ring
      _ ≤ (1000 * (1 / 10 ^ 16)) * v := by nlinarith
      _ ≤ 1 * v := by linarith
      _ = v := one_mul _
  have ht_minus_pos : 0 < t_minus := by
    dsimp [t_minus, t0]; nlinarith [pow_nonneg hv0.le 3]
  have ht_plus_pos : 0 < t_plus := by
    have : 0 < v ^ 4 := pow_pos hv0 4; dsimp [t_minus, t_plus] at ht_minus_pos ⊢; linarith
  have ht_plus_le : t_plus ≤ 3 * v := by
    dsimp [t_plus, t0]; nlinarith [sq_nonneg v]
  obtain ⟨hT_hi, hT_lo⟩ := homogQPolyTaylor5_eval_bounds hv0 hv_small
  have hap_plus := abs_le.mp (mul_homogQPoly_approx hv0 hv_small ht_plus_pos.le ht_plus_le)
  have hap_minus := abs_le.mp (mul_homogQPoly_approx hv0 hv_small ht_minus_pos.le (by
    have : 0 ≤ v ^ 4 := pow_nonneg hv0.le 4; dsimp [t_minus, t_plus] at ht_plus_le ⊢; linarith))
  have hv6_pos : 0 < v ^ 6 := pow_pos hv0 6
  have hq_pos : 0 < q := by linarith
  have hQ_plus : 0 < homogQPoly q t_plus := by
    rw [hq_eq] at hq_pos ⊢
    exact pos_of_mul_pos_right (by linarith : 0 < (2 + v) * homogQPoly (2 + v) t_plus) hq_pos.le
  have hQ_minus : homogQPoly q t_minus < 0 := by
    rw [hq_eq] at hq_pos ⊢
    exact neg_of_mul_neg_right (by linarith : (2 + v) * homogQPoly (2 + v) t_minus < 0) hq_pos.le
  have hT_lt : homogCriticalTempPrime q < t_plus :=
    (homogQPoly_pos_iff hq (lt_trans ht_minus_pos (by
      have : 0 < v ^ 4 := pow_pos hv0 4; dsimp [t_minus, t_plus]; linarith))).mp hQ_plus
  have hT_gt : t_minus < homogCriticalTempPrime q :=
    (homogQPoly_neg_iff hq ht_minus_pos).mp hQ_minus
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hv0.le 4), abs_le]
  dsimp [t_minus, t_plus] at hT_gt hT_lt
  constructor <;> linarith

/-- Large-$q$ two-term asymptotic expansion of $T(q) = t_{H,c}'$ (`\ref{e142}`,
`\ref{e183}`–`\ref{e195}`):
$$T(q) = \ln q + \ln \ln(q / e) + O\!\left(\frac{\ln \ln(q / e)}{\ln(q / e)}\right)
\quad (q \to \infty).$$ -/
theorem homogCriticalTempPrime_large_q :
    (fun q : ℝ ↦ homogCriticalTempPrime q -
      (Real.log q + Real.log (Real.log (q / Real.exp 1))))
      =O[atTop] fun q : ℝ ↦
        Real.log (Real.log (q / Real.exp 1)) / Real.log (q / Real.exp 1) := by
  rw [isBigO_iff]; refine ⟨2, ?_⟩
  have hL_lim : Tendsto (fun q : ℝ ↦ Real.log (q / Real.exp 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_id.atTop_mul_const (inv_pos.mpr (Real.exp_pos 1)))
  filter_upwards [hL_lim.eventually_ge_atTop (10 : ℝ),
    eventually_gt_atTop (Real.exp 1)] with q hL_ge hq_gt_e
  set L : ℝ := Real.log (q / Real.exp 1)
  have hL_pos : 0 < L := by linarith
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1_ge2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq_eq : q = Real.exp (L + 1) := by
    have h1 : q / Real.exp 1 = Real.exp L :=
      (Real.exp_log (div_pos (lt_trans he1_pos hq_gt_e) he1_pos)).symm
    rw [Real.exp_add, ← h1, div_mul_cancel₀ _ he1_pos.ne']
  have hq_gt2 : 2 < q := by
    rw [hq_eq, Real.exp_add]
    have : 1 + L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    nlinarith [Real.exp_pos L]
  have hq_pos : 0 < q := by linarith
  have hlogq : Real.log q = L + 1 := by rw [hq_eq, Real.log_exp]
  set M : ℝ := Real.log L
  have hM_gt2 : 2 < M := by
    rw [show M = Real.log L from rfl, Real.lt_log_iff_exp_lt hL_pos]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp 1 < 3 := exp_one_lt_three
    nlinarith
  have hM_lt_L : M < L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
  set t0 : ℝ := Real.log q + M
  set t_hi : ℝ := t0 + 2 * (M / L)
  have ht0_pos : 0 < t0 := by dsimp [t0]; linarith
  have hML_pos : 0 < M / L := div_pos (by linarith) hL_pos
  have ht_hi_pos : 0 < t_hi := by dsimp [t_hi]; linarith
  have hexp_t0 : Real.exp t0 = q * L := by
    dsimp [t0, M]; rw [Real.exp_add, Real.exp_log hq_pos, Real.exp_log hL_pos]
  have hQ_t0 : homogQPoly q t0 < 0 := by
    rw [homogQPoly_def, hexp_t0]
    have h1 : (1 / q) * (q * L - 1) ^ 2 - (t0 - 1) * (q * L) - 1 =
        -q * L * M - 2 * L - (1 - 1 / q) := by
      dsimp [t0]; rw [hlogq]; field_simp; ring
    rw [h1]
    have h2 : 0 < q * L * M := by positivity
    have h3 : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one hq_pos]; linarith
    linarith
  set E : ℝ := Real.exp (2 * (M / L))
  have hE_ge : 1 + 2 * (M / L) ≤ E := by dsimp [E]; linarith [Real.add_one_le_exp (2 * (M / L))]
  have hLE_ge : L + 2 * M ≤ L * E := by
    calc L + 2 * M = L * (1 + 2 * (M / L)) := by field_simp
      _ ≤ L * E := mul_le_mul_of_nonneg_left hE_ge hL_pos.le
  have hexp_thi : Real.exp t_hi = q * (L * E) := by
    dsimp [t_hi, E]; rw [Real.exp_add, hexp_t0]; ring
  have hQ_thi : 0 < homogQPoly q t_hi := by
    rw [homogQPoly_def, hexp_thi]
    have h1 : (1 / q) * (q * (L * E) - 1) ^ 2 - (t_hi - 1) * (q * (L * E)) - 1 =
        q * (L * E) * (L * E - (L + M + 2 * (M / L)) - 2 / q) - (1 - 1 / q) := by
      dsimp [t_hi, t0]; rw [hlogq]; field_simp; ring
    rw [h1]
    have h2L : 2 * (M / L) ≤ M / 5 := by
      have : M / L ≤ M / 10 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hL_ge
      linarith
    have h2q : 2 / q ≤ 1 := by rw [div_le_one hq_pos]; linarith
    have hbr : 3 / 5 ≤ L * E - (L + M + 2 * (M / L)) - 2 / q := by linarith
    have hE_pos : 0 < E := Real.exp_pos _
    have hLE_gt : 10 ≤ L * E := by nlinarith
    have hqLE : 20 ≤ q * (L * E) := by nlinarith
    have hprod : 12 ≤ q * (L * E) * (L * E - (L + M + 2 * (M / L)) - 2 / q) := by nlinarith
    have hsub1 : 1 - 1 / q ≤ 1 := sub_le_self 1 (by positivity)
    linarith
  have hT_gt : t0 < homogCriticalTempPrime q := (homogQPoly_neg_iff hq_gt2 ht0_pos).mp hQ_t0
  have hT_lt : homogCriticalTempPrime q < t_hi := (homogQPoly_pos_iff hq_gt2 ht_hi_pos).mp hQ_thi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hML_pos.le, abs_le]
  dsimp [t0, t_hi] at hT_gt hT_lt
  constructor <;> linarith

end Papers.arxiv_2508_21409
