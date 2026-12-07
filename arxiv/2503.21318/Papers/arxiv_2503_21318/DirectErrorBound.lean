module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabia Bayer, Remco I. Leine, "Explicit
   error bounds and guaranteed convergence of the Koopman-Hill projection stability method for
   linear time-periodic dynamics", arXiv:2503.21318v2, https://arxiv.org/abs/2503.21318, DOI:
   https://doi.org/10.1007/s00332-026-10287-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2503_21318.FundMatSeries

/-!
# Direct Koopman-Hill Error Bound and Convergence

Formalizes the truncation error series (`\label{eq:conv:E_def}`), the closed-form exponential error
bound (`\label{eq:conv:bound}`), convergence as the truncation order tends to infinity, and the
minimum truncation order formula (`\label{eq:conv:Nmin}`) for the direct Koopman-Hill projection
(`arXiv:2503.21318v2`, Section 3). Also provides parameterized tail-subtraction and inner-rhombus
bounding lemmas (`dysonSeriesLeft_sub_tsum_subtype`, `tsum_compl_rhombus_lpOp_le`) for reuse by
the subharmonic error analysis.

## Main declarations

* **Parameterized tail subtraction and inner-rhombus bound**:
  `summable_norm_lpOp_sigma_subtype`, `summable_sigma_subtype`, `summable_tsum_subtype`,
  `dysonSeriesLeft_sub_tsum_subtype`, `tsum_compl_rhombus_lpOp_le`.
* **Direct error series (`\label{eq:conv:E_def}`)**:
  `mem_eligibleSet_zero_of_sum_natAbs_le`, `dysonSeriesLeft_sub_directKoopmanHill_eq_tsum`.
* **Direct error bound, convergence, and minimum order (`\label{thm:proof:error}`,
  `\label{eq:conv:bound}`, `\label{eq:conv:Nmin}`)**:
  `norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le`,
  `tendsto_lpOp_dysonSeriesLeft_sub_directKoopmanHill`, `directOrderMin`, `directOrderMin_def`,
  `rhombus_bound_le_of_directOrderMin_le`, `dysonSeriesLeft_sub_directKoopmanHill_zero`,
  `norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_zero_le`,
  `norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le_of_directOrderMin_le`.

## Source correspondence

* `main.tex`:
  `\label{eq:conv:E_def}` (L480--L482),
  `\label{thm:proof:error}` (L484--L493),
  `\label{eq:conv:bound}` (L486--L488),
  `\label{eq:conv:Nmin}` (L490--L492),
  and the counting/remainder steps L496--L556.

-/

@[expose] public section

namespace Papers.arxiv_2503_21318

open Filter
open scoped Matrix Matrix.Norms.Operator Finset Topology ENNReal

/-! ### Parameterized series tail subtraction and inner-rhombus bound -/

section ParameterizedTail

private lemma natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]

private lemma norm_lpOp_scalarFactor_smul_fourierProd_decay_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {n : ℕ} {ω a b : ℝ} (ha : 0 < a) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {m : ℕ} (hm : 1 ≤ m) (t : ℝ) (q : Fin m → ℤ) :
    ‖lpOp p (scalarFactor m ω t q • fourierProd Jc q)‖ ≤
      (|a * t| ^ m / (m.factorial : ℝ)) * (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs) := by
  rw [lpOp_smul, norm_smul]
  have hfp : ‖lpOp p (fourierProd Jc q)‖ ≤
      a ^ m * (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs) := by
    refine (norm_lpOp_fourierProd_le p Jc q).trans ?_
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hdecay (q k))).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    have hsum : ∑ k : Fin m, -b * |(q k : ℝ)| =
        ((∑ k : Fin m, (q k).natAbs : ℕ) : ℝ) * (-b) := by
      rw [← Finset.mul_sum]
      have hcast : ∑ k : Fin m, |(q k : ℝ)| = ((∑ k : Fin m, (q k).natAbs : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (natAbs_cast_real (q k)).symm
      rw [hcast, mul_comm]
    rw [hsum, Real.exp_nat_mul]
  refine (mul_le_mul (norm_scalarFactor_le hm ω t q) hfp (norm_nonneg _)
    (by positivity)).trans_eq ?_
  have ha_abs : a ^ m * |t| ^ m = |a * t| ^ m := by rw [abs_mul, abs_of_pos ha, mul_pow]
  calc (|t| ^ m / (m.factorial : ℝ)) * (a ^ m * (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs))
      = (a ^ m * |t| ^ m / (m.factorial : ℝ)) * (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs) := by
        ring
    _ = _ := by rw [ha_abs]

/-- Sigma-type absolute summability in `lpOp p` norm over an arbitrary family of index
subsets `S : ∀ m : ℕ+, Set (Fin m → ℤ)`. -/
theorem summable_norm_lpOp_sigma_subtype (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (S : ∀ m : ℕ+, Set (Fin m → ℤ)) (t : ℝ) :
    Summable fun x : (m : ℕ+) × ↥(S m) ↦
      ‖lpOp p (scalarFactor x.1 ω t x.2.1 • fourierProd Jc x.2.1)‖ := by
  have hm (m : ℕ+) : Summable fun q : ↥(S m) ↦
      ‖lpOp p (scalarFactor m ω t q.1 • fourierProd Jc q.1)‖ :=
    (summable_norm_lpOp_scalarFactor_smul_fourierProd p ha hb hdecay m.2 t).comp_injective
      Subtype.val_injective
  have hle (m : ℕ+) : (∑' q : ↥(S m),
        ‖lpOp p (scalarFactor m ω t q.1 • fourierProd Jc q.1)‖) ≤
      ∑' q : Fin m → ℤ, ‖lpOp p (scalarFactor m ω t q • fourierProd Jc q)‖ :=
    (hm m).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ ↦ norm_nonneg _)
      (fun _ ↦ le_rfl) (summable_norm_lpOp_scalarFactor_smul_fourierProd p ha hb hdecay m.2 t)
  have hsig_all : Summable fun m : ℕ+ ↦
      ∑' q : Fin m → ℤ, ‖lpOp p (scalarFactor m ω t q • fourierProd Jc q)‖ :=
    (summable_norm_lpOp_sigma_scalarFactor_smul_fourierProd p (ω := ω) ha hb hdecay t).sigma
  exact (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨hm,
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hle hsig_all⟩

/-- Sigma-type summability of `scalarFactor m ω t q • fourierProd Jc q` over an arbitrary family
of index subsets `S : ∀ m : ℕ+, Set (Fin m → ℤ)`. -/
theorem summable_sigma_subtype (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (S : ∀ m : ℕ+, Set (Fin m → ℤ)) (t : ℝ) :
    Summable fun x : (m : ℕ+) × ↥(S m) ↦
      scalarFactor x.1 ω t x.2.1 • fourierProd Jc x.2.1 :=
  ((summable_norm_iff_summable_norm_lpOp p).2
    (summable_norm_lpOp_sigma_subtype p ha hb hdecay S t)).of_norm

/-- Summability over `m : ℕ+` of the `S m`-restricted inner sums
`∑' q : ↥(S m), scalarFactor m ω t q.1 • fourierProd Jc q.1`. -/
theorem summable_tsum_subtype (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (S : ∀ m : ℕ+, Set (Fin m → ℤ)) (t : ℝ) :
    Summable fun m : ℕ+ ↦
      ∑' q : ↥(S m), scalarFactor m ω t q.1 • fourierProd Jc q.1 :=
  (summable_sigma_subtype p ha hb hdecay S t).sigma

/-- Subtracting any `S`-restricted Taylor-Fourier series from `TauCeti.dysonSeriesLeft J t` yields
the complementary series over `(S m)ᶜ`. -/
theorem dysonSeriesLeft_sub_tsum_subtype (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    (S : ∀ m : ℕ+, Set (Fin m → ℤ)) (t : ℝ) :
    TauCeti.dysonSeriesLeft J t -
        (1 + ∑' m : ℕ+, ∑' q : ↥(S m), scalarFactor m ω t q.1 • fourierProd Jc q.1) =
      ∑' m : ℕ+, ∑' q : ↥(S m)ᶜ, scalarFactor m ω t q.1 • fourierProd Jc q.1 := by
  rw [dysonSeriesLeft_eq_tsum_scalarFactor p ha hb hdecay hJ t]
  have hm (m : ℕ+) :
      Summable fun q : Fin m → ℤ ↦ scalarFactor m ω t q • fourierProd Jc q :=
    ((summable_norm_iff_summable_norm_lpOp p).2
      (summable_norm_lpOp_scalarFactor_smul_fourierProd p ha hb hdecay m.2 t)).of_norm
  have hsplit :
      (∑' m : ℕ+, ∑' q : Fin m → ℤ, scalarFactor m ω t q • fourierProd Jc q) =
        (∑' m : ℕ+, ∑' q : ↥(S m), scalarFactor m ω t q.1 • fourierProd Jc q.1) +
          ∑' m : ℕ+, ∑' q : ↥(S m)ᶜ, scalarFactor m ω t q.1 • fourierProd Jc q.1 := by
    calc (∑' m : ℕ+, ∑' q : Fin m → ℤ, scalarFactor m ω t q • fourierProd Jc q)
        = ∑' m : ℕ+,
            ((∑' q : ↥(S m), scalarFactor m ω t q.1 • fourierProd Jc q.1) +
              ∑' q : ↥(S m)ᶜ, scalarFactor m ω t q.1 • fourierProd Jc q.1) :=
          tsum_congr fun m ↦ ((hm m).tsum_subtype_add_tsum_subtype_compl (S m)).symm
      _ = _ :=
          (summable_tsum_subtype p ha hb hdecay S t).tsum_add
            (summable_tsum_subtype p ha hb hdecay (fun m ↦ (S m)ᶜ) t)
  rw [hsplit]
  abel

private lemma tsum_compl_rhombus_level_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {R : ℕ} {S : ∀ m : ℕ+, Set (Fin m → ℤ)}
    (hrhombus : ∀ (m : ℕ+) (q : Fin m → ℤ), ∑ k : Fin m, (q k).natAbs ≤ R → q ∈ S m)
    (t : ℝ) (m : ℕ+) :
    (∑' q : ↥(S m)ᶜ, ‖lpOp p (scalarFactor m ω t q.1 • fourierProd Jc q.1)‖) ≤
      (|2 * a * t| ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) *
        ∑' M : ℕ, ((M + R + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ) *
          (Real.exp (-b)) ^ (M + R + 1) := by
  have hx1 : |Real.exp (-b)| < 1 :=
    abs_lt.2 ⟨by linarith [Real.exp_pos (-b)], Real.exp_lt_one_iff.2 (neg_lt_zero.2 hb)⟩
  let f : ↥(S m)ᶜ → ℝ := fun q ↦
    ‖lpOp p (scalarFactor m ω t q.1 • fourierProd Jc q.1)‖
  have hf_sum : Summable f :=
    (summable_norm_lpOp_scalarFactor_smul_fourierProd p ha hb hdecay m.2 t).comp_injective
      Subtype.val_injective
  let inj : ↥(S m)ᶜ → Σ M : ℕ, ↥(intIndexFinset m (M + R + 1)) := fun q ↦
    let hgt : R + 1 ≤ ∑ k : Fin m, (q.1 k).natAbs := by
      by_contra hle
      exact q.2 (hrhombus m q.1 (Nat.lt_succ_iff.1 (not_le.1 hle)))
    ⟨(∑ k : Fin m, (q.1 k).natAbs) - (R + 1),
      ⟨q.1, mem_intIndexFinset.2 (by omega)⟩⟩
  have hinj : Function.Injective inj := by
    intro q₁ q₂ h
    exact Subtype.ext (congrArg (fun x : Σ M : ℕ, ↥(intIndexFinset m (M + R + 1)) ↦ x.2.1) h)
  let g : (Σ M : ℕ, ↥(intIndexFinset m (M + R + 1))) → ℝ := fun x ↦
    (|a * t| ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) * (Real.exp (-b)) ^ (x.1 + R + 1)
  have hpt (q : ↥(S m)ᶜ) : f q ≤ g (inj q) := by
    have hgt : R + 1 ≤ ∑ k : Fin m, (q.1 k).natAbs := by
      by_contra hle
      exact q.2 (hrhombus m q.1 (Nat.lt_succ_iff.1 (not_le.1 hle)))
    have hexp : ∑ k : Fin m, (q.1 k).natAbs = (inj q).1 + R + 1 := by
      dsimp [inj]; omega
    have hle := norm_lpOp_scalarFactor_smul_fourierProd_decay_le p (ω := ω) ha hdecay m.2 t q.1
    dsimp [f, g]
    rw [← hexp]
    exact hle
  have hfiber_le (M : ℕ) : (∑' q : ↥(intIndexFinset m (M + R + 1)), g ⟨M, q⟩) ≤
      (|2 * a * t| ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) *
        (((M + R + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ) *
          (Real.exp (-b)) ^ (M + R + 1)) := by
    rw [tsum_fintype]
    dsimp [g]
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    have hcard_nat : #(intIndexFinset m (M + R + 1)) ≤
        2 ^ (m : ℕ) * (M + R + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) := by
      have h1 := card_intIndexFinset_le (m : ℕ) (M + R + 1)
      have h2 : #(natIndexFinset (m : ℕ) (M + R + 1)) =
          (M + R + 1 + (m : ℕ) - 1).choose ((m : ℕ) - 1) :=
        card_natIndexFinset_eq_choose m.2 (M + R + 1)
      rw [← card_natIndexFinset_eq_multichoose, h2] at h1
      have hm1 : 1 ≤ (m : ℕ) := m.2
      rwa [Nat.add_sub_assoc hm1] at h1
    have hcard : (#(intIndexFinset m (M + R + 1)) : ℝ) ≤
        (2 : ℝ) ^ (m : ℕ) * ((M + R + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ) := by
      exact_mod_cast hcard_nat
    have h2at : (2 : ℝ) ^ (m : ℕ) * |a * t| ^ (m : ℕ) = |2 * a * t| ^ (m : ℕ) := by
      have h2 : |2| = (2 : ℝ) := abs_of_pos two_pos
      calc (2 : ℝ) ^ (m : ℕ) * |a * t| ^ (m : ℕ)
          = (|2| * |a * t|) ^ (m : ℕ) := by rw [h2, mul_pow]
        _ = |2 * a * t| ^ (m : ℕ) := by rw [← abs_mul, mul_assoc]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    calc ((2 : ℝ) ^ (m : ℕ) * ((M + R + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ)) *
          ((|a * t| ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) * (Real.exp (-b)) ^ (M + R + 1))
        = (((2 : ℝ) ^ (m : ℕ) * |a * t| ^ (m : ℕ)) / ((m : ℕ).factorial : ℝ)) *
            (((M + R + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ) *
              (Real.exp (-b)) ^ (M + R + 1)) := by ring
      _ = _ := by rw [h2at]
  have hM_sum : Summable fun M : ℕ ↦
      (|2 * a * t| ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) *
        (((M + R + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ) *
          (Real.exp (-b)) ^ (M + R + 1)) :=
    (hasSum_taylorRemainder_choose ((m : ℕ) - 1) R hx1).summable.mul_left _
  have hg_sum : Summable g := (summable_sigma_of_nonneg (fun _ ↦ by dsimp [g]; positivity)).2
    ⟨fun _ ↦ Summable.of_finite, Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by dsimp [g]; positivity) hfiber_le hM_sum⟩
  calc (∑' q : ↥(S m)ᶜ, f q)
      ≤ ∑' x : Σ M : ℕ, ↥(intIndexFinset m (M + R + 1)), g x :=
        hf_sum.tsum_le_tsum_of_inj inj hinj (fun _ _ ↦ by dsimp [g]; positivity) hpt hg_sum
    _ = ∑' M : ℕ, ∑' q : ↥(intIndexFinset m (M + R + 1)), g ⟨M, q⟩ := hg_sum.tsum_sigma
    _ ≤ ∑' M : ℕ, (|2 * a * t| ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) *
          (((M + R + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ) *
            (Real.exp (-b)) ^ (M + R + 1)) :=
        (Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by dsimp [g]; positivity)
          hfiber_le hM_sum).tsum_le_tsum hfiber_le hM_sum
    _ = _ := tsum_mul_left

private lemma summable_posNat_exp_taylorRemainder {u b : ℝ} (hu : 0 ≤ u) (hb : Real.log 2 < b)
    (R : ℕ) :
    Summable fun m : ℕ+ ↦ (u ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) *
      ∑' M : ℕ, ((M + R + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ) *
        (Real.exp (-b)) ^ (M + R + 1) := by
  let x : ℝ := Real.exp (-b)
  have hxpos : 0 < x := Real.exp_pos (-b)
  have hxb : 2 < Real.exp b := by simpa [Real.exp_log two_pos] using Real.exp_lt_exp.mpr hb
  have hx_half : x < 1 / 2 := by
    dsimp [x]; rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt two_pos hxb
  have hx1 : |x| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have h1x : 0 < 1 - x := by linarith
  have hrat_le : x / (1 - x) ≤ 1 := by rw [div_le_one h1x]; linarith
  let g : ℕ+ → ℝ := fun m ↦ (2 * x) ^ R * ((2 * u) ^ (m : ℕ) / ((m : ℕ).factorial : ℝ))
  have hexp_nat : HasSum (fun n : ℕ ↦ (2 * u) ^ n / (n.factorial : ℝ)) (Real.exp (2 * u)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (2 * u)
  have hexp_pos :
      HasSum (fun n : ℕ ↦ (2 * u) ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp (2 * u) - 1) := by
    simpa using (hasSum_nat_add_iff' 1).2 hexp_nat
  have hg_sum : Summable g :=
    (((Equiv.pnatEquivNat.symm.hasSum_iff (f := fun m : ℕ+ ↦
      (2 * u) ^ (m : ℕ) / ((m : ℕ).factorial : ℝ))).1
      (hexp_pos.congr_fun fun n ↦ by simp [Equiv.pnatEquivNat])).mul_left ((2 * x) ^ R)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hg_sum
  have hm1 : 1 ≤ (m : ℕ) := m.2
  have hrem := tsum_taylorRemainder_choose_eq ((m : ℕ) - 1) R hx1
  rw [show ((m : ℕ) - 1) + 1 = (m : ℕ) by omega,
    show R + ((m : ℕ) - 1) + 1 = R + (m : ℕ) by omega] at hrem
  rw [hrem]
  have hsum_le : ∑ w ∈ Finset.range (m : ℕ),
        ((R + (m : ℕ)).choose (R + w + 1) : ℝ) * (x / (1 - x)) ^ (w + 1) ≤
      (2 : ℝ) ^ (R + (m : ℕ)) := by
    calc ∑ w ∈ Finset.range (m : ℕ),
          ((R + (m : ℕ)).choose (R + w + 1) : ℝ) * (x / (1 - x)) ^ (w + 1)
        ≤ ∑ w ∈ Finset.range (m : ℕ), ((R + (m : ℕ)).choose (R + w + 1) : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _)
            (pow_le_one₀ (div_nonneg hxpos.le h1x.le) hrat_le)
      _ ≤ ∑ j ∈ Finset.range (R + (m : ℕ) + 1), ((R + (m : ℕ)).choose j : ℝ) := by
          rw [← Finset.sum_image (f := fun j ↦ ((R + (m : ℕ)).choose j : ℝ))
            (fun a _ b _ h ↦ by omega)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
          rcases Finset.mem_image.1 hj with ⟨w, hw, rfl⟩
          exact Finset.mem_range.2 (by have := Finset.mem_range.1 hw; omega)
      _ = (2 : ℝ) ^ (R + (m : ℕ)) := by exact_mod_cast Nat.sum_range_choose (R + (m : ℕ))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hxpos.le R))
    (by positivity)).trans_eq ?_
  dsimp [g]; rw [pow_add (2 : ℝ) R (m : ℕ), mul_pow (2 : ℝ) x R, mul_pow (2 : ℝ) u (m : ℕ)]; ring

/-- **Inner-rhombus tail bound**: if every integer index tuple `q : Fin m → ℤ` with
$\ell^1$-norm at most `R` belongs to `S m`, then the `lpOp p` norm of the complementary
series over `(S m)ᶜ` is at most `(2 * Real.exp (-b)) ^ R * (Real.exp |4 * a * t| - 1)`. -/
theorem tsum_compl_rhombus_lpOp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (ha : 0 < a) (hb : Real.log 2 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {R : ℕ} {S : ∀ m : ℕ+, Set (Fin m → ℤ)}
    (hrhombus : ∀ (m : ℕ+) (q : Fin m → ℤ), ∑ k : Fin m, (q k).natAbs ≤ R → q ∈ S m)
    (t : ℝ) :
    ‖lpOp p
        (∑' m : ℕ+, ∑' q : ↥(S m)ᶜ, scalarFactor m ω t q.1 • fourierProd Jc q.1)‖ ≤
      (2 * Real.exp (-b)) ^ R * (Real.exp |4 * a * t| - 1) := by
  have hb0 : 0 < b := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hb
  rw [lpOp_tsum]
  simp_rw [lpOp_tsum]
  have hm_norm (m : ℕ+) : Summable fun q : ↥(S m)ᶜ ↦
      ‖lpOp p (scalarFactor m ω t q.1 • fourierProd Jc q.1)‖ :=
    (summable_norm_lpOp_scalarFactor_smul_fourierProd p ha hb0 hdecay m.2 t).comp_injective
      Subtype.val_injective
  have hsig_norm : Summable fun m : ℕ+ ↦ ∑' q : ↥(S m)ᶜ,
      ‖lpOp p (scalarFactor m ω t q.1 • fourierProd Jc q.1)‖ :=
    (summable_norm_lpOp_sigma_subtype p ha hb0 hdecay (fun m ↦ (S m)ᶜ) t).sigma
  have houter_norm : Summable fun m : ℕ+ ↦
      ‖∑' q : ↥(S m)ᶜ, lpOp p (scalarFactor m ω t q.1 • fourierProd Jc q.1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_tsum_le_tsum_norm (hm_norm m)) hsig_norm
  have hnorm_le :
      ‖∑' m : ℕ+, ∑' q : ↥(S m)ᶜ,
          lpOp p (scalarFactor m ω t q.1 • fourierProd Jc q.1)‖ ≤
        ∑' m : ℕ+, ∑' q : ↥(S m)ᶜ,
          ‖lpOp p (scalarFactor m ω t q.1 • fourierProd Jc q.1)‖ :=
    (norm_tsum_le_tsum_norm houter_norm).trans
      (houter_norm.tsum_le_tsum (fun m ↦ norm_tsum_le_tsum_norm (hm_norm m)) hsig_norm)
  have hrhs_sum := summable_posNat_exp_taylorRemainder (u := |2 * a * t|) (by positivity) hb R
  have hlevel_le :
      (∑' m : ℕ+, ∑' q : ↥(S m)ᶜ,
          ‖lpOp p (scalarFactor m ω t q.1 • fourierProd Jc q.1)‖) ≤
        ∑' m : ℕ+, (|2 * a * t| ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) *
          ∑' M : ℕ, ((M + R + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ) *
            (Real.exp (-b)) ^ (M + R + 1) :=
    hsig_norm.tsum_le_tsum
      (fun m ↦ tsum_compl_rhombus_level_le p ha hb0 hdecay hrhombus t m) hrhs_sum
  have h2at : 2 * |2 * a * t| = |4 * a * t| := by
    rw [show (2 : ℝ) = |(2 : ℝ)| from (abs_of_pos two_pos).symm, ← abs_mul]
    exact congrArg abs (by ring)
  refine hnorm_le.trans (hlevel_le.trans ?_)
  simpa only [h2at] using tsum_posNat_exp_taylorRemainder_le (u := |2 * a * t|) (by positivity) hb R

end ParameterizedTail

/-! ### Direct parallelotope error series -/

section DirectErrorSeries

/-- Every integer index tuple `q : Fin m → ℤ` with $\ell^1$-norm at most `N` lies inside the
central eligible parallelotope `eligibleSet N 0 m`. -/
theorem mem_eligibleSet_zero_of_sum_natAbs_le {N m : ℕ} {q : Fin m → ℤ}
    (h : ∑ k : Fin m, (q k).natAbs ≤ N) : q ∈ eligibleSet N (0 : ℝ) m := by
  rw [mem_eligibleSet]
  intro w
  rw [zero_sub, abs_neg]
  refine (abs_partialSum_le q w).trans ?_
  have hcast : ∑ j : Fin m, |(q j : ℝ)| = ((∑ j : Fin m, (q j).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (natAbs_cast_real (q j)).symm
  rw [hcast]
  exact Nat.cast_le.2 h

/-- Series representation of the direct Koopman-Hill truncation error
`TauCeti.dysonSeriesLeft J t - directKoopmanHill N ω Jc t` over the complement of
`eligibleSet N 0 m`. -/
theorem dysonSeriesLeft_sub_directKoopmanHill_eq_tsum (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : 0 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    (N : ℕ) (t : ℝ) :
    TauCeti.dysonSeriesLeft J t - directKoopmanHill N ω Jc t =
      ∑' m : ℕ+, ∑' q : ↥(eligibleSet N (0 : ℝ) m)ᶜ,
        scalarFactor m ω t q.1 • fourierProd Jc q.1 := by
  rw [directKoopmanHill_eq_tsum]
  exact dysonSeriesLeft_sub_tsum_subtype p ha hb hdecay hJ (fun m ↦ eligibleSet N (0 : ℝ) m) t

end DirectErrorSeries

/-! ### Direct error bound, convergence, and minimum truncation order -/

section DirectErrorBound

/-- Direct Koopman-Hill error bound: for `Real.log 2 < b`, the `lpOp p` norm of the truncation
error at order `N` is bounded by `(2 * Real.exp (-b)) ^ N * (Real.exp |4 * a * t| - 1)`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : Real.log 2 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    (N : ℕ) (t : ℝ) :
    ‖lpOp p (TauCeti.dysonSeriesLeft J t - directKoopmanHill N ω Jc t)‖ ≤
      (2 * Real.exp (-b)) ^ N * (Real.exp |4 * a * t| - 1) := by
  have hb0 : 0 < b := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hb
  rw [dysonSeriesLeft_sub_directKoopmanHill_eq_tsum p ha hb0 hdecay hJ N t]
  exact tsum_compl_rhombus_lpOp_le p ha hb hdecay
    (fun _ _ ↦ mem_eligibleSet_zero_of_sum_natAbs_le) t

/-- Convergence of the direct Koopman-Hill projection: for `Real.log 2 < b`,
`0 ≤ 2 * Real.exp (-b) < 1`, so the `lpOp p` error tends to `0` as the truncation order
`N → ∞`. -/
theorem tendsto_lpOp_dysonSeriesLeft_sub_directKoopmanHill (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : Real.log 2 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    (t : ℝ) :
    Tendsto
      (fun N : ℕ ↦ lpOp p (TauCeti.dysonSeriesLeft J t - directKoopmanHill N ω Jc t))
      atTop (𝓝 0) := by
  have hr0 : 0 ≤ 2 * Real.exp (-b) := by positivity
  have hxb : 2 < Real.exp b := by simpa [Real.exp_log two_pos] using Real.exp_lt_exp.mpr hb
  have hr1 : 2 * Real.exp (-b) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos b)]
    exact hxb
  have hlim : Tendsto (fun N : ℕ ↦ (2 * Real.exp (-b)) ^ N * (Real.exp |4 * a * t| - 1))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const
      (Real.exp |4 * a * t| - 1)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le p ha hb hdecay hJ N t) hlim)

/-- Minimum truncation order $N^*$ guaranteeing accuracy `E_des` for the direct Koopman-Hill
approximation. -/
noncomputable def directOrderMin (a b t E_des : ℝ) : ℝ :=
  (|4 * a * t| + Real.log (1 - Real.exp (-|4 * a * t|)) - Real.log E_des) / (b - Real.log 2)

/-- Definitional unfolding of `directOrderMin`. -/
theorem directOrderMin_def (a b t E_des : ℝ) :
    directOrderMin a b t E_des =
      (|4 * a * t| + Real.log (1 - Real.exp (-|4 * a * t|)) - Real.log E_des) /
        (b - Real.log 2) :=
  rfl

/-- At `t = 0`, the direct Koopman-Hill truncation error vanishes identically for every `N : ℕ`. -/
theorem dysonSeriesLeft_sub_directKoopmanHill_zero {n : ℕ} (N : ℕ) (ω : ℝ)
    (J : ℝ → Matrix (Fin n) (Fin n) ℂ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.dysonSeriesLeft J 0 - directKoopmanHill N ω Jc 0 = 0 := by
  rw [TauCeti.dysonSeriesLeft_zero, directKoopmanHill_zero, sub_self]

/-- At `t = 0`, any nonnegative desired accuracy `0 ≤ E_des` is achieved for every truncation order
`N : ℕ`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_zero_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (N : ℕ) (ω : ℝ) (J : ℝ → Matrix (Fin n) (Fin n) ℂ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    {E_des : ℝ} (hE : 0 ≤ E_des) :
    ‖lpOp p (TauCeti.dysonSeriesLeft J 0 - directKoopmanHill N ω Jc 0)‖ ≤ E_des := by
  rw [dysonSeriesLeft_sub_directKoopmanHill_zero, lpOp_zero, norm_zero]
  exact hE

/-- Pure real inequality translating `directOrderMin a b t E_des ≤ (R : ℝ)` into the
exponential rhombus bound `(2 * Real.exp (-b)) ^ R * (Real.exp |4 * a * t| - 1) ≤ E_des`. -/
theorem rhombus_bound_le_of_directOrderMin_le {a b t E_des : ℝ} (ha : 0 < a)
    (hb : Real.log 2 < b) (ht : t ≠ 0) (hE : 0 < E_des) {R : ℕ}
    (hR : directOrderMin a b t E_des ≤ (R : ℝ)) :
    (2 * Real.exp (-b)) ^ R * (Real.exp |4 * a * t| - 1) ≤ E_des := by
  have hu_pos : 0 < |4 * a * t| :=
    abs_pos.2 (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') ht)
  have hexp_sub_pos : 0 < Real.exp |4 * a * t| - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 hu_pos)
  have h1_sub_pos : 0 < 1 - Real.exp (-|4 * a * t|) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu_pos))
  have hfactor : Real.exp |4 * a * t| - 1 =
      Real.exp |4 * a * t| * (1 - Real.exp (-|4 * a * t|)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlog_eq : Real.log (Real.exp |4 * a * t| - 1) =
      |4 * a * t| + Real.log (1 - Real.exp (-|4 * a * t|)) := by
    rw [hfactor, Real.log_mul (Real.exp_pos _).ne' h1_sub_pos.ne', Real.log_exp]
  have hb_sub : 0 < b - Real.log 2 := sub_pos.2 hb
  rw [directOrderMin_def, ← hlog_eq, div_le_iff₀ hb_sub] at hR
  have hlog_le : Real.log (Real.exp |4 * a * t| - 1) + (R : ℝ) * (Real.log 2 - b) ≤
      Real.log E_des := by linarith
  have hexp_le := Real.exp_le_exp.2 hlog_le
  rw [Real.exp_add, Real.exp_log hexp_sub_pos, Real.exp_log hE, Real.exp_nat_mul,
     show Real.log 2 - b = Real.log 2 + -b from sub_eq_add_neg _ _,
    Real.exp_add, Real.exp_log two_pos, mul_comm (Real.exp |4 * a * t| - 1)] at hexp_le
  exact hexp_le

/-- Minimum truncation order guarantee for the direct Koopman-Hill approximation: under `0 < a`,
`Real.log 2 < b`, `t ≠ 0`, `0 < E_des`, and `directOrderMin a b t E_des ≤ (N : ℝ)`, the `lpOp p`
error is at most `E_des`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le_of_directOrderMin_le (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ} (ha : 0 < a) (hb : Real.log 2 < b)
    {J : ℝ → Matrix (Fin n) (Fin n) ℂ} {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    {N : ℕ} {t E_des : ℝ} (ht : t ≠ 0) (hE : 0 < E_des)
    (hN : directOrderMin a b t E_des ≤ (N : ℝ)) :
    ‖lpOp p (TauCeti.dysonSeriesLeft J t - directKoopmanHill N ω Jc t)‖ ≤ E_des :=
  (norm_lpOp_dysonSeriesLeft_sub_directKoopmanHill_le p ha hb hdecay hJ N t).trans
    (rhombus_bound_le_of_directOrderMin_le ha hb ht hE hN)

end DirectErrorBound

end Papers.arxiv_2503_21318
