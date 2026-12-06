module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahadi Ddamulira, "Tribonacci-Lucas numbers
   that are palindromic concatenations of two distinct repdigits", arXiv:2509.05984,
   https://arxiv.org/abs/2509.05984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Pure-Integer Continued-Fraction Cylinder Verification

This module provides a pure-integer continued-fraction cylinder stepper and fixed-point Legendre
convergent recognition theorem supporting Section 3.3 of Mahadi Ddamulira, *Tribonacci-Lucas
numbers that are palindromic concatenations of two distinct repdigits* (`arXiv:2509.05984v1`).

## Main declarations

* `Papers.arxiv_2509_05984.cfVerifyDigits`: pure-integer continued-fraction interval stepper.
* `Papers.arxiv_2509_05984.cfVerifyDigits_nil`,
  `Papers.arxiv_2509_05984.cfVerifyDigits_singleton`,
  `Papers.arxiv_2509_05984.cfVerifyDigits_cons_cons`: definitional simplification lemmas.
* `Papers.arxiv_2509_05984.exists_intFractPair_stream_of_cfVerifyDigits`,
  `Papers.arxiv_2509_05984.cfVerifyDigits_stream_getD_eq`,
  `Papers.arxiv_2509_05984.of_h_eq_of_cfVerifyDigits`,
  `Papers.arxiv_2509_05984.partDens_get?_eq_some_of_cfVerifyDigits`,
  `Papers.arxiv_2509_05984.not_terminatedAt_of_cfVerifyDigits`: cylinder soundness for
  `GenContFract.IntFractPair.stream ξ` and `(GenContFract.of ξ).partDens`.
* `Papers.arxiv_2509_05984.exists_convergent_eq_of_fixed_enclosure`: Legendre convergent
  recognition from fixed-point integer enclosures.

## Source correspondence

* Supports Section 3.3 (continued-fraction convergent and partial-quotient reduction steps for
  `κ = log 10 / log α`) of `arXiv:2509.05984v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05984

private lemma cast_ediv_le_div {x d : ℤ} (hd : 0 < d) :
    ((x / d : ℤ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hd), mul_comm]
  have hle : d * (x / d) ≤ x := by
    have h1 := Int.emod_add_mul_ediv x d
    have h2 := Int.emod_nonneg x hd.ne'
    omega
  exact_mod_cast hle

private lemma div_le_cast_ceilDiv {x d : ℤ} (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) ≤ (((x + d - 1) / d : ℤ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd), mul_comm]
  have hle : x ≤ d * ((x + d - 1) / d) := by
    have h1 := Int.emod_add_mul_ediv (x + d - 1) d
    have h2 := Int.emod_lt_of_pos (x + d - 1) hd
    omega
  exact_mod_cast hle

/-- Pure-integer continued-fraction cylinder stepper: given scale `S > 0` and integer bounds
`lo, hi` representing `[lo / S, hi / S]`, verifies that every real `ξ ∈ [lo / S, hi / S]` has
continued-fraction partial quotients starting with `ds`. -/
@[expose] def cfVerifyDigits (S lo hi : ℤ) : List ℤ → Bool
  | [] => decide (0 < S ∧ lo ≤ hi)
  | a :: rest =>
    if 0 < S ∧ lo ≤ hi ∧ lo / S = a ∧ hi / S = a then
      match rest with
      | [] => true
      | _ :: _ =>
        let lo' := lo - a * S
        let hi' := hi - a * S
        decide (0 < lo') && cfVerifyDigits S ((S * S) / hi') ((S * S + lo' - 1) / lo') rest
    else
      false

@[simp, grind =]
theorem cfVerifyDigits_nil (S lo hi : ℤ) :
    cfVerifyDigits S lo hi [] = decide (0 < S ∧ lo ≤ hi) := rfl

@[simp, grind =]
theorem cfVerifyDigits_singleton (S lo hi a : ℤ) :
    cfVerifyDigits S lo hi [a] = decide (0 < S ∧ lo ≤ hi ∧ lo / S = a ∧ hi / S = a) := by
  simp [cfVerifyDigits]

theorem cfVerifyDigits_cons_cons (S lo hi a b : ℤ) (rest : List ℤ) :
    cfVerifyDigits S lo hi (a :: b :: rest) =
      if 0 < S ∧ lo ≤ hi ∧ lo / S = a ∧ hi / S = a then
        let lo' := lo - a * S; let hi' := hi - a * S
        decide (0 < lo') &&
          cfVerifyDigits S ((S * S) / hi') ((S * S + lo' - 1) / lo') (b :: rest)
      else false := rfl

private lemma floor_eq_of_fixed_enclosure {S lo hi a : ℤ} {ξ : ℝ}
    (hS : 0 < S) (hlo_div : lo / S = a) (hhi_div : hi / S = a)
    (hξ : (lo : ℝ) / S ≤ ξ ∧ ξ ≤ (hi : ℝ) / S) : ⌊ξ⌋ = a := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hlo_le : S * a ≤ lo := by
    have h1 := Int.emod_add_mul_ediv lo S; rw [hlo_div] at h1
    have h2 := Int.emod_nonneg lo hS.ne'; omega
  have hhi_lt : hi < S * (a + 1) := by
    have h1 := Int.emod_add_mul_ediv hi S; rw [hhi_div] at h1
    have h2 := Int.emod_lt_of_pos hi hS; rw [mul_add, mul_one]; omega
  exact Int.floor_eq_iff.mpr
    ⟨le_trans ((le_div_iff₀ hSR).mpr (by rw [mul_comm]; exact_mod_cast hlo_le)) hξ.1,
      lt_of_le_of_lt hξ.2 ((div_lt_iff₀ hSR).mpr (by rw [mul_comm]; exact_mod_cast hhi_lt))⟩

private lemma inv_fract_enclosure_of_step {S lo hi a : ℤ} {ξ : ℝ}
    (hS : 0 < S) (hlohi : lo ≤ hi) (hfloor : ⌊ξ⌋ = a)
    (hξ : (lo : ℝ) / S ≤ ξ ∧ ξ ≤ (hi : ℝ) / S) (hlo' : 0 < lo - a * S) :
    Int.fract ξ ≠ 0 ∧
      (((S * S) / (hi - a * S) : ℤ) : ℝ) / S ≤ (Int.fract ξ)⁻¹ ∧
      (Int.fract ξ)⁻¹ ≤ (((S * S + (lo - a * S) - 1) / (lo - a * S) : ℤ) : ℝ) / S := by
  set lo' : ℤ := lo - a * S; set hi' : ℤ := hi - a * S
  have hhi' : 0 < hi' := by omega
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hlo'R : (0 : ℝ) < lo' := by exact_mod_cast hlo'
  have hhi'R : (0 : ℝ) < hi' := by exact_mod_cast hhi'
  have hfr_eq : Int.fract ξ = ξ - (a : ℝ) := by simp [Int.fract, hfloor]
  have hfr_lo : (lo' : ℝ) / S ≤ Int.fract ξ := by
    have : (lo' : ℝ) / S = (lo : ℝ) / S - a := by
      simp only [lo', Int.cast_sub, Int.cast_mul]; field_simp [hSR.ne']
    linarith [hfr_eq, hξ.1]
  have hfr_hi : Int.fract ξ ≤ (hi' : ℝ) / S := by
    have : (hi' : ℝ) / S = (hi : ℝ) / S - a := by
      simp only [hi', Int.cast_sub, Int.cast_mul]; field_simp [hSR.ne']
    linarith [hfr_eq, hξ.2]
  have hfr_pos : 0 < Int.fract ξ := lt_of_lt_of_le (div_pos hlo'R hSR) hfr_lo
  refine ⟨hfr_pos.ne', ?_, ?_⟩
  · calc (((S * S) / hi' : ℤ) : ℝ) / S
        ≤ (((S * S : ℤ) : ℝ) / (hi' : ℝ)) / S :=
          div_le_div_of_nonneg_right (cast_ediv_le_div hhi') hSR.le
      _ = ((hi' : ℝ) / S)⁻¹ := by push_cast; field_simp [hSR.ne', hhi'R.ne']
      _ ≤ (Int.fract ξ)⁻¹ := inv_anti₀ hfr_pos hfr_hi
  · calc (Int.fract ξ)⁻¹
        ≤ ((lo' : ℝ) / S)⁻¹ := inv_anti₀ (div_pos hlo'R hSR) hfr_lo
      _ = (((S * S : ℤ) : ℝ) / (lo' : ℝ)) / S := by push_cast; field_simp [hSR.ne', hlo'R.ne']
      _ ≤ (((S * S + lo' - 1) / lo' : ℤ) : ℝ) / S :=
          div_le_div_of_nonneg_right (div_le_cast_ceilDiv hlo') hSR.le

/-- If `cfVerifyDigits S lo hi ds = true` and `ξ ∈ [lo / S, hi / S]`, then for every index
`i < ds.length`, `GenContFract.IntFractPair.stream ξ i` is `some ifp` with `ifp.b = ds[i]`. -/
theorem exists_intFractPair_stream_of_cfVerifyDigits {S lo hi : ℤ} {ds : List ℤ} {ξ : ℝ}
    (hver : cfVerifyDigits S lo hi ds = true)
    (hξ : (lo : ℝ) / S ≤ ξ ∧ ξ ≤ (hi : ℝ) / S) :
    ∀ {i : ℕ} (hi_lt : i < ds.length),
      ∃ ifp : GenContFract.IntFractPair ℝ,
        GenContFract.IntFractPair.stream ξ i = some ifp ∧ ifp.b = ds[i] := by
  induction ds generalizing S lo hi ξ with
  | nil => intro i hi_lt; simp at hi_lt
  | cons a rest ih =>
    intro i hi_lt
    dsimp only [cfVerifyDigits] at hver
    split_ifs at hver with hhead
    rcases hhead with ⟨hS, hlohi, hlo_div, hhi_div⟩
    have hfloor : ⌊ξ⌋ = a := floor_eq_of_fixed_enclosure hS hlo_div hhi_div hξ
    cases i with
    | zero => exact ⟨GenContFract.IntFractPair.of ξ, rfl, hfloor⟩
    | succ k =>
      cases rest with
      | nil => simp at hi_lt
      | cons b rest' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
        obtain ⟨hfr_ne, hnew_lo, hnew_hi⟩ :=
          inv_fract_enclosure_of_step hS hlohi hfloor hξ hver.1
        obtain ⟨ifp, hstream, hb⟩ :=
          ih hver.2 ⟨hnew_lo, hnew_hi⟩ (Nat.lt_of_succ_lt_succ hi_lt)
        rw [GenContFract.IntFractPair.stream_succ hfr_ne k]
        exact ⟨ifp, hstream, hb⟩

/-- Soundness of `cfVerifyDigits` on `GenContFract.IntFractPair.stream ξ`: if
`cfVerifyDigits S lo hi ds = true` and `ξ ∈ [lo / S, hi / S]`, then the `i`-th partial quotient in
`GenContFract.IntFractPair.stream ξ` equals `ds[i]` for every `i < ds.length`. -/
theorem cfVerifyDigits_stream_getD_eq {S lo hi : ℤ} {ds : List ℤ} {ξ : ℝ}
    (hver : cfVerifyDigits S lo hi ds = true)
    (hξ : (lo : ℝ) / S ≤ ξ ∧ ξ ≤ (hi : ℝ) / S)
    {i : ℕ} (hi_lt : i < ds.length) :
    ((GenContFract.IntFractPair.stream ξ i).map GenContFract.IntFractPair.b).getD 0 = ds[i] := by
  obtain ⟨ifp, hstream, hb⟩ := exists_intFractPair_stream_of_cfVerifyDigits hver hξ hi_lt
  simp [hstream, hb]

/-- If `cfVerifyDigits S lo hi ds = true` on `ξ ∈ [lo / S, hi / S]` with `0 < ds.length`, then
the head integer part `(GenContFract.of ξ).h` equals `ds[0]`. -/
theorem of_h_eq_of_cfVerifyDigits {S lo hi : ℤ} {ds : List ℤ} {ξ : ℝ}
    (hver : cfVerifyDigits S lo hi ds = true)
    (hξ : (lo : ℝ) / S ≤ ξ ∧ ξ ≤ (hi : ℝ) / S) (h0 : 0 < ds.length) :
    (GenContFract.of ξ).h = ds[0] := by
  obtain ⟨ifp, hstream, hb⟩ := exists_intFractPair_stream_of_cfVerifyDigits hver hξ h0
  rw [GenContFract.IntFractPair.stream_zero, Option.some.injEq] at hstream
  rw [GenContFract.of_h_eq_floor, ← hb, ← hstream]; rfl

/-- If `cfVerifyDigits S lo hi ds = true` on `ξ ∈ [lo / S, hi / S]` and `k + 1 < ds.length`, then
the `k`-th partial denominator `(GenContFract.of ξ).partDens.get? k` is `some (ds[k + 1] : ℝ)`. -/
theorem partDens_get?_eq_some_of_cfVerifyDigits {S lo hi : ℤ} {ds : List ℤ} {ξ : ℝ}
    (hver : cfVerifyDigits S lo hi ds = true)
    (hξ : (lo : ℝ) / S ≤ ξ ∧ ξ ≤ (hi : ℝ) / S) {k : ℕ} (hk : k + 1 < ds.length) :
    (GenContFract.of ξ).partDens.get? k = some (ds[k + 1] : ℝ) := by
  obtain ⟨ifp, hstream, hb⟩ := exists_intFractPair_stream_of_cfVerifyDigits hver hξ hk
  have hs := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hstream
  rw [GenContFract.partDen_eq_s_b hs, hb]

/-- If `cfVerifyDigits S lo hi ds = true` on `ξ ∈ [lo / S, hi / S]` and `k + 1 < ds.length`, then
`GenContFract.of ξ` has not terminated at `k`. -/
theorem not_terminatedAt_of_cfVerifyDigits {S lo hi : ℤ} {ds : List ℤ} {ξ : ℝ}
    (hver : cfVerifyDigits S lo hi ds = true)
    (hξ : (lo : ℝ) / S ≤ ξ ∧ ξ ≤ (hi : ℝ) / S) {k : ℕ} (hk : k + 1 < ds.length) :
    ¬(GenContFract.of ξ).TerminatedAt k := by
  obtain ⟨ifp, hstream, -⟩ := exists_intFractPair_stream_of_cfVerifyDigits hver hξ hk
  rw [GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none, hstream]
  exact Option.some_ne_none ifp

private lemma abs_endpoint_sub_rat_lt {S m p q : ℤ} (hS : 0 < S) (hq : 0 < q)
    (herr : 2 * q * |m * q - p * S| < S) :
    |(m : ℝ) / S - (p : ℝ) / q| < 1 / (2 * (q : ℝ) ^ 2) := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have herrR : 2 * (q : ℝ) * |(m : ℝ) * q - (p : ℝ) * S| < S := by
    have : ((2 * q * |m * q - p * S| : ℤ) : ℝ) < (S : ℝ) := by exact_mod_cast herr
    simpa [Int.cast_abs] using this
  have hdiff : |(m : ℝ) / S - (p : ℝ) / q| = |(m : ℝ) * q - (p : ℝ) * S| / (S * q) := by
    rw [div_sub_div _ _ hSR.ne' hqR.ne', mul_comm (S : ℝ) (p : ℝ), abs_div,
      abs_of_pos (mul_pos hSR hqR)]
  rw [hdiff, div_lt_div_iff₀ (mul_pos hSR hqR) (by positivity)]
  have hmul := mul_lt_mul_of_pos_left herrR hqR
  linarith [show (q : ℝ) * (2 * q * |(m : ℝ) * q - p * S|) =
    |(m : ℝ) * q - p * S| * (2 * q ^ 2) by ring, show (q : ℝ) * S = 1 * (S * q) by ring]

/-- Fixed-point Legendre convergent recognition criterion: if `ξ ∈ [lo / S, hi / S]` with
`0 < S`, `p / q` is in lowest terms with `0 < q`, and both endpoints satisfy
`2 * q * |m * q - p * S| < S`, then `|ξ - p / q| < 1 / (2 * q ^ 2)` and `p / q` is a convergent
`ξ.convergent j` with reduced numerator `p` and reduced denominator `q.natAbs`. -/
theorem exists_convergent_eq_of_fixed_enclosure {S lo hi p q : ℤ} {ξ : ℝ}
    (hS : 0 < S) (hξ : (lo : ℝ) / S ≤ ξ ∧ ξ ≤ (hi : ℝ) / S)
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q.natAbs)
    (hlo_err : 2 * q * |lo * q - p * S| < S)
    (hhi_err : 2 * q * |hi * q - p * S| < S) :
    |ξ - (p : ℝ) / (q : ℝ)| < 1 / (2 * (q : ℝ) ^ 2) ∧
      ∃ j : ℕ, (p : ℚ) / (q : ℚ) = ξ.convergent j ∧
        (ξ.convergent j).num = p ∧ (ξ.convergent j).den = q.natAbs := by
  have hlo_lt := abs_endpoint_sub_rat_lt hS hq hlo_err
  have hhi_lt := abs_endpoint_sub_rat_lt hS hq hhi_err
  have hξ_err : |ξ - (p : ℝ) / (q : ℝ)| < 1 / (2 * (q : ℝ) ^ 2) := by
    rw [abs_lt] at hlo_lt hhi_lt ⊢
    exact ⟨by linarith [hξ.1, hlo_lt.1], by linarith [hξ.2, hhi_lt.2]⟩
  refine ⟨hξ_err, ?_⟩
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hr_denZ : (r.den : ℤ) = q := Rat.den_div_eq_of_coprime hq hcop
  have hr_den : r.den = q.natAbs := by omega
  have hr_num : r.num = p := Rat.num_div_eq_of_coprime hq hcop
  have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by simp [r]
  have hden_cast : (r.den : ℝ) = (q : ℝ) := by exact_mod_cast hr_denZ
  obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent (q := r) (by rwa [hr_cast, hden_cast])
  exact ⟨j, hj, hj ▸ hr_num, hj ▸ hr_den⟩

end Papers.arxiv_2509_05984
