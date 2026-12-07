module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Xi Wang, "$p$-adic alternated Julia
   sets", arXiv:2507.02133, https://arxiv.org/abs/2507.02133v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02133.ComplexAlternated

/-!
# Rigorous Numerical Witnesses for Empirical Complex Alternated Julia Set Figures 2–4

This module certifies the three empirical plot caption parameter pairs from Figures 2–4 of
Subsection 3.3 (`Review.tex`, lines 460–478), proved under standard Lean axioms without
`native_decide`:

- **Figure 2** (`(-0.76 + 0.1i, -0.76 + 0.1i)`): escape of $0$ past norm $2$ at iterate $31$ under
  $q_c(z) = z^2 + c$ proves $J_{c, c}$ is a totally disconnected Cantor set and $K_{c, c}$ is
  totally disconnected (`fig2_totallyDisconnected_complexAlternatedJuliaSet`).
- **Figure 3** (`(-0.76 + 0.1i, -0.76 + 0.15i)`): escape of $c_2$ past radius $3$ at iterate $20$
  of $F_{c_1, c_2}$ establishes disconnectedness, while a forward-invariant attracting disk around
  $-0.309104 + 0.091788i$ yields nonempty filled-Julia interior and refutes total disconnectedness
  (`fig3_disconnected_complexAlternatedJuliaSet`).
- **Figure 4** (`(-0.765 + 0.11i, -0.76 + 0.1i)`): a forward-invariant attracting disk around
  $-0.225521 - 0.213198i$ captures the $F_{c_1, c_2}$-orbits of both $0$ and $c_2$ within $154$
  iterates, proving both $J_{c_1, c_2}$ and $K_{c_1, c_2}$ are connected
  (`fig4_connected_complexAlternatedJuliaSet`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_02133

open Bornology Filter Function Metric Polynomial Set
open scoped Polynomial Topology

/-! ### Verified integer disk-arithmetic stepper for quadratic iteration -/

private abbrev DScale : ℕ := 1000000

private structure CDisk where
  re : ℤ
  im : ℤ
  rad : ℕ
  deriving DecidableEq

private def mkComplex (re im : ℤ) : ℂ :=
  ((re : ℝ) / DScale : ℝ) + ((im : ℝ) / DScale : ℝ) * Complex.I

private def inDisk (d : CDisk) (z : ℂ) : Prop :=
  ‖z - mkComplex d.re d.im‖ ≤ (d.rad : ℝ) / DScale

private def normUpperHeron (re im : ℤ) : ℕ :=
  let a := max re.natAbs im.natAbs
  let b := min re.natAbs im.natAbs
  let g := a + b / 2 + 1
  (g + (a ^ 2 + b ^ 2) / g) / 2 + 1

private def qStep (cRe cIm : ℤ) (d : CDisk) : CDisk :=
  let newRe := (d.re ^ 2 - d.im ^ 2) / (DScale : ℤ) + cRe
  let newIm := (2 * d.re * d.im) / (DScale : ℤ) + cIm
  let normM := normUpperHeron d.re d.im
  let newRad := (d.rad * (2 * normM + d.rad)) / DScale + 3
  ⟨newRe, newIm, newRad⟩

private def fStep (c₁Re c₁Im c₂Re c₂Im : ℤ) (d : CDisk) : CDisk :=
  qStep c₂Re c₂Im (qStep c₁Re c₁Im d)

private def diskIter (step : CDisk → CDisk) : ℕ → CDisk → CDisk
  | 0, d => d
  | n + 1, d => diskIter step n (step d)

private def traceFinal (step : CDisk → CDisk) (d : CDisk) : List (ℕ × CDisk) → Option CDisk
  | [] => some d
  | (k, dNext) :: rest =>
    if diskIter step k d = dNext then traceFinal step dNext rest else none

private def traceLen : List (ℕ × CDisk) → ℕ
  | [] => 0
  | (k, _) :: rest => k + traceLen rest

private lemma diskIter_add (step : CDisk → CDisk) (a b : ℕ) (d : CDisk) :
    diskIter step (a + b) d = diskIter step b (diskIter step a d) := by
  induction a generalizing d with
  | zero => simp [diskIter]
  | succ k ih => rw [Nat.succ_add, diskIter, diskIter]; exact ih _

private lemma traceFinal_eq {step : CDisk → CDisk} {d dEnd : CDisk} {tr : List (ℕ × CDisk)}
    (h : traceFinal step d tr = some dEnd) :
    diskIter step (traceLen tr) d = dEnd := by
  induction tr generalizing d with
  | nil => simp [traceFinal] at h; simpa [traceLen, diskIter] using h
  | cons hd rest ih =>
    rcases hd with ⟨k, dNext⟩
    simp only [traceFinal] at h
    split_ifs at h with hstep
    rw [traceLen, diskIter_add, hstep]
    exact ih h

private lemma mkComplex_re (re im : ℤ) : (mkComplex re im).re = (re : ℝ) / DScale := by
  simp [mkComplex]

private lemma mkComplex_im (re im : ℤ) : (mkComplex re im).im = (im : ℝ) / DScale := by
  simp [mkComplex]

private lemma normUpperHeron_spec (re im : ℤ) :
    re ^ 2 + im ^ 2 ≤ ((normUpperHeron re im : ℕ) : ℤ) ^ 2 := by
  set a : ℕ := max re.natAbs im.natAbs
  set b : ℕ := min re.natAbs im.natAbs
  set s : ℕ := a ^ 2 + b ^ 2
  set g : ℕ := a + b / 2 + 1
  have hmod : s ≤ (s / g) * g + g := by
    have hlt := Nat.mod_lt s (by omega : 0 < g)
    have hdm := Nat.div_add_mod s g
    rw [mul_comm] at hdm; omega
  have hmodZ : (s : ℤ) ≤ ((s / g : ℕ) : ℤ) * (g : ℤ) + (g : ℤ) := by exact_mod_cast hmod
  have hsq_ge : 4 * (s : ℤ) ≤ ((g : ℤ) + ((s / g : ℕ) : ℤ) + 1) ^ 2 := by
    nlinarith [hmodZ, sq_nonneg ((g : ℤ) - ((s / g : ℕ) : ℤ) - 1)]
  have hle : g + s / g + 1 ≤ 2 * (normUpperHeron re im) := by
    change g + s / g + 1 ≤ 2 * ((g + s / g) / 2 + 1); omega
  have h4nat : 4 * s ≤ 4 * (normUpperHeron re im) ^ 2 :=
    (by exact_mod_cast hsq_ge : 4 * s ≤ (g + s / g + 1) ^ 2).trans
      ((Nat.pow_le_pow_left hle 2).trans (by ring_nf; rfl))
  have hnat : s ≤ (normUpperHeron re im) ^ 2 := by omega
  have hnat_ab : re.natAbs ^ 2 + im.natAbs ^ 2 = s := by
    rcases le_total re.natAbs im.natAbs with h | h
    · simp [s, a, b, max_eq_right h, min_eq_left h, add_comm]
    · simp [s, a, b, max_eq_left h, min_eq_right h]
  have hZ : ((re.natAbs ^ 2 + im.natAbs ^ 2 : ℕ) : ℤ) ≤
      ((normUpperHeron re im : ℕ) : ℤ) ^ 2 := by exact_mod_cast hnat_ab.symm ▸ hnat
  have hsq : ∀ x : ℤ, ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := fun x ↦ by
    have := Int.natAbs_mul_self' x; push_cast [sq] at this ⊢; exact this
  rwa [Nat.cast_add, hsq re, hsq im] at hZ

private lemma norm_mkComplex_le (re im : ℤ) :
    ‖mkComplex re im‖ ≤ ((normUpperHeron re im : ℕ) : ℝ) / DScale := by
  have hDpos : (0 : ℝ) < DScale := by norm_num [DScale]
  rw [Complex.norm_eq_sqrt_sq_add_sq, mkComplex_re, mkComplex_im]
  have hltR : (re : ℝ) ^ 2 + (im : ℝ) ^ 2 ≤ ((normUpperHeron re im : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast normUpperHeron_spec re im
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [div_pow, div_pow, ← add_div, div_pow]
  exact div_le_div_of_nonneg_right hltR (by positivity)

private lemma inDisk_qStep {cRe cIm : ℤ} {d : CDisk} {z : ℂ} (hz : inDisk d z) :
    inDisk (qStep cRe cIm d) (Complex.quadraticMap (mkComplex cRe cIm) z) := by
  set m := mkComplex d.re d.im; set c := mkComplex cRe cIm
  set normM := normUpperHeron d.re d.im
  have hDposZ : (0 : ℤ) < DScale := by norm_num [DScale]
  have hDpos : (0 : ℝ) < DScale := by norm_num [DScale]
  have hDne : (DScale : ℝ) ≠ 0 := hDpos.ne'
  have hsplit : Complex.quadraticMap c z - mkComplex (qStep cRe cIm d).re (qStep cRe cIm d).im =
      ((z - m) * (2 * m + (z - m))) +
        ((m ^ 2 + c) - mkComplex (qStep cRe cIm d).re (qStep cRe cIm d).im) := by
    rw [Complex.quadraticMap_def]; ring
  have h1 : ‖(z - m) * (2 * m + (z - m))‖ ≤
      (((d.rad * (2 * normM + d.rad)) / DScale + 1 : ℕ) : ℝ) / DScale := by
    have hm : ‖m‖ ≤ (normM : ℝ) / DScale := norm_mkComplex_le d.re d.im
    have htri : ‖2 * m + (z - m)‖ ≤ 2 * (normM : ℝ) / DScale + (d.rad : ℝ) / DScale := by
      calc ‖2 * m + (z - m)‖ ≤ ‖2 * m‖ + ‖z - m‖ := norm_add_le _ _
        _ = 2 * ‖m‖ + ‖z - m‖ := by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ ≤ 2 * (normM : ℝ) / DScale + (d.rad : ℝ) / DScale := by
          have : ‖z - m‖ ≤ (d.rad : ℝ) / DScale := hz; linarith
    have hprod : ‖(z - m) * (2 * m + (z - m))‖ ≤
        ((d.rad * (2 * normM + d.rad) : ℕ) : ℝ) / (DScale : ℝ) ^ 2 := by
      calc ‖(z - m) * (2 * m + (z - m))‖ = ‖z - m‖ * ‖2 * m + (z - m)‖ := norm_mul _ _
        _ ≤ ((d.rad : ℝ) / DScale) * (2 * (normM : ℝ) / DScale + (d.rad : ℝ) / DScale) :=
          mul_le_mul hz htri (norm_nonneg _) (by positivity)
        _ = ((d.rad * (2 * normM + d.rad) : ℕ) : ℝ) / (DScale : ℝ) ^ 2 := by push_cast; ring
    have hnat : d.rad * (2 * normM + d.rad) ≤
        ((d.rad * (2 * normM + d.rad)) / DScale + 1) * DScale := by
      have hmod := Nat.mod_lt (d.rad * (2 * normM + d.rad)) (by norm_num [DScale] : 0 < DScale)
      have hdm := Nat.div_add_mod (d.rad * (2 * normM + d.rad)) DScale; nlinarith
    have hnatR : ((d.rad * (2 * normM + d.rad) : ℕ) : ℝ) ≤
        (((d.rad * (2 * normM + d.rad)) / DScale + 1 : ℕ) : ℝ) * DScale := by exact_mod_cast hnat
    refine hprod.trans ?_
    rw [div_le_div_iff₀ (by positivity) hDpos, sq]; nlinarith
  have h2 : ‖(m ^ 2 + c) - mkComplex (qStep cRe cIm d).re (qStep cRe cIm d).im‖ ≤
      (2 : ℝ) / DScale := by
    set xRe : ℤ := d.re ^ 2 - d.im ^ 2; set xIm : ℤ := 2 * d.re * d.im
    have hrem : ∀ x : ℤ, |((x % (DScale : ℤ) : ℤ) : ℝ)| ≤ DScale := fun x ↦ by
      have h0 : (0 : ℝ) ≤ (x % (DScale : ℤ) : ℤ) := by exact_mod_cast Int.emod_nonneg x hDposZ.ne'
      have hl : ((x % (DScale : ℤ) : ℤ) : ℝ) ≤ DScale := by
        exact_mod_cast (Int.emod_lt_of_pos x hDposZ).le
      rwa [abs_of_nonneg h0]
    have hmre : m.re = (d.re : ℝ) / DScale := mkComplex_re _ _
    have hmim : m.im = (d.im : ℝ) / DScale := mkComplex_im _ _
    have hqre : (mkComplex (qStep cRe cIm d).re (qStep cRe cIm d).im).re =
        (((xRe / (DScale : ℤ) : ℤ) : ℝ) + cRe) / DScale := by
      rw [mkComplex_re]; simp only [qStep, xRe]; push_cast; rfl
    have hqim : (mkComplex (qStep cRe cIm d).re (qStep cRe cIm d).im).im =
        (((xIm / (DScale : ℤ) : ℤ) : ℝ) + cIm) / DScale := by
      rw [mkComplex_im]; simp only [qStep, xIm]; push_cast; rfl
    have hreEq : ((m ^ 2 + c) - mkComplex (qStep cRe cIm d).re (qStep cRe cIm d).im).re =
        ((xRe % (DScale : ℤ) : ℤ) : ℝ) / (DScale : ℝ) ^ 2 := by
      have hdiv : ((d.re : ℝ) ^ 2 - (d.im : ℝ) ^ 2) =
          (DScale : ℝ) * ((xRe / (DScale : ℤ) : ℤ) : ℝ) + ((xRe % (DScale : ℤ) : ℤ) : ℝ) := by
        simpa [xRe] using (by exact_mod_cast (Int.mul_ediv_add_emod xRe (DScale : ℤ)).symm :
          (xRe : ℝ) = (DScale : ℝ) * ((xRe / (DScale : ℤ) : ℤ) : ℝ) +
            ((xRe % (DScale : ℤ) : ℤ) : ℝ))
      rw [Complex.sub_re, Complex.add_re, sq, Complex.mul_re, hmre, hmim, mkComplex_re, hqre]
      field_simp [hDne]; linarith
    have himEq : ((m ^ 2 + c) - mkComplex (qStep cRe cIm d).re (qStep cRe cIm d).im).im =
        ((xIm % (DScale : ℤ) : ℤ) : ℝ) / (DScale : ℝ) ^ 2 := by
      have hdiv : 2 * (d.re : ℝ) * (d.im : ℝ) =
          (DScale : ℝ) * ((xIm / (DScale : ℤ) : ℤ) : ℝ) + ((xIm % (DScale : ℤ) : ℤ) : ℝ) := by
        simpa [xIm] using (by exact_mod_cast (Int.mul_ediv_add_emod xIm (DScale : ℤ)).symm :
          (xIm : ℝ) = (DScale : ℝ) * ((xIm / (DScale : ℤ) : ℤ) : ℝ) +
            ((xIm % (DScale : ℤ) : ℤ) : ℝ))
      rw [Complex.sub_im, Complex.add_im, sq, Complex.mul_im, hmre, hmim, mkComplex_im, hqim]
      field_simp [hDne]; linarith
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hreEq, himEq, abs_div, abs_div, abs_of_nonneg (sq_nonneg (DScale : ℝ))]
    have ha : |((xRe % (DScale : ℤ) : ℤ) : ℝ)| / (DScale : ℝ) ^ 2 ≤ 1 / DScale := by
      rw [div_le_div_iff₀ (by positivity) hDpos, sq]; nlinarith [hrem xRe]
    have hb : |((xIm % (DScale : ℤ) : ℤ) : ℝ)| / (DScale : ℝ) ^ 2 ≤ 1 / DScale := by
      rw [div_le_div_iff₀ (by positivity) hDpos, sq]; nlinarith [hrem xIm]
    linarith
  calc ‖Complex.quadraticMap c z - mkComplex (qStep cRe cIm d).re (qStep cRe cIm d).im‖
      ≤ ‖(z - m) * (2 * m + (z - m))‖ +
          ‖(m ^ 2 + c) - mkComplex (qStep cRe cIm d).re (qStep cRe cIm d).im‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ (((d.rad * (2 * normM + d.rad)) / DScale + 1 : ℕ) : ℝ) / DScale + (2 : ℝ) / DScale :=
        add_le_add h1 h2
    _ = ((qStep cRe cIm d).rad : ℝ) / DScale := by simp only [qStep]; push_cast; ring

private lemma inDisk_qIter {cRe cIm : ℤ} {d : CDisk} {z : ℂ} (n : ℕ) (hz : inDisk d z) :
    inDisk (diskIter (qStep cRe cIm) n d) ((Complex.quadraticMap (mkComplex cRe cIm))^[n] z) := by
  induction n generalizing d z with
  | zero => exact hz
  | succ k ih => rw [diskIter, Function.iterate_succ_apply]; exact ih (inDisk_qStep hz)

private lemma inDisk_fIter {c₁Re c₁Im c₂Re c₂Im : ℤ} {d : CDisk} {z : ℂ} (n : ℕ)
    (hz : inDisk d z) :
    inDisk (diskIter (fStep c₁Re c₁Im c₂Re c₂Im) n d)
      ((quarticAuxPoly (mkComplex c₁Re c₁Im) (mkComplex c₂Re c₂Im)).eval^[n] z) := by
  induction n generalizing d z with
  | zero => exact hz
  | succ k ih =>
    rw [diskIter, Function.iterate_succ_apply]
    have h1 : inDisk (fStep c₁Re c₁Im c₂Re c₂Im d) _ :=
      inDisk_qStep (cRe := c₂Re) (cIm := c₂Im) (inDisk_qStep (cRe := c₁Re) (cIm := c₁Im) hz)
    have heq : (quarticAuxPoly (mkComplex c₁Re c₁Im) (mkComplex c₂Re c₂Im)).eval z =
        Complex.quadraticMap (mkComplex c₂Re c₂Im)
          (Complex.quadraticMap (mkComplex c₁Re c₁Im) z) := by
      simp only [eval_quarticAuxPoly, Complex.quadraticMap_def]
    rw [heq]; exact ih h1

private lemma norm_gt_of_inDisk {d : CDisk} {z : ℂ} (hz : inDisk d z) (R : ℕ)
    (hchk : decide ((R * (DScale : ℤ) + d.rad) ^ 2 < d.re ^ 2 + d.im ^ 2) = true) :
    (R : ℝ) < ‖z‖ := by
  have hDpos : (0 : ℝ) < DScale := by norm_num [DScale]
  have hZ : ((R * (DScale : ℤ) + d.rad : ℤ) : ℝ) ^ 2 < (d.re : ℝ) ^ 2 + (d.im : ℝ) ^ 2 := by
    exact_mod_cast of_decide_eq_true hchk
  have hR : ((R : ℝ) + (d.rad : ℝ) / DScale) ^ 2 < ‖mkComplex d.re d.im‖ ^ 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity), mkComplex_re, mkComplex_im,
      div_pow, div_pow, ← add_div,
      show (R : ℝ) + (d.rad : ℝ) / DScale = ((R * (DScale : ℤ) + d.rad : ℤ) : ℝ) / DScale by
        push_cast; ring, div_pow]
    exact div_lt_div_of_pos_right hZ (by positivity)
  have hm : (R : ℝ) + (d.rad : ℝ) / DScale < ‖mkComplex d.re d.im‖ := by
    nlinarith [norm_nonneg (mkComplex d.re d.im), show (0 : ℝ) ≤ (d.rad : ℝ) / DScale by positivity]
  have htri : ‖mkComplex d.re d.im‖ ≤ ‖z‖ + ‖z - mkComplex d.re d.im‖ := by
    calc ‖mkComplex d.re d.im‖ = ‖z - (z - mkComplex d.re d.im)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖z - mkComplex d.re d.im‖ := norm_sub_le _ _
  have hrad : ‖z - mkComplex d.re d.im‖ ≤ (d.rad : ℝ) / DScale := hz
  linarith

private lemma dist_le_of_inDisk {d : CDisk} {z : ℂ} (hz : inDisk d z) (zRe zIm num den : ℤ)
    (hden : 0 < den)
    (hchk : decide ((den * (d.re - zRe)) ^ 2 + (den * (d.im - zIm)) ^ 2 ≤
      (num * (DScale : ℤ) - den * d.rad) ^ 2 ∧
      den * (d.rad : ℤ) ≤ num * (DScale : ℤ)) = true) :
    z ∈ closedBall (mkComplex zRe zIm) ((num : ℝ) / den) := by
  have hDpos : (0 : ℝ) < DScale := by norm_num [DScale]
  have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have hZ := of_decide_eq_true hchk
  have hnonneg : (0 : ℝ) ≤ (num : ℝ) / den - (d.rad : ℝ) / DScale := by
    have h2 : (den : ℝ) * d.rad ≤ (num : ℝ) * DScale := by exact_mod_cast hZ.2
    rw [sub_nonneg, div_le_div_iff₀ hDpos (by exact_mod_cast hden)]; linarith
  have hsq : ‖mkComplex d.re d.im - mkComplex zRe zIm‖ ^ 2 ≤
      ((num : ℝ) / den - (d.rad : ℝ) / DScale) ^ 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
    simp only [Complex.sub_re, Complex.sub_im, mkComplex_re, mkComplex_im]
    have h1 : ((den : ℝ) * ((d.re : ℝ) - zRe)) ^ 2 + ((den : ℝ) * ((d.im : ℝ) - zIm)) ^ 2 ≤
        ((num : ℝ) * DScale - (den : ℝ) * d.rad) ^ 2 := by exact_mod_cast hZ.1
    have hlhs : ((d.re : ℝ) / DScale - (zRe : ℝ) / DScale) ^ 2 +
        ((d.im : ℝ) / DScale - (zIm : ℝ) / DScale) ^ 2 =
        (((den : ℝ) * ((d.re : ℝ) - zRe)) ^ 2 + ((den : ℝ) * ((d.im : ℝ) - zIm)) ^ 2) /
          ((den : ℝ) * DScale) ^ 2 := by field_simp [hdenR, hDpos.ne']
    have hrhs : ((num : ℝ) / den - (d.rad : ℝ) / DScale) ^ 2 =
        ((num : ℝ) * DScale - (den : ℝ) * d.rad) ^ 2 / ((den : ℝ) * DScale) ^ 2 := by
      field_simp [hdenR, hDpos.ne']
    rw [hlhs, hrhs]; exact div_le_div_of_nonneg_right h1 (by positivity)
  have hm : ‖mkComplex d.re d.im - mkComplex zRe zIm‖ ≤ (num : ℝ) / den - (d.rad : ℝ) / DScale := by
    nlinarith [norm_nonneg (mkComplex d.re d.im - mkComplex zRe zIm)]
  rw [mem_closedBall, dist_eq_norm]
  have hrad : ‖z - mkComplex d.re d.im‖ ≤ (d.rad : ℝ) / DScale := hz
  calc ‖z - mkComplex zRe zIm‖ =
    ‖(z - mkComplex d.re d.im) + (mkComplex d.re d.im - mkComplex zRe zIm)‖ := by ring_nf
    _ ≤ ‖z - mkComplex d.re d.im‖ + ‖mkComplex d.re d.im - mkComplex zRe zIm‖ := norm_add_le _ _
    _ ≤ (num : ℝ) / den := by linarith

/-! ### Shared escape and attracting-disk lemmas for `quarticAuxPoly` -/

private lemma not_isBounded_iterate_of_two_mul_le {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hesc : ∀ z : ℂ, R ≤ ‖z‖ → 2 * ‖z‖ ≤ ‖f z‖) {z₀ : ℂ} (hz₀ : R ≤ ‖z₀‖) :
    ¬ IsBounded (Set.range fun n : ℕ ↦ f^[n] z₀) := fun hbdd ↦ by
  have hgrow : ∀ n : ℕ, R * (2 : ℝ) ^ n ≤ ‖f^[n] z₀‖ := fun n ↦ by
    induction n with
    | zero => simpa using hz₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hkR : R ≤ ‖f^[k] z₀‖ := (by nlinarith : R ≤ R * 2 ^ k).trans ih
      calc R * (2 : ℝ) ^ (k + 1) = 2 * (R * 2 ^ k) := by ring
        _ ≤ 2 * ‖f^[k] z₀‖ := by linarith
        _ ≤ ‖f (f^[k] z₀)‖ := hesc _ hkR
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hR)
    (C + 1)).exists
  linarith [hC _ ⟨n, rfl⟩, hgrow n]

private lemma quartic_escape_of_norm_le_one {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1)
    {z : ℂ} (hz : 3 ≤ ‖z‖) : 2 * ‖z‖ ≤ ‖(quarticAuxPoly c₁ c₂).eval z‖ := by
  rw [eval_quarticAuxPoly]
  have htri1 : ‖z‖ ^ 2 - 1 ≤ ‖z ^ 2 + c₁‖ := by
    have h := norm_add_le (z ^ 2 + c₁) (-c₁); rw [add_neg_cancel_right, norm_neg, norm_pow] at h
    linarith
  have hge8 : 8 ≤ ‖z ^ 2 + c₁‖ := by nlinarith
  have hsq1 : (‖z‖ ^ 2 - 1) ^ 2 ≤ ‖z ^ 2 + c₁‖ ^ 2 := by nlinarith
  have htri2 : ‖z ^ 2 + c₁‖ ^ 2 - 1 ≤ ‖(z ^ 2 + c₁) ^ 2 + c₂‖ := by
    have h := norm_add_le ((z ^ 2 + c₁) ^ 2 + c₂) (-c₂)
    rw [add_neg_cancel_right, norm_neg, norm_pow] at h; linarith
  have hpoly : 0 ≤ (‖z‖ - 3) * (‖z‖ ^ 3 + 3 * ‖z‖ ^ 2 + 7 * ‖z‖ + 19) := by positivity
  nlinarith

private lemma norm_le_of_re_im_sq_le {w : ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h : w.re ^ 2 + w.im ^ 2 ≤ b ^ 2) : ‖w‖ ≤ b := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; exact Real.sqrt_le_iff.mpr ⟨hb, h⟩

private lemma closedBall_subset_filledJuliaSet_of_taylor {c₁ c₂ z₀ : ℂ} {r b₀ b₁ b₂ b₃ : ℝ}
    (hr : 0 < r) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (h0 : ‖(quarticAuxPoly c₁ c₂).eval z₀ - z₀‖ ≤ b₀) (h1 : ‖4 * z₀ * (z₀ ^ 2 + c₁)‖ ≤ b₁)
    (h2 : ‖6 * z₀ ^ 2 + 2 * c₁‖ ≤ b₂) (h3 : ‖4 * z₀‖ ≤ b₃)
    (hcontr : b₀ + b₁ * r + b₂ * r ^ 2 + b₃ * r ^ 3 + r ^ 4 ≤ r) :
    closedBall z₀ r ⊆ (quarticAuxPoly c₁ c₂).filledJuliaSet := by
  have hstep : ∀ z ∈ closedBall z₀ r, (quarticAuxPoly c₁ c₂).eval z ∈ closedBall z₀ r := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    set u := z - z₀
    have htaylor : (quarticAuxPoly c₁ c₂).eval z - z₀ =
        ((quarticAuxPoly c₁ c₂).eval z₀ - z₀) + (4 * z₀ * (z₀ ^ 2 + c₁)) * u +
          (6 * z₀ ^ 2 + 2 * c₁) * u ^ 2 + (4 * z₀) * u ^ 3 + u ^ 4 := by
      have hzz : z = z₀ + u := by simp [u]
      rw [hzz]; simp only [eval_quarticAuxPoly]; ring
    have hnu2 : ‖u‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg u]
    have hnu3 : ‖u‖ ^ 3 ≤ r ^ 3 := by nlinarith [norm_nonneg u]
    have hnu4 : ‖u‖ ^ 4 ≤ r ^ 4 := by nlinarith [norm_nonneg u]
    refine (?_ : ‖(quarticAuxPoly c₁ c₂).eval z - z₀‖ ≤
        b₀ + b₁ * r + b₂ * r ^ 2 + b₃ * r ^ 3 + r ^ 4).trans hcontr
    rw [htaylor]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h0 (by rw [norm_mul]; exact mul_le_mul h1 hz (norm_nonneg _) hb₁)))
        (by rw [norm_mul, norm_pow]; exact mul_le_mul h2 hnu2 (by positivity) hb₂)))
        (by rw [norm_mul, norm_pow]; exact mul_le_mul h3 hnu3 (by positivity) hb₃)))
      (by rw [norm_pow]; exact hnu4))
  intro z hz
  have hiter : ∀ n : ℕ, (quarticAuxPoly c₁ c₂).eval^[n] z ∈ closedBall z₀ r := fun n ↦ by
    induction n with
    | zero => exact hz
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  exact Polynomial.mem_filledJuliaSet_iff.mpr
    ((isBounded_closedBall (x := z₀) (r := r)).subset (by rintro _ ⟨n, rfl⟩; exact hiter n))

/-! ### Verified checkpoint traces and certified witnesses for Figures 2–4 -/

private def fig2Trace : List (ℕ × CDisk) :=
  [(8, ⟨-309165, -109850, 18⟩), (8, ⟨-381874, -189407, 47⟩),
   (8, ⟨-440615, -386312, 219⟩), (7, ⟨-4111095, -2045706, 29968⟩)]

private def fig3Trace : List (ℕ × CDisk) :=
  [(5, ⟨-929980, 386235, 56⟩), (5, ⟨-757093, 134951, 317⟩),
   (5, ⟨-904149, 413601, 827⟩), (5, ⟨61527132, -7289796, 30940985⟩)]

private def fig4Trace0 : List (ℕ × CDisk) :=
  [(5, ⟨-303576, -178865, 25⟩), (5, ⟨-213002, -344763, 124⟩), (5, ⟨-234530, -126728, 81⟩),
   (5, ⟨-290040, -244956, 101⟩), (5, ⟨-120290, -205915, 303⟩), (5, ⟨-270142, -180727, 119⟩),
   (5, ⟨-226380, -278435, 237⟩), (5, ⟨-210185, -160814, 220⟩), (5, ⟨-265866, -225939, 188⟩),
   (5, ⟨-176963, -227134, 352⟩), (5, ⟨-247135, -186812, 213⟩), (5, ⟨-231885, -247057, 290⟩),
   (5, ⟨-206687, -188008, 313⟩), (5, ⟨-250057, -215796, 258⟩), (5, ⟨-203472, -227025, 369⟩),
   (5, ⟨-233633, -194640, 288⟩), (5, ⟨-232728, -230593, 326⟩), (5, ⟨-211189, -203106, 360⟩),
   (5, ⟨-239657, -211420, 308⟩), (5, ⟨-216012, -223382, 373⟩), (5, ⟨-227083, -201613, 336⟩),
   (5, ⟨-231613, -221708, 347⟩), (5, ⟨-216332, -210097, 378⟩), (5, ⟨-233109, -210228, 340⟩),
   (5, ⟨-221888, -219891, 379⟩)]

private def fig4TraceC2 : List (ℕ × CDisk) :=
  [(5, ⟨-644972, 165700, 17⟩), (5, ⟨-541606, 241067, 67⟩), (5, ⟨-205803, 119534, 277⟩),
   (5, ⟨-325673, -155939, 101⟩), (5, ⟨-283949, -398689, 392⟩), (5, ⟨-243807, -103433, 373⟩),
   (5, ⟨-309948, -245928, 348⟩), (5, ⟨-59434, -208663, 1465⟩), (5, ⟨-281246, -171066, 321⟩),
   (5, ⟨-237140, -300278, 641⟩), (5, ⟨-207035, -141805, 557⟩), (5, ⟨-278394, -226176, 395⟩),
   (5, ⟨-157151, -237366, 866⟩), (5, ⟨-253058, -178383, 403⟩), (5, ⟨-237848, -257646, 551⟩),
   (5, ⟨-199457, -178818, 598⟩), (5, ⟨-257715, -214939, 420⟩), (5, ⟨-196180, -234135, 651⟩),
   (5, ⟨-235712, -188353, 448⟩), (5, ⟨-236664, -235753, 497⟩), (5, ⟨-205531, -199965, 557⟩),
   (5, ⟨-244078, -210019, 431⟩), (5, ⟨-213359, -227778, 546⟩), (5, ⟨-227149, -197629, 461⟩),
   (5, ⟨-234277, -224105, 465⟩), (5, ⟨-212871, -209467, 515⟩), (5, ⟨-235454, -208827, 435⟩),
   (5, ⟨-221086, -222493, 491⟩), (5, ⟨-223957, -204415, 458⟩), (5, ⟨-231722, -217996, 444⟩),
   (4, ⟨-218964, -216737, 480⟩)]

private lemma fig4Trace0_eq :
    diskIter (fStep (-765000) 110000 (-760000) 100000) 125 ⟨0, 0, 0⟩ =
      ⟨-221888, -219891, 379⟩ :=
  (by decide : traceLen fig4Trace0 = 125) ▸ traceFinal_eq (by decide)

private lemma fig4TraceC2_eq :
    diskIter (fStep (-765000) 110000 (-760000) 100000) 154 ⟨-760000, 100000, 0⟩ =
      ⟨-218964, -216737, 480⟩ :=
  (by decide : traceLen fig4TraceC2 = 154) ▸ traceFinal_eq (by decide)

/-- **Figure 2 witness** (`Review.tex:460–464`): for $c_1 = c_2 = -0.76 + 0.1i$, $0$ escapes
beyond norm $2$ at iterate $31$, so $J_{c_1, c_2}$ is a totally disconnected Cantor set and
$K_{c_1, c_2}$ is totally disconnected. -/
theorem fig2_totallyDisconnected_complexAlternatedJuliaSet :
    let c₁ : ℂ := (-76 / 100 : ℂ) + (1 / 10 : ℂ) * Complex.I
    let c₂ : ℂ := (-76 / 100 : ℂ) + (1 / 10 : ℂ) * Complex.I
    Descriptive.IsCantorSet (complexAlternatedJuliaSet c₁ c₂) ∧
      IsTotallyDisconnected (complexAlternatedJuliaSet c₁ c₂) ∧
      IsTotallyDisconnected (complexAlternatedFilledJuliaSet c₁ c₂) ∧
      ¬ IsConnected (complexAlternatedJuliaSet c₁ c₂) := by
  intro c₁ c₂
  have hcEq : c₁ = mkComplex (-760000) 100000 := by
    apply Complex.ext <;> simp [c₁, mkComplex_re, mkComplex_im, DScale] <;> norm_num
  have h0disk : inDisk ⟨0, 0, 0⟩ (0 : ℂ) := by simp [inDisk, mkComplex]
  have htr : traceFinal (qStep (-760000) 100000) ⟨0, 0, 0⟩ fig2Trace =
      some ⟨-4111095, -2045706, 29968⟩ := by decide
  have hlen : traceLen fig2Trace = 31 := by decide
  have hq31 : diskIter (qStep (-760000) 100000) 31 ⟨0, 0, 0⟩ =
      ⟨-4111095, -2045706, 29968⟩ := hlen ▸ traceFinal_eq htr
  have h31 : 2 < ‖(Complex.quadraticMap c₁)^[31] 0‖ := by
    rw [hcEq]
    have hmem := inDisk_qIter (cRe := -760000) (cIm := 100000) 31 h0disk
    rw [hq31] at hmem
    simpa only [Nat.cast_ofNat] using norm_gt_of_inDisk hmem 2 (by decide)
  have hnotM : c₁ ∉ Complex.mandelbrotSet := fun hM ↦ by
    have hle := Complex.mem_mandelbrotSet_iff_forall_norm_iterate_le_two.mp hM 31
    linarith
  have hnconn : ¬ IsConnected (Dynamics.juliaSet (Complex.quadraticMap c₁)) := by
    rwa [← mem_mandelbrotSet_iff_isConnected_juliaSet]
  rcases isConnected_or_isTotallyDisconnected_quadraticMap c₁ with ⟨hconn, _⟩ | ⟨htdJ, htdK, hcan⟩
  · exact absurd hconn hnconn
  · have hc₂ : c₂ = c₁ := rfl
    rw [hc₂, complexAlternatedJuliaSet_self, complexAlternatedFilledJuliaSet_self]
    exact ⟨hcan, htdJ, htdK, hnconn⟩

/-- **Figure 3 witness** (`Review.tex:466–471`): for $c_1 = -0.76 + 0.1i$ and
$c_2 = -0.76 + 0.15i$, $c_1 \ne c_2$ and both $J_{c_1, c_2}$ and $K_{c_1, c_2}$ are disconnected
yet not totally disconnected. -/
theorem fig3_disconnected_complexAlternatedJuliaSet :
    let c₁ : ℂ := (-76 / 100 : ℂ) + (1 / 10 : ℂ) * Complex.I
    let c₂ : ℂ := (-76 / 100 : ℂ) + (15 / 100 : ℂ) * Complex.I
    c₁ ≠ c₂ ∧
      ¬ IsConnected (complexAlternatedJuliaSet c₁ c₂) ∧
      ¬ IsTotallyDisconnected (complexAlternatedJuliaSet c₁ c₂) ∧
      ¬ IsConnected (complexAlternatedFilledJuliaSet c₁ c₂) ∧
      ¬ IsTotallyDisconnected (complexAlternatedFilledJuliaSet c₁ c₂) := by
  intro c₁ c₂
  have hcne : c₁ ≠ c₂ := fun h ↦ by
    have him := congrArg Complex.im h; simp [c₁, c₂] at him; norm_num at him
  have hc₁Eq : c₁ = mkComplex (-760000) 100000 := by
    apply Complex.ext <;> simp [c₁, mkComplex_re, mkComplex_im, DScale] <;> norm_num
  have hc₂Eq : c₂ = mkComplex (-760000) 150000 := by
    apply Complex.ext <;> simp [c₂, mkComplex_re, mkComplex_im, DScale] <;> norm_num
  have hc₁_le : ‖c₁‖ ≤ 1 := by refine norm_le_of_re_im_sq_le (by norm_num) ?_; simp [c₁]; norm_num
  have hc₂_le : ‖c₂‖ ≤ 1 := by refine norm_le_of_re_im_sq_le (by norm_num) ?_; simp [c₂]; norm_num
  have hc₂disk : inDisk ⟨-760000, 150000, 0⟩ c₂ := by rw [hc₂Eq]; simp [inDisk]
  have htr : traceFinal (fStep (-760000) 100000 (-760000) 150000) ⟨-760000, 150000, 0⟩
      fig3Trace = some ⟨61527132, -7289796, 30940985⟩ := by decide
  have hlen : traceLen fig3Trace = 20 := by decide
  have hf20 : diskIter (fStep (-760000) 100000 (-760000) 150000) 20 ⟨-760000, 150000, 0⟩ =
      ⟨61527132, -7289796, 30940985⟩ := hlen ▸ traceFinal_eq htr
  have h20 : 3 ≤ ‖(quarticAuxPoly c₁ c₂).eval^[20] c₂‖ := by
    rw [hc₁Eq, hc₂Eq]
    have hmem := inDisk_fIter (c₁Re := -760000) (c₁Im := 100000) (c₂Re := -760000)
      (c₂Im := 150000) 20 (hc₂Eq ▸ hc₂disk)
    rw [hf20] at hmem
    exact (by simpa only [Nat.cast_ofNat] using norm_gt_of_inDisk hmem 3 (by decide) :
      (3 : ℝ) < _).le
  have hc₂_unbdd : ¬ IsBounded (complexAlternatedOrbit c₁ c₂ c₂) := fun hbdd ↦ by
    have hQ : IsBounded (Set.range fun n : ℕ ↦ (quarticAuxPoly c₁ c₂).eval^[n] c₂) :=
      (isBounded_quarticAuxOrbit_iff_complexAlternatedOrbit c₁ c₂ c₂).mpr hbdd
    have hQ20 : IsBounded (Set.range fun n : ℕ ↦
        (quarticAuxPoly c₁ c₂).eval^[n] ((quarticAuxPoly c₁ c₂).eval^[20] c₂)) :=
      hQ.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + 20, (Function.iterate_add_apply _ n 20 c₂).symm⟩)
    exact not_isBounded_iterate_of_two_mul_le (by norm_num)
      (fun _ hz ↦ quartic_escape_of_norm_le_one hc₁_le hc₂_le hz) h20 hQ20
  obtain ⟨w, hw⟩ := exists_sq_eq_neg c₁
  have hw_unbdd : ¬ IsBounded (complexAlternatedOrbit c₁ c₂ w) := fun hbdd ↦
    hc₂_unbdd ((isBounded_complexAlternatedOrbit_of_sq_eq_neg_iff hw).mp hbdd)
  have hnconnJ : ¬ IsConnected (complexAlternatedJuliaSet c₁ c₂) :=
    not_isConnected_complexAlternatedJuliaSet_of_unbounded hw (Or.inr (Or.inl hw_unbdd))
  set z₀ : ℂ := (-309104 / 1000000 : ℂ) + (91788 / 1000000 : ℂ) * Complex.I
  have hball_sub : closedBall z₀ (1 / 100) ⊆ (quarticAuxPoly c₁ c₂).filledJuliaSet := by
    refine closedBall_subset_filledJuliaSet_of_taylor (r := 1 / 100)
      (b₀ := 1 / 100000) (b₁ := 9 / 10) (b₂ := 11 / 10) (b₃ := 13 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num)
    · refine norm_le_of_re_im_sq_le (by norm_num) ?_
      simp [c₁, c₂, z₀, sq, Complex.mul_re, Complex.mul_im]; norm_num
    · refine norm_le_of_re_im_sq_le (by norm_num) ?_
      simp [c₁, z₀, sq, Complex.mul_re, Complex.mul_im]; norm_num
    · refine norm_le_of_re_im_sq_le (by norm_num) ?_
      simp [c₁, z₀, sq, Complex.mul_re, Complex.mul_im]; norm_num
    · refine norm_le_of_re_im_sq_le (by norm_num) ?_; simp [z₀]; norm_num
  have hint_ne : (interior (quarticAuxPoly c₁ c₂).filledJuliaSet).Nonempty :=
    ⟨z₀, interior_maximal (ball_subset_closedBall.trans hball_sub) isOpen_ball
      (mem_ball_self (by norm_num))⟩
  have hntdJ : ¬ IsTotallyDisconnected (complexAlternatedJuliaSet c₁ c₂) := by
    rw [complexAlternatedJuliaSet_eq_juliaSet_quarticAuxPoly]
    exact not_isTotallyDisconnected_juliaSet_of_interior_nonempty (by simp) hint_ne
  exact ⟨hcne, hnconnJ, hntdJ,
    (isConnected_complexAlternatedFilledJuliaSet_iff_juliaSet c₁ c₂).not.mpr hnconnJ,
    (isTotallyDisconnected_complexAlternatedFilledJuliaSet_iff_juliaSet c₁ c₂).not.mpr hntdJ⟩

/-- **Figure 4 witness** (`Review.tex:473–478`): for $c_1 = -0.765 + 0.11i$ and
$c_2 = -0.76 + 0.1i$, $c_1 \ne c_2$ and both $J_{c_1, c_2}$ and $K_{c_1, c_2}$ are connected. -/
theorem fig4_connected_complexAlternatedJuliaSet :
    let c₁ : ℂ := (-765 / 1000 : ℂ) + (11 / 100 : ℂ) * Complex.I
    let c₂ : ℂ := (-76 / 100 : ℂ) + (1 / 10 : ℂ) * Complex.I
    c₁ ≠ c₂ ∧
      IsConnected (complexAlternatedJuliaSet c₁ c₂) ∧
      IsConnected (complexAlternatedFilledJuliaSet c₁ c₂) := by
  intro c₁ c₂
  have hcne : c₁ ≠ c₂ := fun h ↦ by
    have hre := congrArg Complex.re h; simp [c₁, c₂] at hre; norm_num at hre
  have hc₁Eq : c₁ = mkComplex (-765000) 110000 := by
    apply Complex.ext <;> simp [c₁, mkComplex_re, mkComplex_im, DScale] <;> norm_num
  have hc₂Eq : c₂ = mkComplex (-760000) 100000 := by
    apply Complex.ext <;> simp [c₂, mkComplex_re, mkComplex_im, DScale] <;> norm_num
  set z₀ : ℂ := mkComplex (-225521) (-213198)
  have hball_sub : closedBall z₀ (1 / 125) ⊆ (quarticAuxPoly c₁ c₂).filledJuliaSet := by
    refine closedBall_subset_filledJuliaSet_of_taylor (r := 1 / 125)
      (b₀ := 1 / 100000) (b₁ := 9771 / 10000) (b₂ := 17 / 10) (b₃ := 125 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num)
    · refine norm_le_of_re_im_sq_le (by norm_num) ?_
      simp [c₁, c₂, z₀, mkComplex, DScale, sq, Complex.mul_re, Complex.mul_im]; norm_num
    · refine norm_le_of_re_im_sq_le (by norm_num) ?_
      simp [c₁, z₀, mkComplex, DScale, sq, Complex.mul_re, Complex.mul_im]; norm_num
    · refine norm_le_of_re_im_sq_le (by norm_num) ?_
      simp [c₁, z₀, mkComplex, DScale, sq, Complex.mul_re, Complex.mul_im]; norm_num
    · refine norm_le_of_re_im_sq_le (by norm_num) ?_; simp [z₀, mkComplex, DScale]; norm_num
  have mem_K_of_iter : ∀ (z : ℂ) (n : ℕ),
      (quarticAuxPoly c₁ c₂).eval^[n] z ∈ closedBall z₀ (1 / 125) →
      IsBounded (complexAlternatedOrbit c₁ c₂ z) := fun z n hn ↦ by
    have hzK : z ∈ (quarticAuxPoly c₁ c₂).filledJuliaSet := by
      have hnK := hball_sub hn
      have hpre := (quarticAuxPoly c₁ c₂).preimage_filledJuliaSet
      clear hn
      induction n generalizing z with
      | zero => exact hnK
      | succ k ih =>
        rw [Function.iterate_succ_apply] at hnK
        have hstep : z ∈ (quarticAuxPoly c₁ c₂).eval ⁻¹' (quarticAuxPoly c₁ c₂).filledJuliaSet :=
          ih _ hnK
        rwa [hpre] at hstep
    rw [← complexAlternatedFilledJuliaSet_eq_filledJuliaSet_quarticAuxPoly,
      mem_complexAlternatedFilledJuliaSet_iff] at hzK
    exact hzK
  have h0_mem : (quarticAuxPoly c₁ c₂).eval^[125] 0 ∈ closedBall z₀ (1 / 125) := by
    rw [hc₁Eq, hc₂Eq]
    have hmem := inDisk_fIter (c₁Re := -765000) (c₁Im := 110000) (c₂Re := -760000)
      (c₂Im := 100000) 125 (by simp [inDisk, mkComplex] : inDisk ⟨0, 0, 0⟩ 0)
    rw [fig4Trace0_eq] at hmem
    simpa only [z₀, show ((1 : ℤ) : ℝ) / ((125 : ℤ) : ℝ) = 1 / 125 by norm_num] using
      dist_le_of_inDisk hmem (-225521) (-213198) 1 125 (by norm_num) (by decide)
  have hc₂_mem : (quarticAuxPoly c₁ c₂).eval^[154] c₂ ∈ closedBall z₀ (1 / 125) := by
    rw [hc₁Eq, hc₂Eq]
    have hmem := inDisk_fIter (c₁Re := -765000) (c₁Im := 110000) (c₂Re := -760000)
      (c₂Im := 100000) 154 (by simp [inDisk] : inDisk ⟨-760000, 100000,
        0⟩ (mkComplex (-760000) 100000))
    rw [fig4TraceC2_eq] at hmem
    simpa only [z₀, show ((1 : ℤ) : ℝ) / ((125 : ℤ) : ℝ) = 1 / 125 by norm_num] using
      dist_le_of_inDisk hmem (-225521) (-213198) 1 125 (by norm_num) (by decide)
  have hconnJ : IsConnected (complexAlternatedJuliaSet c₁ c₂) := by
    rw [isConnected_complexAlternatedJuliaSet_iff]
    refine ⟨mem_K_of_iter 0 125 h0_mem, fun w hw ↦ ?_⟩
    exact (isBounded_complexAlternatedOrbit_of_sq_eq_neg_iff hw).mpr (mem_K_of_iter c₂ 154 hc₂_mem)
  exact ⟨hcne, hconnJ, (isConnected_complexAlternatedFilledJuliaSet_iff_juliaSet c₁ c₂).mpr hconnJ⟩

end Papers.arxiv_2507_02133

end
