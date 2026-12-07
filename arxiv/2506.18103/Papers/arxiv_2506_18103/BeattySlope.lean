module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "A study of a family of
   self-referential sequences", arXiv:2506.18103 (v2), https://arxiv.org/abs/2506.18103.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Beatty.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2506_18103.Defs

/-!
# Quadratic Slopes and Beatty Induction Engines for Families A and B

Formalizes the algebraic slope identities and inductive floor-ceiling shift machinery used in
Section 3 (`sec:beatty`) of Benoit Cloitre, *A study of a family of self-referential sequences*
(`arXiv:2506.18103v2`), covering:
- Irrational quadratic slopes $r_A = \frac{Z + \sqrt{Z^2 + 4}}{2}$ and
  $r_B = \frac{Z + 1 + \sqrt{Z^2 + 2Z - 3}}{2}$,
- Inductive non-homogeneous Beatty verification lemmas `familyA_beatty_induction` and
  `familyB_beatty_induction` for $S(x, Z+1, Z)$ and $S(x, Z, Z+1)$.
-/

public section

namespace Papers.arxiv_2506_18103

/-- Irrational slope $r_A = \frac{Z + \sqrt{Z^2 + 4}}{2}$ governing Family A $S(x, Z+1, Z)$
(Proposition 3.1). -/
noncomputable def slopeA (Z : ℤ) : ℝ :=
  ((Z : ℝ) + Real.sqrt ((Z : ℝ) ^ 2 + 4)) / 2

/-- Irrational slope $r_B = \frac{Z + 1 + \sqrt{Z^2 + 2Z - 3}}{2}$ governing Family B
$S(x, Z, Z+1)$ (Proposition 3.3). -/
noncomputable def slopeB (Z : ℤ) : ℝ :=
  ((Z : ℝ) + 1 + Real.sqrt ((Z : ℝ) ^ 2 + 2 * (Z : ℝ) - 3)) / 2

/-- Relation between `slopeA Z` and `Beatty.fraenkelAlpha` from
`PaperLib.NumberTheory.Beatty.Basic`. -/
theorem slopeA_eq_fraenkelAlpha_add (Z : ℕ) :
    slopeA Z = Beatty.fraenkelAlpha Z + (Z : ℝ) - 1 := by
  simp only [slopeA, Beatty.fraenkelAlpha_def]
  push_cast
  ring

/-- Quadratic equation $r_A^2 - Z r_A - 1 = 0$ satisfied by `slopeA Z`. -/
theorem slopeA_sq (Z : ℤ) :
    slopeA Z ^ 2 - (Z : ℝ) * slopeA Z - 1 = 0 := by
  have hnonneg : (0 : ℝ) ≤ (Z : ℝ) ^ 2 + 4 := by positivity
  have hsq : Real.sqrt ((Z : ℝ) ^ 2 + 4) ^ 2 = (Z : ℝ) ^ 2 + 4 := Real.sq_sqrt hnonneg
  dsimp [slopeA]
  calc (((Z : ℝ) + Real.sqrt ((Z : ℝ) ^ 2 + 4)) / 2) ^ 2 -
        (Z : ℝ) * (((Z : ℝ) + Real.sqrt ((Z : ℝ) ^ 2 + 4)) / 2) - 1
      = (Real.sqrt ((Z : ℝ) ^ 2 + 4) ^ 2 - ((Z : ℝ) ^ 2 + 4)) / 4 := by ring
    _ = 0 := by rw [hsq]; ring

/-- Bounds $Z < r_A < Z + 1$ for $Z \ge 2$. -/
theorem slopeA_bounds {Z : ℤ} (hZ : 2 ≤ Z) :
    (Z : ℝ) < slopeA Z ∧ slopeA Z < (Z : ℝ) + 1 := by
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hlt1 : (Z : ℝ) < Real.sqrt ((Z : ℝ) ^ 2 + 4) := by
    conv_lhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (Z : ℝ))]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hlt2 : Real.sqrt ((Z : ℝ) ^ 2 + 4) < (Z : ℝ) + 2 := by
    conv_rhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (Z : ℝ) + 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  dsimp [slopeA]
  constructor <;> linarith

/-- Irrationality of `slopeA Z` for $Z \ge 2$ (via `Beatty.irrational_fraenkelAlpha`). -/
theorem irrational_slopeA {Z : ℤ} (hZ : 2 ≤ Z) : Irrational (slopeA Z) := by
  have hZnat : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg (by omega)
  have hirr := Beatty.irrational_fraenkelAlpha (a := Z.toNat) (by omega)
  have heq : slopeA Z = Beatty.fraenkelAlpha Z.toNat + ((Z - 1 : ℤ) : ℝ) := by
    have h1 := slopeA_eq_fraenkelAlpha_add Z.toNat
    conv_lhs at h1 => rw [hZnat]
    push_cast at h1 ⊢
    have hZnat_r : (Z.toNat : ℝ) = (Z : ℝ) := by exact_mod_cast hZnat
    linarith
  rw [heq]
  exact hirr.add_intCast (Z - 1)

/-- Reciprocal identity $1 / r_A = r_A - Z$. -/
theorem one_div_slopeA {Z : ℤ} (hZ : 2 ≤ Z) :
    1 / slopeA Z = slopeA Z - (Z : ℝ) := by
  have hpos : 0 < slopeA Z := by
    have := (slopeA_bounds hZ).1
    have : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
    linarith
  have hne : slopeA Z ≠ 0 := ne_of_gt hpos
  have hsq := slopeA_sq Z
  field_simp
  linarith

/-- Quadratic equation $r_B^2 - (Z + 1) r_B + 1 = 0$ satisfied by `slopeB Z`. -/
theorem slopeB_sq {Z : ℤ} (hZ : 2 ≤ Z) :
    slopeB Z ^ 2 - ((Z : ℝ) + 1) * slopeB Z + 1 = 0 := by
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hnonneg : (0 : ℝ) ≤ (Z : ℝ) ^ 2 + 2 * (Z : ℝ) - 3 := by nlinarith
  have hsq : Real.sqrt ((Z : ℝ) ^ 2 + 2 * (Z : ℝ) - 3) ^ 2 =
      (Z : ℝ) ^ 2 + 2 * (Z : ℝ) - 3 := Real.sq_sqrt hnonneg
  dsimp [slopeB]
  calc (((Z : ℝ) + 1 + Real.sqrt ((Z : ℝ) ^ 2 + 2 * (Z : ℝ) - 3)) / 2) ^ 2 -
        ((Z : ℝ) + 1) * (((Z : ℝ) + 1 + Real.sqrt ((Z : ℝ) ^ 2 + 2 * (Z : ℝ) - 3)) / 2) + 1
      = (Real.sqrt ((Z : ℝ) ^ 2 + 2 * (Z : ℝ) - 3) ^ 2 - ((Z : ℝ) ^ 2 + 2 * (Z : ℝ) - 3)) / 4 := by
        ring
    _ = 0 := by rw [hsq]; ring

/-- Bounds $Z < r_B < Z + 1$ for $Z \ge 2$. -/
theorem slopeB_bounds {Z : ℤ} (hZ : 2 ≤ Z) :
    (Z : ℝ) < slopeB Z ∧ slopeB Z < (Z : ℝ) + 1 := by
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hnonneg : (0 : ℝ) ≤ (Z : ℝ) ^ 2 + 2 * (Z : ℝ) - 3 := by nlinarith
  have hlt1 : (Z : ℝ) - 1 < Real.sqrt ((Z : ℝ) ^ 2 + 2 * (Z : ℝ) - 3) := by
    conv_lhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (Z : ℝ) - 1)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hlt2 : Real.sqrt ((Z : ℝ) ^ 2 + 2 * (Z : ℝ) - 3) < (Z : ℝ) + 1 := by
    conv_rhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (Z : ℝ) + 1)]
    exact Real.sqrt_lt_sqrt hnonneg (by nlinarith)
  dsimp [slopeB]
  constructor <;> linarith

/-- Reciprocal identity $1 / r_B = Z + 1 - r_B$. -/
theorem one_div_slopeB {Z : ℤ} (hZ : 2 ≤ Z) :
    1 / slopeB Z = (Z : ℝ) + 1 - slopeB Z := by
  have hpos : 0 < slopeB Z := by
    have := (slopeB_bounds hZ).1
    have : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
    linarith
  have hne : slopeB Z ≠ 0 := ne_of_gt hpos
  have hsq := slopeB_sq hZ
  field_simp
  linarith

/-- Irrationality of `slopeB Z` for $Z \ge 2$. -/
theorem irrational_slopeB {Z : ℤ} (hZ : 2 ≤ Z) : Irrational (slopeB Z) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  have hsq := slopeB_sq hZ
  have hb_ne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hquad_real : ((a : ℝ) / (b : ℝ)) ^ 2 - ((Z : ℝ) + 1) * ((a : ℝ) / (b : ℝ)) + 1 = 0 := by
    rw [← hab]
    exact hsq
  have hquad_mul : (a : ℝ) ^ 2 - ((Z : ℝ) + 1) * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 = 0 := by
    field_simp [hb_ne] at hquad_real
    linarith
  have hquad_int : a ^ 2 - (Z + 1) * a * b + b ^ 2 = 0 := by exact_mod_cast hquad_mul
  let g : ℤ := (a.gcd b : ℤ)
  have hg_pos : 0 < g := by
    dsimp [g]
    exact_mod_cast Nat.gcd_pos_of_pos_right a.natAbs (Int.natAbs_pos.mpr hb)
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
  change a = g * a' at ha'
  change b = g * b' at hb'
  have hquad' : a' ^ 2 - (Z + 1) * a' * b' + b' ^ 2 = 0 := by
    have hmul : g ^ 2 * (a' ^ 2 - (Z + 1) * a' * b' + b' ^ 2) = 0 := by
      calc g ^ 2 * (a' ^ 2 - (Z + 1) * a' * b' + b' ^ 2)
          = (g * a') ^ 2 - (Z + 1) * (g * a') * (g * b') + (g * b') ^ 2 := by ring
        _ = a ^ 2 - (Z + 1) * a * b + b ^ 2 := by rw [← ha', ← hb']
        _ = 0 := hquad_int
    exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith)
  have hcop : IsCoprime a' b' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hgcd_eq : (Nat.gcd (g * a').natAbs (g * b').natAbs : ℤ) = g := by
      rw [← ha', ← hb']
      rfl
    have hmul_gcd : (Nat.gcd (g * a').natAbs (g * b').natAbs : ℤ) =
        g * (Nat.gcd a'.natAbs b'.natAbs : ℤ) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left, Nat.cast_mul]
      rw [show (g.natAbs : ℤ) = g from rfl]
    have : g * (Nat.gcd a'.natAbs b'.natAbs : ℤ) = g * 1 := by linarith
    exact_mod_cast mul_left_cancel₀ (ne_of_gt hg_pos) this
  have hb'_dvd : b' ∣ 1 := by
    have hdvd : b' ∣ a' * a' := ⟨a' * (Z + 1) - b', by linarith⟩
    have hb'_dvd_a' : b' ∣ a' := hcop.symm.dvd_of_dvd_mul_left hdvd
    exact hcop.symm.dvd_of_dvd_mul_left (by simpa [mul_one] using hb'_dvd_a')
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hb'_dvd) with rfl | rfl
  · have ha'_dvd : a' ∣ 1 := ⟨Z + 1 - a', by linarith⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ha'_dvd) with rfl | rfl <;> omega
  · have ha'_dvd : a' ∣ 1 := ⟨-(Z + 1) - a', by linarith⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ha'_dvd) with rfl | rfl <;> omega

/-- Equivalence $\lfloor n r_A + 1 \rfloor = \lceil n r_A \rceil$ for $Z \ge 2$ and $n \ge 1$
(Proposition 3.1). -/
theorem floor_slopeA_add_one_eq_ceil {Z : ℤ} (hZ : 2 ≤ Z) {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n : ℝ) * slopeA Z + 1⌋ = ⌈(n : ℝ) * slopeA Z⌉ := by
  have hirr := irrational_slopeA hZ
  have hne_int : ∀ N : ℤ, (n : ℝ) * slopeA Z ≠ (N : ℝ) := by
    intro N hN
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat : slopeA Z = (N : ℝ) / (n : ℝ) := by
      rw [eq_div_iff hn0]
      linarith
    have : ¬ Irrational (slopeA Z) := by
      rw [hrat]
      exact_mod_cast Rat.not_irrational ((N : ℚ) / (n : ℚ))
    exact this hirr
  have hlt : (⌊(n : ℝ) * slopeA Z⌋ : ℝ) < (n : ℝ) * slopeA Z :=
    lt_of_le_of_ne (Int.floor_le _) (hne_int _).symm
  have hle : (n : ℝ) * slopeA Z ≤ ((⌊(n : ℝ) * slopeA Z⌋ + 1 : ℤ) : ℝ) := by
    push_cast; exact le_of_lt (Int.lt_floor_add_one _)
  rw [Int.floor_add_one, Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, hle⟩]

/-- Equivalence $\lfloor n r_B + 1 \rfloor = \lceil n r_B \rceil$ for $Z \ge 2$ and $n \ge 1$
(Proposition 3.3 and Theorem 3.4). -/
theorem floor_slopeB_add_one_eq_ceil {Z : ℤ} (hZ : 2 ≤ Z) {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n : ℝ) * slopeB Z + 1⌋ = ⌈(n : ℝ) * slopeB Z⌉ := by
  have hirr := irrational_slopeB hZ
  have hne_int : ∀ N : ℤ, (n : ℝ) * slopeB Z ≠ (N : ℝ) := by
    intro N hN
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat : slopeB Z = (N : ℝ) / (n : ℝ) := by
      rw [eq_div_iff hn0]
      linarith
    have : ¬ Irrational (slopeB Z) := by
      rw [hrat]
      exact_mod_cast Rat.not_irrational ((N : ℚ) / (n : ℚ))
    exact this hirr
  have hlt : (⌊(n : ℝ) * slopeB Z⌋ : ℝ) < (n : ℝ) * slopeB Z :=
    lt_of_le_of_ne (Int.floor_le _) (hne_int _).symm
  have hle : (n : ℝ) * slopeB Z ≤ ((⌊(n : ℝ) * slopeB Z⌋ + 1 : ℤ) : ℝ) := by
    push_cast; exact le_of_lt (Int.lt_floor_add_one _)
  rw [Int.floor_add_one, Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, hle⟩]

/-- Helper inequality $a + b / c \le d \iff a c + b \le d c$ for $0 < c$. -/
theorem add_div_le_iff {a b c d : ℝ} (hc : 0 < c) :
    a + b / c ≤ d ↔ a * c + b ≤ d * c := by
  constructor
  · intro h
    have h1 : b / c ≤ d - a := by linarith
    have h2 : b ≤ (d - a) * c := (div_le_iff₀ hc).mp h1
    linarith
  · intro h
    have h1 : b ≤ (d - a) * c := by linarith
    have h2 : b / c ≤ d - a := (div_le_iff₀ hc).mpr h1
    linarith

/-- Helper inequality $d < a + b / c \iff d c < a c + b$ for $0 < c$. -/
theorem lt_add_div_iff {a b c d : ℝ} (hc : 0 < c) :
    d < a + b / c ↔ d * c < a * c + b := by
  constructor
  · intro h
    have h1 : d - a < b / c := by linarith
    have h2 : (d - a) * c < b := (lt_div_iff₀ hc).mp h1
    linarith
  · intro h
    have h1 : (d - a) * c < b := by linarith
    have h2 : d - a < b / c := (lt_div_iff₀ hc).mpr h1
    linarith

section PrivateHelpers

private theorem ceil_sub_intCast_real (C : ℤ) (u : ℝ) :
    ⌈(C : ℝ) - u⌉ = C - ⌊u⌋ := by
  have h1 : (C : ℝ) - u = -u + (C : ℝ) := by ring
  rw [h1, Int.ceil_add_intCast, Int.ceil_neg]
  ring

private theorem floor_beatty_strictMono {r : ℝ} (hr : 2 ≤ r) (γ : ℝ) :
    StrictMono (fun n : ℕ ↦ ⌊(n : ℝ) * r - γ⌋) := by
  intro a b hab
  have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hle : ((⌊(a : ℝ) * r - γ⌋ + 1 : ℤ) : ℝ) ≤ (b : ℝ) * r - γ := by
    have hfl : (⌊(a : ℝ) * r - γ⌋ : ℝ) ≤ (a : ℝ) * r - γ := Int.floor_le _
    push_cast
    nlinarith
  have hfl_le : ⌊(a : ℝ) * r - γ⌋ + 1 ≤ ⌊(b : ℝ) * r - γ⌋ := Int.le_floor.mpr hle
  dsimp
  omega

private theorem floor_beatty_eq_iff_ceil {r : ℝ} (hr : 0 < r) (γ : ℝ) (m : ℕ) (k : ℤ) :
    ⌊(m : ℝ) * r - γ⌋ = k ↔
      ⌈((k : ℝ) + γ) / r⌉ ≤ (m : ℤ) ∧ (m : ℤ) < ⌈((k : ℝ) + 1 + γ) / r⌉ := by
  rw [Int.floor_eq_iff]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨Int.ceil_le.mpr ?_, Int.lt_ceil.mpr ?_⟩
    · rw [div_le_iff₀ hr]; push_cast; linarith
    · rw [lt_div_iff₀ hr]; push_cast; linarith
  · rintro ⟨hlo, hhi⟩
    have hlo' : ((k : ℝ) + γ) / r ≤ (m : ℝ) := by
      have := Int.ceil_le.mp hlo
      exact_mod_cast this
    have hhi' : (m : ℝ) < ((k : ℝ) + 1 + γ) / r := by
      have := Int.lt_ceil.mp hhi
      exact_mod_cast this
    rw [div_le_iff₀ hr] at hlo'
    rw [lt_div_iff₀ hr] at hhi'
    constructor <;> linarith

end PrivateHelpers

/-- Non-integrality criterion for Family A Beatty phases $m r_A - \frac{M r_A - 1}{r_A + 1}$. -/
theorem familyA_not_int {Z M : ℤ} (hZ : 2 ≤ Z)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (m : ℤ) * Z ≠ M + 1) (m : ℕ) (hm : 1 ≤ m) :
    ¬ ∃ N : ℤ, (m : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1)) = (N : ℝ) := by
  rintro ⟨N, hN⟩
  let rA := slopeA Z
  have hrA_bounds := slopeA_bounds hZ
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hrA1_ne : rA + 1 ≠ 0 := by linarith [hrA_bounds.1]
  have hclear : ((m : ℝ) * rA) * (rA + 1) - ((M : ℝ) * rA - 1) = (N : ℝ) * (rA + 1) := by
    calc ((m : ℝ) * rA) * (rA + 1) - ((M : ℝ) * rA - 1)
        = ((m : ℝ) * rA - ((M : ℝ) * rA - 1) / (rA + 1)) * (rA + 1) := by
            rw [sub_mul, div_mul_cancel₀ _ hrA1_ne]
      _ = (N : ℝ) * (rA + 1) := by dsimp [rA]; rw [hN]
  have hsq : rA ^ 2 = (Z : ℝ) * rA + 1 := by
    have := slopeA_sq Z
    dsimp [rA]
    linarith
  have hlin : (((m * (Z + 1) - M - N : ℤ) : ℝ)) * rA + (((m + 1 - N : ℤ) : ℝ)) = 0 := by
    push_cast
    calc ((m : ℝ) * ((Z : ℝ) + 1) - (M : ℝ) - (N : ℝ)) * rA + ((m : ℝ) + 1 - (N : ℝ))
        = ((m : ℝ) * rA) * (rA + 1) - ((M : ℝ) * rA - 1) - (N : ℝ) * (rA + 1) -
            (m : ℝ) * (rA ^ 2 - (Z : ℝ) * rA - 1) := by ring
      _ = 0 := by rw [hclear, hsq]; ring
  have hirr := irrational_slopeA hZ
  have hc1 : m * (Z + 1) - M - N = 0 := by
    by_contra hne
    have hne_r : (((m * (Z + 1) - M - N : ℤ) : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hrat : rA = (((N - m - 1 : ℤ) : ℝ)) / (((m * (Z + 1) - M - N : ℤ) : ℝ)) := by
      rw [eq_div_iff hne_r]
      dsimp [rA] at hlin ⊢
      push_cast at hlin ⊢
      linarith
    have : ¬ Irrational rA := by
      rw [hrat]
      exact_mod_cast Rat.not_irrational (((N - m - 1 : ℤ) : ℚ) / ((m * (Z + 1) - M - N : ℤ) : ℚ))
    exact this hirr
  have hc2 : m + 1 - N = 0 := by
    have h0 : (((m * (Z + 1) - M - N : ℤ) : ℝ)) = 0 := by exact_mod_cast hc1
    rw [h0, zero_mul, zero_add] at hlin
    exact Int.cast_eq_zero.mp hlin
  exact hdiv m hm (by linarith)

/-- Generalized inductive Beatty verification engine for Family A $S(x_0, Z+1, Z)$ starting
at index $n_0 \ge 1$ (Proposition 3.1). -/
theorem familyA_beatty_induction_of_init {Z M x₀ : ℤ} (hZ : 2 ≤ Z)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hinit : cloitreSeq x₀ (Z + 1) Z n₀ =
      ⌊(n₀ : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1))⌋)
    (hstart : (n₀ : ℤ) ≤ ⌊(n₀ : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1))⌋)
    (hpos_shift : 0 < ((n₀ + 1 : ℕ) : ℝ) + (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1)))
    (hnoint : ∀ m : ℕ, 1 ≤ m →
      ¬ ∃ N : ℤ, (m : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1)) = (N : ℝ))
    (hlower_miss : ∀ k : ℕ, n₀ + 1 ≤ k →
      (k : ℤ) ∉ prefixSet (cloitreSeq x₀ (Z + 1) Z) (n₀ - 1))
    (hlow_f : ∀ k : ℕ, n₀ + 1 ≤ k → ∀ m : ℕ, 1 ≤ m → m < n₀ →
      ⌊(m : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1))⌋ ≠ (k : ℤ)) :
    ∀ n : ℕ, n₀ ≤ n →
      cloitreSeq x₀ (Z + 1) Z n =
        ⌊(n : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1))⌋ := by
  let rA := slopeA Z
  let γ : ℝ := ((M : ℝ) * rA - 1) / (rA + 1)
  let f : ℕ → ℤ := fun m ↦ ⌊(m : ℝ) * rA - γ⌋
  have hfn₀_ge : (n₀ : ℤ) ≤ f n₀ := hstart
  have hrA_bounds := slopeA_bounds hZ
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hrA2 : 2 ≤ rA := by linarith [hrA_bounds.1]
  have hrA_pos : 0 < rA := by linarith
  have hrA1_pos : 0 < rA + 1 := by linarith
  have hf_mono : StrictMono f := floor_beatty_strictMono hrA2 γ
  have hγ_shift : ∀ k : ℤ,
      ((k : ℝ) + γ) / rA =
        ((k - 1 : ℤ) : ℝ) * rA - γ + ((M + Z - k * Z : ℤ) : ℝ) := by
    intro k
    have hinv : 1 / rA = rA - (Z : ℝ) := one_div_slopeA hZ
    have hrel : γ * (rA - (Z : ℝ) + 1) = (M : ℝ) + (Z : ℝ) - rA := by
      have h1 : (rA - (Z : ℝ) + 1) * rA = rA + 1 := by
        have := slopeA_sq Z
        linarith
      have hrA1_ne : rA + 1 ≠ 0 := ne_of_gt hrA1_pos
      have hrA_ne : rA ≠ 0 := ne_of_gt hrA_pos
      dsimp [γ]
      calc (((M : ℝ) * rA - 1) / (rA + 1)) * (rA - (Z : ℝ) + 1)
          = (((M : ℝ) * rA - 1) * ((rA - (Z : ℝ) + 1) * rA)) / ((rA + 1) * rA) := by
              field_simp
        _ = (((M : ℝ) * rA - 1) * (rA + 1)) / ((rA + 1) * rA) := by rw [h1]
        _ = (M : ℝ) - (1 / rA) := by field_simp
        _ = (M : ℝ) + (Z : ℝ) - rA := by rw [hinv]; ring
    have hdiv : ((k : ℝ) + γ) / rA = ((k : ℝ) + γ) * (rA - (Z : ℝ)) := by
      rw [div_eq_mul_one_div, hinv]
    rw [hdiv]
    push_cast
    linarith
  have hceil_eq_floor_add_one : ∀ m : ℕ, 1 ≤ m →
      ⌈(m : ℝ) * rA - γ⌉ = f m + 1 := by
    intro m hm
    have hne : (m : ℝ) * rA - γ ≠ (f m : ℝ) := fun heq ↦ hnoint m hm ⟨f m, heq⟩
    have hlt : (f m : ℝ) < (m : ℝ) * rA - γ :=
      lt_of_le_of_ne (Int.floor_le _) hne.symm
    have hle : (m : ℝ) * rA - γ ≤ ((f m + 1 : ℤ) : ℝ) := by
      push_cast
      exact le_of_lt (Int.lt_floor_add_one _)
    exact Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, hle⟩
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · exact hinit
    · have hk : n₀ + 1 ≤ n := by omega
      have hk2 : 2 ≤ n := by omega
      rw [cloitreSeq_succ_of_two_le x₀ (Z + 1) Z hk2]
      have hih_prev : cloitreSeq x₀ (Z + 1) Z (n - 1) = f (n - 1) :=
        ih (n - 1) (by omega) (by omega)
      rw [hih_prev]
      have hstep_le : f n - f (n - 1) ≤ Z + 1 := by
        have : (n : ℝ) * rA - γ - (((n - 1 : ℕ) : ℝ) * rA - γ) < (Z : ℝ) + 1 := by
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            have := Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
            push_cast at this; exact this
          rw [hcast]
          nlinarith [hrA_bounds.2]
        have hfl : (f n : ℝ) < (f (n - 1) : ℝ) + ((Z : ℝ) + 2) := by
          have h1 : (f n : ℝ) ≤ (n : ℝ) * rA - γ := Int.floor_le _
          have h2 : ((n - 1 : ℕ) : ℝ) * rA - γ < (f (n - 1) : ℝ) + 1 := Int.lt_floor_add_one _
          linarith
        have hlt_int : f n < f (n - 1) + (Z + 2) := by exact_mod_cast hfl
        omega
      have hstep_ge : Z ≤ f n - f (n - 1) := by
        have : (Z : ℝ) < (n : ℝ) * rA - γ - (((n - 1 : ℕ) : ℝ) * rA - γ) := by
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            have := Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
            push_cast at this; exact this
          rw [hcast]
          nlinarith [hrA_bounds.1]
        have hfl : (f (n - 1) : ℝ) + (Z : ℝ) < (f n : ℝ) + 1 := by
          have h1 : (f (n - 1) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * rA - γ := Int.floor_le _
          have h2 : (n : ℝ) * rA - γ < (f n : ℝ) + 1 := Int.lt_floor_add_one _
          linarith
        have hlt_int : f (n - 1) + Z < f n + 1 := by exact_mod_cast hfl
        omega
      have hceil_diff :
          ⌈((n : ℝ) + 1 + γ) / rA⌉ - ⌈((n : ℝ) + γ) / rA⌉ =
            f n - f (n - 1) - Z := by
        have h1 := hγ_shift ((n : ℤ) + 1)
        have h2 := hγ_shift (n : ℤ)
        have hsub1 : ((n : ℤ) + 1 - 1 : ℤ) = (n : ℤ) := by ring
        rw [hsub1] at h1
        have hc1 : ((n : ℝ) + 1 + γ) / rA = (((n : ℤ) + 1 : ℤ) + γ) / rA := by push_cast; rfl
        have hc2 : ((n : ℝ) + γ) / rA = ((n : ℤ) + γ) / rA := by push_cast; rfl
        rw [hc1, hc2, h1, h2, Int.ceil_add_intCast, Int.ceil_add_intCast]
        have hsub_int : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
        have hcast1 : (((n : ℤ) : ℝ)) = (n : ℝ) := Int.cast_natCast n
        have hcast2 : (((n : ℤ) - 1 : ℤ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
          rw [← hsub_int, Int.cast_natCast]
        rw [hcast1, hcast2, hceil_eq_floor_add_one n (by omega),
          hceil_eq_floor_add_one (n - 1) (by omega)]
        ring
      have hmem_iff :
          ((n : ℤ) ∈ prefixSet (cloitreSeq x₀ (Z + 1) Z) (n - 1)) ↔
            f n - f (n - 1) = Z + 1 := by
        have hpref :
            ((n : ℤ) ∈ prefixSet (cloitreSeq x₀ (Z + 1) Z) (n - 1)) ↔
              ∃ m : ℕ, n₀ ≤ m ∧ f m = (n : ℤ) := by
          rw [mem_prefixSet]
          constructor
          · rintro ⟨m, hm, hval⟩
            rw [Finset.mem_Icc] at hm
            by_cases hmn₀ : n₀ ≤ m
            · rw [ih m (by omega) hmn₀] at hval
              exact ⟨m, hmn₀, hval⟩
            · exfalso
              apply hlower_miss n hk
              rw [mem_prefixSet]
              exact ⟨m, Finset.mem_Icc.mpr ⟨hm.1, by omega⟩, hval⟩
          · rintro ⟨m, hmn₀, hval⟩
            have hmn : m < n := by
              by_contra! hnm
              have hge : f n ≤ f m := hf_mono.monotone hnm
              have hfn_gt : (n : ℤ) < f n := by
                have hstep : ∀ d : ℕ, ((n₀ + (d + 1) : ℕ) : ℤ) < f (n₀ + (d + 1)) := by
                  intro d
                  induction d with
                  | zero =>
                    have hjump : f n₀ + 2 ≤ f (n₀ + 1) := by
                      have hfl : (f n₀ : ℝ) ≤ (n₀ : ℝ) * rA - γ := Int.floor_le _
                      have hle : ((f n₀ + 2 : ℤ) : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) * rA - γ := by
                        push_cast; nlinarith [hrA2]
                      exact Int.le_floor.mpr hle
                    have h0 := hfn₀_ge
                    push_cast at h0 hjump ⊢
                    omega
                  | succ d ihd =>
                    have hlt := hf_mono (by omega : n₀ + (d + 1) < n₀ + (d + 1 + 1))
                    push_cast at ihd hlt ⊢
                    omega
                have hrew : n₀ + (n - (n₀ + 1) + 1) = n := by omega
                have hs := hstep (n - (n₀ + 1))
                rw [hrew] at hs
                exact hs
              omega
            refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            rw [ih m (by omega) hmn₀]
            exact hval
        rw [hpref]
        constructor
        · rintro ⟨m, _, hval⟩
          rw [floor_beatty_eq_iff_ceil hrA_pos] at hval
          push_cast at hval
          omega
        · intro hdiff
          have h1 : ⌈((n : ℝ) + 1 + γ) / rA⌉ = ⌈((n : ℝ) + γ) / rA⌉ + 1 := by
            omega
          have hnum_pos : 0 < ((n : ℝ) + γ) / rA := by
            have hk_r : ((n₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
            exact div_pos (by linarith [hpos_shift]) hrA_pos
          have hceil_pos : (0 : ℤ) < ⌈((n : ℝ) + γ) / rA⌉ := Int.ceil_pos.mpr hnum_pos
          have hnonneg : (0 : ℤ) ≤ ⌈((n : ℝ) + γ) / rA⌉ := le_of_lt hceil_pos
          lift ⌈((n : ℝ) + γ) / rA⌉ to ℕ using hnonneg with m hm_int
          have hm1 : 1 ≤ m := by omega
          have hfm : f m = (n : ℤ) := by
            rw [floor_beatty_eq_iff_ceil hrA_pos]
            push_cast
            constructor <;> omega
          have hmn₀ : n₀ ≤ m := by
            by_contra! hlt
            exact hlow_f n hk m hm1 hlt hfm
          exact ⟨m, hmn₀, hfm⟩
      by_cases hhit : (n : ℤ) ∈ prefixSet (cloitreSeq x₀ (Z + 1) Z) (n - 1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hhit h)]
        have := hmem_iff.mp hhit
        change f (n - 1) + (Z + 1) = f n
        omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hhit)]
        have hne : f n - f (n - 1) ≠ Z + 1 := fun h ↦ hhit (hmem_iff.mpr h)
        change f (n - 1) + Z = f n
        omega

/-- Inductive Beatty verification engine for Family A $S(x_0, Z+1, Z)$ (Proposition 3.1). -/
theorem familyA_beatty_induction {Z M : ℤ} (hZ : 2 ≤ Z)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hinit : ∀ m : ℕ, 1 ≤ m → m ≤ n₀ →
      cloitreSeq (⌊((1 : ℕ) : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1))⌋)
        (Z + 1) Z m =
        ⌊(m : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1))⌋)
    (hstart : (n₀ : ℤ) ≤ ⌊(n₀ : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1))⌋)
    (hpos_shift : 0 < ((n₀ + 1 : ℕ) : ℝ) + (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1)))
    (hnoint : ∀ m : ℕ, 1 ≤ m →
      ¬ ∃ N : ℤ, (m : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1)) = (N : ℝ))
    (hlower_miss : ∀ k : ℕ, n₀ + 1 ≤ k →
      (k : ℤ) ∉ prefixSet (cloitreSeq
        (⌊((1 : ℕ) : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1))⌋) (Z + 1) Z)
        (n₀ - 1)) :
    ∀ n : ℕ, 1 ≤ n →
      cloitreSeq (⌊((1 : ℕ) : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1))⌋)
        (Z + 1) Z n =
        ⌊(n : ℝ) * slopeA Z - (((M : ℝ) * slopeA Z - 1) / (slopeA Z + 1))⌋ := by
  intro n hn
  by_cases hle : n ≤ n₀
  · exact hinit n hn hle
  · exact familyA_beatty_induction_of_init hZ n₀ hn₀ (hinit n₀ hn₀ le_rfl) hstart
      hpos_shift hnoint hlower_miss
      (fun k hk m hm1 hlt hfm ↦ by
        apply hlower_miss k hk
        rw [mem_prefixSet]
        refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, ?_⟩
        rw [hinit m hm1 (by omega)]
        exact hfm)
      n (by omega)

/-- Inductive Beatty verification engine for Family B $S(x_0, Z, Z+1)$ (Proposition 3.3). -/
theorem familyB_beatty_induction {Z M : ℤ} (hZ : 2 ≤ Z)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hinit : ∀ m : ℕ, 1 ≤ m → m ≤ n₀ →
      cloitreSeq (⌊((1 : ℕ) : ℝ) * slopeB Z - (((M : ℝ) * slopeB Z + 1) / (slopeB Z - 1))⌋)
        Z (Z + 1) m =
        ⌊(m : ℝ) * slopeB Z - (((M : ℝ) * slopeB Z + 1) / (slopeB Z - 1))⌋)
    (hstart : (n₀ : ℤ) ≤ ⌊(n₀ : ℝ) * slopeB Z - (((M : ℝ) * slopeB Z + 1) / (slopeB Z - 1))⌋)
    (hpos_shift : 0 < ((n₀ + 1 : ℕ) : ℝ) + (((M : ℝ) * slopeB Z + 1) / (slopeB Z - 1)))
    (hlower_miss : ∀ k : ℕ, n₀ + 1 ≤ k →
      (k : ℤ) ∉ prefixSet (cloitreSeq
        (⌊((1 : ℕ) : ℝ) * slopeB Z - (((M : ℝ) * slopeB Z + 1) / (slopeB Z - 1))⌋) Z (Z + 1))
        (n₀ - 1)) :
    ∀ n : ℕ, 1 ≤ n →
      cloitreSeq (⌊((1 : ℕ) : ℝ) * slopeB Z - (((M : ℝ) * slopeB Z + 1) / (slopeB Z - 1))⌋)
        Z (Z + 1) n =
        ⌊(n : ℝ) * slopeB Z - (((M : ℝ) * slopeB Z + 1) / (slopeB Z - 1))⌋ := by
  let rB := slopeB Z
  let γ : ℝ := ((M : ℝ) * rB + 1) / (rB - 1)
  let x₀ : ℤ := ⌊((1 : ℕ) : ℝ) * rB - γ⌋
  let f : ℕ → ℤ := fun m ↦ ⌊(m : ℝ) * rB - γ⌋
  have hfn₀_ge : (n₀ : ℤ) ≤ f n₀ := hstart
  have hrB_bounds := slopeB_bounds hZ
  have hZ2 : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hrB2 : 2 ≤ rB := by linarith [hrB_bounds.1]
  have hrB_pos : 0 < rB := by linarith
  have hrB1_pos : 0 < rB - 1 := by linarith
  have hf_mono : StrictMono f := floor_beatty_strictMono hrB2 γ
  have hγ_shift : ∀ k : ℤ,
      ((k : ℝ) + γ) / rB =
        ((k * (Z + 1) - M - Z - 1 : ℤ) : ℝ) -
          (((k - 1 : ℤ) : ℝ) * rB - γ) := by
    intro k
    have hinv : 1 / rB = (Z : ℝ) + 1 - rB := one_div_slopeB hZ
    have hrel : γ * (1 - (1 / rB)) = (M : ℝ) + (1 / rB) := by
      have hrB1_ne : rB - 1 ≠ 0 := ne_of_gt hrB1_pos
      have hrB_ne : rB ≠ 0 := ne_of_gt hrB_pos
      dsimp [γ]
      have h1 : 1 - 1 / rB = (rB - 1) / rB := by field_simp
      rw [h1]
      field_simp
    have hdiv : ((k : ℝ) + γ) / rB = (k : ℝ) * (1 / rB) + γ * (1 / rB) := by ring
    rw [hdiv]
    have hγdiv : γ * (1 / rB) = γ - (M : ℝ) - (1 / rB) := by linarith
    rw [hγdiv, hinv]
    push_cast
    ring
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ n₀
    · exact hinit n hn hle
    · have hk : n₀ + 1 ≤ n := by omega
      have hk2 : 2 ≤ n := by omega
      rw [cloitreSeq_succ_of_two_le x₀ Z (Z + 1) hk2]
      have hih_prev : cloitreSeq x₀ Z (Z + 1) (n - 1) = f (n - 1) :=
        ih (n - 1) (by omega) (by omega)
      rw [hih_prev]
      have hstep_le : f n - f (n - 1) ≤ Z + 1 := by
        have : (n : ℝ) * rB - γ - (((n - 1 : ℕ) : ℝ) * rB - γ) < (Z : ℝ) + 1 := by
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            have := Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
            push_cast at this; exact this
          rw [hcast]
          nlinarith [hrB_bounds.2]
        have hfl : (f n : ℝ) < (f (n - 1) : ℝ) + ((Z : ℝ) + 2) := by
          have h1 : (f n : ℝ) ≤ (n : ℝ) * rB - γ := Int.floor_le _
          have h2 : ((n - 1 : ℕ) : ℝ) * rB - γ < (f (n - 1) : ℝ) + 1 := Int.lt_floor_add_one _
          linarith
        have hlt_int : f n < f (n - 1) + (Z + 2) := by exact_mod_cast hfl
        omega
      have hstep_ge : Z ≤ f n - f (n - 1) := by
        have : (Z : ℝ) < (n : ℝ) * rB - γ - (((n - 1 : ℕ) : ℝ) * rB - γ) := by
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            have := Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
            push_cast at this; exact this
          rw [hcast]
          nlinarith [hrB_bounds.1]
        have hfl : (f (n - 1) : ℝ) + (Z : ℝ) < (f n : ℝ) + 1 := by
          have h1 : (f (n - 1) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * rB - γ := Int.floor_le _
          have h2 : (n : ℝ) * rB - γ < (f n : ℝ) + 1 := Int.lt_floor_add_one _
          linarith
        have hlt_int : f (n - 1) + Z < f n + 1 := by exact_mod_cast hfl
        omega
      have hceil_diff :
          ⌈((n : ℝ) + 1 + γ) / rB⌉ - ⌈((n : ℝ) + γ) / rB⌉ =
            (Z + 1) - (f n - f (n - 1)) := by
        have h1 := hγ_shift ((n : ℤ) + 1)
        have h2 := hγ_shift (n : ℤ)
        have hsub1 : ((n : ℤ) + 1 - 1 : ℤ) = (n : ℤ) := by ring
        rw [hsub1] at h1
        have hc1 : ((n : ℝ) + 1 + γ) / rB = (((n : ℤ) + 1 : ℤ) + γ) / rB := by push_cast; rfl
        have hc2 : ((n : ℝ) + γ) / rB = ((n : ℤ) + γ) / rB := by push_cast; rfl
        rw [hc1, hc2, h1, h2, ceil_sub_intCast_real, ceil_sub_intCast_real]
        have hsub_int : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub (by omega)
        have hcast1 : (((n : ℤ) : ℝ)) = (n : ℝ) := Int.cast_natCast n
        have hcast2 : (((n : ℤ) - 1 : ℤ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
          rw [← hsub_int, Int.cast_natCast]
        rw [hcast1, hcast2]
        have hf1 : ⌊(n : ℝ) * rB - γ⌋ = f n := rfl
        have hf2 : ⌊((n - 1 : ℕ) : ℝ) * rB - γ⌋ = f (n - 1) := rfl
        rw [hf1, hf2]
        ring
      have hmem_iff :
          ((n : ℤ) ∈ prefixSet (cloitreSeq x₀ Z (Z + 1)) (n - 1)) ↔
            f n - f (n - 1) = Z := by
        have hpref :
            ((n : ℤ) ∈ prefixSet (cloitreSeq x₀ Z (Z + 1)) (n - 1)) ↔
              ∃ m : ℕ, n₀ ≤ m ∧ f m = (n : ℤ) := by
          rw [mem_prefixSet]
          constructor
          · rintro ⟨m, hm, hval⟩
            rw [Finset.mem_Icc] at hm
            rw [ih m (by omega) hm.1] at hval
            by_cases hmn₀ : n₀ ≤ m
            · exact ⟨m, hmn₀, hval⟩
            · exfalso
              apply hlower_miss n hk
              rw [mem_prefixSet]
              refine ⟨m, Finset.mem_Icc.mpr ⟨hm.1, by omega⟩, ?_⟩
              rw [ih m (by omega) hm.1]
              exact hval
          · rintro ⟨m, hmn₀, hval⟩
            have hmn : m < n := by
              by_contra! hnm
              have hge : f n ≤ f m := hf_mono.monotone hnm
              have hfn_gt : (n : ℤ) < f n := by
                have hstep : ∀ d : ℕ, ((n₀ + (d + 1) : ℕ) : ℤ) < f (n₀ + (d + 1)) := by
                  intro d
                  induction d with
                  | zero =>
                    have hjump : f n₀ + 2 ≤ f (n₀ + 1) := by
                      have hfl : (f n₀ : ℝ) ≤ (n₀ : ℝ) * rB - γ := Int.floor_le _
                      have hle : ((f n₀ + 2 : ℤ) : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) * rB - γ := by
                        push_cast; nlinarith [hrB2]
                      exact Int.le_floor.mpr hle
                    have h0 := hfn₀_ge
                    push_cast at h0 hjump ⊢
                    omega
                  | succ d ihd =>
                    have hlt := hf_mono (by omega : n₀ + (d + 1) < n₀ + (d + 1 + 1))
                    push_cast at ihd hlt ⊢
                    omega
                have hrew : n₀ + (n - (n₀ + 1) + 1) = n := by omega
                have hs := hstep (n - (n₀ + 1))
                rw [hrew] at hs
                exact hs
              omega
            refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            rw [ih m (by omega) (by omega)]
            exact hval
        rw [hpref]
        have hrange : ∀ m : ℕ, 1 ≤ m → f m = (n : ℤ) → n₀ ≤ m := by
          intro m hm1 hval
          by_contra! hlt
          apply hlower_miss n hk
          rw [mem_prefixSet]
          refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, ?_⟩
          rw [ih m (by omega) hm1]
          exact hval
        constructor
        · rintro ⟨m, _, hval⟩
          rw [floor_beatty_eq_iff_ceil hrB_pos] at hval
          push_cast at hval
          omega
        · intro hdiff
          have h1 : ⌈((n : ℝ) + 1 + γ) / rB⌉ = ⌈((n : ℝ) + γ) / rB⌉ + 1 := by
            omega
          have hnum_pos : 0 < ((n : ℝ) + γ) / rB := by
            have hk_r : ((n₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
            exact div_pos (by linarith [hpos_shift]) hrB_pos
          have hceil_pos : (0 : ℤ) < ⌈((n : ℝ) + γ) / rB⌉ := Int.ceil_pos.mpr hnum_pos
          have hnonneg : (0 : ℤ) ≤ ⌈((n : ℝ) + γ) / rB⌉ := le_of_lt hceil_pos
          lift ⌈((n : ℝ) + γ) / rB⌉ to ℕ using hnonneg with m hm_int
          have hm1 : 1 ≤ m := by omega
          have hfm : f m = (n : ℤ) := by
            rw [floor_beatty_eq_iff_ceil hrB_pos]
            push_cast
            constructor <;> omega
          exact ⟨m, hrange m hm1 hfm, hfm⟩
      by_cases hhit : (n : ℤ) ∈ prefixSet (cloitreSeq x₀ Z (Z + 1)) (n - 1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hhit h)]
        have := hmem_iff.mp hhit
        change f (n - 1) + Z = f n
        omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hhit)]
        have hne : f n - f (n - 1) ≠ Z := fun h ↦ hhit (hmem_iff.mpr h)
        change f (n - 1) + (Z + 1) = f n
        omega

end Papers.arxiv_2506_18103
