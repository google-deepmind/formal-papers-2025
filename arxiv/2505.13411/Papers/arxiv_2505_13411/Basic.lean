module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Beck, Emily Clader, "Musical
   Chords by the Numbers", arXiv:2505.13411 (v2), https://arxiv.org/abs/2505.13411v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic

/-!
# Just Scales and Symmetric Harmonicity (`arXiv:2505.13411v2`)

Core definitions and basic API for rational just scales on `\mathbb{Z}_N` (with primary focus on
`\mathbb{Z}_{12}`), interval symmetric harmonicity, and chord symmetric harmonicity from
Matthias Beck and Emily Clader, *"Musical Chords by the Numbers"* (`arXiv:2505.13411v2`).

## Main declarations

- `JustScale`: a rational frequency-ratio assignment `ratio : ZMod N → ℚ` normalized at `0` with
  strictly positive values.
- `reducedProd`: product `a * b` of the reduced numerator and denominator of a rational number
  `a / b`.
- `symmIntervalHarmonicity`: symmetric interval harmonicity
  `h_n = min (a_n * b_n) (a_{-n} * b_{-n})`.
- `Triad`, `NormalizedTriad`, `NormalizedTetrad`: ordered spaces `T`, `T_0`, and `T_0^{(4)}` of
  3-note and 4-note pitch-class chords in `\mathbb{Z}_{12}`.
- `chordSymmetricHarmonicity`, `triadSymmetricHarmonicity`, `tetradSymmetricHarmonicity`:
  symmetric harmonicity of general chords, triads, and 4-chords.

## Source correspondence

- `chords.tex:149–151, 199–201`: 12-note pitch-class space `\mathbb{Z}_{12}` and rational just
  scales (`JustScale`).
- `chords.tex:329, 334`: triad space `T` (`Triad`) and translation-normalized triad space `T_0`
  (`NormalizedTriad`).
- `chords.tex:409–412` (Definition 1): interval symmetric harmonicity (`symmIntervalHarmonicity`).
- `chords.tex:433–436` (Definition 2): triad symmetric harmonicity (`triadSymmetricHarmonicity`) and
  general chord product (`chordSymmetricHarmonicity`).
- `chords.tex:704–720`: 4-chord normalized space `T_0^{(4)}` (`NormalizedTetrad`) and symmetric
  harmonicity (`tetradSymmetricHarmonicity`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2505_13411

public section

/-- A just scale on `N` pitch classes, assigning to each `n : ZMod N` the rational frequency
ratio between the `n`th note and the bottom (`0`th) note. -/
@[ext]
structure JustScale (N : ℕ) where
  /-- Rational frequency ratio relative to the `0`th note. -/
  ratio : ZMod N → ℚ
  /-- The `0`th note has frequency ratio `1 : 1` with itself. -/
  ratio_zero : ratio 0 = 1
  /-- Every note has a strictly positive frequency ratio. -/
  ratio_pos : ∀ n : ZMod N, 0 < ratio n

/-- Product `a * b` of the reduced numerator and denominator of a rational number `q = a / b`. -/
def reducedProd (q : ℚ) : ℕ :=
  q.num.natAbs * q.den

theorem reducedProd_def (q : ℚ) : reducedProd q = q.num.natAbs * q.den := by
  dsimp [reducedProd]

@[simp]
theorem reducedProd_one : reducedProd 1 = 1 := by
  dsimp [reducedProd]

theorem reducedProd_pos {q : ℚ} (hq : 0 < q) : 0 < reducedProd q := by
  rw [reducedProd_def]
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq.ne'
  exact Nat.mul_pos (Int.natAbs_pos.mpr hnum) q.den_pos

theorem reducedProd_inv {q : ℚ} (hq : 0 < q) : reducedProd q⁻¹ = reducedProd q := by
  have hnum_pos : (0 : ℤ) < q.num := by
    have hmul : (0 : ℚ) < q * (q.den : ℚ) := mul_pos hq (Nat.cast_pos.mpr q.den_pos)
    have hnum_q : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
    rw [← hnum_q] at hmul
    exact Rat.intCast_pos.mp hmul
  have hqinv : q⁻¹ = ((q.den : ℤ) : ℚ) / ((q.num : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [inv_div]
    norm_cast
  have hcop : Nat.Coprime ((q.den : ℤ)).natAbs q.num.natAbs := by
    simpa using q.reduced.symm
  have hden : (((q.den : ℤ) : ℚ) / ((q.num : ℤ) : ℚ)).den = q.num.natAbs := by
    have h1 := Rat.den_div_eq_of_coprime hnum_pos hcop
    omega
  rw [reducedProd_def, reducedProd_def, hqinv,
    Rat.num_div_eq_of_coprime hnum_pos hcop, hden,
    Int.natAbs_natCast, Nat.mul_comm]

theorem reducedProd_of_coprime {a b : ℕ} (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    reducedProd ((a : ℚ) / (b : ℚ)) = a * b := by
  have hb' : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hb)
  have hcop' : ((a : ℤ)).natAbs.Coprime ((b : ℤ)).natAbs := by
    simpa using hcop
  have hcast : ((a : ℚ) / (b : ℚ)) = (((a : ℤ) : ℚ) / ((b : ℤ) : ℚ)) := by norm_cast
  have hden : (((a : ℤ) : ℚ) / ((b : ℤ) : ℚ)).den = b := by
    have h1 := Rat.den_div_eq_of_coprime hb' hcop'
    omega
  rw [reducedProd_def, hcast, Rat.num_div_eq_of_coprime hb' hcop', hden, Int.natAbs_natCast]

/-- Symmetric interval harmonicity `h_n = min(a_n * b_n, a_{-n} * b_{-n})` of an interval of `n`
scale steps in a just scale `S`. -/
def symmIntervalHarmonicity {N : ℕ} (S : JustScale N) (n : ZMod N) : ℕ :=
  min (reducedProd (S.ratio n)) (reducedProd (S.ratio (-n)))

theorem symmIntervalHarmonicity_def {N : ℕ} (S : JustScale N) (n : ZMod N) :
    symmIntervalHarmonicity S n =
      min (reducedProd (S.ratio n)) (reducedProd (S.ratio (-n))) := by rfl

@[simp]
theorem symmIntervalHarmonicity_zero {N : ℕ} (S : JustScale N) :
    symmIntervalHarmonicity S 0 = 1 := by
  simp [symmIntervalHarmonicity_def, S.ratio_zero]

theorem symmIntervalHarmonicity_neg {N : ℕ} (S : JustScale N) (n : ZMod N) :
    symmIntervalHarmonicity S (-n) = symmIntervalHarmonicity S n := by
  simp [symmIntervalHarmonicity_def S, Nat.min_comm]

theorem symmIntervalHarmonicity_sub_comm {N : ℕ} (S : JustScale N) (x y : ZMod N) :
    symmIntervalHarmonicity S (x - y) = symmIntervalHarmonicity S (y - x) := by
  rw [← symmIntervalHarmonicity_neg S (y - x), neg_sub]

theorem symmIntervalHarmonicity_pos {N : ℕ} (S : JustScale N) (n : ZMod N) :
    0 < symmIntervalHarmonicity S n := by
  rw [symmIntervalHarmonicity_def]
  exact lt_min (reducedProd_pos (S.ratio_pos n)) (reducedProd_pos (S.ratio_pos (-n)))

theorem symmIntervalHarmonicity_natCast_twelve (S : JustScale 12) {n : ℕ} (hn : n ≤ 12) :
    symmIntervalHarmonicity S (n : ZMod 12) =
      min (reducedProd (S.ratio (n : ZMod 12)))
        (reducedProd (S.ratio ((12 - n : ℕ) : ZMod 12))) := by
  rw [symmIntervalHarmonicity_def S]
  congr 2
  rw [Nat.cast_sub hn]
  have h12 : ((12 : ℕ) : ZMod 12) = 0 := by decide
  rw [h12, zero_sub]

/-- Unordered-pair symmetric interval harmonicity on `Sym2 (ZMod N)`. -/
def symmPairHarmonicity {N : ℕ} (S : JustScale N) : Sym2 (ZMod N) → ℕ :=
  Sym2.lift ⟨fun x y ↦ symmIntervalHarmonicity S (x - y),
    fun x y ↦ symmIntervalHarmonicity_sub_comm S x y⟩

@[simp]
theorem symmPairHarmonicity_mk {N : ℕ} (S : JustScale N) (x y : ZMod N) :
    symmPairHarmonicity S s(x, y) = symmIntervalHarmonicity S (x - y) := by rfl

/-- Symmetric harmonicity of a finite pitch-class chord `C : Finset (ZMod N)`, defined as the
product of `symmIntervalHarmonicity S (x - y)` over all unordered pairs `{x, y}` of distinct
notes in `C`. -/
def chordSymmetricHarmonicity {N : ℕ} (S : JustScale N) (C : Finset (ZMod N)) : ℕ :=
  ∏ z ∈ C.sym2.filter (fun z ↦ ¬ z.IsDiag), symmPairHarmonicity S z

theorem chordSymmetricHarmonicity_def {N : ℕ} (S : JustScale N) (C : Finset (ZMod N)) :
    chordSymmetricHarmonicity S C =
      ∏ z ∈ C.sym2.filter (fun z ↦ ¬ z.IsDiag), symmPairHarmonicity S z := by rfl

@[simp]
theorem chordSymmetricHarmonicity_empty {N : ℕ} (S : JustScale N) :
    chordSymmetricHarmonicity S ∅ = 1 := by
  simp [chordSymmetricHarmonicity_def S]

@[simp]
theorem chordSymmetricHarmonicity_singleton {N : ℕ} (S : JustScale N) (x : ZMod N) :
    chordSymmetricHarmonicity S {x} = 1 := by
  simp [chordSymmetricHarmonicity_def S]

/-- The space `T = {(x_0, x_1, x_2) | x_0 < x_1 < x_2} ⊆ ℤ_{12}^3` of triads in a 12-note scale. -/
abbrev Triad : Type :=
  { t : Fin 12 × Fin 12 × Fin 12 // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

/-- The space `T_0 = {(x_1, x_2) | 0 < x_1 < x_2} ⊆ ℤ_{12}^2` of translation-normalized triads
with bottom note `0`. -/
abbrev NormalizedTriad : Type :=
  { p : Fin 12 × Fin 12 // 0 < p.1 ∧ p.1 < p.2 }

/-- The space `T_0^{(4)} = {(x_1, x_2, x_3) | 0 < x_1 < x_2 < x_3} ⊆ ℤ_{12}^3` of
translation-normalized 4-chords (tetrads) with bottom note `0`. -/
abbrev NormalizedTetrad : Type :=
  { q : Fin 12 × Fin 12 × Fin 12 // 0 < q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2 }

/-- Pitch-class set `{x_0, x_1, x_2} ⊆ ℤ_{12}` of an ordered triad. -/
def Triad.toFinset (t : Triad) : Finset (ZMod 12) :=
  {(t.1.1.val : ZMod 12), (t.1.2.1.val : ZMod 12), (t.1.2.2.val : ZMod 12)}

/-- Pitch-class set `{0, x_1, x_2} ⊆ ℤ_{12}` of a translation-normalized triad. -/
def NormalizedTriad.toFinset (p : NormalizedTriad) : Finset (ZMod 12) :=
  {0, (p.1.1.val : ZMod 12), (p.1.2.val : ZMod 12)}

/-- Pitch-class set `{0, x_1, x_2, x_3} ⊆ ℤ_{12}` of a translation-normalized 4-chord. -/
def NormalizedTetrad.toFinset (q : NormalizedTetrad) : Finset (ZMod 12) :=
  {0, (q.1.1.val : ZMod 12), (q.1.2.1.val : ZMod 12), (q.1.2.2.val : ZMod 12)}

private lemma fin12_natCast_injective :
    Function.Injective (fun x : Fin 12 ↦ (x.val : ZMod 12)) := by
  intro x y hxy
  have hval : (x.val : ZMod 12).val = (y.val : ZMod 12).val := congrArg ZMod.val hxy
  rw [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at hval
  exact Fin.ext hval

theorem Triad.card_toFinset (t : Triad) : t.toFinset.card = 3 := by
  rcases t with ⟨⟨x₀, x₁, x₂⟩, h01, h12⟩
  have h01' : (x₀.val : ZMod 12) ≠ (x₁.val : ZMod 12) :=
    fin12_natCast_injective.ne h01.ne
  have h02' : (x₀.val : ZMod 12) ≠ (x₂.val : ZMod 12) :=
    fin12_natCast_injective.ne (h01.trans h12).ne
  have h12' : (x₁.val : ZMod 12) ≠ (x₂.val : ZMod 12) :=
    fin12_natCast_injective.ne h12.ne
  simp [Triad.toFinset, h01', h02', h12']

theorem NormalizedTriad.card_toFinset (p : NormalizedTriad) : p.toFinset.card = 3 := by
  rcases p with ⟨⟨x₁, x₂⟩, h01, h12⟩
  have h01' : (0 : ZMod 12) ≠ (x₁.val : ZMod 12) :=
    fin12_natCast_injective.ne h01.ne
  have h02' : (0 : ZMod 12) ≠ (x₂.val : ZMod 12) :=
    fin12_natCast_injective.ne (h01.trans h12).ne
  have h12' : (x₁.val : ZMod 12) ≠ (x₂.val : ZMod 12) :=
    fin12_natCast_injective.ne h12.ne
  simp [NormalizedTriad.toFinset, h01', h02', h12']

theorem NormalizedTetrad.card_toFinset (q : NormalizedTetrad) : q.toFinset.card = 4 := by
  rcases q with ⟨⟨x₁, x₂, x₃⟩, h01, h12, h23⟩
  have h01' : (0 : ZMod 12) ≠ (x₁.val : ZMod 12) := fin12_natCast_injective.ne h01.ne
  have h02' : (0 : ZMod 12) ≠ (x₂.val : ZMod 12) :=
    fin12_natCast_injective.ne (h01.trans h12).ne
  have h03' : (0 : ZMod 12) ≠ (x₃.val : ZMod 12) :=
    fin12_natCast_injective.ne ((h01.trans h12).trans h23).ne
  have h12' : (x₁.val : ZMod 12) ≠ (x₂.val : ZMod 12) := fin12_natCast_injective.ne h12.ne
  have h13' : (x₁.val : ZMod 12) ≠ (x₃.val : ZMod 12) :=
    fin12_natCast_injective.ne (h12.trans h23).ne
  have h23' : (x₂.val : ZMod 12) ≠ (x₃.val : ZMod 12) := fin12_natCast_injective.ne h23.ne
  simp [NormalizedTetrad.toFinset, h01', h02', h03', h12', h13', h23']

/-- Symmetric harmonicity `h_{(a, b)} = h_a * h_b * h_{b - a}` of a normalized triad
`(a, b) ∈ T_0`. -/
def triadSymmetricHarmonicity (S : JustScale 12) (p : NormalizedTriad) : ℕ :=
  symmIntervalHarmonicity S (p.1.1.val : ZMod 12) *
    symmIntervalHarmonicity S (p.1.2.val : ZMod 12) *
    symmIntervalHarmonicity S ((p.1.2.val : ZMod 12) - (p.1.1.val : ZMod 12))

theorem triadSymmetricHarmonicity_def (S : JustScale 12) (p : NormalizedTriad) :
    triadSymmetricHarmonicity S p =
      symmIntervalHarmonicity S (p.1.1.val : ZMod 12) *
        symmIntervalHarmonicity S (p.1.2.val : ZMod 12) *
        symmIntervalHarmonicity S ((p.1.2.val : ZMod 12) - (p.1.1.val : ZMod 12)) := by rfl

/-- Symmetric harmonicity of a normalized 4-chord `(a, b, c) ∈ T_0^{(4)}`, equal to the product
of symmetric harmonicities of all six pairwise intervals. -/
def tetradSymmetricHarmonicity (S : JustScale 12) (q : NormalizedTetrad) : ℕ :=
  symmIntervalHarmonicity S (q.1.1.val : ZMod 12) *
    symmIntervalHarmonicity S (q.1.2.1.val : ZMod 12) *
    symmIntervalHarmonicity S (q.1.2.2.val : ZMod 12) *
    symmIntervalHarmonicity S ((q.1.2.1.val : ZMod 12) - (q.1.1.val : ZMod 12)) *
    symmIntervalHarmonicity S ((q.1.2.2.val : ZMod 12) - (q.1.1.val : ZMod 12)) *
    symmIntervalHarmonicity S ((q.1.2.2.val : ZMod 12) - (q.1.2.1.val : ZMod 12))

theorem tetradSymmetricHarmonicity_def (S : JustScale 12) (q : NormalizedTetrad) :
    tetradSymmetricHarmonicity S q =
      symmIntervalHarmonicity S (q.1.1.val : ZMod 12) *
        symmIntervalHarmonicity S (q.1.2.1.val : ZMod 12) *
        symmIntervalHarmonicity S (q.1.2.2.val : ZMod 12) *
        symmIntervalHarmonicity S ((q.1.2.1.val : ZMod 12) - (q.1.1.val : ZMod 12)) *
        symmIntervalHarmonicity S ((q.1.2.2.val : ZMod 12) - (q.1.1.val : ZMod 12)) *
        symmIntervalHarmonicity S ((q.1.2.2.val : ZMod 12) - (q.1.2.1.val : ZMod 12)) := by rfl

private lemma mem_sym2_filter_not_isDiag_iff {α : Type*} [DecidableEq α]
    (C : Finset α) (u v : α) :
    s(u, v) ∈ C.sym2.filter (fun w ↦ ¬ w.IsDiag) ↔ u ∈ C ∧ v ∈ C ∧ u ≠ v := by
  simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mk_isDiag_iff]
  constructor
  · rintro ⟨hmem, huv⟩
    exact ⟨hmem u (Sym2.mem_mk_left u v), hmem v (Sym2.mem_mk_right u v), huv⟩
  · rintro ⟨hu, hv, huv⟩
    refine ⟨fun a ha ↦ ?_, huv⟩
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact hu
    · exact hv

private lemma chordSymmetricHarmonicity_triple (S : JustScale 12) {x y z : ZMod 12}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    chordSymmetricHarmonicity S ({x, y, z} : Finset (ZMod 12)) =
      symmIntervalHarmonicity S (y - x) *
        symmIntervalHarmonicity S (z - x) *
        symmIntervalHarmonicity S (z - y) := by
  classical
  have hfilt :
      ({x, y, z} : Finset (ZMod 12)).sym2.filter (fun w ↦ ¬ w.IsDiag) =
        {s(x, y), s(x, z), s(y, z)} := by
    ext w
    induction w using Sym2.ind with
    | _ u v =>
      rw [mem_sym2_filter_not_isDiag_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      grind
  have hd1 : s(x, y) ∉ ({s(x, z), s(y, z)} : Finset (Sym2 (ZMod 12))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    grind
  have hd2 : s(x, z) ∉ ({s(y, z)} : Finset (Sym2 (ZMod 12))) := by
    simp only [Finset.mem_singleton, Sym2.eq_iff]
    grind
  rw [chordSymmetricHarmonicity_def, hfilt, Finset.prod_insert hd1, Finset.prod_insert hd2,
    Finset.prod_singleton, symmPairHarmonicity_mk, symmPairHarmonicity_mk,
    symmPairHarmonicity_mk, symmIntervalHarmonicity_sub_comm S x y,
    symmIntervalHarmonicity_sub_comm S x z, symmIntervalHarmonicity_sub_comm S y z,
    Nat.mul_assoc]

theorem chordSymmetricHarmonicity_normalizedTriad (S : JustScale 12) (p : NormalizedTriad) :
    chordSymmetricHarmonicity S p.toFinset = triadSymmetricHarmonicity S p := by
  rcases p with ⟨⟨x₁, x₂⟩, h01, h12⟩
  have h01' : (0 : ZMod 12) ≠ (x₁.val : ZMod 12) := fin12_natCast_injective.ne h01.ne
  have h02' : (0 : ZMod 12) ≠ (x₂.val : ZMod 12) :=
    fin12_natCast_injective.ne (h01.trans h12).ne
  have h12' : (x₁.val : ZMod 12) ≠ (x₂.val : ZMod 12) := fin12_natCast_injective.ne h12.ne
  simp [NormalizedTriad.toFinset, chordSymmetricHarmonicity_triple S h01' h02' h12',
    triadSymmetricHarmonicity_def]

theorem chordSymmetricHarmonicity_normalizedTetrad (S : JustScale 12) (q : NormalizedTetrad) :
    chordSymmetricHarmonicity S q.toFinset = tetradSymmetricHarmonicity S q := by
  classical
  rcases q with ⟨⟨x₁, x₂, x₃⟩, h01, h12, h23⟩
  have h01' : (0 : ZMod 12) ≠ (x₁.val : ZMod 12) := fin12_natCast_injective.ne h01.ne
  have h02' : (0 : ZMod 12) ≠ (x₂.val : ZMod 12) :=
    fin12_natCast_injective.ne (h01.trans h12).ne
  have h03' : (0 : ZMod 12) ≠ (x₃.val : ZMod 12) :=
    fin12_natCast_injective.ne ((h01.trans h12).trans h23).ne
  have h12' : (x₁.val : ZMod 12) ≠ (x₂.val : ZMod 12) := fin12_natCast_injective.ne h12.ne
  have h13' : (x₁.val : ZMod 12) ≠ (x₃.val : ZMod 12) :=
    fin12_natCast_injective.ne (h12.trans h23).ne
  have h23' : (x₂.val : ZMod 12) ≠ (x₃.val : ZMod 12) := fin12_natCast_injective.ne h23.ne
  let T3 : Finset (ZMod 12) := {(x₁.val : ZMod 12), (x₂.val : ZMod 12), (x₃.val : ZMod 12)}
  have hinsert :
      ({(0 : ZMod 12), (x₁.val : ZMod 12), (x₂.val : ZMod 12), (x₃.val : ZMod 12)} :
        Finset (ZMod 12)).sym2.filter (fun w ↦ ¬ w.IsDiag) =
      insert s((0 : ZMod 12), (x₁.val : ZMod 12))
        (insert s((0 : ZMod 12), (x₂.val : ZMod 12))
          (insert s((0 : ZMod 12), (x₃.val : ZMod 12))
            (T3.sym2.filter (fun w ↦ ¬ w.IsDiag)))) := by
    ext w
    induction w using Sym2.ind with
    | _ u v =>
      simp only [T3, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
        mem_sym2_filter_not_isDiag_iff]
      grind
  have hm1 : s((0 : ZMod 12), (x₁.val : ZMod 12)) ∉
      insert s((0 : ZMod 12), (x₂.val : ZMod 12))
        (insert s((0 : ZMod 12), (x₃.val : ZMod 12))
          (T3.sym2.filter (fun w ↦ ¬ w.IsDiag))) := by
    simp only [T3, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
      mem_sym2_filter_not_isDiag_iff]
    grind
  have hm2 : s((0 : ZMod 12), (x₂.val : ZMod 12)) ∉
      insert s((0 : ZMod 12), (x₃.val : ZMod 12))
        (T3.sym2.filter (fun w ↦ ¬ w.IsDiag)) := by
    simp only [T3, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff,
      mem_sym2_filter_not_isDiag_iff]
    grind
  have hm3 : s((0 : ZMod 12), (x₃.val : ZMod 12)) ∉
      T3.sym2.filter (fun w ↦ ¬ w.IsDiag) := by
    simp only [T3, Finset.mem_insert, Finset.mem_singleton, mem_sym2_filter_not_isDiag_iff]
    grind
  rw [NormalizedTetrad.toFinset, chordSymmetricHarmonicity_def, hinsert,
    Finset.prod_insert hm1, Finset.prod_insert hm2, Finset.prod_insert hm3,
    ← chordSymmetricHarmonicity_def,
    show T3 = {(x₁.val : ZMod 12), (x₂.val : ZMod 12), (x₃.val : ZMod 12)} from rfl,
    chordSymmetricHarmonicity_triple S h12' h13' h23']
  simp only [symmPairHarmonicity_mk, zero_sub, symmIntervalHarmonicity_neg,
    tetradSymmetricHarmonicity_def]
  ac_rfl

end

end Papers.arxiv_2505_13411
