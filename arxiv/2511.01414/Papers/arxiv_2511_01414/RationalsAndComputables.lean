module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelos Gkekas, Nikos A. Mitsiou, Ioannis
   Souldatos, George K. Karagiannidis, "On the Computability of Finding Capacity-Achieving
   Codes", arXiv:2511.01414 (v2), https://arxiv.org/abs/2511.01414v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import Papers.arxiv_2511_01414.RecursionAndEncodings

/-!
# Recursive Rational Operations and Computable Real Numbers

This module formalizes Section III.D ("Recursive Functions over the Rational Numbers") and the
computable real number framework of Gkekas, Mitsiou, Souldatos, and Karagiannidis
(`arXiv:2511.01414v2`) under standard Lean axioms: Gödel sequence encodings of rational numbers,
primitive recursiveness of rational arithmetic (`ratAdd`, `ratSub`, `ratMul`, `ratDiv`), rational
relations (`ratEq`, `ratLe`, `ratLt`), and rational maximum (`ratMax`), together with the
$\mu$-recursive definition of computable real numbers (`IsComputableReal`) and its equivalence with
`Computability.cauchyRepReal.IsComputablePoint`.

## Main declarations

- `sRat`, `nRat`, `dRat`, `isRat`, `ratVal`, `encodeRatCode`: rational code projections, validity
  predicate, rational decoding, and constructor.
- `ratAdd`, `ratNeg`, `ratSub`, `ratMul`, `ratDiv`, `ratEq`, `ratLe`, `ratLt`, `ratMax`: primitive
  recursive rational arithmetic, comparisons, and maximum.
- `IsComputableReal`, `isComputableReal_iff_exists_ratApprox`,
  `isComputableReal_iff_isComputablePoint`, `isComputableReal_iff_mem_computableRealSubring`:
  computable real numbers and their equivalence with `cauchyRepReal.IsComputablePoint`.

## Source correspondence

- `main.tex` (Section III.D & Section IV):
  - Definition 11: `sRat`, `nRat`, `dRat`, `isRat`, `ratVal`,
    `encodeRatCode`, `isRat_iff_exists_encodeRatCode`, `exists_isRat_ratVal_eq`.
  - Lemma 10: `evenNat`, `oddNat`, `ratAdd`, `ratNeg`,
    `ratSub`, `ratMul`, `ratDiv`, `ratEq`, `ratLe`, `ratLt`.
  - Lemma 11: `ratMax`, `primrec₂_ratMax`, `isRat_ratMax`, `ratVal_ratMax`.
  - Definition 12: `IsComputableReal`, `isComputableReal_iff_muRec`,
    `isComputableReal_iff_exists_ratApprox`, `isComputableReal_iff_isComputablePoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_01414

/-! ### Encoding of rational numbers (Definition 11) -/

/-- Sign exponent projection `s_ℚ(u) = (u)_0` on rational codes. -/
noncomputable def sRat (u : ℕ) : ℕ := classicalPrimeEncoding.proj u 0

/-- Definitional unfolding of `sRat`. -/
theorem sRat_def (u : ℕ) : sRat u = classicalPrimeEncoding.proj u 0 := rfl

/-- Numerator projection `N_ℚ(u) = (u)_1` on rational codes. -/
noncomputable def nRat (u : ℕ) : ℕ := classicalPrimeEncoding.proj u 1

/-- Definitional unfolding of `nRat`. -/
theorem nRat_def (u : ℕ) : nRat u = classicalPrimeEncoding.proj u 1 := rfl

/-- Denominator projection `D_ℚ(u) = (u)_2` on rational codes. -/
noncomputable def dRat (u : ℕ) : ℕ := classicalPrimeEncoding.proj u 2

/-- Definitional unfolding of `dRat`. -/
theorem dRat_def (u : ℕ) : dRat u = classicalPrimeEncoding.proj u 2 := rfl

/-- `sRat` is primitive recursive. -/
theorem primrec_sRat : Primrec sRat :=
  classicalPrimeEncoding.primrec_proj Primrec.id (Primrec.const 0)

/-- `nRat` is primitive recursive. -/
theorem primrec_nRat : Primrec nRat :=
  classicalPrimeEncoding.primrec_proj Primrec.id (Primrec.const 1)

/-- `dRat` is primitive recursive. -/
theorem primrec_dRat : Primrec dRat :=
  classicalPrimeEncoding.primrec_proj Primrec.id (Primrec.const 2)

private lemma isPrimrecTuple_of_primrec₁ {f : ℕ → ℕ} (hf : Primrec f) :
    IsPrimrecTuple fun x : Fin 1 → ℕ ↦ Part.some (f (x 0)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, hf.comp (Primrec.fin_app.comp .id (.const 0)), fun _ ↦ rfl⟩

private lemma isPrimrecTuple_of_primrec₂ {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (f (p 0) (p 1)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, hf.comp
    (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1)), fun _ ↦ rfl⟩

private lemma isPrimrecRel_of_primrecRel {R : ℕ → ℕ → Prop} (hR : PrimrecRel R) :
    IsPrimrecRel fun p : Fin 2 → ℕ ↦ R (p 0) (p 1) :=
  isPrimrecRel_iff_primrecPred.2 <| hR.comp
    (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1))

/-- `sRat` as a unary primitive recursive tuple function. -/
theorem isPrimrecTuple_sRat : IsPrimrecTuple fun x : Fin 1 → ℕ ↦ Part.some (sRat (x 0)) :=
  isPrimrecTuple_of_primrec₁ primrec_sRat

/-- `nRat` as a unary primitive recursive tuple function. -/
theorem isPrimrecTuple_nRat : IsPrimrecTuple fun x : Fin 1 → ℕ ↦ Part.some (nRat (x 0)) :=
  isPrimrecTuple_of_primrec₁ primrec_nRat

/-- `dRat` as a unary primitive recursive tuple function. -/
theorem isPrimrecTuple_dRat : IsPrimrecTuple fun x : Fin 1 → ℕ ↦ Part.some (dRat (x 0)) :=
  isPrimrecTuple_of_primrec₁ primrec_dRat

/-- Predicate `isRat(u)` recognizing valid rational codes `⟨s, N, D⟩` with `D ≠ 0`. -/
def isRat (u : ℕ) : Prop :=
  classicalPrimeEncoding.seq u ∧ classicalPrimeEncoding.lh u = 3 ∧
    classicalPrimeEncoding.proj u 2 ≠ 0

/-- Definitional unfolding of `isRat`. -/
theorem isRat_def (u : ℕ) :
    isRat u = (classicalPrimeEncoding.seq u ∧ classicalPrimeEncoding.lh u = 3 ∧
      classicalPrimeEncoding.proj u 2 ≠ 0) := rfl

/-- Characterization of `isRat`. -/
theorem isRat_iff (u : ℕ) :
    isRat u ↔ classicalPrimeEncoding.seq u ∧ classicalPrimeEncoding.lh u = 3 ∧ dRat u ≠ 0 :=
  Iff.rfl

/-- `isRat` is a primitive recursive predicate. -/
theorem primrecPred_isRat : PrimrecPred isRat :=
  classicalPrimeEncoding.primrecPred_seq.and
    ((Primrec.eq.comp classicalPrimeEncoding.primrec_lh (Primrec.const 3)).and
      (Primrec.eq.comp primrec_dRat (Primrec.const 0)).not)

/-- Boolean decision procedure for `isRat`. -/
noncomputable def isRatBool (u : ℕ) : Bool :=
  @decide (isRat u) (primrecPred_isRat.choose u)

/-- `isRatBool` is primitive recursive. -/
theorem primrec_isRatBool : Primrec isRatBool := primrecPred_isRat.choose_spec

/-- `isRatBool u = true` is equivalent to `isRat u`. -/
@[simp, grind =]
theorem isRatBool_eq_true_iff (u : ℕ) : isRatBool u = true ↔ isRat u :=
  @decide_eq_true_iff (isRat u) (primrecPred_isRat.choose u)

/-- `isRat` is a unary primitive recursive relation. -/
theorem isPrimrecRel_isRat : IsPrimrecRel (fun x : Fin 1 → ℕ ↦ isRat (x 0)) :=
  isPrimrecRel_iff_primrecPred.2
    (primrecPred_isRat.comp (Primrec.fin_app.comp .id (.const 0)))

/-- Rational value `rat(u) = (-1)^{s_ℚ(u)} · (N_ℚ(u) / D_ℚ(u))` decoded from `u : ℕ`. -/
noncomputable def ratVal (u : ℕ) : ℚ :=
  ((-1 : ℚ) ^ sRat u) * ((nRat u : ℚ) / (dRat u : ℚ))

/-- Definitional unfolding of `ratVal`. -/
theorem ratVal_def (u : ℕ) :
    ratVal u = ((-1 : ℚ) ^ sRat u) * ((nRat u : ℚ) / (dRat u : ℚ)) := rfl

/-- `0` is not a valid rational code. -/
theorem not_isRat_zero : ¬ isRat 0 := by
  rintro ⟨hseq, _, _⟩
  obtain ⟨l, hl⟩ := (classicalPrimeEncoding.seq_iff 0).1 hseq
  cases l with
  | nil => simp [classicalPrimeEncoding_empty] at hl
  | cons a l' =>
    rw [classicalPrimeEncoding_encodeSeq_cons] at hl
    have hpos : 0 < 2 ^ (a + 1) * ∏ i : Fin l'.length, (Nat.nth Nat.Prime (i + 1)) ^ (l'[i] + 1) :=
      Nat.mul_pos (by positivity)
        (Finset.prod_pos fun i _ ↦ pow_pos (Nat.prime_nth_prime (i + 1)).pos _)
    omega

/-- Constructs the triple sequence code `⟨s, n, d⟩` representing `(-1)^s · (n / d)`. -/
noncomputable def encodeRatCode (s n d : ℕ) : ℕ :=
  classicalPrimeEncoding.encodeTuple (Fin.cons s (Fin.cons n (Fin.cons d Fin.elim0)))

/-- Definitional unfolding of `encodeRatCode`. -/
theorem encodeRatCode_def (s n d : ℕ) :
    encodeRatCode s n d =
      classicalPrimeEncoding.encodeTuple (Fin.cons s (Fin.cons n (Fin.cons d Fin.elim0))) := rfl

private lemma primrec_tripleTuple :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦
      (Fin.cons q.1.1 (Fin.cons q.1.2 (Fin.cons q.2 Fin.elim0)) : Fin 3 → ℕ) := by
  refine Primrec.fin_curry.2 ((Primrec.fin_curry₁.2 fun i ↦ ?_).swap)
  fin_cases i
  · exact Primrec.fst.comp Primrec.fst
  · exact Primrec.snd.comp Primrec.fst
  · exact Primrec.snd

/-- `encodeRatCode` is primitive recursive in `(s, n, d)`. -/
theorem primrec_encodeRatCode : Primrec fun q : (ℕ × ℕ) × ℕ ↦ encodeRatCode q.1.1 q.1.2 q.2 :=
  (classicalPrimeEncoding.primrec_encodeTuple 3).comp primrec_tripleTuple

private lemma primrec_encodeRatCode_comp {α : Type*} [Primcodable α] {s n d : α → ℕ}
    (hs : Primrec s) (hn : Primrec n) (hd : Primrec d) :
    Primrec fun a ↦ encodeRatCode (s a) (n a) (d a) :=
  (primrec_encodeRatCode.comp ((hs.pair hn).pair hd)).of_eq fun _ ↦ rfl

private lemma computable_encodeRatCode_comp {α : Type*} [Primcodable α] {s n d : α → ℕ}
    (hs : Computable s) (hn : Computable n) (hd : Computable d) :
    Computable fun a ↦ encodeRatCode (s a) (n a) (d a) :=
  (primrec_encodeRatCode.to_comp.comp ((hs.pair hn).pair hd)).of_eq fun _ ↦ rfl

/-- `sRat` recovers `s` from `encodeRatCode s n d`. -/
@[simp]
theorem sRat_encodeRatCode (s n d : ℕ) : sRat (encodeRatCode s n d) = s :=
  classicalPrimeEncoding.proj_encodeTuple (Fin.cons s (Fin.cons n (Fin.cons d Fin.elim0))) 0

/-- `nRat` recovers `n` from `encodeRatCode s n d`. -/
@[simp]
theorem nRat_encodeRatCode (s n d : ℕ) : nRat (encodeRatCode s n d) = n :=
  classicalPrimeEncoding.proj_encodeTuple (Fin.cons s (Fin.cons n (Fin.cons d Fin.elim0))) 1

/-- `dRat` recovers `d` from `encodeRatCode s n d`. -/
@[simp]
theorem dRat_encodeRatCode (s n d : ℕ) : dRat (encodeRatCode s n d) = d :=
  classicalPrimeEncoding.proj_encodeTuple (Fin.cons s (Fin.cons n (Fin.cons d Fin.elim0))) 2

/-- Whenever `d ≠ 0`, `encodeRatCode s n d` satisfies `isRat`. -/
@[simp]
theorem isRat_encodeRatCode {s n d : ℕ} (hd : d ≠ 0) : isRat (encodeRatCode s n d) := by
  refine ⟨classicalPrimeEncoding.seq_encodeTuple _, classicalPrimeEncoding.lh_encodeTuple _, ?_⟩
  rw [← dRat_def, dRat_encodeRatCode]; exact hd

/-- Decoding `encodeRatCode s n d` yields `(-1)^s · (n / d)`. -/
@[simp]
theorem ratVal_encodeRatCode (s n d : ℕ) :
    ratVal (encodeRatCode s n d) = ((-1 : ℚ) ^ s) * ((n : ℚ) / (d : ℚ)) := by
  simp [ratVal]

/-- Every valid rational code `u` decomposes as `encodeRatCode (sRat u) (nRat u) (dRat u)` with
`dRat u ≠ 0`. -/
theorem eq_encodeRatCode_of_isRat {u : ℕ} (hu : isRat u) :
    u = encodeRatCode (sRat u) (nRat u) (dRat u) := by
  rcases hu with ⟨hseq, hlh, _⟩
  obtain ⟨l, rfl⟩ := (classicalPrimeEncoding.seq_iff u).1 hseq
  have hlen : l.length = 3 := by simpa [classicalPrimeEncoding.lh_encodeSeq] using hlh
  match l, hlen with
  | [a, b, c], _ =>
    have ha : sRat (classicalPrimeEncoding.encodeSeq [a, b, c]) = a := by
      simpa [sRat] using classicalPrimeEncoding.proj_encodeSeq [a, b, c] ⟨0, by simp⟩
    have hb : nRat (classicalPrimeEncoding.encodeSeq [a, b, c]) = b := by
      simpa [nRat] using classicalPrimeEncoding.proj_encodeSeq [a, b, c] ⟨1, by simp⟩
    have hc : dRat (classicalPrimeEncoding.encodeSeq [a, b, c]) = c := by
      simpa [dRat] using classicalPrimeEncoding.proj_encodeSeq [a, b, c] ⟨2, by simp⟩
    rw [ha, hb, hc]; rfl

/-- Characterization of `isRat` via `encodeRatCode`. -/
theorem isRat_iff_exists_encodeRatCode (u : ℕ) :
    isRat u ↔ ∃ s n d : ℕ, d ≠ 0 ∧ u = encodeRatCode s n d :=
  ⟨fun hu ↦ ⟨sRat u, nRat u, dRat u, hu.2.2, eq_encodeRatCode_of_isRat hu⟩,
    fun ⟨_, _, _, hd, heq⟩ ↦ heq ▸ isRat_encodeRatCode hd⟩

private lemma natAbs_cast_rat_of_neg {z : ℤ} (hz : z < 0) :
    (z.natAbs : ℚ) = -(z : ℚ) := by
  have h1 : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz.le
  have h2 := congrArg (Int.cast : ℤ → ℚ) h1
  simpa using h2

private lemma natAbs_cast_rat_of_nonneg {z : ℤ} (hz : 0 ≤ z) :
    (z.natAbs : ℚ) = (z : ℚ) := by
  have h1 : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
  have h2 := congrArg (Int.cast : ℤ → ℚ) h1
  simpa using h2

/-- Every rational number `q : ℚ` admits at least one valid rational code. -/
theorem exists_isRat_ratVal_eq (q : ℚ) : ∃ u, isRat u ∧ ratVal u = q := by
  let s : ℕ := if q.num < 0 then 1 else 0
  refine ⟨encodeRatCode s q.num.natAbs q.den, isRat_encodeRatCode q.den_nz, ?_⟩
  rw [ratVal_encodeRatCode]
  by_cases hneg : q.num < 0
  · have habs := natAbs_cast_rat_of_neg hneg
    have hs : s = 1 := ite_eq_left hneg
    rw [hs, pow_one, habs]
    have hcast := Rat.num_div_den q
    linarith [show (-1 : ℚ) * (-(q.num : ℚ) / (q.den : ℚ)) = (q.num : ℚ) / (q.den : ℚ) by ring]
  · have hnonneg : 0 ≤ q.num := not_lt.1 hneg
    have habs := natAbs_cast_rat_of_nonneg hnonneg
    have hs : s = 0 := ite_eq_right hneg
    rw [hs, pow_zero, one_mul, habs, Rat.num_div_den]

/-- Canonical rational code `⟨0, 0, 1⟩` representing `0 : ℚ`. -/
noncomputable def ratZeroCode : ℕ := encodeRatCode 0 0 1

/-- `ratZeroCode` is a valid rational code. -/
@[simp] theorem isRat_ratZeroCode : isRat ratZeroCode := isRat_encodeRatCode Nat.one_ne_zero

/-- `ratZeroCode` decodes to `0 : ℚ`. -/
@[simp] theorem ratVal_ratZeroCode : ratVal ratZeroCode = 0 := by simp [ratZeroCode]

/-- Canonical rational code `⟨0, 1, 1⟩` representing `1 : ℚ`. -/
noncomputable def ratOneCode : ℕ := encodeRatCode 0 1 1

/-- `ratOneCode` is a valid rational code. -/
@[simp] theorem isRat_ratOneCode : isRat ratOneCode := isRat_encodeRatCode Nat.one_ne_zero

/-- `ratOneCode` decodes to `1 : ℚ`. -/
@[simp] theorem ratVal_ratOneCode : ratVal ratOneCode = 1 := by simp [ratOneCode]

/-- Canonical rational code `⟨1, 1, 1⟩` representing `-1 : ℚ`. -/
noncomputable def ratNegOneCode : ℕ := encodeRatCode 1 1 1

/-- `ratNegOneCode` is a valid rational code. -/
@[simp] theorem isRat_ratNegOneCode : isRat ratNegOneCode := isRat_encodeRatCode Nat.one_ne_zero

/-- `ratNegOneCode` decodes to `-1 : ℚ`. -/
@[simp] theorem ratVal_ratNegOneCode : ratVal ratNegOneCode = -1 := by simp [ratNegOneCode]

/-- Canonical dyadic rational code `⟨s, 1, 2^k⟩` representing `(-1)^s · 2^{-k}`. -/
noncomputable def ratDyadicCode (s k : ℕ) : ℕ := encodeRatCode s 1 (2 ^ k)

/-- `ratDyadicCode s k` is a valid rational code. -/
@[simp] theorem isRat_ratDyadicCode (s k : ℕ) : isRat (ratDyadicCode s k) :=
  isRat_encodeRatCode (pow_ne_zero k (by decide))

/-- `ratDyadicCode s k` decodes to `(-1)^s · (1 / 2^k)`. -/
@[simp] theorem ratVal_ratDyadicCode (s k : ℕ) :
    ratVal (ratDyadicCode s k) = ((-1 : ℚ) ^ s) * (1 / ((2 : ℚ) ^ k)) := by
  simp [ratDyadicCode]

/-! ### Parity helpers and rational operations (Lemma 10 & Lemma 11) -/

/-- Evenness predicate `even(n) ↔ n % 2 = 0` on natural numbers. -/
def evenNat (n : ℕ) : Prop := n % 2 = 0

/-- Definitional unfolding of `evenNat`. -/
theorem evenNat_def (n : ℕ) : evenNat n = (n % 2 = 0) := rfl

/-- Oddness predicate `odd(n) ↔ n % 2 = 1` on natural numbers. -/
def oddNat (n : ℕ) : Prop := n % 2 = 1

/-- Definitional unfolding of `oddNat`. -/
theorem oddNat_def (n : ℕ) : oddNat n = (n % 2 = 1) := rfl

/-- `evenNat` is primitive recursive. -/
theorem primrecPred_evenNat : PrimrecPred evenNat :=
  Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)

/-- `oddNat` is primitive recursive. -/
theorem primrecPred_oddNat : PrimrecPred oddNat :=
  Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)

private lemma neg_one_pow_eq_ite_mod (n : ℕ) :
    ((-1 : ℚ) ^ n) = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]

private lemma neg_one_pow_of_mod_eq_zero {n : ℕ} (h : n % 2 = 0) : ((-1 : ℚ) ^ n) = 1 := by
  rw [neg_one_pow_eq_ite_mod, ite_eq_left h]

private lemma neg_one_pow_of_mod_eq_one {n : ℕ} (h : n % 2 = 1) : ((-1 : ℚ) ^ n) = -1 := by
  rw [neg_one_pow_eq_ite_mod, ite_eq_right (by omega)]

private lemma neg_one_pow_add_of_even {a b : ℕ} (h : (a + b) % 2 = 0) :
    ((-1 : ℚ) ^ b) = (-1 : ℚ) ^ a := by
  rw [neg_one_pow_eq_ite_mod, neg_one_pow_eq_ite_mod]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all <;> omega

private lemma neg_one_pow_add_of_odd {a b : ℕ} (h : (a + b) % 2 = 1) :
    ((-1 : ℚ) ^ b) = -((-1 : ℚ) ^ a) := by
  rw [neg_one_pow_eq_ite_mod, neg_one_pow_eq_ite_mod]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all <;> omega

/-- Boolean indicator for case `R_1(x, y)` of rational addition (`s_ℚ(x) ≡ s_ℚ(y) (mod 2)`). -/
noncomputable def ratAddR1Bool (x y : ℕ) : Bool :=
  decide ((sRat x + sRat y) % 2 = 0)

/-- Boolean indicator for case `R_2(x, y)` of rational addition. -/
noncomputable def ratAddR2Bool (x y : ℕ) : Bool :=
  decide ((sRat x + sRat y) % 2 = 1) && decide (nRat y * dRat x ≤ nRat x * dRat y)

/-- Boolean indicator for case `R_3(x, y)` of rational addition. -/
noncomputable def ratAddR3Bool (x y : ℕ) : Bool :=
  decide ((sRat x + sRat y) % 2 = 1) && decide (nRat x * dRat y < nRat y * dRat x)

private lemma primrec_ratAddR1Bool : Primrec fun p : ℕ × ℕ ↦ ratAddR1Bool p.1 p.2 :=
  Primrec.eq.decide.comp
    (Primrec.nat_mod.comp
      (Primrec.nat_add.comp (primrec_sRat.comp Primrec.fst) (primrec_sRat.comp Primrec.snd))
      (Primrec.const 2))
    (Primrec.const 0)

private lemma primrec_ratAddR2Bool : Primrec fun p : ℕ × ℕ ↦ ratAddR2Bool p.1 p.2 :=
  Primrec.and.comp
    (Primrec.eq.decide.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_add.comp (primrec_sRat.comp Primrec.fst) (primrec_sRat.comp Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1))
    (Primrec.nat_le.decide.comp
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.snd) (primrec_dRat.comp Primrec.fst))
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.fst) (primrec_dRat.comp Primrec.snd)))

private lemma primrec_ratAddR3Bool : Primrec fun p : ℕ × ℕ ↦ ratAddR3Bool p.1 p.2 :=
  Primrec.and.comp
    (Primrec.eq.decide.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_add.comp (primrec_sRat.comp Primrec.fst) (primrec_sRat.comp Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1))
    (Primrec.nat_lt.decide.comp
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.fst) (primrec_dRat.comp Primrec.snd))
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.snd) (primrec_dRat.comp Primrec.fst)))

/-- Sign exponent component `s_+(x, y)` of rational addition. -/
noncomputable def ratAddSign (x y : ℕ) : ℕ :=
  bif ratAddR3Bool x y then sRat y else sRat x

/-- Numerator component `N_+(x, y)` of rational addition. -/
noncomputable def ratAddNum (x y : ℕ) : ℕ :=
  bif ratAddR1Bool x y then nRat x * dRat y + nRat y * dRat x
  else bif ratAddR2Bool x y then nRat x * dRat y - nRat y * dRat x
  else nRat y * dRat x - nRat x * dRat y

/-- Denominator component `D_+(x, y)` of rational addition. -/
noncomputable def ratAddDen (x y : ℕ) : ℕ := dRat x * dRat y

/-- Primitive recursive rational addition `x +_ℚ y` on rational codes (Lemma 10). -/
noncomputable def ratAdd (x y : ℕ) : ℕ :=
  encodeRatCode (ratAddSign x y) (ratAddNum x y) (ratAddDen x y)

/-- Definitional unfolding of `ratAdd`. -/
theorem ratAdd_def (x y : ℕ) :
    ratAdd x y = encodeRatCode (ratAddSign x y) (ratAddNum x y) (ratAddDen x y) := rfl

/-- `ratAdd` is binary primitive recursive. -/
theorem primrec₂_ratAdd : Primrec₂ ratAdd := by
  have hs : Primrec fun p : ℕ × ℕ ↦ ratAddSign p.1 p.2 :=
    Primrec.cond primrec_ratAddR3Bool (primrec_sRat.comp Primrec.snd)
      (primrec_sRat.comp Primrec.fst)
  have hc1 : Primrec fun p : ℕ × ℕ ↦ nRat p.1 * dRat p.2 + nRat p.2 * dRat p.1 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.fst) (primrec_dRat.comp Primrec.snd))
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.snd) (primrec_dRat.comp Primrec.fst))
  have hc2 : Primrec fun p : ℕ × ℕ ↦ nRat p.1 * dRat p.2 - nRat p.2 * dRat p.1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.fst) (primrec_dRat.comp Primrec.snd))
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.snd) (primrec_dRat.comp Primrec.fst))
  have hc3 : Primrec fun p : ℕ × ℕ ↦ nRat p.2 * dRat p.1 - nRat p.1 * dRat p.2 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.snd) (primrec_dRat.comp Primrec.fst))
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.fst) (primrec_dRat.comp Primrec.snd))
  have hn : Primrec fun p : ℕ × ℕ ↦ ratAddNum p.1 p.2 :=
    Primrec.cond primrec_ratAddR1Bool hc1 (Primrec.cond primrec_ratAddR2Bool hc2 hc3)
  have hd : Primrec fun p : ℕ × ℕ ↦ ratAddDen p.1 p.2 :=
    Primrec.nat_mul.comp (primrec_dRat.comp Primrec.fst) (primrec_dRat.comp Primrec.snd)
  exact (primrec_encodeRatCode_comp hs hn hd).to₂

/-- `ratAdd` as a binary primitive recursive tuple function. -/
theorem isPrimrecTuple_ratAdd :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (ratAdd (p 0) (p 1)) :=
  isPrimrecTuple_of_primrec₂ primrec₂_ratAdd

/-- `ratAdd` preserves `isRat`. -/
theorem isRat_ratAdd {x y : ℕ} (hx : isRat x) (hy : isRat y) : isRat (ratAdd x y) :=
  isRat_encodeRatCode (Nat.mul_ne_zero hx.2.2 hy.2.2)

/-- `ratAdd` decodes to the rational sum `ratVal x + ratVal y` on valid rational codes. -/
theorem ratVal_ratAdd {x y : ℕ} (hx : isRat x) (hy : isRat y) :
    ratVal (ratAdd x y) = ratVal x + ratVal y := by
  have hdx : (dRat x : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hx.2.2
  have hdy : (dRat y : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hy.2.2
  rw [ratAdd_def, ratVal_encodeRatCode, ratVal_def, ratVal_def]
  dsimp only [ratAddSign, ratAddNum, ratAddDen]
  rcases Nat.mod_two_eq_zero_or_one (sRat x + sRat y) with hev | hodd
  · have hr1 : ratAddR1Bool x y = true := decide_eq_true hev
    have hr3 : ratAddR3Bool x y = false := by
      dsimp only [ratAddR3Bool]; simp [hev]
    rw [hr1, hr3]; simp only [Bool.cond_true, Bool.cond_false]
    have hsign := neg_one_pow_add_of_even hev
    rw [hsign]; push_cast; field_simp
  · have hr1 : ratAddR1Bool x y = false := decide_eq_false (by omega)
    rw [hr1]; simp only [Bool.cond_false]
    by_cases hle : nRat y * dRat x ≤ nRat x * dRat y
    · have hr2 : ratAddR2Bool x y = true := by
        dsimp only [ratAddR2Bool]; simp [hodd, hle]
      have hr3 : ratAddR3Bool x y = false := by
        dsimp only [ratAddR3Bool]; simp [hodd, Nat.not_lt.2 hle]
      rw [hr2, hr3]; simp only [Bool.cond_true, Bool.cond_false]
      have hsign := neg_one_pow_add_of_odd hodd
      have hsub : ((nRat x * dRat y - nRat y * dRat x : ℕ) : ℚ) =
          (nRat x : ℚ) * (dRat y : ℚ) - (nRat y : ℚ) * (dRat x : ℚ) := by
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul]
      rw [hsign, hsub]; push_cast; field_simp; ring
    · have hlt : nRat x * dRat y < nRat y * dRat x := Nat.lt_of_not_ge hle
      have hr2 : ratAddR2Bool x y = false := by
        dsimp only [ratAddR2Bool]; simp [hodd, hle]
      have hr3 : ratAddR3Bool x y = true := by
        dsimp only [ratAddR3Bool]; simp [hodd, hlt]
      rw [hr2, hr3]; simp only [Bool.cond_true, Bool.cond_false]
      have hsign : ((-1 : ℚ) ^ sRat x) = -((-1 : ℚ) ^ sRat y) := by
        rw [neg_one_pow_add_of_odd hodd]; ring
      have hsub : ((nRat y * dRat x - nRat x * dRat y : ℕ) : ℚ) =
          (nRat y : ℚ) * (dRat x : ℚ) - (nRat x : ℚ) * (dRat y : ℚ) := by
        rw [Nat.cast_sub (le_of_lt hlt), Nat.cast_mul, Nat.cast_mul]
      rw [hsign, hsub]; push_cast; field_simp; ring

/-- Primitive recursive rational negation on rational codes. -/
noncomputable def ratNeg (x : ℕ) : ℕ := encodeRatCode (sRat x + 1) (nRat x) (dRat x)

/-- Definitional unfolding of `ratNeg`. -/
theorem ratNeg_def (x : ℕ) : ratNeg x = encodeRatCode (sRat x + 1) (nRat x) (dRat x) := rfl

/-- `ratNeg` is primitive recursive. -/
theorem primrec_ratNeg : Primrec ratNeg :=
  primrec_encodeRatCode_comp (Primrec.succ.comp primrec_sRat) primrec_nRat primrec_dRat

/-- `ratNeg` preserves `isRat`. -/
theorem isRat_ratNeg {x : ℕ} (hx : isRat x) : isRat (ratNeg x) := isRat_encodeRatCode hx.2.2

/-- `ratNeg` decodes to `-ratVal x`. -/
theorem ratVal_ratNeg (x : ℕ) : ratVal (ratNeg x) = -ratVal x := by
  rw [ratNeg_def, ratVal_encodeRatCode, ratVal_def, pow_succ']; ring

/-- Primitive recursive rational subtraction `x -_ℚ y` on rational codes (Lemma 10). -/
noncomputable def ratSub (x y : ℕ) : ℕ := ratAdd x (ratNeg y)

/-- Definitional unfolding of `ratSub`. -/
theorem ratSub_def (x y : ℕ) : ratSub x y = ratAdd x (ratNeg y) := rfl

/-- `ratSub` is binary primitive recursive. -/
theorem primrec₂_ratSub : Primrec₂ ratSub :=
  (primrec₂_ratAdd.comp Primrec.fst (primrec_ratNeg.comp Primrec.snd)).to₂

/-- `ratSub` as a binary primitive recursive tuple function. -/
theorem isPrimrecTuple_ratSub :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (ratSub (p 0) (p 1)) :=
  isPrimrecTuple_of_primrec₂ primrec₂_ratSub

/-- `ratSub` preserves `isRat`. -/
theorem isRat_ratSub {x y : ℕ} (hx : isRat x) (hy : isRat y) : isRat (ratSub x y) :=
  isRat_ratAdd hx (isRat_ratNeg hy)

/-- `ratSub` decodes to `ratVal x - ratVal y` on valid rational codes. -/
theorem ratVal_ratSub {x y : ℕ} (hx : isRat x) (hy : isRat y) :
    ratVal (ratSub x y) = ratVal x - ratVal y := by
  rw [ratSub_def, ratVal_ratAdd hx (isRat_ratNeg hy), ratVal_ratNeg, sub_eq_add_neg]

/-- Primitive recursive rational multiplication `x ·_ℚ y` on rational codes (Lemma 10). -/
noncomputable def ratMul (x y : ℕ) : ℕ :=
  encodeRatCode (sRat x + sRat y) (nRat x * nRat y) (dRat x * dRat y)

/-- Definitional unfolding of `ratMul`. -/
theorem ratMul_def (x y : ℕ) :
    ratMul x y = encodeRatCode (sRat x + sRat y) (nRat x * nRat y) (dRat x * dRat y) := rfl

/-- `ratMul` is binary primitive recursive. -/
theorem primrec₂_ratMul : Primrec₂ ratMul :=
  (primrec_encodeRatCode_comp
    (Primrec.nat_add.comp (primrec_sRat.comp Primrec.fst) (primrec_sRat.comp Primrec.snd))
    (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.fst) (primrec_nRat.comp Primrec.snd))
    (Primrec.nat_mul.comp (primrec_dRat.comp Primrec.fst) (primrec_dRat.comp Primrec.snd))).to₂

/-- `ratMul` as a binary primitive recursive tuple function. -/
theorem isPrimrecTuple_ratMul :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (ratMul (p 0) (p 1)) :=
  isPrimrecTuple_of_primrec₂ primrec₂_ratMul

/-- `ratMul` preserves `isRat`. -/
theorem isRat_ratMul {x y : ℕ} (hx : isRat x) (hy : isRat y) : isRat (ratMul x y) :=
  isRat_encodeRatCode (Nat.mul_ne_zero hx.2.2 hy.2.2)

/-- `ratMul` decodes to `ratVal x * ratVal y`. -/
theorem ratVal_ratMul (x y : ℕ) : ratVal (ratMul x y) = ratVal x * ratVal y := by
  rw [ratMul_def, ratVal_encodeRatCode, ratVal_def, ratVal_def, pow_add]
  push_cast; ring

/-- Primitive recursive rational division `x /_ℚ y` on rational codes, returning `0` when
`N_ℚ(y) = 0` (Lemma 10). -/
noncomputable def ratDiv (x y : ℕ) : ℕ :=
  bif decide (nRat y = 0) then 0
  else encodeRatCode (sRat x + sRat y) (nRat x * dRat y) (nRat y * dRat x)

/-- Definitional unfolding of `ratDiv`. -/
theorem ratDiv_def (x y : ℕ) :
    ratDiv x y = bif decide (nRat y = 0) then 0
      else encodeRatCode (sRat x + sRat y) (nRat x * dRat y) (nRat y * dRat x) := rfl

/-- `ratDiv` is binary primitive recursive. -/
theorem primrec₂_ratDiv : Primrec₂ ratDiv := by
  have hcond : Primrec fun p : ℕ × ℕ ↦ decide (nRat p.2 = 0) :=
    Primrec.eq.decide.comp (primrec_nRat.comp Primrec.snd) (Primrec.const 0)
  have hbody := primrec_encodeRatCode_comp
    (Primrec.nat_add.comp (primrec_sRat.comp Primrec.fst) (primrec_sRat.comp Primrec.snd))
    (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.fst) (primrec_dRat.comp Primrec.snd))
    (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.snd) (primrec_dRat.comp Primrec.fst))
  exact (Primrec.cond hcond (Primrec.const 0) hbody).to₂

/-- `ratDiv` as a binary primitive recursive tuple function. -/
theorem isPrimrecTuple_ratDiv :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (ratDiv (p 0) (p 1)) :=
  isPrimrecTuple_of_primrec₂ primrec₂_ratDiv

/-- `ratDiv` preserves `isRat` whenever `ratVal y ≠ 0`. -/
theorem isRat_ratDiv {x y : ℕ} (hx : isRat x) (hynz : ratVal y ≠ 0) :
    isRat (ratDiv x y) := by
  have hny : nRat y ≠ 0 := fun h0 ↦ hynz (by simp [ratVal_def, h0])
  rw [ratDiv_def, decide_eq_false hny]; simp only [Bool.cond_false]
  exact isRat_encodeRatCode (Nat.mul_ne_zero hny hx.2.2)

/-- `ratDiv` decodes to `ratVal x / ratVal y` whenever `ratVal y ≠ 0`. -/
theorem ratVal_ratDiv_of_ne_zero {x y : ℕ} (hx : isRat x) (hy : isRat y) (hynz : ratVal y ≠ 0) :
    ratVal (ratDiv x y) = ratVal x / ratVal y := by
  have hny : nRat y ≠ 0 := fun h0 ↦ hynz (by simp [ratVal_def, h0])
  have hdx_q : (dRat x : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hx.2.2
  have hdy_q : (dRat y : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hy.2.2
  have hny_q : (nRat y : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hny
  have hpow_sq : ((-1 : ℚ) ^ sRat y) * ((-1 : ℚ) ^ sRat y) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [ratDiv_def, decide_eq_false hny]
  simp only [Bool.cond_false]
  rw [ratVal_encodeRatCode, ratVal_def, ratVal_def, pow_add]
  push_cast
  field_simp
  rw [sq, hpow_sq, one_mul]

/-- `ratDiv` returns `0` when `y` is a valid rational code of `0`. -/
theorem ratDiv_eq_zero_of_ratVal_eq_zero {x y : ℕ} (hy : isRat y) (hyz : ratVal y = 0) :
    ratDiv x y = 0 := by
  have hdy : (dRat y : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hy.2.2
  have hpow : ((-1 : ℚ) ^ sRat y) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hny_q : (nRat y : ℚ) = 0 := by
    rw [ratVal_def] at hyz
    rcases mul_eq_zero.1 hyz with hp | hd
    · exact absurd hp hpow
    · exact (div_eq_zero_iff.1 hd).resolve_right hdy
  have hny : nRat y = 0 := Nat.cast_eq_zero.1 hny_q
  rw [ratDiv_def, decide_eq_true hny]; rfl

/-- Equality relation `= _ℚ` on rational codes (Lemma 10). -/
def ratEq (x y : ℕ) : Prop := isRat x ∧ isRat y ∧ ratVal x = ratVal y

/-- Definitional unfolding of `ratEq`. -/
theorem ratEq_def (x y : ℕ) : ratEq x y = (isRat x ∧ isRat y ∧ ratVal x = ratVal y) := rfl

/-- Characterization of `ratEq`. -/
@[simp, grind =]
theorem ratEq_iff (x y : ℕ) : ratEq x y ↔ isRat x ∧ isRat y ∧ ratVal x = ratVal y := Iff.rfl

/-- Non-strict order `≤_ℚ` on rational codes (Lemma 10). -/
def ratLe (x y : ℕ) : Prop := isRat x ∧ isRat y ∧ ratVal x ≤ ratVal y

/-- Definitional unfolding of `ratLe`. -/
theorem ratLe_def (x y : ℕ) : ratLe x y = (isRat x ∧ isRat y ∧ ratVal x ≤ ratVal y) := rfl

/-- Characterization of `ratLe`. -/
@[simp, grind =]
theorem ratLe_iff (x y : ℕ) : ratLe x y ↔ isRat x ∧ isRat y ∧ ratVal x ≤ ratVal y := Iff.rfl

/-- Strict order `<_ℚ` on rational codes (Lemma 10). -/
def ratLt (x y : ℕ) : Prop := isRat x ∧ isRat y ∧ ratVal x < ratVal y

/-- Definitional unfolding of `ratLt`. -/
theorem ratLt_def (x y : ℕ) : ratLt x y = (isRat x ∧ isRat y ∧ ratVal x < ratVal y) := rfl

/-- Characterization of `ratLt`. -/
@[simp, grind =]
theorem ratLt_iff (x y : ℕ) : ratLt x y ↔ isRat x ∧ isRat y ∧ ratVal x < ratVal y := Iff.rfl

private lemma ratVal_eq_iff_arith {x y : ℕ} (hx : isRat x) (hy : isRat y) :
    ratVal x = ratVal y ↔
      (evenNat (sRat x + sRat y) ∧ nRat x * dRat y = nRat y * dRat x) ∨
        (nRat x = 0 ∧ nRat y = 0) := by
  have hdx : (0 : ℚ) < (dRat x : ℚ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hx.2.2)
  have hdy : (0 : ℚ) < (dRat y : ℚ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hy.2.2)
  have hnx0 : (0 : ℚ) ≤ (nRat x : ℚ) / (dRat x : ℚ) := div_nonneg (Nat.cast_nonneg _) hdx.le
  have hny0 : (0 : ℚ) ≤ (nRat y : ℚ) / (dRat y : ℚ) := div_nonneg (Nat.cast_nonneg _) hdy.le
  have hcross : (nRat x : ℚ) / (dRat x : ℚ) = (nRat y : ℚ) / (dRat y : ℚ) ↔
      nRat x * dRat y = nRat y * dRat x := by
    rw [div_eq_div_iff hdx.ne' hdy.ne']
    exact_mod_cast Iff.rfl
  rw [ratVal_def, ratVal_def]
  rcases Nat.mod_two_eq_zero_or_one (sRat x + sRat y) with hev | hodd
  · have hsign := neg_one_pow_add_of_even hev
    have hpow : ((-1 : ℚ) ^ sRat x) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hsign, mul_eq_mul_left_iff]
    constructor
    · rintro (hc | h0)
      · exact Or.inl ⟨hev, hcross.1 hc⟩
      · exact absurd h0 hpow
    · rintro (⟨_, hc⟩ | ⟨hx0, hy0⟩)
      · exact Or.inl (hcross.2 hc)
      · exact Or.inl (by simp [hx0, hy0])
  · have hr1 : ¬ evenNat (sRat x + sRat y) := fun h ↦ by dsimp only [evenNat] at h; omega
    have hsign := neg_one_pow_add_of_odd hodd
    rw [hsign, neg_mul]
    rcases Nat.mod_two_eq_zero_or_one (sRat x) with hsx | hsx
    · rw [neg_one_pow_of_mod_eq_zero hsx, one_mul, one_mul]
      constructor
      · intro heq
        have hle0 : (nRat x : ℚ) / (dRat x : ℚ) ≤ 0 := by linarith
        have hqx : (nRat x : ℚ) / (dRat x : ℚ) = 0 := le_antisymm hle0 hnx0
        have hqy : (nRat y : ℚ) / (dRat y : ℚ) = 0 := by linarith
        exact Or.inr ⟨Nat.cast_eq_zero.1 ((div_eq_zero_iff.1 hqx).resolve_right hdx.ne'),
          Nat.cast_eq_zero.1 ((div_eq_zero_iff.1 hqy).resolve_right hdy.ne')⟩
      · rintro (⟨h, _⟩ | ⟨hx0, hy0⟩)
        · exact absurd h hr1
        · simp [hx0, hy0]
    · rw [neg_one_pow_of_mod_eq_one hsx, neg_one_mul, neg_one_mul, neg_neg]
      constructor
      · intro heq
        have hle0 : (nRat y : ℚ) / (dRat y : ℚ) ≤ 0 := by linarith
        have hqy : (nRat y : ℚ) / (dRat y : ℚ) = 0 := le_antisymm hle0 hny0
        have hqx : (nRat x : ℚ) / (dRat x : ℚ) = 0 := by linarith
        exact Or.inr ⟨Nat.cast_eq_zero.1 ((div_eq_zero_iff.1 hqx).resolve_right hdx.ne'),
          Nat.cast_eq_zero.1 ((div_eq_zero_iff.1 hqy).resolve_right hdy.ne')⟩
      · rintro (⟨h, _⟩ | ⟨hx0, hy0⟩)
        · exact absurd h hr1
        · simp [hx0, hy0]

private lemma ratVal_lt_iff_arith {x y : ℕ} (hx : isRat x) (hy : isRat y) :
    ratVal x < ratVal y ↔
      (evenNat (sRat x) ∧ evenNat (sRat y) ∧ nRat x * dRat y < nRat y * dRat x) ∨
        (oddNat (sRat x) ∧ oddNat (sRat y) ∧ nRat y * dRat x < nRat x * dRat y) ∨
        (oddNat (sRat x) ∧ evenNat (sRat y) ∧ ¬ (nRat x = 0 ∧ nRat y = 0)) := by
  have hdx : (0 : ℚ) < (dRat x : ℚ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hx.2.2)
  have hdy : (0 : ℚ) < (dRat y : ℚ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hy.2.2)
  have hnx0 : (0 : ℚ) ≤ (nRat x : ℚ) / (dRat x : ℚ) := div_nonneg (Nat.cast_nonneg _) hdx.le
  have hny0 : (0 : ℚ) ≤ (nRat y : ℚ) / (dRat y : ℚ) := div_nonneg (Nat.cast_nonneg _) hdy.le
  have hlt_xy : (nRat x : ℚ) / (dRat x : ℚ) < (nRat y : ℚ) / (dRat y : ℚ) ↔
      nRat x * dRat y < nRat y * dRat x := by
    rw [div_lt_div_iff₀ hdx hdy]; exact_mod_cast Iff.rfl
  have hlt_yx : (nRat y : ℚ) / (dRat y : ℚ) < (nRat x : ℚ) / (dRat x : ℚ) ↔
      nRat y * dRat x < nRat x * dRat y := by
    rw [div_lt_div_iff₀ hdy hdx]; exact_mod_cast Iff.rfl
  rw [ratVal_def, ratVal_def]
  rcases Nat.mod_two_eq_zero_or_one (sRat x) with hsx | hsx <;>
    rcases Nat.mod_two_eq_zero_or_one (sRat y) with hsy | hsy
  · rw [neg_one_pow_of_mod_eq_zero hsx, neg_one_pow_of_mod_eq_zero hsy, one_mul, one_mul]
    simp only [evenNat, oddNat, hsx, hsy, zero_ne_one, false_and, or_false, true_and, hlt_xy]
  · rw [neg_one_pow_of_mod_eq_zero hsx, neg_one_pow_of_mod_eq_one hsy, one_mul, neg_one_mul]
    constructor
    · intro hlt; linarith
    · rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> dsimp only [evenNat, oddNat] at h <;> omega
  · rw [neg_one_pow_of_mod_eq_one hsx, neg_one_pow_of_mod_eq_zero hsy, neg_one_mul, one_mul]
    constructor
    · intro hlt
      right; right; refine ⟨hsx, hsy, ?_⟩
      rintro ⟨hx0, hy0⟩; simp [hx0, hy0] at hlt
    · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, hne⟩)
      · dsimp only [evenNat] at h; omega
      · dsimp only [oddNat] at h; omega
      · by_cases hx0 : nRat x = 0
        · have hy0 : nRat y ≠ 0 := fun h ↦ hne ⟨hx0, h⟩
          have hpos : (0 : ℚ) < (nRat y : ℚ) / (dRat y : ℚ) :=
            div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hy0)) hdy
          simpa [hx0] using hpos
        · have hpos : (0 : ℚ) < (nRat x : ℚ) / (dRat x : ℚ) :=
            div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hx0)) hdx
          linarith
  · rw [neg_one_pow_of_mod_eq_one hsx, neg_one_pow_of_mod_eq_one hsy,
      neg_one_mul, neg_one_mul, neg_lt_neg_iff]
    simp only [evenNat, oddNat, hsx, hsy, one_ne_zero, false_and, false_or, or_false, true_and,
      hlt_yx]

/-- `ratEq` is a binary primitive recursive relation. -/
theorem primrecRel_ratEq : PrimrecRel ratEq := by
  have hr : PrimrecRel fun x y : ℕ ↦
      (evenNat (sRat x + sRat y) ∧ nRat x * dRat y = nRat y * dRat x) ∨
        (nRat x = 0 ∧ nRat y = 0) :=
    ((primrecPred_evenNat.comp (Primrec.nat_add.comp (primrec_sRat.comp Primrec.fst)
      (primrec_sRat.comp Primrec.snd))).and (Primrec.eq.comp
        (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.fst) (primrec_dRat.comp Primrec.snd))
        (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.snd) (primrec_dRat.comp Primrec.fst)))).or
      ((Primrec.eq.comp (primrec_nRat.comp Primrec.fst) (Primrec.const 0)).and
        (Primrec.eq.comp (primrec_nRat.comp Primrec.snd) (Primrec.const 0)))
  refine ((primrecPred_isRat.comp Primrec.fst).and
    ((primrecPred_isRat.comp Primrec.snd).and hr)).of_eq ?_
  rintro ⟨x, y⟩; simp only [ratEq_iff, and_congr_right_iff]
  exact fun hx hy ↦ (ratVal_eq_iff_arith hx hy).symm

/-- `ratLt` is a binary primitive recursive relation. -/
theorem primrecRel_ratLt : PrimrecRel ratLt := by
  have hevx : PrimrecPred fun p : ℕ × ℕ ↦ evenNat (sRat p.1) :=
    primrecPred_evenNat.comp (primrec_sRat.comp Primrec.fst)
  have hevy : PrimrecPred fun p : ℕ × ℕ ↦ evenNat (sRat p.2) :=
    primrecPred_evenNat.comp (primrec_sRat.comp Primrec.snd)
  have hodx : PrimrecPred fun p : ℕ × ℕ ↦ oddNat (sRat p.1) :=
    primrecPred_oddNat.comp (primrec_sRat.comp Primrec.fst)
  have hody : PrimrecPred fun p : ℕ × ℕ ↦ oddNat (sRat p.2) :=
    primrecPred_oddNat.comp (primrec_sRat.comp Primrec.snd)
  have hxy : PrimrecRel fun x y : ℕ ↦ nRat x * dRat y < nRat y * dRat x :=
    Primrec.nat_lt.comp
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.fst) (primrec_dRat.comp Primrec.snd))
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.snd) (primrec_dRat.comp Primrec.fst))
  have hyx : PrimrecRel fun x y : ℕ ↦ nRat y * dRat x < nRat x * dRat y :=
    Primrec.nat_lt.comp
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.snd) (primrec_dRat.comp Primrec.fst))
      (Primrec.nat_mul.comp (primrec_nRat.comp Primrec.fst) (primrec_dRat.comp Primrec.snd))
  have hnz : PrimrecPred fun p : ℕ × ℕ ↦ ¬ (nRat p.1 = 0 ∧ nRat p.2 = 0) :=
    ((Primrec.eq.comp (primrec_nRat.comp Primrec.fst) (Primrec.const 0)).and
      (Primrec.eq.comp (primrec_nRat.comp Primrec.snd) (Primrec.const 0))).not
  have hr := (hevx.and (hevy.and hxy)).or ((hodx.and (hody.and hyx)).or (hodx.and (hevy.and hnz)))
  refine ((primrecPred_isRat.comp Primrec.fst).and
    ((primrecPred_isRat.comp Primrec.snd).and hr)).of_eq ?_
  rintro ⟨x, y⟩; simp only [ratLt_iff, and_congr_right_iff]
  exact fun hx hy ↦ (ratVal_lt_iff_arith hx hy).symm

/-- `ratLe` is a binary primitive recursive relation. -/
theorem primrecRel_ratLe : PrimrecRel ratLe := by
  refine (primrecRel_ratEq.or primrecRel_ratLt).of_eq ?_
  rintro ⟨x, y⟩
  simp only [ratLe_iff, ratEq_iff, ratLt_iff, le_iff_eq_or_lt]
  tauto

/-- `ratEq` as a binary primitive recursive tuple relation. -/
theorem isPrimrecRel_ratEq : IsPrimrecRel (fun p : Fin 2 → ℕ ↦ ratEq (p 0) (p 1)) :=
  isPrimrecRel_of_primrecRel primrecRel_ratEq

/-- `ratLe` as a binary primitive recursive tuple relation. -/
theorem isPrimrecRel_ratLe : IsPrimrecRel (fun p : Fin 2 → ℕ ↦ ratLe (p 0) (p 1)) :=
  isPrimrecRel_of_primrecRel primrecRel_ratLe

/-- `ratLt` as a binary primitive recursive tuple relation. -/
theorem isPrimrecRel_ratLt : IsPrimrecRel (fun p : Fin 2 → ℕ ↦ ratLt (p 0) (p 1)) :=
  isPrimrecRel_of_primrecRel primrecRel_ratLt

/-- Boolean decision procedure for `ratLe`. -/
noncomputable def ratLeBool (x y : ℕ) : Bool :=
  @decide (ratLe x y) (primrecRel_ratLe.choose (x, y))

/-- `ratLeBool` is binary primitive recursive. -/
theorem primrec₂_ratLeBool : Primrec₂ ratLeBool := Primrec.to₂ primrecRel_ratLe.choose_spec

/-- `ratLeBool x y = true` is equivalent to `ratLe x y`. -/
@[simp, grind =]
theorem ratLeBool_eq_true_iff (x y : ℕ) : ratLeBool x y = true ↔ ratLe x y :=
  @decide_eq_true_iff (ratLe x y) (primrecRel_ratLe.choose (x, y))

/-- Primitive recursive rational maximum `max_ℚ(x, y)` on rational codes (Lemma 11). -/
noncomputable def ratMax (x y : ℕ) : ℕ := bif ratLeBool y x then x else y

/-- Definitional unfolding of `ratMax`. -/
theorem ratMax_def (x y : ℕ) : ratMax x y = bif ratLeBool y x then x else y := rfl

/-- `ratMax` is binary primitive recursive. -/
theorem primrec₂_ratMax : Primrec₂ ratMax :=
  (Primrec.cond (primrec₂_ratLeBool.comp Primrec.snd Primrec.fst) Primrec.fst Primrec.snd).to₂

/-- `ratMax` as a binary primitive recursive tuple function. -/
theorem isPrimrecTuple_ratMax :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (ratMax (p 0) (p 1)) :=
  isPrimrecTuple_of_primrec₂ primrec₂_ratMax

/-- `ratMax` preserves `isRat`. -/
theorem isRat_ratMax {x y : ℕ} (hx : isRat x) (hy : isRat y) : isRat (ratMax x y) := by
  dsimp only [ratMax]; cases ratLeBool y x <;> assumption

/-- `ratMax` decodes to `max (ratVal x) (ratVal y)` on valid rational codes. -/
theorem ratVal_ratMax {x y : ℕ} (hx : isRat x) (hy : isRat y) :
    ratVal (ratMax x y) = Max.max (ratVal x) (ratVal y) := by
  dsimp only [ratMax]
  cases h : ratLeBool y x
  · have hnot : ¬ ratLe y x := fun hle ↦ by simpa [h] using (ratLeBool_eq_true_iff y x).2 hle
    have hlt : ratVal x < ratVal y := lt_of_not_ge fun hle ↦ hnot ⟨hy, hx, hle⟩
    rw [Bool.cond_false, max_eq_right hlt.le]
  · have hle : ratLe y x := (ratLeBool_eq_true_iff y x).1 h
    rw [Bool.cond_true, max_eq_left hle.2.2]

/-! ### Computable real numbers (Definition 12) and Cauchy real equivalence -/

/-- A real number `α : ℝ` is computable (`α ∈ ℝ_c`, Definition 12) when there exist recursive
functions `s, N, D : ℕ → ℕ` with `D n ≠ 0` and
`|α - (-1)^{s(n)} · (N(n) / D(n))| < 1 / 2^n` for all `n : ℕ`. -/
def IsComputableReal (α : ℝ) : Prop :=
  ∃ s N D : ℕ → ℕ, Computable s ∧ Computable N ∧ Computable D ∧
    (∀ n, D n ≠ 0) ∧
    ∀ n, |α - ((-1 : ℝ) ^ (s n)) * ((N n : ℝ) / (D n : ℝ))| < (1 : ℝ) / (2 ^ n)

/-- Definitional unfolding of `IsComputableReal`. -/
theorem isComputableReal_def (α : ℝ) :
    IsComputableReal α =
      (∃ s N D : ℕ → ℕ, Computable s ∧ Computable N ∧ Computable D ∧
        (∀ n, D n ≠ 0) ∧
        ∀ n, |α - ((-1 : ℝ) ^ (s n)) * ((N n : ℝ) / (D n : ℝ))| < (1 : ℝ) / (2 ^ n)) := rfl

/-- Characterization of `IsComputableReal`. -/
@[simp, grind =]
theorem isComputableReal_iff (α : ℝ) :
    IsComputableReal α ↔
      ∃ s N D : ℕ → ℕ, Computable s ∧ Computable N ∧ Computable D ∧
        (∀ n, D n ≠ 0) ∧
        ∀ n, |α - ((-1 : ℝ) ^ (s n)) * ((N n : ℝ) / (D n : ℝ))| < (1 : ℝ) / (2 ^ n) :=
  Iff.rfl

/-- Equivalence of `IsComputableReal α` with the `IsMuRecTuple` formulation from Definition 12. -/
theorem isComputableReal_iff_muRec (α : ℝ) :
    IsComputableReal α ↔
      ∃ s N D : ℕ → ℕ,
        IsMuRecTuple (fun x : Fin 1 → ℕ ↦ Part.some (s (x 0))) ∧
        IsMuRecTuple (fun x : Fin 1 → ℕ ↦ Part.some (N (x 0))) ∧
        IsMuRecTuple (fun x : Fin 1 → ℕ ↦ Part.some (D (x 0))) ∧
        (∀ n, D n ≠ 0) ∧
        ∀ n, |α - ((-1 : ℝ) ^ (s n)) * ((N n : ℝ) / (D n : ℝ))| < (1 : ℝ) / (2 ^ n) := by
  have hcomp : ∀ g : ℕ → ℕ,
      Computable g ↔ IsMuRecTuple (fun x : Fin 1 → ℕ ↦ (Part.some (g (x 0)) : Part ℕ)) := by
    intro g
    let gPart : PartFn 1 := fun x ↦ Part.some (g (x 0))
    change Computable g ↔ IsMuRecTuple gPart
    rw [isMuRecTuple_iff_partrec]
    constructor
    · intro hg; exact (hg.comp (Computable.fin_app.comp .id (.const 0))).partrec
    · intro hg
      have hg' : Computable fun x : Fin 1 → ℕ ↦ g (x 0) := hg
      exact (hg'.comp (Primrec.fin_curry.2 ((Primrec.fin_curry₁.2
        fun _ : Fin 1 ↦ Primrec.id).swap)).to_comp).of_eq fun _ ↦ rfl
  constructor
  · rintro ⟨s, N, D, hs, hN, hD, hnz, hbnd⟩
    exact ⟨s, N, D, (hcomp s).1 hs, (hcomp N).1 hN, (hcomp D).1 hD, hnz, hbnd⟩
  · rintro ⟨s, N, D, hs, hN, hD, hnz, hbnd⟩
    exact ⟨s, N, D, (hcomp s).2 hs, (hcomp N).2 hN, (hcomp D).2 hD, hnz, hbnd⟩

/-- A real number `α` is computable if and only if there exists a recursive sequence `f : ℕ → ℕ`
of valid rational codes approximating `α` within `1 / 2^n` at step `n`. -/
theorem isComputableReal_iff_exists_ratApprox (α : ℝ) :
    IsComputableReal α ↔
      ∃ f : ℕ → ℕ, Computable f ∧ (∀ n, isRat (f n)) ∧
        ∀ n, |α - (ratVal (f n) : ℝ)| < (1 : ℝ) / (2 ^ n) := by
  constructor
  · rintro ⟨s, N, D, hs, hN, hD, hnz, hbnd⟩
    refine ⟨fun n ↦ encodeRatCode (s n) (N n) (D n),
      computable_encodeRatCode_comp hs hN hD,
      fun n ↦ isRat_encodeRatCode (hnz n), fun n ↦ ?_⟩
    have hcast : (ratVal (encodeRatCode (s n) (N n) (D n)) : ℝ) =
        ((-1 : ℝ) ^ (s n)) * ((N n : ℝ) / (D n : ℝ)) := by
      rw [ratVal_encodeRatCode]; push_cast; rfl
    rw [hcast]; exact hbnd n
  · rintro ⟨f, hf, hrat, hbnd⟩
    refine ⟨fun n ↦ sRat (f n), fun n ↦ nRat (f n), fun n ↦ dRat (f n),
      primrec_sRat.to_comp.comp hf, primrec_nRat.to_comp.comp hf, primrec_dRat.to_comp.comp hf,
      fun n ↦ (hrat n).2.2, fun n ↦ ?_⟩
    have hcast : ((-1 : ℝ) ^ sRat (f n)) * ((nRat (f n) : ℝ) / (dRat (f n) : ℝ)) =
        (ratVal (f n) : ℝ) := by
      rw [ratVal_def]; push_cast; rfl
    rw [hcast]; exact hbnd n

/-- Equivalence between `IsComputableReal α` (Definition 12) and
`Computability.cauchyRepReal.IsComputablePoint α` in `PaperLib`. -/
theorem isComputableReal_iff_isComputablePoint (α : ℝ) :
    IsComputableReal α ↔ Computability.cauchyRepReal.IsComputablePoint α := by
  constructor
  · intro hα
    obtain ⟨s, N, D, hs, hN, hD, hnz, hbnd⟩ := hα
    let signQ : ℕ → ℚ := fun n ↦ bif decide (s n % 2 = 0) then 1 else -1
    have hmod_prim : Primrec fun n : ℕ ↦ decide (n % 2 = 0) :=
      Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
    have hsign : Computable signQ :=
      Computable.cond (hmod_prim.to_comp.comp hs)
        (Computable.const (1 : ℚ)) (Computable.const (-1 : ℚ))
    let q : ℕ → ℚ := fun n ↦ signQ n * ((N n : ℚ) / (D n : ℚ))
    have hq : Computable q :=
      Computability.computable_rat_mul.comp hsign
        (Computability.computable_rat_div.comp
          (Computability.computable_rat_ofNat.comp hN)
          (Computability.computable_rat_ofNat.comp hD))
    let p : ℕ → ℕ := fun m ↦ @Encodable.encode ℚ Primcodable.toEncodable (q (m + 1))
    have hp : Computable p := Computable.encode.comp (hq.comp (Computable.succ.comp Computable.id))
    refine Weihrauch.Representation.isComputablePoint_iff.2
      ⟨p, hp, Computability.mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
    have hden : Denumerable.ofNat ℚ (p m) = q (m + 1) := Denumerable.ofNat_encode (q (m + 1))
    have hcast : (q (m + 1) : ℝ) =
        ((-1 : ℝ) ^ (s (m + 1))) * ((N (m + 1) : ℝ) / (D (m + 1) : ℝ)) := by
      dsimp only [q, signQ]
      have hpow : ((-1 : ℝ) ^ (s (m + 1))) = if s (m + 1) % 2 = 0 then 1 else -1 := by
        exact_mod_cast neg_one_pow_eq_ite_mod (s (m + 1))
      rw [hpow]
      by_cases h : s (m + 1) % 2 = 0
      · simp [h]
      · simp [h]
    rw [hden, hcast]
    refine (hbnd (m + 1)).le.trans_eq ?_
    rw [show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_eq_one_div]
  · intro hpt
    obtain ⟨p, hp, hmem⟩ := Weihrauch.Representation.isComputablePoint_iff.1 hpt
    let q : ℕ → ℚ := fun n ↦ Denumerable.ofNat ℚ (p (n + 1))
    have hq : Computable q :=
      (Computable.ofNat ℚ).comp (hp.comp (Computable.succ.comp Computable.id))
    obtain ⟨ltBool, hltBool, hlt_eq⟩ :=
      ComputablePred.computable_iff.1 Computability.computablePred_rat_lt
    have hneg_bool : Computable fun n : ℕ ↦ ltBool (q n, (0 : ℚ)) :=
      hltBool.comp (hq.pair (Computable.const (0 : ℚ)))
    let s : ℕ → ℕ := fun n ↦ bif ltBool (q n, (0 : ℚ)) then 1 else 0
    have hs : Computable s :=
      Computable.cond hneg_bool (Computable.const 1) (Computable.const 0)
    let N : ℕ → ℕ := fun n ↦ (q n).num.natAbs
    have hN : Computable N :=
      Computability.primrec_int_natAbs.to_comp.comp (Computability.computable_rat_num.comp hq)
    let D : ℕ → ℕ := fun n ↦ (q n).den
    have hD : Computable D := Computability.computable_rat_den.comp hq
    refine ⟨s, N, D, hs, hN, hD, fun n ↦ (q n).den_nz, fun n ↦ ?_⟩
    have hq_val : ((-1 : ℝ) ^ (s n)) * ((N n : ℝ) / (D n : ℝ)) = (q n : ℝ) := by
      have hcast : (q n : ℝ) = (ratVal (encodeRatCode (s n) (N n) (D n)) : ℝ) := by
        congr 1
        dsimp only [s, N, D]
        have hlt_iff : ltBool (q n, (0 : ℚ)) = true ↔ q n < 0 :=
          (iff_iff_eq.2 (congrFun hlt_eq (q n, (0 : ℚ)))).symm
        by_cases hneg : q n < 0
        · have hb : ltBool (q n, (0 : ℚ)) = true := hlt_iff.2 hneg
          have hnum : (q n).num < 0 := by
            rw [← not_le, Rat.num_nonneg]; exact not_le.2 hneg
          have habs := natAbs_cast_rat_of_neg hnum
          rw [hb]; simp only [Bool.cond_true, ratVal_encodeRatCode, pow_one, habs]
          have hdiv := Rat.num_div_den (q n)
          linarith [show (-1 : ℚ) * (-((q n).num : ℚ) / ((q n).den : ℚ)) =
            ((q n).num : ℚ) / ((q n).den : ℚ) by ring]
        · have hb : ltBool (q n, (0 : ℚ)) = false :=
            Bool.eq_false_iff.2 fun h ↦ hneg (hlt_iff.1 h)
          have hnum : 0 ≤ (q n).num := Rat.num_nonneg.2 (not_lt.1 hneg)
          have habs := natAbs_cast_rat_of_nonneg hnum
          rw [hb]; simp only [Bool.cond_false, ratVal_encodeRatCode, pow_zero, one_mul, habs,
            Rat.num_div_den]
      rw [hcast, ratVal_encodeRatCode]; push_cast; rfl
    rw [hq_val]
    have herr := Computability.abs_sub_ofNat_le_of_mem_cauchyRepReal hmem (n + 1)
    have herr' : |α - (q n : ℝ)| ≤ (1 : ℝ) / (2 ^ (n + 1)) := by
      refine herr.trans_eq ?_
      rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    have hlt : (1 : ℝ) / (2 ^ (n + 1)) < (1 : ℝ) / (2 ^ n) := by
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hp2 : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; linarith
      exact one_div_lt_one_div_of_lt hp1 hp2
    exact herr'.trans_lt hlt

/-- Equivalence between `IsComputableReal α` and membership in
`Computability.computableRealSubring`. -/
theorem isComputableReal_iff_mem_computableRealSubring (α : ℝ) :
    IsComputableReal α ↔ α ∈ Computability.computableRealSubring :=
  (isComputableReal_iff_isComputablePoint α).trans
    Computability.mem_computableRealSubring_iff.symm

/-- Every rational number is a computable real number. -/
theorem isComputableReal_ratCast (q : ℚ) : IsComputableReal (q : ℝ) :=
  (isComputableReal_iff_isComputablePoint (q : ℝ)).2
    (Computability.isComputablePoint_cauchyRepReal_rat q)

/-- `0 : ℝ` is a computable real number. -/
theorem isComputableReal_zero : IsComputableReal 0 := by
  simpa using isComputableReal_ratCast 0

/-- `1 : ℝ` is a computable real number. -/
theorem isComputableReal_one : IsComputableReal 1 := by
  simpa using isComputableReal_ratCast 1

/-- Negation preserves computable real numbers. -/
theorem IsComputableReal.neg {α : ℝ} (hα : IsComputableReal α) : IsComputableReal (-α) :=
  (isComputableReal_iff_mem_computableRealSubring _).2
    (Computability.computableRealSubring.neg_mem
      ((isComputableReal_iff_mem_computableRealSubring α).1 hα))

/-- Addition preserves computable real numbers. -/
theorem IsComputableReal.add {α β : ℝ} (hα : IsComputableReal α) (hβ : IsComputableReal β) :
    IsComputableReal (α + β) :=
  (isComputableReal_iff_mem_computableRealSubring _).2
    (Computability.computableRealSubring.add_mem
      ((isComputableReal_iff_mem_computableRealSubring α).1 hα)
      ((isComputableReal_iff_mem_computableRealSubring β).1 hβ))

/-- Subtraction preserves computable real numbers. -/
theorem IsComputableReal.sub {α β : ℝ} (hα : IsComputableReal α) (hβ : IsComputableReal β) :
    IsComputableReal (α - β) :=
  (isComputableReal_iff_mem_computableRealSubring _).2
    (Computability.computableRealSubring.sub_mem
      ((isComputableReal_iff_mem_computableRealSubring α).1 hα)
      ((isComputableReal_iff_mem_computableRealSubring β).1 hβ))

/-- Multiplication preserves computable real numbers. -/
theorem IsComputableReal.mul {α β : ℝ} (hα : IsComputableReal α) (hβ : IsComputableReal β) :
    IsComputableReal (α * β) :=
  (isComputableReal_iff_mem_computableRealSubring _).2
    (Computability.computableRealSubring.mul_mem
      ((isComputableReal_iff_mem_computableRealSubring α).1 hα)
      ((isComputableReal_iff_mem_computableRealSubring β).1 hβ))

/-- Maximum preserves computable real numbers. -/
theorem IsComputableReal.max {α β : ℝ} (hα : IsComputableReal α) (hβ : IsComputableReal β) :
    IsComputableReal (Max.max α β) := by
  obtain ⟨f, hf, hrf, hbf⟩ := (isComputableReal_iff_exists_ratApprox α).1 hα
  obtain ⟨g, hg, hrg, hbg⟩ := (isComputableReal_iff_exists_ratApprox β).1 hβ
  refine (isComputableReal_iff_exists_ratApprox (Max.max α β)).2
    ⟨fun n ↦ ratMax (f n) (g n), primrec₂_ratMax.to_comp.comp hf hg,
      fun n ↦ isRat_ratMax (hrf n) (hrg n), fun n ↦ ?_⟩
  rw [ratVal_ratMax (hrf n) (hrg n), Rat.cast_max]
  exact (abs_max_sub_max_le_max α β _ _).trans_lt (max_lt (hbf n) (hbg n))

end Papers.arxiv_2511_01414
