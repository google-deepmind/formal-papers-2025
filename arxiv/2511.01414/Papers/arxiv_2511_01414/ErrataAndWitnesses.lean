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

public import Papers.arxiv_2511_01414.BlockCodeEncoding
public import Papers.arxiv_2511_01414.RationalsAndComputables

/-!
# Intended-Domain Non-Vacuity Witnesses and Formal Source Discrepancy Counterexamples

This module provides:

1. **Joint intended-domain non-vacuity witnesses on `BSC(1/4)`**:
   - `bscQuarter : InformationTheory.DiscreteChannel (Fin 2) (Fin 2)` constructed from
     `InformationTheory.binarySymmetricChannel (1 / 4 : ℝ)` via `fin2BoolEquiv : Fin 2 ≃ Bool`,
     together with `isComputableChannel_bscQuarter`, `infoCapacity_bscQuarter_eq`,
     `infoCapacity_bscQuarter_pos`, and `infoCapacity_bscQuarter_lt_one`.
   - Concrete deterministic binary repetition block codes `repCode2` (`n = 2, m = 2`) and
     majority-vote `repCode3` (`n = 3, m = 2`), together with `isCodeC_repCode2` and
     `isCodeC_repCode3`.

2. **Compiling counterexamples on genuine carriers for source discrepancies in
`arXiv:2511.01414v2`**:
   - **Erratum 1 (`main.tex` lines 1522–1527, Eq. (200), `\FindCode`)**:
     `erratum1_index_zero_not_isCodeC` proves that returning the raw `0`-based index
     `AchievesError(C(...), c_H, BLB(c_ε))` instead of `classicalPrimeEncoding.proj (C(...)) (...)`
     yields `0` whenever the first candidate code (`index 0`, e.g. `codeC repCode2`) succeeds,
     and `0` satisfies `¬ classicalPrimeEncoding.seq 0` and `∀ M N m n, ¬ isCodeC 0 M N m n`,
     whereas projecting `classicalPrimeEncoding.proj` at index `0` recovers `codeC repCode2`
     satisfying `isCodeC _ 2 2 2 2`.
   - **Erratum 2 (`main.tex` lines 1514–1518, Eq. (199), `\MinLength`)**:
     `erratum2_codes_zero_diverges` proves that 0-based unbounded minimization `μ i : (...)`
     evaluates `Codes(M, N, m, 0)` at `i = 0`, where `M ^ (m * 0) * m ^ (N ^ 0) = m ≥ 1` yet
     `∀ c, ¬ isCodeC c M N m 0`, so `codes M N m 0 = Part.none` (`¬ (codes M N m 0).Dom`) for every
     `M, N` and `m > 0` (including `M = 2, N = 2, m = 1` as in `BSC(1/4)` at `i = 0`), causing
     0-based `partMinZero` minimization over any predicate invoking `codes M N (msg 0) 0` to diverge
     on every input.
   - **Erratum 3 (`main.tex` lines 1639–1640, Eq. (226)–(227), `\RatInterpolation`)**:
     `erratum3_ratInterpolation_counterexample` constructs primitive recursive dyadic rational
     approximation streams `fAlphaBuggy` and `fBetaBuggy` for `α = 0` and `β = 1 / 100`
     satisfying `|(0 : ℝ) - ratVal (fAlphaBuggy n)| < 1 / 2 ^ n` and
     `|(1 / 100 : ℝ) - ratVal (fBetaBuggy n)| < 1 / 2 ^ n` for all `n : ℕ`, and proves that the
     Eq. (226)–(227) test `ratLt (ratDyadicCode 0 (n - 1)) (ratSub (fAlphaBuggy n) (fBetaBuggy n))`
     triggers at `n = 0` (`1 < 5 / 4`) and returns `g0` with `(ratVal g0 : ℝ) = 1 / 8 > β`,
     violating `α < ratVal g0 < β`; `erratum3_ratInterpolation_repaired` proves the sharp repaired
     guarantee for `n ≥ 1` with `ratSub (fBeta n) (fAlpha n)`.

## Main declarations

- `fin2BoolEquiv`, `bscQuarter`, `toReal_bscQuarter_apply`, `isComputableChannel_bscQuarter`,
  `infoCapacity_bscQuarter_eq`, `infoCapacity_bscQuarter_pos`, `infoCapacity_bscQuarter_lt_one`,
  `repCode2`, `isCodeC_repCode2`, `repCode3`, `isCodeC_repCode3`: `BSC(1/4)` and repetition code
  intended-domain witnesses.
- `not_seq_zero`, `not_isCodeC_zero`, `erratum1_index_zero_not_isCodeC`: Erratum 1 counterexample.
- `not_isCodeE_zero_len`, `not_isCodeC_zero_len`, `codes_zero_len_eq_none`,
  `erratum2_codes_zero_diverges`: Erratum 2 counterexample.
- `fAlphaBuggy`, `fBetaBuggy`, `erratum3_ratInterpolation_counterexample`,
  `erratum3_ratInterpolation_repaired`: Erratum 3 counterexample and sharp repair.

## Source correspondence

- `main.tex`:
  - Section V.F, Eq. (199) (`\MinLength`, lines 1514–1518) and Eq. (200) (`\FindCode`,
    lines 1522–1527).
  - Section V.G / Appendix A, Eq. (226)–(227) (`\RatInterpolation`, lines 1639–1640).

## Formalization Notes

Formalizes the Lean counterexamples and sharp repairs for Items 1–3 of
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2511_01414

/-! ### Joint intended-domain non-vacuity witnesses on `BSC(1/4)` -/

/-- Canonical bijection `Fin 2 ≃ Bool` mapping `0 ↦ false` and `1 ↦ true`. -/
def fin2BoolEquiv : Fin 2 ≃ Bool where
  toFun i := decide (i.1 = 1)
  invFun b := bif b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- The binary symmetric channel `BSC(1/4)` with crossover probability `1 / 4` over input and
output alphabets `Fin 2`, transported from `InformationTheory.binarySymmetricChannel` along
`fin2BoolEquiv`. -/
noncomputable def bscQuarter : InformationTheory.DiscreteChannel (Fin 2) (Fin 2) :=
  fun i ↦
    (InformationTheory.binarySymmetricChannel (1 / 4 : ℝ) (by norm_num) (by norm_num)
      (fin2BoolEquiv i)).map fin2BoolEquiv.symm

/-- Pointwise transition probability of `bscQuarter`. -/
theorem bscQuarter_apply (i j : Fin 2) :
    bscQuarter i j =
      InformationTheory.binarySymmetricChannel (1 / 4 : ℝ) (by norm_num) (by norm_num)
        (fin2BoolEquiv i) (fin2BoolEquiv j) := by
  dsimp only [bscQuarter]
  rw [PMF.map_apply, tsum_eq_single (fin2BoolEquiv j)]
  · simp
  · intro b hb
    have hne : j ≠ fin2BoolEquiv.symm b :=
      fun h ↦ hb (fin2BoolEquiv.eq_symm_apply.1 h).symm
    simp [hne]

/-- Pointwise real-valued transition probability `(bscQuarter i j).toReal`. -/
theorem toReal_bscQuarter_apply (i j : Fin 2) :
    (bscQuarter i j).toReal = if j = i then (3 / 4 : ℝ) else (1 / 4 : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp [bscQuarter_apply, fin2BoolEquiv] <;> norm_num

/-- Every transition probability of `bscQuarter` is a computable real number (`3/4` on the
diagonal and `1/4` off the diagonal). -/
theorem isComputableChannel_bscQuarter :
    ∀ i j, IsComputableReal (bscQuarter i j).toReal := by
  intro i j
  rw [toReal_bscQuarter_apply]
  split_ifs
  · simpa using isComputableReal_ratCast (3 / 4)
  · simpa using isComputableReal_ratCast (1 / 4)

private lemma channelMutualInfo_bscQuarter_eq_map (p : PMF (Fin 2)) :
    InformationTheory.channelMutualInfo p bscQuarter =
      InformationTheory.channelMutualInfo (p.map fin2BoolEquiv)
        (InformationTheory.binarySymmetricChannel (1 / 4 : ℝ) (by norm_num) (by norm_num)) := by
  let Wb := InformationTheory.binarySymmetricChannel (1 / 4 : ℝ) (by norm_num) (by norm_num)
  let q := p.map fin2BoolEquiv
  have hf0 : fin2BoolEquiv 0 = false := rfl
  have hf1 : fin2BoolEquiv 1 = true := rfl
  have hq_apply : ∀ i : Fin 2, q (fin2BoolEquiv i) = p i := by
    intro i
    dsimp only [q]
    rw [PMF.map_apply, tsum_eq_single i]
    · simp
    · intro i' hi'; simp [fin2BoolEquiv.injective.ne hi'.symm]
  have h0 : q false = p 0 := by simpa [hf0] using hq_apply 0
  have h1 : q true = p 1 := by simpa [hf1] using hq_apply 1
  have hout_eq : ∀ j : Fin 2,
      (InformationTheory.channelOutputPMF p bscQuarter j).toReal =
        (InformationTheory.channelOutputPMF q Wb (fin2BoolEquiv j)).toReal := by
    intro j
    rw [InformationTheory.toReal_channelOutputPMF_apply,
      InformationTheory.toReal_channelOutputPMF_apply, Fin.sum_univ_two, Fintype.sum_bool]
    rw [h0, h1, bscQuarter_apply 0 j, bscQuarter_apply 1 j]
    change (p 0).toReal * (Wb (fin2BoolEquiv 0) (fin2BoolEquiv j)).toReal +
        (p 1).toReal * (Wb (fin2BoolEquiv 1) (fin2BoolEquiv j)).toReal =
      (p 1).toReal * (Wb true (fin2BoolEquiv j)).toReal +
        (p 0).toReal * (Wb false (fin2BoolEquiv j)).toReal
    rw [hf0, hf1]
    ring
  have hent_out : InformationTheory.pmfShannonEntropyReal
      (InformationTheory.channelOutputPMF p bscQuarter) =
      InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF q Wb) := by
    rw [InformationTheory.pmfShannonEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def,
      Fin.sum_univ_two, Fintype.sum_bool, hout_eq 0, hout_eq 1, hf0, hf1]
    ring
  have hent_row : ∀ i : Fin 2,
      InformationTheory.pmfShannonEntropyReal (bscQuarter i) =
        InformationTheory.pmfShannonEntropyReal (Wb (fin2BoolEquiv i)) := by
    intro i
    rw [InformationTheory.pmfShannonEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def,
      Fin.sum_univ_two, Fintype.sum_bool, bscQuarter_apply i 0, bscQuarter_apply i 1]
    change Real.negMulLog (Wb (fin2BoolEquiv i) (fin2BoolEquiv 0)).toReal +
        Real.negMulLog (Wb (fin2BoolEquiv i) (fin2BoolEquiv 1)).toReal =
      Real.negMulLog (Wb (fin2BoolEquiv i) true).toReal +
        Real.negMulLog (Wb (fin2BoolEquiv i) false).toReal
    rw [hf0, hf1]
    ring
  rw [InformationTheory.channelMutualInfo_def, InformationTheory.channelMutualInfo_def]
  change (InformationTheory.pmfShannonEntropyReal
      (InformationTheory.channelOutputPMF p bscQuarter) -
    ∑ x : Fin 2, (p x).toReal * InformationTheory.pmfShannonEntropyReal (bscQuarter x)) /
    Real.log 2 =
    (InformationTheory.pmfShannonEntropyReal (InformationTheory.channelOutputPMF q Wb) -
      ∑ x : Bool, (q x).toReal * InformationTheory.pmfShannonEntropyReal (Wb x)) / Real.log 2
  rw [hent_out, Fin.sum_univ_two, Fintype.sum_bool, h1, h0, hent_row 0, hent_row 1, hf0, hf1]
  ring

/-- Exact single-letter Shannon capacity `C(BSC(1/4)) = 1 - H_2(1/4)` of `bscQuarter`. -/
theorem infoCapacity_bscQuarter_eq :
    InformationTheory.infoCapacity bscQuarter = 1 - Real.qaryEntropyBase 2 (1 / 4) := by
  have h0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  refine le_antisymm ?_ ?_
  · rw [InformationTheory.infoCapacity_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [channelMutualInfo_bscQuarter_eq_map p]
    exact InformationTheory.channelMutualInfo_binarySymmetricChannel_le (1 / 4) h0 h1 _
  · have hunif : (PMF.uniformFintype (Fin 2)).map fin2BoolEquiv = PMF.uniformFintype Bool := by
      ext b
      rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
      cases b <;> simp [fin2BoolEquiv]
    have hmut := channelMutualInfo_bscQuarter_eq_map (PMF.uniformFintype (Fin 2))
    rw [hunif, InformationTheory.channelMutualInfo_uniformFintype_binarySymmetricChannel] at hmut
    rw [← hmut]
    exact InformationTheory.channelMutualInfo_le_infoCapacity (PMF.uniformFintype (Fin 2))
      bscQuarter

/-- `bscQuarter` has strictly positive Shannon channel capacity `0 < infoCapacity bscQuarter`. -/
theorem infoCapacity_bscQuarter_pos : 0 < InformationTheory.infoCapacity bscQuarter := by
  rw [infoCapacity_bscQuarter_eq]
  have hent_lt : Real.qaryEntropyBase 2 (1 / 4) < 1 :=
    Real.qaryEntropyBase_lt_one (by decide) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `bscQuarter` has Shannon channel capacity strictly below `1`. -/
theorem infoCapacity_bscQuarter_lt_one : InformationTheory.infoCapacity bscQuarter < 1 := by
  rw [infoCapacity_bscQuarter_eq]
  have hent_pos : 0 < Real.qaryEntropyBase 2 (1 / 4) :=
    Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num)
  linarith

/-- Length-`2` repetition block code `(n = 2, m = 2)` over `Fin 2`. -/
def repCode2 : InformationTheory.ChannelBlockCode (Fin 2) (Fin 2) 2 2 where
  encoder m _ := m
  decoder y := y 0

/-- `codeC repCode2` is a valid `(2, 2, 2, 2)` block code encoding. -/
theorem isCodeC_repCode2 : isCodeC (codeC repCode2) 2 2 2 2 :=
  isCodeC_codeC (by decide) (by decide) (by decide) (by decide) repCode2

/-- Length-`3` majority-vote repetition block code `(n = 3, m = 2)` over `Fin 2`. -/
def repCode3 : InformationTheory.ChannelBlockCode (Fin 2) (Fin 2) 3 2 where
  encoder m _ := m
  decoder y := if 2 ≤ (y 0).1 + (y 1).1 + (y 2).1 then 1 else 0

/-- `codeC repCode3` is a valid `(2, 2, 2, 3)` block code encoding. -/
theorem isCodeC_repCode3 : isCodeC (codeC repCode3) 2 2 2 3 :=
  isCodeC_codeC (by decide) (by decide) (by decide) (by decide) repCode3

/-- `repCode3` decodes both noiseless codewords without error. -/
theorem repCode3_decoder_noiseless (m : Fin 2) :
    repCode3.decoder (repCode3.encoder m) = m := by
  fin_cases m <;> decide

/-! ### Erratum 1 Counterexample (`main.tex` lines 1522–1527, Eq. (200), `\FindCode`) -/

/-- `0` is not a valid sequence encoding under `classicalPrimeEncoding` (every encoded list
is a product of positive prime powers and hence strictly positive). -/
theorem not_seq_zero : ¬ classicalPrimeEncoding.seq 0 := by
  rw [classicalPrimeEncoding.seq_iff]
  rintro ⟨l, hl⟩
  have hpos : 0 < classicalPrimeEncoding.encodeSeq l := by
    rw [classicalPrimeEncoding_encodeSeq]
    exact Finset.prod_pos fun i _ ↦ pow_pos (Nat.Prime.pos (Nat.prime_nth_prime i)) _
  omega

/-- `0` never satisfies `isCodeC 0 M N m n` for any parameters `M, N, m, n`. -/
theorem not_isCodeC_zero (M N m n : ℕ) : ¬ isCodeC 0 M N m n := by
  rw [isCodeC_iff]
  exact fun h ↦ not_seq_zero h.1

/-- **Erratum 1 counterexample (`main.tex` lines 1522–1527, Eq. (200))**: when the first entry
(`0`-based index `0`) of a candidate code list `cList` succeeds, returning the raw index `0`
yields a non-code (`∀ M N m n, ¬ isCodeC 0 M N m n`), whereas projecting
`classicalPrimeEncoding.proj` at index `0` recovers `codeC repCode2` satisfying
`isCodeC _ 2 2 2 2`. -/
theorem erratum1_index_zero_not_isCodeC (rest : List ℕ) :
    let cList := classicalPrimeEncoding.encodeSeq (codeC repCode2 :: rest)
    0 < classicalPrimeEncoding.lh cList ∧
      (∀ M N m n, ¬ isCodeC 0 M N m n) ∧
      classicalPrimeEncoding.proj cList 0 = codeC repCode2 ∧
      isCodeC (classicalPrimeEncoding.proj cList 0) 2 2 2 2 := by
  dsimp only
  have hlh :
      classicalPrimeEncoding.lh (classicalPrimeEncoding.encodeSeq (codeC repCode2 :: rest)) =
        (codeC repCode2 :: rest).length :=
    classicalPrimeEncoding.lh_encodeSeq (codeC repCode2 :: rest)
  have hproj :
      classicalPrimeEncoding.proj (classicalPrimeEncoding.encodeSeq (codeC repCode2 :: rest)) 0 =
        codeC repCode2 := by
    simpa using classicalPrimeEncoding.proj_encodeSeq (codeC repCode2 :: rest) ⟨0, by simp⟩
  refine ⟨by rw [hlh]; simp, not_isCodeC_zero, hproj, ?_⟩
  rw [hproj]
  exact isCodeC_repCode2

/-! ### Erratum 2 Counterexample (`main.tex` lines 1514–1518, Eq. (199), `\MinLength`) -/

/-- No natural number encodes a valid `(M, N, m, 0)` encoder at block length `n = 0`. -/
theorem not_isCodeE_zero_len (c M N m : ℕ) : ¬ isCodeE c M N m 0 := by
  rw [isCodeE_iff]
  omega

/-- No natural number encodes a valid `(M, N, m, 0)` block code at block length `n = 0`. -/
theorem not_isCodeC_zero_len (c M N m : ℕ) : ¬ isCodeC c M N m 0 := by
  rw [isCodeC_iff]
  exact fun h ↦ not_isCodeE_zero_len _ _ _ _ h.2.2.1

/-- At block length `n = 0`, `parCodes 1 M N m 0` diverges (`= Part.none`). -/
theorem parCodes_one_zero_len (M N m : ℕ) : parCodes 1 M N m 0 = Part.none := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, parCodes_succ, parCodes_zero, Part.bind_some]
  refine Part.eq_none_iff.2 fun z hz ↦ ?_
  rw [Part.mem_map_iff] at hz
  rcases hz with ⟨u, hu, _⟩
  rw [partMinRelZero_def, mem_partMinRel_iff] at hu
  exact not_isCodeC_zero_len u M N m hu.2.1.1

/-- At block length `n = 0`, `parCodes (k + 1) M N m 0` diverges (`= Part.none`) for all `k`. -/
theorem parCodes_succ_zero_len (k M N m : ℕ) : parCodes (k + 1) M N m 0 = Part.none := by
  induction k with
  | zero => exact parCodes_one_zero_len M N m
  | succ k ih => rw [parCodes_succ, ih, Part.bind_none]

/-- At block length `n = 0`, `codes M N m 0` diverges (`= Part.none`) for every `M, N` and `m > 0`
(in particular for `M = 2, N = 2, m = 1` as in `BSC(1/4)` at `i = 0`). -/
theorem codes_zero_len_eq_none {M N m : ℕ} (hm : 0 < m) : codes M N m 0 = Part.none := by
  rw [codes_def, mul_zero, pow_zero, pow_zero, pow_one, one_mul]
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [hk]
  exact parCodes_succ_zero_len k M N (k + 1)

/-- **Erratum 2 counterexample (`main.tex` lines 1514–1518, Eq. (199))**: for all `M, N, m > 0`
(including `M = 2, N = 2, m = 1` for `BSC(1/4)` at `i = 0`), `M ^ (m * 0) * m ^ (N ^ 0) = m ≥ 1`
and `¬ (codes M N m 0).Dom`; consequently, 0-based unbounded minimization `partMinZero g y` over any
partial predicate `g` whose `i = 0` evaluation invokes `codes M N (msg 0) 0` diverges
(`= Part.none`) for every input `y`. -/
theorem erratum2_codes_zero_diverges {M N m : ℕ} (_hM : 0 < M) (_hN : 0 < N) (hm : 0 < m) :
    M ^ (m * 0) * m ^ (N ^ 0) = m ∧
      (∀ c, ¬ isCodeC c M N m 0) ∧
      ¬ (codes M N m 0).Dom ∧
      ∀ {k : ℕ} (g : PartFn (k + 1)),
        (∀ y : Fin k → ℕ, ¬ (g (Fin.cons 0 y)).Dom) →
        ∀ y : Fin k → ℕ, partMinZero g y = Part.none := by
  refine ⟨by simp, fun c ↦ not_isCodeC_zero_len c M N m, ?_, fun g hg y ↦ ?_⟩
  · rw [codes_zero_len_eq_none hm]
    exact Part.not_none_dom
  · refine Part.eq_none_iff.2 fun i hi ↦ ?_
    rw [mem_partMinZero_iff] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact hg y (Part.dom_iff_mem.2 ⟨0, hi.1⟩)
    · obtain ⟨v, _, hv⟩ := hi.2 0 hipos
      exact hg y (Part.dom_iff_mem.2 ⟨v, hv⟩)

/-! ### Erratum 3 Counterexample (`main.tex` lines 1639–1640, Eq. (226)–(227), `\RatInterpolation`)
-/

/-- Primitive recursive rational approximation stream `f_α` for `α = 0` whose `n = 0` term is
`3 / 4` (`|0 - 3/4| = 3/4 < 1 = 1 / 2^0`) and whose `n ≥ 1` terms equal `0`. -/
noncomputable def fAlphaBuggy (n : ℕ) : ℕ :=
  if n = 0 then encodeRatCode 0 3 4 else encodeRatCode 0 0 1

/-- Primitive recursive rational approximation stream `f_β` for `β = 1 / 100` whose `n = 0` term
is `-1 / 2` (`|1/100 - (-1/2)| = 51/100 < 1 = 1 / 2^0`) and whose `n ≥ 1` terms equal `1 / 100`. -/
noncomputable def fBetaBuggy (n : ℕ) : ℕ :=
  if n = 0 then encodeRatCode 1 1 2 else encodeRatCode 0 1 100

/-- `fAlphaBuggy` is primitive recursive. -/
theorem primrec_fAlphaBuggy : Primrec fAlphaBuggy :=
  Primrec.ite (Primrec.eq.comp Primrec.id (.const 0))
    (.const (encodeRatCode 0 3 4)) (.const (encodeRatCode 0 0 1))

/-- `fBetaBuggy` is primitive recursive. -/
theorem primrec_fBetaBuggy : Primrec fBetaBuggy :=
  Primrec.ite (Primrec.eq.comp Primrec.id (.const 0))
    (.const (encodeRatCode 1 1 2)) (.const (encodeRatCode 0 1 100))

/-- `fAlphaBuggy` is a valid dyadic rational approximation sequence for `α = 0 : ℝ`. -/
theorem fAlphaBuggy_spec (n : ℕ) :
    isRat (fAlphaBuggy n) ∧ |(0 : ℝ) - (ratVal (fAlphaBuggy n) : ℝ)| < (1 : ℝ) / ((2 : ℝ) ^ n) := by
  dsimp only [fAlphaBuggy]
  split_ifs with hn
  · subst hn
    refine ⟨isRat_encodeRatCode (by decide), ?_⟩
    rw [ratVal_encodeRatCode]
    norm_num
  · refine ⟨isRat_encodeRatCode (by decide), ?_⟩
    rw [ratVal_encodeRatCode]
    simp only [pow_zero, Nat.cast_zero, zero_div, mul_zero, Rat.cast_zero, sub_self, abs_zero]
    positivity

/-- `fBetaBuggy` is a valid dyadic rational approximation sequence for `β = 1 / 100 : ℝ`. -/
theorem fBetaBuggy_spec (n : ℕ) :
    isRat (fBetaBuggy n) ∧
      |((1 / 100 : ℚ) : ℝ) - (ratVal (fBetaBuggy n) : ℝ)| < (1 : ℝ) / ((2 : ℝ) ^ n) := by
  dsimp only [fBetaBuggy]
  split_ifs with hn
  · subst hn
    refine ⟨isRat_encodeRatCode (by decide), ?_⟩
    rw [ratVal_encodeRatCode]
    norm_num
  · refine ⟨isRat_encodeRatCode (by decide), ?_⟩
    rw [ratVal_encodeRatCode]
    norm_num

/-- **Erratum 3 counterexample (`main.tex` lines 1639–1640, Eq. (226)–(227))**: for the valid
computable reals `α = 0` and `β = 1 / 100` approximated by `fAlphaBuggy` and `fBetaBuggy`, the
minimization condition `ratLt (ratDyadicCode 0 (n - 1)) (ratSub (fAlphaBuggy n) (fBetaBuggy n))`
holds at `n = 0` (`1 < 5 / 4`), so 0-based minimization selects `n = 0` and outputs
`g0 = ratDiv (ratAdd (fAlphaBuggy 0) (fBetaBuggy 0)) (encodeRatCode 0 2 1)` with
`(ratVal g0 : ℝ) = 1 / 8 > 1 / 100 = β`, violating `α < ratVal g0 < β`. -/
theorem erratum3_ratInterpolation_counterexample :
    let pred : (Fin 1 → ℕ) → Prop :=
      fun z ↦ ratLt (ratDyadicCode 0 (z 0 - 1)) (ratSub (fAlphaBuggy (z 0)) (fBetaBuggy (z 0)))
    let g0 := ratDiv (ratAdd (fAlphaBuggy 0) (fBetaBuggy 0)) (encodeRatCode 0 2 1)
    0 ∈ partMinRelZero pred Fin.elim0 ∧
      isRat g0 ∧
      (ratVal g0 : ℝ) = (1 / 8 : ℝ) ∧
      ¬ ((0 : ℝ) < (ratVal g0 : ℝ) ∧ (ratVal g0 : ℝ) < ((1 / 100 : ℚ) : ℝ)) := by
  dsimp only
  have ha0 : isRat (fAlphaBuggy 0) := (fAlphaBuggy_spec 0).1
  have hb0 : isRat (fBetaBuggy 0) := (fBetaBuggy_spec 0).1
  have hdy0 : isRat (ratDyadicCode 0 (0 - 1)) := isRat_ratDyadicCode 0 (0 - 1)
  have hval_a0 : ratVal (fAlphaBuggy 0) = 3 / 4 := by
    simp [fAlphaBuggy]
  have hval_b0 : ratVal (fBetaBuggy 0) = -1 / 2 := by
    simp [fBetaBuggy]; norm_num
  have hval_dy0 : ratVal (ratDyadicCode 0 (0 - 1)) = 1 := by
    rw [ratVal_ratDyadicCode]; norm_num
  have hlt0 : ratLt (ratDyadicCode 0 (0 - 1)) (ratSub (fAlphaBuggy 0) (fBetaBuggy 0)) := by
    rw [ratLt_iff]
    refine ⟨hdy0, isRat_ratSub ha0 hb0, ?_⟩
    rw [hval_dy0, ratVal_ratSub ha0 hb0, hval_a0, hval_b0]
    norm_num
  have hmin0 : 0 ∈ partMinRelZero
      (fun z : Fin 1 → ℕ ↦
        ratLt (ratDyadicCode 0 (z 0 - 1)) (ratSub (fAlphaBuggy (z 0)) (fBetaBuggy (z 0))))
      Fin.elim0 := by
    rw [partMinRelZero_def, mem_partMinRel_iff]
    exact ⟨le_rfl, hlt0, fun j _ hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  have htwo : isRat (encodeRatCode 0 2 1) := isRat_encodeRatCode (by decide)
  have htwo_val : ratVal (encodeRatCode 0 2 1) = 2 := by simp
  have htwo_nz : ratVal (encodeRatCode 0 2 1) ≠ 0 := by rw [htwo_val]; norm_num
  have hsum : isRat (ratAdd (fAlphaBuggy 0) (fBetaBuggy 0)) := isRat_ratAdd ha0 hb0
  have hg0_rat : isRat (ratDiv (ratAdd (fAlphaBuggy 0) (fBetaBuggy 0)) (encodeRatCode 0 2 1)) :=
    isRat_ratDiv hsum htwo_nz
  have hg0_val :
      (ratVal (ratDiv (ratAdd (fAlphaBuggy 0) (fBetaBuggy 0)) (encodeRatCode 0 2 1)) : ℝ) =
        (1 / 8 : ℝ) := by
    rw [ratVal_ratDiv_of_ne_zero hsum htwo htwo_nz, ratVal_ratAdd ha0 hb0,
      hval_a0, hval_b0, htwo_val]
    norm_num
  refine ⟨hmin0, hg0_rat, hg0_val, ?_⟩
  rw [hg0_val]
  norm_num

/-- **Repaired `\RatInterpolation` soundness (`main.tex` Eq. (225)–(227))**: when `n ≥ 1`,
`f_α(n)` and `f_β(n)` approximate `α` and `β` within `1 / 2^n`, and the corrected separation test
`ratLt (ratDyadicCode 0 (n - 1)) (ratSub (fBeta n) (fAlpha n))` holds, the rational midpoint
`g = ratDiv (ratAdd (fAlpha n) (fBeta n)) (encodeRatCode 0 2 1)` satisfies `isRat g` and
`α < (ratVal g : ℝ) < β`. -/
theorem erratum3_ratInterpolation_repaired {α β : ℝ} {fAlpha fBeta : ℕ → ℕ} {n : ℕ}
    (hn : 1 ≤ n)
    (hα_rat : isRat (fAlpha n))
    (hβ_rat : isRat (fBeta n))
    (hα_err : |α - (ratVal (fAlpha n) : ℝ)| < (1 : ℝ) / ((2 : ℝ) ^ n))
    (hβ_err : |β - (ratVal (fBeta n) : ℝ)| < (1 : ℝ) / ((2 : ℝ) ^ n))
    (hsep : ratLt (ratDyadicCode 0 (n - 1)) (ratSub (fBeta n) (fAlpha n))) :
    let g := ratDiv (ratAdd (fAlpha n) (fBeta n)) (encodeRatCode 0 2 1)
    isRat g ∧ α < (ratVal g : ℝ) ∧ (ratVal g : ℝ) < β := by
  dsimp only
  rcases (ratLt_iff _ _).1 hsep with ⟨_, _, hlt_q⟩
  rw [ratVal_ratSub hβ_rat hα_rat, ratVal_ratDyadicCode] at hlt_q
  have hlt_r : ((1 : ℚ) / ((2 : ℚ) ^ (n - 1)) : ℝ) <
      ((ratVal (fBeta n) - ratVal (fAlpha n) : ℚ) : ℝ) := by
    have hlt_q' : (1 : ℚ) / ((2 : ℚ) ^ (n - 1)) < ratVal (fBeta n) - ratVal (fAlpha n) := by
      simpa only [pow_zero, one_mul] using hlt_q
    have hlt_r' := Rat.cast_lt (K := ℝ).2 hlt_q'
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hlt_r'
  have hpow_eq : ((1 : ℚ) / ((2 : ℚ) ^ (n - 1)) : ℝ) = 2 * ((1 : ℝ) / ((2 : ℝ) ^ n)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ']
    ring
  rw [hpow_eq, Rat.cast_sub] at hlt_r
  have htwo : isRat (encodeRatCode 0 2 1) := isRat_encodeRatCode (by decide)
  have htwo_val : ratVal (encodeRatCode 0 2 1) = 2 := by simp
  have htwo_nz : ratVal (encodeRatCode 0 2 1) ≠ 0 := by rw [htwo_val]; norm_num
  have hsum : isRat (ratAdd (fAlpha n) (fBeta n)) := isRat_ratAdd hα_rat hβ_rat
  have hg_rat : isRat (ratDiv (ratAdd (fAlpha n) (fBeta n)) (encodeRatCode 0 2 1)) :=
    isRat_ratDiv hsum htwo_nz
  have hg_val :
      (ratVal (ratDiv (ratAdd (fAlpha n) (fBeta n)) (encodeRatCode 0 2 1)) : ℝ) =
        ((ratVal (fAlpha n) : ℝ) + (ratVal (fBeta n) : ℝ)) / 2 := by
    rw [ratVal_ratDiv_of_ne_zero hsum htwo htwo_nz, ratVal_ratAdd hα_rat hβ_rat, htwo_val]
    push_cast
    ring
  have hα_lt := (abs_lt.1 hα_err).2
  have hβ_lt := (abs_lt.1 hβ_err).1
  refine ⟨hg_rat, ?_, ?_⟩ <;> rw [hg_val] <;> linarith

end Papers.arxiv_2511_01414
