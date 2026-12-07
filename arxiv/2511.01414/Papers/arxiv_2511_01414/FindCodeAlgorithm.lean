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

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import Papers.arxiv_2511_01414.BlockCodeEncoding
public import Papers.arxiv_2511_01414.RationalsAndComputables

/-!
# Binary Lower Bound, Message Count, and Error-Tolerance Estimates for `FindCode`

This module formalizes the core numerical primitives, channel-coding existence reductions, and
Taylor-series entropy approximations underlying the `FindCode` algorithm of Gkekas, Mitsiou,
Souldatos, and Karagiannidis (`arXiv:2511.01414v2`) under standard Lean axioms:

- `blb` (`BLB`): $\mu$-recursive binary lower bound returning the least $b \in \mathbb{N}$ with
  $2^{-b} < \epsilon$ for positive rational error tolerances $\epsilon > 0$, together with
  message-subcode restriction `restrictBlockCodeMessages` and the four-part error/existence
  lemma (Eq. (134)–(138)).
- `messageNumber` (`MessageNumber`): primitive recursive bounded-minimization formula
  computing $\lceil 2^{n \cdot \mathrm{rat}(c_R)} \rceil$ for positive rational coding rates
  (Eq. (190)–(194)).
- `negMulLogTaylor`: degree-$d$ Taylor polynomial approximation to $-q \log q$ on $[0, 1]$ with
  explicit $O(1 / (d + 1))$ remainder bounds (Appendix A).

## Main declarations

- `blb`, `blb_def`, `isMuRecTuple_blb`, `blb_spec`, `blb_le_of_lt`, `blb_unique`: binary lower
  bound $\mu$-recursive function and convergence/minimality properties.
- `restrictBlockCodeMessages`, `maxBlockError_restrictBlockCodeMessages_le`,
  `exists_ceil_blockCode_maxBlockError_lt`, `lemma15_part3`, `lemma15_part4`: subcode restriction,
  channel-coding existence at message count $\lceil 2^{nR} \rceil$, and dyadic error bounds.
- `messageNumber`, `messageNumber_def`, `primrec₂_messageNumber`, `isPrimrecTuple_messageNumber`,
  `messageNumber_pos`, `messageNumber_eq_natCeil`, `rate_le_logb_messageNumber`: primitive
  recursive message count and rate lower bound.
- `negMulLogTaylor`, `negMulLogTaylor_def`, `negMulLogTaylor_bounds`: polynomial Taylor-series
  approximation to $-q \log q$ on $[0, 1]$.

## Source correspondence

- `main.tex` (Section V, Section V.G, and Appendix A):
  - Eq. (134)–(138): `blb`, `blb_spec`,
    `exists_ceil_blockCode_maxBlockError_lt`, `lemma15_part3`, `lemma15_part4`.
  - Eq. (190)–(194): `messageNumber`,
    `primrec₂_messageNumber`, `messageNumber_eq_natCeil`, `rate_le_logb_messageNumber`.
  - Appendix A: `negMulLogTaylor`, `negMulLogTaylor_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter

namespace Papers.arxiv_2511_01414

/-! ### Binary Lower Bound `BLB` and error-tolerance reductions (Eq. (134)–(138)) -/

/-- Binary Lower Bound `BLB(c_ε) = μ i : (⟨0, 1, 2^i⟩ <_ℚ c_ε)` returning the least natural
number `b` with `2^{-b} < rat(c_ε)` (Eq. (134)). -/
noncomputable def blb (cEps : ℕ) : Part ℕ :=
  partMinRelZero (fun args : Fin 2 → ℕ ↦ ratLt (ratDyadicCode 0 (args 0)) (args 1))
    (Fin.cons cEps Fin.elim0)

/-- Definitional unfolding of `blb`. -/
theorem blb_def (cEps : ℕ) :
    blb cEps =
      partMinRelZero (fun args : Fin 2 → ℕ ↦ ratLt (ratDyadicCode 0 (args 0)) (args 1))
        (Fin.cons cEps Fin.elim0) := rfl

private lemma isPrimrecRel_blbRel :
    IsPrimrecRel fun args : Fin 2 → ℕ ↦ ratLt (ratDyadicCode 0 (args 0)) (args 1) := by
  have hpow : Primrec fun k : ℕ ↦ 2 ^ k :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) Primrec.id
  have hdyad : Primrec fun k : ℕ ↦ ratDyadicCode 0 k :=
    (primrec_encodeRatCode.comp (((Primrec.const 0).pair (Primrec.const 1)).pair hpow)).of_eq
      fun _ ↦ rfl
  have hpred : PrimrecPred fun args : Fin 2 → ℕ ↦ ratLt (ratDyadicCode 0 (args 0)) (args 1) :=
    (primrecRel_ratLt.comp (hdyad.comp (Primrec.fin_app.comp .id (.const 0)))
      (Primrec.fin_app.comp .id (.const 1))).of_eq fun _ ↦ Iff.rfl
  exact isPrimrecRel_iff_primrecPred.2 hpred

/-- `blb` is a unary $\mu$-recursive partial function. -/
theorem isMuRecTuple_blb : IsMuRecTuple fun args : Fin 1 → ℕ ↦ blb (args 0) := by
  let R : (Fin 2 → ℕ) → Prop := fun args ↦ ratLt (ratDyadicCode 0 (args 0)) (args 1)
  have hmin : IsMuRecTuple (partMinRel R) := isMuRecTuple_partMinRel isPrimrecRel_blbRel.isMuRecRel
  let gv : Fin 2 → (Fin 1 → ℕ) → ℕ := fun i args ↦ Fin.cases 0 (fun _ ↦ args 0) i
  refine .of_eq (IsMuRecTuple.comp hmin (g := fun i args ↦ Part.some (gv i args))
    fun i ↦ ?_) fun args ↦ ?_
  · fin_cases i
    · exact (IsPrimrecTuple.const 1 0).isMuRecTuple
    · exact (IsPrimrecTuple.proj 1 0).isMuRecTuple
  · rw [blb_def, partMinRelZero_def, partComp_some_right]
    congr 1; funext i; fin_cases i <;> rfl

/-- Convergence and accuracy of `blb`: for any valid positive rational code `c_ε`, `blb c_ε`
converges to a natural number `b` satisfying `1 / 2^b < rat(c_ε)` (Eq. (134)). -/
theorem blb_spec {cEps : ℕ} (hRat : isRat cEps) (hPos : 0 < ratVal cEps) :
    ∃ b : ℕ, b ∈ blb cEps ∧ (1 : ℝ) / ((2 : ℝ) ^ b) < (ratVal cEps : ℝ) := by
  let R : (Fin 2 → ℕ) → Prop := fun args ↦ ratLt (ratDyadicCode 0 (args 0)) (args 1)
  have hPosR : (0 : ℝ) < (ratVal cEps : ℝ) := by exact_mod_cast hPos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hPosR (by norm_num : (1 / 2 : ℝ) < 1)
  have hk_lt : ratVal (ratDyadicCode 0 k) < ratVal cEps := by
    have hk' : (1 : ℝ) / ((2 : ℝ) ^ k) < (ratVal cEps : ℝ) := by
      simpa [one_div_pow] using hk
    have hcast : ((ratVal (ratDyadicCode 0 k) : ℚ) : ℝ) < (ratVal cEps : ℝ) := by
      simpa [ratVal_ratDyadicCode] using hk'
    exact Rat.cast_lt.1 hcast
  have hex : ∃ n : ℕ, R (Fin.cons n (Fin.cons cEps Fin.elim0)) :=
    ⟨k, isRat_ratDyadicCode 0 k, hRat, hk_lt⟩
  classical
  let b := Nat.find hex
  refine ⟨b, ?_, ?_⟩
  · rw [blb_def, mem_partMinRelZero_iff]
    exact ⟨Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
  · have hb_lt : ratVal (ratDyadicCode 0 b) < ratVal cEps := (Nat.find_spec hex).2.2
    have hb_real : ((ratVal (ratDyadicCode 0 b) : ℚ) : ℝ) < (ratVal cEps : ℝ) :=
      Rat.cast_lt.2 hb_lt
    simpa [ratVal_ratDyadicCode] using hb_real

/-- Minimality of `blb`: any `k` with `2^{-k} < rat(c_ε)` bounds `b ∈ blb cEps` from above. -/
theorem blb_le_of_lt {cEps k : ℕ} (hk : ratLt (ratDyadicCode 0 k) cEps) {b : ℕ}
    (hb : b ∈ blb cEps) : b ≤ k := by
  rw [blb_def, mem_partMinRelZero_iff] at hb
  by_contra hlt
  exact hb.2 k (Nat.lt_of_not_ge hlt) hk

/-- Single-valuedness of `blb`: any two outputs in `blb cEps` are equal. -/
theorem blb_unique {cEps b₁ b₂ : ℕ} (hb₁ : b₁ ∈ blb cEps) (hb₂ : b₂ ∈ blb cEps) : b₁ = b₂ :=
  Part.mem_unique hb₁ hb₂

/-- Restricting an `(n, M')` block code to its first `m ≤ M'` messages (`0 < m`), clamping
out-of-range decoded indices to `0`. -/
def restrictBlockCodeMessages {X Y : Type*} {n m M' : ℕ} (hm0 : 0 < m) (hm : m ≤ M')
    (C : InformationTheory.ChannelBlockCode X Y n M') :
    InformationTheory.ChannelBlockCode X Y n m where
  encoder d := C.encoder ⟨d.1, lt_of_lt_of_le d.2 hm⟩
  decoder y :=
    let d' := C.decoder y
    if h : d'.1 < m then ⟨d'.1, h⟩ else ⟨0, hm0⟩

/-- Definitional unfolding of `restrictBlockCodeMessages`. -/
theorem restrictBlockCodeMessages_def {X Y : Type*} {n m M' : ℕ} (hm0 : 0 < m) (hm : m ≤ M')
    (C : InformationTheory.ChannelBlockCode X Y n M') :
    restrictBlockCodeMessages hm0 hm C =
      { encoder := fun d ↦ C.encoder ⟨d.1, lt_of_lt_of_le d.2 hm⟩
        decoder := fun y ↦
          let d' := C.decoder y
          if h : d'.1 < m then ⟨d'.1, h⟩ else ⟨0, hm0⟩ } := rfl

/-- Restricting the message set to a nonempty prefix `m ≤ M'` does not increase maximum block
decoding error probability. -/
theorem maxBlockError_restrictBlockCodeMessages_le {X Y : Type*} [Fintype Y] {n m M' : ℕ}
    (hm0 : 0 < m) (hm : m ≤ M') (W : InformationTheory.DiscreteChannel X Y)
    (C : InformationTheory.ChannelBlockCode X Y n M') :
    InformationTheory.maxBlockError W (restrictBlockCodeMessages hm0 hm C) ≤
      InformationTheory.maxBlockError W C := by
  rw [InformationTheory.maxBlockError_le_iff _ _ hm0]
  intro d
  let d' : Fin M' := ⟨d.1, lt_of_lt_of_le d.2 hm⟩
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans
    (InformationTheory.codeWordError_le_maxBlockError W C d')
  by_cases hdec : (restrictBlockCodeMessages hm0 hm C).decoder y = d
  · rw [ite_eq_right_iff.2 fun h ↦ absurd hdec h]
    by_cases h2 : C.decoder y = d'
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h2 h]
    · rw [ite_eq_left_iff.2 fun h ↦ absurd h2 h]
      exact ENNReal.toReal_nonneg
  · have hne : C.decoder y ≠ d' := by
      intro h2
      apply hdec
      dsimp only [restrictBlockCodeMessages]
      have hlt : (C.decoder y).1 < m := by rw [h2]; exact d.2
      simp only [hlt, ↓reduceDIte]
      exact Fin.ext (by dsimp only; rw [h2])
    rw [ite_eq_left_iff.2 fun h ↦ absurd hdec h, ite_eq_left_iff.2 fun h ↦ absurd hne h]
    rfl

/-- Existence of a block code of message count `⌈2^{nR}⌉` with maximum block error strictly below
`2^{-(b + 2)}` for any rate `0 < R < infoCapacity W` and `b : ℕ`. -/
theorem exists_ceil_blockCode_maxBlockError_lt {M N : ℕ} (hM : 0 < M) (_hN : 0 < N)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N)) {R : ℝ} (hR0 : 0 < R)
    (hR : R < InformationTheory.infoCapacity W) (b : ℕ) :
    ∃ (n : ℕ) (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n
      ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊),
      0 < n ∧ InformationTheory.maxBlockError W C < (1 : ℝ) / ((2 : ℝ) ^ (b + 2)) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  obtain ⟨_, M', C', hM', htend⟩ :=
    InformationTheory.isAchievableMaxRate_of_lt_infoCapacity hR0.le hR
  let ε : ℝ := (1 : ℝ) / ((2 : ℝ) ^ (b + 2))
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 htend ε hε
  let n : ℕ := max N₀ 1
  have hn1 : 1 ≤ n := le_max_right N₀ 1
  have hn0 : N₀ ≤ n := le_max_left N₀ 1
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn1
  have herr_n : InformationTheory.maxBlockError W (C' n) < ε := by
    have hdist := hN₀ n hn0
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (InformationTheory.maxBlockError_nonneg W (C' n) (hM' n hn1).1)] at hdist
    exact hdist
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_pos_of_pos (by norm_num) _
  have hm0 : 0 < ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ := Nat.ceil_pos.2 hpow_pos
  have hm_le : ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ ≤ M' n := by
    rw [Nat.ceil_le]
    obtain ⟨hM'_pos, hrate⟩ := hM' n hn1
    have hM'_real : (0 : ℝ) < (M' n : ℝ) := Nat.cast_pos.2 hM'_pos
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
    have hexp_le : (n : ℝ) * R ≤ Real.logb 2 (M' n : ℝ) := by
      have hmul := (le_div_iff₀ hn_real).1 hrate
      linarith
    calc (2 : ℝ) ^ ((n : ℝ) * R)
        ≤ (2 : ℝ) ^ (Real.logb 2 (M' n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (M' n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hM'_real
  refine ⟨n, restrictBlockCodeMessages hm0 hm_le (C' n), hn_pos, ?_⟩
  exact (maxBlockError_restrictBlockCodeMessages_le hm0 hm_le W (C' n)).trans_lt herr_n

/-- Dyadic error-certification step: if `lam < 2^{-(b + 2)}` and `|lam - q| < 2^{-(b + 2)}`, then
`q < 2^{-(b + 1)}` (Eq. (135)–(136)). -/
theorem lemma15_part3 {lam q : ℝ} {b : ℕ} (hlam : lam < (1 : ℝ) / ((2 : ℝ) ^ (b + 2)))
    (hq : |lam - q| < (1 : ℝ) / ((2 : ℝ) ^ (b + 2))) :
    q < (1 : ℝ) / ((2 : ℝ) ^ (b + 1)) := by
  have hsub : q - lam < (1 : ℝ) / ((2 : ℝ) ^ (b + 2)) := by
    have h := (abs_sub_lt_iff.1 hq).2
    linarith
  have h2 : (2 : ℝ) ^ (b + 2) = 2 * (2 : ℝ) ^ (b + 1) := by rw [pow_succ]; ring
  have hp : (0 : ℝ) < (2 : ℝ) ^ (b + 1) := by positivity
  have hsum : (1 : ℝ) / ((2 : ℝ) ^ (b + 2)) + (1 : ℝ) / ((2 : ℝ) ^ (b + 2)) =
      (1 : ℝ) / ((2 : ℝ) ^ (b + 1)) := by
    rw [h2]; field_simp; ring
  linarith

/-- Dyadic error-soundness step: if `q < 2^{-(b + 1)}` and `|lam - q| < 2^{-(b + 2)}`, then
`lam < 2^{-b}` (Eq. (137)–(138)). -/
theorem lemma15_part4 {lam q : ℝ} {b : ℕ} (hq_lt : q < (1 : ℝ) / ((2 : ℝ) ^ (b + 1)))
    (hq_err : |lam - q| < (1 : ℝ) / ((2 : ℝ) ^ (b + 2))) :
    lam < (1 : ℝ) / ((2 : ℝ) ^ b) := by
  have hsub : lam - q < (1 : ℝ) / ((2 : ℝ) ^ (b + 2)) := (abs_sub_lt_iff.1 hq_err).1
  have h2a : (2 : ℝ) ^ (b + 2) = 2 * (2 : ℝ) ^ (b + 1) := by rw [pow_succ]; ring
  have h2b : (2 : ℝ) ^ (b + 1) = 2 * (2 : ℝ) ^ b := by rw [pow_succ]; ring
  have hp : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hlt_step : (1 : ℝ) / ((2 : ℝ) ^ (b + 1)) + (1 : ℝ) / ((2 : ℝ) ^ (b + 2)) <
      (1 : ℝ) / ((2 : ℝ) ^ b) := by
    rw [h2a, h2b]
    have hpos : (0 : ℝ) < 1 / (4 * (2 : ℝ) ^ b) := by positivity
    have hid : 1 / (2 * (2 : ℝ) ^ b) + 1 / (2 * (2 * (2 : ℝ) ^ b)) + 1 / (4 * (2 : ℝ) ^ b) =
        1 / ((2 : ℝ) ^ b) := by field_simp; ring
    linarith
  linarith

/-! ### Primitive recursive message count `MessageNumber` (Eq. (190)–(194)) -/

/-- Minimum message count
`MessageNumber(n, c_R) = μ i ≤ 2^{n N_ℚ(c_R)} : (2^{n N_ℚ(c_R)} ≤ i^{D_ℚ(c_R)})` computing
`⌈2^{n · rat(c_R)}⌉` for positive rational rate codes `c_R` (Eq. (194)). -/
noncomputable def messageNumber (n cR : ℕ) : ℕ :=
  boundedMinRel (fun args : Fin 2 → ℕ ↦ 2 ^ (n * nRat (args 1)) ≤ (args 0) ^ (dRat (args 1)))
    (Fin.cons (2 ^ (n * nRat cR)) (Fin.cons cR Fin.elim0))

/-- Definitional unfolding of `messageNumber`. -/
theorem messageNumber_def (n cR : ℕ) :
    messageNumber n cR =
      boundedMinRel (fun args : Fin 2 → ℕ ↦ 2 ^ (n * nRat (args 1)) ≤ (args 0) ^ (dRat (args 1)))
        (Fin.cons (2 ^ (n * nRat cR)) (Fin.cons cR Fin.elim0)) := rfl

private lemma boundedMinRel_congr_param {m₁ m₂ : ℕ} {R₁ : (Fin (m₁ + 1) → ℕ) → Prop}
    {R₂ : (Fin (m₂ + 1) → ℕ) → Prop} (x : ℕ) (y₁ : Fin m₁ → ℕ) (y₂ : Fin m₂ → ℕ)
    (h : ∀ i : ℕ, R₁ (Fin.cons i y₁) ↔ R₂ (Fin.cons i y₂)) :
    boundedMinRel R₁ (Fin.cons x y₁) = boundedMinRel R₂ (Fin.cons x y₂) := by
  classical
  by_cases hex : ∃ i ≤ x, R₁ (Fin.cons i y₁)
  · have hex₂ : ∃ i ≤ x, R₂ (Fin.cons i y₂) := by
      obtain ⟨i, hi, hRi⟩ := hex; exact ⟨i, hi, (h i).1 hRi⟩
    refine le_antisymm ?_ ?_
    · by_contra hlt
      exact not_of_lt_boundedMinRel (Nat.lt_of_not_ge hlt) ((h _).2 (boundedMinRel_spec hex₂))
    · by_contra hlt
      exact not_of_lt_boundedMinRel (Nat.lt_of_not_ge hlt) ((h _).1 (boundedMinRel_spec hex))
  · have hex₂ : ¬ ∃ i ≤ x, R₂ (Fin.cons i y₂) := by
      rintro ⟨i, hi, hRi⟩; exact hex ⟨i, hi, (h i).2 hRi⟩
    push Not at hex hex₂
    rw [(boundedMinRel_eq_succ_iff R₁ x y₁).2 hex, (boundedMinRel_eq_succ_iff R₂ x y₂).2 hex₂]

/-- `messageNumber` is binary primitive recursive. -/
theorem primrec₂_messageNumber : Primrec₂ messageNumber := by
  let R3 : (Fin 3 → ℕ) → Prop :=
    fun args ↦ 2 ^ (args 1 * nRat (args 2)) ≤ (args 0) ^ (dRat (args 2))
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hR3 : IsPrimrecRel R3 := by
    have hlhs : Primrec fun args : Fin 3 → ℕ ↦ 2 ^ (args 1 * nRat (args 2)) :=
      hpow.comp (.const 2) (Primrec.nat_mul.comp (Primrec.fin_app.comp .id (.const 1))
        (primrec_nRat.comp (Primrec.fin_app.comp .id (.const 2))))
    have hrhs : Primrec fun args : Fin 3 → ℕ ↦ (args 0) ^ (dRat (args 2)) :=
      hpow.comp (Primrec.fin_app.comp .id (.const 0))
        (primrec_dRat.comp (Primrec.fin_app.comp .id (.const 2)))
    exact isPrimrecRel_iff_primrecPred.2 ((Primrec.nat_le.comp hlhs hrhs).of_eq fun _ ↦ Iff.rfl)
  obtain ⟨fmin, hfmin_prim, hfmin_eq⟩ :=
    isPrimrecTuple_iff_primrec.1 (isPrimrecTuple_boundedMinRel hR3)
  have hbound : Primrec fun p : ℕ × ℕ ↦ 2 ^ (p.1 * nRat p.2) :=
    hpow.comp (.const 2) (Primrec.nat_mul.comp Primrec.fst (primrec_nRat.comp Primrec.snd))
  let vec : ℕ × ℕ → Fin 3 → ℕ := fun p ↦
    Fin.cons (2 ^ (p.1 * nRat p.2)) (Fin.cons p.1 (Fin.cons p.2 Fin.elim0))
  have hvec : Primrec vec := by
    let g : Fin 3 → ℕ × ℕ → ℕ := fun i p ↦ vec p i
    have hg : Primrec₂ g := Primrec.fin_curry₁.2 fun i ↦ by
      fin_cases i
      · exact hbound
      · exact Primrec.fst
      · exact Primrec.snd
    exact Primrec.fin_curry.2 hg.swap
  refine (hfmin_prim.comp hvec).of_eq fun p ↦ ?_
  have heq : Part.some (boundedMinRel R3 (vec p)) = Part.some (fmin (vec p)) := hfmin_eq (vec p)
  rw [← Part.some_injective heq, messageNumber_def]
  exact (boundedMinRel_congr_param
    (R₁ := fun args : Fin 2 → ℕ ↦ 2 ^ (p.1 * nRat (args 1)) ≤ (args 0) ^ (dRat (args 1)))
    (R₂ := R3) (2 ^ (p.1 * nRat p.2))
    (Fin.cons p.2 Fin.elim0) (Fin.cons p.1 (Fin.cons p.2 Fin.elim0)) fun _ ↦ Iff.rfl).symm

/-- `messageNumber` as a binary primitive recursive tuple function. -/
theorem isPrimrecTuple_messageNumber :
    IsPrimrecTuple fun args : Fin 2 → ℕ ↦ Part.some (messageNumber (args 0) (args 1)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, primrec₂_messageNumber.comp
    (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1)), fun _ ↦ rfl⟩

/-- For every valid rational code `c_R`, `messageNumber n c_R > 0`. -/
theorem messageNumber_pos {n cR : ℕ} (hRat : isRat cR) : 0 < messageNumber n cR := by
  have hD : 0 < dRat cR := Nat.pos_of_ne_zero hRat.2.2
  have hex : ∃ i ≤ 2 ^ (n * nRat cR), 2 ^ (n * nRat cR) ≤ i ^ (dRat cR) := by
    refine ⟨2 ^ (n * nRat cR), le_rfl, ?_⟩
    conv_lhs => rw [← pow_one (2 ^ (n * nRat cR))]
    exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) hD
  have hspec : 2 ^ (n * nRat cR) ≤ (messageNumber n cR) ^ (dRat cR) := by
    simpa [messageNumber_def] using boundedMinRel_spec
      (R := fun args : Fin 2 → ℕ ↦ 2 ^ (n * nRat (args 1)) ≤ (args 0) ^ (dRat (args 1)))
      (y := Fin.cons cR Fin.elim0) hex
  by_contra h0
  have hm0 : messageNumber n cR = 0 := Nat.eq_zero_of_not_pos h0
  rw [hm0, Nat.zero_pow hD] at hspec
  exact absurd hspec (Nat.not_le_of_gt (Nat.one_le_pow _ _ (by decide)))

/-- Exact ceiling characterization `messageNumber n c_R = ⌈2^{n · rat(c_R)}⌉` for any valid
positive rational rate code `c_R` (Eq. (190)–(194)). -/
theorem messageNumber_eq_natCeil {n cR : ℕ} (hRat : isRat cR) (hPos : 0 < ratVal cR) :
    messageNumber n cR = ⌈(2 : ℝ) ^ ((n : ℝ) * (ratVal cR : ℝ))⌉₊ := by
  have hD_pos : 0 < dRat cR := Nat.pos_of_ne_zero hRat.2.2
  have hD_real : (0 : ℝ) < (dRat cR : ℝ) := Nat.cast_pos.2 hD_pos
  have hs_even : sRat cR % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (sRat cR) with h0 | h1
    · exact h0
    · exfalso
      rw [ratVal_def, (Nat.odd_iff.2 h1).neg_one_pow, neg_one_mul] at hPos
      have hdiv : (0 : ℚ) ≤ (nRat cR : ℚ) / (dRat cR : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
  have hrat_eq : (ratVal cR : ℝ) = (nRat cR : ℝ) / (dRat cR : ℝ) := by
    rw [ratVal_def, (Nat.even_iff.2 hs_even).neg_one_pow, one_mul]
    push_cast; rfl
  let N := nRat cR
  let D := dRat cR
  let x : ℝ := (2 : ℝ) ^ ((n : ℝ) * ((N : ℝ) / (D : ℝ)))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_x : x ^ D = ((2 ^ (n * N) : ℕ) : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_assoc, div_mul_cancel₀ _ hD_real.ne', ← Nat.cast_mul, Real.rpow_natCast, Nat.cast_pow]
    norm_num
  have hiff : ∀ i : ℕ, 2 ^ (n * N) ≤ i ^ D ↔ x ≤ (i : ℝ) := by
    intro i
    rw [← pow_le_pow_iff_left₀ hx_pos.le (Nat.cast_nonneg i) hD_pos.ne', hpow_x, ← Nat.cast_pow,
      Nat.cast_le]
  have hx_le_bound : x ≤ ((2 ^ (n * N) : ℕ) : ℝ) := by
    have hdiv_le : (N : ℝ) / (D : ℝ) ≤ (N : ℝ) :=
      div_le_self (Nat.cast_nonneg N) (Nat.one_le_cast.2 hD_pos)
    have hexp : (n : ℝ) * ((N : ℝ) / (D : ℝ)) ≤ ((n * N : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg n)
    calc x ≤ (2 : ℝ) ^ ((n * N : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((2 ^ (n * N) : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]; norm_num
  have hceil_le : ⌈x⌉₊ ≤ 2 ^ (n * N) := Nat.ceil_le.2 hx_le_bound
  have hex : ∃ i ≤ 2 ^ (n * N), 2 ^ (n * N) ≤ i ^ D := by
    refine ⟨2 ^ (n * N), le_rfl, ?_⟩
    conv_lhs => rw [← pow_one (2 ^ (n * N))]
    exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) hD_pos
  have hspec : 2 ^ (n * N) ≤ (messageNumber n cR) ^ D := by
    simpa [messageNumber_def] using boundedMinRel_spec
      (R := fun args : Fin 2 → ℕ ↦ 2 ^ (n * nRat (args 1)) ≤ (args 0) ^ (dRat (args 1)))
      (y := Fin.cons cR Fin.elim0) hex
  have hceil_spec : 2 ^ (n * N) ≤ ⌈x⌉₊ ^ D := (hiff ⌈x⌉₊).2 (Nat.le_ceil x)
  rw [hrat_eq]
  refine le_antisymm ?_ (Nat.ceil_le.2 ((hiff (messageNumber n cR)).1 hspec))
  by_contra hlt
  have hnot := not_of_lt_boundedMinRel
    (R := fun args : Fin 2 → ℕ ↦ 2 ^ (n * nRat (args 1)) ≤ (args 0) ^ (dRat (args 1)))
    (y := Fin.cons cR Fin.elim0) (Nat.lt_of_not_ge hlt)
  exact hnot (by simpa [N, D] using hceil_spec)

/-- Rate lower bound: for `n > 0` and any valid positive rational rate code `c_R`,
`rat(c_R) ≤ log₂(messageNumber n c_R) / n`. -/
theorem rate_le_logb_messageNumber {n cR : ℕ} (hn : 0 < n) (hRat : isRat cR)
    (hPos : 0 < ratVal cR) :
    (ratVal cR : ℝ) ≤ Real.logb 2 (messageNumber n cR : ℝ) / (n : ℝ) := by
  rw [messageNumber_eq_natCeil hRat hPos]
  let R : ℝ := (ratVal cR : ℝ)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_pos_of_pos (by norm_num) _
  have hceil_ge : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ : ℝ) := Nat.le_ceil _
  have hlog : Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * R)) ≤
      Real.logb 2 (⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ : ℝ) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log hpow_pos hceil_ge)
      (Real.log_nonneg (by norm_num))
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  exact (le_div_iff₀ hn_real).2 (by linarith)

/-! ### Polynomial Taylor-series approximation for `-q * log q` (Appendix A) -/

/-- Degree-`d` Taylor polynomial approximation
`q * ∑_{j=0}^{d-1} (1 - q)^{j+1} / (j + 1)` to `-q * log q` on `[0, 1]` (Appendix A). -/
noncomputable def negMulLogTaylor (d : ℕ) (q : ℝ) : ℝ :=
  q * ∑ j ∈ Finset.range d, ((1 - q) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `negMulLogTaylor`. -/
theorem negMulLogTaylor_def (d : ℕ) (q : ℝ) :
    negMulLogTaylor d q = q * ∑ j ∈ Finset.range d, ((1 - q) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) :=
  rfl

private lemma mul_geom_sum_one_sub (d : ℕ) (t : ℝ) :
    t * ∑ j ∈ Finset.range d, (1 - t) ^ j = 1 - (1 - t) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    ring

private lemma hasDerivAt_negMulLogTaylor_sum (d : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.range d, ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ))
      (-∑ j ∈ Finset.range d, (1 - t) ^ j) t := by
  have hterm : ∀ j ∈ Finset.range d,
      HasDerivAt (fun x : ℝ ↦ ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)) (-(1 - t) ^ j) t := by
    intro j _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (j + 1))
        (((j + 1 : ℕ) : ℝ) * (1 - t) ^ (j + 1 - 1) * (-1)) t := h1.pow (j + 1)
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
    refine (h2.div_const ((j + 1 : ℕ) : ℝ)).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    field_simp
  have hsum := (HasDerivAt.sum hterm).congr_deriv
    (Finset.sum_neg_distrib (f := fun j ↦ (1 - t) ^ j))
  have hfun : (∑ j ∈ Finset.range d, fun x : ℝ ↦ ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range d, ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) :=
    funext fun x ↦ Finset.sum_apply x (Finset.range d) _
  rwa [hfun] at hsum

/-- Uniform remainder bound `0 ≤ (-q * log q) - negMulLogTaylor d q ≤ 1 / (d + 1)` for all
`q ∈ [0, 1]` and `d : ℕ` (Appendix A). -/
theorem negMulLogTaylor_bounds {d : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ (-q * Real.log q) - negMulLogTaylor d q ∧
      (-q * Real.log q) - negMulLogTaylor d q ≤ 1 / ((d + 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · simp only [neg_zero, Real.log_zero, mul_zero, negMulLogTaylor_def, zero_mul, sub_self, le_refl,
      true_and]
    positivity
  · let S : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range d, ((1 - x) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)
    let f : ℝ → ℝ := fun x ↦ -Real.log x - S x
    have hf1 : f 1 = 0 := by simp [f, S]
    have hf_deriv : ∀ x ∈ Set.Icc q 1, HasDerivAt f (-((1 - x) ^ d / x)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hq_pos hx.1
      have hlog : HasDerivAt (fun y : ℝ ↦ -Real.log y) (-(x⁻¹)) x :=
        (Real.hasDerivAt_log hx_pos.ne').neg
      refine (hlog.sub (hasDerivAt_negMulLogTaylor_sum d x)).congr_deriv ?_
      have hgeom := mul_geom_sum_one_sub d x
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hsum_eq : ∑ j ∈ Finset.range d, (1 - x) ^ j = (1 - (1 - x) ^ d) / x := by
        rw [eq_div_iff hx_ne, mul_comm]
        exact hgeom
      rw [sub_neg_eq_add, hsum_eq]
      field_simp
      ring
    have hf_cont : ContinuousOn f (Set.Icc q 1) :=
      fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt
    have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc q 1)) := by
      rw [interior_Icc]
      exact fun x hx ↦ (hf_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    have hf_anti : AntitoneOn f (Set.Icc q 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc q 1) hf_cont hf_diff fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hf_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hx_pos : 0 < x := lt_trans hq_pos hx.1
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      exact neg_nonpos.2 (div_nonneg (pow_nonneg h1x d) hx_pos.le)
    have hfq_nonneg : 0 ≤ f q := by
      have hle := hf_anti ⟨le_rfl, hq1⟩ ⟨hq1, le_rfl⟩ hq1
      rwa [hf1] at hle
    have hdiff_eq : (-q * Real.log q) - negMulLogTaylor d q = q * f q := by
      dsimp only [f, S, negMulLogTaylor]
      ring
    refine ⟨?_, ?_⟩
    · rw [hdiff_eq]
      exact mul_nonneg hq_pos.le hfq_nonneg
    · let g : ℝ → ℝ := fun x ↦ q * f x - ((1 - x) ^ (d + 1)) / ((d + 1 : ℕ) : ℝ)
      have hg1 : g 1 = 0 := by simp [g, hf1]
      have hg_deriv : ∀ x ∈ Set.Icc q 1,
          HasDerivAt g ((1 - x) ^ d * (1 - q / x)) x := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hq_pos hx.1
        have h1 : HasDerivAt (fun y : ℝ ↦ q * f y) (q * (-((1 - x) ^ d / x))) x :=
          (hf_deriv x hx).const_mul q
        have h1x : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
        have h2 : HasDerivAt (fun y : ℝ ↦ ((1 - y) ^ (d + 1)) / ((d + 1 : ℕ) : ℝ))
            (-(1 - x) ^ d) x := by
          have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero d)
          refine ((h1x.pow (d + 1)).div_const ((d + 1 : ℕ) : ℝ)).congr_deriv ?_
          rw [Nat.add_sub_cancel]
          field_simp
        refine (h1.sub h2).congr_deriv ?_
        have hx_ne : x ≠ 0 := hx_pos.ne'
        field_simp
        ring
      have hg_cont : ContinuousOn g (Set.Icc q 1) :=
        fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
      have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc q 1)) := by
        rw [interior_Icc]
        exact fun x hx ↦ (hg_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
      have hg_mono : MonotoneOn g (Set.Icc q 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc q 1) hg_cont hg_diff fun x hx ↦ ?_
        rw [interior_Icc] at hx
        rw [(hg_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
        have hx_pos : 0 < x := lt_trans hq_pos hx.1
        have h1x : 0 ≤ 1 - x := by linarith [hx.2]
        have hqx : q / x ≤ 1 := (div_le_one hx_pos).2 hx.1.le
        exact mul_nonneg (pow_nonneg h1x d) (by linarith)
      have hgq_le : g q ≤ 0 := by
        have hle := hg_mono ⟨le_rfl, hq1⟩ ⟨hq1, le_rfl⟩ hq1
        rwa [hg1] at hle
      have hqfq_le : q * f q ≤ ((1 - q) ^ (d + 1)) / ((d + 1 : ℕ) : ℝ) := sub_nonpos.1 hgq_le
      have hpow_le : (1 - q) ^ (d + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
      rw [hdiff_eq]
      exact hqfq_le.trans (div_le_div_of_nonneg_right hpow_le hd_pos.le)

end Papers.arxiv_2511_01414
