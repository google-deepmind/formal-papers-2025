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

public import Papers.arxiv_2511_01414.ComputableRealOperations
public import Papers.arxiv_2511_01414.ChannelAndCodeEncoding

/-!
# Channel Encoding, Kronecker Power, and Recursive Block Error Computation

This module formalizes Section V.B ("Encoding of DMCs", Eq. (135)–(141)) and Section V.E
("Calculating the Maximum Block Error Probability", Eq. (158)–(187)) of Gkekas, Mitsiou,
Souldatos, and Karagiannidis (`arXiv:2511.01414v2`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Channel matrix codes (`isChannelCode`, `IsCodeOfChannel`)**: characterization of valid
  row-stochastic computable channel matrix encodings $c_H = \mathrm{Code}_{\mathcal{H}}(H)$,
  recovery of row and column dimensions via `rowNumber` and `columnNumber`, and existence of a
  valid encoding for every `IsComputableChannel`.
- **Primitive recursive Kronecker product and $n$-th Kronecker power (`kronProdEntry`, `kronR1`,
  `kronRow1`, `kronR2`, `kronRow2`, `kronC1`, `kronCol1`, `kronC2`, `kronCol2`, `kronPowerAux`,
  `kronPower`)**: primitive recursive construction of $H_1 \otimes H_2$ and $H^{\otimes n}$,
  preservation of `isChannelCode`, and exact agreement of decoded entries with `flatDmcExtend`.
- **Primitive recursive transition lookup and maximum block error evaluators (`probEntry`,
  `lambda1`, `lambda2`, `lambda3`, `lambdaMaxCode`)**: primitive recursive evaluation of
  $P(c_{\mathcal{C}}, c_H, i, j)$, $\Lambda_1$, $\Lambda_2$, $\Lambda_3$, and
  $\Lambda(c_{\mathcal{C}}, c_H)$, proved to decode to `InformationTheory.maxBlockError W C`.

## Main declarations

- `isChannelCode`, `rowNumber_of_isChannelCode`, `columnNumber_of_isChannelCode`,
  `IsCodeOfChannel`, `exists_isCodeOfChannel`: valid channel matrix codes and existence.
- `kronProdEntry`, `kronR1`, `kronRow1`, `kronR2`, `kronRow2`, `kronC1`, `kronCol1`, `kronC2`,
  `kronCol2`, `primrec₂_kronCol2`, `kronPowerAux`, `kronPower`, `primrec₂_kronPower`,
  `isChannelCode_kronCol2`, `element_kronCol2_spec`, `kronPower_spec`: primitive recursive
  Kronecker product and $n$-th Kronecker power.
- `probEntry`, `lambda1`, `lambda2`, `lambda3`, `lambdaMaxCode`, `primrec₂_lambdaMaxCode`,
  `isPrimrecTuple_lambdaMaxCode`, `lambdaMaxCode_spec`: recursive computation of maximum block
  error probability.

## Source correspondence

- `main.tex` (Section V.B and Section V.E):
  - Eq. (135)–(141): `isChannelCode`, `IsCodeOfChannel`, `rowNumber_of_isChannelCode`,
    `columnNumber_of_isChannelCode`, `exists_isCodeOfChannel`.
  - Eq. (160)–(172): `kronProdEntry`, `kronR1`, `kronRow1`, `kronR2`, `kronRow2`, `kronC1`,
    `kronCol1`, `kronC2`, `kronCol2`, `kronPowerAux`, `kronPower`, `isChannelCode_kronCol2`,
    `element_kronCol2_spec`, `kronPower_spec`.
  - Eq. (174)–(187): `probEntry`, `lambda1`, `lambda2`, `lambda3`, `lambdaMaxCode`,
    `lambdaMaxCode_spec`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2511_01414

/-! ### Channel encoding and `IsCodeOfChannel` -/

/-- Predicate `isChannelCode cH M N` asserting that `cH` encodes a valid `M × N` row-stochastic
matrix of computable real probabilities in `[0, 1]`. -/
def isChannelCode (cH M N : ℕ) : Prop :=
  0 < M ∧ 0 < N ∧ classicalPrimeEncoding.seq cH ∧ classicalPrimeEncoding.lh cH = M ∧
    (∀ i : Fin M,
      classicalPrimeEncoding.seq (classicalPrimeEncoding.proj cH i) ∧
        classicalPrimeEncoding.lh (classicalPrimeEncoding.proj cH i) = N) ∧
    (∀ (i : Fin M) (j : Fin N),
      isCom (element cH (i.1 + 1) (j.1 + 1)) ∧
        0 ≤ comVal (element cH (i.1 + 1) (j.1 + 1)) ∧
        comVal (element cH (i.1 + 1) (j.1 + 1)) ≤ 1) ∧
    (∀ i : Fin M, (∑ j : Fin N, comVal (element cH (i.1 + 1) (j.1 + 1))) = 1)

/-- Definitional unfolding of `isChannelCode`. -/
theorem isChannelCode_def (cH M N : ℕ) :
    isChannelCode cH M N =
      (0 < M ∧ 0 < N ∧ classicalPrimeEncoding.seq cH ∧ classicalPrimeEncoding.lh cH = M ∧
        (∀ i : Fin M,
          classicalPrimeEncoding.seq (classicalPrimeEncoding.proj cH i) ∧
            classicalPrimeEncoding.lh (classicalPrimeEncoding.proj cH i) = N) ∧
        (∀ (i : Fin M) (j : Fin N),
          isCom (element cH (i.1 + 1) (j.1 + 1)) ∧
            0 ≤ comVal (element cH (i.1 + 1) (j.1 + 1)) ∧
            comVal (element cH (i.1 + 1) (j.1 + 1)) ≤ 1) ∧
        (∀ i : Fin M, (∑ j : Fin N, comVal (element cH (i.1 + 1) (j.1 + 1))) = 1)) :=
  rfl

/-- Characterization of `isChannelCode`. -/
theorem isChannelCode_iff (cH M N : ℕ) :
    isChannelCode cH M N ↔
      0 < M ∧ 0 < N ∧ classicalPrimeEncoding.seq cH ∧ classicalPrimeEncoding.lh cH = M ∧
        (∀ i : Fin M,
          classicalPrimeEncoding.seq (classicalPrimeEncoding.proj cH i) ∧
            classicalPrimeEncoding.lh (classicalPrimeEncoding.proj cH i) = N) ∧
        (∀ (i : Fin M) (j : Fin N),
          isCom (element cH (i.1 + 1) (j.1 + 1)) ∧
            0 ≤ comVal (element cH (i.1 + 1) (j.1 + 1)) ∧
            comVal (element cH (i.1 + 1) (j.1 + 1)) ≤ 1) ∧
        (∀ i : Fin M, (∑ j : Fin N, comVal (element cH (i.1 + 1) (j.1 + 1))) = 1) :=
  Iff.rfl

/-- Every valid `M × N` channel code has `rowNumber cH = M`. -/
theorem rowNumber_of_isChannelCode {cH M N : ℕ} (h : isChannelCode cH M N) :
    rowNumber cH = M :=
  h.2.2.2.1

/-- Every valid `M × N` channel code has `columnNumber cH = N`. -/
theorem columnNumber_of_isChannelCode {cH M N : ℕ} (h : isChannelCode cH M N) :
    columnNumber cH = N :=
  h.2.2.2.2.1 ⟨0, h.1⟩ |>.2

/-- Every entry of a valid channel code is a valid computable real code. -/
theorem isCom_element_of_isChannelCode {cH M N : ℕ} (h : isChannelCode cH M N)
    (i : Fin M) (j : Fin N) :
    isCom (element cH (i.1 + 1) (j.1 + 1)) :=
  (h.2.2.2.2.2.1 i j).1

/-- Every entry of a valid channel code decodes to a nonnegative real number. -/
theorem comVal_element_nonneg_of_isChannelCode {cH M N : ℕ} (h : isChannelCode cH M N)
    (i : Fin M) (j : Fin N) :
    0 ≤ comVal (element cH (i.1 + 1) (j.1 + 1)) :=
  (h.2.2.2.2.2.1 i j).2.1

/-- Every entry of a valid channel code decodes to a real number at most `1`. -/
theorem comVal_element_le_one_of_isChannelCode {cH M N : ℕ} (h : isChannelCode cH M N)
    (i : Fin M) (j : Fin N) :
    comVal (element cH (i.1 + 1) (j.1 + 1)) ≤ 1 :=
  (h.2.2.2.2.2.1 i j).2.2

/-- Every row of a valid channel code sums to `1`. -/
theorem sum_comVal_element_of_isChannelCode {cH M N : ℕ} (h : isChannelCode cH M N)
    (i : Fin M) :
    (∑ j : Fin N, comVal (element cH (i.1 + 1) (j.1 + 1))) = 1 :=
  h.2.2.2.2.2.2 i

/-- Predicate `IsCodeOfChannel cH W` asserting that `cH` is a valid channel matrix code whose
`(i + 1, j + 1)` entry is a computable real code of `(W i j).toReal`. -/
def IsCodeOfChannel {M N : ℕ} (cH : ℕ)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N)) : Prop :=
  isChannelCode cH M N ∧
    ∀ (i : Fin M) (j : Fin N),
      IsCodeOfComputable (element cH (i.1 + 1) (j.1 + 1)) (W i j).toReal

/-- Definitional unfolding of `IsCodeOfChannel`. -/
theorem isCodeOfChannel_def {M N : ℕ} (cH : ℕ)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N)) :
    IsCodeOfChannel cH W =
      (isChannelCode cH M N ∧
        ∀ (i : Fin M) (j : Fin N),
          IsCodeOfComputable (element cH (i.1 + 1) (j.1 + 1)) (W i j).toReal) :=
  rfl

/-- Characterization of `IsCodeOfChannel`. -/
theorem isCodeOfChannel_iff {M N : ℕ} (cH : ℕ)
    (W : InformationTheory.DiscreteChannel (Fin M) (Fin N)) :
    IsCodeOfChannel cH W ↔
      isChannelCode cH M N ∧
        ∀ (i : Fin M) (j : Fin N),
          IsCodeOfComputable (element cH (i.1 + 1) (j.1 + 1)) (W i j).toReal :=
  Iff.rfl

/-- Extracting `isChannelCode` from `IsCodeOfChannel`. -/
theorem IsCodeOfChannel.isChannelCode {M N cH : ℕ}
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (h : IsCodeOfChannel cH W) :
    isChannelCode cH M N :=
  h.1

/-- `rowNumber cH = M` whenever `IsCodeOfChannel cH W`. -/
theorem IsCodeOfChannel.rowNumber_eq {M N cH : ℕ}
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (h : IsCodeOfChannel cH W) :
    rowNumber cH = M :=
  rowNumber_of_isChannelCode h.1

/-- `columnNumber cH = N` whenever `IsCodeOfChannel cH W`. -/
theorem IsCodeOfChannel.columnNumber_eq {M N cH : ℕ}
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (h : IsCodeOfChannel cH W) :
    columnNumber cH = N :=
  columnNumber_of_isChannelCode h.1

/-- Every entry `element cH (i + 1) (j + 1)` is a computable real code when `IsCodeOfChannel`. -/
theorem IsCodeOfChannel.isCom_element {M N cH : ℕ}
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (h : IsCodeOfChannel cH W)
    (i : Fin M) (j : Fin N) :
    isCom (element cH (i.1 + 1) (j.1 + 1)) :=
  (h.2 i j).isCom

/-- Every entry `element cH (i + 1) (j + 1)` decodes to `(W i j).toReal` when `IsCodeOfChannel`. -/
theorem IsCodeOfChannel.comVal_element {M N cH : ℕ}
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (h : IsCodeOfChannel cH W)
    (i : Fin M) (j : Fin N) :
    comVal (element cH (i.1 + 1) (j.1 + 1)) = (W i j).toReal :=
  (h.2 i j).comVal_eq

/-- Every computable discrete channel `W : DiscreteChannel (Fin M) (Fin N)` with `0 < M` and
`0 < N` admits a channel matrix encoding `cH` satisfying `IsCodeOfChannel cH W`. -/
theorem exists_isCodeOfChannel {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (hW : IsComputableChannel W) :
    ∃ cH : ℕ, IsCodeOfChannel cH W := by
  classical
  let entry : Fin M → Fin N → ℕ := fun i j ↦ Classical.choose (exists_isCodeOfComputable (hW i j))
  have hentry : ∀ (i : Fin M) (j : Fin N), IsCodeOfComputable (entry i j) (W i j).toReal :=
    fun i j ↦ Classical.choose_spec (exists_isCodeOfComputable (hW i j))
  let rowCode : Fin M → ℕ := fun i ↦ classicalPrimeEncoding.encodeTuple (entry i)
  let cH : ℕ := classicalPrimeEncoding.encodeTuple rowCode
  have hel : ∀ (i : Fin M) (j : Fin N), element cH (i.1 + 1) (j.1 + 1) = entry i j := by
    intro i j
    rw [element_def, classicalPrimeEncoding.proj₂_def]
    have hrow : classicalPrimeEncoding.proj cH i.1 = rowCode i := by
      simp [cH]
    have hcol : classicalPrimeEncoding.proj (rowCode i) j.1 = entry i j := by
      simp [rowCode]
    simp [hrow, hcol]
  refine ⟨cH, ⟨hM, hN, classicalPrimeEncoding.seq_encodeTuple rowCode,
    classicalPrimeEncoding.lh_encodeTuple rowCode, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hrow : classicalPrimeEncoding.proj cH i.1 = rowCode i := by
      simp [cH]
    rw [hrow]
    exact ⟨classicalPrimeEncoding.seq_encodeTuple (entry i),
      classicalPrimeEncoding.lh_encodeTuple (entry i)⟩
  · intro i j
    rw [hel i j]
    refine ⟨(hentry i j).isCom, ?_, ?_⟩
    · rw [(hentry i j).comVal_eq]
      exact ENNReal.toReal_nonneg
    · rw [(hentry i j).comVal_eq, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
  · intro i
    have hsum : (∑ j : Fin N, comVal (element cH (i.1 + 1) (j.1 + 1))) =
        ∑ j : Fin N, (W i j).toReal := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hel i j, (hentry i j).comVal_eq]
    rw [hsum, ← ENNReal.toReal_sum (fun j _ ↦ PMF.apply_ne_top (W i) j)]
    have hpmf : (∑ j : Fin N, W i j) = 1 := by
      simpa using (W i).tsum_coe
    rw [hpmf, ENNReal.toReal_one]
  · intro i j
    rw [hel i j]
    exact hentry i j

/-! ### Primitive recursive Kronecker product and Kronecker power -/

private lemma primrec_natRec {α : Type*} [Primcodable α] (y g : α → ℕ)
    (step : α → ℕ → ℕ → ℕ) (hy : Primrec y) (hg : Primrec g)
    (hstep : Primrec fun z : α × ℕ × ℕ ↦ step z.1 z.2.1 z.2.2) :
    Primrec fun a ↦ Nat.rec (motive := fun _ ↦ ℕ) (g a) (fun r ih ↦ step a r ih) (y a) :=
  Primrec.nat_rec' (β := ℕ) hy hg hstep.to₂

private lemma primrec_comAdd₂ {α : Type*} [Primcodable α] {x y : α → ℕ}
    (hx : Primrec x) (hy : Primrec y) : Primrec fun a ↦ comAdd (x a) (y a) :=
  primrec₂_comAdd.comp hx hy

private lemma primrec_comMul₂ {α : Type*} [Primcodable α] {x y : α → ℕ}
    (hx : Primrec x) (hy : Primrec y) : Primrec fun a ↦ comMul (x a) (y a) :=
  primrec₂_comMul.comp hx hy

private lemma primrec_comMax₂ {α : Type*} [Primcodable α] {x y : α → ℕ}
    (hx : Primrec x) (hy : Primrec y) : Primrec fun a ↦ comMax (x a) (y a) :=
  primrec₂_comMax.comp hx hy

private lemma mul_add_lt_mul {a b M₁ M₂ : ℕ} (ha : a < M₁) (hb : b < M₂) :
    a * M₂ + b < M₁ * M₂ := by
  calc a * M₂ + b < a * M₂ + M₂ := Nat.add_lt_add_left hb (a * M₂)
    _ = (a + 1) * M₂ := by ring
    _ ≤ M₁ * M₂ := Nat.mul_le_mul_right M₂ ha

private def castFin {a b : ℕ} (h : a = b) (i : Fin a) : Fin b :=
  ⟨i.1, h ▸ i.2⟩

private lemma list_ofFn_succ {α : Type*} (y : ℕ) (f : ℕ → α) :
    List.ofFn (fun r : Fin (y + 1) ↦ f r.1) =
      List.ofFn (fun r : Fin y ↦ f r.1) ++ [f y] := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  have hk_lt : k < y + 1 := by simpa using hk₁
  rw [List.getElem_ofFn, List.getElem_append]
  split_ifs with hlt
  · simp
  · have hk_eq : k = y := by simp at hlt; omega
    subst hk_eq
    simp

private lemma rec_app_eq_encodeSeq_ofFn (y : ℕ) (f : ℕ → ℕ) :
    (y.rec classicalPrimeEncoding.emptySeq fun r ih ↦
      classicalPrimeEncoding.app ih (f (r + 1))) =
      classicalPrimeEncoding.encodeSeq (List.ofFn fun r : Fin y ↦ f (r.1 + 1)) := by
  induction y with
  | zero =>
    simp [classicalPrimeEncoding.emptySeq_def]
  | succ y ih =>
    change classicalPrimeEncoding.app
      (y.rec classicalPrimeEncoding.emptySeq fun r ih' ↦
        classicalPrimeEncoding.app ih' (f (r + 1))) (f (y + 1)) = _
    rw [ih, classicalPrimeEncoding.app_encodeSeq, list_ofFn_succ y (fun r ↦ f (r + 1))]

private lemma list_ofFn_mul_append (y K : ℕ) (g : ℕ → ℕ → ℕ) :
    (List.ofFn fun j : Fin (y * K) ↦ g (j.1 / K) (j.1 % K)) ++
        (List.ofFn fun r : Fin K ↦ g y r.1) =
      List.ofFn fun j : Fin ((y + 1) * K) ↦ g (j.1 / K) (j.1 % K) := by
  have hlen : (y * K) + K = (y + 1) * K := by ring
  refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_
  have hk_lt : k < (y + 1) * K := by simpa using hk₂
  rw [List.getElem_append]
  split_ifs with hlt
  · simp
  · have hge : K * y ≤ k := by
      rw [mul_comm K y]
      simp at hlt
      omega
    have hk_lt' : k < K * y + K := by
      calc k < (y + 1) * K := hk_lt
        _ = K * y + K := by ring
    have hr : k - K * y < K := Nat.sub_lt_left_of_lt_add hge hk_lt'
    have hK_pos : 0 < K := Nat.zero_lt_of_lt hr
    have hk_eq : K * y + (k - K * y) = k := Nat.add_sub_of_le hge
    have hdiv : k / K = y := by
      rw [← hk_eq, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod : k % K = k - y * K := by
      rw [← hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, mul_comm K y, Nat.add_sub_cancel_left]
    simp [hdiv, hmod]

private lemma rec_concat_eq_encodeSeq_ofFn (y K : ℕ) (step : ℕ → ℕ) (g : ℕ → ℕ → ℕ)
    (hstep : ∀ r, step (r + 1) =
      classicalPrimeEncoding.encodeSeq (List.ofFn fun k : Fin K ↦ g r k.1)) :
    (y.rec classicalPrimeEncoding.emptySeq fun r ih ↦
      classicalPrimeEncoding.concat ih (step (r + 1))) =
      classicalPrimeEncoding.encodeSeq (List.ofFn fun j : Fin (y * K) ↦ g (j.1 / K) (j.1 % K)) := by
  induction y with
  | zero =>
    simp [classicalPrimeEncoding.emptySeq_def]
  | succ y ih =>
    change classicalPrimeEncoding.concat
      (y.rec classicalPrimeEncoding.emptySeq fun r ih' ↦
        classicalPrimeEncoding.concat ih' (step (r + 1))) (step (y + 1)) = _
    rw [ih, hstep y, classicalPrimeEncoding.concat_encodeSeq, list_ofFn_mul_append]

/-- Entry-wise Kronecker product `h(c₁, c₂, i₁, i₂, j₁, j₂) = Element(c₁, i₁, j₁) ·_{ℝ_c}
Element(c₂, i₂, j₂)` of two encoded channel matrices. -/
noncomputable def kronProdEntry (c₁ c₂ i₁ i₂ j₁ j₂ : ℕ) : ℕ :=
  comMul (element c₁ i₁ j₁) (element c₂ i₂ j₂)

/-- Definitional unfolding of `kronProdEntry`. -/
theorem kronProdEntry_def (c₁ c₂ i₁ i₂ j₁ j₂ : ℕ) :
    kronProdEntry c₁ c₂ i₁ i₂ j₁ j₂ = comMul (element c₁ i₁ j₁) (element c₂ i₂ j₂) :=
  rfl

/-- Composition of `kronProdEntry` with primitive recursive functions is primitive recursive. -/
theorem primrec_kronProdEntry {α : Type*} [Primcodable α] {c₁ c₂ i₁ i₂ j₁ j₂ : α → ℕ}
    (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) (hi₁ : Primrec i₁) (hi₂ : Primrec i₂)
    (hj₁ : Primrec j₁) (hj₂ : Primrec j₂) :
    Primrec fun a ↦ kronProdEntry (c₁ a) (c₂ a) (i₁ a) (i₂ a) (j₁ a) (j₂ a) :=
  primrec_comMul₂ (primrec_element hc₁ hi₁ hj₁) (primrec_element hc₂ hi₂ hj₂)

/-- Auxiliary recursion `R₁(y, c₁, c₂, i₁, i₂, j₁)` building the first `y` entries of
`[h_{1, i₁, j₁}] ⊗ [h_{2, i₂, 1}, ..., h_{2, i₂, N₂}]`. -/
noncomputable def kronR1 (y c₁ c₂ i₁ i₂ j₁ : ℕ) : ℕ :=
  y.rec classicalPrimeEncoding.emptySeq fun r ih ↦
    classicalPrimeEncoding.app ih (kronProdEntry c₁ c₂ i₁ i₂ j₁ (r + 1))

/-- Definitional unfolding of `kronR1`. -/
theorem kronR1_def (y c₁ c₂ i₁ i₂ j₁ : ℕ) :
    kronR1 y c₁ c₂ i₁ i₂ j₁ =
      y.rec classicalPrimeEncoding.emptySeq fun r ih ↦
        classicalPrimeEncoding.app ih (kronProdEntry c₁ c₂ i₁ i₂ j₁ (r + 1)) :=
  rfl

/-- Base equation `R₁(0, c₁, c₂, i₁, i₂, j₁) = ⟨ε⟩`. -/
@[simp]
theorem kronR1_zero (c₁ c₂ i₁ i₂ j₁ : ℕ) :
    kronR1 0 c₁ c₂ i₁ i₂ j₁ = classicalPrimeEncoding.emptySeq :=
  rfl

/-- Step equation for `kronR1 (y + 1) ...`. -/
@[simp]
theorem kronR1_succ (y c₁ c₂ i₁ i₂ j₁ : ℕ) :
    kronR1 (y + 1) c₁ c₂ i₁ i₂ j₁ =
      classicalPrimeEncoding.app (kronR1 y c₁ c₂ i₁ i₂ j₁)
        (kronProdEntry c₁ c₂ i₁ i₂ j₁ (y + 1)) :=
  rfl

/-- Composition of `kronR1` with primitive recursive functions is primitive recursive. -/
theorem primrec_kronR1 {α : Type*} [Primcodable α] {y c₁ c₂ i₁ i₂ j₁ : α → ℕ}
    (hy : Primrec y) (hc₁ : Primrec c₁) (hc₂ : Primrec c₂)
    (hi₁ : Primrec i₁) (hi₂ : Primrec i₂) (hj₁ : Primrec j₁) :
    Primrec fun a ↦ kronR1 (y a) (c₁ a) (c₂ a) (i₁ a) (i₂ a) (j₁ a) := by
  refine primrec_natRec y (fun _ ↦ classicalPrimeEncoding.emptySeq)
    (fun a r ih ↦ classicalPrimeEncoding.app ih
      (kronProdEntry (c₁ a) (c₂ a) (i₁ a) (i₂ a) (j₁ a) (r + 1)))
    hy (Primrec.const classicalPrimeEncoding.emptySeq) ?_
  exact classicalPrimeEncoding.primrec₂_app.comp (Primrec.snd.comp Primrec.snd)
    (primrec_kronProdEntry (hc₁.comp Primrec.fst) (hc₂.comp Primrec.fst)
      (hi₁.comp Primrec.fst) (hi₂.comp Primrec.fst) (hj₁.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))

/-- Inner row block `Row₁(c₁, c₂, i₁, i₂, j₁) = R₁(ColumnNumber(c₂), c₁, c₂, i₁, i₂, j₁)`. -/
noncomputable def kronRow1 (c₁ c₂ i₁ i₂ j₁ : ℕ) : ℕ :=
  kronR1 (columnNumber c₂) c₁ c₂ i₁ i₂ j₁

/-- Definitional unfolding of `kronRow1`. -/
theorem kronRow1_def (c₁ c₂ i₁ i₂ j₁ : ℕ) :
    kronRow1 c₁ c₂ i₁ i₂ j₁ = kronR1 (columnNumber c₂) c₁ c₂ i₁ i₂ j₁ :=
  rfl

/-- Composition of `kronRow1` with primitive recursive functions is primitive recursive. -/
theorem primrec_kronRow1 {α : Type*} [Primcodable α] {c₁ c₂ i₁ i₂ j₁ : α → ℕ}
    (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) (hi₁ : Primrec i₁) (hi₂ : Primrec i₂)
    (hj₁ : Primrec j₁) :
    Primrec fun a ↦ kronRow1 (c₁ a) (c₂ a) (i₁ a) (i₂ a) (j₁ a) :=
  primrec_kronR1 (primrec_columnNumber.comp hc₂) hc₁ hc₂ hi₁ hi₂ hj₁

/-- Auxiliary recursion `R₂(y, c₁, c₂, i₁, i₂)` concatenating the first `y` inner row blocks. -/
noncomputable def kronR2 (y c₁ c₂ i₁ i₂ : ℕ) : ℕ :=
  y.rec classicalPrimeEncoding.emptySeq fun r ih ↦
    classicalPrimeEncoding.concat ih (kronRow1 c₁ c₂ i₁ i₂ (r + 1))

/-- Definitional unfolding of `kronR2`. -/
theorem kronR2_def (y c₁ c₂ i₁ i₂ : ℕ) :
    kronR2 y c₁ c₂ i₁ i₂ =
      y.rec classicalPrimeEncoding.emptySeq fun r ih ↦
        classicalPrimeEncoding.concat ih (kronRow1 c₁ c₂ i₁ i₂ (r + 1)) :=
  rfl

/-- Base equation `R₂(0, c₁, c₂, i₁, i₂) = ⟨ε⟩`. -/
@[simp]
theorem kronR2_zero (c₁ c₂ i₁ i₂ : ℕ) :
    kronR2 0 c₁ c₂ i₁ i₂ = classicalPrimeEncoding.emptySeq :=
  rfl

/-- Step equation for `kronR2 (y + 1) ...`. -/
@[simp]
theorem kronR2_succ (y c₁ c₂ i₁ i₂ : ℕ) :
    kronR2 (y + 1) c₁ c₂ i₁ i₂ =
      classicalPrimeEncoding.concat (kronR2 y c₁ c₂ i₁ i₂)
        (kronRow1 c₁ c₂ i₁ i₂ (y + 1)) :=
  rfl

/-- Composition of `kronR2` with primitive recursive functions is primitive recursive. -/
theorem primrec_kronR2 {α : Type*} [Primcodable α] {y c₁ c₂ i₁ i₂ : α → ℕ}
    (hy : Primrec y) (hc₁ : Primrec c₁) (hc₂ : Primrec c₂)
    (hi₁ : Primrec i₁) (hi₂ : Primrec i₂) :
    Primrec fun a ↦ kronR2 (y a) (c₁ a) (c₂ a) (i₁ a) (i₂ a) := by
  refine primrec_natRec y (fun _ ↦ classicalPrimeEncoding.emptySeq)
    (fun a r ih ↦ classicalPrimeEncoding.concat ih
      (kronRow1 (c₁ a) (c₂ a) (i₁ a) (i₂ a) (r + 1)))
    hy (Primrec.const classicalPrimeEncoding.emptySeq) ?_
  exact classicalPrimeEncoding.primrec₂_concat.comp (Primrec.snd.comp Primrec.snd)
    (primrec_kronRow1 (hc₁.comp Primrec.fst) (hc₂.comp Primrec.fst)
      (hi₁.comp Primrec.fst) (hi₂.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))

/-- Full Kronecker product row `Row₂(c₁, c₂, i₁, i₂) = R₂(ColumnNumber(c₁), c₁, c₂, i₁, i₂)`. -/
noncomputable def kronRow2 (c₁ c₂ i₁ i₂ : ℕ) : ℕ :=
  kronR2 (columnNumber c₁) c₁ c₂ i₁ i₂

/-- Definitional unfolding of `kronRow2`. -/
theorem kronRow2_def (c₁ c₂ i₁ i₂ : ℕ) :
    kronRow2 c₁ c₂ i₁ i₂ = kronR2 (columnNumber c₁) c₁ c₂ i₁ i₂ :=
  rfl

/-- Composition of `kronRow2` with primitive recursive functions is primitive recursive. -/
theorem primrec_kronRow2 {α : Type*} [Primcodable α] {c₁ c₂ i₁ i₂ : α → ℕ}
    (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) (hi₁ : Primrec i₁) (hi₂ : Primrec i₂) :
    Primrec fun a ↦ kronRow2 (c₁ a) (c₂ a) (i₁ a) (i₂ a) :=
  primrec_kronR2 (primrec_columnNumber.comp hc₁) hc₁ hc₂ hi₁ hi₂

/-- Auxiliary recursion `C₁(y, c₁, c₂, i₁)` collecting the first `y` Kronecker rows for row `i₁`. -/
noncomputable def kronC1 (y c₁ c₂ i₁ : ℕ) : ℕ :=
  y.rec classicalPrimeEncoding.emptySeq fun r ih ↦
    classicalPrimeEncoding.app ih (kronRow2 c₁ c₂ i₁ (r + 1))

/-- Definitional unfolding of `kronC1`. -/
theorem kronC1_def (y c₁ c₂ i₁ : ℕ) :
    kronC1 y c₁ c₂ i₁ =
      y.rec classicalPrimeEncoding.emptySeq fun r ih ↦
        classicalPrimeEncoding.app ih (kronRow2 c₁ c₂ i₁ (r + 1)) :=
  rfl

/-- Base equation `C₁(0, c₁, c₂, i₁) = ⟨ε⟩`. -/
@[simp]
theorem kronC1_zero (c₁ c₂ i₁ : ℕ) :
    kronC1 0 c₁ c₂ i₁ = classicalPrimeEncoding.emptySeq :=
  rfl

/-- Step equation for `kronC1 (y + 1) ...`. -/
@[simp]
theorem kronC1_succ (y c₁ c₂ i₁ : ℕ) :
    kronC1 (y + 1) c₁ c₂ i₁ =
      classicalPrimeEncoding.app (kronC1 y c₁ c₂ i₁) (kronRow2 c₁ c₂ i₁ (y + 1)) :=
  rfl

/-- Composition of `kronC1` with primitive recursive functions is primitive recursive. -/
theorem primrec_kronC1 {α : Type*} [Primcodable α] {y c₁ c₂ i₁ : α → ℕ}
    (hy : Primrec y) (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) (hi₁ : Primrec i₁) :
    Primrec fun a ↦ kronC1 (y a) (c₁ a) (c₂ a) (i₁ a) := by
  refine primrec_natRec y (fun _ ↦ classicalPrimeEncoding.emptySeq)
    (fun a r ih ↦ classicalPrimeEncoding.app ih (kronRow2 (c₁ a) (c₂ a) (i₁ a) (r + 1)))
    hy (Primrec.const classicalPrimeEncoding.emptySeq) ?_
  exact classicalPrimeEncoding.primrec₂_app.comp (Primrec.snd.comp Primrec.snd)
    (primrec_kronRow2 (hc₁.comp Primrec.fst) (hc₂.comp Primrec.fst) (hi₁.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))

/-- Row-block Kronecker matrix `Col₁(c₁, c₂, i₁) = C₁(RowNumber(c₂), c₁, c₂, i₁)`. -/
noncomputable def kronCol1 (c₁ c₂ i₁ : ℕ) : ℕ :=
  kronC1 (rowNumber c₂) c₁ c₂ i₁

/-- Definitional unfolding of `kronCol1`. -/
theorem kronCol1_def (c₁ c₂ i₁ : ℕ) :
    kronCol1 c₁ c₂ i₁ = kronC1 (rowNumber c₂) c₁ c₂ i₁ :=
  rfl

/-- Composition of `kronCol1` with primitive recursive functions is primitive recursive. -/
theorem primrec_kronCol1 {α : Type*} [Primcodable α] {c₁ c₂ i₁ : α → ℕ}
    (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) (hi₁ : Primrec i₁) :
    Primrec fun a ↦ kronCol1 (c₁ a) (c₂ a) (i₁ a) :=
  primrec_kronC1 (primrec_rowNumber.comp hc₂) hc₁ hc₂ hi₁

/-- Auxiliary recursion `C₂(y, c₁, c₂)` concatenating the first `y` row blocks of `H₁ ⊗ H₂`. -/
noncomputable def kronC2 (y c₁ c₂ : ℕ) : ℕ :=
  y.rec classicalPrimeEncoding.emptySeq fun r ih ↦
    classicalPrimeEncoding.concat ih (kronCol1 c₁ c₂ (r + 1))

/-- Definitional unfolding of `kronC2`. -/
theorem kronC2_def (y c₁ c₂ : ℕ) :
    kronC2 y c₁ c₂ =
      y.rec classicalPrimeEncoding.emptySeq fun r ih ↦
        classicalPrimeEncoding.concat ih (kronCol1 c₁ c₂ (r + 1)) :=
  rfl

/-- Base equation `C₂(0, c₁, c₂) = ⟨ε⟩`. -/
@[simp]
theorem kronC2_zero (c₁ c₂ : ℕ) :
    kronC2 0 c₁ c₂ = classicalPrimeEncoding.emptySeq :=
  rfl

/-- Step equation for `kronC2 (y + 1) ...`. -/
@[simp]
theorem kronC2_succ (y c₁ c₂ : ℕ) :
    kronC2 (y + 1) c₁ c₂ =
      classicalPrimeEncoding.concat (kronC2 y c₁ c₂) (kronCol1 c₁ c₂ (y + 1)) :=
  rfl

/-- Composition of `kronC2` with primitive recursive functions is primitive recursive. -/
theorem primrec_kronC2 {α : Type*} [Primcodable α] {y c₁ c₂ : α → ℕ}
    (hy : Primrec y) (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) :
    Primrec fun a ↦ kronC2 (y a) (c₁ a) (c₂ a) := by
  refine primrec_natRec y (fun _ ↦ classicalPrimeEncoding.emptySeq)
    (fun a r ih ↦ classicalPrimeEncoding.concat ih (kronCol1 (c₁ a) (c₂ a) (r + 1)))
    hy (Primrec.const classicalPrimeEncoding.emptySeq) ?_
  exact classicalPrimeEncoding.primrec₂_concat.comp (Primrec.snd.comp Primrec.snd)
    (primrec_kronCol1 (hc₁.comp Primrec.fst) (hc₂.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))

/-- Kronecker product `Col₂(c₁, c₂) = C₂(RowNumber(c₁), c₁, c₂)` of two encoded channel matrices. -/
noncomputable def kronCol2 (c₁ c₂ : ℕ) : ℕ :=
  kronC2 (rowNumber c₁) c₁ c₂

/-- Definitional unfolding of `kronCol2`. -/
theorem kronCol2_def (c₁ c₂ : ℕ) :
    kronCol2 c₁ c₂ = kronC2 (rowNumber c₁) c₁ c₂ :=
  rfl

/-- Composition of `kronCol2` with primitive recursive functions is primitive recursive. -/
theorem primrec_kronCol2 {α : Type*} [Primcodable α] {c₁ c₂ : α → ℕ}
    (hc₁ : Primrec c₁) (hc₂ : Primrec c₂) :
    Primrec fun a ↦ kronCol2 (c₁ a) (c₂ a) :=
  primrec_kronC2 (primrec_rowNumber.comp hc₁) hc₁ hc₂

/-- `kronCol2` is binary primitive recursive. -/
theorem primrec₂_kronCol2 : Primrec₂ kronCol2 :=
  (primrec_kronCol2 Primrec.fst Primrec.snd).to₂

/-- `kronCol2` as a binary primitive recursive tuple function. -/
theorem isPrimrecTuple_kronCol2 :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (kronCol2 (p 0) (p 1)) :=
  isPrimrecTuple_iff_primrec.2
    ⟨_, primrec₂_kronCol2.comp (Primrec.fin_app.comp .id (.const 0))
      (Primrec.fin_app.comp .id (.const 1)), fun _ ↦ rfl⟩

/-- Auxiliary recursion `K(y, c)` computing the `(y + 1)`-st Kronecker power of `c`. -/
noncomputable def kronPowerAux (y c : ℕ) : ℕ :=
  y.rec c fun _ ih ↦ kronCol2 ih c

/-- Definitional unfolding of `kronPowerAux`. -/
theorem kronPowerAux_def (y c : ℕ) :
    kronPowerAux y c = y.rec c fun _ ih ↦ kronCol2 ih c :=
  rfl

/-- Base equation `K(0, c) = c`. -/
@[simp]
theorem kronPowerAux_zero (c : ℕ) : kronPowerAux 0 c = c :=
  rfl

/-- Step equation `K(y + 1, c) = Col₂(K(y, c), c)`. -/
@[simp]
theorem kronPowerAux_succ (y c : ℕ) :
    kronPowerAux (y + 1) c = kronCol2 (kronPowerAux y c) c :=
  rfl

/-- Composition of `kronPowerAux` with primitive recursive functions is primitive recursive. -/
theorem primrec_kronPowerAux {α : Type*} [Primcodable α] {y c : α → ℕ}
    (hy : Primrec y) (hc : Primrec c) :
    Primrec fun a ↦ kronPowerAux (y a) (c a) := by
  refine primrec_natRec y c (fun a _ ih ↦ kronCol2 ih (c a)) hy hc ?_
  exact primrec_kronCol2 (Primrec.snd.comp Primrec.snd) (hc.comp Primrec.fst)

/-- Primitive recursive `n`-th Kronecker power `Kron(c, n) = K(n ∸ 1, c)` of an encoded channel
matrix `c`. -/
noncomputable def kronPower (c n : ℕ) : ℕ :=
  kronPowerAux (n - 1) c

/-- Definitional unfolding of `kronPower`. -/
theorem kronPower_def (c n : ℕ) :
    kronPower c n = kronPowerAux (n - 1) c :=
  rfl

/-- `kronPower` is binary primitive recursive. -/
theorem primrec₂_kronPower : Primrec₂ kronPower :=
  (primrec_kronPowerAux (Primrec.nat_sub.comp Primrec.snd (.const 1)) Primrec.fst).to₂

/-- `kronPower` as a binary primitive recursive tuple function. -/
theorem isPrimrecTuple_kronPower :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (kronPower (p 0) (p 1)) :=
  isPrimrecTuple_iff_primrec.2
    ⟨_, primrec₂_kronPower.comp (Primrec.fin_app.comp .id (.const 0))
      (Primrec.fin_app.comp .id (.const 1)), fun _ ↦ rfl⟩

/-! ### Correctness of `kronCol2` and `kronPower` -/

private lemma kronRow1_eq_encodeTuple (c₁ c₂ i₁ i₂ j₁ : ℕ) :
    kronRow1 c₁ c₂ i₁ i₂ j₁ =
      classicalPrimeEncoding.encodeTuple
        (fun j₂ : Fin (columnNumber c₂) ↦ kronProdEntry c₁ c₂ i₁ i₂ j₁ (j₂.1 + 1)) := by
  rw [kronRow1_def, kronR1_def, rec_app_eq_encodeSeq_ofFn, classicalPrimeEncoding.encodeTuple_def]

private lemma kronRow2_eq_encodeTuple (c₁ c₂ i₁ i₂ : ℕ) :
    kronRow2 c₁ c₂ i₁ i₂ =
      classicalPrimeEncoding.encodeTuple
        (fun j : Fin (columnNumber c₁ * columnNumber c₂) ↦
          kronProdEntry c₁ c₂ i₁ i₂ (j.1 / columnNumber c₂ + 1) (j.1 % columnNumber c₂ + 1)) := by
  rw [kronRow2_def, kronR2_def, rec_concat_eq_encodeSeq_ofFn
    (columnNumber c₁) (columnNumber c₂) (fun r ↦ kronRow1 c₁ c₂ i₁ i₂ r)
    (fun j₁ j₂ ↦ kronProdEntry c₁ c₂ i₁ i₂ (j₁ + 1) (j₂ + 1))
    (fun r ↦ by rw [kronRow1_eq_encodeTuple, classicalPrimeEncoding.encodeTuple_def]),
    classicalPrimeEncoding.encodeTuple_def]

private lemma kronCol1_eq_encodeTuple (c₁ c₂ i₁ : ℕ) :
    kronCol1 c₁ c₂ i₁ =
      classicalPrimeEncoding.encodeTuple
        (fun i₂ : Fin (rowNumber c₂) ↦ kronRow2 c₁ c₂ i₁ (i₂.1 + 1)) := by
  rw [kronCol1_def, kronC1_def, rec_app_eq_encodeSeq_ofFn, classicalPrimeEncoding.encodeTuple_def]

private lemma kronCol2_eq_encodeTuple (c₁ c₂ : ℕ) :
    kronCol2 c₁ c₂ =
      classicalPrimeEncoding.encodeTuple
        (fun i : Fin (rowNumber c₁ * rowNumber c₂) ↦
          kronRow2 c₁ c₂ (i.1 / rowNumber c₂ + 1) (i.1 % rowNumber c₂ + 1)) := by
  rw [kronCol2_def, kronC2_def, rec_concat_eq_encodeSeq_ofFn
    (rowNumber c₁) (rowNumber c₂) (fun r ↦ kronCol1 c₁ c₂ r)
    (fun i₁ i₂ ↦ kronRow2 c₁ c₂ (i₁ + 1) (i₂ + 1))
    (fun r ↦ by rw [kronCol1_eq_encodeTuple, classicalPrimeEncoding.encodeTuple_def]),
    classicalPrimeEncoding.encodeTuple_def]

/-- Exact entry formula for `kronCol2 c₁ c₂` at mixed-radix indices `(i₁ * M₂ + i₂ + 1,
j₁ * N₂ + j₂ + 1)`. -/
theorem element_kronCol2_eq {c₁ c₂ M₁ N₁ M₂ N₂ : ℕ}
    (hc₁ : isChannelCode c₁ M₁ N₁) (hc₂ : isChannelCode c₂ M₂ N₂)
    (i₁ : Fin M₁) (i₂ : Fin M₂) (j₁ : Fin N₁) (j₂ : Fin N₂) :
    element (kronCol2 c₁ c₂) (i₁.1 * M₂ + i₂.1 + 1) (j₁.1 * N₂ + j₂.1 + 1) =
      kronProdEntry c₁ c₂ (i₁.1 + 1) (i₂.1 + 1) (j₁.1 + 1) (j₂.1 + 1) := by
  have hr₁ : rowNumber c₁ = M₁ := rowNumber_of_isChannelCode hc₁
  have hr₂ : rowNumber c₂ = M₂ := rowNumber_of_isChannelCode hc₂
  have hc₁' : columnNumber c₁ = N₁ := columnNumber_of_isChannelCode hc₁
  have hc₂' : columnNumber c₂ = N₂ := columnNumber_of_isChannelCode hc₂
  have hi_lt : i₁.1 * M₂ + i₂.1 < rowNumber c₁ * rowNumber c₂ := by
    rw [hr₁, hr₂]
    exact mul_add_lt_mul i₁.2 i₂.2
  have hj_lt : j₁.1 * N₂ + j₂.1 < columnNumber c₁ * columnNumber c₂ := by
    rw [hc₁', hc₂']
    exact mul_add_lt_mul j₁.2 j₂.2
  rw [element_def, classicalPrimeEncoding.proj₂_def, Nat.add_sub_cancel, Nat.add_sub_cancel,
    kronCol2_eq_encodeTuple]
  have hrow : classicalPrimeEncoding.proj
      (classicalPrimeEncoding.encodeTuple
        (fun i : Fin (rowNumber c₁ * rowNumber c₂) ↦
          kronRow2 c₁ c₂ (i.1 / rowNumber c₂ + 1) (i.1 % rowNumber c₂ + 1)))
      (i₁.1 * M₂ + i₂.1) =
      kronRow2 c₁ c₂ (i₁.1 + 1) (i₂.1 + 1) := by
    have hp := classicalPrimeEncoding.proj_encodeTuple
      (fun i : Fin (rowNumber c₁ * rowNumber c₂) ↦
        kronRow2 c₁ c₂ (i.1 / rowNumber c₂ + 1) (i.1 % rowNumber c₂ + 1))
      ⟨i₁.1 * M₂ + i₂.1, hi_lt⟩
    have hidiv : (i₁.1 * M₂ + i₂.1) / rowNumber c₂ = i₁.1 := by
      rw [hr₂, mul_comm i₁.1 M₂, Nat.mul_add_div hc₂.1, Nat.div_eq_of_lt i₂.2, Nat.add_zero]
    have himod : (i₁.1 * M₂ + i₂.1) % rowNumber c₂ = i₂.1 := by
      rw [hr₂, mul_comm i₁.1 M₂, Nat.mul_add_mod, Nat.mod_eq_of_lt i₂.2]
    simpa [hidiv, himod] using hp
  rw [hrow, kronRow2_eq_encodeTuple]
  have hcol := classicalPrimeEncoding.proj_encodeTuple
    (fun j : Fin (columnNumber c₁ * columnNumber c₂) ↦
      kronProdEntry c₁ c₂ (i₁.1 + 1) (i₂.1 + 1)
        (j.1 / columnNumber c₂ + 1) (j.1 % columnNumber c₂ + 1))
    ⟨j₁.1 * N₂ + j₂.1, hj_lt⟩
  have hjdiv : (j₁.1 * N₂ + j₂.1) / columnNumber c₂ = j₁.1 := by
    rw [hc₂', mul_comm j₁.1 N₂, Nat.mul_add_div hc₂.2.1, Nat.div_eq_of_lt j₂.2, Nat.add_zero]
  have hjmod : (j₁.1 * N₂ + j₂.1) % columnNumber c₂ = j₂.1 := by
    rw [hc₂', mul_comm j₁.1 N₂, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.2]
  simpa [hjdiv, hjmod] using hcol

/-- Every entry of `kronCol2 c₁ c₂` on valid channel codes `c₁`, `c₂` is a computable real code
whose decoded value is the product of the corresponding entries of `c₁` and `c₂`. -/
theorem element_kronCol2_spec {c₁ c₂ M₁ N₁ M₂ N₂ : ℕ}
    (hc₁ : isChannelCode c₁ M₁ N₁) (hc₂ : isChannelCode c₂ M₂ N₂)
    (i₁ : Fin M₁) (i₂ : Fin M₂) (j₁ : Fin N₁) (j₂ : Fin N₂) :
    isCom (element (kronCol2 c₁ c₂) (i₁.1 * M₂ + i₂.1 + 1) (j₁.1 * N₂ + j₂.1 + 1)) ∧
      comVal (element (kronCol2 c₁ c₂) (i₁.1 * M₂ + i₂.1 + 1) (j₁.1 * N₂ + j₂.1 + 1)) =
        comVal (element c₁ (i₁.1 + 1) (j₁.1 + 1)) *
          comVal (element c₂ (i₂.1 + 1) (j₂.1 + 1)) := by
  rw [element_kronCol2_eq hc₁ hc₂ i₁ i₂ j₁ j₂, kronProdEntry_def]
  have h1 := isCom_element_of_isChannelCode hc₁ i₁ j₁
  have h2 := isCom_element_of_isChannelCode hc₂ i₂ j₂
  exact ⟨isCom_comMul h1 h2, comVal_comMul h1 h2⟩

/-- The Kronecker product `kronCol2 c₁ c₂` of an `M₁ × N₁` channel code and an `M₂ × N₂` channel
code is a valid `(M₁ * M₂) × (N₁ * N₂)` channel code. -/
theorem isChannelCode_kronCol2 {c₁ c₂ M₁ N₁ M₂ N₂ : ℕ}
    (hc₁ : isChannelCode c₁ M₁ N₁) (hc₂ : isChannelCode c₂ M₂ N₂) :
    isChannelCode (kronCol2 c₁ c₂) (M₁ * M₂) (N₁ * N₂) := by
  have hr₁ : rowNumber c₁ = M₁ := rowNumber_of_isChannelCode hc₁
  have hr₂ : rowNumber c₂ = M₂ := rowNumber_of_isChannelCode hc₂
  have hc₁' : columnNumber c₁ = N₁ := columnNumber_of_isChannelCode hc₁
  have hc₂' : columnNumber c₂ = N₂ := columnNumber_of_isChannelCode hc₂
  have hM_pos : 0 < M₁ * M₂ := Nat.mul_pos hc₁.1 hc₂.1
  have hN_pos : 0 < N₁ * N₂ := Nat.mul_pos hc₁.2.1 hc₂.2.1
  let fRow : Fin (rowNumber c₁ * rowNumber c₂) → ℕ := fun i ↦
    kronRow2 c₁ c₂ (i.1 / rowNumber c₂ + 1) (i.1 % rowNumber c₂ + 1)
  have hkron_eq : kronCol2 c₁ c₂ = classicalPrimeEncoding.encodeTuple fRow :=
    kronCol2_eq_encodeTuple c₁ c₂
  refine ⟨hM_pos, hN_pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hkron_eq]
    exact classicalPrimeEncoding.seq_encodeTuple fRow
  · rw [hkron_eq, classicalPrimeEncoding.lh_encodeTuple, hr₁, hr₂]
  · intro i
    have hi_lt : i.1 < rowNumber c₁ * rowNumber c₂ := by simp [hr₁, hr₂]
    rw [hkron_eq]
    have hproj : classicalPrimeEncoding.proj (classicalPrimeEncoding.encodeTuple fRow) i.1 =
        fRow ⟨i.1, hi_lt⟩ := by
      simpa using classicalPrimeEncoding.proj_encodeTuple fRow ⟨i.1, hi_lt⟩
    rw [hproj]
    dsimp only [fRow]
    rw [kronRow2_eq_encodeTuple]
    refine ⟨classicalPrimeEncoding.seq_encodeTuple _, ?_⟩
    rw [classicalPrimeEncoding.lh_encodeTuple, hc₁', hc₂']
  · intro i j
    let i₁ : Fin M₁ := ⟨i.1 / M₂, Nat.div_lt_of_lt_mul (by simp [mul_comm])⟩
    let i₂ : Fin M₂ := ⟨i.1 % M₂, Nat.mod_lt _ hc₂.1⟩
    let j₁ : Fin N₁ := ⟨j.1 / N₂, Nat.div_lt_of_lt_mul (by simp [mul_comm])⟩
    let j₂ : Fin N₂ := ⟨j.1 % N₂, Nat.mod_lt _ hc₂.2.1⟩
    have hi_eq : i₁.1 * M₂ + i₂.1 = i.1 := Nat.div_add_mod' i.1 M₂
    have hj_eq : j₁.1 * N₂ + j₂.1 = j.1 := Nat.div_add_mod' j.1 N₂
    obtain ⟨hcom, hval⟩ := element_kronCol2_spec hc₁ hc₂ i₁ i₂ j₁ j₂
    rw [hi_eq, hj_eq] at hcom hval
    refine ⟨hcom, ?_, ?_⟩
    · rw [hval]
      exact mul_nonneg (comVal_element_nonneg_of_isChannelCode hc₁ i₁ j₁)
        (comVal_element_nonneg_of_isChannelCode hc₂ i₂ j₂)
    · rw [hval]
      calc comVal (element c₁ (i₁.1 + 1) (j₁.1 + 1)) *
            comVal (element c₂ (i₂.1 + 1) (j₂.1 + 1))
          ≤ 1 * 1 := mul_le_mul (comVal_element_le_one_of_isChannelCode hc₁ i₁ j₁)
            (comVal_element_le_one_of_isChannelCode hc₂ i₂ j₂)
            (comVal_element_nonneg_of_isChannelCode hc₂ i₂ j₂) zero_le_one
        _ = 1 := mul_one 1
  · intro i
    let i₁ : Fin M₁ := ⟨i.1 / M₂, Nat.div_lt_of_lt_mul (by simp [mul_comm])⟩
    let i₂ : Fin M₂ := ⟨i.1 % M₂, Nat.mod_lt _ hc₂.1⟩
    have hi_eq : i₁.1 * M₂ + i₂.1 = i.1 := Nat.div_add_mod' i.1 M₂
    have hsum : (∑ j : Fin (N₁ * N₂), comVal (element (kronCol2 c₁ c₂) (i.1 + 1) (j.1 + 1))) =
        ∑ p : Fin N₁ × Fin N₂,
          comVal (element c₁ (i₁.1 + 1) (p.1.1 + 1)) *
            comVal (element c₂ (i₂.1 + 1) (p.2.1 + 1)) := by
      rw [← finProdFinEquiv.sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      obtain ⟨_, hval⟩ := element_kronCol2_spec hc₁ hc₂ i₁ i₂ p.1 p.2
      have hidx : (finProdFinEquiv p).1 = p.1.1 * N₂ + p.2.1 := by
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
        ring
      rw [hidx, ← hi_eq, hval]
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_comVal_element_of_isChannelCode hc₂ i₂, mul_one,
      sum_comVal_element_of_isChannelCode hc₁ i₁]

private lemma kronPowerAux_spec {M N cH : ℕ}
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (hW : IsCodeOfChannel cH W) :
    ∀ k : ℕ,
      isChannelCode (kronPowerAux k cH) (M ^ (k + 1)) (N ^ (k + 1)) ∧
        ∀ (idxX : Fin (M ^ (k + 1))) (idxY : Fin (N ^ (k + 1))),
          isCom (element (kronPowerAux k cH) (idxX.1 + 1) (idxY.1 + 1)) ∧
            comVal (element (kronPowerAux k cH) (idxX.1 + 1) (idxY.1 + 1)) =
              flatDmcExtend (k + 1) W idxX idxY
  | 0 => by
    have hM1 : M ^ 1 = M := pow_one M
    have hN1 : N ^ 1 = N := pow_one N
    refine ⟨?_, ?_⟩
    · simpa [kronPowerAux_zero, hM1, hN1] using hW.1
    · intro idxX idxY
      let i : Fin M := castFin hM1 idxX
      let j : Fin N := castFin hN1 idxY
      have hX_eq : idxX = ⟨i.1, by simp [i.2]⟩ := Fin.ext rfl
      have hY_eq : idxY = ⟨j.1, by simp [j.2]⟩ := Fin.ext rfl
      rw [kronPowerAux_zero, hX_eq, hY_eq, flatDmcExtend_one]
      exact ⟨hW.isCom_element i j, hW.comVal_element i j⟩
  | k + 1 => by
    obtain ⟨ihCode, ihEl⟩ := kronPowerAux_spec hW k
    have hMpow : M ^ (k + 1) * M = M ^ (k + 2) := (pow_succ M (k + 1)).symm
    have hNpow : N ^ (k + 1) * N = N ^ (k + 2) := (pow_succ N (k + 1)).symm
    refine ⟨?_, ?_⟩
    · rw [kronPowerAux_succ, ← hMpow, ← hNpow]
      exact isChannelCode_kronCol2 ihCode hW.1
    · intro idxX idxY
      have hX_mul : idxX.1 < M ^ (k + 1) * M := by rw [hMpow]; exact idxX.2
      have hY_mul : idxY.1 < N ^ (k + 1) * N := by rw [hNpow]; exact idxY.2
      let i₁ : Fin (M ^ (k + 1)) :=
        ⟨idxX.1 / M, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hX_mul)⟩
      let i₂ : Fin M := ⟨idxX.1 % M, Nat.mod_lt _ hW.1.1⟩
      let j₁ : Fin (N ^ (k + 1)) :=
        ⟨idxY.1 / N, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hY_mul)⟩
      let j₂ : Fin N := ⟨idxY.1 % N, Nat.mod_lt _ hW.1.2.1⟩
      have hi_eq : i₁.1 * M + i₂.1 = idxX.1 := Nat.div_add_mod' idxX.1 M
      have hj_eq : j₁.1 * N + j₂.1 = idxY.1 := Nat.div_add_mod' idxY.1 N
      obtain ⟨hcom, hval⟩ := element_kronCol2_spec ihCode hW.1 i₁ i₂ j₁ j₂
      rw [hi_eq, hj_eq] at hcom hval
      rw [kronPowerAux_succ]
      refine ⟨hcom, ?_⟩
      rw [hval, (ihEl i₁ j₁).2, hW.comVal_element i₂ j₂]
      have hX_fin : idxX = ⟨i₁.1 * M + i₂.1, mul_add_lt_pow_succ i₁.2 i₂.2⟩ := Fin.ext hi_eq.symm
      have hY_fin : idxY = ⟨j₁.1 * N + j₂.1, mul_add_lt_pow_succ j₁.2 j₂.2⟩ := Fin.ext hj_eq.symm
      rw [hX_fin, hY_fin, flatDmcExtend_succ]

/-- For every `n > 0` and channel encoding `IsCodeOfChannel cH W`, `kronPower cH n` is a valid
`(M ^ n) × (N ^ n)` channel code whose `(idxX + 1, idxY + 1)` entry is a computable real code
of `flatDmcExtend n W idxX idxY`. -/
theorem kronPower_spec {M N n cH : ℕ} (hn : 0 < n)
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (hW : IsCodeOfChannel cH W) :
    isChannelCode (kronPower cH n) (M ^ n) (N ^ n) ∧
      ∀ (idxX : Fin (M ^ n)) (idxY : Fin (N ^ n)),
        isCom (element (kronPower cH n) (idxX.1 + 1) (idxY.1 + 1)) ∧
          comVal (element (kronPower cH n) (idxX.1 + 1) (idxY.1 + 1)) =
            flatDmcExtend n W idxX idxY := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨k, rfl⟩
  simpa [kronPower_def] using kronPowerAux_spec hW k

/-! ### Transition probability entry `P` and block error evaluators `Λ₁, Λ₂, Λ₃, Λ` -/

/-- Transition probability entry `P(c_C, c_H, i, j) = Element(Kron(c_H, CodeLength(c_C)), i, j)`
from the `i`-th input word to the `j`-th output word. -/
noncomputable def probEntry (cC cH i j : ℕ) : ℕ :=
  element (kronPower cH (codeLength cC)) i j

/-- Definitional unfolding of `probEntry`. -/
theorem probEntry_def (cC cH i j : ℕ) :
    probEntry cC cH i j = element (kronPower cH (codeLength cC)) i j :=
  rfl

/-- Composition of `probEntry` with primitive recursive functions is primitive recursive. -/
theorem primrec_probEntry {α : Type*} [Primcodable α] {cC cH i j : α → ℕ}
    (hcC : Primrec cC) (hcH : Primrec cH) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a ↦ probEntry (cC a) (cH a) (i a) (j a) :=
  primrec_element
    (primrec₂_kronPower.comp hcH (primrec_codeLength.comp hcC)) hi hj

/-- `probEntry` as a 4-ary primitive recursive tuple function. -/
theorem isPrimrecTuple_probEntry :
    IsPrimrecTuple fun z : Fin 4 → ℕ ↦ Part.some (probEntry (z 0) (z 1) (z 2) (z 3)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, primrec_probEntry
    (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1))
    (Primrec.fin_app.comp .id (.const 2)) (Primrec.fin_app.comp .id (.const 3)), fun _ ↦ rfl⟩

/-- On any block code encoding `codeC C` (`m > 0`, `n > 0`) and channel encoding `cH`,
`probEntry (codeC C) cH (idxX + 1) (idxY + 1)` decodes to `flatDmcExtend n W idxX idxY`. -/
theorem probEntry_codeC {M N n m cH : ℕ} (hm : 0 < m) (hn : 0 < n)
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (hW : IsCodeOfChannel cH W)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m)
    (idxX : Fin (M ^ n)) (idxY : Fin (N ^ n)) :
    isCom (probEntry (codeC C) cH (idxX.1 + 1) (idxY.1 + 1)) ∧
      comVal (probEntry (codeC C) cH (idxX.1 + 1) (idxY.1 + 1)) =
        flatDmcExtend n W idxX idxY := by
  rw [probEntry_def, codeLength_codeC hm C]
  exact (kronPower_spec hn hW).2 idxX idxY

/-- Auxiliary primitive recursion `Λ₁(i, c_C, c_H, d)` summing the first `i` error probabilities
for message `d` (1-based). -/
noncomputable def lambda1 (i cC cH d : ℕ) : ℕ :=
  i.rec comZeroCode fun r ih ↦
    comAdd ih
      (if classicalPrimeEncoding.proj₂ cC 1 (r + 1 - 1) ≠ d then
        probEntry cC cH
          (lexOrder (classicalPrimeEncoding.proj₂ cC 0 (d - 1)) (rowNumber cH)) (r + 1)
      else comZeroCode)

/-- Definitional unfolding of `lambda1`. -/
theorem lambda1_def (i cC cH d : ℕ) :
    lambda1 i cC cH d =
      i.rec comZeroCode fun r ih ↦
        comAdd ih
          (if classicalPrimeEncoding.proj₂ cC 1 (r + 1 - 1) ≠ d then
            probEntry cC cH
              (lexOrder (classicalPrimeEncoding.proj₂ cC 0 (d - 1)) (rowNumber cH)) (r + 1)
          else comZeroCode) :=
  rfl

/-- Base equation `Λ₁(0, c_C, c_H, d) = c_{0, ℝ_c}`. -/
@[simp]
theorem lambda1_zero (cC cH d : ℕ) : lambda1 0 cC cH d = comZeroCode :=
  rfl

/-- Step equation for `lambda1 (i + 1) ...`. -/
@[simp]
theorem lambda1_succ (i cC cH d : ℕ) :
    lambda1 (i + 1) cC cH d =
      comAdd (lambda1 i cC cH d)
        (if classicalPrimeEncoding.proj₂ cC 1 (i + 1 - 1) ≠ d then
          probEntry cC cH
            (lexOrder (classicalPrimeEncoding.proj₂ cC 0 (d - 1)) (rowNumber cH)) (i + 1)
        else comZeroCode) :=
  rfl

private lemma primrec_fin_lambda {α : Type*} [Primcodable α] {n : ℕ}
    {f : α → Fin n → ℕ} (hf : ∀ i, Primrec fun a ↦ f a i) : Primrec f :=
  Primrec.fin_curry.2 ((Primrec.fin_curry₁.2 hf).swap)

/-- Composition of `lambda1` with primitive recursive functions is primitive recursive. -/
theorem primrec_lambda1 {α : Type*} [Primcodable α] {i cC cH d : α → ℕ}
    (hi : Primrec i) (hcC : Primrec cC) (hcH : Primrec cH) (hd : Primrec d) :
    Primrec fun a ↦ lambda1 (i a) (cC a) (cH a) (d a) := by
  refine primrec_natRec i (fun _ ↦ comZeroCode)
    (fun a r ih ↦ comAdd ih
      (if classicalPrimeEncoding.proj₂ (cC a) 1 (r + 1 - 1) ≠ d a then
        probEntry (cC a) (cH a)
          (lexOrder (classicalPrimeEncoding.proj₂ (cC a) 0 (d a - 1)) (rowNumber (cH a))) (r + 1)
      else comZeroCode))
    hi (Primrec.const comZeroCode) ?_
  have hcond : PrimrecPred fun z : α × ℕ × ℕ ↦
      errCondW (cC z.1) (z.2.1 + 1) (d z.1) :=
    primrecPred_errCondW.comp
      (primrec_fin_lambda
        (f := fun z : α × ℕ × ℕ ↦
          Fin.cons (cC z.1) (Fin.cons (z.2.1 + 1) (Fin.cons (d z.1) Fin.elim0)))
        fun k ↦ by
          fin_cases k
          · exact hcC.comp Primrec.fst
          · exact Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
          · exact hd.comp Primrec.fst)
  have hword : Primrec fun z : α × ℕ × ℕ ↦
      classicalPrimeEncoding.proj₂ (cC z.1) 0 (d z.1 - 1) :=
    classicalPrimeEncoding.primrec_proj₂ (hcC.comp Primrec.fst) (.const 0)
      (Primrec.nat_sub.comp (hd.comp Primrec.fst) (.const 1))
  have hlo : Primrec fun z : α × ℕ × ℕ ↦
      lexOrder (classicalPrimeEncoding.proj₂ (cC z.1) 0 (d z.1 - 1)) (rowNumber (cH z.1)) :=
    primrec₂_lexOrder.comp hword (primrec_rowNumber.comp (hcH.comp Primrec.fst))
  have hprob : Primrec fun z : α × ℕ × ℕ ↦
      probEntry (cC z.1) (cH z.1)
        (lexOrder (classicalPrimeEncoding.proj₂ (cC z.1) 0 (d z.1 - 1)) (rowNumber (cH z.1)))
        (z.2.1 + 1) :=
    primrec_probEntry (hcC.comp Primrec.fst) (hcH.comp Primrec.fst) hlo
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
  exact primrec_comAdd₂ (Primrec.snd.comp Primrec.snd)
    (Primrec.ite hcond hprob (Primrec.const comZeroCode))

private lemma lexOrder_proj₂_codeC {M N n m : ℕ}
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) (d₀ : Fin m) :
    lexOrder (classicalPrimeEncoding.proj₂ (codeC C) 0 d₀.1) M =
      (lexWordEquiv M n (C.encoder d₀)).1 + 1 := by
  rw [classicalPrimeEncoding.proj₂_def]
  have hp0 : classicalPrimeEncoding.proj (codeC C) 0 = codeE C :=
    classicalPrimeEncoding.proj_encodeTuple
      (Fin.cons (codeE C) (Fin.cons (codeD C) Fin.elim0)) 0
  have hp0d : classicalPrimeEncoding.proj (codeE C) d₀.1 =
      classicalPrimeEncoding.encodeTuple (fun j : Fin n ↦ (C.encoder d₀ j).1 + 1) := by
    simp [codeE_def]
  rw [hp0, hp0d, lexOrder_encodeTuple]

section ErrorRecurrence

attribute [local irreducible] comZeroCode comAdd comMul comMax

private lemma lambda1_codeC_le {M N n m cH : ℕ} (hm : 0 < m) (hn : 0 < n)
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (hW : IsCodeOfChannel cH W)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) (d₀ : Fin m) :
    ∀ k ≤ N ^ n,
      isCom (lambda1 k (codeC C) cH (d₀.1 + 1)) ∧
        comVal (lambda1 k (codeC C) cH (d₀.1 + 1)) =
          ∑ r ∈ Finset.range k,
            if h : r < N ^ n then
              (if C.decoder ((lexWordEquiv N n).symm ⟨r, h⟩) ≠ d₀ then
                flatDmcExtend n W (lexWordEquiv M n (C.encoder d₀)) ⟨r, h⟩
              else 0)
            else 0
  | 0, _ => ⟨isCodeOfComputable_comZeroCode.isCom,
      by simp only [lambda1_zero, comVal_comZeroCode, Finset.range_zero, Finset.sum_empty]⟩
  | k + 1, hk => by
    have hk_lt : k < N ^ n := Nat.lt_of_succ_le hk
    obtain ⟨ihCom, ihVal⟩ := lambda1_codeC_le hm hn hW C d₀ k (Nat.le_of_lt hk_lt)
    let fk : Fin (N ^ n) := ⟨k, hk_lt⟩
    have hidx : lexOrder (classicalPrimeEncoding.proj₂ (codeC C) 0 (d₀.1 + 1 - 1))
        (rowNumber cH) = (lexWordEquiv M n (C.encoder d₀)).1 + 1 := by
      rw [Nat.add_sub_cancel, hW.rowNumber_eq, lexOrder_proj₂_codeC]
    obtain ⟨hpCom, hpVal⟩ := probEntry_codeC hm hn hW C (lexWordEquiv M n (C.encoder d₀)) fk
    have herr : errCondW (codeC C) (k + 1) (d₀.1 + 1) ↔
        C.decoder ((lexWordEquiv N n).symm fk) ≠ d₀ :=
      errCondW_codeC_fin fk d₀ C
    have hterm :
        isCom (if classicalPrimeEncoding.proj₂ (codeC C) 1 (k + 1 - 1) ≠ d₀.1 + 1 then
            probEntry (codeC C) cH
              (lexOrder (classicalPrimeEncoding.proj₂ (codeC C) 0 (d₀.1 + 1 - 1))
                (rowNumber cH)) (k + 1)
          else comZeroCode) ∧
          comVal (if classicalPrimeEncoding.proj₂ (codeC C) 1 (k + 1 - 1) ≠ d₀.1 + 1 then
            probEntry (codeC C) cH
              (lexOrder (classicalPrimeEncoding.proj₂ (codeC C) 0 (d₀.1 + 1 - 1))
                (rowNumber cH)) (k + 1)
          else comZeroCode) =
            if h : k < N ^ n then
              (if C.decoder ((lexWordEquiv N n).symm ⟨k, h⟩) ≠ d₀ then
                flatDmcExtend n W (lexWordEquiv M n (C.encoder d₀)) ⟨k, h⟩
              else 0)
            else 0 := by
      rw [hidx]
      by_cases hc : errCondW (codeC C) (k + 1) (d₀.1 + 1)
      · have hc' : classicalPrimeEncoding.proj₂ (codeC C) 1 (k + 1 - 1) ≠ d₀.1 + 1 := hc
        have hd : C.decoder ((lexWordEquiv N n).symm fk) ≠ d₀ := herr.1 hc
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc' hnot),
          dite_eq_left hk_lt, ite_eq_left_iff.mpr (fun hnot ↦ absurd hd hnot)]
        exact ⟨hpCom, hpVal⟩
      · have hc' : ¬ classicalPrimeEncoding.proj₂ (codeC C) 1 (k + 1 - 1) ≠ d₀.1 + 1 := hc
        have hd : ¬ C.decoder ((lexWordEquiv N n).symm fk) ≠ d₀ := mt herr.2 hc
        rw [ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos hc'),
          dite_eq_left hk_lt, ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos hd)]
        exact ⟨isCodeOfComputable_comZeroCode.isCom, comVal_comZeroCode⟩
    rw [lambda1_succ, Finset.sum_range_succ, ← ihVal, ← hterm.2]
    exact ⟨isCom_comAdd ihCom hterm.1, comVal_comAdd ihCom hterm.1⟩

/-- Message error probability evaluator `Λ₂(c_C, c_H, d) = Λ₁(ColumnNumber(c_H)^CodeLength(c_C),
c_C, c_H, d)`. -/
noncomputable def lambda2 (cC cH d : ℕ) : ℕ :=
  lambda1 (columnNumber cH ^ codeLength cC) cC cH d

/-- Definitional unfolding of `lambda2`. -/
theorem lambda2_def (cC cH d : ℕ) :
    lambda2 cC cH d = lambda1 (columnNumber cH ^ codeLength cC) cC cH d :=
  rfl

/-- Composition of `lambda2` with primitive recursive functions is primitive recursive. -/
theorem primrec_lambda2 {α : Type*} [Primcodable α] {cC cH d : α → ℕ}
    (hcC : Primrec cC) (hcH : Primrec cH) (hd : Primrec d) :
    Primrec fun a ↦ lambda2 (cC a) (cH a) (d a) :=
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  primrec_lambda1
    (hpow.comp (primrec_columnNumber.comp hcH) (primrec_codeLength.comp hcC)) hcC hcH hd

/-- On any block code encoding `codeC C` (`m > 0`, `n > 0`) and channel encoding `cH`,
`lambda2 (codeC C) cH (d₀ + 1)` decodes to `InformationTheory.codeWordError W C d₀`. -/
theorem lambda2_codeC {M N n m cH : ℕ} (hm : 0 < m) (hn : 0 < n)
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (hW : IsCodeOfChannel cH W)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) (d₀ : Fin m) :
    isCom (lambda2 (codeC C) cH (d₀.1 + 1)) ∧
      comVal (lambda2 (codeC C) cH (d₀.1 + 1)) = InformationTheory.codeWordError W C d₀ := by
  rw [lambda2_def, hW.columnNumber_eq, codeLength_codeC hm C]
  obtain ⟨hcom, hval⟩ := lambda1_codeC_le hm hn hW C d₀ (N ^ n) le_rfl
  exact ⟨hcom, hval.trans (codeWordError_eq_sum_range W C d₀).symm⟩

/-- Prefix-maximum block error evaluator `Λ₃(i, c_C, c_H)` computing the maximum of
`Λ₂(c_C, c_H, d)` over `1 ≤ d ≤ i`. -/
noncomputable def lambda3 (i cC cH : ℕ) : ℕ :=
  i.rec comZeroCode fun r ih ↦
    comMax ih (lambda2 cC cH (r + 1))

/-- Definitional unfolding of `lambda3`. -/
theorem lambda3_def (i cC cH : ℕ) :
    lambda3 i cC cH = i.rec comZeroCode fun r ih ↦ comMax ih (lambda2 cC cH (r + 1)) :=
  rfl

/-- Base equation `Λ₃(0, c_C, c_H) = c_{0, ℝ_c}`. -/
@[simp]
theorem lambda3_zero (cC cH : ℕ) : lambda3 0 cC cH = comZeroCode :=
  rfl

/-- Step equation for `lambda3 (i + 1) ...`. -/
@[simp]
theorem lambda3_succ (i cC cH : ℕ) :
    lambda3 (i + 1) cC cH = comMax (lambda3 i cC cH) (lambda2 cC cH (i + 1)) :=
  rfl

/-- Composition of `lambda3` with primitive recursive functions is primitive recursive. -/
theorem primrec_lambda3 {α : Type*} [Primcodable α] {i cC cH : α → ℕ}
    (hi : Primrec i) (hcC : Primrec cC) (hcH : Primrec cH) :
    Primrec fun a ↦ lambda3 (i a) (cC a) (cH a) := by
  refine primrec_natRec i (fun _ ↦ comZeroCode)
    (fun a r ih ↦ comMax ih (lambda2 (cC a) (cH a) (r + 1)))
    hi (Primrec.const comZeroCode) ?_
  exact primrec_comMax₂ (Primrec.snd.comp Primrec.snd)
    (primrec_lambda2 (hcC.comp Primrec.fst) (hcH.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))

private lemma lambda3_codeC_le {M N n m cH : ℕ} (hm : 0 < m) (hn : 0 < n)
    {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)} (hW : IsCodeOfChannel cH W)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    ∀ k ≤ m,
      isCom (lambda3 k (codeC C) cH) ∧
        comVal (lambda3 k (codeC C) cH) = maxCodeWordErrorPrefix W C k
  | 0, _ => ⟨isCodeOfComputable_comZeroCode.isCom,
      by simp only [lambda3_zero, comVal_comZeroCode, maxCodeWordErrorPrefix_zero]⟩
  | k + 1, hk => by
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    obtain ⟨ihCom, ihVal⟩ := lambda3_codeC_le hm hn hW C k (Nat.le_of_lt hk_lt)
    obtain ⟨h2Com, h2Val⟩ := lambda2_codeC hm hn hW C ⟨k, hk_lt⟩
    rw [lambda3_succ, maxCodeWordErrorPrefix_succ, dite_eq_left hk_lt]
    refine ⟨isCom_comMax ihCom h2Com, ?_⟩
    rw [comVal_comMax ihCom h2Com, ihVal, h2Val]

/-- Primitive recursive maximum block error evaluator
`Λ(c_C, c_H) = Λ₃(lh((c_C)_0), c_C, c_H)`. -/
noncomputable def lambdaMaxCode (cC cH : ℕ) : ℕ :=
  lambda3 (classicalPrimeEncoding.lh (classicalPrimeEncoding.proj cC 0)) cC cH

/-- Definitional unfolding of `lambdaMaxCode`. -/
theorem lambdaMaxCode_def (cC cH : ℕ) :
    lambdaMaxCode cC cH =
      lambda3 (classicalPrimeEncoding.lh (classicalPrimeEncoding.proj cC 0)) cC cH :=
  rfl

/-- `lambdaMaxCode` is binary primitive recursive. -/
theorem primrec₂_lambdaMaxCode : Primrec₂ lambdaMaxCode :=
  (primrec_lambda3
    (classicalPrimeEncoding.primrec_lh.comp
      (classicalPrimeEncoding.primrec_proj Primrec.fst (Primrec.const 0)))
    Primrec.fst Primrec.snd).to₂

/-- `lambdaMaxCode` as a binary primitive recursive tuple function. -/
theorem isPrimrecTuple_lambdaMaxCode :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (lambdaMaxCode (p 0) (p 1)) :=
  isPrimrecTuple_iff_primrec.2
    ⟨_, primrec₂_lambdaMaxCode.comp (Primrec.fin_app.comp .id (.const 0))
      (Primrec.fin_app.comp .id (.const 1)), fun _ ↦ rfl⟩

/-- Main correctness theorem for `lambdaMaxCode`: for any block code `C` (`0 < M`, `0 < N`,
`0 < m`, `0 < n`) and channel encoding `IsCodeOfChannel cH W`, `lambdaMaxCode (codeC C) cH`
is a computable real code of `InformationTheory.maxBlockError W C`. -/
theorem lambdaMaxCode_spec {M N n m cH : ℕ} (_hM : 0 < M) (_hN : 0 < N) (hm : 0 < m)
    (hn : 0 < n) {W : InformationTheory.DiscreteChannel (Fin M) (Fin N)}
    (hW : IsCodeOfChannel cH W)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    isCom (lambdaMaxCode (codeC C) cH) ∧
      comVal (lambdaMaxCode (codeC C) cH) = InformationTheory.maxBlockError W C := by
  rw [lambdaMaxCode_def]
  have hp0 : classicalPrimeEncoding.proj (codeC C) 0 = codeE C :=
    classicalPrimeEncoding.proj_encodeTuple
      (Fin.cons (codeE C) (Fin.cons (codeD C) Fin.elim0)) 0
  have hlh : classicalPrimeEncoding.lh (codeE C) = m := by
    simp [codeE_def]
  rw [hp0, hlh]
  obtain ⟨hcom, hval⟩ := lambda3_codeC_le hm hn hW C m le_rfl
  exact ⟨hcom, hval.trans (maxCodeWordErrorPrefix_eq_maxBlockError hm W C)⟩

end ErrorRecurrence

end Papers.arxiv_2511_01414
