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

public import Papers.arxiv_2511_01414.NormalFormPaper
public import Papers.arxiv_2511_01414.RationalsAndComputables

/-!
# Computable Real Encodings, Arithmetic Operations, and Undecidability

This module formalizes Section IV ("Computability Framework") of Gkekas, Mitsiou, Souldatos, and
Karagiannidis (`arXiv:2511.01414v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Gödel encodings of computable real numbers (`IsCodeOfComputable`, `isCom`, `comVal`)**:
  Definition 13, characterizing natural-number indices $u \in \mathbb{N}$ whose unary universal
  function $n \mapsto \varphi^1(u, n)$ outputs valid rational codes approximating a real number
  $\alpha \in \mathbb{R}_c$ within $2^{-n}$ at every step $n$, uniqueness of the decoded real
  value $\mathrm{com}(u)$, equivalence with `IsComputableReal`, and canonical zero and one codes
  `comZeroCode` and `comOneCode`.
- **Primitive recursive addition and multiplication (`comAdd`, `comMul`)**: Lemma 12,
  constructing binary primitive recursive index
  transformers $+_{\mathbb{R}_c}$ and $\cdot_{\mathbb{R}_c}$ via `comCode` and `kleeneS_paper`
  and proving preservation of `isCom` and `comVal`.
- **Undecidability of equality and ordering (`comEq`, `comLt`, `comRatLt`)**: Lemmas 13 and 14,
  proving that
  $=_{\mathbb{R}_c}$, $<_{\mathbb{R}_c}$, and $<_{\mathbb{R}_c, \mathbb{Q}}$ are not
  $\mu$-recursive by many-one reduction from the unary halting problem $\varphi^1(e, x)\downarrow$
  via monotone dyadic series approximations parameterized by $S^2_1$.
- **Primitive recursive maximum (`comMax`)**: Lemma 15, constructing the binary primitive
  recursive index transformer $\max_{\mathbb{R}_c}$ via `comCode` and `ratMax` and proving
  $\mathrm{com}(x \max_{\mathbb{R}_c} y) = \max\{\mathrm{com}(x), \mathrm{com}(y)\}$.

## Main declarations

- `IsCodeOfComputable`, `IsCodeOfComputable.unique`, `isCom`, `comVal`,
  `IsCodeOfComputable.comVal_eq`, `isCom_spec`, `isComputableReal_comVal`,
  `exists_isCom_comVal_eq`, `comOfRatCode`, `comZeroCode`, `comOneCode`: encoding and decoding of
  computable real numbers.
- `comAdd`, `primrec₂_comAdd`, `isPrimrecTuple_comAdd`, `isCom_comAdd`, `comVal_comAdd`,
  `comMul`, `primrec₂_comMul`, `isPrimrecTuple_comMul`, `isCom_comMul`, `comVal_comMul`:
  primitive recursive addition and multiplication on computable real codes.
- `haltingRel1`, `not_isMuRecRel_haltingRel1`, `comEq`, `not_isMuRecRel_comEq`, `comLt`,
  `not_isMuRecRel_comLt`, `comRatLt`, `not_isMuRecRel_comRatLt`: undecidability of equality and
  order relations on computable real codes.
- `comMax`, `primrec₂_comMax`, `isPrimrecTuple_comMax`, `isCom_comMax`, `comVal_comMax`:
  primitive recursive maximum operation on computable real codes.

## Source correspondence

From `main.tex` (`arXiv:2511.01414v2`), Section IV:
- Definition 13 (Encoding of Computables): `IsCodeOfComputable`, `isCom`, `comVal`,
  `IsCodeOfComputable.unique`, `IsCodeOfComputable.comVal_eq`, `isCom_spec`,
  `isComputableReal_comVal`, `exists_isCom_comVal_eq`, `comZeroCode`, `comOneCode`.
- Lemma 12: `comAdd`, `primrec₂_comAdd`,
  `isPrimrecTuple_comAdd`, `isCom_comAdd`, `comVal_comAdd`, `comMul`, `primrec₂_comMul`,
  `isPrimrecTuple_comMul`, `isCom_comMul`, `comVal_comMul`.
- Lemma 13: `comEq`, `not_isMuRecRel_comEq`,
  `comLt`, `not_isMuRecRel_comLt`.
- Lemma 14: `comRatLt`, `not_isMuRecRel_comRatLt`.
- Lemma 15 (Computable real maximum): `comMax`, `primrec₂_comMax`, `isPrimrecTuple_comMax`,
  `isCom_comMax`, `comVal_comMax`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_01414

attribute [local irreducible] universalRecFn ratAdd ratNeg ratMax

/-! ### Internal tuple and primitive-recursiveness helpers -/

private abbrev fcons {n : ℕ} (a : ℕ) (x : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cons a x

private lemma fin_eq_zero_or_succ {m : ℕ} (k : Fin (m + 1)) :
    k = 0 ∨ ∃ j : Fin m, k = j.succ := by
  induction k using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j => exact Or.inr ⟨j, rfl⟩

private lemma primrec_fin_lambda {α : Type*} [Primcodable α] {n : ℕ}
    {f : α → Fin n → ℕ} (hf : ∀ i, Primrec fun a ↦ f a i) : Primrec f :=
  Primrec.fin_curry.2 ((Primrec.fin_curry₁.2 hf).swap)

private lemma primrec_fcons (n : ℕ) : Primrec₂ (@fcons n) := by
  refine primrec_fin_lambda fun i ↦ ?_
  rcases fin_eq_zero_or_succ i with rfl | ⟨j, rfl⟩
  · exact Primrec.fst
  · dsimp only [fcons]
    simp only [Fin.cons_succ]
    exact Primrec.fin_app.comp Primrec.snd (.const j)

private lemma primrec_pair2 : Primrec fun p : ℕ × ℕ ↦ fcons p.1 (fcons p.2 Fin.elim0) :=
  (primrec_fcons 1).comp Primrec.fst
    ((primrec_fcons 0).comp Primrec.snd (Primrec.const Fin.elim0))

private lemma isPrimrecTuple_of_primrec₂Op {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (f (p 0) (p 1)) :=
  isPrimrecTuple_iff_primrec.2
    ⟨_, hf.comp (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1)),
      fun _ ↦ rfl⟩

private lemma primrec_encodeRat3 {α : Type*} [Primcodable α] {s n d : α → ℕ}
    (hs : Primrec s) (hn : Primrec n) (hd : Primrec d) :
    Primrec fun a ↦ encodeRatCode (s a) (n a) (d a) :=
  (primrec_encodeRatCode.comp ((hs.pair hn).pair hd)).of_eq fun _ ↦ rfl

/-! ### Encoding of computable real numbers (Definition 13) -/

/-- Predicate `IsCodeOfComputable u α` asserting that `u : ℕ` is a Gödel index of a recursive
rational approximation sequence for `α : ℝ`, i.e., for every `n : ℕ`, `φ¹(u, n)` converges to a
valid rational code `c` (`isRat c`) satisfying `|α - rat(c)| < 1 / 2^n`. -/
def IsCodeOfComputable (u : ℕ) (α : ℝ) : Prop :=
  ∀ n : ℕ, ∃ c ∈ universalRecFn 1 u (fun _ ↦ n), isRat c ∧ |α - (ratVal c : ℝ)| < (1 : ℝ) / (2 ^ n)

/-- Definitional unfolding of `IsCodeOfComputable`. -/
theorem isCodeOfComputable_def (u : ℕ) (α : ℝ) :
    IsCodeOfComputable u α =
      ∀ n : ℕ,
        ∃ c ∈ universalRecFn 1 u (fun _ ↦ n), isRat c ∧ |α - (ratVal c : ℝ)| < (1 : ℝ) / (2 ^ n) :=
  rfl

/-- Characterization of `IsCodeOfComputable`. -/
theorem isCodeOfComputable_iff (u : ℕ) (α : ℝ) :
    IsCodeOfComputable u α ↔
      ∀ n : ℕ,
        ∃ c ∈ universalRecFn 1 u (fun _ ↦ n), isRat c ∧ |α - (ratVal c : ℝ)| < (1 : ℝ) / (2 ^ n) :=
  Iff.rfl

private lemma one_div_two_pow_pos (n : ℕ) : (0 : ℝ) < (1 : ℝ) / (2 ^ n) := by
  positivity

private lemma one_div_two_pow_succ_add_self (n : ℕ) :
    (1 : ℝ) / (2 ^ (n + 1)) + (1 : ℝ) / (2 ^ (n + 1)) = (1 : ℝ) / (2 ^ n) := by
  rw [pow_succ']
  field_simp
  ring

private lemma abs_sub_lt_of_approx {α β q : ℝ} {δ : ℝ}
    (hα : |α - q| < δ) (hβ : |β - q| < δ) : |α - β| < δ + δ := by
  have htri : |α - β| ≤ |α - q| + |β - q| := by
    simpa [abs_sub_comm q β] using abs_sub_le α q β
  exact htri.trans_lt (add_lt_add hα hβ)

/-- A computable real index `u : ℕ` approximates at most one real number. -/
theorem IsCodeOfComputable.unique {u : ℕ} {α β : ℝ}
    (hα : IsCodeOfComputable u α) (hβ : IsCodeOfComputable u β) : α = β := by
  by_contra hne
  have habs_pos : 0 < |α - β| := abs_sub_pos.2 hne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2 : ℝ) / |α - β|) one_lt_two
  obtain ⟨c₁, hc₁, _, hb₁⟩ := hα n
  obtain ⟨c₂, hc₂, _, hb₂⟩ := hβ n
  obtain rfl : c₁ = c₂ := Part.mem_unique hc₁ hc₂
  have hlt : |α - β| < (2 : ℝ) / (2 ^ n) := by
    have h1 := abs_sub_lt_of_approx hb₁ hb₂
    have h2 : (1 : ℝ) / (2 ^ n) + (1 : ℝ) / (2 ^ n) = (2 : ℝ) / (2 ^ n) := by ring
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv : (2 : ℝ) / (2 ^ n) < |α - β| := by
    rw [div_lt_iff₀ hpow_pos]
    rw [div_lt_iff₀ habs_pos] at hn
    linarith
  linarith

/-- Domain predicate `isCom(u)` recognizing natural numbers `u : ℕ` that encode some computable
real number. -/
def isCom (u : ℕ) : Prop :=
  ∃ α : ℝ, IsCodeOfComputable u α

/-- Definitional unfolding of `isCom`. -/
theorem isCom_def (u : ℕ) : isCom u = (∃ α : ℝ, IsCodeOfComputable u α) :=
  rfl

/-- Characterization of `isCom`. -/
@[simp, grind =]
theorem isCom_iff (u : ℕ) : isCom u ↔ ∃ α : ℝ, IsCodeOfComputable u α :=
  Iff.rfl

/-- Decoding map `com : ℕ → ℝ` sending a computable real index `u` to the unique real number it
approximates, and returning `0` when `¬ isCom u`. -/
noncomputable def comVal (u : ℕ) : ℝ :=
  by classical exact if h : isCom u then Classical.choose h else 0

/-- Definitional unfolding of `comVal` outside `isCom`. -/
theorem comVal_of_not_isCom {u : ℕ} (hu : ¬ isCom u) : comVal u = 0 := by
  dsimp only [comVal]
  split_ifs
  rfl

/-- Any witness `IsCodeOfComputable u α` implies `isCom u`. -/
theorem IsCodeOfComputable.isCom {u : ℕ} {α : ℝ} (h : IsCodeOfComputable u α) : isCom u :=
  ⟨α, h⟩

/-- Whenever `u` is a computable real code of `α`, `comVal u = α`. -/
theorem IsCodeOfComputable.comVal_eq {u : ℕ} {α : ℝ} (h : IsCodeOfComputable u α) :
    comVal u = α := by
  dsimp only [comVal]
  split_ifs with h'
  · exact (Classical.choose_spec h').unique h
  · exact absurd h.isCom h'

/-- Every valid computable real index `u` is a computable real code of `comVal u`. -/
theorem isCom_spec {u : ℕ} (hu : isCom u) : IsCodeOfComputable u (comVal u) := by
  obtain ⟨α, hα⟩ := hu
  rwa [hα.comVal_eq]

/-- Any real number encoded by `u : ℕ` is computable (`IsComputableReal α`). -/
theorem IsCodeOfComputable.isComputableReal {u : ℕ} {α : ℝ} (h : IsCodeOfComputable u α) :
    IsComputableReal α := by
  have hdom : ∀ n : ℕ, (universalRecFn 1 u (fun _ ↦ n)).Dom := fun n ↦ by
    obtain ⟨c, hc, _, _⟩ := h n
    exact Part.dom_iff_mem.2 ⟨c, hc⟩
  let f : ℕ → ℕ := fun n ↦ (universalRecFn 1 u (fun _ ↦ n)).get (hdom n)
  have harg : Primrec fun n : ℕ ↦ fcons u (fcons n Fin.elim0) :=
    primrec_pair2.comp ((Primrec.const u).pair Primrec.id)
  have hpart : Partrec fun n : ℕ ↦ universalRecFn 1 u (fun _ ↦ n) := by
    refine ((partrec_universalRecFn 1).comp harg.to_comp).of_eq fun n ↦ ?_
    congr 1
    ext i
    rw [Fin.eq_zero i]
    rfl
  have hf : Computable f := by
    change Partrec fun n : ℕ ↦ Part.some (f n)
    exact hpart.of_eq fun n ↦ (Part.some_get (hdom n)).symm
  refine (isComputableReal_iff_exists_ratApprox α).2 ?_
  refine ⟨f, hf, fun n ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨c, hc, hrat, _⟩ := h n
    obtain rfl : f n = c := Part.mem_unique (Part.get_mem (hdom n)) hc
    exact hrat
  · obtain ⟨c, hc, _, hbnd⟩ := h n
    obtain rfl : f n = c := Part.mem_unique (Part.get_mem (hdom n)) hc
    exact hbnd

/-- For every `u : ℕ` with `isCom u`, `comVal u` is a computable real number. -/
theorem isComputableReal_comVal {u : ℕ} (hu : isCom u) : IsComputableReal (comVal u) :=
  (isCom_spec hu).isComputableReal

/-- Every computable real number `α : ℝ` admits at least one computable real index `u : ℕ`. -/
theorem exists_isCodeOfComputable {α : ℝ} (hα : IsComputableReal α) :
    ∃ u : ℕ, IsCodeOfComputable u α := by
  obtain ⟨f, hf, hrat, hbnd⟩ := (isComputableReal_iff_exists_ratApprox α).1 hα
  let fPart : PartFn 1 := fun x ↦ Part.some (f (x 0))
  have hfPart : Partrec fPart := (hf.comp (Computable.fin_app.comp .id (.const 0))).partrec
  obtain ⟨u, hu⟩ := (partrec_iff_exists_code fPart).1 hfPart
  refine ⟨u, fun n ↦ ⟨f n, ?_, hrat n, hbnd n⟩⟩
  rw [← hu (fun _ ↦ n)]
  exact Part.mem_some (f n)

/-- Every computable real number `α : ℝ` is `comVal u` for some `u : ℕ` with `isCom u`. -/
theorem exists_isCom_comVal_eq {α : ℝ} (hα : IsComputableReal α) :
    ∃ u : ℕ, isCom u ∧ comVal u = α := by
  obtain ⟨u, hu⟩ := exists_isCodeOfComputable hα
  exact ⟨u, hu.isCom, hu.comVal_eq⟩

/-- Equivalence between `IsComputableReal α` and representability by a computable real code. -/
theorem isComputableReal_iff_exists_isCom (α : ℝ) :
    IsComputableReal α ↔ ∃ u : ℕ, isCom u ∧ comVal u = α :=
  ⟨exists_isCom_comVal_eq, fun ⟨_, hu, heq⟩ ↦ heq ▸ isComputableReal_comVal hu⟩

private lemma eval_code_const (r x : ℕ) : (Nat.Partrec.Code.const r).eval x = Part.some r := by
  simp

/-- Canonical computable real code `Encodable.encode (Code.const r)` associated with a rational
code `r : ℕ`. -/
noncomputable def comOfRatCode (r : ℕ) : ℕ :=
  Encodable.encode (Nat.Partrec.Code.const r)

/-- Whenever `isRat r`, `comOfRatCode r` is a computable real code of `(ratVal r : ℝ)`. -/
theorem isCodeOfComputable_comOfRatCode {r : ℕ} (hr : isRat r) :
    IsCodeOfComputable (comOfRatCode r) (ratVal r : ℝ) := by
  intro n
  refine ⟨r, ?_, hr, ?_⟩
  · rw [universalRecFn_eq_eval, comOfRatCode, Denumerable.ofNat_encode, eval_code_const]
    exact Part.mem_some r
  · simp

/-- Whenever `isRat r`, `isCom (comOfRatCode r)` holds. -/
theorem isCom_comOfRatCode {r : ℕ} (hr : isRat r) : isCom (comOfRatCode r) :=
  (isCodeOfComputable_comOfRatCode hr).isCom

/-- Whenever `isRat r`, `comVal (comOfRatCode r) = (ratVal r : ℝ)`. -/
theorem comVal_comOfRatCode {r : ℕ} (hr : isRat r) :
    comVal (comOfRatCode r) = (ratVal r : ℝ) :=
  (isCodeOfComputable_comOfRatCode hr).comVal_eq

/-- Canonical computable real code representing `0 : ℝ`. -/
noncomputable def comZeroCode : ℕ :=
  comOfRatCode ratZeroCode

/-- `comZeroCode` is a computable real code of `0 : ℝ`. -/
theorem isCodeOfComputable_comZeroCode : IsCodeOfComputable comZeroCode 0 := by
  simpa [comZeroCode] using isCodeOfComputable_comOfRatCode isRat_ratZeroCode

/-- `comZeroCode` satisfies `isCom`. -/
theorem isCom_comZeroCode : isCom comZeroCode :=
  isCodeOfComputable_comZeroCode.isCom

/-- `comZeroCode` decodes to `0 : ℝ`. -/
@[simp]
theorem comVal_comZeroCode : comVal comZeroCode = 0 :=
  isCodeOfComputable_comZeroCode.comVal_eq

/-- Canonical computable real code representing `1 : ℝ`. -/
noncomputable def comOneCode : ℕ :=
  comOfRatCode ratOneCode

/-- `comOneCode` is a computable real code of `1 : ℝ`. -/
theorem isCodeOfComputable_comOneCode : IsCodeOfComputable comOneCode 1 := by
  simpa [comOneCode] using isCodeOfComputable_comOfRatCode isRat_ratOneCode

/-- `comOneCode` satisfies `isCom`. -/
theorem isCom_comOneCode : isCom comOneCode :=
  isCodeOfComputable_comOneCode.isCom

/-- `comOneCode` decodes to `1 : ℝ`. -/
@[simp]
theorem comVal_comOneCode : comVal comOneCode = 1 :=
  isCodeOfComputable_comOneCode.comVal_eq

/-! ### Primitive recursive addition and multiplication on computable reals (Lemma 12) -/

end Papers.arxiv_2511_01414

public section

namespace Papers.arxiv_2511_01414

/-- Universal shifted rational approximation functional `(x, n) ↦ φ¹(x, n + 1)`. -/
noncomputable def shiftEvalFn : PartFn 2 :=
  fun args ↦ universalRecFn 1 (args 0) (fun _ ↦ args 1 + 1)

theorem partrec_shiftEvalFn : Partrec shiftEvalFn := by
  have harg : Primrec fun args : Fin 2 → ℕ ↦
      fcons (args 0) (fcons (args 1 + 1) Fin.elim0) :=
    primrec_pair2.comp
      ((Primrec.fin_app.comp .id (.const 0)).pair
        (Primrec.succ.comp (Primrec.fin_app.comp .id (.const 1))))
  refine ((partrec_universalRecFn 1).comp harg.to_comp).of_eq fun args ↦ ?_
  dsimp only [shiftEvalFn]
  congr 1
  ext i
  rw [Fin.eq_zero i]
  rfl

/-- Gödel code of `shiftEvalFn`. -/
noncomputable def shiftEvalCode : ℕ :=
  Classical.choose ((partrec_iff_exists_code shiftEvalFn).1 partrec_shiftEvalFn)

private theorem isCodeOf_shiftEvalCode : IsCodeOf shiftEvalCode shiftEvalFn :=
  Classical.choose_spec ((partrec_iff_exists_code shiftEvalFn).1 partrec_shiftEvalFn)

/-- Binary partial function wrapping `ratAdd`. -/
noncomputable def ratAddPartFn : PartFn 2 :=
  fun p ↦ Part.some (ratAdd (p 0) (p 1))

/-- Gödel code of `ratAddPartFn`. -/
noncomputable def ratAddCode : ℕ :=
  Classical.choose
    ((isMuRecTuple_iff_exists_code ratAddPartFn).1 isPrimrecTuple_ratAdd.isMuRecTuple)

private theorem isCodeOf_ratAddCode : IsCodeOf ratAddCode ratAddPartFn :=
  Classical.choose_spec
    ((isMuRecTuple_iff_exists_code ratAddPartFn).1 isPrimrecTuple_ratAdd.isMuRecTuple)

/-- Adaptive precision bound `K(n, x, y) = (M(x) + M(y)) · 2^(n + 1)` from rational codes `cx0`,
`cy0` at precision `0`. -/
noncomputable def mulIndexBound (cx0 cy0 n : ℕ) : ℕ :=
  ((nRat cx0 + 1) + (nRat cy0 + 1)) * 2 ^ (n + 1)

lemma primrec_mulIndexBound :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ mulIndexBound q.1.1 q.1.2 q.2 := by
  have hmx : Primrec fun q : (ℕ × ℕ) × ℕ ↦ nRat q.1.1 + 1 :=
    Primrec.succ.comp (primrec_nRat.comp (Primrec.fst.comp Primrec.fst))
  have hmy : Primrec fun q : (ℕ × ℕ) × ℕ ↦ nRat q.1.2 + 1 :=
    Primrec.succ.comp (primrec_nRat.comp (Primrec.snd.comp Primrec.fst))
  have hpow : Primrec fun q : (ℕ × ℕ) × ℕ ↦ 2 ^ (q.2 + 1) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
      (Primrec.const 2) (Primrec.succ.comp Primrec.snd)
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp hmx hmy) hpow

/-- Universal 3-ary multiplication approximation functional `(x, y, n) ↦ φ¹(x, k) ·_ℚ φ¹(y, k)`
at adaptive precision index `k = (M(x) + M(y)) · 2^(n + 1)`. -/
noncomputable def comMulUnivFn : PartFn 3 :=
  fun args ↦
    (universalRecFn 1 (args 0) (fun _ ↦ 0)).bind fun cx0 ↦
      (universalRecFn 1 (args 1) (fun _ ↦ 0)).bind fun cy0 ↦
        let k := mulIndexBound cx0 cy0 (args 2)
        (universalRecFn 1 (args 0) (fun _ ↦ k)).bind fun a ↦
          (universalRecFn 1 (args 1) (fun _ ↦ k)).map fun b ↦
            ratMul a b

theorem partrec_comMulUnivFn : Partrec comMulUnivFn := by
  have harg0x : Primrec fun args : Fin 3 → ℕ ↦ fcons (args 0) (fcons 0 Fin.elim0) :=
    primrec_pair2.comp ((Primrec.fin_app.comp .id (.const 0)).pair (Primrec.const 0))
  have h0x : Partrec fun args : Fin 3 → ℕ ↦ universalRecFn 1 (args 0) (fun _ ↦ 0) := by
    refine ((partrec_universalRecFn 1).comp harg0x.to_comp).of_eq fun args ↦ ?_
    congr 1; ext i; rw [Fin.eq_zero i]; rfl
  have harg0y : Primrec fun args : Fin 3 → ℕ ↦ fcons (args 1) (fcons 0 Fin.elim0) :=
    primrec_pair2.comp ((Primrec.fin_app.comp .id (.const 1)).pair (Primrec.const 0))
  have h0y : Partrec fun args : Fin 3 → ℕ ↦ universalRecFn 1 (args 1) (fun _ ↦ 0) := by
    refine ((partrec_universalRecFn 1).comp harg0y.to_comp).of_eq fun args ↦ ?_
    congr 1; ext i; rw [Fin.eq_zero i]; rfl
  have hfn : Primrec fun q : (Fin 3 → ℕ) × ℕ × ℕ ↦ q.1 := Primrec.fst
  have hk : Primrec fun q : (Fin 3 → ℕ) × ℕ × ℕ ↦ mulIndexBound q.2.1 q.2.2 (q.1 2) :=
    primrec_mulIndexBound.comp
      (Primrec.snd.pair (Primrec.fin_app.comp (α := (Fin 3 → ℕ) × ℕ × ℕ) hfn (.const 2)))
  have hargax : Primrec fun q : (Fin 3 → ℕ) × ℕ × ℕ ↦
      fcons (q.1 0) (fcons (mulIndexBound q.2.1 q.2.2 (q.1 2)) Fin.elim0) :=
    primrec_pair2.comp
      ((Primrec.fin_app.comp (α := (Fin 3 → ℕ) × ℕ × ℕ) hfn (.const 0)).pair hk)
  have hax : Partrec fun q : (Fin 3 → ℕ) × ℕ × ℕ ↦
      universalRecFn 1 (q.1 0) (fun _ ↦ mulIndexBound q.2.1 q.2.2 (q.1 2)) := by
    refine ((partrec_universalRecFn 1).comp hargax.to_comp).of_eq fun q ↦ ?_
    congr 1; ext i; rw [Fin.eq_zero i]; rfl
  have hargby : Primrec fun q : (Fin 3 → ℕ) × ℕ × ℕ ↦
      fcons (q.1 1) (fcons (mulIndexBound q.2.1 q.2.2 (q.1 2)) Fin.elim0) :=
    primrec_pair2.comp
      ((Primrec.fin_app.comp (α := (Fin 3 → ℕ) × ℕ × ℕ) hfn (.const 1)).pair hk)
  have hby : Partrec fun q : (Fin 3 → ℕ) × ℕ × ℕ ↦
      universalRecFn 1 (q.1 1) (fun _ ↦ mulIndexBound q.2.1 q.2.2 (q.1 2)) := by
    refine ((partrec_universalRecFn 1).comp hargby.to_comp).of_eq fun q ↦ ?_
    congr 1; ext i; rw [Fin.eq_zero i]; rfl
  have hrat : Computable₂ fun (q : ((Fin 3 → ℕ) × ℕ × ℕ) × ℕ) (b : ℕ) ↦ ratMul q.2 b :=
    primrec₂_ratMul.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
  have hrepack : Computable fun r : ((Fin 3 → ℕ) × ℕ) × ℕ ↦ (r.1.1, r.1.2, r.2) :=
    (Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd)
  have hinner : Partrec fun q : (Fin 3 → ℕ) × ℕ × ℕ ↦
      (universalRecFn 1 (q.1 0) (fun _ ↦ mulIndexBound q.2.1 q.2.2 (q.1 2))).bind fun a ↦
        (universalRecFn 1 (q.1 1) (fun _ ↦ mulIndexBound q.2.1 q.2.2 (q.1 2))).map fun b ↦
          ratMul a b :=
    hax.bind ((hby.comp Computable.fst).map hrat).to₂
  exact h0x.bind ((h0y.comp Computable.fst).bind (hinner.comp hrepack).to₂).to₂

/-- Gödel code of `comMulUnivFn`. -/
noncomputable def comMulUnivCode : ℕ :=
  Classical.choose ((partrec_iff_exists_code comMulUnivFn).1 partrec_comMulUnivFn)

private theorem isCodeOf_comMulUnivCode : IsCodeOf comMulUnivCode comMulUnivFn :=
  Classical.choose_spec ((partrec_iff_exists_code comMulUnivFn).1 partrec_comMulUnivFn)

/-- Specialized Gödel index `S¹₁(shiftEvalCode, x)` computing `n ↦ φ¹(x, n + 1)`. -/
noncomputable def shiftCode (x : ℕ) : ℕ :=
  kleeneS_paper 1 1 shiftEvalCode (Fin.cons x Fin.elim0)

lemma primrec_shiftCode : Primrec shiftCode := by
  have hsing : Primrec fun x : ℕ ↦ fcons x Fin.elim0 :=
    (primrec_fcons 0).comp Primrec.id (Primrec.const Fin.elim0)
  exact ((primrec_kleeneS_paper 1 1).comp ((Primrec.const shiftEvalCode).pair hsing)).of_eq
    fun _ ↦ rfl

theorem isCodeOf_shiftCode (x : ℕ) :
    IsCodeOf (shiftCode x) (fun n : Fin 1 → ℕ ↦ universalRecFn 1 x (fun _ ↦ n 0 + 1)) := by
  intro n
  dsimp only [shiftCode]
  rw [← universalRecFn_kleeneS_paper]
  exact isCodeOf_shiftEvalCode (Fin.append (Fin.cons x Fin.elim0) n)

end Papers.arxiv_2511_01414

@[expose] public section

namespace Papers.arxiv_2511_01414

attribute [local irreducible] shiftEvalCode ratAddCode comMulUnivCode shiftCode

/-- Primitive recursive addition `+_{ℝ_c} : ℕ × ℕ → ℕ` on computable real codes (Lemma 12),
producing a code for `n ↦ φ¹(x, n + 1) +_ℚ φ¹(y, n + 1)` via `comCode` and `kleeneS_paper`. -/
noncomputable def comAdd (x y : ℕ) : ℕ :=
  comCode 2 1 ratAddCode (Fin.cons (shiftCode x) (Fin.cons (shiftCode y) Fin.elim0))

/-- Definitional unfolding of `comAdd`. -/
theorem comAdd_def (x y : ℕ) :
    comAdd x y =
      comCode 2 1 ratAddCode (Fin.cons (shiftCode x) (Fin.cons (shiftCode y) Fin.elim0)) :=
  rfl

/-- Binary addition `comAdd` on computable real codes is primitive recursive (`Primrec₂`). -/
theorem primrec₂_comAdd : Primrec₂ comAdd := by
  have hes : Primrec fun p : ℕ × ℕ ↦ fcons (shiftCode p.1) (fcons (shiftCode p.2) Fin.elim0) :=
    primrec_pair2.comp ((primrec_shiftCode.comp Primrec.fst).pair
      (primrec_shiftCode.comp Primrec.snd))
  exact (((primrec_comCode 2 1).comp ((Primrec.const ratAddCode).pair hes)).of_eq
    fun _ ↦ rfl).to₂

/-- Tuple form of `comAdd` as a binary primitive recursive partial function (`IsPrimrecTuple`). -/
theorem isPrimrecTuple_comAdd :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (comAdd (p 0) (p 1)) :=
  isPrimrecTuple_of_primrec₂Op primrec₂_comAdd

/-- If `x` and `y` are computable real codes, then `comAdd x y` is a computable real code of
`comVal x + comVal y`. -/
theorem isCodeOfComputable_comAdd {x y : ℕ} (hx : isCom x) (hy : isCom y) :
    IsCodeOfComputable (comAdd x y) (comVal x + comVal y) := by
  let fs : Fin 2 → PartFn 1 :=
    Fin.cons (fun n : Fin 1 → ℕ ↦ universalRecFn 1 x (fun _ ↦ n 0 + 1))
      (Fin.cons (fun n : Fin 1 → ℕ ↦ universalRecFn 1 y (fun _ ↦ n 0 + 1)) Fin.elim0)
  have hcode : IsCodeOf (comAdd x y) (partComp ratAddPartFn fs) := by
    refine isCodeOf_comCode isCodeOf_ratAddCode fun i ↦ ?_
    fin_cases i
    · exact isCodeOf_shiftCode x
    · exact isCodeOf_shiftCode y
  intro n
  obtain ⟨a, ha, hratA, hbndA⟩ := isCom_spec hx (n + 1)
  obtain ⟨b, hb, hratB, hbndB⟩ := isCom_spec hy (n + 1)
  refine ⟨ratAdd a b, ?_, isRat_ratAdd hratA hratB, ?_⟩
  · rw [← hcode (fun _ ↦ n), mem_partComp_iff]
    refine ⟨Fin.cons a (Fin.cons b Fin.elim0), fun i ↦ ?_, Part.mem_some _⟩
    fin_cases i
    · exact ha
    · exact hb
  · rw [ratVal_ratAdd hratA hratB, Rat.cast_add]
    have htri :
        |(comVal x + comVal y) - ((ratVal a : ℝ) + (ratVal b : ℝ))| ≤
          |comVal x - (ratVal a : ℝ)| + |comVal y - (ratVal b : ℝ)| := by
      have heq :
          (comVal x + comVal y) - ((ratVal a : ℝ) + (ratVal b : ℝ)) =
            (comVal x - (ratVal a : ℝ)) + (comVal y - (ratVal b : ℝ)) := by ring
      rw [heq]
      exact abs_add_le _ _
    exact htri.trans_lt ((add_lt_add hbndA hbndB).trans_eq (one_div_two_pow_succ_add_self n))

/-- `comAdd` preserves `isCom`. -/
theorem isCom_comAdd {x y : ℕ} (hx : isCom x) (hy : isCom y) : isCom (comAdd x y) :=
  (isCodeOfComputable_comAdd hx hy).isCom

/-- `comAdd` decodes to `comVal x + comVal y` on computable real codes. -/
theorem comVal_comAdd {x y : ℕ} (hx : isCom x) (hy : isCom y) :
    comVal (comAdd x y) = comVal x + comVal y :=
  (isCodeOfComputable_comAdd hx hy).comVal_eq

private lemma abs_lt_nRat_add_one {α : ℝ} {c0 : ℕ}
    (hc0 : isRat c0) (hbnd : |α - (ratVal c0 : ℝ)| < (1 : ℝ) / (2 ^ 0)) :
    |α| < ((nRat c0 + 1 : ℕ) : ℝ) := by
  have hq0 : |(ratVal c0 : ℝ)| ≤ (nRat c0 : ℝ) := by
    rw [ratVal_def]
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
    have hd : (1 : ℝ) ≤ (dRat c0 : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hc0.2.2
    exact div_le_self (Nat.cast_nonneg _) hd
  have htri : |α| ≤ |α - (ratVal c0 : ℝ)| + |(ratVal c0 : ℝ)| := by
    simpa using abs_add_le (α - (ratVal c0 : ℝ)) (ratVal c0 : ℝ)
  simp only [pow_zero, div_one] at hbnd
  push_cast
  linarith

private lemma abs_ratMul_sub_mul_lt {α β qa qb : ℝ} {mx my n k : ℕ}
    (hαM : |α| < (mx : ℝ)) (hβM : |β| < (my : ℝ))
    (hk_def : k = (mx + my) * 2 ^ (n + 1))
    (ha : |α - qa| < (1 : ℝ) / (2 ^ k)) (hb : |β - qb| < (1 : ℝ) / (2 ^ k)) :
    |qa * qb - α * β| < (1 : ℝ) / (2 ^ n) := by
  set εα : ℝ := qa - α
  set εβ : ℝ := qb - β
  have hεα : |εα| < (1 : ℝ) / (2 ^ k) := by simpa [εα, abs_sub_comm] using ha
  have hεβ : |εβ| < (1 : ℝ) / (2 ^ k) := by simpa [εβ, abs_sub_comm] using hb
  have hdecomp : qa * qb - α * β = α * εβ + β * εα + εα * εβ := by
    dsimp only [εα, εβ]; ring
  have htri : |qa * qb - α * β| ≤ |α| * |εβ| + |β| * |εα| + |εα| * |εβ| := by
    rw [hdecomp, ← abs_mul α εβ, ← abs_mul β εα, ← abs_mul εα εβ]
    calc
      |α * εβ + β * εα + εα * εβ| ≤ |α * εβ + β * εα| + |εα * εβ| := abs_add_le _ _
      _ ≤ (|α * εβ| + |β * εα|) + |εα * εβ| := by gcongr; exact abs_add_le _ _
  have hsumM_pos : (0 : ℝ) < (mx : ℝ) + (my : ℝ) := by
    have : 0 ≤ |α| + |β| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hsum_ge : 1 ≤ mx + my := by
    have : 0 < mx + my := by exact_mod_cast hsumM_pos
    omega
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have hpow1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have hk1 : 1 ≤ k := by nlinarith
    exact_mod_cast hk1
  have hterm12 : |α| * |εβ| + |β| * |εα| < (1 : ℝ) / (2 ^ (n + 1)) := by
    have h1 : |α| * |εβ| ≤ |α| * ((1 : ℝ) / (2 ^ k)) :=
      mul_le_mul_of_nonneg_left hεβ.le (abs_nonneg _)
    have h2 : |β| * |εα| ≤ |β| * ((1 : ℝ) / (2 ^ k)) :=
      mul_le_mul_of_nonneg_left hεα.le (abs_nonneg _)
    have h3 : (|α| + |β|) * ((1 : ℝ) / (2 ^ k)) < ((mx : ℝ) + (my : ℝ)) * ((1 : ℝ) / (2 ^ k)) :=
      mul_lt_mul_of_pos_right (add_lt_add hαM hβM) (one_div_two_pow_pos k)
    have h4 : ((mx : ℝ) + (my : ℝ)) * ((1 : ℝ) / (2 ^ k)) < ((mx : ℝ) + (my : ℝ)) * (1 / (k : ℝ)) :=
      mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hk_pos hk_lt_pow) hsumM_pos
    have h5 : ((mx : ℝ) + (my : ℝ)) * (1 / (k : ℝ)) = (1 : ℝ) / (2 ^ (n + 1)) := by
      have hk_cast : (k : ℝ) = ((mx : ℝ) + (my : ℝ)) * (2 : ℝ) ^ (n + 1) := by exact_mod_cast hk_def
      rw [hk_cast]
      have hne1 : (mx : ℝ) + (my : ℝ) ≠ 0 := hsumM_pos.ne'
      have hne2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp
    linarith
  have hterm3 : |εα| * |εβ| < (1 : ℝ) / (2 ^ (n + 1)) := by
    have hprod : |εα| * |εβ| < ((1 : ℝ) / (2 ^ k)) * ((1 : ℝ) / (2 ^ k)) :=
      mul_lt_mul'' hεα hεβ (abs_nonneg _) (abs_nonneg _)
    have hpow_ge : n + 1 ≤ 2 * k := by
      have h2 : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      nlinarith
    have hle : ((1 : ℝ) / (2 ^ k)) * ((1 : ℝ) / (2 ^ k)) ≤ (1 : ℝ) / (2 ^ (n + 1)) := by
      rw [one_div_mul_one_div, ← pow_add, ← two_mul]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hpow_ge)
    exact hprod.trans_le hle
  exact htri.trans_lt ((add_lt_add hterm12 hterm3).trans_eq (one_div_two_pow_succ_add_self n))

/-- Primitive recursive multiplication `·_{ℝ_c} : ℕ × ℕ → ℕ` on computable real codes (Lemma 12),
producing a code for `n ↦ φ¹(x, K(n, x, y)) ·_ℚ φ¹(y, K(n, x, y))` via `kleeneS_paper`. -/
noncomputable def comMul (x y : ℕ) : ℕ :=
  kleeneS_paper 2 1 comMulUnivCode (Fin.cons x (Fin.cons y Fin.elim0))

/-- Definitional unfolding of `comMul`. -/
theorem comMul_def (x y : ℕ) :
    comMul x y = kleeneS_paper 2 1 comMulUnivCode (Fin.cons x (Fin.cons y Fin.elim0)) :=
  rfl

/-- Binary multiplication `comMul` on computable real codes is primitive recursive (`Primrec₂`). -/
theorem primrec₂_comMul : Primrec₂ comMul :=
  (((primrec_kleeneS_paper 2 1).comp
    ((Primrec.const comMulUnivCode).pair primrec_pair2)).of_eq fun _ ↦ rfl).to₂

/-- Tuple form of `comMul` as a binary primitive recursive partial function (`IsPrimrecTuple`). -/
theorem isPrimrecTuple_comMul :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (comMul (p 0) (p 1)) :=
  isPrimrecTuple_of_primrec₂Op primrec₂_comMul

/-- If `x` and `y` are computable real codes, then `comMul x y` is a computable real code of
`comVal x * comVal y`. -/
theorem isCodeOfComputable_comMul {x y : ℕ} (hx : isCom x) (hy : isCom y) :
    IsCodeOfComputable (comMul x y) (comVal x * comVal y) := by
  intro n
  obtain ⟨cx0, hcx0, hratX0, hbndX0⟩ := isCom_spec hx 0
  obtain ⟨cy0, hcy0, hratY0, hbndY0⟩ := isCom_spec hy 0
  let k := mulIndexBound cx0 cy0 n
  obtain ⟨a, ha, hratA, hbndA⟩ := isCom_spec hx k
  obtain ⟨b, hb, hratB, hbndB⟩ := isCom_spec hy k
  refine ⟨ratMul a b, ?_, isRat_ratMul hratA hratB, ?_⟩
  · dsimp only [comMul]
    rw [← universalRecFn_kleeneS_paper, ← isCodeOf_comMulUnivCode]
    dsimp only [comMulUnivFn]
    have h0 : Fin.append (Fin.cons x (Fin.cons y Fin.elim0)) (fun _ : Fin 1 ↦ n) 0 = x := rfl
    have h1 : Fin.append (Fin.cons x (Fin.cons y Fin.elim0)) (fun _ : Fin 1 ↦ n) 1 = y := rfl
    have h2 : Fin.append (Fin.cons x (Fin.cons y Fin.elim0)) (fun _ : Fin 1 ↦ n) 2 = n := rfl
    rw [h0, h1, h2, Part.mem_bind_iff]
    refine ⟨cx0, hcx0, ?_⟩
    rw [Part.mem_bind_iff]
    refine ⟨cy0, hcy0, ?_⟩
    rw [Part.mem_bind_iff]
    refine ⟨a, ha, ?_⟩
    rw [Part.mem_map_iff]
    exact ⟨b, hb, rfl⟩
  · rw [ratVal_ratMul, Rat.cast_mul, abs_sub_comm]
    exact abs_ratMul_sub_mul_lt
      (abs_lt_nRat_add_one hratX0 hbndX0) (abs_lt_nRat_add_one hratY0 hbndY0)
      rfl hbndA hbndB

/-- `comMul` preserves `isCom`. -/
theorem isCom_comMul {x y : ℕ} (hx : isCom x) (hy : isCom y) : isCom (comMul x y) :=
  (isCodeOfComputable_comMul hx hy).isCom

/-- `comMul` decodes to `comVal x * comVal y` on computable real codes. -/
theorem comVal_comMul {x y : ℕ} (hx : isCom x) (hy : isCom y) :
    comVal (comMul x y) = comVal x * comVal y :=
  (isCodeOfComputable_comMul hx hy).comVal_eq

/-! ### Undecidability of equality and ordering on computable reals (Lemma 13) -/

/-- The unary halting relation `H(e, x) ↔ φ¹(e, x)↓`. -/
def haltingRel1 (e x : ℕ) : Prop :=
  (universalRecFn 1 e (fun _ ↦ x)).Dom

/-- Definitional unfolding of `haltingRel1`. -/
theorem haltingRel1_def (e x : ℕ) :
    haltingRel1 e x = (universalRecFn 1 e (fun _ ↦ x)).Dom :=
  rfl

private def diagCodeIndex (e : ℕ) : ℕ :=
  Encodable.encode ((Denumerable.ofNat Nat.Partrec.Code e).comp (Nat.Partrec.Code.const e))

private lemma primrec_diagCodeIndex : Primrec diagCodeIndex :=
  Primrec.encode.comp
    (Nat.Partrec.Code.primrec₂_comp.comp
      (Primrec.ofNat Nat.Partrec.Code)
      (Nat.Partrec.Code.primrec_const.comp Primrec.id))

private lemma mem_diagonalHaltingSet_iff_haltingRel1 (e : ℕ) :
    e ∈ Nat.Partrec.diagonalHaltingSet ↔ haltingRel1 (diagCodeIndex e) 0 := by
  rw [haltingRel1_def, universalRecFn_eq_eval, diagCodeIndex, Denumerable.ofNat_encode,
    Nat.Partrec.mem_diagonalHaltingSet]
  simp only [Nat.Partrec.Code.eval, eval_code_const]
  change ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom ↔
    ((Part.some e).bind fun x ↦ (Denumerable.ofNat Nat.Partrec.Code e).eval x).Dom
  rw [Part.bind_some]

/-- The binary halting relation `H(e, x) ↔ φ¹(e, x)↓` is not `μ`-recursive. -/
theorem not_isMuRecRel_haltingRel1 :
    ¬ IsMuRecRel (fun p : Fin 2 → ℕ ↦ haltingRel1 (p 0) (p 1)) := by
  intro hrec
  have hcomp : ComputablePred fun p : Fin 2 → ℕ ↦ haltingRel1 (p 0) (p 1) :=
    isMuRecRel_iff_computablePred.1 hrec
  have harg : Computable fun e : ℕ ↦ fcons (diagCodeIndex e) (fcons 0 Fin.elim0) :=
    (primrec_pair2.comp (primrec_diagCodeIndex.pair (Primrec.const 0))).to_comp
  have hdiag : ComputablePred (· ∈ Nat.Partrec.diagonalHaltingSet) := by
    obtain ⟨g, hg, hgeq⟩ := ComputablePred.computable_iff.1 hcomp
    refine ComputablePred.computable_iff.2
      ⟨fun e ↦ g (fcons (diagCodeIndex e) (fcons 0 Fin.elim0)),
        hg.comp harg, funext fun e ↦ ?_⟩
    rw [mem_diagonalHaltingSet_iff_haltingRel1]
    have := congrFun hgeq (fcons (diagCodeIndex e) (fcons 0 Fin.elim0))
    simpa [fcons] using this
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred hdiag

/-- The binary halting relation `H(e, x) ↔ φ¹(e, x)↓` is not `ComputablePred`. -/
theorem not_computablePred_haltingRel1 :
    ¬ ComputablePred (fun p : Fin 2 → ℕ ↦ haltingRel1 (p 0) (p 1)) :=
  fun h ↦ not_isMuRecRel_haltingRel1 (isMuRecRel_iff_computablePred.2 h)

private lemma not_isMuRecRel_of_iff_halting {R : (Fin 2 → ℕ) → Prop}
    (hiff : ∀ e x : ℕ, haltingRel1 e x ↔ R (fcons e (fcons x Fin.elim0))) :
    ¬ IsMuRecRel R := by
  intro hR
  obtain ⟨inst, hchar⟩ := hR
  classical
  have hhalting : IsMuRecRel (fun p : Fin 2 → ℕ ↦ haltingRel1 (p 0) (p 1)) := by
    refine ⟨Classical.decPred _, .of_eq hchar fun p ↦ ?_⟩
    have hp : fcons (p 0) (fcons (p 1) Fin.elim0) = p := by
      ext i
      fin_cases i <;> rfl
    simp only [relCharFn_def, hiff (p 0) (p 1), hp]
  exact not_isMuRecRel_haltingRel1 hhalting

end Papers.arxiv_2511_01414

public section

namespace Papers.arxiv_2511_01414

/-- Bounded halting step indicator `f(e, x, k) ∈ {0, 1}`. -/
noncomputable def haltingBoundedInd (e x k : ℕ) : ℕ :=
  by classical exact if ∃ y ≤ k, kleeneT_paper 1 y e (fun _ ↦ x) then 1 else 0

lemma primrec_haltingBoundedInd :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ haltingBoundedInd q.1.1 q.1.2 q.2 := by
  let g : Fin 3 → (Fin 4 → ℕ) → ℕ :=
    Fin.cases (fun a ↦ a 0) (Fin.cases (fun a ↦ a 2) (Fin.cases (fun a ↦ a 3) (fun j ↦ j.elim0)))
  have hrel : IsPrimrecRel fun args : Fin 4 → ℕ ↦
      kleeneT_paper 1 (args 0) (args 2) (fun _ ↦ args 3) := by
    refine (isPrimrecRel_kleeneT_paper 1).comp (g := g) fun i ↦ ?_
    fin_cases i
    · exact .proj 4 0
    · exact .proj 4 2
    · exact .proj 4 3
  have hex : PrimrecPred fun q : (ℕ × ℕ) × ℕ ↦
      ∃ y ≤ q.2, kleeneT_paper 1 y q.1.1 (fun _ ↦ q.1.2) := by
    have hexRel : PrimrecPred fun args : Fin 4 → ℕ ↦
        ∃ y ≤ args 0,
          kleeneT_paper 1 (Fin.cons y (Fin.tail args) 0) (Fin.cons y (Fin.tail args) 2)
            (fun _ ↦ Fin.cons y (Fin.tail args) 3) :=
      isPrimrecRel_iff_primrecPred.1 hrel.exists_le
    let argMap : (ℕ × ℕ) × ℕ → Fin 4 → ℕ := fun q ↦
      Fin.cases q.2 (Fin.cases 0 (Fin.cases q.1.1 (Fin.cases q.1.2 (fun j ↦ j.elim0))))
    have hargMap : Primrec argMap := by
      refine primrec_fin_lambda (f := argMap) fun i : Fin 4 ↦ ?_
      fin_cases i
      · exact Primrec.snd
      · exact Primrec.const 0
      · exact Primrec.fst.comp Primrec.fst
      · exact Primrec.snd.comp Primrec.fst
    exact hexRel.comp hargMap
  exact (Primrec.ite hex (Primrec.const 1) (Primrec.const 0)).of_eq fun q ↦ by
    dsimp only [haltingBoundedInd]

private lemma haltingBoundedInd_le_one (e x k : ℕ) : haltingBoundedInd e x k ≤ 1 := by
  dsimp only [haltingBoundedInd]
  split_ifs <;> omega

private lemma haltingRel1_iff_exists_haltingBoundedInd (e x : ℕ) :
    haltingRel1 e x ↔ ∃ k : ℕ, haltingBoundedInd e x k = 1 := by
  rw [haltingRel1_def, Part.dom_iff_mem]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy, _⟩ := (mem_universalRecFn_iff 1 e (fun _ ↦ x) z).1 hz
    refine ⟨y, ?_⟩
    dsimp only [haltingBoundedInd]
    split_ifs with h
    · rfl
    · exact absurd ⟨y, le_rfl, hy⟩ h
  · rintro ⟨k, hk⟩
    dsimp only [haltingBoundedInd] at hk
    split_ifs at hk with h
    obtain ⟨y, _, hy⟩ := h
    exact ⟨kleeneU_paper y, (mem_universalRecFn_iff 1 e (fun _ ↦ x) _).2 ⟨y, hy, rfl⟩⟩

private lemma isRat_haltingTermPos_aux (k : ℕ) : 2 ^ k ≠ 0 :=
  pow_ne_zero k (by decide)

end Papers.arxiv_2511_01414

public section

namespace Papers.arxiv_2511_01414

/-- Dyadic rational code `⟨0, f(e, x, k), 2^k⟩` for the `k`-th series term. -/
noncomputable def haltingTermPos (e x k : ℕ) : ℕ :=
  encodeRatCode 0 (haltingBoundedInd e x k) (2 ^ k)

lemma primrec_haltingTermPos :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ haltingTermPos q.1.1 q.1.2 q.2 :=
  primrec_encodeRat3 (Primrec.const 0) primrec_haltingBoundedInd
    ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.snd)

lemma isRat_haltingTermPos (e x k : ℕ) : isRat (haltingTermPos e x k) :=
  isRat_encodeRatCode (isRat_haltingTermPos_aux k)

lemma ratVal_haltingTermPos (e x k : ℕ) :
    (ratVal (haltingTermPos e x k) : ℝ) =
      (haltingBoundedInd e x k : ℝ) * ((1 : ℝ) / (2 ^ k)) := by
  rw [haltingTermPos, ratVal_encodeRatCode, one_div]
  push_cast
  simp [div_eq_mul_inv]

attribute [local irreducible] haltingTermPos

/-- `n`-th partial sum code `∑_{k=0}^n f(e, x, k) · 2^{-k}` in `ratAdd`. -/
noncomputable def haltingPartialSum (e x : ℕ) : ℕ → ℕ
  | 0 => haltingTermPos e x 0
  | n + 1 => ratAdd (haltingPartialSum e x n) (haltingTermPos e x (n + 1))

lemma primrec_haltingPartialSum :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ haltingPartialSum q.1.1 q.1.2 q.2 := by
  have hbase : Primrec fun p : ℕ × ℕ ↦ haltingTermPos p.1 p.2 0 :=
    primrec_haltingTermPos.comp (.pair .id (Primrec.const 0))
  have hstep : Primrec fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ratAdd r.2.2 (haltingTermPos r.1.1 r.1.2 (r.2.1 + 1)) :=
    primrec₂_ratAdd.comp (Primrec.snd.comp Primrec.snd)
      (primrec_haltingTermPos.comp
        (Primrec.fst.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
  have hrec2 : Primrec₂ fun (p : ℕ × ℕ) (n : ℕ) ↦ haltingPartialSum p.1 p.2 n :=
    (Primrec.nat_rec hbase hstep.to₂).of_eq fun p n ↦ by
      induction n with
      | zero => rfl
      | succ k ih =>
        dsimp only [haltingPartialSum]
        rw [← ih]
  exact hrec2

lemma isRat_haltingPartialSum (e x n : ℕ) : isRat (haltingPartialSum e x n) := by
  induction n with
  | zero => exact isRat_haltingTermPos e x 0
  | succ k ih => exact isRat_ratAdd ih (isRat_haltingTermPos e x (k + 1))

/-- Positive dyadic rational approximation sequence `n ↦ ∑_{k=0}^{n+1} f(e, x, k) · 2^{-k}`. -/
noncomputable def haltingApproxSeqPos (e x n : ℕ) : ℕ :=
  haltingPartialSum e x (n + 1)

lemma primrec_haltingApproxSeqPos :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ haltingApproxSeqPos q.1.1 q.1.2 q.2 :=
  primrec_haltingPartialSum.comp (Primrec.fst.pair (Primrec.succ.comp Primrec.snd))

lemma partrec_haltingApproxSeqPos_fn :
    Partrec fun args : Fin 3 → ℕ ↦
      Part.some (haltingApproxSeqPos (args 0) (args 1) (args 2)) :=
  (primrec_haltingApproxSeqPos.comp
    (((Primrec.fin_app.comp .id (.const 0)).pair
      (Primrec.fin_app.comp .id (.const 1))).pair
      (Primrec.fin_app.comp .id (.const 2)))).to_comp.partrec

/-- Gödel code of `haltingApproxSeqPos`. -/
noncomputable def haltingApproxPosUnivCode : ℕ :=
  Classical.choose ((partrec_iff_exists_code _).1 partrec_haltingApproxSeqPos_fn)

private theorem isCodeOf_haltingApproxPosUnivCode :
    IsCodeOf haltingApproxPosUnivCode
      (fun args : Fin 3 → ℕ ↦ Part.some (haltingApproxSeqPos (args 0) (args 1) (args 2))) :=
  Classical.choose_spec ((partrec_iff_exists_code _).1 partrec_haltingApproxSeqPos_fn)

/-- Negated dyadic rational approximation sequence for Lemma 14. -/
noncomputable def haltingApproxSeqNeg (e x n : ℕ) : ℕ :=
  ratNeg (haltingApproxSeqPos e x n)

lemma primrec_haltingApproxSeqNeg :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦ haltingApproxSeqNeg q.1.1 q.1.2 q.2 :=
  primrec_ratNeg.comp primrec_haltingApproxSeqPos

lemma partrec_haltingApproxSeqNeg_fn :
    Partrec fun args : Fin 3 → ℕ ↦
      Part.some (haltingApproxSeqNeg (args 0) (args 1) (args 2)) :=
  (primrec_haltingApproxSeqNeg.comp
    (((Primrec.fin_app.comp .id (.const 0)).pair
      (Primrec.fin_app.comp .id (.const 1))).pair
      (Primrec.fin_app.comp .id (.const 2)))).to_comp.partrec

/-- Gödel code of `haltingApproxSeqNeg`. -/
noncomputable def haltingApproxNegUnivCode : ℕ :=
  Classical.choose ((partrec_iff_exists_code _).1 partrec_haltingApproxSeqNeg_fn)

private theorem isCodeOf_haltingApproxNegUnivCode :
    IsCodeOf haltingApproxNegUnivCode
      (fun args : Fin 3 → ℕ ↦ Part.some (haltingApproxSeqNeg (args 0) (args 1) (args 2))) :=
  Classical.choose_spec ((partrec_iff_exists_code _).1 partrec_haltingApproxSeqNeg_fn)

end Papers.arxiv_2511_01414

@[expose] public section

namespace Papers.arxiv_2511_01414

attribute [local irreducible] haltingApproxPosUnivCode haltingApproxNegUnivCode

private noncomputable def haltingSeriesTerm (e x k : ℕ) : ℝ :=
  (haltingBoundedInd e x k : ℝ) * ((1 : ℝ) / (2 ^ k))

private lemma haltingSeriesTerm_nonneg (e x k : ℕ) : 0 ≤ haltingSeriesTerm e x k := by
  dsimp only [haltingSeriesTerm]
  positivity

private lemma haltingSeriesTerm_le (e x k : ℕ) :
    haltingSeriesTerm e x k ≤ ((1 / 2 : ℝ) ^ k) := by
  dsimp only [haltingSeriesTerm]
  have hle : (haltingBoundedInd e x k : ℝ) ≤ 1 := by
    exact_mod_cast haltingBoundedInd_le_one e x k
  calc
    (haltingBoundedInd e x k : ℝ) * ((1 : ℝ) / (2 ^ k))
        ≤ 1 * ((1 : ℝ) / (2 ^ k)) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ((1 / 2 : ℝ) ^ k) := by simp [one_div, inv_pow]

private lemma summable_haltingSeriesTerm (e x : ℕ) : Summable (haltingSeriesTerm e x) :=
  Summable.of_nonneg_of_le (haltingSeriesTerm_nonneg e x) (haltingSeriesTerm_le e x)
    summable_geometric_two

private lemma ratVal_haltingPartialSum (e x n : ℕ) :
    (ratVal (haltingPartialSum e x n) : ℝ) =
      ∑ k ∈ Finset.range (n + 1), haltingSeriesTerm e x k := by
  induction n with
  | zero => simp [haltingPartialSum, ratVal_haltingTermPos, haltingSeriesTerm]
  | succ k ih =>
    rw [haltingPartialSum,
      ratVal_ratAdd (isRat_haltingPartialSum e x k) (isRat_haltingTermPos e x (k + 1)),
      Rat.cast_add, Finset.sum_range_succ, ← ih, ratVal_haltingTermPos]
    rfl

private noncomputable def haltingSeriesVal (e x : ℕ) : ℝ :=
  ∑' k : ℕ, haltingSeriesTerm e x k

private lemma haltingSeriesVal_nonneg (e x : ℕ) : 0 ≤ haltingSeriesVal e x :=
  tsum_nonneg (haltingSeriesTerm_nonneg e x)

private lemma haltingSeriesVal_pos_iff (e x : ℕ) :
    0 < haltingSeriesVal e x ↔ haltingRel1 e x := by
  rw [haltingRel1_iff_exists_haltingBoundedInd]
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    have hzero : ∀ k, haltingSeriesTerm e x k = 0 := fun k ↦ by
      have hk0 : haltingBoundedInd e x k = 0 := by
        have hle := haltingBoundedInd_le_one e x k
        have hne := hnot k
        omega
      simp [haltingSeriesTerm, hk0]
    have hsum0 : haltingSeriesVal e x = 0 := by simp [haltingSeriesVal, hzero]
    linarith
  · rintro ⟨k, hk⟩
    have hpos1 : (0 : ℝ) < 1 / (2 ^ k) := one_div_two_pow_pos k
    have hterm_pos : 0 < haltingSeriesTerm e x k := by
      simp [haltingSeriesTerm, hk]
    exact hterm_pos.trans_le ((summable_haltingSeriesTerm e x).le_tsum k
      (fun j _ ↦ haltingSeriesTerm_nonneg e x j))

private lemma haltingSeriesVal_eq_zero_iff (e x : ℕ) :
    haltingSeriesVal e x = 0 ↔ ¬ haltingRel1 e x := by
  rw [← haltingSeriesVal_pos_iff]
  have hnn := haltingSeriesVal_nonneg e x
  constructor
  · intro h0 hpos; linarith
  · intro hnot; linarith

private lemma abs_haltingSeriesVal_sub_approxPos_lt (e x n : ℕ) :
    |haltingSeriesVal e x - (ratVal (haltingApproxSeqPos e x n) : ℝ)| < (1 : ℝ) / (2 ^ n) := by
  have hsplit := (summable_haltingSeriesTerm e x).sum_add_tsum_nat_add (n + 2)
  have hdiff : haltingSeriesVal e x - (ratVal (haltingApproxSeqPos e x n) : ℝ) =
      ∑' m : ℕ, haltingSeriesTerm e x (m + (n + 2)) := by
    dsimp only [haltingSeriesVal, haltingApproxSeqPos]
    rw [ratVal_haltingPartialSum]
    linarith
  rw [hdiff, abs_of_nonneg (tsum_nonneg fun m ↦ haltingSeriesTerm_nonneg e x (m + (n + 2)))]
  have hgeom : Summable fun m : ℕ ↦ ((1 / 2 : ℝ) ^ (m + (n + 2))) :=
    summable_geometric_two.comp_injective (add_left_injective (n + 2))
  have hle : ∑' m : ℕ, haltingSeriesTerm e x (m + (n + 2)) ≤
      ∑' m : ℕ, ((1 / 2 : ℝ) ^ (m + (n + 2))) :=
    (summable_haltingSeriesTerm e x |>.comp_injective (add_left_injective (n + 2))).tsum_le_tsum
      (fun m ↦ haltingSeriesTerm_le e x (m + (n + 2))) hgeom
  have hgeom_eq : ∑' m : ℕ, ((1 / 2 : ℝ) ^ (m + (n + 2))) = (1 : ℝ) / (2 ^ (n + 1)) := by
    have hrew : (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ (m + (n + 2)))) =
        fun m : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 2)) * ((1 / 2 : ℝ) ^ m) := by
      funext m; rw [pow_add, mul_comm]
    rw [hrew, tsum_mul_left, tsum_geometric_two]
    simp only [one_div, inv_pow, pow_succ']
    have hne : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp
  have hstrict : (1 : ℝ) / (2 ^ (n + 1)) < (1 : ℝ) / (2 ^ n) := by
    have hlt := one_div_two_pow_pos (n + 1)
    linarith [one_div_two_pow_succ_add_self n]
  exact (hle.trans_eq hgeom_eq).trans_lt hstrict

private noncomputable def haltingApproxPosCode (e x : ℕ) : ℕ :=
  kleeneS_paper 2 1 haltingApproxPosUnivCode (fcons e (fcons x Fin.elim0))

private lemma primrec₂_haltingApproxPosCode : Primrec₂ haltingApproxPosCode :=
  (((primrec_kleeneS_paper 2 1).comp
    ((Primrec.const haltingApproxPosUnivCode).pair primrec_pair2)).of_eq fun _ ↦ rfl).to₂

private lemma isCodeOfComputable_haltingApproxPosCode (e x : ℕ) :
    IsCodeOfComputable (haltingApproxPosCode e x) (haltingSeriesVal e x) := by
  intro n
  refine ⟨haltingApproxSeqPos e x n, ?_, isRat_haltingPartialSum e x (n + 1),
    abs_haltingSeriesVal_sub_approxPos_lt e x n⟩
  dsimp only [haltingApproxPosCode]
  rw [← universalRecFn_kleeneS_paper, ← isCodeOf_haltingApproxPosUnivCode]
  exact Part.mem_some _

private lemma isCom_haltingApproxPosCode (e x : ℕ) : isCom (haltingApproxPosCode e x) :=
  (isCodeOfComputable_haltingApproxPosCode e x).isCom

private lemma comVal_haltingApproxPosCode (e x : ℕ) :
    comVal (haltingApproxPosCode e x) = haltingSeriesVal e x :=
  (isCodeOfComputable_haltingApproxPosCode e x).comVal_eq

/-- Equality relation `x =_{ℝ_c} y` on computable real codes (Lemma 13). -/
def comEq (x y : ℕ) : Prop :=
  isCom x ∧ isCom y ∧ comVal x = comVal y

/-- Definitional unfolding of `comEq`. -/
theorem comEq_def (x y : ℕ) :
    comEq x y = (isCom x ∧ isCom y ∧ comVal x = comVal y) :=
  rfl

/-- Characterization of `comEq`. -/
@[simp, grind =]
theorem comEq_iff (x y : ℕ) :
    comEq x y ↔ isCom x ∧ isCom y ∧ comVal x = comVal y :=
  Iff.rfl

/-- Strict order relation `x <_{ℝ_c} y` on computable real codes (Lemma 13). -/
def comLt (x y : ℕ) : Prop :=
  isCom x ∧ isCom y ∧ comVal x < comVal y

/-- Definitional unfolding of `comLt`. -/
theorem comLt_def (x y : ℕ) :
    comLt x y = (isCom x ∧ isCom y ∧ comVal x < comVal y) :=
  rfl

/-- Characterization of `comLt`. -/
@[simp, grind =]
theorem comLt_iff (x y : ℕ) :
    comLt x y ↔ isCom x ∧ isCom y ∧ comVal x < comVal y :=
  Iff.rfl

private lemma haltingRel1_iff_not_comEq (e x : ℕ) :
    haltingRel1 e x ↔ ¬ comEq comZeroCode (haltingApproxPosCode e x) := by
  rw [← not_not (a := haltingRel1 e x), ← haltingSeriesVal_eq_zero_iff, comEq_iff,
    comVal_comZeroCode, comVal_haltingApproxPosCode, eq_comm]
  exact not_congr
    ⟨fun h ↦ ⟨isCom_comZeroCode, isCom_haltingApproxPosCode e x, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

private lemma haltingRel1_iff_comLt (e x : ℕ) :
    haltingRel1 e x ↔ comLt comZeroCode (haltingApproxPosCode e x) := by
  rw [← haltingSeriesVal_pos_iff, comLt_iff, comVal_comZeroCode, comVal_haltingApproxPosCode]
  exact ⟨fun h ↦ ⟨isCom_comZeroCode, isCom_haltingApproxPosCode e x, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- Equality `=_{ℝ_c}` on computable real codes is not `μ`-recursive (Lemma 13). -/
theorem not_isMuRecRel_comEq :
    ¬ IsMuRecRel (fun p : Fin 2 → ℕ ↦ comEq (p 0) (p 1)) := by
  intro hrec
  let g : Fin 2 → (Fin 2 → ℕ) → ℕ :=
    Fin.cases (fun _ ↦ comZeroCode)
      (Fin.cases (fun p ↦ haltingApproxPosCode (p 0) (p 1)) fun j ↦ j.elim0)
  have hcomp : IsMuRecRel
      (fun p : Fin 2 → ℕ ↦ comEq comZeroCode (haltingApproxPosCode (p 0) (p 1))) := by
    refine hrec.comp (g := g) fun i ↦ ?_
    fin_cases i
    · exact .const 2 comZeroCode
    · exact (isPrimrecTuple_of_primrec₂Op primrec₂_haltingApproxPosCode).isMuRecTuple
  exact not_isMuRecRel_of_iff_halting (fun e x ↦ by
    simpa [fcons] using haltingRel1_iff_not_comEq e x) hcomp.not

/-- Equality `=_{ℝ_c}` on computable real codes is not `ComputablePred`. -/
theorem not_computablePred_comEq :
    ¬ ComputablePred (fun p : Fin 2 → ℕ ↦ comEq (p 0) (p 1)) :=
  fun h ↦ not_isMuRecRel_comEq (isMuRecRel_iff_computablePred.2 h)

/-- Strict order `<_{ℝ_c}` on computable real codes is not `μ`-recursive (Lemma 13). -/
theorem not_isMuRecRel_comLt :
    ¬ IsMuRecRel (fun p : Fin 2 → ℕ ↦ comLt (p 0) (p 1)) := by
  intro hrec
  let g : Fin 2 → (Fin 2 → ℕ) → ℕ :=
    Fin.cases (fun _ ↦ comZeroCode)
      (Fin.cases (fun p ↦ haltingApproxPosCode (p 0) (p 1)) fun j ↦ j.elim0)
  have hcomp : IsMuRecRel
      (fun p : Fin 2 → ℕ ↦ comLt comZeroCode (haltingApproxPosCode (p 0) (p 1))) := by
    refine hrec.comp (g := g) fun i ↦ ?_
    fin_cases i
    · exact .const 2 comZeroCode
    · exact (isPrimrecTuple_of_primrec₂Op primrec₂_haltingApproxPosCode).isMuRecTuple
  exact not_isMuRecRel_of_iff_halting (fun e x ↦ by
    simpa [fcons] using haltingRel1_iff_comLt e x) hcomp

/-- Strict order `<_{ℝ_c}` on computable real codes is not `ComputablePred`. -/
theorem not_computablePred_comLt :
    ¬ ComputablePred (fun p : Fin 2 → ℕ ↦ comLt (p 0) (p 1)) :=
  fun h ↦ not_isMuRecRel_comLt (isMuRecRel_iff_computablePred.2 h)

/-! ### Undecidability of computable-rational ordering (Lemma 14) -/

private noncomputable def haltingApproxNegCode (e x : ℕ) : ℕ :=
  kleeneS_paper 2 1 haltingApproxNegUnivCode (fcons e (fcons x Fin.elim0))

private lemma primrec₂_haltingApproxNegCode : Primrec₂ haltingApproxNegCode :=
  (((primrec_kleeneS_paper 2 1).comp
    ((Primrec.const haltingApproxNegUnivCode).pair primrec_pair2)).of_eq fun _ ↦ rfl).to₂

private lemma isCodeOfComputable_haltingApproxNegCode (e x : ℕ) :
    IsCodeOfComputable (haltingApproxNegCode e x) (-haltingSeriesVal e x) := by
  intro n
  refine ⟨haltingApproxSeqNeg e x n, ?_,
    isRat_ratNeg (isRat_haltingPartialSum e x (n + 1)), ?_⟩
  · dsimp only [haltingApproxNegCode]
    rw [← universalRecFn_kleeneS_paper, ← isCodeOf_haltingApproxNegUnivCode]
    exact Part.mem_some _
  · dsimp only [haltingApproxSeqNeg]
    rw [ratVal_ratNeg, Rat.cast_neg, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
    exact abs_haltingSeriesVal_sub_approxPos_lt e x n

private lemma isCom_haltingApproxNegCode (e x : ℕ) : isCom (haltingApproxNegCode e x) :=
  (isCodeOfComputable_haltingApproxNegCode e x).isCom

private lemma comVal_haltingApproxNegCode (e x : ℕ) :
    comVal (haltingApproxNegCode e x) = -haltingSeriesVal e x :=
  (isCodeOfComputable_haltingApproxNegCode e x).comVal_eq

/-- Strict comparison `x <_{ℝ_c, ℚ} y` between a computable real code `x` and a rational code `y`
(Lemma 14). -/
def comRatLt (x y : ℕ) : Prop :=
  isCom x ∧ isRat y ∧ comVal x < (ratVal y : ℝ)

/-- Definitional unfolding of `comRatLt`. -/
theorem comRatLt_def (x y : ℕ) :
    comRatLt x y = (isCom x ∧ isRat y ∧ comVal x < (ratVal y : ℝ)) :=
  rfl

/-- Characterization of `comRatLt`. -/
@[simp, grind =]
theorem comRatLt_iff (x y : ℕ) :
    comRatLt x y ↔ isCom x ∧ isRat y ∧ comVal x < (ratVal y : ℝ) :=
  Iff.rfl

private lemma haltingRel1_iff_comRatLt (e x : ℕ) :
    haltingRel1 e x ↔ comRatLt (haltingApproxNegCode e x) ratZeroCode := by
  rw [← haltingSeriesVal_pos_iff, comRatLt_iff, comVal_haltingApproxNegCode, ratVal_ratZeroCode,
    Rat.cast_zero, neg_lt_zero]
  exact ⟨fun h ↦ ⟨isCom_haltingApproxNegCode e x, isRat_ratZeroCode, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- Comparison `<_{ℝ_c, ℚ}` between computable real codes and rational codes is not
`μ`-recursive (Lemma 14). -/
theorem not_isMuRecRel_comRatLt :
    ¬ IsMuRecRel (fun p : Fin 2 → ℕ ↦ comRatLt (p 0) (p 1)) := by
  intro hrec
  let g : Fin 2 → (Fin 2 → ℕ) → ℕ :=
    Fin.cases (fun p ↦ haltingApproxNegCode (p 0) (p 1))
      (Fin.cases (fun _ ↦ ratZeroCode) fun j ↦ j.elim0)
  have hcomp : IsMuRecRel
      (fun p : Fin 2 → ℕ ↦ comRatLt (haltingApproxNegCode (p 0) (p 1)) ratZeroCode) := by
    refine hrec.comp (g := g) fun i ↦ ?_
    fin_cases i
    · exact (isPrimrecTuple_of_primrec₂Op primrec₂_haltingApproxNegCode).isMuRecTuple
    · exact .const 2 ratZeroCode
  exact not_isMuRecRel_of_iff_halting (fun e x ↦ by
    simpa [fcons] using haltingRel1_iff_comRatLt e x) hcomp

/-- Comparison `<_{ℝ_c, ℚ}` between computable real codes and rational codes is not
`ComputablePred`. -/
theorem not_computablePred_comRatLt :
    ¬ ComputablePred (fun p : Fin 2 → ℕ ↦ comRatLt (p 0) (p 1)) :=
  fun h ↦ not_isMuRecRel_comRatLt (isMuRecRel_iff_computablePred.2 h)

/-! ### Primitive recursive maximum on computable reals (Lemma 15) -/

end Papers.arxiv_2511_01414

public section

namespace Papers.arxiv_2511_01414

/-- Binary partial function wrapping `ratMax`. -/
noncomputable def ratMaxPartFn : PartFn 2 :=
  fun p ↦ Part.some (ratMax (p 0) (p 1))

/-- Gödel code of `ratMaxPartFn`. -/
noncomputable def ratMaxCode : ℕ :=
  Classical.choose
    ((isMuRecTuple_iff_exists_code ratMaxPartFn).1 isPrimrecTuple_ratMax.isMuRecTuple)

private theorem isCodeOf_ratMaxCode : IsCodeOf ratMaxCode ratMaxPartFn :=
  Classical.choose_spec
    ((isMuRecTuple_iff_exists_code ratMaxPartFn).1 isPrimrecTuple_ratMax.isMuRecTuple)

end Papers.arxiv_2511_01414

@[expose] public section

namespace Papers.arxiv_2511_01414

attribute [local irreducible] ratMaxCode

/-- Primitive recursive maximum `max_{ℝ_c} : ℕ × ℕ → ℕ` on computable real codes (Lemma 15),
producing a code for `n ↦ max_ℚ(φ¹(x, n), φ¹(y, n))` via `comCode` and `ratMax`. -/
noncomputable def comMax (x y : ℕ) : ℕ :=
  comCode 2 1 ratMaxCode (Fin.cons x (Fin.cons y Fin.elim0))

/-- Definitional unfolding of `comMax`. -/
theorem comMax_def (x y : ℕ) :
    comMax x y = comCode 2 1 ratMaxCode (Fin.cons x (Fin.cons y Fin.elim0)) :=
  rfl

/-- Binary maximum `comMax` on computable real codes is primitive recursive (`Primrec₂`). -/
theorem primrec₂_comMax : Primrec₂ comMax :=
  (((primrec_comCode 2 1).comp
    ((Primrec.const ratMaxCode).pair primrec_pair2)).of_eq fun _ ↦ rfl).to₂

/-- Tuple form of `comMax` as a binary primitive recursive partial function (`IsPrimrecTuple`). -/
theorem isPrimrecTuple_comMax :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (comMax (p 0) (p 1)) :=
  isPrimrecTuple_of_primrec₂Op primrec₂_comMax

/-- If `x` and `y` are computable real codes, then `comMax x y` is a computable real code of
`Max.max (comVal x) (comVal y)`. -/
theorem isCodeOfComputable_comMax {x y : ℕ} (hx : isCom x) (hy : isCom y) :
    IsCodeOfComputable (comMax x y) (Max.max (comVal x) (comVal y)) := by
  let fs : Fin 2 → PartFn 1 :=
    Fin.cons (universalRecFn 1 x) (Fin.cons (universalRecFn 1 y) Fin.elim0)
  have hcode : IsCodeOf (comMax x y) (partComp ratMaxPartFn fs) := by
    refine isCodeOf_comCode isCodeOf_ratMaxCode fun i ↦ ?_
    fin_cases i
    · exact isCodeOf_universalRecFn 1 x
    · exact isCodeOf_universalRecFn 1 y
  intro n
  obtain ⟨a, ha, hratA, hbndA⟩ := isCom_spec hx n
  obtain ⟨b, hb, hratB, hbndB⟩ := isCom_spec hy n
  refine ⟨ratMax a b, ?_, isRat_ratMax hratA hratB, ?_⟩
  · rw [← hcode (fun _ ↦ n), mem_partComp_iff]
    refine ⟨Fin.cons a (Fin.cons b Fin.elim0), fun i ↦ ?_, Part.mem_some _⟩
    fin_cases i
    · exact ha
    · exact hb
  · rw [ratVal_ratMax hratA hratB, Rat.cast_max]
    exact (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt hbndA hbndB)

/-- `comMax` preserves `isCom`. -/
theorem isCom_comMax {x y : ℕ} (hx : isCom x) (hy : isCom y) : isCom (comMax x y) :=
  (isCodeOfComputable_comMax hx hy).isCom

/-- `comMax` decodes to `Max.max (comVal x) (comVal y)` on computable real codes. -/
theorem comVal_comMax {x y : ℕ} (hx : isCom x) (hy : isCom y) :
    comVal (comMax x y) = Max.max (comVal x) (comVal y) :=
  (isCodeOfComputable_comMax hx hy).comVal_eq

end Papers.arxiv_2511_01414
