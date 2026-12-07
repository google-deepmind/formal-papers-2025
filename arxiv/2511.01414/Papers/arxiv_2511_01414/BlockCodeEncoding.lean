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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2511_01414.RecursionAndEncodings

/-!
# Block Code Encodings, Lexicographic Word Order, and Enumeration of Block Codes

This module formalizes Section V.C ("Encoding of Block Codes"), Section V.D ("Encoding of the Set
of all $(m, n)$ Block Codes"), and the primitive recursive lexicographic word order `LO` of Gkekas,
Mitsiou, Souldatos, and Karagiannidis (`arXiv:2511.01414v2`) under standard Lean axioms:

- Big-endian mixed-radix lexicographic bijection `lexWordEquiv : (Fin n → Fin M) ≃ Fin (M ^ n)`
  and primitive recursive 1-based lexicographic rank `lexOrder` (`LO`).
- Gödel sequence encodings `codeE`, `codeD`, `codeC` of deterministic block codes
  `InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m`, primitive recursive recognizers
  `isCodeE`, `isCodeD`, `isCodeC`, explicit inverse `decodeBlockCode`, bijection `codeBlockEquiv`,
  and exact cardinality `Set.ncard {c | isCodeC c M N m n} = M ^ (m * n) * m ^ (N ^ n)`.
- Primitive recursive membership complement `notInside`, $\mu$-recursive partial enumeration
  `parCodes`, and total enumeration `codes` of all $(m, n)$ block codes.

## Main declarations

- `lexWordEquiv`, `lexWordEquiv_apply_val`, `lexOrderAux`, `lexOrder`, `primrec₂_lexOrder`,
  `lexOrder_encodeTuple`: lexicographic word indexing and `LO`.
- `codeE`, `codeD`, `codeC`, `isCodeE`, `isCodeD`, `isCodeC`, `isPrimrecRel_isCodeE`,
  `isPrimrecRel_isCodeD`, `isPrimrecRel_isCodeC`, `primrecPred_isCodeE`, `primrecPred_isCodeD`,
  `primrecPred_isCodeC`, `codeC_injective`, `isCodeC_codeC`, `decodeBlockCode`,
  `decodeBlockCode_codeC`, `codeC_decodeBlockCode`, `codeBlockEquiv`, `finite_setOf_isCodeC`,
  `ncard_setOf_isCodeC`: block code encoding, decoding, and counting.
- `notInside`, `isPrimrecRel_notInside`, `primrecRel_notInside`, `notInside_encodeSeq_iff`,
  `parCodes`, `isMuRecTuple_parCodes`, `codes`, `isMuRecTuple_codes`, `exists_codes_of_pos`:
  $\mu$-recursive enumeration of all $(m, n)$ block codes.

## Source correspondence

- `main.tex` (Section V.C, Section V.D, and Section V.F):
  - Eq. (142)–(152): `codeE`, `codeD`, `codeC`, `isCodeE`, `isCodeD`, `isCodeC`,
    `codeBlockEquiv`, `ncard_setOf_isCodeC`.
  - Eq. (153)–(157): `notInside`, `parCodes`, `codes`, `exists_codes_of_pos`.
  - Eq. (175)–(179): `lexWordEquiv`, `lexOrderAux`, `lexOrder`, `primrec₂_lexOrder`,
    `lexOrder_encodeTuple`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_01414

/-! ### Private `IsPrimrecTuple` and `IsPrimrecRel` helpers for `classicalPrimeEncoding` -/

private lemma isPrimrecRel_seq :
    IsPrimrecRel fun x : Fin 1 → ℕ ↦ classicalPrimeEncoding.seq (x 0) :=
  isPrimrecRel_iff_primrecPred.2 <|
    classicalPrimeEncoding.primrecPred_seq.comp (Primrec.fin_app.comp .id (.const 0))

private lemma isPrimrecTuple_lh :
    IsPrimrecTuple fun x : Fin 1 → ℕ ↦ Part.some (classicalPrimeEncoding.lh (x 0)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_,
    classicalPrimeEncoding.primrec_lh.comp (Primrec.fin_app.comp .id (.const 0)), fun _ ↦ rfl⟩

private lemma isPrimrecTuple_proj :
    IsPrimrecTuple fun x : Fin 2 → ℕ ↦ Part.some (classicalPrimeEncoding.proj (x 0) (x 1)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, classicalPrimeEncoding.primrec₂_proj.comp
    (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1)), fun _ ↦ rfl⟩

private lemma isPrimrecTuple_proj₂ :
    IsPrimrecTuple fun x : Fin 3 → ℕ ↦
      Part.some (classicalPrimeEncoding.proj₂ (x 0) (x 1) (x 2)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, classicalPrimeEncoding.primrec_proj₂
    (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1))
    (Primrec.fin_app.comp .id (.const 2)), fun _ ↦ rfl⟩

private lemma isPrimrecTuple_app :
    IsPrimrecTuple fun x : Fin 2 → ℕ ↦ Part.some (classicalPrimeEncoding.app (x 0) (x 1)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, classicalPrimeEncoding.primrec₂_app.comp
    (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1)), fun _ ↦ rfl⟩

private lemma isPrimrecTuple_proj_const {n : ℕ} (i : Fin n) :
    IsPrimrecTuple fun x : Fin n → ℕ ↦ Part.some (x i) :=
  IsPrimrecTuple.proj n i

private lemma isPrimrecTuple_const_fn (n k : ℕ) :
    IsPrimrecTuple fun _ : Fin n → ℕ ↦ Part.some k :=
  IsPrimrecTuple.const n k

private lemma isPrimrecTuple_partComp_some {m n : ℕ} {f : (Fin m → ℕ) → ℕ}
    {g : Fin m → (Fin n → ℕ) → ℕ}
    (hf : IsPrimrecTuple fun c ↦ Part.some (f c))
    (hg : ∀ i, IsPrimrecTuple fun x ↦ Part.some (g i x)) :
    IsPrimrecTuple fun x ↦ Part.some (f fun i ↦ g i x) :=
  .of_eq (IsPrimrecTuple.comp (f := fun c ↦ Part.some (f c))
    (g := fun i x ↦ Part.some (g i x)) hf hg) fun x ↦ partComp_some f g x

private lemma isPrimrecTuple_dotSub_apply {n : ℕ} (f g : (Fin n → ℕ) → ℕ)
    (hf : IsPrimrecTuple fun x ↦ Part.some (f x))
    (hg : IsPrimrecTuple fun x ↦ Part.some (g x)) :
    IsPrimrecTuple fun x ↦ Part.some (f x - g x) :=
  isPrimrecTuple_partComp_some isPrimrecTuple_dotSub (g := Fin.cons f (Fin.cons g Fin.elim0))
    fun i ↦ by fin_cases i <;> assumption

private lemma isPrimrecTuple_mul_apply {n : ℕ} (f g : (Fin n → ℕ) → ℕ)
    (hf : IsPrimrecTuple fun x ↦ Part.some (f x))
    (hg : IsPrimrecTuple fun x ↦ Part.some (g x)) :
    IsPrimrecTuple fun x ↦ Part.some (f x * g x) :=
  isPrimrecTuple_partComp_some isPrimrecTuple_mul (g := Fin.cons f (Fin.cons g Fin.elim0))
    fun i ↦ by fin_cases i <;> assumption

private lemma isPrimrecTuple_pow_apply {n : ℕ} (f g : (Fin n → ℕ) → ℕ)
    (hf : IsPrimrecTuple fun x ↦ Part.some (f x))
    (hg : IsPrimrecTuple fun x ↦ Part.some (g x)) :
    IsPrimrecTuple fun x ↦ Part.some (f x ^ g x) :=
  isPrimrecTuple_partComp_some isPrimrecTuple_pow (g := Fin.cons f (Fin.cons g Fin.elim0))
    fun i ↦ by fin_cases i <;> assumption

private lemma isPrimrecTuple_proj_apply {n : ℕ} (u i : (Fin n → ℕ) → ℕ)
    (hu : IsPrimrecTuple fun x ↦ Part.some (u x))
    (hi : IsPrimrecTuple fun x ↦ Part.some (i x)) :
    IsPrimrecTuple fun x ↦ Part.some (classicalPrimeEncoding.proj (u x) (i x)) :=
  isPrimrecTuple_partComp_some isPrimrecTuple_proj (g := Fin.cons u (Fin.cons i Fin.elim0))
    fun k ↦ by fin_cases k <;> assumption

private lemma isPrimrecTuple_proj₂_apply {n : ℕ} (u i j : (Fin n → ℕ) → ℕ)
    (hu : IsPrimrecTuple fun x ↦ Part.some (u x))
    (hi : IsPrimrecTuple fun x ↦ Part.some (i x))
    (hj : IsPrimrecTuple fun x ↦ Part.some (j x)) :
    IsPrimrecTuple fun x ↦ Part.some (classicalPrimeEncoding.proj₂ (u x) (i x) (j x)) :=
  isPrimrecTuple_partComp_some isPrimrecTuple_proj₂
    (g := Fin.cons u (Fin.cons i (Fin.cons j Fin.elim0))) fun k ↦ by fin_cases k <;> assumption

private lemma isPrimrecTuple_lh_apply {n : ℕ} (u : (Fin n → ℕ) → ℕ)
    (hu : IsPrimrecTuple fun x ↦ Part.some (u x)) :
    IsPrimrecTuple fun x ↦ Part.some (classicalPrimeEncoding.lh (u x)) :=
  isPrimrecTuple_partComp_some isPrimrecTuple_lh (g := Fin.cons u Fin.elim0)
    fun k ↦ by fin_cases k; exact hu

private lemma isMuRecTuple_partComp_some_right {m n : ℕ} (f : PartFn m)
    (g : Fin m → (Fin n → ℕ) → ℕ) (hf : IsMuRecTuple f)
    (hg : ∀ i, IsMuRecTuple fun x ↦ Part.some (g i x)) :
    IsMuRecTuple fun x ↦ f (fun i ↦ g i x) :=
  .of_eq (IsMuRecTuple.comp hf (g := fun i x ↦ Part.some (g i x)) hg) fun x ↦
    partComp_some_right f g x

private lemma isPrimrecRel_of_eq {n : ℕ} {P Q : (Fin n → ℕ) → Prop}
    (hP : IsPrimrecRel P) (h : ∀ x, P x ↔ Q x) : IsPrimrecRel Q :=
  isPrimrecRel_iff_primrecPred.2 ((isPrimrecRel_iff_primrecPred.1 hP).of_eq h)

private lemma isPrimrecRel_seq_apply {n : ℕ} (u : (Fin n → ℕ) → ℕ)
    (hu : IsPrimrecTuple fun x ↦ Part.some (u x)) :
    IsPrimrecRel fun x ↦ classicalPrimeEncoding.seq (u x) :=
  isPrimrecRel_seq.comp (g := Fin.cons u Fin.elim0) fun k ↦ by fin_cases k; exact hu

private lemma isPrimrecRel_eq_apply {n : ℕ} (f g : (Fin n → ℕ) → ℕ)
    (hf : IsPrimrecTuple fun x ↦ Part.some (f x))
    (hg : IsPrimrecTuple fun x ↦ Part.some (g x)) :
    IsPrimrecRel fun x ↦ f x = g x :=
  isPrimrecRel_eq.comp (g := Fin.cons f (Fin.cons g Fin.elim0)) fun k ↦ by
    fin_cases k <;> assumption

private lemma isPrimrecRel_le_apply {n : ℕ} (f g : (Fin n → ℕ) → ℕ)
    (hf : IsPrimrecTuple fun x ↦ Part.some (f x))
    (hg : IsPrimrecTuple fun x ↦ Part.some (g x)) :
    IsPrimrecRel fun x ↦ f x ≤ g x :=
  isPrimrecRel_le.comp (g := Fin.cons f (Fin.cons g Fin.elim0)) fun k ↦ by
    fin_cases k <;> assumption

private lemma isPrimrecRel_lt_apply {n : ℕ} (f g : (Fin n → ℕ) → ℕ)
    (hf : IsPrimrecTuple fun x ↦ Part.some (f x))
    (hg : IsPrimrecTuple fun x ↦ Part.some (g x)) :
    IsPrimrecRel fun x ↦ f x < g x :=
  isPrimrecRel_lt.comp (g := Fin.cons f (Fin.cons g Fin.elim0)) fun k ↦ by
    fin_cases k <;> assumption

private lemma isPrimrecRel_forall_le_sub_one {n : ℕ} {P : (Fin (n + 1) → ℕ) → Prop}
    (hP : IsPrimrecRel P) (f : (Fin n → ℕ) → ℕ)
    (hf : IsPrimrecTuple fun x ↦ Part.some (f x)) :
    IsPrimrecRel fun x : Fin n → ℕ ↦ ∀ i ≤ f x - 1, P (Fin.cons i x) := by
  refine isPrimrecRel_of_eq
    (hP.forall_le.comp (g := Fin.cons (fun x ↦ f x - 1) (fun i x ↦ x i)) fun k ↦ ?_) fun x ↦ ?_
  · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
    · exact isPrimrecTuple_dotSub_apply _ _ hf (isPrimrecTuple_const_fn n 1)
    · exact isPrimrecTuple_proj_const r
  · simp only [Fin.cons_zero]; rfl

/-! ### Lexicographic word equivalence and primitive recursive `LO` (Eq. (175)–(179)) -/

/-- Big-endian mixed-radix lexicographic bijection `(Fin n → Fin M) ≃ Fin (M ^ n)`. -/
def lexWordEquiv (M : ℕ) : ∀ n : ℕ, (Fin n → Fin M) ≃ Fin (M ^ n)
  | 0 => (Equiv.ofUnique (Fin 0 → Fin M) (Fin 1)).trans (finCongr (pow_zero M).symm)
  | n + 1 =>
    ((Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin M).symm.trans
      ((Equiv.refl (Fin M)).prodCongr (lexWordEquiv M n))).trans
      (finProdFinEquiv.trans (finCongr (pow_succ' M n).symm))

/-- Mixed-radix base-`M` evaluation formula for `lexWordEquiv M n w`. -/
theorem lexWordEquiv_apply_val (M : ℕ) :
    ∀ (n : ℕ) (w : Fin n → Fin M),
      (lexWordEquiv M n w).1 = ∑ k : Fin n, (w k).1 * M ^ (n - 1 - k.1)
  | 0, w => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact congrArg Fin.val (Subsingleton.elim ((Equiv.ofUnique (Fin 0 → Fin M) (Fin 1)) w) 0)
  | n + 1, w => by
    rw [Fin.sum_univ_succ]
    change (lexWordEquiv M n (Fin.tail w)).1 + M ^ n * (w 0).1 =
      (w 0).1 * M ^ (n + 1 - 1 - 0) + ∑ i : Fin n, (w i.succ).1 * M ^ (n + 1 - 1 - i.succ.1)
    rw [lexWordEquiv_apply_val M n (Fin.tail w)]
    have hsum : (∑ i : Fin n, (w i.succ).1 * M ^ (n + 1 - 1 - i.succ.1)) =
        ∑ i : Fin n, (Fin.tail w i).1 * M ^ (n - 1 - i.1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (w i.succ).1 * M ^ (n + 1 - 1 - i.succ.1) = (w i.succ).1 * M ^ (n - 1 - i.1)
      congr 2; rw [Fin.val_succ]; omega
    rw [hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    ring

/-- Auxiliary primitive recursion `L(y, c, M)` for the 1-based lexicographic rank `LO(c, M)`
(Eq. (178)). -/
noncomputable def lexOrderAux (y c M : ℕ) : ℕ :=
  y.rec 1 fun r ih ↦
    ih + (classicalPrimeEncoding.proj c (classicalPrimeEncoding.lh c - (r + 1)) - 1) * M ^ r

/-- Base equation `L(0, c, M) = 1`. -/
@[simp]
theorem lexOrderAux_zero (c M : ℕ) : lexOrderAux 0 c M = 1 := rfl

/-- Step equation `L(y + 1, c, M) = L(y, c, M) + ((c)_{lh(c) ∸ (y + 1)} ∸ 1) · M^y`. -/
@[simp]
theorem lexOrderAux_succ (y c M : ℕ) :
    lexOrderAux (y + 1) c M =
      lexOrderAux y c M +
        (classicalPrimeEncoding.proj c (classicalPrimeEncoding.lh c - (y + 1)) - 1) * M ^ y :=
  rfl

/-- Primitive recursive 1-based lexicographic word rank `LO(c, M) = L(lh(c), c, M)` (Eq. (179)). -/
noncomputable def lexOrder (c M : ℕ) : ℕ :=
  lexOrderAux (classicalPrimeEncoding.lh c) c M

/-- Definitional unfolding of `lexOrder`. -/
theorem lexOrder_def (c M : ℕ) :
    lexOrder c M = lexOrderAux (classicalPrimeEncoding.lh c) c M := rfl

/-- `lexOrder` is binary primitive recursive. -/
theorem primrec₂_lexOrder : Primrec₂ lexOrder := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦
      q.2 + (classicalPrimeEncoding.proj p.1 (classicalPrimeEncoding.lh p.1 - (q.1 + 1)) - 1) *
        p.2 ^ q.1 := by
    have hidx : Primrec fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦
        classicalPrimeEncoding.lh z.1.1 - (z.2.1 + 1) :=
      Primrec.nat_sub.comp (classicalPrimeEncoding.primrec_lh.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
    have hdigit : Primrec fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦
        classicalPrimeEncoding.proj z.1.1 (classicalPrimeEncoding.lh z.1.1 - (z.2.1 + 1)) - 1 :=
      Primrec.nat_sub.comp
        (classicalPrimeEncoding.primrec_proj (Primrec.fst.comp Primrec.fst) hidx)
        (Primrec.const 1)
    have hterm : Primrec fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦
        (classicalPrimeEncoding.proj z.1.1 (classicalPrimeEncoding.lh z.1.1 - (z.2.1 + 1)) - 1) *
          z.1.2 ^ z.2.1 :=
      Primrec.nat_mul.comp hdigit
        (hpow.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    exact (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) hterm).to₂
  exact (Primrec.nat_rec' (classicalPrimeEncoding.primrec_lh.comp Primrec.fst)
    (Primrec.const 1) hstep).to₂

/-- `lexOrder` as a binary primitive recursive tuple function. -/
theorem isPrimrecTuple_lexOrder :
    IsPrimrecTuple fun p : Fin 2 → ℕ ↦ Part.some (lexOrder (p 0) (p 1)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, primrec₂_lexOrder.comp
    (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1)), fun _ ↦ rfl⟩

private lemma lexOrderAux_encodeTuple_le (M n : ℕ) (w : Fin n → Fin M) :
    ∀ y ≤ n,
      lexOrderAux y (classicalPrimeEncoding.encodeTuple (fun i : Fin n ↦ (w i).1 + 1)) M =
        1 + ∑ r ∈ Finset.range y,
          (if h : n - 1 - r < n then (w ⟨n - 1 - r, h⟩).1 else 0) * M ^ r
  | 0, _ => by simp
  | y + 1, hy => by
    have hy_le : y ≤ n := Nat.le_of_succ_le hy
    have hlt : n - (y + 1) < n := by omega
    have hlt' : n - 1 - y < n := by omega
    rw [lexOrderAux_succ, lexOrderAux_encodeTuple_le M n w y hy_le,
      classicalPrimeEncoding.lh_encodeTuple]
    have hproj : classicalPrimeEncoding.proj
        (classicalPrimeEncoding.encodeTuple (fun i : Fin n ↦ (w i).1 + 1)) (n - (y + 1)) =
        (w ⟨n - 1 - y, hlt'⟩).1 + 1 := by
      have heq_fin : (⟨n - (y + 1), hlt⟩ : Fin n) = ⟨n - 1 - y, hlt'⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [heq_fin] using classicalPrimeEncoding.proj_encodeTuple
        (fun i : Fin n ↦ (w i).1 + 1) ⟨n - (y + 1), hlt⟩
    rw [hproj, Nat.add_sub_cancel, Finset.sum_range_succ]
    split_ifs
    ac_rfl

/-- On 1-based sequence codes `⟨w_0 + 1, ..., w_{n-1} + 1⟩` of words `w : Fin n → Fin M`,
`lexOrder` equals `(lexWordEquiv M n w).1 + 1` (Eq. (177)). -/
theorem lexOrder_encodeTuple (M n : ℕ) (w : Fin n → Fin M) :
    lexOrder (classicalPrimeEncoding.encodeTuple (fun i : Fin n ↦ (w i).1 + 1)) M =
      (lexWordEquiv M n w).1 + 1 := by
  rw [lexOrder_def, classicalPrimeEncoding.lh_encodeTuple,
    lexOrderAux_encodeTuple_le M n w n le_rfl, lexWordEquiv_apply_val, add_comm]
  congr 1
  symm
  refine Finset.sum_bij (fun (k : Fin n) _ ↦ n - 1 - k.1)
    (fun k _ ↦ Finset.mem_range.2 (by omega))
    (fun k₁ _ k₂ _ h ↦ Fin.ext (by omega))
    (fun r hr ↦ ⟨⟨n - 1 - r, by rw [Finset.mem_range] at hr; omega⟩,
      Finset.mem_univ _, by rw [Finset.mem_range] at hr; dsimp; omega⟩)
    (fun k _ ↦ ?_)
  split_ifs with h
  · have hk : (⟨n - 1 - (n - 1 - k.1), h⟩ : Fin n) = k :=
      Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt k.2))
    rw [hk]
  · omega

/-! ### Block code encodings and primitive recursive recognizers (Section V.C) -/

/-- Sequence encoding `Code_E(E)` of the encoder `C.encoder : Fin m → (Fin n → Fin M)`
(Eq. (142)–(143)). -/
noncomputable def codeE {M N n m : ℕ}
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) : ℕ :=
  classicalPrimeEncoding.encodeTuple fun i : Fin m ↦
    classicalPrimeEncoding.encodeTuple fun j : Fin n ↦ (C.encoder i j).1 + 1

/-- Definitional unfolding of `codeE`. -/
theorem codeE_def {M N n m : ℕ}
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    codeE C = classicalPrimeEncoding.encodeTuple fun i : Fin m ↦
      classicalPrimeEncoding.encodeTuple fun j : Fin n ↦ (C.encoder i j).1 + 1 := rfl

/-- Sequence encoding `Code_D(D)` of the decoder `C.decoder : (Fin n → Fin N) → Fin m` in
lexicographic word order (Eq. (144)). -/
noncomputable def codeD {M N n m : ℕ}
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) : ℕ :=
  classicalPrimeEncoding.encodeTuple fun k : Fin (N ^ n) ↦
    (C.decoder ((lexWordEquiv N n).symm k)).1 + 1

/-- Definitional unfolding of `codeD`. -/
theorem codeD_def {M N n m : ℕ}
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    codeD C = classicalPrimeEncoding.encodeTuple fun k : Fin (N ^ n) ↦
      (C.decoder ((lexWordEquiv N n).symm k)).1 + 1 := rfl

/-- Sequence encoding `Code_C(C) = ⟨Code_E(E), Code_D(D)⟩` of a block code `C` (Eq. (145)). -/
noncomputable def codeC {M N n m : ℕ}
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) : ℕ :=
  classicalPrimeEncoding.encodeTuple (Fin.cons (codeE C) (Fin.cons (codeD C) Fin.elim0))

/-- Definitional unfolding of `codeC`. -/
theorem codeC_def {M N n m : ℕ}
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    codeC C =
      classicalPrimeEncoding.encodeTuple (Fin.cons (codeE C) (Fin.cons (codeD C) Fin.elim0)) :=
  rfl

/-- `codeC` is injective on `ChannelBlockCode (Fin M) (Fin N) n m`. -/
theorem codeC_injective {M N n m : ℕ} : Function.Injective (@codeC M N n m) := by
  intro C₁ C₂ h
  have htuple := classicalPrimeEncoding.encodeTuple_injective h
  have hE : codeE C₁ = codeE C₂ := congrFun htuple 0
  have hD : codeD C₁ = codeD C₂ := congrFun htuple 1
  have hE_fn := classicalPrimeEncoding.encodeTuple_injective hE
  have hD_fn := classicalPrimeEncoding.encodeTuple_injective hD
  ext i : 2
  · funext j
    have hi := classicalPrimeEncoding.encodeTuple_injective (congrFun hE_fn i)
    exact Fin.ext (Nat.succ.inj (congrFun hi j))
  · have hk := congrFun hD_fn (lexWordEquiv N n i)
    simp only [Equiv.symm_apply_apply] at hk
    exact Fin.ext (Nat.succ.inj hk)

/-- Recognizer predicate `isCode_E(c, M, N, m, n)` for valid encoder codes (Eq. (148)). -/
def isCodeE (c M _N m n : ℕ) : Prop :=
  0 < M ∧ 0 < m ∧ 0 < n ∧ classicalPrimeEncoding.seq c ∧ classicalPrimeEncoding.lh c = m ∧
    ∀ i ≤ m - 1, classicalPrimeEncoding.seq (classicalPrimeEncoding.proj c i) ∧
      classicalPrimeEncoding.lh (classicalPrimeEncoding.proj c i) = n ∧
      ∀ j ≤ n - 1, 1 ≤ classicalPrimeEncoding.proj₂ c i j ∧
        classicalPrimeEncoding.proj₂ c i j ≤ M

/-- Definitional unfolding of `isCodeE`. -/
theorem isCodeE_def (c M N m n : ℕ) :
    isCodeE c M N m n =
      (0 < M ∧ 0 < m ∧ 0 < n ∧ classicalPrimeEncoding.seq c ∧ classicalPrimeEncoding.lh c = m ∧
        ∀ i ≤ m - 1, classicalPrimeEncoding.seq (classicalPrimeEncoding.proj c i) ∧
          classicalPrimeEncoding.lh (classicalPrimeEncoding.proj c i) = n ∧
          ∀ j ≤ n - 1, 1 ≤ classicalPrimeEncoding.proj₂ c i j ∧
            classicalPrimeEncoding.proj₂ c i j ≤ M) := rfl

/-- Characterization of `isCodeE`. -/
@[simp, grind =]
theorem isCodeE_iff (c M N m n : ℕ) :
    isCodeE c M N m n ↔
      0 < M ∧ 0 < m ∧ 0 < n ∧ classicalPrimeEncoding.seq c ∧ classicalPrimeEncoding.lh c = m ∧
        ∀ i ≤ m - 1, classicalPrimeEncoding.seq (classicalPrimeEncoding.proj c i) ∧
          classicalPrimeEncoding.lh (classicalPrimeEncoding.proj c i) = n ∧
          ∀ j ≤ n - 1, 1 ≤ classicalPrimeEncoding.proj₂ c i j ∧
            classicalPrimeEncoding.proj₂ c i j ≤ M := Iff.rfl

/-- Recognizer predicate `isCode_D(c, M, N, m, n)` for valid decoder codes (Eq. (150)). -/
def isCodeD (c _M N m n : ℕ) : Prop :=
  0 < N ∧ 0 < m ∧ 0 < n ∧ classicalPrimeEncoding.seq c ∧ classicalPrimeEncoding.lh c = N ^ n ∧
    ∀ i ≤ N ^ n - 1, 1 ≤ classicalPrimeEncoding.proj c i ∧ classicalPrimeEncoding.proj c i ≤ m

/-- Definitional unfolding of `isCodeD`. -/
theorem isCodeD_def (c M N m n : ℕ) :
    isCodeD c M N m n =
      (0 < N ∧ 0 < m ∧ 0 < n ∧ classicalPrimeEncoding.seq c ∧ classicalPrimeEncoding.lh c = N ^ n ∧
        ∀ i ≤ N ^ n - 1, 1 ≤ classicalPrimeEncoding.proj c i ∧
          classicalPrimeEncoding.proj c i ≤ m) := rfl

/-- Characterization of `isCodeD`. -/
@[simp, grind =]
theorem isCodeD_iff (c M N m n : ℕ) :
    isCodeD c M N m n ↔
      0 < N ∧ 0 < m ∧ 0 < n ∧ classicalPrimeEncoding.seq c ∧ classicalPrimeEncoding.lh c = N ^ n ∧
        ∀ i ≤ N ^ n - 1, 1 ≤ classicalPrimeEncoding.proj c i ∧
          classicalPrimeEncoding.proj c i ≤ m := Iff.rfl

/-- Recognizer predicate `isCode_C(c, M, N, m, n)` for valid block code encodings (Eq. (151)). -/
def isCodeC (c M N m n : ℕ) : Prop :=
  classicalPrimeEncoding.seq c ∧ classicalPrimeEncoding.lh c = 2 ∧
    isCodeE (classicalPrimeEncoding.proj c 0) M N m n ∧
    isCodeD (classicalPrimeEncoding.proj c 1) M N m n

/-- Definitional unfolding of `isCodeC`. -/
theorem isCodeC_def (c M N m n : ℕ) :
    isCodeC c M N m n =
      (classicalPrimeEncoding.seq c ∧ classicalPrimeEncoding.lh c = 2 ∧
        isCodeE (classicalPrimeEncoding.proj c 0) M N m n ∧
        isCodeD (classicalPrimeEncoding.proj c 1) M N m n) := rfl

/-- Characterization of `isCodeC`. -/
@[simp, grind =]
theorem isCodeC_iff (c M N m n : ℕ) :
    isCodeC c M N m n ↔
      classicalPrimeEncoding.seq c ∧ classicalPrimeEncoding.lh c = 2 ∧
        isCodeE (classicalPrimeEncoding.proj c 0) M N m n ∧
        isCodeD (classicalPrimeEncoding.proj c 1) M N m n := Iff.rfl

/-- `isCodeE` is a 5-ary primitive recursive relation. -/
theorem isPrimrecRel_isCodeE :
    IsPrimrecRel fun args : Fin 5 → ℕ ↦ isCodeE (args 0) (args 1) (args 2) (args 3) (args 4) := by
  have hinner : IsPrimrecRel fun z : Fin 7 → ℕ ↦
      1 ≤ classicalPrimeEncoding.proj₂ (z 2) (z 1) (z 0) ∧
        classicalPrimeEncoding.proj₂ (z 2) (z 1) (z 0) ≤ z 3 :=
    (isPrimrecRel_le_apply _ _ (isPrimrecTuple_const_fn 7 1)
      (isPrimrecTuple_proj₂_apply _ _ _ (isPrimrecTuple_proj_const 2)
        (isPrimrecTuple_proj_const 1) (isPrimrecTuple_proj_const 0))).and
      (isPrimrecRel_le_apply _ _
        (isPrimrecTuple_proj₂_apply _ _ _ (isPrimrecTuple_proj_const 2)
          (isPrimrecTuple_proj_const 1) (isPrimrecTuple_proj_const 0))
        (isPrimrecTuple_proj_const 3))
  have hforall_j : IsPrimrecRel fun w : Fin 6 → ℕ ↦
      ∀ j ≤ w 5 - 1, 1 ≤ classicalPrimeEncoding.proj₂ (w 1) (w 0) j ∧
        classicalPrimeEncoding.proj₂ (w 1) (w 0) j ≤ w 2 :=
    isPrimrecRel_forall_le_sub_one hinner (fun w ↦ w 5) (isPrimrecTuple_proj_const 5)
  have hmid : IsPrimrecRel fun w : Fin 6 → ℕ ↦
      classicalPrimeEncoding.seq (classicalPrimeEncoding.proj (w 1) (w 0)) ∧
        classicalPrimeEncoding.lh (classicalPrimeEncoding.proj (w 1) (w 0)) = w 5 ∧
        ∀ j ≤ w 5 - 1, 1 ≤ classicalPrimeEncoding.proj₂ (w 1) (w 0) j ∧
          classicalPrimeEncoding.proj₂ (w 1) (w 0) j ≤ w 2 :=
    (isPrimrecRel_seq_apply _
      (isPrimrecTuple_proj_apply _ _
        (isPrimrecTuple_proj_const 1) (isPrimrecTuple_proj_const 0))).and
      ((isPrimrecRel_eq_apply _ _
        (isPrimrecTuple_lh_apply _ (isPrimrecTuple_proj_apply _ _
          (isPrimrecTuple_proj_const 1) (isPrimrecTuple_proj_const 0)))
        (isPrimrecTuple_proj_const 5)).and hforall_j)
  have hforall_i : IsPrimrecRel fun args : Fin 5 → ℕ ↦
      ∀ i ≤ args 3 - 1,
        classicalPrimeEncoding.seq (classicalPrimeEncoding.proj (args 0) i) ∧
        classicalPrimeEncoding.lh (classicalPrimeEncoding.proj (args 0) i) = args 4 ∧
        ∀ j ≤ args 4 - 1, 1 ≤ classicalPrimeEncoding.proj₂ (args 0) i j ∧
          classicalPrimeEncoding.proj₂ (args 0) i j ≤ args 1 :=
    isPrimrecRel_forall_le_sub_one hmid (fun args ↦ args 3) (isPrimrecTuple_proj_const 3)
  have hhead : IsPrimrecRel fun args : Fin 5 → ℕ ↦
      0 < args 1 ∧ 0 < args 3 ∧ 0 < args 4 ∧
        classicalPrimeEncoding.seq (args 0) ∧ classicalPrimeEncoding.lh (args 0) = args 3 :=
    (isPrimrecRel_lt_apply _ _ (isPrimrecTuple_const_fn 5 0) (isPrimrecTuple_proj_const 1)).and <|
      (isPrimrecRel_lt_apply _ _ (isPrimrecTuple_const_fn 5 0) (isPrimrecTuple_proj_const 3)).and <|
      (isPrimrecRel_lt_apply _ _ (isPrimrecTuple_const_fn 5 0) (isPrimrecTuple_proj_const 4)).and <|
      (isPrimrecRel_seq_apply _ (isPrimrecTuple_proj_const 0)).and
      (isPrimrecRel_eq_apply _ _ (isPrimrecTuple_lh_apply _ (isPrimrecTuple_proj_const 0))
        (isPrimrecTuple_proj_const 3))
  exact isPrimrecRel_of_eq (hhead.and hforall_i) fun args ↦ by
    simp only [isCodeE_iff, and_assoc]

/-- `isCodeD` is a 5-ary primitive recursive relation. -/
theorem isPrimrecRel_isCodeD :
    IsPrimrecRel fun args : Fin 5 → ℕ ↦ isCodeD (args 0) (args 1) (args 2) (args 3) (args 4) := by
  have hinner : IsPrimrecRel fun w : Fin 6 → ℕ ↦
      1 ≤ classicalPrimeEncoding.proj (w 1) (w 0) ∧
        classicalPrimeEncoding.proj (w 1) (w 0) ≤ w 4 :=
    (isPrimrecRel_le_apply _ _ (isPrimrecTuple_const_fn 6 1)
      (isPrimrecTuple_proj_apply _ _ (isPrimrecTuple_proj_const 1)
        (isPrimrecTuple_proj_const 0))).and
      (isPrimrecRel_le_apply _ _
        (isPrimrecTuple_proj_apply _ _ (isPrimrecTuple_proj_const 1) (isPrimrecTuple_proj_const 0))
        (isPrimrecTuple_proj_const 4))
  have hpow5 : IsPrimrecTuple fun args : Fin 5 → ℕ ↦ Part.some (args 2 ^ args 4) :=
    isPrimrecTuple_pow_apply _ _ (isPrimrecTuple_proj_const 2) (isPrimrecTuple_proj_const 4)
  have hforall_i : IsPrimrecRel fun args : Fin 5 → ℕ ↦
      ∀ i ≤ args 2 ^ args 4 - 1, 1 ≤ classicalPrimeEncoding.proj (args 0) i ∧
        classicalPrimeEncoding.proj (args 0) i ≤ args 3 :=
    isPrimrecRel_forall_le_sub_one hinner (fun args ↦ args 2 ^ args 4) hpow5
  have hhead : IsPrimrecRel fun args : Fin 5 → ℕ ↦
      0 < args 2 ∧ 0 < args 3 ∧ 0 < args 4 ∧
        classicalPrimeEncoding.seq (args 0) ∧
        classicalPrimeEncoding.lh (args 0) = args 2 ^ args 4 :=
    (isPrimrecRel_lt_apply _ _ (isPrimrecTuple_const_fn 5 0) (isPrimrecTuple_proj_const 2)).and <|
      (isPrimrecRel_lt_apply _ _ (isPrimrecTuple_const_fn 5 0) (isPrimrecTuple_proj_const 3)).and <|
      (isPrimrecRel_lt_apply _ _ (isPrimrecTuple_const_fn 5 0) (isPrimrecTuple_proj_const 4)).and <|
      (isPrimrecRel_seq_apply _ (isPrimrecTuple_proj_const 0)).and
      (isPrimrecRel_eq_apply _ _ (isPrimrecTuple_lh_apply _ (isPrimrecTuple_proj_const 0)) hpow5)
  exact isPrimrecRel_of_eq (hhead.and hforall_i) fun args ↦ by
    simp only [isCodeD_iff, and_assoc]

/-- `isCodeC` is a 5-ary primitive recursive relation. -/
theorem isPrimrecRel_isCodeC :
    IsPrimrecRel fun args : Fin 5 → ℕ ↦ isCodeC (args 0) (args 1) (args 2) (args 3) (args 4) := by
  have hE : IsPrimrecRel fun args : Fin 5 → ℕ ↦
      isCodeE (classicalPrimeEncoding.proj (args 0) 0) (args 1) (args 2) (args 3) (args 4) :=
    isPrimrecRel_isCodeE.comp (g := Fin.cons (fun a ↦ classicalPrimeEncoding.proj (a 0) 0)
      (fun i a ↦ a i.succ)) fun k ↦ by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
      · exact isPrimrecTuple_proj_apply _ _ (isPrimrecTuple_proj_const 0)
          (isPrimrecTuple_const_fn 5 0)
      · exact isPrimrecTuple_proj_const r.succ
  have hD : IsPrimrecRel fun args : Fin 5 → ℕ ↦
      isCodeD (classicalPrimeEncoding.proj (args 0) 1) (args 1) (args 2) (args 3) (args 4) :=
    isPrimrecRel_isCodeD.comp (g := Fin.cons (fun a ↦ classicalPrimeEncoding.proj (a 0) 1)
      (fun i a ↦ a i.succ)) fun k ↦ by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
      · exact isPrimrecTuple_proj_apply _ _ (isPrimrecTuple_proj_const 0)
          (isPrimrecTuple_const_fn 5 1)
      · exact isPrimrecTuple_proj_const r.succ
  have hhead : IsPrimrecRel fun args : Fin 5 → ℕ ↦
      classicalPrimeEncoding.seq (args 0) ∧ classicalPrimeEncoding.lh (args 0) = 2 :=
    (isPrimrecRel_seq_apply _ (isPrimrecTuple_proj_const 0)).and
      (isPrimrecRel_eq_apply _ _ (isPrimrecTuple_lh_apply _ (isPrimrecTuple_proj_const 0))
        (isPrimrecTuple_const_fn 5 2))
  exact isPrimrecRel_of_eq (hhead.and (hE.and hD)) fun args ↦ by simp only [isCodeC_iff, and_assoc]

/-- `isCodeE` as a Mathlib `PrimrecPred` on 5-tuples. -/
theorem primrecPred_isCodeE :
    PrimrecPred fun args : Fin 5 → ℕ ↦ isCodeE (args 0) (args 1) (args 2) (args 3) (args 4) :=
  isPrimrecRel_iff_primrecPred.1 isPrimrecRel_isCodeE

/-- `isCodeD` as a Mathlib `PrimrecPred` on 5-tuples. -/
theorem primrecPred_isCodeD :
    PrimrecPred fun args : Fin 5 → ℕ ↦ isCodeD (args 0) (args 1) (args 2) (args 3) (args 4) :=
  isPrimrecRel_iff_primrecPred.1 isPrimrecRel_isCodeD

/-- `isCodeC` as a Mathlib `PrimrecPred` on 5-tuples. -/
theorem primrecPred_isCodeC :
    PrimrecPred fun args : Fin 5 → ℕ ↦ isCodeC (args 0) (args 1) (args 2) (args 3) (args 4) :=
  isPrimrecRel_iff_primrecPred.1 isPrimrecRel_isCodeC

/-- `codeE C` satisfies `isCodeE` whenever `M, m, n > 0`. -/
theorem isCodeE_codeE {M N n m : ℕ} (hM : 0 < M) (hm : 0 < m) (hn : 0 < n)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    isCodeE (codeE C) M N m n := by
  refine ⟨hM, hm, hn, classicalPrimeEncoding.seq_encodeTuple _,
    classicalPrimeEncoding.lh_encodeTuple _, fun i hi ↦ ?_⟩
  have him : i < m := by omega
  let fi : Fin m := ⟨i, him⟩
  have hpi : classicalPrimeEncoding.proj (codeE C) i =
      classicalPrimeEncoding.encodeTuple (fun j : Fin n ↦ (C.encoder fi j).1 + 1) := by
    simpa [codeE_def, fi] using classicalPrimeEncoding.proj_encodeTuple
      (fun r : Fin m ↦
        classicalPrimeEncoding.encodeTuple (fun j : Fin n ↦ (C.encoder r j).1 + 1)) fi
  refine ⟨hpi ▸ classicalPrimeEncoding.seq_encodeTuple _,
    by rw [hpi, classicalPrimeEncoding.lh_encodeTuple], fun j hj ↦ ?_⟩
  have hjn : j < n := by omega
  let fj : Fin n := ⟨j, hjn⟩
  have hpij : classicalPrimeEncoding.proj₂ (codeE C) i j = (C.encoder fi fj).1 + 1 := by
    rw [classicalPrimeEncoding.proj₂_def, hpi]
    simpa [fj] using classicalPrimeEncoding.proj_encodeTuple
      (fun r : Fin n ↦ (C.encoder fi r).1 + 1) fj
  rw [hpij]
  exact ⟨Nat.succ_pos _, (C.encoder fi fj).2⟩

/-- `codeD C` satisfies `isCodeD` whenever `N, m, n > 0`. -/
theorem isCodeD_codeD {M N n m : ℕ} (hN : 0 < N) (hm : 0 < m) (hn : 0 < n)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    isCodeD (codeD C) M N m n := by
  refine ⟨hN, hm, hn, classicalPrimeEncoding.seq_encodeTuple _,
    classicalPrimeEncoding.lh_encodeTuple _, fun i hi ↦ ?_⟩
  have hpow : 0 < N ^ n := pow_pos hN n
  have hiN : i < N ^ n := by omega
  let fi : Fin (N ^ n) := ⟨i, hiN⟩
  have hpi : classicalPrimeEncoding.proj (codeD C) i =
      (C.decoder ((lexWordEquiv N n).symm fi)).1 + 1 := by
    simpa [codeD_def, fi] using classicalPrimeEncoding.proj_encodeTuple
      (fun k : Fin (N ^ n) ↦ (C.decoder ((lexWordEquiv N n).symm k)).1 + 1) fi
  rw [hpi]
  exact ⟨Nat.succ_pos _, (C.decoder ((lexWordEquiv N n).symm fi)).2⟩

/-- `codeC C` satisfies `isCodeC` whenever `M, N, m, n > 0`. -/
theorem isCodeC_codeC {M N n m : ℕ} (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    isCodeC (codeC C) M N m n := by
  refine ⟨classicalPrimeEncoding.seq_encodeTuple _, classicalPrimeEncoding.lh_encodeTuple _, ?_, ?_⟩
  · have hp0 : classicalPrimeEncoding.proj (codeC C) 0 = codeE C :=
      classicalPrimeEncoding.proj_encodeTuple
        (Fin.cons (codeE C) (Fin.cons (codeD C) Fin.elim0)) 0
    rw [hp0]; exact isCodeE_codeE hM hm hn C
  · have hp1 : classicalPrimeEncoding.proj (codeC C) 1 = codeD C :=
      classicalPrimeEncoding.proj_encodeTuple
        (Fin.cons (codeE C) (Fin.cons (codeD C) Fin.elim0)) 1
    rw [hp1]; exact isCodeD_codeD hN hm hn C

/-- Explicit decoder mapping any natural number `c` (when `M, N, m, n > 0`) to a deterministic
`(n, m)` block code over `Fin M` and `Fin N`, inverting `codeC` on `isCodeC`. -/
noncomputable def decodeBlockCode (c M N n m : ℕ) (hM : 0 < M) (_hN : 0 < N) (hm : 0 < m)
    (_hn : 0 < n) : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m where
  encoder i j :=
    ⟨(classicalPrimeEncoding.proj₂ (classicalPrimeEncoding.proj c 0) i j - 1) % M,
      Nat.mod_lt _ hM⟩
  decoder y :=
    ⟨(classicalPrimeEncoding.proj (classicalPrimeEncoding.proj c 1) (lexWordEquiv N n y) - 1) % m,
      Nat.mod_lt _ hm⟩

/-- Definitional unfolding of `decodeBlockCode`. -/
theorem decodeBlockCode_def (c M N n m : ℕ) (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n) :
    decodeBlockCode c M N n m hM hN hm hn =
      { encoder := fun i j ↦
          ⟨(classicalPrimeEncoding.proj₂ (classicalPrimeEncoding.proj c 0) i j - 1) % M,
            Nat.mod_lt _ hM⟩
        decoder := fun y ↦
          ⟨(classicalPrimeEncoding.proj (classicalPrimeEncoding.proj c 1) (lexWordEquiv N n y) - 1)
            % m, Nat.mod_lt _ hm⟩ } := rfl

/-- `decodeBlockCode` is a left inverse to `codeC`. -/
theorem decodeBlockCode_codeC {M N n m : ℕ} (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n)
    (C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :
    decodeBlockCode (codeC C) M N n m hM hN hm hn = C := by
  ext i : 2
  · funext j
    apply Fin.ext
    dsimp only [decodeBlockCode]
    have hp0 : classicalPrimeEncoding.proj (codeC C) 0 = codeE C :=
      classicalPrimeEncoding.proj_encodeTuple
        (Fin.cons (codeE C) (Fin.cons (codeD C) Fin.elim0)) 0
    have hpi : classicalPrimeEncoding.proj (codeE C) i =
        classicalPrimeEncoding.encodeTuple (fun r : Fin n ↦ (C.encoder i r).1 + 1) :=
      classicalPrimeEncoding.proj_encodeTuple
        (fun r : Fin m ↦
          classicalPrimeEncoding.encodeTuple (fun s : Fin n ↦ (C.encoder r s).1 + 1)) i
    have hpij : classicalPrimeEncoding.proj₂ (codeE C) i j = (C.encoder i j).1 + 1 := by
      rw [classicalPrimeEncoding.proj₂_def, hpi]
      exact classicalPrimeEncoding.proj_encodeTuple (fun r : Fin n ↦ (C.encoder i r).1 + 1) j
    rw [hp0, hpij, Nat.add_sub_cancel, Nat.mod_eq_of_lt (C.encoder i j).2]
  · apply Fin.ext
    dsimp only [decodeBlockCode]
    have hp1 : classicalPrimeEncoding.proj (codeC C) 1 = codeD C :=
      classicalPrimeEncoding.proj_encodeTuple
        (Fin.cons (codeE C) (Fin.cons (codeD C) Fin.elim0)) 1
    have hpk :
        classicalPrimeEncoding.proj (codeD C) (lexWordEquiv N n i) = (C.decoder i).1 + 1 := by
      have h := classicalPrimeEncoding.proj_encodeTuple
        (fun k : Fin (N ^ n) ↦ (C.decoder ((lexWordEquiv N n).symm k)).1 + 1) (lexWordEquiv N n i)
      rw [Equiv.symm_apply_apply] at h
      exact h
    rw [hp1, hpk, Nat.add_sub_cancel, Nat.mod_eq_of_lt (C.decoder i).2]

private lemma encodeTuple_proj_eq {u n : ℕ} (hseq : classicalPrimeEncoding.seq u)
    (hlh : classicalPrimeEncoding.lh u = n) :
    classicalPrimeEncoding.encodeTuple (fun i : Fin n ↦ classicalPrimeEncoding.proj u i) = u := by
  obtain ⟨l, rfl⟩ := (classicalPrimeEncoding.seq_iff u).1 hseq
  have hlen : l.length = n := by simpa [classicalPrimeEncoding.lh_encodeSeq] using hlh
  rw [classicalPrimeEncoding.encodeTuple_def]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
  have hin : i < n := by simpa using hi1
  simp only [List.getElem_ofFn]
  simpa using classicalPrimeEncoding.proj_encodeSeq l ⟨i, hlen.symm ▸ hin⟩

/-- `decodeBlockCode` is a right inverse to `codeC` on `isCodeC`. -/
theorem codeC_decodeBlockCode {c M N n m : ℕ} (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n)
    (hc : isCodeC c M N m n) :
    codeC (decodeBlockCode c M N n m hM hN hm hn) = c := by
  rcases hc with ⟨hseq, hlh, hE, hD⟩
  let C := decodeBlockCode c M N n m hM hN hm hn
  have hE_eq : codeE C = classicalPrimeEncoding.proj c 0 := by
    rcases hE with ⟨_, _, _, hseqE, hlhE, hrows⟩
    rw [codeE_def]
    conv_rhs => rw [← encodeTuple_proj_eq hseqE hlhE]
    congr 1; funext i
    have hi : i.1 ≤ m - 1 := by omega
    rcases hrows i.1 hi with ⟨hseq_i, hlh_i, hentries⟩
    conv_rhs => rw [← encodeTuple_proj_eq hseq_i hlh_i]
    congr 1; funext j
    have hj : j.1 ≤ n - 1 := by omega
    rcases hentries j.1 hj with ⟨h1, hM'⟩
    dsimp only [C, decodeBlockCode]
    have hlt : classicalPrimeEncoding.proj₂ (classicalPrimeEncoding.proj c 0) i j - 1 < M := by
      omega
    rw [Nat.mod_eq_of_lt hlt]
    exact Nat.sub_add_cancel h1
  have hD_eq : codeD C = classicalPrimeEncoding.proj c 1 := by
    rcases hD with ⟨_, _, _, hseqD, hlhD, hentries⟩
    rw [codeD_def]
    conv_rhs => rw [← encodeTuple_proj_eq hseqD hlhD]
    congr 1; funext k
    have hpow : 0 < N ^ n := pow_pos hN n
    have hk : k.1 ≤ N ^ n - 1 := by omega
    rcases hentries k.1 hk with ⟨h1, hm'⟩
    dsimp only [C, decodeBlockCode]
    rw [Equiv.apply_symm_apply]
    have hlt : classicalPrimeEncoding.proj (classicalPrimeEncoding.proj c 1) k - 1 < m := by
      omega
    rw [Nat.mod_eq_of_lt hlt]
    exact Nat.sub_add_cancel h1
  rw [codeC_def, hE_eq, hD_eq]
  conv_rhs => rw [← encodeTuple_proj_eq hseq hlh]
  congr 1; funext k; fin_cases k <;> rfl

/-- Bijection between `ChannelBlockCode (Fin M) (Fin N) n m` and `{c : ℕ // isCodeC c M N m n}`
when `M, N, m, n > 0`. -/
noncomputable def codeBlockEquiv (M N n m : ℕ) (hM : 0 < M) (hN : 0 < N) (hm : 0 < m)
    (hn : 0 < n) : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m ≃
      {c : ℕ // isCodeC c M N m n} where
  toFun C := ⟨codeC C, isCodeC_codeC hM hN hm hn C⟩
  invFun u := decodeBlockCode u.1 M N n m hM hN hm hn
  left_inv C := decodeBlockCode_codeC hM hN hm hn C
  right_inv u := Subtype.ext (codeC_decodeBlockCode hM hN hm hn u.2)

/-- For all `M, N, m, n : ℕ`, the set `{c : ℕ | isCodeC c M N m n}` is finite. -/
theorem finite_setOf_isCodeC (M N m n : ℕ) : {c : ℕ | isCodeC c M N m n}.Finite := by
  by_cases hpos : 0 < M ∧ 0 < N ∧ 0 < m ∧ 0 < n
  · rcases hpos with ⟨hM, hN, hm, hn⟩
    let e : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m ≃
        (Fin m → (Fin n → Fin M)) × ((Fin n → Fin N) → Fin m) :=
      { toFun := fun C ↦ (C.encoder, C.decoder)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have _ : Finite (InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) :=
      Finite.of_equiv _ e.symm
    refine (Set.finite_range (@codeC M N n m)).subset fun c hc ↦ ?_
    exact ⟨decodeBlockCode c M N n m hM hN hm hn, codeC_decodeBlockCode hM hN hm hn hc⟩
  · have hemp : {c : ℕ | isCodeC c M N m n} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, ⟨hM, hm, hn, _⟩, ⟨hN, _⟩⟩
      exact hpos ⟨hM, hN, hm, hn⟩
    rw [hemp]; exact Set.finite_empty

private lemma natCard_channelBlockCode (M N n m : ℕ) :
    Nat.card (InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m) =
      M ^ (m * n) * m ^ (N ^ n) := by
  let e : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m ≃
      (Fin m → (Fin n → Fin M)) × ((Fin n → Fin N) → Fin m) :=
    { toFun := fun C ↦ (C.encoder, C.decoder)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod]
  simp only [Nat.card_fun, Nat.card_fin]
  rw [← pow_mul, mul_comm n m]

/-- Exact cardinality of `{c : ℕ // isCodeC c M N m n}` for `M, N, m, n > 0` (Eq. (152)). -/
theorem natCard_subtype_isCodeC {M N m n : ℕ} (hM : 0 < M) (hN : 0 < N) (hm : 0 < m)
    (hn : 0 < n) :
    Nat.card {c : ℕ // isCodeC c M N m n} = M ^ (m * n) * m ^ (N ^ n) := by
  rw [← Nat.card_congr (codeBlockEquiv M N n m hM hN hm hn), natCard_channelBlockCode]

/-- Exact cardinality `|{c ∈ ℕ | isCode_C(c, M, N, m, n)}| = M^{mn} · m^{N^n}` (Eq. (152)). -/
theorem ncard_setOf_isCodeC {M N m n : ℕ} (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n) :
    Set.ncard {c : ℕ | isCodeC c M N m n} = M ^ (m * n) * m ^ (N ^ n) := by
  have hrange : {c : ℕ | isCodeC c M N m n} = Set.range (@codeC M N n m) := by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hc ↦ ⟨decodeBlockCode c M N n m hM hN hm hn, codeC_decodeBlockCode hM hN hm hn hc⟩,
      fun ⟨C, hC⟩ ↦ hC ▸ isCodeC_codeC hM hN hm hn C⟩
  rw [hrange, Set.ncard_range_of_injective codeC_injective, natCard_channelBlockCode]

/-! ### Enumeration of all $(m, n)$ block codes (Section V.D, Eq. (153)–(157)) -/

/-- Primitive recursive relation `notInside(e, c)` holding iff `c` encodes a sequence not
containing `e` (Eq. (153)). -/
def notInside (e c : ℕ) : Prop :=
  classicalPrimeEncoding.seq c ∧
    (classicalPrimeEncoding.lh c > 0 →
      ∀ i ≤ classicalPrimeEncoding.lh c - 1, classicalPrimeEncoding.proj c i ≠ e)

/-- Definitional unfolding of `notInside`. -/
theorem notInside_def (e c : ℕ) :
    notInside e c =
      (classicalPrimeEncoding.seq c ∧
        (classicalPrimeEncoding.lh c > 0 →
          ∀ i ≤ classicalPrimeEncoding.lh c - 1, classicalPrimeEncoding.proj c i ≠ e)) := rfl

/-- Characterization of `notInside`. -/
@[simp, grind =]
theorem notInside_iff (e c : ℕ) :
    notInside e c ↔
      classicalPrimeEncoding.seq c ∧
        (classicalPrimeEncoding.lh c > 0 →
          ∀ i ≤ classicalPrimeEncoding.lh c - 1, classicalPrimeEncoding.proj c i ≠ e) := Iff.rfl

/-- `notInside` is a binary primitive recursive relation. -/
theorem isPrimrecRel_notInside : IsPrimrecRel fun p : Fin 2 → ℕ ↦ notInside (p 0) (p 1) := by
  have hinner : IsPrimrecRel fun z : Fin 3 → ℕ ↦
      classicalPrimeEncoding.proj (z 2) (z 0) ≠ z 1 :=
    (isPrimrecRel_eq_apply _ _
      (isPrimrecTuple_proj_apply _ _ (isPrimrecTuple_proj_const 2) (isPrimrecTuple_proj_const 0))
      (isPrimrecTuple_proj_const 1)).not
  have hforall : IsPrimrecRel fun p : Fin 2 → ℕ ↦
      ∀ i ≤ classicalPrimeEncoding.lh (p 1) - 1,
        classicalPrimeEncoding.proj (p 1) i ≠ p 0 :=
    isPrimrecRel_forall_le_sub_one hinner (fun p ↦ classicalPrimeEncoding.lh (p 1))
      (isPrimrecTuple_lh_apply _ (isPrimrecTuple_proj_const 1))
  have himp : IsPrimrecRel fun p : Fin 2 → ℕ ↦
      classicalPrimeEncoding.lh (p 1) > 0 →
        ∀ i ≤ classicalPrimeEncoding.lh (p 1) - 1, classicalPrimeEncoding.proj (p 1) i ≠ p 0 :=
    (isPrimrecRel_lt_apply _ _ (isPrimrecTuple_const_fn 2 0)
      (isPrimrecTuple_lh_apply _ (isPrimrecTuple_proj_const 1))).imp hforall
  exact isPrimrecRel_of_eq ((isPrimrecRel_seq_apply _ (isPrimrecTuple_proj_const 1)).and himp)
    fun p ↦ by simp only [notInside_iff]

/-- `notInside` as a Mathlib `PrimrecRel`. -/
theorem primrecRel_notInside : PrimrecRel notInside := by
  let g : Fin 2 → ℕ × ℕ → ℕ := fun i q ↦ if i = 0 then q.1 else q.2
  have hg : Primrec₂ g := Primrec.fin_curry₁.2 fun i ↦ by
    fin_cases i
    · exact Primrec.fst
    · exact Primrec.snd
  have hpair : Primrec fun q : ℕ × ℕ ↦ fun i : Fin 2 ↦ g i q := Primrec.fin_curry.2 hg.swap
  exact ((isPrimrecRel_iff_primrecPred.1 isPrimrecRel_notInside).comp hpair).of_eq fun q ↦ by
    simp [g]

/-- On sequence codes `encodeSeq l`, `notInside e (encodeSeq l)` holds iff `e ∉ l`. -/
theorem notInside_encodeSeq_iff {e : ℕ} {l : List ℕ} :
    notInside e (classicalPrimeEncoding.encodeSeq l) ↔ e ∉ l := by
  rw [notInside_iff, classicalPrimeEncoding.lh_encodeSeq]
  have hseq : classicalPrimeEncoding.seq (classicalPrimeEncoding.encodeSeq l) :=
    (classicalPrimeEncoding.seq_iff _).2 ⟨l, rfl⟩
  simp only [hseq, true_and]
  cases l with
  | nil => simp
  | cons a l' =>
    simp only [List.length_cons, Nat.succ_pos', true_implies, Nat.add_sub_cancel]
    constructor
    · intro h hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨i, hi, rfl⟩ := hmem
      have hi_le : i ≤ l'.length := by simp at hi; omega
      have hproj := classicalPrimeEncoding.proj_encodeSeq (a :: l') ⟨i, hi⟩
      exact h i hi_le (by simpa using hproj)
    · intro hnot i hi heq
      have hlt : i < (a :: l').length := by simp; omega
      have hproj := classicalPrimeEncoding.proj_encodeSeq (a :: l') ⟨i, hlt⟩
      simp only [Fin.getElem_fin] at hproj
      have hmem : (a :: l')[i]'hlt ∈ a :: l' := List.getElem_mem hlt
      rw [← hproj] at hmem
      exact hnot (heq ▸ hmem)

/-- Step search relation for `parCodes`: `z 0` is a valid `(M, N, m, n)` block code not yet in
the partial list `z 1`. -/
def parCodesStepRel (z : Fin 7 → ℕ) : Prop :=
  isCodeC (z 0) (z 3) (z 4) (z 5) (z 6) ∧ notInside (z 0) (z 1)

private lemma isPrimrecRel_parCodesStepRel : IsPrimrecRel parCodesStepRel :=
  (isPrimrecRel_isCodeC.comp (g := Fin.cons (fun z ↦ z 0) (Fin.cons (fun z ↦ z 3)
    (Fin.cons (fun z ↦ z 4) (Fin.cons (fun z ↦ z 5) (Fin.cons (fun z ↦ z 6) Fin.elim0)))))
    fun k ↦ by fin_cases k <;> exact isPrimrecTuple_proj_const _).and
  (isPrimrecRel_notInside.comp (g := Fin.cons (fun z ↦ z 0) (Fin.cons (fun z ↦ z 1) Fin.elim0))
    fun k ↦ by fin_cases k <;> exact isPrimrecTuple_proj_const _)

/-- Base function `ParCodes(0, M, N, m, n) = ⟨ε⟩` for `parCodes`. -/
noncomputable def parCodesBase : PartFn 4 :=
  fun _ ↦ Part.some classicalPrimeEncoding.emptySeq

/-- Step function for `parCodes`, appending the least new valid block code to `args 0`. -/
noncomputable def parCodesStep : PartFn 6 :=
  partComp (f := fun w : Fin 2 → ℕ ↦ Part.some (classicalPrimeEncoding.app (w 0) (w 1)))
    (g := fun i : Fin 2 ↦
      Fin.cases (fun args : Fin 6 → ℕ ↦ Part.some (args 0))
        (fun _ ↦ partMinRelZero parCodesStepRel) i)

/-- Partial recursive enumeration `ParCodes(y, M, N, m, n)` of the first `y` block codes in
`C_{M,N,m,n}` (Eq. (154)–(156)). -/
noncomputable def parCodes (y M N m n : ℕ) : Part ℕ :=
  partPrec parCodesBase parCodesStep
    (Fin.cons y (Fin.cons M (Fin.cons N (Fin.cons m (Fin.cons n Fin.elim0)))))

/-- Definitional unfolding of `parCodes`. -/
theorem parCodes_def (y M N m n : ℕ) :
    parCodes y M N m n =
      partPrec parCodesBase parCodesStep
        (Fin.cons y (Fin.cons M (Fin.cons N (Fin.cons m (Fin.cons n Fin.elim0))))) := rfl

/-- Base equation `ParCodes(0, M, N, m, n) = ⟨ε⟩` (Eq. (154)). -/
@[simp]
theorem parCodes_zero (M N m n : ℕ) :
    parCodes 0 M N m n = Part.some classicalPrimeEncoding.emptySeq := by
  rw [parCodes_def, partPrec_zero]; rfl

private lemma parCodesStep_apply (args : Fin 6 → ℕ) (z : ℕ) :
    z ∈ parCodesStep args ↔
      ∃ u ∈ partMinRelZero parCodesStepRel args, classicalPrimeEncoding.app (args 0) u = z := by
  let f' : PartFn 2 := fun w ↦ Part.some (classicalPrimeEncoding.app (w 0) (w 1))
  let g : Fin 2 → PartFn 6 := fun i ↦
    Fin.cases (fun a : Fin 6 → ℕ ↦ Part.some (a 0)) (fun _ ↦ partMinRelZero parCodesStepRel) i
  change z ∈ partComp f' g args ↔ _
  rw [mem_partComp_iff]
  constructor
  · rintro ⟨c, hc, hcz⟩
    have hc0 : c 0 = args 0 := Part.mem_some_iff.1 (hc 0)
    have hc1 : c 1 ∈ partMinRelZero parCodesStepRel args := hc 1
    have hcz' : classicalPrimeEncoding.app (c 0) (c 1) = z :=
      (Part.mem_some_iff.1 (hcz : z ∈ Part.some (classicalPrimeEncoding.app (c 0) (c 1)))).symm
    exact ⟨c 1, hc1, hc0 ▸ hcz'⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Fin.cons (args 0) (Fin.cons u Fin.elim0), fun i ↦ ?_, Part.mem_some _⟩
    fin_cases i
    · exact Part.mem_some (args 0)
    · exact hu

/-- Step equation for `ParCodes(y + 1, M, N, m, n)` (Eq. (155)–(156)). -/
theorem parCodes_succ (y M N m n : ℕ) :
    parCodes (y + 1) M N m n =
      (parCodes y M N m n).bind fun acc ↦
        (partMinRelZero parCodesStepRel
          (Fin.cons acc (Fin.cons y (Fin.cons M (Fin.cons N (Fin.cons m (Fin.cons n Fin.elim0)))))))
          |>.map fun u ↦ classicalPrimeEncoding.app acc u := by
  rw [parCodes_def, partPrec_succ, ← parCodes_def]
  refine Part.ext fun z ↦ ?_
  rw [Part.mem_bind_iff, Part.mem_bind_iff]
  simp only [parCodesStep_apply, Part.mem_map_iff, Fin.cons_zero]

/-- `parCodes` is a 5-ary $\mu$-recursive partial function. -/
theorem isMuRecTuple_parCodes :
    IsMuRecTuple fun args : Fin 5 → ℕ ↦ parCodes (args 0) (args 1) (args 2) (args 3) (args 4) := by
  have hbase : IsMuRecTuple parCodesBase := (IsPrimrecTuple.const 4 _).isMuRecTuple
  have hmin0 : IsMuRecTuple (partMinRelZero parCodesStepRel) := by
    refine .of_eq (isMuRecTuple_partComp_some_right (partMinRel parCodesStepRel)
      (Fin.cons (fun _ : Fin 6 → ℕ ↦ 0) (fun i args ↦ args i))
      (isMuRecTuple_partMinRel isPrimrecRel_parCodesStepRel.isMuRecRel) fun k ↦ ?_) fun args ↦ ?_
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
      · exact (IsPrimrecTuple.const 6 0).isMuRecTuple
      · exact (IsPrimrecTuple.proj 6 r).isMuRecTuple
    · rw [partMinRelZero_def]
      congr 1; funext k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩ <;> rfl
  have hstep : IsMuRecTuple parCodesStep := by
    let f' : PartFn 2 := fun w ↦ Part.some (classicalPrimeEncoding.app (w 0) (w 1))
    let g : Fin 2 → PartFn 6 := fun i ↦
      Fin.cases (fun args : Fin 6 → ℕ ↦ Part.some (args 0))
        (fun _ ↦ partMinRelZero parCodesStepRel) i
    refine IsMuRecTuple.comp (f := f') (g := g) isPrimrecTuple_app.isMuRecTuple fun i ↦ ?_
    fin_cases i
    · exact (IsPrimrecTuple.proj 6 0).isMuRecTuple
    · exact hmin0
  have hprec := IsMuRecTuple.prec hbase hstep
  refine .of_eq (isMuRecTuple_partComp_some_right (partPrec parCodesBase parCodesStep)
    (fun i args ↦ args i) hprec fun i ↦ (IsPrimrecTuple.proj 5 i).isMuRecTuple) fun args ↦ ?_
  rw [parCodes_def]
  congr 1; funext k
  fin_cases k <;> rfl

/-- $\mu$-recursive partial function `Codes(M, N, m, n) = ParCodes(M^{mn} · m^{N^n}, M, N, m, n)`
enumerating all $(m, n)$ block codes (Eq. (157)). -/
noncomputable def codes (M N m n : ℕ) : Part ℕ :=
  parCodes (M ^ (m * n) * m ^ (N ^ n)) M N m n

/-- Definitional unfolding of `codes`. -/
theorem codes_def (M N m n : ℕ) :
    codes M N m n = parCodes (M ^ (m * n) * m ^ (N ^ n)) M N m n := rfl

/-- `codes` is a 4-ary $\mu$-recursive partial function. -/
theorem isMuRecTuple_codes :
    IsMuRecTuple fun args : Fin 4 → ℕ ↦ codes (args 0) (args 1) (args 2) (args 3) := by
  have hmul1 := isPrimrecTuple_mul_apply (fun args : Fin 4 → ℕ ↦ args 2)
    (fun args ↦ args 3) (isPrimrecTuple_proj_const 2) (isPrimrecTuple_proj_const 3)
  have hpow1 := isPrimrecTuple_pow_apply (fun args : Fin 4 → ℕ ↦ args 0)
    (fun args ↦ args 2 * args 3) (isPrimrecTuple_proj_const 0) hmul1
  have hpow2 := isPrimrecTuple_pow_apply (fun args : Fin 4 → ℕ ↦ args 1)
    (fun args ↦ args 3) (isPrimrecTuple_proj_const 1) (isPrimrecTuple_proj_const 3)
  have hpow3 := isPrimrecTuple_pow_apply (fun args : Fin 4 → ℕ ↦ args 2)
    (fun args ↦ args 1 ^ args 3) (isPrimrecTuple_proj_const 2) hpow2
  have hcnt := isPrimrecTuple_mul_apply _ _ hpow1 hpow3
  refine .of_eq (isMuRecTuple_partComp_some_right
    (fun args : Fin 5 → ℕ ↦ parCodes (args 0) (args 1) (args 2) (args 3) (args 4))
    (Fin.cons (fun args : Fin 4 → ℕ ↦
        args 0 ^ (args 2 * args 3) * args 2 ^ (args 1 ^ args 3))
      (fun i args ↦ args i))
    isMuRecTuple_parCodes fun k ↦ ?_) fun args ↦ ?_
  · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
    · exact hcnt.isMuRecTuple
    · exact (IsPrimrecTuple.proj 4 r).isMuRecTuple
  · rfl

private lemma parCodes_inv {M N m n : ℕ} (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n) :
    ∀ y ≤ M ^ (m * n) * m ^ (N ^ n),
      ∃ l : List ℕ, classicalPrimeEncoding.encodeSeq l ∈ parCodes y M N m n ∧
        l.length = y ∧ l.Nodup ∧ (∀ c ∈ l, isCodeC c M N m n)
  | 0, _ => by
    refine ⟨[], ?_, rfl, List.nodup_nil, by simp⟩
    rw [parCodes_zero]; exact Part.mem_some _
  | y + 1, hy => by
    classical
    obtain ⟨l, hmem_y, hlen, hnodup, hsub⟩ := parCodes_inv hM hN hm hn y (Nat.le_of_succ_le hy)
    let S : Set ℕ := {c : ℕ | isCodeC c M N m n}
    have hS_fin : S.Finite := finite_setOf_isCodeC M N m n
    have hS_card : S.ncard = M ^ (m * n) * m ^ (N ^ n) := ncard_setOf_isCodeC hM hN hm hn
    have hex : ∃ i, parCodesStepRel
        (Fin.cons i (Fin.cons (classicalPrimeEncoding.encodeSeq l) (Fin.cons y
          (Fin.cons M (Fin.cons N (Fin.cons m (Fin.cons n Fin.elim0))))))) := by
      by_contra hnone
      push Not at hnone
      have hsub_S : S ⊆ (l.toFinset : Set ℕ) := by
        intro c hc
        rw [Finset.mem_coe, List.mem_toFinset]
        by_contra hnot
        have hstep : parCodesStepRel
            (Fin.cons c (Fin.cons (classicalPrimeEncoding.encodeSeq l) (Fin.cons y
              (Fin.cons M (Fin.cons N (Fin.cons m (Fin.cons n Fin.elim0))))))) :=
          ⟨hc, notInside_encodeSeq_iff.2 hnot⟩
        exact hnone c hstep
      have hle_card : S.ncard ≤ l.length := by
        calc S.ncard ≤ (l.toFinset : Set ℕ).ncard :=
              Set.ncard_le_ncard hsub_S (Finset.finite_toSet l.toFinset)
          _ = l.toFinset.card := Set.ncard_coe_finset l.toFinset
          _ ≤ l.length := List.toFinset_card_le l
      omega
    let u := Nat.find hex
    have hu_spec : parCodesStepRel
        (Fin.cons u (Fin.cons (classicalPrimeEncoding.encodeSeq l) (Fin.cons y
          (Fin.cons M (Fin.cons N (Fin.cons m (Fin.cons n Fin.elim0))))))) :=
      Nat.find_spec hex
    have hu_min : ∀ j < u, ¬ parCodesStepRel
        (Fin.cons j (Fin.cons (classicalPrimeEncoding.encodeSeq l) (Fin.cons y
          (Fin.cons M (Fin.cons N (Fin.cons m (Fin.cons n Fin.elim0))))))) :=
      fun j hj ↦ Nat.find_min hex hj
    have hu_mem : u ∈ partMinRelZero parCodesStepRel
        (Fin.cons (classicalPrimeEncoding.encodeSeq l) (Fin.cons y
          (Fin.cons M (Fin.cons N (Fin.cons m (Fin.cons n Fin.elim0)))))) :=
      (mem_partMinRelZero_iff _ _ _).2 ⟨hu_spec, hu_min⟩
    have hu_code : isCodeC u M N m n := hu_spec.1
    have hu_not_in : u ∉ l := notInside_encodeSeq_iff.1 hu_spec.2
    refine ⟨l ++ [u], ?_, by simp [hlen], ?_, ?_⟩
    · rw [parCodes_succ, Part.mem_bind_iff]
      refine ⟨classicalPrimeEncoding.encodeSeq l, hmem_y, (Part.mem_map_iff _).2 ⟨u, hu_mem, ?_⟩⟩
      exact classicalPrimeEncoding.app_encodeSeq l u
    · rw [List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton u, fun a ha b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb
      rintro rfl
      rw [hb] at ha
      exact hu_not_in ha
    · intro c hc
      rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hl | rfl
      · exact hsub c hl
      · exact hu_code

/-- Totality and completeness of `codes M N m n`: whenever `M, N, m, n > 0`, `codes M N m n`
halts and outputs the sequence encoding of a duplicate-free list of length `M^{mn} · m^{N^n}`
containing every `codeC C` for `C : ChannelBlockCode (Fin M) (Fin N) n m`. -/
theorem exists_codes_of_pos {M N m n : ℕ} (hM : 0 < M) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n) :
    ∃ cList : List ℕ, classicalPrimeEncoding.encodeSeq cList ∈ codes M N m n ∧
      cList.length = M ^ (m * n) * m ^ (N ^ n) ∧ cList.Nodup ∧
      (∀ c ∈ cList, isCodeC c M N m n) ∧
      (∀ C : InformationTheory.ChannelBlockCode (Fin M) (Fin N) n m, codeC C ∈ cList) := by
  classical
  obtain ⟨cList, hmem, hlen, hnodup, hsub⟩ :=
    parCodes_inv hM hN hm hn (M ^ (m * n) * m ^ (N ^ n)) le_rfl
  refine ⟨cList, hmem, hlen, hnodup, hsub, fun C ↦ ?_⟩
  let S : Set ℕ := {c : ℕ | isCodeC c M N m n}
  have hS_fin : S.Finite := finite_setOf_isCodeC M N m n
  have hS_card : S.ncard = M ^ (m * n) * m ^ (N ^ n) := ncard_setOf_isCodeC hM hN hm hn
  have hL_sub : (cList.toFinset : Set ℕ) ⊆ S := by
    intro c hc
    rw [Finset.mem_coe, List.mem_toFinset] at hc
    exact hsub c hc
  have hL_card : (cList.toFinset : Set ℕ).ncard = M ^ (m * n) * m ^ (N ^ n) := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, hlen]
  have heq : (cList.toFinset : Set ℕ) = S :=
    Set.eq_of_subset_of_ncard_le hL_sub (by omega) hS_fin
  have hC_mem : codeC C ∈ (cList.toFinset : Set ℕ) := by
    rw [heq]; exact isCodeC_codeC hM hN hm hn C
  rwa [Finset.mem_coe, List.mem_toFinset] at hC_mem

end Papers.arxiv_2511_01414
