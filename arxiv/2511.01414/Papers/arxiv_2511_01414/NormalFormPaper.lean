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

public import Papers.arxiv_2511_01414.RecursionAndEncodings
public import PaperLib.Computability.Primrec.NormalForm
public import PaperLib.Computability.Halting.Completeness

/-!
# Kleene's Normal Form Theorem, Universal Functions, and Effectiveness

This module formalizes Section III.C ("Normal Form Theorem") of Gkekas, Mitsiou, Souldatos, and
Karagiannidis (`arXiv:2511.01414v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Kleene's $U$ and $T_n$ (`kleeneU_paper`, `kleeneT_paper`)**: Output extraction
  $U : \mathbb{N} \to \mathbb{N}$ and primitive recursive computation predicates
  $T_n \subseteq \mathbb{N}^{n+2}$ evaluated via `classicalPrimeEncoding.encodeTuple`, together
  with `primrec_kleeneU_paper`, `primrecPred_kleeneT_paper`, and `isPrimrecRel_kleeneT_paper`.
- **Universal recursive functions and Gödel codes (`universalRecFn`, `IsCodeOf`)**: Definition 10
  ($\varphi^n(e, \bar{x}) = U(\mu y : T_n(y, e, \bar{x}))$), equivalence with code evaluation
  `universalRecFn_eq_eval`, $\mu$-recursiveness `isMuRecTuple_universalRecFn`, and code membership
  `IsCodeOf`.
- **$S^m_n$ parameterization (`kleeneS_paper`)**: Primitive recursive, jointly injective
  parameterization functions $S^m_n : \mathbb{N}^{m+1} \to \mathbb{N}$ constructed via
  `Nat.Partrec.Code.curry` and `Nat.Partrec.Code.pad` over sequence concatenation, satisfying
  `universalRecFn_kleeneS_paper`.
- **Kleene's Normal Form Theorem (`partrec_iff_exists_code`, `isMuRecTuple_iff_exists_code`,
  `kleene_normal_form_theorem`)**: Theorem 1, establishing equivalence
  between partial/$\mu$-recursive $n$-ary functions and Gödel-coded universal evaluation along with
  the $S^m_n$ identity.
- **Effectiveness of recursion schemes (`comCode`, `recCode`, `minCode`)**: Lemma 9,
  constructing primitive recursive code transformers
  $\mathrm{Com}^m_n$, $\mathrm{Rec}_n$, and $\mathrm{Min}_n$ and proving `isCodeOf_comCode`,
  `isCodeOf_recCode`, and `isCodeOf_minCode`.

## Main declarations

- `kleeneU_paper`, `primrec_kleeneU_paper`, `kleeneT_paper`, `primrecPred_kleeneT_paper`,
  `isPrimrecRel_kleeneT_paper`: Kleene's output extractor $U$ and $n$-ary computation relation
  $T_n$.
- `universalRecFn`, `mem_universalRecFn_iff`, `universalRecFn_eq_eval`, `partrec_universalRecFn`,
  `isMuRecTuple_universalRecFn`, `IsCodeOf`: universal $n$-ary partial recursive function
  $\varphi^n$ and code relation.
- `kleeneSCode`, `kleeneS_paper`, `primrec_kleeneS_paper`, `kleeneS_paper_injective`,
  `universalRecFn_kleeneS_paper`: primitive recursive injective $S^m_n$ theorem.
- `partrec_iff_exists_code`, `isMuRecTuple_iff_exists_code`, `kleene_normal_form_theorem`:
  Kleene's normal form theorem for $n$-ary partial functions.
- `comCode`, `primrec_comCode`, `isCodeOf_comCode`, `recCode`, `primrec₂_recCode`,
  `isCodeOf_recCode`, `minCode`, `primrec_minCode`, `isCodeOf_minCode`, `effectiveness_lemma`:
  effectiveness of composition, primitive recursion, and unbounded minimization on Gödel codes.

## Source correspondence

From `main.tex` (`arXiv:2511.01414v2`), Section III.C:
- Theorem 1: `kleeneU_paper`, `kleeneT_paper`, `kleeneS_paper`,
  `partrec_iff_exists_code`, `isMuRecTuple_iff_exists_code`, `universalRecFn_kleeneS_paper`,
  `kleene_normal_form_theorem`.
- Definition 10 (Universal Recursive Function): `universalRecFn`, `mem_universalRecFn_iff`,
  `universalRecFn_eq_eval`, `isMuRecTuple_universalRecFn`.
- Lemma 9: `comCode`, `recCode`, `minCode`, `isCodeOf_comCode`,
  `isCodeOf_recCode`, `isCodeOf_minCode`, `effectiveness_lemma`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_01414

/-! ### Tuple primitive-recursiveness helpers -/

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

private lemma primrec_fin_tail (n : ℕ) :
    Primrec (fun args : Fin (n + 1) → ℕ ↦ Fin.tail args) :=
  primrec_fin_lambda fun i ↦ Primrec.fin_app.comp .id (.const i.succ)

private lemma primrec_fcons (n : ℕ) : Primrec₂ (@fcons n) := by
  refine primrec_fin_lambda fun i ↦ ?_
  rcases fin_eq_zero_or_succ i with rfl | ⟨j, rfl⟩
  · exact Primrec.fst
  · dsimp only [fcons]
    simp only [Fin.cons_succ]
    exact Primrec.fin_app.comp Primrec.snd (.const j)

private lemma primrec_fin_natAdd (m n : ℕ) :
    Primrec fun args : Fin (m + n) → ℕ ↦ fun j : Fin n ↦ args (Fin.natAdd m j) :=
  primrec_fin_lambda fun j ↦ Primrec.fin_app.comp .id (.const (Fin.natAdd m j))

private lemma primrec_pair2 : Primrec fun p : ℕ × ℕ ↦ fcons p.1 (fcons p.2 Fin.elim0) :=
  (primrec_fcons 1).comp Primrec.fst
    ((primrec_fcons 0).comp Primrec.snd (Primrec.const Fin.elim0))

private lemma primrec_singleton : Primrec fun a : ℕ ↦ fcons a Fin.elim0 :=
  (primrec_fcons 0).comp Primrec.id (Primrec.const Fin.elim0)

/-! ### Kleene's $U$ function and $n$-ary computation predicate $T_n$ -/

/-- Kleene's primitive recursive output-extraction function $U : \mathbb{N} \to \mathbb{N}$,
returning the output component of a computation witness. -/
def kleeneU_paper : ℕ → ℕ :=
  Nat.kleeneU

/-- Definitional unfolding of `kleeneU_paper`. -/
theorem kleeneU_paper_def : kleeneU_paper = Nat.kleeneU :=
  rfl

/-- Pointwise evaluation of `kleeneU_paper` via `Nat.unpair`. -/
@[simp, grind =]
theorem kleeneU_paper_apply (w : ℕ) : kleeneU_paper w = w.unpair.2 :=
  Nat.kleeneU_apply w

/-- Kleene's output-extraction function `kleeneU_paper` is primitive recursive. -/
theorem primrec_kleeneU_paper : Primrec kleeneU_paper :=
  Primrec.nat_kleeneU

/-- Kleene's $n$-ary computation predicate $T_n(y, e, \bar{x})$, asserting that $y$ is the
minimal-fuel computation witness for the $e$-th partial recursive code applied to the prime-encoded
tuple $\langle \bar{x} \rangle$. -/
noncomputable def kleeneT_paper (n : ℕ) (y e : ℕ) (x : Fin n → ℕ) : Prop :=
  Nat.KleeneT e (classicalPrimeEncoding.encodeTuple x) y

/-- Definitional unfolding of `kleeneT_paper`. -/
theorem kleeneT_paper_def (n : ℕ) (y e : ℕ) (x : Fin n → ℕ) :
    kleeneT_paper n y e x ↔ Nat.KleeneT e (classicalPrimeEncoding.encodeTuple x) y :=
  Iff.rfl

/-- Decidability of `kleeneT_paper n y e x`. -/
noncomputable instance instDecidableKleeneT_paper (n y e : ℕ) (x : Fin n → ℕ) :
    Decidable (kleeneT_paper n y e x) :=
  Nat.instDecidableKleeneT e (classicalPrimeEncoding.encodeTuple x) y

/-- Computation witnesses for `kleeneT_paper` are unique for fixed index `e` and tuple `x`. -/
theorem kleeneT_paper_unique {n : ℕ} {e y₁ y₂ : ℕ} {x : Fin n → ℕ}
    (h₁ : kleeneT_paper n y₁ e x) (h₂ : kleeneT_paper n y₂ e x) : y₁ = y₂ :=
  h₁.unique h₂

/-- Kleene's computation predicate `kleeneT_paper n` is a primitive recursive predicate on
`ℕ × ℕ × (Fin n → ℕ)`. -/
theorem primrecPred_kleeneT_paper (n : ℕ) :
    PrimrecPred fun p : ℕ × ℕ × (Fin n → ℕ) ↦ kleeneT_paper n p.1 p.2.1 p.2.2 := by
  have harg : Primrec fun p : ℕ × ℕ × (Fin n → ℕ) ↦
      (p.2.1, (classicalPrimeEncoding.encodeTuple p.2.2, p.1)) :=
    (Primrec.fst.comp Primrec.snd).pair
      (((classicalPrimeEncoding.primrec_encodeTuple n).comp
        (Primrec.snd.comp Primrec.snd)).pair Primrec.fst)
  exact Primrec.nat_kleeneT.comp harg

/-- Kleene's computation predicate `kleeneT_paper n` viewed as a predicate on `(n + 2)`-tuples
`(y, e, x₀, ..., x_{n-1}) : Fin (n + 2) → ℕ` is `PrimrecPred`. -/
theorem primrecPred_kleeneT_paper_tuple (n : ℕ) :
    PrimrecPred fun args : Fin (n + 2) → ℕ ↦
      kleeneT_paper n (args 0) (args 1) (Fin.tail (Fin.tail args)) := by
  have hmap : Primrec fun args : Fin (n + 2) → ℕ ↦
      (args 0, (args 1, Fin.tail (Fin.tail args))) :=
    (Primrec.fin_app.comp .id (.const 0)).pair
      ((Primrec.fin_app.comp .id (.const 1)).pair
        ((primrec_fin_tail n).comp (primrec_fin_tail (n + 1))))
  exact (primrecPred_kleeneT_paper n).comp hmap

/-- Kleene's $(n + 2)$-ary computation relation $T_n \subseteq \mathbb{N}^{n+2}$ is primitive
recursive in the tuple sense (`IsPrimrecRel`). -/
theorem isPrimrecRel_kleeneT_paper (n : ℕ) :
    IsPrimrecRel fun args : Fin (n + 2) → ℕ ↦
      kleeneT_paper n (args 0) (args 1) (Fin.tail (Fin.tail args)) :=
  isPrimrecRel_iff_primrecPred.2 (primrecPred_kleeneT_paper_tuple n)

/-! ### Universal recursive functions $\varphi^n$ and Gödel codes -/

/-- The $n$-ary universal recursive function
$\varphi^n(e, \bar{x}) = U(\mu y : T_n(y, e, \bar{x}))$. -/
noncomputable def universalRecFn (n : ℕ) (e : ℕ) : PartFn n :=
  fun x ↦
    (partMinRelZero (fun args : Fin (n + 1) → ℕ ↦
      kleeneT_paper n (args 0) e (Fin.tail args)) x).map kleeneU_paper

/-- Definitional unfolding of `universalRecFn`. -/
theorem universalRecFn_def (n : ℕ) (e : ℕ) (x : Fin n → ℕ) :
    universalRecFn n e x =
      (partMinRelZero (fun args : Fin (n + 1) → ℕ ↦
        kleeneT_paper n (args 0) e (Fin.tail args)) x).map kleeneU_paper :=
  rfl

/-- Membership characterization for `universalRecFn n e x`. -/
theorem mem_universalRecFn_iff (n e : ℕ) (x : Fin n → ℕ) (z : ℕ) :
    z ∈ universalRecFn n e x ↔ ∃ y : ℕ, kleeneT_paper n y e x ∧ kleeneU_paper y = z := by
  rw [universalRecFn_def, Part.mem_map_iff]
  refine ⟨fun ⟨y, hy, hz⟩ ↦ ⟨y, ((mem_partMinRelZero_iff _ x y).1 hy).1, hz⟩,
    fun ⟨y, hy, hz⟩ ↦ ⟨y, (mem_partMinRelZero_iff _ x y).2
      ⟨hy, fun j hj h' ↦ hj.ne (kleeneT_paper_unique h' hy)⟩, hz⟩⟩

/-- Evaluating `universalRecFn n e x` agrees with evaluating the $e$-th partial recursive code on
the encoded input tuple `classicalPrimeEncoding.encodeTuple x`. -/
theorem universalRecFn_eq_eval (n e : ℕ) (x : Fin n → ℕ) :
    universalRecFn n e x =
      (Denumerable.ofNat Nat.Partrec.Code e).eval (classicalPrimeEncoding.encodeTuple x) := by
  refine Part.ext fun z ↦ ?_
  rw [mem_universalRecFn_iff, Nat.mem_eval_ofNat_iff_kleeneT]
  rfl

private lemma mem_rfind_part (p : ℕ → Part Bool) (k : ℕ) :
    k ∈ Nat.rfind p ↔ true ∈ p k ∧ ∀ {m : ℕ}, m < k → false ∈ p m :=
  @Nat.mem_rfind p k

private theorem universalRecFn_eq_rfind (n e : ℕ) (x : Fin n → ℕ) :
    universalRecFn n e x =
      (Nat.rfind fun y ↦ Part.some (decide (kleeneT_paper n y e x))).map kleeneU_paper := by
  refine Part.ext fun z ↦ ?_
  rw [mem_universalRecFn_iff, Part.mem_map_iff]
  simp only [mem_rfind_part, Part.mem_some_iff]
  refine ⟨fun ⟨y, hy, hz⟩ ↦
      ⟨y, ⟨(decide_eq_true hy).symm, fun {m} hm ↦ ?_⟩, hz⟩,
    fun ⟨y, ⟨hy, _⟩, hz⟩ ↦ ⟨y, of_decide_eq_true hy.symm, hz⟩⟩
  have hnot : ¬ kleeneT_paper n m e x := fun h' ↦ hm.ne (kleeneT_paper_unique h' hy)
  exact (decide_eq_false hnot).symm

/-- For every arity `n`, the uncurried universal function `(e, x̄) ↦ φ^n(e, x̄)` on
`Fin (n + 1) → ℕ` is partial recursive (`Partrec`). -/
theorem partrec_universalRecFn (n : ℕ) :
    Partrec fun args : Fin (n + 1) → ℕ ↦ universalRecFn n (args 0) (Fin.tail args) := by
  have hdec : Primrec₂ fun (args : Fin (n + 1) → ℕ) (y : ℕ) ↦
      decide (kleeneT_paper n y (args 0) (Fin.tail args)) :=
    ((primrecPred_kleeneT_paper n).comp
      (Primrec.snd.pair ((Primrec.fin_app.comp Primrec.fst (.const 0)).pair
        ((primrec_fin_tail n).comp Primrec.fst)))).decide
  exact ((Partrec.rfind hdec.to_comp.partrec₂).map
    (primrec_kleeneU_paper.to_comp.comp Computable.snd).to₂).of_eq
    fun args ↦ (universalRecFn_eq_rfind n (args 0) (Fin.tail args)).symm

/-- For every arity `n`, the uncurried universal function `(e, x̄) ↦ φ^n(e, x̄)` on
`Fin (n + 1) → ℕ` is `μ`-recursive (`IsMuRecTuple`). -/
theorem isMuRecTuple_universalRecFn (n : ℕ) :
    IsMuRecTuple fun args : Fin (n + 1) → ℕ ↦ universalRecFn n (args 0) (Fin.tail args) :=
  isMuRecTuple_iff_partrec.2 (partrec_universalRecFn n)

/-- Predicate asserting that `e : ℕ` is a Gödel code of the $n$-ary partial function `f : PartFn n`,
meaning `f x = φ^n(e, x)` for all `x : Fin n → ℕ`. -/
def IsCodeOf {n : ℕ} (e : ℕ) (f : PartFn n) : Prop :=
  ∀ x : Fin n → ℕ, f x = universalRecFn n e x

/-- Definitional unfolding of `IsCodeOf`. -/
theorem isCodeOf_def {n : ℕ} (e : ℕ) (f : PartFn n) :
    IsCodeOf e f ↔ ∀ x : Fin n → ℕ, f x = universalRecFn n e x :=
  Iff.rfl

/-- Characterization of `IsCodeOf e f` directly in terms of `Nat.Partrec.Code.eval`. -/
theorem isCodeOf_iff {n : ℕ} (e : ℕ) (f : PartFn n) :
    IsCodeOf e f ↔
      ∀ x : Fin n → ℕ,
        f x = (Denumerable.ofNat Nat.Partrec.Code e).eval (classicalPrimeEncoding.encodeTuple x) :=
  forall_congr' fun x ↦ by rw [universalRecFn_eq_eval]

/-- Characterization of `IsCodeOf (Encodable.encode c) f` for an explicit `Nat.Partrec.Code`. -/
theorem isCodeOf_encode_iff {n : ℕ} (c : Nat.Partrec.Code) (f : PartFn n) :
    IsCodeOf (Encodable.encode c) f ↔
      ∀ x : Fin n → ℕ, f x = c.eval (classicalPrimeEncoding.encodeTuple x) := by
  rw [isCodeOf_iff]
  simp only [Denumerable.ofNat_encode]

/-- Every index `e` is a code of the $n$-ary universal function `universalRecFn n e`. -/
theorem isCodeOf_universalRecFn (n e : ℕ) : IsCodeOf e (universalRecFn n e) :=
  fun _ ↦ rfl

/-! ### The $S^m_n$ parameterization theorem -/

theorem partrec_concat_unpaired :
    Nat.Partrec fun w : ℕ ↦ Part.some (classicalPrimeEncoding.concat w.unpair.1 w.unpair.2) := by
  have hp : Primrec fun w : ℕ ↦ classicalPrimeEncoding.concat w.unpair.1 w.unpair.2 :=
    classicalPrimeEncoding.primrec₂_concat.comp
      (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  exact _root_.Partrec.nat_iff.1 hp.to_comp.partrec

end Papers.arxiv_2511_01414

public section

namespace Papers.arxiv_2511_01414

/-- Fixed partial recursive code computing `classicalPrimeEncoding.concat` on `Nat.pair u v`. -/
noncomputable def concatCode : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.1 partrec_concat_unpaired)

private lemma eval_concatCode_pair (u v : ℕ) :
    concatCode.eval (Nat.pair u v) = Part.some (classicalPrimeEncoding.concat u v) := by
  have h := congrFun
    (Classical.choose_spec (Nat.Partrec.Code.exists_code.1 partrec_concat_unpaired))
    (Nat.pair u v)
  simpa only [concatCode, Nat.unpair_pair] using h

end Papers.arxiv_2511_01414

@[expose] public section

namespace Papers.arxiv_2511_01414

private lemma list_ofFn_append {m n : ℕ} (z : Fin m → ℕ) (x : Fin n → ℕ) :
    List.ofFn (Fin.append z x) = List.ofFn z ++ List.ofFn x := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ _
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hkm
    · have hk_mn : k < m + n := by simp at hk₁; omega
      have hidx : (⟨k, hk_mn⟩ : Fin (m + n)) = Fin.castAdd n ⟨k, hkm⟩ := Fin.ext rfl
      rw [hidx, Fin.append_left]
    · have hk_mn : k < m + n := by simp at hk₁; omega
      have hk_sub : k - m < n := by omega
      have hidx : (⟨k, hk_mn⟩ : Fin (m + n)) = Fin.natAdd m ⟨k - m, hk_sub⟩ := by
        ext; simp; omega
      rw [hidx, Fin.append_right]

private lemma encodeTuple_append {m n : ℕ} (z : Fin m → ℕ) (x : Fin n → ℕ) :
    classicalPrimeEncoding.encodeTuple (Fin.append z x) =
      classicalPrimeEncoding.concat
        (classicalPrimeEncoding.encodeTuple z)
        (classicalPrimeEncoding.encodeTuple x) := by
  simp only [PrimrecEncoding.encodeTuple_def, list_ofFn_append,
    classicalPrimeEncoding.concat_encodeSeq]

/-- Code-level $S^m_n$ construction combining `Nat.Partrec.Code.curry` on sequence concatenation
with `Nat.Partrec.Code.pad` tagged by `Nat.pair m n`. -/
noncomputable def kleeneSCode (m n : ℕ) (e : ℕ) (z : Fin m → ℕ) : Nat.Partrec.Code :=
  Nat.Partrec.Code.pad
    (Nat.Partrec.Code.curry
      ((Denumerable.ofNat Nat.Partrec.Code e).comp concatCode)
      (classicalPrimeEncoding.encodeTuple z))
    (Nat.pair m n)

/-- Kleene's $S^m_n$ function $S^m_n : \mathbb{N}^{m+1} \to \mathbb{N}$, mapping a code index `e`
and `m`-tuple `z` to the specialized code index for the remaining `n` arguments. -/
noncomputable def kleeneS_paper (m n : ℕ) (e : ℕ) (z : Fin m → ℕ) : ℕ :=
  Encodable.encode (kleeneSCode m n e z)

/-- Definitional unfolding of `kleeneS_paper`. -/
theorem kleeneS_paper_def (m n : ℕ) (e : ℕ) (z : Fin m → ℕ) :
    kleeneS_paper m n e z = Encodable.encode (kleeneSCode m n e z) :=
  rfl

/-- For every `m, n : ℕ`, `kleeneS_paper m n` is primitive recursive in `(e, z)`. -/
theorem primrec_kleeneS_paper (m n : ℕ) :
    Primrec fun p : ℕ × (Fin m → ℕ) ↦ kleeneS_paper m n p.1 p.2 := by
  have hcomp : Primrec fun p : ℕ × (Fin m → ℕ) ↦
      (Denumerable.ofNat Nat.Partrec.Code p.1).comp concatCode :=
    Nat.Partrec.Code.primrec₂_comp.comp
      ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)
      (Primrec.const concatCode)
  have hencZ : Primrec fun p : ℕ × (Fin m → ℕ) ↦ classicalPrimeEncoding.encodeTuple p.2 :=
    (classicalPrimeEncoding.primrec_encodeTuple m).comp Primrec.snd
  have hcurry := Nat.Partrec.Code.primrec₂_curry.comp hcomp hencZ
  have hpad : Primrec fun p : ℕ × (Fin m → ℕ) ↦ kleeneSCode m n p.1 p.2 :=
    Nat.Partrec.Code.primrec₂_pad.comp hcurry (Primrec.const (Nat.pair m n))
  exact Primrec.encode.comp hpad

/-- Tuple form of `primrec_kleeneS_paper` on `Fin (m + 1) → ℕ`. -/
theorem primrec_kleeneS_paper_tuple (m n : ℕ) :
    Primrec fun args : Fin (m + 1) → ℕ ↦ kleeneS_paper m n (args 0) (Fin.tail args) :=
  (primrec_kleeneS_paper m n).comp
    ((Primrec.fin_app.comp .id (.const 0)).pair (primrec_fin_tail m))

/-- `kleeneS_paper m n` viewed as an `(m + 1)`-ary partial function is `IsPrimrecTuple`. -/
theorem isPrimrecTuple_kleeneS_paper (m n : ℕ) :
    IsPrimrecTuple fun args : Fin (m + 1) → ℕ ↦
      Part.some (kleeneS_paper m n (args 0) (Fin.tail args)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, primrec_kleeneS_paper_tuple m n, fun _ ↦ rfl⟩

/-- Syntactic injectivity equivalence for `kleeneS_paper m n`. -/
@[simp]
theorem kleeneS_paper_inj {m n e₁ e₂ : ℕ} {z₁ z₂ : Fin m → ℕ} :
    kleeneS_paper m n e₁ z₁ = kleeneS_paper m n e₂ z₂ ↔ e₁ = e₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hcode : kleeneSCode m n e₁ z₁ = kleeneSCode m n e₂ z₂ := Encodable.encode_injective h
    dsimp only [kleeneSCode] at hcode
    rw [Nat.Partrec.Code.pad_inj, Nat.Partrec.Code.curry_inj_iff,
      Nat.Partrec.Code.comp.injEq] at hcode
    have he : e₁ = e₂ := by
      have := congrArg Encodable.encode hcode.1.1.1
      simpa using this
    exact ⟨he, classicalPrimeEncoding.encodeTuple_injective hcode.1.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For every `m, n : ℕ`, the uncurried function `(e, z) ↦ S^m_n(e, z)` is injective. -/
theorem kleeneS_paper_injective (m n : ℕ) :
    Function.Injective (Function.uncurry (kleeneS_paper m n)) := by
  rintro ⟨e₁, z₁⟩ ⟨e₂, z₂⟩ h
  obtain ⟨he, hz⟩ := kleeneS_paper_inj.1 h
  exact Prod.ext he hz

/-- The $S^m_n$ evaluation identity: specializing code `e` on prefix `z : Fin m → ℕ` via
`kleeneS_paper m n e z` preserves universal evaluation on every suffix `x : Fin n → ℕ`. -/
theorem universalRecFn_kleeneS_paper (m n e : ℕ) (z : Fin m → ℕ) (x : Fin n → ℕ) :
    universalRecFn (m + n) e (Fin.append z x) = universalRecFn n (kleeneS_paper m n e z) x := by
  rw [universalRecFn_eq_eval, universalRecFn_eq_eval]
  dsimp only [kleeneS_paper, kleeneSCode]
  rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_pad, Nat.Partrec.Code.eval_curry,
    Nat.Partrec.Code.eval]
  dsimp only
  rw [eval_concatCode_pair, ← encodeTuple_append]
  exact (Part.bind_some _ _).symm

/-! ### Kleene's Normal Form Theorem -/

/-- **Kleene's Normal Form Theorem (Part 1, `Partrec` form)**: an $n$-ary partial function
`f : PartFn n` is partial recursive (`Partrec f`) if and only if there exists a Gödel index `e : ℕ`
such that `IsCodeOf e f`. -/
theorem partrec_iff_exists_code {n : ℕ} (f : PartFn n) :
    Partrec f ↔ ∃ e : ℕ, IsCodeOf e f := by
  refine ⟨fun hf ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hdec : Primrec fun w : ℕ ↦ (fun i : Fin n ↦ classicalPrimeEncoding.proj w i) :=
      primrec_fin_lambda fun i ↦
        classicalPrimeEncoding.primrec₂_proj.comp Primrec.id (Primrec.const (i : ℕ))
    have hunary : Nat.Partrec fun w : ℕ ↦ f (fun i : Fin n ↦ classicalPrimeEncoding.proj w i) :=
      _root_.Partrec.nat_iff.1 (hf.comp hdec.to_comp)
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hunary
    refine ⟨Encodable.encode c, (isCodeOf_encode_iff c f).2 fun x ↦ ?_⟩
    rw [hc]
    congr 1
    ext i
    exact (classicalPrimeEncoding.proj_encodeTuple x i).symm
  · have heval : Partrec fun x : Fin n → ℕ ↦
        (Denumerable.ofNat Nat.Partrec.Code e).eval (classicalPrimeEncoding.encodeTuple x) :=
      (_root_.Partrec.nat_iff.2 (Nat.Partrec.Code.exists_code.2 ⟨_, rfl⟩)).comp
        (classicalPrimeEncoding.primrec_encodeTuple n).to_comp
    exact heval.of_eq fun x ↦ by rw [he x, universalRecFn_eq_eval]

/-- **Kleene's Normal Form Theorem (Part 1, `IsMuRecTuple` form)**: an $n$-ary partial function
`f : PartFn n` is $\mu$-recursive (`IsMuRecTuple f`) if and only if there exists a Gödel index
`e : ℕ` such that `IsCodeOf e f`. -/
theorem isMuRecTuple_iff_exists_code {n : ℕ} (f : PartFn n) :
    IsMuRecTuple f ↔ ∃ e : ℕ, IsCodeOf e f :=
  isMuRecTuple_iff_partrec.trans (partrec_iff_exists_code f)

/-- **Kleene's Normal Form Theorem**: summarizes the primitive recursive extractor
`kleeneU_paper`, the primitive recursive computation predicates `kleeneT_paper n`, the injective
primitive recursive parameterization functions `kleeneS_paper m n`, code existence for all
$\mu$-recursive functions, and the $S^m_n$ equation. -/
theorem kleene_normal_form_theorem :
    Primrec kleeneU_paper ∧
      (∀ n : ℕ, IsPrimrecRel fun args : Fin (n + 2) → ℕ ↦
        kleeneT_paper n (args 0) (args 1) (Fin.tail (Fin.tail args))) ∧
      (∀ m n : ℕ,
        Primrec (fun p : ℕ × (Fin m → ℕ) ↦ kleeneS_paper m n p.1 p.2) ∧
          Function.Injective (Function.uncurry (kleeneS_paper m n))) ∧
      (∀ (n : ℕ) (f : PartFn n), IsMuRecTuple f ↔ ∃ e : ℕ, IsCodeOf e f) ∧
      (∀ (m n e : ℕ) (z : Fin m → ℕ) (x : Fin n → ℕ),
        universalRecFn (m + n) e (Fin.append z x) =
          universalRecFn n (kleeneS_paper m n e z) x) :=
  ⟨primrec_kleeneU_paper, isPrimrecRel_kleeneT_paper,
    fun m n ↦ ⟨primrec_kleeneS_paper m n, kleeneS_paper_injective m n⟩,
    fun _ f ↦ isMuRecTuple_iff_exists_code f, universalRecFn_kleeneS_paper⟩

/-! ### Effectiveness of composition, primitive recursion, and minimization -/

/-- Universal composition functional evaluating `φ^m(e_g, φ^n(e_1, x̄), ..., φ^n(e_m, x̄))`. -/
noncomputable def compUnivFn (m n : ℕ) : PartFn ((m + 1) + n) :=
  fun args ↦
    let z : Fin (m + 1) → ℕ := fun i ↦ args (Fin.castAdd n i)
    let x : Fin n → ℕ := fun j ↦ args (Fin.natAdd (m + 1) j)
    partComp (universalRecFn m (z 0)) (fun i : Fin m ↦ universalRecFn n (z i.succ)) x

private lemma partrec_partCompAux_of_partrec {α : Type*} [Primcodable α]
    (k : ℕ) (gs : Fin k → α →. ℕ) (hgs : ∀ i, Partrec (gs i)) :
    Partrec fun a : α ↦ partCompAux k fun i ↦ gs i a := by
  induction k with
  | zero => exact (Computable.const Fin.elim0).partrec
  | succ k ih =>
    exact (hgs 0).bind
      (((ih (fun i ↦ gs i.succ) fun i ↦ hgs i.succ).comp Computable.fst).map
        ((primrec_fcons k).to_comp.comp
          (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂

private def compOuterArg (m n : ℕ) (p : (Fin ((m + 1) + n) → ℕ) × (Fin m → ℕ)) : Fin (m + 1) → ℕ :=
  fcons (p.1 (Fin.castAdd n 0)) p.2

private lemma primrec_compOuterArg (m n : ℕ) : Primrec (compOuterArg m n) :=
  (primrec_fcons m).comp
    (Primrec.fin_app.comp Primrec.fst (.const (Fin.castAdd n 0))) Primrec.snd

private def compInnerArg (m n : ℕ) (i : Fin m) (args : Fin ((m + 1) + n) → ℕ) : Fin (n + 1) → ℕ :=
  fcons (args (Fin.castAdd n i.succ)) (fun j : Fin n ↦ args (Fin.natAdd (m + 1) j))

private lemma primrec_compInnerArg (m n : ℕ) (i : Fin m) : Primrec (compInnerArg m n i) :=
  (primrec_fcons n).comp
    (Primrec.fin_app.comp .id (.const (Fin.castAdd n i.succ))) (primrec_fin_natAdd (m + 1) n)

/-- Partial recursiveness of the universal composition functional `compUnivFn m n`. -/
theorem partrec_compUnivFn (m n : ℕ) : Partrec (compUnivFn m n) := by
  have houter : Partrec fun p : (Fin ((m + 1) + n) → ℕ) × (Fin m → ℕ) ↦
      universalRecFn m (p.1 (Fin.castAdd n 0)) p.2 :=
    ((partrec_universalRecFn m).comp (primrec_compOuterArg m n).to_comp).of_eq fun _ ↦ rfl
  have hinner : ∀ i : Fin m, Partrec fun args : Fin ((m + 1) + n) → ℕ ↦
      universalRecFn n (args (Fin.castAdd n i.succ))
        (fun j : Fin n ↦ args (Fin.natAdd (m + 1) j)) :=
    fun i ↦
      ((partrec_universalRecFn n).comp (primrec_compInnerArg m n i).to_comp).of_eq fun _ ↦ rfl
  exact (partrec_partCompAux_of_partrec m _ hinner).bind houter.to₂

end Papers.arxiv_2511_01414

public section

namespace Papers.arxiv_2511_01414

/-- Gödel code of `compUnivFn m n`. -/
noncomputable def compUnivCode (m n : ℕ) : ℕ :=
  Classical.choose ((partrec_iff_exists_code (compUnivFn m n)).1 (partrec_compUnivFn m n))

private theorem isCodeOf_compUnivCode (m n : ℕ) :
    IsCodeOf (compUnivCode m n) (compUnivFn m n) :=
  Classical.choose_spec ((partrec_iff_exists_code (compUnivFn m n)).1 (partrec_compUnivFn m n))

end Papers.arxiv_2511_01414

@[expose] public section

namespace Papers.arxiv_2511_01414

attribute [local irreducible] compUnivCode

private noncomputable def comArg (m n : ℕ) (p : ℕ × (Fin m → ℕ)) :
    ℕ × (Fin (m + 1) → ℕ) :=
  (compUnivCode m n, fcons p.1 p.2)

private lemma primrec_comArg (m n : ℕ) : Primrec (comArg m n) :=
  (Primrec.const (compUnivCode m n)).pair ((primrec_fcons m).comp Primrec.fst Primrec.snd)

/-- Primitive recursive code transformer $\mathrm{Com}^m_n : \mathbb{N}^{m+1} \to \mathbb{N}$
producing a Gödel code for the composition $g(f_1(\bar{x}), \dots, f_m(\bar{x}))$ from codes
`eG` of `g` and `es` of `f_1, ..., f_m`. -/
noncomputable def comCode (m n : ℕ) (eG : ℕ) (es : Fin m → ℕ) : ℕ :=
  kleeneS_paper (m + 1) n (compUnivCode m n) (Fin.cons eG es)

/-- Definitional unfolding of `comCode`. -/
theorem comCode_def (m n : ℕ) (eG : ℕ) (es : Fin m → ℕ) :
    comCode m n eG es = kleeneS_paper (m + 1) n (compUnivCode m n) (Fin.cons eG es) :=
  rfl

/-- For every `m, n : ℕ`, `comCode m n` is primitive recursive in `(eG, es)`. -/
theorem primrec_comCode (m n : ℕ) :
    Primrec fun p : ℕ × (Fin m → ℕ) ↦ comCode m n p.1 p.2 :=
  ((primrec_kleeneS_paper (m + 1) n).comp (primrec_comArg m n)).of_eq fun _ ↦ by
    dsimp only [comCode, comArg, fcons]

/-- Tuple form of `primrec_comCode` on `Fin (m + 1) → ℕ`. -/
theorem primrec_comCode_tuple (m n : ℕ) :
    Primrec fun args : Fin (m + 1) → ℕ ↦ comCode m n (args 0) (Fin.tail args) :=
  ((primrec_comCode m n).comp
    ((Primrec.fin_app.comp .id (.const 0)).pair (primrec_fin_tail m))).of_eq fun _ ↦ by
    dsimp only [comCode]; rfl

/-- `comCode m n` viewed as an `(m + 1)`-ary partial function is `IsPrimrecTuple`. -/
theorem isPrimrecTuple_comCode (m n : ℕ) :
    IsPrimrecTuple fun args : Fin (m + 1) → ℕ ↦
      Part.some (comCode m n (args 0) (Fin.tail args)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, primrec_comCode_tuple m n, fun _ ↦ rfl⟩

/-- **Effectiveness of composition (Lemma 9.1)**: if `eG` is a code of `g : PartFn m` and
`es i` is a code of `fs i : PartFn n` for each `i : Fin m`, then `comCode m n eG es` is a code
of `partComp g fs`. -/
theorem isCodeOf_comCode {m n : ℕ} {eG : ℕ} {es : Fin m → ℕ}
    {g : PartFn m} {fs : Fin m → PartFn n}
    (hg : IsCodeOf eG g) (hf : ∀ i : Fin m, IsCodeOf (es i) (fs i)) :
    IsCodeOf (comCode m n eG es) (partComp g fs) := by
  intro x
  dsimp only [comCode]
  rw [← universalRecFn_kleeneS_paper, ← isCodeOf_compUnivCode m n]
  dsimp only [compUnivFn]
  have hz0 : Fin.append (Fin.cons eG es) x (Fin.castAdd n 0) = eG := by
    rw [Fin.append_left]
    rfl
  have hzi : ∀ i : Fin m, Fin.append (Fin.cons eG es) x (Fin.castAdd n i.succ) = es i := by
    intro i
    rw [Fin.append_left]
    rfl
  have hxj : (fun j : Fin n ↦ Fin.append (Fin.cons eG es) x (Fin.natAdd (m + 1) j)) = x := by
    funext j
    exact Fin.append_right (Fin.cons eG es) x j
  have hg' : universalRecFn m eG = g := funext fun y ↦ ((isCodeOf_def eG g).1 hg y).symm
  have hf' : (fun i : Fin m ↦ universalRecFn n (es i)) = fs :=
    funext fun i ↦ funext fun y ↦ ((isCodeOf_def (es i) (fs i)).1 (hf i) y).symm
  rw [hz0, hxj, hg']
  simp only [hzi, hf']

private lemma primrec_prec_step_args (k : ℕ) :
    Primrec fun q : (Fin (k + 1) → ℕ) × (ℕ × ℕ) ↦
      fcons q.2.2 (fcons q.2.1 (Fin.tail q.1)) :=
  (primrec_fcons (k + 1)).comp (Primrec.snd.comp Primrec.snd)
    ((primrec_fcons k).comp (Primrec.fst.comp Primrec.snd)
      ((primrec_fin_tail k).comp Primrec.fst))

private def precBaseArg (n : ℕ) (u : Fin (n + 2) → ℕ) : Fin (n + 1) → ℕ :=
  fcons (u 0) (fun j : Fin n ↦ u ⟨2 + j.val, by omega⟩)

private lemma primrec_precBaseArg (n : ℕ) : Primrec (precBaseArg n) :=
  (primrec_fcons n).comp (Primrec.fin_app.comp .id (.const 0))
    (primrec_fin_lambda fun j ↦
      Primrec.fin_app.comp .id (.const (⟨2 + j.val, by omega⟩ : Fin (n + 2))))

private def precStepArg (n : ℕ) (v : Fin ((n + 2) + 2) → ℕ) : Fin ((n + 2) + 1) → ℕ :=
  fcons (v 3) (fcons (v 0) (fcons (v 1) (fun j : Fin n ↦ v ⟨4 + j.val, by omega⟩)))

private lemma primrec_precStepArg (n : ℕ) : Primrec (precStepArg n) := by
  have htail4 : Primrec fun v : Fin ((n + 2) + 2) → ℕ ↦
      fun j : Fin n ↦ v ⟨4 + j.val, by omega⟩ :=
    primrec_fin_lambda fun j ↦
      Primrec.fin_app.comp .id (.const (⟨4 + j.val, by omega⟩ : Fin ((n + 2) + 2)))
  exact (primrec_fcons (n + 2)).comp (Primrec.fin_app.comp .id (.const 3))
    ((primrec_fcons (n + 1)).comp (Primrec.fin_app.comp .id (.const 0))
      ((primrec_fcons n).comp (Primrec.fin_app.comp .id (.const 1)) htail4))

private noncomputable def precUnivBase (n : ℕ) : PartFn (n + 2) :=
  fun u ↦ universalRecFn n (u 0) (fun j : Fin n ↦ u ⟨2 + j.val, by omega⟩)

private noncomputable def precUnivStep (n : ℕ) : PartFn ((n + 2) + 2) :=
  fun v ↦
    universalRecFn (n + 2) (v 3)
      (fcons (v 0) (fcons (v 1) (fun j : Fin n ↦ v ⟨4 + j.val, by omega⟩)))

private noncomputable def precUnivAux (n : ℕ) : PartFn ((n + 2) + 1) :=
  partPrec (precUnivBase n) (precUnivStep n)

private theorem partrec_precUnivAux (n : ℕ) : Partrec (precUnivAux n) := by
  have hbase : Partrec (precUnivBase n) :=
    ((partrec_universalRecFn n).comp (primrec_precBaseArg n).to_comp).of_eq fun _ ↦ rfl
  have hstep : Partrec (precUnivStep n) :=
    ((partrec_universalRecFn (n + 2)).comp (primrec_precStepArg n).to_comp).of_eq fun _ ↦ rfl
  exact (Partrec.nat_rec (Computable.fin_app.comp .id (.const 0))
    (hbase.comp (primrec_fin_tail (n + 2)).to_comp)
    (hstep.comp (primrec_prec_step_args (n + 2)).to_comp).to₂).of_eq fun _ ↦ rfl

private lemma precUnivAux_eq (n eG eH : ℕ) (w : Fin (n + 1) → ℕ) :
    precUnivAux n (fcons (w 0) (fcons eG (fcons eH (Fin.tail w)))) =
      partPrec (universalRecFn n eG) (universalRecFn (n + 2) eH) w := by
  have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
  rw [hw]
  generalize w 0 = y
  generalize Fin.tail w = x
  simp only [Fin.cons_zero, Fin.tail_cons]
  induction y with
  | zero =>
    dsimp only [precUnivAux]
    rw [partPrec_zero, partPrec_zero]
    dsimp only [precUnivBase]
    congr 1
    ext j
    have hidx : (⟨2 + j.val, by omega⟩ : Fin (n + 2)) = j.succ.succ := by
      ext; simp; omega
    rw [hidx]
    rfl
  | succ k ih =>
    dsimp only [precUnivAux] at ih ⊢
    rw [partPrec_succ, ih, partPrec_succ]
    congr 1
    funext c
    dsimp only [precUnivStep]
    congr 1
    ext j
    rcases fin_eq_zero_or_succ j with rfl | ⟨j₁, rfl⟩
    · rfl
    · rcases fin_eq_zero_or_succ j₁ with rfl | ⟨j₂, rfl⟩
      · rfl
      · dsimp only [fcons]
        simp only [Fin.cons_succ]
        have hidx : (⟨4 + j₂.val, by omega⟩ : Fin ((n + 2) + 2)) = j₂.succ.succ.succ.succ := by
          ext; simp; omega
        rw [hidx]
        rfl

private def precPerm (n : ℕ) (args : Fin (2 + (n + 1)) → ℕ) : Fin ((n + 2) + 1) → ℕ :=
  fcons (args (Fin.natAdd 2 0))
    (fcons (args (Fin.castAdd (n + 1) 0))
      (fcons (args (Fin.castAdd (n + 1) 1))
        (Fin.tail fun j : Fin (n + 1) ↦ args (Fin.natAdd 2 j))))

private lemma primrec_precPerm (n : ℕ) : Primrec (precPerm n) := by
  have heG : Primrec fun args : Fin (2 + (n + 1)) → ℕ ↦ args (Fin.castAdd (n + 1) 0) :=
    Primrec.fin_app.comp .id (.const (Fin.castAdd (n + 1) 0))
  have heH : Primrec fun args : Fin (2 + (n + 1)) → ℕ ↦ args (Fin.castAdd (n + 1) 1) :=
    Primrec.fin_app.comp .id (.const (Fin.castAdd (n + 1) 1))
  have hw : Primrec fun args : Fin (2 + (n + 1)) → ℕ ↦ fun j : Fin (n + 1) ↦
      args (Fin.natAdd 2 j) :=
    primrec_fin_natAdd 2 (n + 1)
  exact (primrec_fcons (n + 2)).comp (Primrec.fin_app.comp .id (.const (Fin.natAdd 2 0)))
    ((primrec_fcons (n + 1)).comp heG
      ((primrec_fcons n).comp heH ((primrec_fin_tail n).comp hw)))

/-- Universal primitive-recursion functional evaluating `partPrec (φ^n(e_g, ·)) (φ^{n+2}(e_h, ·))`
on `(e_g, e_h, y, x̄)`. -/
noncomputable def precUnivFn (n : ℕ) : PartFn (2 + (n + 1)) :=
  fun args ↦
    let eG := args (Fin.castAdd (n + 1) 0)
    let eH := args (Fin.castAdd (n + 1) 1)
    let w : Fin (n + 1) → ℕ := fun j ↦ args (Fin.natAdd 2 j)
    partPrec (universalRecFn n eG) (universalRecFn (n + 2) eH) w

/-- Partial recursiveness of the universal primitive-recursion functional `precUnivFn n`. -/
theorem partrec_precUnivFn (n : ℕ) : Partrec (precUnivFn n) :=
  ((partrec_precUnivAux n).comp (primrec_precPerm n).to_comp).of_eq fun args ↦
    precUnivAux_eq n (args (Fin.castAdd (n + 1) 0)) (args (Fin.castAdd (n + 1) 1))
      (fun j ↦ args (Fin.natAdd 2 j))

end Papers.arxiv_2511_01414

public section

namespace Papers.arxiv_2511_01414

/-- Gödel code of `precUnivFn n`. -/
noncomputable def precUnivCode (n : ℕ) : ℕ :=
  Classical.choose ((partrec_iff_exists_code (precUnivFn n)).1 (partrec_precUnivFn n))

private theorem isCodeOf_precUnivCode (n : ℕ) :
    IsCodeOf (precUnivCode n) (precUnivFn n) :=
  Classical.choose_spec ((partrec_iff_exists_code (precUnivFn n)).1 (partrec_precUnivFn n))

end Papers.arxiv_2511_01414

@[expose] public section

namespace Papers.arxiv_2511_01414

attribute [local irreducible] precUnivCode

/-- Primitive recursive code transformer $\mathrm{Rec}_n : \mathbb{N}^2 \to \mathbb{N}$
producing a Gödel code for the function defined by primitive recursion on `h` with base case `g`
from codes `eG` of `g` and `eH` of `h`. -/
noncomputable def recCode (n : ℕ) (eG eH : ℕ) : ℕ :=
  kleeneS_paper 2 (n + 1) (precUnivCode n) (Fin.cons eG (Fin.cons eH Fin.elim0))

/-- Definitional unfolding of `recCode`. -/
theorem recCode_def (n : ℕ) (eG eH : ℕ) :
    recCode n eG eH =
      kleeneS_paper 2 (n + 1) (precUnivCode n) (Fin.cons eG (Fin.cons eH Fin.elim0)) :=
  rfl

/-- For every `n : ℕ`, `recCode n` is binary primitive recursive (`Primrec₂`). -/
theorem primrec₂_recCode (n : ℕ) : Primrec₂ (recCode n) :=
  (((primrec_kleeneS_paper 2 (n + 1)).comp
    ((Primrec.const (precUnivCode n)).pair primrec_pair2)).of_eq fun _ ↦ by dsimp only).to₂

/-- Tuple form of `primrec₂_recCode` on `Fin 2 → ℕ`. -/
theorem primrec_recCode_tuple (n : ℕ) :
    Primrec fun args : Fin 2 → ℕ ↦ recCode n (args 0) (args 1) :=
  (primrec₂_recCode n).comp
    (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1))

/-- `recCode n` viewed as a binary partial function is `IsPrimrecTuple`. -/
theorem isPrimrecTuple_recCode (n : ℕ) :
    IsPrimrecTuple fun args : Fin 2 → ℕ ↦ Part.some (recCode n (args 0) (args 1)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, primrec_recCode_tuple n, fun _ ↦ rfl⟩

/-- **Effectiveness of primitive recursion (Lemma 9.2)**: if `eG` is a code of `g : PartFn n` and
`eH` is a code of `h : PartFn (n + 2)`, then `recCode n eG eH` is a code of `partPrec g h`. -/
theorem isCodeOf_recCode {n eG eH : ℕ} {g : PartFn n} {h : PartFn (n + 2)}
    (hg : IsCodeOf eG g) (hh : IsCodeOf eH h) :
    IsCodeOf (recCode n eG eH) (partPrec g h) := by
  intro w
  dsimp only [recCode]
  rw [← universalRecFn_kleeneS_paper, ← isCodeOf_precUnivCode n]
  dsimp only [precUnivFn]
  let z : Fin 2 → ℕ := Fin.cons eG (Fin.cons eH Fin.elim0)
  have hz0 : Fin.append z w (Fin.castAdd (n + 1) 0) = eG := by
    rw [Fin.append_left]
    rfl
  have hz1 : Fin.append z w (Fin.castAdd (n + 1) 1) = eH := by
    rw [Fin.append_left]
    rfl
  have hwj : (fun j : Fin (n + 1) ↦ Fin.append z w (Fin.natAdd 2 j)) = w := by
    funext j
    exact Fin.append_right z w j
  rw [hz0, hz1, hwj]
  have hg_eq : universalRecFn n eG = g := funext fun x ↦ ((isCodeOf_def eG g).1 hg x).symm
  have hh_eq : universalRecFn (n + 2) eH = h := funext fun u ↦ ((isCodeOf_def eH h).1 hh u).symm
  rw [hg_eq, hh_eq]

private def minInnerArg (n : ℕ) (u : Fin ((n + 1) + 1) → ℕ) : Fin ((n + 1) + 1) → ℕ :=
  fcons (u 1) (fcons (u 0) (Fin.tail (Fin.tail u)))

private lemma primrec_minInnerArg (n : ℕ) : Primrec (minInnerArg n) :=
  (primrec_fcons (n + 1)).comp (Primrec.fin_app.comp .id (.const 1))
    ((primrec_fcons n).comp (Primrec.fin_app.comp .id (.const 0))
      ((primrec_fin_tail n).comp (primrec_fin_tail (n + 1))))

private noncomputable def minUnivInner (n : ℕ) : PartFn ((n + 1) + 1) :=
  fun u ↦ universalRecFn (n + 1) (u 1) (fcons (u 0) (Fin.tail (Fin.tail u)))

private noncomputable def minUnivAux (n : ℕ) : PartFn ((n + 1) + 1) :=
  partMin (minUnivInner n)

private theorem partrec_minUnivAux (n : ℕ) : Partrec (minUnivAux n) := by
  have hinner : Partrec (minUnivInner n) :=
    ((partrec_universalRecFn (n + 1)).comp (primrec_minInnerArg n).to_comp).of_eq fun _ ↦ rfl
  have hcons : Computable₂ fun (u : Fin ((n + 1) + 1) → ℕ) (k : ℕ) ↦
      fcons (u 0 + k) (Fin.tail u) :=
    ((primrec_fcons (n + 1)).comp
      (Primrec.nat_add.comp (Primrec.fin_app.comp Primrec.fst (.const 0)) Primrec.snd)
      ((primrec_fin_tail (n + 1)).comp Primrec.fst)).to_comp
  have hp : Partrec₂ fun (u : Fin ((n + 1) + 1) → ℕ) (k : ℕ) ↦
      (fun v ↦ decide (v = 0)) <$> minUnivInner n (fcons (u 0 + k) (Fin.tail u)) :=
    (hinner.comp hcons).map
      ((Primrec.eq.decide.comp .id (.const 0)).to_comp.comp Computable.snd).to₂
  exact (Partrec.rfind hp).map
    (Primrec.nat_add.to_comp.comp Computable.snd
      (Computable.fin_app.comp Computable.fst (.const 0))).to₂

private def minPerm (n : ℕ) (args : Fin (1 + (n + 1)) → ℕ) : Fin ((n + 1) + 1) → ℕ :=
  fcons (args (Fin.natAdd 1 0))
    (fcons (args (Fin.castAdd (n + 1) 0))
      (Fin.tail fun j : Fin (n + 1) ↦ args (Fin.natAdd 1 j)))

private lemma primrec_minPerm (n : ℕ) : Primrec (minPerm n) := by
  have heG : Primrec fun args : Fin (1 + (n + 1)) → ℕ ↦ args (Fin.castAdd (n + 1) 0) :=
    Primrec.fin_app.comp .id (.const (Fin.castAdd (n + 1) 0))
  have hw : Primrec fun args : Fin (1 + (n + 1)) → ℕ ↦ fun j : Fin (n + 1) ↦
      args (Fin.natAdd 1 j) :=
    primrec_fin_natAdd 1 (n + 1)
  exact (primrec_fcons (n + 1)).comp (Primrec.fin_app.comp .id (.const (Fin.natAdd 1 0)))
    ((primrec_fcons n).comp heG ((primrec_fin_tail n).comp hw))

/-- Universal minimization functional evaluating `μ i ≥ x : (φ^{n+1}(e_g, i, ȳ) = 0)` on
`(e_g, x, ȳ)`. -/
noncomputable def minUnivFn (n : ℕ) : PartFn (1 + (n + 1)) :=
  fun args ↦
    let eG := args (Fin.castAdd (n + 1) 0)
    let w : Fin (n + 1) → ℕ := fun j ↦ args (Fin.natAdd 1 j)
    partMin (universalRecFn (n + 1) eG) w

/-- Partial recursiveness of the universal minimization functional `minUnivFn n`. -/
theorem partrec_minUnivFn (n : ℕ) : Partrec (minUnivFn n) :=
  ((partrec_minUnivAux n).comp (primrec_minPerm n).to_comp).of_eq fun _ ↦ rfl

end Papers.arxiv_2511_01414

public section

namespace Papers.arxiv_2511_01414

/-- Gödel code of `minUnivFn n`. -/
noncomputable def minUnivCode (n : ℕ) : ℕ :=
  Classical.choose ((partrec_iff_exists_code (minUnivFn n)).1 (partrec_minUnivFn n))

private theorem isCodeOf_minUnivCode (n : ℕ) :
    IsCodeOf (minUnivCode n) (minUnivFn n) :=
  Classical.choose_spec ((partrec_iff_exists_code (minUnivFn n)).1 (partrec_minUnivFn n))

end Papers.arxiv_2511_01414

@[expose] public section

namespace Papers.arxiv_2511_01414

attribute [local irreducible] minUnivCode

/-- Primitive recursive code transformer $\mathrm{Min}_n : \mathbb{N} \to \mathbb{N}$ producing a
Gödel code for the unbounded minimization $\mu i \geq x : (g(i, \bar{y}) = 0)$ from a code
`eG` of `g`. -/
noncomputable def minCode (n : ℕ) (eG : ℕ) : ℕ :=
  kleeneS_paper 1 (n + 1) (minUnivCode n) (Fin.cons eG Fin.elim0)

/-- Definitional unfolding of `minCode`. -/
theorem minCode_def (n : ℕ) (eG : ℕ) :
    minCode n eG = kleeneS_paper 1 (n + 1) (minUnivCode n) (Fin.cons eG Fin.elim0) :=
  rfl

/-- For every `n : ℕ`, `minCode n` is primitive recursive (`Primrec`). -/
theorem primrec_minCode (n : ℕ) : Primrec (minCode n) :=
  ((primrec_kleeneS_paper 1 (n + 1)).comp
    ((Primrec.const (minUnivCode n)).pair primrec_singleton)).of_eq fun _ ↦ by
    dsimp only [minCode, fcons]

/-- Tuple form of `primrec_minCode` on `Fin 1 → ℕ`. -/
theorem primrec_minCode_tuple (n : ℕ) :
    Primrec fun args : Fin 1 → ℕ ↦ minCode n (args 0) :=
  (primrec_minCode n).comp (Primrec.fin_app.comp .id (.const 0))

/-- `minCode n` viewed as a unary partial function is `IsPrimrecTuple`. -/
theorem isPrimrecTuple_minCode (n : ℕ) :
    IsPrimrecTuple fun args : Fin 1 → ℕ ↦ Part.some (minCode n (args 0)) :=
  isPrimrecTuple_iff_primrec.2 ⟨_, primrec_minCode_tuple n, fun _ ↦ rfl⟩

/-- **Effectiveness of minimization (Lemma 9.3)**: if `eG` is a code of `g : PartFn (n + 1)`, then
`minCode n eG` is a code of `partMin g`. -/
theorem isCodeOf_minCode {n eG : ℕ} {g : PartFn (n + 1)} (hg : IsCodeOf eG g) :
    IsCodeOf (minCode n eG) (partMin g) := by
  intro w
  dsimp only [minCode]
  rw [← universalRecFn_kleeneS_paper, ← isCodeOf_minUnivCode n]
  dsimp only [minUnivFn]
  let z : Fin 1 → ℕ := Fin.cons eG Fin.elim0
  have hz0 : Fin.append z w (Fin.castAdd (n + 1) 0) = eG := by
    rw [Fin.append_left]
    rfl
  have hwj : (fun j : Fin (n + 1) ↦ Fin.append z w (Fin.natAdd 1 j)) = w := by
    funext j
    exact Fin.append_right z w j
  rw [hz0, hwj]
  have hg_eq : universalRecFn (n + 1) eG = g := funext fun u ↦ ((isCodeOf_def eG g).1 hg u).symm
  rw [hg_eq]

/-- **Effectiveness of Composition, Primitive Recursion, and Minimization**: bundles the primitive
recursiveness and code-preservation guarantees of `comCode`, `recCode`, and `minCode` for every
`m, n : ℕ`. -/
theorem effectiveness_lemma (m n : ℕ) :
    Primrec (fun p : ℕ × (Fin m → ℕ) ↦ comCode m n p.1 p.2) ∧
      Primrec₂ (recCode n) ∧
      Primrec (minCode n) ∧
      (∀ {eG : ℕ} {es : Fin m → ℕ} {g : PartFn m} {fs : Fin m → PartFn n},
        IsCodeOf eG g → (∀ i : Fin m, IsCodeOf (es i) (fs i)) →
          IsCodeOf (comCode m n eG es) (partComp g fs)) ∧
      (∀ {eG eH : ℕ} {g : PartFn n} {h : PartFn (n + 2)},
        IsCodeOf eG g → IsCodeOf eH h →
          IsCodeOf (recCode n eG eH) (partPrec g h)) ∧
      (∀ {eG : ℕ} {g : PartFn (n + 1)},
        IsCodeOf eG g → IsCodeOf (minCode n eG) (partMin g)) :=
  ⟨primrec_comCode m n, primrec₂_recCode n, primrec_minCode n,
    fun hg hf ↦ isCodeOf_comCode hg hf,
    fun hg hh ↦ isCodeOf_recCode hg hh,
    fun hg ↦ isCodeOf_minCode hg⟩

end Papers.arxiv_2511_01414
