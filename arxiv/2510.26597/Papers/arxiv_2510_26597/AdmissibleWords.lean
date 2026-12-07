module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Bijections Between
   Smirnov Words and Hamiltonian Cycles in Complete Multipartite Graphs", arXiv:2510.26597,
   https://arxiv.org/abs/2510.26597v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import TauCeti.Data.Fintype.Fiber

/-!
# Admissible Words, Color-Words, and Fiber Reduction

Formalization of Section 2, Definition 3, Section 6.1 word/color-word definitions, and Proposition 1
of El-Mehdi Mehiri, *Bijections Between Smirnov Words and Hamiltonian Cycles in Complete
Multipartite Graphs* (`arXiv:2510.26597v2`).

## Main declarations

- **Smirnov and endpoint predicates**: `Papers.arxiv_2510_26597.IsSmirnov`,
  `Papers.arxiv_2510_26597.HasDistinctEndpoints`,
  `Papers.arxiv_2510_26597.isSmirnov_iff_forall_fin`,
  `Papers.arxiv_2510_26597.hasDistinctEndpoints_one`,
  `Papers.arxiv_2510_26597.IsSmirnov.comp_injective`,
  `Papers.arxiv_2510_26597.HasDistinctEndpoints.comp_injective`.
- **Admissible words & color-words**: `Papers.arxiv_2510_26597.AdmissibleWordNonuniform`,
  `Papers.arxiv_2510_26597.AdmissibleWord`,
  `Papers.arxiv_2510_26597.admissibleWordEquivNonuniform`,
  `Papers.arxiv_2510_26597.WNonuniform`, `Papers.arxiv_2510_26597.W`,
  `Papers.arxiv_2510_26597.SmirnovColorWord`, `Papers.arxiv_2510_26597.CircularSmirnovWord`,
  `Papers.arxiv_2510_26597.SNonuniform`, `Papers.arxiv_2510_26597.S`,
  `Papers.arxiv_2510_26597.colorWordOfAdmissibleNonuniform`,
  `Papers.arxiv_2510_26597.colorWordOfAdmissible`.
- **Fiber reduction (Proposition 1)**:
  `Papers.arxiv_2510_26597.admissibleWordNonuniformEquivProdPerm`,
  `Papers.arxiv_2510_26597.admissibleWordEquivProdPerm`,
  `Papers.arxiv_2510_26597.WNonuniform_eq_SNonuniform_mul_prod_factorial`,
  `Papers.arxiv_2510_26597.W_eq_S_mul_factorial_pow`,
  `Papers.arxiv_2510_26597.W_eq_S_mul_factorial_pow_all`.
- **Endpoint-constrained words (Definition 3 & Sections 3, 6.1)**:
  `Papers.arxiv_2510_26597.AfterColorWord`, `Papers.arxiv_2510_26597.fAfter`,
  `Papers.arxiv_2510_26597.EndpointColorWord`, `Papers.arxiv_2510_26597.fTotal`,
  `Papers.arxiv_2510_26597.fBal`, `Papers.arxiv_2510_26597.fAfter_eq_fTotal`,
  `Papers.arxiv_2510_26597.fTotal_eq_fAfter`,
  `Papers.arxiv_2510_26597.SNonuniform_eq_sum_fTotal`,
  `Papers.arxiv_2510_26597.S_eq_sum_fBal`, `Papers.arxiv_2510_26597.S_three_one`,
  `Papers.arxiv_2510_26597.W_three_one`.

## Source correspondence

- `main.tex`: Section 2 (`\label{sec:AdmissibleWords}`,
  Definitions 1–2), Section 3 (Definition 3, `F_m^{(s\to r)}(n)`), and
  Section 6.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_26597

section SmirnovPredicates

/-- A finite word `w : Fin N → α` is Smirnov if no two consecutive letters are equal. -/
def IsSmirnov {α : Type*} {N : ℕ} (w : Fin N → α) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < N) → w ⟨i, by omega⟩ ≠ w ⟨i + 1, hi⟩

/-- Definitional unfolding of `IsSmirnov`. -/
theorem isSmirnov_def {α : Type*} {N : ℕ} (w : Fin N → α) :
    IsSmirnov w ↔ ∀ i : ℕ, (hi : i + 1 < N) → w ⟨i, by omega⟩ ≠ w ⟨i + 1, hi⟩ :=
  Iff.rfl

/-- For positive length `M + 1`, `IsSmirnov` means consecutive `Fin`-indexed letters differ. -/
theorem isSmirnov_iff_forall_fin {α : Type*} {M : ℕ} (w : Fin (M + 1) → α) :
    IsSmirnov w ↔ ∀ i : Fin M, w i.castSucc ≠ w i.succ :=
  ⟨fun hw i ↦ hw i.val (Nat.succ_lt_succ i.isLt), fun hw i hi ↦ hw ⟨i, by omega⟩⟩

/-- The empty word is vacuously Smirnov. -/
@[simp] theorem isSmirnov_zero {α : Type*} (w : Fin 0 → α) : IsSmirnov w :=
  fun _ hi ↦ (Nat.not_lt_zero _ hi).elim

/-- Every single-letter word is vacuously Smirnov. -/
@[simp] theorem isSmirnov_one {α : Type*} (w : Fin 1 → α) : IsSmirnov w :=
  fun _ hi ↦ by omega

/-- Postcomposing a Smirnov word with an injective map preserves `IsSmirnov`. -/
theorem IsSmirnov.comp_injective {α β : Type*} {N : ℕ} {w : Fin N → α} (hw : IsSmirnov w)
    {f : α → β} (hf : Function.Injective f) : IsSmirnov (f ∘ w) :=
  fun i hi h ↦ hw i hi (hf h)

/-- Postcomposing with an equivalence preserves `IsSmirnov`. -/
@[simp, grind =]
theorem isSmirnov_comp_equiv {α β : Type*} {N : ℕ} (e : α ≃ β) (w : Fin N → α) :
    IsSmirnov (e ∘ w) ↔ IsSmirnov w :=
  ⟨fun hw i hi h ↦ hw i hi (congrArg e h), fun hw ↦ hw.comp_injective e.injective⟩

/-- Reindexing the length along `Fin.cast` preserves `IsSmirnov`. -/
@[simp] theorem isSmirnov_comp_finCast {α : Type*} {M N : ℕ} (h : M = N) (w : Fin N → α) :
    IsSmirnov (w ∘ Fin.cast h) ↔ IsSmirnov w := by subst h; simp [Function.comp_def]

/-- Removing the first letter of a nonempty Smirnov word yields a Smirnov word. -/
theorem IsSmirnov.comp_succ {α : Type*} {M : ℕ} {w : Fin (M + 1) → α} (hw : IsSmirnov w) :
    IsSmirnov (w ∘ Fin.succ) := fun i hi ↦ by
  simpa [Function.comp_def, Fin.succ] using hw (i + 1) (by omega)

/-- Prepending a letter distinct from the head preserves `IsSmirnov`. -/
theorem isSmirnov_cons_iff {α : Type*} {M : ℕ} (x : α) (w : Fin M → α) :
    IsSmirnov (Fin.cons x w) ↔ (∀ h0 : 0 < M, x ≠ w ⟨0, h0⟩) ∧ IsSmirnov w := by
  cases M with
  | zero => simp
  | succ K =>
    rw [isSmirnov_iff_forall_fin, isSmirnov_iff_forall_fin]
    refine ⟨fun h ↦ ⟨fun _ ↦ by simpa using h 0, fun i ↦ by simpa using h i.succ⟩, ?_⟩
    rintro ⟨hx, hw⟩ i
    exact Fin.cases (by simpa using hx (Nat.succ_pos K)) (fun j ↦ by simpa using hw j) i

/-- A word `w : Fin N → α` has distinct endpoints if whenever `N > 0`, `w 0 ≠ w (N - 1)`. -/
def HasDistinctEndpoints {α : Type*} {N : ℕ} (w : Fin N → α) : Prop :=
  ∀ h0 : 0 < N, w ⟨0, h0⟩ ≠ w ⟨N - 1, Nat.sub_lt h0 zero_lt_one⟩

/-- Definitional unfolding of `HasDistinctEndpoints`. -/
theorem hasDistinctEndpoints_def {α : Type*} {N : ℕ} (w : Fin N → α) :
    HasDistinctEndpoints w ↔ ∀ h0 : 0 < N, w ⟨0, h0⟩ ≠ w ⟨N - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
  Iff.rfl

/-- For length `M + 1`, `HasDistinctEndpoints` asserts `w 0 ≠ w (Fin.last M)`. -/
theorem hasDistinctEndpoints_iff_succ {α : Type*} {M : ℕ} (w : Fin (M + 1) → α) :
    HasDistinctEndpoints w ↔ w 0 ≠ w (Fin.last M) :=
  ⟨fun hw ↦ hw (Nat.succ_pos M), fun hw _ ↦ hw⟩

/-- The empty word vacuously has distinct endpoints. -/
@[simp] theorem hasDistinctEndpoints_zero {α : Type*} (w : Fin 0 → α) : HasDistinctEndpoints w :=
  fun h0 ↦ (Nat.not_lt_zero 0 h0).elim

/-- No single-letter word has distinct endpoints. -/
@[simp] theorem hasDistinctEndpoints_one {α : Type*} (w : Fin 1 → α) :
    ¬ HasDistinctEndpoints w := fun hw ↦ hw zero_lt_one rfl

/-- Postcomposing with an injective map preserves `HasDistinctEndpoints`. -/
theorem HasDistinctEndpoints.comp_injective {α β : Type*} {N : ℕ} {w : Fin N → α}
    (hw : HasDistinctEndpoints w) {f : α → β} (hf : Function.Injective f) :
    HasDistinctEndpoints (f ∘ w) := fun h0 h ↦ hw h0 (hf h)

/-- Postcomposing with an equivalence preserves `HasDistinctEndpoints`. -/
@[simp, grind =]
theorem hasDistinctEndpoints_comp_equiv {α β : Type*} {N : ℕ} (e : α ≃ β) (w : Fin N → α) :
    HasDistinctEndpoints (e ∘ w) ↔ HasDistinctEndpoints w :=
  ⟨fun hw h0 h ↦ hw h0 (congrArg e h), fun hw ↦ hw.comp_injective e.injective⟩

/-- Reindexing the length along `Fin.cast` preserves `HasDistinctEndpoints`. -/
@[simp] theorem hasDistinctEndpoints_comp_finCast {α : Type*} {M N : ℕ} (h : M = N)
    (w : Fin N → α) : HasDistinctEndpoints (w ∘ Fin.cast h) ↔ HasDistinctEndpoints w := by
  subst h; simp [Function.comp_def]

end SmirnovPredicates

section AdmissibleWords

/-- Nonuniform admissible words over the partitioned alphabet `(i : Fin m) × Fin (n i)`. -/
@[ext]
structure AdmissibleWordNonuniform {m : ℕ} (n : Fin m → ℕ) : Type where
  /-- The sequence of labeled letters from the partitioned alphabet. -/
  word : Fin (∑ i, n i) → (i : Fin m) × Fin (n i)
  /-- Every letter of the alphabet appears exactly once. -/
  bijective : Function.Bijective word
  /-- Consecutive letters belong to distinct parts. -/
  smirnov : IsSmirnov (fun k ↦ (word k).1)
  /-- The first and last letters belong to distinct parts. -/
  distinctEndpoints : HasDistinctEndpoints (fun k ↦ (word k).1)

/-- Decidable equality on `AdmissibleWordNonuniform` via underlying `word`. -/
instance {m : ℕ} (n : Fin m → ℕ) : DecidableEq (AdmissibleWordNonuniform n) := fun a b ↦
  decidable_of_iff (a.word = b.word)
    ⟨fun h ↦ AdmissibleWordNonuniform.ext h, fun h ↦ congrArg AdmissibleWordNonuniform.word h⟩

/-- Fintype instance on `AdmissibleWordNonuniform` induced by the injective `word` projection. -/
noncomputable instance {m : ℕ} (n : Fin m → ℕ) : Fintype (AdmissibleWordNonuniform n) :=
  @Fintype.ofFinite _ (Finite.of_injective AdmissibleWordNonuniform.word
    fun _ _ h ↦ AdmissibleWordNonuniform.ext h)

/-- Balanced admissible words over `Fin m × Fin n`. -/
@[ext]
structure AdmissibleWord (m n : ℕ) : Type where
  /-- The sequence of labeled letters from the balanced alphabet `Fin m × Fin n`. -/
  word : Fin (m * n) → Fin m × Fin n
  /-- Every letter of the balanced alphabet appears exactly once. -/
  bijective : Function.Bijective word
  /-- Consecutive letters belong to distinct parts. -/
  smirnov : IsSmirnov (fun k ↦ (word k).1)
  /-- The first and last letters belong to distinct parts. -/
  distinctEndpoints : HasDistinctEndpoints (fun k ↦ (word k).1)

/-- Decidable equality on `AdmissibleWord` via underlying `word`. -/
instance (m n : ℕ) : DecidableEq (AdmissibleWord m n) := fun a b ↦
  decidable_of_iff (a.word = b.word) ⟨fun h ↦ AdmissibleWord.ext h, congrArg AdmissibleWord.word⟩

/-- Fintype instance on `AdmissibleWord` induced by the injective `word` projection. -/
noncomputable instance (m n : ℕ) : Fintype (AdmissibleWord m n) :=
  @Fintype.ofFinite _ (Finite.of_injective AdmissibleWord.word fun _ _ h ↦ AdmissibleWord.ext h)

/-- Equivalence between balanced admissible words and nonuniform admissible words with constant
part sizes. -/
def admissibleWordEquivNonuniform (m n : ℕ) :
    AdmissibleWord m n ≃ AdmissibleWordNonuniform (m := m) (fun _ ↦ n) :=
  let hmul : (∑ _ : Fin m, n) = m * n := by simp [Finset.sum_const, smul_eq_mul]
  { toFun := fun w ↦
      { word := (Equiv.sigmaEquivProd (Fin m) (Fin n)).symm ∘ w.word ∘ Fin.cast hmul
        bijective := (Equiv.sigmaEquivProd (Fin m) (Fin n)).symm.bijective.comp
          (w.bijective.comp (finCongr hmul).bijective)
        smirnov := (isSmirnov_comp_finCast hmul (fun k ↦ (w.word k).1)).2 w.smirnov
        distinctEndpoints :=
          (hasDistinctEndpoints_comp_finCast hmul (fun k ↦ (w.word k).1)).2 w.distinctEndpoints }
    invFun := fun w ↦
      { word := Equiv.sigmaEquivProd (Fin m) (Fin n) ∘ w.word ∘ Fin.cast hmul.symm
        bijective := (Equiv.sigmaEquivProd (Fin m) (Fin n)).bijective.comp
          (w.bijective.comp (finCongr hmul.symm).bijective)
        smirnov := (isSmirnov_comp_finCast hmul.symm (fun k ↦ (w.word k).1)).2 w.smirnov
        distinctEndpoints :=
          (hasDistinctEndpoints_comp_finCast hmul.symm (fun k ↦ (w.word k).1)).2
            w.distinctEndpoints }
    left_inv := fun w ↦ by ext k <;> simp
    right_inv := fun w ↦ by apply AdmissibleWordNonuniform.ext; funext k; simp }

@[simp] theorem admissibleWordEquivNonuniform_apply_word (m n : ℕ) (w : AdmissibleWord m n) k :
    (admissibleWordEquivNonuniform m n w).word k =
      (Equiv.sigmaEquivProd (Fin m) (Fin n)).symm
        (w.word (Fin.cast (by simp [Finset.sum_const, smul_eq_mul]) k)) := rfl

@[simp] theorem admissibleWordEquivNonuniform_symm_apply_word (m n : ℕ)
    (w : AdmissibleWordNonuniform (m := m) (fun _ ↦ n)) k :
    ((admissibleWordEquivNonuniform m n).symm w).word k =
      Equiv.sigmaEquivProd (Fin m) (Fin n)
        (w.word (Fin.cast (by simp [Finset.sum_const, smul_eq_mul]) k)) := rfl

/-- Number of nonuniform admissible words for part sizes `n : Fin m → ℕ`. -/
noncomputable def WNonuniform {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  Fintype.card (AdmissibleWordNonuniform n)

/-- Definitional unfolding of `WNonuniform`. -/
theorem WNonuniform_def {m : ℕ} (n : Fin m → ℕ) :
    WNonuniform n = Fintype.card (AdmissibleWordNonuniform n) := rfl

/-- Number of balanced admissible words over `m` parts of size `n`. -/
noncomputable def W (m n : ℕ) : ℕ := Fintype.card (AdmissibleWord m n)

/-- Definitional unfolding of `W`. -/
theorem W_def (m n : ℕ) : W m n = Fintype.card (AdmissibleWord m n) := rfl

/-- The balanced admissible word count equals the nonuniform count at the constant tuple. -/
theorem W_eq_WNonuniform (m n : ℕ) : W m n = WNonuniform (m := m) (fun _ ↦ n) :=
  Fintype.card_congr (admissibleWordEquivNonuniform m n)

end AdmissibleWords

section ColorWords

/-- A Smirnov color-word of length `∑ i, a i` over `Fin m` using color `i` exactly `a i`
times. -/
@[ext]
structure SmirnovColorWord {m : ℕ} (a : Fin m → ℕ) : Type where
  /-- The underlying color sequence. -/
  word : Fin (∑ i, a i) → Fin m
  /-- Each color `i` appears `a i` times. -/
  occCount_eq : ∀ i, Function.occCount word i = a i
  /-- No two consecutive positions share the same color. -/
  smirnov : IsSmirnov word

/-- Decidable equality on `SmirnovColorWord` via underlying `word`. -/
instance {m : ℕ} (a : Fin m → ℕ) : DecidableEq (SmirnovColorWord a) := fun x y ↦
  decidable_of_iff (x.word = y.word) ⟨SmirnovColorWord.ext, congrArg SmirnovColorWord.word⟩

/-- Fintype instance on `SmirnovColorWord` induced by the injective `word` projection. -/
noncomputable instance {m : ℕ} (a : Fin m → ℕ) : Fintype (SmirnovColorWord a) :=
  @Fintype.ofFinite _
    (Finite.of_injective SmirnovColorWord.word fun _ _ h ↦ SmirnovColorWord.ext h)

/-- A circular Smirnov color-word: a Smirnov color-word whose first and last colors are distinct
whenever the word is nonempty. -/
@[ext]
structure CircularSmirnovWord {m : ℕ} (a : Fin m → ℕ) : Type where
  /-- The underlying color sequence. -/
  word : Fin (∑ i, a i) → Fin m
  /-- Each color `i` appears `a i` times. -/
  occCount_eq : ∀ i, Function.occCount word i = a i
  /-- No two consecutive positions share the same color. -/
  smirnov : IsSmirnov word
  /-- The first and last positions carry distinct colors. -/
  distinctEndpoints : HasDistinctEndpoints word

/-- Decidable equality on `CircularSmirnovWord` via underlying `word`. -/
instance {m : ℕ} (a : Fin m → ℕ) : DecidableEq (CircularSmirnovWord a) := fun x y ↦
  decidable_of_iff (x.word = y.word)
    ⟨fun h ↦ CircularSmirnovWord.ext h, congrArg CircularSmirnovWord.word⟩

/-- Fintype instance on `CircularSmirnovWord` induced by the injective `word` projection. -/
noncomputable instance {m : ℕ} (a : Fin m → ℕ) : Fintype (CircularSmirnovWord a) :=
  @Fintype.ofFinite _
    (Finite.of_injective CircularSmirnovWord.word fun _ _ h ↦ CircularSmirnovWord.ext h)

/-- Forget the endpoint constraint of a `CircularSmirnovWord`. -/
def CircularSmirnovWord.toSmirnovColorWord {m : ℕ} {a : Fin m → ℕ}
    (w : CircularSmirnovWord a) : SmirnovColorWord a where
  word := w.word
  occCount_eq := w.occCount_eq
  smirnov := w.smirnov

/-- Number of circular Smirnov color-words with multiplicities `a : Fin m → ℕ`. -/
noncomputable def SNonuniform {m : ℕ} (a : Fin m → ℕ) : ℕ :=
  Fintype.card (CircularSmirnovWord a)

/-- Definitional unfolding of `SNonuniform`. -/
theorem SNonuniform_def {m : ℕ} (a : Fin m → ℕ) :
    SNonuniform a = Fintype.card (CircularSmirnovWord a) := rfl

/-- Number of balanced circular Smirnov color-words with `m` colors each occurring `n` times. -/
noncomputable def S (m n : ℕ) : ℕ := Fintype.card (CircularSmirnovWord (m := m) (fun _ ↦ n))

/-- Definitional unfolding of `S`. -/
theorem S_def (m n : ℕ) : S m n = Fintype.card (CircularSmirnovWord (m := m) (fun _ ↦ n)) := rfl

/-- Replace each letter of a nonuniform admissible word by its part index (color). -/
def colorWordOfAdmissibleNonuniform {m : ℕ} {n : Fin m → ℕ}
    (w : AdmissibleWordNonuniform n) : CircularSmirnovWord n where
  word k := (w.word k).1
  occCount_eq i := by
    classical
    rw [Function.occCount_def, Nat.card_eq_fintype_card]
    let e0 := Equiv.ofBijective w.word w.bijective
    let e : {k : Fin (∑ j, n j) // (w.word k).1 = i} ≃ Fin (n i) :=
      { toFun := fun k ↦ Fin.cast (congrArg n k.2) (w.word k.1).2
        invFun := fun j ↦ ⟨e0.symm ⟨i, j⟩, congrArg Sigma.fst (e0.apply_symm_apply ⟨i, j⟩)⟩
        left_inv := fun k ↦ Subtype.ext <| e0.injective <| by
          rw [e0.apply_symm_apply]
          have hmk : ∀ (p : (a : Fin m) × Fin (n a)) (h : p.1 = i),
              (⟨i, Fin.cast (congrArg n h) p.2⟩ : (a : Fin m) × Fin (n a)) = p := fun p h ↦ by
            cases p; cases h; rfl
          exact hmk (w.word k.1) k.2
        right_inv := fun j ↦ Fin.ext <| by
          have h : w.word (e0.symm ⟨i, j⟩) = ⟨i, j⟩ := e0.apply_symm_apply ⟨i, j⟩
          simpa only [Fin.val_cast] using
            congrArg (fun p : (a : Fin m) × Fin (n a) ↦ p.2.val) h }
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  smirnov := w.smirnov
  distinctEndpoints := w.distinctEndpoints

@[simp, grind =] theorem colorWordOfAdmissibleNonuniform_word {m : ℕ} {n : Fin m → ℕ}
    (w : AdmissibleWordNonuniform n) (k : Fin (∑ i, n i)) :
    (colorWordOfAdmissibleNonuniform w).word k = (w.word k).1 := rfl

/-- Replace each letter of a balanced admissible word by its part index (color). -/
def colorWordOfAdmissible {m n : ℕ} (w : AdmissibleWord m n) :
    CircularSmirnovWord (m := m) (fun _ ↦ n) :=
  colorWordOfAdmissibleNonuniform (admissibleWordEquivNonuniform m n w)

@[simp, grind =] theorem colorWordOfAdmissible_word {m n : ℕ} (w : AdmissibleWord m n) k :
    (colorWordOfAdmissible w).word k =
      (w.word (Fin.cast (by simp [Finset.sum_const, smul_eq_mul]) k)).1 := rfl

end ColorWords

section FiberReduction

/-- Canonical bijection between nonuniform admissible words and pairs consisting of a circular
Smirnov color-word and a family of permutations within each color class. -/
noncomputable def admissibleWordNonuniformEquivProdPerm {m : ℕ} (n : Fin m → ℕ) :
    AdmissibleWordNonuniform n ≃
      CircularSmirnovWord n × (∀ i : Fin m, Equiv.Perm (Fin (n i))) :=
  let fiberPos (c : CircularSmirnovWord n) (i : Fin m) :
      Fin (n i) ≃ {k : Fin (∑ j, n j) // c.word k = i} :=
    have hcard : (Finset.univ.filter (fun k : Fin (∑ j, n j) ↦ c.word k = i)).card = n i := by
      rw [← Function.occCount_eq_card_filter, c.occCount_eq i]
    ((Finset.univ.filter (fun k ↦ c.word k = i)).orderIsoOfFin hcard).toEquiv.trans
      (Equiv.subtypeEquivRight (by simp))
  let sndCast (p : (i : Fin m) × Fin (n i)) {i : Fin m} (h : p.1 = i) : Fin (n i) :=
    Fin.cast (congrArg n h) p.2
  let sndCastMk (p : (i : Fin m) × Fin (n i)) {i : Fin m} (h : p.1 = i) :
      (⟨i, sndCast p h⟩ : (j : Fin m) × Fin (n j)) = p := by
    cases p; cases h; rfl
  let permAux (c : CircularSmirnovWord n) (π : ∀ i : Fin m, Equiv.Perm (Fin (n i)))
      (k : Fin (∑ j, n j)) {i : Fin m} (hk : c.word k = i) :
      sndCast (⟨c.word k, π (c.word k) ((fiberPos c (c.word k)).symm ⟨k, rfl⟩)⟩) hk =
        π i ((fiberPos c i).symm ⟨k, hk⟩) := by
    cases hk; rfl
  { toFun := fun w ↦
      (colorWordOfAdmissibleNonuniform w, fun i ↦
        let c := colorWordOfAdmissibleNonuniform w
        let f : Fin (n i) → Fin (n i) := fun r ↦
          sndCast (w.word (fiberPos c i r).1) (fiberPos c i r).2
        have hinj : Function.Injective f := fun r₁ r₂ h ↦ by
          have hw : w.word (fiberPos c i r₁).1 = w.word (fiberPos c i r₂).1 := by
            rw [← sndCastMk (w.word (fiberPos c i r₁).1) (fiberPos c i r₁).2,
              ← sndCastMk (w.word (fiberPos c i r₂).1) (fiberPos c i r₂).2]
            exact congrArg (fun x ↦ (⟨i, x⟩ : (j : Fin m) × Fin (n j))) h
          exact (fiberPos c i).injective (Subtype.ext (w.bijective.injective hw))
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩))
    invFun := fun p ↦
      let c := p.1
      let π := p.2
      let word : Fin (∑ i, n i) → (i : Fin m) × Fin (n i) := fun k ↦
        ⟨c.word k, π (c.word k) ((fiberPos c (c.word k)).symm ⟨k, rfl⟩)⟩
      let invWord : (i : Fin m) × Fin (n i) → Fin (∑ j, n j) := fun q ↦
        (fiberPos c q.1 ((π q.1).symm q.2)).1
      have hbij : Function.Bijective word := by
        refine Function.bijective_iff_has_inverse.mpr ⟨invWord, ?_, ?_⟩
        · intro k
          dsimp only [word, invWord]
          rw [Equiv.symm_apply_apply]
          exact congrArg Subtype.val ((fiberPos c (c.word k)).apply_symm_apply ⟨k, rfl⟩)
        · rintro ⟨i, j⟩
          dsimp only [word, invWord]
          let r : Fin (n i) := (π i).symm j
          let k := (fiberPos c i r).1
          have hk : c.word k = i := (fiberPos c i r).2
          rw [← sndCastMk ⟨c.word k, π (c.word k) ((fiberPos c (c.word k)).symm ⟨k, rfl⟩)⟩ hk,
            permAux c π k hk, (fiberPos c i).symm_apply_apply r, (π i).apply_symm_apply j]
      { word := word
        bijective := hbij
        smirnov := c.smirnov
        distinctEndpoints := c.distinctEndpoints }
    left_inv := fun w ↦ by
      apply AdmissibleWordNonuniform.ext; funext k
      let c := colorWordOfAdmissibleNonuniform w
      let r := (fiberPos c (c.word k)).symm ⟨k, rfl⟩
      have hr : (fiberPos c (c.word k) r).1 = k :=
        congrArg Subtype.val ((fiberPos c (c.word k)).apply_symm_apply ⟨k, rfl⟩)
      have hk' : (w.word (fiberPos c (c.word k) r).1).1 = c.word k := (fiberPos c (c.word k) r).2
      change (⟨c.word k, sndCast (w.word (fiberPos c (c.word k) r).1) hk'⟩ :
        (i : Fin m) × Fin (n i)) = w.word k
      rw [sndCastMk (w.word (fiberPos c (c.word k) r).1) hk']; exact congrArg w.word hr
    right_inv := fun p ↦ by
      rcases p with ⟨c, π⟩
      refine Prod.ext (by ext k; rfl) (funext fun i ↦ Equiv.Perm.ext fun r ↦ Fin.ext ?_)
      have hc : ∀ w' : AdmissibleWordNonuniform n, (∀ k, (w'.word k).1 = c.word k) →
          colorWordOfAdmissibleNonuniform w' = c :=
        fun w' hw' ↦ CircularSmirnovWord.ext (funext hw')
      have hstep : ∀ (k : Fin (∑ j, n j)) (hk : c.word k = i),
          (π (c.word k) ((fiberPos c (c.word k)).symm ⟨k, rfl⟩)).val =
            (π i ((fiberPos c i).symm ⟨k, hk⟩)).val := fun k hk ↦ by cases hk; rfl
      dsimp only
      rw [Equiv.ofBijective_apply]
      dsimp only [sndCast]
      rw [Fin.val_cast, hc _ (fun _ ↦ rfl), hstep _ (fiberPos c i r).2]
      exact congrArg Fin.val (congrArg (π i) ((fiberPos c i).symm_apply_apply r)) }

@[simp] theorem admissibleWordNonuniformEquivProdPerm_apply_fst {m : ℕ} (n : Fin m → ℕ)
    (w : AdmissibleWordNonuniform n) :
    (admissibleWordNonuniformEquivProdPerm n w).1 = colorWordOfAdmissibleNonuniform w := rfl

@[simp] theorem colorWordOfAdmissibleNonuniform_symm {m : ℕ} (n : Fin m → ℕ)
    (p : CircularSmirnovWord n × (∀ i : Fin m, Equiv.Perm (Fin (n i)))) :
    colorWordOfAdmissibleNonuniform ((admissibleWordNonuniformEquivProdPerm n).symm p) = p.1 := rfl

/-- Canonical bijection between balanced admissible words and pairs consisting of a balanced
circular Smirnov color-word and an `m`-tuple of permutations in `S_n`. -/
noncomputable def admissibleWordEquivProdPerm (m n : ℕ) :
    AdmissibleWord m n ≃
      CircularSmirnovWord (m := m) (fun _ ↦ n) × (Fin m → Equiv.Perm (Fin n)) :=
  (admissibleWordEquivNonuniform m n).trans
    (admissibleWordNonuniformEquivProdPerm (m := m) (fun _ ↦ n))

@[simp] theorem admissibleWordEquivProdPerm_apply_fst (m n : ℕ) (w : AdmissibleWord m n) :
    (admissibleWordEquivProdPerm m n w).1 = colorWordOfAdmissible w := rfl

@[simp] theorem colorWordOfAdmissible_symm (m n : ℕ)
    (p : CircularSmirnovWord (m := m) (fun _ ↦ n) × (Fin m → Equiv.Perm (Fin n))) :
    colorWordOfAdmissible ((admissibleWordEquivProdPerm m n).symm p) = p.1 := by
  simp [colorWordOfAdmissible, admissibleWordEquivProdPerm]

/-- Nonuniform reduction formula: `WNonuniform n = SNonuniform n * ∏ i, (n i)!`. -/
theorem WNonuniform_eq_SNonuniform_mul_prod_factorial {m : ℕ} (n : Fin m → ℕ) :
    WNonuniform n = SNonuniform n * ∏ i : Fin m, (n i).factorial := by
  rw [WNonuniform_def, SNonuniform_def,
    Fintype.card_congr (admissibleWordNonuniformEquivProdPerm n),
    Fintype.card_prod, Fintype.card_pi]; simp [Fintype.card_perm]

/-- Balanced reduction formula: `W m n = S m n * (n!)^m` for `m, n ≥ 1`. -/
theorem W_eq_S_mul_factorial_pow (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    W m n = S m n * (n.factorial) ^ m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [W_eq_WNonuniform, WNonuniform_eq_SNonuniform_mul_prod_factorial, S_def, SNonuniform_def,
    Finset.prod_const, Finset.card_fin]

/-- Unrestricted balanced reduction formula: `W m n = S m n * (n!)^m` for all `m, n : ℕ`. -/
theorem W_eq_S_mul_factorial_pow_all (m n : ℕ) :
    W m n = S m n * (n.factorial) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [W_eq_WNonuniform, WNonuniform_eq_SNonuniform_mul_prod_factorial, S_def, SNonuniform_def]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [W_eq_WNonuniform, WNonuniform_eq_SNonuniform_mul_prod_factorial, S_def, SNonuniform_def]
    · exact W_eq_S_mul_factorial_pow m n hm hn

end FiberReduction

section EndpointWords

/-- Smirnov color-words beginning at `s`, ending at `r`, and using `a i` additional occurrences of
each color `i` after the first position (total length `∑ i, a i + 1`). -/
@[ext]
structure AfterColorWord {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) : Type where
  /-- The underlying color sequence of length `∑ i, a i + 1`. -/
  word : Fin (∑ i, a i + 1) → Fin m
  /-- The word begins with color `s`. -/
  head_eq : word 0 = s
  /-- The word ends with color `r`. -/
  last_eq : word (Fin.last _) = r
  /-- No two consecutive positions share the same color. -/
  smirnov : IsSmirnov word
  /-- After the first letter, color `i` occurs `a i` times. -/
  occCount_tail : ∀ i, Function.occCount (word ∘ Fin.succ) i = a i

/-- Decidable equality on `AfterColorWord` via underlying `word`. -/
instance {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) : DecidableEq (AfterColorWord a s r) := fun x y ↦
  decidable_of_iff (x.word = y.word) ⟨fun h ↦ AfterColorWord.ext h, congrArg AfterColorWord.word⟩

/-- Fintype instance on `AfterColorWord` induced by the injective `word` projection. -/
noncomputable instance {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) : Fintype (AfterColorWord a s r) :=
  @Fintype.ofFinite _ (Finite.of_injective AfterColorWord.word fun _ _ h ↦ AfterColorWord.ext h)

/-- Number of `AfterColorWord`s with post-first counts `a` and endpoints `s`, `r`. -/
noncomputable def fAfter {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) : ℕ :=
  Fintype.card (AfterColorWord a s r)

/-- Definitional unfolding of `fAfter`. -/
theorem fAfter_def {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) :
    fAfter a s r = Fintype.card (AfterColorWord a s r) := rfl

/-- Smirnov color-words with total multiplicity vector `a`, starting at `s` and ending at `r`
(requiring positive total length). -/
@[ext]
structure EndpointColorWord {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) : Type where
  /-- The underlying color sequence of length `∑ i, a i`. -/
  word : Fin (∑ i, a i) → Fin m
  /-- Each color `i` appears `a i` times in total. -/
  occCount_eq : ∀ i, Function.occCount word i = a i
  /-- No two consecutive positions share the same color. -/
  smirnov : IsSmirnov word
  /-- The word is nonempty, starts at `s`, and ends at `r`. -/
  endpoints :
    ∃ h0 : 0 < ∑ i, a i,
      word ⟨0, h0⟩ = s ∧ word ⟨∑ i, a i - 1, Nat.sub_lt h0 zero_lt_one⟩ = r

/-- Decidable equality on `EndpointColorWord` via underlying `word`. -/
instance {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) : DecidableEq (EndpointColorWord a s r) :=
  fun x y ↦ decidable_of_iff (x.word = y.word)
    ⟨fun h ↦ EndpointColorWord.ext h, congrArg EndpointColorWord.word⟩

/-- Fintype instance on `EndpointColorWord` induced by the injective `word` projection. -/
noncomputable instance {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) :
    Fintype (EndpointColorWord a s r) :=
  @Fintype.ofFinite _
    (Finite.of_injective EndpointColorWord.word fun _ _ h ↦ EndpointColorWord.ext h)

/-- Number of total-count Smirnov color-words with counts `a` and endpoints `s`, `r`. -/
noncomputable def fTotal {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) : ℕ :=
  Fintype.card (EndpointColorWord a s r)

/-- Definitional unfolding of `fTotal`. -/
theorem fTotal_def {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) :
    fTotal a s r = Fintype.card (EndpointColorWord a s r) := rfl

/-- Number of balanced Smirnov color-words of length `m * n` with `n` occurrences of each color,
beginning at `s` and ending at `r`. -/
noncomputable def fBal (m n : ℕ) (s r : Fin m) : ℕ :=
  fTotal (m := m) (fun _ ↦ n) s r

/-- Definitional unfolding of `fBal`. -/
theorem fBal_def (m n : ℕ) (s r : Fin m) :
    fBal m n s r = fTotal (m := m) (fun _ ↦ n) s r := rfl

private lemma occCount_comp_finCast {m M N : ℕ} (h : M = N) (w : Fin N → Fin m) (i : Fin m) :
    Function.occCount (w ∘ Fin.cast h) i = Function.occCount w i := by subst h; rfl

/-- Equivalence between `AfterColorWord a s r` and `EndpointColorWord` with one extra occurrence
of the starting color `s`. -/
def afterColorWordEquivEndpointColorWord {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) :
    AfterColorWord a s r ≃ EndpointColorWord (fun i ↦ a i + if i = s then 1 else 0) s r :=
  let hsum : (∑ i : Fin m, (a i + if i = s then 1 else 0)) = ∑ i : Fin m, a i + 1 := by
    simp [Finset.sum_add_distrib]
  { toFun := fun w ↦
      { word := w.word ∘ Fin.cast hsum
        occCount_eq := fun i ↦ by
          classical
          rw [occCount_comp_finCast hsum w.word i]
          have hocc := Function.occCount_succ w.word i
          rw [w.occCount_tail i, w.head_eq] at hocc; rw [← hocc]; simp [eq_comm]
        smirnov := (isSmirnov_comp_finCast hsum w.word).2 w.smirnov
        endpoints := by
          have h0 : 0 < ∑ i : Fin m, (a i + if i = s then 1 else 0) := by omega
          refine ⟨h0, by simpa [Function.comp_def] using w.head_eq, ?_⟩
          have hcastLast : Fin.cast hsum ⟨(∑ i : Fin m, (a i + if i = s then 1 else 0)) - 1,
              Nat.sub_lt h0 zero_lt_one⟩ = Fin.last (∑ i : Fin m, a i) := by ext; simp [hsum]
          simpa [Function.comp_def, hcastLast] using w.last_eq }
    invFun := fun w ↦
      { word := w.word ∘ Fin.cast hsum.symm
        head_eq := by
          obtain ⟨h0, hs, _⟩ := w.endpoints
          have h0eq : Fin.cast hsum.symm 0 = ⟨0, h0⟩ := rfl
          simpa [Function.comp_def, h0eq] using hs
        last_eq := by
          obtain ⟨h0, _, hr⟩ := w.endpoints
          have hcastLast : Fin.cast hsum.symm (Fin.last (∑ i : Fin m, a i)) =
              ⟨(∑ i : Fin m, (a i + if i = s then 1 else 0)) - 1,
                Nat.sub_lt h0 zero_lt_one⟩ := by ext; simp [hsum]
          simpa [Function.comp_def, hcastLast] using hr
        smirnov := (isSmirnov_comp_finCast hsum.symm w.word).2 w.smirnov
        occCount_tail := fun i ↦ by
          classical
          have hocc := Function.occCount_succ (w.word ∘ Fin.cast hsum.symm) i
          have h0 : (w.word ∘ Fin.cast hsum.symm) 0 = s := by
            obtain ⟨h0', hs, _⟩ := w.endpoints
            have h0eq : Fin.cast hsum.symm 0 = ⟨0, h0'⟩ := rfl
            simpa [Function.comp_def, h0eq] using hs
          rw [h0, occCount_comp_finCast hsum.symm w.word i, w.occCount_eq i] at hocc
          have hite : (if s = i then 1 else 0) = if i = s then 1 else 0 := by simp [eq_comm]
          rw [hite] at hocc; exact Nat.add_right_cancel hocc }
    left_inv := fun w ↦ by ext k; simp [Function.comp_def]
    right_inv := fun w ↦ by ext k; simp [Function.comp_def] }

@[simp] theorem afterColorWordEquivEndpointColorWord_apply_word {m : ℕ} (a : Fin m → ℕ)
    (s r : Fin m) (w : AfterColorWord a s r) k :
    (afterColorWordEquivEndpointColorWord a s r w).word k =
      w.word (Fin.cast (by simp [Finset.sum_add_distrib]) k) := rfl

@[simp] theorem afterColorWordEquivEndpointColorWord_symm_apply_word {m : ℕ} (a : Fin m → ℕ)
    (s r : Fin m) (w : EndpointColorWord (fun i ↦ a i + if i = s then 1 else 0) s r) k :
    ((afterColorWordEquivEndpointColorWord a s r).symm w).word k =
      w.word (Fin.cast (by simp [Finset.sum_add_distrib]) k) := rfl

/-- Transport an `EndpointColorWord` along an equality of multiplicity vectors. -/
def endpointColorWordCongr {m : ℕ} {a b : Fin m → ℕ} (hab : a = b) (s r : Fin m) :
    EndpointColorWord a s r ≃ EndpointColorWord b s r :=
  let map {x y : Fin m → ℕ} (hxy : x = y) (w : EndpointColorWord x s r) :
      EndpointColorWord y s r :=
    { word := w.word ∘ Fin.cast (congrArg (fun c ↦ ∑ i, c i) hxy).symm
      occCount_eq := fun i ↦ by rw [occCount_comp_finCast, w.occCount_eq i, hxy]
      smirnov := (isSmirnov_comp_finCast _ w.word).2 w.smirnov
      endpoints := by
        obtain ⟨h0, hs, hr⟩ := w.endpoints
        have hpos : 0 < ∑ i, y i := by simpa [hxy] using h0
        have h0eq : Fin.cast (congrArg (fun c ↦ ∑ i, c i) hxy).symm ⟨0, hpos⟩ = ⟨0, h0⟩ := rfl
        have hlast : Fin.cast (congrArg (fun c ↦ ∑ i, c i) hxy).symm
            ⟨∑ i, y i - 1, Nat.sub_lt hpos zero_lt_one⟩ =
              ⟨∑ i, x i - 1, Nat.sub_lt h0 zero_lt_one⟩ := by ext; simp [hxy]
        exact ⟨hpos, by simpa [Function.comp_def, h0eq] using hs,
          by simpa [Function.comp_def, hlast] using hr⟩ }
  { toFun := map hab
    invFun := map hab.symm
    left_inv := fun w ↦ by ext k; simp [map, Function.comp_def]
    right_inv := fun w ↦ by ext k; simp [map, Function.comp_def] }

/-- Equivalence between `EndpointColorWord a s r` and `AfterColorWord` with one fewer occurrence
of the starting color `s`, when `1 ≤ a s`. -/
def endpointColorWordEquivAfterColorWord {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) (hs : 1 ≤ a s) :
    EndpointColorWord a s r ≃ AfterColorWord (fun i ↦ a i - if i = s then 1 else 0) s r :=
  have ha : a = fun i ↦ (a i - if i = s then 1 else 0) + if i = s then 1 else 0 := by
    funext i
    split_ifs with his
    · subst his; omega
    · simp
  (endpointColorWordCongr ha s r).trans (afterColorWordEquivEndpointColorWord _ s r).symm

/-- Converting post-first counts `a` to total counts adds `1` to the multiplicity of `s`. -/
theorem fAfter_eq_fTotal {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) :
    fAfter a s r = fTotal (fun i ↦ a i + if i = s then 1 else 0) s r :=
  Fintype.card_congr (afterColorWordEquivEndpointColorWord a s r)

/-- When `1 ≤ a s`, total-count color-words starting at `s` reduce to post-first color-words
with `a s` decremented by `1`. -/
theorem fTotal_eq_fAfter {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) (hs : 1 ≤ a s) :
    fTotal a s r = fAfter (fun i ↦ a i - if i = s then 1 else 0) s r :=
  Fintype.card_congr (endpointColorWordEquivAfterColorWord a s r hs)

/-- If the starting color `s` has multiplicity `0`, no `EndpointColorWord` exists. -/
theorem fTotal_eq_zero_of_count_eq_zero {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) (hs : a s = 0) :
    fTotal a s r = 0 := by
  classical
  rw [fTotal_def, Fintype.card_eq_zero_iff]; refine ⟨fun w ↦ ?_⟩
  obtain ⟨h0, hstart, _⟩ := w.endpoints
  have hpos := (Function.occCount_pos w.word s).mpr ⟨⟨0, h0⟩, hstart⟩
  rw [w.occCount_eq s, hs] at hpos; omega

/-- If the ending color `r` has multiplicity `0`, no `EndpointColorWord` exists. -/
theorem fTotal_eq_zero_of_last_count_eq_zero {m : ℕ} (a : Fin m → ℕ) (s r : Fin m)
    (hr : a r = 0) : fTotal a s r = 0 := by
  classical
  rw [fTotal_def, Fintype.card_eq_zero_iff]; refine ⟨fun w ↦ ?_⟩
  obtain ⟨h0, _, hlast⟩ := w.endpoints
  have hpos := (Function.occCount_pos w.word r).mpr
    ⟨⟨∑ i, a i - 1, Nat.sub_lt h0 zero_lt_one⟩, hlast⟩
  rw [w.occCount_eq r, hr] at hpos; omega

/-- Conditional bridge expressing `fTotal` in terms of `fAfter` for arbitrary `a`. -/
theorem fTotal_eq_ite_fAfter {m : ℕ} (a : Fin m → ℕ) (s r : Fin m) :
    fTotal a s r = if 1 ≤ a s then fAfter (fun i ↦ a i - if i = s then 1 else 0) s r else 0 := by
  split_ifs with hs
  · exact fTotal_eq_fAfter a s r hs
  · exact fTotal_eq_zero_of_count_eq_zero a s r (by omega)

/-- Stratification of nonempty circular Smirnov color-words by their ordered distinct endpoint
pairs `(s, r)`. -/
def circularSmirnovWordEquivSigmaEndpointColorWord {m : ℕ} {a : Fin m → ℕ} (ha : 0 < ∑ i, a i) :
    CircularSmirnovWord a ≃
      Σ p : {p : Fin m × Fin m // p.1 ≠ p.2}, EndpointColorWord a p.1.1 p.1.2 where
  toFun w :=
    ⟨⟨(w.word ⟨0, ha⟩, w.word ⟨∑ i, a i - 1, Nat.sub_lt ha zero_lt_one⟩),
      w.distinctEndpoints ha⟩,
      ⟨w.word, w.occCount_eq, w.smirnov, ⟨ha, rfl, rfl⟩⟩⟩
  invFun p :=
    { word := p.2.word
      occCount_eq := p.2.occCount_eq
      smirnov := p.2.smirnov
      distinctEndpoints := fun _ ↦ by
        obtain ⟨_, hs, hr⟩ := p.2.endpoints; rw [hs, hr]; exact p.1.2 }
  left_inv w := by ext k; rfl
  right_inv p := by
    rcases p with ⟨⟨⟨s, r⟩, _⟩, w⟩
    obtain ⟨_, hs, hr⟩ := w.endpoints
    have hheq : ∀ {s₁ r₁ s₂ r₂ : Fin m} (hs' : s₁ = s₂) (hr' : r₁ = r₂)
        (w₁ : EndpointColorWord a s₁ r₁) (w₂ : EndpointColorWord a s₂ r₂),
        w₁.word = w₂.word → HEq w₁ w₂ := fun hs' hr' w₁ w₂ hw ↦ by
      cases hs'; cases hr'; exact heq_of_eq (EndpointColorWord.ext hw)
    exact Sigma.ext (Subtype.ext (Prod.ext hs hr)) (hheq hs hr _ w rfl)

/-- Decomposition of `SNonuniform a` by distinct ordered endpoint pairs `(s, r)` when the word
length is positive. -/
theorem SNonuniform_eq_sum_fTotal {m : ℕ} (a : Fin m → ℕ) (ha : 0 < ∑ i, a i) :
    SNonuniform a = ∑ s : Fin m, ∑ r : Fin m, if s ≠ r then fTotal a s r else 0 := by
  classical
  rw [SNonuniform_def, Fintype.card_congr (circularSmirnovWordEquivSigmaEndpointColorWord ha),
    Fintype.card_sigma]
  simp only [← fTotal_def]
  have hsub : (∑ p : {p : Fin m × Fin m // p.1 ≠ p.2}, fTotal a p.1.1 p.1.2) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2), fTotal a p.1 p.2 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2)
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun p ↦ fTotal a p.1 p.2)]
  rw [hsub, Finset.sum_filter, Fintype.sum_prod_type]

/-- Decomposition of balanced `S m n` by distinct ordered endpoint pairs `(s, r)` for
`m, n ≥ 1`. -/
theorem S_eq_sum_fBal (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    S m n = ∑ s : Fin m, ∑ r : Fin m, if s ≠ r then fBal m n s r else 0 := by
  have hmul : (∑ i : Fin m, n) = m * n := by simp [Finset.sum_const, smul_eq_mul]
  simpa only [S_def, SNonuniform_def, fBal_def] using
    SNonuniform_eq_sum_fTotal (m := m) (fun _ ↦ n) (hmul ▸ Nat.mul_pos hm hn)

end EndpointWords

section SanityChecks

/-- For `m ≥ 2` and `n = 1`, balanced circular Smirnov words biject with permutations in `S_m`,
giving `S m 1 = m!`. -/
theorem S_one {m : ℕ} (hm : 2 ≤ m) : S m 1 = m.factorial := by
  classical
  have hsum : (∑ _ : Fin m, (1 : ℕ)) = m := by simp [Finset.sum_const, smul_eq_mul]
  let e : CircularSmirnovWord (m := m) (fun _ ↦ 1) ≃ Equiv.Perm (Fin m) :=
    { toFun := fun w ↦
        let f : Fin m → Fin m := w.word ∘ Fin.cast hsum.symm
        have hsurj : Function.Surjective f := fun i ↦ (Function.occCount_pos f i).mp <| by
          rw [occCount_comp_finCast hsum.symm w.word i, w.occCount_eq i]; exact zero_lt_one
        Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩)
      invFun := fun σ ↦
        let f : Fin (∑ _ : Fin m, (1 : ℕ)) → Fin m := σ ∘ Fin.cast hsum
        have hinj : Function.Injective f := σ.injective.comp (Fin.cast_injective _)
        { word := f
          occCount_eq := fun i ↦ by
            have hrange : ∃ k, f k = i := ⟨Fin.cast hsum.symm (σ.symm i), by simp [f]⟩
            simp [Function.occCount_of_injective f hinj, hrange]
          smirnov := fun i hi heq ↦ by have hval := congrArg Fin.val (hinj heq); simp at hval
          distinctEndpoints := fun h0 heq ↦ by
            have hval := congrArg Fin.val (hinj heq); simp only at hval; omega }
      left_inv := fun w ↦ by ext k; simp [Function.comp_def]
      right_inv := fun σ ↦ by ext k; simp [Function.comp_def] }
  rw [S_def, Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

/-- Concrete sanity check for three colors of multiplicity one: `S 3 1 = 6`. -/
theorem S_three_one : S 3 1 = 6 := by rw [S_one (by omega)]; decide

/-- Concrete sanity check for balanced admissible words over three singletons: `W 3 1 = 6`. -/
theorem W_three_one : W 3 1 = 6 := by simp [W_eq_S_mul_factorial_pow, S_three_one]

/-- Degenerate single-color sanity check: `S 1 1 = 0`. -/
theorem S_one_one : S 1 1 = 0 := by
  rw [S_def, Fintype.card_eq_zero_iff]
  refine ⟨fun w ↦ ?_⟩
  have h1 : (∑ _ : Fin 1, (1 : ℕ)) = 1 := by simp [Finset.sum_const, smul_eq_mul]
  exact hasDistinctEndpoints_one (w.word ∘ Fin.cast h1.symm)
    ((hasDistinctEndpoints_comp_finCast h1.symm w.word).2 w.distinctEndpoints)

/-- Degenerate single-color sanity check: `W 1 1 = 0`. -/
theorem W_one_one : W 1 1 = 0 := by simp [W_eq_S_mul_factorial_pow, S_one_one]

end SanityChecks

end Papers.arxiv_2510_26597
