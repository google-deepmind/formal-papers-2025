module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Thapen, "On the consistency of
   stronger lower bounds for NEXP", arXiv:2504.03320, https://arxiv.org/abs/2504.03320, DOI:
   https://doi.org/10.46298/lmcs-21(4:23)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03320.TreeForcing
public import Papers.arxiv_2504_03320.TuringMachine
public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Nat.Pairing
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.LanguageMap
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Countable Skolemized first-order language `LMeta` and nonstandard extension `MStar`

This module sets up the countable first-order meta-language `LMeta` expanding arithmetic on `ℕ`
with:
- Gödel codes for partial matchings (`PMatch m`), PHP decision trees (`PHPTree m`), and 1D tree
  families (`Fin (z + 1) → PHPTree m`).
- Skolem functions for matching extensions (`(G1)`), tree evaluation (`(G2)`), switching-lemma
  families (`(G3)`), binary-search induction (`(G4)`), and `TreeRep` witness extraction.
- Countably many standard oracle predicates `stdOracles : ℕ → ℕ → Prop` (`stdOracles 0` encoding
  all universal Turing machine computation tableaux `stdCompSet`, and `stdOracles (idx + 1)`
  encoding Skolem witnesses for every true $\forall\tilde\Sigma^{1,b}_1(\mathbb{N})$ sentence).

Via compactness (`Theory.isSatisfiable_iff_isFinitelySatisfiable`) and Löwenheim–Skolem
(`exists_elementarilyEquivalent_card_eq`), we obtain a countable nonstandard elementary extension
`MStar : Type` of `ℕ_meta` containing a nonstandard element `nNs : MStar`, together with the
universal transfer principle `transfer_univ`.
-/

public section

namespace Papers.arxiv_2504_03320

open FirstOrder FirstOrder.Language Cardinal

/-! ## Countability of syntax and combinatorial objects -/

private def encodeBATerm {n : ℕ} : BATerm n → ℕ
  | .var i => 8 * i.1
  | .zero => 1
  | .one => 2
  | .add t₁ t₂ => 8 * Nat.pair (encodeBATerm t₁) (encodeBATerm t₂) + 3
  | .mul t₁ t₂ => 8 * Nat.pair (encodeBATerm t₁) (encodeBATerm t₂) + 4
  | .half t => 8 * encodeBATerm t + 5
  | .smash t₁ t₂ => 8 * Nat.pair (encodeBATerm t₁) (encodeBATerm t₂) + 6
  | .len t => 8 * encodeBATerm t + 7

private theorem encodeBATerm_injective {n : ℕ} : Function.Injective (encodeBATerm (n := n)) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var i =>
    cases t₂ with
    | var j => simp only [encodeBATerm] at h; exact congrArg BATerm.var (Fin.ext (by omega))
    | _ => simp only [encodeBATerm] at h; omega
  | zero =>
    cases t₂ with
    | zero => rfl
    | _ => simp only [encodeBATerm] at h; omega
  | one =>
    cases t₂ with
    | one => rfl
    | _ => simp only [encodeBATerm] at h; omega
  | add a b iha ihb =>
    cases t₂ with
    | add c d =>
      simp only [encodeBATerm] at h
      have hp : Nat.pair (encodeBATerm a) (encodeBATerm b) =
          Nat.pair (encodeBATerm c) (encodeBATerm d) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [iha hpair.1, ihb hpair.2]
    | _ => simp only [encodeBATerm] at h; omega
  | mul a b iha ihb =>
    cases t₂ with
    | mul c d =>
      simp only [encodeBATerm] at h
      have hp : Nat.pair (encodeBATerm a) (encodeBATerm b) =
          Nat.pair (encodeBATerm c) (encodeBATerm d) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [iha hpair.1, ihb hpair.2]
    | _ => simp only [encodeBATerm] at h; omega
  | half a iha =>
    cases t₂ with
    | half c =>
      simp only [encodeBATerm] at h
      have ha : encodeBATerm a = encodeBATerm c := by omega
      rw [iha ha]
    | _ => simp only [encodeBATerm] at h; omega
  | smash a b iha ihb =>
    cases t₂ with
    | smash c d =>
      simp only [encodeBATerm] at h
      have hp : Nat.pair (encodeBATerm a) (encodeBATerm b) =
          Nat.pair (encodeBATerm c) (encodeBATerm d) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [iha hpair.1, ihb hpair.2]
    | _ => simp only [encodeBATerm] at h; omega
  | len a iha =>
    cases t₂ with
    | len c =>
      simp only [encodeBATerm] at h
      have ha : encodeBATerm a = encodeBATerm c := by omega
      rw [iha ha]
    | _ => simp only [encodeBATerm] at h; omega

instance instCountableBATerm {n : ℕ} : Countable (BATerm n) :=
  encodeBATerm_injective.countable

private def encodeRelFormula : ∀ {n : ℕ}, RelFormula n → ℕ
  | _, .eq t₁ t₂ => 7 * Nat.pair (encodeBATerm t₁) (encodeBATerm t₂)
  | _, .le t₁ t₂ => 7 * Nat.pair (encodeBATerm t₁) (encodeBATerm t₂) + 1
  | _, .memU k t => 7 * Nat.pair k (encodeBATerm t) + 2
  | _, .memR t => 7 * encodeBATerm t + 3
  | _, .bot => 4
  | _, .imp φ ψ => 7 * Nat.pair (encodeRelFormula φ) (encodeRelFormula ψ) + 5
  | _, .bAllNum bnd ψ => 7 * Nat.pair (encodeBATerm bnd) (encodeRelFormula ψ) + 6

private theorem encodeRelFormula_injective {n : ℕ} :
    Function.Injective (encodeRelFormula (n := n)) := by
  intro φ₁ φ₂ h
  induction φ₁ with
  | eq a b =>
    cases φ₂ with
    | eq c d =>
      simp only [encodeRelFormula] at h
      have hp : Nat.pair (encodeBATerm a) (encodeBATerm b) =
          Nat.pair (encodeBATerm c) (encodeBATerm d) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [encodeBATerm_injective hpair.1, encodeBATerm_injective hpair.2]
    | _ => simp only [encodeRelFormula] at h; omega
  | le a b =>
    cases φ₂ with
    | le c d =>
      simp only [encodeRelFormula] at h
      have hp : Nat.pair (encodeBATerm a) (encodeBATerm b) =
          Nat.pair (encodeBATerm c) (encodeBATerm d) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [encodeBATerm_injective hpair.1, encodeBATerm_injective hpair.2]
    | _ => simp only [encodeRelFormula] at h; omega
  | memU k t =>
    cases φ₂ with
    | memU k' t' =>
      simp only [encodeRelFormula] at h
      have hp : Nat.pair k (encodeBATerm t) = Nat.pair k' (encodeBATerm t') := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [hpair.1, encodeBATerm_injective hpair.2]
    | _ => simp only [encodeRelFormula] at h; omega
  | memR t =>
    cases φ₂ with
    | memR t' =>
      simp only [encodeRelFormula] at h
      rw [encodeBATerm_injective (by omega : encodeBATerm t = encodeBATerm t')]
    | _ => simp only [encodeRelFormula] at h; omega
  | bot =>
    cases φ₂ with
    | bot => rfl
    | _ => simp only [encodeRelFormula] at h; omega
  | imp a b iha ihb =>
    cases φ₂ with
    | imp c d =>
      simp only [encodeRelFormula] at h
      have hp : Nat.pair (encodeRelFormula a) (encodeRelFormula b) =
          Nat.pair (encodeRelFormula c) (encodeRelFormula d) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [iha hpair.1, ihb hpair.2]
    | _ => simp only [encodeRelFormula] at h; omega
  | bAllNum bnd ψ ih =>
    cases φ₂ with
    | bAllNum bnd' ψ' =>
      simp only [encodeRelFormula] at h
      have hp : Nat.pair (encodeBATerm bnd) (encodeRelFormula ψ) =
          Nat.pair (encodeBATerm bnd') (encodeRelFormula ψ') := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [encodeBATerm_injective hpair.1, ih hpair.2]
    | _ => simp only [encodeRelFormula] at h; omega

instance instCountableRelFormula {n : ℕ} : Countable (RelFormula n) :=
  encodeRelFormula_injective.countable

private def encodeFormula : ∀ {n m : ℕ}, Formula n m → ℕ
  | _, _, .eq t₁ t₂ => 7 * Nat.pair (encodeBATerm t₁) (encodeBATerm t₂)
  | _, _, .le t₁ t₂ => 7 * Nat.pair (encodeBATerm t₁) (encodeBATerm t₂) + 1
  | _, _, .mem t j => 7 * Nat.pair (encodeBATerm t) j.1 + 2
  | _, _, .bot => 3
  | _, _, .imp φ ψ => 7 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 4
  | _, _, .allNum φ => 7 * encodeFormula φ + 5
  | _, _, .allSet φ => 7 * encodeFormula φ + 6

private theorem encodeFormula_injective {n m : ℕ} :
    Function.Injective (encodeFormula (n := n) (m := m)) := by
  intro φ₁ φ₂ h
  induction φ₁ with
  | eq a b =>
    cases φ₂ with
    | eq c d =>
      simp only [encodeFormula] at h
      have hp : Nat.pair (encodeBATerm a) (encodeBATerm b) =
          Nat.pair (encodeBATerm c) (encodeBATerm d) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [encodeBATerm_injective hpair.1, encodeBATerm_injective hpair.2]
    | _ => simp only [encodeFormula] at h; omega
  | le a b =>
    cases φ₂ with
    | le c d =>
      simp only [encodeFormula] at h
      have hp : Nat.pair (encodeBATerm a) (encodeBATerm b) =
          Nat.pair (encodeBATerm c) (encodeBATerm d) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [encodeBATerm_injective hpair.1, encodeBATerm_injective hpair.2]
    | _ => simp only [encodeFormula] at h; omega
  | mem t j =>
    cases φ₂ with
    | mem t' j' =>
      simp only [encodeFormula] at h
      have hp : Nat.pair (encodeBATerm t) j.1 = Nat.pair (encodeBATerm t') j'.1 := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [encodeBATerm_injective hpair.1, Fin.ext hpair.2]
    | _ => simp only [encodeFormula] at h; omega
  | bot =>
    cases φ₂ with
    | bot => rfl
    | _ => simp only [encodeFormula] at h; omega
  | imp a b iha ihb =>
    cases φ₂ with
    | imp c d =>
      simp only [encodeFormula] at h
      have hp : Nat.pair (encodeFormula a) (encodeFormula b) =
          Nat.pair (encodeFormula c) (encodeFormula d) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      rw [iha hpair.1, ihb hpair.2]
    | _ => simp only [encodeFormula] at h; omega
  | allNum φ ih =>
    cases φ₂ with
    | allNum φ' =>
      simp only [encodeFormula] at h
      have ha : encodeFormula φ = encodeFormula φ' := by omega
      rw [ih ha]
    | _ => simp only [encodeFormula] at h; omega
  | allSet φ ih =>
    cases φ₂ with
    | allSet φ' =>
      simp only [encodeFormula] at h
      have ha : encodeFormula φ = encodeFormula φ' := by omega
      rw [ih ha]
    | _ => simp only [encodeFormula] at h; omega

instance instCountableFormula {n m : ℕ} : Countable (Formula n m) :=
  encodeFormula_injective.countable

instance instCountablePMatch {m : ℕ} : Countable (PMatch m) :=
  Function.Injective.countable (f := fun ρ : PMatch m => ρ.toFun) (fun _ _ h => PMatch.ext h)

private theorem countable_phpTree_bounded (m d : ℕ) :
    Countable { T : PMatch.PHPTree m // T.depth ≤ d } := by
  induction d with
  | zero =>
    refine Function.Injective.countable (f := fun x : { T : PMatch.PHPTree m // T.depth ≤ 0 } =>
      match x.1 with
      | .leaf b => b
      | _ => false) ?_
    rintro ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ heq
    cases T₁ with
    | leaf b₁ =>
      cases T₂ with
      | leaf b₂ => simp only at heq; subst heq; rfl
      | queryPigeon _ _ => simp [PMatch.PHPTree.depth_queryPigeon] at h₂
      | queryHole _ _ => simp [PMatch.PHPTree.depth_queryHole] at h₂
    | queryPigeon _ _ => simp [PMatch.PHPTree.depth_queryPigeon] at h₁
    | queryHole _ _ => simp [PMatch.PHPTree.depth_queryHole] at h₁
  | succ d ih =>
    have : Countable { T : PMatch.PHPTree m // T.depth ≤ d } := ih
    let toSum : { T : PMatch.PHPTree m // T.depth ≤ d + 1 } →
        Bool ⊕
          (Fin (m + 1) × (Fin m → { T : PMatch.PHPTree m // T.depth ≤ d })) ⊕
          (Fin m × (Fin (m + 1) → { T : PMatch.PHPTree m // T.depth ≤ d })) := fun ⟨T, hT⟩ =>
      match T, hT with
      | .leaf b, _ => Sum.inl b
      | .queryPigeon p ch, hT =>
        Sum.inr (Sum.inl (p, fun h => ⟨ch h, by
          have hsup := Finset.le_sup (f := fun x => (ch x).depth) (Finset.mem_univ h)
          simp only [PMatch.PHPTree.depth_queryPigeon] at hT
          omega⟩))
      | .queryHole h ch, hT =>
        Sum.inr (Sum.inr (h, fun p => ⟨ch p, by
          have hsup := Finset.le_sup (f := fun x => (ch x).depth) (Finset.mem_univ p)
          simp only [PMatch.PHPTree.depth_queryHole] at hT
          omega⟩))
    refine Function.Injective.countable (f := toSum) ?_
    rintro ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ heq
    cases T₁ with
    | leaf b₁ =>
      cases T₂ with
      | leaf b₂ =>
        simp only [toSum, Sum.inl.injEq] at heq
        subst heq; rfl
      | queryPigeon _ _ => simp [toSum] at heq
      | queryHole _ _ => simp [toSum] at heq
    | queryPigeon p₁ ch₁ =>
      cases T₂ with
      | leaf _ => simp [toSum] at heq
      | queryPigeon p₂ ch₂ =>
        simp only [toSum, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, hch⟩
        refine Subtype.ext (congrArg (PMatch.PHPTree.queryPigeon p₁) ?_)
        funext h
        exact congrArg Subtype.val (congrFun hch h)
      | queryHole _ _ => simp [toSum] at heq
    | queryHole hole₁ ch₁ =>
      cases T₂ with
      | leaf _ => simp [toSum] at heq
      | queryPigeon _ _ => simp [toSum] at heq
      | queryHole hole₂ ch₂ =>
        simp only [toSum, Sum.inr.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, hch⟩
        refine Subtype.ext (congrArg (PMatch.PHPTree.queryHole hole₁) ?_)
        funext p
        exact congrArg Subtype.val (congrFun hch p)

instance instCountablePHPTree {m : ℕ} : Countable (PMatch.PHPTree m) := by
  have : ∀ d : ℕ, Countable { T : PMatch.PHPTree m // T.depth ≤ d } :=
    countable_phpTree_bounded m
  exact Function.Injective.countable
    (f := fun T : PMatch.PHPTree m => (⟨T.depth, ⟨T, le_rfl⟩⟩ :
      Σ d : ℕ, { T : PMatch.PHPTree m // T.depth ≤ d }))
    (fun T₁ T₂ h =>
      congrArg (fun x : Σ d, { T : PMatch.PHPTree m // T.depth ≤ d } => x.2.1) h)

/-! ## Injective codings of matchings, trees, and 1D families into `ℕ` -/

/-- Injective encoding of `(m, ρ : PMatch m)` into `ℕ`. -/
noncomputable def encMatch : (Σ m : ℕ, PMatch m) → ℕ :=
  (Countable.exists_injective_nat (Σ m : ℕ, PMatch m)).choose

theorem encMatch_injective : Function.Injective encMatch :=
  (Countable.exists_injective_nat (Σ m : ℕ, PMatch m)).choose_spec

/-- Predicate recognizing valid codes of `PMatch m`. -/
@[expose] def isMatchCode (m r : ℕ) : Prop :=
  ∃ ρ : PMatch m, encMatch ⟨m, ρ⟩ = r

/-- Decode a code `r` to a `PMatch m` (defaulting to `PMatch.empty` if invalid). -/
noncomputable def decMatch (m r : ℕ) : PMatch m :=
  @dite _ (isMatchCode m r) (Classical.propDecidable _) (fun h => h.choose) (fun _ => PMatch.empty)

theorem decMatch_encMatch {m : ℕ} (ρ : PMatch m) : decMatch m (encMatch ⟨m, ρ⟩) = ρ := by
  classical
  have h : isMatchCode m (encMatch ⟨m, ρ⟩) := ⟨ρ, rfl⟩
  simp only [decMatch, dite_eq_left_of_eq_true (eq_true h)]
  have heq := encMatch_injective h.choose_spec
  exact eq_of_heq (Sigma.ext_iff.mp heq).2

/-- Injective encoding of `(m, T : PHPTree m)` into `ℕ`. -/
noncomputable def encTree : (Σ m : ℕ, PMatch.PHPTree m) → ℕ :=
  (Countable.exists_injective_nat (Σ m : ℕ, PMatch.PHPTree m)).choose

theorem encTree_injective : Function.Injective encTree :=
  (Countable.exists_injective_nat (Σ m : ℕ, PMatch.PHPTree m)).choose_spec

/-- Predicate recognizing valid codes of `PHPTree m`. -/
@[expose] def isTreeCode (m t : ℕ) : Prop :=
  ∃ T : PMatch.PHPTree m, encTree ⟨m, T⟩ = t

/-- Decode a code `t` to a `PHPTree m` (defaulting to `leaf false` if invalid). -/
noncomputable def decTree (m t : ℕ) : PMatch.PHPTree m :=
  @dite _ (isTreeCode m t) (Classical.propDecidable _)
    (fun h => h.choose) (fun _ => PMatch.PHPTree.leaf false)

theorem decTree_encTree {m : ℕ} (T : PMatch.PHPTree m) : decTree m (encTree ⟨m, T⟩) = T := by
  classical
  have h : isTreeCode m (encTree ⟨m, T⟩) := ⟨T, rfl⟩
  simp only [decTree, dite_eq_left_of_eq_true (eq_true h)]
  have heq := encTree_injective h.choose_spec
  exact eq_of_heq (Sigma.ext_iff.mp heq).2

/-- Injective encoding of 1D tree families `(m, z, F : Fin (z + 1) → PHPTree m)` into `ℕ`. -/
noncomputable def encFam : (Σ m z : ℕ, Fin (z + 1) → PMatch.PHPTree m) → ℕ :=
  (Countable.exists_injective_nat (Σ m z : ℕ, Fin (z + 1) → PMatch.PHPTree m)).choose

theorem encFam_injective : Function.Injective encFam :=
  (Countable.exists_injective_nat (Σ m z : ℕ, Fin (z + 1) → PMatch.PHPTree m)).choose_spec

/-- Lookup the `i`-th tree code in a coded 1D family `f : Fin (z + 1) → PHPTree m`. -/
noncomputable def famGetNat (m z f i : ℕ) : ℕ :=
  @dite _ ((∃ F : Fin (z + 1) → PMatch.PHPTree m, encFam ⟨m, z, F⟩ = f) ∧ i < z + 1)
    (Classical.propDecidable _) (fun h => encTree ⟨m, h.1.choose ⟨i, h.2⟩⟩) (fun _ => 0)

theorem famGetNat_encFam {m z : ℕ} (F : Fin (z + 1) → PMatch.PHPTree m) {i : ℕ} (hi : i < z + 1) :
    famGetNat m z (encFam ⟨m, z, F⟩) i = encTree ⟨m, F ⟨i, hi⟩⟩ := by
  classical
  have h : (∃ F' : Fin (z + 1) → PMatch.PHPTree m, encFam ⟨m, z, F'⟩ = encFam ⟨m, z, F⟩) ∧
      i < z + 1 := ⟨⟨F, rfl⟩, hi⟩
  simp only [famGetNat, dite_eq_left_of_eq_true (eq_true h)]
  have heq := encFam_injective h.1.choose_spec
  have hF : h.1.choose = F := by
    have h1 := (Sigma.ext_iff.mp heq).2
    have h2 := (Sigma.ext_iff.mp (eq_of_heq h1)).2
    exact eq_of_heq h2
  rw [hF]

/-! ## Tuple packing and standard Skolem oracles `stdOracles` -/

/-- Pack a tuple of `r` natural numbers by iterated Cantor pairing. -/
@[expose] def packTuple : ∀ {r : ℕ}, (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => cantorPair (v 0) (packTuple (fun i => v i.succ))

theorem packTuple_injective {r : ℕ} : Function.Injective (packTuple (r := r)) := by
  induction r with
  | zero => intro v₁ v₂ _; exact Subsingleton.elim v₁ v₂
  | succ r ih =>
    intro v₁ v₂ h
    have hp := cantorPair_injective h
    have htail := ih hp.2
    ext i
    refine Fin.cases hp.1 (fun j => congrFun htail j) i

/-- Injective encoding of all triples `(r, k, ψ : Formula r k)` into `ℕ`. -/
noncomputable def encSigFormula : (Σ r k : ℕ, Formula r k) → ℕ :=
  (Countable.exists_injective_nat (Σ r k : ℕ, Formula r k)).choose

theorem encSigFormula_injective : Function.Injective encSigFormula :=
  (Countable.exists_injective_nat (Σ r k : ℕ, Formula r k)).choose_spec

/-- Canonical oracle index `idx + 1` for a formula `ψ : Formula r k`. -/
noncomputable def oracleIdxOf {r k : ℕ} (ψ : Formula r k) : ℕ :=
  encSigFormula ⟨r, k, ψ⟩ + 1

/-- Standard oracle family `stdOracles : ℕ → ℕ → Prop`:
- `stdOracles 0` packs `stdCompSet e t` as `cantorPair t (cantorPair e y)`.
- `stdOracles (encSigFormula ⟨r, k, ψ⟩ + 1)` packs Skolem witness sets `sk v j` for `ψ` whenever
  `ψ` is `IsSigma1b0` and `∀ v, ∃ V, ψ.Realize StdModel v V`. -/
noncomputable def stdOracles (idx x : ℕ) : Prop :=
  match idx with
  | 0 => ∃ e t y : ℕ, x = cantorPair t (cantorPair e y) ∧ y ∈ (stdCompSet e t).1
  | idx' + 1 =>
    @dite _ (∃ (r k : ℕ) (ψ : Formula r k),
        encSigFormula ⟨r, k, ψ⟩ = idx' ∧ IsSigma1b0 ψ ∧
        ∀ v : Fin r → ℕ, ∃ V : Fin k → BddSet, ψ.Realize StdModel v V)
      (Classical.propDecidable _)
      (fun h =>
        let r := h.choose
        let k := h.choose_spec.choose
        let hsat := h.choose_spec.choose_spec.choose_spec.2.2
        ∃ (j : Fin k) (v : Fin r → ℕ) (y : ℕ),
          x = cantorPair j.1 (cantorPair (packTuple v) y) ∧ y ∈ ((hsat v).choose j).1)
      (fun _ => False)

theorem stdOracles_zero_iff (e t y : ℕ) :
    stdOracles 0 (cantorPair t (cantorPair e y)) ↔ y ∈ (stdCompSet e t).1 := by
  simp only [stdOracles]
  constructor
  · rintro ⟨e', t', y', heq, hy⟩
    rcases cantorPair_injective heq with ⟨ht, hrest⟩
    rcases cantorPair_injective hrest with ⟨he, hy'⟩
    subst ht; subst he; subst hy'
    exact hy
  · intro hy
    exact ⟨e, t, y, rfl, hy⟩

theorem exists_skolem_stdOracles {r k : ℕ} (ψ : Formula r k) (hσ : IsSigma1b0 ψ)
    (hsat : ∀ v : Fin r → ℕ, ∃ V : Fin k → BddSet, ψ.Realize StdModel v V) :
    ∀ v : Fin r → ℕ, ∃ V : Fin k → BddSet,
      ψ.Realize StdModel v V ∧
      ∀ (j : Fin k) (y : ℕ),
        stdOracles (oracleIdxOf ψ) (cantorPair j.1 (cantorPair (packTuple v) y)) ↔ y ∈ (V j).1 := by
  classical
  have hex : ∃ (r' k' : ℕ) (ψ' : Formula r' k'),
      encSigFormula ⟨r', k', ψ'⟩ = encSigFormula ⟨r, k, ψ⟩ ∧ IsSigma1b0 ψ' ∧
      ∀ v : Fin r' → ℕ, ∃ V : Fin k' → BddSet, ψ'.Realize StdModel v V :=
    ⟨r, k, ψ, rfl, hσ, hsat⟩
  let r' := hex.choose
  let k' := hex.choose_spec.choose
  let ψ' := hex.choose_spec.choose_spec.choose
  have hcode : (⟨r', ⟨k', ψ'⟩⟩ : Σ r k : ℕ, Formula r k) = ⟨r, ⟨k, ψ⟩⟩ :=
    encSigFormula_injective hex.choose_spec.choose_spec.choose_spec.1
  have hsat' := hex.choose_spec.choose_spec.choose_spec.2.2
  intro v
  have hbody : ∀ (p : Σ r k : ℕ, Formula r k)
      (hp : p = ⟨r, ⟨k, ψ⟩⟩)
      (hs₁ : ∀ w : Fin p.1 → ℕ, ∃ V : Fin p.2.1 → BddSet, p.2.2.Realize StdModel w V),
      ∃ V : Fin k → BddSet,
        ψ.Realize StdModel v V ∧
        ∀ (j : Fin k) (y : ℕ),
          (∃ (j₁ : Fin p.2.1) (v₁ : Fin p.1 → ℕ) (y₁ : ℕ),
            cantorPair j.1 (cantorPair (packTuple v) y) =
              cantorPair j₁.1 (cantorPair (packTuple v₁) y₁) ∧
            y₁ ∈ ((hs₁ v₁).choose j₁).1) ↔ y ∈ (V j).1 := by
    intro p hp hs₁
    subst hp
    refine ⟨(hs₁ v).choose, (hs₁ v).choose_spec, fun j y => ?_⟩
    constructor
    · rintro ⟨j₁, v₁, y₁, heq, hy⟩
      rcases cantorPair_injective heq with ⟨hj1, hrest⟩
      rcases cantorPair_injective hrest with ⟨hv1, hy1⟩
      have hj : j = j₁ := Fin.ext hj1
      have hv : v = v₁ := packTuple_injective hv1
      subst hj; subst hv; subst hy1
      exact hy
    · intro hy
      exact ⟨j, v, y, rfl, hy⟩
  obtain ⟨V, hVreal, hViff⟩ := hbody ⟨r', ⟨k', ψ'⟩⟩ hcode hsat'
  refine ⟨V, hVreal, fun j y => ?_⟩
  have hor : stdOracles (oracleIdxOf ψ) (cantorPair j.1 (cantorPair (packTuple v) y)) ↔
      ∃ (j₁ : Fin k') (v₁ : Fin r' → ℕ) (y₁ : ℕ),
        cantorPair j.1 (cantorPair (packTuple v) y) =
          cantorPair j₁.1 (cantorPair (packTuple v₁) y₁) ∧
        y₁ ∈ ((hsat' v₁).choose j₁).1 := by
    simp only [oracleIdxOf, stdOracles, dite_eq_left_of_eq_true (eq_true hex)]
    rfl
  exact hor.trans (hViff j y)

/-! ## Skolem functions on `ℕ` for matching, tree, switching, and binary search -/

/-- Canonical capacity divisor `C` returned by `exists_treeRep_family` for `(φ, k, C₀)`. -/
noncomputable def switchC {ar : ℕ} (φ : RelFormula ar) (k C₀ : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ 1 ≤ C₀ then
    (exists_treeRep_family φ stdOracles k C₀ h.1 h.2).choose
  else 1

/-- Canonical tree-depth exponent `d` returned by `exists_treeRep_family` for `(φ, k, C₀)`. -/
noncomputable def switchD {ar : ℕ} (φ : RelFormula ar) (k C₀ : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ 1 ≤ C₀ then
    (exists_treeRep_family φ stdOracles k C₀ h.1 h.2).choose_spec.choose
  else 1

/-- Canonical threshold `N` returned by `exists_treeRep_family` for `(φ, k, C₀)`. -/
noncomputable def switchN {ar : ℕ} (φ : RelFormula ar) (k C₀ : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ 1 ≤ C₀ then
    (exists_treeRep_family φ stdOracles k C₀ h.1 h.2).choose_spec.choose_spec.choose
  else 1

theorem switch_spec {ar : ℕ} (φ : RelFormula ar) (k C₀ : ℕ) (hk : 1 ≤ k) (hC₀ : 1 ≤ C₀) :
    1 ≤ switchC φ k C₀ ∧ 1 ≤ switchD φ k C₀ ∧
      ∀ n ≥ switchN φ k C₀, ∀ (ρ₀ : PMatch (2 ^ n - 1)),
        2 ^ (n / C₀) ≤ (2 ^ n - 1) - ρ₀.card →
        ∃ (ρ : PMatch (2 ^ n - 1))
          (F : (Fin ar → Fin (2 ^ (n ^ k))) → PMatch.PHPTree (2 ^ n - 1)),
          ρ.Extends ρ₀ ∧
          2 ^ (n / switchC φ k C₀) ≤ (2 ^ n - 1) - ρ.card ∧
          ∀ v : Fin ar → Fin (2 ^ (n ^ k)),
            TreeRep (n ^ switchD φ k C₀) φ (2 ^ n - 1) stdOracles ρ (fun i => (v i).1) (F v) := by
  have h : 1 ≤ k ∧ 1 ≤ C₀ := ⟨hk, hC₀⟩
  simp only [switchC, switchD, switchN, dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_treeRep_family φ stdOracles k C₀ hk hC₀).choose_spec.choose_spec.choose_spec

/-- Existence of a 1-edge extension matching pigeon `p` when `ρ.card < m`. -/
theorem exists_extPigeon {m : ℕ} (ρ : PMatch m) (hcard : ρ.card < m) (p : Fin (m + 1)) :
    ∃ (ρ' : PMatch m) (h : Fin m),
      ρ'.Extends ρ ∧ ρ'.card ≤ ρ.card + 1 ∧ ρ'.toFun p = some h := by
  cases hp : ρ.toFun p with
  | some h => exact ⟨ρ, h, .refl ρ, Nat.le_succ _, hp⟩
  | none =>
    have hpos : 0 < ρ.freeHoles.card := by
      rw [ρ.card_freeHoles]
      omega
    obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
    rw [PMatch.mem_freeHoles_iff] at hh
    refine ⟨ρ.insert p h hh, h, PMatch.Extends.insert ρ p h hp hh, ?_,
      by simp [PMatch.insert_toFun]⟩
    rw [PMatch.card_insert ρ p h hp hh]

/-! ## The countable first-order language `LMeta` -/

/-- Function symbols of the Skolemized meta-language `LMeta`. -/
inductive MetaFunc : ℕ → Type
  | zero : MetaFunc 0
  | one : MetaFunc 0
  | half : MetaFunc 1
  | len : MetaFunc 1
  | twoPow : MetaFunc 1
  | matchEmpty : MetaFunc 1
  | add : MetaFunc 2
  | mul : MetaFunc 2
  | smash : MetaFunc 2
  | pow : MetaFunc 2
  | div : MetaFunc 2
  | sub : MetaFunc 2
  | pair : MetaFunc 2
  | matchCard : MetaFunc 2
  | treeDepth : MetaFunc 2
  | extPigeonMatch : MetaFunc 3
  | extPigeonHole : MetaFunc 3
  | decideTreeMatch : MetaFunc 3
  | decideTreeVal : MetaFunc 3
  | famGet : MetaFunc 4
  | binSearchMatch : MetaFunc 5
  | binSearchWit : MetaFunc 5
  | memRPigeon {ar : ℕ} : BATerm ar → MetaFunc (ar + 5)
  | memRHole {ar : ℕ} : BATerm ar → MetaFunc (ar + 5)
  | memRAltHole {ar : ℕ} : BATerm ar → MetaFunc (ar + 7)
  | impLeft {ar : ℕ} : RelFormula ar → RelFormula ar → MetaFunc (ar + 4)
  | impRight {ar : ℕ} : RelFormula ar → RelFormula ar → MetaFunc (ar + 4)
  | bAllSub {ar : ℕ} : BATerm ar → RelFormula (ar + 1) → MetaFunc (ar + 5)
  | bAllWit {ar : ℕ} : BATerm ar → RelFormula (ar + 1) → MetaFunc (ar + 5)
  | switchMatch {ar : ℕ} : RelFormula ar → ℕ → ℕ → MetaFunc 2
  | switchTree {ar : ℕ} : RelFormula ar → ℕ → ℕ → MetaFunc (ar + 2)
  | switchFam {ar : ℕ} : RelFormula (ar + 1) → ℕ → ℕ → MetaFunc (ar + 3)

/-- Relation symbols of the Skolemized meta-language `LMeta`. -/
inductive MetaRel : ℕ → Type
  | le : MetaRel 2
  | oracle : ℕ → MetaRel 1
  | isMatch : MetaRel 2
  | isTree : MetaRel 2
  | matchExt : MetaRel 3
  | matchEdge : MetaRel 4
  | treeReaches : MetaRel 4
  | isFam : MetaRel 4
  | treeRep {ar : ℕ} : RelFormula ar → MetaRel (ar + 4)

/-- The countable Skolemized first-order language `LMeta`. -/
abbrev LMeta : Language.{0, 0} := ⟨MetaFunc, MetaRel⟩

private def encodeMetaFunc : (Σ n : ℕ, MetaFunc n) → ℕ
  | ⟨_, .zero⟩ => 0
  | ⟨_, .one⟩ => 1
  | ⟨_, .half⟩ => 2
  | ⟨_, .len⟩ => 3
  | ⟨_, .twoPow⟩ => 4
  | ⟨_, .matchEmpty⟩ => 5
  | ⟨_, .add⟩ => 6
  | ⟨_, .mul⟩ => 7
  | ⟨_, .smash⟩ => 8
  | ⟨_, .pow⟩ => 9
  | ⟨_, .div⟩ => 10
  | ⟨_, .sub⟩ => 11
  | ⟨_, .pair⟩ => 12
  | ⟨_, .matchCard⟩ => 13
  | ⟨_, .treeDepth⟩ => 14
  | ⟨_, .extPigeonMatch⟩ => 15
  | ⟨_, .extPigeonHole⟩ => 16
  | ⟨_, .decideTreeMatch⟩ => 17
  | ⟨_, .decideTreeVal⟩ => 18
  | ⟨_, .famGet⟩ => 19
  | ⟨_, .binSearchMatch⟩ => 20
  | ⟨_, .binSearchWit⟩ => 21
  | ⟨_, @MetaFunc.memRPigeon ar t⟩ => 32 * Nat.pair ar (encodeBATerm t) + 22
  | ⟨_, @MetaFunc.memRHole ar t⟩ => 32 * Nat.pair ar (encodeBATerm t) + 23
  | ⟨_, @MetaFunc.memRAltHole ar t⟩ => 32 * Nat.pair ar (encodeBATerm t) + 24
  | ⟨_, @MetaFunc.impLeft ar φ₁ φ₂⟩ =>
      32 * Nat.pair ar (Nat.pair (encodeRelFormula φ₁) (encodeRelFormula φ₂)) + 25
  | ⟨_, @MetaFunc.impRight ar φ₁ φ₂⟩ =>
      32 * Nat.pair ar (Nat.pair (encodeRelFormula φ₁) (encodeRelFormula φ₂)) + 26
  | ⟨_, @MetaFunc.bAllSub ar bnd ψ⟩ =>
      32 * Nat.pair ar (Nat.pair (encodeBATerm bnd) (encodeRelFormula ψ)) + 27
  | ⟨_, @MetaFunc.bAllWit ar bnd ψ⟩ =>
      32 * Nat.pair ar (Nat.pair (encodeBATerm bnd) (encodeRelFormula ψ)) + 28
  | ⟨_, @MetaFunc.switchMatch ar φ k C₀⟩ =>
      32 * Nat.pair ar (Nat.pair (encodeRelFormula φ) (Nat.pair k C₀)) + 29
  | ⟨_, @MetaFunc.switchTree ar φ k C₀⟩ =>
      32 * Nat.pair ar (Nat.pair (encodeRelFormula φ) (Nat.pair k C₀)) + 30
  | ⟨_, @MetaFunc.switchFam ar φ k C₀⟩ =>
      32 * Nat.pair ar (Nat.pair (encodeRelFormula φ) (Nat.pair k C₀)) + 31

private theorem mul_add_eq_pair {a b c d m r : ℕ} (hm : 0 < m)
    (h : m * Nat.pair a b + r = m * Nat.pair c d + r) : a = c ∧ b = d := by
  have hp : Nat.pair a b = Nat.pair c d := by nlinarith
  exact Nat.pair_eq_pair.mp hp

private theorem encodeMetaFunc_injective : Function.Injective encodeMetaFunc := by
  rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
  cases f₁ <;> cases f₂ <;> simp only [encodeMetaFunc] at h
  all_goals first
    | rfl
    | omega
    | (rcases mul_add_eq_pair (by omega : 0 < 32) h with ⟨rfl, h2⟩
       first
       | (have := encodeBATerm_injective h2; subst this; rfl)
       | (rcases Nat.pair_eq_pair.mp h2 with ⟨ha, hb⟩
          first
          | (have h1 := encodeRelFormula_injective ha
             have h2' := encodeRelFormula_injective hb
             subst h1; subst h2'; rfl)
          | (have h1 := encodeBATerm_injective ha
             have h2' := encodeRelFormula_injective hb
             subst h1; subst h2'; rfl)
          | (have h1 := encodeRelFormula_injective ha
             rcases Nat.pair_eq_pair.mp hb with ⟨rfl, rfl⟩
             subst h1; rfl)))

private def encodeMetaRel : (Σ n : ℕ, MetaRel n) → ℕ
  | ⟨_, .le⟩ => 0
  | ⟨_, .isMatch⟩ => 1
  | ⟨_, .isTree⟩ => 2
  | ⟨_, .matchExt⟩ => 3
  | ⟨_, .matchEdge⟩ => 4
  | ⟨_, .treeReaches⟩ => 5
  | ⟨_, .isFam⟩ => 6
  | ⟨_, .oracle idx⟩ => 16 * idx + 7
  | ⟨_, @MetaRel.treeRep ar φ⟩ => 16 * Nat.pair ar (encodeRelFormula φ) + 8

private theorem encodeMetaRel_injective : Function.Injective encodeMetaRel := by
  rintro ⟨n₁, r₁⟩ ⟨n₂, r₂⟩ h
  cases r₁ with
  | oracle a =>
    cases r₂ with
    | oracle b => simp only [encodeMetaRel] at h; have hab : a = b := (by omega); subst hab; rfl
    | _ => simp only [encodeMetaRel] at h; omega
  | treeRep φ₁ =>
    cases r₂ with
    | treeRep φ₂ =>
      simp only [encodeMetaRel] at h
      rcases mul_add_eq_pair (by omega : 0 < 16) h with ⟨rfl, h2⟩
      have := encodeRelFormula_injective h2
      subst this; rfl
    | _ => simp only [encodeMetaRel] at h; omega
  | _ =>
    cases r₂ <;> simp only [encodeMetaRel] at h <;> first | rfl | omega

theorem card_L_meta_le_aleph0 : LMeta.card ≤ ℵ₀ := by
  have : Countable (Σ n, LMeta.Functions n) := encodeMetaFunc_injective.countable
  have : Countable (Σ n, LMeta.Relations n) := encodeMetaRel_injective.countable
  have : Countable LMeta.Symbols := inferInstance
  exact Cardinal.mk_le_aleph0

/-! ## Standard `LMeta`-structure on `ℕ` -/

/-- Interpretation of `LMeta` function symbols on `ℕ`. -/
@[expose] noncomputable def natFunMap : ∀ {n : ℕ}, MetaFunc n → (Fin n → ℕ) → ℕ
  | _, .zero, _ => 0
  | _, .one, _ => 1
  | _, .half, v => v 0 / 2
  | _, .len, v => (v 0).size
  | _, .twoPow, v => 2 ^ v 0
  | _, .matchEmpty, v => encMatch ⟨v 0, PMatch.empty⟩
  | _, .add, v => v 0 + v 1
  | _, .mul, v => v 0 * v 1
  | _, .smash, v => 2 ^ ((v 0).size * (v 1).size)
  | _, .pow, v => v 0 ^ v 1
  | _, .div, v => v 0 / v 1
  | _, .sub, v => v 0 - v 1
  | _, .pair, v => cantorPair (v 0) (v 1)
  | _, .matchCard, v => (decMatch (v 0) (v 1)).card
  | _, .treeDepth, v => (decTree (v 0) (v 1)).depth
  | _, .extPigeonMatch, v =>
      let m := v 0; let r := v 1; let p := v 2
      @dite _ (isMatchCode m r ∧ (decMatch m r).card < m ∧ p < m + 1)
        (Classical.propDecidable _)
        (fun h => encMatch ⟨m, (exists_extPigeon (decMatch m r) h.2.1 ⟨p, h.2.2⟩).choose⟩)
        (fun _ => 0)
  | _, .extPigeonHole, v =>
      let m := v 0; let r := v 1; let p := v 2
      @dite _ (isMatchCode m r ∧ (decMatch m r).card < m ∧ p < m + 1)
        (Classical.propDecidable _)
        (fun h => (exists_extPigeon (decMatch m r) h.2.1 ⟨p, h.2.2⟩).choose_spec.choose.1)
        (fun _ => 0)
  | _, .decideTreeMatch, v =>
      let m := v 0; let t := v 1; let r := v 2
      @dite _ (isTreeCode m t ∧ isMatchCode m r ∧
          (decTree m t).depth ≤ m - (decMatch m r).card)
        (Classical.propDecidable _)
        (fun h => encMatch ⟨m, (PMatch.PHPTree.exists_reachesLeaf_ext (decTree m t)
          (decMatch m r) h.2.2).choose⟩)
        (fun _ => 0)
  | _, .decideTreeVal, v =>
      let m := v 0; let t := v 1; let r := v 2
      @dite _ (isTreeCode m t ∧ isMatchCode m r ∧
          (decTree m t).depth ≤ m - (decMatch m r).card)
        (Classical.propDecidable _)
        (fun h => if (PMatch.PHPTree.exists_reachesLeaf_ext (decTree m t) (decMatch m r)
          h.2.2).choose_spec.choose then 1 else 0)
        (fun _ => 0)
  | _, .famGet, v => famGetNat (v 0) (v 1) (v 2) (v 3)
  | _, .binSearchMatch, v =>
      let m := v 0; let z := v 1; let d := v 2; let f := v 3; let r := v 4
      @dite _ ((∃ F : Fin (z + 1) → PMatch.PHPTree m, encFam ⟨m, z, F⟩ = f ∧
            ∀ i, (F i).depth ≤ d) ∧
          isMatchCode m r ∧ (z.size + 2) * d ≤ m - (decMatch m r).card)
        (Classical.propDecidable _)
        (fun h => encMatch ⟨m, (binary_search_forcing z d h.1.choose h.1.choose_spec.2
          (decMatch m r) h.2.2).choose⟩)
        (fun _ => 0)
  | _, .binSearchWit, v =>
      let m := v 0; let z := v 1; let d := v 2; let f := v 3; let r := v 4
      @dite _ ((∃ F : Fin (z + 1) → PMatch.PHPTree m, encFam ⟨m, z, F⟩ = f ∧
            ∀ i, (F i).depth ≤ d) ∧
          isMatchCode m r ∧ (z.size + 2) * d ≤ m - (decMatch m r).card)
        (Classical.propDecidable _)
        (fun h =>
          @dite _ (∃ (y : ℕ) (hy' : y < z),
              (h.1.choose ⟨y, Nat.lt_succ_of_lt hy'⟩).ReachesLeaf
                (binary_search_forcing z d h.1.choose h.1.choose_spec.2
                  (decMatch m r) h.2.2).choose true ∧
              (h.1.choose ⟨y + 1, Nat.succ_lt_succ hy'⟩).ReachesLeaf
                (binary_search_forcing z d h.1.choose h.1.choose_spec.2
                  (decMatch m r) h.2.2).choose false)
            (Classical.propDecidable _)
            (fun hy => hy.choose)
            (fun _ => 0))
        (fun _ => 0)
  | _, @MetaFunc.memRPigeon ar t, v =>
      let m := v 0; let d := v 1; let r := v 2; let T := v 3; let τ := v 4
      let w : Fin ar → ℕ := fun i => v ⟨i.1 + 5, by omega⟩
      @dite _ (isMatchCode m r ∧ isTreeCode m T ∧ isMatchCode m τ ∧
          TreeRep d (RelFormula.memR t) m stdOracles (decMatch m r) w (decTree m T) ∧
          (decMatch m τ).Extends (decMatch m r) ∧
          (decTree m T).ReachesLeaf (decMatch m τ) true)
        (Classical.propDecidable _)
        (fun h => ((h.2.2.2.1.2 (decMatch m τ) h.2.2.2.2.1).1 h.2.2.2.2.2).choose.1)
        (fun _ => 0)
  | _, @MetaFunc.memRHole ar t, v =>
      let m := v 0; let d := v 1; let r := v 2; let T := v 3; let τ := v 4
      let w : Fin ar → ℕ := fun i => v ⟨i.1 + 5, by omega⟩
      @dite _ (isMatchCode m r ∧ isTreeCode m T ∧ isMatchCode m τ ∧
          TreeRep d (RelFormula.memR t) m stdOracles (decMatch m r) w (decTree m T) ∧
          (decMatch m τ).Extends (decMatch m r) ∧
          (decTree m T).ReachesLeaf (decMatch m τ) true)
        (Classical.propDecidable _)
        (fun h => ((h.2.2.2.1.2 (decMatch m τ) h.2.2.2.2.1).1 h.2.2.2.2.2).choose_spec.choose.1)
        (fun _ => 0)
  | _, @MetaFunc.memRAltHole ar t, v =>
      let m := v 0; let d := v 1; let r := v 2; let T := v 3; let τ := v 4
      let p := v 5; let h0 := v 6
      let w : Fin ar → ℕ := fun i => v ⟨i.1 + 7, by omega⟩
      @dite _ (isMatchCode m r ∧ isTreeCode m T ∧ isMatchCode m τ ∧
          TreeRep d (RelFormula.memR t) m stdOracles (decMatch m r) w (decTree m T) ∧
          (decMatch m τ).Extends (decMatch m r) ∧
          (decTree m T).ReachesLeaf (decMatch m τ) false ∧
          ∃ (hp : p < m + 1) (hh : h0 < m), t.eval StdModel w = cantorPair p h0)
        (Classical.propDecidable _)
        (fun h =>
          let hp := h.2.2.2.2.2.2.choose
          let hh := h.2.2.2.2.2.2.choose_spec.choose
          let heq := h.2.2.2.2.2.2.choose_spec.choose_spec
          ((h.2.2.2.1.2 (decMatch m τ) h.2.2.2.2.1).2 h.2.2.2.2.2.1
            ⟨p, hp⟩ ⟨h0, hh⟩ heq).choose.1)
        (fun _ => 0)
  | _, @MetaFunc.impLeft ar φ₁ φ₂, v =>
      let m := v 0; let d := v 1; let r := v 2; let T := v 3
      let w : Fin ar → ℕ := fun i => v ⟨i.1 + 4, by omega⟩
      @dite _ (isMatchCode m r ∧ isTreeCode m T ∧
          TreeRep d (RelFormula.imp φ₁ φ₂) m stdOracles (decMatch m r) w (decTree m T))
        (Classical.propDecidable _)
        (fun h => encTree ⟨m, h.2.2.2.choose⟩)
        (fun _ => 0)
  | _, @MetaFunc.impRight ar φ₁ φ₂, v =>
      let m := v 0; let d := v 1; let r := v 2; let T := v 3
      let w : Fin ar → ℕ := fun i => v ⟨i.1 + 4, by omega⟩
      @dite _ (isMatchCode m r ∧ isTreeCode m T ∧
          TreeRep d (RelFormula.imp φ₁ φ₂) m stdOracles (decMatch m r) w (decTree m T))
        (Classical.propDecidable _)
        (fun h => encTree ⟨m, h.2.2.2.choose_spec.choose⟩)
        (fun _ => 0)
  | _, @MetaFunc.bAllSub ar bnd ψ, v =>
      let m := v 0; let d := v 1; let r := v 2; let T := v 3; let x := v 4
      let w : Fin ar → ℕ := fun i => v ⟨i.1 + 5, by omega⟩
      @dite _ (isMatchCode m r ∧ isTreeCode m T ∧
          TreeRep d (RelFormula.bAllNum bnd ψ) m stdOracles (decMatch m r) w (decTree m T) ∧
          x < bnd.eval StdModel w)
        (Classical.propDecidable _)
        (fun h => encTree ⟨m, h.2.2.1.2.choose ⟨x, h.2.2.2⟩⟩)
        (fun _ => 0)
  | _, @MetaFunc.bAllWit ar bnd ψ, v =>
      let m := v 0; let d := v 1; let r := v 2; let T := v 3; let τ := v 4
      let w : Fin ar → ℕ := fun i => v ⟨i.1 + 5, by omega⟩
      @dite _ (isMatchCode m r ∧ isTreeCode m T ∧ isMatchCode m τ ∧
          TreeRep d (RelFormula.bAllNum bnd ψ) m stdOracles (decMatch m r) w (decTree m T) ∧
          (decMatch m τ).Extends (decMatch m r) ∧
          (decTree m T).ReachesLeaf (decMatch m τ) false)
        (Classical.propDecidable _)
        (fun h =>
          (h.2.2.2.1.2.choose_spec.2.2 (decMatch m τ) h.2.2.2.2.1 h.2.2.2.2.2).choose.1)
        (fun _ => 0)
  | _, @MetaFunc.switchMatch ar φ k C₀, v =>
      let n := v 0; let r₀ := v 1; let m := 2 ^ n - 1
      @dite _ (1 ≤ k ∧ 1 ≤ C₀ ∧ switchN φ k C₀ ≤ n ∧ isMatchCode m r₀ ∧
          2 ^ (n / C₀) ≤ m - (decMatch m r₀).card)
        (Classical.propDecidable _)
        (fun h => encMatch ⟨m, ((switch_spec φ k C₀ h.1 h.2.1).2.2 n h.2.2.1 (decMatch m r₀)
          h.2.2.2.2).choose⟩)
        (fun _ => 0)
  | _, @MetaFunc.switchTree ar φ k C₀, v =>
      let n := v 0; let r₀ := v 1; let m := 2 ^ n - 1
      let w : Fin ar → ℕ := fun i => v ⟨i.1 + 2, by omega⟩
      @dite _ (1 ≤ k ∧ 1 ≤ C₀ ∧ switchN φ k C₀ ≤ n ∧ isMatchCode m r₀ ∧
          2 ^ (n / C₀) ≤ m - (decMatch m r₀).card ∧ ∀ i, w i < 2 ^ (n ^ k))
        (Classical.propDecidable _)
        (fun h =>
          let F := ((switch_spec φ k C₀ h.1 h.2.1).2.2 n h.2.2.1 (decMatch m r₀)
            h.2.2.2.2.1).choose_spec.choose
          encTree ⟨m, F (fun i => ⟨w i, h.2.2.2.2.2 i⟩)⟩)
        (fun _ => 0)
  | _, @MetaFunc.switchFam ar φ k C₀, v =>
      let n := v 0; let r₀ := v 1; let z := v 2; let m := 2 ^ n - 1
      let w : Fin ar → ℕ := fun i => v ⟨i.1 + 3, by omega⟩
      @dite _ (1 ≤ k ∧ 1 ≤ C₀ ∧ switchN φ k C₀ ≤ n ∧ isMatchCode m r₀ ∧
          2 ^ (n / C₀) ≤ m - (decMatch m r₀).card ∧ z < 2 ^ (n ^ k) ∧
          ∀ i, w i < 2 ^ (n ^ k))
        (Classical.propDecidable _)
        (fun h =>
          let F := ((switch_spec φ k C₀ h.1 h.2.1).2.2 n h.2.2.1 (decMatch m r₀)
            h.2.2.2.2.1).choose_spec.choose
          encFam ⟨m, z, fun j =>
            F (Fin.cons ⟨j.1, by omega⟩ (fun i => ⟨w i, h.2.2.2.2.2.2 i⟩))⟩)
        (fun _ => 0)

/-- Interpretation of `LMeta` relation symbols on `ℕ`. -/
@[expose] def natRelMap : ∀ {n : ℕ}, MetaRel n → (Fin n → ℕ) → Prop
  | _, .le, v => v 0 ≤ v 1
  | _, .oracle idx, v => stdOracles idx (v 0)
  | _, .isMatch, v => isMatchCode (v 0) (v 1)
  | _, .isTree, v => isTreeCode (v 0) (v 1)
  | _, .matchExt, v =>
      isMatchCode (v 0) (v 1) ∧ isMatchCode (v 0) (v 2) ∧
        (decMatch (v 0) (v 1)).Extends (decMatch (v 0) (v 2))
  | _, .matchEdge, v =>
      isMatchCode (v 0) (v 1) ∧
        ∃ (hp : v 2 < v 0 + 1) (hh : v 3 < v 0),
          (decMatch (v 0) (v 1)).toFun ⟨v 2, hp⟩ = some ⟨v 3, hh⟩
  | _, .treeReaches, v =>
      isTreeCode (v 0) (v 1) ∧ isMatchCode (v 0) (v 2) ∧
        (v 3 = 0 ∨ v 3 = 1) ∧
        (decTree (v 0) (v 1)).ReachesLeaf (decMatch (v 0) (v 2)) (decide (v 3 = 1))
  | _, .isFam, v =>
      ∃ F : Fin (v 1 + 1) → PMatch.PHPTree (v 0),
        encFam ⟨v 0, v 1, F⟩ = v 3 ∧ ∀ i, (F i).depth ≤ v 2
  | _, @MetaRel.treeRep ar φ, v =>
      let m := v 0; let d := v 1; let r := v 2; let T := v 3
      let w : Fin ar → ℕ := fun i => v ⟨i.1 + 4, by omega⟩
      isMatchCode m r ∧ isTreeCode m T ∧
        TreeRep d φ m stdOracles (decMatch m r) w (decTree m T)

/-- Equation lemma for `natFunMap MetaFunc.extPigeonMatch`. -/
theorem natFunMap_extPigeonMatch {v : Fin 3 → ℕ}
    (h : isMatchCode (v 0) (v 1) ∧ (decMatch (v 0) (v 1)).card < v 0 ∧ v 2 < v 0 + 1) :
    natFunMap MetaFunc.extPigeonMatch v =
      encMatch ⟨v 0, (exists_extPigeon (decMatch (v 0) (v 1)) h.2.1 ⟨v 2, h.2.2⟩).choose⟩ := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap MetaFunc.extPigeonHole`. -/
theorem natFunMap_extPigeonHole {v : Fin 3 → ℕ}
    (h : isMatchCode (v 0) (v 1) ∧ (decMatch (v 0) (v 1)).card < v 0 ∧ v 2 < v 0 + 1) :
    natFunMap MetaFunc.extPigeonHole v =
      (exists_extPigeon (decMatch (v 0) (v 1)) h.2.1 ⟨v 2, h.2.2⟩).choose_spec.choose.1 := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap MetaFunc.decideTreeMatch`. -/
theorem natFunMap_decideTreeMatch {v : Fin 3 → ℕ}
    (h : isTreeCode (v 0) (v 1) ∧ isMatchCode (v 0) (v 2) ∧
      (decTree (v 0) (v 1)).depth ≤ v 0 - (decMatch (v 0) (v 2)).card) :
    natFunMap MetaFunc.decideTreeMatch v =
      encMatch ⟨v 0, (PMatch.PHPTree.exists_reachesLeaf_ext (decTree (v 0) (v 1))
        (decMatch (v 0) (v 2)) h.2.2).choose⟩ := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap MetaFunc.decideTreeVal`. -/
theorem natFunMap_decideTreeVal {v : Fin 3 → ℕ}
    (h : isTreeCode (v 0) (v 1) ∧ isMatchCode (v 0) (v 2) ∧
      (decTree (v 0) (v 1)).depth ≤ v 0 - (decMatch (v 0) (v 2)).card) :
    natFunMap MetaFunc.decideTreeVal v =
      if (PMatch.PHPTree.exists_reachesLeaf_ext (decTree (v 0) (v 1))
        (decMatch (v 0) (v 2)) h.2.2).choose_spec.choose then 1 else 0 := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap MetaFunc.binSearchMatch`. -/
theorem natFunMap_binSearchMatch {v : Fin 5 → ℕ}
    (h : (∃ F : Fin (v 1 + 1) → PMatch.PHPTree (v 0), encFam ⟨v 0, v 1, F⟩ = v 3 ∧
          ∀ i, (F i).depth ≤ v 2) ∧
        isMatchCode (v 0) (v 4) ∧
        ((v 1).size + 2) * v 2 ≤ v 0 - (decMatch (v 0) (v 4)).card) :
    natFunMap MetaFunc.binSearchMatch v =
      encMatch ⟨v 0, (binary_search_forcing (v 1) (v 2) h.1.choose h.1.choose_spec.2
        (decMatch (v 0) (v 4)) h.2.2).choose⟩ := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap MetaFunc.binSearchWit`. -/
theorem natFunMap_binSearchWit {v : Fin 5 → ℕ}
    (h : (∃ F : Fin (v 1 + 1) → PMatch.PHPTree (v 0), encFam ⟨v 0, v 1, F⟩ = v 3 ∧
          ∀ i, (F i).depth ≤ v 2) ∧
        isMatchCode (v 0) (v 4) ∧
        ((v 1).size + 2) * v 2 ≤ v 0 - (decMatch (v 0) (v 4)).card)
    (hy : ∃ (y : ℕ) (hy' : y < v 1),
      (h.1.choose ⟨y, Nat.lt_succ_of_lt hy'⟩).ReachesLeaf
        (binary_search_forcing (v 1) (v 2) h.1.choose h.1.choose_spec.2
          (decMatch (v 0) (v 4)) h.2.2).choose true ∧
      (h.1.choose ⟨y + 1, Nat.succ_lt_succ hy'⟩).ReachesLeaf
        (binary_search_forcing (v 1) (v 2) h.1.choose h.1.choose_spec.2
          (decMatch (v 0) (v 4)) h.2.2).choose false) :
    natFunMap MetaFunc.binSearchWit v = hy.choose := by
  simp only [natFunMap, dite_eq_left h, dite_eq_left hy]

/-- Equation lemma for `natFunMap (MetaFunc.memRPigeon t)`. -/
theorem natFunMap_memRPigeon {ar : ℕ} (t : BATerm ar) {v : Fin (ar + 5) → ℕ}
    (h : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧ isMatchCode (v 0) (v 4) ∧
      TreeRep (v 1) (RelFormula.memR t) (v 0) stdOracles (decMatch (v 0) (v 2))
        (fun i => v ⟨i.1 + 5, by omega⟩) (decTree (v 0) (v 3)) ∧
      (decMatch (v 0) (v 4)).Extends (decMatch (v 0) (v 2)) ∧
      (decTree (v 0) (v 3)).ReachesLeaf (decMatch (v 0) (v 4)) true) :
    natFunMap (MetaFunc.memRPigeon t) v =
      ((h.2.2.2.1.2 (decMatch (v 0) (v 4)) h.2.2.2.2.1).1 h.2.2.2.2.2).choose.1 := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap (MetaFunc.memRHole t)`. -/
theorem natFunMap_memRHole {ar : ℕ} (t : BATerm ar) {v : Fin (ar + 5) → ℕ}
    (h : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧ isMatchCode (v 0) (v 4) ∧
      TreeRep (v 1) (RelFormula.memR t) (v 0) stdOracles (decMatch (v 0) (v 2))
        (fun i => v ⟨i.1 + 5, by omega⟩) (decTree (v 0) (v 3)) ∧
      (decMatch (v 0) (v 4)).Extends (decMatch (v 0) (v 2)) ∧
      (decTree (v 0) (v 3)).ReachesLeaf (decMatch (v 0) (v 4)) true) :
    natFunMap (MetaFunc.memRHole t) v =
      ((h.2.2.2.1.2 (decMatch (v 0) (v 4)) h.2.2.2.2.1).1
        h.2.2.2.2.2).choose_spec.choose.1 := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap (MetaFunc.memRAltHole t)`. -/
theorem natFunMap_memRAltHole {ar : ℕ} (t : BATerm ar) {v : Fin (ar + 7) → ℕ}
    (h : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧ isMatchCode (v 0) (v 4) ∧
      TreeRep (v 1) (RelFormula.memR t) (v 0) stdOracles (decMatch (v 0) (v 2))
        (fun i => v ⟨i.1 + 7, by omega⟩) (decTree (v 0) (v 3)) ∧
      (decMatch (v 0) (v 4)).Extends (decMatch (v 0) (v 2)) ∧
      (decTree (v 0) (v 3)).ReachesLeaf (decMatch (v 0) (v 4)) false ∧
      ∃ (_hp : v 5 < v 0 + 1) (_hh : v 6 < v 0),
        t.eval StdModel (fun i => v ⟨i.1 + 7, by omega⟩) = cantorPair (v 5) (v 6)) :
    natFunMap (MetaFunc.memRAltHole t) v =
      ((h.2.2.2.1.2 (decMatch (v 0) (v 4)) h.2.2.2.2.1).2 h.2.2.2.2.2.1
        ⟨v 5, h.2.2.2.2.2.2.choose⟩ ⟨v 6, h.2.2.2.2.2.2.choose_spec.choose⟩
        h.2.2.2.2.2.2.choose_spec.choose_spec).choose.1 := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap (MetaFunc.impLeft φ₁ φ₂)`. -/
theorem natFunMap_impLeft {ar : ℕ} (φ₁ φ₂ : RelFormula ar) {v : Fin (ar + 4) → ℕ}
    (h : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧
      TreeRep (v 1) (RelFormula.imp φ₁ φ₂) (v 0) stdOracles (decMatch (v 0) (v 2))
        (fun i => v ⟨i.1 + 4, by omega⟩) (decTree (v 0) (v 3))) :
    natFunMap (MetaFunc.impLeft φ₁ φ₂) v = encTree ⟨v 0, h.2.2.2.choose⟩ := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap (MetaFunc.impRight φ₁ φ₂)`. -/
theorem natFunMap_impRight {ar : ℕ} (φ₁ φ₂ : RelFormula ar) {v : Fin (ar + 4) → ℕ}
    (h : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧
      TreeRep (v 1) (RelFormula.imp φ₁ φ₂) (v 0) stdOracles (decMatch (v 0) (v 2))
        (fun i => v ⟨i.1 + 4, by omega⟩) (decTree (v 0) (v 3))) :
    natFunMap (MetaFunc.impRight φ₁ φ₂) v = encTree ⟨v 0, h.2.2.2.choose_spec.choose⟩ := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap (MetaFunc.bAllSub bnd ψ)`. -/
theorem natFunMap_bAllSub {ar : ℕ} (bnd : BATerm ar) (ψ : RelFormula (ar + 1))
    {v : Fin (ar + 5) → ℕ}
    (h : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧
      TreeRep (v 1) (RelFormula.bAllNum bnd ψ) (v 0) stdOracles (decMatch (v 0) (v 2))
        (fun i => v ⟨i.1 + 5, by omega⟩) (decTree (v 0) (v 3)) ∧
      v 4 < bnd.eval StdModel (fun i => v ⟨i.1 + 5, by omega⟩)) :
    natFunMap (MetaFunc.bAllSub bnd ψ) v =
      encTree ⟨v 0, h.2.2.1.2.choose ⟨v 4, h.2.2.2⟩⟩ := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap (MetaFunc.bAllWit bnd ψ)`. -/
theorem natFunMap_bAllWit {ar : ℕ} (bnd : BATerm ar) (ψ : RelFormula (ar + 1))
    {v : Fin (ar + 5) → ℕ}
    (h : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧ isMatchCode (v 0) (v 4) ∧
      TreeRep (v 1) (RelFormula.bAllNum bnd ψ) (v 0) stdOracles (decMatch (v 0) (v 2))
        (fun i => v ⟨i.1 + 5, by omega⟩) (decTree (v 0) (v 3)) ∧
      (decMatch (v 0) (v 4)).Extends (decMatch (v 0) (v 2)) ∧
      (decTree (v 0) (v 3)).ReachesLeaf (decMatch (v 0) (v 4)) false) :
    natFunMap (MetaFunc.bAllWit bnd ψ) v =
      (h.2.2.2.1.2.choose_spec.2.2 (decMatch (v 0) (v 4)) h.2.2.2.2.1
        h.2.2.2.2.2).choose.1 := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap (MetaFunc.switchMatch φ k C₀)`. -/
theorem natFunMap_switchMatch {ar : ℕ} (φ : RelFormula ar) (k C₀ : ℕ) {v : Fin 2 → ℕ}
    (h : 1 ≤ k ∧ 1 ≤ C₀ ∧ switchN φ k C₀ ≤ v 0 ∧ isMatchCode (2 ^ v 0 - 1) (v 1) ∧
      2 ^ (v 0 / C₀) ≤ (2 ^ v 0 - 1) - (decMatch (2 ^ v 0 - 1) (v 1)).card) :
    natFunMap (MetaFunc.switchMatch φ k C₀) v =
      encMatch ⟨2 ^ v 0 - 1, ((switch_spec φ k C₀ h.1 h.2.1).2.2 (v 0) h.2.2.1
        (decMatch (2 ^ v 0 - 1) (v 1)) h.2.2.2.2).choose⟩ := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap (MetaFunc.switchTree φ k C₀)`. -/
theorem natFunMap_switchTree {ar : ℕ} (φ : RelFormula ar) (k C₀ : ℕ)
    {v : Fin (ar + 2) → ℕ}
    (h : 1 ≤ k ∧ 1 ≤ C₀ ∧ switchN φ k C₀ ≤ v 0 ∧ isMatchCode (2 ^ v 0 - 1) (v 1) ∧
      2 ^ (v 0 / C₀) ≤ (2 ^ v 0 - 1) - (decMatch (2 ^ v 0 - 1) (v 1)).card ∧
      ∀ i : Fin ar, v ⟨i.1 + 2, by omega⟩ < 2 ^ (v 0 ^ k)) :
    natFunMap (MetaFunc.switchTree φ k C₀) v =
      encTree ⟨2 ^ v 0 - 1,
        ((switch_spec φ k C₀ h.1 h.2.1).2.2 (v 0) h.2.2.1
          (decMatch (2 ^ v 0 - 1) (v 1)) h.2.2.2.2.1).choose_spec.choose
          (fun i => ⟨v ⟨i.1 + 2, by omega⟩, h.2.2.2.2.2 i⟩)⟩ := by
  simp only [natFunMap, dite_eq_left h]

/-- Equation lemma for `natFunMap (MetaFunc.switchFam φ k C₀)`. -/
theorem natFunMap_switchFam {ar : ℕ} (φ : RelFormula (ar + 1)) (k C₀ : ℕ)
    {v : Fin (ar + 3) → ℕ}
    (h : 1 ≤ k ∧ 1 ≤ C₀ ∧ switchN φ k C₀ ≤ v 0 ∧ isMatchCode (2 ^ v 0 - 1) (v 1) ∧
      2 ^ (v 0 / C₀) ≤ (2 ^ v 0 - 1) - (decMatch (2 ^ v 0 - 1) (v 1)).card ∧
      v 2 < 2 ^ (v 0 ^ k) ∧ ∀ i : Fin ar, v ⟨i.1 + 3, by omega⟩ < 2 ^ (v 0 ^ k)) :
    natFunMap (MetaFunc.switchFam φ k C₀) v =
      encFam ⟨2 ^ v 0 - 1, v 2, fun j =>
        ((switch_spec φ k C₀ h.1 h.2.1).2.2 (v 0) h.2.2.1
          (decMatch (2 ^ v 0 - 1) (v 1)) h.2.2.2.2.1).choose_spec.choose
          (Fin.cons ⟨j.1, by omega⟩
            (fun i => ⟨v ⟨i.1 + 3, by omega⟩, h.2.2.2.2.2.2 i⟩))⟩ := by
  simp only [natFunMap, dite_eq_left h]

/-- Characterization of `natRelMap MetaRel.isFam`. -/
theorem natRelMap_isFam (v : Fin 4 → ℕ) :
    natRelMap MetaRel.isFam v ↔
      ∃ F : Fin (v 1 + 1) → PMatch.PHPTree (v 0),
        encFam ⟨v 0, v 1, F⟩ = v 3 ∧ ∀ i, (F i).depth ≤ v 2 :=
  Iff.rfl

/-- Standard `LMeta`-structure on `ℕ`. -/
noncomputable instance instMetaStructNat : LMeta.Structure ℕ where
  funMap := natFunMap
  RelMap := natRelMap

/-! ## Numeral terms in `LMeta` and existence of countable nonstandard `MStar` -/

/-- Closed `LMeta`-term denoting the standard natural number `k`. -/
@[expose] def metaNatTerm {α : Type*} : ℕ → LMeta.Term α
  | 0 => Term.func MetaFunc.zero Fin.elim0
  | 1 => Term.func MetaFunc.one Fin.elim0
  | k + 1 => Term.func MetaFunc.add ![metaNatTerm k, Term.func MetaFunc.one Fin.elim0]

theorem realize_metaNatTerm_eq {α β : Type*} {M : Type*} [LMeta.Structure M]
    (v : α → M) (w : β → M) (k : ℕ) :
    (metaNatTerm k).realize v = (metaNatTerm k).realize w := by
  induction k with
  | zero =>
    simp only [metaNatTerm, Term.realize]
    congr 1; exact Subsingleton.elim _ _
  | succ k ih =>
    cases k with
    | zero =>
      change (Term.func (L := LMeta) MetaFunc.one Fin.elim0).realize v =
        (Term.func (L := LMeta) MetaFunc.one Fin.elim0).realize w
      simp only [Term.realize]
      congr 1; exact Subsingleton.elim _ _
    | succ k' =>
      simp only [metaNatTerm, Term.realize]
      congr 1
      ext i
      fin_cases i
      · exact ih
      · change (Term.func (L := LMeta) MetaFunc.one Fin.elim0).realize v =
          (Term.func (L := LMeta) MetaFunc.one Fin.elim0).realize w
        simp only [Term.realize]
        congr 1; exact Subsingleton.elim _ _

theorem realize_metaNatTerm_nat {α : Type*} (v : α → ℕ) (k : ℕ) :
    (metaNatTerm k).realize v = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      change (metaNatTerm (k' + 1)).realize v + 1 = k' + 2
      rw [ih]

/-- Closed `LMeta[[Unit]]`-sentence asserting `k < c_ns`. -/
private def nsLowerBoundSentence (k : ℕ) : LMeta[[Unit]].Sentence :=
  let tK : LMeta[[Unit]].Term (Empty ⊕ Fin 0) :=
    (LMeta.lhomWithConstants Unit).onTerm (metaNatTerm k)
  let tC : LMeta[[Unit]].Term (Empty ⊕ Fin 0) :=
    Constants.term (LMeta.con ())
  (BoundedFormula.rel (L := LMeta[[Unit]])
    ((LMeta.lhomWithConstants Unit).onRelation (MetaRel.le : LMeta.Relations 2)) ![tK, tC]) ⊓
    ∼(tK =' tC)

/-- The `LMeta[[Unit]]`-theory extending `Th(ℕ_meta)` with `{ k < c_ns | k ∈ ℕ }`. -/
private noncomputable def nonstandardTheory : LMeta[[Unit]].Theory :=
  (LMeta.lhomWithConstants Unit).onTheory (LMeta.completeTheory ℕ) ∪
    Set.range nsLowerBoundSentence

@[instance_reducible] private noncomputable def natWithConst (N : ℕ) :
    LMeta[[Unit]].Structure ℕ :=
  @Language.sumStructure LMeta (constantsOn Unit) ℕ _ (constantsOn.structure (fun _ => N))

private theorem realize_nsLowerBoundSentence_nat (N k : ℕ) :
    @Sentence.Realize LMeta[[Unit]] ℕ (natWithConst N) (nsLowerBoundSentence k) ↔ k < N := by
  let : (constantsOn Unit).Structure ℕ := constantsOn.structure (fun _ => N)
  let : LMeta[[Unit]].Structure ℕ := natWithConst N
  have : (LMeta.lhomWithConstants Unit).IsExpansionOn ℕ :=
    LHom.sumInl_isExpansionOn ℕ
  change (nsLowerBoundSentence k).Realize ℕ ↔ k < N
  simp only [nsLowerBoundSentence, Sentence.Realize, Language.Formula.Realize,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    BoundedFormula.Realize, LHom.realize_onTerm, realize_metaNatTerm_nat]
  rw [(LMeta.lhomWithConstants Unit).map_onRelation]
  have hK : ∀ v : Empty ⊕ Fin 0 → ℕ,
      ((LMeta.lhomWithConstants Unit).onTerm
        (metaNatTerm (α := Empty ⊕ Fin 0) k)).realize v = k :=
    fun v => by rw [LHom.realize_onTerm, realize_metaNatTerm_nat]
  have hC : ∀ v : Empty ⊕ Fin 0 → ℕ,
      @Term.realize LMeta[[Unit]] ℕ (natWithConst N) _ v
        (Constants.term (LMeta.con ())) = N := fun _ => rfl
  have hRel : ∀ f : Fin 2 → ℕ,
      Structure.RelMap (L := LMeta) (M := ℕ) MetaRel.le f ↔ f 0 ≤ f 1 := fun _ => Iff.rfl
  rw [hRel]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hK, hC]
  exact lt_iff_le_and_ne.symm

private theorem nsLowerBoundSentence_injective : Function.Injective nsLowerBoundSentence := by
  intro k₁ k₂ h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := (realize_nsLowerBoundSentence_nat k₂ k₁).mpr hlt
    rw [h] at h1
    have h2 := (realize_nsLowerBoundSentence_nat k₂ k₂).mp h1
    omega
  · have h1 := (realize_nsLowerBoundSentence_nat k₁ k₂).mpr hgt
    rw [← h] at h1
    have h2 := (realize_nsLowerBoundSentence_nat k₁ k₁).mp h1
    omega

private theorem nonstandardTheory_isSatisfiable : nonstandardTheory.IsSatisfiable := by
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro S hS
  classical
  let ks : Finset ℕ := S.image fun σ =>
    if h : ∃ k : ℕ, nsLowerBoundSentence k = σ then h.choose else 0
  let N : ℕ := ks.sup id + 1
  let : (constantsOn Unit).Structure ℕ := constantsOn.structure (fun _ => N)
  let : LMeta[[Unit]].Structure ℕ := natWithConst N
  have : (LMeta.lhomWithConstants Unit).IsExpansionOn ℕ :=
    LHom.sumInl_isExpansionOn ℕ
  have : ℕ ⊨ (S : LMeta[[Unit]].Theory) := by
    rw [Theory.model_iff]
    intro σ hσ
    have hmem : σ ∈ nonstandardTheory := hS hσ
    rcases hmem with hTh | ⟨k, rfl⟩
    · rcases hTh with ⟨τ, hτ, rfl⟩
      rw [LHom.realize_onSentence]
      exact mem_completeTheory.mp hτ
    · have hk_lt : k < N := by
        have hex : ∃ k' : ℕ, nsLowerBoundSentence k' = nsLowerBoundSentence k := ⟨k, rfl⟩
        have hmem_ks : hex.choose ∈ ks := by
          rw [Finset.mem_image]
          exact ⟨nsLowerBoundSentence k, hσ, by simp [hex]⟩
        have hle_sup : hex.choose ≤ ks.sup id := Finset.le_sup (f := id) hmem_ks
        have heq_k : hex.choose = k := nsLowerBoundSentence_injective hex.choose_spec
        rw [← heq_k]
        omega
      exact (realize_nsLowerBoundSentence_nat N k).mpr hk_lt
  exact ⟨Theory.ModelType.of (S : LMeta[[Unit]].Theory) ℕ⟩

/-- Existence of a countable nonstandard elementary extension of `ℕ_meta`. -/
theorem exists_countable_nonstandard_model :
    ∃ (M : Type) (_ : LMeta.Structure M) (_ : Countable M) (n : M),
      M ⊨ LMeta.completeTheory ℕ ∧
      ∀ k : ℕ,
        let tk : M := (metaNatTerm k).realize (Empty.elim : Empty → M)
        Structure.RelMap (L := LMeta) MetaRel.le ![tk, n] ∧ tk ≠ n := by
  obtain ⟨M₀⟩ := nonstandardTheory_isSatisfiable
  have hM₀_mod : (M₀ : Type) ⊨ nonstandardTheory := inferInstance
  have hM₀_inf : Infinite M₀ := by
    let : LMeta.Structure M₀ := (LMeta.lhomWithConstants Unit).reduct M₀
    have : (LMeta.lhomWithConstants Unit).IsExpansionOn M₀ :=
      LHom.isExpansionOn_reduct _ _
    have hTh : (M₀ : Type) ⊨ LMeta.completeTheory ℕ := by
      rw [Theory.model_iff]
      intro σ hσ
      have h1 : (M₀ : Type) ⊨ (LMeta.lhomWithConstants Unit).onSentence σ :=
        Theory.realize_sentence_of_mem nonstandardTheory (Or.inl ⟨σ, hσ, rfl⟩)
      rw [LHom.realize_onSentence] at h1
      exact h1
    refine Infinite.of_injective
      (fun k : ℕ => (metaNatTerm k).realize (Empty.elim : Empty → M₀)) ?_
    intro k₁ k₂ h
    by_contra hne
    let σ : LMeta.Sentence :=
      ∼((metaNatTerm (α := Empty ⊕ Fin 0) k₁) =' (metaNatTerm k₂))
    have hNat : ℕ ⊨ σ := by
      simp only [σ, Sentence.Realize, Language.Formula.Realize, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, realize_metaNatTerm_nat]
      exact hne
    have hM₀_σ : (M₀ : Type) ⊨ σ := (realize_iff_of_model_completeTheory ℕ M₀ σ).mpr hNat
    simp only [σ, Sentence.Realize, Language.Formula.Realize, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual] at hM₀_σ
    rw [realize_metaNatTerm_eq _ (Empty.elim : Empty → M₀) k₁,
      realize_metaNatTerm_eq _ (Empty.elim : Empty → M₀) k₂] at hM₀_σ
    exact hM₀_σ h
  have hcard : LMeta[[Unit]].card ≤ ℵ₀ := by
    rw [card_withConstants]
    simp only [lift_id, mk_fintype, Fintype.card_unique, Nat.cast_one]
    exact (add_le_add card_L_meta_le_aleph0 le_rfl).trans (le_of_eq (Cardinal.add_one_eq le_rfl))
  obtain ⟨N, hEq, hNcard⟩ :=
    exists_elementarilyEquivalent_card_eq LMeta[[Unit]] M₀ ℵ₀ le_rfl
      (by rw [Cardinal.lift_id, Cardinal.lift_id]; exact hcard)
  have hN_mod : (N : Type) ⊨ nonstandardTheory := hEq.theory_model_iff.mp hM₀_mod
  let : LMeta.Structure N := (LMeta.lhomWithConstants Unit).reduct N
  have : (LMeta.lhomWithConstants Unit).IsExpansionOn N :=
    LHom.isExpansionOn_reduct _ _
  have hN_cnt : Countable N := Cardinal.mk_le_aleph0_iff.mp (le_of_eq hNcard)
  refine ⟨N, inferInstance, hN_cnt,
    (Constants.term (LMeta.con ())).realize (Empty.elim : Empty → N), ?_, ?_⟩
  · rw [Theory.model_iff]
    intro σ hσ
    have h1 : (N : Type) ⊨ (LMeta.lhomWithConstants Unit).onSentence σ :=
      Theory.realize_sentence_of_mem nonstandardTheory (Or.inl ⟨σ, hσ, rfl⟩)
    rw [LHom.realize_onSentence] at h1
    exact h1
  · intro k
    have h1 : (N : Type) ⊨ nsLowerBoundSentence k :=
      Theory.realize_sentence_of_mem nonstandardTheory (Or.inr ⟨k, rfl⟩)
    simp only [nsLowerBoundSentence, Sentence.Realize, Language.Formula.Realize,
      BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      BoundedFormula.Realize, LHom.realize_onTerm] at h1
    rw [(LMeta.lhomWithConstants Unit).map_onRelation] at h1
    have hK : (metaNatTerm (α := Empty ⊕ Fin 0) k).realize
        (Sum.elim (default : Empty → N) (default : Fin 0 → N)) =
        (metaNatTerm (α := Empty) k).realize Empty.elim :=
      realize_metaNatTerm_eq _ _ k
    have hC : (Constants.term (LMeta.con ())).realize
        (Sum.elim (default : Empty → N) (default : Fin 0 → N)) =
        (Constants.term (LMeta.con ())).realize Empty.elim := by
      simp only [Constants.term, Term.realize]
      congr 1; exact Subsingleton.elim _ _
    have h1' : Structure.RelMap (L := LMeta) (M := N) MetaRel.le
        ![(metaNatTerm (α := Empty) k).realize (Empty.elim : Empty → N),
          (Constants.term (LMeta.con ())).realize (Empty.elim : Empty → N)] ∧
        (metaNatTerm (α := Empty) k).realize (Empty.elim : Empty → N) ≠
          (Constants.term (LMeta.con ())).realize (Empty.elim : Empty → N) := by
      rcases h1 with ⟨hle, hne⟩
      refine ⟨?_, ?_⟩
      · have hvec : (fun i : Fin 2 =>
            (![(LMeta.lhomWithConstants Unit).onTerm (metaNatTerm (α := Empty ⊕ Fin 0) k),
              Constants.term (LMeta.con ())] i).realize
              (Sum.elim (default : Empty → N) (default : Fin 0 → N))) =
            ![(metaNatTerm (α := Empty) k).realize Empty.elim,
              (Constants.term (LMeta.con ())).realize Empty.elim] := by
          ext i
          refine Fin.cases ?_ (Fin.cases ?_ fun j => Fin.elim0 j) i
          · change ((LMeta.lhomWithConstants Unit).onTerm
                (metaNatTerm (α := Empty ⊕ Fin 0) k)).realize
              (Sum.elim (default : Empty → N) (default : Fin 0 → N)) =
              (metaNatTerm (α := Empty) k).realize Empty.elim
            rw [LHom.realize_onTerm]; exact hK
          · exact hC
        exact hvec ▸ hle
      · intro heq
        apply hne
        rw [hK, hC]
        exact heq
    exact h1'

/-- Fixed countable nonstandard elementary extension `MStar : Type` of `ℕ_meta`. -/
@[expose] noncomputable def MStar : Type :=
  exists_countable_nonstandard_model.choose

noncomputable instance instMetaStructMStar : LMeta.Structure MStar :=
  exists_countable_nonstandard_model.choose_spec.choose

instance instCountableMStar : Countable MStar :=
  exists_countable_nonstandard_model.choose_spec.choose_spec.choose

/-- Fixed nonstandard element `nNs : MStar` strictly exceeding every standard numeral. -/
@[expose] noncomputable def nNs : MStar :=
  exists_countable_nonstandard_model.choose_spec.choose_spec.choose_spec.choose

instance instMStarModelsCompleteTheory : MStar ⊨ LMeta.completeTheory ℕ :=
  exists_countable_nonstandard_model.choose_spec.choose_spec.choose_spec.choose_spec.1

/-- Universal transfer from `ℕ_meta` to `MStar`: any `LMeta`-sentence true in `ℕ` holds in
`MStar`. -/
theorem transfer_sentence (σ : LMeta.Sentence) (h : ℕ ⊨ σ) : MStar ⊨ σ :=
  (realize_iff_of_model_completeTheory ℕ MStar σ).mpr h

/-- Universal transfer for `k`-variable `BoundedFormula`s from `ℕ_meta` to `MStar`. -/
theorem transfer_univ {k : ℕ} (φ : LMeta.BoundedFormula Empty k)
    (hNat : ∀ v : Fin k → ℕ, φ.Realize Empty.elim v) :
    ∀ v : Fin k → MStar, φ.Realize Empty.elim v := by
  have h1 : ℕ ⊨ φ.alls := by
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    intro xs
    convert hNat xs using 1
  have h2 : MStar ⊨ φ.alls := transfer_sentence φ.alls h1
  rw [Sentence.Realize, BoundedFormula.realize_alls] at h2
  intro v
  convert h2 v using 1

/-- Standard numeral embedding `ℕ → MStar`. -/
@[expose] noncomputable def msNat (k : ℕ) : MStar :=
  (metaNatTerm k).realize (Empty.elim : Empty → MStar)

/-- `msNat 0` equals the interpretation of `MetaFunc.zero` in `MStar`. -/
theorem msNat_zero_eq : msNat 0 = Structure.funMap (L := LMeta) MetaFunc.zero Fin.elim0 := by
  simp only [msNat, metaNatTerm, Term.realize]
  congr 1; exact Subsingleton.elim _ _

/-- `msNat 1` equals the interpretation of `MetaFunc.one` in `MStar`. -/
theorem msNat_one_eq : msNat 1 = Structure.funMap (L := LMeta) MetaFunc.one Fin.elim0 := by
  simp only [msNat, metaNatTerm, Term.realize]
  congr 1; exact Subsingleton.elim _ _

/-- `nNs` strictly exceeds every standard numeral `msNat k`. -/
theorem msNat_lt_n_ns (k : ℕ) :
    Structure.RelMap (L := LMeta) MetaRel.le ![msNat k, nNs] ∧ msNat k ≠ nNs :=
  exists_countable_nonstandard_model.choose_spec.choose_spec.choose_spec.choose_spec.2 k

end Papers.arxiv_2504_03320
