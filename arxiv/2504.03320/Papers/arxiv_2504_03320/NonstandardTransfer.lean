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

public import Papers.arxiv_2504_03320.MetaLang
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of arithmetic, forcing, switching, and standard oracles to `MStar` and cut `I`

This module wraps the `LMeta` operations on `MStar` and transfers every universal/bounded property
from `ℕ_meta` to `MStar`:
1. Arithmetic, order, smash, exponentiation, and nonstandard polylog-vs-exponential bounds on
   `MStar`, plus the downward-closed cut `CutElem = { x : MStar // ∃ k ≥ 1, x < 2^(nNs^k) }`.
2. Bounded-formula absoluteness `toMetaFormula` transferring `BASIC`, `compFormula` via
   `msOracle 0`, and all of `ForallSigmaTilde1b1True` via `msOracle (oracleIdxOf ψ)`.
3. Transfer of partial matchings, PHP decision trees, `(G1)` pigeon matching, `(G2)` tree
   decision, `(G3)` switching-lemma families, `(G4)` binary-search induction, and all `TreeRep`
   elimination rules.
-/

public section

namespace Papers.arxiv_2504_03320

open FirstOrder FirstOrder.Language

/-! ## Named `LMeta` operations on `MStar` -/

/-- Nonstandard constant `0` in `MStar`. -/
@[expose] noncomputable def msZero : MStar := Structure.funMap (L := LMeta) MetaFunc.zero Fin.elim0
/-- Nonstandard constant `1` in `MStar`. -/
@[expose] noncomputable def msOne : MStar := Structure.funMap (L := LMeta) MetaFunc.one Fin.elim0
/-- Nonstandard halving `⌊x / 2⌋` in `MStar`. -/
@[expose] noncomputable def msHalf (x : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.half ![x]
/-- Nonstandard bit-length `|x|` in `MStar`. -/
@[expose] noncomputable def msLen (x : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.len ![x]
/-- Nonstandard power of two `2^x` in `MStar`. -/
@[expose] noncomputable def msTwoPow (x : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.twoPow ![x]
/-- Code of the empty partial matching on `m` holes in `MStar`. -/
@[expose] noncomputable def msMatchEmpty (m : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.matchEmpty ![m]
/-- Nonstandard addition in `MStar`. -/
@[expose] noncomputable def msAdd (x y : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.add ![x, y]
/-- Nonstandard multiplication in `MStar`. -/
@[expose] noncomputable def msMul (x y : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.mul ![x, y]
/-- Nonstandard smash `x # y` in `MStar`. -/
@[expose] noncomputable def msSmash (x y : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.smash ![x, y]
/-- Nonstandard exponentiation `x^y` in `MStar`. -/
@[expose] noncomputable def msPow (x y : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.pow ![x, y]
/-- Nonstandard integer division in `MStar`. -/
@[expose] noncomputable def msDiv (x y : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.div ![x, y]
/-- Nonstandard truncated subtraction in `MStar`. -/
@[expose] noncomputable def msSub (x y : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.sub ![x, y]
/-- Nonstandard Cantor pairing in `MStar`. -/
@[expose] noncomputable def msPair (x y : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.pair ![x, y]
/-- Cardinality of a coded partial matching in `MStar`. -/
@[expose] noncomputable def msMatchCard (m r : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.matchCard ![m, r]
/-- Depth of a coded PHP decision tree in `MStar`. -/
@[expose] noncomputable def msTreeDepth (m t : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.treeDepth ![m, t]
/-- Skolem matching extending `r` to match pigeon `p` in `MStar`. -/
@[expose] noncomputable def msExtPigeonMatch (m r p : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.extPigeonMatch ![m, r, p]
/-- Skolem hole assigned to pigeon `p` in `MStar`. -/
@[expose] noncomputable def msExtPigeonHole (m r p : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.extPigeonHole ![m, r, p]
/-- Skolem matching extending `r` to a leaf of tree `t` in `MStar`. -/
@[expose] noncomputable def msDecideTreeMatch (m t r : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.decideTreeMatch ![m, t, r]
/-- Leaf value (`0` or `1`) reached by `msDecideTreeMatch` in `MStar`. -/
@[expose] noncomputable def msDecideTreeVal (m t r : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.decideTreeVal ![m, t, r]
/-- Indexing into a coded tree family in `MStar`. -/
@[expose] noncomputable def msFamGet (m z f i : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.famGet ![m, z, f, i]
/-- Skolem matching produced by binary search forcing in `MStar`. -/
@[expose] noncomputable def msBinSearchMatch (m z d f r : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.binSearchMatch ![m, z, d, f, r]
/-- Skolem step witness produced by binary search forcing in `MStar`. -/
@[expose] noncomputable def msBinSearchWit (m z d f r : MStar) : MStar :=
  Structure.funMap (L := LMeta) MetaFunc.binSearchWit ![m, z, d, f, r]

/-- Skolem pigeon witness for `TreeRep` of `memR t` at a true leaf in `MStar`. -/
@[expose] noncomputable def msMemRPigeon {ar : ℕ} (t : BATerm ar)
    (m d r T τ : MStar) (w : Fin ar → MStar) : MStar :=
  Structure.funMap (L := LMeta) (MetaFunc.memRPigeon t)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ w)))))
/-- Skolem hole witness for `TreeRep` of `memR t` at a true leaf in `MStar`. -/
@[expose] noncomputable def msMemRHole {ar : ℕ} (t : BATerm ar)
    (m d r T τ : MStar) (w : Fin ar → MStar) : MStar :=
  Structure.funMap (L := LMeta) (MetaFunc.memRHole t)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ w)))))
/-- Skolem alternate hole witness for `TreeRep` of `memR t` at a false leaf in `MStar`. -/
@[expose] noncomputable def msMemRAltHole {ar : ℕ} (t : BATerm ar)
    (m d r T τ p h : MStar) (w : Fin ar → MStar) : MStar :=
  Structure.funMap (L := LMeta) (MetaFunc.memRAltHole t)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ (Fin.cons p (Fin.cons h w)))))))
/-- Skolem left sub-tree for `TreeRep` of `imp φ₁ φ₂` in `MStar`. -/
@[expose] noncomputable def msImpLeft {ar : ℕ} (φ₁ φ₂ : RelFormula ar)
    (m d r T : MStar) (w : Fin ar → MStar) : MStar :=
  Structure.funMap (L := LMeta) (MetaFunc.impLeft φ₁ φ₂)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T w))))
/-- Skolem right sub-tree for `TreeRep` of `imp φ₁ φ₂` in `MStar`. -/
@[expose] noncomputable def msImpRight {ar : ℕ} (φ₁ φ₂ : RelFormula ar)
    (m d r T : MStar) (w : Fin ar → MStar) : MStar :=
  Structure.funMap (L := LMeta) (MetaFunc.impRight φ₁ φ₂)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T w))))
/-- Skolem instance tree for `TreeRep` of `bAllNum bnd ψ` in `MStar`. -/
@[expose] noncomputable def msBAllSub {ar : ℕ} (bnd : BATerm ar) (ψ : RelFormula (ar + 1))
    (m d r T x : MStar) (w : Fin ar → MStar) : MStar :=
  Structure.funMap (L := LMeta) (MetaFunc.bAllSub bnd ψ)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons x w)))))
/-- Skolem counterexample witness for `TreeRep` of `bAllNum bnd ψ` in `MStar`. -/
@[expose] noncomputable def msBAllWit {ar : ℕ} (bnd : BATerm ar) (ψ : RelFormula (ar + 1))
    (m d r T τ : MStar) (w : Fin ar → MStar) : MStar :=
  Structure.funMap (L := LMeta) (MetaFunc.bAllWit bnd ψ)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ w)))))
/-- Skolem switching-lemma extension matching in `MStar`. -/
@[expose] noncomputable def msSwitchMatch {ar : ℕ} (φ : RelFormula ar) (k C₀ : ℕ)
    (n r₀ : MStar) : MStar :=
  Structure.funMap (L := LMeta) (MetaFunc.switchMatch φ k C₀) ![n, r₀]
/-- Skolem switching-lemma representing tree in `MStar`. -/
@[expose] noncomputable def msSwitchTree {ar : ℕ} (φ : RelFormula ar) (k C₀ : ℕ)
    (n r₀ : MStar) (w : Fin ar → MStar) : MStar :=
  Structure.funMap (L := LMeta) (MetaFunc.switchTree φ k C₀) (Fin.cons n (Fin.cons r₀ w))
/-- Skolem switching-lemma tree family in `MStar`. -/
@[expose] noncomputable def msSwitchFam {ar : ℕ} (φ : RelFormula (ar + 1)) (k C₀ : ℕ)
    (n r₀ z : MStar) (w : Fin ar → MStar) : MStar :=
  Structure.funMap (L := LMeta) (MetaFunc.switchFam φ k C₀)
    (Fin.cons n (Fin.cons r₀ (Fin.cons z w)))

/-- Nonstandard `≤` relation in `MStar`. -/
@[expose] def msLe (x y : MStar) : Prop :=
  Structure.RelMap (L := LMeta) MetaRel.le ![x, y]
/-- Nonstandard strict `<` relation in `MStar`. -/
@[expose] def msLt (x y : MStar) : Prop :=
  msLe x y ∧ x ≠ y
/-- Nonstandard oracle predicate `idx` in `MStar`. -/
@[expose] def msOracle (idx : ℕ) (x : MStar) : Prop :=
  Structure.RelMap (L := LMeta) (MetaRel.oracle idx) ![x]
/-- Predicate asserting `r` codes a partial matching on `m` holes in `MStar`. -/
@[expose] def msIsMatch (m r : MStar) : Prop :=
  Structure.RelMap (L := LMeta) MetaRel.isMatch ![m, r]
/-- Predicate asserting `t` codes a PHP decision tree on `m` holes in `MStar`. -/
@[expose] def msIsTree (m t : MStar) : Prop :=
  Structure.RelMap (L := LMeta) MetaRel.isTree ![m, t]
/-- Predicate asserting partial matching `r₁` extends `r₂` in `MStar`. -/
@[expose] def msMatchExt (m r₁ r₂ : MStar) : Prop :=
  Structure.RelMap (L := LMeta) MetaRel.matchExt ![m, r₁, r₂]
/-- Predicate asserting partial matching `r` maps pigeon `p` to hole `h` in `MStar`. -/
@[expose] def msMatchEdge (m r p h : MStar) : Prop :=
  Structure.RelMap (L := LMeta) MetaRel.matchEdge ![m, r, p, h]
/-- Predicate asserting tree `t` reaches leaf `b` under matching `r` in `MStar`. -/
@[expose] def msTreeReaches (m t r b : MStar) : Prop :=
  Structure.RelMap (L := LMeta) MetaRel.treeReaches ![m, t, r, b]
/-- Predicate asserting `f` codes a depth-`≤ d` family of `z + 1` trees in `MStar`. -/
@[expose] def msIsFam (m z d f : MStar) : Prop :=
  Structure.RelMap (L := LMeta) MetaRel.isFam ![m, z, d, f]
/-- Predicate asserting tree `T` represents `φ` at parameters `w` over `r` in `MStar`. -/
@[expose] def msTreeRep {ar : ℕ} (φ : RelFormula ar)
    (m d r T : MStar) (w : Fin ar → MStar) : Prop :=
  Structure.RelMap (L := LMeta) (MetaRel.treeRep φ)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T w))))

/-- Characterization of `msTreeRep` via `LMeta` relation realization. -/
theorem msTreeRep_iff {ar : ℕ} (φ : RelFormula ar)
    (m d r T : MStar) (w : Fin ar → MStar) :
    msTreeRep φ m d r T w ↔
      Structure.RelMap (L := LMeta) (MetaRel.treeRep φ)
        (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T w)))) :=
  Iff.rfl

/-- The nonstandard hole count `mNs = 2 ^ nNs - 1`. -/
@[expose] noncomputable def mNs : MStar := msSub (msTwoPow nNs) msOne

/-- Dummy two-sorted structure on `MStar` carrying the arithmetic operations. -/
@[expose] noncomputable def msArithStruct : TwoSortedStruct MStar Unit where
  nonemptyNum := ⟨msZero⟩
  nonemptySet := ⟨()⟩
  zero := msZero
  one := msOne
  add := msAdd
  mul := msMul
  half := msHalf
  smash := msSmash
  len := msLen
  leRel := { p | msLe p.1 p.2 }
  memRel := ∅

/-- Pack a tuple in `MStar` by iterated `msPair`. -/
@[expose] noncomputable def msPackTuple : ∀ {r : ℕ}, (Fin r → MStar) → MStar
  | 0, _ => msZero
  | _ + 1, v => msPair (v 0) (msPackTuple (fun i => v i.succ))

/-! ## Compact term/formula builders for universal transfer -/

/-- Closed `LMeta`-term with `k` bound variable slots. -/
abbrev MTerm (k : ℕ) := LMeta.Term (Empty ⊕ Fin k)
/-- Closed `LMeta`-bounded formula with `k` bound variable slots. -/
abbrev MForm (k : ℕ) := LMeta.BoundedFormula Empty k

/-- Variable term `i : Fin k` in `MTerm k`. -/
@[expose] def mv {k : ℕ} (i : Fin k) : MTerm k := Term.var (Sum.inr i)
/-- Standard numeral term `c` in `MTerm k`. -/
@[expose] def mnat {k : ℕ} (c : ℕ) : MTerm k := metaNatTerm c
/-- Constant `0` term in `MTerm k`. -/
@[expose] def m0 {k : ℕ} : MTerm k := Term.func MetaFunc.zero Fin.elim0
/-- Constant `1` term in `MTerm k`. -/
@[expose] def m1 {k : ℕ} : MTerm k := Term.func MetaFunc.one Fin.elim0
/-- Halving term `⌊a / 2⌋` in `MTerm k`. -/
@[expose] def mHalf {k : ℕ} (a : MTerm k) : MTerm k := Term.func MetaFunc.half ![a]
/-- Bit-length term `|a|` in `MTerm k`. -/
@[expose] def mLen {k : ℕ} (a : MTerm k) : MTerm k := Term.func MetaFunc.len ![a]
/-- Power-of-two term `2^a` in `MTerm k`. -/
@[expose] def mTwoPow {k : ℕ} (a : MTerm k) : MTerm k := Term.func MetaFunc.twoPow ![a]
/-- Addition term `a + b` in `MTerm k`. -/
@[expose] def mAdd {k : ℕ} (a b : MTerm k) : MTerm k := Term.func MetaFunc.add ![a, b]
/-- Multiplication term `a * b` in `MTerm k`. -/
@[expose] def mMul {k : ℕ} (a b : MTerm k) : MTerm k := Term.func MetaFunc.mul ![a, b]
/-- Smash term `a # b` in `MTerm k`. -/
@[expose] def mSmash {k : ℕ} (a b : MTerm k) : MTerm k := Term.func MetaFunc.smash ![a, b]
/-- Exponentiation term `a^b` in `MTerm k`. -/
@[expose] def mPow {k : ℕ} (a b : MTerm k) : MTerm k := Term.func MetaFunc.pow ![a, b]
/-- Integer division term `a / b` in `MTerm k`. -/
@[expose] def mDiv {k : ℕ} (a b : MTerm k) : MTerm k := Term.func MetaFunc.div ![a, b]
/-- Truncated subtraction term `a - b` in `MTerm k`. -/
@[expose] def mSub {k : ℕ} (a b : MTerm k) : MTerm k := Term.func MetaFunc.sub ![a, b]
/-- Cantor pairing term `⟨a, b⟩` in `MTerm k`. -/
@[expose] def mPair {k : ℕ} (a b : MTerm k) : MTerm k := Term.func MetaFunc.pair ![a, b]
/-- Ordering formula `a ≤ b` in `MForm k`. -/
@[expose] def mLe {k : ℕ} (a b : MTerm k) : MForm k := BoundedFormula.rel MetaRel.le ![a, b]
/-- Strict ordering formula `a < b` in `MForm k`. -/
@[expose] def mLt {k : ℕ} (a b : MTerm k) : MForm k := mLe a b ⊓ ∼(a =' b)

/-- Translate a bounded-arithmetic term `BATerm ar` into `MTerm k`. -/
@[expose] def batToMetaTerm {ar k : ℕ} (vars : Fin ar → MTerm k) : BATerm ar → MTerm k
  | .var i => vars i
  | .zero => m0
  | .one => m1
  | .add t₁ t₂ => mAdd (batToMetaTerm vars t₁) (batToMetaTerm vars t₂)
  | .mul t₁ t₂ => mMul (batToMetaTerm vars t₁) (batToMetaTerm vars t₂)
  | .half t => mHalf (batToMetaTerm vars t)
  | .smash t₁ t₂ => mSmash (batToMetaTerm vars t₁) (batToMetaTerm vars t₂)
  | .len t => mLen (batToMetaTerm vars t)

/-! ## Realization lemmas for `MTerm` / `MForm` on `MStar` and `ℕ` -/

theorem vec1_eq {α : Type*} (f : Fin 1 → α) : f = ![f 0] := by
  ext i; refine Fin.cases rfl (fun j => Fin.elim0 j) i

theorem vec2_eq {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  ext i; refine Fin.cases rfl (Fin.cases rfl fun j => Fin.elim0 j) i

theorem vec3_eq {α : Type*} (f : Fin 3 → α) : f = ![f 0, f 1, f 2] := by
  ext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => Fin.elim0 j)) i

theorem vec4_eq {α : Type*} (f : Fin 4 → α) : f = ![f 0, f 1, f 2, f 3] := by
  ext i
  refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => Fin.elim0 j))) i

theorem vec5_eq {α : Type*} (f : Fin 5 → α) : f = ![f 0, f 1, f 2, f 3, f 4] := by
  ext i
  refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl fun j => Fin.elim0 j)))) i

theorem realize_fun1_ms {k : ℕ} (f : MetaFunc 1) (t : MTerm k) (v : Fin k → MStar) :
    (Term.func (L := LMeta) f ![t]).realize (Sum.elim Empty.elim v) =
      Structure.funMap (L := LMeta) f ![(t.realize (Sum.elim Empty.elim v))] := by
  simp only [Term.realize]; congr 1; exact vec1_eq _

theorem realize_fun2_ms {k : ℕ} (f : MetaFunc 2) (a b : MTerm k) (v : Fin k → MStar) :
    (Term.func (L := LMeta) f ![a, b]).realize (Sum.elim Empty.elim v) =
      Structure.funMap (L := LMeta) f
        ![a.realize (Sum.elim Empty.elim v), b.realize (Sum.elim Empty.elim v)] := by
  simp only [Term.realize]; congr 1; exact vec2_eq _

theorem realize_fun3_ms {k : ℕ} (f : MetaFunc 3) (a b c : MTerm k) (v : Fin k → MStar) :
    (Term.func (L := LMeta) f ![a, b, c]).realize (Sum.elim Empty.elim v) =
      Structure.funMap (L := LMeta) f
        ![a.realize (Sum.elim Empty.elim v), b.realize (Sum.elim Empty.elim v),
          c.realize (Sum.elim Empty.elim v)] := by
  simp only [Term.realize]; congr 1; exact vec3_eq _

theorem realize_fun4_ms {k : ℕ} (f : MetaFunc 4) (a b c d : MTerm k) (v : Fin k → MStar) :
    (Term.func (L := LMeta) f ![a, b, c, d]).realize (Sum.elim Empty.elim v) =
      Structure.funMap (L := LMeta) f
        ![a.realize (Sum.elim Empty.elim v), b.realize (Sum.elim Empty.elim v),
          c.realize (Sum.elim Empty.elim v), d.realize (Sum.elim Empty.elim v)] := by
  simp only [Term.realize]; congr 1; exact vec4_eq _

theorem realize_fun5_ms {k : ℕ} (f : MetaFunc 5) (a b c d e : MTerm k)
    (v : Fin k → MStar) :
    (Term.func (L := LMeta) f ![a, b, c, d, e]).realize (Sum.elim Empty.elim v) =
      Structure.funMap (L := LMeta) f
        ![a.realize (Sum.elim Empty.elim v), b.realize (Sum.elim Empty.elim v),
          c.realize (Sum.elim Empty.elim v), d.realize (Sum.elim Empty.elim v),
          e.realize (Sum.elim Empty.elim v)] := by
  simp only [Term.realize]; congr 1; exact vec5_eq _

theorem realize_rel2_ms {k : ℕ} (r : MetaRel 2) (a b : MTerm k) (v : Fin k → MStar) :
    (BoundedFormula.rel (L := LMeta) r ![a, b]).Realize Empty.elim v ↔
      Structure.RelMap (L := LMeta) r
        ![a.realize (Sum.elim Empty.elim v), b.realize (Sum.elim Empty.elim v)] := by
  simp only [BoundedFormula.Realize]
  exact iff_of_eq (congrArg (Structure.RelMap (L := LMeta) r) (vec2_eq _))

theorem realize_rel3_ms {k : ℕ} (r : MetaRel 3) (a b c : MTerm k) (v : Fin k → MStar) :
    (BoundedFormula.rel (L := LMeta) r ![a, b, c]).Realize Empty.elim v ↔
      Structure.RelMap (L := LMeta) r
        ![a.realize (Sum.elim Empty.elim v), b.realize (Sum.elim Empty.elim v),
          c.realize (Sum.elim Empty.elim v)] := by
  simp only [BoundedFormula.Realize]
  exact iff_of_eq (congrArg (Structure.RelMap (L := LMeta) r) (vec3_eq _))

theorem realize_rel4_ms {k : ℕ} (r : MetaRel 4) (a b c d : MTerm k) (v : Fin k → MStar) :
    (BoundedFormula.rel (L := LMeta) r ![a, b, c, d]).Realize Empty.elim v ↔
      Structure.RelMap (L := LMeta) r
        ![a.realize (Sum.elim Empty.elim v), b.realize (Sum.elim Empty.elim v),
          c.realize (Sum.elim Empty.elim v), d.realize (Sum.elim Empty.elim v)] := by
  simp only [BoundedFormula.Realize]
  exact iff_of_eq (congrArg (Structure.RelMap (L := LMeta) r) (vec4_eq _))

theorem realize_mv_ms {k : ℕ} (i : Fin k) (v : Fin k → MStar) :
    (mv i).realize (Sum.elim Empty.elim v) = v i := rfl

theorem realize_mnat_ms {k : ℕ} (v : Fin k → MStar) (c : ℕ) :
    (mnat c).realize (Sum.elim Empty.elim v) = msNat c :=
  realize_metaNatTerm_eq _ _ c

theorem realize_m0_ms {k : ℕ} (v : Fin k → MStar) :
    (m0 : MTerm k).realize (Sum.elim Empty.elim v) = msZero := by
  simp only [m0, Term.realize, msZero]; congr 1; exact Subsingleton.elim _ _

theorem realize_m1_ms {k : ℕ} (v : Fin k → MStar) :
    (m1 : MTerm k).realize (Sum.elim Empty.elim v) = msOne := by
  simp only [m1, Term.realize, msOne]; congr 1; exact Subsingleton.elim _ _

theorem realize_mHalf_ms {k : ℕ} (a : MTerm k) (v : Fin k → MStar) :
    (mHalf a).realize (Sum.elim Empty.elim v) = msHalf (a.realize (Sum.elim Empty.elim v)) :=
  realize_fun1_ms MetaFunc.half a v

theorem realize_mLen_ms {k : ℕ} (a : MTerm k) (v : Fin k → MStar) :
    (mLen a).realize (Sum.elim Empty.elim v) = msLen (a.realize (Sum.elim Empty.elim v)) :=
  realize_fun1_ms MetaFunc.len a v

theorem realize_mTwoPow_ms {k : ℕ} (a : MTerm k) (v : Fin k → MStar) :
    (mTwoPow a).realize (Sum.elim Empty.elim v) = msTwoPow (a.realize (Sum.elim Empty.elim v)) :=
  realize_fun1_ms MetaFunc.twoPow a v

theorem realize_mAdd_ms {k : ℕ} (a b : MTerm k) (v : Fin k → MStar) :
    (mAdd a b).realize (Sum.elim Empty.elim v) =
      msAdd (a.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) :=
  realize_fun2_ms MetaFunc.add a b v

theorem realize_mMul_ms {k : ℕ} (a b : MTerm k) (v : Fin k → MStar) :
    (mMul a b).realize (Sum.elim Empty.elim v) =
      msMul (a.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) :=
  realize_fun2_ms MetaFunc.mul a b v

theorem realize_mSmash_ms {k : ℕ} (a b : MTerm k) (v : Fin k → MStar) :
    (mSmash a b).realize (Sum.elim Empty.elim v) =
      msSmash (a.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) :=
  realize_fun2_ms MetaFunc.smash a b v

theorem realize_mPow_ms {k : ℕ} (a b : MTerm k) (v : Fin k → MStar) :
    (mPow a b).realize (Sum.elim Empty.elim v) =
      msPow (a.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) :=
  realize_fun2_ms MetaFunc.pow a b v

theorem realize_mDiv_ms {k : ℕ} (a b : MTerm k) (v : Fin k → MStar) :
    (mDiv a b).realize (Sum.elim Empty.elim v) =
      msDiv (a.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) :=
  realize_fun2_ms MetaFunc.div a b v

theorem realize_mSub_ms {k : ℕ} (a b : MTerm k) (v : Fin k → MStar) :
    (mSub a b).realize (Sum.elim Empty.elim v) =
      msSub (a.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) :=
  realize_fun2_ms MetaFunc.sub a b v

theorem realize_mPair_ms {k : ℕ} (a b : MTerm k) (v : Fin k → MStar) :
    (mPair a b).realize (Sum.elim Empty.elim v) =
      msPair (a.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) :=
  realize_fun2_ms MetaFunc.pair a b v

theorem realize_mLe_ms {k : ℕ} (a b : MTerm k) (v : Fin k → MStar) :
    (mLe a b).Realize Empty.elim v ↔
      msLe (a.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) :=
  realize_rel2_ms MetaRel.le a b v

theorem realize_mLt_ms {k : ℕ} (a b : MTerm k) (v : Fin k → MStar) :
    (mLt a b).Realize Empty.elim v ↔
      msLt (a.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) := by
  simp only [mLt, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_mLe_ms, msLt]

theorem realize_mv_nat {k : ℕ} (i : Fin k) (v : Fin k → ℕ) :
    (mv i).realize (Sum.elim Empty.elim v) = v i := rfl

theorem realize_mnat_nat {k : ℕ} (v : Fin k → ℕ) (c : ℕ) :
    (mnat c).realize (Sum.elim Empty.elim v) = c :=
  realize_metaNatTerm_nat _ c

theorem realize_m0_nat {k : ℕ} (v : Fin k → ℕ) :
    (m0 : MTerm k).realize (Sum.elim Empty.elim v) = 0 := rfl

theorem realize_m1_nat {k : ℕ} (v : Fin k → ℕ) :
    (m1 : MTerm k).realize (Sum.elim Empty.elim v) = 1 := rfl

theorem realize_mHalf_nat {k : ℕ} (a : MTerm k) (v : Fin k → ℕ) :
    (mHalf a).realize (Sum.elim Empty.elim v) = a.realize (Sum.elim Empty.elim v) / 2 := rfl

theorem realize_mLen_nat {k : ℕ} (a : MTerm k) (v : Fin k → ℕ) :
    (mLen a).realize (Sum.elim Empty.elim v) = (a.realize (Sum.elim Empty.elim v)).size := rfl

theorem realize_mTwoPow_nat {k : ℕ} (a : MTerm k) (v : Fin k → ℕ) :
    (mTwoPow a).realize (Sum.elim Empty.elim v) = 2 ^ a.realize (Sum.elim Empty.elim v) := rfl

theorem realize_mAdd_nat {k : ℕ} (a b : MTerm k) (v : Fin k → ℕ) :
    (mAdd a b).realize (Sum.elim Empty.elim v) =
      a.realize (Sum.elim Empty.elim v) + b.realize (Sum.elim Empty.elim v) := rfl

theorem realize_mMul_nat {k : ℕ} (a b : MTerm k) (v : Fin k → ℕ) :
    (mMul a b).realize (Sum.elim Empty.elim v) =
      a.realize (Sum.elim Empty.elim v) * b.realize (Sum.elim Empty.elim v) := rfl

theorem realize_mSmash_nat {k : ℕ} (a b : MTerm k) (v : Fin k → ℕ) :
    (mSmash a b).realize (Sum.elim Empty.elim v) =
      2 ^ ((a.realize (Sum.elim Empty.elim v)).size *
        (b.realize (Sum.elim Empty.elim v)).size) := rfl

theorem realize_mPow_nat {k : ℕ} (a b : MTerm k) (v : Fin k → ℕ) :
    (mPow a b).realize (Sum.elim Empty.elim v) =
      a.realize (Sum.elim Empty.elim v) ^ b.realize (Sum.elim Empty.elim v) := rfl

theorem realize_mDiv_nat {k : ℕ} (a b : MTerm k) (v : Fin k → ℕ) :
    (mDiv a b).realize (Sum.elim Empty.elim v) =
      a.realize (Sum.elim Empty.elim v) / b.realize (Sum.elim Empty.elim v) := rfl

theorem realize_mSub_nat {k : ℕ} (a b : MTerm k) (v : Fin k → ℕ) :
    (mSub a b).realize (Sum.elim Empty.elim v) =
      a.realize (Sum.elim Empty.elim v) - b.realize (Sum.elim Empty.elim v) := rfl

theorem realize_mPair_nat {k : ℕ} (a b : MTerm k) (v : Fin k → ℕ) :
    (mPair a b).realize (Sum.elim Empty.elim v) =
      cantorPair (a.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) := rfl

theorem realize_mLe_nat {k : ℕ} (a b : MTerm k) (v : Fin k → ℕ) :
    (mLe a b).Realize Empty.elim v ↔
      a.realize (Sum.elim Empty.elim v) ≤ b.realize (Sum.elim Empty.elim v) := Iff.rfl

theorem realize_mLt_nat {k : ℕ} (a b : MTerm k) (v : Fin k → ℕ) :
    (mLt a b).Realize Empty.elim v ↔
      a.realize (Sum.elim Empty.elim v) < b.realize (Sum.elim Empty.elim v) := by
  simp only [mLt, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_mLe_nat]
  exact lt_iff_le_and_ne.symm

theorem realize_batToMetaTerm_nat {ar k : ℕ} (vars : Fin ar → MTerm k)
    (v : Fin k → ℕ) (t : BATerm ar) :
    (batToMetaTerm vars t).realize (Sum.elim Empty.elim v) =
      t.eval StdModel (fun i => (vars i).realize (Sum.elim Empty.elim v)) := by
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ => rw [batToMetaTerm, realize_mAdd_nat, ih₁, ih₂]; rfl
  | mul _ _ ih₁ ih₂ => rw [batToMetaTerm, realize_mMul_nat, ih₁, ih₂]; rfl
  | half _ ih => rw [batToMetaTerm, realize_mHalf_nat, ih]; rfl
  | smash _ _ ih₁ ih₂ => rw [batToMetaTerm, realize_mSmash_nat, ih₁, ih₂]; rfl
  | len _ ih => rw [batToMetaTerm, realize_mLen_nat, ih]; rfl

theorem realize_batToMetaTerm_ms {ar k : ℕ} (vars : Fin ar → MTerm k)
    (v : Fin k → MStar) (t : BATerm ar) :
    (batToMetaTerm vars t).realize (Sum.elim Empty.elim v) =
      t.eval msArithStruct (fun i => (vars i).realize (Sum.elim Empty.elim v)) := by
  induction t with
  | var _ => rfl
  | zero => exact realize_m0_ms v
  | one => exact realize_m1_ms v
  | add _ _ ih₁ ih₂ => rw [batToMetaTerm, realize_mAdd_ms, ih₁, ih₂]; rfl
  | mul _ _ ih₁ ih₂ => rw [batToMetaTerm, realize_mMul_ms, ih₁, ih₂]; rfl
  | half _ ih => rw [batToMetaTerm, realize_mHalf_ms, ih]; rfl
  | smash _ _ ih₁ ih₂ => rw [batToMetaTerm, realize_mSmash_ms, ih₁, ih₂]; rfl
  | len _ ih => rw [batToMetaTerm, realize_mLen_ms, ih]; rfl

private def metaPackTuple {k : ℕ} : ∀ {r : ℕ}, (Fin r → MTerm k) → MTerm k
  | 0, _ => m0
  | _ + 1, ts => mPair (ts 0) (metaPackTuple (fun i => ts i.succ))

private theorem realize_metaPackTuple_nat {r k : ℕ} (ts : Fin r → MTerm k) (v : Fin k → ℕ) :
    (metaPackTuple ts).realize (Sum.elim Empty.elim v) =
      packTuple (fun i => (ts i).realize (Sum.elim Empty.elim v)) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [metaPackTuple, realize_mPair_nat, ih]; rfl

private theorem realize_metaPackTuple_ms {r k : ℕ} (ts : Fin r → MTerm k) (v : Fin k → MStar) :
    (metaPackTuple ts).realize (Sum.elim Empty.elim v) =
      msPackTuple (fun i => (ts i).realize (Sum.elim Empty.elim v)) := by
  induction r with
  | zero => exact realize_m0_ms v
  | succ r ih => rw [metaPackTuple, realize_mPair_ms, ih]; rfl

/-! ## Arithmetic, order, and nonstandard bounds on `MStar` -/

theorem msNat_zero : msNat 0 = msZero := by
  simp only [msNat_zero_eq, msZero]

theorem msNat_one : msNat 1 = msOne := by
  simp only [msNat_one_eq, msOne]

theorem msZero_ne_msOne : msZero ≠ msOne := by
  have h := transfer_univ (k := 0) (∼(m0 =' m1)) (fun _ => by
    simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      realize_m0_nat, realize_m1_nat]
    decide) Fin.elim0
  simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    realize_m0_ms, realize_m1_ms] at h
  exact h

theorem msLe_refl (x : MStar) : msLe x x := by
  have h := transfer_univ (k := 1) (mLe (mv 0) (mv 0)) (fun v => Nat.le_refl (v 0)) ![x]
  rwa [realize_mLe_ms] at h

theorem msLe_trans {x y z : MStar} (h1 : msLe x y) (h2 : msLe y z) : msLe x z := by
  have h := transfer_univ (k := 3)
    ((mLe (mv 0) (mv 1)) ⟹ (mLe (mv 1) (mv 2)) ⟹ (mLe (mv 0) (mv 2)))
    (fun v h1 h2 => Nat.le_trans h1 h2) ![x, y, z]
  simp only [BoundedFormula.realize_imp, realize_mLe_ms, realize_mv_ms] at h
  exact h h1 h2

theorem msLe_antisymm {x y : MStar} (h1 : msLe x y) (h2 : msLe y x) : x = y := by
  have h := transfer_univ (k := 2)
    ((mLe (mv 0) (mv 1)) ⟹ (mLe (mv 1) (mv 0)) ⟹ (mv 0 =' mv 1))
    (fun v h1 h2 => Nat.le_antisymm h1 h2) ![x, y]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_mLe_ms,
    realize_mv_ms] at h
  exact h h1 h2

theorem msLt_of_lt_of_le {x y z : MStar} (h1 : msLt x y) (h2 : msLe y z) : msLt x z :=
  ⟨msLe_trans h1.1 h2, fun heq => h1.2 (msLe_antisymm h1.1 (heq ▸ h2))⟩

theorem msLt_of_le_of_lt {x y z : MStar} (h1 : msLe x y) (h2 : msLt y z) : msLt x z :=
  ⟨msLe_trans h1 h2.1, fun heq => h2.2 (msLe_antisymm h2.1 (heq ▸ h1))⟩

theorem msLt_trans {x y z : MStar} (h1 : msLt x y) (h2 : msLt y z) : msLt x z :=
  msLt_of_lt_of_le h1 h2.1

theorem ms_sub_le_sub_of_le {m a b : MStar} (h : msLe a b) : msLe (msSub m b) (msSub m a) := by
  have ht := transfer_univ (k := 3)
    ((mLe (mv 1) (mv 2)) ⟹ mLe (mSub (mv 0) (mv 2)) (mSub (mv 0) (mv 1)))
    (fun v hv => Nat.sub_le_sub_left hv (v 0)) ![m, a, b]
  simp only [BoundedFormula.realize_imp, realize_mLe_ms, realize_mSub_ms, realize_mv_ms] at ht
  exact ht h

theorem ms_sub_add_eq_sub_sub (m a b : MStar) : msSub m (msAdd a b) = msSub (msSub m a) b := by
  have ht := transfer_univ (k := 3)
    (mSub (mv 0) (mAdd (mv 1) (mv 2)) =' mSub (mSub (mv 0) (mv 1)) (mv 2))
    (fun v => Nat.sub_add_eq (v 0) (v 1) (v 2)) ![m, a, b]
  simp only [BoundedFormula.realize_bdEqual, realize_mSub_ms, realize_mAdd_ms, realize_mv_ms] at ht
  exact ht

theorem ms_le_sub_of_add_le {m a b : MStar} (h : msLe (msAdd a b) m) : msLe a (msSub m b) := by
  have ht := transfer_univ (k := 3)
    ((mLe (mAdd (mv 1) (mv 2)) (mv 0)) ⟹ mLe (mv 1) (mSub (mv 0) (mv 2)))
    (fun v hv => by
      simp only [realize_mLe_nat, realize_mAdd_nat, realize_mSub_nat, realize_mv_nat] at hv ⊢
      omega) ![m, a, b]
  simp only [BoundedFormula.realize_imp, realize_mLe_ms, realize_mAdd_ms, realize_mSub_ms,
    realize_mv_ms] at ht
  exact ht h

theorem ms_lt_of_sub_pos {m a : MStar} (h : msLt msZero (msSub m a)) : msLt a m := by
  have ht := transfer_univ (k := 2)
    ((mLt m0 (mSub (mv 0) (mv 1))) ⟹ mLt (mv 1) (mv 0))
    (fun v hv => by
      simp only [realize_mLt_nat, realize_m0_nat, realize_mSub_nat, realize_mv_nat] at hv ⊢
      omega) ![m, a]
  simp only [BoundedFormula.realize_imp, realize_mLt_ms, realize_m0_ms, realize_mSub_ms,
    realize_mv_ms] at ht
  exact ht h

theorem ms_zero_lt_twoPow (x : MStar) : msLt msZero (msTwoPow x) := by
  have ht := transfer_univ (k := 1) (mLt m0 (mTwoPow (mv 0)))
    (fun v => by
      simp only [realize_mLt_nat, realize_m0_nat, realize_mTwoPow_nat, realize_mv_nat]
      exact Nat.two_pow_pos (v 0)) ![x]
  simp only [realize_mLt_ms, realize_m0_ms, realize_mTwoPow_ms, realize_mv_ms] at ht
  exact ht

theorem ms_sub_zero (x : MStar) : msSub x msZero = x := by
  have ht := transfer_univ (k := 1) (mSub (mv 0) m0 =' mv 0)
    (fun v => Nat.sub_zero (v 0)) ![x]
  simp only [BoundedFormula.realize_bdEqual, realize_mSub_ms, realize_m0_ms, realize_mv_ms] at ht
  exact ht

theorem ms_add_le_add {a b c d : MStar} (h1 : msLe a b) (h2 : msLe c d) :
    msLe (msAdd a c) (msAdd b d) := by
  have ht := transfer_univ (k := 4)
    ((mLe (mv 0) (mv 1)) ⟹ (mLe (mv 2) (mv 3)) ⟹ mLe (mAdd (mv 0) (mv 2)) (mAdd (mv 1) (mv 3)))
    (fun v h1 h2 => Nat.add_le_add h1 h2) ![a, b, c, d]
  simp only [BoundedFormula.realize_imp, realize_mLe_ms, realize_mAdd_ms, realize_mv_ms] at ht
  exact ht h1 h2

theorem ms_mul_le_mul {a b c d : MStar} (h1 : msLe a b) (h2 : msLe c d) :
    msLe (msMul a c) (msMul b d) := by
  have ht := transfer_univ (k := 4)
    ((mLe (mv 0) (mv 1)) ⟹ (mLe (mv 2) (mv 3)) ⟹ mLe (mMul (mv 0) (mv 2)) (mMul (mv 1) (mv 3)))
    (fun v h1 h2 => Nat.mul_le_mul h1 h2) ![a, b, c, d]
  simp only [BoundedFormula.realize_imp, realize_mLe_ms, realize_mMul_ms, realize_mv_ms] at ht
  exact ht h1 h2

theorem ms_m_ns_add_one : msAdd mNs msOne = msTwoPow nNs := by
  have ht := transfer_univ (k := 1)
    (mAdd (mSub (mTwoPow (mv 0)) m1) m1 =' mTwoPow (mv 0))
    (fun v => by
      simp only [BoundedFormula.realize_bdEqual, realize_mAdd_nat, realize_mSub_nat,
        realize_mTwoPow_nat, realize_m1_nat, realize_mv_nat]
      have := Nat.one_le_two_pow (n := v 0); omega) ![nNs]
  simp only [BoundedFormula.realize_bdEqual, realize_mAdd_ms, realize_mSub_ms,
    realize_mTwoPow_ms, realize_m1_ms, realize_mv_ms] at ht
  exact ht

theorem ms_m_ns_ge_twoPow_half : msLe (msTwoPow (msDiv nNs (msNat 2))) mNs := by
  have ht := transfer_univ (k := 1)
    ((mLe (mnat 2) (mv 0)) ⟹ mLe (mTwoPow (mDiv (mv 0) (mnat 2))) (mSub (mTwoPow (mv 0)) m1))
    (fun v hv => by
      simp only [realize_mLe_nat, realize_mnat_nat, realize_mTwoPow_nat, realize_mDiv_nat,
        realize_mSub_nat, realize_m1_nat, realize_mv_nat] at hv ⊢
      have hlt : v 0 / 2 < v 0 := by omega
      have h2 : 2 ^ (v 0 / 2) < 2 ^ v 0 := Nat.pow_lt_pow_right (by decide) hlt
      omega) ![nNs]
  simp only [BoundedFormula.realize_imp, realize_mLe_ms, realize_mTwoPow_ms, realize_mDiv_ms,
    realize_mSub_ms, realize_m1_ms, realize_mnat_ms, realize_mv_ms] at ht
  exact ht (msNat_lt_n_ns 2).1

theorem ms_poly_lt_twoPow_div (a d C : ℕ) (hC : 1 ≤ C) :
    msLt (msMul (msNat a) (msPow nNs (msNat d))) (msTwoPow (msDiv nNs (msNat C))) := by
  obtain ⟨N, hN⟩ := exists_poly_lt_pow2_div a d C hC
  have ht := transfer_univ (k := 1)
    ((mLe (mnat N) (mv 0)) ⟹
      mLt (mMul (mnat a) (mPow (mv 0) (mnat d))) (mTwoPow (mDiv (mv 0) (mnat C))))
    (fun v hv => by
      simp only [realize_mLe_nat, realize_mLt_nat, realize_mMul_nat, realize_mPow_nat,
        realize_mTwoPow_nat, realize_mDiv_nat, realize_mnat_nat, realize_mv_nat] at hv ⊢
      exact hN (v 0) hv) ![nNs]
  simp only [BoundedFormula.realize_imp, realize_mLe_ms, realize_mLt_ms, realize_mMul_ms,
    realize_mPow_ms, realize_mTwoPow_ms, realize_mDiv_ms, realize_mnat_ms, realize_mv_ms] at ht
  exact ht (msNat_lt_n_ns N).1

theorem ms_sub_poly_ge_twoPow_div (a d C : ℕ) (hC : 1 ≤ C) (x : MStar)
    (hx : msLe (msTwoPow (msDiv nNs (msNat C))) x) :
    msLe (msTwoPow (msDiv nNs (msNat (2 * C))))
      (msSub x (msMul (msNat a) (msPow nNs (msNat d)))) := by
  obtain ⟨N₁, hN₁⟩ := exists_poly_lt_pow2_div a d (2 * C) (by omega)
  let N := max N₁ (2 * C)
  have ht := transfer_univ (k := 2)
    ((mLe (mnat N) (mv 0)) ⟹
      (mLe (mTwoPow (mDiv (mv 0) (mnat C))) (mv 1)) ⟹
      mLe (mTwoPow (mDiv (mv 0) (mnat (2 * C))))
        (mSub (mv 1) (mMul (mnat a) (mPow (mv 0) (mnat d)))))
    (fun v => by
      simp only [BoundedFormula.realize_imp, realize_mLe_nat, realize_mTwoPow_nat, realize_mDiv_nat,
        realize_mSub_nat, realize_mMul_nat, realize_mPow_nat, realize_mnat_nat, realize_mv_nat]
      intro hn hx'
      have h1 : a * v 0 ^ d < 2 ^ (v 0 / (2 * C)) := hN₁ (v 0) (le_trans (le_max_left _ _) hn)
      have h2C : 2 * C ≤ v 0 := le_trans (le_max_right _ _) hn
      have hq1 : 1 ≤ v 0 / (2 * C) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hdiv : v 0 / (2 * C) + 1 ≤ v 0 / C := by
        have hmul : (2 * C) * (v 0 / (2 * C)) ≤ v 0 := Nat.mul_div_le (v 0) (2 * C)
        exact (Nat.le_div_iff_mul_le hC).mpr (by nlinarith)
      have hpow : 2 * 2 ^ (v 0 / (2 * C)) ≤ 2 ^ (v 0 / C) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) hdiv
      omega) ![nNs, x]
  simp only [BoundedFormula.realize_imp, realize_mLe_ms, realize_mTwoPow_ms, realize_mDiv_ms,
    realize_mSub_ms, realize_mMul_ms, realize_mPow_ms, realize_mnat_ms, realize_mv_ms] at ht
  exact ht (msNat_lt_n_ns N).1 hx

theorem ms_len_le_of_lt_twoPow {x b : MStar} (h : msLt x (msTwoPow b)) : msLe (msLen x) b := by
  have ht := transfer_univ (k := 2)
    ((mLt (mv 0) (mTwoPow (mv 1))) ⟹ mLe (mLen (mv 0)) (mv 1))
    (fun v hv => by
      simp only [realize_mLt_nat, realize_mLe_nat, realize_mTwoPow_nat, realize_mLen_nat,
        realize_mv_nat] at hv ⊢
      exact Nat.size_le.mpr hv) ![x, b]
  simp only [BoundedFormula.realize_imp, realize_mLt_ms, realize_mLe_ms, realize_mTwoPow_ms,
    realize_mLen_ms, realize_mv_ms] at ht
  exact ht h

theorem ms_twoPow_pow_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    msLe (msTwoPow (msPow nNs (msNat k₁))) (msTwoPow (msPow nNs (msNat k₂))) := by
  have ht := transfer_univ (k := 1)
    ((mLe (mnat 1) (mv 0)) ⟹
      mLe (mTwoPow (mPow (mv 0) (mnat k₁))) (mTwoPow (mPow (mv 0) (mnat k₂))))
    (fun v hv => by
      simp only [realize_mLe_nat, realize_mTwoPow_nat, realize_mPow_nat, realize_mnat_nat,
        realize_mv_nat] at hv ⊢
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hv hk)) ![nNs]
  simp only [BoundedFormula.realize_imp, realize_mLe_ms, realize_mTwoPow_ms, realize_mPow_ms,
    realize_mnat_ms, realize_mv_ms] at ht
  exact ht (msNat_lt_n_ns 1).1

theorem ms_twoPow_n_ns_lt_pow2 :
    msLt (msTwoPow nNs) (msTwoPow (msPow nNs (msNat 2))) := by
  have ht := transfer_univ (k := 1)
    ((mLe (mnat 2) (mv 0)) ⟹ mLt (mTwoPow (mv 0)) (mTwoPow (mPow (mv 0) (mnat 2))))
    (fun v hv => by
      simp only [realize_mLe_nat, realize_mLt_nat, realize_mTwoPow_nat, realize_mPow_nat,
        realize_mnat_nat, realize_mv_nat] at hv ⊢
      exact Nat.pow_lt_pow_right (by decide) (by nlinarith)) ![nNs]
  simp only [BoundedFormula.realize_imp, realize_mLe_ms, realize_mLt_ms, realize_mTwoPow_ms,
    realize_mPow_ms, realize_mnat_ms, realize_mv_ms] at ht
  exact ht (msNat_lt_n_ns 2).1

theorem ms_y_lem_props (k : ℕ) :
    let y := msTwoPow (msSub nNs msOne)
    msLt y (msTwoPow (msPow nNs (msNat 1))) ∧
    msLen y = nNs ∧
    (BATerm.pow2 k (BATerm.var 0)).eval msArithStruct ![y] = msTwoPow (msPow nNs (msNat k)) := by
  let tY : MTerm 1 := mTwoPow (mSub (mv 0) m1)
  have ht := transfer_univ (k := 1)
    ((mLe (mnat 1) (mv 0)) ⟹
      (mLt tY (mTwoPow (mPow (mv 0) (mnat 1)))) ⊓
      (mLen tY =' mv 0) ⊓
      (batToMetaTerm ![tY] (BATerm.pow2 k (BATerm.var 0)) ='
        mTwoPow (mPow (mv 0) (mnat k))))
    (fun v hv => by
      simp only [BoundedFormula.realize_inf, realize_mLe_nat, realize_mLt_nat,
        BoundedFormula.realize_bdEqual, realize_batToMetaTerm_nat, tY, realize_mTwoPow_nat,
        realize_mSub_nat, realize_mPow_nat, realize_mLen_nat, realize_m1_nat, realize_mnat_nat,
        realize_mv_nat] at hv ⊢
      have hsz : (2 ^ (v 0 - 1)).size = v 0 := by rw [Nat.size_pow]; omega
      refine ⟨⟨?_, hsz⟩, ?_⟩
      · exact Nat.pow_lt_pow_right (by decide) (by simp; omega)
      · rw [eval_pow2_std]
        change 2 ^ ((2 ^ (v 0 - 1)).size ^ k) = 2 ^ (v 0 ^ k)
        rw [hsz]) ![nNs]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    realize_mLe_ms, realize_mLt_ms, realize_batToMetaTerm_ms, tY, realize_mTwoPow_ms,
    realize_mSub_ms, realize_mPow_ms, realize_mLen_ms, realize_m1_ms, realize_mnat_ms,
    realize_mv_ms] at ht
  have h1 := ht (msNat_lt_n_ns 1).1
  have hvec : (fun i : Fin 1 =>
      (![mTwoPow (mSub (mv 0) m1)] i).realize (Sum.elim Empty.elim ![nNs])) =
      ![msTwoPow (msSub nNs msOne)] := by
    ext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    simp only [Matrix.cons_val_zero, realize_mTwoPow_ms, realize_mSub_ms, realize_m1_ms,
      realize_mv_ms]
  rw [hvec] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

theorem ms_y_exp_props (c : ℕ) :
    let y := msTwoPow nNs
    msLen y = msAdd nNs msOne ∧
    (BATerm.pow2 1 (BATerm.var 0)).eval msArithStruct ![y] = msTwoPow (msAdd nNs msOne) ∧
    msLt (msTwoPow nNs) (msTwoPow (msAdd nNs msOne)) ∧
    (BATerm.pow2 c (BATerm.var 0)).eval msArithStruct ![y] =
      msTwoPow (msPow (msAdd nNs msOne) (msNat c)) ∧
    msLt (msTwoPow (msPow (msAdd nNs msOne) (msNat c)))
      (msTwoPow (msPow nNs (msNat (c + 1)))) := by
  let tY : MTerm 1 := mTwoPow (mv 0)
  let N := 2 ^ (c + 1) + 2
  have ht := transfer_univ (k := 1)
    ((mLe (mnat N) (mv 0)) ⟹
      (mLen tY =' mAdd (mv 0) m1) ⊓
      (batToMetaTerm ![tY] (BATerm.pow2 1 (BATerm.var 0)) =' mTwoPow (mAdd (mv 0) m1)) ⊓
      (mLt (mTwoPow (mv 0)) (mTwoPow (mAdd (mv 0) m1))) ⊓
      (batToMetaTerm ![tY] (BATerm.pow2 c (BATerm.var 0)) ='
        mTwoPow (mPow (mAdd (mv 0) m1) (mnat c))) ⊓
      (mLt (mTwoPow (mPow (mAdd (mv 0) m1) (mnat c)))
        (mTwoPow (mPow (mv 0) (mnat (c + 1))))))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mLe_nat,
        realize_mLt_nat, BoundedFormula.realize_bdEqual, realize_batToMetaTerm_nat, tY,
        realize_mTwoPow_nat, realize_mAdd_nat, realize_mPow_nat, realize_mLen_nat, realize_m1_nat,
        realize_mnat_nat, realize_mv_nat]
      intro hv
      dsimp only [N] at hv
      have hv2 : 2 ≤ v 0 := Nat.le_trans (Nat.le_add_left 2 _) hv
      have hsz : (2 ^ v 0).size = v 0 + 1 := Nat.size_pow
      have hpow_lt : (v 0 + 1) ^ c < v 0 ^ (c + 1) := by
        have hle2 : v 0 + 1 ≤ 2 * v 0 := by omega
        calc (v 0 + 1) ^ c ≤ (2 * v 0) ^ c := Nat.pow_le_pow_left hle2 c
          _ = 2 ^ c * v 0 ^ c := mul_pow 2 (v 0) c
          _ < v 0 * v 0 ^ c := by
            have hlt : 2 ^ c < v 0 := by
              have : 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self c)
              omega
            exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega))
          _ = v 0 ^ (c + 1) := by rw [pow_succ, Nat.mul_comm]
      refine ⟨⟨⟨⟨hsz, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [eval_pow2_std]; change 2 ^ ((2 ^ v 0).size ^ 1) = 2 ^ (v 0 + 1); rw [hsz, pow_one]
      · exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      · rw [eval_pow2_std]; change 2 ^ ((2 ^ v 0).size ^ c) = 2 ^ ((v 0 + 1) ^ c); rw [hsz]
      · exact Nat.pow_lt_pow_right (by decide) hpow_lt) ![nNs]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    realize_mLe_ms, realize_mLt_ms, realize_batToMetaTerm_ms, tY, realize_mTwoPow_ms,
    realize_mAdd_ms, realize_mPow_ms, realize_mLen_ms, realize_m1_ms, realize_mnat_ms,
    realize_mv_ms] at ht
  have h1 := ht (msNat_lt_n_ns N).1
  have hvec : (fun i : Fin 1 =>
      (![mTwoPow (mv 0)] i).realize (Sum.elim Empty.elim ![nNs])) = ![msTwoPow nNs] := by
    ext i; refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    simp only [Matrix.cons_val_zero, realize_mTwoPow_ms, realize_mv_ms]
  rw [hvec] at h1
  exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

/-! ## The initial-segment cut `CutElem` and closure under `BATerm` -/

/-- The cut $I = \{ x \in M^* \mid \exists k \ge 1,\, x < 2^{n^k} \}$ forming the number sort of
our forcing model. -/
@[expose] def CutElem : Type :=
  { x : MStar // ∃ k : ℕ, 1 ≤ k ∧ msLt x (msTwoPow (msPow nNs (msNat k))) }

instance instCountableCutElem : Countable CutElem := Subtype.countable

theorem bat_eval_ms_lt_pow2 {ar : ℕ} (t : BATerm ar) :
    ∃ c : ℕ, 1 ≤ c ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ v : Fin ar → MStar,
        (∀ i, msLt (v i) (msTwoPow (msPow nNs (msNat k)))) →
        msLt (t.eval msArithStruct v) (msTwoPow (msPow nNs (msNat (c * k)))) := by
  obtain ⟨c, hc, hbound⟩ := bat_eval_lt_pow2 t
  refine ⟨c, hc, fun k hk v hv => ?_⟩
  let vars : Fin ar → MTerm (ar + 1) := fun i => mv i.succ
  let prem : MForm (ar + 1) :=
    (List.finRange ar).foldr (fun i acc => (mLt (mv i.succ) (mTwoPow (mPow (mv 0) (mnat k)))) ⊓ acc)
      (mLe (mnat 2) (mv 0))
  let concl : MForm (ar + 1) :=
    mLt (batToMetaTerm vars t) (mTwoPow (mPow (mv 0) (mnat (c * k))))
  have hprem_iff : ∀ {M : Type} [LMeta.Structure M] (w : Fin (ar + 1) → M),
      prem.Realize Empty.elim w ↔
        (∀ i : Fin ar, (mLt (mv i.succ) (mTwoPow (mPow (mv 0) (mnat k)))).Realize Empty.elim w) ∧
        (mLe (mnat 2) (mv 0)).Realize Empty.elim w := by
    intro M _ w
    have hfold : ∀ (l : List (Fin ar)),
        (l.foldr (fun i acc => (mLt (mv i.succ) (mTwoPow (mPow (mv 0) (mnat k)))) ⊓ acc)
          (mLe (mnat 2) (mv 0))).Realize Empty.elim w ↔
        (∀ i ∈ l, (mLt (mv i.succ) (mTwoPow (mPow (mv 0) (mnat k)))).Realize Empty.elim w) ∧
        (mLe (mnat 2) (mv 0)).Realize Empty.elim w := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.foldr_cons, BoundedFormula.realize_inf, ih, List.forall_mem_cons]
        tauto
    simpa [prem] using hfold (List.finRange ar)
  have ht := transfer_univ (k := ar + 1) (prem ⟹ concl) (fun w hw => by
    rw [hprem_iff] at hw
    rcases hw with ⟨hall, h2⟩
    simp only [concl, realize_mLt_nat, realize_batToMetaTerm_nat, realize_mTwoPow_nat,
      realize_mPow_nat, realize_mnat_nat, realize_mv_nat, vars]
    have h2' : 2 ≤ w 0 := h2
    have hall' : ∀ i : Fin ar, w i.succ < 2 ^ (w 0 ^ k) := fun i => by
      have hi := hall i
      simp only [realize_mLt_nat, realize_mTwoPow_nat, realize_mPow_nat, realize_mnat_nat,
        realize_mv_nat] at hi
      exact hi
    exact hbound (w 0) k h2' hk (fun i => w i.succ) hall') (Fin.cons nNs v)
  rw [BoundedFormula.realize_imp, hprem_iff] at ht
  have hok : (∀ i : Fin ar, (mLt (mv i.succ) (mTwoPow (mPow (mv 0) (mnat k)))).Realize
      Empty.elim (Fin.cons nNs v)) ∧
      (mLe (mnat 2) (mv 0)).Realize Empty.elim (Fin.cons nNs v) := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [realize_mLt_ms, realize_mTwoPow_ms, realize_mPow_ms, realize_mnat_ms,
        realize_mv_ms, Fin.cons_zero, Fin.cons_succ]
      exact hv i
    · simp only [realize_mLe_ms, realize_mnat_ms, realize_mv_ms, Fin.cons_zero]
      exact (msNat_lt_n_ns 2).1
  have hres := ht hok
  simp only [concl, realize_mLt_ms, realize_batToMetaTerm_ms, realize_mTwoPow_ms,
    realize_mPow_ms, realize_mnat_ms, vars, realize_mv_ms, Fin.cons_zero, Fin.cons_succ] at hres
  exact hres

theorem cut_downward {x : MStar} {y : CutElem} (h : msLe x y.1) :
    ∃ k : ℕ, 1 ≤ k ∧ msLt x (msTwoPow (msPow nNs (msNat k))) := by
  rcases y.2 with ⟨k, hk, hy⟩
  exact ⟨k, hk, msLt_of_le_of_lt h hy⟩

theorem cut_exists_common_bound {ar : ℕ} (v : Fin ar → CutElem) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ i : Fin ar, msLt (v i).1 (msTwoPow (msPow nNs (msNat k))) := by
  let ks : Fin ar → ℕ := fun i => (v i).2.choose
  let k := max 1 (Finset.univ.sup ks)
  refine ⟨k, le_max_left _ _, fun i => ?_⟩
  have hi := (v i).2.choose_spec.2
  have hle : ks i ≤ k := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
  exact msLt_of_lt_of_le hi (ms_twoPow_pow_mono hle)

theorem cut_closed_bat {ar : ℕ} (t : BATerm ar) (v : Fin ar → CutElem) :
    ∃ k : ℕ, 1 ≤ k ∧ msLt (t.eval msArithStruct (fun i => (v i).1))
      (msTwoPow (msPow nNs (msNat k))) := by
  obtain ⟨k, hk, hv⟩ := cut_exists_common_bound v
  obtain ⟨c, hc, hbd⟩ := bat_eval_ms_lt_pow2 t
  exact ⟨c * k, Nat.mul_pos hc hk, hbd k hk (fun i => (v i).1) hv⟩

/-- Constant `0` in the cut `CutElem`. -/
@[expose] noncomputable def cutZero : CutElem :=
  ⟨msZero, cut_closed_bat (BATerm.zero (n := 0)) Fin.elim0⟩
/-- Constant `1` in the cut `CutElem`. -/
@[expose] noncomputable def cutOne : CutElem :=
  ⟨msOne, cut_closed_bat (BATerm.one (n := 0)) Fin.elim0⟩
/-- Addition on `CutElem`. -/
@[expose] noncomputable def cutAdd (a b : CutElem) : CutElem :=
  ⟨msAdd a.1 b.1, cut_closed_bat (BATerm.add (BATerm.var (n := 2) 0) (BATerm.var 1)) ![a, b]⟩
/-- Multiplication on `CutElem`. -/
@[expose] noncomputable def cutMul (a b : CutElem) : CutElem :=
  ⟨msMul a.1 b.1, cut_closed_bat (BATerm.mul (BATerm.var (n := 2) 0) (BATerm.var 1)) ![a, b]⟩
/-- Halving `⌊a / 2⌋` on `CutElem`. -/
@[expose] noncomputable def cutHalf (a : CutElem) : CutElem :=
  ⟨msHalf a.1, cut_closed_bat (BATerm.half (BATerm.var (n := 1) 0)) ![a]⟩
/-- Smash `a # b` on `CutElem`. -/
@[expose] noncomputable def cutSmash (a b : CutElem) : CutElem :=
  ⟨msSmash a.1 b.1, cut_closed_bat (BATerm.smash (BATerm.var (n := 2) 0) (BATerm.var 1)) ![a, b]⟩
/-- Bit-length `|a|` on `CutElem`. -/
@[expose] noncomputable def cutLen (a : CutElem) : CutElem :=
  ⟨msLen a.1, cut_closed_bat (BATerm.len (BATerm.var (n := 1) 0)) ![a]⟩

/-- Any two-sorted structure on `CutElem` with standard `MStar`-restricted arithmetic. -/
@[expose] noncomputable def mkCutStruct {S : Type} (neS : Nonempty S)
    (memRel : CutElem → S → Prop) : TwoSortedStruct CutElem S where
  nonemptyNum := ⟨cutZero⟩
  nonemptySet := neS
  zero := cutZero
  one := cutOne
  add := cutAdd
  mul := cutMul
  half := cutHalf
  smash := cutSmash
  len := cutLen
  leRel := { p | msLe p.1.1 p.2.1 }
  memRel := { p | memRel p.1 p.2 }

theorem eval_bat_mkCutStruct {S : Type} (neS : Nonempty S) (memRel : CutElem → S → Prop)
    {ar : ℕ} (v : Fin ar → CutElem) (t : BATerm ar) :
    (t.eval (mkCutStruct neS memRel) v).1 = t.eval msArithStruct (fun i => (v i).1) := by
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ =>
    change msAdd _ _ = msAdd _ _; rw [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ =>
    change msMul _ _ = msMul _ _; rw [ih₁, ih₂]
  | half _ ih =>
    change msHalf _ = msHalf _; rw [ih]
  | smash _ _ ih₁ ih₂ =>
    change msSmash _ _ = msSmash _ _; rw [ih₁, ih₂]
  | len _ ih =>
    change msLen _ = msLen _; rw [ih]

/-! ## Bounded-formula translation and absoluteness (`BASIC`, `compFormula`, `∀Σ̃¹ᵇ₁(ℕ)`) -/

private def revVec {α : Type*} {n : ℕ} (v : Fin n → α) : Fin n → α :=
  fun i => v i.rev

private theorem revVec_cons {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) :
    revVec (Fin.cons a v) = Fin.snoc (revVec v) a := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [revVec, Fin.snoc_last]
  · simp [revVec, Fin.snoc_castSucc, Fin.rev_castSucc]

/-- Translate a bounded formula `φ : Formula n m` into an `LMeta.BoundedFormula Empty n`
(using reversed variable order so `Formula.allNum` maps cleanly to `BoundedFormula.all`),
substituting `setAtom j t` for `Formula.mem t j`. -/
private def toMetaFormula {m : ℕ}
    (setAtom : ∀ {k : ℕ}, Fin m → MTerm k → MForm k) :
    ∀ {n : ℕ}, Formula n m → MForm n
  | _, .eq t₁ t₂ =>
      batToMetaTerm (fun i => mv i.rev) t₁ =' batToMetaTerm (fun i => mv i.rev) t₂
  | _, .le t₁ t₂ =>
      mLe (batToMetaTerm (fun i => mv i.rev) t₁) (batToMetaTerm (fun i => mv i.rev) t₂)
  | _, .mem t j => setAtom j (batToMetaTerm (fun i => mv i.rev) t)
  | _, .bot => ⊥
  | _, .imp φ ψ => (toMetaFormula setAtom φ) ⟹ (toMetaFormula setAtom ψ)
  | _, .allNum φ => (toMetaFormula setAtom φ).all
  | _, .allSet _ => ⊥

private theorem realize_toMetaFormula_nat {r n m : ℕ}
    (setAtom : ∀ {k : ℕ}, Fin m → MTerm k → MForm k)
    (pref : Fin r → ℕ) (V : Fin m → BddSet)
    (hAtom : ∀ {k : ℕ} (hk : r ≤ k) (j : Fin m) (t : MTerm k) (w : Fin k → ℕ),
      (∀ i : Fin r, w ⟨i.1, by omega⟩ = pref i) →
      ((setAtom j t).Realize Empty.elim w ↔ t.realize (Sum.elim Empty.elim w) ∈ (V j).1))
    {φ : Formula n m} (hσ : IsSigma1b0 φ) (hrn : r ≤ n) (v : Fin n → ℕ)
    (hpref : ∀ i : Fin r, revVec v ⟨i.1, by omega⟩ = pref i) :
    (toMetaFormula setAtom φ).Realize Empty.elim (revVec v) ↔ φ.Realize StdModel v V := by
  induction hσ with
  | eq t₁ t₂ =>
    simp only [toMetaFormula, BoundedFormula.realize_bdEqual, realize_batToMetaTerm_nat,
      Formula.realize_eq, mv, Term.realize, Sum.elim_inr, revVec, Fin.rev_rev]
  | le t₁ t₂ =>
    simp only [toMetaFormula, realize_mLe_nat, realize_batToMetaTerm_nat,
      Formula.realize_le, mv, Term.realize, Sum.elim_inr, revVec, Fin.rev_rev]
    rfl
  | mem t j =>
    simp only [toMetaFormula, hAtom hrn j _ (revVec v) hpref, realize_batToMetaTerm_nat,
      Formula.realize_mem, mv, Term.realize, Sum.elim_inr, revVec, Fin.rev_rev]
    rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [toMetaFormula, BoundedFormula.realize_imp, Formula.realize_imp,
      ih₁ setAtom V hAtom hrn v hpref, ih₂ setAtom V hAtom hrn v hpref]
  | bAllNum bnd _ ih =>
    simp only [Formula.bAllNum_eq_allNum_imp, Formula.lt_eq_and_not_eq, Formula.and_eq_not_imp,
      Formula.not_eq_imp_bot, toMetaFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_bot, BoundedFormula.realize_bdEqual, realize_mLe_nat,
      realize_batToMetaTerm_nat, Formula.realize_allNum, Formula.realize_imp, Formula.realize_bot,
      Formula.realize_le, Formula.realize_eq]
    refine forall_congr' fun a => ?_
    have hcons : Fin.snoc (α := fun _ => ℕ) (revVec v) a = revVec (Fin.cons a v) :=
      (revVec_cons a v).symm
    have hpref' : ∀ i : Fin r, revVec (Fin.cons a v) ⟨i.1, by omega⟩ = pref i := fun i => by
      have h1 : revVec (Fin.cons a v) ⟨i.1, by omega⟩ =
          Fin.snoc (α := fun _ => ℕ) (revVec v) a
            (Fin.castSucc ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩) := by
        rw [hcons]; rfl
      rw [h1, Fin.snoc_castSucc]
      exact hpref i
    rw [hcons, ih setAtom V hAtom (Nat.le_succ_of_le hrn) (Fin.cons a v) hpref']
    have h0 : (fun i : Fin (_ + 1) =>
        (mv i.rev).realize (Sum.elim Empty.elim (revVec (Fin.cons a v)))) = Fin.cons a v := by
      ext i; simp [mv, revVec]
    rw [h0, BATerm.eval_var, BATerm.eval_weaken]
    rfl

private theorem realize_toMetaFormula_cut {S : Type} (neS : Nonempty S)
    (memRel : CutElem → S → Prop) {r n m : ℕ}
    (setAtom : ∀ {k : ℕ}, Fin m → MTerm k → MForm k)
    (pref : Fin r → MStar) (V : Fin m → S)
    (hAtom : ∀ {k : ℕ} (hk : r ≤ k) (j : Fin m) (t : MTerm k) (w : Fin k → CutElem) (x : CutElem),
      (∀ i : Fin r, (w ⟨i.1, by omega⟩).1 = pref i) →
      x.1 = t.realize (Sum.elim Empty.elim (fun i => (w i).1)) →
      ((setAtom j t).Realize Empty.elim (fun i => (w i).1) ↔ memRel x (V j)))
    {φ : Formula n m} (hσ : IsSigma1b0 φ) (hrn : r ≤ n) (v : Fin n → CutElem)
    (hpref : ∀ i : Fin r, (revVec v ⟨i.1, by omega⟩).1 = pref i) :
    (toMetaFormula setAtom φ).Realize Empty.elim (revVec (fun i => (v i).1)) ↔
      φ.Realize (mkCutStruct neS memRel) v V := by
  induction hσ with
  | eq t₁ t₂ =>
    simp only [toMetaFormula, BoundedFormula.realize_bdEqual, realize_batToMetaTerm_ms,
      Formula.realize_eq, mv, Term.realize, Sum.elim_inr, revVec, Fin.rev_rev,
      ← eval_bat_mkCutStruct neS memRel]
    exact Subtype.ext_iff.symm
  | le t₁ t₂ =>
    simp only [toMetaFormula, realize_mLe_ms, realize_batToMetaTerm_ms,
      Formula.realize_le, mv, Term.realize, Sum.elim_inr, revVec, Fin.rev_rev,
      ← eval_bat_mkCutStruct neS memRel]
    rfl
  | mem t j =>
    simp only [toMetaFormula, Formula.realize_mem, mkCutStruct]
    have hrv : (fun i => (revVec v i).1) = revVec (fun i => (v i).1) := rfl
    rw [← hrv]
    refine hAtom hrn j _ (revVec v) (t.eval (mkCutStruct neS memRel) v) hpref ?_
    rw [eval_bat_mkCutStruct, realize_batToMetaTerm_ms]
    congr 1; ext i; simp [mv, revVec]
  | bot => rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [toMetaFormula, BoundedFormula.realize_imp, Formula.realize_imp,
      ih₁ setAtom V hAtom hrn v hpref, ih₂ setAtom V hAtom hrn v hpref]
  | bAllNum bnd _ ih =>
    simp only [Formula.bAllNum_eq_allNum_imp, Formula.lt_eq_and_not_eq, Formula.and_eq_not_imp,
      Formula.not_eq_imp_bot, toMetaFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_bot, BoundedFormula.realize_bdEqual, realize_mLe_ms,
      realize_batToMetaTerm_ms, Formula.realize_allNum, Formula.realize_imp, Formula.realize_bot,
      Formula.realize_le, Formula.realize_eq, BATerm.eval_var, BATerm.eval_weaken]
    constructor
    · intro hall a ha
      let v' : Fin (_ + 1) → CutElem := Fin.cons a v
      have ha1 := hall a.1
      have hcons : Fin.snoc (α := fun _ => MStar) (revVec fun i => (v i).1) a.1 =
          revVec (fun i => (v' i).1) := by
        rw [← revVec_cons]; congr 1; ext i; refine Fin.cases rfl (fun _ => rfl) i
      have hpref' : ∀ i : Fin r, (revVec v' ⟨i.1, by omega⟩).1 = pref i := fun i => by
        have h1 : (revVec v' ⟨i.1, by omega⟩).1 =
            Fin.snoc (α := fun _ => MStar) (revVec fun j => (v j).1) a.1
              (Fin.castSucc ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩) := by
          rw [hcons]; rfl
        rw [h1, Fin.snoc_castSucc]
        exact hpref i
      rw [hcons, ih setAtom V hAtom (Nat.le_succ_of_le hrn) v' hpref'] at ha1
      apply ha1
      intro hlt
      apply ha
      intro hle hne
      have h0 : (fun i : Fin (_ + 1) =>
          (mv i.rev).realize (Sum.elim Empty.elim (revVec fun j => (v' j).1))) =
          Fin.cons a.1 (fun i => (v i).1) := by
        ext i; refine Fin.cases (by simp [mv, revVec, v']) (fun j => by simp [mv, revVec, v']) i
      have ha0 : (mv (Fin.rev 0)).realize (Sum.elim Empty.elim (revVec fun j => (v' j).1)) = a.1 :=
        by simp [mv, revVec, v']
      have hlt' : msLe a.1 (bnd.eval (mkCutStruct neS memRel) v).1 →
          (a.1 = (bnd.eval (mkCutStruct neS memRel) v).1 → False) → False := by
        simpa only [ha0, h0, BATerm.eval_var, BATerm.eval_weaken, ← eval_bat_mkCutStruct neS memRel]
          using hlt
      exact hlt' hle (fun heq => hne (Subtype.ext heq))
    · intro hall a hlt
      have h0 : (fun i : Fin (_ + 1) =>
          (mv i.rev).realize (Sum.elim Empty.elim (Fin.snoc (revVec fun i => (v i).1) a))) =
          Fin.cons a (fun i => (v i).1) := by
        rw [← revVec_cons]
        ext i; simp [mv, revVec]
      have ha0 : (mv (Fin.rev 0)).realize
          (Sum.elim Empty.elim (Fin.snoc (revVec fun i => (v i).1) a)) = a := by
        rw [← revVec_cons]; simp [mv, revVec]
      have hlt' : (msLe a (bnd.eval (mkCutStruct neS memRel) v).1 →
          (a = (bnd.eval (mkCutStruct neS memRel) v).1 → False) → False) → False := by
        simpa only [ha0, h0, BATerm.eval_var, BATerm.eval_weaken, ← eval_bat_mkCutStruct neS memRel]
          using hlt
      have hnot : msLe a (bnd.eval (mkCutStruct neS memRel) v).1 ∧
          a ≠ (bnd.eval (mkCutStruct neS memRel) v).1 := by
        by_contra h
        exact hlt' fun hle hne => h ⟨hle, hne⟩
      let aCut : CutElem := ⟨a, cut_downward hnot.1⟩
      let v' : Fin (_ + 1) → CutElem := Fin.cons aCut v
      have hcons : Fin.snoc (α := fun _ => MStar) (revVec fun i => (v i).1) a =
          revVec (fun i => (v' i).1) := by
        rw [← revVec_cons]; congr 1; ext i; refine Fin.cases rfl (fun _ => rfl) i
      have hpref' : ∀ i : Fin r, (revVec v' ⟨i.1, by omega⟩).1 = pref i := fun i => by
        have h1 : (revVec v' ⟨i.1, by omega⟩).1 =
            Fin.snoc (α := fun _ => MStar) (revVec fun j => (v j).1) a
              (Fin.castSucc ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩) := by
          rw [hcons]; rfl
        rw [h1, Fin.snoc_castSucc]
        exact hpref i
      rw [hcons, ih setAtom V hAtom (Nat.le_succ_of_le hrn) v' hpref']
      exact hall aCut (fun himp => himp hnot.1 (fun heq => hnot.2 (congrArg Subtype.val heq)))

/-- Every structure on `CutElem` with `MStar`-restricted arithmetic satisfies `BASIC`. -/
theorem cut_models_BASIC {S : Type} (neS : Nonempty S) (memRel : CutElem → S → Prop) :
    (mkCutStruct neS memRel).Models BASIC := by
  let M := mkCutStruct neS memRel
  have htr : ∀ {n : ℕ} (φ : Formula n 0), IsSigma1b0 φ →
      (∀ v : Fin n → ℕ, φ.Realize StdModel v Fin.elim0) →
      ∀ v : Fin n → CutElem, φ.Realize M v Fin.elim0 := by
    intro n φ hσ hNat v
    let noAtom : ∀ {k : ℕ}, Fin 0 → MTerm k → MForm k := fun j => Fin.elim0 j
    have hMetaNat : ∀ w : Fin n → ℕ, (toMetaFormula noAtom φ).Realize Empty.elim w := by
      intro w
      have hw : w = revVec (revVec w) := by ext i; simp [revVec]
      rw [hw]
      exact (realize_toMetaFormula_nat (r := 0) noAtom Fin.elim0 Fin.elim0
        (fun _ j => Fin.elim0 j) hσ (Nat.zero_le n) (revVec w) (fun i => Fin.elim0 i)).mpr
        (hNat (revVec w))
    have hMetaMs := transfer_univ (toMetaFormula noAtom φ) hMetaNat (revVec fun i => (v i).1)
    exact (realize_toMetaFormula_cut neS memRel (r := 0) noAtom Fin.elim0 Fin.elim0
      (fun _ j => Fin.elim0 j) hσ (Nat.zero_le n) v (fun i => Fin.elim0 i)).mp hMetaMs
  intro σ hσ
  have hStd := stdModel_models_BASIC σ hσ
  obtain ⟨k, φ, hφ, rfl⟩ := basic_is_closure_sigma1b0 hσ
  rw [Formula.realize_closure] at hStd ⊢
  intro v V
  rw [Subsingleton.elim V Fin.elim0]
  exact htr φ hφ (fun w => hStd w Fin.elim0) v

/-- Transfer of `compFormula` via `msOracle 0`: for every `e, t : CutElem` and any set `W` whose
membership on `CutElem` matches `msOracle 0 (msPair t.1 (msPair e.1 y.1))`, `compFormula` holds
for `(e, t, W)`. -/
theorem cut_oracle0_comp {S : Type} (neS : Nonempty S) (memRel : CutElem → S → Prop)
    (e t : CutElem) (W : S)
    (hW : ∀ y : CutElem, memRel y W ↔ msOracle 0 (msPair t.1 (msPair e.1 y.1))) :
    compFormula.Realize (mkCutStruct neS memRel) ![e, t] ![W] := by
  -- In `compFormula : Formula 2 1`, var `0 = e` and var `1 = t`.
  -- Under `revVec`, index `0` is `t` and index `1` is `e`.
  let setAtom : ∀ {k : ℕ}, Fin 1 → MTerm k → MForm k := fun {k} _ u =>
    if h : 2 ≤ k then
      BoundedFormula.rel (MetaRel.oracle 0)
        ![mPair (mv ⟨0, by omega⟩) (mPair (mv ⟨1, by omega⟩) u)]
    else ⊥
  have hNat : ∀ w : Fin 2 → ℕ, (toMetaFormula setAtom compFormula).Realize Empty.elim w := by
    intro w
    have hw : w = revVec (revVec w) := by ext i; simp [revVec]
    rw [hw]
    let e0 := revVec w 0
    let t0 := revVec w 1
    have hcomp : compFormula.Realize StdModel (revVec w) ![stdCompSet e0 t0] := by
      have hvec : revVec w = ![e0, t0] := by
        ext i; refine Fin.cases rfl (Fin.cases rfl fun j => Fin.elim0 j) i
      rw [hvec]
      exact stdModel_comp_stdCompSet e0 t0
    refine (realize_toMetaFormula_nat (r := 2) setAtom w ![stdCompSet e0 t0] ?_
      isSigma1b0_compFormula le_rfl (revVec w) (fun i => by simp [revVec])).mpr hcomp
    intro k hk j u v hv
    simp only [setAtom, dite_eq_left_of_eq_true (eq_true hk)]
    change stdOracles 0
      ((mPair (mv ⟨0, by omega⟩) (mPair (mv ⟨1, by omega⟩) u)).realize (Sum.elim Empty.elim v)) ↔ _
    simp only [realize_mPair_nat, realize_mv_nat]
    have h0 : v ⟨0, by omega⟩ = t0 := hv (0 : Fin 2)
    have h1 : v ⟨1, by omega⟩ = e0 := hv (1 : Fin 2)
    rw [h0, h1, Fin.eq_zero j]
    exact stdOracles_zero_iff e0 t0 _
  have hMs := transfer_univ (toMetaFormula setAtom compFormula) hNat (revVec fun i => (![e, t] i).1)
  refine (realize_toMetaFormula_cut neS memRel (r := 2) setAtom
    (revVec fun i => (![e, t] i).1) ![W] ?_
    isSigma1b0_compFormula le_rfl ![e, t] (fun i => rfl)).mp hMs
  intro k hk j u v x hv hx
  simp only [setAtom, dite_eq_left_of_eq_true (eq_true hk), BoundedFormula.Realize]
  have hrel : Structure.RelMap (L := LMeta) (MetaRel.oracle 0)
      (fun i : Fin 1 =>
        (![mPair (mv ⟨0, by omega⟩) (mPair (mv ⟨1, by omega⟩) u)] i).realize
          (Sum.elim Empty.elim fun a => (v a).1)) ↔
      msOracle 0 (msPair t.1 (msPair e.1 x.1)) := by
    have harg : (fun i : Fin 1 =>
        (![mPair (mv ⟨0, by omega⟩) (mPair (mv ⟨1, by omega⟩) u)] i).realize
          (Sum.elim Empty.elim fun a => (v a).1)) =
        ![msPair t.1 (msPair e.1 x.1)] := by
      ext i; refine Fin.cases ?_ (fun a => Fin.elim0 a) i
      simp only [Matrix.cons_val_zero, realize_mPair_ms, realize_mv_ms]
      have h0 : (v ⟨0, by omega⟩).1 = t.1 := hv (0 : Fin 2)
      have h1 : (v ⟨1, by omega⟩).1 = e.1 := hv (1 : Fin 2)
      rw [h0, h1, ← hx]
    rw [harg]; rfl
  rw [hrel, Fin.eq_zero j]
  exact (hW x).symm

/-- Transfer of any $\forall\tilde\Sigma^{1,b}_1(\mathbb{N})$ body `ψ : Formula r k` via
`msOracle (oracleIdxOf ψ)`. -/
theorem cut_oracle_forallSigmaTilde1b1 {S : Type} (neS : Nonempty S)
    (memRel : CutElem → S → Prop) {r m : ℕ} (ψ : Formula r m) (hσ : IsSigma1b0 ψ)
    (hsat : ∀ v : Fin r → ℕ, ∃ V : Fin m → BddSet, ψ.Realize StdModel v V)
    (v : Fin r → CutElem) (V : Fin m → S)
    (hV : ∀ (j : Fin m) (y : CutElem),
      memRel y (V j) ↔
        msOracle (oracleIdxOf ψ)
          (msPair (msNat j.1) (msPair (msPackTuple (fun i => (v i).1)) y.1))) :
    ψ.Realize (mkCutStruct neS memRel) v V := by
  let idx := oracleIdxOf ψ
  let setAtom : ∀ {k : ℕ}, Fin m → MTerm k → MForm k := fun {k} j u =>
    if h : r ≤ k then
      let outerTs : Fin r → MTerm k := fun i => mv ⟨i.rev.1, by omega⟩
      BoundedFormula.rel (MetaRel.oracle idx)
        ![mPair (mnat j.1) (mPair (metaPackTuple outerTs) u)]
    else ⊥
  have hNat : ∀ w : Fin r → ℕ, (toMetaFormula setAtom ψ).Realize Empty.elim w := by
    intro w
    have hw : w = revVec (revVec w) := by ext i; simp [revVec]
    rw [hw]
    obtain ⟨V0, hV0real, hV0iff⟩ := exists_skolem_stdOracles ψ hσ hsat (revVec w)
    refine (realize_toMetaFormula_nat (r := r) setAtom w V0 ?_ hσ le_rfl (revVec w)
      (fun i => by simp [revVec])).mpr hV0real
    intro k hk j u uvec huvec
    simp only [setAtom, dite_eq_left_of_eq_true (eq_true hk)]
    change stdOracles idx
      ((mPair (mnat j.1)
        (mPair (metaPackTuple fun i : Fin r => mv ⟨i.rev.1, by omega⟩) u)).realize
        (Sum.elim Empty.elim uvec)) ↔ _
    simp only [realize_mPair_nat, realize_mnat_nat, realize_metaPackTuple_nat]
    have hpack : (fun i : Fin r =>
        (mv (k := k) ⟨i.rev.1, by omega⟩).realize (Sum.elim Empty.elim uvec)) = revVec w := by
      ext i
      simp only [realize_mv_nat]
      exact huvec i.rev
    rw [hpack]
    exact hV0iff j _
  have hMs := transfer_univ (toMetaFormula setAtom ψ) hNat (revVec fun i => (v i).1)
  refine (realize_toMetaFormula_cut neS memRel (r := r) setAtom
    (revVec fun i => (v i).1) V ?_ hσ le_rfl v (fun _ => rfl)).mp hMs
  intro k hk j u uvec x huvec hx
  simp only [setAtom, dite_eq_left_of_eq_true (eq_true hk), BoundedFormula.Realize]
  have hrel : Structure.RelMap (L := LMeta) (MetaRel.oracle idx)
      (fun i : Fin 1 =>
        (![mPair (mnat j.1)
          (mPair (metaPackTuple fun a : Fin r => mv (k := k) ⟨a.rev.1, by omega⟩) u)] i).realize
          (Sum.elim Empty.elim fun a => (uvec a).1)) ↔
      msOracle idx (msPair (msNat j.1) (msPair (msPackTuple fun a => (v a).1) x.1)) := by
    have harg : (fun i : Fin 1 =>
        (![mPair (mnat j.1)
          (mPair (metaPackTuple fun a : Fin r => mv (k := k) ⟨a.rev.1, by omega⟩) u)] i).realize
          (Sum.elim Empty.elim fun a => (uvec a).1)) =
        ![msPair (msNat j.1) (msPair (msPackTuple fun a => (v a).1) x.1)] := by
      ext i; refine Fin.cases ?_ (fun a => Fin.elim0 a) i
      simp only [Matrix.cons_val_zero, realize_mPair_ms, realize_mnat_ms, realize_metaPackTuple_ms]
      have hpack : (fun a : Fin r =>
          (mv (k := k) ⟨a.rev.1, by omega⟩).realize
            (Sum.elim Empty.elim fun b => (uvec b).1)) = fun a => (v a).1 := by
        ext a
        simp only [realize_mv_ms]
        have h1 := huvec a.rev
        simpa [revVec] using h1
      rw [hpack, ← hx]
    rw [harg]; rfl
  rw [hrel]
  exact (hV j x).symm

end Papers.arxiv_2504_03320
