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

public import Papers.arxiv_2504_03320.NonstandardTransfer
import Mathlib.Tactic.Linarith

/-!
# Transfer of PHP forcing, switching, binary search, and `TreeRep` to `MStar`

Using elementary transfer (`transfer_univ`) from `ℕ_meta` to `MStar`, this module establishes:
1. Pairing injectivity and basic partial-matching / PHP-tree properties on `MStar`.
2. The four forcing extension steps `(G1)` pigeon matching, `(G2)` tree decision,
   `(G3)` switching-lemma families (`msSwitchMatch` / `msSwitchTree` / `msSwitchFam`),
   and `(G4)` binary-search induction (`msBinSearchMatch` / `msBinSearchWit`).
3. Every structural elimination rule for `msTreeRep` needed by the generic Truth Lemma.
-/

public section

namespace Papers.arxiv_2504_03320

open FirstOrder FirstOrder.Language

/-! ## Local `LMeta` term/formula builders and realization helpers -/

private def mMatchEmpty {k : ℕ} (m : MTerm k) : MTerm k :=
  Term.func MetaFunc.matchEmpty ![m]
private def mMatchCard {k : ℕ} (m r : MTerm k) : MTerm k :=
  Term.func MetaFunc.matchCard ![m, r]
private def mTreeDepth {k : ℕ} (m t : MTerm k) : MTerm k :=
  Term.func MetaFunc.treeDepth ![m, t]
private def mExtPigeonMatch {k : ℕ} (m r p : MTerm k) : MTerm k :=
  Term.func MetaFunc.extPigeonMatch ![m, r, p]
private def mExtPigeonHole {k : ℕ} (m r p : MTerm k) : MTerm k :=
  Term.func MetaFunc.extPigeonHole ![m, r, p]
private def mDecideTreeMatch {k : ℕ} (m t r : MTerm k) : MTerm k :=
  Term.func MetaFunc.decideTreeMatch ![m, t, r]
private def mDecideTreeVal {k : ℕ} (m t r : MTerm k) : MTerm k :=
  Term.func MetaFunc.decideTreeVal ![m, t, r]
private def mFamGet {k : ℕ} (m z f i : MTerm k) : MTerm k :=
  Term.func MetaFunc.famGet ![m, z, f, i]
private def mBinSearchMatch {k : ℕ} (m z d f r : MTerm k) : MTerm k :=
  Term.func MetaFunc.binSearchMatch ![m, z, d, f, r]
private def mBinSearchWit {k : ℕ} (m z d f r : MTerm k) : MTerm k :=
  Term.func MetaFunc.binSearchWit ![m, z, d, f, r]
private def mSwitchMatch {ar k : ℕ} (φ : RelFormula ar) (kk C₀ : ℕ)
    (n r₀ : MTerm k) : MTerm k :=
  Term.func (MetaFunc.switchMatch φ kk C₀) ![n, r₀]

private def mOracle {k : ℕ} (idx : ℕ) (x : MTerm k) : MForm k :=
  BoundedFormula.rel (MetaRel.oracle idx) ![x]
private def mIsMatch {k : ℕ} (m r : MTerm k) : MForm k :=
  BoundedFormula.rel MetaRel.isMatch ![m, r]
private def mIsTree {k : ℕ} (m t : MTerm k) : MForm k :=
  BoundedFormula.rel MetaRel.isTree ![m, t]
private def mMatchExt {k : ℕ} (m r₁ r₂ : MTerm k) : MForm k :=
  BoundedFormula.rel MetaRel.matchExt ![m, r₁, r₂]
private def mMatchEdge {k : ℕ} (m r p h : MTerm k) : MForm k :=
  BoundedFormula.rel MetaRel.matchEdge ![m, r, p, h]
private def mTreeReaches {k : ℕ} (m t r b : MTerm k) : MForm k :=
  BoundedFormula.rel MetaRel.treeReaches ![m, t, r, b]
private def mIsFam {k : ℕ} (m z d f : MTerm k) : MForm k :=
  BoundedFormula.rel MetaRel.isFam ![m, z, d, f]
private def mTreeRep {ar k : ℕ} (φ : RelFormula ar) (m d r T : MTerm k)
    (w : Fin ar → MTerm k) : MForm k :=
  BoundedFormula.rel (MetaRel.treeRep φ) (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T w))))

private theorem realize_cons_vec {ar k : ℕ} {M : Type*} [LMeta.Structure M]
    (a : MTerm k) (w : Fin ar → MTerm k) (v : Fin k → M) :
    (fun i : Fin (ar + 1) =>
      (Fin.cons (α := fun _ => MTerm k) a w i).realize (Sum.elim Empty.elim v)) =
      Fin.cons (a.realize (Sum.elim Empty.elim v))
        (fun i : Fin ar => (w i).realize (Sum.elim Empty.elim v)) := by
  ext i; refine Fin.cases rfl (fun _ => rfl) i

private theorem cons_val_1 {α : Type*} {n : ℕ} (a b : α) (w : Fin n → α) :
    (Fin.cons a (Fin.cons b w) : Fin (n + 2) → α) 1 = b := rfl
private theorem cons_val_2 {α : Type*} {n : ℕ} (a b c : α) (w : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c w)) : Fin (n + 3) → α) 2 = c := rfl
private theorem cons_val_3 {α : Type*} {n : ℕ} (a b c d : α) (w : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d w))) : Fin (n + 4) → α) 3 = d := rfl
private theorem cons_val_4 {α : Type*} {n : ℕ} (a b c d e : α) (w : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e w)))) : Fin (n + 5) → α) 4 = e :=
  rfl
private theorem cons_val_5 {α : Type*} {n : ℕ} (a b c d e f : α) (w : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e (Fin.cons f w))))) :
      Fin (n + 6) → α) 5 = f := rfl
private theorem cons_val_6 {α : Type*} {n : ℕ} (a b c d e f g : α) (w : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e (Fin.cons f (Fin.cons g w)))))) :
      Fin (n + 7) → α) 6 = g := rfl

private theorem realize_mMatchEmpty_ms {k : ℕ} (m : MTerm k) (v : Fin k → MStar) :
    (mMatchEmpty m).realize (Sum.elim Empty.elim v) =
      msMatchEmpty (m.realize (Sum.elim Empty.elim v)) :=
  realize_fun1_ms MetaFunc.matchEmpty m v

private theorem realize_mMatchCard_ms {k : ℕ} (m r : MTerm k) (v : Fin k → MStar) :
    (mMatchCard m r).realize (Sum.elim Empty.elim v) =
      msMatchCard (m.realize (Sum.elim Empty.elim v)) (r.realize (Sum.elim Empty.elim v)) :=
  realize_fun2_ms MetaFunc.matchCard m r v

private theorem realize_mTreeDepth_ms {k : ℕ} (m t : MTerm k) (v : Fin k → MStar) :
    (mTreeDepth m t).realize (Sum.elim Empty.elim v) =
      msTreeDepth (m.realize (Sum.elim Empty.elim v)) (t.realize (Sum.elim Empty.elim v)) :=
  realize_fun2_ms MetaFunc.treeDepth m t v

private theorem realize_mExtPigeonMatch_ms {k : ℕ} (m r p : MTerm k) (v : Fin k → MStar) :
    (mExtPigeonMatch m r p).realize (Sum.elim Empty.elim v) =
      msExtPigeonMatch (m.realize (Sum.elim Empty.elim v))
        (r.realize (Sum.elim Empty.elim v)) (p.realize (Sum.elim Empty.elim v)) :=
  realize_fun3_ms MetaFunc.extPigeonMatch m r p v

private theorem realize_mExtPigeonHole_ms {k : ℕ} (m r p : MTerm k) (v : Fin k → MStar) :
    (mExtPigeonHole m r p).realize (Sum.elim Empty.elim v) =
      msExtPigeonHole (m.realize (Sum.elim Empty.elim v))
        (r.realize (Sum.elim Empty.elim v)) (p.realize (Sum.elim Empty.elim v)) :=
  realize_fun3_ms MetaFunc.extPigeonHole m r p v

private theorem realize_mDecideTreeMatch_ms {k : ℕ} (m t r : MTerm k) (v : Fin k → MStar) :
    (mDecideTreeMatch m t r).realize (Sum.elim Empty.elim v) =
      msDecideTreeMatch (m.realize (Sum.elim Empty.elim v))
        (t.realize (Sum.elim Empty.elim v)) (r.realize (Sum.elim Empty.elim v)) :=
  realize_fun3_ms MetaFunc.decideTreeMatch m t r v

private theorem realize_mDecideTreeVal_ms {k : ℕ} (m t r : MTerm k) (v : Fin k → MStar) :
    (mDecideTreeVal m t r).realize (Sum.elim Empty.elim v) =
      msDecideTreeVal (m.realize (Sum.elim Empty.elim v))
        (t.realize (Sum.elim Empty.elim v)) (r.realize (Sum.elim Empty.elim v)) :=
  realize_fun3_ms MetaFunc.decideTreeVal m t r v

private theorem realize_mFamGet_ms {k : ℕ} (m z f i : MTerm k) (v : Fin k → MStar) :
    (mFamGet m z f i).realize (Sum.elim Empty.elim v) =
      msFamGet (m.realize (Sum.elim Empty.elim v)) (z.realize (Sum.elim Empty.elim v))
        (f.realize (Sum.elim Empty.elim v)) (i.realize (Sum.elim Empty.elim v)) :=
  realize_fun4_ms MetaFunc.famGet m z f i v

private theorem realize_mBinSearchMatch_ms {k : ℕ} (m z d f r : MTerm k) (v : Fin k → MStar) :
    (mBinSearchMatch m z d f r).realize (Sum.elim Empty.elim v) =
      msBinSearchMatch (m.realize (Sum.elim Empty.elim v)) (z.realize (Sum.elim Empty.elim v))
        (d.realize (Sum.elim Empty.elim v)) (f.realize (Sum.elim Empty.elim v))
        (r.realize (Sum.elim Empty.elim v)) :=
  realize_fun5_ms MetaFunc.binSearchMatch m z d f r v

private theorem realize_mBinSearchWit_ms {k : ℕ} (m z d f r : MTerm k) (v : Fin k → MStar) :
    (mBinSearchWit m z d f r).realize (Sum.elim Empty.elim v) =
      msBinSearchWit (m.realize (Sum.elim Empty.elim v)) (z.realize (Sum.elim Empty.elim v))
        (d.realize (Sum.elim Empty.elim v)) (f.realize (Sum.elim Empty.elim v))
        (r.realize (Sum.elim Empty.elim v)) :=
  realize_fun5_ms MetaFunc.binSearchWit m z d f r v

private theorem realize_mSwitchMatch_ms {ar k : ℕ} (φ : RelFormula ar) (kk C₀ : ℕ)
    (n r₀ : MTerm k) (v : Fin k → MStar) :
    (mSwitchMatch φ kk C₀ n r₀).realize (Sum.elim Empty.elim v) =
      msSwitchMatch φ kk C₀ (n.realize (Sum.elim Empty.elim v))
        (r₀.realize (Sum.elim Empty.elim v)) :=
  realize_fun2_ms (MetaFunc.switchMatch φ kk C₀) n r₀ v

private theorem realize_mOracle_ms {k : ℕ} (idx : ℕ) (x : MTerm k) (v : Fin k → MStar) :
    (mOracle idx x).Realize Empty.elim v ↔ msOracle idx (x.realize (Sum.elim Empty.elim v)) := by
  simp only [mOracle, BoundedFormula.Realize]
  exact iff_of_eq (congrArg (Structure.RelMap (L := LMeta) (MetaRel.oracle idx)) (vec1_eq _))

private theorem realize_mIsMatch_ms {k : ℕ} (m r : MTerm k) (v : Fin k → MStar) :
    (mIsMatch m r).Realize Empty.elim v ↔
      msIsMatch (m.realize (Sum.elim Empty.elim v)) (r.realize (Sum.elim Empty.elim v)) :=
  realize_rel2_ms MetaRel.isMatch m r v

private theorem realize_mIsTree_ms {k : ℕ} (m t : MTerm k) (v : Fin k → MStar) :
    (mIsTree m t).Realize Empty.elim v ↔
      msIsTree (m.realize (Sum.elim Empty.elim v)) (t.realize (Sum.elim Empty.elim v)) :=
  realize_rel2_ms MetaRel.isTree m t v

private theorem realize_mMatchExt_ms {k : ℕ} (m r₁ r₂ : MTerm k) (v : Fin k → MStar) :
    (mMatchExt m r₁ r₂).Realize Empty.elim v ↔
      msMatchExt (m.realize (Sum.elim Empty.elim v))
        (r₁.realize (Sum.elim Empty.elim v)) (r₂.realize (Sum.elim Empty.elim v)) :=
  realize_rel3_ms MetaRel.matchExt m r₁ r₂ v

private theorem realize_mMatchEdge_ms {k : ℕ} (m r p h : MTerm k) (v : Fin k → MStar) :
    (mMatchEdge m r p h).Realize Empty.elim v ↔
      msMatchEdge (m.realize (Sum.elim Empty.elim v)) (r.realize (Sum.elim Empty.elim v))
        (p.realize (Sum.elim Empty.elim v)) (h.realize (Sum.elim Empty.elim v)) :=
  realize_rel4_ms MetaRel.matchEdge m r p h v

private theorem realize_mTreeReaches_ms {k : ℕ} (m t r b : MTerm k) (v : Fin k → MStar) :
    (mTreeReaches m t r b).Realize Empty.elim v ↔
      msTreeReaches (m.realize (Sum.elim Empty.elim v)) (t.realize (Sum.elim Empty.elim v))
        (r.realize (Sum.elim Empty.elim v)) (b.realize (Sum.elim Empty.elim v)) :=
  realize_rel4_ms MetaRel.treeReaches m t r b v

private theorem realize_mIsFam_ms {k : ℕ} (m z d f : MTerm k) (v : Fin k → MStar) :
    (mIsFam m z d f).Realize Empty.elim v ↔
      msIsFam (m.realize (Sum.elim Empty.elim v)) (z.realize (Sum.elim Empty.elim v))
        (d.realize (Sum.elim Empty.elim v)) (f.realize (Sum.elim Empty.elim v)) :=
  realize_rel4_ms MetaRel.isFam m z d f v

private theorem realize_mTreeRep_ms {ar k : ℕ} (φ : RelFormula ar) (m d r T : MTerm k)
    (w : Fin ar → MTerm k) (v : Fin k → MStar) :
    (mTreeRep φ m d r T w).Realize Empty.elim v ↔
      msTreeRep φ (m.realize (Sum.elim Empty.elim v)) (d.realize (Sum.elim Empty.elim v))
        (r.realize (Sum.elim Empty.elim v)) (T.realize (Sum.elim Empty.elim v))
        (fun i => (w i).realize (Sum.elim Empty.elim v)) := by
  simp only [mTreeRep, BoundedFormula.Realize, msTreeRep_iff, realize_cons_vec]

private theorem realize_mTreeRep_nat {ar k : ℕ} (φ : RelFormula ar) (m d r T : MTerm k)
    (w : Fin ar → MTerm k) (v : Fin k → ℕ) :
    (mTreeRep φ m d r T w).Realize Empty.elim v ↔
      isMatchCode (m.realize (Sum.elim Empty.elim v)) (r.realize (Sum.elim Empty.elim v)) ∧
      isTreeCode (m.realize (Sum.elim Empty.elim v)) (T.realize (Sum.elim Empty.elim v)) ∧
      TreeRep (d.realize (Sum.elim Empty.elim v)) φ (m.realize (Sum.elim Empty.elim v))
        stdOracles
        (decMatch (m.realize (Sum.elim Empty.elim v)) (r.realize (Sum.elim Empty.elim v)))
        (fun i => (w i).realize (Sum.elim Empty.elim v))
        (decTree (m.realize (Sum.elim Empty.elim v)) (T.realize (Sum.elim Empty.elim v))) :=
  Iff.rfl

/-! ## Pairing injectivity and basic matching/tree laws on `MStar` -/

theorem msPair_injective {a b c d : MStar} (h : msPair a b = msPair c d) : a = c ∧ b = d := by
  have ht := transfer_univ (k := 4)
    ((mPair (mv 0) (mv 1) =' mPair (mv 2) (mv 3)) ⟹ ((mv 0 =' mv 2) ⊓ (mv 1 =' mv 3)))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdEqual, realize_mPair_nat, realize_mv_nat]
      exact cantorPair_injective) ![a, b, c, d]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    realize_mPair_ms, realize_mv_ms] at ht
  exact ht h

theorem ms_empty_match (m : MStar) :
    msIsMatch m (msMatchEmpty m) ∧ msMatchCard m (msMatchEmpty m) = msZero := by
  have ht := transfer_univ (k := 1)
    (mIsMatch (mv 0) (mMatchEmpty (mv 0)) ⊓ (mMatchCard (mv 0) (mMatchEmpty (mv 0)) =' m0))
    (fun v => by
      simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_m0_nat]
      refine ⟨⟨PMatch.empty, rfl⟩, ?_⟩
      change (decMatch (v 0) (encMatch ⟨v 0, PMatch.empty⟩)).card = 0
      rw [decMatch_encMatch]; simp [PMatch.card_eq, PMatch.dom_eq, PMatch.empty_toFun]) ![m]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_mIsMatch_ms,
    realize_mMatchCard_ms, realize_mMatchEmpty_ms, realize_m0_ms, realize_mv_ms] at ht
  exact ht

theorem ms_matchExt_refl {m r : MStar} (hr : msIsMatch m r) : msMatchExt m r r := by
  have ht := transfer_univ (k := 2)
    (mIsMatch (mv 0) (mv 1) ⟹ mMatchExt (mv 0) (mv 1) (mv 1))
    (fun v hv => ⟨hv, hv, PMatch.Extends.refl _⟩) ![m, r]
  simp only [BoundedFormula.realize_imp, realize_mIsMatch_ms, realize_mMatchExt_ms,
    realize_mv_ms] at ht
  exact ht hr

theorem ms_matchExt_trans {m r₁ r₂ r₃ : MStar}
    (h₂ : msMatchExt m r₃ r₂) (h₁ : msMatchExt m r₂ r₁) : msMatchExt m r₃ r₁ := by
  have ht := transfer_univ (k := 4)
    (mMatchExt (mv 0) (mv 3) (mv 2) ⟹ mMatchExt (mv 0) (mv 2) (mv 1) ⟹
      mMatchExt (mv 0) (mv 3) (mv 1))
    (fun v h2 h1 => ⟨h2.1, h1.2.1, h2.2.2.trans h1.2.2⟩) ![m, r₁, r₂, r₃]
  simp only [BoundedFormula.realize_imp, realize_mMatchExt_ms, realize_mv_ms] at ht
  exact ht h₂ h₁

theorem ms_matchEdge_mono {m r₁ r₂ p h : MStar}
    (hext : msMatchExt m r₂ r₁) (he : msMatchEdge m r₁ p h) : msMatchEdge m r₂ p h := by
  have ht := transfer_univ (k := 5)
    (mMatchExt (mv 0) (mv 2) (mv 1) ⟹ mMatchEdge (mv 0) (mv 1) (mv 3) (mv 4) ⟹
      mMatchEdge (mv 0) (mv 2) (mv 3) (mv 4))
    (fun v h21 h1 => ⟨h21.1, by
      rcases h1.2 with ⟨hp, hh, hto⟩
      exact ⟨hp, hh, h21.2.2 _ _ hto⟩⟩) ![m, r₁, r₂, p, h]
  simp only [BoundedFormula.realize_imp, realize_mMatchExt_ms, realize_mMatchEdge_ms,
    realize_mv_ms] at ht
  exact ht hext he

theorem ms_matchEdge_single {m r p h₁ h₂ : MStar}
    (he₁ : msMatchEdge m r p h₁) (he₂ : msMatchEdge m r p h₂) : h₁ = h₂ := by
  have ht := transfer_univ (k := 5)
    (mMatchEdge (mv 0) (mv 1) (mv 2) (mv 3) ⟹ mMatchEdge (mv 0) (mv 1) (mv 2) (mv 4) ⟹
      (mv 3 =' mv 4))
    (fun v h1 h2 => by
      rcases h1.2 with ⟨hp1, hh1, hto1⟩
      rcases h2.2 with ⟨hp2, hh2, hto2⟩
      have heq : (some ⟨v 3, hh1⟩ : Option (Fin (v 0))) = some ⟨v 4, hh2⟩ := hto1.symm.trans hto2
      exact congrArg Fin.val (Option.some.inj heq)) ![m, r, p, h₁, h₂]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_mMatchEdge_ms,
    realize_mv_ms] at ht
  exact ht he₁ he₂

theorem ms_matchEdge_inj {m r p₁ p₂ h : MStar}
    (he₁ : msMatchEdge m r p₁ h) (he₂ : msMatchEdge m r p₂ h) : p₁ = p₂ := by
  have ht := transfer_univ (k := 5)
    (mMatchEdge (mv 0) (mv 1) (mv 2) (mv 4) ⟹ mMatchEdge (mv 0) (mv 1) (mv 3) (mv 4) ⟹
      (mv 2 =' mv 3))
    (fun v h1 h2 => by
      rcases h1.2 with ⟨hp1, hh1, hto1⟩
      rcases h2.2 with ⟨hp2, hh2, hto2⟩
      exact congrArg Fin.val ((decMatch (v 0) (v 1)).inj _ _ _ hto1 hto2)) ![m, r, p₁, p₂, h]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_mMatchEdge_ms,
    realize_mv_ms] at ht
  exact ht he₁ he₂

theorem ms_matchEdge_bounds {m r p h : MStar} (he : msMatchEdge m r p h) :
    msLt p (msAdd m msOne) ∧ msLt h m := by
  have ht := transfer_univ (k := 4)
    (mMatchEdge (mv 0) (mv 1) (mv 2) (mv 3) ⟹
      (mLt (mv 2) (mAdd (mv 0) m1) ⊓ mLt (mv 3) (mv 0)))
    (fun v hv => by
      simp only [BoundedFormula.realize_inf, realize_mLt_nat, realize_mAdd_nat, realize_m1_nat,
        realize_mv_nat]
      rcases hv.2 with ⟨hp, hh, _⟩
      exact ⟨hp, hh⟩) ![m, r, p, h]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mMatchEdge_ms,
    realize_mLt_ms, realize_mAdd_ms, realize_m1_ms, realize_mv_ms] at ht
  exact ht he

theorem ms_treeReaches_mono {m t r₁ r₂ b : MStar}
    (hext : msMatchExt m r₂ r₁) (hr : msTreeReaches m t r₁ b) : msTreeReaches m t r₂ b := by
  have ht := transfer_univ (k := 5)
    (mMatchExt (mv 0) (mv 3) (mv 2) ⟹ mTreeReaches (mv 0) (mv 1) (mv 2) (mv 4) ⟹
      mTreeReaches (mv 0) (mv 1) (mv 3) (mv 4))
    (fun v h32 h1 => ⟨h1.1, h32.1, h1.2.2.1, h1.2.2.2.mono h32.2.2⟩) ![m, t, r₁, r₂, b]
  simp only [BoundedFormula.realize_imp, realize_mMatchExt_ms, realize_mTreeReaches_ms,
    realize_mv_ms] at ht
  exact ht hext hr

theorem ms_treeReaches_unique {m t r b₁ b₂ : MStar}
    (h₁ : msTreeReaches m t r b₁) (h₂ : msTreeReaches m t r b₂) : b₁ = b₂ := by
  have ht := transfer_univ (k := 5)
    (mTreeReaches (mv 0) (mv 1) (mv 2) (mv 3) ⟹ mTreeReaches (mv 0) (mv 1) (mv 2) (mv 4) ⟹
      (mv 3 =' mv 4))
    (fun v h1 h2 => by
      have heq := PMatch.PHPTree.ReachesLeaf.unique h1.2.2.2 h2.2.2.2
      rcases h1.2.2.1 with h1z | h1o <;> rcases h2.2.2.1 with h2z | h2o <;> simp_all)
    ![m, t, r, b₁, b₂]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_mTreeReaches_ms,
    realize_mv_ms] at ht
  exact ht h₁ h₂

theorem ms_treeReaches_bool {m t r b : MStar} (h : msTreeReaches m t r b) :
    b = msZero ∨ b = msOne := by
  have ht := transfer_univ (k := 4)
    (mTreeReaches (mv 0) (mv 1) (mv 2) (mv 3) ⟹ ((mv 3 =' m0) ⊔ (mv 3 =' m1)))
    (fun v hv => by
      simp only [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
        realize_m0_nat, realize_m1_nat, realize_mv_nat]
      exact hv.2.2.1) ![m, t, r, b]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_mTreeReaches_ms, realize_m0_ms, realize_m1_ms, realize_mv_ms] at ht
  exact ht h

/-! ## Generic forcing steps `(G1)`, `(G2)`, `(G3)`, and `(G4)` on `MStar` -/

/-- `(G1)` Pigeon matching step on `MStar`. -/
theorem ms_extPigeon {m r p : MStar} (hr : msIsMatch m r) (hcard : msLt (msMatchCard m r) m)
    (hp : msLt p (msAdd m msOne)) :
    let r' := msExtPigeonMatch m r p
    let h := msExtPigeonHole m r p
    msIsMatch m r' ∧ msMatchExt m r' r ∧
    msLe (msMatchCard m r') (msAdd (msMatchCard m r) msOne) ∧ msMatchEdge m r' p h := by
  let r' : MTerm 3 := mExtPigeonMatch (mv 0) (mv 1) (mv 2)
  let h : MTerm 3 := mExtPigeonHole (mv 0) (mv 1) (mv 2)
  have ht := transfer_univ (k := 3)
    (mIsMatch (mv 0) (mv 1) ⟹ mLt (mMatchCard (mv 0) (mv 1)) (mv 0) ⟹
      mLt (mv 2) (mAdd (mv 0) m1) ⟹
      (mIsMatch (mv 0) r' ⊓ mMatchExt (mv 0) r' (mv 1) ⊓
        mLe (mMatchCard (mv 0) r') (mAdd (mMatchCard (mv 0) (mv 1)) m1) ⊓
        mMatchEdge (mv 0) r' (mv 2) h))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mLt_nat,
        realize_mLe_nat, realize_mAdd_nat, realize_m1_nat, realize_mv_nat]
      intro hmr hlt hp'
      have hcond : isMatchCode (v 0) (v 1) ∧ (decMatch (v 0) (v 1)).card < v 0 ∧ v 2 < v 0 + 1 :=
        ⟨hmr, hlt, hp'⟩
      let hex := exists_extPigeon (decMatch (v 0) (v 1)) hcond.2.1 ⟨v 2, hcond.2.2⟩
      let ρ' := hex.choose
      let hole := hex.choose_spec.choose
      have hspec := hex.choose_spec.choose_spec
      have hv3 : (fun i : Fin 3 =>
          (![mv 0, mv 1, mv 2] i).realize (Sum.elim Empty.elim v)) = v := by
        ext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i
      have hr'_eq : r'.realize (Sum.elim Empty.elim v) = encMatch ⟨v 0, ρ'⟩ := by
        change natFunMap MetaFunc.extPigeonMatch
          (fun i => (![mv 0, mv 1, mv 2] i).realize (Sum.elim Empty.elim v)) = _
        rw [hv3]; exact natFunMap_extPigeonMatch hcond
      have hh_eq : h.realize (Sum.elim Empty.elim v) = hole.1 := by
        change natFunMap MetaFunc.extPigeonHole
          (fun i => (![mv 0, mv 1, mv 2] i).realize (Sum.elim Empty.elim v)) = _
        rw [hv3]; exact natFunMap_extPigeonHole hcond
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v))
        rw [hr'_eq]; exact ⟨ρ', rfl⟩
      · change isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v)) ∧
          isMatchCode (v 0) (v 1) ∧
          (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v))).Extends (decMatch (v 0) (v 1))
        rw [hr'_eq, decMatch_encMatch]
        exact ⟨⟨ρ', rfl⟩, hmr, hspec.1⟩
      · change (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v))).card ≤
          (decMatch (v 0) (v 1)).card + 1
        rw [hr'_eq, decMatch_encMatch]
        exact hspec.2.1
      · change isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v)) ∧
          ∃ (hp0 : v 2 < v 0 + 1) (hh0 : h.realize (Sum.elim Empty.elim v) < v 0),
            (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v))).toFun ⟨v 2, hp0⟩ =
              some ⟨h.realize (Sum.elim Empty.elim v), hh0⟩
        rw [hr'_eq, hh_eq, decMatch_encMatch]
        exact ⟨⟨ρ', rfl⟩, hp', hole.2, hspec.2.2⟩) ![m, r, p]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mIsMatch_ms,
    realize_mLt_ms, realize_mLe_ms, realize_mMatchExt_ms, realize_mMatchEdge_ms,
    realize_mMatchCard_ms, realize_mAdd_ms, realize_m1_ms, realize_mExtPigeonMatch_ms,
    realize_mExtPigeonHole_ms, realize_mv_ms, r', h] at ht
  have h1 := ht hr hcard hp
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

/-- `(G2)` Tree decision step on `MStar`. -/
theorem ms_decideTree {m t r : MStar} (htree : msIsTree m t) (hr : msIsMatch m r)
    (hroom : msLe (msTreeDepth m t) (msSub m (msMatchCard m r))) :
    let r' := msDecideTreeMatch m t r
    let b := msDecideTreeVal m t r
    msIsMatch m r' ∧ msMatchExt m r' r ∧
    msLe (msMatchCard m r') (msAdd (msMatchCard m r) (msTreeDepth m t)) ∧
    msTreeReaches m t r' b := by
  let r' : MTerm 3 := mDecideTreeMatch (mv 0) (mv 1) (mv 2)
  let b : MTerm 3 := mDecideTreeVal (mv 0) (mv 1) (mv 2)
  have ht := transfer_univ (k := 3)
    (mIsTree (mv 0) (mv 1) ⟹ mIsMatch (mv 0) (mv 2) ⟹
      mLe (mTreeDepth (mv 0) (mv 1)) (mSub (mv 0) (mMatchCard (mv 0) (mv 2))) ⟹
      (mIsMatch (mv 0) r' ⊓ mMatchExt (mv 0) r' (mv 2) ⊓
        mLe (mMatchCard (mv 0) r') (mAdd (mMatchCard (mv 0) (mv 2)) (mTreeDepth (mv 0) (mv 1))) ⊓
        mTreeReaches (mv 0) (mv 1) r' b))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mLe_nat,
        realize_mSub_nat, realize_mAdd_nat, realize_mv_nat]
      intro hmt hmr hrm
      have hcond : isTreeCode (v 0) (v 1) ∧ isMatchCode (v 0) (v 2) ∧
          (decTree (v 0) (v 1)).depth ≤ v 0 - (decMatch (v 0) (v 2)).card :=
        ⟨hmt, hmr, hrm⟩
      let hex := PMatch.PHPTree.exists_reachesLeaf_ext (decTree (v 0) (v 1))
        (decMatch (v 0) (v 2)) hcond.2.2
      let ρ' := hex.choose
      let bv := hex.choose_spec.choose
      have hspec := hex.choose_spec.choose_spec
      have hv3 : (fun i : Fin 3 =>
          (![mv 0, mv 1, mv 2] i).realize (Sum.elim Empty.elim v)) = v := by
        ext i; refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i
      have hr'_eq : r'.realize (Sum.elim Empty.elim v) = encMatch ⟨v 0, ρ'⟩ := by
        change natFunMap MetaFunc.decideTreeMatch
          (fun i => (![mv 0, mv 1, mv 2] i).realize (Sum.elim Empty.elim v)) = _
        rw [hv3]; exact natFunMap_decideTreeMatch hcond
      have hb_eq : b.realize (Sum.elim Empty.elim v) = if bv then 1 else 0 := by
        change natFunMap MetaFunc.decideTreeVal
          (fun i => (![mv 0, mv 1, mv 2] i).realize (Sum.elim Empty.elim v)) = _
        rw [hv3]; exact natFunMap_decideTreeVal hcond
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v))
        rw [hr'_eq]; exact ⟨ρ', rfl⟩
      · change isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v)) ∧
          isMatchCode (v 0) (v 2) ∧
          (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v))).Extends (decMatch (v 0) (v 2))
        rw [hr'_eq, decMatch_encMatch]
        exact ⟨⟨ρ', rfl⟩, hmr, hspec.1⟩
      · change (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v))).card ≤
          (decMatch (v 0) (v 2)).card + (decTree (v 0) (v 1)).depth
        rw [hr'_eq, decMatch_encMatch]
        exact hspec.2.1
      · change isTreeCode (v 0) (v 1) ∧ isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v)) ∧
          (b.realize (Sum.elim Empty.elim v) = 0 ∨ b.realize (Sum.elim Empty.elim v) = 1) ∧
          (decTree (v 0) (v 1)).ReachesLeaf
            (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v)))
            (decide (b.realize (Sum.elim Empty.elim v) = 1))
        rw [hr'_eq, hb_eq, decMatch_encMatch]
        have hreach : (decTree (v 0) (v 1)).ReachesLeaf ρ' bv := hspec.2.2
        refine ⟨hmt, ⟨ρ', rfl⟩, by cases bv <;> simp, ?_⟩
        generalize bv = b0 at hreach ⊢
        cases b0 <;> simpa using hreach) ![m, t, r]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mIsTree_ms,
    realize_mIsMatch_ms, realize_mLe_ms, realize_mMatchExt_ms, realize_mTreeReaches_ms,
    realize_mTreeDepth_ms, realize_mMatchCard_ms, realize_mSub_ms, realize_mAdd_ms,
    realize_mDecideTreeMatch_ms, realize_mDecideTreeVal_ms, realize_mv_ms, r', b] at ht
  have h1 := ht htree hr hroom
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

/-- `(G3)` Switching-lemma step on `MStar` (match properties). -/
theorem ms_switch_match {ar : ℕ} (φ : RelFormula ar) (k C₀ : ℕ) (hk : 1 ≤ k) (hC₀ : 1 ≤ C₀)
    (r₀ : MStar) (hr₀ : msIsMatch mNs r₀)
    (hroom : msLe (msTwoPow (msDiv nNs (msNat C₀))) (msSub mNs (msMatchCard mNs r₀))) :
    let r := msSwitchMatch φ k C₀ nNs r₀
    msIsMatch mNs r ∧ msMatchExt mNs r r₀ ∧
    msLe (msTwoPow (msDiv nNs (msNat (switchC φ k C₀)))) (msSub mNs (msMatchCard mNs r)) := by
  let mT : MTerm 2 := mSub (mTwoPow (mv 0)) m1
  let rT : MTerm 2 := mSwitchMatch φ k C₀ (mv 0) (mv 1)
  have ht := transfer_univ (k := 2)
    (mLe (mnat (switchN φ k C₀)) (mv 0) ⟹ mIsMatch mT (mv 1) ⟹
      mLe (mTwoPow (mDiv (mv 0) (mnat C₀))) (mSub mT (mMatchCard mT (mv 1))) ⟹
      (mIsMatch mT rT ⊓ mMatchExt mT rT (mv 1) ⊓
        mLe (mTwoPow (mDiv (mv 0) (mnat (switchC φ k C₀)))) (mSub mT (mMatchCard mT rT))))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mLe_nat,
        realize_mTwoPow_nat, realize_mDiv_nat, realize_mSub_nat, realize_m1_nat,
        realize_mnat_nat, realize_mv_nat, mT]
      intro hn hmr hrm
      have hcond : 1 ≤ k ∧ 1 ≤ C₀ ∧ switchN φ k C₀ ≤ v 0 ∧
          isMatchCode (2 ^ v 0 - 1) (v 1) ∧
          2 ^ (v 0 / C₀) ≤ (2 ^ v 0 - 1) - (decMatch (2 ^ v 0 - 1) (v 1)).card :=
        ⟨hk, hC₀, hn, hmr, hrm⟩
      let ρ := ((switch_spec φ k C₀ hk hC₀).2.2 (v 0) hn (decMatch (2 ^ v 0 - 1) (v 1)) hrm).choose
      have hspec :=
        ((switch_spec φ k C₀ hk hC₀).2.2 (v 0) hn (decMatch (2 ^ v 0 - 1) (v 1))
          hrm).choose_spec.choose_spec
      have hr_eq : rT.realize (Sum.elim Empty.elim v) = encMatch ⟨2 ^ v 0 - 1, ρ⟩ := by
        change natFunMap (MetaFunc.switchMatch φ k C₀) _ = _
        exact natFunMap_switchMatch φ k C₀ hcond
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change isMatchCode (2 ^ v 0 - 1) (rT.realize (Sum.elim Empty.elim v))
        rw [hr_eq]; exact ⟨ρ, rfl⟩
      · change isMatchCode (2 ^ v 0 - 1) (rT.realize (Sum.elim Empty.elim v)) ∧
          isMatchCode (2 ^ v 0 - 1) (v 1) ∧
          (decMatch (2 ^ v 0 - 1) (rT.realize (Sum.elim Empty.elim v))).Extends
            (decMatch (2 ^ v 0 - 1) (v 1))
        rw [hr_eq, decMatch_encMatch]
        exact ⟨⟨ρ, rfl⟩, hmr, hspec.1⟩
      · change 2 ^ (v 0 / switchC φ k C₀) ≤
          (2 ^ v 0 - 1) - (decMatch (2 ^ v 0 - 1) (rT.realize (Sum.elim Empty.elim v))).card
        rw [hr_eq, decMatch_encMatch]
        exact hspec.2.1) ![nNs, r₀]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mLe_ms,
    realize_mIsMatch_ms, realize_mMatchExt_ms, realize_mTwoPow_ms, realize_mDiv_ms,
    realize_mSub_ms, realize_m1_ms, realize_mMatchCard_ms, realize_mSwitchMatch_ms,
    realize_mnat_ms, realize_mv_ms, mT, rT] at ht
  have h1 := ht (msNat_lt_n_ns (switchN φ k C₀)).1 hr₀ hroom
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

/-- Helper conjunction of `v i < 2 ^ (n ^ k)` over `i : Fin ar`. -/
private def allLtPow2 {ar K : ℕ} (nT : MTerm K) (k : ℕ) (w : Fin ar → MTerm K) : MForm K :=
  (List.finRange ar).foldr
    (fun i acc => mLt (w i) (mTwoPow (mPow nT (mnat k))) ⊓ acc) (m0 =' m0)

private theorem realize_allLtPow2 {ar K : ℕ} {M : Type} [LMeta.Structure M]
    (nT : MTerm K) (k : ℕ) (w : Fin ar → MTerm K) (v : Fin K → M) :
    (allLtPow2 nT k w).Realize Empty.elim v ↔
      ∀ i : Fin ar, (mLt (w i) (mTwoPow (mPow nT (mnat k)))).Realize Empty.elim v := by
  have hfold : ∀ l : List (Fin ar),
      (l.foldr (fun i acc => mLt (w i) (mTwoPow (mPow nT (mnat k))) ⊓ acc)
        (m0 =' m0)).Realize Empty.elim v ↔
      ∀ i ∈ l, (mLt (w i) (mTwoPow (mPow nT (mnat k)))).Realize Empty.elim v := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldr_cons, BoundedFormula.realize_inf, ih, List.forall_mem_cons]
  simpa [allLtPow2] using hfold (List.finRange ar)

/-- `(G3)` Switching-lemma tree representation on `MStar`. -/
theorem ms_switch_tree {ar : ℕ} (φ : RelFormula ar) (k C₀ : ℕ) (hk : 1 ≤ k) (hC₀ : 1 ≤ C₀)
    (r₀ : MStar) (hr₀ : msIsMatch mNs r₀)
    (hroom : msLe (msTwoPow (msDiv nNs (msNat C₀))) (msSub mNs (msMatchCard mNs r₀)))
    (w : Fin ar → MStar) (hw : ∀ i, msLt (w i) (msTwoPow (msPow nNs (msNat k)))) :
    msTreeRep φ mNs (msPow nNs (msNat (switchD φ k C₀)))
      (msSwitchMatch φ k C₀ nNs r₀) (msSwitchTree φ k C₀ nNs r₀ w) w := by
  let nT : MTerm (ar + 2) := mv 0
  let r0T : MTerm (ar + 2) := mv 1
  let wT : Fin ar → MTerm (ar + 2) := fun i => mv ⟨i.1 + 2, by omega⟩
  let mT : MTerm (ar + 2) := mSub (mTwoPow nT) m1
  let rT : MTerm (ar + 2) := mSwitchMatch φ k C₀ nT r0T
  let TT : MTerm (ar + 2) := Term.func (MetaFunc.switchTree φ k C₀) (Fin.cons nT (Fin.cons r0T wT))
  have ht := transfer_univ (k := ar + 2)
    (mLe (mnat (switchN φ k C₀)) nT ⟹ mIsMatch mT r0T ⟹
      mLe (mTwoPow (mDiv nT (mnat C₀))) (mSub mT (mMatchCard mT r0T)) ⟹
      allLtPow2 nT k wT ⟹
      mTreeRep φ mT (mPow nT (mnat (switchD φ k C₀))) rT TT wT)
    (fun v => by
      simp only [BoundedFormula.realize_imp, realize_allLtPow2, realize_mLe_nat, realize_mLt_nat,
        realize_mTwoPow_nat, realize_mDiv_nat, realize_mSub_nat, realize_mPow_nat, realize_m1_nat,
        realize_mnat_nat, realize_mv_nat, realize_mTreeRep_nat, nT, r0T, wT, mT]
      intro hn hmr hrm hws
      have hcond : 1 ≤ k ∧ 1 ≤ C₀ ∧ switchN φ k C₀ ≤ v 0 ∧
          isMatchCode (2 ^ v 0 - 1) (v 1) ∧
          2 ^ (v 0 / C₀) ≤ (2 ^ v 0 - 1) - (decMatch (2 ^ v 0 - 1) (v 1)).card :=
        ⟨hk, hC₀, hn, hmr, hrm⟩
      have hcondT : 1 ≤ k ∧ 1 ≤ C₀ ∧ switchN φ k C₀ ≤ v 0 ∧
          isMatchCode (2 ^ v 0 - 1) (v 1) ∧
          2 ^ (v 0 / C₀) ≤ (2 ^ v 0 - 1) - (decMatch (2 ^ v 0 - 1) (v 1)).card ∧
          ∀ i : Fin ar, v ⟨i.1 + 2, by omega⟩ < 2 ^ (v 0 ^ k) :=
        ⟨hk, hC₀, hn, hmr, hrm, hws⟩
      let hsw := (switch_spec φ k C₀ hk hC₀).2.2 (v 0) hn (decMatch (2 ^ v 0 - 1) (v 1)) hrm
      let ρ := hsw.choose
      let F := hsw.choose_spec.choose
      have hspec := hsw.choose_spec.choose_spec
      have hr_eq : rT.realize (Sum.elim Empty.elim v) = encMatch ⟨2 ^ v 0 - 1, ρ⟩ := by
        dsimp only [rT, mSwitchMatch, Term.realize]
        change natFunMap (MetaFunc.switchMatch φ k C₀) ![v 0, v 1] = _
        exact natFunMap_switchMatch φ k C₀ hcond
      have hT_eq : TT.realize (Sum.elim Empty.elim v) =
          encTree ⟨2 ^ v 0 - 1, F (fun i => ⟨v ⟨i.1 + 2, by omega⟩, hws i⟩)⟩ := by
        dsimp only [TT, Term.realize]
        change natFunMap (MetaFunc.switchTree φ k C₀) v = _
        exact natFunMap_switchTree φ k C₀ hcondT
      rw [hr_eq, hT_eq, decMatch_encMatch, decTree_encTree]
      exact ⟨⟨ρ, rfl⟩, ⟨_, rfl⟩, hspec.2.2 (fun i => ⟨v ⟨i.1 + 2, by omega⟩, hws i⟩)⟩)
    (Fin.cons nNs (Fin.cons r₀ w))
  simp only [BoundedFormula.realize_imp, realize_allLtPow2, realize_mLe_ms, realize_mLt_ms,
    realize_mIsMatch_ms, realize_mTwoPow_ms, realize_mDiv_ms, realize_mSub_ms, realize_mPow_ms,
    realize_m1_ms, realize_mMatchCard_ms, realize_mSwitchMatch_ms, realize_mTreeRep_ms,
    realize_mnat_ms, realize_mv_ms, nT, r0T, wT, mT, rT, TT, Term.realize, realize_cons_vec,
    Fin.cons_zero, cons_val_1] at ht
  have hwt : (fun i : Fin ar => (Fin.cons nNs (Fin.cons r₀ w) : Fin (ar + 2) → MStar)
      ⟨i.1 + 2, by omega⟩) = w := by ext i; rfl
  rw [hwt] at ht
  exact ht (msNat_lt_n_ns (switchN φ k C₀)).1 hr₀ hroom hw

/-- `(G4a)` Switching-lemma 1D tree family `msSwitchFam` on `MStar`. -/
theorem ms_switchFam {ar : ℕ} (φ : RelFormula (ar + 1)) (k C₀ : ℕ) (hk : 1 ≤ k) (hC₀ : 1 ≤ C₀)
    (r₀ z : MStar) (w : Fin ar → MStar) (hr₀ : msIsMatch mNs r₀)
    (hroom : msLe (msTwoPow (msDiv nNs (msNat C₀))) (msSub mNs (msMatchCard mNs r₀)))
    (hz : msLt z (msTwoPow (msPow nNs (msNat k))))
    (hw : ∀ i, msLt (w i) (msTwoPow (msPow nNs (msNat k)))) :
    let r := msSwitchMatch φ k C₀ nNs r₀
    let f := msSwitchFam φ k C₀ nNs r₀ z w
    let d := msPow nNs (msNat (switchD φ k C₀))
    msIsFam mNs z d f ∧
    ∀ x : MStar, msLe x z → msTreeRep φ mNs d r (msFamGet mNs z f x) (Fin.cons x w) := by
  let nT : MTerm (ar + 4) := mv 0
  let r0T : MTerm (ar + 4) := mv 1
  let zT : MTerm (ar + 4) := mv 2
  let xT : MTerm (ar + 4) := mv 3
  let wT : Fin ar → MTerm (ar + 4) := fun i => mv ⟨i.1 + 4, by omega⟩
  let mT : MTerm (ar + 4) := mSub (mTwoPow nT) m1
  let dT : MTerm (ar + 4) := mPow nT (mnat (switchD φ k C₀))
  let rT : MTerm (ar + 4) := mSwitchMatch φ k C₀ nT r0T
  let fT : MTerm (ar + 4) :=
    Term.func (MetaFunc.switchFam φ k C₀) (Fin.cons nT (Fin.cons r0T (Fin.cons zT wT)))
  have ht := transfer_univ (k := ar + 4)
    (mLe (mnat (switchN φ k C₀)) nT ⟹ mIsMatch mT r0T ⟹
      mLe (mTwoPow (mDiv nT (mnat C₀))) (mSub mT (mMatchCard mT r0T)) ⟹
      mLt zT (mTwoPow (mPow nT (mnat k))) ⟹
      allLtPow2 nT k wT ⟹
      (mIsFam mT zT dT fT ⊓
        (mLe xT zT ⟹ mTreeRep φ mT dT rT (mFamGet mT zT fT xT) (Fin.cons xT wT))))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_allLtPow2,
        realize_mLe_nat, realize_mLt_nat, realize_mTwoPow_nat, realize_mDiv_nat, realize_mSub_nat,
        realize_mPow_nat, realize_m1_nat, realize_mnat_nat, realize_mv_nat, realize_mTreeRep_nat,
        nT, r0T, zT, xT, wT, mT, dT]
      intro hn hmr hrm hzv hws
      have hcond : 1 ≤ k ∧ 1 ≤ C₀ ∧ switchN φ k C₀ ≤ v 0 ∧
          isMatchCode (2 ^ v 0 - 1) (v 1) ∧
          2 ^ (v 0 / C₀) ≤ (2 ^ v 0 - 1) - (decMatch (2 ^ v 0 - 1) (v 1)).card :=
        ⟨hk, hC₀, hn, hmr, hrm⟩
      have hcondF : 1 ≤ k ∧ 1 ≤ C₀ ∧ switchN φ k C₀ ≤ v 0 ∧
          isMatchCode (2 ^ v 0 - 1) (v 1) ∧
          2 ^ (v 0 / C₀) ≤ (2 ^ v 0 - 1) - (decMatch (2 ^ v 0 - 1) (v 1)).card ∧
          v 2 < 2 ^ (v 0 ^ k) ∧ ∀ i : Fin ar, v ⟨i.1 + 4, by omega⟩ < 2 ^ (v 0 ^ k) :=
        ⟨hk, hC₀, hn, hmr, hrm, hzv, hws⟩
      let hsw := (switch_spec φ k C₀ hk hC₀).2.2 (v 0) hn (decMatch (2 ^ v 0 - 1) (v 1)) hrm
      let ρ := hsw.choose
      let F := hsw.choose_spec.choose
      have hspec := hsw.choose_spec.choose_spec
      let G : Fin (v 2 + 1) → PMatch.PHPTree (2 ^ v 0 - 1) :=
        fun j => F (Fin.cons ⟨j.1, by omega⟩ (fun i => ⟨v ⟨i.1 + 4, by omega⟩, hws i⟩))
      have hr_eq : rT.realize (Sum.elim Empty.elim v) = encMatch ⟨2 ^ v 0 - 1, ρ⟩ := by
        dsimp only [rT, mSwitchMatch, Term.realize]
        change natFunMap (MetaFunc.switchMatch φ k C₀) ![v 0, v 1] = _
        exact natFunMap_switchMatch φ k C₀ hcond
      have hf_eq : fT.realize (Sum.elim Empty.elim v) = encFam ⟨2 ^ v 0 - 1, v 2, G⟩ := by
        dsimp only [fT, Term.realize]
        change natFunMap (MetaFunc.switchFam φ k C₀)
          (Fin.cons (v 0) (Fin.cons (v 1) (Fin.cons (v 2)
            (fun j : Fin ar => v ⟨j.1 + 4, by omega⟩)))) = _
        exact natFunMap_switchFam φ k C₀ hcondF
      constructor
      · simp only [mIsFam, BoundedFormula.Realize, Structure.RelMap, natRelMap_isFam]
        have h0 : (![mSub (mTwoPow (mv 0)) m1, mv 2,
            mPow (mv 0) (mnat (switchD φ k C₀)), fT] (0 : Fin 4)).realize
            (Sum.elim Empty.elim v) = 2 ^ v 0 - 1 := by
          simp [realize_mSub_nat, realize_mTwoPow_nat, realize_m1_nat, realize_mv_nat]
        have h1 : (![mSub (mTwoPow (mv 0)) m1, mv 2,
            mPow (mv 0) (mnat (switchD φ k C₀)), fT] (1 : Fin 4)).realize
            (Sum.elim Empty.elim v) = v 2 := rfl
        have h2 : (![mSub (mTwoPow (mv 0)) m1, mv 2,
            mPow (mv 0) (mnat (switchD φ k C₀)), fT] (2 : Fin 4)).realize
            (Sum.elim Empty.elim v) = v 0 ^ switchD φ k C₀ := by
          simp [realize_mPow_nat, realize_mnat_nat, realize_mv_nat]
        have h3 : (![mSub (mTwoPow (mv 0)) m1, mv 2,
            mPow (mv 0) (mnat (switchD φ k C₀)), fT] (3 : Fin 4)).realize
            (Sum.elim Empty.elim v) = fT.realize (Sum.elim Empty.elim v) := rfl
        rw [h0, h1, h2, h3]
        exact ⟨G, hf_eq.symm, fun j => (hspec.2.2 _).depth_le⟩
      · intro hxz
        have hget : (mFamGet mT zT fT xT).realize (Sum.elim Empty.elim v) =
            encTree ⟨2 ^ v 0 - 1, G ⟨v 3, by omega⟩⟩ := by
          dsimp only [mFamGet, Term.realize]
          change famGetNat (2 ^ v 0 - 1) (v 2) (fT.realize (Sum.elim Empty.elim v)) (v 3) = _
          rw [hf_eq, famGetNat_encFam G (by omega)]
        rw [hr_eq, hget, decMatch_encMatch, decTree_encTree]
        refine ⟨⟨ρ, rfl⟩, ⟨_, rfl⟩, ?_⟩
        have hrep := hspec.2.2
          (Fin.cons ⟨v 3, by omega⟩ (fun i => ⟨v ⟨i.1 + 4, by omega⟩, hws i⟩))
        have hvec : (fun i : Fin (ar + 1) =>
            (Fin.cons (α := fun _ => Fin (2 ^ (v 0 ^ k))) ⟨v 3, by omega⟩
              (fun j : Fin ar => ⟨v ⟨j.1 + 4, by omega⟩, hws j⟩) i).1) =
            fun i : Fin (ar + 1) =>
              (Fin.cons (α := fun _ => MTerm (ar + 4)) (mv (k := ar + 4) 3)
                (fun j : Fin ar => mv (k := ar + 4) ⟨j.1 + 4, by omega⟩) i).realize
                (Sum.elim Empty.elim v) := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        rwa [hvec] at hrep)
  have h1 := ht (Fin.cons nNs (Fin.cons r₀ (Fin.cons z (Fin.cons msZero w))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_allLtPow2,
    realize_mLe_ms, realize_mLt_ms, realize_mIsMatch_ms, realize_mIsFam_ms, realize_mTwoPow_ms,
    realize_mDiv_ms, realize_mSub_ms, realize_mPow_ms, realize_m1_ms, realize_mMatchCard_ms,
    realize_mSwitchMatch_ms, realize_mFamGet_ms, realize_mTreeRep_ms, realize_mnat_ms,
    realize_mv_ms, nT, r0T, zT, xT, wT, mT, dT, rT, fT, Term.realize, realize_cons_vec,
    Fin.cons_zero, cons_val_1, cons_val_2, cons_val_3] at h1
  have hwt : ∀ y : MStar,
      (fun i : Fin ar => (Fin.cons nNs (Fin.cons r₀ (Fin.cons z (Fin.cons y w))) :
        Fin (ar + 4) → MStar) ⟨i.1 + 4, by omega⟩) = w := fun _ => by ext i; rfl
  rw [hwt msZero] at h1
  have hfam := (h1 (msNat_lt_n_ns (switchN φ k C₀)).1 hr₀ hroom hz hw).1
  refine ⟨hfam, fun x hx => ?_⟩
  have h2 := ht (Fin.cons nNs (Fin.cons r₀ (Fin.cons z (Fin.cons x w))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_allLtPow2,
    realize_mLe_ms, realize_mLt_ms, realize_mIsMatch_ms, realize_mIsFam_ms, realize_mTwoPow_ms,
    realize_mDiv_ms, realize_mSub_ms, realize_mPow_ms, realize_m1_ms, realize_mMatchCard_ms,
    realize_mSwitchMatch_ms, realize_mFamGet_ms, realize_mTreeRep_ms, realize_mnat_ms,
    realize_mv_ms, nT, r0T, zT, xT, wT, mT, dT, rT, fT, Term.realize, realize_cons_vec,
    Fin.cons_zero, cons_val_1, cons_val_2, cons_val_3] at h2
  rw [hwt x] at h2
  exact (h2 (msNat_lt_n_ns (switchN φ k C₀)).1 hr₀ hroom hz hw).2 hx

/-- `(G4b)` Binary-search induction step on `MStar`. -/
theorem ms_binSearch {m z d f r : MStar} (hf : msIsFam m z d f) (hr : msIsMatch m r)
    (hroom : msLe (msMul (msAdd (msLen z) (msNat 2)) d) (msSub m (msMatchCard m r))) :
    let r' := msBinSearchMatch m z d f r
    let y := msBinSearchWit m z d f r
    msIsMatch m r' ∧ msMatchExt m r' r ∧
    msLe (msMatchCard m r') (msAdd (msMatchCard m r) (msMul (msAdd (msLen z) (msNat 2)) d)) ∧
    (msTreeReaches m (msFamGet m z f msZero) r' msZero ∨
     msTreeReaches m (msFamGet m z f z) r' msOne ∨
     (msLt y z ∧
      msTreeReaches m (msFamGet m z f y) r' msOne ∧
      msTreeReaches m (msFamGet m z f (msAdd y msOne)) r' msZero)) := by
  let cost : MTerm 5 := mMul (mAdd (mLen (mv 1)) (mnat 2)) (mv 2)
  let r' : MTerm 5 := mBinSearchMatch (mv 0) (mv 1) (mv 2) (mv 3) (mv 4)
  let y : MTerm 5 := mBinSearchWit (mv 0) (mv 1) (mv 2) (mv 3) (mv 4)
  have ht := transfer_univ (k := 5)
    (mIsFam (mv 0) (mv 1) (mv 2) (mv 3) ⟹ mIsMatch (mv 0) (mv 4) ⟹
      mLe cost (mSub (mv 0) (mMatchCard (mv 0) (mv 4))) ⟹
      (mIsMatch (mv 0) r' ⊓ mMatchExt (mv 0) r' (mv 4) ⊓
        mLe (mMatchCard (mv 0) r') (mAdd (mMatchCard (mv 0) (mv 4)) cost) ⊓
        (mTreeReaches (mv 0) (mFamGet (mv 0) (mv 1) (mv 3) m0) r' m0 ⊔
          mTreeReaches (mv 0) (mFamGet (mv 0) (mv 1) (mv 3) (mv 1)) r' m1 ⊔
          (mLt y (mv 1) ⊓
            mTreeReaches (mv 0) (mFamGet (mv 0) (mv 1) (mv 3) y) r' m1 ⊓
            mTreeReaches (mv 0) (mFamGet (mv 0) (mv 1) (mv 3) (mAdd y m1)) r' m0))))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
        realize_mLe_nat, realize_mLt_nat, realize_mMul_nat, realize_mAdd_nat, realize_mSub_nat,
        realize_mLen_nat, realize_mnat_nat, realize_mv_nat, cost]
      intro hfv hmr hrm
      have hcond : (∃ F : Fin (v 1 + 1) → PMatch.PHPTree (v 0),
            encFam ⟨v 0, v 1, F⟩ = v 3 ∧ ∀ i, (F i).depth ≤ v 2) ∧
          isMatchCode (v 0) (v 4) ∧
          ((v 1).size + 2) * v 2 ≤ v 0 - (decMatch (v 0) (v 4)).card :=
        ⟨hfv, hmr, hrm⟩
      let F := hcond.1.choose
      have hFenc : encFam ⟨v 0, v 1, F⟩ = v 3 := hcond.1.choose_spec.1
      have hFdep : ∀ i, (F i).depth ≤ v 2 := hcond.1.choose_spec.2
      have hfamGet : ∀ k (hk : k < v 1 + 1),
          famGetNat (v 0) (v 1) (v 3) k = encTree ⟨v 0, F ⟨k, hk⟩⟩ := fun k hk => by
        rw [← hFenc, famGetNat_encFam F hk]
      let hbs := binary_search_forcing (v 1) (v 2) F hFdep (decMatch (v 0) (v 4)) hcond.2.2
      let ρ' := hbs.choose
      have hspec := hbs.choose_spec
      have hv5 : (fun i : Fin 5 =>
          (![mv 0, mv 1, mv 2, mv 3, mv 4] i).realize (Sum.elim Empty.elim v)) = v := by
        ext i
        refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (fun j => Fin.elim0 j))))) i
      have hr'_eq : r'.realize (Sum.elim Empty.elim v) = encMatch ⟨v 0, ρ'⟩ := by
        change natFunMap MetaFunc.binSearchMatch
          (fun i => (![mv 0, mv 1, mv 2, mv 3, mv 4] i).realize (Sum.elim Empty.elim v)) = _
        rw [hv5]; exact natFunMap_binSearchMatch hcond
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v))
        rw [hr'_eq]; exact ⟨ρ', rfl⟩
      · change isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v)) ∧
          isMatchCode (v 0) (v 4) ∧
          (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v))).Extends (decMatch (v 0) (v 4))
        rw [hr'_eq, decMatch_encMatch]
        exact ⟨⟨ρ', rfl⟩, hmr, hspec.1⟩
      · change (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v))).card ≤
          (decMatch (v 0) (v 4)).card + ((v 1).size + 2) * v 2
        rw [hr'_eq, decMatch_encMatch]
        exact hspec.2.1
      · rcases hspec.2.2 with h0 | hz | hex
        · left; left
          change isTreeCode (v 0) (famGetNat (v 0) (v 1) (v 3) 0) ∧
            isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v)) ∧ (0 = 0 ∨ 0 = 1) ∧
            (decTree (v 0) (famGetNat (v 0) (v 1) (v 3) 0)).ReachesLeaf
              (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v))) (decide (0 = 1))
          rw [hfamGet 0 (Nat.zero_lt_succ _), hr'_eq, decTree_encTree, decMatch_encMatch]
          exact ⟨⟨_, rfl⟩, ⟨ρ', rfl⟩, Or.inl rfl, h0⟩
        · left; right
          change isTreeCode (v 0) (famGetNat (v 0) (v 1) (v 3) (v 1)) ∧
            isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v)) ∧ (1 = 0 ∨ 1 = 1) ∧
            (decTree (v 0) (famGetNat (v 0) (v 1) (v 3) (v 1))).ReachesLeaf
              (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v))) (decide (1 = 1))
          rw [hfamGet (v 1) (Nat.lt_succ_self _), hr'_eq, decTree_encTree, decMatch_encMatch]
          exact ⟨⟨_, rfl⟩, ⟨ρ', rfl⟩, Or.inr rfl, hz⟩
        · right
          have hex' : ∃ (y : ℕ) (hy' : y < v 1),
              (hcond.1.choose ⟨y, Nat.lt_succ_of_lt hy'⟩).ReachesLeaf
                (binary_search_forcing (v 1) (v 2) hcond.1.choose hcond.1.choose_spec.2
                  (decMatch (v 0) (v 4)) hcond.2.2).choose true ∧
              (hcond.1.choose ⟨y + 1, Nat.succ_lt_succ hy'⟩).ReachesLeaf
                (binary_search_forcing (v 1) (v 2) hcond.1.choose hcond.1.choose_spec.2
                  (decMatch (v 0) (v 4)) hcond.2.2).choose false := hex
          have hy_eq : y.realize (Sum.elim Empty.elim v) = hex'.choose := by
            change natFunMap MetaFunc.binSearchWit
              (fun i => (![mv 0, mv 1, mv 2, mv 3, mv 4] i).realize (Sum.elim Empty.elim v)) = _
            rw [hv5]; exact natFunMap_binSearchWit hcond hex'
          have hy_lt : hex'.choose < v 1 := hex'.choose_spec.choose
          have hy_t := hex'.choose_spec.choose_spec.1
          have hy_f := hex'.choose_spec.choose_spec.2
          refine ⟨⟨by rw [hy_eq]; exact hy_lt, ?_⟩, ?_⟩
          · change isTreeCode (v 0)
                (famGetNat (v 0) (v 1) (v 3) (y.realize (Sum.elim Empty.elim v))) ∧
              isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v)) ∧ (1 = 0 ∨ 1 = 1) ∧
              (decTree (v 0)
                (famGetNat (v 0) (v 1) (v 3) (y.realize (Sum.elim Empty.elim v)))).ReachesLeaf
                (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v))) (decide (1 = 1))
            rw [hy_eq, hfamGet _ (Nat.lt_succ_of_lt hy_lt), hr'_eq,
              decTree_encTree, decMatch_encMatch]
            exact ⟨⟨_, rfl⟩, ⟨ρ', rfl⟩, Or.inr rfl, hy_t⟩
          · change isTreeCode (v 0)
                (famGetNat (v 0) (v 1) (v 3) (y.realize (Sum.elim Empty.elim v) + 1)) ∧
              isMatchCode (v 0) (r'.realize (Sum.elim Empty.elim v)) ∧ (0 = 0 ∨ 0 = 1) ∧
              (decTree (v 0)
                (famGetNat (v 0) (v 1) (v 3) (y.realize (Sum.elim Empty.elim v) + 1))).ReachesLeaf
                (decMatch (v 0) (r'.realize (Sum.elim Empty.elim v))) (decide (0 = 1))
            rw [hy_eq, hfamGet _ (Nat.succ_lt_succ hy_lt), hr'_eq,
              decTree_encTree, decMatch_encMatch]
            exact ⟨⟨_, rfl⟩, ⟨ρ', rfl⟩, Or.inl rfl, hy_f⟩) ![m, z, d, f, r]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_mIsFam_ms, realize_mIsMatch_ms, realize_mLe_ms, realize_mLt_ms, realize_mMatchExt_ms,
    realize_mTreeReaches_ms, realize_mFamGet_ms, realize_mMatchCard_ms, realize_mMul_ms,
    realize_mAdd_ms, realize_mSub_ms, realize_mLen_ms, realize_m0_ms, realize_m1_ms,
    realize_mnat_ms, realize_mBinSearchMatch_ms, realize_mBinSearchWit_ms, realize_mv_ms,
    cost, r', y] at ht
  have h1 := ht hf hr hroom
  refine ⟨h1.1.1.1, h1.1.1.2, h1.1.2, ?_⟩
  rcases h1.2 with (h0 | hz) | ⟨⟨hy1, hy2⟩, hy3⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hz)
  · exact Or.inr (Or.inr ⟨hy1, hy2, hy3⟩)

/-! ## `TreeRep` structural elimination rules on `MStar` -/

private theorem cons5_tail {ar : ℕ} (a b c d e : MStar) (w : Fin ar → MStar) :
    (fun i : Fin ar =>
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e w)))) : Fin (ar + 5) → MStar)
        ⟨i.1 + 5, by omega⟩) = w := by
  ext i; rfl

theorem ms_treeRep_isTree {ar : ℕ} {φ : RelFormula ar} {m d r T : MStar} {w : Fin ar → MStar}
    (h : msTreeRep φ m d r T w) : msIsTree m T ∧ msLe (msTreeDepth m T) d := by
  let wT : Fin ar → MTerm (ar + 4) := fun i => mv ⟨i.1 + 4, by omega⟩
  have ht := transfer_univ (k := ar + 4)
    (mTreeRep φ (mv 0) (mv 1) (mv 2) (mv 3) wT ⟹
      (mIsTree (mv 0) (mv 3) ⊓ mLe (mTreeDepth (mv 0) (mv 3)) (mv 1)))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mTreeRep_nat,
        realize_mLe_nat, realize_mv_nat]
      intro hrep
      exact ⟨hrep.2.1, hrep.2.2.depth_le⟩)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T w))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mTreeRep_ms,
    realize_mIsTree_ms, realize_mLe_ms, realize_mTreeDepth_ms, realize_mv_ms, wT,
    Fin.cons_zero] at ht
  have hwt : (fun i : Fin ar =>
      (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T w))) : Fin (ar + 4) → MStar)
        ⟨i.1 + 4, by omega⟩) = w := by ext i; rfl
  rw [hwt] at ht
  exact ht h

theorem ms_treeRep_eq {ar : ℕ} {t₁ t₂ : BATerm ar} {m d r T τ : MStar} {w : Fin ar → MStar}
    (h : msTreeRep (.eq t₁ t₂) m d r T w) (hext : msMatchExt m τ r) :
    (msTreeReaches m T τ msOne → t₁.eval msArithStruct w = t₂.eval msArithStruct w) ∧
    (msTreeReaches m T τ msZero → t₁.eval msArithStruct w ≠ t₂.eval msArithStruct w) := by
  let wT : Fin ar → MTerm (ar + 5) := fun i => mv ⟨i.1 + 5, by omega⟩
  have ht := transfer_univ (k := ar + 5)
    (mTreeRep (.eq t₁ t₂) (mv 0) (mv 1) (mv 2) (mv 3) wT ⟹
      mMatchExt (mv 0) (mv 4) (mv 2) ⟹
      ((mTreeReaches (mv 0) (mv 3) (mv 4) m1 ⟹
          (batToMetaTerm wT t₁ =' batToMetaTerm wT t₂)) ⊓
        (mTreeReaches (mv 0) (mv 3) (mv 4) m0 ⟹
          ∼(batToMetaTerm wT t₁ =' batToMetaTerm wT t₂))))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, realize_mTreeRep_nat, realize_batToMetaTerm_nat,
        realize_mv_nat, wT]
      intro hrep he
      have h2 := hrep.2.2.2 (decMatch (v 0) (v 4)) he.2.2
      exact ⟨fun hr => h2.1 hr.2.2.2, fun hr => h2.2 hr.2.2.2⟩)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ w)))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_mTreeRep_ms, realize_mMatchExt_ms,
    realize_mTreeReaches_ms, realize_batToMetaTerm_ms, realize_m0_ms, realize_m1_ms,
    realize_mv_ms, wT, Fin.cons_zero] at ht
  rw [cons5_tail] at ht
  exact ht h hext

theorem ms_treeRep_le {ar : ℕ} {t₁ t₂ : BATerm ar} {m d r T τ : MStar} {w : Fin ar → MStar}
    (h : msTreeRep (.le t₁ t₂) m d r T w) (hext : msMatchExt m τ r) :
    (msTreeReaches m T τ msOne → msLe (t₁.eval msArithStruct w) (t₂.eval msArithStruct w)) ∧
    (msTreeReaches m T τ msZero → ¬ msLe (t₁.eval msArithStruct w) (t₂.eval msArithStruct w)) := by
  let wT : Fin ar → MTerm (ar + 5) := fun i => mv ⟨i.1 + 5, by omega⟩
  have ht := transfer_univ (k := ar + 5)
    (mTreeRep (.le t₁ t₂) (mv 0) (mv 1) (mv 2) (mv 3) wT ⟹
      mMatchExt (mv 0) (mv 4) (mv 2) ⟹
      ((mTreeReaches (mv 0) (mv 3) (mv 4) m1 ⟹
          mLe (batToMetaTerm wT t₁) (batToMetaTerm wT t₂)) ⊓
        (mTreeReaches (mv 0) (mv 3) (mv 4) m0 ⟹
          ∼(mLe (batToMetaTerm wT t₁) (batToMetaTerm wT t₂)))))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        realize_mLe_nat, realize_mTreeRep_nat, realize_batToMetaTerm_nat, realize_mv_nat, wT]
      intro hrep he
      have h2 := hrep.2.2.2 (decMatch (v 0) (v 4)) he.2.2
      exact ⟨fun hr => h2.1 hr.2.2.2, fun hr => h2.2 hr.2.2.2⟩)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ w)))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_mTreeRep_ms, realize_mMatchExt_ms, realize_mTreeReaches_ms, realize_mLe_ms,
    realize_batToMetaTerm_ms, realize_m0_ms, realize_m1_ms, realize_mv_ms, wT,
    Fin.cons_zero] at ht
  rw [cons5_tail] at ht
  exact ht h hext

theorem ms_treeRep_memU {ar : ℕ} {idx : ℕ} {t : BATerm ar} {m d r T τ : MStar} {w : Fin ar → MStar}
    (h : msTreeRep (.memU idx t) m d r T w) (hext : msMatchExt m τ r) :
    (msTreeReaches m T τ msOne → msOracle idx (t.eval msArithStruct w)) ∧
    (msTreeReaches m T τ msZero → ¬ msOracle idx (t.eval msArithStruct w)) := by
  let wT : Fin ar → MTerm (ar + 5) := fun i => mv ⟨i.1 + 5, by omega⟩
  have ht := transfer_univ (k := ar + 5)
    (mTreeRep (.memU idx t) (mv 0) (mv 1) (mv 2) (mv 3) wT ⟹
      mMatchExt (mv 0) (mv 4) (mv 2) ⟹
      ((mTreeReaches (mv 0) (mv 3) (mv 4) m1 ⟹ mOracle idx (batToMetaTerm wT t)) ⊓
        (mTreeReaches (mv 0) (mv 3) (mv 4) m0 ⟹ ∼(mOracle idx (batToMetaTerm wT t)))))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        realize_mTreeRep_nat, realize_mv_nat, wT]
      intro hrep he
      have h2 := hrep.2.2.2 (decMatch (v 0) (v 4)) he.2.2
      refine ⟨fun hr => ?_, fun hr => ?_⟩
      · change stdOracles idx ((batToMetaTerm wT t).realize (Sum.elim Empty.elim v))
        rw [realize_batToMetaTerm_nat]; exact h2.1 hr.2.2.2
      · change ¬ stdOracles idx ((batToMetaTerm wT t).realize (Sum.elim Empty.elim v))
        rw [realize_batToMetaTerm_nat]; exact h2.2 hr.2.2.2)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ w)))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_mTreeRep_ms, realize_mMatchExt_ms, realize_mTreeReaches_ms, realize_mOracle_ms,
    realize_batToMetaTerm_ms, realize_m0_ms, realize_m1_ms, realize_mv_ms, wT,
    Fin.cons_zero] at ht
  rw [cons5_tail] at ht
  exact ht h hext

theorem ms_treeRep_memR_true {ar : ℕ} {t : BATerm ar} {m d r T τ : MStar} {w : Fin ar → MStar}
    (h : msTreeRep (.memR t) m d r T w) (hext : msMatchExt m τ r)
    (hreach : msTreeReaches m T τ msOne) :
    let p := msMemRPigeon t m d r T τ w
    let h0 := msMemRHole t m d r T τ w
    t.eval msArithStruct w = msPair p h0 ∧ msMatchEdge m τ p h0 := by
  let wT : Fin ar → MTerm (ar + 5) := fun i => mv ⟨i.1 + 5, by omega⟩
  let args : Fin (ar + 5) → MTerm (ar + 5) :=
    Fin.cons (mv 0) (Fin.cons (mv 1) (Fin.cons (mv 2) (Fin.cons (mv 3) (Fin.cons (mv 4) wT))))
  let pT : MTerm (ar + 5) := Term.func (MetaFunc.memRPigeon t) args
  let hT : MTerm (ar + 5) := Term.func (MetaFunc.memRHole t) args
  have ht := transfer_univ (k := ar + 5)
    (mTreeRep (.memR t) (mv 0) (mv 1) (mv 2) (mv 3) wT ⟹
      mMatchExt (mv 0) (mv 4) (mv 2) ⟹
      mTreeReaches (mv 0) (mv 3) (mv 4) m1 ⟹
      ((batToMetaTerm wT t =' mPair pT hT) ⊓ mMatchEdge (mv 0) (mv 4) pT hT))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdEqual, realize_mTreeRep_nat, realize_batToMetaTerm_nat,
        realize_mPair_nat, realize_mv_nat, wT]
      intro hrep he hr1
      have hcond : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧ isMatchCode (v 0) (v 4) ∧
          TreeRep (v 1) (RelFormula.memR t) (v 0) stdOracles (decMatch (v 0) (v 2))
            (fun i => v ⟨i.1 + 5, by omega⟩) (decTree (v 0) (v 3)) ∧
          (decMatch (v 0) (v 4)).Extends (decMatch (v 0) (v 2)) ∧
          (decTree (v 0) (v 3)).ReachesLeaf (decMatch (v 0) (v 4)) true :=
        ⟨hrep.1, hrep.2.1, he.1, hrep.2.2, he.2.2, hr1.2.2.2⟩
      let hex := (hcond.2.2.2.1.2 (decMatch (v 0) (v 4)) hcond.2.2.2.2.1).1 hcond.2.2.2.2.2
      have hp_eq : pT.realize (Sum.elim Empty.elim v) = hex.choose.1 := by
        change natFunMap (MetaFunc.memRPigeon t) v = _
        exact natFunMap_memRPigeon t hcond
      have hh_eq : hT.realize (Sum.elim Empty.elim v) = hex.choose_spec.choose.1 := by
        change natFunMap (MetaFunc.memRHole t) v = _
        exact natFunMap_memRHole t hcond
      have hspec := hex.choose_spec.choose_spec
      refine ⟨?_, ?_⟩
      · rw [hp_eq, hh_eq]; exact hspec.1
      · change isMatchCode (v 0) (v 4) ∧
          ∃ (hp0 : pT.realize (Sum.elim Empty.elim v) < v 0 + 1)
            (hh0 : hT.realize (Sum.elim Empty.elim v) < v 0),
            (decMatch (v 0) (v 4)).toFun ⟨pT.realize (Sum.elim Empty.elim v), hp0⟩ =
              some ⟨hT.realize (Sum.elim Empty.elim v), hh0⟩
        rw [hp_eq, hh_eq]
        exact ⟨he.1, hex.choose.2, hex.choose_spec.choose.2, hspec.2⟩)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ w)))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    realize_mTreeRep_ms, realize_mMatchExt_ms, realize_mTreeReaches_ms, realize_batToMetaTerm_ms,
    realize_mPair_ms, realize_mMatchEdge_ms, realize_m1_ms, realize_mv_ms, pT, hT, args, wT,
    Term.realize, realize_cons_vec, Fin.cons_zero, cons_val_1, cons_val_2, cons_val_3,
    cons_val_4] at ht
  rw [cons5_tail] at ht
  exact ht h hext hreach

theorem ms_treeRep_memR_false {ar : ℕ} {t : BATerm ar} {m d r T τ p h0 : MStar}
    {w : Fin ar → MStar}
    (h : msTreeRep (.memR t) m d r T w) (hext : msMatchExt m τ r)
    (hreach : msTreeReaches m T τ msZero) (hp : msLt p (msAdd m msOne)) (hh : msLt h0 m)
    (heq : t.eval msArithStruct w = msPair p h0) :
    let h' := msMemRAltHole t m d r T τ p h0 w
    h' ≠ h0 ∧ msMatchEdge m τ p h' := by
  let wT : Fin ar → MTerm (ar + 7) := fun i => mv ⟨i.1 + 7, by omega⟩
  let args : Fin (ar + 7) → MTerm (ar + 7) :=
    Fin.cons (mv 0) (Fin.cons (mv 1) (Fin.cons (mv 2) (Fin.cons (mv 3)
      (Fin.cons (mv 4) (Fin.cons (mv 5) (Fin.cons (mv 6) wT))))))
  let altT : MTerm (ar + 7) := Term.func (MetaFunc.memRAltHole t) args
  have ht := transfer_univ (k := ar + 7)
    (mTreeRep (.memR t) (mv 0) (mv 1) (mv 2) (mv 3) wT ⟹
      mMatchExt (mv 0) (mv 4) (mv 2) ⟹
      mTreeReaches (mv 0) (mv 3) (mv 4) m0 ⟹
      mLt (mv 5) (mAdd (mv 0) m1) ⟹
      mLt (mv 6) (mv 0) ⟹
      (batToMetaTerm wT t =' mPair (mv 5) (mv 6)) ⟹
      (∼(altT =' mv 6) ⊓ mMatchEdge (mv 0) (mv 4) (mv 5) altT))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, realize_mTreeRep_nat, realize_mLt_nat, realize_mAdd_nat,
        realize_m1_nat, realize_batToMetaTerm_nat, realize_mPair_nat, realize_mv_nat, wT]
      intro hrep he hr0 hp' hh' hpair
      have hcond : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧ isMatchCode (v 0) (v 4) ∧
          TreeRep (v 1) (RelFormula.memR t) (v 0) stdOracles (decMatch (v 0) (v 2))
            (fun i => v ⟨i.1 + 7, by omega⟩) (decTree (v 0) (v 3)) ∧
          (decMatch (v 0) (v 4)).Extends (decMatch (v 0) (v 2)) ∧
          (decTree (v 0) (v 3)).ReachesLeaf (decMatch (v 0) (v 4)) false ∧
          ∃ (hp0 : v 5 < v 0 + 1) (hh0 : v 6 < v 0),
            t.eval StdModel (fun i => v ⟨i.1 + 7, by omega⟩) = cantorPair (v 5) (v 6) :=
        ⟨hrep.1, hrep.2.1, he.1, hrep.2.2, he.2.2, hr0.2.2.2, ⟨hp', hh', hpair⟩⟩
      let hex := (hcond.2.2.2.1.2 (decMatch (v 0) (v 4)) hcond.2.2.2.2.1).2
        hcond.2.2.2.2.2.1 ⟨v 5, hcond.2.2.2.2.2.2.choose⟩
        ⟨v 6, hcond.2.2.2.2.2.2.choose_spec.choose⟩ hcond.2.2.2.2.2.2.choose_spec.choose_spec
      have halt_eq : altT.realize (Sum.elim Empty.elim v) = hex.choose.1 := by
        change natFunMap (MetaFunc.memRAltHole t) v = _
        exact natFunMap_memRAltHole t hcond
      have hspec := hex.choose_spec
      refine ⟨?_, ?_⟩
      · rw [halt_eq]; intro hne; exact hspec.1 (Fin.ext hne)
      · change isMatchCode (v 0) (v 4) ∧
          ∃ (hp0 : v 5 < v 0 + 1) (hh0 : altT.realize (Sum.elim Empty.elim v) < v 0),
            (decMatch (v 0) (v 4)).toFun ⟨v 5, hp0⟩ =
              some ⟨altT.realize (Sum.elim Empty.elim v), hh0⟩
        rw [halt_eq]
        exact ⟨he.1, hp', hex.choose.2, hspec.2⟩)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ (Fin.cons p (Fin.cons h0 w)))))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_mTreeRep_ms, realize_mMatchExt_ms,
    realize_mTreeReaches_ms, realize_mLt_ms, realize_mAdd_ms, realize_m1_ms,
    realize_batToMetaTerm_ms, realize_mPair_ms, realize_mMatchEdge_ms, realize_m0_ms,
    realize_mv_ms, altT, args, wT, Term.realize, realize_cons_vec,
    Fin.cons_zero, cons_val_1, cons_val_2, cons_val_3, cons_val_4, cons_val_5, cons_val_6] at ht
  have hwt : (fun i : Fin ar =>
      (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ (Fin.cons p (Fin.cons h0 w)))))) :
        Fin (ar + 7) → MStar) ⟨i.1 + 7, by omega⟩) = w := by ext i; rfl
  rw [hwt] at ht
  exact ht h hext hreach hp hh heq

theorem ms_treeRep_bot {ar : ℕ} {m d r T τ : MStar} {w : Fin ar → MStar}
    (h : msTreeRep .bot m d r T w) (hext : msMatchExt m τ r) :
    ¬ msTreeReaches m T τ msOne := by
  let wT : Fin ar → MTerm (ar + 5) := fun i => mv ⟨i.1 + 5, by omega⟩
  have ht := transfer_univ (k := ar + 5)
    (mTreeRep .bot (mv 0) (mv 1) (mv 2) (mv 3) wT ⟹
      mMatchExt (mv 0) (mv 4) (mv 2) ⟹
      ∼(mTreeReaches (mv 0) (mv 3) (mv 4) m1))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_mTreeRep_nat]
      intro hrep he hr1
      exact hrep.2.2.2 (decMatch (v 0) (v 4)) he.2.2 hr1.2.2.2)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ w)))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_mTreeRep_ms,
    realize_mMatchExt_ms, realize_mTreeReaches_ms, realize_m1_ms, realize_mv_ms, wT,
    Fin.cons_zero] at ht
  rw [cons5_tail] at ht
  exact ht h hext

theorem ms_treeRep_imp {ar : ℕ} {φ₁ φ₂ : RelFormula ar} {m d r T : MStar} {w : Fin ar → MStar}
    (h : msTreeRep (.imp φ₁ φ₂) m d r T w) :
    let T₁ := msImpLeft φ₁ φ₂ m d r T w
    let T₂ := msImpRight φ₁ φ₂ m d r T w
    msTreeRep φ₁ m d r T₁ w ∧ msTreeRep φ₂ m d r T₂ w ∧
    (∀ τ, msMatchExt m τ r → msTreeReaches m T τ msOne →
      msTreeReaches m T₁ τ msZero ∨ msTreeReaches m T₂ τ msOne) ∧
    (∀ τ, msMatchExt m τ r → msTreeReaches m T τ msZero →
      msTreeReaches m T₁ τ msOne ∧ msTreeReaches m T₂ τ msZero) := by
  let wT : Fin ar → MTerm (ar + 5) := fun i => mv ⟨i.1 + 5, by omega⟩
  let args : Fin (ar + 4) → MTerm (ar + 5) :=
    Fin.cons (mv 0) (Fin.cons (mv 1) (Fin.cons (mv 2) (Fin.cons (mv 3) wT)))
  let T₁ : MTerm (ar + 5) := Term.func (MetaFunc.impLeft φ₁ φ₂) args
  let T₂ : MTerm (ar + 5) := Term.func (MetaFunc.impRight φ₁ φ₂) args
  have ht := transfer_univ (k := ar + 5)
    (mTreeRep (.imp φ₁ φ₂) (mv 0) (mv 1) (mv 2) (mv 3) wT ⟹
      (mTreeRep φ₁ (mv 0) (mv 1) (mv 2) T₁ wT ⊓
        mTreeRep φ₂ (mv 0) (mv 1) (mv 2) T₂ wT ⊓
        (mMatchExt (mv 0) (mv 4) (mv 2) ⟹
          ((mTreeReaches (mv 0) (mv 3) (mv 4) m1 ⟹
              (mTreeReaches (mv 0) T₁ (mv 4) m0 ⊔ mTreeReaches (mv 0) T₂ (mv 4) m1)) ⊓
            (mTreeReaches (mv 0) (mv 3) (mv 4) m0 ⟹
              (mTreeReaches (mv 0) T₁ (mv 4) m1 ⊓ mTreeReaches (mv 0) T₂ (mv 4) m0))))))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
        realize_mTreeRep_nat, realize_mv_nat, wT]
      intro hrep
      have hcond : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧
          TreeRep (v 1) (RelFormula.imp φ₁ φ₂) (v 0) stdOracles (decMatch (v 0) (v 2))
            (fun i => v ⟨i.1 + 5, by omega⟩) (decTree (v 0) (v 3)) :=
        ⟨hrep.1, hrep.2.1, hrep.2.2⟩
      let U₁ := hcond.2.2.2.choose
      let U₂ := hcond.2.2.2.choose_spec.choose
      have hspec := hcond.2.2.2.choose_spec.choose_spec
      have hT1_eq : T₁.realize (Sum.elim Empty.elim v) = encTree ⟨v 0, U₁⟩ := by
        dsimp only [T₁, args, Term.realize]
        change natFunMap (MetaFunc.impLeft φ₁ φ₂)
          (Fin.cons (v 0) (Fin.cons (v 1) (Fin.cons (v 2)
            (Fin.cons (v 3) (fun i => v ⟨i.1 + 5, by omega⟩))))) = _
        exact natFunMap_impLeft φ₁ φ₂ hcond
      have hT2_eq : T₂.realize (Sum.elim Empty.elim v) = encTree ⟨v 0, U₂⟩ := by
        dsimp only [T₂, args, Term.realize]
        change natFunMap (MetaFunc.impRight φ₁ φ₂)
          (Fin.cons (v 0) (Fin.cons (v 1) (Fin.cons (v 2)
            (Fin.cons (v 3) (fun i => v ⟨i.1 + 5, by omega⟩))))) = _
        exact natFunMap_impRight φ₁ φ₂ hcond
      refine ⟨⟨?_, ?_⟩, fun he => ⟨fun hr1 => ?_, fun hr0 => ?_⟩⟩
      · rw [hT1_eq, decTree_encTree]; exact ⟨hrep.1, ⟨U₁, rfl⟩, hspec.1⟩
      · rw [hT2_eq, decTree_encTree]; exact ⟨hrep.1, ⟨U₂, rfl⟩, hspec.2.1⟩
      · rcases hspec.2.2.1 (decMatch (v 0) (v 4)) he.2.2 hr1.2.2.2 with h1f | h2t
        · left
          change isTreeCode (v 0) (T₁.realize (Sum.elim Empty.elim v)) ∧
            isMatchCode (v 0) (v 4) ∧ (0 = 0 ∨ 0 = 1) ∧
            (decTree (v 0) (T₁.realize (Sum.elim Empty.elim v))).ReachesLeaf
              (decMatch (v 0) (v 4)) (decide (0 = 1))
          rw [hT1_eq, decTree_encTree]
          exact ⟨⟨U₁, rfl⟩, he.1, Or.inl rfl, h1f⟩
        · right
          change isTreeCode (v 0) (T₂.realize (Sum.elim Empty.elim v)) ∧
            isMatchCode (v 0) (v 4) ∧ (1 = 0 ∨ 1 = 1) ∧
            (decTree (v 0) (T₂.realize (Sum.elim Empty.elim v))).ReachesLeaf
              (decMatch (v 0) (v 4)) (decide (1 = 1))
          rw [hT2_eq, decTree_encTree]
          exact ⟨⟨U₂, rfl⟩, he.1, Or.inr rfl, h2t⟩
      · rcases hspec.2.2.2 (decMatch (v 0) (v 4)) he.2.2 hr0.2.2.2 with ⟨h1t, h2f⟩
        refine ⟨?_, ?_⟩
        · change isTreeCode (v 0) (T₁.realize (Sum.elim Empty.elim v)) ∧
            isMatchCode (v 0) (v 4) ∧ (1 = 0 ∨ 1 = 1) ∧
            (decTree (v 0) (T₁.realize (Sum.elim Empty.elim v))).ReachesLeaf
              (decMatch (v 0) (v 4)) (decide (1 = 1))
          rw [hT1_eq, decTree_encTree]
          exact ⟨⟨U₁, rfl⟩, he.1, Or.inr rfl, h1t⟩
        · change isTreeCode (v 0) (T₂.realize (Sum.elim Empty.elim v)) ∧
            isMatchCode (v 0) (v 4) ∧ (0 = 0 ∨ 0 = 1) ∧
            (decTree (v 0) (T₂.realize (Sum.elim Empty.elim v))).ReachesLeaf
              (decMatch (v 0) (v 4)) (decide (0 = 1))
          rw [hT2_eq, decTree_encTree]
          exact ⟨⟨U₂, rfl⟩, he.1, Or.inl rfl, h2f⟩)
  have h0 := ht (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons r w)))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_mTreeRep_ms, realize_mMatchExt_ms, realize_mTreeReaches_ms, realize_m0_ms,
    realize_m1_ms, realize_mv_ms, T₁, T₂, args, wT, Term.realize, realize_cons_vec,
    Fin.cons_zero, cons_val_1, cons_val_2, cons_val_3] at h0
  rw [cons5_tail] at h0
  have hbase := h0 h
  refine ⟨hbase.1.1, hbase.1.2, fun τ hext hr1 => ?_, fun τ hext hr0 => ?_⟩
  · have hτ := ht (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ w)))))
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      realize_mTreeRep_ms, realize_mMatchExt_ms, realize_mTreeReaches_ms, realize_m0_ms,
      realize_m1_ms, realize_mv_ms, T₁, T₂, args, wT, Term.realize, realize_cons_vec,
      Fin.cons_zero, cons_val_1, cons_val_2, cons_val_3, cons_val_4] at hτ
    rw [cons5_tail] at hτ
    exact ((hτ h).2 hext).1 hr1
  · have hτ := ht (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ w)))))
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      realize_mTreeRep_ms, realize_mMatchExt_ms, realize_mTreeReaches_ms, realize_m0_ms,
      realize_m1_ms, realize_mv_ms, T₁, T₂, args, wT, Term.realize, realize_cons_vec,
      Fin.cons_zero, cons_val_1, cons_val_2, cons_val_3, cons_val_4] at hτ
    rw [cons5_tail] at hτ
    exact ((hτ h).2 hext).2 hr0

theorem ms_treeRep_bAllNum_sub {ar : ℕ} {bnd : BATerm ar} {ψ : RelFormula (ar + 1)}
    {m d r T x : MStar} {w : Fin ar → MStar}
    (h : msTreeRep (.bAllNum bnd ψ) m d r T w) (hx : msLt x (bnd.eval msArithStruct w)) :
    msTreeRep ψ m d r (msBAllSub bnd ψ m d r T x w) (Fin.cons x w) := by
  let wT : Fin ar → MTerm (ar + 5) := fun i => mv ⟨i.1 + 5, by omega⟩
  let args : Fin (ar + 5) → MTerm (ar + 5) :=
    Fin.cons (mv 0) (Fin.cons (mv 1) (Fin.cons (mv 2) (Fin.cons (mv 3) (Fin.cons (mv 4) wT))))
  let subT : MTerm (ar + 5) := Term.func (MetaFunc.bAllSub bnd ψ) args
  have ht := transfer_univ (k := ar + 5)
    (mTreeRep (.bAllNum bnd ψ) (mv 0) (mv 1) (mv 2) (mv 3) wT ⟹
      mLt (mv 4) (batToMetaTerm wT bnd) ⟹
      mTreeRep ψ (mv 0) (mv 1) (mv 2) subT (Fin.cons (mv 4) wT))
    (fun v => by
      simp only [BoundedFormula.realize_imp, realize_mTreeRep_nat, realize_mLt_nat,
        realize_batToMetaTerm_nat, realize_mv_nat, wT]
      intro hrep hxv
      have hcond : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧
          TreeRep (v 1) (RelFormula.bAllNum bnd ψ) (v 0) stdOracles (decMatch (v 0) (v 2))
            (fun i => v ⟨i.1 + 5, by omega⟩) (decTree (v 0) (v 3)) ∧
          v 4 < bnd.eval StdModel (fun i => v ⟨i.1 + 5, by omega⟩) :=
        ⟨hrep.1, hrep.2.1, hrep.2.2, hxv⟩
      let U := hcond.2.2.1.2.choose ⟨v 4, hcond.2.2.2⟩
      have hsub_eq : subT.realize (Sum.elim Empty.elim v) = encTree ⟨v 0, U⟩ := by
        change natFunMap (MetaFunc.bAllSub bnd ψ) v = _
        exact natFunMap_bAllSub bnd ψ hcond
      rw [hsub_eq, decTree_encTree]
      refine ⟨hrep.1, ⟨U, rfl⟩, ?_⟩
      have h1 := hcond.2.2.1.2.choose_spec.1 ⟨v 4, hcond.2.2.2⟩
      have hvec : Fin.cons (v 4) (fun i : Fin ar => v ⟨i.1 + 5, by omega⟩) =
          fun i : Fin (ar + 1) =>
            (Fin.cons (α := fun _ => MTerm (ar + 5)) (mv (k := ar + 5) 4)
              (fun j : Fin ar => mv (k := ar + 5) ⟨j.1 + 5, by omega⟩) i).realize
              (Sum.elim Empty.elim v) := by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      rwa [← hvec])
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons x w)))))
  simp only [BoundedFormula.realize_imp, realize_mTreeRep_ms, realize_mLt_ms,
    realize_batToMetaTerm_ms, realize_mv_ms, subT, args, wT, Term.realize, realize_cons_vec,
    Fin.cons_zero, cons_val_1, cons_val_2, cons_val_3, cons_val_4] at ht
  rw [cons5_tail] at ht
  exact ht h hx

theorem ms_treeRep_bAllNum_true {ar : ℕ} {bnd : BATerm ar} {ψ : RelFormula (ar + 1)}
    {m d r T τ x τ' : MStar} {w : Fin ar → MStar}
    (h : msTreeRep (.bAllNum bnd ψ) m d r T w) (hext : msMatchExt m τ r)
    (hreach : msTreeReaches m T τ msOne) (hx : msLt x (bnd.eval msArithStruct w))
    (hext' : msMatchExt m τ' τ) :
    ¬ msTreeReaches m (msBAllSub bnd ψ m d r T x w) τ' msZero := by
  let wT : Fin ar → MTerm (ar + 7) := fun i => mv ⟨i.1 + 7, by omega⟩
  let subArgs : Fin (ar + 5) → MTerm (ar + 7) :=
    Fin.cons (mv 0) (Fin.cons (mv 1) (Fin.cons (mv 2) (Fin.cons (mv 3) (Fin.cons (mv 5) wT))))
  let subT : MTerm (ar + 7) := Term.func (MetaFunc.bAllSub bnd ψ) subArgs
  have ht := transfer_univ (k := ar + 7)
    (mTreeRep (.bAllNum bnd ψ) (mv 0) (mv 1) (mv 2) (mv 3) wT ⟹
      mMatchExt (mv 0) (mv 4) (mv 2) ⟹
      mTreeReaches (mv 0) (mv 3) (mv 4) m1 ⟹
      mLt (mv 5) (batToMetaTerm wT bnd) ⟹
      mMatchExt (mv 0) (mv 6) (mv 4) ⟹
      ∼(mTreeReaches (mv 0) subT (mv 6) m0))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_mTreeRep_nat,
        realize_mLt_nat, realize_batToMetaTerm_nat, realize_mv_nat, wT]
      intro hrep he hr1 hxv he' hr0
      have hcond : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧
          TreeRep (v 1) (RelFormula.bAllNum bnd ψ) (v 0) stdOracles (decMatch (v 0) (v 2))
            (fun i => v ⟨i.1 + 7, by omega⟩) (decTree (v 0) (v 3)) ∧
          v 5 < bnd.eval StdModel (fun i => v ⟨i.1 + 7, by omega⟩) :=
        ⟨hrep.1, hrep.2.1, hrep.2.2, hxv⟩
      let U := hcond.2.2.1.2.choose ⟨v 5, hcond.2.2.2⟩
      have hsub_eq : subT.realize (Sum.elim Empty.elim v) = encTree ⟨v 0, U⟩ := by
        dsimp only [subT, subArgs, Term.realize]
        change natFunMap (MetaFunc.bAllSub bnd ψ)
          (Fin.cons (v 0) (Fin.cons (v 1) (Fin.cons (v 2)
            (Fin.cons (v 3) (Fin.cons (v 5) (fun i => v ⟨i.1 + 7, by omega⟩)))))) = _
        exact natFunMap_bAllSub bnd ψ hcond
      have hr0' : (decTree (v 0) (subT.realize (Sum.elim Empty.elim v))).ReachesLeaf
          (decMatch (v 0) (v 6)) false := hr0.2.2.2
      rw [hsub_eq, decTree_encTree] at hr0'
      exact hcond.2.2.1.2.choose_spec.2.1 (decMatch (v 0) (v 4)) he.2.2 hr1.2.2.2
        ⟨v 5, hcond.2.2.2⟩ (decMatch (v 0) (v 6)) he'.2.2 hr0')
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ (Fin.cons x (Fin.cons τ' w)))))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_mTreeRep_ms,
    realize_mMatchExt_ms, realize_mTreeReaches_ms, realize_mLt_ms, realize_batToMetaTerm_ms,
    realize_m0_ms, realize_m1_ms, realize_mv_ms, subT, subArgs, wT, Term.realize,
    realize_cons_vec, Fin.cons_zero, cons_val_1, cons_val_2, cons_val_3, cons_val_4,
    cons_val_5, cons_val_6] at ht
  have hwt : (fun i : Fin ar =>
      (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ (Fin.cons x (Fin.cons τ' w)))))) :
        Fin (ar + 7) → MStar) ⟨i.1 + 7, by omega⟩) = w := by ext i; rfl
  rw [hwt] at ht
  exact ht h hext hreach hx hext'

theorem ms_treeRep_bAllNum_false {ar : ℕ} {bnd : BATerm ar} {ψ : RelFormula (ar + 1)}
    {m d r T τ : MStar} {w : Fin ar → MStar}
    (h : msTreeRep (.bAllNum bnd ψ) m d r T w) (hext : msMatchExt m τ r)
    (hreach : msTreeReaches m T τ msZero) :
    let x := msBAllWit bnd ψ m d r T τ w
    msLt x (bnd.eval msArithStruct w) ∧
    msTreeReaches m (msBAllSub bnd ψ m d r T x w) τ msZero := by
  let wT : Fin ar → MTerm (ar + 5) := fun i => mv ⟨i.1 + 5, by omega⟩
  let witArgs : Fin (ar + 5) → MTerm (ar + 5) :=
    Fin.cons (mv 0) (Fin.cons (mv 1) (Fin.cons (mv 2) (Fin.cons (mv 3) (Fin.cons (mv 4) wT))))
  let witT : MTerm (ar + 5) := Term.func (MetaFunc.bAllWit bnd ψ) witArgs
  let subArgs : Fin (ar + 5) → MTerm (ar + 5) :=
    Fin.cons (mv 0) (Fin.cons (mv 1) (Fin.cons (mv 2) (Fin.cons (mv 3) (Fin.cons witT wT))))
  let subT : MTerm (ar + 5) := Term.func (MetaFunc.bAllSub bnd ψ) subArgs
  have ht := transfer_univ (k := ar + 5)
    (mTreeRep (.bAllNum bnd ψ) (mv 0) (mv 1) (mv 2) (mv 3) wT ⟹
      mMatchExt (mv 0) (mv 4) (mv 2) ⟹
      mTreeReaches (mv 0) (mv 3) (mv 4) m0 ⟹
      (mLt witT (batToMetaTerm wT bnd) ⊓ mTreeReaches (mv 0) subT (mv 4) m0))
    (fun v => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mTreeRep_nat,
        realize_mLt_nat, realize_batToMetaTerm_nat, realize_mv_nat, wT]
      intro hrep he hr0
      have hcondW : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧ isMatchCode (v 0) (v 4) ∧
          TreeRep (v 1) (RelFormula.bAllNum bnd ψ) (v 0) stdOracles (decMatch (v 0) (v 2))
            (fun i => v ⟨i.1 + 5, by omega⟩) (decTree (v 0) (v 3)) ∧
          (decMatch (v 0) (v 4)).Extends (decMatch (v 0) (v 2)) ∧
          (decTree (v 0) (v 3)).ReachesLeaf (decMatch (v 0) (v 4)) false :=
        ⟨hrep.1, hrep.2.1, he.1, hrep.2.2, he.2.2, hr0.2.2.2⟩
      let hex := hcondW.2.2.2.1.2.choose_spec.2.2 (decMatch (v 0) (v 4))
        hcondW.2.2.2.2.1 hcondW.2.2.2.2.2
      have hwit_eq : witT.realize (Sum.elim Empty.elim v) = hex.choose.1 := by
        change natFunMap (MetaFunc.bAllWit bnd ψ) v = _
        exact natFunMap_bAllWit bnd ψ hcondW
      have hcondS : isMatchCode (v 0) (v 2) ∧ isTreeCode (v 0) (v 3) ∧
          TreeRep (v 1) (RelFormula.bAllNum bnd ψ) (v 0) stdOracles (decMatch (v 0) (v 2))
            (fun i => v ⟨i.1 + 5, by omega⟩) (decTree (v 0) (v 3)) ∧
          witT.realize (Sum.elim Empty.elim v) <
            bnd.eval StdModel (fun i => v ⟨i.1 + 5, by omega⟩) :=
        ⟨hrep.1, hrep.2.1, hrep.2.2, hwit_eq ▸ hex.choose.2⟩
      have hsub_eq : subT.realize (Sum.elim Empty.elim v) =
          encTree ⟨v 0, hcondW.2.2.2.1.2.choose hex.choose⟩ := by
        dsimp only [subT, subArgs, Term.realize]
        change natFunMap (MetaFunc.bAllSub bnd ψ)
          (Fin.cons (v 0) (Fin.cons (v 1) (Fin.cons (v 2) (Fin.cons (v 3)
            (Fin.cons (witT.realize (Sum.elim Empty.elim v))
              (fun i => v ⟨i.1 + 5, by omega⟩)))))) = _
        rw [natFunMap_bAllSub bnd ψ hcondS]
        exact congrArg (fun x : Fin (bnd.eval StdModel (fun i => v ⟨i.1 + 5, by omega⟩)) =>
          encTree ⟨v 0, hcondW.2.2.2.1.2.choose x⟩) (Fin.ext hwit_eq)
      refine ⟨hwit_eq ▸ hex.choose.2, ?_⟩
      change isTreeCode (v 0) (subT.realize (Sum.elim Empty.elim v)) ∧
        isMatchCode (v 0) (v 4) ∧ (0 = 0 ∨ 0 = 1) ∧
        (decTree (v 0) (subT.realize (Sum.elim Empty.elim v))).ReachesLeaf
          (decMatch (v 0) (v 4)) (decide (0 = 1))
      rw [hsub_eq, decTree_encTree]
      exact ⟨⟨_, rfl⟩, he.1, Or.inl rfl, hex.choose_spec⟩)
    (Fin.cons m (Fin.cons d (Fin.cons r (Fin.cons T (Fin.cons τ w)))))
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_mTreeRep_ms,
    realize_mMatchExt_ms, realize_mTreeReaches_ms, realize_mLt_ms, realize_batToMetaTerm_ms,
    realize_m0_ms, realize_mv_ms, subT, subArgs, witT, witArgs, wT, Term.realize,
    realize_cons_vec, Fin.cons_zero, cons_val_1, cons_val_2, cons_val_3, cons_val_4] at ht
  rw [cons5_tail] at ht
  exact ht h hext hreach

end Papers.arxiv_2504_03320
