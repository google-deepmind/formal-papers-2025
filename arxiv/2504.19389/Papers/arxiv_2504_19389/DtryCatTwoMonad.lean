module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Lynch, Markus Lohmayer, "Directories:
   A Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems
   Theory", arXiv:2504.19389, https://arxiv.org/abs/2504.19389v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19389.DtryCat
public import Papers.arxiv_2504_19389.FinFamMonads

/-!
# The Directory 2-Monads `DtryCat`, `DtryCat_≅`, and `DtryCat((-)^{op})^{op}`

Formalization of Appendix C Theorem 2527 (`directories.tex` lines 2525–2594) and the companion
strict 2-monads used in Section 3.4 from Owen Lynch and Markus Lohmayer, *"Directories: A
Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems Theory"*
(`arXiv:2504.19389v2`).

## Main declarations

* `pathFamilyOrdFunctor`, `pathFamilyEqFunctor`, `pathFamilyEqFf`, `pathFamilyEqMonadHom`:
  lexicographically ordered and canonical-index `PathFamily` functors and the strict monad
  morphism `DtryCat₀ ⟶ FinFamFunEq`.
* `dtryCatFactoredMonad`, `dtryCatMonad`, `dtryCatTwoMonad`: Theorem 2527 strict 2-monad
  structure on `DtryCat` via Lemma `lemma:monad_factorization` and Lemma `lemma:unicity`.
* `dtryCatIsoMonad`, `dtryCatIsoTwoMonad`, `dtryCatOpTwoMonad`: companion strict 2-monads
  `DtryCat_≅` and `DtryCat((-)^{op})^{op}` with strict monad morphisms to `finFamEqMonad`,
  `dtryCatMonad`, and `finFamFunEqOpMonad`.
* `dtryCatTwoMonad_nonvacuity`: nontriviality and inhabited free 2-algebra witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory ConcreteCategory Opposite

universe u

/-! ### Section 1: Order Isomorphism Helpers for `Fin` and Lexicographic Sums -/

private lemma fin_strictMono_le {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ i : Fin n, i.1 ≤ (f i).1
  | ⟨0, _⟩ => Nat.zero_le _
  | ⟨k + 1, hk⟩ =>
    Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (fin_strictMono_le hf ⟨k, Nat.lt_of_succ_lt hk⟩)
      (hf (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)))

private lemma orderIso_fin_eq_cast {m n : ℕ} (e : Fin m ≃o Fin n) (h : m = n) (i : Fin m) :
    e i = Fin.cast h i := by
  subst h
  have hle := fin_strictMono_le e.symm.strictMono (e i)
  rw [e.symm_apply_apply] at hle
  exact Fin.ext (le_antisymm hle (fin_strictMono_le e.strictMono i))

private lemma fin_sum_castLE_succ {m : ℕ} (n : Fin m → ℕ) (i : Fin m) :
    (∑ k : Fin i.1, n (Fin.castLE i.2.le k)) + n i =
      ∑ k : Fin (i.1 + 1), n (Fin.castLE i.2 k) := by
  rw [Fin.sum_univ_castSucc]; rfl

private lemma fin_sum_castLE_mono {m : ℕ} (n : Fin m → ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    ∑ k : Fin a, n (Fin.castLE (hab.trans hb) k) ≤ ∑ k : Fin b, n (Fin.castLE hb k) := by
  induction hab with
  | refl => exact le_rfl
  | @step b' hab' ih =>
    have hb' : b' < m := Nat.lt_of_succ_le hb
    calc ∑ k : Fin a, n (Fin.castLE _ k)
        ≤ ∑ k : Fin b', n (Fin.castLE hb'.le k) := ih hb'.le
      _ ≤ (∑ k : Fin b', n (Fin.castLE hb'.le k)) + n ⟨b', hb'⟩ := Nat.le_add_right _ _
      _ = ∑ k : Fin (b' + 1), n (Fin.castLE hb k) := fin_sum_castLE_succ n ⟨b', hb'⟩

/-- `finSigmaFinEquiv` is strictly monotone for the lexicographic order on `Σₗ i, Fin (n i)`. -/
theorem strictMono_finSigmaFinEquiv {m : ℕ} (n : Fin m → ℕ) :
    StrictMono (fun p : Σₗ i : Fin m, Fin (n i) ↦ finSigmaFinEquiv (ofLex p)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hab
  change (finSigmaFinEquiv ⟨i₁, j₁⟩ : ℕ) < (finSigmaFinEquiv ⟨i₂, j₂⟩ : ℕ)
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  rcases Sigma.Lex.lt_def.mp hab with hi | ⟨hi, hj⟩
  · have hstep : (∑ k : Fin i₁.1, n (Fin.castLE i₁.2.le k)) + j₁.1 <
        (∑ k : Fin i₁.1, n (Fin.castLE i₁.2.le k)) + n i₁ := Nat.add_lt_add_left j₁.2 _
    have hle : ∑ k : Fin (i₁.1 + 1), n (Fin.castLE i₁.2 k) ≤
        ∑ k : Fin i₂.1, n (Fin.castLE i₂.2.le k) := fin_sum_castLE_mono n hi i₂.2.le
    rw [fin_sum_castLE_succ] at hstep
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hstep hle) (Nat.le_add_right _ _)
  · dsimp only [ofLex] at hi hj ⊢; subst hi; exact Nat.add_lt_add_left hj _

/-- Order isomorphism `(Σₗ i : Fin m, Fin (n i)) ≃o Fin (∑ i, n i)` underlying
`finSigmaFinEquiv`. -/
def finSigmaFinOrderIso {m : ℕ} (n : Fin m → ℕ) :
    (Σₗ i : Fin m, Fin (n i)) ≃o Fin (∑ i : Fin m, n i) :=
  StrictMono.orderIsoOfRightInverse _ (strictMono_finSigmaFinEquiv n)
    (fun k ↦ toLex (finSigmaFinEquiv.symm k)) (fun k ↦ finSigmaFinEquiv.apply_symm_apply k)

private noncomputable def sigmaLexOrderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    {P : α → Type*} {Q : β → Type*} [∀ a, LinearOrder (P a)] [∀ b, LinearOrder (Q b)]
    (e₁ : α ≃o β) (e₂ : ∀ a, P a ≃o Q (e₁ a)) : (Σₗ a, P a) ≃o (Σₗ b, Q b) :=
  let toF : (Σₗ a, P a) → (Σₗ b, Q b) := fun p ↦ toLex ⟨e₁ (ofLex p).1, e₂ (ofLex p).1 (ofLex p).2⟩
  let invF : (Σₗ b, Q b) → (Σₗ a, P a) := fun q ↦
    toLex ⟨e₁.symm (ofLex q).1, (e₂ (e₁.symm (ofLex q).1)).symm
      (cast (congrArg Q (e₁.apply_symm_apply (ofLex q).1).symm) (ofLex q).2)⟩
  StrictMono.orderIsoOfRightInverse toF
    (fun ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ hab ↦ by
      rcases Sigma.Lex.lt_def.mp hab with ha | ⟨ha, hx⟩
      · exact Sigma.Lex.lt_def.mpr (Or.inl (e₁.strictMono ha))
      · dsimp only [ofLex] at ha hx ⊢; subst ha
        exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, (e₂ a₁).strictMono hx⟩))
    invF fun q ↦ by
      rcases q with ⟨b, y⟩
      have h1 : (e₂ (e₁.symm b)) ((e₂ (e₁.symm b)).symm
          (cast (congrArg Q (e₁.apply_symm_apply b).symm) y)) =
          cast (congrArg Q (e₁.apply_symm_apply b).symm) y :=
        (e₂ (e₁.symm b)).apply_symm_apply _
      exact congrArg toLex (Sigma.ext (e₁.apply_symm_apply b) ((heq_of_eq h1).trans (cast_heq _ y)))

private lemma canonicalOrderIsoFin_cast {Sym : Type u} [LinearOrder Sym]
    {U₁ U₂ : (prefixFreePFunctor Sym).A} (h : U₁ = U₂) (i : Fin (Nat.card U₁.1)) :
    (canonicalOrderIsoFin U₁.1 i).1 =
      (canonicalOrderIsoFin U₂.1 (Fin.cast (congrArg (fun U ↦ Nat.card U.1) h) i)).1 := by
  subst h; rfl

private lemma canonicalOrderIsoFin_symm_cast {Sym : Type u} [LinearOrder Sym]
    {U₁ U₂ : (prefixFreePFunctor Sym).A} (h : U₁ = U₂)
    (p : (prefixFreePFunctor Sym).B U₁) (q : (prefixFreePFunctor Sym).B U₂) (hpq : p.1 = q.1) :
    ((canonicalOrderIsoFin U₁.1).symm p : ℕ) = ((canonicalOrderIsoFin U₂.1).symm q : ℕ) := by
  subst h; cases Subtype.ext hpq; rfl

private lemma canonicalOrderIsoFin_concat_card {Sym : Type u} [LinearOrder Sym]
    (U : (prefixFreePFunctor Sym).A)
    (V : (prefixFreePFunctor Sym).B U → (prefixFreePFunctor Sym).A) :
    Nat.card (prefixFreeConcat U V).1 =
      ∑ i : Fin (Nat.card U.1), Nat.card (V (canonicalOrderIsoFin U.1 i)).1 := by
  let eU := canonicalOrderIsoFin U.1
  let Φ : Fin (∑ i : Fin (Nat.card U.1), Nat.card (V (eU i)).1) ≃o
      (prefixFreePFunctor Sym).B (prefixFreeConcat U V) :=
    (finSigmaFinOrderIso (fun i ↦ Nat.card (V (eU i)).1)).symm.trans
      ((sigmaLexOrderIso eU fun i ↦ canonicalOrderIsoFin (V (eU i)).1).trans
        (prefixFreeConcatOrderIsoSigma U V))
  exact (Nat.card_congr Φ.toEquiv.symm).trans (by simp [eU])

private lemma canonicalOrderIsoFin_concat_apply {Sym : Type u} [LinearOrder Sym]
    (U : (prefixFreePFunctor Sym).A)
    (V : (prefixFreePFunctor Sym).B U → (prefixFreePFunctor Sym).A)
    (p : Fin (Nat.card (prefixFreeConcat U V).1)) :
    let eU := canonicalOrderIsoFin U.1
    let q := finSigmaFinEquiv.symm (Fin.cast (canonicalOrderIsoFin_concat_card U V) p)
    canonicalOrderIsoFin (prefixFreeConcat U V).1 p =
      prefixFreeConcatEquivSigma U V ⟨eU q.1, canonicalOrderIsoFin (V (eU q.1)).1 q.2⟩ := by
  intro eU q
  let Φ : Fin (∑ i : Fin (Nat.card U.1), Nat.card (V (eU i)).1) ≃o
      (prefixFreePFunctor Sym).B (prefixFreeConcat U V) :=
    (finSigmaFinOrderIso (fun i ↦ Nat.card (V (eU i)).1)).symm.trans
      ((sigmaLexOrderIso eU fun i ↦ canonicalOrderIsoFin (V (eU i)).1).trans
        (prefixFreeConcatOrderIsoSigma U V))
  have h := congrArg Φ
    (orderIso_fin_eq_cast ((canonicalOrderIsoFin (prefixFreeConcat U V).1).trans Φ.symm)
      (canonicalOrderIsoFin_concat_card U V) p)
  simp only [OrderIso.trans_apply, OrderIso.apply_symm_apply] at h
  exact h.trans rfl

private lemma finSigmaFinEquiv_symm_cast {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    {f₁ : Fin N₁ → ℕ} {f₂ : Fin N₂ → ℕ} (hf : ∀ i, f₁ i = f₂ (Fin.cast hN i))
    (x : Fin (∑ i, f₁ i)) (y : Fin (∑ j, f₂ j)) (hxy : x.1 = y.1) :
    (finSigmaFinEquiv.symm x).1 = Fin.cast hN.symm (finSigmaFinEquiv.symm y).1 ∧
      ((finSigmaFinEquiv.symm x).2 : ℕ) = ((finSigmaFinEquiv.symm y).2 : ℕ) := by
  subst hN; have hf' : f₁ = f₂ := funext hf; subst hf'
  obtain rfl : x = y := Fin.ext hxy; exact ⟨rfl, rfl⟩

/-- Equality of functors from object equality and equality after post-composing with a faithful
functor. -/
theorem functor_eq_of_comp_faithful {A B E : Type*} [Category* A] [Category* B] [Category* E]
    {F G : A ⥤ B} (H : B ⥤ E) [H.Faithful] (hobj : ∀ x, F.obj x = G.obj x)
    (hcomp : F ⋙ H = G ⋙ H) : F = G :=
  CategoryTheory.Functor.ext hobj fun {x y} f ↦ H.map_injective <| by
    have h := Functor.congr_hom hcomp f
    simpa only [Functor.comp_map, Functor.map_comp, eqToHom_map] using h

/-! ### Section 2: Ordered and Canonical-Index `PathFamily` Functors -/

private noncomputable def pathFamilyMor {Sym : Type u} {C : Cat.{u, u}}
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂) :
    pathFamilyObj (C := C) d₁ ⟶ pathFamilyObj (C := C) d₂ :=
  eqToHom (pathFamilyFunctor_obj Sym C d₁).symm ≫ (pathFamilyFunctor Sym C).map m ≫
    eqToHom (pathFamilyFunctor_obj Sym C d₂)

private lemma pathFamilyMor_heq {Sym : Type u} {C : Cat.{u, u}}
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂) :
    (pathFamilyFunctor Sym C).map m ≍ pathFamilyMor m :=
  ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

private lemma pathFamilyMor_id {Sym : Type u} {C : Cat.{u, u}}
    (d : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C) :
    pathFamilyMor (𝟙 d) = 𝟙 (pathFamilyObj (C := C) d) := by simp [pathFamilyMor]

private lemma pathFamilyMor_comp {Sym : Type u} {C : Cat.{u, u}}
    {d₁ d₂ d₃ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C}
    (m : d₁ ⟶ d₂) (n : d₂ ⟶ d₃) :
    pathFamilyMor (m ≫ n) = pathFamilyMor m ≫ pathFamilyMor n := by
  simp [pathFamilyMor, Category.assoc]

/-- Lexicographically ordered `PathFamily` functor `DtryCat₀(C) ⥤ FinFamOrdFun C`
(`directories.tex` line 2536). -/
noncomputable def pathFamilyOrdFunctor (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C ⥤ FinFamOrdFun.{u} C where
  obj d := ⟨(dtryPaths Sym (d : Dtry Sym C)).1, inferInstance, inferInstance,
    dtryPathVal (α := C) d⟩
  map m := ⟨(pathFamilyMor m).hom.f, (pathFamilyMor m).hom.φ⟩
  map_id d := FinFamOrdFun.hom_hext (by rw [pathFamilyMor_id]; rfl)
    (fun _ ↦ by rw [pathFamilyMor_id]; rfl)
  map_comp m n := FinFamOrdFun.hom_hext (by rw [pathFamilyMor_comp]; rfl)
    (fun _ ↦ by rw [pathFamilyMor_comp]; rfl)

@[simp] theorem pathFamilyOrdFunctor_obj_I (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u})
    (d : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C) :
    ((pathFamilyOrdFunctor Sym C).obj d).I = (dtryPaths Sym (d : Dtry Sym C)).1 := by exact rfl

/-- Canonical-index `PathFamily` functor `DtryCat₀(C) ⥤ FinFamFunEq C`
(`directories.tex` lines 2534–2536). -/
noncomputable def pathFamilyEqFunctor (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C ⥤ FinFamFunEq C :=
  pathFamilyOrdFunctor Sym C ⋙ finFamOrdFunToFinFamFunEq.{u} C

lemma pathFamilyEqFunctor_def (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    pathFamilyEqFunctor Sym C = pathFamilyOrdFunctor Sym C ⋙ finFamOrdFunToFinFamFunEq.{u} C := by
  exact rfl

@[simp] theorem pathFamilyEqFunctor_obj_len (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u})
    (d : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C) :
    ((pathFamilyEqFunctor Sym C).obj d).len = Nat.card (dtryPaths Sym (d : Dtry Sym C)).1 := by
  exact rfl

@[simp] theorem pathFamilyEqFunctor_obj_obj (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u})
    (d : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C)
    (i : Fin ((pathFamilyEqFunctor Sym C).obj d).len) :
    ((pathFamilyEqFunctor Sym C).obj d).obj i =
      dtryPathVal (α := C) d (canonicalOrderIsoFin (dtryPaths Sym (d : Dtry Sym C)).1
        (Fin.cast (pathFamilyEqFunctor_obj_len Sym C d) i)) := by exact rfl

private lemma pathFamilyEqFunctor_map_f_val {Sym : Type u} [LinearOrder Sym] {C : Cat.{u, u}}
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂)
    (p : Fin ((pathFamilyEqFunctor Sym C).obj d₁).len) :
    (((pathFamilyEqFunctor Sym C).map m).f p : ℕ) = p.1 := by
  have h1 : dtryPaths Sym (d₁ : Dtry Sym C) = dtryPaths Sym (d₂ : Dtry Sym C) :=
    ((dtryPaths_map CatMor.src m.1).symm.trans (congrArg (dtryPaths Sym) m.2.1)).symm.trans
      ((dtryPaths_map CatMor.tgt m.1).symm.trans (congrArg (dtryPaths Sym) m.2.2))
  exact (canonicalOrderIsoFin_symm_cast h1.symm _
    (canonicalOrderIsoFin (dtryPaths Sym (d₁ : Dtry Sym C)).1 p)
    (pathFamilyFunctor_map_f_val Sym C m _)).trans
      (congrArg Fin.val ((canonicalOrderIsoFin (dtryPaths Sym (d₁ : Dtry Sym C)).1).symm_apply_apply
        p))

private lemma pathFamilyEqFunctor_map_φ_heq {Sym : Type u} [LinearOrder Sym] {C : Cat.{u, u}}
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂)
    (p : Fin ((pathFamilyEqFunctor Sym C).obj d₁).len)
    {pm : (prefixFreePFunctor Sym).B (dtryPaths Sym m.1)}
    (hp : pm.1 = (canonicalOrderIsoFin (dtryPaths Sym (d₁ : Dtry Sym C)).1
      (Fin.cast (pathFamilyEqFunctor_obj_len Sym C d₁) p)).1) :
    ((pathFamilyEqFunctor Sym C).map m).φ p ≍ (dtryPathVal m.1 pm).2.2 :=
  (comp_eqToHom_heq _ _).trans (pathFamilyFunctor_map_φ_heq Sym C m _ hp)

private noncomputable def ffMor {Sym : Type u} {C : Cat.{u, u}} {X Y : DtryCat Sym C} (u : X ⟶ Y) :
    pathFamilyObj (C := C) X.toDtry ⟶ pathFamilyObj (C := C) Y.toDtry :=
  eqToHom (pathFamilyFf_obj Sym C X).symm ≫ (pathFamilyFf Sym C).map u ≫
    eqToHom (pathFamilyFf_obj Sym C Y)

private lemma ffMor_eq {Sym : Type u} {C : Cat.{u, u}} {X Y : DtryCat Sym C} (u : X ⟶ Y) :
    ffMor u = u := by
  dsimp only [ffMor]
  exact eq_of_heq ((eqToHom_comp_heq _ _).trans
    ((comp_eqToHom_heq _ _).trans (pathFamilyFf_map_heq Sym C u)))

private noncomputable def dtryCatToFinFamOrdFun (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    DtryCat Sym C ⥤ FinFamOrdFun.{u} C where
  obj X := ⟨(dtryPaths Sym X.toDtry).1, inferInstance, inferInstance,
    dtryPathVal (α := C) X.toDtry⟩
  map u := ⟨(ffMor u).hom.f, (ffMor u).hom.φ⟩
  map_id X := FinFamOrdFun.hom_hext (by rw [ffMor_eq]; rfl) (fun _ ↦ by rw [ffMor_eq]; rfl)
  map_comp u v := FinFamOrdFun.hom_hext
    (by rw [ffMor_eq, ffMor_eq, ffMor_eq]; rfl)
    (fun _ ↦ by rw [ffMor_eq, ffMor_eq, ffMor_eq]; rfl)

private lemma pathFamilyBo_comp_dtryCatToFinFamOrdFun (Sym : Type u) [LinearOrder Sym]
    (C : Cat.{u, u}) :
    pathFamilyBo Sym C ⋙ dtryCatToFinFamOrdFun Sym C = pathFamilyOrdFunctor Sym C := by
  have hobj : ∀ d : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C,
      (pathFamilyBo Sym C ⋙ dtryCatToFinFamOrdFun Sym C).obj d =
        (pathFamilyOrdFunctor Sym C).obj d := fun d ↦ by
    change (dtryCatToFinFamOrdFun Sym C).obj ((pathFamilyBo Sym C).obj d) = _
    rw [pathFamilyBo_obj Sym C d]; rfl
  refine CategoryTheory.Functor.ext hobj fun {d₁ d₂} m ↦ ?_
  have hb : (pathFamilyBo Sym C).map m ≍ pathFamilyMor m :=
    (pathFamilyBo_map_heq Sym C m).trans (pathFamilyMor_heq m)
  refine eq_of_heq ?_
  have hL : (pathFamilyBo Sym C ⋙ dtryCatToFinFamOrdFun Sym C).map m ≍
      (pathFamilyOrdFunctor Sym C).map m := by
    change (⟨(ffMor ((pathFamilyBo Sym C).map m)).hom.f,
      (ffMor ((pathFamilyBo Sym C).map m)).hom.φ⟩ :
        (dtryCatToFinFamOrdFun Sym C).obj ((pathFamilyBo Sym C).obj d₁) ⟶
          (dtryCatToFinFamOrdFun Sym C).obj ((pathFamilyBo Sym C).obj d₂)) ≍ _
    rw [ffMor_eq]
    have hmk : ∀ {X₁ X₂ : DtryCat Sym C} (h₁ : X₁ = ⟨d₁⟩) (h₂ : X₂ = ⟨d₂⟩) (u : X₁ ⟶ X₂)
        (v : pathFamilyObj (C := C) d₁ ⟶ pathFamilyObj (C := C) d₂),
        u ≍ v → (⟨u.hom.f, u.hom.φ⟩ : (dtryCatToFinFamOrdFun Sym C).obj X₁ ⟶
          (dtryCatToFinFamOrdFun Sym C).obj X₂) ≍
          (⟨v.hom.f, v.hom.φ⟩ : (pathFamilyOrdFunctor Sym C).obj d₁ ⟶
            (pathFamilyOrdFunctor Sym C).obj d₂) := by
      rintro _ _ rfl rfl u _ rfl; rfl
    exact hmk (pathFamilyBo_obj Sym C d₁) (pathFamilyBo_obj Sym C d₂)
      ((pathFamilyBo Sym C).map m) (pathFamilyMor m) hb
  exact hL.trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

private noncomputable def dtryCatToFinFamOrdFun_fullyFaithful (Sym : Type u) [LinearOrder Sym]
    (C : Cat.{u, u}) : (dtryCatToFinFamOrdFun Sym C).FullyFaithful where
  preimage {X Y} γ := (dtryCatHomEquiv X Y).symm ⟨γ.f, γ.φ⟩
  map_preimage {X Y} γ := FinFamOrdFun.hom_hext
    (by
      change (ffMor ((dtryCatHomEquiv X Y).symm ⟨γ.f, γ.φ⟩)).hom.f = γ.f
      rw [ffMor_eq]; exact dtryCatHomEquiv_symm_f γ.f γ.φ)
    (fun p ↦ by
      change (ffMor ((dtryCatHomEquiv X Y).symm ⟨γ.f, γ.φ⟩)).hom.φ p ≍ γ.φ p
      rw [ffMor_eq]; exact dtryCatHomEquiv_symm_φ γ.f γ.φ p)
  preimage_map {X Y} u := by
    apply (dtryCatHomEquiv X Y).injective
    rw [(dtryCatHomEquiv X Y).apply_symm_apply]
    refine Sigma.ext ?_ ?_
    · change (ffMor u).hom.f = (dtryCatHomEquiv X Y u).1
      rw [ffMor_eq]; exact (dtryCatHomEquiv_apply_fst u).symm
    · refine Function.hfunext rfl fun p q hpq ↦ ?_
      cases eq_of_heq hpq
      change (ffMor u).hom.φ p ≍ (dtryCatHomEquiv X Y u).2 p
      rw [ffMor_eq]; exact (dtryCatHomEquiv_apply_snd u p).symm

/-- Canonical-index fully faithful factor `DtryCat Sym C ⥤ FinFamFunEq C`
(`directories.tex` line 2536). -/
noncomputable def pathFamilyEqFf (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    DtryCat Sym C ⥤ FinFamFunEq C :=
  dtryCatToFinFamOrdFun Sym C ⋙ finFamOrdFunToFinFamFunEq.{u} C

@[simp] theorem pathFamilyEqFf_obj_len (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u})
    (X : DtryCat Sym C) :
    ((pathFamilyEqFf Sym C).obj X).len = Nat.card (dtryPaths Sym X.toDtry).1 := by exact rfl

@[simp] theorem pathFamilyEqFf_obj_obj (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u})
    (X : DtryCat Sym C) (i : Fin ((pathFamilyEqFf Sym C).obj X).len) :
    ((pathFamilyEqFf Sym C).obj X).obj i =
      dtryPathVal (α := C) X.toDtry (canonicalOrderIsoFin (dtryPaths Sym X.toDtry).1
        (Fin.cast (pathFamilyEqFf_obj_len Sym C X) i)) := by exact rfl

theorem pathFamilyEqFf_map_f_val (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u})
    {X Y : DtryCat Sym C} (u : X ⟶ Y) (i : Fin ((pathFamilyEqFf Sym C).obj X).len) :
    (((pathFamilyEqFf Sym C).map u).f i : ℕ) =
      ((canonicalOrderIsoFin (dtryPaths Sym Y.toDtry).1).symm
        (u.hom.f (canonicalOrderIsoFin (dtryPaths Sym X.toDtry).1
          (Fin.cast (pathFamilyEqFf_obj_len Sym C X) i))) : ℕ) := by
  change ((canonicalOrderIsoFin (dtryPaths Sym Y.toDtry).1).symm
      ((ffMor u).hom.f (canonicalOrderIsoFin (dtryPaths Sym X.toDtry).1 i)) : ℕ) = _
  rw [ffMor_eq]; rfl

theorem pathFamilyEqFf_map_φ_heq (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u})
    {X Y : DtryCat Sym C} (u : X ⟶ Y) (i : Fin ((pathFamilyEqFf Sym C).obj X).len) :
    ((pathFamilyEqFf Sym C).map u).φ i ≍
      u.hom.φ (canonicalOrderIsoFin (dtryPaths Sym X.toDtry).1
        (Fin.cast (pathFamilyEqFf_obj_len Sym C X) i)) := by
  change (ffMor u).hom.φ (canonicalOrderIsoFin (dtryPaths Sym X.toDtry).1 i) ≫ eqToHom _ ≍ _
  refine (comp_eqToHom_heq _ _).trans ?_
  rw [ffMor_eq]; rfl

/-- Factorization identity `pathFamilyBo Sym C ⋙ pathFamilyEqFf Sym C = pathFamilyEqFunctor Sym C`.
-/
theorem pathFamilyBo_comp_pathFamilyEqFf (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    pathFamilyBo Sym C ⋙ pathFamilyEqFf Sym C = pathFamilyEqFunctor Sym C :=
  (Functor.assoc _ _ _).symm.trans
    (congrArg (· ⋙ finFamOrdFunToFinFamFunEq.{u} C)
      (pathFamilyBo_comp_dtryCatToFinFamOrdFun Sym C))

/-- `pathFamilyEqFf Sym C` is fully faithful. -/
theorem fullyFaithful_pathFamilyEqFf (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    fullyFaithful (pathFamilyEqFf Sym C).toCatHom := by
  have ff := (dtryCatToFinFamOrdFun_fullyFaithful Sym C).comp
    (finFamOrdFunEquivFinFamFunEq.{u} (C := C)).fullyFaithfulFunctor
  exact ⟨ff.full, ff.faithful⟩

/-! ### Section 3: Monad Morphism `DtryCat₀ ⟶ FinFamFunEq` (Theorem 2527, line 2536) -/

private lemma prefixFreeObj_snd_heq {Sym Y : Type u} {o₁ o₂ : (prefixFreePFunctor Sym).Obj Y}
    (e : o₁ = o₂) (p : (prefixFreePFunctor Sym).B o₁.fst)
    (q : (prefixFreePFunctor Sym).B o₂.fst) (hpq : p.1 = q.1) : o₁.snd p = o₂.snd q := by
  cases e; cases Subtype.ext hpq; rfl

private lemma dtryPathVal_map_val {Sym X Y : Type u} (f : X → Y) (d : Dtry Sym X)
    (p : (prefixFreePFunctor Sym).B (dtryPaths Sym
      ((dtryMonad Sym).toFunctor.map (TypeCat.ofHom f) d)))
    (q : (prefixFreePFunctor Sym).B (dtryPaths Sym d)) (hpq : p.1 = q.1) :
    dtryPathVal ((dtryMonad Sym).toFunctor.map (TypeCat.ofHom f) d) p = f (dtryPathVal d q) :=
  (dtryPathVal_map f d p).trans (congrArg (f ∘ dtryPathVal d) (Subtype.ext hpq))

private lemma dtryPathVal_map_eq {Sym X Y : Type u} {f : X → Y} {d : Dtry Sym X}
    {d' : Dtry Sym Y} (hd : (dtryMonad Sym).toFunctor.map (TypeCat.ofHom f) d = d')
    {p : (prefixFreePFunctor Sym).B (dtryPaths Sym d)}
    {q : (prefixFreePFunctor Sym).B (dtryPaths Sym d')} (hpq : p.1 = q.1) :
    f (dtryPathVal d p) = dtryPathVal d' q := by
  cases hd; exact (dtryPathVal_map_val f d q p hpq.symm).symm

private lemma dtryPathVal_congr {Sym X : Type u} {d₁ d₂ : Dtry Sym X} (hd : d₁ = d₂)
    (p : (dtryPaths Sym d₁).1) (q : (dtryPaths Sym d₂).1) (hpq : p.1 = q.1) :
    dtryPathVal d₁ p = dtryPathVal d₂ q := by
  subst hd; exact congrArg (dtryPathVal d₁) (Subtype.ext hpq)

private lemma dtryPaths_η (Sym X : Type u) (x : X) :
    dtryPaths Sym ((dtryMonad Sym).η.app X x) = prefixFreeNil Sym :=
  congrArg PFunctor.Obj.fst (dtryEquivPrefixFree_η Sym X x)

private lemma dtryPathVal_η (Sym X : Type u) (x : X)
    (p : (prefixFreePFunctor Sym).B (dtryPaths Sym ((dtryMonad Sym).η.app X x))) :
    dtryPathVal ((dtryMonad Sym).η.app X x) p = x :=
  prefixFreeObj_snd_heq (dtryEquivPrefixFree_η Sym X x) p
    ⟨p.1, (congrArg (fun U : (prefixFreePFunctor Sym).A ↦ p.1 ∈ U.1)
      (dtryPaths_η Sym X x)).mp p.2⟩ rfl

private lemma dtryPaths_μ (Sym X : Type u) (d : Dtry Sym (Dtry Sym X)) :
    dtryPaths Sym ((dtryMonad Sym).μ.app X d) =
      prefixFreeConcat (dtryPaths Sym d) (fun n ↦ dtryPaths Sym (dtryPathVal d n)) :=
  congrArg PFunctor.Obj.fst (dtryEquivPrefixFree_μ Sym X d)

private lemma dtryPathVal_μ (Sym X : Type u) (d : Dtry Sym (Dtry Sym X))
    (n : (prefixFreePFunctor Sym).B (dtryPaths Sym d))
    (m : (prefixFreePFunctor Sym).B (dtryPaths Sym (dtryPathVal d n)))
    (l : (prefixFreePFunctor Sym).B (dtryPaths Sym ((dtryMonad Sym).μ.app X d)))
    (hl : l.1 = n.1 ++ m.1) :
    dtryPathVal ((dtryMonad Sym).μ.app X d) l = dtryPathVal (dtryPathVal d n) m := by
  let U := dtryPaths Sym d
  let V := fun a : (prefixFreePFunctor Sym).B U ↦ dtryPaths Sym (dtryPathVal d a)
  let q : (prefixFreePFunctor Sym).B (prefixFreeConcat U V) :=
    prefixFreeConcatEquivSigma U V ⟨n, m⟩
  have h1 := prefixFreeObj_snd_heq (dtryEquivPrefixFree_μ Sym X d) l q hl
  refine h1.trans ?_
  change (dtryEquivPrefixFree Sym X (dtryPathVal d
    ((prefixFreeConcatEquivSigma U V).symm q).1)).snd
      ((prefixFreeConcatEquivSigma U V).symm q).2 = _
  rw [(prefixFreeConcatEquivSigma U V).symm_apply_apply]; rfl

private lemma pathFamilyEqFunctor_natural (Sym : Type u) [LinearOrder Sym]
    {C D : Cat.{u, u}} (K : C ⟶ D) :
    liftedCatFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym) K.toFunctor ⋙
        pathFamilyEqFunctor Sym D =
      pathFamilyEqFunctor Sym C ⋙ finFamFunEqMap K.toFunctor := by
  have hobj : ∀ d : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C,
      (liftedCatFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym) K.toFunctor ⋙
        pathFamilyEqFunctor Sym D).obj d =
      (pathFamilyEqFunctor Sym C ⋙ finFamFunEqMap K.toFunctor).obj d := fun d ↦ by
    have hU : dtryPaths Sym ((dtryMonad Sym).toFunctor.map (↾K.toFunctor.obj) (d : Dtry Sym C)) =
        dtryPaths Sym (d : Dtry Sym C) := dtryPaths_map K.toFunctor.obj d
    refine FinFamFunEq.ext' (congrArg (fun U : (prefixFreePFunctor Sym).A ↦ Nat.card U.1) hU)
      fun i ↦ dtryPathVal_map_val K.toFunctor.obj d _ _ (canonicalOrderIsoFin_cast hU i)
  refine finFamFunEq_functor_ext hobj (fun {d₁ d₂} m p ↦ ?_) (fun {d₁ d₂} m p ↦ ?_)
  · exact (pathFamilyEqFunctor_map_f_val _ p).trans
      ((Fin.val_cast _ p).symm.trans (pathFamilyEqFunctor_map_f_val m _).symm)
  · have hU : dtryPaths Sym ((dtryMonad Sym).toFunctor.map (↾K.toFunctor.obj) (d₁ : Dtry Sym C)) =
        dtryPaths Sym (d₁ : Dtry Sym C) := dtryPaths_map K.toFunctor.obj d₁
    have hm1 : dtryPaths Sym m.1 = dtryPaths Sym (d₁ : Dtry Sym C) :=
      (dtryPaths_map CatMor.src m.1).symm.trans (congrArg (dtryPaths Sym) m.2.1)
    let pC := Fin.cast (congrArg FinFamFunEq.len (hobj d₁)) p
    let p₁ := canonicalOrderIsoFin (dtryPaths Sym (d₁ : Dtry Sym C)).1 pC
    let pm := dtryPathCast hm1.symm p₁
    let pm' := dtryPathCast (dtryPaths_map (fun x : CatMor C ↦
      (⟨K.toFunctor.obj x.1, K.toFunctor.obj x.2.1,
        K.toFunctor.map x.2.2⟩ : CatMor D)) m.1).symm pm
    have hL := pathFamilyEqFunctor_map_φ_heq
      ((liftedCatFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym) K.toFunctor).map m) p
      (pm := pm') (canonicalOrderIsoFin_cast hU p).symm
    have hval : dtryPathVal ((liftedCatFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym)
        K.toFunctor).map m).1 pm' =
      (⟨K.toFunctor.obj (dtryPathVal m.1 pm).1, K.toFunctor.obj (dtryPathVal m.1 pm).2.1,
        K.toFunctor.map (dtryPathVal m.1 pm).2.2⟩ : CatMor D) :=
      dtryPathVal_map_val _ m.1 pm' pm rfl
    have hR : ((pathFamilyEqFunctor Sym C ⋙ finFamFunEqMap K.toFunctor).map m).φ pC ≍
        K.toFunctor.map (dtryPathVal m.1 pm).2.2 := by
      have hsrc : ((pathFamilyEqFunctor Sym C).obj d₁).obj pC = (dtryPathVal m.1 pm).1 :=
        (dtryPathVal_map_eq m.2.1 (p := pm) (q := p₁) rfl).symm
      have htgt : ((pathFamilyEqFunctor Sym C).obj d₂).obj
          (((pathFamilyEqFunctor Sym C).map m).f pC) = (dtryPathVal m.1 pm).2.1 := by
        have hfp : (canonicalOrderIsoFin (dtryPaths Sym (d₂ : Dtry Sym C)).1
            (((pathFamilyEqFunctor Sym C).map m).f pC)).1 = p₁.1 :=
          (congrArg Subtype.val ((canonicalOrderIsoFin _).apply_symm_apply _)).trans
            (pathFamilyFunctor_map_f_val Sym C m p₁)
        exact (dtryPathVal_map_eq m.2.2 (p := pm) (q := canonicalOrderIsoFin _ _) hfp.symm).symm
      have hfun : ∀ {a₁ a₂ b₁ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂) {f : a₁ ⟶ b₁} {g : a₂ ⟶ b₂},
          f ≍ g → K.toFunctor.map f ≍ K.toFunctor.map g := by
        rintro a₁ _ b₁ _ rfl rfl f _ rfl; rfl
      exact hfun hsrc htgt (pathFamilyEqFunctor_map_φ_heq m pC (pm := pm) rfl)
    rw [hval] at hL; exact hL.trans hR.symm

private lemma pathFamilyEqFunctor_app_η (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    liftCartesianMonadUnitFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym) C ⋙
        pathFamilyEqFunctor Sym C = finFamFunEqSingle C := by
  have hcard : ∀ x : C,
      ((liftCartesianMonadUnitFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym) C ⋙
        pathFamilyEqFunctor Sym C).obj x).len = ((finFamFunEqSingle C).obj x).len := fun x ↦ by
    change Nat.card (dtryPaths Sym ((dtryMonad Sym).η.app C x)).1 = 1
    rw [dtryPaths_η Sym C x]; change Nat.card ({[]} : Finset (Path Sym)) = 1; simp
  refine finFamFunEq_functor_ext
    (fun x ↦ FinFamFunEq.ext' (hcard x) fun i ↦ dtryPathVal_η Sym C x _)
    (fun {x y} f p ↦ by
      have hp : p.1 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq p.2 (hcard x))
      have hq : (((finFamFunEqSingle C).map f).f (Fin.cast (hcard x) p)).1 = 0 :=
        Nat.lt_one_iff.mp (((finFamFunEqSingle C).map f).f (Fin.cast (hcard x) p)).2
      exact (pathFamilyEqFunctor_map_f_val _ p).trans (hp.trans hq.symm))
    (fun {x y} f p ↦ by
      let pm : (prefixFreePFunctor Sym).B (dtryPaths Sym ((liftCartesianMonadUnitFunctor
          (dtryMonad Sym) (isCartesianMonad_dtry Sym) C).map f).1) :=
        ⟨[], (congrArg (fun U : (prefixFreePFunctor Sym).A ↦ [] ∈ U.1)
          (dtryPaths_η Sym (CatMor C) ⟨x, y, f⟩)).mpr (Finset.mem_singleton_self [])⟩
      have hp : (canonicalOrderIsoFin (dtryPaths Sym ((dtryMonad Sym).η.app C x)).1 p).1 = [] :=
        Finset.mem_singleton.mp ((congrArg (fun U : (prefixFreePFunctor Sym).A ↦ _ ∈ U.1)
          (dtryPaths_η Sym C x)).mp (canonicalOrderIsoFin _ p).2)
      have hL := pathFamilyEqFunctor_map_φ_heq
        ((liftCartesianMonadUnitFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym) C).map f) p
        (pm := pm) hp.symm
      have hval : dtryPathVal ((liftCartesianMonadUnitFunctor (dtryMonad Sym)
          (isCartesianMonad_dtry Sym) C).map f).1 pm = ⟨x, y, f⟩ :=
        dtryPathVal_η Sym (CatMor C) ⟨x, y, f⟩ pm
      rw [hval] at hL; exact hL)

private lemma pathFamilyEqFunctor_app_μ (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    liftCartesianMonadMulFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym) C ⋙
        pathFamilyEqFunctor Sym C =
      (liftedCatFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym)
        (D := Cat.of (FinFamFunEq C)) (pathFamilyEqFunctor Sym C) ⋙
        pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))) ⋙ finFamFunEqJoin C := by
  let T := dtryMonad Sym; let hT := isCartesianMonad_dtry Sym
  let L := liftedCatFunctor T hT (C := Cat.of (LiftedCat T hT C))
    (D := Cat.of (FinFamFunEq C)) (pathFamilyEqFunctor Sym C)
  let φ_mor : CatMor (LiftedCat T hT C) → CatMor (FinFamFunEq C) := fun m ↦
    ⟨(pathFamilyEqFunctor Sym C).obj m.1, (pathFamilyEqFunctor Sym C).obj m.2.1,
      (pathFamilyEqFunctor Sym C).map m.2.2⟩
  have hobj : ∀ D : LiftedCat T hT (Cat.of (LiftedCat T hT C)),
      (liftCartesianMonadMulFunctor T hT C ⋙ pathFamilyEqFunctor Sym C).obj D =
      ((L ⋙ pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))) ⋙ finFamFunEqJoin C).obj D := by
    intro D
    let U := dtryPaths Sym (D : Dtry Sym (Dtry Sym C))
    let V := fun n : (prefixFreePFunctor Sym).B U ↦ dtryPaths Sym (dtryPathVal D n)
    have hμObj : ((liftCartesianMonadMulFunctor T hT C).obj D : Dtry Sym C) = T.μ.app C D :=
      liftCartesianMonadMulFunctor_obj T hT C D
    have hUμ : dtryPaths Sym ((liftCartesianMonadMulFunctor T hT C).obj D : Dtry Sym C) =
        prefixFreeConcat U V := (congrArg (dtryPaths Sym) hμObj).trans (dtryPaths_μ Sym C D)
    have hUD' : dtryPaths Sym (L.obj D : Dtry Sym (FinFamFunEq C)) = U :=
      dtryPaths_map (pathFamilyEqFunctor Sym C).obj D
    have hlen_in : ∀ i : Fin (Nat.card (dtryPaths Sym (L.obj D : Dtry Sym (FinFamFunEq C))).1),
        (((L ⋙ pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj D).obj i).len =
        Nat.card (V (canonicalOrderIsoFin U.1
          (Fin.cast (congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) hUD') i))).1 :=
      fun i ↦ congrArg FinFamFunEq.len (dtryPathVal_map_val (pathFamilyEqFunctor Sym C).obj D _ _
        (canonicalOrderIsoFin_cast hUD' i))
    have hsum : (∑ i : Fin (Nat.card U.1), Nat.card (V (canonicalOrderIsoFin U.1 i)).1) =
        ∑ i : Fin (Nat.card (dtryPaths Sym (L.obj D : Dtry Sym (FinFamFunEq C))).1),
          (((L ⋙ pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj D).obj i).len :=
      Fintype.sum_equiv (finCongr (congrArg (fun W : (prefixFreePFunctor Sym).A ↦
        Nat.card W.1) hUD'.symm)) _ _ fun i ↦ by rw [hlen_in]; rfl
    have hlen : ((liftCartesianMonadMulFunctor T hT C ⋙ pathFamilyEqFunctor Sym C).obj D).len =
        (((L ⋙ pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))) ⋙
          finFamFunEqJoin C).obj D).len :=
      (congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) hUμ).trans
        ((canonicalOrderIsoFin_concat_card U V).trans hsum)
    refine FinFamFunEq.ext' hlen fun p ↦ ?_
    let p₁ := Fin.cast (congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) hUμ) p
    let p₂ := Fin.cast (canonicalOrderIsoFin_concat_card U V) p₁
    let q := finSigmaFinEquiv.symm p₂; let pR := Fin.cast hlen p; let qR := finSigmaFinEquiv.symm pR
    obtain ⟨hq1, hq2⟩ := finSigmaFinEquiv_symm_cast
      (f₁ := fun i ↦ Nat.card (V (canonicalOrderIsoFin U.1 i)).1)
      (f₂ := fun j ↦ (((L ⋙ pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj D).obj j).len)
      (congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) hUD'.symm)
      (fun i ↦ by
        rw [hlen_in]
        exact congrArg (fun k ↦ Nat.card (V (canonicalOrderIsoFin U.1 k)).1) (Fin.ext (by simp)))
      p₂ pR rfl
    have hLval : dtryPathVal ((liftCartesianMonadMulFunctor T hT C).obj D : Dtry Sym C)
        (canonicalOrderIsoFin _ p) =
        dtryPathVal (dtryPathVal D (canonicalOrderIsoFin U.1 q.1))
          (canonicalOrderIsoFin (V (canonicalOrderIsoFin U.1 q.1)).1 q.2) := by
      let l₀ : (prefixFreePFunctor Sym).B (dtryPaths Sym (T.μ.app C D)) :=
        dtryPathCast (congrArg (dtryPaths Sym) hμObj) (canonicalOrderIsoFin _ p)
      have hlp : l₀.1 = (canonicalOrderIsoFin U.1 q.1).1 ++
          (canonicalOrderIsoFin (V (canonicalOrderIsoFin U.1 q.1)).1 q.2).1 :=
        (canonicalOrderIsoFin_cast hUμ p).trans
          ((congrArg Subtype.val (canonicalOrderIsoFin_concat_apply U V p₁)).trans
            (prefixFreeConcatEquivSigma_apply_val U V _ _))
      exact (dtryPathVal_congr hμObj (canonicalOrderIsoFin _ p) l₀ rfl).trans
        (dtryPathVal_μ Sym C D _ _ l₀ hlp)
    have hq1' : q.1 = Fin.cast (congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) hUD')
        qR.1 := hq1
    have hRobj : ((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D)).obj qR.1 =
        (pathFamilyEqFunctor Sym C).obj (dtryPathVal D (canonicalOrderIsoFin U.1 q.1)) :=
      dtryPathVal_map_val (pathFamilyEqFunctor Sym C).obj D _ _
        ((canonicalOrderIsoFin_cast hUD' qR.1).trans
          (congrArg (fun k : Fin (Nat.card U.1) ↦ (canonicalOrderIsoFin U.1 k).1) hq1'.symm))
    have hRval : ∀ {X₁ X₂ : FinFamFunEq C} (hX : X₁ = X₂) (j₁ : Fin X₁.len) (j₂ : Fin X₂.len),
        j₁.1 = j₂.1 → X₁.obj j₁ = X₂.obj j₂ := by
      rintro X₁ _ rfl j₁ j₂ hj; exact congrArg X₁.obj (Fin.ext hj)
    exact hLval.trans (hRval hRobj.symm q.2 qR.2 hq2)
  refine finFamFunEq_functor_ext hobj (fun {D₁ D₂} f p ↦ ?_) (fun {D₁ D₂} f p ↦ ?_)
  · have hL := pathFamilyEqFunctor_map_f_val ((liftCartesianMonadMulFunctor T hT C).map f) p
    let pR := Fin.cast (congrArg FinFamFunEq.len (hobj D₁)) p; let qR := finSigmaFinEquiv.symm pR
    let f' := L.map f; let α := (pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).map f'
    have hlen1 : ((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₁)).len =
        ((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₂)).len :=
      congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) <|
        ((dtryPaths_map CatMor.src f'.1).symm.trans (congrArg (dtryPaths Sym) f'.2.1)).symm.trans
          ((dtryPaths_map CatMor.tgt f'.1).symm.trans (congrArg (dtryPaths Sym) f'.2.2))
    have hf1 : ∀ i, (α.f i : ℕ) = i.1 := fun i ↦ pathFamilyEqFunctor_map_f_val f' i
    have hm1 : dtryPaths Sym f.1 = dtryPaths Sym (D₁ : Dtry Sym (Dtry Sym C)) :=
      (dtryPaths_map CatMor.src f.1).symm.trans (congrArg (dtryPaths Sym) f.2.1)
    have hUD₁ : dtryPaths Sym (L.obj D₁ : Dtry Sym (FinFamFunEq C)) =
        dtryPaths Sym (D₁ : Dtry Sym _) := dtryPaths_map (pathFamilyEqFunctor Sym C).obj D₁
    have hUD₂ : dtryPaths Sym (L.obj D₂ : Dtry Sym (FinFamFunEq C)) =
        dtryPaths Sym (D₂ : Dtry Sym _) := dtryPaths_map (pathFamilyEqFunctor Sym C).obj D₂
    have hinner_len : ∀ i, (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₁)).obj
        i).len = (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₂)).obj
        (α.f i)).len := fun i ↦ by
      let p₁ := canonicalOrderIsoFin (dtryPaths Sym (L.obj D₁ : Dtry Sym (FinFamFunEq C))).1 i
      let pf := dtryPathCast (hm1.trans hUD₁.symm).symm p₁
      have h1 : (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₁)).obj i) =
          (pathFamilyEqFunctor Sym C).obj (dtryPathVal f.1 pf).1 :=
        (dtryPathVal_map_val (pathFamilyEqFunctor Sym C).obj D₁ p₁ (dtryPathCast hUD₁ p₁) rfl).trans
          (congrArg (pathFamilyEqFunctor Sym C).obj (dtryPathVal_map_eq f.2.1 (p := pf)
            (q := dtryPathCast hUD₁ p₁) rfl).symm)
      have h2 : (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₂)).obj (α.f i)) =
          (pathFamilyEqFunctor Sym C).obj (dtryPathVal f.1 pf).2.1 := by
        have hfp : (canonicalOrderIsoFin _ (α.f i)).1 = p₁.1 :=
          (congrArg Subtype.val ((canonicalOrderIsoFin _).apply_symm_apply _)).trans
            (pathFamilyFunctor_map_f_val Sym (Cat.of (FinFamFunEq C)) f' p₁)
        exact (dtryPathVal_map_val (pathFamilyEqFunctor Sym C).obj D₂ _ (dtryPathCast hUD₂ _)
          rfl).trans (congrArg (pathFamilyEqFunctor Sym C).obj (dtryPathVal_map_eq f.2.2 (p := pf)
          (q := dtryPathCast hUD₂ _) hfp.symm).symm)
      have hm2 : dtryPaths Sym ((dtryPathVal f.1 pf).1 : Dtry Sym C) =
          dtryPaths Sym ((dtryPathVal f.1 pf).2.1 : Dtry Sym C) :=
        ((dtryPaths_map CatMor.src (dtryPathVal f.1 pf).2.2.1).symm.trans
          (congrArg (dtryPaths Sym) (dtryPathVal f.1 pf).2.2.2.1)).symm.trans
          ((dtryPaths_map CatMor.tgt (dtryPathVal f.1 pf).2.2.1).symm.trans
            (congrArg (dtryPaths Sym) (dtryPathVal f.1 pf).2.2.2.2))
      rw [h1, h2]; exact congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) hm2
    have hf2 : (((α.φ qR.1).f qR.2) : ℕ) = qR.2.1 := by
      let p₁ := canonicalOrderIsoFin (dtryPaths Sym (L.obj D₁ : Dtry Sym (FinFamFunEq C))).1 qR.1
      let pf := dtryPathCast (hm1.trans hUD₁.symm).symm p₁
      let pf' := dtryPathCast (dtryPaths_map φ_mor f.1).symm pf
      have hφ := pathFamilyEqFunctor_map_φ_heq f' qR.1 (pm := pf') rfl
      change _ ≍ (dtryPathVal ((dtryMonad Sym).toFunctor.map (↾φ_mor) f.1) pf').2.2 at hφ
      rw [dtryPathVal_map_val φ_mor f.1 pf' pf rfl] at hφ
      have hf_heq : ∀ {X₁ X₂ Y₁ Y₂ : FinFamFunEq C} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
          {u : X₁ ⟶ Y₁} {v : X₂ ⟶ Y₂},
          u ≍ v → ∀ (j₁ : Fin X₁.len) (j₂ : Fin X₂.len), j₁.1 = j₂.1 →
            (u.f j₁ : ℕ) = (v.f j₂ : ℕ) := by
        rintro X₁ _ Y₁ _ rfl rfl u _ rfl j₁ j₂ hj; cases Fin.ext hj; rfl
      have hXeq : (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₁)).obj qR.1) =
          (pathFamilyEqFunctor Sym C).obj (dtryPathVal f.1 pf).1 :=
        (dtryPathVal_map_val (pathFamilyEqFunctor Sym C).obj D₁ p₁ (dtryPathCast hUD₁ p₁) rfl).trans
          (congrArg (pathFamilyEqFunctor Sym C).obj (dtryPathVal_map_eq f.2.1 (p := pf)
            (q := dtryPathCast hUD₁ p₁) rfl).symm)
      have hYeq : (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₂)).obj
            (α.f qR.1)) = (pathFamilyEqFunctor Sym C).obj (dtryPathVal f.1 pf).2.1 := by
        let p₂' := canonicalOrderIsoFin (dtryPaths Sym (L.obj D₂ : Dtry Sym _)).1 (α.f qR.1)
        have hp₂ : p₂'.1 = p₁.1 :=
          (congrArg Subtype.val ((canonicalOrderIsoFin _).apply_symm_apply _)).trans
            (pathFamilyFunctor_map_f_val Sym (Cat.of (FinFamFunEq C)) f' p₁)
        exact (dtryPathVal_map_val (pathFamilyEqFunctor Sym C).obj D₂ p₂'
            (dtryPathCast hUD₂ p₂') rfl).trans
          (congrArg (pathFamilyEqFunctor Sym C).obj
            (dtryPathVal_map_eq f.2.2 (p := pf) (q := dtryPathCast hUD₂ p₂') hp₂.symm).symm)
      exact (hf_heq hXeq hYeq hφ qR.2 (Fin.cast (congrArg FinFamFunEq.len hXeq) qR.2) rfl).trans
        (pathFamilyEqFunctor_map_f_val (dtryPathVal f.1 pf).2.2 _)
    have hsigma : ∀ {N₁ N₂ : ℕ} (hN : N₁ = N₂) {m₁ : Fin N₁ → ℕ} {m₂ : Fin N₂ → ℕ}
        (hm : ∀ i, m₁ i = m₂ (Fin.cast hN i)) (a₁ : Fin N₁) (b₁ : Fin (m₁ a₁))
        (a₂ : Fin N₂) (b₂ : Fin (m₂ a₂)), a₂.1 = a₁.1 → b₂.1 = b₁.1 →
        (finSigmaFinEquiv ⟨a₂, b₂⟩ : ℕ) = (finSigmaFinEquiv ⟨a₁, b₁⟩ : ℕ) := by
      rintro N₁ _ rfl m₁ m₂ hm a₁ b₁ a₂ b₂ ha hb
      have hm' : m₁ = m₂ := funext hm; subst hm'
      obtain rfl : a₂ = a₁ := Fin.ext ha; obtain rfl : b₂ = b₁ := Fin.ext hb; rfl
    have hR : (finSigmaFinEquiv (n := fun i ↦
        (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₂)).obj i).len)
        ⟨α.f qR.1, (α.φ qR.1).f qR.2⟩ : ℕ) = pR.1 :=
      (hsigma hlen1
        (m₁ := fun i ↦ (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₁)).obj
          i).len)
        (m₂ := fun i ↦ (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₂)).obj
          i).len)
        (fun i ↦ (hinner_len i).trans
          (congrArg (fun k ↦ (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj
            (L.obj D₂)).obj k).len) (Fin.ext (hf1 i)))) qR.1 qR.2 (α.f qR.1) ((α.φ qR.1).f qR.2)
            (hf1 qR.1) hf2).trans (congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply pR))
    exact hL.trans ((Fin.val_cast _ p).symm.trans hR.symm)
  · let U := dtryPaths Sym (D₁ : Dtry Sym (Dtry Sym C))
    let V := fun n : (prefixFreePFunctor Sym).B U ↦ dtryPaths Sym (dtryPathVal D₁ n)
    have hμObj : ((liftCartesianMonadMulFunctor T hT C).obj D₁ : Dtry Sym C) = T.μ.app C D₁ :=
      liftCartesianMonadMulFunctor_obj T hT C D₁
    have hUμ : dtryPaths Sym ((liftCartesianMonadMulFunctor T hT C).obj D₁ : Dtry Sym C) =
        prefixFreeConcat U V := (congrArg (dtryPaths Sym) hμObj).trans (dtryPaths_μ Sym C D₁)
    have hUD' : dtryPaths Sym (L.obj D₁ : Dtry Sym (FinFamFunEq C)) = U :=
      dtryPaths_map (pathFamilyEqFunctor Sym C).obj D₁
    let p₁ := Fin.cast (congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) hUμ) p
    let p₂ := Fin.cast (canonicalOrderIsoFin_concat_card U V) p₁
    let q := finSigmaFinEquiv.symm p₂
    let pR := Fin.cast (congrArg FinFamFunEq.len (hobj D₁)) p; let qR := finSigmaFinEquiv.symm pR
    have hlen_in : ∀ i : Fin (Nat.card (dtryPaths Sym (L.obj D₁ : Dtry Sym (FinFamFunEq C))).1),
        (((L ⋙ pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj D₁).obj i).len =
        Nat.card (V (canonicalOrderIsoFin U.1
          (Fin.cast (congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) hUD') i))).1 :=
      fun i ↦ congrArg FinFamFunEq.len (dtryPathVal_map_val (pathFamilyEqFunctor Sym C).obj D₁ _ _
        (canonicalOrderIsoFin_cast hUD' i))
    obtain ⟨hq1, hq2⟩ := finSigmaFinEquiv_symm_cast
      (f₁ := fun i ↦ Nat.card (V (canonicalOrderIsoFin U.1 i)).1)
      (f₂ := fun j ↦ (((L ⋙ pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj D₁).obj j).len)
      (congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) hUD'.symm)
      (fun i ↦ by
        rw [hlen_in]
        exact congrArg (fun k ↦ Nat.card (V (canonicalOrderIsoFin U.1 k)).1) (Fin.ext (by simp)))
      p₂ pR rfl
    let n : (prefixFreePFunctor Sym).B U := canonicalOrderIsoFin U.1 q.1
    let m : (prefixFreePFunctor Sym).B (V n) := canonicalOrderIsoFin (V n).1 q.2
    have hm1 : dtryPaths Sym f.1 = U :=
      (dtryPaths_map CatMor.src f.1).symm.trans (congrArg (dtryPaths Sym) f.2.1)
    let pf : (prefixFreePFunctor Sym).B (dtryPaths Sym f.1) := dtryPathCast hm1.symm n
    let g_n : (dtryPathVal f.1 pf).1 ⟶ (dtryPathVal f.1 pf).2.1 := (dtryPathVal f.1 pf).2.2
    have hgn_src : (dtryPathVal f.1 pf).1 = dtryPathVal D₁ n :=
      dtryPathVal_map_eq f.2.1 (p := pf) (q := n) rfl
    have hgn_paths : dtryPaths Sym g_n.1 = V n :=
      ((dtryPaths_map CatMor.src g_n.1).symm.trans (congrArg (dtryPaths Sym) g_n.2.1)).trans
        (congrArg (dtryPaths Sym) hgn_src)
    let pm_in : (prefixFreePFunctor Sym).B (dtryPaths Sym g_n.1) := dtryPathCast hgn_paths.symm m
    let df : Dtry Sym (Dtry Sym (CatMor C)) := T.toFunctor.map (↾fun x : CatMor (LiftedCat T hT C) ↦
      (x.2.2 : (x.1 : LiftedCat T hT C) ⟶ x.2.1).1) f.1
    let Vf := fun a : (prefixFreePFunctor Sym).B (dtryPaths Sym df) ↦
      dtryPaths Sym (dtryPathVal df a)
    have hμ_f_paths : dtryPaths Sym ((liftCartesianMonadMulFunctor T hT C).map f).1 =
        prefixFreeConcat (dtryPaths Sym df) Vf := dtryPaths_μ Sym (CatMor C) df
    let pf_m : (prefixFreePFunctor Sym).B (dtryPaths Sym df) :=
      dtryPathCast (dtryPaths_map (fun x : CatMor (LiftedCat T hT C) ↦
        (x.2.2 : (x.1 : LiftedCat T hT C) ⟶ x.2.1).1) f.1).symm pf
    have hval_pfm : dtryPathVal df pf_m = g_n.1 := dtryPathVal_map_val _ f.1 pf_m pf rfl
    let pm_m : (prefixFreePFunctor Sym).B (Vf pf_m) :=
      dtryPathCast (congrArg (dtryPaths Sym) hval_pfm).symm pm_in
    let pl_f : (prefixFreePFunctor Sym).B
        (dtryPaths Sym ((liftCartesianMonadMulFunctor T hT C).map f).1) :=
      dtryPathCast hμ_f_paths.symm (prefixFreeConcatEquivSigma (dtryPaths Sym df) Vf ⟨pf_m, pm_m⟩)
    have hpl_cat : pl_f.1 = pf_m.1 ++ pm_m.1 :=
      prefixFreeConcatEquivSigma_apply_val (dtryPaths Sym df) Vf pf_m pm_m
    have hpl_val : pl_f.1 = (canonicalOrderIsoFin _ p).1 := by
      have hlp : (canonicalOrderIsoFin _ p).1 = n.1 ++ m.1 :=
        (canonicalOrderIsoFin_cast hUμ p).trans
          ((congrArg Subtype.val (canonicalOrderIsoFin_concat_apply U V p₁)).trans
            (prefixFreeConcatEquivSigma_apply_val U V n m))
      exact hpl_cat.trans hlp.symm
    have hL1 := pathFamilyEqFunctor_map_φ_heq ((liftCartesianMonadMulFunctor T hT C).map f) p
      (pm := pl_f) hpl_val
    have hL2 : dtryPathVal ((liftCartesianMonadMulFunctor T hT C).map f).1 pl_f =
        dtryPathVal g_n.1 pm_in :=
      (dtryPathVal_μ Sym (CatMor C) df pf_m pm_m pl_f hpl_cat).trans
        (dtryPathVal_congr hval_pfm pm_m pm_in rfl)
    rw [hL2] at hL1
    let pf' := dtryPathCast (dtryPaths_map φ_mor f.1).symm pf
    have hq1' : q.1 = Fin.cast (congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) hUD')
        qR.1 := hq1
    have hpf'_val : pf'.1 =
        (canonicalOrderIsoFin (dtryPaths Sym (L.obj D₁ : Dtry Sym _)).1 qR.1).1 :=
      ((canonicalOrderIsoFin_cast hUD' qR.1).trans
        (congrArg (fun k : Fin (Nat.card U.1) ↦ (canonicalOrderIsoFin U.1 k).1) hq1'.symm)).symm
    have hR_out := pathFamilyEqFunctor_map_φ_heq (L.map f) qR.1 (pm := pf') hpf'_val
    change _ ≍ (dtryPathVal ((dtryMonad Sym).toFunctor.map (↾φ_mor) f.1) pf').2.2 at hR_out
    rw [dtryPathVal_map_val φ_mor f.1 pf' pf rfl] at hR_out
    have hφ_heq : ∀ {X₁ X₂ Y₁ Y₂ : FinFamFunEq C} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
        {u : X₁ ⟶ Y₁} {v : X₂ ⟶ Y₂},
        u ≍ v → ∀ (j₁ : Fin X₁.len) (j₂ : Fin X₂.len), j₁.1 = j₂.1 → u.φ j₁ ≍ v.φ j₂ := by
      rintro X₁ _ Y₁ _ rfl rfl u _ rfl j₁ j₂ hj; cases Fin.ext hj; rfl
    have hXeq' : (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₁)).obj qR.1) =
        (pathFamilyEqFunctor Sym C).obj (dtryPathVal f.1 pf).1 :=
      (dtryPathVal_map_val (pathFamilyEqFunctor Sym C).obj D₁
          (canonicalOrderIsoFin _ qR.1) n hpf'_val.symm).trans
        (congrArg (pathFamilyEqFunctor Sym C).obj hgn_src.symm)
    have hYeq' : (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).obj (L.obj D₂)).obj
          (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).map (L.map f)).f qR.1)) =
        (pathFamilyEqFunctor Sym C).obj (dtryPathVal f.1 pf).2.1 := by
      have hUD₂ : dtryPaths Sym (L.obj D₂ : Dtry Sym (FinFamFunEq C)) =
          dtryPaths Sym (D₂ : Dtry Sym (Dtry Sym C)) :=
        dtryPaths_map (pathFamilyEqFunctor Sym C).obj D₂
      let p₁ := canonicalOrderIsoFin (dtryPaths Sym (L.obj D₁ : Dtry Sym _)).1 qR.1
      let p₂' := canonicalOrderIsoFin (dtryPaths Sym (L.obj D₂ : Dtry Sym _)).1
        (((pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))).map (L.map f)).f qR.1)
      have hp₂ : p₂'.1 = pf.1 :=
        ((congrArg Subtype.val ((canonicalOrderIsoFin _).apply_symm_apply _)).trans
          (pathFamilyFunctor_map_f_val Sym (Cat.of (FinFamFunEq C)) (L.map f) p₁)).trans
          hpf'_val.symm
      exact (dtryPathVal_map_val (pathFamilyEqFunctor Sym C).obj D₂ p₂'
          (dtryPathCast hUD₂ p₂') rfl).trans
        (congrArg (pathFamilyEqFunctor Sym C).obj
          (dtryPathVal_map_eq f.2.2 (p := pf) (q := dtryPathCast hUD₂ p₂') hp₂.symm).symm)
    let q₂_in : Fin (Nat.card (dtryPaths Sym ((dtryPathVal f.1 pf).1 : Dtry Sym C)).1) :=
      Fin.cast (congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1)
        (congrArg (dtryPaths Sym) hgn_src).symm) q.2
    have hR1 : (((L ⋙ pathFamilyEqFunctor Sym (Cat.of (FinFamFunEq C))) ⋙
          finFamFunEqJoin C).map f).φ pR ≍ ((pathFamilyEqFunctor Sym C).map g_n).φ q₂_in :=
      (comp_eqToHom_heq _ _).trans (hφ_heq hXeq' hYeq' hR_out qR.2 q₂_in hq2.symm)
    have hR2 : ((pathFamilyEqFunctor Sym C).map g_n).φ q₂_in ≍ (dtryPathVal g_n.1 pm_in).2.2 :=
      pathFamilyEqFunctor_map_φ_heq g_n q₂_in (pm := pm_in)
        (canonicalOrderIsoFin_cast (congrArg (dtryPaths Sym) hgn_src) q₂_in).symm
    exact hL1.trans (hR1.trans hR2).symm

/-- Strict monad morphism `DtryCat₀ ⟶ FinFamFunEq` (`directories.tex` Theorem 2527, line 2536). -/
noncomputable def pathFamilyEqMonadHom (Sym : Type u) [LinearOrder Sym] :
    (dtryCat0SpanTwoMonad Sym).toMonad ⟶ finFamFunEqMonad.{u, u} where
  app C := (pathFamilyEqFunctor Sym C).toCatHom
  naturality _ _ K := Cat.Hom.ext (pathFamilyEqFunctor_natural Sym K)
  app_η C := Cat.Hom.ext (pathFamilyEqFunctor_app_η Sym C)
  app_μ C := Cat.Hom.ext (pathFamilyEqFunctor_app_μ Sym C)

/-! ### Section 4: `DtryCat` as a Strict 2-Monad (Theorem 2527) -/

/-- `DtryCat₀` preserves `bijectiveOnObjects` since any endofunctor on `Type u` preserves
bijections. -/
theorem preservesBijectiveOnObjects_dtryCat0 (Sym : Type u) :
    PreservesMorphismProperty bijectiveOnObjects.{u, u} bijectiveOnObjects.{u, u}
      (dtryCat0SpanTwoMonad Sym).toMonad.toFunctor := by
  intro C D F hF
  let e : C ≃ D := Equiv.ofBijective F.toFunctor.obj hF
  let g : ((dtryMonad Sym).obj D) → ((dtryMonad Sym).obj C) :=
    (dtryMonad Sym).toFunctor.map (TypeCat.ofHom e.symm)
  refine ⟨Function.LeftInverse.injective (g := g) fun d ↦ ?_,
    Function.RightInverse.surjective (g := g) fun d ↦ ?_⟩
  · change ((dtryMonad Sym).toFunctor.map (↾F.toFunctor.obj) ≫
        (dtryMonad Sym).toFunctor.map (↾e.symm)) d = d
    rw [← (dtryMonad Sym).toFunctor.map_comp]
    have hcomp : (↾(F.toFunctor.obj : C → D) ≫ ↾(e.symm : D → C)) = 𝟙 (C : Type u) := by
      ext x; exact e.symm_apply_apply x
    rw [hcomp]; exact congr_hom ((dtryMonad Sym).toFunctor.map_id C) d
  · change ((dtryMonad Sym).toFunctor.map (↾e.symm) ≫
        (dtryMonad Sym).toFunctor.map (↾F.toFunctor.obj)) d = d
    rw [← (dtryMonad Sym).toFunctor.map_comp]
    have hcomp : (↾(e.symm : D → C) ≫ ↾(F.toFunctor.obj : C → D)) = 𝟙 (D : Type u) := by
      ext y; exact e.apply_symm_apply y
    rw [hcomp]; exact congr_hom ((dtryMonad Sym).toFunctor.map_id D) d

/-- Intermediate monad on `Cat.{u, u}` obtained from `factoredMonad` applied to
`pathFamilyEqMonadHom`. -/
noncomputable def dtryCatFactoredMonad (Sym : Type u) [LinearOrder Sym] : Monad Cat.{u, u} :=
  factoredMonad bijectiveOnObjects.{u, u} fullyFaithful.{u, u}
    (dtryCat0SpanTwoMonad Sym).toMonad finFamFunEqMonad.{u, u}
    (pathFamilyEqMonadHom Sym) (preservesBijectiveOnObjects_dtryCat0 Sym)

/-- Transport a `Monad C` structure along a natural isomorphism `e : F ≅ M.toFunctor` so the
resulting monad has underlying endofunctor definitionally equal to `F`. -/
def monadOfNatIso {C : Type*} [Category* C] {F : C ⥤ C} (M : Monad C)
    (e : F ≅ M.toFunctor) : Monad C where
  toFunctor := F
  η := M.η ≫ e.inv
  μ := (e.hom ◫ e.hom) ≫ M.μ ≫ e.inv
  assoc X := by
    simp only [NatTrans.comp_app, NatTrans.hcomp_app, Functor.comp_obj, Category.assoc,
      Iso.inv_hom_id_app_assoc]
    rw [← Category.assoc (F.map _), e.hom.naturality, Category.assoc]
    simp only [Functor.map_comp, Category.assoc]
    have hμ : M.map (M.map (e.hom.app X)) ≫ M.μ.app (M.obj X) =
        M.μ.app (F.obj X) ≫ M.map (e.hom.app X) := M.μ.naturality (e.hom.app X)
    rw [← M.map_comp_assoc (e.inv.app X), Iso.inv_hom_id_app, M.map_id, Category.id_comp,
      ← Category.assoc (M.map (M.μ.app X)), M.assoc, Category.assoc,
      ← Category.assoc (M.map (M.map (e.hom.app X))), hμ, Category.assoc]
  left_unit X := by
    simp only [NatTrans.comp_app, NatTrans.hcomp_app, Functor.comp_obj, Category.assoc]
    rw [← Category.assoc (e.inv.app (F.obj X)), Iso.inv_hom_id_app, Category.id_comp,
      ← M.η.naturality_assoc (e.hom.app X), Functor.id_map, M.left_unit_assoc,
      Iso.hom_inv_id_app]
  right_unit X := by
    simp only [NatTrans.comp_app, NatTrans.hcomp_app, Functor.comp_obj, Category.assoc]
    rw [← Category.assoc (F.map _), e.hom.naturality, Category.assoc, ← M.map_comp_assoc,
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id, M.right_unit_assoc,
      Iso.hom_inv_id_app]

/-- Monad morphism `monadOfNatIso M e ⟶ M` with underlying natural transformation `e.hom`. -/
def monadOfNatIsoHom {C : Type*} [Category* C] {F : C ⥤ C} (M : Monad C) (e : F ≅ M.toFunctor) :
    monadOfNatIso M e ⟶ M where
  toNatTrans := e.hom
  app_η X := by simp [monadOfNatIso]
  app_μ X := by
    simp only [monadOfNatIso, NatTrans.comp_app, NatTrans.hcomp_app, Functor.comp_obj,
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [e.hom.naturality_assoc]

/-- Monad morphism `M ⟶ monadOfNatIso M e` with underlying natural transformation `e.inv`. -/
def monadOfNatIsoInv {C : Type*} [Category* C] {F : C ⥤ C} (M : Monad C) (e : F ≅ M.toFunctor) :
    M ⟶ monadOfNatIso M e where
  toNatTrans := e.inv
  app_η X := rfl
  app_μ X := by
    simp only [monadOfNatIso, NatTrans.comp_app, NatTrans.hcomp_app, Functor.comp_obj,
      Category.assoc, Iso.inv_hom_id_app_assoc, ← M.map_comp_assoc, Iso.inv_hom_id_app,
      M.map_id, Category.id_comp]

/-- Object action of `(dtryCatTwoFunctor Sym).toFunctor`. -/
theorem dtryCatTwoFunctor_toFunctor_obj (Sym : Type u) (C : Cat.{u, u}) :
    (dtryCatTwoFunctor Sym).toFunctor.obj C = Cat.of (DtryCat Sym C) :=
  dtryCatTwoFunctor_obj Sym C

private lemma dtryCatTwoFunctor_map_eq (Sym : Type u) {C D : Cat.{u, u}} (K : C ⟶ D) :
    (dtryCatTwoFunctor Sym).toFunctor.map K =
      eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym C) ≫ (dtryCatMap Sym K.toFunctor).toCatHom ≫
        eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym D).symm :=
  eq_of_heq ((dtryCatTwoFunctor_map_heq Sym K).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)

/-- Naturality of `pathFamilyEqFf` with respect to functors `K : C ⟶ D`. -/
theorem pathFamilyEqFf_natural_functor (Sym : Type u) [LinearOrder Sym]
    {C D : Cat.{u, u}} (K : C ⟶ D) :
    dtryCatMap Sym K.toFunctor ⋙ pathFamilyEqFf Sym D =
      pathFamilyEqFf Sym C ⋙ finFamFunEqMap K.toFunctor := by
  have hobj : ∀ X : DtryCat Sym C,
      (dtryCatMap Sym K.toFunctor ⋙ pathFamilyEqFf Sym D).obj X =
      (pathFamilyEqFf Sym C ⋙ finFamFunEqMap K.toFunctor).obj X := fun X ↦ by
    have hU : dtryPaths Sym ((dtryCatMap Sym K.toFunctor).obj X).toDtry = dtryPaths Sym X.toDtry :=
      dtryCatMap_paths Sym K.toFunctor X
    refine FinFamFunEq.ext' (congrArg (fun W : (prefixFreePFunctor Sym).A ↦ Nat.card W.1) hU)
      fun i ↦ ?_
    exact (dtryPathVal_congr (dtryCatMap_obj_toDtry Sym K.toFunctor X) _
      (dtryPathCast (congrArg (dtryPaths Sym) (dtryCatMap_obj_toDtry Sym K.toFunctor X)) _)
      rfl).trans (dtryPathVal_map_val K.toFunctor.obj X.toDtry _ _ (canonicalOrderIsoFin_cast hU i))
  refine finFamFunEq_functor_ext hobj (fun {X Y} u i ↦ ?_) (fun {X Y} u i ↦ ?_)
  · have hUX := dtryCatMap_paths Sym K.toFunctor X
    have hUY := dtryCatMap_paths Sym K.toFunctor Y
    let i' := Fin.cast (congrArg FinFamFunEq.len (hobj X)) i
    have hL := pathFamilyEqFf_map_f_val Sym D ((dtryCatMap Sym K.toFunctor).map u) i
    have hR := pathFamilyEqFf_map_f_val Sym C u i'
    refine hL.trans ((canonicalOrderIsoFin_symm_cast hUY _
        (u.hom.f (canonicalOrderIsoFin (dtryPaths Sym X.toDtry).1 i')) ?_).trans hR.symm)
    exact (dtryCatMap_map_f_val Sym K.toFunctor u _).trans
      (congrArg (fun z : (dtryPaths Sym X.toDtry).1 ↦ (u.hom.f z).1)
        (Subtype.ext (canonicalOrderIsoFin_cast hUX i)))
  · have hUX := dtryCatMap_paths Sym K.toFunctor X
    let i' := Fin.cast (congrArg FinFamFunEq.len (hobj X)) i
    have hL := (pathFamilyEqFf_map_φ_heq Sym D ((dtryCatMap Sym K.toFunctor).map u) i).trans
      (dtryCatMap_map_φ_heq Sym K.toFunctor u _
        (canonicalOrderIsoFin (dtryPaths Sym X.toDtry).1 i')
        (canonicalOrderIsoFin_cast hUX i))
    have hR : ((finFamFunEqMap K.toFunctor).map ((pathFamilyEqFf Sym C).map u)).φ i' ≍
        K.toFunctor.map (u.hom.φ (canonicalOrderIsoFin (dtryPaths Sym X.toDtry).1 i')) := by
      have hfun : ∀ {a₁ a₂ b₁ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂) {f : a₁ ⟶ b₁} {g : a₂ ⟶ b₂},
          f ≍ g → K.toFunctor.map f ≍ K.toFunctor.map g := by
        rintro a₁ _ b₁ _ rfl rfl f _ rfl; rfl
      have htgt : ((pathFamilyEqFf Sym C).obj Y).obj (((pathFamilyEqFf Sym C).map u).f i') =
          dtryPathVal Y.toDtry (u.hom.f (canonicalOrderIsoFin (dtryPaths Sym X.toDtry).1 i')) := by
        rw [pathFamilyEqFf_obj_obj]
        have heq : Fin.cast (pathFamilyEqFf_obj_len Sym C Y) (((pathFamilyEqFf Sym C).map u).f i') =
            (canonicalOrderIsoFin (dtryPaths Sym Y.toDtry).1).symm
              (u.hom.f (canonicalOrderIsoFin (dtryPaths Sym X.toDtry).1 i')) :=
          Fin.ext (pathFamilyEqFf_map_f_val Sym C u i')
        rw [heq]
        exact congrArg (dtryPathVal (α := C) Y.toDtry)
          ((canonicalOrderIsoFin (dtryPaths Sym Y.toDtry).1).apply_symm_apply _)
      exact hfun rfl htgt (pathFamilyEqFf_map_φ_heq Sym C u i')
    exact hL.trans hR.symm

private noncomputable def pathFamilyEqFfNat (Sym : Type u) [LinearOrder Sym] :
    (dtryCatTwoFunctor Sym).toFunctor ⟶ finFamFunEqMonad.{u, u}.toFunctor where
  app C := eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym C) ≫ (pathFamilyEqFf Sym C).toCatHom
  naturality {C D} K := by
    change (dtryCatTwoFunctor Sym).toFunctor.map K ≫
        (eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym D) ≫ (pathFamilyEqFf Sym D).toCatHom) =
      (eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym C) ≫ (pathFamilyEqFf Sym C).toCatHom) ≫
        (finFamFunEqMap K.toFunctor).toCatHom
    rw [dtryCatTwoFunctor_map_eq Sym K, Category.assoc, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Category.assoc]
    exact congrArg (eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym C) ≫ ·)
      (Cat.Hom.ext (pathFamilyEqFf_natural_functor Sym K))

private noncomputable def pathFamilyBoNat (Sym : Type u) [LinearOrder Sym] :
    (dtryCat0SpanTwoMonad Sym).toMonad.toFunctor ⟶ (dtryCatTwoFunctor Sym).toFunctor where
  app C := (pathFamilyBo Sym C).toCatHom ≫ eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym C).symm
  naturality {C D} K := by
    change (liftedCatFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym) K.toFunctor).toCatHom ≫
        ((pathFamilyBo Sym D).toCatHom ≫ eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym D).symm) =
      ((pathFamilyBo Sym C).toCatHom ≫ eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym C).symm) ≫
        (dtryCatTwoFunctor Sym).toFunctor.map K
    rw [dtryCatTwoFunctor_map_eq Sym K]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym D).symm) (Cat.Hom.ext ?_)
    have : (pathFamilyEqFf Sym D).Faithful := (fullyFaithful_pathFamilyEqFf Sym D).2
    refine functor_eq_of_comp_faithful (pathFamilyEqFf Sym D) (fun d ↦ ?_) ?_
    · change (pathFamilyBo Sym D).obj
          ((liftedCatFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym) K.toFunctor).obj d) =
        (dtryCatMap Sym K.toFunctor).obj ((pathFamilyBo Sym C).obj d)
      refine DtryCat.ext ?_
      rw [pathFamilyBo_obj, dtryCatMap_obj_toDtry, pathFamilyBo_obj]
      exact liftedCatFunctor_obj (dtryMonad Sym) (isCartesianMonad_dtry Sym) K.toFunctor d
    · change (liftedCatFunctor (dtryMonad Sym) (isCartesianMonad_dtry Sym) K.toFunctor ⋙
          pathFamilyBo Sym D) ⋙ pathFamilyEqFf Sym D =
        (pathFamilyBo Sym C ⋙ dtryCatMap Sym K.toFunctor) ⋙ pathFamilyEqFf Sym D
      rw [Functor.assoc, pathFamilyBo_comp_pathFamilyEqFf, pathFamilyEqFunctor_natural,
        ← pathFamilyBo_comp_pathFamilyEqFf, Functor.assoc, ← pathFamilyEqFf_natural_functor,
        ← Functor.assoc]

private noncomputable def dtryCatBoffData (Sym : Type u) [LinearOrder Sym] :
    MorphismProperty.MapFactorizationData
      (bijectiveOnObjects.{u, u}.functorCategory Cat.{u, u})
      (fullyFaithful.{u, u}.functorCategory Cat.{u, u})
      (pathFamilyEqMonadHom Sym).toNatTrans where
  Z := (dtryCatTwoFunctor Sym).toFunctor
  i := pathFamilyBoNat Sym
  p := pathFamilyEqFfNat Sym
  fac := NatTrans.ext (funext fun C ↦ by
    change ((pathFamilyBo Sym C).toCatHom ≫ eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym C).symm) ≫
      (eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym C) ≫ (pathFamilyEqFf Sym C).toCatHom) =
      (pathFamilyEqFunctor Sym C).toCatHom
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact Cat.Hom.ext (pathFamilyBo_comp_pathFamilyEqFf Sym C))
  hi C := (bijectiveOnObjects.{u, u}).comp_mem _ _ (bijectiveOnObjects_pathFamilyBo Sym C)
    (isomorphisms_le_bijectiveOnObjects _
      (inferInstance : IsIso (eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym C).symm)))
  hp C := (fullyFaithful.{u, u}).comp_mem _ _
    (isomorphisms_le_fullyFaithful _
      (inferInstance : IsIso (eqToHom (dtryCatTwoFunctor_toFunctor_obj Sym C))))
    (fullyFaithful_pathFamilyEqFf Sym C)

/-- Canonical natural isomorphism between `(dtryCatTwoFunctor Sym).toFunctor` and
`(dtryCatFactoredMonad Sym).toFunctor` via uniqueness of `(bo, ff)` factorizations. -/
noncomputable def dtryCatFunctorIsoFactored (Sym : Type u) [LinearOrder Sym] :
    (dtryCatTwoFunctor Sym).toFunctor ≅ (dtryCatFactoredMonad Sym).toFunctor :=
  MorphismProperty.factorizationUniqueIso (dtryCatBoffData Sym)
    (factorizeNatTrans bijectiveOnObjects.{u, u} fullyFaithful.{u, u}
      (pathFamilyEqMonadHom Sym).toNatTrans)

/-- Strict 1-monad structure on `(dtryCatTwoFunctor Sym).toFunctor` transported along
`dtryCatFunctorIsoFactored`. -/
noncomputable def dtryCatMonad (Sym : Type u) [LinearOrder Sym] : Monad Cat.{u, u} :=
  monadOfNatIso (dtryCatFactoredMonad Sym) (dtryCatFunctorIsoFactored Sym)

/-- Object action of `dtryCatMonad Sym`. -/
@[simp] theorem dtryCatMonad_obj (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    (dtryCatMonad Sym).obj C = Cat.of (DtryCat Sym C) :=
  dtryCatTwoFunctor_obj Sym C

/-- Explicit morphism action of `dtryCatMonad Sym` via `dtryCatMap`. -/
theorem dtryCatMonad_map_eq (Sym : Type u) [LinearOrder Sym]
    {C D : Cat.{u, u}} (K : C ⟶ D) :
    (dtryCatMonad Sym).map K =
      eqToHom (dtryCatMonad_obj Sym C) ≫ (dtryCatMap Sym K.toFunctor).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym D).symm :=
  dtryCatTwoFunctor_map_eq Sym K

/-- Strict monad morphism `dtryCatMonad Sym ⟶ finFamFunEqMonad` whose component at `C` is
`pathFamilyEqFf Sym C` (up to `dtryCatMonad_obj`). -/
noncomputable def dtryCatToFinFamFunEqMonadHom (Sym : Type u) [LinearOrder Sym] :
    dtryCatMonad Sym ⟶ finFamFunEqMonad.{u, u} :=
  monadOfNatIsoHom (dtryCatFactoredMonad Sym) (dtryCatFunctorIsoFactored Sym) ≫
    factoredMonadProj bijectiveOnObjects.{u, u} fullyFaithful.{u, u}
      (dtryCat0SpanTwoMonad Sym).toMonad finFamFunEqMonad.{u, u}
      (pathFamilyEqMonadHom Sym) (preservesBijectiveOnObjects_dtryCat0 Sym)

/-- Strict monad morphism `(dtryCat0SpanTwoMonad Sym).toMonad ⟶ dtryCatMonad Sym` whose component
at `C` is `pathFamilyBo Sym C` (up to `dtryCatMonad_obj`). -/
noncomputable def dtryCat0ToDtryCatMonadHom (Sym : Type u) [LinearOrder Sym] :
    (dtryCat0SpanTwoMonad Sym).toMonad ⟶ dtryCatMonad Sym :=
  factoredMonadUnit bijectiveOnObjects.{u, u} fullyFaithful.{u, u}
    (dtryCat0SpanTwoMonad Sym).toMonad finFamFunEqMonad.{u, u}
    (pathFamilyEqMonadHom Sym) (preservesBijectiveOnObjects_dtryCat0 Sym) ≫
    monadOfNatIsoInv (dtryCatFactoredMonad Sym) (dtryCatFunctorIsoFactored Sym)

theorem dtryCatToFinFamFunEqMonadHom_app (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    (dtryCatToFinFamFunEqMonadHom Sym).app C =
      eqToHom (dtryCatMonad_obj Sym C) ≫ (pathFamilyEqFf Sym C).toCatHom :=
  congr_app (MorphismProperty.factorizationUniqueIso_hom_comp (dtryCatBoffData Sym)
    (factorizeNatTrans bijectiveOnObjects.{u, u} fullyFaithful.{u, u}
      (pathFamilyEqMonadHom Sym).toNatTrans)) C

theorem dtryCat0ToDtryCatMonadHom_app (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    (dtryCat0ToDtryCatMonadHom Sym).app C =
      (pathFamilyBo Sym C).toCatHom ≫ eqToHom (dtryCatMonad_obj Sym C).symm :=
  congr_app (MorphismProperty.comp_factorizationUniqueIso_inv (dtryCatBoffData Sym)
    (factorizeNatTrans bijectiveOnObjects.{u, u} fullyFaithful.{u, u}
      (pathFamilyEqMonadHom Sym).toNatTrans)) C

theorem dtryCat0ToDtryCat_comp_toFinFamFunEq (Sym : Type u) [LinearOrder Sym] :
    dtryCat0ToDtryCatMonadHom Sym ≫ dtryCatToFinFamFunEqMonadHom Sym =
      pathFamilyEqMonadHom Sym := by
  refine MonadHom.ext (funext fun C ↦ ?_)
  change (dtryCat0ToDtryCatMonadHom Sym).app C ≫ (dtryCatToFinFamFunEqMonadHom Sym).app C =
    (pathFamilyEqFunctor Sym C).toCatHom
  rw [dtryCat0ToDtryCatMonadHom_app, dtryCatToFinFamFunEqMonadHom_app]
  exact congr_app (dtryCatBoffData Sym).fac C

/-- Appendix C Theorem 2527 (`directories.tex` lines 2527–2594): `C ↦ DtryCat Sym C` forms the
action on objects of a strict 2-monad on `Cat.{u, u}`. -/
noncomputable def dtryCatTwoMonad (Sym : Type u) [LinearOrder Sym] : CatTwoMonad.{u, u} :=
  catTwoMonadOfMonad (dtryCatTwoFunctor Sym) (dtryCatMonad Sym) (by exact rfl)

@[simp] theorem dtryCatTwoMonad_obj (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    (dtryCatTwoMonad Sym).toStrictPseudofunctor.obj C = Cat.of (DtryCat Sym C) := by
  exact dtryCatTwoFunctor_obj Sym C

@[simp] theorem dtryCatTwoMonad_toMonad (Sym : Type u) [LinearOrder Sym] :
    (dtryCatTwoMonad Sym).toMonad = dtryCatMonad Sym :=
  catTwoMonadOfMonad_toMonad _ _ _

end Papers.arxiv_2504_19389
