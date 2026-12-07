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

public import Papers.arxiv_2504_19389.SymmetricMonoidalAlgebras

/-!
# Block-Decomposition Coherence of `equivIso`

Auxiliary heterogeneous-equality and block-decomposition coherence lemmas for `equivIso` over
sigma-type equivalences `sigmaInnerEquiv` and `sigmaOuterEquiv`, supporting the associativity law
of `symStrictMonoidalFinFamEqFunctor` in `DtryCatAlgebras.lean`.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
  CategoryTheory.SymmetricCategory Opposite

universe v u

/-! ### Part 1: Block-Decomposition Coherence of `equivIso` -/

section BlockCoherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

omit [MonoidalCategory C] in
private lemma heq_id_of_eq {a b : C} (h : a = b) : 𝟙 a ≍ 𝟙 b := by subst h; rfl
omit [MonoidalCategory C] in
private lemma strict_eqToHom_heq_id {a b c : C} (ha : a = c) (hb : b = c) (h : a = b) :
    eqToHom h ≍ 𝟙 c := by subst ha hb; simp
omit [MonoidalCategory C] in
private lemma heq_comp_mid {a b b' c a' d c' : C}
    {f : a ⟶ b} (hb : b = b') {g : b' ⟶ c} {f' : a' ⟶ d} {g' : d ⟶ c'}
    (ha : a = a') (hbd : b = d) (hc : c = c') (hf : f ≍ f') (hg : g ≍ g') :
    f ≫ eqToHom hb ≫ g ≍ f' ≫ g' := by subst ha hb hbd hc; cases hf; cases hg; simp
omit [MonoidalCategory C] in
private lemma heq_comp_mid2 {a b b' c a' d d' c' : C}
    {f : a ⟶ b} (hb : b = b') {g : b' ⟶ c} {f' : a' ⟶ d} (hd : d = d') {g' : d' ⟶ c'}
    (ha : a = a') (hbd : b = d) (hc : c = c') (hf : f ≍ f') (hg : g ≍ g') :
    f ≫ eqToHom hb ≫ g ≍ f' ≫ eqToHom hd ≫ g' := by subst ha hb hd hbd hc; cases hf; cases hg; simp

section StrictHelpers
variable [StrictMonoidalCategory C]
private lemma strict_whiskerLeft_tensor_heq' (A B : C) {X Y : C} (f : X ⟶ Y) :
    (A ⊗ B) ◁ f ≍ A ◁ (B ◁ f) := by
  simpa [MonoidalCategory.tensorHom_def] using strict_tensorHom_assoc_heq (𝟙 A) (𝟙 B) f
private lemma strict_whiskerRight_tensor_heq' {X Y : C} (f : X ⟶ Y) (A B : C) :
    f ▷ (A ⊗ B) ≍ (f ▷ A) ▷ B := by
  simpa [MonoidalCategory.tensorHom_def] using (strict_tensorHom_assoc_heq f (𝟙 A) (𝟙 B)).symm
private lemma strict_whisker_assoc_heq' (A : C) {X Y : C} (f : X ⟶ Y) (B : C) :
    (A ◁ f) ▷ B ≍ A ◁ (f ▷ B) := by
  simpa [MonoidalCategory.tensorHom_def] using strict_tensorHom_assoc_heq (𝟙 A) f (𝟙 B)
private lemma strictTensorFin_split {m n k : ℕ} (hk : k = m + n) {X : Fin k → C}
    {A : Fin m → C} {B : Fin n → C}
    (hA : ∀ t : Fin m, X ⟨t.1, by omega⟩ = A t)
    (hB : ∀ t : Fin n, X ⟨m + t.1, by omega⟩ = B t) :
    strictTensorFin k X = strictTensorFin m A ⊗ strictTensorFin n B := by
  subst hk
  exact (strictTensorFin_add m n X).trans (congrArg₂ (· ⊗ ·)
    (strictTensorFin_congr rfl fun t ↦ hA t) (strictTensorFin_congr rfl fun t ↦ hB t))
end StrictHelpers

section SymHelpers
variable [SymmetricCategory C]
private lemma braiding_heq_congr {A A' B B' : C} (hA : A = A') (hB : B = B') :
    (β_ A B).hom ≍ (β_ A' B').hom := by subst hA hB; rfl
/-- Heterogeneous congruence for `equivIso` under length, object, and equivalence equalities. -/
theorem equivIso_heq_congr {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    {Y₁ : Fin m₁ → C} {Y₂ : Fin m₂ → C} (hY : ∀ j, Y₁ j = Y₂ (Fin.cast hm j))
    (e₁ : Fin n₁ ≃ Fin m₁) (e₂ : Fin n₂ ≃ Fin m₂)
    (he : ∀ i : Fin n₁, (e₁ i : ℕ) = (e₂ (Fin.cast hn i) : ℕ)) :
    (equivIso Y₁ e₁).hom ≍ (equivIso Y₂ e₂).hom := by
  subst hn hm; obtain rfl : Y₁ = Y₂ := funext hY
  obtain rfl : e₁ = e₂ := Equiv.ext fun i ↦ Fin.ext (he i); rfl
private lemma equivIso_finCongr_heq {n m : ℕ} (h : n = m) (Y : Fin m → C) :
    (equivIso Y (finCongr h)).hom ≍ 𝟙 (strictTensorFin m Y) := by
  subst h
  have hr : finCongr (rfl : n = n) = Equiv.refl (Fin n) := Equiv.ext fun _ ↦ rfl
  rw [hr, equivIso_refl]; rfl
private lemma permIso_heq_congr {n : ℕ} {Y₁ Y₂ : Fin n → C} (hY : ∀ j, Y₁ j = Y₂ j)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hσ : ∀ i, σ₁ i = σ₂ i) :
    (permIso Y₁ σ₁).hom ≍ (permIso Y₂ σ₂).hom := by
  obtain rfl : Y₁ = Y₂ := funext hY; obtain rfl : σ₁ = σ₂ := Equiv.ext hσ; rfl
private lemma equivIso_perm_heq {n : ℕ} (Y : Fin n → C) (σ : Equiv.Perm (Fin n)) :
    (equivIso Y σ).hom ≍ (permIso Y σ).hom :=
  (equivIso_hom_heq Y σ rfl).trans (permIso_heq_congr (fun _ ↦ rfl) fun i ↦ by simp)
end SymHelpers

variable [SymmetricCategory C] [StrictMonoidalCategory C]

private lemma strict_braiding_unit_left_heq (X : C) : (β_ (𝟙_ C) X).hom ≍ 𝟙 X := by
  rw [braiding_tensorUnit_left, StrictMonoidalCategory.leftUnitor_eqToIso,
    StrictMonoidalCategory.rightUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
  exact strict_eqToHom_heq_id (StrictMonoidalCategory.tensor_left_unit X)
    (StrictMonoidalCategory.tensor_right_unit X) _
private lemma strict_braiding_unit_right_heq (X : C) : (β_ X (𝟙_ C)).hom ≍ 𝟙 X := by
  rw [braiding_tensorUnit_right, StrictMonoidalCategory.rightUnitor_eqToIso,
    StrictMonoidalCategory.leftUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
  exact strict_eqToHom_heq_id (StrictMonoidalCategory.tensor_right_unit X)
    (StrictMonoidalCategory.tensor_left_unit X) _
private lemma strict_hexagon_forward_heq (X Y Z : C) :
    (β_ X (Y ⊗ Z)).hom ≍
      ((β_ X Y).hom ▷ Z) ≫ eqToHom (StrictMonoidalCategory.tensor_assoc Y X Z) ≫
        (Y ◁ (β_ X Z).hom) := by
  have h := BraidedCategory.hexagon_forward X Y Z
  rw [StrictMonoidalCategory.associator_hom_eqToHom, StrictMonoidalCategory.associator_hom_eqToHom,
    StrictMonoidalCategory.associator_hom_eqToHom] at h
  exact ((heq_of_eqToHom_comp _ _).trans (heq_of_comp_eqToHom _ _)).symm.trans (heq_of_eq h)
private lemma strict_hexagon_reverse_heq (X Y Z : C) :
    (β_ (X ⊗ Y) Z).hom ≍
      (X ◁ (β_ Y Z).hom) ≫ eqToHom (StrictMonoidalCategory.tensor_assoc X Z Y).symm ≫
        ((β_ X Z).hom ▷ Y) := by
  have h := BraidedCategory.hexagon_reverse X Y Z
  rw [StrictMonoidalCategory.associator_inv_eqToHom, StrictMonoidalCategory.associator_inv_eqToHom,
    StrictMonoidalCategory.associator_inv_eqToHom] at h
  exact ((heq_of_eqToHom_comp _ _).trans (heq_of_comp_eqToHom _ _)).symm.trans (heq_of_eq h)
private lemma extractIso_succ_strict_heq {n : ℕ} (X : Fin (n + 2) → C) (j : Fin (n + 1)) :
    (extractIso X j.succ).hom ≍
      (X 0 ◁ (extractIso (X ∘ Fin.succ) j).hom) ≫
        eqToHom (StrictMonoidalCategory.tensor_assoc (X 0) (X j.succ)
          (strictTensorFin n (X ∘ Fin.succ ∘ j.succAbove))).symm ≫
        ((β_ (X 0) (X j.succ)).hom ▷ strictTensorFin n (X ∘ Fin.succ ∘ j.succAbove)) := by
  refine (extractIso_succ_heq X j).trans ?_
  rw [StrictMonoidalCategory.associator_inv_eqToHom, StrictMonoidalCategory.associator_hom_eqToHom]
  exact heq_comp_of_heq rfl rfl (StrictMonoidalCategory.tensor_assoc _ _ _).symm HEq.rfl
    (heq_comp_of_heq rfl rfl (StrictMonoidalCategory.tensor_assoc _ _ _).symm HEq.rfl
      (heq_of_comp_eqToHom _ _))

/-- Extracting position `m` from a length `(m + n + 1)` tensor braids the first `m` entries past
entry `m` while leaving the trailing `n` entries untouched. -/
private lemma extractIso_at_m_heq {m n k : ℕ} (hk : k = m + n) (X : Fin (k + 1) → C) :
    (extractIso X ⟨m, by omega⟩).hom ≍
      (β_ (strictTensorFin m fun t : Fin m ↦ X ⟨t.1, by omega⟩) (X ⟨m, by omega⟩)).hom ▷
        strictTensorFin n fun t : Fin n ↦ X ⟨m + 1 + t.1, by omega⟩ := by
  induction m generalizing k with
  | zero =>
    have hX : strictTensorFin (k + 1) X =
        X ⟨0, by omega⟩ ⊗ strictTensorFin n fun t : Fin n ↦ X ⟨0 + 1 + t.1, by omega⟩ :=
      (strictTensorFin_succ X).trans (congrArg (X 0 ⊗ ·)
        (strictTensorFin_congr (by omega) fun t ↦ congrArg X (Fin.ext (by simp; omega))))
    have hR : (β_ (𝟙_ C) (X ⟨0, by omega⟩)).hom ▷
          strictTensorFin n (fun t : Fin n ↦ X ⟨0 + 1 + t.1, by omega⟩) ≍
        𝟙 (X ⟨0, by omega⟩ ⊗ strictTensorFin n fun t : Fin n ↦ X ⟨0 + 1 + t.1, by omega⟩) :=
      (heq_whiskerRight_of_heq (StrictMonoidalCategory.tensor_left_unit _)
        (StrictMonoidalCategory.tensor_right_unit _) rfl
        (strict_braiding_unit_left_heq (X ⟨0, by omega⟩))).trans
        (heq_of_eq (MonoidalCategory.id_whiskerRight _ _))
    exact (extractIso_zero_heq X).trans ((heq_id_of_eq hX).trans hR.symm)
  | succ m ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨m + n, by omega⟩
    let jX : Fin (k' + 1) := ⟨m, by omega⟩
    have hidx : (⟨m + 1, by omega⟩ : Fin (k' + 2)) = jX.succ := Fin.ext rfl
    rw [hidx]
    let A' : Fin m → C := fun t ↦ (X ∘ Fin.succ) ⟨t.1, by omega⟩
    let B : Fin n → C := fun t ↦ X ⟨m + 1 + 1 + t.1, by omega⟩
    have hB : (fun t : Fin n ↦ (X ∘ Fin.succ) ⟨m + 1 + t.1, by omega⟩) = B :=
      funext fun t ↦ congrArg X (Fin.ext (by simp; omega))
    have htail : strictTensorFin k' (X ∘ Fin.succ ∘ jX.succAbove) =
        strictTensorFin m A' ⊗ strictTensorFin n B := by
      refine strictTensorFin_split (by omega) (fun t ↦ ?_) (fun t ↦ ?_)
      · have hlt : (⟨t.1, by omega⟩ : Fin k').castSucc < jX := by simp [jX, Fin.lt_def]
        exact congrArg X (Fin.ext (by
          simp only [Function.comp_apply]; rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp))
      · have hge : jX ≤ (⟨m + t.1, by omega⟩ : Fin k').castSucc := by simp [jX, Fin.le_def]
        exact congrArg X (Fin.ext (by
          simp only [Function.comp_apply]; rw [Fin.succAbove_of_le_castSucc _ _ hge]; simp; omega))
    have hsplit' : strictTensorFin (k' + 1) (X ∘ Fin.succ) =
        (strictTensorFin m A' ⊗ X jX.succ) ⊗ strictTensorFin n B :=
      (strictTensorFin_split (A := fun t : Fin (m + 1) ↦ (X ∘ Fin.succ) ⟨t.1, by omega⟩) (B := B)
        (by omega) (fun _ ↦ rfl) (fun t ↦ congrArg X (Fin.ext (by simp; omega)))).trans
        (congrArg (· ⊗ strictTensorFin n B) ((strictTensorFin_add m 1 _).trans
          (congrArg₂ (· ⊗ ·) rfl (strictTensorFin_one _))))
    have hIH : (extractIso (X ∘ Fin.succ) jX).hom ≍
        (β_ (strictTensorFin m A') (X jX.succ)).hom ▷ strictTensorFin n B := by
      refine (ih (by omega) (X ∘ Fin.succ)).trans ?_
      exact heq_whiskerRight_of_heq rfl rfl (congrArg (strictTensorFin n) hB) HEq.rfl
    have h1 : X 0 ◁ (extractIso (X ∘ Fin.succ) jX).hom ≍
        (X 0 ◁ (β_ (strictTensorFin m A') (X jX.succ)).hom) ▷ strictTensorFin n B :=
      (heq_whiskerLeft_of_heq rfl hsplit'
        ((congrArg₂ (· ⊗ ·) rfl htail).trans (StrictMonoidalCategory.tensor_assoc _ _ _).symm)
        hIH).trans (strict_whisker_assoc_heq' (X 0) _ (strictTensorFin n B)).symm
    have h2 := (heq_whiskerRight_of_heq rfl rfl htail
      (HEq.rfl : (β_ (X 0) (X jX.succ)).hom ≍ _)).trans
      (strict_whiskerRight_tensor_heq' (β_ (X 0) (X jX.succ)).hom (strictTensorFin m A')
        (strictTensorFin n B))
    have hL := (extractIso_succ_strict_heq X jX).trans
      (heq_comp_mid2 _ (congrArg (· ⊗ strictTensorFin n B)
        (StrictMonoidalCategory.tensor_assoc (X 0) (X jX.succ) (strictTensorFin m A')).symm)
        ((strictTensorFin_succ X).trans
          ((congrArg (X 0 ⊗ ·) hsplit').trans (StrictMonoidalCategory.tensor_assoc _ _ _).symm))
        ((congrArg (X 0 ⊗ ·) ((congrArg (X jX.succ ⊗ ·) htail).trans
          (StrictMonoidalCategory.tensor_assoc _ _ _).symm)).trans
          (StrictMonoidalCategory.tensor_assoc _ _ _).symm)
        ((congrArg ((X jX.succ ⊗ X 0) ⊗ ·) htail).trans
          (StrictMonoidalCategory.tensor_assoc _ _ _).symm) h1 h2)
    have hR : ((β_ (X 0 ⊗ strictTensorFin m A') (X jX.succ)).hom ▷ strictTensorFin n B) ≍
        ((X 0 ◁ (β_ (strictTensorFin m A') (X jX.succ)).hom) ▷ strictTensorFin n B) ≫
          eqToHom (congrArg (· ⊗ strictTensorFin n B)
            (StrictMonoidalCategory.tensor_assoc (X 0) (X jX.succ) (strictTensorFin m A')).symm) ≫
          (((β_ (X 0) (X jX.succ)).hom ▷ strictTensorFin m A') ▷ strictTensorFin n B) := by
      refine (heq_whiskerRight_of_heq (StrictMonoidalCategory.tensor_assoc _ _ _)
        (StrictMonoidalCategory.tensor_assoc _ _ _).symm rfl
        (strict_hexagon_reverse_heq (X 0) (strictTensorFin m A') (X jX.succ))).trans (heq_of_eq ?_)
      rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
        eqToHom_whiskerRight]
    let f : Fin (m + 1) → C := fun t ↦ X ⟨t.1, by omega⟩
    exact hL.trans (hR.symm.trans (heq_whiskerRight_of_heq
      (congrArg (· ⊗ X jX.succ) (strictTensorFin_succ f).symm)
      (congrArg (X jX.succ ⊗ ·) (strictTensorFin_succ f).symm)
      rfl (braiding_heq_congr (strictTensorFin_succ f).symm rfl)))

/-- Block-diagonal sum of two `Fin` equivalences `Fin (m₁ + n₁) ≃ Fin (m₂ + n₂)`. -/
private def finAddEquiv {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂) :
    Fin (m₁ + n₁) ≃ Fin (m₂ + n₂) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)
private lemma finAddEquiv_castAdd {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂)
    (i : Fin m₁) : finAddEquiv e₁ e₂ (Fin.castAdd n₁ i) = Fin.castAdd n₂ (e₁ i) := by
  simp [finAddEquiv]
private lemma finAddEquiv_natAdd {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂)
    (j : Fin n₁) : finAddEquiv e₁ e₂ (Fin.natAdd m₁ j) = Fin.natAdd m₂ (e₂ j) := by
  simp [finAddEquiv]
private lemma finAddEquiv_trans {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂)
    (e₂ : Fin n₁ ≃ Fin n₂) (f₁ : Fin m₂ ≃ Fin m₃) (f₂ : Fin n₂ ≃ Fin n₃) :
    (finAddEquiv e₁ e₂).trans (finAddEquiv f₁ f₂) = finAddEquiv (e₁.trans f₁) (e₂.trans f₂) := by
  ext x; simp [finAddEquiv]
private lemma finAddEquiv_val_of_lt {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂)
    (x : Fin (m₁ + n₁)) (hx : x.1 < m₁) : (finAddEquiv e₁ e₂ x : ℕ) = (e₁ ⟨x.1, hx⟩ : ℕ) :=
  (congrArg (fun z ↦ (finAddEquiv e₁ e₂ z : ℕ)) (Fin.ext rfl : x = Fin.castAdd n₁ ⟨x.1, hx⟩)).trans
    (congrArg Fin.val (finAddEquiv_castAdd e₁ e₂ ⟨x.1, hx⟩))
private lemma finAddEquiv_val_of_ge {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂)
    (x : Fin (m₁ + n₁)) (hx : m₁ ≤ x.1) :
    (finAddEquiv e₁ e₂ x : ℕ) = m₂ + (e₂ ⟨x.1 - m₁, by omega⟩ : ℕ) :=
  (congrArg (fun z ↦ (finAddEquiv e₁ e₂ z : ℕ))
    (Fin.ext (by simp; omega) : x = Fin.natAdd m₁ ⟨x.1 - m₁, by omega⟩)).trans
    (congrArg Fin.val (finAddEquiv_natAdd e₁ e₂ ⟨x.1 - m₁, by omega⟩))

/-- Block-swap equivalence `Fin (m + n) ≃ Fin (n + m)`. -/
private def finAddFlip (m n : ℕ) : Fin (m + n) ≃ Fin (n + m) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans finSumFinEquiv)
private lemma finAddFlip_castAdd (m n : ℕ) (i : Fin m) :
    finAddFlip m n (Fin.castAdd n i) = Fin.natAdd n i := by simp [finAddFlip]
private lemma finAddFlip_natAdd (m n : ℕ) (j : Fin n) :
    finAddFlip m n (Fin.natAdd m j) = Fin.castAdd m j := by simp [finAddFlip]
private lemma finAddFlip_val_of_lt (m n : ℕ) (x : Fin (m + n)) (hx : x.1 < m) :
    (finAddFlip m n x : ℕ) = n + x.1 :=
  (congrArg (fun z ↦ (finAddFlip m n z : ℕ)) (Fin.ext rfl : x = Fin.castAdd n ⟨x.1, hx⟩)).trans
    (congrArg Fin.val (finAddFlip_castAdd m n ⟨x.1, hx⟩))
private lemma finAddFlip_val_of_ge (m n : ℕ) (x : Fin (m + n)) (hx : m ≤ x.1) :
    (finAddFlip m n x : ℕ) = x.1 - m :=
  (congrArg (fun z ↦ (finAddFlip m n z : ℕ))
    (Fin.ext (by simp; omega) : x = Fin.natAdd m ⟨x.1 - m, by omega⟩)).trans
    (congrArg Fin.val (finAddFlip_natAdd m n ⟨x.1 - m, by omega⟩))

omit [StrictMonoidalCategory C] in
private lemma permIso_succ_fix0_heq {n : ℕ} (X : Fin (n + 1) → C) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) :
    (permIso X σ).hom ≍ X 0 ◁ (permIso (X ∘ Fin.succ) (removeAtPerm σ 0)).hom := by
  have hsym0 : σ.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact h0.symm
  have hrem : ∀ t : Fin n, ((X ∘ σ) ∘ (σ.symm 0).succAbove) t =
      ((X ∘ Fin.succ) ∘ removeAtPerm σ 0) t := fun t ↦
    congrArg X (by simpa [Fin.succAbove_zero] using (succAbove_removeAtPerm σ 0 t).symm)
  have h1 : (extractIso (X ∘ σ) (σ.symm 0)).hom ≍ 𝟙 (strictTensorFin (n + 1) (X ∘ σ)) := by
    rw [hsym0]; exact extractIso_zero_heq (X ∘ σ)
  have h2 := heq_whiskerLeft_of_heq (by simp : X (σ (σ.symm 0)) = X 0)
    (strictTensorFin_congr rfl hrem) rfl (heq_of_eqToHom_comp
      (strictTensorFin_congr rfl hrem) (permIso (X ∘ Fin.succ) (removeAtPerm σ 0)).hom)
  have hdom : strictTensorFin (n + 1) (X ∘ σ) =
      X 0 ⊗ strictTensorFin n ((X ∘ Fin.succ) ∘ removeAtPerm σ 0) :=
    (strictTensorFin_succ (X ∘ σ)).trans (congrArg₂ (· ⊗ ·) (by simp [h0])
      (strictTensorFin_congr rfl fun t ↦ by
        have h := succAbove_removeAtPerm σ 0 t; rw [hsym0] at h
        simpa [Function.comp] using congrArg X h.symm))
  have hmid : (X ∘ σ) (σ.symm 0) ⊗ strictTensorFin n ((X ∘ σ) ∘ (σ.symm 0).succAbove) =
      X 0 ⊗ strictTensorFin n ((X ∘ Fin.succ) ∘ removeAtPerm σ 0) :=
    congrArg₂ (· ⊗ ·) (by simp [Function.comp]) (strictTensorFin_congr rfl hrem)
  have hcod : X (σ (σ.symm 0)) ⊗ strictTensorFin n (X ∘ Fin.succ) =
      X 0 ⊗ strictTensorFin n (X ∘ Fin.succ) := by simp
  refine (permIso_succ_heq X σ).trans ?_
  have h1' : (extractIso (X ∘ σ) (σ.symm 0)).hom ≍
      𝟙 (X 0 ⊗ strictTensorFin n ((X ∘ Fin.succ) ∘ removeAtPerm σ 0)) :=
    h1.trans (heq_id_of_eq hdom)
  exact (heq_comp_of_heq hdom hmid hcod h1' h2).trans (heq_of_eq (Category.id_comp _))

private lemma equivIso_finAddFlip_heq {m n : ℕ} (Y : Fin (n + m) → C) :
    (equivIso Y (finAddFlip m n)).hom ≍
      (β_ (strictTensorFin m (Y ∘ Fin.natAdd n)) (strictTensorFin n (Y ∘ Fin.castAdd m))).hom := by
  induction n with
  | zero =>
    refine (equivIso_heq_congr (Nat.add_zero m) (Nat.zero_add m) (Y₂ := Y ∘ Fin.natAdd 0)
      (fun _ ↦ congrArg Y (Fin.ext (Nat.zero_add _).symm)) (finAddFlip m 0) (finCongr rfl)
      fun i ↦ by rw [finAddFlip_val_of_lt m 0 i i.2]; simp).trans ?_
    exact (equivIso_finCongr_heq rfl (Y ∘ Fin.natAdd 0)).trans
      (strict_braiding_unit_right_heq _).symm
  | succ n ih =>
    let A : Fin m → C := Y ∘ Fin.natAdd (n + 1)
    let B : Fin (n + 1) → C := Y ∘ Fin.castAdd m
    let Y' : Fin (m + n + 1) → C := fun i ↦ Y (Fin.cast (by omega) i)
    let σ : Equiv.Perm (Fin (m + n + 1)) :=
      (finCongr (by omega)).trans ((finAddFlip m (n + 1)).trans (finCongr (by omega)))
    have hσm : σ ⟨m, by omega⟩ = 0 := Fin.ext (by
      change (finAddFlip m (n + 1) ⟨m, by omega⟩ : ℕ) = 0
      rw [finAddFlip_val_of_ge m (n + 1) _ (le_refl m)]; simp)
    have hsym0 : σ.symm 0 = ⟨m, by omega⟩ := by rw [Equiv.symm_apply_eq]; exact hσm.symm
    have hrem : ∀ t : Fin (m + n), (removeAtPerm σ 0 t : ℕ) = (finAddFlip m n t : ℕ) := by
      intro t
      have h1 : (removeAtPerm σ 0 t : ℕ) + 1 = (σ ((σ.symm 0).succAbove t) : ℕ) := by
        simpa [Fin.succAbove_zero] using congrArg Fin.val (succAbove_removeAtPerm σ 0 t)
      by_cases ht : t.1 < m
      · have hs : (σ.symm 0).succAbove t = ⟨t.1, by omega⟩ := Fin.ext (by
          rw [hsym0, Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, ht])]; rfl)
        rw [hs] at h1
        have hσt : (σ ⟨t.1, by omega⟩ : ℕ) = n + 1 + t.1 := by
          change (finAddFlip m (n + 1) ⟨t.1, by omega⟩ : ℕ) = n + 1 + t.1
          rw [finAddFlip_val_of_lt m (n + 1) _ ht]
        rw [finAddFlip_val_of_lt m n t ht]; omega
      · push Not at ht
        have hs : (σ.symm 0).succAbove t = ⟨t.1 + 1, by omega⟩ := Fin.ext (by
          rw [hsym0, Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, ht])]; rfl)
        rw [hs] at h1
        have hσt : (σ ⟨t.1 + 1, by omega⟩ : ℕ) = t.1 + 1 - m := by
          change (finAddFlip m (n + 1) ⟨t.1 + 1, by omega⟩ : ℕ) = t.1 + 1 - m
          rw [finAddFlip_val_of_ge m (n + 1) _ (by simp; omega)]
        rw [finAddFlip_val_of_ge m n t ht]; omega
    have hremY : ∀ t : Fin (m + n), ((Y' ∘ σ) ∘ (σ.symm 0).succAbove) t =
        ((Y' ∘ Fin.succ) ∘ removeAtPerm σ 0) t := fun t ↦
      congrArg Y' (by simpa [Fin.succAbove_zero] using (succAbove_removeAtPerm σ 0 t).symm)
    have hExt : (extractIso (Y' ∘ σ) (σ.symm 0)).hom ≍
        (β_ (strictTensorFin m A) (B 0)).hom ▷ strictTensorFin n (B ∘ Fin.succ) := by
      rw [hsym0]
      refine (extractIso_at_m_heq rfl (Y' ∘ σ)).trans ?_
      have hA_eq : strictTensorFin m (fun t : Fin m ↦ (Y' ∘ σ) ⟨t.1, by omega⟩) =
          strictTensorFin m A :=
        strictTensorFin_congr rfl fun t ↦ congrArg Y (Fin.ext (by
          change (finAddFlip m (n + 1) ⟨t.1, by omega⟩ : ℕ) = n + 1 + t.1
          rw [finAddFlip_val_of_lt m (n + 1) _ t.2]))
      have h0_eq : (Y' ∘ σ) ⟨m, by omega⟩ = B 0 :=
        congrArg Y (Fin.ext (by
          change (finAddFlip m (n + 1) ⟨m, by omega⟩ : ℕ) = 0
          rw [finAddFlip_val_of_ge m (n + 1) _ (le_refl m)]; simp))
      have hB_eq : strictTensorFin n (fun t : Fin n ↦ (Y' ∘ σ) ⟨m + 1 + t.1, by omega⟩) =
          strictTensorFin n (B ∘ Fin.succ) :=
        strictTensorFin_congr rfl fun t ↦ congrArg Y (Fin.ext (by
          change (finAddFlip m (n + 1) ⟨m + 1 + t.1, by omega⟩ : ℕ) = t.1 + 1
          rw [finAddFlip_val_of_ge m (n + 1) _ (by simp; omega)]; simp; omega))
      exact heq_whiskerRight_of_heq (congrArg₂ (· ⊗ ·) hA_eq h0_eq)
        (congrArg₂ (· ⊗ ·) h0_eq hA_eq) hB_eq (braiding_heq_congr hA_eq h0_eq)
    let Ytail : Fin (n + m) → C := fun i ↦ Y ⟨i.1 + 1, by omega⟩
    have hIH : (permIso (Y' ∘ Fin.succ) (removeAtPerm σ 0)).hom ≍
        (β_ (strictTensorFin m A) (strictTensorFin n (B ∘ Fin.succ))).hom := by
      refine ((equivIso_perm_heq _ _).symm.trans (equivIso_heq_congr rfl (by omega : m + n = n + m)
        (Y₂ := Ytail) (fun j ↦ congrArg Y (Fin.ext rfl)) (removeAtPerm σ 0)
        (finAddFlip m n) hrem)).trans ?_
      refine (ih Ytail).trans ?_
      exact braiding_heq_congr
        (strictTensorFin_congr rfl fun t ↦ congrArg Y (Fin.ext (by simp; omega)))
        (strictTensorFin_congr rfl fun t ↦ congrArg Y (Fin.ext (by simp)))
    have htail_dom : strictTensorFin (m + n) ((Y' ∘ σ) ∘ (σ.symm 0).succAbove) =
        strictTensorFin m A ⊗ strictTensorFin n (B ∘ Fin.succ) :=
      (strictTensorFin_congr rfl hremY).trans (strictTensorFin_split rfl
        (fun t ↦ congrArg Y (Fin.ext (by
          change (removeAtPerm σ 0 ⟨t.1, by omega⟩ : ℕ) + 1 = n + 1 + t.1
          rw [hrem, finAddFlip_val_of_lt m n _ t.2]; simp; omega)))
        (fun t ↦ congrArg Y (Fin.ext (by
          change (removeAtPerm σ 0 ⟨m + t.1, by omega⟩ : ℕ) + 1 = t.1 + 1
          rw [hrem, finAddFlip_val_of_ge m n _ (Nat.le_add_right m t.1)]; simp))))
    have htail_cod : strictTensorFin (m + n) (Y' ∘ Fin.succ) =
        strictTensorFin n (B ∘ Fin.succ) ⊗ strictTensorFin m A :=
      strictTensorFin_split (by omega)
        (fun t ↦ congrArg Y (Fin.ext (by simp)))
        (fun t ↦ congrArg Y (Fin.ext (by simp; omega)))
    have hW := heq_whiskerLeft_of_heq (by simp [Y', B]; rfl : Y' (σ (σ.symm 0)) = B 0)
      htail_dom htail_cod ((heq_of_eqToHom_comp (strictTensorFin_congr rfl hremY)
        (permIso (Y' ∘ Fin.succ) (removeAtPerm σ 0)).hom).trans hIH)
    have hdom : strictTensorFin (m + n + 1) (Y' ∘ σ) =
        (strictTensorFin m A ⊗ B 0) ⊗ strictTensorFin n (B ∘ Fin.succ) :=
      ((strictTensorFin_split (X := Y' ∘ σ) (A := A) (B := B) (by omega)
        (fun t ↦ congrArg Y (Fin.ext (by
          change (finAddFlip m (n + 1) ⟨t.1, by omega⟩ : ℕ) = n + 1 + t.1
          rw [finAddFlip_val_of_lt m (n + 1) _ t.2])))
        (fun t ↦ congrArg Y (Fin.ext (by
          change (finAddFlip m (n + 1) ⟨m + t.1, by omega⟩ : ℕ) = t.1
          rw [finAddFlip_val_of_ge m (n + 1) _ (by simp)]; simp)))).trans
        (congrArg (strictTensorFin m A ⊗ ·) (strictTensorFin_succ B))).trans
        (StrictMonoidalCategory.tensor_assoc _ _ _).symm
    have hmid : (Y' ∘ σ) (σ.symm 0) ⊗ strictTensorFin (m + n) ((Y' ∘ σ) ∘ (σ.symm 0).succAbove) =
        (B 0 ⊗ strictTensorFin m A) ⊗ strictTensorFin n (B ∘ Fin.succ) :=
      (congrArg₂ (· ⊗ ·) (by simp [Function.comp, Y', B]; rfl) htail_dom).trans
        (StrictMonoidalCategory.tensor_assoc _ _ _).symm
    have hcod : Y' (σ (σ.symm 0)) ⊗ strictTensorFin (m + n) (Y' ∘ Fin.succ) =
        B 0 ⊗ (strictTensorFin n (B ∘ Fin.succ) ⊗ strictTensorFin m A) :=
      congrArg₂ (· ⊗ ·) (by simp [Y', B]; rfl) htail_cod
    refine (equivIso_heq_congr (by omega) (by omega) (Y₂ := Y') (fun _ ↦ rfl)
      (finAddFlip m (n + 1)) σ fun _ ↦ rfl).trans ?_
    refine (equivIso_perm_heq Y' σ).trans ((permIso_succ_heq Y' σ).trans ?_)
    refine (heq_comp_mid (StrictMonoidalCategory.tensor_assoc (B 0) (strictTensorFin m A)
      (strictTensorFin n (B ∘ Fin.succ))) hdom.symm hmid.symm hcod.symm
      hExt.symm hW.symm).symm.trans ?_
    exact (strict_hexagon_forward_heq (strictTensorFin m A) (B 0)
      (strictTensorFin n (B ∘ Fin.succ))).symm.trans
      (braiding_heq_congr rfl (strictTensorFin_succ B).symm)

private lemma equivIso_add_right_heq {m n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) (Y : Fin (m + n₂) → C) :
    (equivIso Y (finAddEquiv (Equiv.refl (Fin m)) e)).hom ≍
      strictTensorFin m (Y ∘ Fin.castAdd n₂) ◁ (equivIso (Y ∘ Fin.natAdd m) e).hom := by
  have hn : n₁ = n₂ := by simpa using Fintype.card_congr e
  subst hn
  induction m with
  | zero =>
    have hL : (equivIso Y (finAddEquiv (Equiv.refl (Fin 0)) e)).hom ≍
        (equivIso (Y ∘ Fin.natAdd 0) e).hom :=
      equivIso_heq_congr (Nat.zero_add n₁) (Nat.zero_add n₁)
        (fun j ↦ congrArg Y (Fin.ext (by simp))) _ e
        fun i ↦ by rw [finAddEquiv_val_of_ge _ _ i (Nat.zero_le _)]; simp; rfl
    exact hL.trans (strict_whiskerLeft_unit_heq _).symm
  | succ m ih =>
    let Y' : Fin (m + n₁ + 1) → C := fun i ↦ Y (Fin.cast (by omega) i)
    let σ : Equiv.Perm (Fin (m + n₁ + 1)) :=
      (finCongr (by omega)).trans ((finAddEquiv (Equiv.refl (Fin (m + 1))) e).trans
        (finCongr (by omega)))
    have hσ0 : σ 0 = 0 := Fin.ext (by
      change (finAddEquiv (Equiv.refl (Fin (m + 1))) e ⟨0, by omega⟩ : ℕ) = 0
      rw [finAddEquiv_val_of_lt _ _ _ (Nat.zero_lt_succ m)]; rfl)
    have hrem : ∀ t : Fin (m + n₁), (removeAtPerm σ 0 t : ℕ) =
        (finAddEquiv (Equiv.refl (Fin m)) e t : ℕ) := by
      intro t
      have hsym0 : σ.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact hσ0.symm
      have h1 := succAbove_removeAtPerm σ 0 t; rw [hsym0] at h1
      have hval : (removeAtPerm σ 0 t : ℕ) + 1 =
          (finAddEquiv (Equiv.refl (Fin (m + 1))) e ⟨t.1 + 1, by omega⟩ : ℕ) := by
        have h1' : (removeAtPerm σ 0 t : ℕ) + 1 =
            (finAddEquiv (Equiv.refl (Fin (m + 1))) e (Fin.cast (by omega) t.succ) : ℕ) := by
          simpa [Fin.succAbove_zero, σ] using congrArg Fin.val h1
        exact h1'.trans (congrArg (fun z ↦ (finAddEquiv _ _ z : ℕ)) (Fin.ext (by simp)))
      by_cases ht : t.1 < m
      · rw [finAddEquiv_val_of_lt _ _ _ (by omega : t.1 + 1 < m + 1)] at hval
        rw [finAddEquiv_val_of_lt _ _ _ ht]; simp only [Equiv.refl_apply] at hval ⊢; omega
      · push Not at ht
        rw [finAddEquiv_val_of_ge _ _ _ (by omega : m + 1 ≤ t.1 + 1)] at hval
        rw [finAddEquiv_val_of_ge _ _ _ ht]
        have hsub : (⟨t.1 + 1 - (m + 1), by omega⟩ : Fin n₁) = ⟨t.1 - m, by omega⟩ :=
          Fin.ext (by simp)
        rw [hsub] at hval; omega
    have hIH : (permIso (Y' ∘ Fin.succ) (removeAtPerm σ 0)).hom ≍
        strictTensorFin m ((Y ∘ Fin.castAdd n₁) ∘ Fin.succ) ◁
          (equivIso (Y ∘ Fin.natAdd (m + 1)) e).hom := by
      refine ((equivIso_perm_heq _ _).symm.trans (equivIso_heq_congr rfl rfl (Y₂ := Y' ∘ Fin.succ)
        (fun _ ↦ rfl) _ (finAddEquiv (Equiv.refl (Fin m)) e) hrem)).trans ?_
      refine (ih (Y' ∘ Fin.succ)).trans ?_
      exact heq_whiskerLeft_of_heq
        (strictTensorFin_congr rfl fun t : Fin m ↦ congrArg Y (Fin.ext (by simp)))
        (strictTensorFin_congr rfl fun t : Fin n₁ ↦ congrArg Y (Fin.ext (by simp; omega)))
        (strictTensorFin_congr rfl fun t : Fin n₁ ↦ congrArg Y (Fin.ext (by simp; omega)))
        (equivIso_heq_congr rfl rfl (fun t : Fin n₁ ↦ congrArg Y (Fin.ext (by simp; omega))) e e
          fun _ ↦ rfl)
    have hdom : strictTensorFin (m + n₁) ((Y' ∘ Fin.succ) ∘ removeAtPerm σ 0) =
        strictTensorFin m ((Y ∘ Fin.castAdd n₁) ∘ Fin.succ) ⊗
          strictTensorFin n₁ ((Y ∘ Fin.natAdd (m + 1)) ∘ e) :=
      strictTensorFin_split rfl (fun t ↦ congrArg Y (Fin.ext (by
        simp only [Fin.val_cast, Fin.val_succ, Fin.val_castAdd]
        rw [hrem, finAddEquiv_val_of_lt _ _ _ t.2]; rfl)))
        (fun t ↦ congrArg Y (Fin.ext (by
          simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
          rw [hrem, finAddEquiv_val_of_ge _ _ _ (Nat.le_add_right m t.1)]
          have : (⟨m + t.1 - m, by omega⟩ : Fin n₁) = t := Fin.ext (by simp)
          rw [this]; omega)))
    have hcod : strictTensorFin (m + n₁) (Y' ∘ Fin.succ) =
        strictTensorFin m ((Y ∘ Fin.castAdd n₁) ∘ Fin.succ) ⊗
          strictTensorFin n₁ (Y ∘ Fin.natAdd (m + 1)) :=
      strictTensorFin_split rfl (fun t ↦ congrArg Y (Fin.ext (by simp)))
        (fun t ↦ congrArg Y (Fin.ext (by simp; omega)))
    refine (equivIso_heq_congr (by omega : m + 1 + n₁ = m + n₁ + 1)
      (by omega : m + 1 + n₁ = m + n₁ + 1) (Y₂ := Y') (fun _ ↦ rfl)
      (finAddEquiv (Equiv.refl (Fin (m + 1))) e) σ fun _ ↦ rfl).trans ?_
    refine (equivIso_perm_heq Y' σ).trans ((permIso_succ_fix0_heq Y' σ hσ0).trans ?_)
    exact (heq_whiskerLeft_of_heq (congrArg Y (Fin.ext rfl)) hdom hcod hIH).trans
      ((strict_whiskerLeft_tensor_heq' ((Y ∘ Fin.castAdd n₁) 0) _ _).symm.trans
        (heq_whiskerLeft_of_heq (strictTensorFin_succ _).symm rfl rfl HEq.rfl))

private lemma equivIso_add_left_heq {m₁ m₂ n : ℕ} (e : Fin m₁ ≃ Fin m₂) (Y : Fin (m₂ + n) → C) :
    (equivIso Y (finAddEquiv e (Equiv.refl (Fin n)))).hom ≍
      (equivIso (Y ∘ Fin.castAdd n) e).hom ▷ strictTensorFin n (Y ∘ Fin.natAdd m₂) := by
  let e₁ := finAddFlip m₁ n
  let e₂ := finAddEquiv (Equiv.refl (Fin n)) e
  let e₃ := finAddFlip n m₂
  have hfact : finAddEquiv e (Equiv.refl (Fin n)) = (e₁.trans e₂).trans e₃ := by
    ext x; simp only [e₁, e₂, e₃, finAddEquiv, finAddFlip, Equiv.trans_apply,
      Equiv.symm_apply_apply, Equiv.sumCongr_apply, Equiv.sumComm_apply]
    cases finSumFinEquiv.symm x <;> rfl
  let A : Fin m₂ → C := Y ∘ Fin.castAdd n
  let B : Fin n → C := Y ∘ Fin.natAdd m₂
  have h1 : (equivIso ((Y ∘ e₃) ∘ e₂) e₁).hom ≍
      (β_ (strictTensorFin m₁ (A ∘ e)) (strictTensorFin n B)).hom := by
    refine (equivIso_finAddFlip_heq ((Y ∘ e₃) ∘ e₂)).trans ?_
    exact braiding_heq_congr
      (strictTensorFin_congr rfl fun t : Fin m₁ ↦
        congrArg Y (by simp [e₂, e₃, finAddEquiv_natAdd, finAddFlip_natAdd]))
      (strictTensorFin_congr rfl fun t : Fin n ↦
        congrArg Y (by simp [e₂, e₃, finAddEquiv_castAdd, finAddFlip_castAdd]))
  have h2 : (equivIso (Y ∘ e₃) e₂).hom ≍ strictTensorFin n B ◁ (equivIso A e).hom := by
    refine (equivIso_add_right_heq e (Y ∘ e₃)).trans ?_
    exact heq_whiskerLeft_of_heq
      (strictTensorFin_congr rfl fun t : Fin n ↦ congrArg Y (finAddFlip_castAdd n m₂ t))
      (strictTensorFin_congr rfl fun t : Fin m₁ ↦ congrArg Y (finAddFlip_natAdd n m₂ (e t)))
      (strictTensorFin_congr rfl fun t : Fin m₂ ↦ congrArg Y (finAddFlip_natAdd n m₂ t))
      (equivIso_heq_congr rfl rfl (fun t : Fin m₂ ↦ congrArg Y (finAddFlip_natAdd n m₂ t)) e e
        fun _ ↦ rfl)
  have h3 : (equivIso Y e₃).hom ≍ (β_ (strictTensorFin n B) (strictTensorFin m₂ A)).hom :=
    equivIso_finAddFlip_heq Y
  have hdom : strictTensorFin (m₁ + n) (((Y ∘ e₃) ∘ e₂) ∘ e₁) =
      strictTensorFin m₁ (A ∘ e) ⊗ strictTensorFin n B :=
    (strictTensorFin_add m₁ n _).trans (congrArg₂ (· ⊗ ·)
      (strictTensorFin_congr rfl fun t : Fin m₁ ↦ congrArg Y (by
        simp [e₁, e₂, e₃, finAddFlip_castAdd, finAddEquiv_natAdd, finAddFlip_natAdd]))
      (strictTensorFin_congr rfl fun t : Fin n ↦ congrArg Y (by
        simp [e₁, e₂, e₃, finAddFlip_natAdd, finAddEquiv_castAdd, finAddFlip_castAdd])))
  have hm1 : strictTensorFin (n + m₁) ((Y ∘ e₃) ∘ e₂) =
      strictTensorFin n B ⊗ strictTensorFin m₁ (A ∘ e) :=
    (strictTensorFin_add n m₁ _).trans (congrArg₂ (· ⊗ ·)
      (strictTensorFin_congr rfl fun t : Fin n ↦ congrArg Y (by
        simp [e₂, e₃, finAddEquiv_castAdd, finAddFlip_castAdd]))
      (strictTensorFin_congr rfl fun t : Fin m₁ ↦ congrArg Y (by
        simp [e₂, e₃, finAddEquiv_natAdd, finAddFlip_natAdd])))
  have hm2 : strictTensorFin (n + m₂) (Y ∘ e₃) = strictTensorFin n B ⊗ strictTensorFin m₂ A :=
    (strictTensorFin_add n m₂ _).trans (congrArg₂ (· ⊗ ·)
      (strictTensorFin_congr rfl fun t : Fin n ↦ congrArg Y (finAddFlip_castAdd n m₂ t))
      (strictTensorFin_congr rfl fun t : Fin m₂ ↦ congrArg Y (finAddFlip_natAdd n m₂ t)))
  rw [hfact, ← equivIso_trans, ← equivIso_trans]
  refine (heq_comp_of_heq hdom hm2 (strictTensorFin_add m₂ n Y)
    (heq_comp_of_heq hdom hm1 hm2 h1 h2) h3).trans (heq_of_eq ?_)
  rw [← BraidedCategory.braiding_naturality_left, Category.assoc, SymmetricCategory.symmetry,
    Category.comp_id]

private lemma equivIso_add_heq {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂) (Y : Fin (m₂ + n₂) → C) :
    (equivIso Y (finAddEquiv e₁ e₂)).hom ≍
      (equivIso (Y ∘ Fin.castAdd n₂) e₁).hom ⊗ₘ (equivIso (Y ∘ Fin.natAdd m₂) e₂).hom := by
  let eL := finAddEquiv e₁ (Equiv.refl (Fin n₁))
  let eR := finAddEquiv (Equiv.refl (Fin m₂)) e₂
  have hfact : finAddEquiv e₁ e₂ = eL.trans eR := by rw [finAddEquiv_trans]; simp
  have hL : (equivIso (Y ∘ eR) eL).hom ≍
      (equivIso (Y ∘ Fin.castAdd n₂) e₁).hom ▷ strictTensorFin n₁ ((Y ∘ Fin.natAdd m₂) ∘ e₂) := by
    refine (equivIso_add_left_heq e₁ (Y ∘ eR)).trans ?_
    exact heq_whiskerRight_of_heq
      (strictTensorFin_congr rfl fun t : Fin m₁ ↦ congrArg Y (finAddEquiv_castAdd _ _ (e₁ t)))
      (strictTensorFin_congr rfl fun t : Fin m₂ ↦ congrArg Y (finAddEquiv_castAdd _ _ t))
      (strictTensorFin_congr rfl fun t : Fin n₁ ↦ congrArg Y (finAddEquiv_natAdd _ _ t))
      (equivIso_heq_congr rfl rfl (fun t : Fin m₂ ↦ congrArg Y (finAddEquiv_castAdd _ _ t)) e₁ e₁
        fun _ ↦ rfl)
  have hdom : strictTensorFin (m₁ + n₁) ((Y ∘ eR) ∘ eL) =
      strictTensorFin m₁ ((Y ∘ Fin.castAdd n₂) ∘ e₁) ⊗
        strictTensorFin n₁ ((Y ∘ Fin.natAdd m₂) ∘ e₂) :=
    (strictTensorFin_add m₁ n₁ _).trans (congrArg₂ (· ⊗ ·)
      (strictTensorFin_congr rfl fun t : Fin m₁ ↦
        congrArg Y (by simp [eL, eR, finAddEquiv_castAdd]))
      (strictTensorFin_congr rfl fun t : Fin n₁ ↦
        congrArg Y (by simp [eL, eR, finAddEquiv_natAdd])))
  have hmid : strictTensorFin (m₂ + n₁) (Y ∘ eR) =
      strictTensorFin m₂ (Y ∘ Fin.castAdd n₂) ⊗ strictTensorFin n₁ ((Y ∘ Fin.natAdd m₂) ∘ e₂) :=
    (strictTensorFin_add m₂ n₁ _).trans (congrArg₂ (· ⊗ ·)
      (strictTensorFin_congr rfl fun t : Fin m₂ ↦ congrArg Y (finAddEquiv_castAdd _ _ t))
      (strictTensorFin_congr rfl fun t : Fin n₁ ↦ congrArg Y (finAddEquiv_natAdd _ _ t)))
  rw [hfact, ← equivIso_trans, MonoidalCategory.tensorHom_def]
  exact heq_comp_of_heq hdom hmid (strictTensorFin_add m₂ n₂ Y) hL (equivIso_add_right_heq e₂ Y)

/-- Flattened sigma-indexed family of objects. -/
@[expose] def evalSigma {k : ℕ} {m : Fin k → ℕ} (Z : (i : Fin k) → Fin (m i) → C)
    (p : Fin (∑ i, m i)) : C :=
  Z (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

omit [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [StrictMonoidalCategory C] in
/-- Evaluation of `evalSigma` on an equal sigma pair. -/
theorem evalSigma_eq {k : ℕ} {m : Fin k → ℕ} (Z : (i : Fin k) → Fin (m i) → C)
    {p : Fin (∑ i, m i)} {r : (i : Fin k) × Fin (m i)} (h : finSigmaFinEquiv.symm p = r) :
    evalSigma Z p = Z r.1 r.2 :=
  congrArg (fun s : (i : Fin k) × Fin (m i) ↦ Z s.1 s.2) h

omit [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [StrictMonoidalCategory C] in
private lemma evalSigma_castAdd {k : ℕ} {m : Fin (k + 1) → ℕ}
    (Z : (i : Fin (k + 1)) → Fin (m i) → C) (a : Fin (m 0)) :
    evalSigma Z (Fin.cast (Fin.sum_univ_succ m).symm (Fin.castAdd (∑ i : Fin k, m i.succ) a)) =
      Z 0 a :=
  evalSigma_eq Z (finSigmaFinEquiv_succ_castAdd m a)

omit [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [StrictMonoidalCategory C] in
private lemma evalSigma_natAdd {k : ℕ} {m : Fin (k + 1) → ℕ}
    (Z : (i : Fin (k + 1)) → Fin (m i) → C) (b : Fin (∑ i : Fin k, m i.succ)) :
    evalSigma Z (Fin.cast (Fin.sum_univ_succ m).symm (Fin.natAdd (m 0) b)) =
      evalSigma (fun i : Fin k ↦ Z i.succ) b :=
  evalSigma_eq Z (finSigmaFinEquiv_succ_natAdd m b)

omit [SymmetricCategory C] in
/-- Iterated strict tensor product over a sigma-flattened family. -/
theorem strictTensorFin_evalSigma {k : ℕ} (m : Fin k → ℕ)
    (Z : (i : Fin k) → Fin (m i) → C) :
    strictTensorFin (∑ i, m i) (evalSigma Z) =
      strictTensorFin k (fun i ↦ strictTensorFin (m i) (Z i)) :=
  strictTensorFin_sigma k m Z

private lemma finSigmaFinEquiv_symm_congr {k : ℕ} {m₁ m₂ : Fin k → ℕ} (hm : m₁ = m₂)
    (c : Fin (∑ r, m₁ r)) :
    (finSigmaFinEquiv.symm (Fin.cast (by rw [hm]) c) : (r : Fin k) × Fin (m₂ r)).1 =
      (finSigmaFinEquiv.symm c).1 ∧
    (finSigmaFinEquiv.symm (Fin.cast (by rw [hm]) c) : (r : Fin k) × Fin (m₂ r)).2 ≍
      (finSigmaFinEquiv.symm c).2 := by
  subst hm; exact ⟨rfl, HEq.rfl⟩

/-- Inner fiberwise equivalence on a sigma index type. -/
@[expose] def sigmaInnerEquiv {k : ℕ} {m₁ m₂ : Fin k → ℕ}
    (e : ∀ i : Fin k, Fin (m₁ i) ≃ Fin (m₂ i)) :
    Fin (∑ i, m₁ i) ≃ Fin (∑ i, m₂ i) :=
  finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight e).trans finSigmaFinEquiv)

/-- Inverse action of `finSigmaFinEquiv` on `sigmaInnerEquiv`. -/
theorem finSigmaFinEquiv_symm_sigmaInner {k : ℕ} {m₁ m₂ : Fin k → ℕ}
    (e : ∀ i : Fin k, Fin (m₁ i) ≃ Fin (m₂ i)) (p : Fin (∑ i, m₁ i)) :
    finSigmaFinEquiv.symm (sigmaInnerEquiv e p) =
      ⟨(finSigmaFinEquiv.symm p).1, e _ (finSigmaFinEquiv.symm p).2⟩ := by
  simp [sigmaInnerEquiv]

/-- Inner-block decomposition of `equivIso` along `sigmaInnerEquiv`. -/
theorem equivIso_sigma_inner_heq {k : ℕ} {m₁ m₂ : Fin k → ℕ}
    (e : ∀ i : Fin k, Fin (m₁ i) ≃ Fin (m₂ i)) (Z : (i : Fin k) → Fin (m₂ i) → C) :
    (equivIso (evalSigma Z) (sigmaInnerEquiv e)).hom ≍
      strictTensorFinMap (fun i ↦ (equivIso (Z i) (e i)).hom) := by
  induction k with
  | zero =>
    refine (equivIso_heq_congr (by simp : (∑ i : Fin 0, m₁ i) = 0)
      (by simp : (∑ i : Fin 0, m₂ i) = 0) (Y₂ := Fin.elim0) (fun p ↦ Fin.elim0 p)
      (sigmaInnerEquiv e) (finCongr rfl) fun i ↦ Fin.elim0 (Fin.cast (by simp) i)).trans ?_
    exact equivIso_finCongr_heq rfl Fin.elim0
  | succ k ih =>
    let eTail := sigmaInnerEquiv (fun i : Fin k ↦ e i.succ)
    let eAdd := finAddEquiv (e 0) eTail
    let Y₂ : Fin (m₂ 0 + ∑ i : Fin k, m₂ i.succ) → C :=
      fun p ↦ evalSigma Z (Fin.cast (Fin.sum_univ_succ m₂).symm p)
    have hval : ∀ p : Fin (∑ i : Fin (k + 1), m₁ i),
        (sigmaInnerEquiv e p : ℕ) = (eAdd (Fin.cast (Fin.sum_univ_succ m₁) p) : ℕ) := by
      intro p
      set q := Fin.cast (Fin.sum_univ_succ m₁) p
      have hp : p = Fin.cast (Fin.sum_univ_succ m₁).symm q := by simp [q]
      rw [hp]; refine Fin.addCases ?_ ?_ q
      · intro a
        have h2 : finSigmaFinEquiv (n := m₂) ⟨0, e 0 a⟩ =
            Fin.cast (Fin.sum_univ_succ m₂).symm (Fin.castAdd _ (e 0 a)) :=
          finSigmaFinEquiv.symm.injective (by
            rw [Equiv.symm_apply_apply, finSigmaFinEquiv_succ_castAdd])
        simp only [sigmaInnerEquiv, eAdd, Equiv.trans_apply, finSigmaFinEquiv_succ_castAdd,
          Equiv.sigmaCongrRight_apply, h2, Fin.val_cast, finAddEquiv_castAdd]
      · intro b
        have h2 : finSigmaFinEquiv (n := m₂)
            ⟨(finSigmaFinEquiv.symm b).1.succ, e _ (finSigmaFinEquiv.symm b).2⟩ =
            Fin.cast (Fin.sum_univ_succ m₂).symm (Fin.natAdd (m₂ 0) (eTail b)) :=
          finSigmaFinEquiv.symm.injective (by
            rw [Equiv.symm_apply_apply, finSigmaFinEquiv_succ_natAdd,
              finSigmaFinEquiv_symm_sigmaInner])
        simp only [sigmaInnerEquiv, eAdd, Equiv.trans_apply, finSigmaFinEquiv_succ_natAdd,
          Equiv.sigmaCongrRight_apply, h2, Fin.val_cast, finAddEquiv_natAdd]
    have hL : (equivIso (Y₂ ∘ Fin.castAdd _) (e 0)).hom ≍ (equivIso (Z 0) (e 0)).hom :=
      equivIso_heq_congr rfl rfl (Y₂ := Z 0) (fun a ↦ evalSigma_castAdd Z a) (e 0) (e 0)
        fun _ ↦ rfl
    have hR : (equivIso (Y₂ ∘ Fin.natAdd (m₂ 0)) eTail).hom ≍
        strictTensorFinMap (fun i : Fin k ↦ (equivIso (Z i.succ) (e i.succ)).hom) :=
      (equivIso_heq_congr rfl rfl (Y₂ := evalSigma (fun i : Fin k ↦ Z i.succ))
        (fun b ↦ evalSigma_natAdd Z b) eTail eTail fun _ ↦ rfl).trans
        (ih (fun i ↦ e i.succ) (fun i ↦ Z i.succ))
    refine (equivIso_heq_congr (Fin.sum_univ_succ m₁) (Fin.sum_univ_succ m₂) (Y₂ := Y₂)
      (fun j ↦ by simp [Y₂]) (sigmaInnerEquiv e) eAdd hval).trans ?_
    refine (equivIso_add_heq (e 0) eTail Y₂).trans ?_
    exact heq_tensorHom_of_heq
      (strictTensorFin_congr rfl fun a ↦ evalSigma_castAdd Z (e 0 a))
      (strictTensorFin_congr rfl fun a ↦ evalSigma_castAdd Z a)
      ((strictTensorFin_congr rfl fun b ↦ (evalSigma_natAdd Z (eTail b)).trans
        (evalSigma_eq (fun i ↦ Z i.succ) (finSigmaFinEquiv_symm_sigmaInner _ b))).trans
        (strictTensorFin_evalSigma (fun i ↦ m₁ i.succ) (fun i ↦ Z i.succ ∘ e i.succ)))
      ((strictTensorFin_congr rfl fun b ↦ evalSigma_natAdd Z b).trans
        (strictTensorFin_evalSigma (fun i ↦ m₂ i.succ) (fun i ↦ Z i.succ))) hL hR

/-- Outer base equivalence on a sigma index type. -/
@[expose] def sigmaOuterEquiv {k l : ℕ} (m : Fin l → ℕ) (e : Fin k ≃ Fin l) :
    Fin (∑ i, m (e i)) ≃ Fin (∑ j, m j) :=
  finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongr e fun _ ↦ Equiv.refl _).trans finSigmaFinEquiv)

/-- Inverse action of `finSigmaFinEquiv` on `sigmaOuterEquiv`. -/
theorem finSigmaFinEquiv_symm_sigmaOuter {k l : ℕ} (m : Fin l → ℕ) (e : Fin k ≃ Fin l)
    (p : Fin (∑ i, m (e i))) :
    finSigmaFinEquiv.symm (sigmaOuterEquiv m e p) =
      ⟨e (finSigmaFinEquiv.symm p).1, (finSigmaFinEquiv.symm p).2⟩ := by
  simp [sigmaOuterEquiv, Equiv.sigmaCongr]

omit [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [StrictMonoidalCategory C] in
/-- Evaluation of `evalSigma` after `sigmaOuterEquiv`. -/
theorem evalSigma_sigmaOuter {k l : ℕ} (m : Fin l → ℕ) (e : Fin k ≃ Fin l)
    (Z : (j : Fin l) → Fin (m j) → C) (p : Fin (∑ i, m (e i))) :
    evalSigma Z (sigmaOuterEquiv m e p) = evalSigma (fun i ↦ Z (e i)) p :=
  evalSigma_eq Z (finSigmaFinEquiv_symm_sigmaOuter m e p)

private lemma sigmaOuterEquiv_trans_val {k l r : ℕ} (m : Fin r → ℕ)
    (e₁ : Fin k ≃ Fin l) (e₂ : Fin l ≃ Fin r) (p : Fin (∑ i, m ((e₁.trans e₂) i))) :
    sigmaOuterEquiv m (e₁.trans e₂) p =
      sigmaOuterEquiv m e₂ (sigmaOuterEquiv (m ∘ e₂) e₁ p) := by
  apply finSigmaFinEquiv.symm.injective
  have h1 := finSigmaFinEquiv_symm_sigmaOuter (m ∘ e₂) e₁ p
  rw [finSigmaFinEquiv_symm_sigmaOuter m (e₁.trans e₂) p, finSigmaFinEquiv_symm_sigmaOuter m e₂, h1]
  rfl

/-- Lift `e : Fin k ≃ Fin l` to `Fin (k + 1) ≃ Fin (l + 1)` fixing `0`. -/
private def liftSuccEquiv {k l : ℕ} (e : Fin k ≃ Fin l) : Fin (k + 1) ≃ Fin (l + 1) where
  toFun := Fin.cases 0 (fun i ↦ (e i).succ)
  invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
  left_inv := Fin.cases rfl fun i ↦ by simp
  right_inv := Fin.cases rfl fun j ↦ by simp

private lemma equivIso_sigma_outer_liftSucc_heq {k l : ℕ} (m : Fin (l + 1) → ℕ)
    (e : Fin k ≃ Fin l) (Z : (j : Fin (l + 1)) → Fin (m j) → C) :
    (equivIso (evalSigma Z) (sigmaOuterEquiv m (liftSuccEquiv e))).hom ≍
      strictTensorFin (m 0) (Z 0) ◁
        (equivIso (evalSigma (fun j : Fin l ↦ Z j.succ))
          (sigmaOuterEquiv (m ∘ Fin.succ) e)).hom := by
  let eTail := sigmaOuterEquiv (m ∘ Fin.succ) e
  let eAdd := finAddEquiv (Equiv.refl (Fin (m 0))) eTail
  let Y₂ : Fin (m 0 + ∑ j : Fin l, m j.succ) → C :=
    fun q ↦ evalSigma Z (Fin.cast (Fin.sum_univ_succ m).symm q)
  have hsumL : (∑ i : Fin (k + 1), m (liftSuccEquiv e i)) =
      m 0 + ∑ i : Fin k, (m ∘ Fin.succ) (e i) := by
    rw [Fin.sum_univ_succ]; rfl
  have hval : ∀ p : Fin (∑ i : Fin (k + 1), m (liftSuccEquiv e i)),
      (sigmaOuterEquiv m (liftSuccEquiv e) p : ℕ) = (eAdd (Fin.cast hsumL p) : ℕ) := by
    intro p
    set q := Fin.cast hsumL p
    have hp : p = Fin.cast hsumL.symm q := by simp [q]
    rw [hp]; refine Fin.addCases ?_ ?_ q
    · intro a
      have h1 : finSigmaFinEquiv.symm (Fin.cast hsumL.symm (Fin.castAdd _ a)) = ⟨0, a⟩ :=
        finSigmaFinEquiv_succ_castAdd (m ∘ liftSuccEquiv e) a
      have h2 : sigmaOuterEquiv m (liftSuccEquiv e) (Fin.cast hsumL.symm (Fin.castAdd _ a)) =
          Fin.cast (Fin.sum_univ_succ m).symm (Fin.castAdd _ a) :=
        finSigmaFinEquiv.symm.injective (by
          rw [finSigmaFinEquiv_symm_sigmaOuter, h1, finSigmaFinEquiv_succ_castAdd]; rfl)
      rw [h2]; simp only [eAdd, finAddEquiv_castAdd, Equiv.refl_apply, Fin.val_cast,
        Fin.val_castAdd]
    · intro b
      have h1 : finSigmaFinEquiv.symm (Fin.cast hsumL.symm (Fin.natAdd (m 0) b)) =
          ⟨(finSigmaFinEquiv.symm b).1.succ, (finSigmaFinEquiv.symm b).2⟩ :=
        finSigmaFinEquiv_succ_natAdd (m ∘ liftSuccEquiv e) b
      have h2 : sigmaOuterEquiv m (liftSuccEquiv e) (Fin.cast hsumL.symm (Fin.natAdd (m 0) b)) =
          Fin.cast (Fin.sum_univ_succ m).symm (Fin.natAdd (m 0) (eTail b)) := by
        apply finSigmaFinEquiv.symm.injective
        rw [finSigmaFinEquiv_symm_sigmaOuter, h1, finSigmaFinEquiv_succ_natAdd]
        exact (congrArg
          (fun s : (j : Fin l) × Fin (m j.succ) ↦ (⟨s.1.succ, s.2⟩ : (j : Fin (l + 1)) × Fin (m j)))
          (finSigmaFinEquiv_symm_sigmaOuter (m ∘ Fin.succ) e b)).symm
      rw [h2]; simp only [eAdd, finAddEquiv_natAdd, Fin.val_cast, Fin.val_natAdd]
  refine (equivIso_heq_congr hsumL (Fin.sum_univ_succ m) (Y₂ := Y₂) (fun _ ↦ by simp [Y₂])
    (sigmaOuterEquiv m (liftSuccEquiv e)) eAdd hval).trans ?_
  refine (equivIso_add_right_heq eTail Y₂).trans ?_
  exact heq_whiskerLeft_of_heq
    (strictTensorFin_congr rfl fun a ↦ evalSigma_castAdd Z a)
    (strictTensorFin_congr rfl fun b ↦ evalSigma_natAdd Z (eTail b))
    (strictTensorFin_congr rfl fun b ↦ evalSigma_natAdd Z b)
    (equivIso_heq_congr rfl rfl (Y₂ := evalSigma (fun j : Fin l ↦ Z j.succ))
      (fun b ↦ evalSigma_natAdd Z b) eTail eTail fun _ ↦ rfl)

/-- Cyclic prefix extraction permutation sending `p ↦ 0` and `p.succAbove r ↦ r.succ`. -/
private def extractPerm {l : ℕ} (p : Fin (l + 1)) : Equiv.Perm (Fin (l + 1)) where
  toFun i := if i.1 = p.1 then 0 else if h : i.1 < p.1 then ⟨i.1 + 1, by omega⟩ else i
  invFun := Fin.cases p p.succAbove
  left_inv i := by
    by_cases h1 : i.1 = p.1
    · simp only [h1, ↓reduceIte, Fin.cases_zero]; exact Fin.ext h1.symm
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.1 < p.1
      · simp only [h2, ↓reduceDIte]
        have heq : (⟨i.1 + 1, by omega⟩ : Fin (l + 1)) = (⟨i.1, by omega⟩ : Fin l).succ := rfl
        rw [heq, Fin.cases_succ,
          Fin.succAbove_of_castSucc_lt p ⟨i.1, by omega⟩ (Fin.mk_lt_mk.mpr h2)]
        exact Fin.ext rfl
      · simp only [h2, ↓reduceDIte]
        have heq : i = (⟨i.1 - 1, by omega⟩ : Fin l).succ := Fin.ext (by simp; omega)
        conv_lhs => rw [heq]
        rw [Fin.cases_succ, Fin.succAbove_of_le_castSucc p ⟨i.1 - 1, by omega⟩
          (Fin.mk_le_mk.mpr (by omega : p.1 ≤ i.1 - 1))]
        exact Fin.ext (by simp; omega)
  right_inv j := by
    refine Fin.cases ?_ ?_ j
    · simp
    · intro r
      change (fun i : Fin (l + 1) ↦
        if i.1 = p.1 then 0 else if h : i.1 < p.1 then ⟨i.1 + 1, by omega⟩ else i)
        (p.succAbove r) = r.succ
      by_cases hr : r.castSucc < p
      · rw [Fin.succAbove_of_castSucc_lt _ _ hr]
        have hlt : r.1 < p.1 := hr
        have hne : r.1 ≠ p.1 := Nat.ne_of_lt hlt
        simp only [Fin.val_castSucc, hne, ↓reduceIte, hlt, ↓reduceDIte]; exact Fin.ext rfl
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hr)]
        have hle : p.1 ≤ r.1 := not_lt.mp hr
        have hne : r.1 + 1 ≠ p.1 := by omega
        have hlt : ¬(r.1 + 1 < p.1) := by omega
        simp only [Fin.val_succ, hne, ↓reduceIte, hlt, ↓reduceDIte]

private lemma extractPerm_zero {l : ℕ} : extractPerm (0 : Fin (l + 1)) = Equiv.refl _ := by
  ext i; simp only [extractPerm, Equiv.coe_fn_mk, Equiv.refl_apply, Fin.val_zero]
  by_cases h : i.1 = 0 <;> simp [h]

private lemma extractPerm_succ {l : ℕ} (q : Fin (l + 1)) :
    extractPerm q.succ =
      (liftSuccEquiv (extractPerm q)).trans (Equiv.swap (0 : Fin (l + 2)) 1) := by
  ext i; refine Fin.cases ?_ ?_ i
  · simp [extractPerm, liftSuccEquiv]
  · intro r
    simp only [Equiv.trans_apply, liftSuccEquiv, Equiv.coe_fn_mk, Fin.cases_succ, extractPerm]
    by_cases h1 : r.1 = q.1
    · simp [h1]
    · have h1' : r.succ.1 ≠ q.succ.1 := by simp [h1]
      by_cases h2 : r.1 < q.1
      · have h2' : r.succ.1 < q.succ.1 := by simp [h2]
        have hne0 : (⟨r.1 + 1, by omega⟩ : Fin (l + 1)).succ ≠ 0 := Fin.succ_ne_zero _
        have hne1 : (⟨r.1 + 1, by omega⟩ : Fin (l + 1)).succ ≠ 1 := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [h1, h1', h2, h2', ↓reduceIte, ↓reduceDIte,
          Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        rfl
      · have h2' : ¬(r.succ.1 < q.succ.1) := by simp [h2]
        have hne0 : r.succ ≠ 0 := Fin.succ_ne_zero _
        have hne1 : r.succ ≠ 1 := by
          intro h; have := congrArg Fin.val h
          simp only [Fin.val_succ, Fin.val_one] at this; omega
        simp only [h1, h1', h2, h2', ↓reduceIte, ↓reduceDIte,
          Equiv.swap_apply_of_ne_of_ne hne0 hne1]

private lemma swap01_succ_succ {l : ℕ} (r : Fin l) :
    Equiv.swap (0 : Fin (l + 2)) 1 r.succ.succ = r.succ.succ :=
  Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
    intro h; have := congrArg Fin.val h; simp at this)

private lemma fin_cast_heq {a b : ℕ} (h : a = b) (x : Fin a) : Fin.cast h x ≍ x := by
  subst h; rfl

private lemma sigmaOuterEquiv_eq_trans_val {k l : ℕ} (m : Fin l → ℕ)
    {e e₁ : Fin k ≃ Fin l} {e₂ : Fin l ≃ Fin l} (he : e = e₁.trans e₂)
    (hsum : (∑ i, m (e i)) = ∑ i, (m ∘ e₂) (e₁ i)) (r : Fin (∑ i, m (e i))) :
    (sigmaOuterEquiv m e r : ℕ) =
      (((sigmaOuterEquiv (m ∘ e₂) e₁).trans (sigmaOuterEquiv m e₂)) (Fin.cast hsum r) : ℕ) := by
  subst he; exact congrArg Fin.val (sigmaOuterEquiv_trans_val m e₁ e₂ r)

private lemma equivIso_sigma_outer_swap01_heq {l : ℕ} (n : Fin (l + 2) → ℕ)
    (Z : (j : Fin (l + 2)) → Fin (n j) → C) :
    (equivIso (evalSigma Z) (sigmaOuterEquiv n (Equiv.swap (0 : Fin (l + 2)) 1))).hom ≍
      (β_ (strictTensorFin (n 1) (Z 1)) (strictTensorFin (n 0) (Z 0))).hom ▷
        strictTensorFin l (fun r ↦ strictTensorFin (n r.succ.succ) (Z r.succ.succ)) := by
  let sw := Equiv.swap (0 : Fin (l + 2)) 1
  let S : ℕ := ∑ r : Fin l, (n ∘ Fin.succ) r.succ
  have hsumR : (∑ j : Fin (l + 2), n j) = (n 0 + n 1) + S := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; exact (add_assoc _ _ _).symm
  have hsumL : (∑ i : Fin (l + 2), n (sw i)) = (n 1 + n 0) + S := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : sw 0 = 1 := Equiv.swap_apply_left _ _
    have h1 : sw (Fin.succ 0) = 0 := Equiv.swap_apply_right _ _
    have h2 : ∀ r : Fin l, sw r.succ.succ = r.succ.succ := swap01_succ_succ
    simp only [h0, h1, h2, S, Function.comp_apply, add_assoc]
  let eAdd : Fin ((n 1 + n 0) + S) ≃ Fin ((n 0 + n 1) + S) :=
    finAddEquiv (finAddFlip (n 1) (n 0)) (Equiv.refl (Fin S))
  let Y₂ : Fin ((n 0 + n 1) + S) → C := fun q ↦ evalSigma Z (Fin.cast hsumR.symm q)
  have hcastR0 : ∀ a : Fin (n 0),
      finSigmaFinEquiv.symm (Fin.cast hsumR.symm (Fin.castAdd S (Fin.castAdd (n 1) a))) =
        ⟨0, a⟩ := fun a ↦ by
    have : Fin.cast hsumR.symm (Fin.castAdd S (Fin.castAdd (n 1) a)) =
        Fin.cast (Fin.sum_univ_succ n).symm (Fin.castAdd _ a) := Fin.ext rfl
    rw [this, finSigmaFinEquiv_succ_castAdd]
  have hcastR1 : ∀ b : Fin (n 1),
      finSigmaFinEquiv.symm (Fin.cast hsumR.symm (Fin.castAdd S (Fin.natAdd (n 0) b))) =
        ⟨1, b⟩ := fun b ↦ by
    let b' : Fin ((n ∘ Fin.succ) 0) := b
    have h1 : Fin.cast hsumR.symm (Fin.castAdd S (Fin.natAdd (n 0) b)) =
        Fin.cast (Fin.sum_univ_succ n).symm
          (Fin.natAdd (n 0) (Fin.cast (Fin.sum_univ_succ (n ∘ Fin.succ)).symm
            (Fin.castAdd S b'))) :=
      Fin.ext (by dsimp [Fin.cast, Fin.castAdd, Fin.natAdd, b'])
    rw [h1, finSigmaFinEquiv_succ_natAdd, finSigmaFinEquiv_succ_castAdd (n ∘ Fin.succ) b']; rfl
  have hcastR2 : ∀ c : Fin S,
      finSigmaFinEquiv.symm (Fin.cast hsumR.symm (Fin.natAdd (n 0 + n 1) c)) =
        ⟨(finSigmaFinEquiv.symm c).1.succ.succ, (finSigmaFinEquiv.symm c).2⟩ := fun c ↦ by
    have h1 : Fin.cast hsumR.symm (Fin.natAdd (n 0 + n 1) c) =
        Fin.cast (Fin.sum_univ_succ n).symm
          (Fin.natAdd (n 0) (Fin.cast (Fin.sum_univ_succ (n ∘ Fin.succ)).symm
            (Fin.natAdd ((n ∘ Fin.succ) 0) c))) :=
      Fin.ext (by dsimp [Fin.cast, Fin.natAdd, Function.comp_apply]; exact add_assoc _ _ _)
    rw [h1, finSigmaFinEquiv_succ_natAdd, finSigmaFinEquiv_succ_natAdd (n ∘ Fin.succ) c]
  have hval : ∀ p : Fin (∑ i : Fin (l + 2), n (sw i)),
      (sigmaOuterEquiv n sw p : ℕ) = (eAdd (Fin.cast hsumL p) : ℕ) := by
    intro p
    set q := Fin.cast hsumL p
    have hp : p = Fin.cast hsumL.symm q := by simp [q]
    rw [hp]; refine Fin.addCases ?_ ?_ q
    · refine Fin.addCases ?_ ?_
      · intro b
        have hb' : n 1 = (n ∘ sw) 0 := by simp [sw]
        let b' : Fin ((n ∘ sw) 0) := Fin.cast hb' b
        have hL : finSigmaFinEquiv.symm (Fin.cast hsumL.symm
            (Fin.castAdd S (Fin.castAdd (n 0) b))) = ⟨0, b'⟩ := by
          have : Fin.cast hsumL.symm (Fin.castAdd S (Fin.castAdd (n 0) b)) =
              Fin.cast (Fin.sum_univ_succ (n ∘ sw)).symm (Fin.castAdd _ b') :=
            Fin.ext (by simp [b'])
          rw [this]; exact finSigmaFinEquiv_succ_castAdd (n ∘ sw) b'
        have hR : sigmaOuterEquiv n sw (Fin.cast hsumL.symm (Fin.castAdd S (Fin.castAdd (n 0) b))) =
            Fin.cast hsumR.symm (Fin.castAdd S (Fin.natAdd (n 0) b)) :=
          finSigmaFinEquiv.symm.injective (by
            rw [finSigmaFinEquiv_symm_sigmaOuter, hL, hcastR1]
            exact Sigma.ext (Equiv.swap_apply_left (0 : Fin (l + 2)) 1) (fin_cast_heq hb' b))
        rw [hR]; simp only [eAdd, finAddEquiv_castAdd, finAddFlip_castAdd, Fin.val_cast,
          Fin.val_castAdd, Fin.val_natAdd]
      · intro a
        have ha' : n 0 = (n ∘ sw ∘ Fin.succ) 0 := by simp [sw]
        let a' : Fin ((n ∘ sw ∘ Fin.succ) 0) := Fin.cast ha' a
        have hL : finSigmaFinEquiv.symm (Fin.cast hsumL.symm
            (Fin.castAdd S (Fin.natAdd (n 1) a))) = ⟨Fin.succ 0, a'⟩ := by
          have h1 : Fin.cast hsumL.symm (Fin.castAdd S (Fin.natAdd (n 1) a)) =
              Fin.cast (Fin.sum_univ_succ (n ∘ sw)).symm
                (Fin.natAdd ((n ∘ sw) 0) (Fin.cast (Fin.sum_univ_succ (n ∘ sw ∘ Fin.succ)).symm
                  (Fin.castAdd _ a'))) :=
            Fin.ext (by
              dsimp [Fin.cast, Fin.castAdd, Fin.natAdd, a', sw]
              rw [Equiv.swap_apply_left])
          rw [h1, finSigmaFinEquiv_succ_natAdd (n ∘ sw),
            finSigmaFinEquiv_succ_castAdd (n ∘ sw ∘ Fin.succ) a']
        have hR : sigmaOuterEquiv n sw (Fin.cast hsumL.symm (Fin.castAdd S (Fin.natAdd (n 1) a))) =
            Fin.cast hsumR.symm (Fin.castAdd S (Fin.castAdd (n 1) a)) :=
          finSigmaFinEquiv.symm.injective (by
            rw [finSigmaFinEquiv_symm_sigmaOuter, hL, hcastR0]
            exact Sigma.ext (Equiv.swap_apply_right (0 : Fin (l + 2)) 1) (fin_cast_heq ha' a))
        rw [hR]; simp only [eAdd, finAddEquiv_castAdd, finAddFlip_natAdd, Fin.val_cast,
          Fin.val_castAdd]
    · intro c
      have hfn : (fun r : Fin l ↦ n r.succ.succ) = (fun r : Fin l ↦ n (sw r.succ.succ)) :=
        funext fun r ↦ congrArg n (swap01_succ_succ r).symm
      have hS : S = ∑ r : Fin l, n r.succ.succ := rfl
      let c' : Fin (∑ r : Fin l, n (sw r.succ.succ)) := Fin.cast (hS.trans (by rw [hfn])) c
      have hL : finSigmaFinEquiv.symm (Fin.cast hsumL.symm (Fin.natAdd (n 1 + n 0) c)) =
          ⟨(finSigmaFinEquiv.symm c').1.succ.succ, (finSigmaFinEquiv.symm c').2⟩ := by
        have h1 : Fin.cast hsumL.symm (Fin.natAdd (n 1 + n 0) c) =
            Fin.cast (Fin.sum_univ_succ (n ∘ sw)).symm
              (Fin.natAdd ((n ∘ sw) 0) (Fin.cast (Fin.sum_univ_succ (n ∘ sw ∘ Fin.succ)).symm
                (Fin.natAdd ((n ∘ sw ∘ Fin.succ) 0) c'))) :=
          Fin.ext (by
            dsimp [Fin.cast, Fin.natAdd, c', sw]
            rw [Equiv.swap_apply_left, Equiv.swap_apply_right, add_assoc])
        rw [h1, finSigmaFinEquiv_succ_natAdd (n ∘ sw),
          finSigmaFinEquiv_succ_natAdd (n ∘ sw ∘ Fin.succ) c']
      have hcc := finSigmaFinEquiv_symm_congr hfn c
      have hR : sigmaOuterEquiv n sw (Fin.cast hsumL.symm (Fin.natAdd (n 1 + n 0) c)) =
          Fin.cast hsumR.symm (Fin.natAdd (n 0 + n 1) c) :=
        finSigmaFinEquiv.symm.injective (by
          rw [finSigmaFinEquiv_symm_sigmaOuter, hL, hcastR2]
          exact Sigma.ext ((swap01_succ_succ _).trans (congrArg (Fin.succ ∘ Fin.succ) hcc.1))
            hcc.2)
      rw [hR]; simp only [eAdd, finAddEquiv_natAdd, Equiv.refl_apply, Fin.val_cast, Fin.val_natAdd]
  refine (equivIso_heq_congr hsumL hsumR (Y₂ := Y₂) (fun _ ↦ by simp [Y₂])
    (sigmaOuterEquiv n sw) eAdd hval).trans ?_
  refine (equivIso_add_left_heq (finAddFlip (n 1) (n 0)) Y₂).trans ?_
  have h1 : strictTensorFin (n 1) ((Y₂ ∘ Fin.castAdd S) ∘ Fin.natAdd (n 0)) =
      strictTensorFin (n 1) (Z 1) :=
    strictTensorFin_congr rfl fun b ↦ evalSigma_eq Z (hcastR1 b)
  have h0 : strictTensorFin (n 0) ((Y₂ ∘ Fin.castAdd S) ∘ Fin.castAdd (n 1)) =
      strictTensorFin (n 0) (Z 0) :=
    strictTensorFin_congr rfl fun a ↦ evalSigma_eq Z (hcastR0 a)
  have htail : strictTensorFin S (Y₂ ∘ Fin.natAdd (n 0 + n 1)) =
      strictTensorFin l (fun r ↦ strictTensorFin (n r.succ.succ) (Z r.succ.succ)) :=
    (strictTensorFin_congr rfl fun c ↦ evalSigma_eq Z (hcastR2 c)).trans
      (strictTensorFin_evalSigma (fun r ↦ n r.succ.succ) (fun r ↦ Z r.succ.succ))
  have hdom : strictTensorFin (n 1 + n 0) ((Y₂ ∘ Fin.castAdd S) ∘ finAddFlip (n 1) (n 0)) =
      strictTensorFin (n 1) (Z 1) ⊗ strictTensorFin (n 0) (Z 0) :=
    (strictTensorFin_add (n 1) (n 0) _).trans (congrArg₂ (· ⊗ ·)
      (strictTensorFin_congr rfl fun b ↦ by
        simp only [Function.comp_apply, finAddFlip_castAdd]; exact evalSigma_eq Z (hcastR1 b))
      (strictTensorFin_congr rfl fun a ↦ by
        simp only [Function.comp_apply, finAddFlip_natAdd]; exact evalSigma_eq Z (hcastR0 a)))
  have hcod : strictTensorFin (n 0 + n 1) (Y₂ ∘ Fin.castAdd S) =
      strictTensorFin (n 0) (Z 0) ⊗ strictTensorFin (n 1) (Z 1) :=
    (strictTensorFin_add (n 0) (n 1) _).trans (congrArg₂ (· ⊗ ·) h0 h1)
  exact heq_whiskerRight_of_heq hdom hcod htail
    ((equivIso_finAddFlip_heq (Y₂ ∘ Fin.castAdd S)).trans (braiding_heq_congr h1 h0))

omit [StrictMonoidalCategory C] in
private lemma extractIso_hom_heq_congr {l : ℕ} {X₁ X₂ : Fin (l + 1) → C} (h : X₁ = X₂)
    (p : Fin (l + 1)) : (extractIso X₁ p).hom ≍ (extractIso X₂ p).hom := by
  subst h; exact HEq.rfl

private lemma equivIso_extractPerm_zero_heq {l : ℕ} (n : Fin (l + 1) → ℕ)
    (Z : (j : Fin (l + 1)) → Fin (n j) → C) :
    (equivIso (evalSigma Z) (sigmaOuterEquiv n (extractPerm 0))).hom ≍
      (extractIso (fun i ↦ strictTensorFin (n (extractPerm 0 i))
        (Z (extractPerm 0 i))) 0).hom := by
  have htriv : ∀ q : Fin (∑ i : Fin (l + 1), n (extractPerm 0 i)),
      (sigmaOuterEquiv n (extractPerm 0) q : ℕ) = q.1 := fun q ↦ by
    have h0 : extractPerm (0 : Fin (l + 1)) = Equiv.refl _ := extractPerm_zero
    revert q; rw [h0]; intro q
    exact congrArg Fin.val (finSigmaFinEquiv.symm.injective (by
      rw [finSigmaFinEquiv_symm_sigmaOuter]; rfl))
  refine (equivIso_heq_congr (by rw [extractPerm_zero]; rfl) rfl (Y₂ := evalSigma Z)
    (fun _ ↦ rfl) (sigmaOuterEquiv n (extractPerm 0)) (finCongr rfl) htriv).trans ?_
  refine (equivIso_finCongr_heq rfl _).trans ?_
  exact (heq_id_of_eq (strictTensorFin_evalSigma n Z)).trans
    ((heq_id_of_eq (strictTensorFin_congr rfl fun i ↦ by
      rw [extractPerm_zero]; rfl)).trans (extractIso_zero_heq _).symm)

private lemma equivIso_extractPerm_heq {l : ℕ} (n : Fin (l + 1) → ℕ) (p : Fin (l + 1))
    (Z : (j : Fin (l + 1)) → Fin (n j) → C) :
    (equivIso (evalSigma Z) (sigmaOuterEquiv n (extractPerm p))).hom ≍
      (extractIso (fun i ↦ strictTensorFin (n (extractPerm p i)) (Z (extractPerm p i))) p).hom := by
  induction l with
  | zero =>
    obtain rfl : p = 0 := Fin.ext (by omega)
    exact equivIso_extractPerm_zero_heq n Z
  | succ l ih =>
    refine Fin.cases (equivIso_extractPerm_zero_heq n Z) (fun q ↦ ?_) p
    let sw := Equiv.swap (0 : Fin (l + 2)) 1
    let τ := liftSuccEquiv (extractPerm q)
    let F : Fin (l + 2) → C := fun j ↦ strictTensorFin (n j) (Z j)
    let X : Fin (l + 2) → C := F ∘ extractPerm q.succ
    have hfact_e : extractPerm q.succ = τ.trans sw := extractPerm_succ q
    have hsum_eq : (∑ i : Fin (l + 2), n (extractPerm q.succ i)) = ∑ i, n (sw (τ i)) := by
      rw [hfact_e]; rfl
    have hX0 : F 1 = X 0 :=
      congrArg F (by
        simp [hfact_e, τ, liftSuccEquiv, sw] : (1 : Fin (l + 2)) = extractPerm q.succ 0)
    have hXq : F 0 = X q.succ :=
      congrArg F (by simp [extractPerm] : (0 : Fin (l + 2)) = extractPerm q.succ q.succ)
    have hXr : strictTensorFin l (fun r ↦ F r.succ.succ) =
        strictTensorFin l ((X ∘ Fin.succ) ∘ q.succAbove) :=
      congrArg (strictTensorFin l) (funext fun r ↦ (congrArg F (by
        have hqr : extractPerm q (q.succAbove r) = r.succ := (extractPerm q).right_inv r.succ
        simp only [hfact_e, Equiv.trans_apply, τ, liftSuccEquiv, Equiv.coe_fn_mk,
          Fin.cases_succ, hqr, sw, swap01_succ_succ])).symm)
    have hXr_sw : strictTensorFin l (fun r ↦ F (sw r.succ.succ)) =
        strictTensorFin l ((X ∘ Fin.succ) ∘ q.succAbove) :=
      (congrArg (strictTensorFin l) (funext fun r ↦ congrArg F (swap01_succ_succ r))).trans hXr
    have h1 : (equivIso (evalSigma Z ∘ sigmaOuterEquiv n sw)
          (sigmaOuterEquiv (n ∘ sw) τ)).hom ≍
        X 0 ◁ (extractIso (X ∘ Fin.succ) q).hom := by
      refine (equivIso_heq_congr rfl rfl (Y₂ := evalSigma (fun j ↦ Z (sw j)))
        (fun r ↦ evalSigma_sigmaOuter n sw Z r) _ _ fun _ ↦ rfl).trans ?_
      refine (equivIso_sigma_outer_liftSucc_heq (n ∘ sw) (extractPerm q)
        (fun j ↦ Z (sw j))).trans ?_
      have hXsucc : (fun i : Fin (l + 1) ↦ F (sw (extractPerm q i).succ)) = X ∘ Fin.succ :=
        funext fun i ↦ congrArg F (by
          simp only [hfact_e, Equiv.trans_apply, τ, liftSuccEquiv, Equiv.coe_fn_mk, Fin.cases_succ])
      have hdom_t : strictTensorFin (∑ i, (n ∘ sw ∘ Fin.succ) (extractPerm q i))
          (evalSigma (fun j : Fin (l + 1) ↦ Z (sw j.succ)) ∘
            sigmaOuterEquiv (n ∘ sw ∘ Fin.succ) (extractPerm q)) =
          strictTensorFin (l + 1) (X ∘ Fin.succ) :=
        (strictTensorFin_congr rfl fun r ↦ evalSigma_sigmaOuter _ _ _ r).trans
          ((strictTensorFin_evalSigma (fun i ↦ n (sw (extractPerm q i).succ))
            (fun i ↦ Z (sw (extractPerm q i).succ))).trans
            (congrArg (strictTensorFin (l + 1)) hXsucc))
      have hcod_t : strictTensorFin (∑ j, (n ∘ sw ∘ Fin.succ) j)
          (evalSigma (fun j : Fin (l + 1) ↦ Z (sw j.succ))) =
          X q.succ ⊗ strictTensorFin l ((X ∘ Fin.succ) ∘ q.succAbove) :=
        (strictTensorFin_evalSigma (n ∘ sw ∘ Fin.succ) (fun j ↦ Z (sw j.succ))).trans
          ((strictTensorFin_succ _).trans (congrArg₂ (· ⊗ ·)
            ((congrArg F (Equiv.swap_apply_right (0 : Fin (l + 2)) 1)).trans hXq) hXr_sw))
      have hIH := (ih (n ∘ sw ∘ Fin.succ) q (fun j ↦ Z (sw j.succ))).trans
        (extractIso_hom_heq_congr hXsucc q)
      exact heq_whiskerLeft_of_heq
        ((congrArg F (Equiv.swap_apply_left (0 : Fin (l + 2)) 1)).trans hX0) hdom_t hcod_t hIH
    have h2 : (equivIso (evalSigma Z) (sigmaOuterEquiv n sw)).hom ≍
        (β_ (X 0) (X q.succ)).hom ▷ strictTensorFin l ((X ∘ Fin.succ) ∘ q.succAbove) :=
      (equivIso_sigma_outer_swap01_heq n Z).trans
        (heq_whiskerRight_of_heq (congrArg₂ (· ⊗ ·) hX0 hXq) (congrArg₂ (· ⊗ ·) hXq hX0)
          hXr (braiding_heq_congr hX0 hXq))
    have hdom : strictTensorFin (∑ i, n (sw (τ i)))
        ((evalSigma Z ∘ sigmaOuterEquiv n sw) ∘ sigmaOuterEquiv (n ∘ sw) τ) =
        X 0 ⊗ strictTensorFin (l + 1) (X ∘ Fin.succ) :=
      (strictTensorFin_congr rfl fun r ↦
        (evalSigma_sigmaOuter n sw Z _).trans (evalSigma_sigmaOuter (n ∘ sw) τ _ r)).trans
        ((strictTensorFin_evalSigma (fun i ↦ n (sw (τ i))) (fun i ↦ Z (sw (τ i)))).trans
          ((congrArg (strictTensorFin (l + 2)) (funext fun i ↦ (congrArg F (by
            simp only [hfact_e, Equiv.trans_apply])).symm)).trans (strictTensorFin_succ X)))
    have hmid : strictTensorFin (∑ i, n (sw i)) (evalSigma Z ∘ sigmaOuterEquiv n sw) =
        X 0 ⊗ (X q.succ ⊗ strictTensorFin l ((X ∘ Fin.succ) ∘ q.succAbove)) :=
      (strictTensorFin_congr rfl fun r ↦ evalSigma_sigmaOuter n sw Z r).trans
        ((strictTensorFin_evalSigma (n ∘ sw) (fun i ↦ Z (sw i))).trans
          ((strictTensorFin_succ _).trans (congrArg₂ (· ⊗ ·)
            ((congrArg F (Equiv.swap_apply_left (0 : Fin (l + 2)) 1)).trans hX0)
            ((strictTensorFin_succ _).trans (congrArg₂ (· ⊗ ·)
              ((congrArg F (Equiv.swap_apply_right (0 : Fin (l + 2)) 1)).trans hXq) hXr_sw)))))
    have hcod : strictTensorFin (∑ j, n j) (evalSigma Z) =
        (X q.succ ⊗ X 0) ⊗ strictTensorFin l ((X ∘ Fin.succ) ∘ q.succAbove) :=
      (strictTensorFin_evalSigma n Z).trans
        ((strictTensorFin_succ _).trans ((congrArg₂ (· ⊗ ·) hXq
          ((strictTensorFin_succ _).trans (congrArg₂ (· ⊗ ·) hX0 hXr))).trans
          (StrictMonoidalCategory.tensor_assoc _ _ _).symm))
    refine (equivIso_heq_congr hsum_eq rfl (Y₂ := evalSigma Z) (fun _ ↦ rfl)
      (sigmaOuterEquiv n (extractPerm q.succ))
      ((sigmaOuterEquiv (n ∘ sw) τ).trans (sigmaOuterEquiv n sw))
      (sigmaOuterEquiv_eq_trans_val n hfact_e hsum_eq)).trans ?_
    rw [← equivIso_trans]
    exact (heq_comp_mid (StrictMonoidalCategory.tensor_assoc (X 0) (X q.succ) _).symm
      hdom.symm hmid.symm hcod.symm h1.symm h2.symm).symm.trans
      (extractIso_succ_strict_heq X q).symm

/-- Outer-block permutation decomposition of `equivIso` along `sigmaOuterEquiv`. -/
theorem equivIso_sigma_outer_heq {k l : ℕ} (m : Fin l → ℕ) (e : Fin k ≃ Fin l)
    (Z : (j : Fin l) → Fin (m j) → C) :
    (equivIso (evalSigma Z) (sigmaOuterEquiv m e)).hom ≍
      (equivIso (fun j ↦ strictTensorFin (m j) (Z j)) e).hom := by
  have hkl : k = l := by simpa using Fintype.card_congr e
  subst hkl
  induction k with
  | zero =>
    refine (equivIso_heq_congr (by simp : (∑ i : Fin 0, m (e i)) = 0)
      (by simp : (∑ j : Fin 0, m j) = 0) (Y₂ := Fin.elim0) (fun p ↦ Fin.elim0 p)
      (sigmaOuterEquiv m e) (finCongr rfl) fun i ↦ Fin.elim0 (Fin.cast (by simp) i)).trans ?_
    refine (equivIso_finCongr_heq rfl Fin.elim0).trans ?_
    exact ((equivIso_heq_congr rfl rfl (Y₂ := fun j ↦ strictTensorFin (m j) (Z j))
      (fun _ ↦ rfl) e (finCongr rfl) fun i ↦ Fin.elim0 i).trans
      (equivIso_finCongr_heq rfl _)).symm
  | succ l ih =>
    let p : Fin (l + 1) := e.symm 0
    let eTail : Equiv.Perm (Fin (l + 1)) := liftSuccEquiv (removeAtPerm e 0)
    have hfactE : e = (extractPerm p).trans eTail := by
      ext i
      by_cases hi : i = p
      · subst hi; simp [p, extractPerm, eTail, liftSuccEquiv]
      · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hi
        subst hr
        have h1 : extractPerm p (p.succAbove r) = r.succ := (extractPerm p).right_inv r.succ
        simp only [Equiv.trans_apply, h1, eTail, liftSuccEquiv, Equiv.coe_fn_mk, Fin.cases_succ]
        exact congrArg Fin.val (by
          simpa [p, Fin.succAbove_zero] using (succAbove_removeAtPerm e 0 r).symm)
    have hsum_eq : (∑ i : Fin (l + 1), m (e i)) = ∑ i, m (eTail (extractPerm p i)) := by
      rw [hfactE]; rfl
    let X : Fin (l + 1) → C := fun j ↦ strictTensorFin (m j) (Z j)
    have hep : e p = 0 := e.apply_symm_apply 0
    have hrem_X : ∀ r : Fin l, ((X ∘ e) ∘ p.succAbove) r = ((X ∘ Fin.succ) ∘ removeAtPerm e 0) r :=
      fun r ↦ congrArg X (by
        simpa [p, Fin.succAbove_zero] using (succAbove_removeAtPerm e 0 r).symm)
    have h1 : (equivIso (evalSigma Z ∘ sigmaOuterEquiv m eTail)
          (sigmaOuterEquiv (m ∘ eTail) (extractPerm p))).hom ≍
        (extractIso (X ∘ e) p).hom := by
      refine (equivIso_heq_congr rfl rfl (Y₂ := evalSigma (fun j ↦ Z (eTail j)))
        (fun q ↦ evalSigma_sigmaOuter m eTail Z q) _ _ fun _ ↦ rfl).trans ?_
      refine (equivIso_extractPerm_heq (m ∘ eTail) p (fun j ↦ Z (eTail j))).trans ?_
      exact extractIso_hom_heq_congr (funext fun i ↦ congrArg X (by
        simp only [hfactE, Equiv.trans_apply])) p
    have h2 : (equivIso (evalSigma Z) (sigmaOuterEquiv m eTail)).hom ≍
        X (e p) ◁ (eqToHom (strictTensorFin_congr rfl hrem_X) ≫
          (permIso (X ∘ Fin.succ) (removeAtPerm e 0)).hom) := by
      refine (equivIso_sigma_outer_liftSucc_heq m (removeAtPerm e 0) Z).trans ?_
      have hIH := (ih (m ∘ Fin.succ) (removeAtPerm e 0) (fun j ↦ Z j.succ)).trans
        (equivIso_perm_heq (X ∘ Fin.succ) (removeAtPerm e 0))
      have hdom2 : strictTensorFin (∑ i, (m ∘ Fin.succ) (removeAtPerm e 0 i))
          (evalSigma (fun j : Fin l ↦ Z j.succ) ∘
            sigmaOuterEquiv (m ∘ Fin.succ) (removeAtPerm e 0)) =
          strictTensorFin l ((X ∘ e) ∘ p.succAbove) :=
        (strictTensorFin_congr rfl fun r ↦ evalSigma_sigmaOuter _ _ _ r).trans
          ((strictTensorFin_evalSigma (fun i ↦ m (removeAtPerm e 0 i).succ)
            (fun i ↦ Z (removeAtPerm e 0 i).succ)).trans
            (strictTensorFin_congr rfl fun r ↦ (hrem_X r).symm))
      have hcod2 : strictTensorFin (∑ j, (m ∘ Fin.succ) j)
          (evalSigma (fun j : Fin l ↦ Z j.succ)) = strictTensorFin l (X ∘ Fin.succ) :=
        strictTensorFin_evalSigma (m ∘ Fin.succ) (fun j ↦ Z j.succ)
      exact heq_whiskerLeft_of_heq (congrArg X hep.symm) hdom2 hcod2
        (hIH.trans (heq_of_eqToHom_comp _ _).symm)
    have hdom : strictTensorFin (∑ i, m (eTail (extractPerm p i)))
        ((evalSigma Z ∘ sigmaOuterEquiv m eTail) ∘ sigmaOuterEquiv (m ∘ eTail) (extractPerm p)) =
        strictTensorFin (l + 1) (X ∘ e) :=
      (strictTensorFin_congr rfl fun r ↦
        (evalSigma_sigmaOuter m eTail Z _).trans (evalSigma_sigmaOuter (m ∘ eTail) _ _ r)).trans
        ((strictTensorFin_evalSigma (fun i ↦ m (eTail (extractPerm p i)))
          (fun i ↦ Z (eTail (extractPerm p i)))).trans
          (congrArg (strictTensorFin (l + 1)) (funext fun i ↦ (congrArg X (by
            simp only [hfactE, Equiv.trans_apply])).symm)))
    have hmid : strictTensorFin (∑ i, m (eTail i)) (evalSigma Z ∘ sigmaOuterEquiv m eTail) =
        (X ∘ e) p ⊗ strictTensorFin l ((X ∘ e) ∘ p.succAbove) :=
      (strictTensorFin_congr rfl fun r ↦ evalSigma_sigmaOuter m eTail Z r).trans
        ((strictTensorFin_evalSigma (m ∘ eTail) (fun i ↦ Z (eTail i))).trans
          ((strictTensorFin_succ _).trans (congrArg₂ (· ⊗ ·)
            (congrArg X (by simp [eTail, liftSuccEquiv, p]))
            (strictTensorFin_congr rfl fun r ↦ (hrem_X r).symm))))
    have hcod : strictTensorFin (∑ j, m j) (evalSigma Z) =
        X (e p) ⊗ strictTensorFin l (X ∘ Fin.succ) :=
      (strictTensorFin_evalSigma m Z).trans ((strictTensorFin_succ X).trans (by simp [hep]))
    refine (equivIso_heq_congr hsum_eq rfl (Y₂ := evalSigma Z) (fun _ ↦ rfl)
      (sigmaOuterEquiv m e)
      ((sigmaOuterEquiv (m ∘ eTail) (extractPerm p)).trans (sigmaOuterEquiv m eTail))
      (sigmaOuterEquiv_eq_trans_val m hfactE hsum_eq)).trans ?_
    rw [← equivIso_trans]
    exact (heq_comp_of_heq hdom hmid hcod h1 h2).trans
      ((permIso_succ_heq X e).symm.trans (equivIso_perm_heq X e).symm)

end BlockCoherence

end Papers.arxiv_2504_19389
