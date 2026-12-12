/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2510_22886.Stars

/-! # The product with a two-leaf star does not preserve coequalizers -/

public section

namespace Papers.arxiv_2510_22886

open CategoryTheory Limits

private noncomputable abbrev leafMap {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A → B) (hf : Function.Surjective f) : star A ⟶ star B :=
  starHomEquiv.symm ⟨f, hf⟩

private noncomputable abbrev flipLeaf := leafMap Bool.not (fun b => ⟨!b, Bool.not_not b⟩)
private noncomputable abbrev forgetLeaf := leafMap (fun _ : Bool => ()) (fun _ => ⟨true, rfl⟩)

private theorem flip_forget : 𝟙 _ ≫ forgetLeaf = flipLeaf ≫ forgetLeaf := by
  apply GameHom.ext
  funext x
  cases x <;> rfl

private noncomputable def starCoequalizer : IsColimit (Cofork.ofπ forgetLeaf flip_forget) := by
  apply isColimitOfIsColimitCoforkMap positions
  refine Cofork.IsColimit.mk _ (fun s => ↾(fun x => s.π (x.map (fun _ => false)))) ?_ ?_
  · intro s
    apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true => exact (types_congr_hom s.condition (some true)).symm
  · intro s m h
    apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | none => exact types_congr_hom h none
    | some v => exact types_congr_hom h (some false)

/-- The image of a covering relation under a surjection of right coordinates. -/
def rightImage {A B C : Type} [DecidableEq A] [DecidableEq C]
    (f : B → C) (hf : Function.Surjective f) (r : CoverRelation A B) : CoverRelation A C :=
  ⟨r.val.image (Prod.map id f), fun a => by
    obtain ⟨b, hb⟩ := r.property.left a
    exact ⟨_, Finset.mem_image_of_mem _ hb⟩, fun c => by
    obtain ⟨b, rfl⟩ := hf c
    obtain ⟨a, ha⟩ := r.property.right b
    exact ⟨_, Finset.mem_image_of_mem _ ha⟩⟩

private noncomputable def rightMap {A B C : Type}
    [DecidableEq A] [DecidableEq C] (f : B → C) (hf : Function.Surjective f) :
    starProduct A B ⟶ starProduct A C := by
  classical
  let _ : DecidableEq (starProduct A C).Position := fun a b => Classical.propDecidable (a = b)
  refine ofImage (Sum.map (rightImage f hf) (Prod.map id f)) ?_
  intro x
  cases x with
  | inl r =>
    -- At a root the options are the pairs in the relation, embedded as leaves.
    change Finset.image _ (Finset.map _ _) = Finset.map _ (Finset.image _ _)
    simp only [Finset.map_eq_image, Finset.image_image]
    rfl
  | inr _ => exact Finset.image_empty _

private noncomputable def starIso (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    starProduct A B ≅ prod (star A) (star B) where
  hom := prod.lift starFst starSnd
  inv := starLift prod.fst prod.snd
  hom_inv_id := star_joint (by simp [Category.assoc, starLift_fst])
    (by simp [Category.assoc, starLift_snd])
  inv_hom_id := prod.hom_ext (by simp [starLift_fst]) (by simp [starLift_snd])

private theorem right_natural {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C] [DecidableEq A] [DecidableEq C]
    (f : B → C) (hf : Function.Surjective f) :
    rightMap (A := A) f hf ≫ (starIso A C).hom =
      (starIso A B).hom ≫ (prod.functor.obj (star A)).map (leafMap f hf) := by
  apply prod.hom_ext
  -- The first projection of the comparison uses the product lift and the product map.
  · change (_ ≫ prod.lift _ _) ≫ prod.fst = (_ ≫ prod.map _ _) ≫ prod.fst
    simp only [Category.assoc, prod.lift_fst, prod.map_fst, Category.comp_id, starIso]
    apply GameHom.ext
    funext x
    cases x <;> rfl
  -- Use the same description for the second projection.
  · change (_ ≫ prod.lift _ _) ≫ prod.snd = (_ ≫ prod.map _ _) ≫ prod.snd
    simp only [Category.assoc, prod.lift_snd, prod.map_snd, starIso, prod.lift_snd_assoc]
    apply GameHom.ext
    funext x
    cases x <;> rfl

private def fullRoot : CoverRelation Bool Bool :=
  ⟨Finset.univ, by decide⟩

private def diagonalRoot : CoverRelation Bool Bool :=
  ⟨{(false, false), (true, true)}, by decide⟩

private def markRoot : (starProduct Bool Bool).Position → Bool
  | .inl r => decide (r.val = Finset.univ)
  | .inr _ => false

private theorem mark_flip (x : (starProduct Bool Bool).Position) :
    markRoot ((rightMap Bool.not (fun b => ⟨!b, Bool.not_not b⟩)).fn x) = markRoot x := by
  cases x with
  | inr _ => rfl
  | inl r =>
    -- On a root the flip takes the image of the relation under the right swap.
    change decide ((r.val.image (Prod.map id Bool.not)) = Finset.univ) = _
    have aux : ∀ s : Finset (Bool × Bool),
        decide (s.image (Prod.map id Bool.not) = Finset.univ) = decide (s = Finset.univ) := by
      decide
    exact aux r.val

/-- Codes for roots and leaves of the product of two two-leaf stars. -/
abbrev RawStar := Finset (Bool × Bool) ⊕ (Bool × Bool)

/-- All valid root and leaf codes. -/
def rawStates : Finset RawStar :=
  (Finset.univ.filter (fun r : Finset (Bool × Bool) =>
    (∀ a, ∃ b, (a,b) ∈ r) ∧ ∀ b, ∃ a, (a,b) ∈ r)).disjSum Finset.univ

/-- Record a root by its four incidence bits, and a leaf by its two coordinates. -/
def starBits : RawStar → (Bool × Bool × Bool × Bool) ⊕ (Bool × Bool)
  | .inl r => .inl (decide ((false,false) ∈ r), decide ((false,true) ∈ r),
      decide ((true,false) ∈ r), decide ((true,true) ∈ r))
  | .inr p => .inr p

theorem starBits_injective : Function.Injective starBits := by
  intro x y h
  cases x with
  | inr p => cases y <;> simp_all [starBits]
  | inl r =>
    cases y with
    | inr p => contradiction
    | inl s =>
      apply congrArg Sum.inl
      ext ⟨a,b⟩
      cases a <;> cases b <;> simp_all [starBits]

/-- Flip the second coordinate in a position code. -/
def rawFlip : RawStar → RawStar :=
  Sum.map (Finset.image (Prod.map id Bool.not)) (Prod.map id Bool.not)

theorem rawFlip_involutive : Function.Involutive rawFlip := by
  intro x
  cases x with
  | inr p => obtain ⟨a,b⟩ := p; cases b <;> rfl
  | inl r =>
    apply congrArg Sum.inl
    rw [Finset.image_image]
    convert Finset.image_id (s := r) using 1
    apply Finset.image_congr
    rintro ⟨a,b⟩ _
    cases b <;> rfl

/-- Encode the unordered pair of positions in the orbit by its smaller code. -/
def rawOrbit (x : RawStar) : ℕ :=
  min (Encodable.encode (starBits x)) (Encodable.encode (starBits (rawFlip x)))

theorem rawOrbit_eq (x y : RawStar) : rawOrbit x = rawOrbit y ↔ x = y ∨ rawFlip x = y := by
  let c := Encodable.encode ∘ starBits
  have inj : Function.Injective c := Encodable.encode_injective.comp starBits_injective
  unfold rawOrbit
  constructor
  · intro h
    simp only [min_def] at h
    split_ifs at h
    · exact Or.inl (inj h)
    · exact Or.inr (by rw [inj h, rawFlip_involutive])
    · exact Or.inr (inj h)
    · exact Or.inl (rawFlip_involutive.injective (inj h))
  · rintro (rfl | rfl)
    · rfl
    · rw [rawFlip_involutive, min_comm]

/-- Forget the covering proof of a root relation. -/
def rawState : (starProduct Bool Bool).Position → RawStar := Sum.map Subtype.val id

/-- The six distinct orbits of the transposition on the product in Remark B.27. -/
theorem star_flip_orbits :
    (Finset.univ.image (rawOrbit ∘ rawState)).card = 6 := by
  have allStates : Finset.univ.image rawState = rawStates := by
    ext x
    cases x with
    | inl r =>
      constructor
      · intro h
        obtain ⟨y, _, e⟩ := Finset.mem_image.mp h
        cases y with
        | inl s =>
          obtain rfl := Sum.inl.inj e
          simpa [rawStates] using s.property
        | inr _ => contradiction
      · intro h
        have valid : (∀ a, ∃ b, (a,b) ∈ r) ∧ ∀ b, ∃ a, (a,b) ∈ r := by simpa [rawStates] using h
        exact Finset.mem_image.mpr ⟨.inl ⟨r, valid⟩, Finset.mem_univ _, rfl⟩
    | inr p =>
      exact iff_of_true (Finset.mem_image.mpr ⟨.inr p, Finset.mem_univ _, rfl⟩)
        (by simp [rawStates])
  rw [← Finset.image_image, allStates]
  exact (by decide +kernel : (Finset.image rawOrbit rawStates).card = 6)

/-- Remark B.27. Cartesian product with the two-leaf star fails to preserve a coequalizer. -/
theorem star_product_not_left_adjoint : ¬ (prod.functor.obj (star Bool)).IsLeftAdjoint := by
  intro h
  let P := prod.functor.obj (star Bool)
  let F := P ⋙ positions
  let c := isColimitCoforkMapOfIsColimit F flip_forget starCoequalizer
  let i := starIso Bool Bool
  let j := starIso Bool Unit
  let d : F.obj (star Bool) ⟶ Bool := ↾(markRoot ∘ i.inv.fn)
  have flip (x : (starProduct Bool Bool).Position) :
      (P.map flipLeaf).fn (i.hom.fn x) =
        i.hom.fn ((rightMap Bool.not (fun b => ⟨!b, Bool.not_not b⟩)).fn x) :=
    congrArg (fun k : starProduct Bool Bool ⟶ _ => k.fn x) (right_natural _ _).symm
  have unmap (x : (starProduct Bool Bool).Position) : i.inv.fn (i.hom.fn x) = x :=
    congrArg (fun k : starProduct Bool Bool ⟶ _ => k.fn x) i.hom_inv_id
  have e : F.map (𝟙 _) ≫ d = F.map flipLeaf ≫ d := by
    rw [F.map_id, Category.id_comp]
    apply ConcreteCategory.hom_ext
    intro t
    let x := i.inv.fn t
    have ht : i.hom.fn x = t :=
      congrArg (fun k : prod (star Bool) (star Bool) ⟶ _ => k.fn t) i.inv_hom_id
    -- The cofork map reads the root marker through the inverse product isomorphism.
    change markRoot x = markRoot (i.inv.fn ((P.map flipLeaf).fn t))
    rw [← ht, flip, unmap, mark_flip]
  obtain ⟨k, hk⟩ := Cofork.IsColimit.desc' c d e
  have val (r : CoverRelation Bool Bool) :
      k ((P.map forgetLeaf).fn (i.hom.fn (.inl r))) = markRoot (.inl r) := by
    have eq := types_congr_hom hk (i.hom.fn (.inl r))
    exact eq.trans (congrArg markRoot (unmap _))
  have q (r : CoverRelation Bool Bool) :
      (P.map forgetLeaf).fn (i.hom.fn (.inl r)) =
        j.hom.fn (.inl (rightImage (fun _ : Bool => ()) (fun _ => ⟨true, rfl⟩) r)) :=
    congrArg (fun k : starProduct Bool Bool ⟶ _ => k.fn (.inl r)) (right_natural _ _).symm
  have same : rightImage (fun _ : Bool => ()) (fun _ => ⟨true, rfl⟩) fullRoot =
      rightImage (fun _ : Bool => ()) (fun _ => ⟨true, rfl⟩) diagonalRoot := by decide
  have eq := (val fullRoot).symm.trans
    ((congrArg k ((q fullRoot).trans ((congrArg (fun r => j.hom.fn (.inl r)) same).trans
      (q diagonalRoot).symm))).trans (val diagonalRoot))
  exact (by decide : markRoot (.inl fullRoot) ≠ markRoot (.inl diagonalRoot)) eq

end Papers.arxiv_2510_22886
