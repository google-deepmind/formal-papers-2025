module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Miladinović,
   "$G\mathrm{-CGWH}$ spaces and their (homotopy) colimits", arXiv:2508.19037,
   https://arxiv.org/abs/2508.19037. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
public import PaperLib.Topology.CompactOpen.CoreCompact

/-!
# Serre Fibrations and Pullback Weak Equivalences for Cellular Attachments

This module establishes the non-equivariant homotopy-theoretic building blocks for cellular
induction on mapping spaces:

- `Papers.arxiv_2508_19037.isQuotientMap_pushout_sumElim`: every pushout square in `TopCat.{u}`
  is coinduced by the canonical coproduct map `X₁ ⊕ X₂ → P`.
- `Papers.arxiv_2508_19037.serreFibrations_closedBall_sphere_precomp`: restriction along
  `S^k ↪ D^{k+1}` is a Serre fibration `C(ULift.{u} D^{k+1}, Y) ⟶ C(ULift.{u} S^k, Y)`.
- `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_fiberMap_of_commSq`: a map of Serre
  fibrations that is a weak homotopy equivalence on total spaces and bases is a weak homotopy
  equivalence on every fiber.
- `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_pullback_map`: weak homotopy equivalences
  are preserved under homotopy-cartesian pullbacks along Serre fibrations.
- `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_closedBall_precomp`,
  `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_sphere_precomp`: mapping out of disks and
  spheres preserves weak homotopy equivalences.
-/

public section

universe u v

open CategoryTheory Limits TopologicalSpace Topology unitInterval
open scoped Topology Topology.Homotopy ContinuousMap

namespace Papers.arxiv_2508_19037

/-! ### 1. Standard Disks, Spheres, and Pushout Quotients -/

section DisksAndPushouts

/-- Closed Euclidean `(k + 1)`-ball `D^{k+1}` in `ℝ^{k+1}`. -/
abbrev StdClosedBall (k : ℕ) : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- Unit Euclidean `k`-sphere `S^k` in `ℝ^{k+1}`. -/
abbrev StdSphere (k : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- Canonical boundary inclusion `S^k ↪ D^{k+1}`. -/
@[expose] def stdSphereToBall (k : ℕ) : C(StdSphere k, StdClosedBall k) where
  toFun x := ⟨x.1, Metric.sphere_subset_closedBall x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Evaluation formula for `stdSphereToBall`. -/
@[simp, grind =]
theorem stdSphereToBall_apply (k : ℕ) (x : StdSphere k) :
    stdSphereToBall k x = ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ := rfl

/-- Universe-lifted boundary inclusion `ULift.{u} S^k ↪ ULift.{u} D^{k+1}`. -/
@[expose]
def uliftSphereToBall (k : ℕ) : C(ULift.{u} (StdSphere k), ULift.{u} (StdClosedBall k)) where
  toFun x := ⟨stdSphereToBall k x.down⟩
  continuous_toFun :=
    continuous_uliftUp.comp ((stdSphereToBall k).continuous.comp continuous_uliftDown)

/-- Evaluation formula for `uliftSphereToBall`. -/
@[simp, grind =]
theorem uliftSphereToBall_apply (k : ℕ) (x : ULift.{u} (StdSphere k)) :
    uliftSphereToBall k x = ⟨stdSphereToBall k x.down⟩ := rfl

/-- Post-composition map `C(K, Y₁) → C(K, Y₂)` induced by `f : C(Y₁, Y₂)`. -/
@[expose] def postcompMap (K : Type*) [TopologicalSpace K] {Y₁ Y₂ : Type*} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] (f : C(Y₁, Y₂)) : C(C(K, Y₁), C(K, Y₂)) where
  toFun g := f.comp g
  continuous_toFun := ContinuousMap.continuous_postcomp f

/-- Pre-composition map `C(L, Y) → C(K, Y)` induced by `i : C(K, L)`. -/
@[expose] def precompMap {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
    (Y : Type*) [TopologicalSpace Y] (i : C(K, L)) : C(C(L, Y), C(K, Y)) where
  toFun g := g.comp i
  continuous_toFun := ContinuousMap.continuous_precomp i

/-- For any pushout `hpo : IsPushout f g inl inr` in `TopCat.{u}`, `Sum.elim inl inr : X₁ ⊕ X₂ → P`
is a quotient map. -/
lemma isQuotientMap_pushout_sumElim {X₀ X₁ X₂ P : TopCat.{u}}
    {f : X₀ ⟶ X₁} {g : X₀ ⟶ X₂} {inl : X₁ ⟶ P} {inr : X₂ ⟶ P}
    (hpo : IsPushout f g inl inr) :
    Topology.IsQuotientMap (Sum.elim inl inr : X₁ ⊕ X₂ → P) := by
  let p : X₁ ⊕ X₂ → P := Sum.elim inl inr
  have hp_cont : Continuous p := continuous_sum_dom.mpr ⟨inl.hom.continuous, inr.hom.continuous⟩
  let c : PushoutCocone f g := PushoutCocone.mk inl inr hpo.w
  have hcoind : P.str = ⨆ j, coinduced (c.ι.app j) ((span f g).obj j).str :=
    TopCat.coinduced_of_isColimit c hpo.isColimit
  have hp_eq : P.str = coinduced p inferInstance := by
    refine le_antisymm ?_ ?_
    · rw [hcoind, iSup_le_iff]
      intro s U hU
      rw [isOpen_coinduced] at hU ⊢
      rw [isOpen_sum_iff] at hU
      rcases s with (_ | _ | _)
      · exact f.hom.continuous.isOpen_preimage _ hU.1
      · exact hU.1
      · exact hU.2
    · rw [coinduced_le_iff_le_induced, ← continuous_iff_le_induced]
      exact hp_cont
  have hp_surj : Function.Surjective p := by
    intro x
    by_contra hnot
    have hopen : IsOpen ({x}ᶜ : Set P) := by
      rw [hp_eq, isOpen_coinduced]
      have hempty : p ⁻¹' ({x}ᶜ : Set P) = Set.univ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
          iff_true]
        intro hzx
        exact hnot ⟨z, hzx⟩
      rw [hempty]
      exact isOpen_univ
    classical
    let sierpinskiTop : TopologicalSpace (ULift.{u} Bool) :=
      TopologicalSpace.generateFrom {{ULift.up true}}
    let S := @TopCat.of (ULift.{u} Bool) sierpinskiTop
    let u1 : X₁ ⟶ S := TopCat.ofHom ⟨fun _ ↦ ULift.up true, continuous_const⟩
    let u2 : X₂ ⟶ S := TopCat.ofHom ⟨fun _ ↦ ULift.up true, continuous_const⟩
    have hu : f ≫ u1 = g ≫ u2 := by
      ext z
      rfl
    let d1 : P ⟶ S := hpo.isColimit.desc (PushoutCocone.mk u1 u2 hu)
    let d2 : P ⟶ S :=
      TopCat.ofHom ⟨fun y ↦ ULift.up (decide (y ≠ x)),
        continuous_generateFrom_iff.mpr fun s hs ↦ by
          rcases hs with rfl
          convert hopen using 1
          ext y
          simp⟩
    have hd1 : d1 = TopCat.ofHom ⟨fun _ ↦ ULift.up true, continuous_const⟩ := by
      symm
      refine hpo.isColimit.uniq (PushoutCocone.mk u1 u2 hu) _ fun s ↦ ?_
      rcases s with (_ | _ | _) <;> ext z <;> rfl
    have heq : d1 = d2 := by
      refine hpo.isColimit.hom_ext fun s ↦ ?_
      rcases s with (_ | _ | _)
      · ext z
        have h1 : (c.ι.app WalkingSpan.zero ≫ d1) z = ULift.up true :=
          ConcreteCategory.congr_hom hd1 (inl (f z))
        have h2 : (c.ι.app WalkingSpan.zero ≫ d2) z = ULift.up true := by
          change ULift.up (decide (inl (f z) ≠ x)) = ULift.up true
          simp only [ULift.up.injEq, decide_eq_true_eq]
          intro hzx
          exact hnot ⟨Sum.inl (f z), hzx⟩
        exact congrArg ULift.down (h1.trans h2.symm)
      · ext z
        have h1 : (c.ι.app WalkingSpan.left ≫ d1) z = ULift.up true :=
          ConcreteCategory.congr_hom hd1 (inl z)
        have h2 : (c.ι.app WalkingSpan.left ≫ d2) z = ULift.up true := by
          change ULift.up (decide (inl z ≠ x)) = ULift.up true
          simp only [ULift.up.injEq, decide_eq_true_eq]
          intro hzx
          exact hnot ⟨Sum.inl z, hzx⟩
        exact congrArg ULift.down (h1.trans h2.symm)
      · ext z
        have h1 : (c.ι.app WalkingSpan.right ≫ d1) z = ULift.up true :=
          ConcreteCategory.congr_hom hd1 (inr z)
        have h2 : (c.ι.app WalkingSpan.right ≫ d2) z = ULift.up true := by
          change ULift.up (decide (inr z ≠ x)) = ULift.up true
          simp only [ULift.up.injEq, decide_eq_true_eq]
          intro hzx
          exact hnot ⟨Sum.inr z, hzx⟩
        exact congrArg ULift.down (h1.trans h2.symm)
    have hx_eq := ConcreteCategory.congr_hom heq x
    rw [ConcreteCategory.congr_hom hd1 x] at hx_eq
    change ULift.up true = ULift.up (decide (x ≠ x)) at hx_eq
    simp at hx_eq
  exact { surjective := hp_surj, isCoinducing := ⟨hp_eq⟩ }

private def prodHomotopyGroupEquiv (ι : Type*) (Z₁ : Type*) (Z₂ : Type*)
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] (z₁ : Z₁) (z₂ : Z₂) :
    HomotopyGroup ι (Z₁ × Z₂) (z₁, z₂) ≃ HomotopyGroup ι Z₁ z₁ × HomotopyGroup ι Z₂ z₂ where
  toFun γ :=
    (HomotopyGroup.map ContinuousMap.fst rfl γ, HomotopyGroup.map ContinuousMap.snd rfl γ)
  invFun p :=
    Quotient.liftOn₂ p.1 p.2
      (fun γ₁ γ₂ ↦ (⟦⟨γ₁.1.prodMk γ₂.1, fun t ht ↦
        Prod.ext (γ₁.2 t ht) (γ₂.2 t ht)⟩⟧ : HomotopyGroup ι (Z₁ × Z₂) (z₁, z₂)))
      (fun _ _ _ _ ⟨H₁⟩ ⟨H₂⟩ ↦ Quotient.sound ⟨{
        toContinuousMap := ⟨fun q ↦ (H₁ q, H₂ q), H₁.1.continuous.prodMk H₂.1.continuous⟩
        map_zero_left := fun t ↦ Prod.ext (H₁.apply_zero t) (H₂.apply_zero t)
        map_one_left := fun t ↦ Prod.ext (H₁.apply_one t) (H₂.apply_one t)
        prop' := fun s t ht ↦ Prod.ext (H₁.prop' s t ht) (H₂.prop' s t ht) }⟩)
  left_inv γ := by
    induction γ using Quotient.inductionOn with | h γ =>
    apply Quotient.sound
    refine ⟨{
      toContinuousMap := ⟨fun q ↦
        ((GenLoop.map ContinuousMap.fst rfl γ) q.2,
         (GenLoop.map ContinuousMap.snd rfl γ) q.2),
        ((GenLoop.map ContinuousMap.fst rfl γ).1.prodMk
          (GenLoop.map ContinuousMap.snd rfl γ).1).continuous.comp continuous_snd⟩
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun t ↦ Prod.ext
        (GenLoop.map_apply ContinuousMap.fst rfl γ t)
        (GenLoop.map_apply ContinuousMap.snd rfl γ t)
      prop' := fun _ _ _ ↦ rfl }⟩
  right_inv p := by
    rcases p with ⟨q₁, q₂⟩
    induction q₁ using Quotient.inductionOn with | h γ₁ =>
    induction q₂ using Quotient.inductionOn with | h γ₂ =>
    let γ₁₂ : Ω^ ι (Z₁ × Z₂) (z₁, z₂) :=
      ⟨γ₁.1.prodMk γ₂.1, fun t ht ↦ Prod.ext (γ₁.2 t ht) (γ₂.2 t ht)⟩
    ext
    · apply Quotient.sound
      refine ⟨{
        toContinuousMap := ⟨fun q ↦ (GenLoop.map ContinuousMap.fst rfl γ₁₂) q.2,
          (GenLoop.map ContinuousMap.fst rfl γ₁₂).1.continuous.comp continuous_snd⟩
        map_zero_left := fun _ ↦ rfl
        map_one_left := fun t ↦ GenLoop.map_apply ContinuousMap.fst rfl γ₁₂ t
        prop' := fun _ _ _ ↦ rfl }⟩
    · apply Quotient.sound
      refine ⟨{
        toContinuousMap := ⟨fun q ↦ (GenLoop.map ContinuousMap.snd rfl γ₁₂) q.2,
          (GenLoop.map ContinuousMap.snd rfl γ₁₂).1.continuous.comp continuous_snd⟩
        map_zero_left := fun _ ↦ rfl
        map_one_left := fun t ↦ GenLoop.map_apply ContinuousMap.snd rfl γ₁₂ t
        prop' := fun _ _ _ ↦ rfl }⟩

/-- Binary product of weak homotopy equivalences is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_prodMap
    {X₁ Y₁ X₂ Y₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace Y₁]
    [TopologicalSpace X₂] [TopologicalSpace Y₂]
    {f₁ : C(X₁, Y₁)} {f₂ : C(X₂, Y₂)}
    (hf₁ : f₁.IsWeakHomotopyEquivalence) (hf₂ : f₂.IsWeakHomotopyEquivalence) :
    (f₁.prodMap f₂).IsWeakHomotopyEquivalence := by
  refine ContinuousMap.isWeakHomotopyEquivalence_iff_joined.2
    ⟨fun ⟨y₁, y₂⟩ ↦ ?_, fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h ↦ ?_, fun n ⟨x₁, x₂⟩ ↦ ?_⟩
  · obtain ⟨x₁, γ₁⟩ := hf₁.exists_joined y₁
    obtain ⟨x₂, γ₂⟩ := hf₂.exists_joined y₂
    obtain ⟨p₁⟩ := γ₁
    obtain ⟨p₂⟩ := γ₂
    exact ⟨(x₁, x₂), ⟨p₁.prod p₂⟩⟩
  · obtain ⟨p₁⟩ := hf₁.joined_iff.1 (h.map continuous_fst)
    obtain ⟨p₂⟩ := hf₂.joined_iff.1 (h.map continuous_snd)
    exact ⟨p₁.prod p₂⟩
  · let eX := prodHomotopyGroupEquiv (Fin (n + 1)) X₁ X₂ x₁ x₂
    let eY := prodHomotopyGroupEquiv (Fin (n + 1)) Y₁ Y₂ (f₁ x₁) (f₂ x₂)
    have hprod_eq : (f₁.prodMap f₂) (x₁, x₂) = (f₁ x₁, f₂ x₂) := rfl
    have hsq : eY ∘ HomotopyGroup.map (f₁.prodMap f₂) hprod_eq =
        Prod.map (HomotopyGroup.map f₁ rfl) (HomotopyGroup.map f₂ rfl) ∘ eX := by
      ext γ
      · change HomotopyGroup.map ContinuousMap.fst rfl
            (HomotopyGroup.map (f₁.prodMap f₂) hprod_eq γ) =
            HomotopyGroup.map f₁ rfl (HomotopyGroup.map ContinuousMap.fst rfl γ)
        rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
        exact HomotopyGroup.map_congr rfl rfl rfl γ
      · change HomotopyGroup.map ContinuousMap.snd rfl
            (HomotopyGroup.map (f₁.prodMap f₂) hprod_eq γ) =
            HomotopyGroup.map f₂ rfl (HomotopyGroup.map ContinuousMap.snd rfl γ)
        rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
        exact HomotopyGroup.map_congr rfl rfl rfl γ
    have hbij : Function.Bijective
        (eY ∘ HomotopyGroup.map (f₁.prodMap f₂) hprod_eq) := by
      rw [hsq]
      exact ((hf₁.bijective (n + 1) x₁).prodMap (hf₂.bijective (n + 1) x₂)).comp eX.bijective
    exact (Function.Bijective.of_comp_iff' eY.bijective _).1 hbij

private def piSplitHomeo {m : ℕ} (Z : Fin (m + 1) → Type*) [∀ i, TopologicalSpace (Z i)] :
    (Π i : Fin (m + 1), Z i) ≃ₜ Z 0 × Π i : Fin m, Z i.succ where
  toFun x := (x 0, fun i ↦ x i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun :=
    continuous_pi (Fin.cases continuous_fst fun i ↦ (continuous_apply i).comp continuous_snd)

/-- Finite product of weak homotopy equivalences is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_pi {J : Type*} [Finite J]
    {X : J → Type u} {Y : J → Type v} [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)]
    (f : ∀ j, C(X j, Y j)) (hf : ∀ j, (f j).IsWeakHomotopyEquivalence) :
    (⟨Pi.map fun j ↦ f j, continuous_pi fun j ↦ (f j).continuous.comp (continuous_apply j)⟩ :
      C(Π j, X j, Π j, Y j)).IsWeakHomotopyEquivalence := by
  classical
  have : Fintype J := Fintype.ofFinite J
  suffices hfin : ∀ (n : ℕ) (A : Fin n → Type u) (B : Fin n → Type v)
      [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)] (g : ∀ i, C(A i, B i)),
      (∀ i, (g i).IsWeakHomotopyEquivalence) →
        (⟨Pi.map fun i ↦ g i, continuous_pi fun i ↦ (g i).continuous.comp (continuous_apply i)⟩ :
          C(Π i, A i, Π i, B i)).IsWeakHomotopyEquivalence by
    let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
    let hX : (Π j, X j) ≃ₜ Π i, X (e.symm i) := (Homeomorph.piCongrLeft e.symm).symm
    let hY : (Π j, Y j) ≃ₜ Π i, Y (e.symm i) := (Homeomorph.piCongrLeft e.symm).symm
    have hcomp :
        (⟨Pi.map fun j ↦ f j, continuous_pi fun j ↦ (f j).continuous.comp (continuous_apply j)⟩ :
          C(Π j, X j, Π j, Y j)) =
        (⟨hY.symm, hY.symm.continuous⟩ : C(Π i, Y (e.symm i), Π j, Y j)).comp
          ((⟨Pi.map fun i ↦ f (e.symm i),
              continuous_pi fun i ↦ (f (e.symm i)).continuous.comp (continuous_apply i)⟩ :
            C(Π i, X (e.symm i), Π i, Y (e.symm i))).comp ⟨hX, hX.continuous⟩) := by
      ext x j
      obtain ⟨i, rfl⟩ := e.symm.surjective j
      change f (e.symm i) (x (e.symm i)) = (Homeomorph.piCongrLeft e.symm)
        (Pi.map (fun k ↦ f (e.symm k)) ((Homeomorph.piCongrLeft e.symm).symm x)) (e.symm i)
      rw [Homeomorph.piCongrLeft_apply_apply, Pi.map_apply, Homeomorph.piCongrLeft_symm_apply]
    rw [hcomp]
    exact hY.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
      ((hfin _ _ _ _ (fun i ↦ hf (e.symm i))).comp
        hX.toHomotopyEquiv.isWeakHomotopyEquivalence)
  intro n
  induction n with
  | zero =>
    intro A B _ _ g _
    have : Unique (Π i : Fin 0, A i) := Pi.uniqueOfIsEmpty _
    have : Unique (Π i : Fin 0, B i) := Pi.uniqueOfIsEmpty _
    exact ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _
  | succ m ih =>
    intro A B _ _ g hg
    let splitA := piSplitHomeo A
    let splitB := piSplitHomeo B
    let tailMap : C(Π i : Fin m, A i.succ, Π i : Fin m, B i.succ) :=
      ⟨Pi.map fun i ↦ g i.succ,
        continuous_pi fun i ↦ (g i.succ).continuous.comp (continuous_apply i)⟩
    have hcomp :
        (⟨Pi.map fun i ↦ g i, continuous_pi fun i ↦ (g i).continuous.comp (continuous_apply i)⟩ :
          C(Π i, A i, Π i, B i)) =
        (⟨splitB.symm, splitB.symm.continuous⟩ :
            C(B 0 × Π i : Fin m, B i.succ, Π i : Fin (m + 1), B i)).comp
          (((g 0).prodMap tailMap).comp ⟨splitA, splitA.continuous⟩) := by
      ext x i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro k
        rfl
    rw [hcomp]
    exact splitB.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
      ((isWeakHomotopyEquivalence_prodMap (hg 0) (ih _ _ _ fun i ↦ hg i.succ)).comp
        splitA.toHomotopyEquiv.isWeakHomotopyEquivalence)

end DisksAndPushouts

/-! ### 2. Serre Fibration for `S^k ↪ D^{k+1}` and Pullback Comparison -/

section SerreFibrationAndPullback

private noncomputable def radialScale (k : ℕ) (p : I × StdClosedBall k) : ℝ :=
  max (2 - (p.1 : ℝ)) (2 * ‖p.2.1‖)

private lemma radialScale_pos (k : ℕ) (p : I × StdClosedBall k) : 0 < radialScale k p := by
  have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

private lemma radialScale_le_two (k : ℕ) (p : I × StdClosedBall k) : radialScale k p ≤ 2 := by
  have ht0 : (0 : ℝ) ≤ p.1 := p.1.2.1
  have hy_le : ‖p.2.1‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp p.2.2
  exact max_le (by linarith) (by linarith)

private noncomputable def radialRetract (k : ℕ) (p : I × StdClosedBall k) : I × StdClosedBall k :=
  (⟨2 - (2 / radialScale k p) * (2 - (p.1 : ℝ)), ⟨by
    have hs := radialScale_pos k p
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hs]
    have hle : 2 - (p.1 : ℝ) ≤ radialScale k p := le_max_left _ _
    linarith, by
    have hs := radialScale_pos k p
    have hs2 := radialScale_le_two k p
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith⟩⟩,
   ⟨((2 : ℝ) / radialScale k p) • p.2.1, by
    have hs := radialScale_pos k p
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (div_nonneg zero_le_two (le_of_lt hs)), div_mul_eq_mul_div, div_le_one hs]
    exact le_max_right _ _⟩)

private lemma continuous_radialRetract (k : ℕ) : Continuous (radialRetract k) := by
  have hscale : Continuous (radialScale k) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).max
      (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
  have hne : ∀ p : I × StdClosedBall k, radialScale k p ≠ 0 :=
    fun p ↦ ne_of_gt (radialScale_pos k p)
  refine (Continuous.subtype_mk (continuous_const.sub ((continuous_const.div hscale hne).mul
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))) _).prodMk
    (Continuous.subtype_mk ((continuous_const.div hscale hne).smul
      (continuous_subtype_val.comp continuous_snd)) _)

/-- Precomposition along `ULift.{u} S^k ↪ ULift.{u} D^{k+1}` is a Serre fibration
`C(ULift.{u} D^{k+1}, Y) ⟶ C(ULift.{u} S^k, Y)` for every space `Y : TopCat.{u}`, proved via an
explicit radial retraction of `I × D^{k+1}` onto `({0} × D^{k+1}) ∪ (I × S^k)` from `(2, 0)`. -/
theorem serreFibrations_closedBall_sphere_precomp (k : ℕ) (Y : TopCat.{u}) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom (precompMap Y (uliftSphereToBall.{u} k))) := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_cube]
  intro m f H hH
  have hnorm_le : ∀ y : StdClosedBall k, ‖y.1‖ ≤ 1 := fun y ↦ by
    simpa [dist_zero_right] using Metric.mem_closedBall.mp y.2
  have hsph_mem : ∀ p : I × StdClosedBall k,
      (2 : ℝ) ≤ (p.1 : ℝ) + 2 * ‖p.2.1‖ →
      (radialRetract k p).2.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    fun p hge ↦ by
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hy_pos : 0 < ‖p.2.1‖ := by linarith
    have hs_eq : radialScale k p = 2 * ‖p.2.1‖ := max_eq_right (by linarith)
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖((2 : ℝ) / radialScale k p) • p.2.1‖ = 1
    rw [hs_eq, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two (by linarith)),
      div_mul_eq_mul_div, div_eq_one_iff_eq (by linarith)]
  have htop_zero : ∀ p : I × StdClosedBall k,
      (p.1 : ℝ) + 2 * ‖p.2.1‖ ≤ 2 → (radialRetract k p).1 = 0 := fun p hle ↦ by
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hden : (2 : ℝ) - (p.1 : ℝ) ≠ 0 := by linarith
    have hs_eq : radialScale k p = 2 - (p.1 : ℝ) := max_eq_left (by linarith)
    apply Subtype.ext
    change 2 - (2 / radialScale k p) * (2 - (p.1 : ℝ)) = 0
    rw [hs_eq, div_mul_cancel₀ _ hden, sub_self]
  let G0 : (I × (Fin m → I)) × StdClosedBall k → Y := fun p ↦
    if hge : (2 : ℝ) ≤ (p.1.1 : ℝ) + 2 * ‖p.2.1‖ then
      H ((radialRetract k (p.1.1, p.2)).1, p.1.2)
        ⟨⟨(radialRetract k (p.1.1, p.2)).2.1, hsph_mem (p.1.1, p.2) hge⟩⟩
    else
      f p.1.2 ⟨(radialRetract k (p.1.1, p.2)).2⟩
  have hG0_cont : Continuous G0 := by
    let rMap : C((I × (Fin m → I)) × StdClosedBall k, I × StdClosedBall k) :=
      ⟨fun p ↦ radialRetract k (p.1.1, p.2),
        (continuous_radialRetract k).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)⟩
    have h1 : Continuous (fun _ : (I × (Fin m → I)) × StdClosedBall k ↦
        (2 : ℝ)) := continuous_const
    let fst1 : C((I × (Fin m → I)) × StdClosedBall k, I) :=
      ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_fst⟩
    let snd1 : C((I × (Fin m → I)) × StdClosedBall k, StdClosedBall k) :=
      ⟨fun p ↦ p.2, continuous_snd⟩
    have h2 : Continuous (fun p : (I × (Fin m → I)) × StdClosedBall k ↦
        (p.1.1 : ℝ) + 2 * ‖p.2.1‖) :=
      (continuous_subtype_val.comp fst1.continuous).add
        (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp snd1.continuous)))
    have hOn1 : ContinuousOn G0 {p | (2 : ℝ) ≤ (p.1.1 : ℝ) + 2 * ‖p.2.1‖} := by
      let S1 := {p : (I × (Fin m → I)) × StdClosedBall k //
          (2 : ℝ) ≤ (p.1.1 : ℝ) + 2 * ‖p.2.1‖}
      have hS1_val : Continuous (fun p : S1 ↦ p.1) := continuous_subtype_val
      have hS1_1 : Continuous (fun p : S1 ↦ p.1.1) := continuous_fst.comp hS1_val
      have hS1_q : Continuous (fun p : S1 ↦ p.1.1.2) := continuous_snd.comp hS1_1
      have hS1_r : Continuous (fun p : S1 ↦ rMap p.1) := rMap.continuous.comp hS1_val
      have hS1_rt : Continuous (fun p : S1 ↦ (rMap p.1).1) := continuous_fst.comp hS1_r
      have hS1_rx : Continuous (fun p : S1 ↦ (rMap p.1).2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp hS1_r)
      have hsub : Continuous (fun p : S1 ↦
          H ((rMap p.1).1, p.1.1.2)
            ⟨⟨(rMap p.1).2.1, hsph_mem (p.1.1.1, p.1.2) p.2⟩⟩) :=
        continuous_eval.comp ((H.continuous.comp (hS1_rt.prodMk hS1_q)).prodMk
          (continuous_uliftUp.comp (hS1_rx.subtype_mk fun p ↦ hsph_mem (p.1.1.1, p.1.2) p.2)))
      refine continuousOn_iff_continuous_domRestrict.mpr (hsub.congr fun p ↦ ?_)
      change H ((rMap p.1).1, p.1.1.2) ⟨⟨(rMap p.1).2.1, hsph_mem (p.1.1.1, p.1.2) p.2⟩⟩ = G0 p.1
      simp only [G0, p.2, ↓reduceDIte]
      rfl
    have hOn2 : ContinuousOn G0 {p | (p.1.1 : ℝ) + 2 * ‖p.2.1‖ ≤ 2} := by
      let S2 := {p : (I × (Fin m → I)) × StdClosedBall k //
          (p.1.1 : ℝ) + 2 * ‖p.2.1‖ ≤ 2}
      have hS2_val : Continuous (fun p : S2 ↦ p.1) := continuous_subtype_val
      have hS2_q : Continuous (fun p : S2 ↦ p.1.1.2) :=
        continuous_snd.comp (continuous_fst.comp hS2_val)
      have hS2_rx : Continuous (fun p : S2 ↦ (rMap p.1).2) :=
        continuous_snd.comp (rMap.continuous.comp hS2_val)
      have hsub2 : Continuous (fun p : S2 ↦ f p.1.1.2 ⟨(rMap p.1).2⟩) :=
        continuous_eval.comp ((f.continuous.comp hS2_q).prodMk
          (continuous_uliftUp.comp hS2_rx))
      refine continuousOn_iff_continuous_domRestrict.mpr (hsub2.congr fun p ↦ ?_)
      change f p.1.1.2 ⟨(rMap p.1).2⟩ = G0 p.1
      by_cases hge : (2 : ℝ) ≤ (p.1.1.1 : ℝ) + 2 * ‖p.1.2.1‖
      · simp only [G0, hge, ↓reduceDIte]
        rw [htop_zero (p.1.1.1, p.1.2) p.2]
        have hHq := (congrArg (fun g : C(ULift.{u} (StdSphere k), Y) ↦
            g ⟨⟨(radialRetract k (p.1.1.1, p.1.2)).2.1, hsph_mem (p.1.1.1, p.1.2) hge⟩⟩)
          (hH p.1.1.2)).symm
        simpa [precompMap, rMap] using hHq
      · simp only [G0, hge, ↓reduceDIte]
        rfl
    exact continuousOn_univ.mp
      ((hOn1.union_of_isClosed hOn2 (isClosed_le h1 h2) (isClosed_le h2 h1)).mono
        fun p _ ↦ le_total (2 : ℝ) ((p.1.1 : ℝ) + 2 * ‖p.2.1‖))
  let G : C(I × (Fin m → I), C(ULift.{u, 0} (StdClosedBall k), Y)) :=
    ContinuousMap.curry
      (⟨fun p : (I × (Fin m → I)) × ULift.{u, 0} (StdClosedBall k) ↦ G0 (p.1, p.2.down),
        hG0_cont.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))⟩ :
        C((I × (Fin m → I)) × ULift.{u, 0} (StdClosedBall k), Y))
  refine ⟨G, ?_, fun q ↦ ?_⟩
  · ext ⟨t, q⟩ x
    change G0 ((t, q), stdSphereToBall k x.down) = H (t, q) x
    have hnorm1 : ‖x.down.1‖ = 1 := by
      simp
    have hge : (2 : ℝ) ≤ (t : ℝ) + 2 * ‖(stdSphereToBall k x.down).1‖ := by
      change (2 : ℝ) ≤ (t : ℝ) + 2 * ‖x.down.1‖
      rw [hnorm1]
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      linarith
    simp only [G0, hge, ↓reduceDIte]
    have hs_eq : radialScale k (t, stdSphereToBall k x.down) = 2 := by
      unfold radialScale
      change max (2 - (t : ℝ)) (2 * ‖x.down.1‖) = 2
      rw [hnorm1, mul_one]
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      exact max_eq_right (by linarith)
    have hret : radialRetract k (t, stdSphereToBall k x.down) = (t, stdSphereToBall k x.down) := by
      apply Prod.ext
      · apply Subtype.ext
        change 2 - (2 / radialScale k (t, stdSphereToBall k x.down)) * (2 - (t : ℝ)) = (t : ℝ)
        rw [hs_eq, div_self two_ne_zero, one_mul]
        ring
      · apply Subtype.ext
        change ((2 : ℝ) / radialScale k (t, stdSphereToBall k x.down)) • x.down.1 = x.down.1
        rw [hs_eq, div_self two_ne_zero, one_smul]
    have ht_eq : (radialRetract k (t, stdSphereToBall k x.down)).1 = t := congrArg Prod.fst hret
    have hx_eq : (⟨⟨(radialRetract k (t, stdSphereToBall k x.down)).2.1,
        hsph_mem (t, stdSphereToBall k x.down) hge⟩⟩ : ULift.{u} (StdSphere k)) = x := by
      apply ULift.ext
      apply Subtype.ext
      exact congrArg (fun p : I × StdClosedBall k ↦ p.2.1) hret
    rw [ht_eq, hx_eq]
  · ext y
    change G0 ((0, q), y.down) = f q y
    have hs_eq : radialScale k (0, y.down) = 2 := by
      unfold radialScale
      have hy_le := hnorm_le y.down
      simp only [Set.Icc.coe_zero, sub_zero]
      exact max_eq_left (by linarith)
    have hret2 : (radialRetract k (0, y.down)).2 = y.down := by
      apply Subtype.ext
      change ((2 : ℝ) / radialScale k (0, y.down)) • y.down.1 = y.down.1
      rw [hs_eq, div_self two_ne_zero, one_smul]
    by_cases hge : (2 : ℝ) ≤ ((0 : I) : ℝ) + 2 * ‖y.down.1‖
    · simp only [G0, hge, ↓reduceDIte]
      have hle : ((0 : I) : ℝ) + 2 * ‖y.down.1‖ ≤ 2 := by
        have := hnorm_le y.down
        simp only [Set.Icc.coe_zero, zero_add]
        linarith
      rw [htop_zero (0, y.down) hle]
      have hysph : y.down.1 ∈ Metric.sphere 0 1 := by
        rw [← hret2]
        exact hsph_mem (0, y.down) hge
      have hx_sph : (⟨⟨(radialRetract k (0, y.down)).2.1, hsph_mem (0, y.down) hge⟩⟩ :
          ULift.{u} (StdSphere k)) = ⟨⟨y.down.1, hysph⟩⟩ := by
        simp [hret2]
      rw [hx_sph]
      have hHq := (congrArg (fun g : C(ULift.{u} (StdSphere k), Y) ↦ g ⟨⟨y.down.1, hysph⟩⟩)
        (hH q)).symm
      simpa [precompMap] using hHq.symm
    · simp only [G0, hge, ↓reduceDIte, hret2]

private lemma path_trans_refl_homotopic {X : Type*} [TopologicalSpace X] {x y : X}
    (q : Path x y) : (q.trans (Path.refl y)).Homotopic q := by
  refine Path.Homotopic.symm ⟨{
    toContinuousMap := ⟨fun u : I × I ↦ q ⟨min 1 ((1 / (1 - (u.1 : ℝ) / 2)) * (u.2 : ℝ)), ⟨by
      have hs1 : (u.1 : ℝ) ≤ 1 := u.1.property.2
      have ht0 : (0 : ℝ) ≤ u.2 := u.2.property.1
      exact le_min zero_le_one (mul_nonneg (one_div_nonneg.mpr (by linarith)) ht0),
      min_le_left _ _⟩⟩,
      q.continuous.comp (Continuous.subtype_mk (continuous_const.min
        ((continuous_const.div
          (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2))
          fun u h0 ↦ by
            change (1 : ℝ) - (u.1 : ℝ) / 2 = 0 at h0
            have hs1 : (u.1 : ℝ) ≤ 1 := u.1.property.2
            linarith).mul
          (continuous_subtype_val.comp continuous_snd))) _)⟩
    map_zero_left := fun t ↦ by
      change q ⟨min 1 ((1 / (1 - (0 : ℝ) / 2)) * (t : ℝ)), _⟩ = q t
      congr 1
      apply Subtype.ext
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      norm_num
      exact ht1
    map_one_left := fun t ↦ by
      change q ⟨min 1 ((1 / (1 - (1 : ℝ) / 2)) * (t : ℝ)), _⟩ = (q.trans (Path.refl y)) t
      rw [Path.trans_apply]
      split_ifs with ht
      · congr 1
        apply Subtype.ext
        change min 1 ((1 / (1 - (1 : ℝ) / 2)) * (t : ℝ)) = 2 * (t : ℝ)
        norm_num
        linarith
      · have hmin : min 1 ((1 / (1 - (1 : ℝ) / 2)) * (t : ℝ)) = 1 := by
          norm_num
          linarith
        have hq1 : q ⟨min 1 ((1 / (1 - (1 : ℝ) / 2)) * (t : ℝ)),
            ⟨by rw [hmin]; exact zero_le_one, by rw [hmin]⟩⟩ = q 1 := by
          congr 1
          exact Subtype.ext hmin
        exact hq1.trans q.target
    prop' := fun s t ht ↦ by
      change q ⟨min 1 ((1 / (1 - (s : ℝ) / 2)) * (t : ℝ)), _⟩ = q t
      rcases ht with rfl | rfl
      · have h0 : min 1 ((1 / (1 - (s : ℝ) / 2)) * ((0 : I) : ℝ)) = 0 := by simp
        have hq0 : q ⟨min 1 ((1 / (1 - (s : ℝ) / 2)) * ((0 : I) : ℝ)),
            ⟨by rw [h0], by rw [h0]; exact zero_le_one⟩⟩ = q 0 := by
          congr 1
          exact Subtype.ext h0
        exact hq0
      · have hs0 : (0 : ℝ) ≤ s := s.property.1
        have hs1 : (s : ℝ) ≤ 1 := s.property.2
        have h1 : min 1 ((1 / (1 - (s : ℝ) / 2)) * ((1 : I) : ℝ)) = 1 := by
          simp only [Set.Icc.coe_one, mul_one]
          rw [min_eq_left]
          rw [le_one_div zero_lt_one (by linarith)]
          norm_num
          linarith
        have hq1 : q ⟨min 1 ((1 / (1 - (s : ℝ) / 2)) * ((1 : I) : ℝ)),
            ⟨by rw [h1]; exact zero_le_one, by rw [h1]⟩⟩ = q 1 := by
          congr 1
          exact Subtype.ext h1
        exact hq1 }⟩

private lemma homotopyGroup_map_basepoint_eq {N : Type*} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X} {y₁ y₂ : Y}
    (hy : y₁ = y₂) (hf₁ : f x = y₁) (hf₂ : f x = y₂) (a : HomotopyGroup N X x) :
    HomotopyGroup.map f hf₁ a = ⟦GenLoop.const⟧ ↔ HomotopyGroup.map f hf₂ a = ⟦GenLoop.const⟧ := by
  subst hy
  rfl

/-- **Five-lemma on fibers of Serre fibrations**: in a commutative square `f ≫ p' = p ≫ g` of
Serre fibrations `p : E ⟶ B` and `p' : E' ⟶ B'`, if both `f` and `g` are weak homotopy
equivalences, then the induced map on fibers `sq.fiberMap b : p.fiber b ⟶ p'.fiber (g b)` is a weak
homotopy equivalence for every `b : B`. -/
theorem isWeakHomotopyEquivalence_fiberMap_of_commSq
    {E B E' B' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B'} {f : E ⟶ E'} {g : B ⟶ B'}
    (hp : TauCeti.TopCat.serreFibrations p) (hp' : TauCeti.TopCat.serreFibrations p')
    (sq : CommSq f p p' g)
    (hf : f.hom.IsWeakHomotopyEquivalence) (hg : g.hom.IsWeakHomotopyEquivalence)
    (b : B) :
    (sq.fiberMap b).hom.IsWeakHomotopyEquivalence := by
  classical
  have hw (a : E) : g (p a) = p' (f a) := (ConcreteCategory.congr_hom sq.w a).symm
  refine ContinuousMap.isWeakHomotopyEquivalence_iff_joined.2 ⟨fun e' ↦ ?_, fun e₁ e₂ h ↦ ?_,
    fun n e ↦ ?_⟩
  · -- Surjectivity on `π_0`: lift a path in `B` from `p x` to `b` and adjust by `π_1(B, b)`.
    obtain ⟨x, ⟨γ⟩⟩ := hf.exists_joined e'.1
    have hgb : Joined (g (p x)) (g b) := by
      have he'b : p' e'.1 = g b := e'.2
      rw [hw x, ← he'b]
      exact ⟨γ.map p'.hom.continuous⟩
    obtain ⟨δ⟩ := hg.joined_iff.1 hgb
    obtain ⟨Γ, hΓ0, hΓ⟩ := TauCeti.TopCat.exists_path_lift_of_mem_serreFibrations hp δ
    have hΓ1 : p (Γ 1) = b := (congrFun hΓ 1).trans δ.target
    let e₀ : p.fiber b := ⟨Γ 1, hΓ1⟩
    have hpathE' : Joined (f e₀.1) e'.1 :=
      (Joined.symm ⟨⟨Γ, hΓ0, rfl⟩⟩).map f.hom.continuous |>.trans ⟨γ⟩
    obtain ⟨η⟩ := hpathE'
    let β' : Ω^ (Option (Fin 0)) B' (g b) :=
      ⟨⟨fun t ↦ p' (η (t none)),
        p'.hom.continuous.comp (η.continuous.comp (continuous_apply none))⟩,
       fun t ht ↦ by
         rw [Cube.boundary_option_iff] at ht
         rcases ht with (h0 | h1) | ⟨k, _⟩
         · change p' (η (t none)) = g b
           rw [h0, η.source, ← hw e₀.1]
           exact congrArg g (Set.mem_singleton_iff.1 e₀.2)
         · change p' (η (t none)) = g b
           rw [h1, η.target]
           exact Set.mem_singleton_iff.1 e'.2
         · exact Fin.elim0 k⟩
    obtain ⟨α_cls, hα_cls⟩ := (hg.map_bijective (Option (Fin 0)) b).2 ⟦β'⟧
    induction α_cls using Quotient.inductionOn with | h α =>
    let αPath : Path (p e₀.1) b :=
      ⟨⟨fun s ↦ α (fun _ ↦ s), α.1.continuous.comp (continuous_pi fun _ ↦ continuous_id)⟩,
       (α.2 (fun _ ↦ 0) (Cube.boundary_option_iff.mpr (Or.inl (Or.inl rfl)))).trans
         (Set.mem_singleton_iff.1 e₀.2).symm,
       α.2 (fun _ ↦ 1) (Cube.boundary_option_iff.mpr (Or.inl (Or.inr rfl)))⟩
    obtain ⟨Λ, hΛ0, hΛ⟩ := TauCeti.TopCat.exists_path_lift_of_mem_serreFibrations hp αPath
    have hΛ1 : p (Λ 1) = b := (congrFun hΛ 1).trans αPath.target
    let e₁ : p.fiber b := ⟨Λ 1, hΛ1⟩
    refine ⟨e₁, ?_⟩
    obtain ⟨H_B'⟩ := Quotient.exact hα_cls
    let ΛPath : Path e₀.1 e₁.1 := ⟨Λ, hΛ0, rfl⟩
    let p1 : Path (f e₁.1) e'.1 := (ΛPath.map f.hom.continuous).symm.trans η
    have hp'e1 : p' (f e₁.1) = g b :=
      (hw e₁.1).symm.trans (congrArg g (Set.mem_singleton_iff.1 e₁.2))
    have hp'e' : p' e'.1 = g b := Set.mem_singleton_iff.1 e'.2
    let qΛ : Path (p' (f e₀.1)) (g b) :=
      ((ΛPath.map f.hom.continuous).map p'.hom.continuous).cast rfl hp'e1.symm
    let qη : Path (p' (f e₀.1)) (g b) :=
      (η.map p'.hom.continuous).cast rfl hp'e'.symm
    have h_α_η : qΛ.Homotopic qη := by
      refine ⟨{
        toContinuousMap := ⟨fun q : I × I ↦ H_B' (q.1, fun _ ↦ q.2),
          H_B'.1.continuous.comp (continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_snd))⟩
        map_zero_left := fun s ↦ by
          have h0 := H_B'.apply_zero (fun _ : Option (Fin 0) ↦ s)
          refine h0.trans ((GenLoop.map_apply g.hom rfl α (fun _ ↦ s)).trans ?_)
          exact (congrArg g (congrFun hΛ s)).symm.trans (hw (Λ s))
        map_one_left := fun s ↦ H_B'.apply_one (fun _ : Option (Fin 0) ↦ s)
        prop' := fun t s hs ↦ by
          have hbd : (fun _ : Option (Fin 0) ↦ s) ∈ Cube.boundary (Option (Fin 0)) := by
            rcases hs with rfl | rfl
            · exact Cube.boundary_option_iff.mpr (Or.inl (Or.inl rfl))
            · exact Cube.boundary_option_iff.mpr (Or.inl (Or.inr rfl))
          have hp_bd := H_B'.prop' t (fun _ : Option (Fin 0) ↦ s) hbd
          refine hp_bd.trans ((GenLoop.map_apply g.hom rfl α (fun _ ↦ s)).trans ?_)
          rcases hs with rfl | rfl
          · exact (congrArg g (α.2 (fun _ ↦ 0)
              (Cube.boundary_option_iff.mpr (Or.inl (Or.inl rfl))))).trans
              ((congrArg g (Set.mem_singleton_iff.1 e₀.2)).symm.trans
                ((hw e₀.1).trans (congrArg (fun z ↦ p' (f z)) hΛ0.symm)))
          · exact (congrArg g (α.2 (fun _ ↦ 1)
              (Cube.boundary_option_iff.mpr (Or.inl (Or.inr rfl))))).trans hp'e1.symm }⟩
    have hp1_proj :
        ((p1.map p'.hom.continuous).cast hp'e1.symm hp'e'.symm).Homotopic (Path.refl (g b)) := by
      have h1 : (p1.map p'.hom.continuous).cast hp'e1.symm hp'e'.symm = qΛ.symm.trans qη := by
        ext t
        change (p1.map p'.hom.continuous) t = (qΛ.symm.trans qη) t
        rw [Path.map_trans, Path.map_symm]
        rfl
      rw [h1]
      exact Path.Homotopic.trans (p₁ := qη.symm.trans qη)
        ((Path.Homotopic.symm₂ h_α_η).hcomp (Path.Homotopic.refl qη))
        (Path.Homotopic.symm_trans qη)
    obtain ⟨H_null⟩ := hp1_proj
    have hbox' := TauCeti.TopCat.mem_serreFibrations_iff_cube.1 hp' 1
    let qHom' : C(I × (Fin 1 → I), B') :=
      ⟨fun q ↦ H_null (q.1, q.2 0),
        H_null.1.continuous.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))⟩
    let q0' : C(Fin 1 → I, E') := ⟨fun s ↦ p1 (s 0), p1.continuous.comp (continuous_apply 0)⟩
    have hq0' : ∀ s : Fin 1 → I, qHom' (0, s) = p' (q0' s) := fun s ↦ H_null.apply_zero (s 0)
    obtain ⟨G_lift', hG_proj', hG0'⟩ := hbox' q0' qHom' hq0'
    have htrack0' : ∀ s : I, p' (G_lift' (s, fun _ ↦ 0)) = g b := fun s ↦
      (congrFun hG_proj' (s, fun _ ↦ 0)).trans
        ((H_null.prop' s 0 (Or.inl rfl)).trans
          ((congrArg p' p1.source).trans hp'e1))
    have htrack1' : ∀ s : I, p' (G_lift' (s, fun _ ↦ 1)) = g b := fun s ↦
      (congrFun hG_proj' (s, fun _ ↦ 1)).trans
        ((H_null.prop' s 1 (Or.inr rfl)).trans
          ((congrArg p' p1.target).trans hp'e'))
    have htop_fib' : ∀ t : I, p' (G_lift' (1, fun _ ↦ t)) = g b := fun t ↦
      (congrFun hG_proj' (1, fun _ ↦ t)).trans (H_null.apply_one t)
    have hj0' : Joined (sq.fiberMap b e₁) ⟨G_lift' (1, fun _ ↦ 0), htop_fib' 0⟩ :=
      ⟨{ toContinuousMap := ⟨fun s ↦ ⟨G_lift' (s, fun _ ↦ 0), htrack0' s⟩,
           (G_lift'.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk htrack0'⟩
         source' := Subtype.ext ((hG0' (fun _ ↦ 0)).trans
           (p1.source.trans (sq.fiberMap_apply_coe b e₁).symm))
         target' := rfl }⟩
    have hj_mid' : Joined (⟨G_lift' (1, fun _ ↦ 0), htop_fib' 0⟩ : p'.fiber (g b))
        ⟨G_lift' (1, fun _ ↦ 1), htop_fib' 1⟩ :=
      ⟨{ toContinuousMap := ⟨fun t ↦ ⟨G_lift' (1, fun _ ↦ t), htop_fib' t⟩,
           (G_lift'.continuous.comp
             (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id))).subtype_mk htop_fib'⟩
         source' := rfl
         target' := rfl }⟩
    have hj1' : Joined ⟨G_lift' (1, fun _ ↦ 1), htop_fib' 1⟩ e' :=
      Joined.symm ⟨{
        toContinuousMap := ⟨fun s ↦ ⟨G_lift' (s, fun _ ↦ 1), htrack1' s⟩,
          (G_lift'.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk htrack1'⟩
        source' := Subtype.ext ((hG0' (fun _ ↦ 1)).trans p1.target)
        target' := rfl }⟩
    exact hj0'.trans (hj_mid'.trans hj1')
  · -- Injectivity on `π_0`: adjust a path in `E` by `π_1(E, e₁)` so its image in `E'` is homotopic
    -- to `H_fib`, then lift the resulting null-homotopy in `B` to `p.fiber b`.
    have hE' : Joined (f e₁.1) (f e₂.1) := by
      have h0 : Joined (sq.fiberMap b e₁).1 (sq.fiberMap b e₂).1 := h.map continuous_subtype_val
      rw [sq.fiberMap_apply_coe b e₁, sq.fiberMap_apply_coe b e₂] at h0
      exact h0
    obtain ⟨Γ₀⟩ := hf.joined_iff.1 hE'
    obtain ⟨H_fib⟩ := h
    let H_E' : Path (f e₁.1) (f e₂.1) :=
      ⟨⟨fun t ↦ (H_fib t).1, continuous_subtype_val.comp H_fib.continuous⟩,
       (congrArg Subtype.val H_fib.source).trans (sq.fiberMap_apply_coe b e₁),
       (congrArg Subtype.val H_fib.target).trans (sq.fiberMap_apply_coe b e₂)⟩
    let loopE' : Ω^ (Option (Fin 0)) E' (f e₁.1) :=
      ⟨⟨fun t ↦ ((Γ₀.map f.hom.continuous).trans H_E'.symm) (t none),
        ((Γ₀.map f.hom.continuous).trans H_E'.symm).continuous.comp (continuous_apply none)⟩,
       fun t ht ↦ by
         rw [Cube.boundary_option_iff] at ht
         rcases ht with (h0 | h1) | ⟨k, _⟩
         · simp [h0]
         · simp [h1]
         · exact Fin.elim0 k⟩
    obtain ⟨γ_cls, hγ_cls⟩ := (hf.map_bijective (Option (Fin 0)) e₁.1).2 ⟦loopE'⟧
    induction γ_cls using Quotient.inductionOn with | h γ =>
    let γPath : Path e₁.1 e₁.1 :=
      ⟨⟨fun s ↦ γ (fun _ ↦ s), γ.1.continuous.comp (continuous_pi fun _ ↦ continuous_id)⟩,
       γ.2 (fun _ ↦ 0) (Cube.boundary_option_iff.mpr (Or.inl (Or.inl rfl))),
       γ.2 (fun _ ↦ 1) (Cube.boundary_option_iff.mpr (Or.inl (Or.inr rfl)))⟩
    let Γ : Path e₁.1 e₂.1 := γPath.symm.trans Γ₀
    obtain ⟨H_loop⟩ := Quotient.exact hγ_cls
    have hfγ_hom : (γPath.map f.hom.continuous).HomotopicRel
        ((Γ₀.map f.hom.continuous).trans H_E'.symm) {0, 1} := by
      refine ⟨{
        toContinuousMap := ⟨fun q : I × I ↦ H_loop (q.1, fun _ ↦ q.2),
          H_loop.1.continuous.comp (continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_snd))⟩
        map_zero_left := fun s ↦ by
          have h0 := H_loop.apply_zero (fun _ : Option (Fin 0) ↦ s)
          exact h0.trans (GenLoop.map_apply f.hom rfl γ (fun _ ↦ s))
        map_one_left := fun s ↦ H_loop.apply_one (fun _ : Option (Fin 0) ↦ s)
        prop' := fun t s hs ↦ by
          have hbd : (fun _ : Option (Fin 0) ↦ s) ∈ Cube.boundary (Option (Fin 0)) := by
            rcases hs with rfl | rfl
            · exact Cube.boundary_option_iff.mpr (Or.inl (Or.inl rfl))
            · exact Cube.boundary_option_iff.mpr (Or.inl (Or.inr rfl))
          have hp_bd := H_loop.prop' t (fun _ : Option (Fin 0) ↦ s) hbd
          refine hp_bd.trans ((GenLoop.map_apply f.hom rfl γ (fun _ ↦ s)).trans ?_)
          rcases hs with rfl | rfl <;> rfl }⟩
    have hfΓ_hom : (Γ.map f.hom.continuous).HomotopicRel H_E' {0, 1} := by
      have hfγ_hom' : (γPath.map f.hom.continuous).Homotopic
          ((Γ₀.map f.hom.continuous).trans H_E'.symm) := hfγ_hom
      have h1 : (Γ.map f.hom.continuous) =
          (γPath.map f.hom.continuous).symm.trans (Γ₀.map f.hom.continuous) :=
        (Path.map_trans γPath.symm Γ₀ f.hom.continuous).trans
          (congrArg (fun q ↦ q.trans (Γ₀.map f.hom.continuous))
            (Path.map_symm γPath f.hom.continuous))
      rw [h1]
      have h2 : (((γPath.map f.hom.continuous).symm).trans (Γ₀.map f.hom.continuous)).Homotopic
          ((((Γ₀.map f.hom.continuous).trans H_E'.symm).symm).trans (Γ₀.map f.hom.continuous)) :=
        (Path.Homotopic.symm₂ hfγ_hom').hcomp (Path.Homotopic.refl (Γ₀.map f.hom.continuous))
      have h3 : (((Γ₀.map f.hom.continuous).trans H_E'.symm).symm.trans
          (Γ₀.map f.hom.continuous)).Homotopic H_E' := by
        rw [Path.trans_symm, Path.symm_symm]
        exact (Path.Homotopic.trans_assoc _ _ _).trans
          (((Path.Homotopic.refl _).hcomp (Path.Homotopic.symm_trans _)).trans
            (path_trans_refl_homotopic H_E'))
      exact h2.trans h3
    obtain ⟨H_E'_hom⟩ := hfΓ_hom
    let β_B : Ω^ (Option (Fin 0)) B b :=
      ⟨⟨fun t ↦ p (Γ (t none)), p.hom.continuous.comp (Γ.continuous.comp (continuous_apply none))⟩,
       fun t ht ↦ by
         rw [Cube.boundary_option_iff] at ht
         rcases ht with (h0 | h1) | ⟨k, _⟩
         · change p (Γ (t none)) = b
           rw [h0, Γ.source]
           exact Set.mem_singleton_iff.1 e₁.2
         · change p (Γ (t none)) = b
           rw [h1, Γ.target]
           exact Set.mem_singleton_iff.1 e₂.2
         · exact Fin.elim0 k⟩
    have hg_β : HomotopyGroup.map g.hom rfl ⟦β_B⟧ = ⟦GenLoop.const⟧ := by
      apply Quotient.sound
      refine ⟨{
        toContinuousMap := ⟨fun q : I × (Option (Fin 0) → I) ↦ p' (H_E'_hom (q.1, q.2 none)),
          p'.hom.continuous.comp (H_E'_hom.1.continuous.comp (continuous_fst.prodMk
            ((continuous_apply none).comp continuous_snd)))⟩
        map_zero_left := fun t ↦ by
          refine (congrArg p' (H_E'_hom.apply_zero (t none))).trans ?_
          exact (hw (Γ (t none))).symm.trans (GenLoop.map_apply g.hom rfl β_B t).symm
        map_one_left := fun t ↦
          (congrArg p' (H_E'_hom.apply_one (t none))).trans
            (Set.mem_singleton_iff.1 (H_fib (t none)).2)
        prop' := fun s t ht ↦ by
          refine (GenLoop.map_apply g.hom rfl β_B t).symm ▸ ?_
          rw [Cube.boundary_option_iff] at ht
          rcases ht with (h0 | h1) | ⟨k, _⟩
          · refine (congrArg (fun u ↦ p' (H_E'_hom (s, u))) h0).trans ?_
            refine (congrArg p' (H_E'_hom.prop' s 0 (Or.inl rfl))).trans ?_
            change p' (f (Γ 0)) = g (p (Γ (t none)))
            rw [h0, ← hw (Γ 0)]
          · refine (congrArg (fun u ↦ p' (H_E'_hom (s, u))) h1).trans ?_
            refine (congrArg p' (H_E'_hom.prop' s 1 (Or.inr rfl))).trans ?_
            change p' (f (Γ 1)) = g (p (Γ (t none)))
            rw [h1, ← hw (Γ 1)]
          · exact Fin.elim0 k }⟩
    have hβ_null : (⟦β_B⟧ : HomotopyGroup (Option (Fin 0)) B b) = ⟦GenLoop.const⟧ := by
      apply (hg.map_bijective (Option (Fin 0)) b).1
      rw [hg_β, HomotopyGroup.map_mk, GenLoop.map_const]
    obtain ⟨H_B⟩ := Quotient.exact hβ_null
    have hbox := TauCeti.TopCat.mem_serreFibrations_iff_cube.1 hp 1
    let qHom : C(I × (Fin 1 → I), B) :=
      ⟨fun q ↦ H_B (q.1, fun _ ↦ q.2 0),
        H_B.1.continuous.comp (continuous_fst.prodMk
          (continuous_pi fun _ ↦ (continuous_apply 0).comp continuous_snd))⟩
    let q0 : C(Fin 1 → I, E) := ⟨fun s ↦ Γ (s 0), Γ.continuous.comp (continuous_apply 0)⟩
    have hq0 : ∀ s : Fin 1 → I, qHom (0, s) = p (q0 s) := fun s ↦ by
      change H_B (0, fun _ ↦ s 0) = p (Γ (s 0))
      rw [H_B.apply_zero]
      rfl
    obtain ⟨G_lift, hG_proj, hG0⟩ := hbox q0 qHom hq0
    have htrack0 : ∀ s : I, p (G_lift (s, fun _ ↦ 0)) = b := fun s ↦
      (congrFun hG_proj (s, fun _ ↦ 0)).trans
        ((H_B.prop' s (fun _ ↦ 0) (Cube.boundary_option_iff.mpr (Or.inl (Or.inl rfl)))).trans
          ((congrArg p Γ.source).trans (Set.mem_singleton_iff.1 e₁.2)))
    have htrack1 : ∀ s : I, p (G_lift (s, fun _ ↦ 1)) = b := fun s ↦
      (congrFun hG_proj (s, fun _ ↦ 1)).trans
        ((H_B.prop' s (fun _ ↦ 1) (Cube.boundary_option_iff.mpr (Or.inl (Or.inr rfl)))).trans
          ((congrArg p Γ.target).trans (Set.mem_singleton_iff.1 e₂.2)))
    have htop_fib : ∀ t : I, p (G_lift (1, fun _ ↦ t)) = b := fun t ↦
      (congrFun hG_proj (1, fun _ ↦ t)).trans (H_B.apply_one (fun _ : Option (Fin 0) ↦ t))
    have hj0 : Joined e₁ ⟨G_lift (1, fun _ ↦ 0), htop_fib 0⟩ :=
      ⟨{ toContinuousMap := ⟨fun s ↦ ⟨G_lift (s, fun _ ↦ 0), htrack0 s⟩,
           (G_lift.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk htrack0⟩
         source' := Subtype.ext ((hG0 (fun _ ↦ 0)).trans Γ.source)
         target' := rfl }⟩
    have hj_mid : Joined (⟨G_lift (1, fun _ ↦ 0), htop_fib 0⟩ : p.fiber b)
        ⟨G_lift (1, fun _ ↦ 1), htop_fib 1⟩ :=
      ⟨{ toContinuousMap := ⟨fun t ↦ ⟨G_lift (1, fun _ ↦ t), htop_fib t⟩,
           (G_lift.continuous.comp
             (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id))).subtype_mk htop_fib⟩
         source' := rfl
         target' := rfl }⟩
    have hj1 : Joined ⟨G_lift (1, fun _ ↦ 1), htop_fib 1⟩ e₂ :=
      Joined.symm ⟨{
        toContinuousMap := ⟨fun s ↦ ⟨G_lift (s, fun _ ↦ 1), htrack1 s⟩,
          (G_lift.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk htrack1⟩
        source' := Subtype.ext ((hG0 (fun _ ↦ 1)).trans Γ.target)
        target' := rfl }⟩
    exact hj0.trans (hj_mid.trans hj1)
  · -- Bijectivity on `π_{n+1}` (`Option (Fin n)`): five-lemma chase on exact sequences.
    have heq_pt : (sq.fiberMap b e).1 = f e.1 := sq.fiberMap_apply_coe b e
    have hfi : (p.fiberι b).hom e = e.1 := TopCat.Hom.fiberι_apply p b e
    have hfi' : (p'.fiberι (g b)).hom (sq.fiberMap b e) = f e.1 :=
      (TopCat.Hom.fiberι_apply p' (g b) (sq.fiberMap b e)).trans heq_pt
    have hpe : p.hom e.1 = b := Set.mem_singleton_iff.1 e.2
    have hp'fe : p'.hom (f e.1) = g b :=
      (congrArg p'.hom heq_pt.symm).trans (Set.mem_singleton_iff.1 (sq.fiberMap b e).2)
    have hcomm_fi : ∀ {ι : Type} (w : HomotopyGroup ι (p.fiber b) e),
        HomotopyGroup.map f.hom rfl (HomotopyGroup.map (p.fiberι b).hom hfi w) =
          HomotopyGroup.map (p'.fiberι (g b)).hom hfi'
            (HomotopyGroup.map (sq.fiberMap b).hom rfl w) := by
      intro ι w
      rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
      exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom (sq.fiberMap_comp_fiberι b)).symm _ _ w
    have hcomm_p : ∀ {ι : Type} (z : HomotopyGroup ι E e.1),
        HomotopyGroup.map g.hom rfl (HomotopyGroup.map p.hom hpe z) =
          HomotopyGroup.map p'.hom hp'fe (HomotopyGroup.map f.hom rfl z) := by
      intro ι z
      rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
      exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom sq.w).symm _ _ z
    refine (HomotopyGroup.bijective_map_iff_of_equiv (sq.fiberMap b).hom rfl
      (finSuccEquiv n).symm).1 ⟨?_, ?_⟩
    · refine (injective_iff_map_eq_one
        (HomotopyGroup.mapHom (N := Option (Fin n)) (sq.fiberMap b).hom rfl)).2 fun x hx1 ↦ ?_
      rw [HomotopyGroup.mapHom_apply] at hx1
      have h_incl : HomotopyGroup.map (p.fiberι b).hom hfi x =
          (⟦GenLoop.const⟧ : HomotopyGroup (Option (Fin n)) E e.1) := by
        apply (hf.map_bijective (Option (Fin n)) e.1).1
        rw [hcomm_fi x, hx1, HomotopyGroup.map_one, HomotopyGroup.map_mk, GenLoop.map_const]
        rfl
      obtain ⟨y, hy⟩ := (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp (e := e)).2 h_incl
      have hbd : TauCeti.TopCat.fibrationBoundary hp' (sq.fiberMap b e)
          (HomotopyGroup.map g.hom rfl y) = ⟦GenLoop.const⟧ := by
        rw [TauCeti.TopCat.fibrationBoundary_map sq hp hp', hy, hx1]
        rfl
      obtain ⟨z', hz'⟩ :=
        (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp'
          (e := sq.fiberMap b e)).2 hbd
      have hz'_f : HomotopyGroup.map p'.hom hp'fe
          (HomotopyGroup.map (𝟙 E' : E' ⟶ E').hom heq_pt z') = HomotopyGroup.map g.hom rfl y := by
        have hc := HomotopyGroup.map_comp_apply (g := p'.hom) (f := (𝟙 E' : E' ⟶ E').hom)
          hp'fe heq_pt z'
        exact hc.trans ((HomotopyGroup.map_congr (congrArg TopCat.Hom.hom (Category.id_comp p'))
          _ _ z').trans hz')
      obtain ⟨z, hz⟩ := (hf.map_bijective (Option (Option (Fin n))) e.1).2
        (HomotopyGroup.map (𝟙 E' : E' ⟶ E').hom heq_pt z')
      have h_py : HomotopyGroup.map p.hom hpe z = y := by
        apply (hg.map_bijective (Option (Option (Fin n))) b).1
        rw [hcomm_p z, hz, hz'_f]
      rw [← hy, ← h_py]
      exact (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp
        (e := e)).1 ⟨z, rfl⟩
    · intro x'
      obtain ⟨z, hz⟩ := (hf.map_bijective (Option (Fin n)) e.1).2
        (HomotopyGroup.map (p'.fiberι (g b)).hom hfi' x')
      have h_pz : HomotopyGroup.map p.hom hpe z =
          (⟦GenLoop.const⟧ : HomotopyGroup (Option (Fin n)) B b) := by
        apply (hg.map_bijective (Option (Fin n)) b).1
        have hc_comp := HomotopyGroup.map_comp_apply (g := p'.hom)
          (f := (p'.fiberι (g b)).hom) hp'fe hfi' x'
        have hc : p'.hom.comp (p'.fiberι (g b)).hom = (TopCat.const (g b)).hom :=
          congrArg TopCat.Hom.hom (p'.fiberι_comp (g b))
        refine (hcomm_p z).trans ((congrArg (HomotopyGroup.map p'.hom hp'fe) hz).trans
          (hc_comp.trans ((HomotopyGroup.map_congr hc _ rfl x').trans ?_)))
        induction x' using Quotient.inductionOn with | h γx =>
        rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk, GenLoop.map_const]
        exact congrArg Quotient.mk' (GenLoop.ext _ _ fun t ↦ GenLoop.map_apply _ _ γx t)
      obtain ⟨w, hw⟩ :=
        (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp (e := e)).2 h_pz
      have h_diff : HomotopyGroup.map (p'.fiberι (g b)).hom
          (TopCat.Hom.fiberι_apply p' (g b) (sq.fiberMap b e))
          (x' * (HomotopyGroup.map (sq.fiberMap b).hom rfl w)⁻¹) = ⟦GenLoop.const⟧ := by
        refine (homotopyGroup_map_basepoint_eq (p'.fiberι (g b)).hom heq_pt
          (TopCat.Hom.fiberι_apply p' (g b) (sq.fiberMap b e)) hfi' _).2 ?_
        rw [HomotopyGroup.map_mul, HomotopyGroup.map_inv]
        have hw_f : HomotopyGroup.map (p'.fiberι (g b)).hom hfi'
            (HomotopyGroup.map (sq.fiberMap b).hom rfl w) =
            HomotopyGroup.map (p'.fiberι (g b)).hom hfi' x' := by
          rw [← hcomm_fi w, hw, hz]
        rw [hw_f, mul_inv_cancel]
        rfl
      obtain ⟨y', hy'⟩ :=
        (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp' (e := sq.fiberMap b e)).2 h_diff
      obtain ⟨y, hy⟩ := (hg.map_bijective (Option (Option (Fin n))) b).2 y'
      refine ⟨TauCeti.TopCat.fibrationBoundary hp e y * w, ?_⟩
      rw [HomotopyGroup.map_mul, ← TauCeti.TopCat.fibrationBoundary_map sq hp hp' y, hy, hy',
        inv_mul_cancel_right]

/-- **Pullback comparison for Serre fibrations**: given two pullback squares in `TopCat.{u}`
connected by weak homotopy equivalences `g₁ : B₁' ⟶ B₁`, `g : B' ⟶ B`, `f : E' ⟶ E` where
`p : E ⟶ B` and `p' : E' ⟶ B'` are Serre fibrations, the induced map between concrete pullbacks
`{ q : B₁' × E' // k' q.1 = p' q.2 } ⟶ { q : B₁ × E // k q.1 = p q.2 }` is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_pullback_map
    {B₁' B' E' B₁ B E : TopCat.{u}}
    {k' : B₁' ⟶ B'} {p' : E' ⟶ B'} {k : B₁ ⟶ B} {p : E ⟶ B}
    {g₁ : B₁' ⟶ B₁} {g : B' ⟶ B} {f : E' ⟶ E}
    (hp' : TauCeti.TopCat.serreFibrations p') (hp : TauCeti.TopCat.serreFibrations p)
    (sqTop : CommSq g₁ k' k g) (sqBot : CommSq f p' p g)
    (hg₁ : g₁.hom.IsWeakHomotopyEquivalence)
    (hg : g.hom.IsWeakHomotopyEquivalence)
    (hf : f.hom.IsWeakHomotopyEquivalence) :
    (TopCat.ofHom
      ⟨fun q : { q : B₁' × E' // k' q.1 = p' q.2 } ↦
          (⟨(g₁ q.1.1, f q.1.2),
            (ConcreteCategory.congr_hom sqTop.w q.1.1).trans
              ((congrArg g q.2).trans (ConcreteCategory.congr_hom sqBot.w q.1.2).symm)⟩ :
            { q : B₁ × E // k q.1 = p q.2 }),
        ((g₁.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (f.hom.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩ :
      TopCat.of { q : B₁' × E' // k' q.1 = p' q.2 } ⟶
        TopCat.of { q : B₁ × E // k q.1 = p q.2 }).hom.IsWeakHomotopyEquivalence := by
  let P' : TopCat.{u} := TopCat.of { q : B₁' × E' // k' q.1 = p' q.2 }
  let Q : TopCat.{u} := TopCat.of { q : B₁' × E // (k' ≫ g) q.1 = p q.2 }
  let P : TopCat.{u} := TopCat.of { q : B₁ × E // k q.1 = p q.2 }
  let φ₁ : P' ⟶ Q :=
    TopCat.ofHom
      ⟨fun q : P' ↦ ⟨(q.1.1, f q.1.2),
        (congrArg g q.2).trans (ConcreteCategory.congr_hom sqBot.w q.1.2).symm⟩,
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (f.hom.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  let φ₂ : Q ⟶ P :=
    TopCat.ofHom
      ⟨fun q : Q ↦ ⟨(g₁ q.1.1, q.1.2),
        (ConcreteCategory.congr_hom sqTop.w q.1.1).trans q.2⟩,
        ((g₁.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  have hφ₁ : φ₁.hom.IsWeakHomotopyEquivalence := by
    let sq₁ : CommSq φ₁ (TopCat.pullbackFst k' p') (TopCat.pullbackFst (k' ≫ g) p) (𝟙 B₁') :=
      ⟨by
        ext q
        change (TopCat.pullbackFst (k' ≫ g) p) (φ₁ q) = (TopCat.pullbackFst k' p') q
        rw [TopCat.pullbackFst_apply, TopCat.pullbackFst_apply]
        rfl⟩
    refine TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq
      (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp' k')
      (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp (k' ≫ g))
      sq₁ (ContinuousMap.IsWeakHomotopyEquivalence.id) fun b₁' ↦ ?_
    let e₁ : (TopCat.pullbackFst k' p').fiber b₁' ≃ₜ p'.fiber (k' b₁') :=
      { toFun := fun x ↦ ⟨x.1.1.2,
          x.1.2.symm.trans (congrArg k' ((TopCat.pullbackFst_apply k' p' x.1).symm.trans x.2))⟩
        invFun := fun y ↦ ⟨⟨(b₁', y.1), y.2.symm⟩, TopCat.pullbackFst_apply k' p' _⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext
          (Prod.ext ((TopCat.pullbackFst_apply k' p' x.1).symm.trans x.2).symm rfl))
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        continuous_invFun :=
          ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _ }
    let e₂ : (TopCat.pullbackFst (k' ≫ g) p).fiber (𝟙 B₁' b₁') ≃ₜ p.fiber (g (k' b₁')) :=
      { toFun := fun x ↦ ⟨x.1.1.2,
          x.1.2.symm.trans
            (congrArg (k' ≫ g) ((TopCat.pullbackFst_apply (k' ≫ g) p x.1).symm.trans x.2))⟩
        invFun := fun y ↦ ⟨⟨(b₁', y.1), y.2.symm⟩, TopCat.pullbackFst_apply (k' ≫ g) p _⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext
          (Prod.ext ((TopCat.pullbackFst_apply (k' ≫ g) p x.1).symm.trans x.2).symm rfl))
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        continuous_invFun :=
          ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _ }
    have hfib_sq :
        (⟨e₂, e₂.continuous⟩ :
          C((TopCat.pullbackFst (k' ≫ g) p).fiber (𝟙 B₁' b₁'), p.fiber (g (k' b₁')))).comp
          (sq₁.fiberMap b₁').hom =
        (sqBot.fiberMap (k' b₁')).hom.comp ⟨e₁, e₁.continuous⟩ := by
      ext x
      have h1 : (e₂ (sq₁.fiberMap b₁' x)).1 = (sq₁.fiberMap b₁' x).1.1.2 := rfl
      have h2 : (sqBot.fiberMap (k' b₁') (e₁ x)).1 = f x.1.1.2 :=
        sqBot.fiberMap_apply_coe (k' b₁') (e₁ x)
      exact h1.trans ((congrArg (fun r : Q ↦ r.1.2) (sq₁.fiberMap_apply_coe b₁' x)).trans h2.symm)
    have hfib_base := isWeakHomotopyEquivalence_fiberMap_of_commSq hp' hp sqBot hf hg (k' b₁')
    exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
      e₂.toHomotopyEquiv.isWeakHomotopyEquivalence
      (hfib_sq ▸ hfib_base.comp e₁.toHomotopyEquiv.isWeakHomotopyEquivalence)
  have hφ₂ : φ₂.hom.IsWeakHomotopyEquivalence := by
    let Q2 : TopCat.{u} := TopCat.of { q : B₁' × P // g₁ q.1 = TopCat.pullbackFst k p q.2 }
    let isoQ : Q ≃ₜ Q2 :=
      { toFun := fun q ↦
          let p0 : P := ⟨(g₁ q.1.1, q.1.2), (ConcreteCategory.congr_hom sqTop.w q.1.1).trans q.2⟩
          ⟨(q.1.1, p0), (TopCat.pullbackFst_apply k p p0).symm⟩
        invFun := fun r ↦ ⟨(r.1.1, r.1.2.1.2),
          (ConcreteCategory.congr_hom sqTop.w r.1.1).symm.trans
            ((congrArg k (r.2.trans (TopCat.pullbackFst_apply k p r.1.2))).trans r.1.2.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun r ↦ by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            apply Prod.ext
            · exact r.2.trans (TopCat.pullbackFst_apply k p r.1.2)
            · rfl
        continuous_toFun :=
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (((g₁.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
              (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _
        continuous_invFun :=
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val)))).subtype_mk _ }
    have hφ₂_eq : φ₂.hom =
        (TopCat.pullbackSnd g₁ (TopCat.pullbackFst k p)).hom.comp ⟨isoQ, isoQ.continuous⟩ := by
      ext q
      · exact congrArg (fun z : P ↦ z.1.1)
          (TopCat.pullbackSnd_apply g₁ (TopCat.pullbackFst k p) (isoQ q)).symm
      · exact congrArg (fun z : P ↦ z.1.2)
          (TopCat.pullbackSnd_apply g₁ (TopCat.pullbackFst k p) (isoQ q)).symm
    rw [hφ₂_eq]
    exact (TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd
      (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp k) hg₁).comp
      isoQ.toHomotopyEquiv.isWeakHomotopyEquivalence
  have hcomp_eq :
      (TopCat.ofHom
        ⟨fun q : P' ↦
            (⟨(g₁ q.1.1, f q.1.2),
              (ConcreteCategory.congr_hom sqTop.w q.1.1).trans
                ((congrArg g q.2).trans (ConcreteCategory.congr_hom sqBot.w q.1.2).symm)⟩ : P),
          ((g₁.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (f.hom.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩ :
        P' ⟶ P).hom = φ₂.hom.comp φ₁.hom := by
    ext q <;> rfl
  exact hcomp_eq ▸ hφ₂.comp hφ₁

end SerreFibrationAndPullback

end Papers.arxiv_2508_19037
