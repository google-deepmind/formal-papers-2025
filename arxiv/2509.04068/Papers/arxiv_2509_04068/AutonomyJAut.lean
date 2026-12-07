module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Muzychuk, Christian Pech, Andrew
   Woldar, "Classification of thin Jordan schemes", arXiv:2509.04068,
   https://arxiv.org/abs/2509.04068, DOI: https://doi.org/10.5802/alco.489. Original paper
   copyright (c) 2026 Mikhail Muzychuk, Christian Pech, Andrew Woldar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.JordanAut
public import PaperLib.Combinatorics.AssociationScheme.RelCoherentConfig

import PaperLib.Combinatorics.AssociationScheme.JordanConfig
import PaperLib.Combinatorics.AssociationScheme.Rainbow
import PaperLib.Combinatorics.AssociationScheme.RainbowFusion
import PaperLib.Combinatorics.AssociationScheme.ThinCoherentConfig
import Papers.arxiv_2509_04068.AutonomyOrbitals
import Mathlib.Data.Fintype.BigOperators

/-!
# Section 4.1(b): Algebraic J-Automorphisms of Semiregular Orbital Configurations

Formalizes Proposition (L936(b)) of Muzychuk–Pech–Woldar (*Classification of thin Jordan
schemes*, arXiv:2509.04068):

* For any semiregular subgroup $H \le \mathrm{Sym}(\Omega)$ on a finite set $\Omega$ with
  $2$-orbit configuration $\mathfrak{C} = (\Omega, C)$, $\mathsf{JAut}(\mathfrak{C}) =
  \mathsf{TAut}(\mathfrak{C})$.
* Uses the tensor decomposition $\mathfrak{C} \cong (\Omega_1, C|_{\Omega_1}) \otimes
  \mathfrak{D}_k$ from `prop_L936_a`, transports `algJAutGroup = algTotalAutGroup` across
  `RelRainbowIso`, treats $k = 1$ via Scott's thin association scheme theorem
  (`algJAutGroup_eq_algTotalAutGroup_of_isThin`), and solves $k \ge 2$ directly on the regular
  group structure of $C|_{\Omega_1}$ via Jordan intersection numbers.
-/

public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_2509_04068

section Transport

private lemma relTranspose_prodMap_image {X Y : Type*} (f : X ≃ Y) (s : Set (X × X)) :
    relTranspose (Prod.map f f '' s) = Prod.map f f '' relTranspose s := by
  ext ⟨y₁, y₂⟩
  simp only [mem_relTranspose_iff, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨x₁, x₂, hx, rfl, rfl⟩
    exact ⟨x₂, x₁, hx, rfl, rfl⟩
  · rintro ⟨x₁, x₂, hx, rfl, rfl⟩
    exact ⟨x₂, x₁, hx, rfl, rfl⟩

private lemma relInterCount_prodMap_image {X Y : Type*} [Finite X] [Finite Y] (f : X ≃ Y)
    (s r : Set (X × X)) (x y : X) :
    relInterCount (Prod.map f f '' s) (Prod.map f f '' r) (f x) (f y) = relInterCount s r x y := by
  cases nonempty_fintype X; cases nonempty_fintype Y; classical
  rw [relInterCount_eq_card_filter, relInterCount_eq_card_filter]
  refine Finset.card_bij (fun w _ ↦ f.symm w) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ f.symm.injective h) (fun z hz ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_image, Prod.exists,
      Prod.map_apply, Prod.mk.injEq, true_and] at hw ⊢
    obtain ⟨⟨u₁, u₂, hua, hu₁, hu₂⟩, ⟨v₁, v₂, hvb, hv₁, hv₂⟩⟩ := hw
    rw [f.injective hu₁, f.eq_symm_apply.mpr hu₂] at hua
    rw [f.eq_symm_apply.mpr hv₁, f.injective hv₂] at hvb
    exact ⟨hua, hvb⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨f z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨(x, z), hz.1, rfl⟩, ⟨(z, y), hz.2, rfl⟩⟩, f.symm_apply_apply z⟩

private lemma relRainbowIso_algJAutGroup_le_algTotalAutGroup {X Y : Type*} [Finite X] [Finite Y]
    {S : Set (Set (X × X))} {S' : Set (Set (Y × Y))} (ψ : RelRainbowIso S S')
    {hC : IsRelCoherentConfig S} {hC' : IsRelCoherentConfig S'}
    (h : algJAutGroup hC'.isRelJordanConfig = algTotalAutGroup hC') :
    algJAutGroup hC.isRelJordanConfig = algTotalAutGroup hC := by
  refine le_antisymm ?_ (algTotalAutGroup_le_algJAutGroup hC)
  let eqv : S ≃ S' :=
    { toFun := fun s ↦ ⟨Prod.map ψ.toEquiv ψ.toEquiv '' s.1, ψ.map_mem_iff.mpr s.2⟩
      invFun := fun s' ↦ ⟨Prod.map ψ.toEquiv.symm ψ.toEquiv.symm '' s'.1, by
        rcases s' with ⟨x, hx⟩
        rw [← ψ.image_eq'] at hx
        obtain ⟨s, hs, hss⟩ := hx
        dsimp only
        rw [← hss]
        have him : Prod.map ψ.toEquiv.symm ψ.toEquiv.symm ''
            (Prod.map ψ.toEquiv ψ.toEquiv '' s) = s := by
          ext ⟨x₁, x₂⟩
          simp
        rwa [him]⟩
      left_inv := fun s ↦ Subtype.ext (by ext ⟨a, b⟩; simp)
      right_inv := fun s' ↦ Subtype.ext (by ext ⟨a, b⟩; simp) }
  have heqv_relNum : ∀ u v w : S,
      relIntersectionNumber (eqv u).1 (eqv v).1 (eqv w).1 = relIntersectionNumber u.1 v.1 w.1 :=
    fun u v w ↦ by
      obtain ⟨⟨x₀, y₀⟩, hw⟩ := hC.isRelRainbow.nonempty w.2
      have hw' : (ψ.toEquiv x₀, ψ.toEquiv y₀) ∈ (eqv w).1 := ⟨(x₀, y₀), hw, rfl⟩
      rw [← hC'.relInterCount_eq (eqv u).2 (eqv v).2 (eqv w).2 hw',
        ← hC.relInterCount_eq u.2 v.2 w.2 hw]
      exact relInterCount_prodMap_image ψ.toEquiv u.1 v.1 x₀ y₀
  have heqv_jNum : ∀ u v w : S,
      jordanIntersectionNumber (eqv u).1 (eqv v).1 (eqv w).1 =
        jordanIntersectionNumber u.1 v.1 w.1 := fun u v w ↦ by
    rw [← hC'.relIntersectionNumber_add_swap (eqv u).2 (eqv v).2 (eqv w).2,
      ← hC.relIntersectionNumber_add_swap u.2 v.2 w.2, heqv_relNum u v w, heqv_relNum v u w]
  have heqv_tau :
      Equiv.permCongr eqv (relTransposePerm hC.isRelRainbow) =
        relTransposePerm hC'.isRelRainbow := by
    ext s' : 1
    apply Subtype.ext
    change Prod.map ψ.toEquiv ψ.toEquiv ''
        relTranspose (Prod.map ψ.toEquiv.symm ψ.toEquiv.symm '' s'.1) = relTranspose s'.1
    rw [relTranspose_prodMap_image]
    ext ⟨y₁, y₂⟩
    simp
  intro φ hφ
  let φ' : Equiv.Perm S' := Equiv.permCongr eqv φ
  have hφ' : φ' ∈ algJAutGroup hC'.isRelJordanConfig := fun u' v' w' ↦ by
    have he1 : eqv.symm (φ' u') = φ (eqv.symm u') := by simp [φ']
    have he2 : eqv.symm (φ' v') = φ (eqv.symm v') := by simp [φ']
    have he3 : eqv.symm (φ' w') = φ (eqv.symm w') := by simp [φ']
    calc jordanIntersectionNumber (φ' u').1 (φ' v').1 (φ' w').1
        = jordanIntersectionNumber (eqv (eqv.symm (φ' u'))).1 (eqv (eqv.symm (φ' v'))).1
            (eqv (eqv.symm (φ' w'))).1 := by
          rw [eqv.apply_symm_apply, eqv.apply_symm_apply, eqv.apply_symm_apply]
      _ = jordanIntersectionNumber (eqv.symm (φ' u')).1 (eqv.symm (φ' v')).1
            (eqv.symm (φ' w')).1 := heqv_jNum _ _ _
      _ = jordanIntersectionNumber (φ (eqv.symm u')).1 (φ (eqv.symm v')).1
            (φ (eqv.symm w')).1 := by rw [he1, he2, he3]
      _ = jordanIntersectionNumber (eqv.symm u').1 (eqv.symm v').1 (eqv.symm w').1 :=
        hφ (eqv.symm u') (eqv.symm v') (eqv.symm w')
      _ = jordanIntersectionNumber (eqv (eqv.symm u')).1 (eqv (eqv.symm v')).1
            (eqv (eqv.symm w')).1 := (heqv_jNum _ _ _).symm
      _ = jordanIntersectionNumber u'.1 v'.1 w'.1 := by
        rw [eqv.apply_symm_apply, eqv.apply_symm_apply, eqv.apply_symm_apply]
  rw [h, mem_algTotalAutGroup_iff] at hφ'
  have hpull : ∀ ψ₀ : Equiv.Perm S,
      Equiv.permCongr eqv ψ₀ ∈ algAutGroup hC' → ψ₀ ∈ algAutGroup hC := fun ψ₀ hψ u v w ↦ by
    have hm := hψ (eqv u) (eqv v) (eqv w)
    have hmap : ∀ z : S, Equiv.permCongr eqv ψ₀ (eqv z) = eqv (ψ₀ z) := fun z ↦ by simp
    rw [hmap u, hmap v, hmap w, heqv_relNum, heqv_relNum] at hm
    exact hm
  rw [mem_algTotalAutGroup_iff]
  rcases hφ' with haut | hanti
  · exact Or.inl (hpull φ haut)
  · refine Or.inr (hpull _ ?_)
    have heq : Equiv.permCongr eqv (relTransposePerm hC.isRelRainbow * φ) =
        relTransposePerm hC'.isRelRainbow * φ' := by
      rw [← heqv_tau]
      ext s' : 1
      simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, φ']
    rwa [heq]

end Transport

section TensorJAut

private lemma jordan_step_pair {k : ℕ} {i j c d : Fin k} (hne : i ≠ j)
    (h1 : (if c = i then 1 else 0) + (if d = i then 1 else 0) = 1)
    (h2 : (if c = j then 1 else 0) + (if d = j then 1 else 0) = 1) :
    (c = i ∧ d = j) ∨ (c = j ∧ d = i) := by
  by_cases hci : c = i <;> by_cases hdi : d = i <;>
    by_cases hcj : c = j <;> by_cases hdj : d = j <;>
    simp_all

private theorem algJAutGroup_tensor_eq_algTotalAutGroup {X : Type*} [Finite X] [Nonempty X]
    {F : Set (Set (X × X))} (hF_cfg : IsRelCoherentConfig F) (hF_hom : IsHomogeneousRelRainbow F)
    (hF_thin : IsThinRelRainbow F) {k : ℕ} (hk : 0 < k)
    (hT : IsRelCoherentConfig (relTensorSet F (discreteRelRainbow (Fin k)))) :
    algJAutGroup hT.isRelJordanConfig = algTotalAutGroup hT := by
  let S' := relTensorSet F (discreteRelRainbow (Fin k))
  let hreg : IsRegularRelRainbow F := fun s hs ↦ by
    refine ⟨relIntersectionNumber s (relTranspose s) (fullDiagRel X), fun x ↦ ?_⟩
    have heq := hF_cfg.relInterCount_eq hs (hF_cfg.isRelRainbow.relTranspose_mem hs) hF_hom
      (mem_fullDiagRel_iff.mpr rfl : (x, x) ∈ fullDiagRel X)
    rwa [relInterCount_def, relTranspose_relTranspose, Set.inter_self] at heq
  have hperm_of : ∀ s : F, ∃! σ : Equiv.Perm X, s.1 = {p : X × X | σ p.1 = p.2} := fun s ↦
    (hF_thin s.1 s.2).existsUnique_perm_of_isRegularRel
      (hreg s.1 s.2) (hF_cfg.isRelRainbow.nonempty s.2)
  choose permOf hpermOf using hperm_of
  have hcomp_mem : ∀ s r : F, relComp s.1 r.1 ∈ F := fun s r ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let y₀ := (permOf r) ((permOf s) x₀)
    let t : F := ⟨relAt F x₀ y₀, hF_cfg.isRelRainbow.relAt_mem x₀ y₀⟩
    have hcnt : relInterCount s.1 r.1 x₀ y₀ = 1 := by
      have hset : (relNbhd s.1 x₀ ∩ relNbhd (relTranspose r.1) y₀) = {(permOf s) x₀} := by
        ext z
        simp only [Set.mem_inter_iff, mem_relNbhd_iff, mem_relTranspose_iff,
          Set.mem_singleton_iff, (hpermOf s).1, (hpermOf r).1, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hz1, _⟩ ↦ hz1.symm, fun hz ↦ ⟨hz.symm, hz ▸ rfl⟩⟩
      rw [relInterCount_def, hset, Set.ncard_singleton]
    have hp1 : relIntersectionNumber s.1 r.1 t.1 = 1 := by
      rw [← hF_cfg.relInterCount_eq s.2 r.2 t.2 (hF_cfg.isRelRainbow.mem_relAt x₀ y₀), hcnt]
    have hsub : t.1 ⊆ relComp s.1 r.1 := fun ⟨x, y⟩ hxy ↦ by
      have hx := hF_cfg.relInterCount_eq s.2 r.2 t.2 hxy
      rw [hp1, relInterCount_def] at hx
      obtain ⟨z, hzs, hzr⟩ := Set.nonempty_of_ncard_ne_zero (hx ▸ one_ne_zero)
      exact ⟨z, hzs, hzr⟩
    have heq_set : t.1 = relComp s.1 r.1 :=
      Set.Subset.antisymm hsub fun ⟨x, y⟩ ⟨z, hzs, hzr⟩ ↦ by
        have hy_uniq : ∀ a b : X, (a, b) ∈ t.1 → b = (permOf r) ((permOf s) a) :=
          fun a b hab ↦ by
            obtain ⟨w, hws, hwr⟩ := hsub hab
            rw [(hpermOf s).1] at hws; rw [(hpermOf r).1] at hwr
            exact hwr.symm.trans (congrArg (permOf r) hws.symm)
        have ht1 : t.1 = {p : X × X | (permOf t) p.1 = p.2} := (hpermOf t).1
        have hperm_eq : permOf t = (permOf r) * (permOf s) := Equiv.ext fun a ↦ by
          have ha : (a, permOf t a) ∈ t.1 := by rw [ht1]; rfl
          exact hy_uniq a (permOf t a) ha
        rw [(hpermOf s).1] at hzs; rw [(hpermOf r).1] at hzr
        rw [ht1, hperm_eq]; change (permOf r) ((permOf s) x) = y
        exact (congrArg (permOf r) hzs).trans hzr
    exact heq_set ▸ t.2
  let _ : Mul F := ⟨fun s r ↦ ⟨relComp s.1 r.1, hcomp_mem s r⟩⟩
  let _ : One F := ⟨⟨fullDiagRel X, hF_hom⟩⟩
  let _ : Inv F := ⟨relTransposePerm hF_cfg.isRelRainbow⟩
  have hmul_eq : ∀ s r : F, (s * r).1 = relComp s.1 r.1 := fun _ _ ↦ rfl
  have hone_eq : (1 : F).1 = fullDiagRel X := rfl
  have hinv_eq : ∀ s : F, (s⁻¹).1 = relTranspose s.1 := fun _ ↦ rfl
  have hinv_mul : ∀ s : F, s⁻¹ * s = 1 := fun s ↦ Subtype.ext <| by
    rw [hmul_eq, hone_eq, hinv_eq, (hpermOf s).1]
    ext ⟨x, y⟩
    simp only [mem_relComp_iff, mem_relTranspose_iff, Set.mem_ofPred_eq, mem_fullDiagRel_iff]
    exact ⟨fun ⟨z, hz1, hz2⟩ ↦ hz1.symm.trans hz2,
      fun h ↦ ⟨(permOf s).symm x, (permOf s).apply_symm_apply x,
        h ▸ (permOf s).apply_symm_apply x⟩⟩
  let _ : Group F :=
    { mul := (· * ·)
      mul_assoc := fun a b c ↦ Subtype.ext (relComp_assoc a.1 b.1 c.1)
      one := 1
      one_mul := fun a ↦ Subtype.ext (fullDiagRel_relComp a.1)
      mul_one := fun a ↦ Subtype.ext (relComp_fullDiagRel a.1)
      inv := (·⁻¹)
      inv_mul_cancel := hinv_mul }
  have hrel_F : ∀ u v w : F,
      relIntersectionNumber u.1 v.1 w.1 = if w = u * v then 1 else 0 := fun u v w ↦ by
    obtain ⟨⟨x, y⟩, hxy⟩ := hF_cfg.isRelRainbow.nonempty w.2
    rw [← hF_cfg.relInterCount_eq u.2 v.2 w.2 hxy, relInterCount_def]
    split_ifs with hw
    · subst hw
      have hy' : y = permOf v (permOf u x) := by
        obtain ⟨z, hzu, hzv⟩ := hxy
        rw [(hpermOf u).1] at hzu; rw [(hpermOf v).1] at hzv
        exact hzv.symm.trans (congrArg (permOf v) hzu.symm)
      have hset : relNbhd u.1 x ∩ relNbhd (relTranspose v.1) y = {permOf u x} := by
        ext z
        simp only [Set.mem_inter_iff, mem_relNbhd_iff, mem_relTranspose_iff,
          Set.mem_singleton_iff, (hpermOf u).1, (hpermOf v).1, Set.mem_ofPred_eq, hy']
        exact ⟨fun ⟨hz1, _⟩ ↦ hz1.symm, fun hz ↦ ⟨hz.symm, hz ▸ rfl⟩⟩
      rw [hset, Set.ncard_singleton]
    · have hdisj : relNbhd u.1 x ∩ relNbhd (relTranspose v.1) y = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzu, hzv⟩ ↦
          hw (Subtype.ext (hF_cfg.isRelRainbow.eq_of_mem w.2 (u * v).2 hxy ⟨z, hzu, hzv⟩))
      rw [hdisj, Set.ncard_empty]
  have e_inj : Function.Injective (fun p : F × Fin k × Fin k ↦
      (⟨relTensor p.1.1 {((p.2.1, p.2.2) : Fin k × Fin k)},
        mem_relTensorSet_iff.mpr ⟨p.1.1, p.1.2, {((p.2.1, p.2.2) : Fin k × Fin k)},
          ⟨(p.2.1, p.2.2), rfl⟩, rfl⟩⟩ : S')) := by
    rintro ⟨f₁, i₁, j₁⟩ ⟨f₂, i₂, j₂⟩ heq
    have hset : relTensor f₁.1 {((i₁, j₁) : Fin k × Fin k)} =
        relTensor f₂.1 {((i₂, j₂) : Fin k × Fin k)} := congrArg Subtype.val heq
    obtain ⟨⟨x, y⟩, hxy⟩ := hF_cfg.isRelRainbow.nonempty f₁.2
    have hm : ((x, i₁), (y, j₁)) ∈ relTensor f₂.1 {((i₂, j₂) : Fin k × Fin k)} :=
      hset ▸ mem_relTensor_iff.mpr ⟨hxy, rfl⟩
    rw [mem_relTensor_iff] at hm
    have hf : f₁ = f₂ := Subtype.ext (hF_cfg.isRelRainbow.eq_of_mem f₁.2 f₂.2 hxy hm.1)
    obtain ⟨hi, hj⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm.2)
    exact Prod.ext hf (Prod.ext hi hj)
  have e_surj : Function.Surjective (fun p : F × Fin k × Fin k ↦
      (⟨relTensor p.1.1 {((p.2.1, p.2.2) : Fin k × Fin k)},
        mem_relTensorSet_iff.mpr ⟨p.1.1, p.1.2, {((p.2.1, p.2.2) : Fin k × Fin k)},
          ⟨(p.2.1, p.2.2), rfl⟩, rfl⟩⟩ : S')) := by
    rintro ⟨s, hs⟩
    obtain ⟨f, hf, s₂, ⟨⟨i, j⟩, rfl⟩, rfl⟩ := mem_relTensorSet_iff.mp hs
    exact ⟨(⟨f, hf⟩, i, j), rfl⟩
  let e : (F × Fin k × Fin k) ≃ S' := Equiv.ofBijective _ ⟨e_inj, e_surj⟩
  have he_apply : ∀ (f : F) (i j : Fin k),
      (e (f, i, j)).1 = relTensor f.1 {((i, j) : Fin k × Fin k)} := fun _ _ _ ↦ rfl
  have he_tau : ∀ (f : F) (i j : Fin k),
      relTransposePerm hT.isRelRainbow (e (f, i, j)) = e (f⁻¹, j, i) := fun f i j ↦ by
    apply Subtype.ext
    ext ⟨⟨a, c⟩, ⟨b, d⟩⟩
    simp only [relTransposePerm_apply, mem_relTranspose_iff, he_apply, mem_relTensor_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    change ((b, a) ∈ f.1 ∧ d = i ∧ c = j) ↔ ((a, b) ∈ relTranspose f.1 ∧ c = j ∧ d = i)
    simp only [mem_relTranspose_iff]
    tauto
  have he_relNum : ∀ (f g h : F) (i j a b u v : Fin k),
      relIntersectionNumber (e (f, i, j)).1 (e (g, a, b)).1 (e (h, u, v)).1 =
        if i = u ∧ j = a ∧ b = v ∧ h = f * g then 1 else 0 := fun f g h i j a b u v ↦ by
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hF_cfg.isRelRainbow.nonempty h.2
    have hmem : ((x₀, u), (y₀, v)) ∈ (e (h, u, v)).1 := by
      rw [he_apply]; exact mem_relTensor_iff.mpr ⟨hxy₀, rfl⟩
    rw [← hT.relInterCount_eq (e (f, i, j)).2 (e (g, a, b)).2 (e (h, u, v)).2 hmem,
      relInterCount_def]
    by_cases hidx : i = u ∧ j = a ∧ b = v
    · obtain ⟨hiu, hja, hbv⟩ := hidx
      subst hiu; subst hja; subst hbv
      have himg : relNbhd (e (f, i, j)).1 (x₀, i) ∩
            relNbhd (relTranspose (e (g, j, b)).1) (y₀, b) =
          (fun z : X ↦ (z, j)) '' (relNbhd f.1 x₀ ∩ relNbhd (relTranspose g.1) y₀) := by
        ext ⟨z, t⟩
        simp only [Set.mem_inter_iff, mem_relNbhd_iff, mem_relTranspose_iff, he_apply,
          mem_relTensor_iff, Set.mem_singleton_iff, Set.mem_image]
        constructor
        · rintro ⟨⟨hz1, hit⟩, ⟨hz2, _⟩⟩
          obtain ⟨_, htj⟩ := Prod.mk.inj hit
          subst t
          exact ⟨z, ⟨hz1, hz2⟩, rfl⟩
        · rintro ⟨w, ⟨hw1, hw2⟩, heqw⟩
          obtain ⟨hwz, hjt⟩ := Prod.mk.inj heqw
          subst w; subst t
          exact ⟨⟨hw1, rfl⟩, ⟨hw2, rfl⟩⟩
      rw [himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
      have heqf : (relNbhd f.1 x₀ ∩ relNbhd (relTranspose g.1) y₀).ncard =
          relIntersectionNumber f.1 g.1 h.1 := by
        rw [← relInterCount_def, hF_cfg.relInterCount_eq f.2 g.2 h.2 hxy₀]
      rw [heqf, hrel_F]
      simp
    · have hemp : relNbhd (e (f, i, j)).1 (x₀, u) ∩
          relNbhd (relTranspose (e (g, a, b)).1) (y₀, v) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro ⟨z, t⟩ hmem_inter
        simp only [Set.mem_inter_iff, mem_relNbhd_iff, mem_relTranspose_iff, he_apply,
          mem_relTensor_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem_inter
        rcases hmem_inter with ⟨⟨_, hui, htj⟩, ⟨_, hta, hvb⟩⟩
        exact hidx ⟨hui.symm, htj.symm.trans hta, hvb.symm⟩
      rw [hemp, Set.ncard_empty]
      split_ifs with h'
      · exact absurd ⟨h'.1, h'.2.1, h'.2.2.1⟩ hidx
      · rfl
  have he_jNum : ∀ (f g h : F) (i j a b u v : Fin k),
      jordanIntersectionNumber (e (f, i, j)).1 (e (g, a, b)).1 (e (h, u, v)).1 =
        (if i = u ∧ j = a ∧ b = v ∧ h = f * g then 1 else 0) +
          (if a = u ∧ b = i ∧ j = v ∧ h = g * f then 1 else 0) := fun f g h i j a b u v ↦ by
    rw [← hT.relIntersectionNumber_add_swap (e (f, i, j)).2 (e (g, a, b)).2 (e (h, u, v)).2,
      he_relNum f g h i j a b u v, he_relNum g f h a b i j u v]
  by_cases hk1 : k = 1
  · subst hk1
    have hhom : IsHomogeneousRelRainbow S' := by
      rw [isHomogeneousRelRainbow_iff]
      refine Set.mem_of_eq_of_mem ?_ (e (1, ⟨0, hk⟩, ⟨0, hk⟩)).2
      ext ⟨⟨x₁, i₁⟩, ⟨x₂, i₂⟩⟩
      simp only [he_apply, mem_relTensor_iff, hone_eq, mem_fullDiagRel_iff,
        Set.mem_singleton_iff, Prod.mk.injEq, Subsingleton.elim i₁ ⟨0, hk⟩,
        Subsingleton.elim i₂ ⟨0, hk⟩, and_true]
    have hthin : IsThinRelRainbow S' := by
      intro s hs ⟨x, i⟩
      obtain ⟨p, hp⟩ := e.surjective ⟨s, hs⟩
      have hs_eq : s = (e p).1 := congrArg Subtype.val hp.symm
      rw [hs_eq]
      rcases p with ⟨f, a, b⟩
      refine ⟨fun ⟨y₁, j₁⟩ hy₁ ⟨y₂, j₂⟩ hy₂ ↦ ?_, fun ⟨y₁, j₁⟩ hy₁ ⟨y₂, j₂⟩ hy₂ ↦ ?_⟩
      · simp only [mem_relNbhd_iff, he_apply, mem_relTensor_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at hy₁ hy₂
        exact Prod.ext ((hF_thin f.1 f.2 x).1 hy₁.1 hy₂.1) (hy₁.2.2.trans hy₂.2.2.symm)
      · simp only [mem_relNbhd_iff, mem_relTranspose_iff, he_apply, mem_relTensor_iff,
          Set.mem_singleton_iff, Prod.mk.injEq] at hy₁ hy₂
        exact Prod.ext ((hF_thin f.1 f.2 x).2 hy₁.1 hy₂.1) (hy₁.2.1.trans hy₂.2.1.symm)
    exact algJAutGroup_eq_algTotalAutGroup_of_isThin hT hhom hthin
  · have hk2 : 2 ≤ k := by omega
    refine le_antisymm ?_ (algTotalAutGroup_le_algJAutGroup hT)
    let permOfFiber : Equiv.Perm (Fin k) → Equiv.Perm S' := fun π ↦
      Equiv.permCongr e (Equiv.prodCongr (Equiv.refl F) (Equiv.prodCongr π π))
    have hpermOfFiber_mem : ∀ π : Equiv.Perm (Fin k), permOfFiber π ∈ algAutGroup hT :=
      fun π u v w ↦ by
        obtain ⟨⟨f, i, j⟩, rfl⟩ := e.surjective u
        obtain ⟨⟨g, a, b⟩, rfl⟩ := e.surjective v
        obtain ⟨⟨h, u₀, v₀⟩, rfl⟩ := e.surjective w
        have hperm : ∀ f' i' j', permOfFiber π (e (f', i', j')) = e (f', π i', π j') :=
          fun f' i' j' ↦ by
            dsimp only [permOfFiber]
            rw [Equiv.permCongr_apply, e.symm_apply_apply]
            rfl
        rw [hperm, hperm, hperm, he_relNum, he_relNum]
        simp only [π.injective.eq_iff]
    let groupAutPerm : (F ≃* F) → Equiv.Perm S' := fun α ↦
      Equiv.permCongr e (Equiv.prodCongr α.toEquiv (Equiv.refl (Fin k × Fin k)))
    have hgroupAutPerm_mem : ∀ α : F ≃* F, groupAutPerm α ∈ algAutGroup hT := fun α u v w ↦ by
      obtain ⟨⟨f, i, j⟩, rfl⟩ := e.surjective u
      obtain ⟨⟨g, a, b⟩, rfl⟩ := e.surjective v
      obtain ⟨⟨h, u₀, v₀⟩, rfl⟩ := e.surjective w
      have hperm : ∀ f' i' j', groupAutPerm α (e (f', i', j')) = e (α f', i', j') :=
        fun f' i' j' ↦ by
          dsimp only [groupAutPerm]
          rw [Equiv.permCongr_apply, e.symm_apply_apply]
          rfl
      rw [hperm, hperm, hperm, he_relNum, he_relNum]
      simp only [← map_mul α, α.injective.eq_iff]
    let diagMulAut : (Fin k → F) → Equiv.Perm S' := fun a ↦
      Equiv.permCongr e
        { toFun := fun ⟨f, i, j⟩ ↦ ((a i)⁻¹ * f * a j, i, j)
          invFun := fun ⟨f, i, j⟩ ↦ (a i * f * (a j)⁻¹, i, j)
          left_inv := fun ⟨f, i, j⟩ ↦ by simp [mul_assoc]
          right_inv := fun ⟨f, i, j⟩ ↦ by simp [mul_assoc] }
    have hdiagMulAut_mem : ∀ a : Fin k → F, diagMulAut a ∈ algAutGroup hT := fun vec u v w ↦ by
      obtain ⟨⟨f, i, j⟩, rfl⟩ := e.surjective u
      obtain ⟨⟨g, a, b⟩, rfl⟩ := e.surjective v
      obtain ⟨⟨h, u₀, v₀⟩, rfl⟩ := e.surjective w
      have hperm : ∀ f' i' j',
          diagMulAut vec (e (f', i', j')) = e ((vec i')⁻¹ * f' * vec j', i', j') :=
        fun f' i' j' ↦ by
          dsimp only [diagMulAut]
          rw [Equiv.permCongr_apply, e.symm_apply_apply]
          rfl
      rw [hperm, hperm, hperm, he_relNum, he_relNum]
      by_cases hidx : i = u₀ ∧ j = a ∧ b = v₀
      · obtain ⟨hiu, hja, hbv⟩ := hidx
        subst u₀; subst a; subst v₀
        have heq_mul : ((vec i)⁻¹ * h * vec b =
            ((vec i)⁻¹ * f * vec j) * ((vec j)⁻¹ * g * vec b)) ↔ h = f * g := by
          have hcomp : ((vec i)⁻¹ * f * vec j) * ((vec j)⁻¹ * g * vec b) =
              (vec i)⁻¹ * (f * g) * vec b := by
            simp [mul_assoc]
          rw [hcomp]
          exact ⟨fun heq ↦ by
              rw [mul_assoc ((vec i)⁻¹) h (vec b), mul_assoc ((vec i)⁻¹) (f * g) (vec b)] at heq
              exact mul_right_cancel (mul_left_cancel heq),
            fun heq ↦ by rw [heq]⟩
        simp only [heq_mul]
      · have hne1 : ¬ (i = u₀ ∧ j = a ∧ b = v₀ ∧
            (vec u₀)⁻¹ * h * vec v₀ = (vec i)⁻¹ * f * vec j * ((vec a)⁻¹ * g * vec b)) :=
          fun ht ↦ hidx ⟨ht.1, ht.2.1, ht.2.2.1⟩
        have hne2 : ¬ (i = u₀ ∧ j = a ∧ b = v₀ ∧ h = f * g) :=
          fun ht ↦ hidx ⟨ht.1, ht.2.1, ht.2.2.1⟩
        simp only [hne1, hne2, ↓reduceIte]
    intro φ hφ
    let p : Equiv.Perm (F × Fin k × Fin k) := Equiv.permCongr e.symm φ
    have hp_self : ∀ f : F, ∀ i j : Fin k,
        jordanIntersectionNumber (e (f, i, j)).1 (e (f, i, j)).1 (e (f, i, j)).1 = 2 ↔
          f = 1 ∧ i = j := fun f i j ↦ by
      rw [he_jNum]
      by_cases hij : i = j <;> by_cases hf : f = 1
      · simp [hij, hf]
      · simp [hij, hf]
      · simp [hij, Ne.symm hij]
      · simp [hij, Ne.symm hij]
    have hp_diag : ∀ i : Fin k, ∃ j : Fin k, p (1, i, i) = (1, j, j) := fun i ↦ by
      rcases hp : p (1, i, i) with ⟨g, c, d⟩
      have hj : jordanIntersectionNumber (e (g, c, d)).1 (e (g, c, d)).1 (e (g, c, d)).1 = 2 := by
        have h1 : e (g, c, d) = φ (e (1, i, i)) := by
          rw [← hp]; exact e.apply_symm_apply (φ (e (1, i, i)))
        rw [h1, hφ (e (1, i, i)) (e (1, i, i)) (e (1, i, i))]
        exact (hp_self 1 i i).mpr ⟨rfl, rfl⟩
      obtain ⟨hg1, hcd⟩ := (hp_self g c d).mp hj
      subst hg1 hcd
      exact ⟨c, rfl⟩
    let πFun : Fin k → Fin k := fun i ↦ (p (1, i, i)).2.1
    have hπFun_spec : ∀ i : Fin k, p (1, i, i) = (1, πFun i, πFun i) := fun i ↦ by
      obtain ⟨j, hj⟩ := hp_diag i
      have h1 : πFun i = j := by simp [πFun, hj]
      rwa [h1]
    have hπ_inj : Function.Injective πFun := fun i₁ i₂ h12 ↦ by
      have hpeq : p (1, i₁, i₁) = p (1, i₂, i₂) := by
        rw [hπFun_spec i₁, hπFun_spec i₂, h12]
      have hin := Prod.mk.inj (p.injective hpeq)
      exact (Prod.mk.inj hin.2).1
    let π : Equiv.Perm (Fin k) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
    let φ₁ : Equiv.Perm S' := (permOfFiber π)⁻¹ * φ
    have hφ₁_j : φ₁ ∈ algJAutGroup hT.isRelJordanConfig :=
      (algJAutGroup hT.isRelJordanConfig).mul_mem
        ((algJAutGroup hT.isRelJordanConfig).inv_mem
          (algAutGroup_le_algJAutGroup hT (hpermOfFiber_mem π)))
        hφ
    let p₁ : Equiv.Perm (F × Fin k × Fin k) := Equiv.permCongr e.symm φ₁
    have hp₁_apply : ∀ x, e (p₁ x) = φ₁ (e x) := fun x ↦ by
      dsimp only [p₁]; rw [Equiv.permCongr_apply, Equiv.symm_symm, e.apply_symm_apply]
    have hp₁_diag : ∀ i : Fin k, p₁ (1, i, i) = (1, i, i) := fun i ↦ by
      have he1 : φ (e (1, i, i)) = e (1, π i, π i) := by
        change φ (e (1, i, i)) = e (1, πFun i, πFun i)
        rw [← hπFun_spec i]
        exact (e.apply_symm_apply _).symm
      have he2 : (permOfFiber π) (e (1, i, i)) = e (1, π i, π i) := by
        dsimp only [permOfFiber]
        rw [Equiv.permCongr_apply, e.symm_apply_apply]
        rfl
      have he3 : φ₁ (e (1, i, i)) = e (1, i, i) := by
        dsimp only [φ₁]
        rw [Equiv.Perm.mul_apply, he1, ← he2, ← Equiv.Perm.mul_apply, inv_mul_cancel,
          Equiv.Perm.one_apply]
      change e.symm (φ₁ (e (1, i, i))) = (1, i, i)
      rw [he3, e.symm_apply_apply]
    have hstep : ∀ ψ ∈ algJAutGroup hT.isRelJordanConfig,
        (∀ i : Fin k, Equiv.permCongr e.symm ψ (1, i, i) = (1, i, i)) →
        (∀ f : F, ∀ i : Fin k, ∃ g : F, (Equiv.permCongr e.symm ψ (f, i, i)) = (g, i, i)) ∧
        (∀ f : F, ∀ i j : Fin k, i ≠ j →
          (Equiv.permCongr e.symm ψ (f, i, j)).2 = (i, j) ∨
            (Equiv.permCongr e.symm ψ (f, i, j)).2 = (j, i)) ∧
        (∀ f : F, ∀ i j : Fin k, i ≠ j →
          (Equiv.permCongr e.symm ψ (f, i, j)).2 = (Equiv.permCongr e.symm ψ (1, i, j)).2) ∧
        (∀ i j : Fin k, i ≠ j →
          ((Equiv.permCongr e.symm ψ (1, i, j)).2 = (j, i) ↔
            (Equiv.permCongr e.symm ψ (1, j, i)).2 = (i, j))) ∧
        (∀ i j ℓ : Fin k, i ≠ j → i ≠ ℓ → j ≠ ℓ →
          (Equiv.permCongr e.symm ψ (1, i, j)).2 = (j, i) →
            (Equiv.permCongr e.symm ψ (1, i, ℓ)).2 = (ℓ, i)) := fun ψ hψ hfix ↦ by
      let q := Equiv.permCongr e.symm ψ
      have hq_j : ∀ x y z : F × Fin k × Fin k,
          jordanIntersectionNumber (e (q x)).1 (e (q y)).1 (e (q z)).1 =
            jordanIntersectionNumber (e x).1 (e y).1 (e z).1 := fun x y z ↦ by
        have hm : ∀ w, e (q w) = ψ (e w) := fun w ↦ e.apply_symm_apply (ψ (e w))
        rw [hm x, hm y, hm z]
        exact hψ (e x) (e y) (e z)
      have hdiag : ∀ f : F, ∀ i : Fin k, ∃ g : F, q (f, i, i) = (g, i, i) := fun f i ↦ by
        rcases hqf : q (f, i, i) with ⟨g, c, d⟩
        have hm := hq_j (1, i, i) (f, i, i) (f, i, i)
        rw [hfix i, hqf, he_jNum, he_jNum] at hm
        have h2 : (if i = c ∧ i = c ∧ d = d ∧ g = 1 * g then 1 else 0) +
            (if c = c ∧ d = i ∧ i = d ∧ g = g * 1 then 1 else 0) = 2 := by
          simpa using hm
        have hc : c = i := by
          by_contra hnc
          by_cases hdi : d = i <;> simp [hdi, Ne.symm hnc] at h2
        subst c
        have hd : d = i := by
          by_contra hnd
          simp [hnd, Ne.symm hnd] at h2
        subst d
        exact ⟨g, rfl⟩
      have hoff : ∀ f : F, ∀ i j : Fin k, i ≠ j →
          (q (f, i, j)).2 = (i, j) ∨ (q (f, i, j)).2 = (j, i) := fun f i j hne ↦ by
        rcases hqf : q (f, i, j) with ⟨g, c, d⟩
        have hmi := hq_j (1, i, i) (f, i, j) (f, i, j)
        have hmj := hq_j (1, j, j) (f, i, j) (f, i, j)
        rw [hfix i, hqf, he_jNum, he_jNum] at hmi
        rw [hfix j, hqf, he_jNum, he_jNum] at hmj
        have h1 : (if c = i then 1 else 0) + (if d = i then 1 else 0) = 1 := by
          simpa [hne, eq_comm] using hmi
        have h2 : (if c = j then 1 else 0) + (if d = j then 1 else 0) = 1 := by
          simpa [hne.symm, eq_comm] using hmj
        rcases jordan_step_pair hne h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hsame : ∀ f : F, ∀ i j : Fin k, i ≠ j → (q (f, i, j)).2 = (q (1, i, j)).2 :=
        fun f i j hne ↦ by
          obtain ⟨g₁, hg₁⟩ := hdiag f i
          rcases hoff 1 i j hne with h1ij | h1ij <;> rcases hoff f i j hne with hfij | hfij
          · exact hfij.trans h1ij.symm
          · exfalso
            rcases hq1 : q (1, i, j) with ⟨g₂, c₂, d₂⟩
            rcases hqf : q (f, i, j) with ⟨g₃, c₃, d₃⟩
            have hc2 : (c₂, d₂) = (i, j) := by rw [← h1ij, hq1]
            have hcf : (c₃, d₃) = (j, i) := by rw [← hfij, hqf]
            obtain ⟨hc2_1, hc2_2⟩ := Prod.mk.inj hc2
            obtain ⟨hcf_1, hcf_2⟩ := Prod.mk.inj hcf
            subst c₂; subst d₂; subst c₃; subst d₃
            have hm := hq_j (f, i, i) (1, i, j) (f, i, j)
            rw [hg₁, hq1, hqf, he_jNum, he_jNum] at hm
            simp [hne, hne.symm] at hm
          · exfalso
            rcases hq1 : q (1, i, j) with ⟨g₂, c₂, d₂⟩
            rcases hqf : q (f, i, j) with ⟨g₃, c₃, d₃⟩
            have hc2 : (c₂, d₂) = (j, i) := by rw [← h1ij, hq1]
            have hcf : (c₃, d₃) = (i, j) := by rw [← hfij, hqf]
            obtain ⟨hc2_1, hc2_2⟩ := Prod.mk.inj hc2
            obtain ⟨hcf_1, hcf_2⟩ := Prod.mk.inj hcf
            subst c₂; subst d₂; subst c₃; subst d₃
            have hm := hq_j (f, i, i) (1, i, j) (f, i, j)
            rw [hg₁, hq1, hqf, he_jNum, he_jNum] at hm
            simp [hne, hne.symm] at hm
          · exact hfij.trans h1ij.symm
      have hswap : ∀ i j : Fin k, i ≠ j →
          ((q (1, i, j)).2 = (j, i) ↔ (q (1, j, i)).2 = (i, j)) := by
        have hfwd : ∀ a b : Fin k, a ≠ b →
            (q (1, a, b)).2 = (b, a) → (q (1, b, a)).2 = (a, b) := fun a b hne hsw ↦ by
          rcases hoff 1 b a hne.symm with hstay | hok
          · exfalso
            rcases hq1 : q (1, a, b) with ⟨g₁, c₁, d₁⟩
            rcases hq2 : q (1, b, a) with ⟨g₂, c₂, d₂⟩
            have hcd1 : (c₁, d₁) = (b, a) := by rw [← hsw, hq1]
            have hcd2 : (c₂, d₂) = (b, a) := by rw [← hstay, hq2]
            obtain ⟨hcd1_1, hcd1_2⟩ := Prod.mk.inj hcd1
            obtain ⟨hcd2_1, hcd2_2⟩ := Prod.mk.inj hcd2
            subst c₁; subst d₁; subst c₂; subst d₂
            have hm := hq_j (1, a, b) (1, b, a) (1, a, a)
            rw [hq1, hq2, hfix a, he_jNum, he_jNum] at hm
            simp [hne, hne.symm] at hm
          · exact hok
        exact fun i j hne ↦ ⟨hfwd i j hne, hfwd j i hne.symm⟩
      have htri : ∀ i j ℓ : Fin k, i ≠ j → i ≠ ℓ → j ≠ ℓ →
          (q (1, i, j)).2 = (j, i) → (q (1, i, ℓ)).2 = (ℓ, i) := fun i j ℓ hij hiℓ hjℓ hsw ↦ by
        rcases hoff 1 i ℓ hiℓ with hstay | hok
        · exfalso
          have hji : (q (1, j, i)).2 = (i, j) := (hswap i j hij).mp hsw
          rcases hq1 : q (1, j, i) with ⟨g₁, c₁, d₁⟩
          rcases hq2 : q (1, i, ℓ) with ⟨g₂, c₂, d₂⟩
          rcases hq3 : q (1, j, ℓ) with ⟨g₃, c₃, d₃⟩
          have hcd1 : (c₁, d₁) = (i, j) := by rw [← hji, hq1]
          have hcd2 : (c₂, d₂) = (i, ℓ) := by rw [← hstay, hq2]
          obtain ⟨hcd1_1, hcd1_2⟩ := Prod.mk.inj hcd1
          obtain ⟨hcd2_1, hcd2_2⟩ := Prod.mk.inj hcd2
          subst c₁; subst d₁; subst c₂; subst d₂
          have hm := hq_j (1, j, i) (1, i, ℓ) (1, j, ℓ)
          rw [hq1, hq2, hq3, he_jNum, he_jNum] at hm
          rcases hoff 1 j ℓ hjℓ with hjℓ' | hjℓ'
          · have hcd3 : (c₃, d₃) = (j, ℓ) := by rw [← hjℓ', hq3]
            obtain ⟨hcd3_1, hcd3_2⟩ := Prod.mk.inj hcd3
            subst c₃; subst d₃
            simp [hij, hij.symm, hiℓ, hiℓ.symm] at hm
          · have hcd3 : (c₃, d₃) = (ℓ, j) := by rw [← hjℓ', hq3]
            obtain ⟨hcd3_1, hcd3_2⟩ := Prod.mk.inj hcd3
            subst c₃; subst d₃
            simp [hij, hij.symm, hiℓ, hiℓ.symm, hjℓ.symm] at hm
        · exact hok
      exact ⟨hdiag, hoff, hsame, hswap, htri⟩
    obtain ⟨h1_diag, h1_off, h1_same, h1_swap, h1_tri⟩ := hstep φ₁ hφ₁_j hp₁_diag
    have h1_all_or_none : (∀ f : F, ∀ i j : Fin k, (p₁ (f, i, j)).2 = (i, j)) ∨
        (∀ i j : Fin k, i ≠ j → (p₁ (1, i, j)).2 = (j, i)) := by
      by_cases hex : ∃ a b : Fin k, a ≠ b ∧ (p₁ (1, a, b)).2 = (b, a)
      · right
        obtain ⟨a, b, hab, hsw_ab⟩ := hex
        have hax : ∀ x : Fin k, x ≠ a → (p₁ (1, a, x)).2 = (x, a) := fun x hxa ↦ by
          by_cases hxb : x = b
          · exact hxb ▸ hsw_ab
          · exact h1_tri a b x hab hxa.symm (Ne.symm hxb) hsw_ab
        intro c d hcd
        by_cases hca : c = a
        · subst c; exact hax d hcd.symm
        · by_cases hda : d = a
          · subst d; exact (h1_swap a c (Ne.symm hca)).mp (hax c hca)
          · exact h1_tri c a d hca hcd (Ne.symm hda)
              ((h1_swap a c (Ne.symm hca)).mp (hax c hca))
      · left
        push Not at hex
        intro f i j
        by_cases hij : i = j
        · subst hij
          obtain ⟨g, hg⟩ := h1_diag f i
          rw [hg]
        · rw [h1_same f i j hij]
          exact (h1_off 1 i j hij).resolve_right (hex i j hij)
    let φ₂ : Equiv.Perm S' :=
      if h : ∀ i j : Fin k, i ≠ j → (p₁ (1, i, j)).2 = (j, i) then
        relTransposePerm hT.isRelRainbow * φ₁
      else φ₁
    have hφ₂_j : φ₂ ∈ algJAutGroup hT.isRelJordanConfig := by
      dsimp only [φ₂]
      split_ifs
      · exact (algJAutGroup hT.isRelJordanConfig).mul_mem
          (relTransposePerm_mem_algJAutGroup hT.isRelJordanConfig) hφ₁_j
      · exact hφ₁_j
    let p₂ : Equiv.Perm (F × Fin k × Fin k) := Equiv.permCongr e.symm φ₂
    have hp₂_apply : ∀ x, e (p₂ x) = φ₂ (e x) := fun x ↦ by
      dsimp only [p₂]; rw [Equiv.permCongr_apply, Equiv.symm_symm, e.apply_symm_apply]
    have hp₂_fix : ∀ f : F, ∀ i j : Fin k, (p₂ (f, i, j)).2 = (i, j) := by
      dsimp only [p₂, φ₂]
      split_ifs with hsw
      · intro f i j
        by_cases hij : i = j
        · subst hij
          obtain ⟨g, hg⟩ := h1_diag f i
          have h1 : φ₁ (e (f, i, i)) = e (g, i, i) := by rw [← hp₁_apply, hg]
          have h2 : (relTransposePerm hT.isRelRainbow * φ₁) (e (f, i, i)) = e (g⁻¹, i, i) := by
            change relTransposePerm hT.isRelRainbow (φ₁ (e (f, i, i))) = _
            rw [h1, he_tau]
          change (e.symm ((relTransposePerm hT.isRelRainbow * φ₁) (e (f, i, i)))).2 = (i, i)
          rw [h2, e.symm_apply_apply]
        · have hji : (p₁ (f, i, j)).2 = (j, i) := (h1_same f i j hij).trans (hsw i j hij)
          rcases hp1_eq : p₁ (f, i, j) with ⟨g, c, d⟩
          have hcd : (c, d) = (j, i) := by rw [← hji, hp1_eq]
          obtain ⟨hc, hd⟩ := Prod.mk.inj hcd
          subst c; subst d
          have h1 : φ₁ (e (f, i, j)) = e (g, j, i) := by rw [← hp₁_apply, hp1_eq]
          have h2 : (relTransposePerm hT.isRelRainbow * φ₁) (e (f, i, j)) = e (g⁻¹, i, j) := by
            change relTransposePerm hT.isRelRainbow (φ₁ (e (f, i, j))) = _
            rw [h1, he_tau]
          change (e.symm ((relTransposePerm hT.isRelRainbow * φ₁) (e (f, i, j)))).2 = (i, j)
          rw [h2, e.symm_apply_apply]
      · exact h1_all_or_none.resolve_right hsw
    have hp₂_diag1 : ∀ i : Fin k, p₂ (1, i, i) = (1, i, i) := by
      dsimp only [p₂, φ₂]
      split_ifs
      · intro i
        have h1 : φ₁ (e (1, i, i)) = e (1, i, i) := by rw [← hp₁_apply, hp₁_diag i]
        have h2 : (relTransposePerm hT.isRelRainbow * φ₁) (e (1, i, i)) = e (1, i, i) := by
          change relTransposePerm hT.isRelRainbow (φ₁ (e (1, i, i))) = _
          rw [h1, he_tau, inv_one]
        change e.symm ((relTransposePerm hT.isRelRainbow * φ₁) (e (1, i, i))) = (1, i, i)
        rw [h2, e.symm_apply_apply]
      · exact hp₁_diag
    let φMap : Fin k → Fin k → F → F := fun i j f ↦ (p₂ (f, i, j)).1
    have hp₂_eq : ∀ (f : F) (i j : Fin k), p₂ (f, i, j) = (φMap i j f, i, j) :=
      fun f i j ↦ Prod.ext rfl (hp₂_fix f i j)
    have hφMap_j : ∀ (f g h : F) (i j a b u v : Fin k),
        jordanIntersectionNumber (e (φMap i j f, i, j)).1 (e (φMap a b g, a, b)).1
            (e (φMap u v h, u, v)).1 =
          jordanIntersectionNumber (e (f, i, j)).1 (e (g, a, b)).1 (e (h, u, v)).1 :=
      fun f g h i j a b u v ↦ by
        have hm : ∀ f' i' j', e (φMap i' j' f', i', j') = φ₂ (e (f', i', j')) :=
          fun f' i' j' ↦ by rw [← hp₂_eq f' i' j', hp₂_apply]
        rw [hm, hm, hm]
        exact hφ₂_j (e (f, i, j)) (e (g, a, b)) (e (h, u, v))
    have hφMap_one : ∀ i : Fin k, φMap i i 1 = 1 := fun i ↦ by
      simp [φMap, hp₂_diag1 i]
    have hφMap_bij : ∀ i j : Fin k, Function.Bijective (φMap i j) := fun i j ↦
      Finite.injective_iff_bijective.mp fun f₁ f₂ heq ↦ by
        have hpeq : p₂ (f₁, i, j) = p₂ (f₂, i, j) := by
          rw [hp₂_eq, hp₂_eq, heq]
        exact (Prod.mk.inj (p₂.injective hpeq)).1
    have hφMap_eq1 : ∀ {i j : Fin k}, i ≠ j → ∀ f h : F,
        φMap i i (f * h) = φMap i j f * φMap j i h := fun {i j} hij f h ↦ by
      have hm := hφMap_j f h (f * h) i j j i i i
      rw [he_jNum, he_jNum] at hm
      have h1 : (if i = i ∧ j = j ∧ i = i ∧ φMap i i (f * h) = φMap i j f * φMap j i h then 1
          else 0) = 1 := by
        simpa [hij, hij.symm] using hm
      by_contra hne
      simp [hne] at h1
    have hφMap_eq2 : ∀ {i j : Fin k}, i ≠ j → ∀ f h : F,
        φMap j j (h * f) = φMap j i h * φMap i j f := fun {i j} hij f h ↦ by
      have hm := hφMap_j f h (h * f) i j j i j j
      rw [he_jNum, he_jNum] at hm
      have h1 : (if j = j ∧ i = i ∧ j = j ∧ φMap j j (h * f) = φMap j i h * φMap i j f then 1
          else 0) = 1 := by
        simpa [hij, hij.symm] using hm
      by_contra hne
      simp [hne] at h1
    have hφMap_mul : ∀ i : Fin k, ∀ f h : F, φMap i i (f * h) = φMap i i f * φMap i i h := by
      intro i f h
      have hj_ex : ∃ j : Fin k, i ≠ j := by
        by_contra! hall
        have hcard : Fintype.card (Fin k) ≤ 1 :=
          Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).symm.trans (hall b)
        rw [Fintype.card_fin] at hcard
        omega
      obtain ⟨j, hij⟩ := hj_ex
      have h11 := hφMap_eq1 hij 1 1
      rw [mul_one, hφMap_one i] at h11
      have hinv1 : (φMap j i 1)⁻¹ = φMap i j 1 :=
        (eq_inv_of_mul_eq_one_left h11.symm).symm
      have hf1 : φMap j i h = (φMap i j 1)⁻¹ * φMap i i h := by
        have h1 := hφMap_eq1 hij 1 h
        rw [one_mul] at h1
        exact eq_inv_mul_of_mul_eq h1.symm
      have hh1 : φMap i j f = φMap i i f * φMap i j 1 := by
        have h1 := hφMap_eq1 hij f 1
        rw [mul_one] at h1
        exact (eq_mul_inv_of_mul_eq h1.symm).trans (by rw [hinv1])
      calc φMap i i (f * h) = φMap i j f * φMap j i h := hφMap_eq1 hij f h
        _ = (φMap i i f * φMap i j 1) * ((φMap i j 1)⁻¹ * φMap i i h) := by rw [hh1, hf1]
        _ = φMap i i f * φMap i i h := by simp [mul_assoc]
    let i₀ : Fin k := ⟨0, hk⟩
    let α : F ≃* F :=
      { toEquiv := Equiv.ofBijective (φMap i₀ i₀) (hφMap_bij i₀ i₀)
        map_mul' := hφMap_mul i₀ }
    let φ₃ : Equiv.Perm S' := (groupAutPerm α)⁻¹ * φ₂
    let p₃ : Equiv.Perm (F × Fin k × Fin k) := Equiv.permCongr e.symm φ₃
    have hp₃_apply : ∀ x, e (p₃ x) = φ₃ (e x) := fun x ↦ by
      dsimp only [p₃]; rw [Equiv.permCongr_apply, Equiv.symm_symm, e.apply_symm_apply]
    let ψMap : Fin k → Fin k → F → F := fun i j f ↦ α.symm (φMap i j f)
    have hp₃_eq : ∀ (f : F) (i j : Fin k), p₃ (f, i, j) = (ψMap i j f, i, j) := fun f i j ↦ by
      have h1 : φ₂ (e (f, i, j)) = e (φMap i j f, i, j) := by
        rw [← hp₂_apply, hp₂_eq f i j]
      have h2 : (groupAutPerm α) (e (ψMap i j f, i, j)) = e (φMap i j f, i, j) := by
        dsimp only [groupAutPerm]
        rw [Equiv.permCongr_apply, e.symm_apply_apply]
        change e (α (α.symm (φMap i j f)), i, j) = _
        rw [α.apply_symm_apply]
      have h3 : φ₃ (e (f, i, j)) = e (ψMap i j f, i, j) := by
        dsimp only [φ₃]
        rw [Equiv.Perm.mul_apply, h1, ← h2, ← Equiv.Perm.mul_apply, inv_mul_cancel,
          Equiv.Perm.one_apply]
      change e.symm (φ₃ (e (f, i, j))) = _
      rw [h3, e.symm_apply_apply]
    have hψMap_i₀ : ∀ f : F, ψMap i₀ i₀ f = f := fun f ↦ α.symm_apply_apply f
    have hψMap_one : ∀ i : Fin k, ψMap i i 1 = 1 := fun i ↦ by
      simp [ψMap, hφMap_one i]
    have hψMap_eq1 : ∀ {i j : Fin k}, i ≠ j → ∀ f h : F,
        ψMap i i (f * h) = ψMap i j f * ψMap j i h := fun {i j} hij f h ↦ by
      simp only [ψMap, ← map_mul α.symm, hφMap_eq1 hij f h]
    have hψMap_eq2 : ∀ {i j : Fin k}, i ≠ j → ∀ f h : F,
        ψMap j j (h * f) = ψMap j i h * ψMap i j f := fun {i j} hij f h ↦ by
      simp only [ψMap, ← map_mul α.symm, hφMap_eq2 hij f h]
    have hφ₃_j : φ₃ ∈ algJAutGroup hT.isRelJordanConfig :=
      (algJAutGroup hT.isRelJordanConfig).mul_mem
        ((algJAutGroup hT.isRelJordanConfig).inv_mem
          (algAutGroup_le_algJAutGroup hT (hgroupAutPerm_mem α)))
        hφ₂_j
    have hψMap_j : ∀ (f g h : F) (i j a b u v : Fin k),
        jordanIntersectionNumber (e (ψMap i j f, i, j)).1 (e (ψMap a b g, a, b)).1
            (e (ψMap u v h, u, v)).1 =
          jordanIntersectionNumber (e (f, i, j)).1 (e (g, a, b)).1 (e (h, u, v)).1 :=
      fun f g h i j a b u v ↦ by
        have hm : ∀ f' i' j', e (ψMap i' j' f', i', j') = φ₃ (e (f', i', j')) :=
          fun f' i' j' ↦ by rw [← hp₃_eq f' i' j', hp₃_apply]
        rw [hm, hm, hm]
        exact hφ₃_j (e (f, i, j)) (e (g, a, b)) (e (h, u, v))
    let a : Fin k → F := fun j ↦ ψMap i₀ j 1
    have ha_i₀ : a i₀ = 1 := by simp [a, hψMap_i₀]
    have ha_inv : ∀ {i j : Fin k}, i ≠ j → (ψMap j i 1)⁻¹ = ψMap i j 1 := fun {i j} hij ↦ by
      have h1 := hψMap_eq1 hij 1 1
      rw [mul_one, hψMap_one i] at h1
      exact (eq_inv_of_mul_eq_one_left h1.symm).symm
    have hψMap_diag : ∀ j : Fin k, ∀ h : F, ψMap j j h = (a j)⁻¹ * h * a j := fun j h ↦ by
      by_cases hj : i₀ = j
      · subst hj; simp [ha_i₀, hψMap_i₀]
      · have h1 := hψMap_eq1 hj 1 h
        rw [one_mul, hψMap_i₀] at h1
        have hji : ψMap j i₀ h = (a j)⁻¹ * h := eq_inv_mul_of_mul_eq h1.symm
        have h2 := hψMap_eq2 hj 1 h
        rw [mul_one] at h2
        rw [h2, hji]
    have hψMap_one_ij : ∀ {i j : Fin k}, i ≠ j → (ψMap j i 1)⁻¹ = (a i)⁻¹ * a j :=
      fun {i j} hij ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [a, ha_i₀, ha_inv hij]
        · by_cases hj : j = i₀
          · subst hj; simp [a, ha_i₀]
          · have hm := hψMap_j 1 1 1 j i₀ i₀ i j i
            rw [he_jNum, he_jNum] at hm
            have h1 : (if j = j ∧ i₀ = i₀ ∧ i = i ∧ ψMap j i 1 = ψMap j i₀ 1 * ψMap i₀ i 1 then 1
                else 0) = 1 := by
              simpa [hij, hij.symm, hi, hj, Ne.symm hj] using hm
            have heq_mul : ψMap j i 1 = ψMap j i₀ 1 * ψMap i₀ i 1 := by
              by_contra hne
              simp [hne] at h1
            have hji₀ : ψMap j i₀ 1 = (a j)⁻¹ := (ha_inv hj).symm
            rw [heq_mul, hji₀, mul_inv_rev, inv_inv]
    have hψMap_all : ∀ (i j : Fin k) (f : F), ψMap i j f = (a i)⁻¹ * f * a j := fun i j f ↦ by
      by_cases hij : i = j
      · subst hij; exact hψMap_diag i f
      · have h1 := hψMap_eq1 hij f 1
        rw [mul_one, hψMap_diag i f] at h1
        rw [eq_mul_inv_of_mul_eq h1.symm, hψMap_one_ij hij, mul_assoc, mul_inv_cancel_left]
    have hφ₃_eq : φ₃ = diagMulAut a := by
      ext s : 1
      obtain ⟨⟨f, i, j⟩, rfl⟩ := e.surjective s
      have h1 : φ₃ (e (f, i, j)) = e (ψMap i j f, i, j) := by
        rw [← hp₃_eq f i j, hp₃_apply]
      rw [h1, hψMap_all i j f]
      dsimp only [diagMulAut]
      rw [Equiv.permCongr_apply, e.symm_apply_apply]
      rfl
    have hφ₃_tot : φ₃ ∈ algTotalAutGroup hT := by
      rw [hφ₃_eq]
      exact algAutGroup_le_algTotalAutGroup hT (hdiagMulAut_mem a)
    have hφ₂_tot : φ₂ ∈ algTotalAutGroup hT := by
      have hgrp := (algTotalAutGroup hT).mul_mem
        (algAutGroup_le_algTotalAutGroup hT (hgroupAutPerm_mem α)) hφ₃_tot
      have hφ₂_eq : φ₂ = groupAutPerm α * φ₃ := by
        dsimp only [φ₃]
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      exact hφ₂_eq ▸ hgrp
    have hφ₁_tot : φ₁ ∈ algTotalAutGroup hT := by
      dsimp only [φ₂] at hφ₂_tot
      split_ifs at hφ₂_tot
      · have hgrp := (algTotalAutGroup hT).mul_mem
          (relTransposePerm_mem_algTotalAutGroup hT) hφ₂_tot
        rwa [← mul_assoc, relTransposePerm_mul_self, one_mul] at hgrp
      · exact hφ₂_tot
    have hgrp := (algTotalAutGroup hT).mul_mem
      (algAutGroup_le_algTotalAutGroup hT (hpermOfFiber_mem π)) hφ₁_tot
    have hφ_eq : φ = permOfFiber π * φ₁ := by
      dsimp only [φ₁]
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    exact hφ_eq ▸ hgrp

end TensorJAut

section MainProp

/-- **Proposition (L936(b))** (`jaut`): Let $\mathfrak{C} = (\Omega, C)$ be the $2$-orbit
configuration of a semiregular subgroup $H \le \mathrm{Sym}(\Omega)$ on a finite set $\Omega$.
Then $\mathsf{JAut}(\mathfrak{C}) = \mathsf{TAut}(\mathfrak{C})$. -/
theorem prop_L936_b {Ω : Type*} [Finite Ω] (H : Subgroup (Equiv.Perm Ω))
    (hsemi : ∀ (h : H) (x : Ω), h • x = x → h = 1) :
    algJAutGroup (isRelCoherentConfig_orbitalRelSet H Ω).isRelJordanConfig =
      algTotalAutGroup (isRelCoherentConfig_orbitalRelSet H Ω) := by
  let C := orbitalRelSet H Ω
  let hC := isRelCoherentConfig_orbitalRelSet H Ω
  rcases isEmpty_or_nonempty Ω with hemp | hne
  · refine le_antisymm ?_ (algTotalAutGroup_le_algJAutGroup hC)
    intro φ _
    left
    intro u
    obtain ⟨⟨x, _⟩, _⟩ := hC.isRelRainbow.nonempty u.2
    exact hemp.elim x
  · obtain ⟨ω₀⟩ := hne
    obtain ⟨hC₁_cfg, hC₁_hom, hC₁_thin, ⟨iso⟩⟩ := prop_L936_a H hsemi ω₀
    let Ω₁ := MulAction.orbit H ω₀
    have hne₁ : Nonempty Ω₁ := ⟨⟨ω₀, MulAction.mem_orbit_self ω₀⟩⟩
    let k := Nat.card (Quotient (MulAction.orbitRel H Ω))
    have hk : 0 < k := by
      have : Nonempty (Quotient (MulAction.orbitRel H Ω)) := ⟨Quotient.mk _ ω₀⟩
      exact Nat.card_pos
    let S' := relTensorSet (restrictRelSet Ω₁ C) (discreteRelRainbow (Fin k))
    have hT : IsRelCoherentConfig S' := iso.isRelCoherentConfig_iff.mp hC
    exact relRainbowIso_algJAutGroup_le_algTotalAutGroup iso (hC := hC) (hC' := hT)
      (algJAutGroup_tensor_eq_algTotalAutGroup hC₁_cfg hC₁_hom hC₁_thin hk hT)

end MainProp

end Papers.arxiv_2509_04068
