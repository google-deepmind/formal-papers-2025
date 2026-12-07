module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Shi, Fanjie Xu, Na Li, "On an
   extension of Shlyk's theorem", arXiv:2506.02885, https://arxiv.org/abs/2506.02885v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Frattini

/-!
# Maximal-Subgroup and Sylow-Normalizer Intersections

This module defines the five canonical subgroup intersections studied by Jiangtao Shi, Fanjie Xu,
and Na Li in *"On an extension of Shlyk's theorem"* (`arXiv:2506.02885v2`), together with their
membership and lattice-order characterizations, isomorphism invariance, characteristic and normal
subgroup instances, the non-normality of maximal subgroups containing a Sylow normalizer in finite
groups, and the chain of subgroup inclusions relating these intersections to the Frattini subgroup
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_02885.nonNormalMaximalInf`: intersection of all non-normal maximal subgroups
  of $G$.
* `Papers.arxiv_2506_02885.nonNilpotentMaximalInf`: intersection of all non-nilpotent maximal
  subgroups of $G$.
* `Papers.arxiv_2506_02885.shlykInf`: intersection of all non-normal non-nilpotent maximal
  subgroups of $G$.
* `Papers.arxiv_2506_02885.sylowNormalizerMaximalInf`: intersection of all non-nilpotent maximal
  subgroups of $G$ containing the normalizer of some Sylow subgroup of $G$.
* `Papers.arxiv_2506_02885.nonNormalSylowNormalizerInf`: intersection of the normalizers of all
  non-normal Sylow subgroups of $G$.
* `Papers.arxiv_2506_02885.map_nonNormalMaximalInf`,
  `Papers.arxiv_2506_02885.map_nonNilpotentMaximalInf`,
  `Papers.arxiv_2506_02885.map_shlykInf`,
  `Papers.arxiv_2506_02885.map_sylowNormalizerMaximalInf`,
  `Papers.arxiv_2506_02885.map_nonNormalSylowNormalizerInf`: transport of the five intersections
  along group isomorphisms `G ≃* G'`, yielding `Characteristic` and `Normal` instances.
* `Papers.arxiv_2506_02885.not_normal_of_isCoatom_of_sylow_normalizer_le`: every maximal subgroup
  of a finite group $G$ containing the normalizer of some Sylow subgroup is non-normal in $G$.
* `Papers.arxiv_2506_02885.frattini_le_nonNormalMaximalInf`,
  `Papers.arxiv_2506_02885.frattini_le_nonNilpotentMaximalInf`,
  `Papers.arxiv_2506_02885.nonNormalMaximalInf_le_shlykInf`,
  `Papers.arxiv_2506_02885.nonNilpotentMaximalInf_le_shlykInf`,
  `Papers.arxiv_2506_02885.shlykInf_le_sylowNormalizerMaximalInf`: lattice inclusions among the
  maximal-subgroup intersections and `frattini G`.

## Source correspondence

* `On_an_extension_of_Shlyk__theorem.tex`:
  - Section 1, lines 101–122: `nonNormalMaximalInf`, `nonNilpotentMaximalInf`, `shlykInf`,
    `frattini_le_nonNormalMaximalInf`, `frattini_le_nonNilpotentMaximalInf`,
    `nonNormalMaximalInf_le_shlykInf`, `nonNilpotentMaximalInf_le_shlykInf`.
  - Section 1, lines 124–129, and Section 2, lines 141–142:
    `not_normal_of_isCoatom_of_sylow_normalizer_le`, `sylowNormalizerMaximalInf`,
    `shlykInf_le_sylowNormalizerMaximalInf`, `instNormalSylowNormalizerMaximalInf`.
  - Section 1, line 133, and Section 3, line 179:
    `nonNormalSylowNormalizerInf`, `instNormalNonNormalSylowNormalizerInf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02885

section Defs

variable (G : Type*) [Group G]

/-- The intersection of all non-normal maximal subgroups of a group $G$. -/
def nonNormalMaximalInf : Subgroup G :=
  sInf {M : Subgroup G | IsCoatom M ∧ ¬ M.Normal}

/-- Definitional expansion of `nonNormalMaximalInf`. -/
theorem nonNormalMaximalInf_def :
    nonNormalMaximalInf G = sInf {M : Subgroup G | IsCoatom M ∧ ¬ M.Normal} := by
  rfl

/-- The intersection of all non-nilpotent maximal subgroups of a group $G$. -/
def nonNilpotentMaximalInf : Subgroup G :=
  sInf {M : Subgroup G | IsCoatom M ∧ ¬ Group.IsNilpotent M}

/-- Definitional expansion of `nonNilpotentMaximalInf`. -/
theorem nonNilpotentMaximalInf_def :
    nonNilpotentMaximalInf G = sInf {M : Subgroup G | IsCoatom M ∧ ¬ Group.IsNilpotent M} := by
  rfl

/-- The intersection of all non-normal non-nilpotent maximal subgroups of a group $G$. -/
def shlykInf : Subgroup G :=
  sInf {M : Subgroup G | IsCoatom M ∧ ¬ M.Normal ∧ ¬ Group.IsNilpotent M}

/-- Definitional expansion of `shlykInf`. -/
theorem shlykInf_def :
    shlykInf G = sInf {M : Subgroup G | IsCoatom M ∧ ¬ M.Normal ∧ ¬ Group.IsNilpotent M} := by
  rfl

/-- The intersection of all non-nilpotent maximal subgroups of a group $G$ containing the
normalizer of some Sylow subgroup of $G$. -/
def sylowNormalizerMaximalInf : Subgroup G :=
  sInf {M : Subgroup G | IsCoatom M ∧ ¬ Group.IsNilpotent M ∧
    ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), Subgroup.normalizer (P : Set G) ≤ M}

/-- Definitional expansion of `sylowNormalizerMaximalInf`. -/
theorem sylowNormalizerMaximalInf_def :
    sylowNormalizerMaximalInf G =
      sInf {M : Subgroup G | IsCoatom M ∧ ¬ Group.IsNilpotent M ∧
        ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), Subgroup.normalizer (P : Set G) ≤ M} := by
  rfl

/-- The intersection of the normalizers of all non-normal Sylow subgroups of a group $G$. -/
def nonNormalSylowNormalizerInf : Subgroup G :=
  sInf {N : Subgroup G |
    ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G),
      ¬ (P : Subgroup G).Normal ∧ N = Subgroup.normalizer (P : Set G)}

/-- Definitional expansion of `nonNormalSylowNormalizerInf`. -/
theorem nonNormalSylowNormalizerInf_def :
    nonNormalSylowNormalizerInf G =
      sInf {N : Subgroup G |
        ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G),
          ¬ (P : Subgroup G).Normal ∧ N = Subgroup.normalizer (P : Set G)} := by
  rfl

end Defs

section BasicAPI

variable {G G' : Type*} [Group G] [Group G']

@[simp, grind =]
theorem mem_nonNormalMaximalInf_iff {x : G} :
    x ∈ nonNormalMaximalInf G ↔ ∀ M : Subgroup G, IsCoatom M → ¬ M.Normal → x ∈ M := by
  simp [nonNormalMaximalInf_def, Subgroup.mem_sInf]

@[simp, grind =]
theorem le_nonNormalMaximalInf_iff {H : Subgroup G} :
    H ≤ nonNormalMaximalInf G ↔ ∀ M : Subgroup G, IsCoatom M → ¬ M.Normal → H ≤ M := by
  simp [nonNormalMaximalInf_def, le_sInf_iff]

/-- Every non-normal maximal subgroup $M$ of $G$ contains `nonNormalMaximalInf G`. -/
theorem nonNormalMaximalInf_le {M : Subgroup G} (hM : IsCoatom M) (hn : ¬ M.Normal) :
    nonNormalMaximalInf G ≤ M :=
  sInf_le ⟨hM, hn⟩

@[simp, grind =]
theorem mem_nonNilpotentMaximalInf_iff {x : G} :
    x ∈ nonNilpotentMaximalInf G ↔
      ∀ M : Subgroup G, IsCoatom M → ¬ Group.IsNilpotent M → x ∈ M := by
  simp [nonNilpotentMaximalInf_def, Subgroup.mem_sInf]

@[simp, grind =]
theorem le_nonNilpotentMaximalInf_iff {H : Subgroup G} :
    H ≤ nonNilpotentMaximalInf G ↔
      ∀ M : Subgroup G, IsCoatom M → ¬ Group.IsNilpotent M → H ≤ M := by
  simp [nonNilpotentMaximalInf_def, le_sInf_iff]

/-- Every non-nilpotent maximal subgroup $M$ of $G$ contains `nonNilpotentMaximalInf G`. -/
theorem nonNilpotentMaximalInf_le {M : Subgroup G} (hM : IsCoatom M)
    (hnil : ¬ Group.IsNilpotent M) :
    nonNilpotentMaximalInf G ≤ M :=
  sInf_le ⟨hM, hnil⟩

@[simp, grind =]
theorem mem_shlykInf_iff {x : G} :
    x ∈ shlykInf G ↔
      ∀ M : Subgroup G, IsCoatom M → ¬ M.Normal → ¬ Group.IsNilpotent M → x ∈ M := by
  simp [shlykInf_def, Subgroup.mem_sInf]

@[simp, grind =]
theorem le_shlykInf_iff {H : Subgroup G} :
    H ≤ shlykInf G ↔
      ∀ M : Subgroup G, IsCoatom M → ¬ M.Normal → ¬ Group.IsNilpotent M → H ≤ M := by
  simp [shlykInf_def, le_sInf_iff]

/-- Every non-normal non-nilpotent maximal subgroup $M$ of $G$ contains `shlykInf G`. -/
theorem shlykInf_le {M : Subgroup G} (hM : IsCoatom M) (hn : ¬ M.Normal)
    (hnil : ¬ Group.IsNilpotent M) :
    shlykInf G ≤ M :=
  sInf_le ⟨hM, hn, hnil⟩

@[simp, grind =]
theorem mem_sylowNormalizerMaximalInf_iff {x : G} :
    x ∈ sylowNormalizerMaximalInf G ↔
      ∀ (M : Subgroup G), IsCoatom M → ¬ Group.IsNilpotent M →
        ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G),
          Subgroup.normalizer (P : Set G) ≤ M → x ∈ M := by
  rw [sylowNormalizerMaximalInf_def, Subgroup.mem_sInf]
  refine ⟨fun h M hM hnil p hp P hPM ↦ h M ⟨hM, hnil, p, hp, P, hPM⟩, ?_⟩
  rintro h M ⟨hM, hnil, p, hp, P, hPM⟩
  exact @h M hM hnil p hp P hPM

@[simp, grind =]
theorem le_sylowNormalizerMaximalInf_iff {H : Subgroup G} :
    H ≤ sylowNormalizerMaximalInf G ↔
      ∀ (M : Subgroup G), IsCoatom M → ¬ Group.IsNilpotent M →
        ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G),
          Subgroup.normalizer (P : Set G) ≤ M → H ≤ M := by
  rw [sylowNormalizerMaximalInf_def, le_sInf_iff]
  refine ⟨fun h M hM hnil p hp P hPM ↦ h M ⟨hM, hnil, p, hp, P, hPM⟩, ?_⟩
  rintro h M ⟨hM, hnil, p, hp, P, hPM⟩
  exact @h M hM hnil p hp P hPM

/-- Every non-nilpotent maximal subgroup $M$ of $G$ containing the normalizer of a Sylow subgroup
contains `sylowNormalizerMaximalInf G`. -/
theorem sylowNormalizerMaximalInf_le {M : Subgroup G} (hM : IsCoatom M)
    (hnil : ¬ Group.IsNilpotent M) {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (hPM : Subgroup.normalizer (P : Set G) ≤ M) :
    sylowNormalizerMaximalInf G ≤ M :=
  sInf_le ⟨hM, hnil, p, hp, P, hPM⟩

@[simp, grind =]
theorem mem_nonNormalSylowNormalizerInf_iff {x : G} :
    x ∈ nonNormalSylowNormalizerInf G ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G),
        ¬ (P : Subgroup G).Normal → x ∈ Subgroup.normalizer (P : Set G) := by
  rw [nonNormalSylowNormalizerInf_def, Subgroup.mem_sInf]
  refine ⟨fun h p hp P hP ↦ h _ ⟨p, hp, P, hP, rfl⟩, ?_⟩
  rintro h _ ⟨p, hp, P, hP, rfl⟩
  exact @h p hp P hP

@[simp, grind =]
theorem le_nonNormalSylowNormalizerInf_iff {H : Subgroup G} :
    H ≤ nonNormalSylowNormalizerInf G ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G),
        ¬ (P : Subgroup G).Normal → H ≤ Subgroup.normalizer (P : Set G) := by
  rw [nonNormalSylowNormalizerInf_def, le_sInf_iff]
  refine ⟨fun h p hp P hP ↦ h _ ⟨p, hp, P, hP, rfl⟩, ?_⟩
  rintro h _ ⟨p, hp, P, hP, rfl⟩
  exact @h p hp P hP

/-- For every non-normal Sylow $p$-subgroup $P$ of $G$, `nonNormalSylowNormalizerInf G` is
contained in $N_G(P)$. -/
theorem nonNormalSylowNormalizerInf_le {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (hP : ¬ (P : Subgroup G).Normal) :
    nonNormalSylowNormalizerInf G ≤ Subgroup.normalizer (P : Set G) :=
  sInf_le ⟨p, hp, P, hP, rfl⟩

/-! ### Transport along group isomorphisms, characteristicity, and normality -/

private lemma comap_mulEquiv_eq_map_symm (e : G ≃* G') (H' : Subgroup G') :
    H'.comap (e : G →* G') = H'.map (e.symm : G' →* G) := by
  ext x
  simp only [Subgroup.mem_comap, Subgroup.mem_map]
  exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, by rintro ⟨y, hy, rfl⟩; simpa⟩

private def sylowComapMulEquiv (e : G ≃* G') {p : ℕ} (P' : Sylow p G') : Sylow p G :=
  P'.comapOfInjective (e : G →* G') e.injective
    (by rw [MonoidHom.range_eq_top.mpr e.surjective]; exact le_top)

private lemma coe_sylowComapMulEquiv (e : G ≃* G') {p : ℕ} (P' : Sylow p G') :
    (sylowComapMulEquiv e P' : Subgroup G) = (P' : Subgroup G').map (e.symm : G' →* G) := by
  rw [sylowComapMulEquiv, Sylow.coe_comapOfInjective, comap_mulEquiv_eq_map_symm]

private lemma map_eq_of_map_le {A : Subgroup G} {B : Subgroup G'} (e : G ≃* G')
    (h1 : A.map (e : G →* G') ≤ B) (h2 : B.map (e.symm : G' →* G) ≤ A) :
    A.map (e : G →* G') = B := by
  refine le_antisymm h1 ?_
  calc B = (B.map (e.symm : G' →* G)).map (e : G →* G') := by simp [Subgroup.map_map]
    _ ≤ A.map (e : G →* G') := Subgroup.map_mono h2

private lemma map_nonNormalMaximalInf_le (f : G ≃* G') :
    (nonNormalMaximalInf G).map (f : G →* G') ≤ nonNormalMaximalInf G' := by
  rw [le_nonNormalMaximalInf_iff]
  intro M' hM' hn'
  have hM : IsCoatom (M'.map (f.symm : G' →* G)) := (f.symm.mapSubgroup.isCoatom_iff M').mpr hM'
  have hn : ¬ (M'.map (f.symm : G' →* G)).Normal := mt f.symm.normal_map_iff.mp hn'
  calc (nonNormalMaximalInf G).map (f : G →* G')
      ≤ (M'.map (f.symm : G' →* G)).map (f : G →* G') :=
        Subgroup.map_mono (nonNormalMaximalInf_le hM hn)
    _ = M' := by simp [Subgroup.map_map]

/-- Group isomorphisms preserve `nonNormalMaximalInf`. -/
@[simp, grind =]
theorem map_nonNormalMaximalInf (e : G ≃* G') :
    (nonNormalMaximalInf G).map (e : G →* G') = nonNormalMaximalInf G' :=
  map_eq_of_map_le e (map_nonNormalMaximalInf_le e) (map_nonNormalMaximalInf_le e.symm)

/-- `nonNormalMaximalInf G` is a characteristic subgroup of $G$. -/
instance instCharacteristicNonNormalMaximalInf : (nonNormalMaximalInf G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr map_nonNormalMaximalInf

/-- `nonNormalMaximalInf G` is a normal subgroup of $G$. -/
instance instNormalNonNormalMaximalInf : (nonNormalMaximalInf G).Normal :=
  Subgroup.normal_of_characteristic _

private lemma map_nonNilpotentMaximalInf_le (f : G ≃* G') :
    (nonNilpotentMaximalInf G).map (f : G →* G') ≤ nonNilpotentMaximalInf G' := by
  rw [le_nonNilpotentMaximalInf_iff]
  intro M' hM' hnil'
  have hM : IsCoatom (M'.map (f.symm : G' →* G)) := (f.symm.mapSubgroup.isCoatom_iff M').mpr hM'
  have hnil : ¬ Group.IsNilpotent ↥(M'.map (f.symm : G' →* G)) :=
    mt (Group.isNilpotent_congr (f.symm.subgroupMap M')).mpr hnil'
  calc (nonNilpotentMaximalInf G).map (f : G →* G')
      ≤ (M'.map (f.symm : G' →* G)).map (f : G →* G') :=
        Subgroup.map_mono (nonNilpotentMaximalInf_le hM hnil)
    _ = M' := by simp [Subgroup.map_map]

/-- Group isomorphisms preserve `nonNilpotentMaximalInf`. -/
@[simp, grind =]
theorem map_nonNilpotentMaximalInf (e : G ≃* G') :
    (nonNilpotentMaximalInf G).map (e : G →* G') = nonNilpotentMaximalInf G' :=
  map_eq_of_map_le e (map_nonNilpotentMaximalInf_le e) (map_nonNilpotentMaximalInf_le e.symm)

/-- `nonNilpotentMaximalInf G` is a characteristic subgroup of $G$. -/
instance instCharacteristicNonNilpotentMaximalInf : (nonNilpotentMaximalInf G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr map_nonNilpotentMaximalInf

/-- `nonNilpotentMaximalInf G` is a normal subgroup of $G$. -/
instance instNormalNonNilpotentMaximalInf : (nonNilpotentMaximalInf G).Normal :=
  Subgroup.normal_of_characteristic _

private lemma map_shlykInf_le (f : G ≃* G') :
    (shlykInf G).map (f : G →* G') ≤ shlykInf G' := by
  rw [le_shlykInf_iff]
  intro M' hM' hn' hnil'
  have hM : IsCoatom (M'.map (f.symm : G' →* G)) := (f.symm.mapSubgroup.isCoatom_iff M').mpr hM'
  have hn : ¬ (M'.map (f.symm : G' →* G)).Normal := mt f.symm.normal_map_iff.mp hn'
  have hnil : ¬ Group.IsNilpotent ↥(M'.map (f.symm : G' →* G)) :=
    mt (Group.isNilpotent_congr (f.symm.subgroupMap M')).mpr hnil'
  calc (shlykInf G).map (f : G →* G')
      ≤ (M'.map (f.symm : G' →* G)).map (f : G →* G') :=
        Subgroup.map_mono (shlykInf_le hM hn hnil)
    _ = M' := by simp [Subgroup.map_map]

/-- Group isomorphisms preserve `shlykInf`. -/
@[simp, grind =]
theorem map_shlykInf (e : G ≃* G') :
    (shlykInf G).map (e : G →* G') = shlykInf G' :=
  map_eq_of_map_le e (map_shlykInf_le e) (map_shlykInf_le e.symm)

/-- `shlykInf G` is a characteristic subgroup of $G$. -/
instance instCharacteristicShlykInf : (shlykInf G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr map_shlykInf

/-- `shlykInf G` is a normal subgroup of $G$. -/
instance instNormalShlykInf : (shlykInf G).Normal :=
  Subgroup.normal_of_characteristic _

private lemma map_sylowNormalizerMaximalInf_le (f : G ≃* G') :
    (sylowNormalizerMaximalInf G).map (f : G →* G') ≤ sylowNormalizerMaximalInf G' := by
  rw [le_sylowNormalizerMaximalInf_iff]
  intro M' hM' hnil' p hp P' hPM'
  let M := M'.map (f.symm : G' →* G)
  have hM : IsCoatom M := (f.symm.mapSubgroup.isCoatom_iff M').mpr hM'
  have hnil : ¬ Group.IsNilpotent M :=
    mt (Group.isNilpotent_congr (f.symm.subgroupMap M')).mpr hnil'
  let P := sylowComapMulEquiv f P'
  have hPM : Subgroup.normalizer (P : Set G) ≤ M := by
    rw [← P.coe_coe, coe_sylowComapMulEquiv,
      ← Subgroup.map_normalizer_eq_of_bijective (P' : Subgroup G') f.symm.bijective]
    exact Subgroup.map_mono hPM'
  calc (sylowNormalizerMaximalInf G).map (f : G →* G')
      ≤ M.map (f : G →* G') := Subgroup.map_mono (sylowNormalizerMaximalInf_le hM hnil P hPM)
    _ = M' := by simp [M, Subgroup.map_map]

/-- Group isomorphisms preserve `sylowNormalizerMaximalInf`. -/
@[simp, grind =]
theorem map_sylowNormalizerMaximalInf (e : G ≃* G') :
    (sylowNormalizerMaximalInf G).map (e : G →* G') = sylowNormalizerMaximalInf G' :=
  map_eq_of_map_le e (map_sylowNormalizerMaximalInf_le e)
    (map_sylowNormalizerMaximalInf_le e.symm)

/-- `sylowNormalizerMaximalInf G` is a characteristic subgroup of $G$. -/
instance instCharacteristicSylowNormalizerMaximalInf :
    (sylowNormalizerMaximalInf G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr map_sylowNormalizerMaximalInf

/-- `sylowNormalizerMaximalInf G` is a normal subgroup of $G$. -/
instance instNormalSylowNormalizerMaximalInf : (sylowNormalizerMaximalInf G).Normal :=
  Subgroup.normal_of_characteristic _

private lemma map_nonNormalSylowNormalizerInf_le (f : G ≃* G') :
    (nonNormalSylowNormalizerInf G).map (f : G →* G') ≤ nonNormalSylowNormalizerInf G' := by
  rw [le_nonNormalSylowNormalizerInf_iff]
  intro p hp P' hP'
  let P := sylowComapMulEquiv f P'
  have hP : ¬ (P : Subgroup G).Normal := by
    rw [coe_sylowComapMulEquiv]
    exact mt f.symm.normal_map_iff.mp hP'
  calc (nonNormalSylowNormalizerInf G).map (f : G →* G')
      ≤ (Subgroup.normalizer (P : Set G)).map (f : G →* G') :=
        Subgroup.map_mono (nonNormalSylowNormalizerInf_le P hP)
    _ = Subgroup.normalizer (P' : Set G') := by
        rw [← P.coe_coe, coe_sylowComapMulEquiv,
          ← Subgroup.map_normalizer_eq_of_bijective (P' : Subgroup G') f.symm.bijective]
        simp [Subgroup.map_map]

/-- Group isomorphisms preserve `nonNormalSylowNormalizerInf`. -/
@[simp, grind =]
theorem map_nonNormalSylowNormalizerInf (e : G ≃* G') :
    (nonNormalSylowNormalizerInf G).map (e : G →* G') = nonNormalSylowNormalizerInf G' :=
  map_eq_of_map_le e (map_nonNormalSylowNormalizerInf_le e)
    (map_nonNormalSylowNormalizerInf_le e.symm)

/-- `nonNormalSylowNormalizerInf G` is a characteristic subgroup of $G$. -/
instance instCharacteristicNonNormalSylowNormalizerInf :
    (nonNormalSylowNormalizerInf G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr map_nonNormalSylowNormalizerInf

/-- `nonNormalSylowNormalizerInf G` is a normal subgroup of $G$. -/
instance instNormalNonNormalSylowNormalizerInf : (nonNormalSylowNormalizerInf G).Normal :=
  Subgroup.normal_of_characteristic _

end BasicAPI

section LatticeInclusions

variable {G : Type*} [Group G]

/-- Every maximal subgroup of a finite group $G$ containing the normalizer of some Sylow subgroup
of $G$ is non-normal in $G$. -/
theorem not_normal_of_isCoatom_of_sylow_normalizer_le [Finite G] {M : Subgroup G}
    (hM : IsCoatom M) {p : ℕ} [Fact p.Prime] {P : Sylow p G}
    (hPM : Subgroup.normalizer (P : Set G) ≤ M) :
    ¬ M.Normal := by
  intro hM_norm
  have htop := Sylow.normalizer_sup_eq_top' P (Subgroup.le_normalizer.trans hPM)
  rw [sup_eq_right.mpr hPM] at htop
  exact hM.1 htop

/-- The Frattini subgroup of $G$ is contained in `nonNormalMaximalInf G`. -/
theorem frattini_le_nonNormalMaximalInf :
    frattini G ≤ nonNormalMaximalInf G :=
  le_nonNormalMaximalInf_iff.mpr fun _ hM _ ↦ frattini_le_coatom hM

/-- The Frattini subgroup of $G$ is contained in `nonNilpotentMaximalInf G`. -/
theorem frattini_le_nonNilpotentMaximalInf :
    frattini G ≤ nonNilpotentMaximalInf G :=
  le_nonNilpotentMaximalInf_iff.mpr fun _ hM _ ↦ frattini_le_coatom hM

/-- The intersection of all non-normal maximal subgroups is contained in `shlykInf G`. -/
theorem nonNormalMaximalInf_le_shlykInf :
    nonNormalMaximalInf G ≤ shlykInf G :=
  le_shlykInf_iff.mpr fun _ hM hn _ ↦ nonNormalMaximalInf_le hM hn

/-- The intersection of all non-nilpotent maximal subgroups is contained in `shlykInf G`. -/
theorem nonNilpotentMaximalInf_le_shlykInf :
    nonNilpotentMaximalInf G ≤ shlykInf G :=
  le_shlykInf_iff.mpr fun _ hM _ hnil ↦ nonNilpotentMaximalInf_le hM hnil

/-- The Frattini subgroup of $G$ is contained in `shlykInf G`. -/
theorem frattini_le_shlykInf :
    frattini G ≤ shlykInf G :=
  frattini_le_nonNormalMaximalInf.trans nonNormalMaximalInf_le_shlykInf

/-- In a finite group $G$, `shlykInf G` is contained in `sylowNormalizerMaximalInf G`. -/
theorem shlykInf_le_sylowNormalizerMaximalInf [Finite G] :
    shlykInf G ≤ sylowNormalizerMaximalInf G :=
  le_sylowNormalizerMaximalInf_iff.mpr fun _ hM hnil _ _ _ hPM ↦
    shlykInf_le hM (not_normal_of_isCoatom_of_sylow_normalizer_le hM hPM) hnil

/-- In a finite group $G$, the Frattini subgroup of $G$ is contained in
`sylowNormalizerMaximalInf G`. -/
theorem frattini_le_sylowNormalizerMaximalInf [Finite G] :
    frattini G ≤ sylowNormalizerMaximalInf G :=
  frattini_le_shlykInf.trans shlykInf_le_sylowNormalizerMaximalInf

end LatticeInclusions

end Papers.arxiv_2506_02885
