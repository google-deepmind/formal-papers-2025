module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, M. C. Sharma, Amit
   Ujlayan, "H*-Normal Spaces and Some Related Functions", arXiv:2506.16075,
   https://arxiv.org/abs/2506.16075. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16075.HStarClosedMaps
public import Papers.arxiv_2506_16075.HStarNormal

/-!
# Preservation Theorems and Characterizations of $H^*$-Normal Spaces

This module formalizes Section 4 of Neeraj Kumar Tomar, M. C. Sharma, and Amit Ujlayan,
*H\*-Normal Spaces and Some Related Functions* (`arXiv:2506.16075v2`):

1. **Normality of continuous quasi $H^*$-closed surjective images
   (`normalSpace_of_continuous_isQuasiHStarClosed_surjective`, Theorem 4.1)**:
   if $\phi : X \to Y$ is a continuous, quasi $H^*$-closed surjection and $X$ is $H^*$-normal,
   then $Y$ is normal.
2. **Inverse preservation of $H^*$-normality (Theorem 4.3 and Corollary 4.4)**:
   - `IsHStarNormalSpace.of_isClosedMap_isHStarGHStarContinuous_injective`: if $\phi : X \to Y$ is a
     closed, $H^*$-$gH^*$-continuous injection and $Y$ is $H^*$-normal, then $X$ is $H^*$-normal
     (proved via Lemma 4.2, `isGHStarOpen_iff_forall_isClosed_subset`).
   - `IsHStarNormalSpace.of_isClosedMap_isHStarIrresolute_injective`: if $\phi : X \to Y$ is a
     closed, $H^*$-irresolute injection and $Y$ is $H^*$-normal, then $X$ is $H^*$-normal.
3. **Neighborhood characterizations of almost $gH^*$-closed functions
   (Lemmas 4.5 and 4.6)**:
   `isAlmostGHStarClosed_iff` and `IsAlmostGHStarClosed.exists_isHStarOpen_superset_isClosed`.
4. **Non-vacuity witnesses (`section NonVacuityWitnesses`)**:
   explicit non-degenerate maps `phiEx10ToBool`, `phiBoolToEx10`, and `swap01Ex10` on
   `(Fin 4, fin4Ex10Topology)` and `Bool` simultaneously satisfying the joint hypotheses of
   Theorems 2.6, 3.10, 3.11, 4.1, 4.3, and Corollary 4.4
   (`theorem41_and_theorem26_witness`, `theorem43_and_corollary44_witness`,
   `theorem310_and_theorem311_witness`).

## Main declarations

- `Papers.arxiv_2506_16075.normalSpace_of_continuous_isQuasiHStarClosed_surjective`
- `Papers.arxiv_2506_16075.IsHStarNormalSpace.of_isClosedMap_isHStarGHStarContinuous_injective`
- `Papers.arxiv_2506_16075.IsHStarNormalSpace.of_isClosedMap_isHStarIrresolute_injective`
- `Papers.arxiv_2506_16075.isAlmostGHStarClosed_iff`
- `Papers.arxiv_2506_16075.IsAlmostGHStarClosed.exists_isHStarOpen_superset_isClosed`
- `Papers.arxiv_2506_16075.phiEx10ToBool`,
  `Papers.arxiv_2506_16075.theorem41_and_theorem26_witness`
- `Papers.arxiv_2506_16075.phiBoolToEx10`,
  `Papers.arxiv_2506_16075.theorem43_and_corollary44_witness`
- `Papers.arxiv_2506_16075.swap01Ex10`,
  `Papers.arxiv_2506_16075.theorem310_and_theorem311_witness`

## Source correspondence

- `arXiv:2506.16075v2`, Section 4, Theorem 4.1 (`main.tex` lines 653–667):
  `normalSpace_of_continuous_isQuasiHStarClosed_surjective`.
- `arXiv:2506.16075v2`, Section 4, Lemma 4.2 (`main.tex` lines 669–671):
  `isGHStarOpen_iff_forall_isClosed_subset` (proved in `HStarClosed`).
- `arXiv:2506.16075v2`, Section 4, Theorem 4.3 (`main.tex` lines 673–685):
  `IsHStarNormalSpace.of_isClosedMap_isHStarGHStarContinuous_injective`.
- `arXiv:2506.16075v2`, Section 4, Corollary 4.4 (`main.tex` lines 688–693):
  `IsHStarNormalSpace.of_isClosedMap_isHStarIrresolute_injective`.
- `arXiv:2506.16075v2`, Section 4, Lemma 4.5 (`main.tex` lines 695–696):
  `isAlmostGHStarClosed_iff`.
- `arXiv:2506.16075v2`, Section 4, Lemma 4.6 (`main.tex` lines 700–701):
  `IsAlmostGHStarClosed.exists_isHStarOpen_superset_isClosed`.
-/

public section

namespace Papers.arxiv_2506_16075

open Set TopologicalSpace

section Preservation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If $\phi : X \to Y$ is a continuous, quasi $H^*$-closed surjection and $X$ is $H^*$-normal,
then $Y$ is a normal topological space (Theorem 4.1). -/
theorem normalSpace_of_continuous_isQuasiHStarClosed_surjective {φ : X → Y}
    (hX : IsHStarNormalSpace X) (hcont : Continuous φ) (hquasi : IsQuasiHStarClosed φ)
    (hsurj : Function.Surjective φ) : NormalSpace Y := by
  refine ⟨fun G₁ G₂ hG₁ hG₂ hdisj ↦ ?_⟩
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsub₁, hsub₂, hQ₁₂⟩ :=
    hX.hStarNormal (φ ⁻¹' G₁) (φ ⁻¹' G₂) (hG₁.preimage hcont) (hG₂.preimage hcont)
      (hdisj.preimage φ)
  refine ⟨(φ '' Q₁ᶜ)ᶜ, (φ '' Q₂ᶜ)ᶜ,
    (isQuasiHStarClosed_iff.mp hquasi Q₁ᶜ (isHStarOpen_iff.mp hQ₁)).isOpen_compl,
    (isQuasiHStarClosed_iff.mp hquasi Q₂ᶜ (isHStarOpen_iff.mp hQ₂)).isOpen_compl,
    ?_, ?_, disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_⟩
  · rintro y hyG₁ ⟨x, hxQ₁, rfl⟩
    exact hxQ₁ (hsub₁ hyG₁)
  · rintro y hyG₂ ⟨x, hxQ₂, rfl⟩
    exact hxQ₂ (hsub₂ hyG₂)
  · obtain ⟨x, rfl⟩ := hsurj y
    have hxQ₁ : x ∈ Q₁ := by
      by_contra hx
      exact hy₁ ⟨x, hx, rfl⟩
    have hxQ₂ : x ∈ Q₂ := by
      by_contra hx
      exact hy₂ ⟨x, hx, rfl⟩
    exact hQ₁₂.le_bot ⟨hxQ₁, hxQ₂⟩

/-- If $\phi : X \to Y$ is a closed, $H^*$-$gH^*$-continuous injection and $Y$ is $H^*$-normal,
then $X$ is $H^*$-normal (Theorem 4.3). -/
theorem IsHStarNormalSpace.of_isClosedMap_isHStarGHStarContinuous_injective {φ : X → Y}
    (hY : IsHStarNormalSpace Y) (hclosed : IsClosedMap φ)
    (hcont : IsHStarGHStarContinuous φ) (hinj : Function.Injective φ) :
    IsHStarNormalSpace X := by
  refine isHStarNormalSpace_iff.mpr fun G₁ G₂ hG₁ hG₂ hdisj ↦ ?_
  have him_disj : Disjoint (φ '' G₁) (φ '' G₂) :=
    disjoint_left.mpr fun _ ⟨x₁, hx₁, hEq₁⟩ ⟨x₂, hx₂, hEq₂⟩ ↦
      hdisj.le_bot ⟨hx₁, hinj (hEq₁.trans hEq₂.symm) ▸ hx₂⟩
  obtain ⟨S₁, S₂, hS₁, hS₂, hsub₁, hsub₂, hS₁₂⟩ :=
    hY.hStarNormal (φ '' G₁) (φ '' G₂) (hclosed G₁ hG₁) (hclosed G₂ hG₂) him_disj
  have hpre₁_gh : IsGHStarOpen (φ ⁻¹' S₁) :=
    (isHStarGHStarContinuous_iff_preimage_isGHStarOpen.mp hcont) S₁ hS₁
  have hpre₂_gh : IsGHStarOpen (φ ⁻¹' S₂) :=
    (isHStarGHStarContinuous_iff_preimage_isGHStarOpen.mp hcont) S₂ hS₂
  refine ⟨hStarInterior (φ ⁻¹' S₁), hStarInterior (φ ⁻¹' S₂),
    isHStarOpen_hStarInterior, isHStarOpen_hStarInterior,
    isGHStarOpen_iff_forall_isClosed_subset.mp hpre₁_gh G₁ hG₁ (image_subset_iff.mp hsub₁),
    isGHStarOpen_iff_forall_isClosed_subset.mp hpre₂_gh G₂ hG₂ (image_subset_iff.mp hsub₂),
    (hS₁₂.preimage φ).mono hStarInterior_subset hStarInterior_subset⟩

/-- If $\phi : X \to Y$ is a closed, $H^*$-irresolute injection and $Y$ is $H^*$-normal, then $X$
is $H^*$-normal (Corollary 4.4). -/
theorem IsHStarNormalSpace.of_isClosedMap_isHStarIrresolute_injective {φ : X → Y}
    (hY : IsHStarNormalSpace Y) (hclosed : IsClosedMap φ) (hirr : IsHStarIrresolute φ)
    (hinj : Function.Injective φ) : IsHStarNormalSpace X :=
  hY.of_isClosedMap_isHStarGHStarContinuous_injective hclosed hirr.isHStarGHStarContinuous hinj

/-- A function $\phi : X \to Y$ is almost $gH^*$-closed if and only if for every subset
$E \subseteq Y$ and every regular open set $Q \subseteq X$ containing $\phi^{-1}(E)$, there exists a
$gH^*$-open set $S \subseteq Y$ with $E \subseteq S$ and $\phi^{-1}(S) \subseteq Q$
(Lemma 4.5). -/
theorem isAlmostGHStarClosed_iff {φ : X → Y} :
    IsAlmostGHStarClosed φ ↔
      ∀ (E : Set Y) (Q : Set X), φ ⁻¹' E ⊆ Q → IsRegularOpen Q →
        ∃ S : Set Y, IsGHStarOpen S ∧ E ⊆ S ∧ φ ⁻¹' S ⊆ Q := by
  constructor
  · intro hφ E Q hEQ hQ
    have hQc : IsRegularClosed Qᶜ := isRegularClosed_compl_iff_isRegularOpen.mpr hQ
    refine ⟨(φ '' Qᶜ)ᶜ, isGHStarOpen_compl_iff.mpr
      (isAlmostGHStarClosed_iff_forall.mp hφ Qᶜ hQc), ?_, ?_⟩
    · rintro y hyE ⟨x, hxQ, rfl⟩
      exact hxQ (hEQ hyE)
    · intro x hxS
      by_contra hxQ
      exact hxS ⟨x, hxQ, rfl⟩
  · intro h
    refine isAlmostGHStarClosed_iff_forall.mpr fun D hD ↦ ?_
    have hpre : φ ⁻¹' (φ '' D)ᶜ ⊆ Dᶜ := fun x hx hxD ↦ hx ⟨x, hxD, rfl⟩
    obtain ⟨S, hS, hES, hSD⟩ :=
      h (φ '' D)ᶜ Dᶜ hpre (isRegularOpen_compl_iff_isRegularClosed.mpr hD)
    have hEq : φ '' D = Sᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨x, hxD, rfl⟩ hyS
        exact hSD hyS hxD
      · intro y hyS
        by_contra hyD
        exact hyS (hES hyD)
    rw [hEq]
    exact isGHStarOpen_iff.mp hS

/-- If $\phi : X \to Y$ is almost $gH^*$-closed, then for every closed set $G \subseteq Y$ and
every regular open set $Q \subseteq X$ containing $\phi^{-1}(G)$, there exists an $H^*$-open set
$S \subseteq Y$ with $G \subseteq S$ and $\phi^{-1}(S) \subseteq Q$ (Lemma 4.6). -/
theorem IsAlmostGHStarClosed.exists_isHStarOpen_superset_isClosed {φ : X → Y}
    (hφ : IsAlmostGHStarClosed φ) {G : Set Y} (hG : IsClosed G) {Q : Set X}
    (hQ : IsRegularOpen Q) (hGQ : φ ⁻¹' G ⊆ Q) :
    ∃ S : Set Y, IsHStarOpen S ∧ G ⊆ S ∧ φ ⁻¹' S ⊆ Q := by
  obtain ⟨U, hU, hGU, hUQ⟩ := isAlmostGHStarClosed_iff.mp hφ G Q hGQ hQ
  exact ⟨hStarInterior U, isHStarOpen_hStarInterior,
    isGHStarOpen_iff_forall_isClosed_subset.mp hU G hG hGU,
    (preimage_mono hStarInterior_subset).trans hUQ⟩

end Preservation

section NonVacuityWitnesses

/-- Quotient map from `(Fin 4, fin4Ex10Topology)` onto discrete `Bool` collapsing `{0, 1}` to
`false` and `{2, 3}` to `true`. -/
def phiEx10ToBool : Fin 4 → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | 3 => true

private lemma phiEx10ToBool_zero : phiEx10ToBool 0 = false := by rfl
private lemma phiEx10ToBool_one : phiEx10ToBool 1 = false := by rfl
private lemma phiEx10ToBool_two : phiEx10ToBool 2 = true := by rfl
private lemma phiEx10ToBool_three : phiEx10ToBool 3 = true := by rfl

/-- Non-degenerate joint-hypothesis witness for Theorems 2.6 and 4.1: `phiEx10ToBool` is a
non-injective continuous surjection from the non-discrete $H^*$-normal space
`(Fin 4, fin4Ex10Topology)` onto discrete `Bool` that is simultaneously quasi $H^*$-closed,
strongly $H^*$-closed, $H^*$-$gH^*$-closed, almost $gH^*$-closed, and almost $H^*g$-closed. -/
theorem theorem41_and_theorem26_witness :
    @IsHStarNormalSpace (Fin 4) fin4Ex10Topology ∧
      @Continuous (Fin 4) Bool fin4Ex10Topology inferInstance phiEx10ToBool ∧
      @IsQuasiHStarClosed (Fin 4) Bool fin4Ex10Topology inferInstance phiEx10ToBool ∧
      @IsStronglyHStarClosed (Fin 4) Bool fin4Ex10Topology inferInstance phiEx10ToBool ∧
      @IsHStarGHStarClosed (Fin 4) Bool fin4Ex10Topology inferInstance phiEx10ToBool ∧
      @IsAlmostGHStarClosed (Fin 4) Bool fin4Ex10Topology inferInstance phiEx10ToBool ∧
      @IsAlmostHStarGClosed (Fin 4) Bool fin4Ex10Topology inferInstance phiEx10ToBool ∧
      Function.Surjective phiEx10ToBool ∧
      ¬ Function.Injective phiEx10ToBool := by
  let _ : TopologicalSpace (Fin 4) := fin4Ex10Topology
  have hcont : Continuous phiEx10ToBool := by
    refine continuous_def.mpr fun V _ ↦ ?_
    rw [isOpen_fin4Ex10Topology_iff]
    by_cases hf : false ∈ V <;> by_cases ht : true ∈ V
    · have hEq : phiEx10ToBool ⁻¹' V = Set.univ := by
        ext x
        fin_cases x <;> simp [phiEx10ToBool_zero, phiEx10ToBool_one, phiEx10ToBool_two,
          phiEx10ToBool_three, hf, ht]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hEq))))))
    · have hEq : phiEx10ToBool ⁻¹' V = {0, 1} := by
        ext x
        fin_cases x <;> simp [phiEx10ToBool_zero, phiEx10ToBool_one, phiEx10ToBool_two,
          phiEx10ToBool_three, hf, ht]
      exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
    · have hEq : phiEx10ToBool ⁻¹' V = {2, 3} := by
        ext x
        fin_cases x <;> simp [phiEx10ToBool_zero, phiEx10ToBool_one, phiEx10ToBool_two,
          phiEx10ToBool_three, hf, ht]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
    · have hEq : phiEx10ToBool ⁻¹' V = ∅ := by
        ext x
        fin_cases x <;> simp [phiEx10ToBool_zero, phiEx10ToBool_one, phiEx10ToBool_two,
          phiEx10ToBool_three, hf, ht]
      exact Or.inl hEq
  have hsurj : Function.Surjective phiEx10ToBool := by
    rintro (_ | _)
    · exact ⟨0, phiEx10ToBool_zero⟩
    · exact ⟨2, phiEx10ToBool_two⟩
  have hnot_inj : ¬ Function.Injective phiEx10ToBool := by
    intro hinj
    have h01 : (0 : Fin 4) = 1 := hinj (phiEx10ToBool_zero.trans phiEx10ToBool_one.symm)
    exact absurd h01 (by decide)
  exact ⟨isHStarNormalSpace_fin4Ex10, hcont,
    isQuasiHStarClosed_iff.mpr fun D _ ↦ isClosed_discrete (phiEx10ToBool '' D),
    isStronglyHStarClosed_iff_forall.mpr fun D _ ↦
      IsClosed.isHStarClosed (isClosed_discrete (phiEx10ToBool '' D)),
    isHStarGHStarClosed_iff_forall.mpr fun D _ ↦
      (IsClosed.isHStarClosed (isClosed_discrete (phiEx10ToBool '' D))).isGHStarClosed,
    isAlmostGHStarClosed_iff_forall.mpr fun D _ ↦
      (IsClosed.isHStarClosed (isClosed_discrete (phiEx10ToBool '' D))).isGHStarClosed,
    isAlmostHStarGClosed_iff_forall.mpr fun D _ ↦
      (IsClosed.isHStarClosed
        (isClosed_discrete (phiEx10ToBool '' D))).isGHStarClosed.isHStarGClosed,
    hsurj, hnot_inj⟩

/-- Closed embedding of discrete `Bool` into `(Fin 4, fin4Ex10Topology)` sending `false ↦ 0` and
`true ↦ 1`. -/
def phiBoolToEx10 : Bool → Fin 4
  | false => 0
  | true => 1

private lemma phiBoolToEx10_false : phiBoolToEx10 false = 0 := by rfl
private lemma phiBoolToEx10_true : phiBoolToEx10 true = 1 := by rfl

/-- Non-degenerate joint-hypothesis witness for Theorem 4.3 and Corollary 4.4: `phiBoolToEx10` is
a non-surjective closed, $H^*$-irresolute, and $H^*$-$gH^*$-continuous injection from discrete
`Bool` into the non-discrete $H^*$-normal space `(Fin 4, fin4Ex10Topology)`. -/
theorem theorem43_and_corollary44_witness :
    @IsHStarNormalSpace (Fin 4) fin4Ex10Topology ∧
      @IsClosedMap Bool (Fin 4) inferInstance fin4Ex10Topology phiBoolToEx10 ∧
      @IsHStarIrresolute Bool (Fin 4) inferInstance fin4Ex10Topology phiBoolToEx10 ∧
      @IsHStarGHStarContinuous Bool (Fin 4) inferInstance fin4Ex10Topology phiBoolToEx10 ∧
      Function.Injective phiBoolToEx10 ∧
      ¬ Function.Surjective phiBoolToEx10 := by
  have hclosed : @IsClosedMap Bool (Fin 4) inferInstance fin4Ex10Topology phiBoolToEx10 := by
    let _ : TopologicalSpace (Fin 4) := fin4Ex10Topology
    intro D _
    refine isOpen_compl_iff.mp (isOpen_fin4Ex10Topology_iff.mpr ?_)
    by_cases hf : false ∈ D <;> by_cases ht : true ∈ D
    · have hEq : (phiBoolToEx10 '' D)ᶜ = {2, 3} := by
        ext x
        fin_cases x <;> simp [phiBoolToEx10_false, phiBoolToEx10_true, hf, ht]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
    · have hEq : (phiBoolToEx10 '' D)ᶜ = {1, 2, 3} := by
        ext x
        fin_cases x <;> simp [phiBoolToEx10_false, phiBoolToEx10_true, hf, ht]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))))
    · have hEq : (phiBoolToEx10 '' D)ᶜ = {0, 2, 3} := by
        ext x
        fin_cases x <;> simp [phiBoolToEx10_false, phiBoolToEx10_true, hf, ht]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq)))))
    · have hEq : (phiBoolToEx10 '' D)ᶜ = Set.univ := by
        ext x
        fin_cases x <;> simp [phiBoolToEx10_false, phiBoolToEx10_true, hf, ht]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hEq))))))
  have hirr : @IsHStarIrresolute Bool (Fin 4) inferInstance fin4Ex10Topology phiBoolToEx10 := by
    let _ : TopologicalSpace (Fin 4) := fin4Ex10Topology
    exact isHStarIrresolute_iff.mpr fun V _ ↦ isHStarOpen_of_discreteTopology (phiBoolToEx10 ⁻¹' V)
  have hghcont :
      @IsHStarGHStarContinuous Bool (Fin 4) inferInstance fin4Ex10Topology phiBoolToEx10 := by
    let _ : TopologicalSpace (Fin 4) := fin4Ex10Topology
    exact hirr.isHStarGHStarContinuous
  have hinj : Function.Injective phiBoolToEx10 := by
    rintro (_ | _) (_ | _) h <;> simp [phiBoolToEx10_false, phiBoolToEx10_true] at h ⊢
  have hnot_surj : ¬ Function.Surjective phiBoolToEx10 := by
    intro hsurj
    obtain ⟨b, hb⟩ := hsurj 2
    cases b <;> simp [phiBoolToEx10_false, phiBoolToEx10_true] at hb
  exact ⟨isHStarNormalSpace_fin4Ex10, hclosed, hirr, hghcont, hinj, hnot_surj⟩

private lemma homeomorph_preimage_semiClosure {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (s : Set Y) :
    e ⁻¹' semiClosure s = semiClosure (e ⁻¹' s) := by
  simp only [semiClosure_eq_union_interior_closure, preimage_union, e.preimage_interior,
    e.preimage_closure]

private lemma homeomorph_isWOpen_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {U : Set Y} (hU : IsWOpen U) :
    IsWOpen (e ⁻¹' U) := by
  rw [isWOpen_iff, isWClosed_iff] at hU
  rw [isWOpen_iff, ← preimage_compl, isWClosed_iff]
  intro V hUV hV
  have h1 : Uᶜ ⊆ e.symm ⁻¹' V := fun y hy ↦ by
    have hy' : e.symm y ∈ (e ⁻¹' U)ᶜ := by
      simpa only [mem_compl_iff, mem_preimage, e.apply_symm_apply] using hy
    exact hUV hy'
  have h2 : e.symm ⁻¹' V ⊆ closure (interior (e.symm ⁻¹' V)) := by
    rw [← e.symm.preimage_interior, ← e.symm.preimage_closure]
    exact preimage_mono hV
  have h3 := hU (e.symm ⁻¹' V) h1 h2
  rw [← e.preimage_closure]
  intro x hx
  have hx' := h3 hx
  simpa only [mem_preimage, e.symm_apply_apply] using hx'

private lemma homeomorph_isHClosed_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {s : Set Y} (hs : IsHClosed s) :
    IsHClosed (e ⁻¹' s) := by
  rw [isHClosed_iff] at hs ⊢
  intro U hsU hU
  have h1 : s ⊆ e.symm ⁻¹' U := fun y hy ↦ by
    have hy' : e.symm y ∈ e ⁻¹' s := by
      simpa only [mem_preimage, e.apply_symm_apply] using hy
    exact hsU hy'
  have h2 : IsWOpen (e.symm ⁻¹' U) := homeomorph_isWOpen_preimage e.symm hU
  have h3 := hs (e.symm ⁻¹' U) h1 h2
  rw [← homeomorph_preimage_semiClosure]
  intro x hx
  have hx' := h3 hx
  simpa only [mem_preimage, e.symm_apply_apply] using hx'

private lemma homeomorph_preimage_hClosure_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (s : Set Y) :
    hClosure (e ⁻¹' s) ⊆ e ⁻¹' hClosure s := by
  intro x hx
  rw [mem_preimage, hClosure_def]
  refine mem_sInter.mpr fun F hFmem ↦ ?_
  rw [mem_ofPred_eq] at hFmem
  have hF' : IsHClosed (e ⁻¹' F) := homeomorph_isHClosed_preimage e hFmem.1
  exact hClosure_minimal (preimage_mono hFmem.2) hF' hx

private lemma homeomorph_isCSet_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {s : Set Y} (hs : IsCSet s) :
    IsCSet (e ⁻¹' s) := by
  rw [isCSet_iff] at hs ⊢
  obtain ⟨U, V, hU, hV, rfl⟩ := hs
  refine ⟨e ⁻¹' U, e ⁻¹' V, e.isOpen_preimage.mpr hU, ?_, preimage_inter⟩
  rw [isAlphaStarSet_iff] at hV ⊢
  rw [← e.preimage_interior, ← e.preimage_closure, ← e.preimage_interior, hV]

private lemma homeomorph_isHCgOpen_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {U : Set Y} (hU : IsHCgOpen U) :
    IsHCgOpen (e ⁻¹' U) := by
  rw [isHCgOpen_iff, isHCgClosed_iff] at hU
  rw [isHCgOpen_iff, ← preimage_compl, isHCgClosed_iff]
  intro V hUV hV
  have h1 : Uᶜ ⊆ e.symm ⁻¹' V := fun y hy ↦ by
    have hy' : e.symm y ∈ (e ⁻¹' U)ᶜ := by
      simpa only [mem_compl_iff, mem_preimage, e.apply_symm_apply] using hy
    exact hUV hy'
  have h2 : IsCSet (e.symm ⁻¹' V) := homeomorph_isCSet_preimage e.symm hV
  have h3 := hU (e.symm ⁻¹' V) h1 h2
  intro x hx
  have hx' := h3 (homeomorph_preimage_hClosure_subset e Uᶜ hx)
  simpa only [mem_preimage, e.symm_apply_apply] using hx'

private lemma homeomorph_isHStarClosed_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {s : Set Y} (hs : IsHStarClosed s) :
    IsHStarClosed (e ⁻¹' s) := by
  rw [isHStarClosed_iff] at hs ⊢
  intro U hsU hU
  have h1 : s ⊆ e.symm ⁻¹' U := fun y hy ↦ by
    have hy' : e.symm y ∈ e ⁻¹' s := by
      simpa only [mem_preimage, e.apply_symm_apply] using hy
    exact hsU hy'
  have h2 : IsHCgOpen (e.symm ⁻¹' U) := homeomorph_isHCgOpen_preimage e.symm hU
  have h3 := hs (e.symm ⁻¹' U) h1 h2
  intro x hx
  have hx' := h3 (homeomorph_preimage_hClosure_subset e s hx)
  simpa only [mem_preimage, e.symm_apply_apply] using hx'

/-- Non-trivial autohomeomorphism of `(Fin 4, fin4Ex10Topology)` swapping `0` and `1` while
fixing `2` and `3`. -/
def swap01Ex10 : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 3

private lemma swap01Ex10_zero : swap01Ex10 0 = 1 := by rfl
private lemma swap01Ex10_one : swap01Ex10 1 = 0 := by rfl
private lemma swap01Ex10_two : swap01Ex10 2 = 2 := by rfl
private lemma swap01Ex10_three : swap01Ex10 3 = 3 := by rfl

private lemma swap01Ex10_involutive : Function.Involutive swap01Ex10 := by
  intro x
  fin_cases x <;> rfl

/-- Non-degenerate joint-hypothesis witness for Theorems 3.10 and 3.11: `swap01Ex10` is a
non-identity open, bijective, and $H^*$-$gH^*$-continuous self-map of `(Fin 4,
fin4Ex10Topology)`. -/
theorem theorem310_and_theorem311_witness :
    @IsOpenMap (Fin 4) (Fin 4) fin4Ex10Topology fin4Ex10Topology swap01Ex10 ∧
      Function.Bijective swap01Ex10 ∧
      @IsHStarGHStarContinuous (Fin 4) (Fin 4) fin4Ex10Topology fin4Ex10Topology swap01Ex10 ∧
      swap01Ex10 ≠ id := by
  let _ : TopologicalSpace (Fin 4) := fin4Ex10Topology
  have hbij : Function.Bijective swap01Ex10 := swap01Ex10_involutive.bijective
  have hopen : IsOpenMap swap01Ex10 := by
    intro U hU
    rw [isOpen_fin4Ex10Topology_iff] at hU ⊢
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (image_empty _)
    · have hEq : swap01Ex10 '' ({0} : Set (Fin 4)) = {1} := by
        ext x; fin_cases x <;> simp [swap01Ex10_zero]
      exact Or.inr (Or.inr (Or.inl hEq))
    · have hEq : swap01Ex10 '' ({1} : Set (Fin 4)) = {0} := by
        ext x; fin_cases x <;> simp [swap01Ex10_one]
      exact Or.inr (Or.inl hEq)
    · have hEq : swap01Ex10 '' ({0, 1} : Set (Fin 4)) = {0, 1} := by
        ext x; fin_cases x <;> simp [swap01Ex10_zero, swap01Ex10_one]
      exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
    · have hEq : swap01Ex10 '' ({2, 3} : Set (Fin 4)) = {2, 3} := by
        ext x; fin_cases x <;> simp [swap01Ex10_two, swap01Ex10_three]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
    · have hEq : swap01Ex10 '' ({0, 2, 3} : Set (Fin 4)) = {1, 2, 3} := by
        ext x; fin_cases x <;> simp [swap01Ex10_zero, swap01Ex10_two, swap01Ex10_three]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))))
    · have hEq : swap01Ex10 '' ({1, 2, 3} : Set (Fin 4)) = {0, 2, 3} := by
        ext x; fin_cases x <;> simp [swap01Ex10_one, swap01Ex10_two, swap01Ex10_three]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq)))))
    · have hEq : swap01Ex10 '' Set.univ = Set.univ := image_univ.trans hbij.surjective.range_eq
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hEq))))))
  have hcont : Continuous swap01Ex10 := by
    refine continuous_def.mpr fun V hV ↦ ?_
    have hpre_eq : swap01Ex10 ⁻¹' V = swap01Ex10 '' V := by
      ext x
      refine ⟨fun hx ↦ ⟨swap01Ex10 x, hx, swap01Ex10_involutive x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      rw [mem_preimage, swap01Ex10_involutive]
      exact hy
    rw [hpre_eq]
    exact hopen V hV
  let e : Fin 4 ≃ₜ Fin 4 :=
    { toFun := swap01Ex10
      invFun := swap01Ex10
      left_inv := swap01Ex10_involutive
      right_inv := swap01Ex10_involutive
      continuous_toFun := hcont
      continuous_invFun := hcont }
  have hghcont : IsHStarGHStarContinuous swap01Ex10 := isHStarGHStarContinuous_iff.mpr fun K hK ↦
    (homeomorph_isHStarClosed_preimage e hK).isGHStarClosed
  have hne : swap01Ex10 ≠ id := fun h ↦ by
    have h0 : swap01Ex10 0 = id 0 := congrFun h 0
    rw [swap01Ex10_zero] at h0
    exact absurd h0 (by decide)
  exact ⟨hopen, hbij, hghcont, hne⟩

end NonVacuityWitnesses

end Papers.arxiv_2506_16075
