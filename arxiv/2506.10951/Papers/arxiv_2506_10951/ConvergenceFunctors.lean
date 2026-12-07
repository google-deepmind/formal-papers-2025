module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Mynard, "On (pre)-approach
   spaces within convergence approach spaces", arXiv:2506.10951v1,
   https://arxiv.org/abs/2506.10951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ApproachSpace.ConvergenceApproach
public import PaperLib.Topology.ApproachSpace.ConvergenceMetric
import Papers.arxiv_2506_10951.ConvergenceSpaces


/-!
# Coreflector `c` and Reflector `r` Between `Cap` and `Conv`

This module formalizes the `c` and `r` functors between convergence spaces and convergence
approach spaces from Section 1.2 (`APinCaprevisedApril25.tex`, lines 602–611) of Frédéric Mynard,
*"On (pre)-approach spaces within convergence approach spaces"* (`arXiv:2506.10951v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Embedding `Conv → Cap` and functoriality**:
  - `Papers.arxiv_2506_10951.ofFilterConvergence`,
    `Papers.arxiv_2506_10951.ofFilterConvergence_limit`: canonical `{0, 1}`-valued
    convergence approach space attached to a Kent convergence operator.
  - `Papers.arxiv_2506_10951.isContinuous_coreflectLimit_of_isContraction`,
    `Papers.arxiv_2506_10951.isContinuous_reflectLimit_of_isContraction`,
    `Papers.arxiv_2506_10951.isContinuous_coreflectConv_of_isContraction`,
    `Papers.arxiv_2506_10951.isContinuous_reflectConv_of_isContraction`: functoriality of `c`
    and `r` on contractions.
- **Concrete coreflector/reflector adjunctions and subcategory restrictions**:
  - `Papers.arxiv_2506_10951.isContraction_coreflect_counit`,
    `Papers.arxiv_2506_10951.isContraction_ofFilterConvergence_iff_coreflectLimit`,
    `Papers.arxiv_2506_10951.isContraction_reflect_unit`,
    `Papers.arxiv_2506_10951.isContraction_to_ofFilterConvergence_iff_reflectLimit`: concrete
    coreflector (`c`) and reflector (`r`) adjunctions.
  - `Papers.arxiv_2506_10951.isPseudoApproachSpace_ofFilterConvergence`,
    `Papers.arxiv_2506_10951.isPreApproachSpace_ofFilterConvergence`,
    `Papers.arxiv_2506_10951.isApproachSpace_ofFilterConvergence_topologicalLimit`:
    embeddings of `PsTop`, `PrTop`, and `Top` into `PsAp`, `PrAp`, and `Ap`.
  - `Papers.arxiv_2506_10951.isChoquetSpace_coreflectLimit`,
    `Papers.arxiv_2506_10951.isPretopologicalSpace_coreflectLimit`,
    `Papers.arxiv_2506_10951.isTopological_coreflectLimit`,
    `Papers.arxiv_2506_10951.isTopological_coreflectConv`: restrictions of `c` from
    `PsAp`/`PrAp`/`Ap` to `PsTop`/`PrTop`/`Top`.
- **Discrepancy #1 refutations and repaired reflections**:
  - `Papers.arxiv_2506_10951.not_isPretopological_reflectLimit_real`,
    `Papers.arxiv_2506_10951.not_isTopological_reflectLimit_real`,
    `Papers.arxiv_2506_10951.not_isPretopological_reflectConv_real`: Euclidean `ℝ` witnesses
    refuting `r(Ap) ⊆ PrTop` and `r(Ap) ⊆ Top`.
  - `Papers.arxiv_2506_10951.optNatCap`,
    `Papers.arxiv_2506_10951.isPseudoApproachSpace_optNatCap`,
    `Papers.arxiv_2506_10951.not_isChoquet_reflectConv_option_nat`,
    `Papers.arxiv_2506_10951.not_isChoquetSpace_reflectLimit_option_nat`: `Option ℕ`
    pseudo-approach witness refuting `r(PsAp) ⊆ PsTop`.
  - `Papers.arxiv_2506_10951.isChoquetSpace_choquetModification_reflectLimit`,
    `Papers.arxiv_2506_10951.isContinuous_choquetModification_reflectLimit_iff`,
    `Papers.arxiv_2506_10951.isPretopologicalSpace_pretopologicalModification_reflectLimit`,
    `Papers.arxiv_2506_10951.isContinuous_pretopologicalModification_reflectLimit_iff`,
    `Papers.arxiv_2506_10951.isTopological_topologicalModification_reflectLimit`,
    `Papers.arxiv_2506_10951.isContinuous_topologicalModification_reflectLimit_iff`: repaired
    reflections `S ∘ r`, `S₀ ∘ r`, and `T ∘ r` into `PsTop`, `PrTop`, and `Top`.

## Source correspondence

- `APinCaprevisedApril25.tex` (`arXiv:2506.10951v1`):
  - §1.2 (L602–611): functors `c` and `r`, concrete coreflector/reflector adjunctions, and
    restrictions of `c` from `PsAp`/`PrAp`/`Ap` to `PsTop`/`PrTop`/`Top` (see also
    `ConvergenceApproachSpace.isChoquet_coreflectConv` and
    `ConvergenceApproachSpace.isPretopological_coreflectConv` in
    `PaperLib.Topology.ApproachSpace.ConvergenceApproach`).

## Formalization notes

- **Discrepancy #1** (`APinCaprevisedApril25.tex`, §1.2, lines 609–611): the source states that `r`
  restricts to reflectors from `PsAp` to `PsTop`, `PrAp` to `PrTop`, and `Ap` to `Top`. On
  Euclidean `ℝ` (`ofPseudoEMetricSpace ℝ`), `reflectLimit ℝ` and `reflectConv ℝ` fail to be
  pretopological (and hence topological); on `Option ℕ`, `optNatCap` is pseudo-approach while
  `reflectConv (Option ℕ)` and `reflectLimit (Option ℕ)` fail to be Choquet. The genuine
  reflectors into `PsTop`, `PrTop`, and `Top` are the composites `choquetModification ∘ r`,
  `pretopologicalModification ∘ r`, and `topologicalModification ∘ r`.
-/

public section

namespace Papers.arxiv_2506_10951

open Filter PaperLib Topology Topology.ConvergenceApproachSpace FilterConvergence

variable {X Y : Type*}

/-- Canonical `{0, 1}`-valued convergence approach space associated to a Kent convergence
operator `L : Filter X → Set X`. -/
@[expose, instance_reducible]
noncomputable def ofFilterConvergence (L : Filter X → Set X) (hL : IsKentSpace L) :
    ConvergenceApproachSpace X where
  limit F x := by classical exact if x ∈ L F then 1 else 0
  pure_limit x := by classical exact ite_eq_left (hL.2 x)
  antitone_limit F G hFG x := by
    classical
    dsimp only
    by_cases hxG : x ∈ L G
    · rw [ite_eq_left hxG, ite_eq_left (hL.1 hFG hxG)]
    · rw [ite_eq_right hxG]
      exact bot_le

/-- Evaluation formula for `ofFilterConvergence`. -/
lemma ofFilterConvergence_limit {L : Filter X → Set X} (hL : IsKentSpace L) (F : Filter X)
    (x : X) :
    @limit X (ofFilterConvergence L hL) F x =
      @ite unitInterval (x ∈ L F) (Classical.propDecidable _) 1 0 := rfl

/-- Contractions preserve `coreflectLimit`-continuity (functoriality of `c`). -/
theorem isContinuous_coreflectLimit_of_isContraction [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] {f : X → Y} (hf : IsContraction f) :
    IsContinuous (coreflectLimit X) (coreflectLimit Y) f := fun F x hx ↦ by
  rw [mem_coreflectLimit_iff] at hx ⊢
  exact top_unique (hx.symm.le.trans (hf F x))

/-- Contractions preserve `reflectLimit`-continuity (functoriality of `r`). -/
theorem isContinuous_reflectLimit_of_isContraction [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] {f : X → Y} (hf : IsContraction f) :
    IsContinuous (reflectLimit X) (reflectLimit Y) f := fun F x hx ↦ by
  rw [mem_reflectLimit_iff] at hx ⊢
  exact lt_of_lt_of_le hx (hf F x)

/-- Contractions between finite-depth spaces preserve `coreflectConv`-continuity. -/
theorem isContinuous_coreflectConv_of_isContraction (X Y : Type*) [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] [IsFiniteDepth X] [IsFiniteDepth Y] {f : X → Y}
    (hf : IsContraction f) :
    @ConvergenceSpace.IsContinuous X Y (coreflectConv X) (coreflectConv Y) f :=
  fun F x hx ↦ (converges_coreflectConv_iff Y _ _).mpr <|
    top_unique (((converges_coreflectConv_iff X F x).mp hx).symm.le.trans (hf F x))

/-- Contractions between finite-depth spaces preserve `reflectConv`-continuity. -/
theorem isContinuous_reflectConv_of_isContraction (X Y : Type*) [ConvergenceApproachSpace X]
    [ConvergenceApproachSpace Y] [IsFiniteDepth X] [IsFiniteDepth Y] {f : X → Y}
    (hf : IsContraction f) :
    @ConvergenceSpace.IsContinuous X Y (reflectConv X) (reflectConv Y) f :=
  fun F x hx ↦ (converges_reflectConv_iff Y _ _).mpr <|
    lt_of_lt_of_le ((converges_reflectConv_iff X F x).mp hx) (hf F x)

/-- Coreflection counit: `id : ofFilterConvergence (coreflectLimit X) → X` is a contraction. -/
theorem isContraction_coreflect_counit (X : Type*) [ConvergenceApproachSpace X] :
    @IsContraction X X (ofFilterConvergence (coreflectLimit X) isKentSpace_coreflectLimit)
      _ id := by
  intro F x
  classical
  rw [ofFilterConvergence_limit, Filter.map_id, id_eq]
  split_ifs with hx
  · exact (mem_coreflectLimit_iff F x).mp hx |>.symm.le
  · exact bot_le

/-- Concrete coreflector adjunction for `c`. -/
theorem isContraction_ofFilterConvergence_iff_coreflectLimit {L : Filter Y → Set Y}
    (hL : IsKentSpace L) [ConvergenceApproachSpace X] (f : Y → X) :
    @IsContraction Y X (ofFilterConvergence L hL) _ f ↔
      IsContinuous L (coreflectLimit X) f := by
  classical
  refine ⟨fun hf F y hy ↦ ?_, fun hf F y ↦ ?_⟩
  · have h1 : @limit Y (ofFilterConvergence L hL) F y = 1 := by
      rw [ofFilterConvergence_limit, ite_eq_left hy]
    exact (mem_coreflectLimit_iff _ _).mpr (top_unique (h1.symm.le.trans (hf F y)))
  · rw [ofFilterConvergence_limit]
    split_ifs with hy
    · exact ((mem_coreflectLimit_iff _ _).mp (hf hy)).symm.le
    · exact bot_le

/-- Reflection unit: `id : X → ofFilterConvergence (reflectLimit X)` is a contraction. -/
theorem isContraction_reflect_unit (X : Type*) [ConvergenceApproachSpace X] :
    @IsContraction X X _
      (ofFilterConvergence (reflectLimit X) isKentSpace_reflectLimit) id := by
  intro F x
  classical
  rw [ofFilterConvergence_limit, Filter.map_id, id_eq]
  split_ifs with hx
  · exact le_top
  · rw [mem_reflectLimit_iff, not_lt] at hx
    exact hx.trans bot_le

/-- Concrete reflector adjunction for `r`. -/
theorem isContraction_to_ofFilterConvergence_iff_reflectLimit [ConvergenceApproachSpace X]
    {L : Filter Y → Set Y} (hL : IsKentSpace L) (f : X → Y) :
    @IsContraction X Y _ (ofFilterConvergence L hL) f ↔
      IsContinuous (reflectLimit X) L f := by
  classical
  refine ⟨fun hf F x hx ↦ ?_, fun hf F x ↦ ?_⟩
  · rw [mem_reflectLimit_iff] at hx
    have hle := hf F x
    rw [ofFilterConvergence_limit] at hle
    by_contra hnot
    rw [ite_eq_right hnot] at hle
    exact not_lt_of_ge hle hx
  · rw [ofFilterConvergence_limit]
    by_cases hx : 0 < limit F x
    · rw [ite_eq_left (hf hx)]
      exact le_top
    · rw [not_lt] at hx
      exact hx.trans bot_le

/-- `ofFilterConvergence L` is pseudo-approach whenever `L` is Choquet. -/
theorem isPseudoApproachSpace_ofFilterConvergence {L : Filter X → Set X}
    (hL : IsChoquetSpace L) :
    @IsPseudoApproachSpace X (ofFilterConvergence L hL.1) := by
  let _ := ofFilterConvergence L hL.1
  refine ⟨fun F x ↦ ?_⟩
  classical
  simp_rw [ofFilterConvergence_limit]
  by_cases hx : x ∈ L F
  · rw [ite_eq_left hx]
    exact (top_unique (le_iInf₂ fun U hUF ↦ (ite_eq_left (hL.1.1 hUF hx)).symm.le)).symm
  · rw [ite_eq_right hx]
    have hex : ∃ U : Ultrafilter X, (U : Filter X) ≤ F ∧ x ∉ L (U : Filter X) := by
      by_contra hnone; push Not at hnone; exact hx (hL.2 hnone)
    obtain ⟨U, hUF, hxU⟩ := hex
    exact le_antisymm bot_le ((iInf₂_le U hUF).trans (ite_eq_right hxU).le)

/-- `ofFilterConvergence L` is pre-approach whenever `L` is pretopological. -/
theorem isPreApproachSpace_ofFilterConvergence {L : Filter X → Set X}
    (hL : IsPretopologicalSpace L) :
    @IsPreApproachSpace X (ofFilterConvergence L hL.1) := by
  let _ := ofFilterConvergence L hL.1
  refine ⟨fun {D} hD x ↦ ?_⟩
  classical
  simp_rw [ofFilterConvergence_limit]
  by_cases hx : ∀ F ∈ D, x ∈ L F
  · rw [ite_eq_left (hL.2 D (Set.mem_iInter₂.mpr hx))]
    exact (top_unique (le_iInf₂ fun F hF ↦ (ite_eq_left (hx F hF)).symm.le)).symm
  · push Not at hx
    obtain ⟨F, hFD, hxF⟩ := hx
    rw [ite_eq_right (fun hsup ↦ hxF (hL.1.1 (le_sSup hFD) hsup))]
    exact le_antisymm bot_le ((iInf₂_le F hFD).trans (ite_eq_right hxF).le)

/-- `ofFilterConvergence (topologicalLimit X)` is an approach space. -/
theorem isApproachSpace_ofFilterConvergence_topologicalLimit (X : Type*) [TopologicalSpace X] :
    @IsApproachSpace X
      (ofFilterConvergence (topologicalLimit X) isKentSpace_topologicalLimit) := by
  let inst := ofFilterConvergence (topologicalLimit X) isKentSpace_topologicalLimit
  let _ := inst
  refine @IsApproachSpace.mk X inst
    (isPreApproachSpace_ofFilterConvergence isPretopologicalSpace_topologicalLimit) ?_
  intro A x ε
  classical
  by_cases hε0 : ε = 0
  · subst hε0; rw [mul_zero]; exact bot_le
  · have hεpos : 0 < ε := unitInterval.pos_iff_ne_zero.mpr hε0
    have hadh : ∀ B : Set X, x ∈ _root_.closure B → adhSet B x = 1 := by
      intro B hxB
      rw [← adherence_topologicalLimit_eq_closure, mem_adherence_iff] at hxB
      obtain ⟨G, hBG, hxG⟩ := hxB
      rw [adhSet_eq_iSup_grill]
      exact top_unique ((by rw [ofFilterConvergence_limit, ite_eq_left hxG] :
        (1 : unitInterval) ≤ _).trans
          (le_iSup₂ (f := fun H (_ : B ∈ H.grill) ↦ limit H x) G hBG))
    have hadh_pos : ∀ (B : Set X) (z : X), 0 < adhSet B z → z ∈ _root_.closure B := by
      intro B z hpos
      rw [adhSet_eq_iSup_grill] at hpos
      obtain ⟨G, hG⟩ := lt_iSup_iff.mp hpos
      obtain ⟨hBG, hGlim⟩ := lt_iSup_iff.mp hG
      rw [ofFilterConvergence_limit] at hGlim
      by_cases hzG : z ∈ topologicalLimit X G
      · rw [← adherence_topologicalLimit_eq_closure, mem_adherence_iff]
        exact ⟨G, hBG, hzG⟩
      · rw [ite_eq_right hzG] at hGlim
        exact False.elim ((lt_irrefl (0 : unitInterval)) hGlim)
    have hlevel_sub : adhLevel A ε ⊆ _root_.closure A := fun y hy ↦
      hadh_pos A y (lt_of_lt_of_le hεpos hy)
    by_cases hxcl : x ∈ _root_.closure (adhLevel A ε)
    · rw [hadh A (closure_closure (s := A) ▸ closure_mono hlevel_sub hxcl)]
      exact le_top
    · have hadh0 : adhSet (adhLevel A ε) x = 0 := by
        refine le_antisymm ?_ bot_le
        rw [← not_lt]
        exact fun hpos ↦ hxcl (hadh_pos (adhLevel A ε) x hpos)
      rw [hadh0, zero_mul]
      exact bot_le

/-- Restriction of `c` from `PsAp` to `PsTop`. -/
theorem isChoquetSpace_coreflectLimit (X : Type*) [ConvergenceApproachSpace X]
    [IsPseudoApproachSpace X] :
    IsChoquetSpace (coreflectLimit X) := by
  refine ⟨isKentSpace_coreflectLimit, fun F x hx ↦ ?_⟩
  rw [mem_coreflectLimit_iff, IsPseudoApproachSpace.limit_eq_iInf_ultrafilter]
  exact top_unique (le_iInf₂ fun U hUF ↦ (hx U hUF).symm.le)

/-- Restriction of `c` from `PrAp` to `PrTop`. -/
theorem isPretopologicalSpace_coreflectLimit (X : Type*) [ConvergenceApproachSpace X]
    [IsPreApproachSpace X] :
    IsPretopologicalSpace (coreflectLimit X) := by
  refine ⟨isKentSpace_coreflectLimit, fun Φ x hx ↦ ?_⟩
  rw [mem_coreflectLimit_iff, limit_sSup_eq_iInf]
  exact top_unique (le_iInf₂ fun F hF ↦ (Set.mem_iInter₂.mp hx F hF).symm.le)

private lemma mem_adherence_coreflectLimit_iff_adhSet_eq_one [ConvergenceApproachSpace X]
    [IsPreApproachSpace X] (A : Set X) (x : X) :
    x ∈ adherence (coreflectLimit X) A ↔ adhSet A x = 1 := by
  constructor
  · rintro ⟨F, hAF, hxF⟩
    rw [mem_coreflectLimit_iff] at hxF
    rw [adhSet_eq_iSup_grill]
    exact top_unique (hxF.symm.le.trans
      (le_iSup₂ (f := fun G (_ : A ∈ G.grill) ↦ limit G x) F hAF))
  · intro hadh1
    let r : ℕ → unitInterval := fun n ↦
      ⟨((n : ℝ) + 1) / ((n : ℝ) + 2), by positivity,
        (div_le_one (by positivity)).mpr (by linarith)⟩
    have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦
      Subtype.coe_lt_coe.mp ((div_lt_one (by positivity)).mpr (by linarith))
    have hr_mono : Monotone r := fun m n hmn ↦ by
      rw [← Subtype.coe_le_coe]
      have hm : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      change ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hexU : ∀ n : ℕ, ∃ U : Ultrafilter X, A ∈ U ∧ r n < limit (U : Filter X) x :=
      fun n ↦ by
        have hlt : r n < adhSet A x := hadh1.symm ▸ hr_lt n
        rw [adhSet_eq_iSup_ultrafilter] at hlt
        obtain ⟨U, hU⟩ := lt_iSup_iff.mp hlt
        obtain ⟨hUA, hUlim⟩ := lt_iSup_iff.mp hU
        exact ⟨U, hUA, hUlim⟩
    choose U hUA hUlim using hexU
    let D : ℕ → Set (Filter X) := fun n ↦ (fun k : ℕ ↦ (U k : Filter X)) '' Set.Ici n
    let F : ℕ → Filter X := fun n ↦ sSup (D n)
    have hDne : ∀ n : ℕ, (D n).Nonempty := fun n ↦
      ⟨(U n : Filter X), n, Set.mem_Ici.mpr le_rfl, rfl⟩
    have hFne : ∀ n : ℕ, (F n).NeBot := fun n ↦
      (U n).neBot.mono (le_sSup ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩)
    have hF_anti : Antitone F := fun m n hmn ↦ sSup_le_sSup fun H ⟨k, hk, hHk⟩ ↦
      ⟨k, hmn.trans hk, hHk⟩
    have hF_lim : ∀ n : ℕ, r n ≤ limit (F n) x := fun n ↦ by
      rw [IsPreApproachSpace.limit_sSup (hDne n) x]
      refine le_iInf₂ ?_
      rintro _ ⟨k, hk, rfl⟩
      exact (hr_mono hk).trans (hUlim k).le
    let G : Filter X := ⨅ n : ℕ, F n
    have hdir : Directed (· ≥ ·) F := fun m n ↦
      ⟨max m n, hF_anti (le_max_left m n), hF_anti (le_max_right m n)⟩
    have hGne : G.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      have hempty : (∅ : Set X) ∈ G := by rw [hbot]; exact Filter.mem_bot
      obtain ⟨n, hn⟩ := (Filter.mem_iInf_of_directed hdir ∅).mp hempty
      exact (hFne n).ne (Filter.empty_mem_iff_bot.mp hn)
    have hAgr : A ∈ G.grill := by
      have hAF0 : A ∈ F 0 := Filter.mem_sSup.mpr fun H ⟨k, _, hHk⟩ ↦ hHk ▸ hUA k
      rw [Filter.mem_grill_iff_inf_principal_neBot,
        inf_of_le_left (Filter.le_principal_iff.mpr ((iInf_le F 0) hAF0))]
      exact hGne
    have hG_lim : limit G x = 1 := by
      apply top_unique
      by_contra hnot
      have hlt1 : (limit G x : ℝ) < 1 :=
        lt_of_le_of_ne (unitInterval.le_one _) fun heq ↦ hnot (Subtype.ext heq).symm.le
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt1)
      have h12 : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hr_eq : (r n : ℝ) = 1 - 1 / ((n : ℝ) + 2) := by
        change ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 - 1 / ((n : ℝ) + 2)
        field_simp; ring
      have hle_r := Subtype.coe_le_coe.mpr ((hF_lim n).trans (limit_anti (iInf_le F n) x))
      linarith
    exact ⟨G, hAgr, (mem_coreflectLimit_iff G x).mpr hG_lim⟩

/-- Restriction of `c` from `Ap` to `Top`: for any approach space `X`,
`coreflectLimit X` is the limit operator of a topology on `X`. -/
theorem isTopological_coreflectLimit (X : Type*) [ConvergenceApproachSpace X]
    [IsApproachSpace X] :
    ∃ τ : TopologicalSpace X, coreflectLimit X = @topologicalLimit X τ := by
  have hidem : ∀ A : Set X, adherence (coreflectLimit X) (adherence (coreflectLimit X) A) =
      adherence (coreflectLimit X) A := fun A ↦ by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      ((isCechClosureOp_adherence isKentSpace_coreflectLimit).subset (adherence _ A))
    rw [mem_adherence_coreflectLimit_iff_adhSet_eq_one] at hx ⊢
    have hsub : adherence (coreflectLimit X) A = adhLevel A 1 := by
      ext y
      rw [mem_adherence_coreflectLimit_iff_adhSet_eq_one, mem_adhLevel_iff]
      exact ⟨fun h ↦ h.symm.le, fun h ↦ top_unique h⟩
    rw [hsub] at hx
    have hdiag := IsApproachSpace.diagonal A x 1
    rw [hx, one_mul] at hdiag
    exact top_unique hdiag
  exact (isTopological_iff_adherence_idem (isPretopologicalSpace_coreflectLimit X)).mpr hidem

/-- Relational topological restriction of `c` from `Ap` to `Top`. -/
theorem isTopological_coreflectConv (X : Type*) [ConvergenceApproachSpace X]
    [IsApproachSpace X] :
    ∃ τ : TopologicalSpace X,
      coreflectConv X = @ConvergenceSpace.ofTopologicalSpace X τ := by
  obtain ⟨τ, hτ⟩ := isTopological_coreflectLimit X
  refine ⟨τ, ConvergenceSpace.ext fun F x ↦ ?_⟩
  rw [converges_coreflectConv_iff X, ConvergenceSpace.converges_ofTopologicalSpace_iff,
    ← mem_coreflectLimit_iff, hτ, mem_topologicalLimit_iff]

/-- On the Euclidean approach space `ofPseudoEMetricSpace ℝ`, `reflectLimit ℝ` is not
pretopological. -/
theorem not_isPretopological_reflectLimit_real :
    @IsApproachSpace ℝ (ofPseudoEMetricSpace ℝ) ∧
      ¬ @IsPretopologicalSpace ℝ (@reflectLimit ℝ (ofPseudoEMetricSpace ℝ)) := by
  let _ := ofPseudoEMetricSpace ℝ
  refine ⟨isApproachSpace_ofPseudoEMetricSpace ℝ, fun hpre ↦ ?_⟩
  let Φ : Set (Filter ℝ) := Set.range (fun y : ℝ ↦ pure y)
  have hΦ : (0 : ℝ) ∈ ⋂ F ∈ Φ, reflectLimit ℝ F := by
    refine Set.mem_iInter₂.mpr ?_
    rintro _ ⟨y, rfl⟩
    rw [mem_reflectLimit_iff, ofPseudoEMetricSpace_limit, Filter.unitLiminf_pure,
      ← Subtype.coe_lt_coe, Set.Icc.coe_zero, expNegEDist_def, ite_eq_right (edist_ne_top y 0)]
    exact Real.exp_pos _
  have hsup : sSup Φ = ⊤ := by
    refine le_antisymm le_top fun s hs ↦ ?_
    have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦
      Filter.mem_pure.mp ((Filter.mem_sSup.mp hs) (pure y) ⟨y, rfl⟩)
    rw [huniv]; exact Filter.univ_mem
  have h0_top : (0 : ℝ) ∈ reflectLimit ℝ ⊤ := hsup ▸ hpre.2 Φ hΦ
  rw [mem_reflectLimit_iff, ofPseudoEMetricSpace_limit] at h0_top
  have hlim0 : Filter.unitLiminf (⊤ : Filter ℝ) (fun y ↦ expNegEDist (edist y 0)) = 0 := by
    rw [Filter.unitLiminf_def]
    refine le_antisymm (iSup₂_le fun s hs ↦ ?_) bot_le
    rw [Filter.mem_top.mp hs, ← Subtype.coe_le_coe, Set.Icc.coe_zero]
    by_contra hpos
    rw [not_le] at hpos
    let ε : ℝ := ((⨅ y ∈ (Set.univ : Set ℝ), expNegEDist (edist y 0) : unitInterval) : ℝ)
    obtain ⟨k, hk⟩ := exists_nat_gt (-Real.log ε)
    have hke : Real.exp (-(k : ℝ)) < ε := calc
      Real.exp (-(k : ℝ)) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
      _ = ε := Real.exp_log hpos
    have hle : ε ≤ (expNegEDist (edist (k : ℝ) 0) : ℝ) :=
      Subtype.coe_le_coe.mpr (iInf₂_le (k : ℝ) (Set.mem_univ _))
    have heq : (expNegEDist (edist (k : ℝ) 0) : ℝ) = Real.exp (-(k : ℝ)) := by
      rw [expNegEDist_def, ite_eq_right (edist_ne_top (k : ℝ) 0), edist_dist, Real.dist_eq,
        sub_zero, abs_of_nonneg (Nat.cast_nonneg k), ENNReal.toReal_ofReal (Nat.cast_nonneg k)]
    linarith
  rw [hlim0] at h0_top
  exact (lt_irrefl (0 : unitInterval)) h0_top

/-- On Euclidean `ℝ`, `reflectLimit ℝ` is not topological. -/
theorem not_isTopological_reflectLimit_real :
    ¬ ∃ τ : TopologicalSpace ℝ,
      @reflectLimit ℝ (ofPseudoEMetricSpace ℝ) = @topologicalLimit ℝ τ := by
  rintro ⟨τ, hτ⟩
  exact not_isPretopological_reflectLimit_real.2 (hτ ▸ isPretopologicalSpace_topologicalLimit)

/-- On Euclidean `ℝ`, `reflectConv ℝ` is not pretopological. -/
theorem not_isPretopological_reflectConv_real :
    ¬ @ConvergenceSpace.IsPretopological ℝ
      (@reflectConv ℝ (ofPseudoEMetricSpace ℝ)
        (@instIsFiniteDepthOfIsPseudoApproachSpace ℝ (ofPseudoEMetricSpace ℝ)
          (@instIsPseudoApproachSpaceOfIsPreApproachSpace ℝ (ofPseudoEMetricSpace ℝ)
            (isApproachSpace_ofPseudoEMetricSpace ℝ).toIsPreApproachSpace))) := by
  let _ := ofPseudoEMetricSpace ℝ
  let instFD : IsFiniteDepth ℝ :=
    @instIsFiniteDepthOfIsPseudoApproachSpace ℝ (ofPseudoEMetricSpace ℝ)
      (@instIsPseudoApproachSpaceOfIsPreApproachSpace ℝ (ofPseudoEMetricSpace ℝ)
        (isApproachSpace_ofPseudoEMetricSpace ℝ).toIsPreApproachSpace)
  let instC : ConvergenceSpace ℝ := @reflectConv ℝ (ofPseudoEMetricSpace ℝ) instFD
  intro hpre
  rw [← @isPretopologicalSpace_limitOp_iff ℝ instC] at hpre
  have hEq : @ConvergenceSpace.limitOp ℝ instC = reflectLimit ℝ := by
    ext F x
    rw [@ConvergenceSpace.mem_limitOp_iff ℝ instC,
      @converges_reflectConv_iff ℝ (ofPseudoEMetricSpace ℝ) instFD F x, mem_reflectLimit_iff]
  exact not_isPretopological_reflectLimit_real.2 (hEq ▸ hpre)

/-- Ultrafilter weight used to construct the `Option ℕ` pseudo-approach counterexample
`optNatCap`. -/
@[expose]
noncomputable def optNatWeight (x : Option ℕ) (U : Ultrafilter (Option ℕ)) :
    unitInterval := by
  classical
  exact match x with
    | some _ => 1
    | none =>
      if h : ∃ n : ℕ, U = pure (some n) then
        let n : ℕ := Classical.choose h
        ⟨1 / ((n : ℝ) + 2), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
      else 1

private lemma optNatWeight_pure_self (x : Option ℕ) : optNatWeight x (pure x) = 1 := by
  cases x with
  | none =>
    classical
    dsimp [optNatWeight]
    split_ifs with h
    · rcases h with ⟨n, hn⟩
      cases Ultrafilter.pure_injective hn
    · rfl
  | some _ => rfl

private lemma optNatWeight_none_pure_some (n : ℕ) :
    (optNatWeight none (pure (some n)) : ℝ) = 1 / ((n : ℝ) + 2) := by
  classical
  dsimp [optNatWeight]
  split_ifs with h
  · let k : ℕ := Classical.choose h
    have hn : n = k :=
      Option.some.inj (Ultrafilter.pure_injective (Classical.choose_spec h))
    change 1 / ((k : ℝ) + 2) = 1 / ((n : ℝ) + 2)
    rw [← hn]
  · exact absurd ⟨n, rfl⟩ h

private lemma optNatWeight_pos (x : Option ℕ) (U : Ultrafilter (Option ℕ)) :
    0 < optNatWeight x U := by
  cases x with
  | some _ => exact zero_lt_one
  | none =>
    classical
    dsimp [optNatWeight]
    split_ifs with h
    · rw [← Subtype.coe_lt_coe, Set.Icc.coe_zero]; positivity
    · exact zero_lt_one

/-- Genuine pseudo-approach space on `Option ℕ` whose `r`-reflection fails to be Choquet. -/
@[expose, instance_reducible]
noncomputable def optNatCap : ConvergenceApproachSpace (Option ℕ) where
  limit F x := ⨅ U : Ultrafilter (Option ℕ), ⨅ (_ : (U : Filter (Option ℕ)) ≤ F),
    optNatWeight x U
  pure_limit x := by
    apply top_unique
    refine le_iInf₂ fun (U : Ultrafilter (Option ℕ))
      (hU : (U : Filter (Option ℕ)) ≤ pure x) ↦ ?_
    have hEq : U = pure x := Ultrafilter.coe_le_coe.mp hU
    subst hEq
    exact (optNatWeight_pure_self x).symm.le
  antitone_limit F G hFG x :=
    le_iInf₂ (f := fun (U : Ultrafilter (Option ℕ)) (_ : (U : Filter (Option ℕ)) ≤ F) ↦
      optNatWeight x U) fun U hUF ↦
      iInf₂_le (f := fun (U : Ultrafilter (Option ℕ)) (_ : (U : Filter (Option ℕ)) ≤ G) ↦
        optNatWeight x U) U (hUF.trans hFG)

/-- Limit formula for `optNatCap`. -/
lemma optNatCap_limit (F : Filter (Option ℕ)) (x : Option ℕ) :
    @limit (Option ℕ) optNatCap F x =
      ⨅ U : Ultrafilter (Option ℕ), ⨅ (_ : (U : Filter (Option ℕ)) ≤ F),
        optNatWeight x U := rfl

private lemma optNatCap_limit_ultrafilter (U : Ultrafilter (Option ℕ)) (x : Option ℕ) :
    @limit (Option ℕ) optNatCap (U : Filter (Option ℕ)) x = optNatWeight x U := by
  change (⨅ W : Ultrafilter (Option ℕ),
    ⨅ (_ : (W : Filter (Option ℕ)) ≤ (U : Filter (Option ℕ))),
      optNatWeight x W) = optNatWeight x U
  apply le_antisymm
  · exact iInf₂_le (f := fun (W : Ultrafilter (Option ℕ))
      (_ : (W : Filter (Option ℕ)) ≤ (U : Filter (Option ℕ))) ↦ optNatWeight x W) U le_rfl
  · refine le_iInf₂ (f := fun (W : Ultrafilter (Option ℕ))
      (_ : (W : Filter (Option ℕ)) ≤ (U : Filter (Option ℕ))) ↦ optNatWeight x W)
      fun W hWU ↦ ?_
    have hEq : W = U := Ultrafilter.coe_le_coe.mp hWU
    subst hEq; exact le_rfl

/-- `optNatCap` is a pseudo-approach space. -/
theorem isPseudoApproachSpace_optNatCap :
    @IsPseudoApproachSpace (Option ℕ) optNatCap := by
  refine @IsPseudoApproachSpace.mk (Option ℕ) optNatCap fun F x ↦ ?_
  change (⨅ U : Ultrafilter (Option ℕ),
    ⨅ (_ : (U : Filter (Option ℕ)) ≤ F), optNatWeight x U) =
    ⨅ U : Ultrafilter (Option ℕ), ⨅ (_ : (U : Filter (Option ℕ)) ≤ F),
      @limit (Option ℕ) optNatCap (U : Filter (Option ℕ)) x
  exact iInf_congr fun U ↦ iInf_congr fun _ ↦ (optNatCap_limit_ultrafilter U x).symm

/-- `reflectConv` on `optNatCap` fails to be Choquet. -/
theorem not_isChoquet_reflectConv_option_nat :
    @IsPseudoApproachSpace (Option ℕ) optNatCap ∧
      ¬ @ConvergenceSpace.IsChoquet (Option ℕ)
        (@reflectConv (Option ℕ) optNatCap
          (@instIsFiniteDepthOfIsPseudoApproachSpace (Option ℕ) optNatCap
            isPseudoApproachSpace_optNatCap)) := by
  let _ := optNatCap
  let _ := @instIsFiniteDepthOfIsPseudoApproachSpace (Option ℕ) optNatCap
    isPseudoApproachSpace_optNatCap
  refine ⟨isPseudoApproachSpace_optNatCap, fun hch ↦ ?_⟩
  have hU : ∀ U : Ultrafilter (Option ℕ), (U : Filter (Option ℕ)) ≤ ⊤ →
      @ConvergenceSpace.Converges (Option ℕ) (reflectConv (Option ℕ))
        (U : Filter (Option ℕ)) none := fun U _ ↦ by
    rw [converges_reflectConv_iff (Option ℕ), optNatCap_limit_ultrafilter]
    exact optNatWeight_pos none U
  have htop := (@ConvergenceSpace.isChoquet_iff (Option ℕ) (reflectConv (Option ℕ))).mp hch hU
  rw [converges_reflectConv_iff (Option ℕ)] at htop
  have htop0 : limit (⊤ : Filter (Option ℕ)) none = 0 := by
    rw [← Subtype.coe_inj, Set.Icc.coe_zero]
    refine le_antisymm ?_ (unitInterval.nonneg _)
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have h12 : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hle : (limit (⊤ : Filter (Option ℕ)) none : ℝ) ≤
        (limit ((pure (some n) : Ultrafilter (Option ℕ)) : Filter (Option ℕ)) none : ℝ) :=
      Subtype.coe_le_coe.mpr (limit_anti le_top none)
    rw [optNatCap_limit_ultrafilter, optNatWeight_none_pure_some] at hle
    linarith
  rw [htop0] at htop
  exact (lt_irrefl (0 : unitInterval)) htop

/-- `reflectLimit` on `optNatCap` is not a Choquet space. -/
theorem not_isChoquetSpace_reflectLimit_option_nat :
    ¬ @IsChoquetSpace (Option ℕ) (@reflectLimit (Option ℕ) optNatCap) := by
  intro hch
  let _ := optNatCap
  let instFD : IsFiniteDepth (Option ℕ) :=
    @instIsFiniteDepthOfIsPseudoApproachSpace (Option ℕ) optNatCap
      isPseudoApproachSpace_optNatCap
  let instC : ConvergenceSpace (Option ℕ) := @reflectConv (Option ℕ) optNatCap instFD
  have hEq : @ConvergenceSpace.limitOp (Option ℕ) instC = reflectLimit (Option ℕ) := by
    ext F x
    rw [@ConvergenceSpace.mem_limitOp_iff (Option ℕ) instC,
      @converges_reflectConv_iff (Option ℕ) optNatCap instFD F x, mem_reflectLimit_iff]
  rw [← hEq, @isChoquetSpace_limitOp_iff (Option ℕ) instC] at hch
  exact not_isChoquet_reflectConv_option_nat.2 hch

/-- Repaired `PsTop` reflection: `choquetModification (reflectLimit X)` is Choquet. -/
theorem isChoquetSpace_choquetModification_reflectLimit (X : Type*)
    [ConvergenceApproachSpace X] :
    IsChoquetSpace (choquetModification (reflectLimit X)) :=
  isChoquetSpace_choquetModification isKentSpace_reflectLimit.2

/-- Universal property of `choquetModification (reflectLimit X)` for Choquet targets. -/
theorem isContinuous_choquetModification_reflectLimit_iff [ConvergenceApproachSpace X]
    {L : Filter Y → Set Y} (hL : IsChoquetSpace L) (f : X → Y) :
    IsContinuous (choquetModification (reflectLimit X)) L f ↔
      IsContinuous (reflectLimit X) L f := by
  constructor
  · exact fun hf ↦ hf.comp (isFiner_iff_isContinuous_id.mp
      (isFiner_choquetModification isKentSpace_reflectLimit.1))
  · intro hf F x hx
    refine hL.2 fun W hWF ↦ ?_
    have hne : (F ⊓ Filter.comap f (W : Filter Y)).NeBot := by
      rw [Filter.inf_neBot_iff]
      intro s hs t ht
      obtain ⟨u, huW, hut⟩ := Filter.mem_comap.mp ht
      by_contra hdisj
      have huc : uᶜ ∈ Filter.map f F := Filter.mem_of_superset (Filter.image_mem_map hs)
        fun _ ⟨y, hys, hyeq⟩ hyu ↦ by
          have hyfu : f y ∈ u := hyeq ▸ hyu
          exact hdisj ⟨y, hys, hut hyfu⟩
      exact W.empty_notMem (Set.inter_compl_self u ▸ Filter.inter_mem huW (hWF huc))
    let U : Ultrafilter X := Ultrafilter.of (F ⊓ Filter.comap f (W : Filter Y))
    have hUW : U.map f = W := Ultrafilter.coe_le_coe.mp
      ((Filter.map_mono ((Ultrafilter.of_le _).trans inf_le_right)).trans Filter.map_comap_le)
    simpa [← hUW] using hf (mem_choquetModification_iff.mp hx U
      ((Ultrafilter.of_le _).trans inf_le_left))

/-- Repaired `PrTop` reflection: `pretopologicalModification (reflectLimit X)` is
pretopological. -/
theorem isPretopologicalSpace_pretopologicalModification_reflectLimit (X : Type*)
    [ConvergenceApproachSpace X] :
    IsPretopologicalSpace (pretopologicalModification (reflectLimit X)) :=
  isPretopologicalSpace_pretopologicalModification isKentSpace_reflectLimit.2

/-- Universal property of `pretopologicalModification (reflectLimit X)` for pretopological
targets. -/
theorem isContinuous_pretopologicalModification_reflectLimit_iff [ConvergenceApproachSpace X]
    {L : Filter Y → Set Y} (hL : IsPretopologicalSpace L) (f : X → Y) :
    IsContinuous (pretopologicalModification (reflectLimit X)) L f ↔
      IsContinuous (reflectLimit X) L f := by
  constructor
  · exact fun hf ↦ hf.comp (isFiner_iff_isContinuous_id.mp
      (isFiner_pretopologicalModification (reflectLimit X)))
  · intro hf F x hx
    rw [mem_pretopologicalModification_iff] at hx
    refine hL.mem_iff_le_nhds.mpr ((Filter.map_mono hx).trans ?_)
    rw [Filter.map_le_iff_le_comap, nhds_def]
    exact sSup_le fun G hxG ↦ Filter.map_le_iff_le_comap.mp
      (le_sSup (s := {H : Filter Y | f x ∈ L H}) (hf hxG))

/-- Repaired `Top` reflection: `topologicalModification (reflectLimit X)` is topological. -/
theorem isTopological_topologicalModification_reflectLimit (X : Type*)
    [ConvergenceApproachSpace X] :
    ∃ τ : TopologicalSpace X, topologicalModification (reflectLimit X) = @topologicalLimit X τ :=
  ⟨TopologicalSpace.cechClosureTopology (adherence (reflectLimit X))
      (isCechClosureOp_adherence isKentSpace_reflectLimit),
    (topologicalLimit_cechClosureTopology_adherence isKentSpace_reflectLimit).symm⟩

/-- Universal property of `topologicalModification (reflectLimit X)` for topological targets. -/
theorem isContinuous_topologicalModification_reflectLimit_iff [ConvergenceApproachSpace X]
    [TopologicalSpace Y] (f : X → Y) :
    IsContinuous (topologicalModification (reflectLimit X)) (topologicalLimit Y) f ↔
      IsContinuous (reflectLimit X) (topologicalLimit Y) f := by
  constructor
  · exact fun hf ↦ hf.comp (isFiner_iff_isContinuous_id.mp
      (isFiner_topologicalModification (reflectLimit X)))
  · intro hf F x hx
    rw [@mem_topologicalLimit_iff_opens Y _]
    intro U hU hfxU
    by_contra hUF
    have hfc_cl : IsClosed (reflectLimit X) (f ⁻¹' U)ᶜ := by
      intro G hGc y hyG
      by_contra hyfU
      have hUy : f y ∈ U := by simpa using hyfU
      have hUG : U ∈ Filter.map f G :=
        (@mem_topologicalLimit_iff_opens Y _ (Filter.map f G) (f y)).mp (hf hyG) U hU hUy
      exact Filter.mem_grill_iff_compl_notMem.mp hGc
        (by simpa only [compl_compl, Filter.mem_map] using hUG)
    have hfUc : (f ⁻¹' U)ᶜ ∈ F.grill := Filter.mem_grill_iff_compl_notMem.mpr
      (by simpa only [compl_compl, Filter.mem_map] using hUF)
    exact (hx (f ⁻¹' U)ᶜ hfUc hfc_cl) hfxU

end Papers.arxiv_2506_10951
end
