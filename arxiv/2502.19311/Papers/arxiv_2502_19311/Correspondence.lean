module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmüller, "Faithful Logic
   Embeddings in HOL -- Deep and Shallow", arXiv:2502.19311 (v3),
   https://arxiv.org/abs/2502.19311. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19311.Embeddings

/-!
# Sahlqvist Correspondences and S5 Schema Derivations across Modal Embeddings

Formalization of the Sahlqvist correspondence results for axioms $M$, $B$, and $4$ and the derived
**KB** / **K4B** modal theorems across minimal shallow, maximal shallow, and deep embeddings,
together with canonical bridges to `PaperLib.Logic.Modal.Correspondence`, from Christoph
Benzmüller, *Faithful Logic Embeddings in HOL -- Deep and Shallow* (`arXiv:2502.19311v3`,
Section 2, Section 8, and Appendix `PMLinHOL_*_tests`), under standard Lean axioms.

## Main declarations

- `cM_min`, `cBa_min`, `cBb_min`, `cB_min`, `c4a_min`, `c4b_min`, `c4_min`: Sahlqvist
  correspondences in minimal shallow HOL.
- `cM_max`, `cBa_max`, `cBb_max`, `cB_max`, `c4a_max`, `c4b_max`, `c4_max`: Sahlqvist
  correspondences in maximal shallow HOL.
- `cM_deep`, `cBa_deep`, `cBb_deep`, `cB_deep`, `c4a_deep`, `c4b_deep`, `c4_deep`: Sahlqvist
  correspondences in the deep embedding.
- `cM_deep_iff_setRel_axiomT`, `cB_deep_iff_setRel_axiomB`, `c4_deep_iff_setRel_axiomFour`:
  bridges to `PaperLib.Logic.Modal.Correspondence`.
- `kb_theorem_min`, `k4b_theorem_min`, `kb_theorem_max`, `k4b_theorem_max`, `kb_theorem_deep`,
  `k4b_theorem_deep`: derived **KB** and **K4B** validity theorems across all three embeddings.
-/

public section

namespace Papers.arxiv_2502_19311

universe u v

/-! ### Sahlqvist correspondences across all three embeddings and PaperLib bridges -/

section SahlqvistCorrespondence

section MinShallowCorr
variable {w : Type v}

/-- Sahlqvist correspondence for reflexivity and axiom M in minimal shallow HOL. -/
theorem cM_min {R : w → w → Prop} :
    Std.Refl R ↔ ∀ φ : MinShallowFormula w, ValM (impM (boxM R φ) φ) := by
  refine ⟨fun hRefl φ ↦ valM_iff.mpr fun x ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · exact relativeTruthM_iff.mpr (impM_apply.mpr fun hbox ↦ boxM_apply.mp hbox x (hRefl.refl x))
  · have hx := relativeTruthM_iff.mp (valM_iff.mp (h (fun v ↦ R x v)) x)
    exact impM_apply.mp hx (boxM_apply.mpr fun _ hv ↦ hv)

/-- Soundness direction of Sahlqvist correspondence for symmetry and axiom B in minimal shallow
HOL. -/
theorem cBa_min {R : w → w → Prop} :
    Std.Symm R → ∀ φ : MinShallowFormula w, ValM (impM φ (boxM R (diaM R φ))) := by
  intro hSymm φ
  simp only [valM_iff, relativeTruthM_iff, impM_apply, boxM_apply, diaM_apply]
  exact fun x hφ v hxv ↦ ⟨x, hSymm.symm _ _ hxv, hφ⟩

/-- Completeness direction of Sahlqvist correspondence for symmetry and axiom B in minimal shallow
HOL. -/
theorem cBb_min {R : w → w → Prop} :
    (∀ φ : MinShallowFormula w, ValM (impM φ (boxM R (diaM R φ)))) → Std.Symm R := by
  intro h
  refine ⟨fun x y hxy ↦ ?_⟩
  have hx := relativeTruthM_iff.mp (valM_iff.mp (h (fun v ↦ v = x)) x)
  obtain ⟨z, hyz, hzx⟩ := diaM_apply.mp (boxM_apply.mp (impM_apply.mp hx rfl) y hxy)
  exact hzx ▸ hyz

/-- Sahlqvist correspondence for symmetry and axiom B in minimal shallow HOL. -/
theorem cB_min {R : w → w → Prop} :
    Std.Symm R ↔ ∀ φ : MinShallowFormula w, ValM (impM φ (boxM R (diaM R φ))) :=
  ⟨cBa_min, cBb_min⟩

/-- Soundness direction of Sahlqvist correspondence for transitivity and axiom 4 in minimal
shallow HOL. -/
theorem c4a_min {R : w → w → Prop} :
    IsTrans w R → ∀ φ : MinShallowFormula w, ValM (impM (boxM R φ) (boxM R (boxM R φ))) := by
  intro hTrans φ
  simp only [valM_iff, relativeTruthM_iff, impM_apply, boxM_apply]
  exact fun _ hbox v hxv u hvu ↦ hbox u (hTrans.trans _ _ _ hxv hvu)

/-- Completeness direction of Sahlqvist correspondence for transitivity and axiom 4 in minimal
shallow HOL. -/
theorem c4b_min {R : w → w → Prop} :
    (∀ φ : MinShallowFormula w, ValM (impM (boxM R φ) (boxM R (boxM R φ)))) → IsTrans w R := by
  intro h
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  have hx := valM_iff.mp (h (fun v ↦ R x v)) x
  simp only [relativeTruthM_iff, impM_apply, boxM_apply] at hx
  exact hx (fun _ hv ↦ hv) y hxy z hyz

/-- Sahlqvist correspondence for transitivity and axiom 4 in minimal shallow HOL. -/
theorem c4_min {R : w → w → Prop} :
    IsTrans w R ↔ ∀ φ : MinShallowFormula w, ValM (impM (boxM R φ) (boxM R (boxM R φ))) :=
  ⟨c4a_min, c4b_min⟩

end MinShallowCorr

section MaxShallowCorr
variable {S : Type u} {w : Type v}

/-- Sahlqvist correspondence for reflexivity and axiom M in maximal shallow HOL. -/
theorem cM_max {R : w → w → Prop} :
    Std.Refl R ↔
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (impS (boxS φ) φ) := by
  refine ⟨fun hRefl φ W V x hx ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · exact relativeTruthS_iff.mpr
      (impS_apply.mpr fun hbox ↦ boxS_apply.mp hbox x hx (hRefl.refl x))
  · have hx := relativeTruthS_iff.mp
      (h (fun _ _ _ v ↦ R x v) Set.univ (fun _ ↦ ∅) x trivial)
    exact impS_apply.mp hx (boxS_apply.mpr fun _ _ hv ↦ hv)

/-- Soundness direction of Sahlqvist correspondence for symmetry and axiom B in maximal shallow
HOL. -/
theorem cBa_max {R : w → w → Prop} :
    Std.Symm R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (impS φ (boxS (diaS φ))) := by
  intro hSymm φ W V x hx
  simp only [relativeTruthS_iff, impS_apply, boxS_apply, diaS_apply]
  exact fun hφ v _ hxv ↦ ⟨x, hx, hSymm.symm _ _ hxv, hφ⟩

/-- Completeness direction of Sahlqvist correspondence for symmetry and axiom B in maximal shallow
HOL. -/
theorem cBb_max {R : w → w → Prop} :
    (∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (impS φ (boxS (diaS φ)))) →
      Std.Symm R := by
  intro h
  refine ⟨fun x y hxy ↦ ?_⟩
  have hx := relativeTruthS_iff.mp
    (h (fun _ _ _ v ↦ v = x) Set.univ (fun _ ↦ ∅) x trivial)
  obtain ⟨z, _, hyz, hzx⟩ := diaS_apply.mp (boxS_apply.mp (impS_apply.mp hx rfl) y trivial hxy)
  exact hzx ▸ hyz

/-- Sahlqvist correspondence for symmetry and axiom B in maximal shallow HOL. -/
theorem cB_max {R : w → w → Prop} :
    Std.Symm R ↔
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (impS φ (boxS (diaS φ))) :=
  ⟨cBa_max, cBb_max⟩

/-- Soundness direction of Sahlqvist correspondence for transitivity and axiom 4 in maximal
shallow HOL. -/
theorem c4a_max {R : w → w → Prop} :
    IsTrans w R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (impS (boxS φ) (boxS (boxS φ))) := by
  intro hTrans φ W V x _
  simp only [relativeTruthS_iff, impS_apply, boxS_apply]
  exact fun hbox v _ hxv u hu hvu ↦ hbox u hu (hTrans.trans _ _ _ hxv hvu)

/-- Completeness direction of Sahlqvist correspondence for transitivity and axiom 4 in maximal
shallow HOL. -/
theorem c4b_max {R : w → w → Prop} :
    (∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (impS (boxS φ) (boxS (boxS φ)))) →
      IsTrans w R := by
  intro h
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  have hx := h (fun _ _ _ v ↦ R x v) Set.univ (fun _ ↦ ∅) x trivial
  simp only [relativeTruthS_iff, impS_apply, boxS_apply] at hx
  exact hx (fun _ _ hv ↦ hv) y trivial hxy z trivial hyz

/-- Sahlqvist correspondence for transitivity and axiom 4 in maximal shallow HOL. -/
theorem c4_max {R : w → w → Prop} :
    IsTrans w R ↔
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (impS (boxS φ) (boxS (boxS φ))) :=
  ⟨c4a_max, c4b_max⟩

end MaxShallowCorr

section DeepCorr
variable {S : Type u} {w : Type v}

/-- Sahlqvist correspondence for reflexivity and axiom M in the deep embedding (for nonempty
signature `S`). -/
theorem cM_deep [Nonempty S] {R : w → w → Prop} :
    Std.Refl R ↔
      ∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (.imp (.box φ) φ) := by
  refine ⟨fun hRefl φ W V x hx ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · exact relativeTruthD_imp.mpr fun hbox ↦ relativeTruthD_box.mp hbox x hx (hRefl.refl x)
  · obtain ⟨p₀⟩ := ‹Nonempty S›
    have hx := relativeTruthD_imp.mp (h (.atm p₀) Set.univ (fun _ ↦ {v | R x v}) x trivial)
    exact relativeTruthD_atm.mp (hx (relativeTruthD_box.mpr fun _ _ hv ↦
      relativeTruthD_atm.mpr hv))

/-- Soundness direction of Sahlqvist correspondence for symmetry and axiom B in the deep
embedding. -/
theorem cBa_deep {R : w → w → Prop} :
    Std.Symm R →
      ∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (.imp φ (.box (diaD φ))) := by
  intro hSymm φ W V x hx
  simp only [relativeTruthD_imp, relativeTruthD_box, relativeTruthD_diaD]
  exact fun hφ v _ hxv ↦ ⟨x, hx, hSymm.symm _ _ hxv, hφ⟩

/-- Completeness direction of Sahlqvist correspondence for symmetry and axiom B in the deep
embedding (for nonempty signature `S`). -/
theorem cBb_deep [Nonempty S] {R : w → w → Prop} :
    (∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (.imp φ (.box (diaD φ)))) →
      Std.Symm R := by
  intro h
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨p₀⟩ := ‹Nonempty S›
  have hx := relativeTruthD_imp.mp (h (.atm p₀) Set.univ (fun _ ↦ {x}) x trivial)
  obtain ⟨z, _, hyz, hzx⟩ := relativeTruthD_diaD.mp
    (relativeTruthD_box.mp (hx (relativeTruthD_atm.mpr rfl)) y trivial hxy)
  rw [relativeTruthD_atm, Set.mem_singleton_iff] at hzx
  exact hzx ▸ hyz

/-- Sahlqvist correspondence for symmetry and axiom B in the deep embedding. -/
theorem cB_deep [Nonempty S] {R : w → w → Prop} :
    Std.Symm R ↔
      ∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (.imp φ (.box (diaD φ))) :=
  ⟨cBa_deep, cBb_deep⟩

/-- Soundness direction of Sahlqvist correspondence for transitivity and axiom 4 in the deep
embedding. -/
theorem c4a_deep {R : w → w → Prop} :
    IsTrans w R →
      ∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (.imp (.box φ) (.box (.box φ))) := by
  intro hTrans φ W V x _
  simp only [relativeTruthD_imp, relativeTruthD_box]
  exact fun hbox v _ hxv u hu hvu ↦ hbox u hu (hTrans.trans _ _ _ hxv hvu)

/-- Completeness direction of Sahlqvist correspondence for transitivity and axiom 4 in the deep
embedding (for nonempty signature `S`). -/
theorem c4b_deep [Nonempty S] {R : w → w → Prop} :
    (∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (.imp (.box φ) (.box (.box φ)))) →
      IsTrans w R := by
  intro h
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  obtain ⟨p₀⟩ := ‹Nonempty S›
  have hx := h (.atm p₀) Set.univ (fun _ ↦ {v | R x v}) x trivial
  simp only [relativeTruthD_imp, relativeTruthD_box, relativeTruthD_atm] at hx
  exact hx (fun _ _ hv ↦ hv) y trivial hxy z trivial hyz

/-- Sahlqvist correspondence for transitivity and axiom 4 in the deep embedding. -/
theorem c4_deep [Nonempty S] {R : w → w → Prop} :
    IsTrans w R ↔
      ∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (.imp (.box φ) (.box (.box φ))) :=
  ⟨c4a_deep, c4b_deep⟩

/-- `SetRel.IsRefl` on `{p | R p.1 p.2}` agrees with `Std.Refl R`. -/
theorem setRel_isRefl_iff_refl (R : w → w → Prop) :
    SetRel.IsRefl ({p : w × w | R p.1 p.2} : SetRel w w) ↔ Std.Refl R :=
  ⟨fun h ↦ ⟨fun x ↦ h.refl x⟩, fun h ↦ ⟨h.refl⟩⟩

/-- `SetRel.IsSymm` on `{p | R p.1 p.2}` agrees with `Std.Symm R`. -/
theorem setRel_isSymm_iff_symm (R : w → w → Prop) :
    SetRel.IsSymm ({p : w × w | R p.1 p.2} : SetRel w w) ↔ Std.Symm R :=
  ⟨fun h ↦ ⟨fun _ _ hxy ↦ h.symm _ _ hxy⟩, fun h ↦ ⟨fun _ _ hxy ↦ h.symm _ _ hxy⟩⟩

/-- `SetRel.IsTrans` on `{p | R p.1 p.2}` agrees with `IsTrans w R`. -/
theorem setRel_isTrans_iff_trans (R : w → w → Prop) :
    SetRel.IsTrans ({p : w × w | R p.1 p.2} : SetRel w w) ↔ IsTrans w R :=
  ⟨fun h ↦ ⟨fun _ _ _ hxy hyz ↦ h.trans _ _ _ hxy hyz⟩,
    fun h ↦ ⟨fun _ _ _ hxy hyz ↦ h.trans _ _ _ hxy hyz⟩⟩

/-- Bridge between deep correspondence `cM_deep` and
`SetRel.isRefl_iff_forall_validOnFrame_axiomT` from `PaperLib.Logic.Modal.Correspondence`. -/
theorem cM_deep_iff_setRel_axiomT [Nonempty S] (R : w → w → Prop) :
    (∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (.imp (.box φ) φ)) ↔
      ∀ ψ : ModalFormula S,
        (ψ.box.imp ψ).ValidOnFrame ({p : w × w | R p.1 p.2} : SetRel w w) := by
  obtain ⟨p₀⟩ := ‹Nonempty S›
  exact (cM_deep (S := S) (R := R)).symm.trans
    ((setRel_isRefl_iff_refl R).symm.trans (SetRel.isRefl_iff_forall_validOnFrame_axiomT p₀))

/-- Bridge between deep correspondence `cB_deep` and
`SetRel.isSymm_iff_forall_validOnFrame_axiomB` from `PaperLib.Logic.Modal.Correspondence`. -/
theorem cB_deep_iff_setRel_axiomB [Nonempty S] (R : w → w → Prop) :
    (∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (.imp φ (.box (diaD φ)))) ↔
      ∀ ψ : ModalFormula S,
        (ψ.imp ψ.dia.box).ValidOnFrame ({p : w × w | R p.1 p.2} : SetRel w w) := by
  obtain ⟨p₀⟩ := ‹Nonempty S›
  exact (cB_deep (S := S) (R := R)).symm.trans
    ((setRel_isSymm_iff_symm R).symm.trans (SetRel.isSymm_iff_forall_validOnFrame_axiomB p₀))

/-- Bridge between deep correspondence `c4_deep` and
`SetRel.isTrans_iff_forall_validOnFrame_axiomFour` from
`PaperLib.Logic.Modal.Correspondence`. -/
theorem c4_deep_iff_setRel_axiomFour [Nonempty S] (R : w → w → Prop) :
    (∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (.imp (.box φ) (.box (.box φ)))) ↔
      ∀ ψ : ModalFormula S,
        (ψ.box.imp ψ.box.box).ValidOnFrame ({p : w × w | R p.1 p.2} : SetRel w w) := by
  obtain ⟨p₀⟩ := ‹Nonempty S›
  exact (c4_deep (S := S) (R := R)).symm.trans
    ((setRel_isTrans_iff_trans R).symm.trans
      (SetRel.isTrans_iff_forall_validOnFrame_axiomFour p₀))

end DeepCorr

end SahlqvistCorrespondence

/-! ### Derived KB and K4B principles across all three embeddings -/

section DerivedKBAndK4B

section MinShallowS5
variable {w : Type v}

/-- On every symmetric frame, Church–Rosser $\Diamond^m\Box^m\varphi \supset^m
\Box^m\Diamond^m\varphi$ is valid in minimal shallow HOL (`KB`). -/
theorem kb_theorem_min {R : w → w → Prop} :
    Std.Symm R →
      ∀ φ : MinShallowFormula w, ValM (impM (diaM R (boxM R φ)) (boxM R (diaM R φ))) := by
  intro hSymm φ
  simp only [valM_iff, relativeTruthM_iff, impM_apply, diaM_apply, boxM_apply]
  exact fun x ⟨u, hxu, hbox⟩ v hxv ↦ ⟨x, hSymm.symm _ _ hxv, hbox x (hSymm.symm _ _ hxu)⟩

/-- On every symmetric and transitive frame, linearity
$\Box^m(\Box^m\varphi \supset^m \Box^m\psi) \lor^m \Box^m(\Box^m\psi \supset^m \Box^m\varphi)$
is valid in minimal shallow HOL (`K4B`). -/
theorem k4b_theorem_min {R : w → w → Prop} :
    Std.Symm R ∧ IsTrans w R →
      ∀ φ ψ : MinShallowFormula w,
        ValM (orM (boxM R (impM (boxM R φ) (boxM R ψ)))
          (boxM R (impM (boxM R ψ) (boxM R φ)))) := by
  rintro ⟨hSymm, hTrans⟩ φ ψ
  refine valM_iff.mpr fun x ↦ relativeTruthM_iff.mpr (orM_apply.mpr ?_)
  by_cases h : boxM R (impM (boxM R φ) (boxM R ψ)) x
  · exact Or.inl h
  · right
    rw [boxM_apply] at h ⊢; push Not at h
    obtain ⟨u, hxu, himp⟩ := h
    have hboxφ := (Classical.not_imp.mp (impM_apply.not.mp himp)).1
    exact fun v hxv ↦ impM_apply.mpr fun _ ↦ boxM_apply.mpr fun y hvy ↦
      boxM_apply.mp hboxφ y (hTrans.trans _ _ _ (hTrans.trans _ _ _ (hSymm.symm _ _ hxu) hxv) hvy)

end MinShallowS5

section MaxShallowS5
variable {S : Type u} {w : Type v}

/-- On every symmetric frame, Church–Rosser $\Diamond^s\Box^s\varphi \supset^s
\Box^s\Diamond^s\varphi$ is valid in maximal shallow HOL (`KB`). -/
theorem kb_theorem_max {R : w → w → Prop} :
    Std.Symm R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (impS (diaS (boxS φ)) (boxS (diaS φ))) := by
  intro hSymm φ W V x hx
  simp only [relativeTruthS_iff, impS_apply, diaS_apply, boxS_apply]
  exact fun ⟨u, _, hxu, hbox⟩ v _ hxv ↦
    ⟨x, hx, hSymm.symm _ _ hxv, hbox x hx (hSymm.symm _ _ hxu)⟩

/-- On every symmetric and transitive frame, linearity
$\Box^s(\Box^s\varphi \supset^s \Box^s\psi) \lor^s \Box^s(\Box^s\psi \supset^s \Box^s\varphi)$
is valid in maximal shallow HOL (`K4B`). -/
theorem k4b_theorem_max {R : w → w → Prop} :
    Std.Symm R ∧ IsTrans w R →
      ∀ (φ ψ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x
          (orS (boxS (impS (boxS φ) (boxS ψ))) (boxS (impS (boxS ψ) (boxS φ)))) := by
  rintro ⟨hSymm, hTrans⟩ φ ψ W V x _
  rw [relativeTruthS_iff, orS_apply]
  by_cases h : boxS (impS (boxS φ) (boxS ψ)) W R V x
  · exact Or.inl h
  · right
    rw [boxS_apply] at h ⊢; push Not at h
    obtain ⟨u, _, hxu, himp⟩ := h
    have hboxφ := (Classical.not_imp.mp (impS_apply.not.mp himp)).1
    exact fun v _ hxv ↦ impS_apply.mpr fun _ ↦ boxS_apply.mpr fun y hy hvy ↦
      boxS_apply.mp hboxφ y hy
        (hTrans.trans _ _ _ (hTrans.trans _ _ _ (hSymm.symm _ _ hxu) hxv) hvy)

end MaxShallowS5

section DeepS5
variable {S : Type u} {w : Type v}

/-- On every symmetric frame, Church–Rosser $\Diamond^d\Box^d\varphi \supset^d
\Box^d\Diamond^d\varphi$ is valid in the deep embedding (`KB`). -/
theorem kb_theorem_deep {R : w → w → Prop} :
    Std.Symm R →
      ∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (.imp (diaD (.box φ)) (.box (diaD φ))) := by
  intro hSymm φ W V x hx
  simp only [relativeTruthD_imp, relativeTruthD_diaD, relativeTruthD_box]
  exact fun ⟨u, _, hxu, hbox⟩ v _ hxv ↦
    ⟨x, hx, hSymm.symm _ _ hxv, hbox x hx (hSymm.symm _ _ hxu)⟩

/-- On every symmetric and transitive frame, linearity
$\Box^d(\Box^d\varphi \supset^d \Box^d\psi) \lor^d \Box^d(\Box^d\psi \supset^d \Box^d\varphi)$
is valid in the deep embedding (`K4B`). -/
theorem k4b_theorem_deep {R : w → w → Prop} :
    Std.Symm R ∧ IsTrans w R →
      ∀ (φ ψ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x
          (orD (.box (.imp (.box φ) (.box ψ))) (.box (.imp (.box ψ) (.box φ)))) := by
  rintro ⟨hSymm, hTrans⟩ φ ψ W V x _
  rw [relativeTruthD_orD]
  by_cases h : relativeTruthD W R V x (.box (.imp (.box φ) (.box ψ)))
  · exact Or.inl h
  · right
    rw [relativeTruthD_box] at h ⊢; push Not at h
    obtain ⟨u, _, hxu, himp⟩ := h
    have hboxφ := (Classical.not_imp.mp (relativeTruthD_imp.not.mp himp)).1
    exact fun v _ hxv ↦ relativeTruthD_imp.mpr fun _ ↦ relativeTruthD_box.mpr fun y hy hvy ↦
      relativeTruthD_box.mp hboxφ y hy
        (hTrans.trans _ _ _ (hTrans.trans _ _ _ (hSymm.symm _ _ hxu) hxv) hvy)

end DeepS5

end DerivedKBAndK4B

end Papers.arxiv_2502_19311
