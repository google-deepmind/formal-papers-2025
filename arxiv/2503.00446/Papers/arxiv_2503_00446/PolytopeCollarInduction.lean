module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00446.PolytopeCollarFields

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Downward Induction for Coherent Dual-Slack Vector Fields (`arXiv:2503.00446`, Proposition 3.7)

Completes the downward codimension induction (`k = n, n - 1, ..., 1`) on the face nerve of a
compact simple $H$-polytope `P : GeomHPolytope F n`, producing a global coherent system of
$C^\infty$ dual-slack vector fields `exists_coherentDualSlackSystem`.

## Formalization notes

None in Proposition 3.7.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Filter Function Metric Set Topology
open scoped ContDiff

section DownwardInduction

private theorem exists_coherence_loc_eq_of_mem {F : Type*} {n : ℕ} [Fintype F]
    [DecidableEq F] {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {k : ℕ} {V : Finset F → Set (Fin n → ℝ)}
    {e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ)} {η : Finset F → ℝ}
    (hIH : IsCoherentDualSlackSystem P (k + 1) V e η)
    {σ τ : Finset F} (hστ : σ ⊂ τ) (hk : σ.card = k) (hτ : τ ∈ P.geomNerve)
    {g : F} (hg_τ : g ∈ τ) (hg_not_σ : g ∉ σ)
    {Wg' Wtilde_g W_g : Set (Fin n → ℝ)} {u_g : F → Fin n → ℝ} {π_g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hWg'_open : IsOpen Wg') (hWg'_face : P.faceSet (insert g σ) ⊆ Wg')
    (hWtilde_open : IsOpen Wtilde_g) (hWtilde_face : P.faceSet (insert g σ) ⊆ Wtilde_g)
    (hπ_g : ∀ x ∈ faceAffine P (insert g σ), ∀ s : ℝ,
      x + s • u_g g ∈ Wtilde_g →
      x + s • e (insert g σ) g x ∈ W_g ∧ π_g (x + s • e (insert g σ) g x) = x) :
    ∃ (O : Set (Fin n → ℝ)) (δ : ℝ),
      IsOpen O ∧ P.faceSet τ ⊆ O ∧ O ⊆ V τ ∧ 0 < δ ∧
      ∀ x ∈ O ∩ faceAffine P τ, ∀ s : F → ℝ, (∀ f ∈ τ \ σ, |s f| < δ) →
        x + ∑ f ∈ τ \ σ, s f • e τ f x ∈ Wg' ∧
        ∀ h ∈ σ, e (insert g σ) h (π_g (x + ∑ f ∈ τ \ σ, s f • e τ f x)) = e τ h x := by
  have hσg_sub_τ : insert g σ ⊆ τ := Finset.insert_subset_iff.mpr ⟨hg_τ, hστ.subset⟩
  have hσg_nerve : insert g σ ∈ P.geomNerve :=
    GeomHPolytope.mem_geomNerve_iff.mpr
      ((GeomHPolytope.mem_geomNerve_iff.mp hτ).mono (P.faceSet_anti hσg_sub_τ))
  have hσg_card : k + 1 ≤ (insert g σ).card := by
    rw [Finset.card_insert_of_notMem hg_not_σ, hk]
  have hτ_card : k + 1 ≤ τ.card := by have := Finset.card_lt_card hστ; omega
  obtain ⟨O₁, δ₁, hO₁_open, hO₁_face, hO₁_sub, hδ₁_pos, hcoh₁⟩ :=
    hIH.coherence (insert g σ) hσg_nerve hσg_card τ hτ hσg_sub_τ
  have hcont_y : ContinuousOn (fun p : (Fin n → ℝ) × (F → ℝ) ↦
      p.1 + ∑ f ∈ τ \ σ, p.2 f • e τ f p.1) (O₁ ×ˢ Set.univ) :=
    continuousOn_fst.add (continuousOn_finset_sum' fun f hf ↦
      ((continuous_apply f).comp continuous_snd).continuousOn.smul
        (((hIH.contDiff τ hτ hτ_card f (Finset.sdiff_subset hf)).continuousOn.mono hO₁_sub).comp
          continuousOn_fst fun p hp ↦ hp.1))
  have hcont_u : ContinuousOn (fun p : (Fin n → ℝ) × (F → ℝ) ↦
      (p.1 + ∑ f ∈ τ \ insert g σ, p.2 f • e τ f p.1) + p.2 g • u_g g) (O₁ ×ˢ Set.univ) :=
    ((continuousOn_fst : ContinuousOn Prod.fst (O₁ ×ˢ Set.univ)).add
      (continuousOn_finset_sum' fun f hf ↦
        ((continuous_apply f).comp continuous_snd).continuousOn.smul
          (((hIH.contDiff τ hτ hτ_card f (Finset.sdiff_subset hf)).continuousOn.mono
            hO₁_sub).comp continuousOn_fst fun (p : (Fin n → ℝ) × (F → ℝ)) hp ↦ hp.1))).add
      (((continuous_apply g).comp continuous_snd).continuousOn.smul continuousOn_const)
  obtain ⟨O, δa, hO_open, hO_face, hO_sub, hδa_pos, hO_prop⟩ :=
    exists_tube_nhds_on_finset (τ \ σ)
      (Φ := fun x s ↦ (x + ∑ f ∈ τ \ σ, s f • e τ f x,
        (x + ∑ f ∈ τ \ insert g σ, s f • e τ f x) + s g • u_g g))
      (hP.isCompact_faceSet τ) hO₁_open hO₁_face (hWg'_open.prod hWtilde_open)
      (hcont_y.prodMk hcont_u)
      (fun x hx ↦ ⟨by simpa using hWg'_face (P.faceSet_anti hσg_sub_τ hx),
        by simpa using hWtilde_face (P.faceSet_anti hσg_sub_τ hx)⟩)
      fun x _ s₁ s₂ h ↦ by
        have hg_in : g ∈ τ \ σ := Finset.mem_sdiff.mpr ⟨hg_τ, hg_not_σ⟩
        have hs1 : ∑ f ∈ τ \ σ, s₁ f • e τ f x = ∑ f ∈ τ \ σ, s₂ f • e τ f x :=
          Finset.sum_congr rfl fun f hf ↦ by rw [h f hf]
        have hs2 : ∑ f ∈ τ \ insert g σ, s₁ f • e τ f x =
            ∑ f ∈ τ \ insert g σ, s₂ f • e τ f x :=
          Finset.sum_congr rfl fun f hf ↦ by
            rw [h f (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hf).1,
              fun hc ↦ (Finset.mem_sdiff.mp hf).2 (Finset.mem_insert_of_mem hc)⟩)]
        rw [hs1, hs2, h g hg_in]
  refine ⟨O, min δa δ₁, hO_open, hO_face, fun _ hx ↦ hO₁_sub (hO_sub hx),
    lt_min hδa_pos hδ₁_pos, fun x hx s hs ↦ ?_⟩
  have htube := hO_prop x hx.1 s fun f hf ↦ (hs f hf).trans_le (min_le_left _ _)
  refine ⟨htube.1, ?_⟩
  let y' : Fin n → ℝ := x + ∑ f ∈ τ \ insert g σ, s f • e τ f x
  have hy'_aff : y' ∈ faceAffine P (insert g σ) := by
    rw [mem_faceAffine_iff]
    intro h hh
    have hxh : P.normal h ⬝ᵥ x = P.bound h := by
      have := mem_faceAffine_iff.mp hx.2 h (hσg_sub_τ hh)
      rwa [GeomHPolytope.slack_apply, sub_eq_zero, eq_comm] at this
    rw [GeomHPolytope.slack_apply]
    simp only [y', dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul, hxh]
    have hsum0 : ∑ f ∈ τ \ insert g σ, s f * (P.normal h ⬝ᵥ e τ f x) = 0 :=
      Finset.sum_eq_zero fun f hf ↦ by
        have hne : h ≠ f := fun heq ↦ (Finset.mem_sdiff.mp hf).2 (heq ▸ hh)
        rw [hIH.dual τ hτ hτ_card x (hO₁_sub (hO_sub hx.1)) h (hσg_sub_τ hh) f
          (Finset.sdiff_subset hf)]
        simp [hne]
    rw [hsum0]; ring
  have hcoh_app : ∀ h ∈ insert g σ, e (insert g σ) h y' = e τ h x := by
    have hbd : ∀ f ∈ τ \ insert g σ, |s f| < δ₁ := fun f hf ↦
      (hs f (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hf).1,
        fun hc ↦ (Finset.mem_sdiff.mp hf).2 (Finset.mem_insert_of_mem hc)⟩)).trans_le
        (min_le_right _ _)
    exact (hcoh₁ x ⟨hO_sub hx.1, hx.2⟩ s hbd).2
  have hsdiff_eq : τ \ σ = insert g (τ \ insert g σ) := by
    ext f; simp only [Finset.mem_sdiff, Finset.mem_insert]
    refine ⟨fun ⟨h1, h2⟩ ↦ if hfg : f = g then Or.inl hfg else
      Or.inr ⟨h1, fun hc ↦ hc.elim hfg h2⟩, ?_⟩
    rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨hg_τ, hg_not_σ⟩
    · exact ⟨h1, fun hc ↦ h2 (Or.inr hc)⟩
  have hg_not_in : g ∉ τ \ insert g σ :=
    fun hc ↦ (Finset.mem_sdiff.mp hc).2 (Finset.mem_insert_self g σ)
  have hy_eq : x + ∑ f ∈ τ \ σ, s f • e τ f x = y' + s g • e (insert g σ) g y' := by
    rw [hsdiff_eq, Finset.sum_insert hg_not_in, hcoh_app g (Finset.mem_insert_self g σ)]
    dsimp only [y']; abel
  have hπ_eq : π_g (x + ∑ f ∈ τ \ σ, s f • e τ f x) = y' := by
    rw [hy_eq]; exact (hπ_g y' hy'_aff (s g) htube.2).2
  intro h hh
  rw [hπ_eq, hcoh_app h (Finset.mem_insert_of_mem hh)]

private theorem exists_local_extend_of_step {F : Type*} {n : ℕ} [Fintype F]
    [DecidableEq F] {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {k : ℕ} {V : Finset F → Set (Fin n → ℝ)}
    {e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ)} {η : Finset F → ℝ}
    (hIH : IsCoherentDualSlackSystem P (k + 1) V e η)
    {σ : Finset F} (hσ : σ ∈ P.geomNerve) (hk : σ.card = k) :
    ∃ (Vσ : Set (Fin n → ℝ)) (eσ : F → (Fin n → ℝ) → (Fin n → ℝ)) (ησ : ℝ),
      IsOpen Vσ ∧ P.faceSet σ ⊆ Vσ ∧ (∀ h ∈ σ, ContDiffOn ℝ ∞ (eσ h) Vσ) ∧
      (∀ x ∈ Vσ, ∀ h' ∈ σ, ∀ h ∈ σ, P.normal h' ⬝ᵥ eσ h x = if h' = h then -1 else 0) ∧
      0 < ησ ∧
      (∀ y ∈ Vσ, ∀ g ∉ σ, insert g σ ∈ P.geomNerve → P.slack y g < ησ →
        ∀ h ∈ σ, P.normal g ⬝ᵥ eσ h y = 0) ∧
      (∀ τ ∈ P.geomNerve, σ ⊂ τ → ∃ (O : Set (Fin n → ℝ)) (δ : ℝ),
        IsOpen O ∧ P.faceSet τ ⊆ O ∧ O ⊆ V τ ∧ 0 < δ ∧
        ∀ x ∈ O ∩ faceAffine P τ, ∀ s : F → ℝ, (∀ f ∈ τ \ σ, |s f| < δ) →
          x + ∑ f ∈ τ \ σ, s f • e τ f x ∈ Vσ ∧
          ∀ h ∈ σ, eσ h (x + ∑ f ∈ τ \ σ, s f • e τ f x) = e τ h x) := by
  let G_σ : Finset F := Finset.univ.filter (fun g ↦ g ∉ σ ∧ insert g σ ∈ P.geomNerve)
  obtain ⟨u_base, hu_base⟩ := exists_dual_vectors_face hP hσ
  by_cases hG_emp : G_σ = ∅
  · refine ⟨Set.univ, fun h _ ↦ u_base h, 1, isOpen_univ, subset_univ _,
      fun _ _ ↦ contDiffOn_const, fun _ _ h' hh' h hh ↦ hu_base h' hh' h hh, one_pos, ?_, ?_⟩
    · intro _ _ g hg_not hins
      exfalso
      have hgG : g ∈ G_σ := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg_not, hins⟩
      rw [hG_emp] at hgG
      exact Finset.notMem_empty g hgG
    · intro τ hτ hστ
      exfalso
      obtain ⟨g, hgτ, hg_not⟩ := Finset.exists_of_ssubset hστ
      have hsub : insert g σ ⊆ τ := Finset.insert_subset_iff.mpr ⟨hgτ, hστ.subset⟩
      have hins : insert g σ ∈ P.geomNerve :=
        GeomHPolytope.mem_geomNerve_iff.mpr
          ((GeomHPolytope.mem_geomNerve_iff.mp hτ).mono (P.faceSet_anti hsub))
      have hgG : g ∈ G_σ := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg_not, hins⟩
      rw [hG_emp] at hgG
      exact Finset.notMem_empty g hgG
  · have hG_ne : G_σ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hG_emp
    have hstep : ∀ g : F, ∃ (u_g : F → Fin n → ℝ) (Wtilde_g W_g : Set (Fin n → ℝ))
        (π_g : (Fin n → ℝ) → (Fin n → ℝ)),
        g ∈ G_σ →
        (∀ h' ∈ insert g σ, ∀ h ∈ insert g σ, P.normal h' ⬝ᵥ u_g h = if h' = h then -1 else 0) ∧
        IsOpen Wtilde_g ∧ IsOpen W_g ∧
        P.faceSet (insert g σ) ⊆ Wtilde_g ∧ P.faceSet (insert g σ) ⊆ W_g ∧
        ContDiffOn ℝ ∞ π_g W_g ∧
        (∀ y ∈ W_g, π_g y ∈ V (insert g σ) ∩ faceAffine P (insert g σ)) ∧
        (∀ x ∈ P.faceSet (insert g σ), π_g x = x) ∧
        (∀ x ∈ faceAffine P (insert g σ), ∀ s : ℝ, x + s • u_g g ∈ Wtilde_g →
          x + s • e (insert g σ) g x ∈ W_g ∧ π_g (x + s • e (insert g σ) g x) = x) := by
      intro g
      by_cases hgG : g ∈ G_σ
      · obtain ⟨hg_not, hσg⟩ := (Finset.mem_filter.mp hgG).2
        have hσg_card : k + 1 ≤ (insert g σ).card := by
          rw [Finset.card_insert_of_notMem hg_not, hk]
        obtain ⟨u, Wtilde, W, _, π, hu, hWt_op, hW_op, hWt_fc, hW_fc, _, hπ_c, hπ_r, hπ_f,
            _, hπ_ray, _⟩ :=
          exists_stepProj_data hP hg_not hσg (hIH.open_nhd _ hσg hσg_card)
            (hIH.face_subset _ hσg hσg_card) (e (insert g σ))
            (hIH.contDiff _ hσg hσg_card g (Finset.mem_insert_self g σ))
            (hIH.dual _ hσg hσg_card)
        exact ⟨u, Wtilde, W, π, fun _ ↦
          ⟨hu, hWt_op, hW_op, hWt_fc, hW_fc, hπ_c, hπ_r, hπ_f, hπ_ray⟩⟩
      · exact ⟨0, ∅, ∅, id, fun hc ↦ absurd hc hgG⟩
    choose u_g Wtilde_g W_g π_g hstep_spec using hstep
    have hc_gg' : ∀ g g' : F, ∃ c : ℝ, 0 < c ∧
        (g ∈ G_σ → g' ∈ G_σ → g' ≠ g → insert g' (insert g σ) ∉ P.geomNerve →
          ∀ x ∈ P.faceSet (insert g σ), c ≤ P.slack x g') := by
      intro g g'
      by_cases hcond : g ∈ G_σ ∧ g' ∈ G_σ ∧ g' ≠ g ∧ insert g' (insert g σ) ∉ P.geomNerve
      · have hgσ : insert g σ ∈ P.geomNerve := (Finset.mem_filter.mp hcond.1).2.2
        obtain ⟨c, hc_pos, hc⟩ := exists_pos_slack_inf_of_not_geomNerve hP hgσ hcond.2.2.2
        exact ⟨c, hc_pos, fun _ _ _ _ ↦ hc⟩
      · exact ⟨1, one_pos, fun h1 h2 h3 h4 ↦ absurd ⟨h1, h2, h3, h4⟩ hcond⟩
    choose c_gg' hc_gg'_pos hc_gg'_le using hc_gg'
    let G_in : F → Finset F := fun g ↦
      G_σ.filter (fun g' ↦ g' ≠ g ∧ insert g' (insert g σ) ∈ P.geomNerve)
    let G_out : F → Finset F := fun g ↦
      G_σ.filter (fun g' ↦ g' ≠ g ∧ insert g' (insert g σ) ∉ P.geomNerve)
    let Wg' : F → Set (Fin n → ℝ) := fun g ↦
      W_g g ∩
        (⋂ g' ∈ G_in g, W_g g ∩
          {y | |P.slack (π_g g y) g' - P.slack y g'| < η (insert g σ) / 2}) ∩
        (⋂ g' ∈ G_out g, {y | c_gg' g g' / 2 < P.slack y g'})
    have hWg'_open : ∀ g ∈ G_σ, IsOpen (Wg' g) := fun g hgG ↦ by
      have hs := hstep_spec g hgG
      have h2 : IsOpen (⋂ g' ∈ G_in g, W_g g ∩
          {y | |P.slack (π_g g y) g' - P.slack y g'| < η (insert g σ) / 2}) :=
        (G_in g).finite_toSet.isOpen_biInter fun g' _ ↦
          (((contDiff_slack_coord P g').continuous.comp_continuousOn
            hs.2.2.2.2.2.1.continuousOn).sub
            (contDiff_slack_coord P g').continuous.continuousOn).abs.isOpen_inter_preimage
            hs.2.2.1 isOpen_Iio
      have h3 : IsOpen (⋂ g' ∈ G_out g, {y | c_gg' g g' / 2 < P.slack y g'}) :=
        (G_out g).finite_toSet.isOpen_biInter fun g' _ ↦
          isOpen_lt continuous_const (contDiff_slack_coord P g').continuous
      exact (hs.2.2.1.inter h2).inter h3
    have hWg'_sub : ∀ g, Wg' g ⊆ W_g g := fun g _ hy ↦ hy.1.1
    have hWg'_face : ∀ g ∈ G_σ, P.faceSet (insert g σ) ⊆ Wg' g := fun g hgG x hx ↦ by
      have hs := hstep_spec g hgG
      have hcard : k + 1 ≤ (insert g σ).card := by
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hgG).2.1, hk]
      refine ⟨⟨hs.2.2.2.2.1 hx, Set.mem_iInter₂.mpr fun g' _ ↦ ⟨hs.2.2.2.2.1 hx, ?_⟩⟩,
        Set.mem_iInter₂.mpr fun g' hg' ↦ ?_⟩
      · change |P.slack (π_g g x) g' - P.slack x g'| < η (insert g σ) / 2
        rw [hs.2.2.2.2.2.2.2.1 x hx, sub_self, abs_zero]
        exact half_pos (hIH.eta_pos _ (Finset.mem_filter.mp hgG).2.2 hcard)
      · change c_gg' g g' / 2 < P.slack x g'
        have hm := Finset.mem_filter.mp hg'
        linarith [hc_gg'_le g g' hgG hm.1 hm.2.1 hm.2.2 x hx, hc_gg'_pos g g']
    have hb1 : ∀ g : F, ∃ b1 : ℝ, 0 < b1 ∧
        (g ∈ G_σ → ∀ x ∈ P.faceSet σ, P.slack x g ≤ b1 → x ∈ Wg' g) := by
      intro g
      by_cases hgG : g ∈ G_σ
      · obtain ⟨b1, hb1_pos, hb1_prop⟩ := exists_pos_slack_le_imp_mem_open
          (hP.isCompact_faceSet σ) (hWg'_open g hgG) g fun x hx hle ↦ by
          have hx_mem := GeomHPolytope.mem_faceSet_iff.mp hx
          have heq : P.slack x g = 0 :=
            le_antisymm hle (GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hx_mem.1 g)
          refine hWg'_face g hgG (GeomHPolytope.mem_faceSet_iff.mpr ⟨hx_mem.1, fun f hf ↦ ?_⟩)
          rcases Finset.mem_insert.mp hf with rfl | hfσ
          · rwa [GeomHPolytope.slack_apply, sub_eq_zero, eq_comm] at heq
          · exact hx_mem.2 f hfσ
        exact ⟨b1, hb1_pos, fun _ ↦ hb1_prop⟩
      · exact ⟨1, one_pos, fun hc ↦ absurd hc hgG⟩
    choose b1 hb1_pos hb1_prop using hb1
    have hb_coh : ∀ g : F, ∀ τ : Finset F, ∃ b : ℝ, 0 < b ∧
        (g ∈ G_σ → τ ∈ P.geomNerve → σ ⊂ τ → g ∉ τ → insert g τ ∈ P.geomNerve →
          ∀ ε' : ℝ, 0 < ε' → ε' ≤ b →
            ∃ (O : Set (Fin n → ℝ)) (δ : ℝ),
              IsOpen O ∧ P.faceSet τ ⊆ O ∧ O ⊆ V τ ∧ 0 < δ ∧
              ∀ x ∈ O ∩ faceAffine P τ, ∀ s : F → ℝ, (∀ f ∈ τ \ σ, |s f| < δ) →
                P.slack (x + ∑ f ∈ τ \ σ, s f • e τ f x) g < 2 * ε' →
                x + ∑ f ∈ τ \ σ, s f • e τ f x ∈ Wg' g ∧
                ∀ h ∈ σ, e (insert g σ) h (π_g g (x + ∑ f ∈ τ \ σ, s f • e τ f x)) =
                  e τ h x) := fun g τ ↦ by
      by_cases hcond : g ∈ G_σ ∧ τ ∈ P.geomNerve ∧ σ ⊂ τ ∧ g ∉ τ ∧ insert g τ ∈ P.geomNerve
      · have hs := hstep_spec g hcond.1
        obtain ⟨b, hb_pos, hb⟩ := exists_coherence_loc_eq_of_small_slack hP hIH hcond.2.2.1 hk
          hcond.2.1 hcond.2.2.2.1 hcond.2.2.2.2 (hWg'_open g hcond.1) (hWg'_sub g)
          (hWg'_face g hcond.1) hs.2.1 hs.2.2.2.1 hs.2.2.2.2.2.2.2.2
        exact ⟨b, hb_pos, fun _ _ _ _ _ ↦ hb⟩
      · exact ⟨1, one_pos, fun h1 h2 h3 h4 h5 ↦ absurd ⟨h1, h2, h3, h4, h5⟩ hcond⟩
    choose b_coh hb_coh_pos hb_coh_prop using hb_coh
    have hc_coh : ∀ g : F, ∀ τ : Finset F, ∃ c : ℝ, 0 < c ∧
        (g ∈ G_σ → τ ∈ P.geomNerve → σ ⊂ τ → g ∉ τ → insert g τ ∉ P.geomNerve →
          ∀ x ∈ P.faceSet τ, c ≤ P.slack x g) := fun g τ ↦ by
      by_cases hcond : g ∈ G_σ ∧ τ ∈ P.geomNerve ∧ σ ⊂ τ ∧ g ∉ τ ∧ insert g τ ∉ P.geomNerve
      · obtain ⟨c, hc_pos, hc⟩ :=
          exists_pos_slack_inf_of_not_geomNerve hP hcond.2.1 hcond.2.2.2.2
        exact ⟨c, hc_pos, fun _ _ _ _ _ ↦ hc⟩
      · exact ⟨1, one_pos, fun h1 h2 h3 h4 h5 ↦ absurd ⟨h1, h2, h3, h4, h5⟩ hcond⟩
    choose c_coh hc_coh_pos hc_coh_le using hc_coh
    let ε : F → ℝ := fun g ↦ min (b1 g / 3) (Finset.univ.inf' Finset.univ_nonempty
      fun τ : Finset F ↦ min (b_coh g τ / 2) (c_coh g τ / 3))
    have hε_pos : ∀ g : F, 0 < ε g := fun g ↦
      lt_min (div_pos (hb1_pos g) (by norm_num))
        ((Finset.lt_inf'_iff _).mpr fun τ _ ↦
          lt_min (half_pos (hb_coh_pos g τ)) (div_pos (hc_coh_pos g τ) (by norm_num)))
    have hε_b1 : ∀ g : F, 3 * ε g ≤ b1 g := fun g ↦ by
      have h1 := min_le_left (b1 g / 3) (Finset.univ.inf' Finset.univ_nonempty
        fun τ : Finset F ↦ min (b_coh g τ / 2) (c_coh g τ / 3))
      linarith
    have hε_bcoh : ∀ g τ, 2 * ε g ≤ b_coh g τ := fun g τ ↦ by
      have h1 := (min_le_right (b1 g / 3) (Finset.univ.inf' Finset.univ_nonempty
        fun τ' : Finset F ↦ min (b_coh g τ' / 2) (c_coh g τ' / 3))).trans
        ((Finset.inf'_le (fun τ' : Finset F ↦ min (b_coh g τ' / 2) (c_coh g τ' / 3))
          (Finset.mem_univ τ)).trans (min_le_left _ _))
      linarith
    have hε_ccoh : ∀ g τ, 3 * ε g ≤ c_coh g τ := fun g τ ↦ by
      have h1 := (min_le_right (b1 g / 3) (Finset.univ.inf' Finset.univ_nonempty
        fun τ' : Finset F ↦ min (b_coh g τ' / 2) (c_coh g τ' / 3))).trans
        ((Finset.inf'_le (fun τ' : Finset F ↦ min (b_coh g τ' / 2) (c_coh g τ' / 3))
          (Finset.mem_univ τ)).trans (min_le_right _ _))
      linarith
    let Vσ : Set (Fin n → ℝ) := ⋂ g ∈ G_σ, (Wg' g ∪ {y | 2 * ε g < P.slack y g})
    let e_loc : F → F → (Fin n → ℝ) → (Fin n → ℝ) := fun g h y ↦ e (insert g σ) h (π_g g y)
    let eσ : F → (Fin n → ℝ) → (Fin n → ℝ) :=
      blendList P ε e_loc (fun h _ ↦ u_base h) G_σ.toList
    let ησ : ℝ := min (G_σ.inf' hG_ne fun g ↦ min (ε g) (η (insert g σ) / 2))
      ((G_σ ×ˢ G_σ).inf' (hG_ne.product hG_ne) fun p ↦ c_gg' p.1 p.2 / 2)
    have hVσ_open : IsOpen Vσ := G_σ.finite_toSet.isOpen_biInter fun g hgG ↦
      (hWg'_open g hgG).union (isOpen_lt continuous_const (contDiff_slack_coord P g).continuous)
    have hVσ_face : P.faceSet σ ⊆ Vσ := fun x hx ↦ Set.mem_iInter₂.mpr fun g hgG ↦
      if hle : P.slack x g ≤ 2 * ε g
      then Or.inl (hb1_prop g hgG x hx (hle.trans (by linarith [hε_b1 g, hε_pos g])))
      else Or.inr (lt_of_not_ge hle)
    have heσ_diff : ∀ h ∈ σ, ContDiffOn ℝ ∞ (eσ h) Vσ := fun h hh ↦ by
      refine blendList_contDiffOn (W := Wg') hVσ_open contDiffOn_const fun g hgL ↦ ?_
      have hgG : g ∈ G_σ := Finset.mem_toList.mp hgL
      have hs := hstep_spec g hgG
      have hg_not := (Finset.mem_filter.mp hgG).2.1
      have hgσ := (Finset.mem_filter.mp hgG).2.2
      have hcard : k + 1 ≤ (insert g σ).card := by
        rw [Finset.card_insert_of_notMem hg_not, hk]
      refine ⟨hε_pos g, hWg'_open g hgG, fun y hy ↦ Set.mem_iInter₂.mp hy g hgG, ?_⟩
      exact (hIH.contDiff _ hgσ hcard h (Finset.mem_insert_of_mem hh)).comp
        (hs.2.2.2.2.2.1.mono (hWg'_sub g)) fun y hy ↦ (hs.2.2.2.2.2.2.1 y (hWg'_sub g hy)).1
    have hyWg'_of_le : ∀ {y : Fin n → ℝ} (hy : y ∈ Vσ) {g : F} (hgG : g ∈ G_σ),
        P.slack y g ≤ 2 * ε g → y ∈ Wg' g := fun {y} hy {g} hgG hle ↦
      (Set.mem_iInter₂.mp hy g hgG).elim id fun hgt ↦
        False.elim (not_lt.mpr hle (by simpa using hgt))
    have heσ_dual : ∀ y ∈ Vσ, ∀ h' ∈ σ, ∀ h ∈ σ,
        P.normal h' ⬝ᵥ eσ h y = if h' = h then -1 else 0 := fun y hy h' hh' h hh ↦ by
      refine blendList_dot_eq (hu_base h' hh' h hh) fun g hgL ↦ ⟨hε_pos g, fun hsl ↦ ?_⟩
      have hgG : g ∈ G_σ := Finset.mem_toList.mp hgL
      have hyWg' := hyWg'_of_le hy hgG hsl.le
      have hs := hstep_spec g hgG
      have hg_not := (Finset.mem_filter.mp hgG).2.1
      have hgσ := (Finset.mem_filter.mp hgG).2.2
      have hcard : k + 1 ≤ (insert g σ).card := by
        rw [Finset.card_insert_of_notMem hg_not, hk]
      have hπy : π_g g y ∈ V (insert g σ) := (hs.2.2.2.2.2.2.1 y (hWg'_sub g hyWg')).1
      exact hIH.dual _ hgσ hcard (π_g g y) hπy h' (Finset.mem_insert_of_mem hh') h
        (Finset.mem_insert_of_mem hh)
    have hησ_pos : 0 < ησ := by
      refine lt_min ?_ ?_
      · rw [Finset.lt_inf'_iff]
        intro g hgG
        have hg_not := (Finset.mem_filter.mp hgG).2.1
        have hgσ := (Finset.mem_filter.mp hgG).2.2
        have hcard : k + 1 ≤ (insert g σ).card := by
          rw [Finset.card_insert_of_notMem hg_not, hk]
        exact lt_min (hε_pos g) (half_pos (hIH.eta_pos _ hgσ hcard))
      · rw [Finset.lt_inf'_iff]
        intro p _
        exact half_pos (hc_gg'_pos p.1 p.2)
    have hsmall : ∀ y ∈ Vσ, ∀ g' ∉ σ, insert g' σ ∈ P.geomNerve → P.slack y g' < ησ →
        ∀ h ∈ σ, P.normal g' ⬝ᵥ eσ h y = 0 := by
      intro y hy g' hg'_not hg'σ hsl_g' h hh
      have hg'G : g' ∈ G_σ := Finset.mem_filter.mpr ⟨Finset.mem_univ g', hg'_not, hg'σ⟩
      have hη_le_ε : ησ ≤ ε g' :=
        (min_le_left _ _).trans ((Finset.inf'_le _ hg'G).trans (min_le_left _ _))
      have hsl_lt_ε : P.slack y g' < ε g' := hsl_g'.trans_le hη_le_ε
      have hdot_g' : P.normal g' ⬝ᵥ e_loc g' h y = 0 := by
        have hyWg' := hyWg'_of_le hy hg'G (by linarith [hε_pos g'])
        have hs' := hstep_spec g' hg'G
        have hcard' : k + 1 ≤ (insert g' σ).card := by
          rw [Finset.card_insert_of_notMem hg'_not, hk]
        have hπy' := (hs'.2.2.2.2.2.2.1 y (hWg'_sub g' hyWg')).1
        have hne : g' ≠ h := fun heq ↦ hg'_not (heq ▸ hh)
        rw [hIH.dual _ hg'σ hcard' (π_g g' y) hπy' g' (Finset.mem_insert_self g' σ) h
          (Finset.mem_insert_of_mem hh)]
        simp [hne]
      refine blendList_dot_eq_zero_of_mem (Finset.mem_toList.mpr hg'G) (hε_pos g') hsl_lt_ε.le
        hdot_g' fun g hgL ↦ ⟨hε_pos g, fun hsl_g ↦ ?_⟩
      have hgG : g ∈ G_σ := Finset.mem_toList.mp hgL
      have hyWg' := hyWg'_of_le hy hgG hsl_g.le
      have hs := hstep_spec g hgG
      have hg_not := (Finset.mem_filter.mp hgG).2.1
      have hgσ := (Finset.mem_filter.mp hgG).2.2
      have hcard : k + 1 ≤ (insert g σ).card := by
        rw [Finset.card_insert_of_notMem hg_not, hk]
      have hπy := (hs.2.2.2.2.2.2.1 y (hWg'_sub g hyWg')).1
      by_cases heq : g' = g
      · subst heq
        exact hdot_g'
      · have hg'_not_ins : g' ∉ insert g σ := fun hc ↦ by
          rcases Finset.mem_insert.mp hc with rfl | hmem
          · exact heq rfl
          · exact hg'_not hmem
        by_cases hins2 : insert g' (insert g σ) ∈ P.geomNerve
        · have hg'_in : g' ∈ G_in g := Finset.mem_filter.mpr ⟨hg'G, heq, hins2⟩
          have hdiff : |P.slack (π_g g y) g' - P.slack y g'| < η (insert g σ) / 2 :=
            (Set.mem_iInter₂.mp hyWg'.1.2 g' hg'_in).2
          have hη_le : ησ ≤ η (insert g σ) / 2 :=
            (min_le_left _ _).trans ((Finset.inf'_le _ hgG).trans (min_le_right _ _))
          have hsl_π : P.slack (π_g g y) g' < η (insert g σ) := by
            have := (abs_lt.mp hdiff).2
            linarith
          exact hIH.small_slack_orth _ hgσ hcard (π_g g y) hπy g' hg'_not_ins hins2 hsl_π h
            (Finset.mem_insert_of_mem hh)
        · have hg'_out : g' ∈ G_out g := Finset.mem_filter.mpr ⟨hg'G, heq, hins2⟩
          have hgt : c_gg' g g' / 2 < P.slack y g' := Set.mem_iInter₂.mp hyWg'.2 g' hg'_out
          have hη_le : ησ ≤ c_gg' g g' / 2 :=
            (min_le_right _ _).trans
              (Finset.inf'_le (fun p : F × F ↦ c_gg' p.1 p.2 / 2)
                (show (g, g') ∈ G_σ ×ˢ G_σ from Finset.mem_product.mpr ⟨hgG, hg'G⟩))
          exact False.elim (not_lt.mpr (hsl_g'.trans_le hη_le).le hgt)
    refine ⟨Vσ, eσ, ησ, hVσ_open, hVσ_face, heσ_diff, heσ_dual, hησ_pos, hsmall, ?_⟩
    intro τ hτ hστ
    have hτ_card : k + 1 ≤ τ.card := by
      have := Finset.card_lt_card hστ
      omega
    have hper_g : ∀ g : F, ∃ (Og : Set (Fin n → ℝ)) (δg : ℝ),
        IsOpen Og ∧ P.faceSet τ ⊆ Og ∧ Og ⊆ V τ ∧ 0 < δg ∧
        (g ∈ G_σ → ∀ x ∈ Og ∩ faceAffine P τ, ∀ s : F → ℝ, (∀ f ∈ τ \ σ, |s f| < δg) →
          let y := x + ∑ f ∈ τ \ σ, s f • e τ f x
          y ∈ Wg' g ∪ {z | 2 * ε g < P.slack z g} ∧
          (P.slack y g < 2 * ε g → ∀ h ∈ σ, e_loc g h y = e τ h x) ∧
          (g ∈ τ → y ∈ Wg' g ∧ ∀ h ∈ σ, e_loc g h y = e τ h x)) := by
      intro g
      by_cases hgG : g ∈ G_σ
      · have hs := hstep_spec g hgG
        have hg_not := (Finset.mem_filter.mp hgG).2.1
        by_cases hgτ : g ∈ τ
        · obtain ⟨Og, δg, hOg_op, hOg_fc, hOg_sub, hδg_pos, hOg_prop⟩ :=
            exists_coherence_loc_eq_of_mem hP hIH hστ hk hτ hgτ hg_not (hWg'_open g hgG)
              (hWg'_face g hgG) hs.2.1 hs.2.2.2.1 hs.2.2.2.2.2.2.2.2
          refine ⟨Og, δg, hOg_op, hOg_fc, hOg_sub, hδg_pos, fun _ x hx s hbd ↦ ?_⟩
          obtain ⟨hy_W, he_eq⟩ := hOg_prop x hx s hbd
          exact ⟨Or.inl hy_W, fun _ ↦ he_eq, fun _ ↦ ⟨hy_W, he_eq⟩⟩
        · by_cases hτg : insert g τ ∈ P.geomNerve
          · obtain ⟨Og, δg, hOg_op, hOg_fc, hOg_sub, hδg_pos, hOg_prop⟩ :=
              hb_coh_prop g τ hgG hτ hστ hgτ hτg (2 * ε g)
                (mul_pos two_pos (hε_pos g)) (hε_bcoh g τ)
            refine ⟨Og, δg, hOg_op, hOg_fc, hOg_sub, hδg_pos, fun _ x hx s hbd ↦ ?_⟩
            by_cases hsl : P.slack (x + ∑ f ∈ τ \ σ, s f • e τ f x) g < 4 * ε g
            · obtain ⟨hy_W, he_eq⟩ := hOg_prop x hx s hbd (by linarith)
              exact ⟨Or.inl hy_W, fun _ ↦ he_eq, fun hc ↦ absurd hc hgτ⟩
            · have hge : 2 * ε g < P.slack (x + ∑ f ∈ τ \ σ, s f • e τ f x) g := by
                linarith [hε_pos g]
              refine ⟨Or.inr hge, fun hc ↦ False.elim (not_lt.mpr hge.le hc),
                fun hc ↦ absurd hc hgτ⟩
          · have hcont_sl : ContinuousOn (fun p : (Fin n → ℝ) × (F → ℝ) ↦
                P.slack (p.1 + ∑ f ∈ τ \ σ, p.2 f • e τ f p.1) g) (V τ ×ˢ Set.univ) :=
              (contDiff_slack_coord P g).continuous.comp_continuousOn
                (continuousOn_fst.add (continuousOn_finset_sum' fun f hf ↦
                  ((continuous_apply f).comp continuous_snd).continuousOn.smul
                    ((hIH.contDiff τ hτ hτ_card f (Finset.sdiff_subset hf)).continuousOn.comp
                      continuousOn_fst fun p hp ↦ hp.1)))
            have hT_face : ∀ x ∈ P.faceSet τ, 2 * ε g < P.slack x g := fun x hx ↦ by
              have hc := hc_coh_le g τ hgG hτ hστ hgτ hτg x hx
              linarith [hε_pos g, hε_ccoh g τ]
            obtain ⟨Og, δg, hOg_op, hOg_fc, hOg_sub, hδg_pos, hOg_prop⟩ :=
              exists_tube_nhds_on_finset (τ \ σ)
                (Φ := fun x s ↦ P.slack (x + ∑ f ∈ τ \ σ, s f • e τ f x) g)
                (hP.isCompact_faceSet τ) (hIH.open_nhd τ hτ hτ_card)
                (hIH.face_subset τ hτ hτ_card) (isOpen_Ioi : IsOpen (Set.Ioi (2 * ε g)))
                hcont_sl (fun x hx ↦ by simpa using hT_face x hx)
                fun x _ s₁ s₂ h ↦ by
                  have hs : ∑ f ∈ τ \ σ, s₁ f • e τ f x = ∑ f ∈ τ \ σ, s₂ f • e τ f x :=
                    Finset.sum_congr rfl fun f hf ↦ by rw [h f hf]
                  rw [hs]
            refine ⟨Og, δg, hOg_op, hOg_fc, hOg_sub, hδg_pos, fun _ x hx s hbd ↦ ?_⟩
            have hgt : 2 * ε g < P.slack (x + ∑ f ∈ τ \ σ, s f • e τ f x) g :=
              hOg_prop x hx.1 s hbd
            refine ⟨Or.inr hgt, fun hc ↦ False.elim (not_lt.mpr hgt.le hc),
              fun hc ↦ absurd hc hgτ⟩
      · exact ⟨V τ, 1, hIH.open_nhd τ hτ hτ_card, hIH.face_subset τ hτ hτ_card, Subset.rfl,
          one_pos, fun hc ↦ absurd hc hgG⟩
    choose Og δg hOg_op hOg_fc hOg_sub hδg_pos hOg_prop using hper_g
    let O : Set (Fin n → ℝ) := V τ ∩ ⋂ g ∈ G_σ, Og g
    let δ : ℝ := min (G_σ.inf' hG_ne δg) (G_σ.inf' hG_ne ε)
    have hO_op : IsOpen O :=
      (hIH.open_nhd τ hτ hτ_card).inter (G_σ.finite_toSet.isOpen_biInter fun g _ ↦ hOg_op g)
    have hO_fc : P.faceSet τ ⊆ O := fun x hx ↦
      ⟨hIH.face_subset τ hτ hτ_card hx, Set.mem_iInter₂.mpr fun g _ ↦ hOg_fc g hx⟩
    have hδ_pos : 0 < δ :=
      lt_min ((Finset.lt_inf'_iff _).mpr fun g _ ↦ hδg_pos g)
        ((Finset.lt_inf'_iff _).mpr fun g _ ↦ hε_pos g)
    refine ⟨O, δ, hO_op, hO_fc, inter_subset_left, hδ_pos, fun x hx s hs ↦ ?_⟩
    let y : Fin n → ℝ := x + ∑ f ∈ τ \ σ, s f • e τ f x
    have hy_Vσ : y ∈ Vσ := Set.mem_iInter₂.mpr fun g hgG ↦ by
      have hbd : ∀ f ∈ τ \ σ, |s f| < δg g := fun f hf ↦
        (hs f hf).trans_le ((min_le_left _ _).trans (Finset.inf'_le _ hgG))
      exact (hOg_prop g hgG x ⟨Set.mem_iInter₂.mp hx.1.2 g hgG, hx.2⟩ s hbd).1
    refine ⟨hy_Vσ, ?_⟩
    obtain ⟨g₀, hg₀_τ, hg₀_not⟩ := Finset.exists_of_ssubset hστ
    have hg₀_ins : insert g₀ σ ∈ P.geomNerve :=
      GeomHPolytope.mem_geomNerve_iff.mpr ((GeomHPolytope.mem_geomNerve_iff.mp hτ).mono
        (P.faceSet_anti (Finset.insert_subset_iff.mpr ⟨hg₀_τ, hστ.subset⟩)))
    have hg₀G : g₀ ∈ G_σ := Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, hg₀_not, hg₀_ins⟩
    have hy_slack_g₀ : P.slack y g₀ = s g₀ := by
      have hxg₀ : P.normal g₀ ⬝ᵥ x = P.bound g₀ := by
        have := mem_faceAffine_iff.mp hx.2 g₀ hg₀_τ
        rwa [GeomHPolytope.slack_apply, sub_eq_zero, eq_comm] at this
      rw [GeomHPolytope.slack_apply]
      simp only [y, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul, hxg₀]
      have hsum : ∑ f ∈ τ \ σ, s f * (P.normal g₀ ⬝ᵥ e τ f x) = -s g₀ := by
        rw [Finset.sum_eq_single g₀]
        · rw [hIH.dual τ hτ hτ_card x hx.1.1 g₀ hg₀_τ g₀ hg₀_τ]; simp
        · intro f hf hfg₀
          rw [hIH.dual τ hτ hτ_card x hx.1.1 g₀ hg₀_τ f (Finset.sdiff_subset hf)]
          simp [hfg₀.symm]
        · intro hc; exact absurd (Finset.mem_sdiff.mpr ⟨hg₀_τ, hg₀_not⟩) hc
      rw [hsum]; ring
    have hle_g₀ : P.slack y g₀ ≤ ε g₀ := by
      have hs0 := hs g₀ (Finset.mem_sdiff.mpr ⟨hg₀_τ, hg₀_not⟩)
      have hε_ge : δ ≤ ε g₀ := (min_le_right _ _).trans (Finset.inf'_le _ hg₀G)
      rw [hy_slack_g₀]
      exact (le_abs_self (s g₀)).trans (hs0.trans_le hε_ge).le
    have hbd_g₀ : ∀ f ∈ τ \ σ, |s f| < δg g₀ := fun f hf ↦
      (hs f hf).trans_le ((min_le_left _ _).trans (Finset.inf'_le _ hg₀G))
    have hloc_g₀ :=
      (hOg_prop g₀ hg₀G x ⟨Set.mem_iInter₂.mp hx.1.2 g₀ hg₀G, hx.2⟩ s hbd_g₀).2.2 hg₀_τ
    intro h hh
    refine blendList_eq_of_mem (Finset.mem_toList.mpr hg₀G) (hε_pos g₀) hle_g₀ (hloc_g₀.2 h hh)
      fun g hgL ↦ ⟨hε_pos g, fun hsl ↦ ?_⟩
    have hgG : g ∈ G_σ := Finset.mem_toList.mp hgL
    have hbd_g : ∀ f ∈ τ \ σ, |s f| < δg g := fun f hf ↦
      (hs f hf).trans_le ((min_le_left _ _).trans (Finset.inf'_le _ hgG))
    exact (hOg_prop g hgG x ⟨Set.mem_iInter₂.mp hx.1.2 g hgG, hx.2⟩ s hbd_g).2.1 hsl h hh

/-- Downward induction step from `k + 1` to `k`. -/
private theorem isCoherentDualSlackSystem_step {F : Type*} {n : ℕ} [Fintype F]
    [DecidableEq F] {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) {k : ℕ}
    {V : Finset F → Set (Fin n → ℝ)}
    {e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ)} {η : Finset F → ℝ}
    (hIH : IsCoherentDualSlackSystem P (k + 1) V e η) :
    ∃ (V' : Finset F → Set (Fin n → ℝ)) (e' : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ))
      (η' : Finset F → ℝ), IsCoherentDualSlackSystem P k V' e' η' := by
  have hext : ∀ σ : Finset F, ∃ (Vσ : Set (Fin n → ℝ)) (eσ : F → (Fin n → ℝ) → (Fin n → ℝ))
      (ησ : ℝ),
      σ ∈ P.geomNerve → σ.card = k →
      IsOpen Vσ ∧ P.faceSet σ ⊆ Vσ ∧ (∀ h ∈ σ, ContDiffOn ℝ ∞ (eσ h) Vσ) ∧
      (∀ x ∈ Vσ, ∀ h' ∈ σ, ∀ h ∈ σ, P.normal h' ⬝ᵥ eσ h x = if h' = h then -1 else 0) ∧
      0 < ησ ∧
      (∀ y ∈ Vσ, ∀ g ∉ σ, insert g σ ∈ P.geomNerve → P.slack y g < ησ →
        ∀ h ∈ σ, P.normal g ⬝ᵥ eσ h y = 0) ∧
      (∀ τ ∈ P.geomNerve, σ ⊂ τ → ∃ (O : Set (Fin n → ℝ)) (δ : ℝ),
        IsOpen O ∧ P.faceSet τ ⊆ O ∧ O ⊆ V τ ∧ 0 < δ ∧
        ∀ x ∈ O ∩ faceAffine P τ, ∀ s : F → ℝ, (∀ f ∈ τ \ σ, |s f| < δ) →
          x + ∑ f ∈ τ \ σ, s f • e τ f x ∈ Vσ ∧
          ∀ h ∈ σ, eσ h (x + ∑ f ∈ τ \ σ, s f • e τ f x) = e τ h x) := by
    intro σ
    by_cases hcond : σ ∈ P.geomNerve ∧ σ.card = k
    · obtain ⟨Vσ, eσ, ησ, h1, h2, h3, h4, h5, h6, h7⟩ :=
        exists_local_extend_of_step hP hIH hcond.1 hcond.2
      exact ⟨Vσ, eσ, ησ, fun _ _ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    · exact ⟨Set.univ, 0, 1, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hcond⟩
  choose V_k e_k η_k hspec_k using hext
  let V' : Finset F → Set (Fin n → ℝ) := fun σ ↦ if σ.card = k then V_k σ else V σ
  let e' : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ) := fun σ ↦ if σ.card = k then e_k σ else e σ
  let η' : Finset F → ℝ := fun σ ↦ if σ.card = k then η_k σ else η σ
  refine ⟨V', e', η', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ _
    by_cases heq : σ.card = k <;> simp only [V', heq, ↓reduceIte]
    exacts [(hspec_k σ hσ heq).1, hIH.open_nhd σ hσ (by omega)]
  · intro σ hσ _
    by_cases heq : σ.card = k <;> simp only [V', heq, ↓reduceIte]
    exacts [(hspec_k σ hσ heq).2.1, hIH.face_subset σ hσ (by omega)]
  · intro σ hσ _ h hh
    by_cases heq : σ.card = k <;> simp only [V', e', heq, ↓reduceIte]
    exacts [(hspec_k σ hσ heq).2.2.1 h hh, hIH.contDiff σ hσ (by omega) h hh]
  · intro σ hσ _ x hx h' hh' h hh
    by_cases heq : σ.card = k <;> simp only [V', e', heq, ↓reduceIte] at hx ⊢
    exacts [(hspec_k σ hσ heq).2.2.2.1 x hx h' hh' h hh, hIH.dual σ hσ (by omega) x hx h' hh' h hh]
  · intro σ hσ _
    by_cases heq : σ.card = k <;> simp only [η', heq, ↓reduceIte]
    exacts [(hspec_k σ hσ heq).2.2.2.2.1, hIH.eta_pos σ hσ (by omega)]
  · intro σ hσ _ y hy g hg hins hsl h hh
    by_cases heq : σ.card = k <;> simp only [V', e', η', heq, ↓reduceIte] at hy hsl ⊢
    exacts [(hspec_k σ hσ heq).2.2.2.2.2.1 y hy g hg hins hsl h hh,
      hIH.small_slack_orth σ hσ (by omega) y hy g hg hins hsl h hh]
  · intro σ hσ _ τ hτ hστ
    by_cases heq : σ.card = k
    · by_cases hsub : σ = τ
      · subst hsub
        have hVeq : V' σ = V_k σ := by simp [V', heq]
        exact ⟨V' σ, 1, hVeq ▸ (hspec_k σ hσ heq).1, hVeq ▸ (hspec_k σ hσ heq).2.1,
          Subset.rfl, one_pos, fun x hx s _ ↦ by simp [hx.1]⟩
      · have hssub : σ ⊂ τ := ssubset_iff_subset_ne.mpr ⟨hστ, hsub⟩
        have hτ_ne : τ.card ≠ k := by have := Finset.card_lt_card hssub; omega
        obtain ⟨O, δ, h1, h2, h3, h4, h5⟩ := (hspec_k σ hσ heq).2.2.2.2.2.2 τ hτ hssub
        refine ⟨O, δ, h1, h2, ?_, h4, fun x hx s hs ↦ ?_⟩
        · simp [V', hτ_ne, h3]
        · simpa [V', e', heq, hτ_ne] using h5 x hx s hs
    · have hkσ' : k + 1 ≤ σ.card := by omega
      have hτ_ne : τ.card ≠ k := by have := Finset.card_le_card hστ; omega
      simpa [V', e', heq, hτ_ne] using hIH.coherence σ hσ hkσ' τ hτ hστ

/-- Existence of a complete coherent dual-slack vector field system for all nonempty faces
(`k = 1`). -/
theorem exists_coherentDualSlackSystem {F : Type*} {n : ℕ} [Fintype F] [DecidableEq F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    ∃ (V : Finset F → Set (Fin n → ℝ)) (e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ))
      (η : Finset F → ℝ), IsCoherentDualSlackSystem P 1 V e η := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun _ ↦ Set.univ, 0, fun _ ↦ 1,
      fun _ _ _ ↦ isOpen_univ, fun _ _ _ ↦ subset_univ _, ?_, ?_,
      fun _ _ _ ↦ one_pos, ?_, ?_⟩
    all_goals
      intro σ hσ _
      exact False.elim (by
        have := hP.card_le_of_nonempty_faceSet (GeomHPolytope.mem_geomNerve_iff.mp hσ)
        omega)
  · have hdesc : ∀ m : ℕ, ∀ k : ℕ, k + m = n → 1 ≤ k →
        ∃ (V : Finset F → Set (Fin n → ℝ)) (e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ))
          (η : Finset F → ℝ), IsCoherentDualSlackSystem P k V e η := by
      intro m
      induction m with
      | zero =>
        intro k hk _
        have : k = n := by omega
        subst this
        exact isCoherentDualSlackSystem_base hP
      | succ m ih =>
        intro k hk h1k
        obtain ⟨V, e, η, hIH⟩ := ih (k + 1) (by omega) (by omega)
        exact isCoherentDualSlackSystem_step hP hIH
    exact hdesc (n - 1) 1 (by omega) le_rfl

end DownwardInduction

end Papers.arxiv_2503_00446
