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

public import PaperLib.AlgebraicTopology.ToricTopology.PolytopeCorners
public import PaperLib.Combinatorics.SimplePolytope.NormalFan
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2503_00446.FacetCollarDefs
public import Papers.arxiv_2503_00446.PolytopeCollarFields
public import Papers.arxiv_2503_00446.PolytopeCollarInduction

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Consistent Systems of Facet Collars on Simple Polytopes (`arXiv:2503.00446`, Proposition 3.7)

Constructs a uniform consistent system of facet collars (`exists_consistentCollarSystem` and
`exists_consistentCollarSystem_with_fields`) on any compact simple $H$-polytope `P` unconditionally
under standard Lean axioms, together with the explicit linear multi-collar formula
`multiCollar_formula`:
`multiCollar φ ι x t = x + ∑ s, t s • e σ (ι s) x`.

## Formalization notes

None in Proposition 3.7.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

section ConsistentSystemExistence

private lemma singleton_mem_geomNerve {F : Type*} {n : ℕ} [Fintype F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) (f : F) :
    ({f} : Finset F) ∈ P.geomNerve := by
  classical
  obtain ⟨x, hxP, hx_act⟩ := hP.irredundant f
  have hf_act : f ∈ P.activeFacets x := by rw [hx_act]; exact Finset.mem_singleton_self f
  exact GeomHPolytope.mem_geomNerve_iff.mpr ⟨x, by
    rw [GeomHPolytope.faceSet_singleton, GeomHPolytope.mem_facet_iff]
    exact ⟨hxP, GeomHPolytope.mem_activeFacets_iff.mp hf_act⟩⟩

private lemma abs_dotProduct_le {n : ℕ} (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤ (n : ℝ) * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ v| ≤ ∑ i : Fin n, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
        (abs_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖u‖ * ‖v‖ := by simp [mul_assoc]

private lemma sum_list_map_eq_finset_sdiff {F : Type*} [DecidableEq F] {n : ℕ}
    (σ : Finset F) (f : F) (v : F → Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ l : List (F × ℝ), (l.map Prod.fst).Nodup →
      (∀ p ∈ l, p.1 ∈ σ ∧ p.1 ≠ f ∧ |p.2| < δ) →
      ∃ s : F → ℝ, (∀ g ∉ l.map Prod.fst, s g = 0) ∧ (∀ g : F, |s g| < δ) ∧
        (l.map fun p ↦ p.2 • v p.1).sum = ∑ g ∈ σ \ {f}, s g • v g := by
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨0, fun _ _ ↦ rfl, fun _ ↦ by simpa using hδ, by simp⟩
  | cons p qs ih =>
    intro hnd hprop
    obtain ⟨g₀, t₀⟩ := p
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨s, hs0, hsbd, hsum⟩ := ih hnd'.2 fun q hq ↦ hprop q (List.mem_cons_of_mem _ hq)
    have hp := hprop (g₀, t₀) List.mem_cons_self
    let s' : F → ℝ := fun g ↦ if g = g₀ then t₀ else s g
    refine ⟨s', fun g hg ↦ ?_, fun g ↦ ?_, ?_⟩
    · have hne : g ≠ g₀ := fun heq ↦ hg (heq ▸ List.mem_cons_self)
      have hnot : g ∉ qs.map Prod.fst := fun hc ↦ hg (List.mem_cons_of_mem _ hc)
      simp [s', hne, hs0 g hnot]
    · dsimp only [s']; split_ifs
      · exact hp.2.2
      · exact hsbd g
    · have hg₀_sdiff : g₀ ∈ σ \ {f} := Finset.mem_sdiff.mpr ⟨hp.1, by simp [hp.2.1]⟩
      have hcongr : ∑ g ∈ (σ \ {f}).erase g₀, s' g • v g =
          ∑ g ∈ (σ \ {f}).erase g₀, s g • v g :=
        Finset.sum_congr rfl fun g hg ↦ by
          simp [s', (Finset.mem_erase.mp hg).1]
      have hs_erase : ∑ g ∈ (σ \ {f}).erase g₀, s g • v g = ∑ g ∈ σ \ {f}, s g • v g := by
        rw [← Finset.add_sum_erase (σ \ {f}) (fun g ↦ s g • v g) hg₀_sdiff,
          hs0 g₀ hnd'.1, zero_smul, zero_add]
      rw [List.map_cons, List.sum_cons, hsum,
        ← Finset.add_sum_erase (σ \ {f}) (fun g ↦ s' g • v g) hg₀_sdiff, hcongr, hs_erase]
      simp [s']

/-- Explicit linear formula for the multi-collar map of a coherent dual-slack system. -/
theorem multiCollar_formula {F : Type*} {n : ℕ} [Fintype F] [DecidableEq F]
    {P : GeomHPolytope F n} {e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ)} {δ : ℝ}
    (hδ : 0 < δ)
    (hcoh_δ : ∀ σ ∈ P.geomNerve, ∀ f ∈ σ, ∀ x ∈ P.faceSet σ, ∀ s : F → ℝ,
      (∀ g ∈ σ \ {f}, |s g| < δ) → e {f} f (x + ∑ g ∈ σ \ {f}, s g • e σ g x) = e σ f x)
    {k : ℕ} (ι : Fin k ↪ F) {σ : Finset F} (hσ : σ ∈ P.geomNerve) (hι : ∀ s, ι s ∈ σ)
    {x : Fin n → ℝ} (hx : x ∈ P.faceSet σ) {t : Fin k → ℝ} (ht : ∀ s, |t s| < δ) :
    multiCollar (fun f x t ↦ x + t • e {f} f x) ι x t =
      x + ∑ s : Fin k, t s • e σ (ι s) x := by
  let φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ) := fun f x t ↦ x + t • e {f} f x
  have hlist : ∀ l : List (F × ℝ), (l.map Prod.fst).Nodup → (∀ p ∈ l, p.1 ∈ σ) →
      (∀ p ∈ l, |p.2| < δ) →
      multiCollarList φ x l = x + (l.map fun p ↦ p.2 • e σ p.1 x).sum := by
    intro l
    induction l with
    | nil => intro _ _ _; simp
    | cons p rest ih =>
      intro hnd hmem hbd
      obtain ⟨f, tf⟩ := p
      have hnd' := List.nodup_cons.mp hnd
      have hy := ih hnd'.2 (fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hbd q (List.mem_cons_of_mem _ hq))
      have hfσ : f ∈ σ := hmem (f, tf) List.mem_cons_self
      obtain ⟨s, _, hsbd, hsum⟩ := sum_list_map_eq_finset_sdiff σ f (fun g ↦ e σ g x) hδ rest
        hnd'.2 fun q hq ↦ ⟨hmem q (List.mem_cons_of_mem _ hq),
          fun heq ↦ hnd'.1 (List.mem_map.mpr ⟨q, hq, heq⟩),
          hbd q (List.mem_cons_of_mem _ hq)⟩
      have he_eq : e {f} f (multiCollarList φ x rest) = e σ f x := by
        rw [hy, hsum]
        exact hcoh_δ σ hσ f hfσ x hx s fun g _ ↦ hsbd g
      rw [multiCollarList_cons]
      change multiCollarList φ x rest + tf • e {f} f (multiCollarList φ x rest) = _
      rw [he_eq, hy, List.map_cons, List.sum_cons]
      abel
  have hres := hlist (List.ofFn fun s : Fin k ↦ (ι s, t s))
    (by rw [List.map_ofFn]; exact List.nodup_ofFn.mpr ι.injective)
    (fun p hp ↦ by obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp; exact hι s)
    (fun p hp ↦ by obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp; exact ht s)
  rw [multiCollar_apply, hres, List.map_ofFn]
  simp [List.sum_ofFn]

private theorem exists_facet_collar_local_data {F : Type*} {n : ℕ} [Fintype F]
    [DecidableEq F] {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    (hF : (Finset.univ : Finset F).Nonempty)
    {V : Finset F → Set (Fin n → ℝ)} {e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ)}
    {η : Finset F → ℝ} (hcoh : IsCoherentDualSlackSystem P 1 V e η) (f : F) :
    ∃ (U_f Ω₀_f : Set (Fin n → ℝ)) (ψ_f : (Fin n → ℝ) → (Fin n → ℝ) × ℝ) (b_f : ℝ),
      IsOpen U_f ∧ P.facet f ⊆ U_f ∧ IsOpen Ω₀_f ∧ P.facet f ⊆ Ω₀_f ∧ 0 < b_f ∧
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ p.1 + p.2 • e {f} f p.1)
        (U_f ×ˢ Set.Ioo (-b_f) b_f) ∧
      ContDiffOn ℝ ∞ ψ_f Ω₀_f ∧
      (∀ x ∈ P.facet f, ∀ t ∈ Set.Ioo (-b_f) b_f,
        ψ_f (x + t • e {f} f x) = (x, t) ∧ P.slack (x + t • e {f} f x) f = t) ∧
      (∀ y ∈ Ω₀_f ∩ P.carrier, (ψ_f y).1 ∈ P.facet f ∧
        (ψ_f y).2 = P.slack y f ∧ (ψ_f y).1 + (ψ_f y).2 • e {f} f (ψ_f y).1 = y) ∧
      (∀ x ∈ P.facet f, ∀ t ∈ Set.Ico 0 b_f,
        x + t • e {f} f x ∈ Ω₀_f ∧ x + t • e {f} f x ∈ P.carrier) ∧
      (∀ τ : Finset F, f ∉ τ → ∀ x ∈ P.faceSet τ ∩ P.facet f, ∀ t ∈ Set.Ico 0 b_f,
        x + t • e {f} f x ∈ P.faceSet τ) := by
  let φ_f : (Fin n → ℝ) → ℝ → (Fin n → ℝ) := fun x t ↦ x + t • e {f} f x
  have hf_nerve := singleton_mem_geomNerve hP f
  have hf_card : 1 ≤ ({f} : Finset F).card := by simp
  have hfacet : P.faceSet {f} = P.facet f := GeomHPolytope.faceSet_singleton P f
  obtain ⟨u_f, Wtilde_f, W_f, _, π_f, _, hWt_op, hW_op, hWt_fc, hW_fc, _, hπ_diff, hπ_rng,
      hπ_fix, _, hπ_ray, hπ_decomp⟩ :=
    exists_stepProj_data hP (Finset.notMem_empty f) hf_nerve
      (hcoh.open_nhd {f} hf_nerve hf_card) (hcoh.face_subset {f} hf_nerve hf_card)
      (e {f}) (hcoh.contDiff {f} hf_nerve hf_card f (Finset.mem_singleton_self f))
      (hcoh.dual {f} hf_nerve hf_card)
  have hc_out : ∀ g : F, ∃ c : ℝ, 0 < c ∧
      (g ≠ f → insert g {f} ∉ P.geomNerve → ∀ x ∈ P.facet f, c ≤ P.slack x g) := by
    intro g
    by_cases hcond : g ≠ f ∧ insert g {f} ∉ P.geomNerve
    · obtain ⟨c, hc_pos, hc⟩ := exists_pos_slack_inf_of_not_geomNerve hP hf_nerve hcond.2
      exact ⟨c, hc_pos, fun _ _ x hx ↦ hc x (hfacet ▸ hx)⟩
    · exact ⟨1, one_pos, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hcond⟩
  choose c_gg hc_pos hc_le using hc_out
  let G_out := Finset.univ.filter (fun g ↦ g ≠ f ∧ insert g {f} ∉ P.geomNerve)
  let Ω₀ : Set (Fin n → ℝ) :=
    W_f ∩ ⋂ g ∈ G_out, W_f ∩ {y | c_gg g / 2 < P.slack (π_f y) g}
  have hΩ₀_op : IsOpen Ω₀ := hW_op.inter <| G_out.finite_toSet.isOpen_biInter fun g _ ↦
    ((contDiff_slack_coord P g).continuous.comp_continuousOn
      hπ_diff.continuousOn).isOpen_inter_preimage hW_op isOpen_Ioi
  have hΩ₀_sub : Ω₀ ⊆ W_f := inter_subset_left
  have hΩ₀_fac : P.facet f ⊆ Ω₀ := fun x hx ↦ ⟨hW_fc (hfacet ▸ hx),
    Set.mem_iInter₂.mpr fun g hg ↦ ⟨hW_fc (hfacet ▸ hx), by
      change c_gg g / 2 < P.slack (π_f x) g
      have hm := Finset.mem_filter.mp hg
      rw [hπ_fix x (hfacet ▸ hx)]
      linarith [hc_le g hm.2.1 hm.2.2 x hx, hc_pos g]⟩⟩
  have hπ_facet : ∀ y ∈ Ω₀ ∩ P.carrier, π_f y ∈ P.facet f := fun y hy ↦ by
    have hyW : y ∈ W_f := hΩ₀_sub hy.1
    have hπr := hπ_rng y hyW
    have hπ_sl_f : P.slack (π_f y) f = 0 :=
      mem_faceAffine_iff.mp hπr.2 f (Finset.mem_singleton_self f)
    have hy_aff0 : y ∈ faceAffine P ∅ :=
      mem_faceAffine_iff.mpr fun _ h ↦ False.elim (Finset.notMem_empty _ h)
    have hy_dec := (hπ_decomp y ⟨hyW, hy_aff0⟩).1
    refine GeomHPolytope.mem_facet_iff.mpr ⟨GeomHPolytope.slack_nonneg_iff_mem_carrier.mp
      fun g ↦ ?_, ?_⟩
    · by_cases hgf : g = f
      · rw [hgf, hπ_sl_f]
      · by_cases hins : insert g {f} ∈ P.geomNerve
        · by_cases hlt : P.slack (π_f y) g < η {f}
          · have hdot := hcoh.small_slack_orth {f} hf_nerve hf_card (π_f y) hπr.1 g
              (by simp [hgf]) hins hlt f (Finset.mem_singleton_self f)
            have hsy : P.slack (π_f y + P.slack y f • e {f} f (π_f y)) g =
                P.slack (π_f y) g - P.normal g ⬝ᵥ (P.slack y f • e {f} f (π_f y)) := by
              simp [GeomHPolytope.slack_apply, dotProduct_add]; ring
            rw [← hy_dec, dotProduct_smul, smul_eq_mul, hdot, mul_zero, sub_zero] at hsy
            rw [← hsy]
            exact GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy.2 g
          · linarith [not_lt.mp hlt, hcoh.eta_pos {f} hf_nerve hf_card]
        · have hg_out : g ∈ G_out := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgf, hins⟩
          have hgt : c_gg g / 2 < P.slack (π_f y) g :=
            (Set.mem_iInter₂.mp hy.1.2 g hg_out).2
          linarith [hc_pos g]
    · rwa [GeomHPolytope.slack_apply, sub_eq_zero, eq_comm] at hπ_sl_f
  have hcont_ray : ContinuousOn (fun p : (Fin n → ℝ) × (F → ℝ) ↦ p.1 + p.2 f • u_f f)
      (V {f} ×ˢ Set.univ) :=
    continuousOn_fst.add (((continuous_apply f).comp continuous_snd).continuousOn.smul
      continuousOn_const)
  obtain ⟨U_f, δ_t, hU_op, hU_fac, hU_sub, hδt_pos, hU_prop⟩ :=
    exists_tube_nhds_on_finset {f} (Φ := fun x s ↦ x + s f • u_f f)
      (hP.isCompact_faceSet {f}) (hcoh.open_nhd {f} hf_nerve hf_card)
      (hcoh.face_subset {f} hf_nerve hf_card) hWt_op hcont_ray
      (fun x hx ↦ by simpa using hWt_fc hx) (fun x _ s₁ s₂ h ↦ by
        rw [h f (Finset.mem_singleton_self f)])
  obtain ⟨O_m, M_f, _, hOm_fac, _, hMf_pos, hMf_bnd⟩ :=
    exists_open_norm_bound_of_compact (hP.isCompact_faceSet {f})
      (hcoh.open_nhd {f} hf_nerve hf_card) (hcoh.face_subset {f} hf_nerve hf_card)
      (hcoh.contDiff {f} hf_nerve hf_card f (Finset.mem_singleton_self f)).continuousOn
  let c_min : ℝ := min (η {f}) (Finset.univ.inf' hF c_gg)
  have hcmin_pos : 0 < c_min :=
    lt_min (hcoh.eta_pos {f} hf_nerve hf_card) ((Finset.lt_inf'_iff _).mpr fun g _ ↦ hc_pos g)
  let N_f : ℝ := (n : ℝ) * (Finset.univ.sup' hF fun g ↦ ‖P.normal g‖) * M_f + 1
  have hNf_pos : 0 < N_f := by
    have hnorm_nn : 0 ≤ Finset.univ.sup' hF (fun g ↦ ‖P.normal g‖) :=
      (norm_nonneg (P.normal hF.choose)).trans (Finset.le_sup' (fun g ↦ ‖P.normal g‖)
        (Finset.mem_univ hF.choose))
    have hmul_nn : 0 ≤ (n : ℝ) * (Finset.univ.sup' hF fun g ↦ ‖P.normal g‖) * M_f :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hnorm_nn) hMf_pos.le
    linarith
  let b_f : ℝ := min δ_t (c_min / N_f)
  have hbf_pos : 0 < b_f := lt_min hδt_pos (div_pos hcmin_pos hNf_pos)
  let ψ_f : (Fin n → ℝ) → (Fin n → ℝ) × ℝ := fun y ↦ (π_f y, P.slack y f)
  have hψ_diff : ContDiffOn ℝ ∞ ψ_f Ω₀ :=
    (hπ_diff.mono hΩ₀_sub).prodMk (contDiff_slack_coord P f).contDiffOn
  have hφ_diff : ContDiffOn ℝ ∞ (Function.uncurry φ_f) (U_f ×ˢ Set.Ioo (-b_f) b_f) :=
    contDiffOn_fst.add (contDiffOn_snd.smul
      ((hcoh.contDiff {f} hf_nerve hf_card f (Finset.mem_singleton_self f)).comp
        contDiffOn_fst fun _ hp ↦ hU_sub hp.1))
  have hdot_neg1 : ∀ x ∈ P.facet f, P.normal f ⬝ᵥ e {f} f x = -1 := fun x hx ↦ by
    simpa using hcoh.dual {f} hf_nerve hf_card x
      (hcoh.face_subset {f} hf_nerve hf_card (hfacet ▸ hx))
      f (Finset.mem_singleton_self f) f (Finset.mem_singleton_self f)
  have hψ_left : ∀ x ∈ P.facet f, ∀ t ∈ Set.Ioo (-b_f) b_f,
      ψ_f (φ_f x t) = (x, t) ∧ P.slack (φ_f x t) f = t := by
    intro x hx t ht
    have hx_aff : x ∈ faceAffine P {f} := faceSet_subset_faceAffine P {f} (hfacet ▸ hx)
    have hWt : x + t • u_f f ∈ Wtilde_f :=
      hU_prop x (hU_fac (hfacet ▸ hx)) (fun _ ↦ t) fun f' hf' ↦ by
        rw [Finset.mem_singleton] at hf'; subst hf'; exact abs_lt.mpr
          ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
           lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have hπ_eq := (hπ_ray x hx_aff t hWt).2
    have hsl_f : P.slack (φ_f x t) f = t := by
      have hx_sl : P.slack x f = 0 := mem_faceAffine_iff.mp hx_aff f (Finset.mem_singleton_self f)
      rw [show φ_f x t = x + t • e {f} f x from rfl, GeomHPolytope.slack_apply, dotProduct_add,
        ← sub_sub, ← GeomHPolytope.slack_apply, hx_sl, dotProduct_smul,
        smul_eq_mul, hdot_neg1 x hx]
      ring
    exact ⟨Prod.ext hπ_eq hsl_f, hsl_f⟩
  have hcar : ∀ x ∈ P.facet f, ∀ t ∈ Set.Ico 0 b_f, φ_f x t ∈ P.carrier := by
    intro x hx t ht
    rw [← GeomHPolytope.slack_nonneg_iff_mem_carrier]
    intro g
    by_cases hgf : g = f
    · rw [hgf, (hψ_left x hx t ⟨by linarith [hbf_pos, ht.1], ht.2⟩).2]; exact ht.1
    · have hxP : x ∈ P.carrier := (GeomHPolytope.mem_facet_iff.mp hx).1
      have hxn := GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hxP g
      by_cases hsmall : insert g {f} ∈ P.geomNerve ∧ P.slack x g < η {f}
      · have hdot := hcoh.small_slack_orth {f} hf_nerve hf_card x
          (hcoh.face_subset {f} hf_nerve hf_card (hfacet ▸ hx)) g (by simp [hgf]) hsmall.1
          hsmall.2 f (Finset.mem_singleton_self f)
        rw [show φ_f x t = x + t • e {f} f x from rfl, GeomHPolytope.slack_apply, dotProduct_add,
          ← sub_sub, ← GeomHPolytope.slack_apply, dotProduct_smul,
          smul_eq_mul, hdot, mul_zero, sub_zero]
        exact hxn
      · have hc_min_le : c_min ≤ P.slack x g := by
          by_cases hins : insert g {f} ∈ P.geomNerve
          · have hge : η {f} ≤ P.slack x g := not_lt.mp fun hlt ↦ hsmall ⟨hins, hlt⟩
            exact (min_le_left _ _).trans hge
          · exact (min_le_right _ _).trans ((Finset.inf'_le c_gg (Finset.mem_univ g)).trans
              (hc_le g hgf hins x hx))
        have hbnd : |t * (P.normal g ⬝ᵥ e {f} f x)| < c_min := by
          have hle_N : (n : ℝ) * ‖P.normal g‖ * ‖e {f} f x‖ ≤ N_f := by
            have hm := hMf_bnd x (hOm_fac (hfacet ▸ hx))
            have hn := Finset.le_sup' (fun g' ↦ ‖P.normal g'‖) (Finset.mem_univ g)
            have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (n : ℝ) * ‖P.normal g‖)
            have hmul2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)) hMf_pos.le
            linarith [hmul.trans hmul2]
          have ht_abs : |t| < c_min / N_f := (abs_of_nonneg ht.1).symm ▸
            (ht.2.trans_le (min_le_right _ _))
          calc |t * (P.normal g ⬝ᵥ e {f} f x)|
              = |t| * |P.normal g ⬝ᵥ e {f} f x| := abs_mul _ _
            _ ≤ |t| * ((n : ℝ) * ‖P.normal g‖ * ‖e {f} f x‖) :=
                mul_le_mul_of_nonneg_left (abs_dotProduct_le _ _) (abs_nonneg _)
            _ ≤ |t| * N_f := mul_le_mul_of_nonneg_left hle_N (abs_nonneg _)
            _ < (c_min / N_f) * N_f := mul_lt_mul_of_pos_right ht_abs hNf_pos
            _ = c_min := div_mul_cancel₀ _ hNf_pos.ne'
        rw [show φ_f x t = x + t • e {f} f x from rfl, GeomHPolytope.slack_apply, dotProduct_add,
          ← sub_sub, ← GeomHPolytope.slack_apply, dotProduct_smul, smul_eq_mul]
        linarith [(abs_lt.mp hbnd).2]
  refine ⟨U_f, Ω₀, ψ_f, b_f, hU_op, hfacet ▸ hU_fac, hΩ₀_op, hΩ₀_fac, hbf_pos, hφ_diff,
    hψ_diff, hψ_left, fun y hy ↦ ⟨hπ_facet y hy, rfl, ?_⟩, fun x hx t ht ↦ ?_, ?_⟩
  · have hy_aff0 : y ∈ faceAffine P ∅ :=
      mem_faceAffine_iff.mpr fun _ h ↦ False.elim (Finset.notMem_empty _ h)
    exact ((hπ_decomp y ⟨hΩ₀_sub hy.1, hy_aff0⟩).1).symm
  · have hx_aff : x ∈ faceAffine P {f} := faceSet_subset_faceAffine P {f} (hfacet ▸ hx)
    have hWt : x + t • u_f f ∈ Wtilde_f :=
      hU_prop x (hU_fac (hfacet ▸ hx)) (fun _ ↦ t) fun f' hf' ↦ by
        rw [Finset.mem_singleton] at hf'; subst hf'
        rw [abs_of_nonneg ht.1]
        exact ht.2.trans_le (min_le_left _ _)
    have hray := hπ_ray x hx_aff t hWt
    refine ⟨⟨hray.1, Set.mem_iInter₂.mpr fun g hg ↦ ⟨hray.1, ?_⟩⟩, hcar x hx t ht⟩
    change c_gg g / 2 < P.slack (π_f (φ_f x t)) g
    have hm := Finset.mem_filter.mp hg
    rw [hray.2]
    linarith [hc_le g hm.2.1 hm.2.2 x hx, hc_pos g]
  · intro τ hfτ x hx t ht
    refine GeomHPolytope.mem_faceSet_iff.mpr ⟨hcar x hx.2 t ht, fun g hgτ ↦ ?_⟩
    have hne : g ≠ f := fun heq ↦ hfτ (heq ▸ hgτ)
    have hxτ : x ∈ P.faceSet (insert g {f}) := GeomHPolytope.mem_faceSet_iff.mpr
      ⟨(GeomHPolytope.mem_faceSet_iff.mp hx.1).1, fun h hh ↦ by
        rcases Finset.mem_insert.mp hh with heq | hh'
        · rw [heq]; exact (GeomHPolytope.mem_faceSet_iff.mp hx.1).2 g hgτ
        · rw [Finset.mem_singleton.mp hh']; exact (GeomHPolytope.mem_facet_iff.mp hx.2).2⟩
    have hdot := hcoh.small_slack_orth {f} hf_nerve hf_card x
      (hcoh.face_subset {f} hf_nerve hf_card (hfacet ▸ hx.2)) g (by simp [hne])
      (GeomHPolytope.mem_geomNerve_iff.mpr ⟨x, hxτ⟩)
      (by rw [GeomHPolytope.slack_apply, (GeomHPolytope.mem_faceSet_iff.mp hx.1).2 g hgτ,
        sub_self]; exact hcoh.eta_pos {f} hf_nerve hf_card)
      f (Finset.mem_singleton_self f)
    have hsl : P.slack (x + t • e {f} f x) g = P.slack x g - P.normal g ⬝ᵥ (t • e {f} f x) := by
      simp [GeomHPolytope.slack_apply, dotProduct_add]; ring
    rw [dotProduct_smul, smul_eq_mul, hdot, mul_zero, sub_zero] at hsl
    have hxg : P.slack x g = 0 := by
      rw [GeomHPolytope.slack_apply, (GeomHPolytope.mem_faceSet_iff.mp hx.1).2 g hgτ, sub_self]
    rw [hxg] at hsl
    have hzero : P.slack (φ_f x t) g = 0 := hsl
    rwa [GeomHPolytope.slack_apply, sub_eq_zero, eq_comm] at hzero

private lemma pair_commute_of_multiCollar {F : Type*} {n : ℕ} [Fintype F] [DecidableEq F]
    {P : GeomHPolytope F n} {e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ)} {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hcoh_δ : ∀ σ ∈ P.geomNerve, ∀ f ∈ σ, ∀ x ∈ P.faceSet σ, ∀ s : F → ℝ,
      (∀ g ∈ σ \ {f}, |s g| < δ) → e {f} f (x + ∑ g ∈ σ \ {f}, s g • e σ g x) = e σ f x)
    {f g : F} (hne : f ≠ g) (hne_int : (P.facet f ∩ P.facet g).Nonempty)
    {x : Fin n → ℝ} (hx : x ∈ P.facet f ∩ P.facet g)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ico 0 δ) (ht₂ : t₂ ∈ Set.Ico 0 δ) :
    let φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ) := fun f x t ↦ x + t • e {f} f x
    φ g (φ f x t₁) t₂ = φ f (φ g x t₂) t₁ := by
  have hfg_nerve : ({f, g} : Finset F) ∈ P.geomNerve :=
    GeomHPolytope.mem_geomNerve_iff.mpr <| by
      obtain ⟨x₀, hx₀⟩ := hne_int
      exact ⟨x₀, GeomHPolytope.mem_faceSet_iff.mpr ⟨(GeomHPolytope.mem_facet_iff.mp hx₀.1).1,
        fun h hh ↦ by
          rcases Finset.mem_insert.mp hh with rfl | hh'
          · exact (GeomHPolytope.mem_facet_iff.mp hx₀.1).2
          · rw [Finset.mem_singleton.mp hh']; exact (GeomHPolytope.mem_facet_iff.mp hx₀.2).2⟩⟩
  have hx_fg : x ∈ P.faceSet {f, g} := GeomHPolytope.mem_faceSet_iff.mpr
    ⟨(GeomHPolytope.mem_facet_iff.mp hx.1).1, fun h hh ↦ by
      rcases Finset.mem_insert.mp hh with rfl | hh'
      · exact (GeomHPolytope.mem_facet_iff.mp hx.1).2
      · rw [Finset.mem_singleton.mp hh']; exact (GeomHPolytope.mem_facet_iff.mp hx.2).2⟩
  let ι₁ : Fin 2 ↪ F :=
    ⟨![g, f], fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab.symm hne
      · exact absurd hab hne
      · rfl⟩
  let ι₂ : Fin 2 ↪ F :=
    ⟨![f, g], fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · rfl⟩
  have hι₁ : ∀ s, ι₁ s ∈ ({f, g} : Finset F) := fun s ↦ by
    fin_cases s
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self g)
    · exact Finset.mem_insert_self f {g}
  have hι₂ : ∀ s, ι₂ s ∈ ({f, g} : Finset F) := fun s ↦ by
    fin_cases s
    · exact Finset.mem_insert_self f {g}
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self g)
  have hb₁ : ∀ s, |![t₂, t₁] s| < δ := fun s ↦ by
    fin_cases s <;> dsimp
    · exact abs_lt.mpr ⟨by linarith [hδ_pos, ht₂.1], ht₂.2⟩
    · exact abs_lt.mpr ⟨by linarith [hδ_pos, ht₁.1], ht₁.2⟩
  have hb₂ : ∀ s, |![t₁, t₂] s| < δ := fun s ↦ by
    fin_cases s <;> dsimp
    · exact abs_lt.mpr ⟨by linarith [hδ_pos, ht₁.1], ht₁.2⟩
    · exact abs_lt.mpr ⟨by linarith [hδ_pos, ht₂.1], ht₂.2⟩
  have h1 := multiCollar_formula hδ_pos hcoh_δ ι₁ hfg_nerve hι₁ hx_fg hb₁
  have h2 := multiCollar_formula hδ_pos hcoh_δ ι₂ hfg_nerve hι₂ hx_fg hb₂
  have hlhs : multiCollar (fun f x t ↦ x + t • e {f} f x) ι₁ x ![t₂, t₁] =
      x + t₁ • e {f} f x + t₂ • e {g} g (x + t₁ • e {f} f x) := by
    simp only [multiCollar_apply, ι₁, List.ofFn_succ, Matrix.cons_val_zero,
      Fin.succ_zero_eq_one, List.ofFn_zero, Matrix.cons_val_one, multiCollarList_cons,
      multiCollarList_nil, Fin.isValue]; rfl
  have hrhs : multiCollar (fun f x t ↦ x + t • e {f} f x) ι₂ x ![t₁, t₂] =
      x + t₂ • e {g} g x + t₁ • e {f} f (x + t₂ • e {g} g x) := by
    simp only [multiCollar_apply, ι₂, List.ofFn_succ, Matrix.cons_val_zero,
      Fin.succ_zero_eq_one, List.ofFn_zero, Matrix.cons_val_one, multiCollarList_cons,
      multiCollarList_nil, Fin.isValue]; rfl
  have hs1 : x + ∑ s : Fin 2, ![t₂, t₁] s • e {f, g} (ι₁ s) x =
      x + t₂ • e {f, g} g x + t₁ • e {f, g} f x := by
    rw [Fin.sum_univ_two]; dsimp [ι₁]; abel
  have hs2 : x + ∑ s : Fin 2, ![t₁, t₂] s • e {f, g} (ι₂ s) x =
      x + t₁ • e {f, g} f x + t₂ • e {f, g} g x := by
    rw [Fin.sum_univ_two]; dsimp [ι₂]; abel
  dsimp only
  rw [← hlhs, h1, hs1]
  rw [← hrhs, h2, hs2]
  abel

private lemma nerve_of_inter_images_helper {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope)
    {φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {δ : ℝ} (hδ_pos : 0 < δ)
    {m_S : Finset F → ℝ} (hmS_pos : ∀ S, 0 < m_S S)
    (hmS_le : ∀ S, S ∉ P.geomNerve → ∀ y ∈ P.carrier, m_S S ≤ ∑ f ∈ S, P.slack y f)
    (hδ_le : ∀ S, δ ≤ m_S S / (Fintype.card F + 1))
    (hmap : ∀ f x, x ∈ P.facet f → ∀ t ∈ Set.Ico 0 δ, φ f x t ∈ P.carrier)
    (hsl : ∀ f x, x ∈ P.facet f → ∀ t ∈ Set.Ico 0 δ, P.slack (φ f x t) f = t)
    (S : Finset F) (hy : (⋂ f ∈ S, Function.uncurry (φ f) '' (P.facet f ×ˢ Set.Ico 0 δ)).Nonempty) :
    S ∈ P.geomNerve := by
  by_contra hnot
  obtain ⟨y, hy⟩ := hy
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hS_emp ↦ hnot <| by
    subst hS_emp
    exact GeomHPolytope.mem_geomNerve_iff.mpr
      (by rw [GeomHPolytope.faceSet_empty]; exact hP.nonempty)
  obtain ⟨f_s, hf_s⟩ := hS_ne
  obtain ⟨⟨x₀, t₀⟩, ⟨hx₀, ht₀⟩, hxy₀⟩ := Set.mem_iInter₂.mp hy f_s hf_s
  dsimp only [Function.uncurry] at hxy₀
  have hyP : y ∈ P.carrier := by rw [← hxy₀]; exact hmap f_s x₀ hx₀ t₀ ht₀
  have hsl_lt : ∀ f ∈ S, P.slack y f < δ := fun f hf ↦ by
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hxy⟩ := Set.mem_iInter₂.mp hy f hf
    dsimp only [Function.uncurry] at hxy
    rw [← hxy, hsl f x hx t ht]; exact ht.2
  have hlt_sum : ∑ f ∈ S, P.slack y f < ∑ _f ∈ S, δ :=
    Finset.sum_lt_sum_of_nonempty ⟨f_s, hf_s⟩ fun f hf ↦ hsl_lt f hf
  have hcard : (S.card : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ S)
  have hpos_den : (0 : ℝ) < Fintype.card F + 1 := by positivity
  have hsum_lt : ∑ f ∈ S, P.slack y f < m_S S := calc
    ∑ f ∈ S, P.slack y f < S.card * δ := by simpa using hlt_sum
    _ ≤ Fintype.card F * δ := mul_le_mul_of_nonneg_right hcard hδ_pos.le
    _ ≤ Fintype.card F * (m_S S / (Fintype.card F + 1)) :=
        mul_le_mul_of_nonneg_left (hδ_le S) (Nat.cast_nonneg _)
    _ < m_S S := by
        have := hmS_pos S
        rw [mul_div_assoc', div_lt_iff₀ hpos_den]; nlinarith
  exact not_lt.mpr (hmS_le S hnot y hyP) hsum_lt

/-- Existence of a consistent system of facet collars together with the underlying coherent
dual-slack vector fields and exact multi-collar formula. -/
theorem exists_consistentCollarSystem_with_fields {F : Type*} {n : ℕ} [Fintype F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    ∃ (δ : ℝ) (φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ)),
      IsConsistentCollarSystem P δ φ ∧
      ∃ (_hdec : DecidableEq F) (V : Finset F → Set (Fin n → ℝ))
        (e : Finset F → F → (Fin n → ℝ) → (Fin n → ℝ)) (η : Finset F → ℝ),
        IsCoherentDualSlackSystem P 1 V e η ∧
        (∀ f x t, φ f x t = x + t • e {f} f x) ∧
        (∀ {k : ℕ} (ι : Fin k ↪ F) (σ : Finset F), σ ∈ P.geomNerve → (∀ s, ι s ∈ σ) →
          ∀ x ∈ P.faceSet σ, ∀ t : Fin k → ℝ, (∀ s, t s ∈ Set.Ico 0 δ) →
            multiCollar φ ι x t = x + ∑ s : Fin k, t s • e σ (ι s) x) := by
  classical
  obtain ⟨V, e, η, hcoh⟩ := exists_coherentDualSlackSystem hP
  let φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ) := fun f x t ↦ x + t • e {f} f x
  by_cases hF : (Finset.univ : Finset F).Nonempty
  · have ⟨f₀, _⟩ := hF
    have hf_step := fun f : F ↦ exists_facet_collar_local_data hP hF hcoh f
    choose U_f Ω₀_f ψ_f b_f hU_op hU_fac hΩ₀_op hΩ₀_fac hbf_pos hφ_diff hψ_diff hψ_left
      hψ_right hφ_map hφ_face using hf_step
    have hcoh_fσ : ∀ p : Finset F × F, ∃ δ_p : ℝ, 0 < δ_p ∧
        (p.1 ∈ P.geomNerve → p.2 ∈ p.1 →
          ∃ O : Set (Fin n → ℝ), IsOpen O ∧ P.faceSet p.1 ⊆ O ∧
            ∀ x ∈ O ∩ faceAffine P p.1, ∀ s : F → ℝ, (∀ g ∈ p.1 \ {p.2}, |s g| < δ_p) →
              e {p.2} p.2 (x + ∑ g ∈ p.1 \ {p.2}, s g • e p.1 g x) = e p.1 p.2 x) := by
      rintro ⟨σ, f⟩
      by_cases hcond : σ ∈ P.geomNerve ∧ f ∈ σ
      · obtain ⟨O, δp, hOp, hOfc, _, hδp, hcoh_p⟩ := hcoh.coherence {f}
          (singleton_mem_geomNerve hP f) (by simp) σ hcond.1
          (Finset.singleton_subset_iff.mpr hcond.2)
        exact ⟨δp, hδp, fun _ _ ↦ ⟨O, hOp, hOfc, fun x hx s hs ↦ (hcoh_p x hx s hs).2 f
          (Finset.mem_singleton_self f)⟩⟩
      · exact ⟨1, one_pos, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hcond⟩
    choose δ_coh hδcoh_pos hδcoh_prop using hcoh_fσ
    have hm_S : ∀ S : Finset F, ∃ m : ℝ, 0 < m ∧
        (S ∉ P.geomNerve → ∀ y ∈ P.carrier, m ≤ ∑ f ∈ S, P.slack y f) := by
      intro S
      by_cases hS : S ∈ P.geomNerve
      · exact ⟨1, one_pos, fun hc ↦ absurd hS hc⟩
      · have hcont : ContinuousOn (fun y : Fin n → ℝ ↦ ∑ f ∈ S, P.slack y f) P.carrier :=
          continuousOn_finset_sum' fun f _ ↦ (contDiff_slack_coord P f).continuous.continuousOn
        obtain ⟨y₀, hy₀P, hy₀_min⟩ := hP.isCompact.exists_isMinOn hP.nonempty hcont
        have hy₀_pos : 0 < ∑ f ∈ S, P.slack y₀ f := by
          have hnn : ∀ f ∈ S, 0 ≤ P.slack y₀ f := fun f _ ↦
            GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hy₀P f
          refine lt_of_le_of_ne (Finset.sum_nonneg hnn) fun heq ↦ hS
            (GeomHPolytope.mem_geomNerve_iff.mpr ⟨y₀, GeomHPolytope.mem_faceSet_iff.mpr ⟨hy₀P,
              fun f hf ↦ by
                have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp heq.symm f hf
                rwa [GeomHPolytope.slack_apply, sub_eq_zero, eq_comm] at hz⟩⟩)
        exact ⟨∑ f ∈ S, P.slack y₀ f, hy₀_pos, fun _ y hy ↦ hy₀_min hy⟩
    choose m_S hmS_pos hmS_le using hm_S
    let δ₁ : ℝ := Finset.univ.inf' hF b_f
    let δ₂ : ℝ := Finset.univ.inf' ⟨(∅, f₀), Finset.mem_univ _⟩ fun p ↦ δ_coh p
    let δ₃ : ℝ := Finset.univ.inf' ⟨∅, Finset.mem_univ ∅⟩ fun S ↦ m_S S / (Fintype.card F + 1)
    let δ : ℝ := min δ₁ (min δ₂ δ₃)
    have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff _).mpr fun f _ ↦ hbf_pos f
    have hδ₂_pos : 0 < δ₂ := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδcoh_pos p
    have hδ₃_pos : 0 < δ₃ :=
      (Finset.lt_inf'_iff _).mpr fun S _ ↦ div_pos (hmS_pos S) (by positivity)
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
    have hδ_le_bf : ∀ f : F, δ ≤ b_f f := fun f ↦
      (min_le_left _ _).trans (Finset.inf'_le b_f (Finset.mem_univ f))
    have hcoh_δ : ∀ σ ∈ P.geomNerve, ∀ f ∈ σ, ∀ x ∈ P.faceSet σ, ∀ s : F → ℝ,
        (∀ g ∈ σ \ {f}, |s g| < δ) → e {f} f (x + ∑ g ∈ σ \ {f}, s g • e σ g x) = e σ f x := by
      intro σ hσ f hf x hx s hs
      obtain ⟨O, _, hOfc, hprop⟩ := hδcoh_prop (σ, f) hσ hf
      exact hprop x ⟨hOfc hx, faceSet_subset_faceAffine P σ hx⟩ s fun g hg ↦
        (hs g hg).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
          (Finset.inf'_le δ_coh (Finset.mem_univ (σ, f)))))
    have hsys : IsConsistentCollarSystem P δ φ := by
      refine ⟨hδ_pos, fun f ↦ ?_,
        fun f g hne hne_int x hx t₁ ht₁ t₂ ht₂ ↦
          pair_commute_of_multiCollar hδ_pos hcoh_δ hne hne_int hx ht₁ ht₂,
        fun S hy ↦ nerve_of_inter_images_helper hP hδ_pos hmS_pos hmS_le
          (fun S' ↦ (min_le_right _ _).trans ((min_le_right _ _).trans
            (Finset.inf'_le (fun S'' ↦ m_S S'' / (Fintype.card F + 1)) (Finset.mem_univ S'))))
          (fun f x hx t ht ↦ (hφ_map f x hx t ⟨ht.1, ht.2.trans_le (hδ_le_bf f)⟩).2)
          (fun f x hx t ht ↦ (hψ_left f x hx t
            ⟨by linarith [hbf_pos f, ht.1], ht.2.trans_le (hδ_le_bf f)⟩).2)
          S hy⟩
      let Ωf : Set (Fin n → ℝ) := Ω₀_f f ∩ {y | P.slack y f < δ}
      refine ⟨hδ_pos, ⟨U_f f, Ωf, ψ_f f, hU_op f, hU_fac f,
        (hφ_diff f).mono (Set.prod_mono Subset.rfl
          (Set.Ioo_subset_Ioo (neg_le_neg (hδ_le_bf f)) (hδ_le_bf f))),
        (hΩ₀_op f).inter (isOpen_lt (contDiff_slack_coord P f).continuous continuous_const),
        fun x hx ↦ ⟨hΩ₀_fac f hx, ?_⟩, ?_, (hψ_diff f).mono inter_subset_left, ?_,
        fun x hx t ht ↦ (hψ_left f x hx t
          ⟨by linarith [hbf_pos f, ht.1], ht.2.trans_le (hδ_le_bf f)⟩).1,
        fun y hy ↦ (hψ_right f y ⟨hy.1.1, hy.2⟩).2.2⟩,
        fun x hx ↦ by simp [φ],
        fun x hx t ht ↦ (hφ_map f x hx t ⟨ht.1, ht.2.trans_le (hδ_le_bf f)⟩).2,
        fun τ hfτ _ x hx t ht ↦
          hφ_face f τ hfτ x hx t ⟨ht.1, ht.2.trans_le (hδ_le_bf f)⟩⟩
      · change P.slack x f < δ
        have hfx := (GeomHPolytope.mem_facet_iff.mp hx).2
        simpa [GeomHPolytope.slack_apply, hfx] using hδ_pos
      · ext y; constructor
        · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
          have ht' : t ∈ Set.Ico 0 (b_f f) := ⟨ht.1, ht.2.trans_le (hδ_le_bf f)⟩
          have hm := hφ_map f x hx t ht'
          have hsl := (hψ_left f x hx t ⟨by linarith [hbf_pos f, ht.1], ht'.2⟩).2
          have ht_lt : t < δ := ht.2
          exact ⟨⟨hm.1, by change P.slack (φ f x t) f < δ; rwa [hsl]⟩, hm.2⟩
        · rintro ⟨⟨hyΩ₀, hy_lt⟩, hyP⟩
          have hr := hψ_right f y ⟨hyΩ₀, hyP⟩
          exact ⟨ψ_f f y, ⟨hr.1, (hr.2.1 ▸ GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hyP f),
            by rw [hr.2.1]; exact hy_lt⟩, hr.2.2⟩
      · intro y ⟨⟨hyΩ₀, hy_lt⟩, hyP⟩
        have hr := hψ_right f y ⟨hyΩ₀, hyP⟩
        exact ⟨hr.1, hr.2.1 ▸ GeomHPolytope.slack_nonneg_iff_mem_carrier.mpr hyP f,
          by rw [hr.2.1]; exact hy_lt⟩
    refine ⟨δ, φ, hsys, Classical.decEq F, V, e, η, hcoh, fun _ _ _ ↦ rfl, ?_⟩
    intro k ι σ hσ hι x hx t ht
    exact multiCollar_formula hδ_pos hcoh_δ ι hσ hι hx fun s ↦
      abs_lt.mpr ⟨by linarith [hδ_pos, (ht s).1], (ht s).2⟩
  · have hEmpty : IsEmpty F := ⟨fun f ↦ hF ⟨f, Finset.mem_univ f⟩⟩
    have hsys : IsConsistentCollarSystem P 1 φ :=
      ⟨one_pos, fun f ↦ False.elim (hEmpty.false f), fun f ↦ False.elim (hEmpty.false f),
        fun S _ ↦ by
          have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun f _ ↦ hEmpty.false f
          subst hS
          exact GeomHPolytope.mem_geomNerve_iff.mpr
            (by rw [GeomHPolytope.faceSet_empty]; exact hP.nonempty)⟩
    refine ⟨1, φ, hsys, Classical.decEq F, V, e, η, hcoh, fun _ _ _ ↦ rfl, ?_⟩
    intro k ι σ hσ hι x hx t ht
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [multiCollar_apply]
    · exact False.elim (hEmpty.false (ι ⟨0, hk⟩))

/-- Any compact simple $H$-polytope `P` admits a consistent system of facet collars. -/
theorem exists_consistentCollarSystem {F : Type*} {n : ℕ} [Fintype F]
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    ∃ (δ : ℝ) (φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ)),
      IsConsistentCollarSystem P δ φ :=
  let ⟨δ, φ, hsys, _⟩ := exists_consistentCollarSystem_with_fields hP
  ⟨δ, φ, hsys⟩

end ConsistentSystemExistence

end Papers.arxiv_2503_00446
