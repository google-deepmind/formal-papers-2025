module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Wainwright, "Wild refitting for
   black box prediction", arXiv:2506.21460 (v1), https://arxiv.org/abs/2506.21460. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21460.WildComplexity

/-!
# Borel Measurability of Localized Complexities over Compact Evaluation Images

This module establishes upper semicontinuity and Borel measurability for the localized noise
complexity $Z_n$, Rademacher-symmetrized noise complexity $Z_n^\varepsilon$, and idealized wild
complexity $W_n^{\mathrm{ideal}}$ when the design-point evaluation image
$\{(f(x_1), \dots, f(x_n)) \mid f \in \mathcal{F}\} \subseteq \mathbb{R}^n$ is compact, without
requiring convexity of $\mathcal{F}$ or constrained least-squares optimality of the estimator
$\mathcal{M}$.

## Main declarations

- `Papers.arxiv_2506_21460.vecBallNoiseComplexity`:
  vector-space representation of localized complexity over a subset $C \subseteq \mathbb{R}^n$.
- `Papers.arxiv_2506_21460.vecBallNoiseComplexity_def`,
  `Papers.arxiv_2506_21460.projNoiseComplexity_eq_vecBallNoiseComplexity`,
  `Papers.arxiv_2506_21460.projRademacherComplexity_eq_vecBallNoiseComplexity`,
  `Papers.arxiv_2506_21460.idealWildComplexity_eq_vecBallNoiseComplexity`:
  exact identifications between function-space localized complexities and `vecBallNoiseComplexity`.
- `Papers.arxiv_2506_21460.isClosed_setOf_le_vecBallNoiseComplexity_of_isCompact`:
  upper semicontinuity (closed superlevel sets over $C \times \mathbb{R}_{\ge 0}$) when $C$ is
  compact.
- `Papers.arxiv_2506_21460.measurable_vecBallNoiseComplexity_comp`,
  `Papers.arxiv_2506_21460.measurable_projNoiseComplexity_comp`,
  `Papers.arxiv_2506_21460.measurable_projRademacherComplexity_comp`,
  `Papers.arxiv_2506_21460.measurable_idealWildComplexity_comp`:
  Borel measurability of composed localized complexities for measurable noise vectors,
  non-negative measurable radii, and coordinatewise measurable estimators into compact classes.

## Source correspondence

- `final_wild_refitting.tex` (`arXiv:2506.21460v2`):
  - Section 3.1.1, Section 3.2, and Section 3.3: compact constraint set
    $\mathcal{C} \subset \mathbb{R}^n$ without convexity in Theorem 1 and Theorem 2(a), requiring
    Borel measurability of $Z_n(r)$, $Z_n^\varepsilon(r)$, and $W_n^{\mathrm{ideal}}(r)$ for the
    general independent symmetric noise probability lifts.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2506_21460

/-- Vector-space localized noise complexity over a constraint set $C \subseteq \mathbb{R}^n$
centered at $v_0 \in \mathbb{R}^n$ with radius $r \in \mathbb{R}$ and weight vector $u$. -/
noncomputable def vecBallNoiseComplexity {n : ℕ} (C : Set (Fin n → ℝ))
    (u v₀ : Fin n → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun v : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u i * (v i - v₀ i)) ''
    {v ∈ C | vecEmpNorm (v - v₀) ≤ r})

/-- Definitional unfolding of `vecBallNoiseComplexity`. -/
theorem vecBallNoiseComplexity_def {n : ℕ} (C : Set (Fin n → ℝ))
    (u v₀ : Fin n → ℝ) (r : ℝ) :
    vecBallNoiseComplexity C u v₀ r =
      sSup ((fun v : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u i * (v i - v₀ i)) ''
        {v ∈ C | vecEmpNorm (v - v₀) ≤ r}) := by
  unfold vecBallNoiseComplexity
  rfl

private lemma bddAbove_vecBallNoiseComplexity {n : ℕ} (C : Set (Fin n → ℝ))
    (u v₀ : Fin n → ℝ) (r : ℝ) :
    BddAbove ((fun v : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u i * (v i - v₀ i)) ''
      {v ∈ C | vecEmpNorm (v - v₀) ≤ r}) := by
  refine ⟨vecEmpNorm u * max r 0, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hid_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, u i * (v i - v₀ i) =
      empInnerVec (id : Fin n → Fin n) u (v - v₀) := rfl
  have hnorm_eq : empNorm (id : Fin n → Fin n) (v - v₀) = vecEmpNorm (v - v₀) := rfl
  dsimp only
  rw [hid_eq]
  calc
    empInnerVec (id : Fin n → Fin n) u (v - v₀)
        ≤ |empInnerVec (id : Fin n → Fin n) u (v - v₀)| := le_abs_self _
    _ ≤ vecEmpNorm u * empNorm (id : Fin n → Fin n) (v - v₀) :=
        abs_empInnerVec_le_vecEmpNorm_mul id u (v - v₀)
    _ = vecEmpNorm u * vecEmpNorm (v - v₀) := by rw [hnorm_eq]
    _ ≤ vecEmpNorm u * max r 0 :=
        mul_le_mul_of_nonneg_left (hv.2.trans (le_max_left r 0)) (vecEmpNorm_nonneg u)

/-- Exact identification of `projNoiseComplexity` with `vecBallNoiseComplexity` over the
design-point evaluation image of $\mathcal{F}$. -/
theorem projNoiseComplexity_eq_vecBallNoiseComplexity {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (u : Fin n → ℝ) (fproj : X → ℝ) (r : ℝ) :
    projNoiseComplexity x F u fproj r =
      vecBallNoiseComplexity ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F)
        u (fun i ↦ fproj (x i)) r := by
  rw [vecBallNoiseComplexity_def]
  change sSup ((fun f : X → ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, u i * (f (x i) - fproj (x i))) ''
      {f ∈ F | empNorm x (f - fproj) ≤ r}) =
    sSup ((fun v : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u i * (v i - fproj (x i))) ''
      {v ∈ (fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F |
        vecEmpNorm (v - fun i ↦ fproj (x i)) ≤ r})
  congr 1
  ext z
  constructor
  · rintro ⟨f, ⟨hfF, hfnorm⟩, rfl⟩
    refine ⟨fun i ↦ f (x i), ⟨⟨f, hfF, rfl⟩, ?_⟩, rfl⟩
    have hnorm : vecEmpNorm ((fun i ↦ f (x i)) - fun i ↦ fproj (x i)) = empNorm x (f - fproj) :=
      rfl
    exact hnorm ▸ hfnorm
  · rintro ⟨v, ⟨⟨f, hfF, rfl⟩, hvnorm⟩, rfl⟩
    refine ⟨f, ⟨hfF, ?_⟩, rfl⟩
    have hnorm : empNorm x (f - fproj) = vecEmpNorm ((fun i ↦ f (x i)) - fun i ↦ fproj (x i)) :=
      rfl
    exact hnorm ▸ hvnorm

/-- Exact identification of `projRademacherComplexity` with `vecBallNoiseComplexity` over the
design-point evaluation image of $\mathcal{F}$. -/
theorem projRademacherComplexity_eq_vecBallNoiseComplexity {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (u : Fin n → ℝ) (fproj : X → ℝ) (ε : Fin n → Bool) (r : ℝ) :
    projRademacherComplexity x F u fproj ε r =
      vecBallNoiseComplexity ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F)
        (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * u i) (fun i ↦ fproj (x i)) r :=
  projNoiseComplexity_eq_vecBallNoiseComplexity x F
    (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * u i) fproj r

/-- Exact identification of `idealWildComplexity` with `vecBallNoiseComplexity` over the
design-point evaluation image of $\mathcal{F}$. -/
theorem idealWildComplexity_eq_vecBallNoiseComplexity {X : Type*} {n : ℕ} (x : Fin n → X)
    (F : Set (X → ℝ)) (u : Fin n → ℝ) (g : X → ℝ) (ε : Fin n → Bool) (r : ℝ) :
    idealWildComplexity x F u g ε r =
      vecBallNoiseComplexity ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F)
        (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * u i) (fun i ↦ g (x i)) r :=
  projNoiseComplexity_eq_vecBallNoiseComplexity x F
    (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * u i) g r

/-- Upper semicontinuity of `vecBallNoiseComplexity C`: whenever $C \subseteq \mathbb{R}^n$ is
compact, the restricted superlevel set
$\{(u, v_0, r) \mid v_0 \in C,\; 0 \le r,\; c \le \mathrm{vecBallNoiseComplexity}(C, u, v_0, r)\}$
is closed in $\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}$. -/
theorem isClosed_setOf_le_vecBallNoiseComplexity_of_isCompact {n : ℕ} {C : Set (Fin n → ℝ)}
    (hK : IsCompact C) (c : ℝ) :
    IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ |
      p.2.1 ∈ C ∧ 0 ≤ p.2.2 ∧ c ≤ vecBallNoiseComplexity C p.1 p.2.1 p.2.2} := by
  refine IsSeqClosed.isClosed ?_
  intro p p₀ hp hp_lim
  have hp_mem : ∀ k, (p k).2.1 ∈ C := fun k ↦ (hp k).1
  have hp_nonneg : ∀ k, 0 ≤ (p k).2.2 := fun k ↦ (hp k).2.1
  have hp_le : ∀ k, c ≤ vecBallNoiseComplexity C (p k).1 (p k).2.1 (p k).2.2 :=
    fun k ↦ (hp k).2.2
  have hp1_lim : Tendsto (fun k ↦ (p k).1) atTop (nhds p₀.1) :=
    continuous_fst.continuousAt.tendsto.comp hp_lim
  have hp21_lim : Tendsto (fun k ↦ (p k).2.1) atTop (nhds p₀.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp_lim
  have hp22_lim : Tendsto (fun k ↦ (p k).2.2) atTop (nhds p₀.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hp_lim
  have hp₀_mem : p₀.2.1 ∈ C :=
    hK.isClosed.mem_of_tendsto hp21_lim (Eventually.of_forall hp_mem)
  have hp₀_nonneg : 0 ≤ p₀.2.2 :=
    isClosed_Ici.mem_of_tendsto hp22_lim (Eventually.of_forall hp_nonneg)
  have hex_max : ∀ k : ℕ, ∃ vk ∈ C,
      vecEmpNorm (vk - (p k).2.1) ≤ (p k).2.2 ∧
      c ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (p k).1 i * (vk i - (p k).2.1 i) := fun k ↦ by
    let Bk : Set (Fin n → ℝ) := {v ∈ C | vecEmpNorm (v - (p k).2.1) ≤ (p k).2.2}
    have hBk_closed : IsClosed {v : Fin n → ℝ | vecEmpNorm (v - (p k).2.1) ≤ (p k).2.2} :=
      isClosed_le (continuous_vecEmpNorm.comp (continuous_id.sub continuous_const))
        continuous_const
    have hBk_compact : IsCompact Bk := hK.inter_right hBk_closed
    have hBk_ne : Bk.Nonempty := by
      refine ⟨(p k).2.1, hp_mem k, ?_⟩
      have hz : vecEmpNorm (0 : Fin n → ℝ) = empNorm (id : Fin n → Fin n) 0 := rfl
      simpa only [sub_self, hz, empNorm_zero] using hp_nonneg k
    have hLk_cont : Continuous (fun v : Fin n → ℝ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, (p k).1 i * (v i - (p k).2.1 i)) := by fun_prop
    obtain ⟨vk, hvk_mem, hvk_max⟩ := hBk_compact.exists_isMaxOn hBk_ne hLk_cont.continuousOn
    have hsup_le : vecBallNoiseComplexity C (p k).1 (p k).2.1 (p k).2.2 ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (p k).1 i * (vk i - (p k).2.1 i) := by
      refine csSup_le (hBk_ne.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hvk_max hv
    exact ⟨vk, hvk_mem.1, hvk_mem.2, (hp_le k).trans hsup_le⟩
  choose v hv_C hv_ball hv_ge using hex_max
  obtain ⟨v₀, hv₀_C, φ, hφ_mono, hv_lim⟩ := hK.tendsto_subseq hv_C
  have hv₀_ball : vecEmpNorm (v₀ - p₀.2.1) ≤ p₀.2.2 := by
    have hnorm_lim :
        Tendsto (fun k ↦ vecEmpNorm (v (φ k) - (p (φ k)).2.1)) atTop
          (nhds (vecEmpNorm (v₀ - p₀.2.1))) :=
      continuous_vecEmpNorm.continuousAt.tendsto.comp
        (hv_lim.sub (hp21_lim.comp hφ_mono.tendsto_atTop))
    exact le_of_tendsto_of_tendsto' hnorm_lim (hp22_lim.comp hφ_mono.tendsto_atTop)
      fun k ↦ hv_ball (φ k)
  have hc_le_obj : c ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, p₀.1 i * (v₀ i - p₀.2.1 i) := by
    have hobj_lim :
        Tendsto (fun k ↦
            (n : ℝ)⁻¹ * ∑ i : Fin n, (p (φ k)).1 i * (v (φ k) i - (p (φ k)).2.1 i))
          atTop (nhds ((n : ℝ)⁻¹ * ∑ i : Fin n, p₀.1 i * (v₀ i - p₀.2.1 i))) := by
      refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ ?_)
      have hi₁ : Tendsto (fun k ↦ (p (φ k)).1 i) atTop (nhds (p₀.1 i)) :=
        ((continuous_apply i).continuousAt.tendsto.comp hp1_lim).comp hφ_mono.tendsto_atTop
      have hi₂ : Tendsto (fun k ↦ v (φ k) i) atTop (nhds (v₀ i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hv_lim
      have hi₃ : Tendsto (fun k ↦ (p (φ k)).2.1 i) atTop (nhds (p₀.2.1 i)) :=
        ((continuous_apply i).continuousAt.tendsto.comp hp21_lim).comp hφ_mono.tendsto_atTop
      exact hi₁.mul (hi₂.sub hi₃)
    exact ge_of_tendsto hobj_lim (Eventually.of_forall fun k ↦ hv_ge (φ k))
  have hle_sup : (n : ℝ)⁻¹ * ∑ i : Fin n, p₀.1 i * (v₀ i - p₀.2.1 i) ≤
      vecBallNoiseComplexity C p₀.1 p₀.2.1 p₀.2.2 :=
    le_csSup (bddAbove_vecBallNoiseComplexity C p₀.1 p₀.2.1 p₀.2.2)
      ⟨v₀, ⟨hv₀_C, hv₀_ball⟩, rfl⟩
  exact ⟨hp₀_mem, hp₀_nonneg, hc_le_obj.trans hle_sup⟩

/-- Borel measurability of `a ↦ vecBallNoiseComplexity C (u a) (v₀ a) (rad a)` for any compact set
$C \subseteq \mathbb{R}^n$, measurable maps $u, v_0, \mathrm{rad}$ with $v_0(a) \in C$ and
$0 \le \mathrm{rad}(a)$ everywhere. -/
theorem measurable_vecBallNoiseComplexity_comp {α : Type*} [MeasurableSpace α] {n : ℕ}
    {C : Set (Fin n → ℝ)} (hK : IsCompact C)
    {u v₀ : α → Fin n → ℝ} {rad : α → ℝ}
    (hu : Measurable u) (hv₀ : Measurable v₀) (hrad : Measurable rad)
    (hv₀_mem : ∀ a, v₀ a ∈ C) (hrad_nonneg : ∀ a, 0 ≤ rad a) :
    Measurable (fun a ↦ vecBallNoiseComplexity C (u a) (v₀ a) (rad a)) := by
  refine measurable_of_Ici fun c ↦ ?_
  have hpre :
      (fun a ↦ vecBallNoiseComplexity C (u a) (v₀ a) (rad a)) ⁻¹' Set.Ici c =
        (fun a ↦ (u a, v₀ a, rad a)) ⁻¹'
          {p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ |
            p.2.1 ∈ C ∧ 0 ≤ p.2.2 ∧ c ≤ vecBallNoiseComplexity C p.1 p.2.1 p.2.2} := by
    ext a
    simp [hv₀_mem a, hrad_nonneg a]
  rw [hpre]
  exact (isClosed_setOf_le_vecBallNoiseComplexity_of_isCompact hK c).measurableSet.preimage
    (hu.prodMk (hv₀.prodMk hrad))

/-- Borel measurability of `a ↦ projNoiseComplexity x F (u a) fproj (rad a)` when the
design-point evaluation image of $\mathcal{F}$ is compact, $f^\dagger \in \mathcal{F}$, and
$u, \mathrm{rad}$ are measurable with $\mathrm{rad} \ge 0$. -/
theorem measurable_projNoiseComplexity_comp {α X : Type*} [MeasurableSpace α] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ))
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F))
    {fproj : X → ℝ} (hfproj : fproj ∈ F)
    {u : α → Fin n → ℝ} {rad : α → ℝ}
    (hu : Measurable u) (hrad : Measurable rad) (hrad_nonneg : ∀ a, 0 ≤ rad a) :
    Measurable (fun a ↦ projNoiseComplexity x F (u a) fproj (rad a)) := by
  simp_rw [projNoiseComplexity_eq_vecBallNoiseComplexity]
  exact measurable_vecBallNoiseComplexity_comp hK hu measurable_const hrad
    (fun _ ↦ ⟨fproj, hfproj, rfl⟩) hrad_nonneg

/-- Borel measurability of `a ↦ projRademacherComplexity x F (u a) fproj ε (rad a)` when the
design-point evaluation image of $\mathcal{F}$ is compact, $f^\dagger \in \mathcal{F}$, and
$u, \mathrm{rad}$ are measurable with $\mathrm{rad} \ge 0$. -/
theorem measurable_projRademacherComplexity_comp {α X : Type*} [MeasurableSpace α] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ))
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F))
    {fproj : X → ℝ} (hfproj : fproj ∈ F) (ε : Fin n → Bool)
    {u : α → Fin n → ℝ} {rad : α → ℝ}
    (hu : Measurable u) (hrad : Measurable rad) (hrad_nonneg : ∀ a, 0 ≤ rad a) :
    Measurable (fun a ↦ projRademacherComplexity x F (u a) fproj ε (rad a)) := by
  simp_rw [projRademacherComplexity_eq_vecBallNoiseComplexity]
  have hsign : Measurable (fun (a : α) (i : Fin n) ↦
      ProbabilityTheory.rademacherSign (ε i) * u a i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul ((measurable_pi_apply i).comp hu)
  exact measurable_vecBallNoiseComplexity_comp hK hsign measurable_const hrad
    (fun _ ↦ ⟨fproj, hfproj, rfl⟩) hrad_nonneg

/-- Borel measurability of `a ↦ idealWildComplexity x F (u a) (g a) ε (rad a)` when the
design-point evaluation image of $\mathcal{F}$ is compact, $g(a) \in \mathcal{F}$ everywhere with
measurable coordinate evaluations $a \mapsto g(a)(x_i)$, and $u, \mathrm{rad}$ are measurable with
$\mathrm{rad} \ge 0$. -/
theorem measurable_idealWildComplexity_comp {α X : Type*} [MeasurableSpace α] {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ))
    (hK : IsCompact ((fun (f : X → ℝ) (i : Fin n) ↦ f (x i)) '' F))
    {g : α → (X → ℝ)} (hg : ∀ a, g a ∈ F)
    (hg_meas : ∀ i : Fin n, Measurable (fun a ↦ g a (x i)))
    {u : α → Fin n → ℝ} {rad : α → ℝ}
    (hu : Measurable u) (hrad : Measurable rad) (hrad_nonneg : ∀ a, 0 ≤ rad a)
    (ε : Fin n → Bool) :
    Measurable (fun a ↦ idealWildComplexity x F (u a) (g a) ε (rad a)) := by
  simp_rw [idealWildComplexity_eq_vecBallNoiseComplexity]
  have hsign : Measurable (fun (a : α) (i : Fin n) ↦
      ProbabilityTheory.rademacherSign (ε i) * u a i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul ((measurable_pi_apply i).comp hu)
  have hg_pi : Measurable (fun (a : α) (i : Fin n) ↦ g a (x i)) :=
    measurable_pi_iff.mpr hg_meas
  exact measurable_vecBallNoiseComplexity_comp hK hsign hg_pi hrad
    (fun a ↦ ⟨g a, hg a, rfl⟩) hrad_nonneg

end Papers.arxiv_2506_21460
