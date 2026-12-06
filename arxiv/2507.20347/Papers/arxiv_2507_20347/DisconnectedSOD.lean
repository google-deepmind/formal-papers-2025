module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Deepshikha and Aniruddha Samanta, "On spectrally optimal duals for r-erasures of frames generated
by graphs", arXiv:2507.20347v1, https://arxiv.org/abs/2507.20347. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2507_20347.GraphDual

/-!
# Spectrally Optimal Duals for Disconnected Graphs

Formalizes the spectral radius and spectrally optimal dual (`SOD^r`) results for frames generated
by disconnected simple graphs in `arXiv:2507.20347v1` under standard Lean axioms:
* Componentwise decomposition and cubic annihilation of canonical-dual erasure operators, yielding
  `clmSpectralRadius (erasureOp Φ (canonicalDual ℂ Φ) Λ) ≤ 1` for every simple graph `G` and every
  erasure subset `Λ`.
* Exact canonical-dual erasure spectral radius `erasureSpectralRadius Φ (canonicalDual ℂ Φ) r = 1`
  and universal dual-frame lower bound `1 ≤ erasureSpectralRadius Φ Ψ r` for every non-null graph
  `G ≠ ⊥` and `2 ≤ r ≤ Fintype.card V` (Theorem 3.3 part 1 and Theorem 3.4).
* Explicit construction of a non-canonical spectrally optimal dual frame for every disconnected
  non-null graph (`1 < Fintype.card G.ConnectedComponent` and `G ≠ ⊥`), establishing non-uniqueness
  of `SOD^r` frames for `1 ≤ r < Fintype.card V` (Theorems 2.6, 3.3, and 3.6).
* Counterexamples on null graphs `⊥ : SimpleGraph (Fin 2)` and `⊥ : SimpleGraph (Fin 3)` showing
  that the hypothesis `G ≠ ⊥` (used inside the paper's proofs at `main.tex:297,379`) is required
  in the statements of Theorems 2.6, 3.3, 3.4, and 3.6.

## Main declarations

* `Papers.arxiv_2507_20347.IsGraphFrame.clmSpectralRadius_erasureOp_canonicalDual_le_one`:
  spectral radius bound `≤ 1` for arbitrary canonical-dual erasure operators on any graph.
* `Papers.arxiv_2507_20347.IsGraphFrame.one_le_erasureSpectralRadius_of_ne_bot`: lower bound
  `1 ≤ erasureSpectralRadius Φ Ψ r` for any dual frame when `G ≠ ⊥` and `2 ≤ r ≤ |V|`.
* `Papers.arxiv_2507_20347.IsGraphFrame.erasureSpectralRadius_canonicalDual_eq_one_of_ne_bot`,
  `Papers.arxiv_2507_20347.IsLGFrame.erasureSpectralRadius_canonicalDual_eq_one_of_ne_bot`:
  `ρ^{(r)}_{Φ, S_Φ⁻¹ Φ} = 1` when `G ≠ ⊥` and `2 ≤ r ≤ |V|` (Theorem 3.4).
* `Papers.arxiv_2507_20347.IsGraphFrame.isSODFrame_canonicalDual_and_exists_ne`,
  `Papers.arxiv_2507_20347.IsLGFrame.isSODFrame_canonicalDual_and_exists_ne`: canonical dual is
  a non-unique `SOD^r` frame for disconnected non-null graphs (Theorems 2.6 and 3.6).
* `Papers.arxiv_2507_20347.exists_isLGFrame_isSODFrame_canonicalDual_and_exists_ne`: existence of
  an `L_G(n, n - k)`-frame with unit canonical erasure spectral radius and non-unique `SOD^r` duals
  (Theorem 3.3).
* `Papers.arxiv_2507_20347.nullGraphFinTwo_erasureSpectralRadius_eq_zero`,
  `Papers.arxiv_2507_20347.nullGraphFinThree_erasureSpectralRadius_eq_zero`,
  `Papers.arxiv_2507_20347.exists_nullGraphFinThree_counterexample`: null-graph
  counterexamples when `G = ⊥`.
* `Papers.arxiv_2507_20347.exists_disconnected_ne_bot_isLGFrame_witness`: unconditional
  non-vacuity witness for disconnected non-null graphs on `Fin 3`.

## Source correspondence

Formalizes Theorem 2.6 (`main.tex:121-123`), Theorem 3.3 (`main.tex:240-333`), Theorem 3.4
(`main.tex:337-342`), and Theorem 3.6 (`main.tex:367-419`) of `arXiv:2507.20347v1`.

## Formalization Notes

In `arXiv:2507.20347v1`, Theorems 2.6, 3.3, 3.4, and 3.6 state only `k > 1` connected components
without excluding the edgeless (null) graph `G = ⊥` (although the proofs of Theorems 3.3 and 3.6 at
`main.tex:297` and `main.tex:379` explicitly assume `G` is not a null graph). When `G = ⊥`, we have
`k = n`, so the ambient space `ℂ^{n - k}` is zero-dimensional, every erasure operator has spectral
radius `0 ≠ 1`, and the canonical dual is the unique dual frame. See
`README.md#formalization-notes`.
-/

public section
noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2507_20347

open FiniteFrame

/-! ### Finite-Dimensionality of Frame Spaces and Component Partitions -/

section Preliminaries

private lemma finiteDimensional_of_isFrame {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Fintype ι]
    {Φ : ι → E} (hΦ : IsFrame ℂ Φ) : FiniteDimensional ℂ E := by
  have hsp : IsStrictlyPositive (frameOp ℂ Φ) :=
    isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  have hsurj : Function.Surjective (frameOp ℂ Φ) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hsp.isUnit).2
  have hspan : Submodule.span ℂ (Set.range Φ) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    rw [frameOp_apply]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  classical
  exact Module.Finite.of_fg_top ⟨Finset.univ.image Φ, by simpa using hspan⟩

private def compVerts {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = c

private lemma mem_compVerts_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : G.ConnectedComponent} {v : V} :
    v ∈ compVerts G c ↔ G.connectedComponentMk v = c := by
  classical
  simp [compVerts]

private lemma compVerts_eq_componentFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    compVerts G (G.connectedComponentMk u) = componentFinset G u := by
  ext v
  rw [mem_compVerts_iff, mem_componentFinset_iff, SimpleGraph.ConnectedComponent.eq]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

private lemma compVerts_card_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) : 0 < (compVerts G c).card := by
  obtain ⟨u, hu⟩ := c.exists_rep
  have hc : G.connectedComponentMk u = c := hu
  rw [← hc, compVerts_eq_componentFinset]
  exact componentFinset_card_pos G u

private lemma exists_adj_of_ne_bot {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) :
    ∃ u v : V, G.Adj u v := by
  by_contra h
  push Not at h
  apply hG
  ext u v
  simp [h u v]

private lemma clmSpectralRadius_le_of_forall_mem_spectrum {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} {r : ℝ} (hr : 0 ≤ r) (hspec : ∀ μ ∈ spectrum ℂ T, ‖μ‖ ≤ r) :
    clmSpectralRadius T ≤ r := by
  have hsr : spectralRadius ℂ T ≤ ENNReal.ofReal r := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hspec μ hμ)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsr
  rwa [ENNReal.toReal_ofReal hr, ← clmSpectralRadius_def] at hto

end Preliminaries

/-! ### Componentwise Cubic Annihilation and Spectral Radius Upper Bound -/

section CanonicalUpperBound

private def compSlice {V : Type*} (G : SimpleGraph V) (Λ : Finset V)
    (c : G.ConnectedComponent) : Finset V := by
  classical
  exact Λ.filter fun v : V ↦ G.connectedComponentMk v = c

private lemma mem_compSlice_iff {V : Type*} {G : SimpleGraph V} {Λ : Finset V}
    {c : G.ConnectedComponent} {v : V} :
    v ∈ compSlice G Λ c ↔ v ∈ Λ ∧ G.connectedComponentMk v = c := by
  classical
  simp [compSlice]

private lemma compSlice_subset_compVerts {V : Type*} [Fintype V] (G : SimpleGraph V) (Λ : Finset V)
    (c : G.ConnectedComponent) : compSlice G Λ c ⊆ compVerts G c := by
  intro v hv
  rw [mem_compSlice_iff] at hv
  exact mem_compVerts_iff.mpr hv.2

private lemma erasureOp_eq_sum_compSlice {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Φ Ψ : V → E) (Λ : Finset V) :
    erasureOp Φ Ψ Λ = ∑ c : G.ConnectedComponent, erasureOp Φ Ψ (compSlice G Λ c) := by
  let tComp : Finset G.ConnectedComponent := Finset.univ
  ext x
  simp only [erasureOp_apply, sum_apply, compSlice]
  classical
  exact (Finset.sum_fiberwise_of_maps_to
    (s := Λ) (t := tComp) (g := G.connectedComponentMk)
    (fun _ _ ↦ Finset.mem_univ _) (fun v : V ↦ ⟪Φ v, x⟫_ℂ • Ψ v)).symm

private lemma norm_compSlice_eigenvalue_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (Λ : Finset V) (c : G.ConnectedComponent) :
    ‖(1 : ℂ) - ((compSlice G Λ c).card : ℂ) / ((compVerts G c).card : ℂ)‖ ≤ 1 := by
  have hpos : (0 : ℝ) < (compVerts G c).card :=
    Nat.cast_pos.mpr (compVerts_card_pos G c)
  have hle : ((compSlice G Λ c).card : ℝ) ≤ (compVerts G c).card :=
    Nat.cast_le.mpr (Finset.card_le_card (compSlice_subset_compVerts G Λ c))
  have hdiv_nonneg : 0 ≤ ((compSlice G Λ c).card : ℝ) / (compVerts G c).card :=
    div_nonneg (Nat.cast_nonneg _) hpos.le
  have hdiv_le_one : ((compSlice G Λ c).card : ℝ) / (compVerts G c).card ≤ 1 :=
    (div_le_one hpos).mpr hle
  have hcast :
      (1 : ℂ) - ((compSlice G Λ c).card : ℂ) / ((compVerts G c).card : ℂ) =
        (((1 : ℝ) - ((compSlice G Λ c).card : ℝ) / (compVerts G c).card : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

variable {V E : Type*} [Fintype V] [DecidableEq V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma erasureOp_compSlice_mul_of_ne {G : SimpleGraph V} [DecidableRel G.Adj] {Φ : V → E}
    (hΦ : IsGraphFrame G Φ) (Λ : Finset V) {c₁ c₂ : G.ConnectedComponent} (hne : c₁ ≠ c₂) :
    erasureOp Φ (canonicalDual ℂ Φ) (compSlice G Λ c₁) *
      erasureOp Φ (canonicalDual ℂ Φ) (compSlice G Λ c₂) = 0 := by
  ext x
  simp only [mul_apply_eq_comp, zero_apply, erasureOp_apply, map_sum, map_smul]
  refine Finset.sum_eq_zero fun v₂ hv₂ ↦ ?_
  rw [mem_compSlice_iff] at hv₂
  have hzero : ∑ v₁ ∈ compSlice G Λ c₁,
      ⟪Φ v₁, canonicalDual ℂ Φ v₂⟫_ℂ • canonicalDual ℂ Φ v₁ = 0 := by
    refine Finset.sum_eq_zero fun v₁ hv₁ ↦ ?_
    rw [mem_compSlice_iff] at hv₁
    have hnot : ¬ G.Reachable v₂ v₁ := by
      intro hreach
      apply hne
      rw [← hv₁.2, ← hv₂.2]
      exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
    have hinner : ⟪Φ v₁, canonicalDual ℂ Φ v₂⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hΦ.inner_canonicalDual_of_not_reachable hnot, map_zero]
    rw [hinner, zero_smul]
  rw [hzero, smul_zero]

private lemma inner_phi_canonicalDual_of_mem_compSlice {G : SimpleGraph V} [DecidableRel G.Adj]
    {Φ : V → E} (hΦ : IsGraphFrame G Φ) {Λ : Finset V} {c : G.ConnectedComponent}
    {w z : V} (hw : w ∈ compSlice G Λ c) (hz : z ∈ compSlice G Λ c) :
    ⟪Φ w, canonicalDual ℂ Φ z⟫_ℂ =
      (if z = w then 1 else 0) - ((compVerts G c).card : ℂ)⁻¹ := by
  rw [mem_compSlice_iff] at hw hz
  have hreach : G.Reachable z w :=
    SimpleGraph.ConnectedComponent.eq.mp (hz.2.trans hw.2.symm)
  have hcomp : compVerts G c = componentFinset G z := by
    rw [← hz.2, compVerts_eq_componentFinset]
  rw [← inner_conj_symm, hΦ.inner_canonicalDual_eq z w]
  simp only [hreach, ↓reduceIte, ← hcomp, map_sub]
  congr 1
  · split_ifs <;> simp
  · simp

private lemma erasureOp_compSlice_cubic_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {Φ : V → E} (hΦ : IsGraphFrame G Φ) (Λ : Finset V) (c : G.ConnectedComponent) :
    let Ec := erasureOp Φ (canonicalDual ℂ Φ) (compSlice G Λ c)
    let α : ℂ := 1 - ((compSlice G Λ c).card : ℂ) / ((compVerts G c).card : ℂ)
    Ec * Ec * Ec - (1 + α) • (Ec * Ec) + α • Ec = 0 := by
  intro Ec α
  let S : E := ∑ z ∈ compSlice G Λ c, canonicalDual ℂ Φ z
  let nc : ℂ := ((compVerts G c).card : ℂ)
  have hEc_cd : ∀ z ∈ compSlice G Λ c,
      Ec (canonicalDual ℂ Φ z) = canonicalDual ℂ Φ z - nc⁻¹ • S := by
    intro z hz
    rw [erasureOp_apply]
    calc ∑ w ∈ compSlice G Λ c, ⟪Φ w, canonicalDual ℂ Φ z⟫_ℂ • canonicalDual ℂ Φ w
        = ∑ w ∈ compSlice G Λ c,
            ((if z = w then (1 : ℂ) else 0) - nc⁻¹) • canonicalDual ℂ Φ w := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [inner_phi_canonicalDual_of_mem_compSlice hΦ hw hz]
      _ = (∑ w ∈ compSlice G Λ c,
            (if z = w then (1 : ℂ) else 0) • canonicalDual ℂ Φ w) -
          nc⁻¹ • S := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
          rfl
      _ = canonicalDual ℂ Φ z - nc⁻¹ • S := by
          congr 1
          rw [Finset.sum_eq_single z]
          · simp
          · intro w _ hwz
            simp [hwz.symm]
          · intro hnot
            exact absurd hz hnot
  have hEc_S : Ec S = α • S := by
    dsimp only [S]
    rw [map_sum]
    calc ∑ z ∈ compSlice G Λ c, Ec (canonicalDual ℂ Φ z)
        = ∑ z ∈ compSlice G Λ c, (canonicalDual ℂ Φ z - nc⁻¹ • S) :=
          Finset.sum_congr rfl fun z hz ↦ hEc_cd z hz
      _ = S - ((compSlice G Λ c).card : ℂ) • (nc⁻¹ • S) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
      _ = α • S := by
          rw [smul_smul, ← div_eq_mul_inv]
          nth_rw 1 [← one_smul ℂ S]
          rw [← sub_smul]
  have hEc_sq : ∀ x : E,
      Ec (Ec x) = Ec x - ((∑ z ∈ compSlice G Λ c, ⟪Φ z, x⟫_ℂ) * nc⁻¹) • S := by
    intro x
    calc Ec (Ec x)
        = Ec (∑ z ∈ compSlice G Λ c, ⟪Φ z, x⟫_ℂ • canonicalDual ℂ Φ z) := by
          congr 1
          exact erasureOp_apply Φ (canonicalDual ℂ Φ) (compSlice G Λ c) x
      _ = ∑ z ∈ compSlice G Λ c, ⟪Φ z, x⟫_ℂ • Ec (canonicalDual ℂ Φ z) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun z _ ↦ map_smul Ec _ _
      _ = ∑ z ∈ compSlice G Λ c, ⟪Φ z, x⟫_ℂ • (canonicalDual ℂ Φ z - nc⁻¹ • S) :=
          Finset.sum_congr rfl fun z hz ↦ by rw [hEc_cd z hz]
      _ = (∑ z ∈ compSlice G Λ c, ⟪Φ z, x⟫_ℂ • canonicalDual ℂ Φ z) -
            (∑ z ∈ compSlice G Λ c, ⟪Φ z, x⟫_ℂ * nc⁻¹) • S := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
      _ = Ec x - ((∑ z ∈ compSlice G Λ c, ⟪Φ z, x⟫_ℂ) * nc⁻¹) • S := by
          rw [erasureOp_apply, Finset.sum_mul]
  ext x
  simp only [add_apply, sub_apply, smul_apply, mul_apply_eq_comp, zero_apply]
  have hcube : Ec (Ec (Ec x)) = (1 + α) • Ec (Ec x) - α • Ec x := by
    let κ : ℂ := (∑ z ∈ compSlice G Λ c, ⟪Φ z, x⟫_ℂ) * nc⁻¹
    have hsq : Ec (Ec x) = Ec x - κ • S := hEc_sq x
    have hκS : κ • S = Ec x - Ec (Ec x) := by
      rw [hsq]
      abel
    calc Ec (Ec (Ec x))
        = Ec (Ec x - κ • S) := by rw [hsq]
      _ = Ec (Ec x) - κ • Ec S := by rw [map_sub, map_smul]
      _ = Ec (Ec x) - α • (κ • S) := by rw [hEc_S, smul_comm]
      _ = Ec (Ec x) - α • (Ec x - Ec (Ec x)) := by rw [hκS]
      _ = (1 + α) • Ec (Ec x) - α • Ec x := by module
  rw [hcube]
  abel

/-- For any finite simple graph `G` and any erasure subset `Λ : Finset V`, the spectral radius of
the canonical-dual erasure operator `erasureOp Φ (canonicalDual ℂ Φ) Λ` is at most `1`. -/
theorem IsGraphFrame.clmSpectralRadius_erasureOp_canonicalDual_le_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {Φ : V → E} (hΦ : IsGraphFrame G Φ)
    (Λ : Finset V) :
    clmSpectralRadius (erasureOp Φ (canonicalDual ℂ Φ) Λ) ≤ 1 := by
  let T := erasureOp Φ (canonicalDual ℂ Φ) Λ
  refine clmSpectralRadius_le_of_forall_mem_spectrum zero_le_one fun μ hμ ↦ ?_
  by_contra hgt
  push Not at hgt
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at hgt
    norm_num at hgt
  have hμ1 : μ - 1 ≠ 0 := by
    intro hsub
    rw [sub_eq_zero.mp hsub, norm_one] at hgt
    exact lt_irrefl _ hgt
  let Ec : G.ConnectedComponent → (E →L[ℂ] E) :=
    fun c ↦ erasureOp Φ (canonicalDual ℂ Φ) (compSlice G Λ c)
  let α : G.ConnectedComponent → ℂ :=
    fun c ↦ 1 - ((compSlice G Λ c).card : ℂ) / ((compVerts G c).card : ℂ)
  have hμα : ∀ c : G.ConnectedComponent, μ - α c ≠ 0 := by
    intro c hsub
    have hle := norm_compSlice_eigenvalue_le_one G Λ c
    have hα : α c = μ := (sub_eq_zero.mp hsub).symm
    change ‖α c‖ ≤ 1 at hle
    rw [hα] at hle
    exact (hgt.trans_le hle).false
  let p : G.ConnectedComponent → ℂ := fun c ↦ μ * (μ - 1) * (μ - α c)
  have hp : ∀ c : G.ConnectedComponent, p c ≠ 0 :=
    fun c ↦ mul_ne_zero (mul_ne_zero hμ0 hμ1) (hμα c)
  let Hc : G.ConnectedComponent → (E →L[ℂ] E) :=
    fun c ↦ (p c)⁻¹ • (Ec c + (μ - 1 - α c) • (1 : E →L[ℂ] E))
  let Bc : G.ConnectedComponent → (E →L[ℂ] E) := fun c ↦ Ec c * Hc c
  have hcomm_c : ∀ c, Hc c * Ec c = Bc c := fun c ↦ by
    dsimp only [Hc, Bc]
    rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one]
  have horth_EB : ∀ c₁ c₂, c₁ ≠ c₂ → Ec c₁ * Bc c₂ = 0 := fun c₁ c₂ hne ↦ by
    dsimp only [Bc]
    rw [← mul_assoc, erasureOp_compSlice_mul_of_ne hΦ Λ hne, zero_mul]
  have horth_BE : ∀ c₁ c₂, c₁ ≠ c₂ → Bc c₁ * Ec c₂ = 0 := fun c₁ c₂ hne ↦ by
    rw [← hcomm_c c₁, mul_assoc, erasureOp_compSlice_mul_of_ne hΦ Λ hne, mul_zero]
  have hdiag : ∀ c, μ • Bc c - μ⁻¹ • Ec c - Ec c * Bc c = 0 := by
    intro c
    have hcub : Ec c * Ec c * Ec c = (1 + α c) • (Ec c * Ec c) - α c • Ec c := by
      have h0 := erasureOp_compSlice_cubic_eq_zero hΦ Λ c
      dsimp only [Ec, α] at h0 ⊢
      have h1 : Ec c * Ec c * Ec c =
          (Ec c * Ec c * Ec c - (1 + α c) • (Ec c * Ec c) + α c • Ec c) +
            (1 + α c) • (Ec c * Ec c) - α c • Ec c := by abel
      rw [h1, h0, zero_add]
    have hexpand_EB : Ec c * Bc c =
        (p c)⁻¹ • (Ec c * Ec c * Ec c + (μ - 1 - α c) • (Ec c * Ec c)) := by
      dsimp only [Bc, Hc]
      rw [← mul_assoc, mul_smul_comm, mul_add, mul_smul_comm, mul_one]
    have hexpand_B : Bc c = (p c)⁻¹ • (Ec c * Ec c + (μ - 1 - α c) • Ec c) := by
      dsimp only [Bc, Hc]
      rw [mul_smul_comm, mul_add, mul_smul_comm, mul_one]
    have hcoeff1 : μ * (p c)⁻¹ - (p c)⁻¹ * (1 + α c + (μ - 1 - α c)) = 0 := by ring
    have hcoeff2 : μ * (p c)⁻¹ * (μ - 1 - α c) - μ⁻¹ + (p c)⁻¹ * α c = 0 := by
      have hp_ne := hp c
      dsimp only [p] at hp_ne ⊢
      field_simp [hμ0, hμ1, hμα c]
      ring
    rw [hexpand_EB, hexpand_B, hcub]
    calc μ • ((p c)⁻¹ • (Ec c * Ec c + (μ - 1 - α c) • Ec c)) - μ⁻¹ • Ec c -
          (p c)⁻¹ • (((1 + α c) • (Ec c * Ec c) - α c • Ec c) +
            (μ - 1 - α c) • (Ec c * Ec c))
        = (μ * (p c)⁻¹ - (p c)⁻¹ * (1 + α c + (μ - 1 - α c))) • (Ec c * Ec c) +
            (μ * (p c)⁻¹ * (μ - 1 - α c) - μ⁻¹ + (p c)⁻¹ * α c) • Ec c := by
          module
      _ = 0 := by rw [hcoeff1, hcoeff2, zero_smul, zero_smul, add_zero]
  have hdiag' : ∀ c, μ • Bc c - μ⁻¹ • Ec c - Bc c * Ec c = 0 := by
    intro c
    have hcomm_EcBc : Bc c * Ec c = Ec c * Bc c := by
      calc Bc c * Ec c = (Ec c * Hc c) * Ec c := rfl
        _ = Ec c * (Hc c * Ec c) := mul_assoc _ _ _
        _ = Ec c * Bc c := by rw [hcomm_c c]
    rw [hcomm_EcBc]
    exact hdiag c
  let invOp : E →L[ℂ] E := μ⁻¹ • (1 : E →L[ℂ] E) + ∑ c : G.ConnectedComponent, Bc c
  have hT_eq : T = ∑ c : G.ConnectedComponent, Ec c :=
    erasureOp_eq_sum_compSlice G Φ (canonicalDual ℂ Φ) Λ
  have hdouble_EB : (∑ c₁, Ec c₁) * (∑ c₂, Bc c₂) = ∑ c, Ec c * Bc c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single c₁]
    · intro c₂ _ hc₂
      exact horth_EB c₁ c₂ hc₂.symm
    · intro hnot
      exact absurd (Finset.mem_univ c₁) hnot
  have hdouble_BE : (∑ c₁, Bc c₁) * (∑ c₂, Ec c₂) = ∑ c, Bc c * Ec c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single c₁]
    · intro c₂ _ hc₂
      exact horth_BE c₁ c₂ hc₂.symm
    · intro hnot
      exact absurd (Finset.mem_univ c₁) hnot
  have hright : (algebraMap ℂ (E →L[ℂ] E) μ - T) * invOp = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, hT_eq]
    dsimp only [invOp]
    rw [sub_mul, mul_add, mul_add, smul_mul_smul_comm, mul_inv_cancel₀ hμ0, one_mul, one_smul,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hdouble_EB, Finset.smul_sum,
      Finset.smul_sum]
    calc (1 : E →L[ℂ] E) + ∑ x, μ • Bc x - (∑ x, μ⁻¹ • Ec x + ∑ c, Ec c * Bc c)
        = 1 + (∑ c, μ • Bc c - ∑ c, μ⁻¹ • Ec c - ∑ c, Ec c * Bc c) := by
          rw [add_sub_assoc, sub_add_eq_sub_sub]
      _ = 1 + ∑ c, (μ • Bc c - μ⁻¹ • Ec c - Ec c * Bc c) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = 1 := by simp [hdiag]
  have hleft : invOp * (algebraMap ℂ (E →L[ℂ] E) μ - T) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, hT_eq]
    dsimp only [invOp]
    rw [add_mul, mul_sub, mul_sub, smul_mul_smul_comm, inv_mul_cancel₀ hμ0, one_mul, one_smul,
      mul_smul_comm, mul_one, smul_mul_assoc, one_mul, hdouble_BE, Finset.smul_sum,
      Finset.smul_sum]
    calc (1 : E →L[ℂ] E) - ∑ x, μ⁻¹ • Ec x + (∑ x, μ • Bc x - ∑ c, Bc c * Ec c)
        = 1 + (∑ c, μ • Bc c - ∑ c, μ⁻¹ • Ec c - ∑ c, Bc c * Ec c) := by
          rw [sub_add_eq_add_sub, add_sub_assoc, sub_right_comm]
      _ = 1 + ∑ c, (μ • Bc c - μ⁻¹ • Ec c - Bc c * Ec c) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = 1 := by simp [hdiag']
  exact hμ ⟨⟨algebraMap ℂ (E →L[ℂ] E) μ - T, invOp, hright, hleft⟩, rfl⟩

end CanonicalUpperBound

/-! ### Lower Bound and Exact Spectral Radius for Non-Null Graphs (Theorem 3.4) -/

section NonNullBounds

variable {V E : Type*} [Fintype V] [DecidableEq V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [DecidableEq V] in
private lemma exists_superset_pair_card_eq {u v : V} (hne : u ≠ v) {r : ℕ}
    (hr2 : 2 ≤ r) (hrn : r ≤ Fintype.card V) :
    ∃ Λ : Finset V, u ∈ Λ ∧ v ∈ Λ ∧ Λ.card = r := by
  classical
  let pair : Finset V := {u, v}
  have hpair_card : pair.card = 2 := Finset.card_pair hne
  have hsdiff_card : r - 2 ≤ (Finset.univ \ pair).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hpair_card]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hsdiff_card
  have hdisj : Disjoint pair S :=
    Finset.disjoint_left.mpr fun x hx hxs ↦ (Finset.mem_sdiff.mp (hS_sub hxs)).2 hx
  refine ⟨pair ∪ S, ?_, ?_, ?_⟩
  · simp [pair]
  · simp [pair]
  · rw [Finset.card_union_of_disjoint hdisj, hpair_card, hS_card]
    omega

private lemma inner_phi_canonicalDual_sub_of_reachable {G : SimpleGraph V} [DecidableRel G.Adj]
    {Φ : V → E} (hΦ : IsGraphFrame G Φ) {u v : V} (hreach : G.Reachable u v) (w : V) :
    ⟪Φ w, canonicalDual ℂ Φ u - canonicalDual ℂ Φ v⟫_ℂ =
      (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
  rw [inner_sub_right, ← inner_conj_symm (Φ w) (canonicalDual ℂ Φ u),
    ← inner_conj_symm (Φ w) (canonicalDual ℂ Φ v),
    hΦ.inner_canonicalDual_eq u w, hΦ.inner_canonicalDual_eq v w]
  by_cases huw : G.Reachable u w
  · have hvw : G.Reachable v w := hreach.symm.trans huw
    have hcomp : componentFinset G u = componentFinset G v :=
      componentFinset_eq_of_reachable hreach
    simp only [huw, hvw, ↓reduceIte, hcomp, map_sub]
    have h1 : (starRingEnd ℂ) (if u = w then (1 : ℂ) else 0) = if w = u then 1 else 0 := by
      by_cases h : u = w
      · subst h; simp
      · have h' : w ≠ u := Ne.symm h
        simp [h, h']
    have h2 : (starRingEnd ℂ) (if v = w then (1 : ℂ) else 0) = if w = v then 1 else 0 := by
      by_cases h : v = w
      · subst h; simp
      · have h' : w ≠ v := Ne.symm h
        simp [h, h']
    rw [h1, h2]
    ring
  · have hvw : ¬ G.Reachable v w := fun hvw ↦ huw (hreach.trans hvw)
    have hwu : w ≠ u := fun h ↦ huw (h ▸ SimpleGraph.Reachable.refl w)
    have hwv : w ≠ v := fun h ↦ hvw (h ▸ SimpleGraph.Reachable.refl w)
    simp [huw, hvw, hwu, hwv]

/-- For any non-null graph `G ≠ ⊥`, any `G(n, n - m)`-frame `Φ`, any dual frame `Ψ` of `Φ`, and
any `2 ≤ r ≤ Fintype.card V`, the `r`-erasure spectral radius satisfies
`1 ≤ erasureSpectralRadius Φ Ψ r`. -/
theorem IsGraphFrame.one_le_erasureSpectralRadius_of_ne_bot {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) {Φ Ψ : V → E} (hΦ : IsGraphFrame G Φ)
    (hΨ : IsDualFrame Φ Ψ) {r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ Fintype.card V) :
    1 ≤ erasureSpectralRadius Φ Ψ r := by
  obtain ⟨u, v, hadj⟩ := exists_adj_of_ne_bot hG
  have hne : u ≠ v := hadj.ne
  have hreach : G.Reachable u v := hadj.reachable
  obtain ⟨Λ, huΛ, hvΛ, hΛ_card⟩ := exists_superset_pair_card_eq hne hr2 hrn
  obtain ⟨ν, hΨ_eq⟩ := hΦ.isDualFrame_iff_exists_component_add.mp hΨ
  have hsub_eq : Ψ u - Ψ v = canonicalDual ℂ Φ u - canonicalDual ℂ Φ v := by
    rw [hΨ_eq u, hΨ_eq v, SimpleGraph.ConnectedComponent.eq.mpr hreach]
    abel
  have hvec_ne : Ψ u - Ψ v ≠ 0 := by
    intro hzero
    have hinner := congrArg (fun x : E ↦ ⟪Φ u, x⟫_ℂ) (hzero.symm.trans hsub_eq)
    rw [inner_zero_right, inner_phi_canonicalDual_sub_of_reachable hΦ hreach u] at hinner
    simp [hne] at hinner
  have heig : erasureOp Φ Ψ Λ (Ψ u - Ψ v) = Ψ u - Ψ v := by
    rw [erasureOp_apply]
    calc ∑ w ∈ Λ, ⟪Φ w, Ψ u - Ψ v⟫_ℂ • Ψ w
        = ∑ w ∈ Λ, ((if w = u then (1 : ℂ) else 0) - (if w = v then 1 else 0)) • Ψ w := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [hsub_eq, inner_phi_canonicalDual_sub_of_reachable hΦ hreach w]
      _ = (∑ w ∈ Λ, if w = u then Ψ w else 0) - ∑ w ∈ Λ, if w = v then Ψ w else 0 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
      _ = Ψ u - Ψ v := by
          rw [Finset.sum_ite_eq' Λ u, Finset.sum_ite_eq' Λ v]
          simp only [huΛ, hvΛ, ↓reduceIte]
  have hmem : (1 : ℂ) ∈ spectrum ℂ (erasureOp Φ Ψ Λ) := by
    intro hunit
    have hker : (algebraMap ℂ (E →L[ℂ] E) 1 - erasureOp Φ Ψ Λ) (Ψ u - Ψ v) = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, heig]
    have hinj : Function.Injective (algebraMap ℂ (E →L[ℂ] E) 1 - erasureOp Φ Ψ Λ) :=
      (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
    exact hvec_ne (hinj (hker.trans (map_zero _).symm))
  calc (1 : ℝ)
      = ‖(1 : ℂ)‖ := norm_one.symm
    _ ≤ clmSpectralRadius (erasureOp Φ Ψ Λ) := le_clmSpectralRadius_of_mem_spectrum hmem
    _ ≤ erasureSpectralRadius Φ Ψ r := le_erasureSpectralRadius_of_card_eq Φ Ψ hΛ_card

/-- For any non-null graph `G ≠ ⊥`, any `G(n, n - m)`-frame `Φ`, and any `2 ≤ r ≤ Fintype.card V`,
the canonical-dual erasure spectral radius equals `1` (Theorem 3.3 part 1 and Theorem 3.4). -/
theorem IsGraphFrame.erasureSpectralRadius_canonicalDual_eq_one_of_ne_bot {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) {Φ : V → E} (hΦ : IsGraphFrame G Φ) {r : ℕ}
    (hr2 : 2 ≤ r) (hrn : r ≤ Fintype.card V) :
    erasureSpectralRadius Φ (canonicalDual ℂ Φ) r = 1 := by
  refine le_antisymm ?_
    (hΦ.one_le_erasureSpectralRadius_of_ne_bot hG
      (IsFrame.isDualFrame_canonicalDual hΦ.isFrame) hr2 hrn)
  exact erasureSpectralRadius_le_of_forall_card_eq Φ (canonicalDual ℂ Φ) zero_le_one
    fun Λ _ ↦ hΦ.clmSpectralRadius_erasureOp_canonicalDual_le_one Λ

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] in
/-- For any non-null graph `G ≠ ⊥`, any `L_G(n, n - k)`-frame `Φ`, and any
`2 ≤ r ≤ Fintype.card V`, the canonical-dual erasure spectral radius equals `1` (Theorem 3.4,
`main.tex:337-342`). -/
theorem IsLGFrame.erasureSpectralRadius_canonicalDual_eq_one_of_ne_bot {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {Φ : V → EuclideanSpace ℂ (Fin (Fintype.card V - Fintype.card G.ConnectedComponent))}
    (hΦ : IsLGFrame G Φ) {r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ Fintype.card V) :
    erasureSpectralRadius Φ (canonicalDual ℂ Φ) r = 1 :=
  hΦ.isGraphFrame.erasureSpectralRadius_canonicalDual_eq_one_of_ne_bot hG hr2 hrn

/-- For any non-null graph `G ≠ ⊥`, any `G(n, n - m)`-frame `Φ`, and any `2 ≤ r ≤ Fintype.card V`,
the minimax `r`-erasure spectral radius `minErasureSpectralRadius Φ r` equals `1`. -/
theorem IsGraphFrame.minErasureSpectralRadius_eq_one_of_ne_bot {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) {Φ : V → E} (hΦ : IsGraphFrame G Φ) {r : ℕ}
    (hr2 : 2 ≤ r) (hrn : r ≤ Fintype.card V) :
    minErasureSpectralRadius Φ r = 1 := by
  have hcd := IsFrame.isDualFrame_canonicalDual hΦ.isFrame
  refine le_antisymm ?_ ?_
  · calc minErasureSpectralRadius Φ r
        ≤ erasureSpectralRadius Φ (canonicalDual ℂ Φ) r := minErasureSpectralRadius_le r hcd
      _ = 1 := hΦ.erasureSpectralRadius_canonicalDual_eq_one_of_ne_bot hG hr2 hrn
  · exact le_minErasureSpectralRadius ⟨canonicalDual ℂ Φ, mem_dualFrameSet_iff.mpr hcd⟩
      fun Ψ hΨ ↦ hΦ.one_le_erasureSpectralRadius_of_ne_bot hG hΨ hr2 hrn

end NonNullBounds

/-! ### Optimality of the Canonical Dual and Non-Canonical SOD Construction -/

section DisconnectedSOD

variable {V E : Type*} [Fintype V] [DecidableEq V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma erasureSpectralRadius_one_canonicalDual_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {Φ Ψ : V → E} (hΦ : IsGraphFrame G Φ) (hΨ : IsDualFrame Φ Ψ) :
    erasureSpectralRadius Φ (canonicalDual ℂ Φ) 1 ≤ erasureSpectralRadius Φ Ψ 1 := by
  by_cases hV : Nonempty V
  · rw [erasureSpectralRadius_one_eq, erasureSpectralRadius_one_eq]
    obtain ⟨ν, hΨ_eq⟩ := hΦ.isDualFrame_iff_exists_component_add.mp hΨ
    refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
    let C := componentFinset G u
    let m : ℝ := C.card
    have hm_pos : 0 < m := Nat.cast_pos.mpr (componentFinset_card_pos G u)
    have hm_one : 1 ≤ m := by
      have h1 : (1 : ℝ) ≤ (C.card : ℝ) := Nat.one_le_cast.mpr (componentFinset_card_pos G u)
      exact h1
    have hdiag_norm : ‖⟪canonicalDual ℂ Φ u, Φ u⟫_ℂ‖ = 1 - m⁻¹ := by
      have hcast : (1 : ℂ) - ((componentFinset G u).card : ℂ)⁻¹ = ((1 - m⁻¹ : ℝ) : ℂ) := by
        push_cast [m, C]
        rfl
      have hnonneg : 0 ≤ 1 - m⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hm_one)
      rw [hΦ.inner_canonicalDual_self u, hcast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hnonneg]
    let ν₀ : E := ν (G.connectedComponentMk u)
    have hsum_C : ∑ w ∈ C, ⟪Ψ w, Φ w⟫_ℂ = (C.card : ℂ) * (1 - ((C.card : ℂ))⁻¹) := by
      have hterm : ∀ w ∈ C,
          ⟪Ψ w, Φ w⟫_ℂ = (1 - ((C.card : ℂ))⁻¹) + ⟪ν₀, Φ w⟫_ℂ := by
        intro w hw
        have hreach : G.Reachable u w := mem_componentFinset_iff.mp hw
        have hcomp_eq : componentFinset G w = C :=
          (componentFinset_eq_of_reachable hreach).symm
        rw [hΨ_eq w, ← SimpleGraph.ConnectedComponent.eq.mpr hreach, inner_add_left,
          hΦ.inner_canonicalDual_self w, hcomp_eq]
      calc ∑ w ∈ C, ⟪Ψ w, Φ w⟫_ℂ
          = ∑ w ∈ C, ((1 - ((C.card : ℂ))⁻¹) + ⟪ν₀, Φ w⟫_ℂ) := Finset.sum_congr rfl hterm
        _ = (∑ _w ∈ C, (1 - ((C.card : ℂ))⁻¹)) + ⟪ν₀, ∑ w ∈ C, Φ w⟫_ℂ := by
            rw [Finset.sum_add_distrib, inner_sum]
        _ = (C.card : ℂ) * (1 - ((C.card : ℂ))⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul, hΦ.sum_component_eq_zero u,
              inner_zero_right, add_zero]
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖⟪Ψ j, Φ j⟫_ℂ‖
    have hnorm_sum : m * (1 - m⁻¹) ≤ m * M := by
      have hcast : (C.card : ℂ) * (1 - ((C.card : ℂ))⁻¹) = ((m * (1 - m⁻¹) : ℝ) : ℂ) := by
        push_cast [m]
        rfl
      have hnonneg : 0 ≤ m * (1 - m⁻¹) :=
        mul_nonneg hm_pos.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ hm_one))
      calc m * (1 - m⁻¹)
          = ‖(C.card : ℂ) * (1 - ((C.card : ℂ))⁻¹)‖ := by
            rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
        _ = ‖∑ w ∈ C, ⟪Ψ w, Φ w⟫_ℂ‖ := by rw [hsum_C]
        _ ≤ ∑ w ∈ C, ‖⟪Ψ w, Φ w⟫_ℂ‖ := norm_sum_le C _
        _ ≤ ∑ _w ∈ C, M :=
            Finset.sum_le_sum fun w _ ↦ Finset.le_sup' (fun j ↦ ‖⟪Ψ j, Φ j⟫_ℂ‖) (Finset.mem_univ w)
        _ = m * M := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hdiag_norm]
    exact le_of_mul_le_mul_left hnorm_sum hm_pos
  · have hlt : Fintype.card V < 1 := by
      have hzero : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun v ↦ hV ⟨v⟩⟩
      omega
    rw [erasureSpectralRadius_of_card_lt _ _ hlt, erasureSpectralRadius_of_card_lt _ _ hlt]

private lemma isSODFrame_canonicalDual_of_ne_bot {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) {Φ : V → E} (hΦ : IsGraphFrame G Φ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < Fintype.card V) :
    IsSODFrame r Φ (canonicalDual ℂ Φ) := by
  induction r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [isSODFrame_one_iff_forall_le]
      exact ⟨hrn, IsFrame.isDualFrame_canonicalDual hΦ.isFrame,
        fun _ hΘ ↦ erasureSpectralRadius_one_canonicalDual_le hΦ hΘ⟩
    | succ k =>
      rw [isSODFrame_add_two_iff]
      refine ⟨hrn, ih (by omega) (by omega), ?_⟩
      rw [hΦ.erasureSpectralRadius_canonicalDual_eq_one_of_ne_bot hG (by omega) hrn.le,
        hΦ.minErasureSpectralRadius_eq_one_of_ne_bot hG (by omega) hrn.le]

private lemma card_bound_of_disconnected_ne_bot {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdisc : 1 < Fintype.card G.ConnectedComponent) (hG : G ≠ ⊥) :
    ∃ u u₀ : V, ¬ G.Reachable u u₀ ∧
      Fintype.card G.ConnectedComponent + ((componentFinset G u₀).card - 1) + 1 ≤
        Fintype.card V := by
  obtain ⟨u, v, hadj⟩ := exists_adj_of_ne_bot hG
  obtain ⟨c₁, c₂, hc₁₂⟩ := Fintype.exists_pair_of_one_lt_card hdisc
  classical
  have hex_c₀ : ∃ c₀ : G.ConnectedComponent, c₀ ≠ G.connectedComponentMk u := by
    by_cases h1 : c₁ = G.connectedComponentMk u
    · exact ⟨c₂, fun h2 ↦ hc₁₂ (h1.trans h2.symm)⟩
    · exact ⟨c₁, h1⟩
  obtain ⟨c₀, hc₀⟩ := hex_c₀
  obtain ⟨u₀, hu₀⟩ := c₀.exists_rep
  subst hu₀
  have hnot_reach : ¬ G.Reachable u u₀ :=
    fun hreach ↦ hc₀ (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm)
  let cu := G.connectedComponentMk u
  let cu₀ := G.connectedComponentMk u₀
  have hcu_ne : cu₀ ≠ cu := hc₀
  have hcard_cu : 2 ≤ (compVerts G cu).card := by
    have hlt : 1 < (compVerts G cu).card := by
      rw [Finset.one_lt_card_iff]
      refine ⟨u, v, ?_, ?_, hadj.ne⟩
      · rw [mem_compVerts_iff]
      · rw [mem_compVerts_iff]
        exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm
    omega
  have hcard_V : Fintype.card V = ∑ c : G.ConnectedComponent, (compVerts G c).card := by
    rw [← Finset.card_univ]
    simpa [compVerts] using
      (Finset.card_eq_sum_card_fiberwise
        (f := G.connectedComponentMk) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _))
  let g : G.ConnectedComponent → ℕ :=
    fun c ↦ 1 + (if c = cu₀ then (componentFinset G u₀).card - 1 else 0) +
      (if c = cu then 1 else 0)
  have hg_le : ∀ c : G.ConnectedComponent, g c ≤ (compVerts G c).card := by
    intro c
    by_cases hc₀' : c = cu₀
    · subst hc₀'
      have hne' : cu₀ ≠ cu := hcu_ne
      have hpos := componentFinset_card_pos G u₀
      have heq : (compVerts G cu₀).card = (componentFinset G u₀).card := by
        rw [compVerts_eq_componentFinset]
      simp only [g, ↓reduceIte, hne', heq]
      omega
    · by_cases hcu' : c = cu
      · subst hcu'
        simp only [g, hc₀', ↓reduceIte]
        omega
      · have hpos := compVerts_card_pos G c
        simp only [g, hc₀', hcu', ↓reduceIte]
        omega
  have hsum_g :
      ∑ c : G.ConnectedComponent, g c =
        Fintype.card G.ConnectedComponent + ((componentFinset G u₀).card - 1) + 1 := by
    simp only [g, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨u, u₀, hnot_reach, ?_⟩
  rw [hcard_V, ← hsum_g]
  exact Finset.sum_le_sum fun c _ ↦ hg_le c

private lemma exists_nonzero_orth_component {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdisc : 1 < Fintype.card G.ConnectedComponent) (hG : G ≠ ⊥)
    {Φ : V → E} (hΦ : IsGraphFrame G Φ) :
    ∃ (u₀ : V) (ν : E), ν ≠ 0 ∧ ∀ w ∈ componentFinset G u₀, ⟪ν, Φ w⟫_ℂ = 0 := by
  classical
  have : FiniteDimensional ℂ E := finiteDimensional_of_isFrame hΦ.isFrame
  obtain ⟨_, u₀, _, hcard⟩ := card_bound_of_disconnected_ne_bot hdisc hG
  let C₀ := componentFinset G u₀
  let S₀ : Submodule ℂ E := Submodule.span ℂ (Φ '' (C₀ : Set V))
  let S₀' : Submodule ℂ E := Submodule.span ℂ (((C₀.erase u₀).image Φ : Finset E) : Set E)
  have hle_span : S₀ ≤ S₀' := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have hwC : w ∈ C₀ := hw
    by_cases hwu : w = u₀
    · subst hwu
      have hsum0 : Φ w + ∑ z ∈ C₀.erase w, Φ z = 0 := by
        rw [Finset.add_sum_erase C₀ Φ hwC]
        exact hΦ.sum_component_eq_zero w
      have hneg : Φ w = -∑ z ∈ C₀.erase w, Φ z := eq_neg_of_add_eq_zero_left hsum0
      rw [hneg]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun z hz ↦ ?_)
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Φ hz))
    · exact Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem Φ (Finset.mem_erase.mpr ⟨hwu, hwC⟩)))
  have hfinrank_lt : Module.finrank ℂ S₀ < Module.finrank ℂ E := by
    have h1 : Module.finrank ℂ S₀ ≤ Module.finrank ℂ S₀' := Submodule.finrank_mono hle_span
    have h2 : Module.finrank ℂ S₀' ≤ ((C₀.erase u₀).image Φ).card := by
      have hcard_le := finrank_span_le_card (R := ℂ) (((C₀.erase u₀).image Φ : Finset E) : Set E)
      rwa [Finset.toFinset_coe] at hcard_le
    have h3 : ((C₀.erase u₀).image Φ).card ≤ (C₀.erase u₀).card := Finset.card_image_le
    have h4 : (C₀.erase u₀).card = C₀.card - 1 :=
      Finset.card_erase_of_mem (self_mem_componentFinset G u₀)
    rw [hΦ.finrank_eq]
    dsimp only [C₀] at h1 h2 h3 h4
    omega
  have hne_top : S₀ ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hfinrank_lt
    exact lt_irrefl _ hfinrank_lt
  have horth_ne_bot : S₀ᗮ ≠ ⊥ := by
    intro hbot
    apply hne_top
    have hcompl : S₀ ⊔ S₀ᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
    rwa [hbot, sup_bot_eq] at hcompl
  obtain ⟨ν, hν_mem, hν_ne⟩ := (Submodule.ne_bot_iff S₀ᗮ).mp horth_ne_bot
  refine ⟨u₀, ν, hν_ne, fun w hw ↦ ?_⟩
  have hmem_S₀ : Φ w ∈ S₀ := Submodule.subset_span ⟨w, hw, rfl⟩
  exact (Submodule.mem_orthogonal' S₀ ν).mp hν_mem (Φ w) hmem_S₀

private def perturbedDual (G : SimpleGraph V) (Φ : V → E) (u₀ : V) (ν : E) : V → E := by
  classical
  exact fun w ↦ canonicalDual ℂ Φ w + if G.Reachable u₀ w then ν else 0

private lemma perturbedDual_apply (G : SimpleGraph V) (Φ : V → E) (u₀ : V) (ν : E) (w : V) :
    perturbedDual G Φ u₀ ν w =
      canonicalDual ℂ Φ w + by classical exact if G.Reachable u₀ w then ν else 0 := rfl

private lemma isDualFrame_perturbedDual {G : SimpleGraph V} [DecidableRel G.Adj] {Φ : V → E}
    (hΦ : IsGraphFrame G Φ) (u₀ : V) (ν : E) :
    IsDualFrame Φ (perturbedDual G Φ u₀ ν) := by
  classical
  rw [hΦ.isDualFrame_iff_exists_component_add]
  refine ⟨fun c ↦ if c = G.connectedComponentMk u₀ then ν else 0, fun w ↦ ?_⟩
  rw [perturbedDual_apply]
  congr 1
  have hiff : G.Reachable u₀ w ↔ G.connectedComponentMk w = G.connectedComponentMk u₀ := by
    rw [SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  by_cases h : G.Reachable u₀ w
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

private lemma perturbedDual_ne_canonicalDual (G : SimpleGraph V) (Φ : V → E) (u₀ : V) {ν : E}
    (hν : ν ≠ 0) :
    perturbedDual G Φ u₀ ν ≠ canonicalDual ℂ Φ := by
  intro heq
  have hu₀ := congrFun heq u₀
  rw [perturbedDual_apply] at hu₀
  simp [hν] at hu₀

private lemma erasureSpectralRadius_one_perturbedDual {G : SimpleGraph V}
    {Φ : V → E} (u₀ : V) {ν : E}
    (hν_orth : ∀ w ∈ componentFinset G u₀, ⟪ν, Φ w⟫_ℂ = 0) :
    erasureSpectralRadius Φ (perturbedDual G Φ u₀ ν) 1 =
      erasureSpectralRadius Φ (canonicalDual ℂ Φ) 1 := by
  have : Nonempty V := ⟨u₀⟩
  rw [erasureSpectralRadius_one_eq, erasureSpectralRadius_one_eq]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun w ↦ ?_)
  classical
  rw [perturbedDual_apply]
  by_cases hreach : G.Reachable u₀ w
  · simp only [hreach, ↓reduceIte, inner_add_left]
    rw [hν_orth w (mem_componentFinset_iff.mpr hreach), add_zero]
  · simp [hreach]

private lemma clmSpectralRadius_erasureOp_perturbedDual_le_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {Φ : V → E} (hΦ : IsGraphFrame G Φ) (u₀ : V) {ν : E}
    (hν_orth : ∀ w ∈ componentFinset G u₀, ⟪ν, Φ w⟫_ℂ = 0) (Λ : Finset V) :
    clmSpectralRadius (erasureOp Φ (perturbedDual G Φ u₀ ν) Λ) ≤ 1 := by
  classical
  let Ψ' := perturbedDual G Φ u₀ ν
  let T₀ := erasureOp Φ (canonicalDual ℂ Φ) Λ
  let T' := erasureOp Φ Ψ' Λ
  let A : E →L[ℂ] E := T' - T₀
  let Λ₀ : Finset V := Λ ∩ componentFinset G u₀
  let m₀ : ℕ := (componentFinset G u₀).card
  let β : ℂ := 1 - (Λ₀.card : ℂ) / (m₀ : ℂ)
  have hA_apply : ∀ x : E, A x = (∑ w ∈ Λ₀, ⟪Φ w, x⟫_ℂ) • ν := by
    intro x
    change erasureOp Φ Ψ' Λ x - erasureOp Φ (canonicalDual ℂ Φ) Λ x = _
    rw [erasureOp_apply, erasureOp_apply, ← Finset.sum_sub_distrib]
    have hterm : ∀ w ∈ Λ,
        ⟪Φ w, x⟫_ℂ • Ψ' w - ⟪Φ w, x⟫_ℂ • canonicalDual ℂ Φ w =
          if w ∈ componentFinset G u₀ then ⟪Φ w, x⟫_ℂ • ν else 0 := by
      intro w _
      dsimp only [Ψ']
      rw [perturbedDual_apply, smul_add, add_sub_cancel_left]
      by_cases hreach : G.Reachable u₀ w
      · have hmem : w ∈ componentFinset G u₀ := mem_componentFinset_iff.mpr hreach
        simp [hreach, hmem]
      · have hmem : w ∉ componentFinset G u₀ := by simp [hreach]
        simp [hreach, hmem]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : Λ.filter (fun w ↦ w ∈ componentFinset G u₀) = Λ₀ := by
      ext w
      simp [Λ₀]
    rw [hfilt, Finset.sum_smul]
  have hA_sq : A * A = 0 := by
    ext x
    simp only [mul_apply_eq_comp, zero_apply]
    rw [hA_apply x, map_smul, hA_apply ν]
    have hsum0 : ∑ w ∈ Λ₀, ⟪Φ w, ν⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hw_comp : w ∈ componentFinset G u₀ := (Finset.mem_inter.mp hw).2
      exact inner_eq_zero_symm.mp (hν_orth w hw_comp)
    rw [hsum0, zero_smul, smul_zero]
  have hA_T₀ : A * T₀ = β • A := by
    have hA_cd : ∀ z ∈ Λ, A (canonicalDual ℂ Φ z) = (if z ∈ Λ₀ then β else 0) • ν := by
      intro z hz
      rw [hA_apply]
      congr 1
      by_cases hz₀ : z ∈ Λ₀
      · simp only [hz₀, ↓reduceIte]
        have hz_reach : G.Reachable u₀ z := mem_componentFinset_iff.mp (Finset.mem_inter.mp hz₀).2
        have hcomp_z : componentFinset G z = componentFinset G u₀ :=
          (componentFinset_eq_of_reachable hz_reach).symm
        calc ∑ w ∈ Λ₀, ⟪Φ w, canonicalDual ℂ Φ z⟫_ℂ
            = ∑ w ∈ Λ₀, ((if z = w then (1 : ℂ) else 0) - (m₀ : ℂ)⁻¹) := by
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              have hw_reach : G.Reachable u₀ w :=
                mem_componentFinset_iff.mp (Finset.mem_inter.mp hw).2
              have hzw : G.Reachable z w := hz_reach.symm.trans hw_reach
              rw [← inner_conj_symm, hΦ.inner_canonicalDual_eq z w]
              simp only [hzw, ↓reduceIte, hcomp_z, map_sub]
              congr 1
              · split_ifs <;> simp
              · simp [m₀]
          _ = (∑ w ∈ Λ₀, if w = z then (1 : ℂ) else 0) -
                ∑ _w ∈ Λ₀, (m₀ : ℂ)⁻¹ := by
              rw [Finset.sum_sub_distrib]
              congr 1
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              by_cases h : z = w
              · subst h; simp
              · have h' : w ≠ z := Ne.symm h
                simp [h, h']
          _ = β := by
              rw [Finset.sum_ite_eq' Λ₀ z, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
              simp only [hz₀, ↓reduceIte]
              rfl
      · simp only [hz₀, ↓reduceIte]
        have hnot_reach : ¬ G.Reachable u₀ z := by
          intro hreach
          exact hz₀ (Finset.mem_inter.mpr ⟨hz, mem_componentFinset_iff.mpr hreach⟩)
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hw_reach : G.Reachable u₀ w :=
          mem_componentFinset_iff.mp (Finset.mem_inter.mp hw).2
        have hzw : ¬ G.Reachable z w := fun hzw ↦ hnot_reach (hw_reach.trans hzw.symm)
        rw [← inner_conj_symm, hΦ.inner_canonicalDual_of_not_reachable hzw, map_zero]
    ext x
    simp only [mul_apply_eq_comp, smul_apply]
    calc A (T₀ x)
        = ∑ z ∈ Λ, ⟪Φ z, x⟫_ℂ • A (canonicalDual ℂ Φ z) := by
          dsimp only [T₀]
          rw [erasureOp_apply, map_sum]
          refine Finset.sum_congr rfl fun z _ ↦ map_smul A _ _
      _ = ∑ z ∈ Λ, ⟪Φ z, x⟫_ℂ • ((if z ∈ Λ₀ then β else 0) • ν) :=
          Finset.sum_congr rfl fun z hz ↦ by rw [hA_cd z hz]
      _ = (∑ z ∈ Λ, if z ∈ Λ₀ then ⟪Φ z, x⟫_ℂ * β else 0) • ν := by
          simp_rw [smul_smul, ← Finset.sum_smul]
          congr 1
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          split_ifs <;> ring
      _ = β • A x := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            show Λ ∩ Λ₀ = Λ₀ from Finset.inter_eq_right.mpr Finset.inter_subset_left,
            ← Finset.sum_mul, mul_comm, ← smul_smul, ← hA_apply x]
  have hβ_norm : ‖β‖ ≤ 1 := by
    have hm_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr (componentFinset_card_pos G u₀)
    have hle : (Λ₀.card : ℝ) ≤ m₀ :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    have hdiv_nonneg : 0 ≤ (Λ₀.card : ℝ) / m₀ := div_nonneg (Nat.cast_nonneg _) hm_pos.le
    have hdiv_le : (Λ₀.card : ℝ) / m₀ ≤ 1 := (div_le_one hm_pos).mpr hle
    have hcast : β = (((1 : ℝ) - (Λ₀.card : ℝ) / m₀ : ℝ) : ℂ) := by
      push_cast [β]
      rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  refine clmSpectralRadius_le_of_forall_mem_spectrum zero_le_one fun μ hμ ↦ ?_
  by_contra hgt
  push Not at hgt
  have hμ_not_T₀ : μ ∉ spectrum ℂ T₀ := by
    intro hmem₀
    have hle₀ := (le_clmSpectralRadius_of_mem_spectrum hmem₀).trans
      (hΦ.clmSpectralRadius_erasureOp_canonicalDual_le_one Λ)
    exact (hgt.trans_le hle₀).false
  have hunit₀ : IsUnit (algebraMap ℂ (E →L[ℂ] E) μ - T₀) := by
    by_contra hnu
    exact hμ_not_T₀ hnu
  have hμβ : μ - β ≠ 0 := by
    intro hsub
    rw [← sub_eq_zero.mp hsub] at hβ_norm
    exact (hgt.trans_le hβ_norm).false
  let M₀ : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) μ - T₀
  let R : E →L[ℂ] E := ↑hunit₀.unit⁻¹
  have hMR : M₀ * R = 1 := hunit₀.mul_val_inv
  have hRM : R * M₀ = 1 := hunit₀.val_inv_mul
  have hAM : A * M₀ = (μ - β) • A := by
    dsimp only [M₀]
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one, hA_T₀, sub_smul]
    dsimp only [β]
    module
  have hARA : A * R * A = 0 := by
    have hsmul : (μ - β) • (A * R * A) = 0 := by
      calc (μ - β) • (A * R * A)
          = ((μ - β) • A) * R * A := by rw [smul_mul_assoc, smul_mul_assoc]
        _ = (A * M₀) * R * A := by rw [hAM]
        _ = A * (M₀ * R) * A := by rw [mul_assoc A M₀ R]
        _ = A * A := by rw [hMR, mul_one]
        _ = 0 := hA_sq
    exact (smul_eq_zero.mp hsmul).resolve_left hμβ
  have hM'_eq : algebraMap ℂ (E →L[ℂ] E) μ - T' = M₀ - A := by
    dsimp only [M₀, A]
    abel
  let invOp : E →L[ℂ] E := R + R * A * R
  have hright : (M₀ - A) * invOp = 1 := by
    dsimp only [invOp]
    have h1 : M₀ * (R * A * R) = A * R := by
      calc M₀ * (R * A * R)
          = (M₀ * R) * A * R := by simp only [mul_assoc]
        _ = A * R := by rw [hMR, one_mul]
    have h2 : A * (R * A * R) = 0 := by
      calc A * (R * A * R)
          = (A * R * A) * R := by simp only [mul_assoc]
        _ = 0 := by rw [hARA, zero_mul]
    rw [sub_mul, mul_add, mul_add, hMR, h1, h2, add_zero, add_sub_cancel_right]
  have hleft : invOp * (M₀ - A) = 1 := by
    dsimp only [invOp]
    have h1 : (R * A * R) * M₀ = R * A := by
      calc (R * A * R) * M₀
          = R * A * (R * M₀) := by simp only [mul_assoc]
        _ = R * A := by rw [hRM, mul_one]
    have h2 : (R * A * R) * A = 0 := by
      calc (R * A * R) * A
          = R * (A * R * A) := by simp only [mul_assoc]
        _ = 0 := by rw [hARA, mul_zero]
    rw [add_mul, mul_sub R M₀ A, mul_sub (R * A * R) M₀ A, hRM, h1, h2, sub_zero, sub_add_cancel]
  have hnot_unit : ¬ IsUnit (M₀ - A) := by
    rw [← hM'_eq]
    exact hμ
  exact hnot_unit ⟨⟨M₀ - A, invOp, hright, hleft⟩, rfl⟩

private lemma isSODFrame_perturbedDual {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {Φ : V → E} (hΦ : IsGraphFrame G Φ) (u₀ : V) {ν : E}
    (hν_orth : ∀ w ∈ componentFinset G u₀, ⟪ν, Φ w⟫_ℂ = 0)
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r < Fintype.card V) :
    IsSODFrame r Φ (perturbedDual G Φ u₀ ν) := by
  have hdual := isDualFrame_perturbedDual hΦ u₀ ν
  induction r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hcd_sod := isSODFrame_canonicalDual_of_ne_bot hG hΦ (le_refl 1) hrn
      rw [isSODFrame_one_iff]
      refine ⟨hrn, hdual, ?_⟩
      rw [erasureSpectralRadius_one_perturbedDual u₀ hν_orth,
        hcd_sod.erasureSpectralRadius_eq]
    | succ k =>
      rw [isSODFrame_add_two_iff]
      refine ⟨hrn, ih (by omega) (by omega), ?_⟩
      have hle : erasureSpectralRadius Φ (perturbedDual G Φ u₀ ν) (k + 2) ≤ 1 :=
        erasureSpectralRadius_le_of_forall_card_eq Φ _ zero_le_one
          fun Λ _ ↦ clmSpectralRadius_erasureOp_perturbedDual_le_one hΦ u₀ hν_orth Λ
      have hge : 1 ≤ erasureSpectralRadius Φ (perturbedDual G Φ u₀ ν) (k + 2) :=
        hΦ.one_le_erasureSpectralRadius_of_ne_bot hG hdual (by omega) hrn.le
      rw [le_antisymm hle hge, hΦ.minErasureSpectralRadius_eq_one_of_ne_bot hG (by omega) hrn.le]

/-- For any disconnected non-null graph `G` (`1 < Fintype.card G.ConnectedComponent` and `G ≠ ⊥`),
any `G(n, n - k)`-frame `Φ`, and any `1 ≤ r < Fintype.card V`, the canonical dual frame is a
non-unique spectrally optimal dual frame of `Φ` for `r`-erasures (Theorem 3.6, `main.tex:367-419`,
generalized to `G(n, n - k)`-frames). -/
theorem IsGraphFrame.isSODFrame_canonicalDual_and_exists_ne {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdisc : 1 < Fintype.card G.ConnectedComponent) (hG : G ≠ ⊥)
    {Φ : V → E} (hΦ : IsGraphFrame G Φ) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r < Fintype.card V) :
    IsSODFrame r Φ (canonicalDual ℂ Φ) ∧
      ∃ Ψ : V → E, IsSODFrame r Φ Ψ ∧ Ψ ≠ canonicalDual ℂ Φ := by
  obtain ⟨u₀, ν, hν_ne, hν_orth⟩ := exists_nonzero_orth_component hdisc hG hΦ
  exact ⟨isSODFrame_canonicalDual_of_ne_bot hG hΦ hr1 hrn,
    perturbedDual G Φ u₀ ν,
    isSODFrame_perturbedDual hG hΦ u₀ hν_orth hr1 hrn,
    perturbedDual_ne_canonicalDual G Φ u₀ hν_ne⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] in
/-- For any disconnected non-null graph `G` (`1 < Fintype.card G.ConnectedComponent` and `G ≠ ⊥`),
any `L_G(n, n - k)`-frame `Φ`, and any `1 ≤ r < Fintype.card V`, the canonical dual frame is a
non-unique spectrally optimal dual frame of `Φ` for `r`-erasures (Theorem 3.6,
`main.tex:367-419`). -/
theorem IsLGFrame.isSODFrame_canonicalDual_and_exists_ne {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdisc : 1 < Fintype.card G.ConnectedComponent) (hG : G ≠ ⊥)
    {Φ : V → EuclideanSpace ℂ (Fin (Fintype.card V - Fintype.card G.ConnectedComponent))}
    (hΦ : IsLGFrame G Φ) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r < Fintype.card V) :
    IsSODFrame r Φ (canonicalDual ℂ Φ) ∧
      ∃ Ψ : V → EuclideanSpace ℂ (Fin (Fintype.card V - Fintype.card G.ConnectedComponent)),
        IsSODFrame r Φ Ψ ∧ Ψ ≠ canonicalDual ℂ Φ :=
  hΦ.isGraphFrame.isSODFrame_canonicalDual_and_exists_ne hdisc hG hr1 hrn

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] in
/-- For any disconnected non-null graph `G` (`1 < Fintype.card G.ConnectedComponent` and `G ≠ ⊥`)
and any `L_G(n, n - k)`-frame `Φ`, the canonical dual frame is a non-unique spectrally optimal
dual frame of `Φ` for both `1`-erasures and `2`-erasures (Theorem 2.6,
`main.tex:121-123`). -/
theorem IsLGFrame.isSODFrame_one_and_two_and_exists_ne {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdisc : 1 < Fintype.card G.ConnectedComponent) (hG : G ≠ ⊥)
    {Φ : V → EuclideanSpace ℂ (Fin (Fintype.card V - Fintype.card G.ConnectedComponent))}
    (hΦ : IsLGFrame G Φ) :
    (IsSODFrame 1 Φ (canonicalDual ℂ Φ) ∧
      ∃ Ψ : V → EuclideanSpace ℂ (Fin (Fintype.card V - Fintype.card G.ConnectedComponent)),
        IsSODFrame 1 Φ Ψ ∧ Ψ ≠ canonicalDual ℂ Φ) ∧
    (IsSODFrame 2 Φ (canonicalDual ℂ Φ) ∧
      ∃ Ψ : V → EuclideanSpace ℂ (Fin (Fintype.card V - Fintype.card G.ConnectedComponent)),
        IsSODFrame 2 Φ Ψ ∧ Ψ ≠ canonicalDual ℂ Φ) := by
  obtain ⟨_, _, _, hcard⟩ := card_bound_of_disconnected_ne_bot hdisc hG
  have hcard3 : 3 ≤ Fintype.card V := by omega
  exact ⟨hΦ.isSODFrame_canonicalDual_and_exists_ne hdisc hG (le_refl 1) (by omega),
    hΦ.isSODFrame_canonicalDual_and_exists_ne hdisc hG (by omega) (by omega)⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] in
/-- For any disconnected non-null graph `G` (`1 < Fintype.card G.ConnectedComponent` and `G ≠ ⊥`),
there exists an `L_G(n, n - k)`-frame `Φ` in `ℂ^{n - k}` whose canonical-dual `r`-erasure spectral
radius equals `1` for all `2 ≤ r < n` and whose canonical dual is a non-unique `SOD^r` frame for
all `1 ≤ r < n` (Theorem 3.3, `main.tex:240-333`). -/
theorem exists_isLGFrame_isSODFrame_canonicalDual_and_exists_ne
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdisc : 1 < Fintype.card G.ConnectedComponent) (hG : G ≠ ⊥) :
    ∃ Φ : V → EuclideanSpace ℂ (Fin (Fintype.card V - Fintype.card G.ConnectedComponent)),
      IsLGFrame G Φ ∧
      (∀ r : ℕ, 2 ≤ r → r < Fintype.card V →
        erasureSpectralRadius Φ (canonicalDual ℂ Φ) r = 1) ∧
      (∀ r : ℕ, 1 ≤ r → r < Fintype.card V →
        IsSODFrame r Φ (canonicalDual ℂ Φ) ∧
          ∃ Ψ, IsSODFrame r Φ Ψ ∧ Ψ ≠ canonicalDual ℂ Φ) := by
  obtain ⟨Φ, hΦ⟩ := exists_isLGFrame G
  refine ⟨Φ, hΦ, fun r hr2 hrn ↦ ?_, fun r hr1 hrn ↦ ?_⟩
  · exact hΦ.erasureSpectralRadius_canonicalDual_eq_one_of_ne_bot hG hr2 hrn.le
  · exact hΦ.isSODFrame_canonicalDual_and_exists_ne hdisc hG hr1 hrn

end DisconnectedSOD

/-! ### Null-Graph Counterexamples (`G = ⊥`) -/

section NullGraphCounterexample

private lemma card_connectedComponent_bot (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (⊥ : SimpleGraph V).ConnectedComponent = Fintype.card V := by
  symm
  refine Fintype.card_of_bijective ⟨?_, fun c ↦ c.exists_rep⟩
  intro u v huv
  have hreach : (⊥ : SimpleGraph V).Reachable u v :=
    SimpleGraph.ConnectedComponent.eq.mp huv
  rcases hreach with ⟨p⟩
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim (by simp at hadj)

/-- On any edgeless (null) graph `⊥ : SimpleGraph V`, the frame space `E` of any graph frame `Φ`
is zero-dimensional, so every canonical-dual erasure spectral radius vanishes and the canonical
dual is the unique dual frame. -/
theorem IsGraphFrame.erasureSpectralRadius_eq_zero_and_unique_of_bot
    {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Φ : V → E} (hΦ : IsGraphFrame (⊥ : SimpleGraph V) Φ) (r : ℕ) :
    erasureSpectralRadius Φ (canonicalDual ℂ Φ) r = 0 ∧
      ∀ Ψ : V → E, IsDualFrame Φ Ψ → Ψ = canonicalDual ℂ Φ := by
  have : FiniteDimensional ℂ E := finiteDimensional_of_isFrame hΦ.isFrame
  have hdim0 : Module.finrank ℂ E = 0 := by
    rw [hΦ.finrank_eq, card_connectedComponent_bot V, Nat.sub_self]
  have : Subsingleton E := Module.finrank_zero_iff.mp hdim0
  refine ⟨?_, fun Ψ _ ↦ funext fun v ↦ Subsingleton.elim (Ψ v) (canonicalDual ℂ Φ v)⟩
  refine le_antisymm ?_ (erasureSpectralRadius_nonneg Φ (canonicalDual ℂ Φ) r)
  exact erasureSpectralRadius_le_of_forall_card_eq Φ (canonicalDual ℂ Φ) le_rfl
    fun Λ _ ↦ (clmSpectralRadius_of_subsingleton _).le

/-- Counterexample on the 2-vertex null graph `⊥ : SimpleGraph (Fin 2)`: for every
`L_G(2, 0)`-frame `Φ`, `erasureSpectralRadius Φ (canonicalDual ℂ Φ) 2 = 0` and the canonical dual
is the unique dual frame of `Φ`. -/
theorem nullGraphFinTwo_erasureSpectralRadius_eq_zero
    {Φ : Fin 2 → EuclideanSpace ℂ
      (Fin (Fintype.card (Fin 2) - Fintype.card (⊥ : SimpleGraph (Fin 2)).ConnectedComponent))}
    (hΦ : IsLGFrame (⊥ : SimpleGraph (Fin 2)) Φ) :
    erasureSpectralRadius Φ (canonicalDual ℂ Φ) 2 = 0 ∧
      ∀ Ψ, IsDualFrame Φ Ψ → Ψ = canonicalDual ℂ Φ :=
  hΦ.isGraphFrame.erasureSpectralRadius_eq_zero_and_unique_of_bot 2

/-- Counterexample on the 3-vertex null graph `⊥ : SimpleGraph (Fin 3)` (`k = 3 > 1` connected
components and `r = 2 ∈ [n - 1] \ {1}`): for every `L_G(3, 0)`-frame `Φ`,
`erasureSpectralRadius Φ (canonicalDual ℂ Φ) 2 = 0 ≠ 1` and the canonical dual is the unique dual
frame of `Φ`. -/
theorem nullGraphFinThree_erasureSpectralRadius_eq_zero
    {Φ : Fin 3 → EuclideanSpace ℂ
      (Fin (Fintype.card (Fin 3) - Fintype.card (⊥ : SimpleGraph (Fin 3)).ConnectedComponent))}
    (hΦ : IsLGFrame (⊥ : SimpleGraph (Fin 3)) Φ) :
    1 < Fintype.card (⊥ : SimpleGraph (Fin 3)).ConnectedComponent ∧
      erasureSpectralRadius Φ (canonicalDual ℂ Φ) 2 = 0 ∧
      ∀ Ψ, IsDualFrame Φ Ψ → Ψ = canonicalDual ℂ Φ := by
  refine ⟨?_, hΦ.isGraphFrame.erasureSpectralRadius_eq_zero_and_unique_of_bot 2⟩
  rw [card_connectedComponent_bot (Fin 3), Fintype.card_fin]
  omega

/-- Unconditional existence of a counterexample on `⊥ : SimpleGraph (Fin 3)` showing that
Theorems 2.6, 3.3, 3.4, and 3.6 fail without the non-null hypothesis `G ≠ ⊥`. -/
theorem exists_nullGraphFinThree_counterexample :
    ∃ Φ : Fin 3 → EuclideanSpace ℂ
        (Fin (Fintype.card (Fin 3) - Fintype.card (⊥ : SimpleGraph (Fin 3)).ConnectedComponent)),
      IsLGFrame (⊥ : SimpleGraph (Fin 3)) Φ ∧
      1 < Fintype.card (⊥ : SimpleGraph (Fin 3)).ConnectedComponent ∧
      erasureSpectralRadius Φ (canonicalDual ℂ Φ) 2 = 0 ∧
      ∀ Ψ, IsDualFrame Φ Ψ → Ψ = canonicalDual ℂ Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isLGFrame (⊥ : SimpleGraph (Fin 3))
  exact ⟨Φ, hΦ, nullGraphFinThree_erasureSpectralRadius_eq_zero hΦ⟩

end NullGraphCounterexample

/-! ### Non-Vacuity Witness for Disconnected Non-Null Graphs -/

section Witness

/-- Unconditional non-vacuity witness for disconnected non-null graph theorems (`Fin 3` with
one edge and one isolated vertex): `1 < |π₀(G)|`, `G ≠ ⊥`, an `L_G(3, 1)`-frame `Φ` exists,
`erasureSpectralRadius Φ (canonicalDual ℂ Φ) 2 = 1`, and the canonical dual is a non-unique
`SOD^1` and `SOD^2` frame. -/
theorem exists_disconnected_ne_bot_isLGFrame_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (Φ : Fin 3 → EuclideanSpace ℂ
        (Fin (Fintype.card (Fin 3) - Fintype.card G.ConnectedComponent))),
      1 < Fintype.card G.ConnectedComponent ∧
      G ≠ ⊥ ∧
      IsLGFrame G Φ ∧
      erasureSpectralRadius Φ (canonicalDual ℂ Φ) 2 = 1 ∧
      (IsSODFrame 1 Φ (canonicalDual ℂ Φ) ∧
        ∃ Ψ, IsSODFrame 1 Φ Ψ ∧ Ψ ≠ canonicalDual ℂ Φ) ∧
      (IsSODFrame 2 Φ (canonicalDual ℂ Φ) ∧
        ∃ Ψ, IsSODFrame 2 Φ Ψ ∧ Ψ ≠ canonicalDual ℂ Φ) := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      symm := ⟨by
        rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
      loopless := ⟨by
        intro u h
        omega⟩ }
  let : DecidableRel G.Adj := inferInstanceAs
    (DecidableRel fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
  have hG : G ≠ ⊥ := by
    intro h
    have hadj : G.Adj 0 1 := by simp [G]
    rw [h] at hadj
    simp at hadj
  have hreach2 : ∀ {x y : Fin 3}, G.Reachable x y → (x = 2 ↔ y = 2) := by
    intro x y hxy
    rcases hxy with ⟨w⟩
    induction w with
    | nil => rfl
    | @cons u v w hadj _ ih =>
      have huv : u = 2 ↔ v = 2 := by
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      exact huv.trans ih
  have hcomp_ne : G.connectedComponentMk 0 ≠ G.connectedComponentMk 2 := by
    intro heq
    have h02 : (0 : Fin 3) = 2 ↔ (2 : Fin 3) = 2 :=
      hreach2 (SimpleGraph.ConnectedComponent.eq.mp heq)
    simp at h02
  have hdisc : 1 < Fintype.card G.ConnectedComponent :=
    Fintype.one_lt_card_iff.mpr ⟨_, _, hcomp_ne⟩
  obtain ⟨Φ, hΦ⟩ := exists_isLGFrame G
  have hrad := hΦ.erasureSpectralRadius_canonicalDual_eq_one_of_ne_bot hG
    (le_refl 2) (by decide)
  have hsod := hΦ.isSODFrame_one_and_two_and_exists_ne hdisc hG
  exact ⟨G, inferInstance, Φ, hdisc, hG, hΦ, hrad, hsod⟩

end Witness

end Papers.arxiv_2507_20347
