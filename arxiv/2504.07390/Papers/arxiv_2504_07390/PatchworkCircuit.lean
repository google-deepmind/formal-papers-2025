module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yada, Ryotaro Suzuki, Yosuke
   Mitsuhashi, Nobuyuki Yoshioka, "Non-Haar random circuits form unitary designs as fast as Haar
   random circuits", arXiv:2504.07390, https://arxiv.org/abs/2504.07390, DOI:
   https://doi.org/10.1103/q172-8cmt. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07390.MultilayerCircuit
public import Papers.arxiv_2504_07390.RelativeDesign
import Papers.arxiv_2504_07390.BHHBridge

/-!
# Patchwork Random Circuits and Relative-Error Depth Transfer (`arXiv:2504.07390`)

This file formalizes the patchwork random circuit architecture and non-Haar depth-scaling theorems
of Yada, Suzuki, Mitsuhashi, and Yoshioka (`arXiv:2504.07390`,
`main.tex` lines 271–290, Fig. 1(c)):

* `patchEmb`, `patchworkLayer1`, `patchworkLayer2`, `patchworkEnsemble`, `patchworkHaarEnsemble`:
  the two-layer 1D patchwork geometry on `N = m * \xi` qudits (`m \ge 2`, `\xi \ge 1`), composed of
  `m - 1` overlapping patches of size `2 \xi` (with `\xi`-qudit overlaps between adjacent patches
  in Layers 1 and 2).
* `choiMatrix_listMconv_embed_bounds` and `patchwork_choi_bounds`: exact CP-order comparison
  between any non-Haar patchwork circuit whose patches are relative-error `\delta`-designs and the
  corresponding exact-Haar patchwork circuit:
  `(1 - \delta)^{m-1} J(\Phi_{\mathrm{pw}}^{\mathrm{H}}) \le J(\Phi_{\mathrm{pw}})` and
  `J(\Phi_{\mathrm{pw}}) \le (1 + \delta)^{m-1} J(\Phi_{\mathrm{pw}}^{\mathrm{H}})`.
* `patchwork_relativeApproxDesign_of_haar` and
  `patchwork_relativeApproxDesign_of_small_patch_error`: relative-error design transfer from Haar
  patchwork to non-Haar patchwork circuits.
* `patchwork_brickwork_depth`, `patchwork_singleLayer_depth`, `patchwork_multilayer_depth`, and
  their time-varying generalizations (`timeVarying_patchwork_brickwork_depth`,
  `timeVarying_patchwork_singleLayer_depth`, `timeVarying_patchwork_multilayer_depth`,
  `main.tex` L284–289): combining the unconditional Brandão–Harrow–Horodecki Lemma 4 bridge
  (`IsApproxUnitaryDesign.isRelativeApproxUnitaryDesign`) with Proposition 2, Theorem 1, and
  Theorem 2 to show that non-Haar patchwork circuits match Haar patchwork depth up to the exact
  constant factors `(\Delta_{\mathrm{loc}})^{-2}`, `2 (\Delta_{\mathrm{loc}})^{-1}`, and
  `(\Delta_{\mathrm{loc}})^{-l}`.
* `haarMomentOp_one_apply`, `depol1`, `momentOp_listMconv_haar_one_eq_depol1`, and
  `patchworkHaarEnsemble_exact_one_design`: exact `t = 1` Haar moment-operator formula and
  unconditional proof that the exact-Haar 1D patchwork circuit (and 1D brickwork circuit) forms an
  exact `1`-design (`\varepsilon_0 = 0`) for every `m \ge 2`, `\xi \ge 1`, `d \ge 1`.
-/

public section

open Matrix MeasureTheory
open scoped MeasureTheory

namespace Papers.arxiv_2504_07390

section ListMconvCPTransfer

private lemma measurableMul₂_unitaryGroup_aux {ι : Type*} [Fintype ι] [DecidableEq ι] :
    MeasurableMul₂ (Matrix.unitaryGroup ι ℂ) := by
  have : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  have : SecondCountableTopology (Matrix.unitaryGroup ι ℂ) :=
    Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal
  have : BorelSpace (Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ) := Prod.borelSpace
  exact ⟨continuous_mul.measurable⟩

/-- Convolution of a concatenated list of probability measures splits as the convolution of the
two sub-list convolutions. -/
lemma listMconv_append {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M]
    (l₁ l₂ : List (Measure M))
    (h₁ : ∀ μ ∈ l₁, IsProbabilityMeasure μ) (h₂ : ∀ μ ∈ l₂, IsProbabilityMeasure μ) :
    listMconv (l₁ ++ l₂) = listMconv l₁ ∗ₘ listMconv l₂ := by
  induction l₁ with
  | nil =>
    have : IsProbabilityMeasure (listMconv l₂) := isProbabilityMeasure_listMconv h₂
    simp [listMconv_nil, Measure.dirac_mconv]
  | cons μ rest ih =>
    have hμ : IsProbabilityMeasure μ := h₁ μ List.mem_cons_self
    have hrest : ∀ ν ∈ rest, IsProbabilityMeasure ν := fun ν hν ↦ h₁ ν (List.mem_cons_of_mem _ hν)
    have : IsProbabilityMeasure (listMconv rest) := isProbabilityMeasure_listMconv hrest
    have : IsProbabilityMeasure (listMconv l₂) := isProbabilityMeasure_listMconv h₂
    rw [List.cons_append, listMconv_cons, listMconv_cons, ih hrest, Measure.mconv_assoc]

/-- Exact CP-order transfer across an arbitrary (possibly overlapping) sequence of embedded local
unitary ensembles: if every gate in `gates` is a relative-error `\delta`-approximate unitary
`t`-design (`0 \le \delta \le 1`), then
`(1 - \delta)^{|gates|} J(\Phi_{\mathrm{Haar}}) \le J(\Phi)` and
`J(\Phi) \le (1 + \delta)^{|gates|} J(\Phi_{\mathrm{Haar}})`. -/
theorem choiMatrix_listMconv_embed_bounds {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (gates : List (PlacedEnsemble S d k)) (hprob : IsProbLayer gates) (t : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hrel : ∀ g ∈ gates, IsRelativeApproxUnitaryDesign g.dist t δ) :
    open scoped MatrixOrder in
    ((((1 - δ) ^ gates.length : ℝ) : ℂ) •
        choiMatrix (listMconv (gates.map fun g ↦ embedMeasure g.emb (haarProbUnitary _))) t ≤
      choiMatrix (listMconv (gates.map fun g ↦ embedMeasure g.emb g.dist)) t) ∧
    (choiMatrix (listMconv (gates.map fun g ↦ embedMeasure g.emb g.dist)) t ≤
      (((1 + δ) ^ gates.length : ℝ) : ℂ) •
        choiMatrix (listMconv (gates.map fun g ↦ embedMeasure g.emb (haarProbUnitary _))) t) := by
  open scoped MatrixOrder in
  induction gates with
  | nil =>
    simp [listMconv_nil]
  | cons g rest ih =>
    have hg_prob : IsProbabilityMeasure g.dist := (isProbLayer_iff _).mp hprob g List.mem_cons_self
    have hrest_prob : IsProbLayer rest :=
      (isProbLayer_iff _).mpr fun x hx ↦ (isProbLayer_iff _).mp hprob x (List.mem_cons_of_mem _ hx)
    have hg_rel := (isRelativeApproxUnitaryDesign_iff g.dist t δ).mp (hrel g List.mem_cons_self)
    have hrest_ih := ih hrest_prob fun x hx ↦ hrel x (List.mem_cons_of_mem _ hx)
    let _ : IsProbabilityMeasure (haarProbUnitary (Fin k → Fin d)) :=
      haarProbUnitary_isProbabilityMeasure
    have h1 : IsProbabilityMeasure (embedMeasure g.emb g.dist) :=
      isProbabilityMeasure_embedMeasure g.emb g.dist
    have h2 : IsProbabilityMeasure (embedMeasure g.emb (haarProbUnitary (Fin k → Fin d))) :=
      isProbabilityMeasure_embedMeasure g.emb (haarProbUnitary (Fin k → Fin d))
    have h3 : IsProbabilityMeasure (listMconv (rest.map fun x ↦ embedMeasure x.emb x.dist)) := by
      refine isProbabilityMeasure_listMconv fun μ hμ ↦ ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hμ
      have : IsProbabilityMeasure x.dist := (isProbLayer_iff _).mp hrest_prob x hx
      exact isProbabilityMeasure_embedMeasure x.emb x.dist
    have h4 : IsProbabilityMeasure
        (listMconv (rest.map fun x ↦ embedMeasure x.emb (haarProbUnitary (Fin k → Fin d)))) := by
      refine isProbabilityMeasure_listMconv fun μ hμ ↦ ?_
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hμ
      exact isProbabilityMeasure_embedMeasure x.emb (haarProbUnitary (Fin k → Fin d))
    rw [List.map_cons, List.map_cons, listMconv_cons, listMconv_cons, List.length_cons,
      pow_succ, pow_succ]
    refine ⟨?_, ?_⟩
    · have hge := choiMatrix_embedMeasure_le_of_le g.emb t hg_rel.2.1
      exact choiMatrix_mconv_le_of_le t (pow_nonneg (sub_nonneg.mpr hδ1) rest.length)
        hrest_ih.1 hge
    · have hge := choiMatrix_embedMeasure_le_smul_of_le g.emb t hg_rel.2.2
      exact choiMatrix_mconv_le_smul_of_le t (pow_pos (by linarith) rest.length)
        (by linarith) hrest_ih.2 hge

end ListMconvCPTransfer

section Patchwork1DGeometry

/-- Subsystem embedding of the `j`-th overlapping `2 * \xi`-qudit patch `[j \xi, (j + 2) \xi)`
inside an `(m * \xi)`-qudit 1D chain (`j : Fin (m - 1)`), following Fig. 1(c) of `main.tex`. -/
def patchEmb (m ξ : ℕ) (j : Fin (m - 1)) : Fin (2 * ξ) ↪ Fin (m * ξ) where
  toFun a := ⟨j.1 * ξ + a.1, by
    have hj : j.1 + 2 ≤ m := by omega
    have h1 : (j.1 + 2) * ξ ≤ m * ξ := Nat.mul_le_mul_right ξ hj
    have h2 : j.1 * ξ + 2 * ξ = (j.1 + 2) * ξ := by ring
    omega⟩
  inj' a b h := Fin.ext (by
    have hval := congrArg Fin.val h
    dsimp only at hval
    omega)

lemma patchEmb_apply (m ξ : ℕ) (j : Fin (m - 1)) (a : Fin (2 * ξ)) :
    (patchEmb m ξ j a : Fin (m * ξ)).1 = j.1 * ξ + a.1 := by
  rfl

/-- Layer 1 of the 1D patchwork circuit on `m * \xi` qudits: disjoint even-indexed patches
`j = 2 r` (`r : Fin (m / 2)`), covering `[2 r \xi, (2 r + 2) \xi)`. -/
def patchworkLayer1 {m ξ d : ℕ}
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ)) :
    List (PlacedEnsemble (Fin (m * ξ)) d (2 * ξ)) :=
  (List.finRange (m / 2)).map fun r ↦
    ⟨patchEmb m ξ ⟨2 * r.1, by omega⟩, ν_patch ⟨2 * r.1, by omega⟩⟩

/-- Layer 2 of the 1D patchwork circuit on `m * \xi` qudits: disjoint odd-indexed patches
`j = 2 r + 1` (`r : Fin ((m - 1) / 2)`), overlapping adjacent Layer 1 patches by `\xi` qudits. -/
def patchworkLayer2 {m ξ d : ℕ}
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ)) :
    List (PlacedEnsemble (Fin (m * ξ)) d (2 * ξ)) :=
  (List.finRange ((m - 1) / 2)).map fun r ↦
    ⟨patchEmb m ξ ⟨2 * r.1 + 1, by omega⟩, ν_patch ⟨2 * r.1 + 1, by omega⟩⟩

lemma patchworkLayer1_pairwiseDisjoint {m ξ d : ℕ}
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ)) :
    PairwiseDisjointLayer (patchworkLayer1 ν_patch) := by
  rw [patchworkLayer1, pairwiseDisjointLayer_iff, List.pairwise_map]
  refine (List.nodup_finRange (m / 2)).imp ?_
  intro r₁ r₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨a, ha⟩ ⟨b, hb⟩
  have hval : (2 * r₁.1) * ξ + a.1 = (2 * r₂.1) * ξ + b.1 := by
    have := congrArg Fin.val (ha.trans hb.symm)
    simpa [patchEmb_apply] using this
  have hlt : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 := Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
  rcases hlt with h | h
  · have : (2 * r₁.1 + 2) * ξ ≤ (2 * r₂.1) * ξ := Nat.mul_le_mul_right ξ (by omega)
    nlinarith [a.2, b.2]
  · have : (2 * r₂.1 + 2) * ξ ≤ (2 * r₁.1) * ξ := Nat.mul_le_mul_right ξ (by omega)
    nlinarith [a.2, b.2]

lemma patchworkLayer2_pairwiseDisjoint {m ξ d : ℕ}
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ)) :
    PairwiseDisjointLayer (patchworkLayer2 ν_patch) := by
  rw [patchworkLayer2, pairwiseDisjointLayer_iff, List.pairwise_map]
  refine (List.nodup_finRange ((m - 1) / 2)).imp ?_
  intro r₁ r₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨a, ha⟩ ⟨b, hb⟩
  have hval : (2 * r₁.1 + 1) * ξ + a.1 = (2 * r₂.1 + 1) * ξ + b.1 := by
    have := congrArg Fin.val (ha.trans hb.symm)
    simpa [patchEmb_apply] using this
  have hlt : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 := Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
  rcases hlt with h | h
  · have : (2 * r₁.1 + 3) * ξ ≤ (2 * r₂.1 + 1) * ξ := Nat.mul_le_mul_right ξ (by omega)
    nlinarith [a.2, b.2]
  · have : (2 * r₂.1 + 3) * ξ ≤ (2 * r₁.1 + 1) * ξ := Nat.mul_le_mul_right ξ (by omega)
    nlinarith [a.2, b.2]

lemma patchworkLayer1_isProb {m ξ d : ℕ}
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ))
    (hprob : ∀ j, IsProbabilityMeasure (ν_patch j)) :
    IsProbLayer (patchworkLayer1 ν_patch) := by
  rw [isProbLayer_iff]
  intro g hg
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg
  exact hprob _

lemma patchworkLayer2_isProb {m ξ d : ℕ}
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ))
    (hprob : ∀ j, IsProbabilityMeasure (ν_patch j)) :
    IsProbLayer (patchworkLayer2 ν_patch) := by
  rw [isProbLayer_iff]
  intro g hg
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg
  exact hprob _

/-- Full two-layer 1D patchwork unitary ensemble on `m * \xi` qudits: apply Layer 1 (even-offset
patches) followed by Layer 2 (odd-offset overlapping patches). -/
noncomputable def patchworkEnsemble {m ξ d : ℕ}
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ)) :
    Measure (Matrix.unitaryGroup (Fin (m * ξ) → Fin d) ℂ) :=
  listMconv ((patchworkLayer2 ν_patch ++ patchworkLayer1 ν_patch).map
    fun g ↦ embedMeasure g.emb g.dist)

/-- Corresponding exact-Haar 1D patchwork unitary ensemble on `m * \xi` qudits, replacing every
`2 * \xi`-qudit patch with the local Haar probability measure on `U(d^{2\xi})`. -/
noncomputable def patchworkHaarEnsemble (m ξ d : ℕ) :
    Measure (Matrix.unitaryGroup (Fin (m * ξ) → Fin d) ℂ) :=
  patchworkEnsemble (fun _ : Fin (m - 1) ↦ haarProbUnitary (Fin (2 * ξ) → Fin d))

lemma patchworkEnsemble_eq_mconv {m ξ d : ℕ}
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ))
    (hprob : ∀ j, IsProbabilityMeasure (ν_patch j)) :
    patchworkEnsemble ν_patch =
      layerMeasure (patchworkLayer2 ν_patch) ∗ₘ layerMeasure (patchworkLayer1 ν_patch) := by
  let _ : MeasurableMul₂ (Matrix.unitaryGroup (Fin (m * ξ) → Fin d) ℂ) :=
    measurableMul₂_unitaryGroup_aux
  rw [patchworkEnsemble, List.map_append, listMconv_append]
  · rw [layerMeasure_eq, layerMeasure_eq]
  · intro μ hμ
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hμ
    have : IsProbabilityMeasure g.dist :=
      (isProbLayer_iff _).mp (patchworkLayer2_isProb ν_patch hprob) g hg
    exact isProbabilityMeasure_embedMeasure g.emb g.dist
  · intro μ hμ
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hμ
    have : IsProbabilityMeasure g.dist :=
      (isProbLayer_iff _).mp (patchworkLayer1_isProb ν_patch hprob) g hg
    exact isProbabilityMeasure_embedMeasure g.emb g.dist

lemma patchworkHaarEnsemble_eq_map {m ξ d : ℕ}
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ)) :
    listMconv ((patchworkLayer2 ν_patch ++ patchworkLayer1 ν_patch).map
        fun g ↦ embedMeasure g.emb (haarProbUnitary (Fin (2 * ξ) → Fin d))) =
      patchworkHaarEnsemble m ξ d := by
  simp [patchworkHaarEnsemble, patchworkEnsemble, patchworkLayer1, patchworkLayer2,
    List.map_append, List.map_map, Function.comp_def]

lemma patchwork_total_patches {m ξ d : ℕ} (hm : 1 ≤ m)
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ)) :
    (patchworkLayer2 ν_patch ++ patchworkLayer1 ν_patch).length = m - 1 := by
  simp [patchworkLayer1, patchworkLayer2]
  omega

/-- **Patchwork CP-order comparison**: if every `2 * \xi`-qudit patch in a 1D patchwork circuit
on `m * \xi` qudits (`m \ge 1`) is a relative-error `\delta`-approximate unitary `t`-design
(`0 \le \delta \le 1`), then
`(1 - \delta)^{m-1} J(\Phi_{\mathrm{pw}}^{\mathrm{H}}) \le J(\Phi_{\mathrm{pw}})` and
`J(\Phi_{\mathrm{pw}}) \le (1 + \delta)^{m-1} J(\Phi_{\mathrm{pw}}^{\mathrm{H}})`. -/
theorem patchwork_choi_bounds {m ξ d : ℕ} (hm : 1 ≤ m)
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ))
    (hprob : ∀ j, IsProbabilityMeasure (ν_patch j)) (t : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hrel : ∀ j, IsRelativeApproxUnitaryDesign (ν_patch j) t δ) :
    open scoped MatrixOrder in
    ((((1 - δ) ^ (m - 1) : ℝ) : ℂ) • choiMatrix (patchworkHaarEnsemble m ξ d) t ≤
      choiMatrix (patchworkEnsemble ν_patch) t) ∧
    (choiMatrix (patchworkEnsemble ν_patch) t ≤
      (((1 + δ) ^ (m - 1) : ℝ) : ℂ) • choiMatrix (patchworkHaarEnsemble m ξ d) t) := by
  have hprob_all : IsProbLayer (patchworkLayer2 ν_patch ++ patchworkLayer1 ν_patch) := by
    rw [isProbLayer_iff]
    intro g hg
    rcases List.mem_append.mp hg with h2 | h1
    · exact (isProbLayer_iff _).mp (patchworkLayer2_isProb ν_patch hprob) g h2
    · exact (isProbLayer_iff _).mp (patchworkLayer1_isProb ν_patch hprob) g h1
  have hrel_all : ∀ g ∈ patchworkLayer2 ν_patch ++ patchworkLayer1 ν_patch,
      IsRelativeApproxUnitaryDesign g.dist t δ := by
    intro g hg
    rcases List.mem_append.mp hg with h2 | h1
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp h2; exact hrel _
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp h1; exact hrel _
  have hbd := choiMatrix_listMconv_embed_bounds (patchworkLayer2 ν_patch ++ patchworkLayer1 ν_patch)
    hprob_all t hδ0 hδ1 hrel_all
  rw [patchwork_total_patches hm ν_patch, patchworkHaarEnsemble_eq_map ν_patch] at hbd
  exact hbd

/-- **Patchwork relative-error design transfer**: if the exact-Haar patchwork circuit on `m * \xi`
qudits is a relative-error `\varepsilon_0`-approximate unitary `t`-design and every non-Haar patch
is a relative-error `\delta`-approximate unitary `t`-design (`0 \le \delta \le 1`), then the
non-Haar patchwork circuit is a relative-error `\varepsilon`-design for
`\varepsilon = \max((1 + \delta)^{m-1} (1 + \varepsilon_0) - 1,`
`1 - (1 - \delta)^{m-1} (1 - \varepsilon_0))`. -/
theorem patchwork_relativeApproxDesign_of_haar {m ξ d : ℕ} (hm : 1 ≤ m)
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ))
    (hprob : ∀ j, IsProbabilityMeasure (ν_patch j)) (t : ℕ)
    {ε₀ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hhaar : IsRelativeApproxUnitaryDesign (patchworkHaarEnsemble m ξ d) t ε₀)
    (hrel : ∀ j, IsRelativeApproxUnitaryDesign (ν_patch j) t δ) :
    IsRelativeApproxUnitaryDesign (patchworkEnsemble ν_patch) t
      (max ((1 + δ) ^ (m - 1) * (1 + ε₀) - 1) (1 - (1 - δ) ^ (m - 1) * (1 - ε₀))) := by
  open scoped MatrixOrder ComplexOrder in
  obtain ⟨hlo_pw, hhi_pw⟩ := patchwork_choi_bounds hm ν_patch hprob t hδ0 hδ1 hrel
  rw [isRelativeApproxUnitaryDesign_iff] at hhaar ⊢
  rcases hhaar with ⟨hε₀0, hlo_H, hhi_H⟩
  set ε := max ((1 + δ) ^ (m - 1) * (1 + ε₀) - 1) (1 - (1 - δ) ^ (m - 1) * (1 - ε₀))
  have h1md_nn : 0 ≤ (1 - δ) ^ (m - 1) := pow_nonneg (sub_nonneg.mpr hδ1) (m - 1)
  have h1pd_nn : 0 ≤ (1 + δ) ^ (m - 1) := pow_nonneg (by linarith) (m - 1)
  have h1pd_ge1 : 1 ≤ (1 + δ) ^ (m - 1) := one_le_pow₀ (by linarith)
  have hε_nn : 0 ≤ ε := le_trans (by nlinarith) (le_max_left _ _)
  let _ : IsProbabilityMeasure (haarProbUnitary (Fin (m * ξ) → Fin d)) :=
    haarProbUnitary_isProbabilityMeasure
  have hJ_psd := choiMatrix_posSemidef (haarProbUnitary (Fin (m * ξ) → Fin d)) t
  refine ⟨hε_nn, ?_, ?_⟩
  · have hstep1 : (((1 - δ) ^ (m - 1) * (1 - ε₀) : ℝ) : ℂ) •
        choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t ≤
        (((1 - δ) ^ (m - 1) : ℝ) : ℂ) • choiMatrix (patchworkHaarEnsemble m ξ d) t := by
      rw [Matrix.le_iff] at hlo_H ⊢
      have hsm := hlo_H.smul (by exact_mod_cast h1md_nn : (0 : ℂ) ≤ ((1 - δ) ^ (m - 1) : ℝ))
      have heq : (((1 - δ) ^ (m - 1) : ℝ) : ℂ) •
          (choiMatrix (patchworkHaarEnsemble m ξ d) t -
            ((1 - ε₀ : ℝ) : ℂ) • choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t) =
          (((1 - δ) ^ (m - 1) : ℝ) : ℂ) • choiMatrix (patchworkHaarEnsemble m ξ d) t -
            (((1 - δ) ^ (m - 1) * (1 - ε₀) : ℝ) : ℂ) •
              choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t := by
        rw [smul_sub, smul_smul]; push_cast; rfl
      rwa [heq] at hsm
    have hstep0 : ((1 - ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t ≤
        (((1 - δ) ^ (m - 1) * (1 - ε₀) : ℝ) : ℂ) •
          choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t := by
      rw [Matrix.le_iff]
      have hcoef : 0 ≤ (1 - δ) ^ (m - 1) * (1 - ε₀) - (1 - ε) := by
        have : 1 - (1 - δ) ^ (m - 1) * (1 - ε₀) ≤ ε := le_max_right _ _
        linarith
      have heq : (((1 - δ) ^ (m - 1) * (1 - ε₀) : ℝ) : ℂ) •
          choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t -
          ((1 - ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t =
          (((1 - δ) ^ (m - 1) * (1 - ε₀) - (1 - ε) : ℝ) : ℂ) •
            choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t := by
        ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [heq]
      exact hJ_psd.smul (by exact_mod_cast hcoef)
    exact le_trans (le_trans hstep0 hstep1) hlo_pw
  · have hstep1 : (((1 + δ) ^ (m - 1) : ℝ) : ℂ) • choiMatrix (patchworkHaarEnsemble m ξ d) t ≤
        (((1 + δ) ^ (m - 1) * (1 + ε₀) : ℝ) : ℂ) •
          choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t := by
      rw [Matrix.le_iff] at hhi_H ⊢
      have hsm := hhi_H.smul (by exact_mod_cast h1pd_nn : (0 : ℂ) ≤ ((1 + δ) ^ (m - 1) : ℝ))
      have heq : (((1 + δ) ^ (m - 1) : ℝ) : ℂ) •
          (((1 + ε₀ : ℝ) : ℂ) • choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t -
            choiMatrix (patchworkHaarEnsemble m ξ d) t) =
          (((1 + δ) ^ (m - 1) * (1 + ε₀) : ℝ) : ℂ) •
            choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t -
          (((1 + δ) ^ (m - 1) : ℝ) : ℂ) • choiMatrix (patchworkHaarEnsemble m ξ d) t := by
        rw [smul_sub, smul_smul]; push_cast; rfl
      rwa [heq] at hsm
    have hstep2 : (((1 + δ) ^ (m - 1) * (1 + ε₀) : ℝ) : ℂ) •
        choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t ≤
        ((1 + ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t := by
      rw [Matrix.le_iff]
      have hcoef : 0 ≤ (1 + ε) - (1 + δ) ^ (m - 1) * (1 + ε₀) := by
        have : (1 + δ) ^ (m - 1) * (1 + ε₀) - 1 ≤ ε := le_max_left _ _
        linarith
      have heq : ((1 + ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t -
          (((1 + δ) ^ (m - 1) * (1 + ε₀) : ℝ) : ℂ) •
            choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t =
          (((1 + ε) - (1 + δ) ^ (m - 1) * (1 + ε₀) : ℝ) : ℂ) •
            choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) t := by
        ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [heq]
      exact hJ_psd.smul (by exact_mod_cast hcoef)
    exact le_trans (le_trans hhi_pw hstep1) hstep2

/-- Monotonicity of `IsRelativeApproxUnitaryDesign` in the error parameter `\varepsilon`. -/
lemma IsRelativeApproxUnitaryDesign.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Measure (Matrix.unitaryGroup ι ℂ)} {t : ℕ} {ε₁ ε₂ : ℝ}
    (h : IsRelativeApproxUnitaryDesign ν t ε₁) (hle : ε₁ ≤ ε₂) :
    IsRelativeApproxUnitaryDesign ν t ε₂ := by
  open scoped MatrixOrder ComplexOrder in
  rw [isRelativeApproxUnitaryDesign_iff] at h ⊢
  rcases h with ⟨hε₁, hlo, hhi⟩
  let _ : IsProbabilityMeasure (haarProbUnitary ι) := haarProbUnitary_isProbabilityMeasure
  have hJ_psd := choiMatrix_posSemidef (haarProbUnitary ι) t
  refine ⟨le_trans hε₁ hle, ?_, ?_⟩
  · refine le_trans ?_ hlo
    rw [Matrix.le_iff]
    have heq : ((1 - ε₁ : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t -
        ((1 - ε₂ : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t =
        ((ε₂ - ε₁ : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t := by
      ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [heq]
    exact hJ_psd.smul (by exact_mod_cast sub_nonneg.mpr hle)
  · refine le_trans hhi ?_
    rw [Matrix.le_iff]
    have heq : ((1 + ε₂ : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t -
        ((1 + ε₁ : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t =
        ((ε₂ - ε₁ : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t := by
      ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [heq]
    exact hJ_psd.smul (by exact_mod_cast sub_nonneg.mpr hle)

/-- Linearized relative-error bound for small patch errors (`(m - 1) \delta \le 1 / 2`):
the non-Haar patchwork circuit has relative error at most
`\varepsilon_0 + 2 (m - 1) \delta (1 + \varepsilon_0)`. -/
theorem patchwork_relativeApproxDesign_of_small_patch_error {m ξ d : ℕ} (hm : 1 ≤ m)
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ))
    (hprob : ∀ j, IsProbabilityMeasure (ν_patch j)) (t : ℕ)
    {ε₀ δ : ℝ} (hε₀1 : ε₀ ≤ 1) (hδ0 : 0 ≤ δ)
    (hsmall : ((m - 1 : ℕ) : ℝ) * δ ≤ 1 / 2)
    (hhaar : IsRelativeApproxUnitaryDesign (patchworkHaarEnsemble m ξ d) t ε₀)
    (hrel : ∀ j, IsRelativeApproxUnitaryDesign (ν_patch j) t δ) :
    IsRelativeApproxUnitaryDesign (patchworkEnsemble ν_patch) t
      (ε₀ + 2 * ((m - 1 : ℕ) : ℝ) * δ * (1 + ε₀)) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hEq : patchworkEnsemble ν_patch = patchworkHaarEnsemble 1 ξ d := by
      simp [patchworkEnsemble, patchworkHaarEnsemble, patchworkLayer1, patchworkLayer2]
    rw [hEq]
    exact hhaar.mono (by simp)
  · have hm_ge : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
    have hδ1' : δ ≤ 1 := by nlinarith
    have hbase := patchwork_relativeApproxDesign_of_haar hm ν_patch hprob t hδ0 hδ1' hhaar hrel
    refine hbase.mono ?_
    have hMδ_nn : 0 ≤ ((m - 1 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0
    have hexp_le : Real.exp (((m - 1 : ℕ) : ℝ) * δ) ≤ 1 + 2 * (((m - 1 : ℕ) : ℝ) * δ) := by
      set x := ((m - 1 : ℕ) : ℝ) * δ
      have hx0 : 0 ≤ x := hMδ_nn
      have hx1 : x ≤ 1 / 2 := hsmall
      have h1mx_pos : 0 < 1 - x := by linarith
      have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have hmul : (1 - x) * Real.exp x ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith [sq_nonneg x]
      nlinarith
    have hpow_hi : (1 + δ) ^ (m - 1) ≤ 1 + 2 * ((m - 1 : ℕ) : ℝ) * δ := by
      calc
        (1 + δ) ^ (m - 1) ≤ (Real.exp δ) ^ (m - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) (m - 1)
        _ = Real.exp (((m - 1 : ℕ) : ℝ) * δ) := by rw [← Real.exp_nat_mul]
        _ ≤ 1 + 2 * (((m - 1 : ℕ) : ℝ) * δ) := hexp_le
        _ = 1 + 2 * ((m - 1 : ℕ) : ℝ) * δ := by ring
    have hpow_lo : 1 - ((m - 1 : ℕ) : ℝ) * δ ≤ (1 - δ) ^ (m - 1) := by
      have hbern : ∀ k : ℕ, 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.cast_succ]
          nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ1'),
            mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ)]
      exact hbern (m - 1)
    have hε₀0 : 0 ≤ ε₀ := ((isRelativeApproxUnitaryDesign_iff _ _ _).mp hhaar).1
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith

end Patchwork1DGeometry

section NonHaarPatchworkDepth

/-- **Non-Haar patchwork depth scaling with 1D brickwork patches** (`main.tex` L284–289):
When each `2 * \xi`-qudit patch (`\xi \ge 1`, `d \ge 1`) is implemented by `K` two-layer non-Haar
1D brickwork blocks with total patch depth
`2 K \ge (\Delta_{\mathrm{loc}, j}^{(t)})^{-2} L_{\mathrm{bw}}^{\mathrm{H}}(2\xi, d, t, \delta)`,
every patch is a relative-error `\delta`-design (via Proposition 2 + Lemma 1 + Brandão–Harrow–
Horodecki Lemma 4), and the global `m * \xi`-qudit non-Haar patchwork circuit transfers any
Haar-patchwork relative-error `\varepsilon_0`-design guarantee at the exact constant-factor
depth overhead `(\Delta_{\mathrm{loc}})^{-2}`. -/
theorem patchwork_brickwork_depth {m ξ d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (ν_patch_loc : Fin (m - 1) → Fin (2 * ξ - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ j i, IsProbabilityMeasure (ν_patch_loc j i))
    (K t : ℕ) {ε₀ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hΔloc : ∀ j, 0 < brickworkMinLocalGap (ν_patch_loc j) t)
    (hΔH : 0 < spectralGap (brickworkHaarEnsemble ξ d) t)
    (hK : ∀ j, ((brickworkMinLocalGap (ν_patch_loc j) t) ^ 2)⁻¹ *
        multilayerHaarDepth (2 * ξ) d 2 t (spectralGap (brickworkHaarEnsemble ξ d) t) δ ≤
      ((K * 2 : ℕ) : ℝ))
    (hhaar : IsRelativeApproxUnitaryDesign (patchworkHaarEnsemble m ξ d) t ε₀) :
    IsRelativeApproxUnitaryDesign
      (patchworkEnsemble (fun j ↦ powMconv (brickworkEnsemble (ν_patch_loc j)) K)) t
      (max ((1 + δ) ^ (m - 1) * (1 + ε₀) - 1) (1 - (1 - δ) ^ (m - 1) * (1 - ε₀))) := by
  have hprob_patch :
      ∀ j, IsProbabilityMeasure (powMconv (brickworkEnsemble (ν_patch_loc j)) K) := by
    intro j
    have : IsProbabilityMeasure (brickworkEnsemble (ν_patch_loc j)) :=
      isProbabilityMeasure_brickworkEnsemble (ν_patch_loc j) (hprob j)
    exact isProbabilityMeasure_powMconv _ K
  refine patchwork_relativeApproxDesign_of_haar hm _ hprob_patch t hδ0.le hδ1 hhaar fun j ↦ ?_
  have : IsProbabilityMeasure (powMconv (brickworkEnsemble (ν_patch_loc j)) K) := hprob_patch j
  exact (brickwork_depth hd (ν_patch_loc j) (hprob j) K t hδ0 (hΔloc j) hΔH (hK j))
    |>.isRelativeApproxUnitaryDesign

/-- **Non-Haar patchwork depth scaling with single-layer-connected patches** (`main.tex` L286):
Each `2 * \xi`-qudit patch uses a single-layer-connected non-Haar random circuit of depth
`L \ge 2 (\Delta_{\mathrm{loc}, j}^{(t)})^{-1} L^{\mathrm{H}}` (Theorem 1 + BHH Lemma 4). -/
theorem patchwork_singleLayer_depth {α : Type*} {m ξ d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (s : Fin (m - 1) → Finset α) (w : Fin (m - 1) → α → ℝ)
    (layers : Fin (m - 1) → α → List (PlacedEnsemble (Fin (2 * ξ)) d 2))
    (hw0 : ∀ j, ∀ a ∈ s j, 0 ≤ w j a) (hw1 : ∀ j, ∑ a ∈ s j, w j a = 1)
    (hpw : ∀ j, ∀ a ∈ s j, PairwiseDisjointLayer (layers j a))
    (hprob : ∀ j, ∀ a ∈ s j, IsProbLayer (layers j a))
    (L t : ℕ) {ε₀ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hΔloc : ∀ j, 0 < singleLayerMinLocalGap (s j) (layers j) t)
    (hΔH : ∀ j, 0 < spectralGap (singleLayerHaarMixture (s j) (w j) (layers j)) t)
    (hL : ∀ j, 2 * (singleLayerMinLocalGap (s j) (layers j) t)⁻¹ *
        singleLayerHaarDepth (2 * ξ) d t
          (spectralGap (singleLayerHaarMixture (s j) (w j) (layers j)) t) δ ≤ (L : ℝ))
    (hhaar : IsRelativeApproxUnitaryDesign (patchworkHaarEnsemble m ξ d) t ε₀) :
    IsRelativeApproxUnitaryDesign
      (patchworkEnsemble (fun j ↦ powMconv (singleLayerMixture (s j) (w j) (layers j)) L)) t
      (max ((1 + δ) ^ (m - 1) * (1 + ε₀) - 1) (1 - (1 - δ) ^ (m - 1) * (1 - ε₀))) := by
  have hprob_patch : ∀ j,
      IsProbabilityMeasure (powMconv (singleLayerMixture (s j) (w j) (layers j)) L) := by
    intro j
    have : IsProbabilityMeasure (singleLayerMixture (s j) (w j) (layers j)) :=
      isProbabilityMeasure_singleLayerMixture (s j) (w j) (layers j) (hw0 j) (hw1 j) (hprob j)
    exact isProbabilityMeasure_powMconv _ L
  refine patchwork_relativeApproxDesign_of_haar hm _ hprob_patch t hδ0.le hδ1 hhaar fun j ↦ ?_
  have : IsProbabilityMeasure (powMconv (singleLayerMixture (s j) (w j) (layers j)) L) :=
    hprob_patch j
  exact (single_layer_connected_depth hd (s j) (w j) (layers j) (hw0 j) (hw1 j) (hpw j)
    (hprob j) L t hδ0 (hΔloc j) (hΔH j) (hL j)).isRelativeApproxUnitaryDesign

/-- **Non-Haar patchwork depth scaling with generic `l`-layer fixed-architecture patches**
(`main.tex` L286): each `2 * \xi`-qudit patch uses `K` blocks of an `l`-layer fixed architecture
with total patch depth `K * l \ge (\Delta_{\mathrm{loc}, j}^{(t)})^{-l} L_A^{\mathrm{H}}`
(Theorem 2 + BHH Lemma 4). -/
theorem patchwork_multilayer_depth {m ξ d l : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hl : 1 ≤ l)
    (layers : Fin (m - 1) → Fin l → List (PlacedEnsemble (Fin (2 * ξ)) d 2))
    (hpw : ∀ j r, PairwiseDisjointLayer (layers j r))
    (hprob : ∀ j r, IsProbLayer (layers j r))
    (K t : ℕ) {ε₀ δ : ℝ} (LB : Fin (m - 1) → ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hLB_pos : ∀ j, 0 < LB j)
    (hLB : ∀ j, LB j ≤ spectralGap (architectureHaarBlockEnsemble (layers j)) t)
    (hΔloc : ∀ j, 0 < architectureMinLocalGap (layers j) t)
    (hK : ∀ j, ((architectureMinLocalGap (layers j) t) ^ l)⁻¹ *
        multilayerHaarDepth (2 * ξ) d l t (LB j) δ ≤ ((K * l : ℕ) : ℝ))
    (hhaar : IsRelativeApproxUnitaryDesign (patchworkHaarEnsemble m ξ d) t ε₀) :
    IsRelativeApproxUnitaryDesign
      (patchworkEnsemble (fun j ↦ powMconv (architectureBlockEnsemble (layers j)) K)) t
      (max ((1 + δ) ^ (m - 1) * (1 + ε₀) - 1) (1 - (1 - δ) ^ (m - 1) * (1 - ε₀))) := by
  have hprob_patch : ∀ j,
      IsProbabilityMeasure (powMconv (architectureBlockEnsemble (layers j)) K) := by
    intro j
    have : IsProbabilityMeasure (architectureBlockEnsemble (layers j)) :=
      isProbabilityMeasure_architectureBlockEnsemble (layers j) (hprob j)
    exact isProbabilityMeasure_powMconv _ K
  refine patchwork_relativeApproxDesign_of_haar hm _ hprob_patch t hδ0.le hδ1 hhaar fun j ↦ ?_
  have : IsProbabilityMeasure (powMconv (architectureBlockEnsemble (layers j)) K) := hprob_patch j
  exact (multilayer_connected_depth hd hl (layers j) (hpw j) (hprob j) K t hδ0 (hLB_pos j)
    (hLB j) (hΔloc j) (hK j)).isRelativeApproxUnitaryDesign

/-- **Time-varying non-Haar patchwork depth scaling with 1D brickwork patches**:
each `2 * \xi`-qudit patch uses `K` time-varying two-layer 1D brickwork blocks with averaged
local spectral gap `\overline{\Delta}_{\mathrm{loc}, j}^{(t)} > 0` across the `K` blocks. -/
theorem timeVarying_patchwork_brickwork_depth {m ξ d K : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (ν_patch_loc :
      Fin (m - 1) → Fin K → Fin (2 * ξ - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ j b i, IsProbabilityMeasure (ν_patch_loc j b i))
    (t : ℕ) {ε₀ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hΔavg : ∀ j, 0 < timeVaryingBrickworkAvgGap (ν_patch_loc j) t)
    (hΔH : 0 < spectralGap (brickworkHaarEnsemble ξ d) t)
    (hK : ∀ j, ((timeVaryingBrickworkAvgGap (ν_patch_loc j) t) ^ 2)⁻¹ *
        multilayerHaarDepth (2 * ξ) d 2 t (spectralGap (brickworkHaarEnsemble ξ d) t) δ ≤
      ((K * 2 : ℕ) : ℝ))
    (hhaar : IsRelativeApproxUnitaryDesign (patchworkHaarEnsemble m ξ d) t ε₀) :
    IsRelativeApproxUnitaryDesign
      (patchworkEnsemble (fun j ↦
        listMconv (List.ofFn fun b : Fin K ↦ brickworkEnsemble (ν_patch_loc j b)))) t
      (max ((1 + δ) ^ (m - 1) * (1 + ε₀) - 1) (1 - (1 - δ) ^ (m - 1) * (1 - ε₀))) := by
  have hprob_patch : ∀ j, IsProbabilityMeasure
      (listMconv (List.ofFn fun b : Fin K ↦ brickworkEnsemble (ν_patch_loc j b))) := by
    intro j
    refine isProbabilityMeasure_listMconv fun μ hμ ↦ ?_
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hμ
    exact isProbabilityMeasure_brickworkEnsemble (ν_patch_loc j b) (hprob j b)
  refine patchwork_relativeApproxDesign_of_haar hm _ hprob_patch t hδ0.le hδ1 hhaar fun j ↦ ?_
  have : IsProbabilityMeasure
      (listMconv (List.ofFn fun b : Fin K ↦ brickworkEnsemble (ν_patch_loc j b))) :=
    hprob_patch j
  exact (timeVarying_brickwork_depth hd (ν_patch_loc j) (hprob j) t hδ0
    (hΔavg j) hΔH (hK j)).isRelativeApproxUnitaryDesign

/-- **Time-varying non-Haar patchwork depth scaling with single-layer-connected patches**:
each `2 * \xi`-qudit patch uses a depth-`L` sequence of time-varying single-layer-connected
mixtures with averaged local spectral gap `\overline{\Delta}_{\mathrm{loc}, j}^{(t)} > 0`. -/
theorem timeVarying_patchwork_singleLayer_depth {α : Type*} {m ξ d L : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d)
    (s : Fin (m - 1) → Fin L → Finset α)
    (w : Fin (m - 1) → Fin L → α → ℝ)
    (layers : Fin (m - 1) → Fin L → α → List (PlacedEnsemble (Fin (2 * ξ)) d 2))
    (hw0 : ∀ j r, ∀ a ∈ s j r, 0 ≤ w j r a)
    (hw1 : ∀ j r, ∑ a ∈ s j r, w j r a = 1)
    (hpw : ∀ j r, ∀ a ∈ s j r, PairwiseDisjointLayer (layers j r a))
    (hprob : ∀ j r, ∀ a ∈ s j r, IsProbLayer (layers j r a))
    (t : ℕ) {ε₀ δ : ℝ} (ΔH : Fin (m - 1) → ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hΔH_pos : ∀ j, 0 < ΔH j)
    (hΔH : ∀ j r, ΔH j ≤ spectralGap (singleLayerHaarMixture (s j r) (w j r) (layers j r)) t)
    (hΔavg : ∀ j, 0 < timeVaryingSingleLayerAvgGap (s j) (layers j) t)
    (hL : ∀ j, 2 * (timeVaryingSingleLayerAvgGap (s j) (layers j) t)⁻¹ *
        singleLayerHaarDepth (2 * ξ) d t (ΔH j) δ ≤ (L : ℝ))
    (hhaar : IsRelativeApproxUnitaryDesign (patchworkHaarEnsemble m ξ d) t ε₀) :
    IsRelativeApproxUnitaryDesign
      (patchworkEnsemble (fun j ↦
        listMconv (List.ofFn fun r : Fin L ↦ singleLayerMixture (s j r) (w j r) (layers j r)))) t
      (max ((1 + δ) ^ (m - 1) * (1 + ε₀) - 1) (1 - (1 - δ) ^ (m - 1) * (1 - ε₀))) := by
  have hprob_patch : ∀ j, IsProbabilityMeasure
      (listMconv (List.ofFn fun r : Fin L ↦ singleLayerMixture (s j r) (w j r) (layers j r))) := by
    intro j
    refine isProbabilityMeasure_listMconv fun μ hμ ↦ ?_
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hμ
    exact isProbabilityMeasure_singleLayerMixture (s j r) (w j r) (layers j r)
      (hw0 j r) (hw1 j r) (hprob j r)
  refine patchwork_relativeApproxDesign_of_haar hm _ hprob_patch t hδ0.le hδ1 hhaar fun j ↦ ?_
  have : IsProbabilityMeasure
      (listMconv (List.ofFn fun r : Fin L ↦ singleLayerMixture (s j r) (w j r) (layers j r))) :=
    hprob_patch j
  exact (timeVarying_single_layer_connected_depth hd (s j) (w j) (layers j)
    (hw0 j) (hw1 j) (hpw j) (hprob j) t hδ0 (hΔH_pos j) (hΔH j) (hΔavg j)
    (hL j)).isRelativeApproxUnitaryDesign

/-- **Time-varying non-Haar patchwork depth scaling with `l`-layer blocks**:
each `2 * \xi`-qudit patch uses `K` time-varying `l`-layer blocks with averaged local spectral gap
`\overline{\Delta}_{\mathrm{loc}, j}^{(t)} > 0`. -/
theorem timeVarying_patchwork_multilayer_depth {m ξ d K l : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hl : 1 ≤ l)
    (layers : Fin (m - 1) → Fin K → Fin l → List (PlacedEnsemble (Fin (2 * ξ)) d 2))
    (hpw : ∀ j b r, PairwiseDisjointLayer (layers j b r))
    (hprob : ∀ j b r, IsProbLayer (layers j b r))
    (t : ℕ) {ε₀ δ : ℝ} (LB : Fin (m - 1) → ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hLB_pos : ∀ j, 0 < LB j)
    (hLB : ∀ j b, LB j ≤ spectralGap (architectureHaarBlockEnsemble (layers j b)) t)
    (hΔavg : ∀ j, 0 < timeVaryingArchitectureAvgGap (layers j) t)
    (hK : ∀ j, ((timeVaryingArchitectureAvgGap (layers j) t) ^ l)⁻¹ *
        multilayerHaarDepth (2 * ξ) d l t (LB j) δ ≤ ((K * l : ℕ) : ℝ))
    (hhaar : IsRelativeApproxUnitaryDesign (patchworkHaarEnsemble m ξ d) t ε₀) :
    IsRelativeApproxUnitaryDesign
      (patchworkEnsemble (fun j ↦
        listMconv (List.ofFn fun b : Fin K ↦ architectureBlockEnsemble (layers j b)))) t
      (max ((1 + δ) ^ (m - 1) * (1 + ε₀) - 1) (1 - (1 - δ) ^ (m - 1) * (1 - ε₀))) := by
  have hprob_patch : ∀ j, IsProbabilityMeasure
      (listMconv (List.ofFn fun b : Fin K ↦ architectureBlockEnsemble (layers j b))) := by
    intro j
    refine isProbabilityMeasure_listMconv fun μ hμ ↦ ?_
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hμ
    exact isProbabilityMeasure_architectureBlockEnsemble (layers j b) (hprob j b)
  refine patchwork_relativeApproxDesign_of_haar hm _ hprob_patch t hδ0.le hδ1 hhaar fun j ↦ ?_
  have : IsProbabilityMeasure
      (listMconv (List.ofFn fun b : Fin K ↦ architectureBlockEnsemble (layers j b))) :=
    hprob_patch j
  exact (timeVarying_multilayer_connected_depth hd hl (layers j) (hpw j) (hprob j)
    t hδ0 (hLB_pos j) (hLB j) (hΔavg j) (hK j)).isRelativeApproxUnitaryDesign

end NonHaarPatchworkDepth

section ExactOneDesignGluing

/-- Exact closed-form formula for the `t = 1` Haar moment operator on any nonempty finite index
type `ι`: `M_{\mathrm{Haar}}^{(1)}((a, b), (c, d)) = |ι|^{-1} \delta_{a, b} \delta_{c, d}`. -/
theorem haarMomentOp_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b c d : Fin 1 → ι) :
    haarMomentOp ι 1 (a, b) (c, d) =
      if a = b ∧ c = d then ((Fintype.card ι : ℂ))⁻¹ else 0 := by
  let _ : IsProbabilityMeasure (haarProbUnitary ι) := haarProbUnitary_isProbabilityMeasure
  let _ : (haarProbUnitary ι).IsHaarMeasure := haarProbUnitary_isHaarMeasure
  let _ : (haarProbUnitary ι).IsMulRightInvariant := haarProbUnitary_isMulRightInvariant
  -- Helper: diagonal phase unitary negating coordinate `x₀`.
  have hdiag : ∀ x₀ : ι, Matrix.diagonal (fun x : ι ↦ if x = x₀ then (-1 : ℂ) else 1) ∈
      Matrix.unitaryGroup ι ℂ := by
    intro x₀
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hx : i = x₀ <;> simp [hx]
    · simp [hij]
  -- Helper: permutation unitary for any `σ : Equiv.Perm ι`.
  let permMat (σ : Equiv.Perm ι) : Matrix ι ι ℂ := Matrix.of fun i j ↦ if σ j = i then 1 else 0
  have hperm : ∀ σ : Equiv.Perm ι, permMat σ ∈ Matrix.unitaryGroup ι ℂ := by
    intro σ
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h).symm
        simp [hij, hne]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ (σ i)) h
  -- Left- and right-invariance of `haarMomentOp ι 1` under any unitary `V`.
  have hleft : ∀ V : Matrix.unitaryGroup ι ℂ,
      momentKernel (V : Matrix ι ι ℂ) 1 * haarMomentOp ι 1 = haarMomentOp ι 1 := fun V ↦
    momentKernel_mul_haarMomentOp V 1
  have hright : ∀ V : Matrix.unitaryGroup ι ℂ,
      haarMomentOp ι 1 * momentKernel (V : Matrix ι ι ℂ) 1 = haarMomentOp ι 1 := fun V ↦
    haarMomentOp_mul_momentKernel V 1
  -- Step 1: Vanishing when `a ≠ b`.
  have hne_ab : a ≠ b → haarMomentOp ι 1 (a, b) (c, d) = 0 := by
    intro hab
    have h0 : a 0 ≠ b 0 := fun h ↦ hab (funext fun j ↦ by fin_cases j; exact h)
    let D : Matrix.unitaryGroup ι ℂ := ⟨Matrix.diagonal (fun x ↦ if x = a 0 then (-1 : ℂ) else 1),
      hdiag (a 0)⟩
    have heq := congrFun (congrFun (hleft D) (a, b)) (c, d)
    simp only [Matrix.mul_apply, momentKernel_apply, Fin.prod_univ_one] at heq
    rw [Finset.sum_eq_single (a, b)] at heq
    · have hDa : (D : Matrix ι ι ℂ) (a 0) (a 0) = -1 := by simp [D]
      have hDb : (D : Matrix ι ι ℂ) (b 0) (b 0) = 1 := by simp [D, Ne.symm h0]
      rw [hDa, hDb, star_one, mul_one, neg_one_mul] at heq
      exact CharZero.eq_neg_self_iff.mp heq.symm
    · rintro ⟨x, y⟩ _ hxy
      have hne' : x 0 ≠ a 0 ∨ y 0 ≠ b 0 := by
        by_contra hall; push Not at hall
        apply hxy; ext j <;> (fin_cases j; first | exact hall.1 | exact hall.2)
      rcases hne' with hx | hy
      · have : (D : Matrix ι ι ℂ) (a 0) (x 0) = 0 := by simp [D, Ne.symm hx]
        simp [this]
      · have : (D : Matrix ι ι ℂ) (b 0) (y 0) = 0 := by simp [D, Ne.symm hy]
        simp [this]
    · intro h; exact absurd (Finset.mem_univ (a, b)) h
  -- Step 2: Vanishing when `c ≠ d`.
  have hne_cd : c ≠ d → haarMomentOp ι 1 (a, b) (c, d) = 0 := by
    intro hcd
    have h0 : c 0 ≠ d 0 := fun h ↦ hcd (funext fun j ↦ by fin_cases j; exact h)
    let D : Matrix.unitaryGroup ι ℂ := ⟨Matrix.diagonal (fun x ↦ if x = c 0 then (-1 : ℂ) else 1),
      hdiag (c 0)⟩
    have heq := congrFun (congrFun (hright D) (a, b)) (c, d)
    simp only [Matrix.mul_apply, momentKernel_apply, Fin.prod_univ_one] at heq
    rw [Finset.sum_eq_single (c, d)] at heq
    · have hDc : (D : Matrix ι ι ℂ) (c 0) (c 0) = -1 := by simp [D]
      have hDd : (D : Matrix ι ι ℂ) (d 0) (d 0) = 1 := by simp [D, Ne.symm h0]
      rw [hDc, hDd, star_one, mul_one, mul_neg_one] at heq
      exact CharZero.eq_neg_self_iff.mp heq.symm
    · rintro ⟨x, y⟩ _ hxy
      have hne' : x 0 ≠ c 0 ∨ y 0 ≠ d 0 := by
        by_contra hall; push Not at hall
        apply hxy; ext j <;> (fin_cases j; first | exact hall.1 | exact hall.2)
      rcases hne' with hx | hy
      · have : (D : Matrix ι ι ℂ) (x 0) (c 0) = 0 := by simp [D, hx]
        simp [this]
      · have : (D : Matrix ι ι ℂ) (y 0) (d 0) = 0 := by simp [D, hy]
        simp [this]
    · intro h; exact absurd (Finset.mem_univ (c, d)) h
  -- Step 3: All diagonal entries `(a, a), (c, c)` are equal to `(Fintype.card ι : ℂ)⁻¹`.
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hconst : ∀ (a' c' : Fin 1 → ι),
        haarMomentOp ι 1 (a', a') (c', c') = haarMomentOp ι 1 (a, a) (c, c) := by
      intro a' c'
      let σ : Equiv.Perm ι := Equiv.swap (a' 0) (a 0)
      let τ : Equiv.Perm ι := Equiv.swap (c 0) (c' 0)
      have h1 : haarMomentOp ι 1 (a', a') (c, c) = haarMomentOp ι 1 (a, a) (c, c) := by
        let Pσ : Matrix.unitaryGroup ι ℂ := ⟨permMat σ, hperm σ⟩
        have heq := congrFun (congrFun (hleft Pσ) (a', a')) (c, c)
        simp only [Matrix.mul_apply, momentKernel_apply, Fin.prod_univ_one] at heq
        rw [Finset.sum_eq_single (a, a)] at heq
        · have hP : (Pσ : Matrix ι ι ℂ) (a' 0) (a 0) = 1 := by simp [Pσ, permMat, σ]
          simpa [hP] using heq.symm
        · rintro ⟨x, y⟩ _ hxy
          have hne' : x 0 ≠ a 0 ∨ y 0 ≠ a 0 := by
            by_contra hall; push Not at hall
            apply hxy; ext j <;> (fin_cases j; first | exact hall.1 | exact hall.2)
          rcases hne' with hx | hy
          · have hne_σ : σ (x 0) ≠ a' 0 := by
              intro hσ
              apply hx
              have : σ (a 0) = a' 0 := by simp [σ]
              exact σ.injective (hσ.trans this.symm)
            have : (Pσ : Matrix ι ι ℂ) (a' 0) (x 0) = 0 := by simp [Pσ, permMat, hne_σ]
            simp [this]
          · have hne_σ : σ (y 0) ≠ a' 0 := by
              intro hσ
              apply hy
              have : σ (a 0) = a' 0 := by simp [σ]
              exact σ.injective (hσ.trans this.symm)
            have : (Pσ : Matrix ι ι ℂ) (a' 0) (y 0) = 0 := by simp [Pσ, permMat, hne_σ]
            simp [this]
        · intro hm; exact absurd (Finset.mem_univ (a, a)) hm
      have h2 : haarMomentOp ι 1 (a', a') (c', c') = haarMomentOp ι 1 (a', a') (c, c) := by
        let Pτ : Matrix.unitaryGroup ι ℂ := ⟨permMat τ, hperm τ⟩
        have heq := congrFun (congrFun (hright Pτ) (a', a')) (c', c')
        simp only [Matrix.mul_apply, momentKernel_apply, Fin.prod_univ_one] at heq
        rw [Finset.sum_eq_single (c, c)] at heq
        · have hP : (Pτ : Matrix ι ι ℂ) (c 0) (c' 0) = 1 := by simp [Pτ, permMat, τ]
          simpa [hP] using heq.symm
        · rintro ⟨x, y⟩ _ hxy
          have hne' : x 0 ≠ c 0 ∨ y 0 ≠ c 0 := by
            by_contra hall; push Not at hall
            apply hxy; ext j <;> (fin_cases j; first | exact hall.1 | exact hall.2)
          rcases hne' with hx | hy
          · have hne_τ : τ (c' 0) ≠ x 0 := by
              intro hτ
              apply hx
              have : τ (c' 0) = c 0 := by simp [τ]
              exact hτ.symm.trans this
            have : (Pτ : Matrix ι ι ℂ) (x 0) (c' 0) = 0 := by simp [Pτ, permMat, hne_τ]
            simp [this]
          · have hne_τ : τ (c' 0) ≠ y 0 := by
              intro hτ
              apply hy
              have : τ (c' 0) = c 0 := by simp [τ]
              exact hτ.symm.trans this
            have : (Pτ : Matrix ι ι ℂ) (y 0) (c' 0) = 0 := by simp [Pτ, permMat, hne_τ]
            simp [this]
        · intro hm; exact absurd (Finset.mem_univ (c, c)) hm
      exact h2.trans h1
    have hsum : ∑ c' : Fin 1 → ι, haarMomentOp ι 1 (a, a) (c', c') = 1 := by
      simp only [haarMomentOp_eq_momentOp, momentOp_apply, momentKernel_apply, Fin.prod_univ_one]
      rw [← MeasureTheory.integral_finsetSum]
      · have hpt : ∀ U : Matrix.unitaryGroup ι ℂ,
            ∑ c' : Fin 1 → ι, (U : Matrix ι ι ℂ) (a 0) (c' 0) *
              star ((U : Matrix ι ι ℂ) (a 0) (c' 0)) = 1 := by
          intro U
          have hunit : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
            Matrix.mem_unitaryGroup_iff.mp U.2
          have hdiag_u := congrFun (congrFun hunit (a 0)) (a 0)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag_u
          rw [← hdiag_u]
          exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun _ ↦ rfl)
        simp_rw [hpt]
        simp
      · intro c' _
        have hcont : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
            momentKernel (U : Matrix ι ι ℂ) 1 (a, a) (c', c')) :=
          ((continuous_apply (c', c')).comp (continuous_apply (a, a))).comp
            (continuous_momentKernel_unitary 1)
        simpa [momentKernel_apply, Fin.prod_univ_one] using
          hcont.integrable_of_hasCompactSupport (μ := haarProbUnitary ι)
            (HasCompactSupport.of_compactSpace _)
    have hsum' : ∑ c' : Fin 1 → ι, haarMomentOp ι 1 (a, a) (c', c') =
        (Fintype.card ι : ℂ) * haarMomentOp ι 1 (a, a) (c, c) := by
      calc
        ∑ c' : Fin 1 → ι, haarMomentOp ι 1 (a, a) (c', c')
          = ∑ _c' : Fin 1 → ι, haarMomentOp ι 1 (a, a) (c, c) :=
            Finset.sum_congr rfl fun c' _ ↦ hconst a c'
        _ = (Fintype.card ι : ℂ) * haarMomentOp ι 1 (a, a) (c, c) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have heq : (Fintype.card ι : ℂ) * haarMomentOp ι 1 (a, a) (c, c) = 1 := hsum'.symm.trans hsum
    calc
      haarMomentOp ι 1 (a, a) (c, c)
        = (Fintype.card ι : ℂ)⁻¹ * ((Fintype.card ι : ℂ) * haarMomentOp ι 1 (a, a) (c, c)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
      _ = (Fintype.card ι : ℂ)⁻¹ := by rw [heq, mul_one]
  · by_cases hab : a = b
    · exact hne_cd (fun hcd ↦ h ⟨hab, hcd⟩)
    · exact hne_ab hab

/-- Exact `t = 1` depolarizing projection `P_A` acting on a site subset `A : Finset S` of an
`S`-qudit system (local dimension `d`). -/
noncomputable def depol1 {S : Type*} [Fintype S] [DecidableEq S] (d : ℕ) (A : Finset S) :
    Matrix ((Fin 1 → S → Fin d) × (Fin 1 → S → Fin d))
      ((Fin 1 → S → Fin d) × (Fin 1 → S → Fin d)) ℂ :=
  Matrix.of fun p q ↦
    if (∀ s ∈ A, p.1 0 s = p.2 0 s ∧ q.1 0 s = q.2 0 s) ∧
       (∀ s ∉ A, p.1 0 s = q.1 0 s ∧ p.2 0 s = q.2 0 s) then
      (((d : ℂ) ^ A.card))⁻¹
    else 0

lemma depol1_apply {S : Type*} [Fintype S] [DecidableEq S] (d : ℕ) (A : Finset S)
    (p q : (Fin 1 → S → Fin d) × (Fin 1 → S → Fin d)) :
    depol1 d A p q =
      if (∀ s ∈ A, p.1 0 s = p.2 0 s ∧ q.1 0 s = q.2 0 s) ∧
         (∀ s ∉ A, p.1 0 s = q.1 0 s ∧ p.2 0 s = q.2 0 s) then
        (((d : ℂ) ^ A.card))⁻¹
      else 0 := by
  rfl

lemma depol1_empty {S : Type*} [Fintype S] [DecidableEq S] (d : ℕ) :
    depol1 d (∅ : Finset S) = 1 := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [depol1, Matrix.of_apply, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    not_false_eq_true, true_and, Finset.card_empty, pow_zero, inv_one, Matrix.one_apply]
  have hiff : (∀ s : S, a 0 s = c 0 s ∧ b 0 s = e 0 s) ↔ (a, b) = (c, e) := by
    constructor
    · intro h
      refine Prod.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
      · fin_cases j; exact (h s).1
      · fin_cases j; exact (h s).2
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      intro s
      exact ⟨rfl, rfl⟩
  by_cases h : ∀ s : S, a 0 s = c 0 s ∧ b 0 s = e 0 s
  · simp [h, hiff.mp h]
  · have h' : (a, b) ≠ (c, e) := fun heq ↦ h (hiff.mpr heq)
    simp [h, h']

lemma depol1_univ {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ} (hd : 1 ≤ d) :
    depol1 d (Finset.univ : Finset S) = haarMomentOp (S → Fin d) 1 := by
  have : Nonempty (S → Fin d) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  ext ⟨a, b⟩ ⟨c, e⟩
  rw [haarMomentOp_one_apply]
  simp only [depol1, Matrix.of_apply, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, and_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hiff : (∀ s : S, a 0 s = b 0 s ∧ c 0 s = e 0 s) ↔ a = b ∧ c = e := by
    constructor
    · intro h
      exact ⟨funext fun j ↦ funext fun s ↦ by fin_cases j; exact (h s).1,
        funext fun j ↦ funext fun s ↦ by fin_cases j; exact (h s).2⟩
    · rintro ⟨rfl, rfl⟩ s; exact ⟨rfl, rfl⟩
  by_cases h : ∀ s : S, a 0 s = b 0 s ∧ c 0 s = e 0 s
  · simp [hiff.mp h]
  · have h' : ¬(a = b ∧ c = e) := fun heq ↦ h (hiff.mpr heq)
    simp [h, h']

lemma momentOp_embedMeasure_haar_one {S κ : Type*} [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] (e : κ ↪ S) {d : ℕ} (hd : 1 ≤ d) :
    momentOp (embedMeasure e (haarProbUnitary (κ → Fin d))) 1 =
      depol1 d (Finset.univ.image e) := by
  have : Nonempty (κ → Fin d) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hre := momentOp_embedMeasure_reindex e (haarProbUnitary (κ → Fin d)) 1
  ext ⟨a, b⟩ ⟨c, f⟩
  have hpt := congrFun (congrFun hre (splitMomentEquiv e d 1 (a, b)))
    (splitMomentEquiv e d 1 (c, f))
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    ← haarMomentOp_eq_momentOp] at hpt
  rw [hpt]
  simp only [depol1, Matrix.of_apply, Finset.card_image_of_injective _ e.injective,
    Finset.card_univ]
  have h1 : (splitMomentEquiv e d 1 (a, b)).1.1 = (splitMomentEquiv e d 1 (a, b)).1.2 ∧
      (splitMomentEquiv e d 1 (c, f)).1.1 = (splitMomentEquiv e d 1 (c, f)).1.2 ↔
      ∀ s ∈ Finset.univ.image e, a 0 s = b 0 s ∧ c 0 s = f 0 s := by
    constructor
    · rintro ⟨h1, h2⟩ s hs
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
      have hk1 := congrFun (congrFun h1 0) k
      have hk2 := congrFun (congrFun h2 0) k
      simp only [splitMomentEquiv_apply_fst_fst, splitMomentEquiv_apply_fst_snd] at hk1 hk2
      exact ⟨hk1, hk2⟩
    · intro h
      refine ⟨funext fun j ↦ funext fun k ↦ ?_, funext fun j ↦ funext fun k ↦ ?_⟩
      · fin_cases j
        simp only [splitMomentEquiv_apply_fst_fst, splitMomentEquiv_apply_fst_snd]
        exact (h (e k) (Finset.mem_image_of_mem e (Finset.mem_univ k))).1
      · fin_cases j
        simp only [splitMomentEquiv_apply_fst_fst, splitMomentEquiv_apply_fst_snd]
        exact (h (e k) (Finset.mem_image_of_mem e (Finset.mem_univ k))).2
  have h2 : (splitMomentEquiv e d 1 (a, b)).2 = (splitMomentEquiv e d 1 (c, f)).2 ↔
      ∀ s ∉ Finset.univ.image e, a 0 s = c 0 s ∧ b 0 s = f 0 s := by
    constructor
    · intro heq s hs
      have hk1 := congrFun (congrFun (congrArg Prod.fst heq) 0) ⟨s, hs⟩
      have hk2 := congrFun (congrFun (congrArg Prod.snd heq) 0) ⟨s, hs⟩
      simp only [splitMomentEquiv_apply_snd_fst, splitMomentEquiv_apply_snd_snd] at hk1 hk2
      exact ⟨hk1, hk2⟩
    · intro h
      refine Prod.ext (funext fun j ↦ funext fun ⟨s, hs⟩ ↦ ?_)
        (funext fun j ↦ funext fun ⟨s, hs⟩ ↦ ?_)
      · fin_cases j
        simp only [splitMomentEquiv_apply_snd_fst]
        exact (h s hs).1
      · fin_cases j
        simp only [splitMomentEquiv_apply_snd_snd]
        exact (h s hs).2
  change haarMomentOp (κ → Fin d) 1 (splitMomentEquiv e d 1 (a, b)).1
      (splitMomentEquiv e d 1 (c, f)).1 *
      (1 : Matrix _ _ ℂ) (splitMomentEquiv e d 1 (a, b)).2
        (splitMomentEquiv e d 1 (c, f)).2 = _
  rw [haarMomentOp_one_apply, Matrix.one_apply]
  simp only [Fintype.card_fun, Fintype.card_fin]
  split_ifs with ha hb hc hc <;> simp_all

/-- Exact semigroup law for `t = 1` depolarizing projections on arbitrary (possibly overlapping)
site subsets: `P_A P_B = P_{A \cup B}`. -/
lemma depol1_mul {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ} (hd : 1 ≤ d)
    (A B : Finset S) :
    depol1 d A * depol1 d B = depol1 d (A ∪ B) := by
  ext ⟨a, b⟩ ⟨c, f⟩
  simp only [Matrix.mul_apply, depol1, Matrix.of_apply]
  have hcond : ∀ x y : Fin 1 → S → Fin d,
      (((∀ s ∈ A, a 0 s = b 0 s ∧ x 0 s = y 0 s) ∧ (∀ s ∉ A, a 0 s = x 0 s ∧ b 0 s = y 0 s)) ∧
       ((∀ s ∈ B, x 0 s = y 0 s ∧ c 0 s = f 0 s) ∧ (∀ s ∉ B, x 0 s = c 0 s ∧ y 0 s = f 0 s))) ↔
      (((∀ s ∈ A ∪ B, a 0 s = b 0 s ∧ c 0 s = f 0 s) ∧
        (∀ s ∉ A ∪ B, a 0 s = c 0 s ∧ b 0 s = f 0 s)) ∧
       (∀ s ∈ A ∩ B, x 0 s = y 0 s) ∧
       (∀ s ∈ A \ B, x 0 s = c 0 s ∧ y 0 s = c 0 s) ∧
       (∀ s ∉ A, x 0 s = a 0 s ∧ y 0 s = b 0 s)) := by
    intro x y
    constructor
    · rintro ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_union.mp hs with hsA | hsB
        · by_cases hsB' : s ∈ B
          · exact ⟨(hA1 s hsA).1, (hB1 s hsB').2⟩
          · have hx := hB2 s hsB'
            have hxy := (hA1 s hsA).2
            exact ⟨(hA1 s hsA).1, hx.1.symm.trans (hxy.trans hx.2)⟩
        · by_cases hsA' : s ∈ A
          · exact ⟨(hA1 s hsA').1, (hB1 s hsB).2⟩
          · have hx := hA2 s hsA'
            have hxy := (hB1 s hsB).1
            exact ⟨hx.1.trans (hxy.trans hx.2.symm), (hB1 s hsB).2⟩
      · intro s hs
        have hsA : s ∉ A := fun h ↦ hs (Finset.mem_union_left B h)
        have hsB : s ∉ B := fun h ↦ hs (Finset.mem_union_right A h)
        exact ⟨(hA2 s hsA).1.trans (hB2 s hsB).1, (hA2 s hsA).2.trans (hB2 s hsB).2⟩
      · intro s hs
        exact (hA1 s (Finset.mem_inter.mp hs).1).2
      · intro s hs
        have hsA := (Finset.mem_sdiff.mp hs).1
        have hsB := (Finset.mem_sdiff.mp hs).2
        exact ⟨(hB2 s hsB).1, (hA1 s hsA).2.symm.trans (hB2 s hsB).1⟩
      · intro s hsA
        exact ⟨(hA2 s hsA).1.symm, (hA2 s hsA).2.symm⟩
    · rintro ⟨⟨hU1, hU2⟩, hI, hD, hNA⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro s hsA
        refine ⟨(hU1 s (Finset.mem_union_left B hsA)).1, ?_⟩
        by_cases hsB : s ∈ B
        · exact hI s (Finset.mem_inter.mpr ⟨hsA, hsB⟩)
        · have := hD s (Finset.mem_sdiff.mpr ⟨hsA, hsB⟩)
          exact this.1.trans this.2.symm
      · intro s hsA
        exact ⟨(hNA s hsA).1.symm, (hNA s hsA).2.symm⟩
      · intro s hsB
        refine ⟨?_, (hU1 s (Finset.mem_union_right A hsB)).2⟩
        by_cases hsA : s ∈ A
        · exact hI s (Finset.mem_inter.mpr ⟨hsA, hsB⟩)
        · have h1 := hNA s hsA
          have h2 := (hU1 s (Finset.mem_union_right A hsB)).1
          exact h1.1.trans (h2.trans h1.2.symm)
      · intro s hsB
        by_cases hsA : s ∈ A
        · have h1 := hD s (Finset.mem_sdiff.mpr ⟨hsA, hsB⟩)
          have h2 := (hU1 s (Finset.mem_union_left B hsA)).2
          exact ⟨h1.1, h1.2.trans h2⟩
        · have h1 := hNA s hsA
          have h2 := hU2 s fun h ↦ by
            rcases Finset.mem_union.mp h with h' | h' <;> contradiction
          exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  split_ifs with hU
  · -- Count valid intermediate pairs (x, y): exactly d ^ (A ∩ B).card choices.
    let valid : Finset ((Fin 1 → S → Fin d) × (Fin 1 → S → Fin d)) :=
      Finset.univ.filter fun xy ↦
        (∀ s ∈ A ∩ B, xy.1 0 s = xy.2 0 s) ∧
        (∀ s ∈ A \ B, xy.1 0 s = c 0 s ∧ xy.2 0 s = c 0 s) ∧
        (∀ s ∉ A, xy.1 0 s = a 0 s ∧ xy.2 0 s = b 0 s)
    have hsum_eq :
        ∑ xy : (Fin 1 → S → Fin d) × (Fin 1 → S → Fin d),
          (if (∀ s ∈ A, a 0 s = b 0 s ∧ xy.1 0 s = xy.2 0 s) ∧
              (∀ s ∉ A, a 0 s = xy.1 0 s ∧ b 0 s = xy.2 0 s) then
            ((d : ℂ) ^ A.card)⁻¹ else 0) *
          (if (∀ s ∈ B, xy.1 0 s = xy.2 0 s ∧ c 0 s = f 0 s) ∧
              (∀ s ∉ B, xy.1 0 s = c 0 s ∧ xy.2 0 s = f 0 s) then
            ((d : ℂ) ^ B.card)⁻¹ else 0) =
        (valid.card : ℂ) * (((d : ℂ) ^ A.card)⁻¹ * ((d : ℂ) ^ B.card)⁻¹) := by
      have hterm : ∀ xy : (Fin 1 → S → Fin d) × (Fin 1 → S → Fin d),
          (if (∀ s ∈ A, a 0 s = b 0 s ∧ xy.1 0 s = xy.2 0 s) ∧
              (∀ s ∉ A, a 0 s = xy.1 0 s ∧ b 0 s = xy.2 0 s) then
            ((d : ℂ) ^ A.card)⁻¹ else 0) *
          (if (∀ s ∈ B, xy.1 0 s = xy.2 0 s ∧ c 0 s = f 0 s) ∧
              (∀ s ∉ B, xy.1 0 s = c 0 s ∧ xy.2 0 s = f 0 s) then
            ((d : ℂ) ^ B.card)⁻¹ else 0) =
          if xy ∈ valid then ((d : ℂ) ^ A.card)⁻¹ * ((d : ℂ) ^ B.card)⁻¹ else 0 := by
        intro xy
        have hmem : xy ∈ valid ↔
            (((∀ s ∈ A, a 0 s = b 0 s ∧ xy.1 0 s = xy.2 0 s) ∧
              (∀ s ∉ A, a 0 s = xy.1 0 s ∧ b 0 s = xy.2 0 s)) ∧
             ((∀ s ∈ B, xy.1 0 s = xy.2 0 s ∧ c 0 s = f 0 s) ∧
              (∀ s ∉ B, xy.1 0 s = c 0 s ∧ xy.2 0 s = f 0 s))) := by
          rw [hcond xy.1 xy.2]
          simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨hU, h⟩, fun h ↦ h.2⟩
        split_ifs
        all_goals first
          | rfl
          | exact mul_zero _
          | exact zero_mul _
          | exact absurd (hmem.mpr ⟨‹_›, ‹_›⟩) ‹_›
          | exact absurd (hmem.mp ‹_›).1 ‹_›
          | exact absurd (hmem.mp ‹_›).2 ‹_›
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hcard : valid.card = d ^ (A ∩ B).card := by
      let eValid : ((A ∩ B : Finset S) → Fin d) ≃ {xy // xy ∈ valid} :=
        { toFun := fun g ↦
            ⟨(fun _ s ↦ if hs : s ∈ A ∩ B then g ⟨s, hs⟩
                else if s ∈ A \ B then c 0 s else a 0 s,
              fun _ s ↦ if hs : s ∈ A ∩ B then g ⟨s, hs⟩
                else if s ∈ A \ B then c 0 s else b 0 s), by
              simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun s hs ↦ by simp [hs], fun s hs ↦ ?_, fun s hs ↦ ?_⟩
              · have hni : s ∉ A ∩ B :=
                  fun h ↦ (Finset.mem_sdiff.mp hs).2 (Finset.mem_inter.mp h).2
                simp [hni, hs]
              · have hni : s ∉ A ∩ B := fun h ↦ hs (Finset.mem_inter.mp h).1
                have hnd : s ∉ A \ B := fun h ↦ hs (Finset.mem_sdiff.mp h).1
                simp [hni, hnd]⟩
          invFun := fun ⟨xy, _⟩ s ↦ xy.1 0 s.1
          left_inv := fun g ↦ funext fun ⟨s, hs⟩ ↦ by simp [hs]
          right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
            simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
            refine Subtype.ext (Prod.ext (funext fun j ↦ funext fun s ↦ ?_)
              (funext fun j ↦ funext fun s ↦ ?_))
            · fin_cases j
              by_cases h1 : s ∈ A ∩ B
              · simp [h1]
              · by_cases h2 : s ∈ A \ B
                · simp [h1, h2, (hxy.2.1 s h2).1]
                · have hsA : s ∉ A := by
                    intro hsA
                    by_cases hsB : s ∈ B
                    · exact h1 (Finset.mem_inter.mpr ⟨hsA, hsB⟩)
                    · exact h2 (Finset.mem_sdiff.mpr ⟨hsA, hsB⟩)
                  simp [h1, h2, (hxy.2.2 s hsA).1]
            · fin_cases j
              by_cases h1 : s ∈ A ∩ B
              · simp [h1, hxy.1 s h1]
              · by_cases h2 : s ∈ A \ B
                · simp [h1, h2, (hxy.2.1 s h2).2]
                · have hsA : s ∉ A := by
                    intro hsA
                    by_cases hsB : s ∈ B
                    · exact h1 (Finset.mem_inter.mpr ⟨hsA, hsB⟩)
                    · exact h2 (Finset.mem_sdiff.mpr ⟨hsA, hsB⟩)
                  simp [h1, h2, (hxy.2.2 s hsA).2] }
      have h1 := Fintype.card_congr eValid
      simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at h1
      exact h1.symm
    rw [hcard]
    have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hcard_union := Finset.card_union_add_card_inter A B
    have hpow : (d : ℂ) ^ (A ∪ B).card * (d : ℂ) ^ (A ∩ B).card =
        (d : ℂ) ^ A.card * (d : ℂ) ^ B.card := by
      rw [← pow_add, ← pow_add, hcard_union]
    push_cast
    have hA_ne : (d : ℂ) ^ A.card ≠ 0 := pow_ne_zero _ hdne
    have hB_ne : (d : ℂ) ^ B.card ≠ 0 := pow_ne_zero _ hdne
    have hU_ne : (d : ℂ) ^ (A ∪ B).card ≠ 0 := pow_ne_zero _ hdne
    field_simp [hA_ne, hB_ne, hU_ne]
    exact (mul_comm _ _).trans hpow
  · refine Finset.sum_eq_zero fun xy _ ↦ ?_
    by_cases h1 : (∀ s ∈ A, a 0 s = b 0 s ∧ xy.1 0 s = xy.2 0 s) ∧
        (∀ s ∉ A, a 0 s = xy.1 0 s ∧ b 0 s = xy.2 0 s)
    · by_cases h2 : (∀ s ∈ B, xy.1 0 s = xy.2 0 s ∧ c 0 s = f 0 s) ∧
          (∀ s ∉ B, xy.1 0 s = c 0 s ∧ xy.2 0 s = f 0 s)
      · exact absurd ((hcond xy.1 xy.2).mp ⟨h1, h2⟩).1 hU
      · simp [h2]
    · simp [h1]

/-- Any sequence of local Haar unitaries on subsystems `gates` has `t = 1` moment operator equal to
the depolarizing projection `depol1` on the union of all gate supports. -/
lemma momentOp_listMconv_haar_one_eq_depol1 {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (hd : 1 ≤ d) (gates : List (PlacedEnsemble S d k)) :
    momentOp (listMconv (gates.map fun g ↦ embedMeasure g.emb (haarProbUnitary _))) 1 =
      depol1 d (gates.foldr (fun g acc ↦ Finset.univ.image g.emb ∪ acc) ∅) := by
  induction gates with
  | nil =>
    simp [listMconv_nil, momentOp_dirac_one, depol1_empty]
  | cons g rest ih =>
    let _ : IsProbabilityMeasure (haarProbUnitary (Fin k → Fin d)) :=
      haarProbUnitary_isProbabilityMeasure
    have h1 : IsProbabilityMeasure (embedMeasure g.emb (haarProbUnitary (Fin k → Fin d))) :=
      isProbabilityMeasure_embedMeasure g.emb (haarProbUnitary (Fin k → Fin d))
    have h2 : IsProbabilityMeasure
        (listMconv (rest.map fun x ↦ embedMeasure x.emb (haarProbUnitary (Fin k → Fin d)))) := by
      refine isProbabilityMeasure_listMconv fun μ hμ ↦ ?_
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hμ
      exact isProbabilityMeasure_embedMeasure x.emb (haarProbUnitary (Fin k → Fin d))
    rw [List.map_cons, listMconv_cons, momentOp_mconv, momentOp_embedMeasure_haar_one g.emb hd,
      ih, List.foldr_cons, depol1_mul hd]

/-- **Exact `t = 1` Haar patchwork gluing**: for every `m \ge 2`, `\xi \ge 1`, and `d \ge 1`, the
exact-Haar 1D patchwork circuit on `m * \xi` qudits is an **exact** unitary `1`-design
(`M_{\mathrm{pw}^{\mathrm{H}}}^{(1)} = M_{\mathrm{Haar}}^{(1)}`, relative error `0`). -/
theorem patchworkHaarEnsemble_exact_one_design {m ξ d : ℕ} (hm : 2 ≤ m) (hξ : 1 ≤ ξ)
    (hd : 1 ≤ d) :
    IsRelativeApproxUnitaryDesign (patchworkHaarEnsemble m ξ d) 1 0 := by
  let ν0 : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ) :=
    fun _ ↦ haarProbUnitary (Fin (2 * ξ) → Fin d)
  have hmom : momentOp (patchworkHaarEnsemble m ξ d) 1 = haarMomentOp (Fin (m * ξ) → Fin d) 1 := by
    rw [patchworkHaarEnsemble, patchworkEnsemble]
    have h1 := momentOp_listMconv_haar_one_eq_depol1 hd
      (patchworkLayer2 ν0 ++ patchworkLayer1 ν0)
    have hmap : ((patchworkLayer2 ν0 ++ patchworkLayer1 ν0).map fun g ↦ embedMeasure g.emb g.dist) =
        ((patchworkLayer2 ν0 ++ patchworkLayer1 ν0).map
          fun g ↦ embedMeasure g.emb (haarProbUnitary (Fin (2 * ξ) → Fin d))) := by
      simp [patchworkLayer1, patchworkLayer2, ν0, List.map_append, List.map_map, Function.comp_def]
    rw [hmap, h1, ← depol1_univ (S := Fin (m * ξ)) hd]
    congr 1
    ext s
    simp only [Finset.mem_univ, iff_true]
    have hmem_fold : ∀ {L : List (PlacedEnsemble (Fin (m * ξ)) d (2 * ξ))},
        (∃ g ∈ L, s ∈ Finset.univ.image g.emb) →
        s ∈ L.foldr (fun g acc ↦ Finset.univ.image g.emb ∪ acc) ∅ := by
      intro L h
      induction L with
      | nil => obtain ⟨_, hg, _⟩ := h; cases hg
      | cons g rest ih =>
        rw [List.foldr_cons, Finset.mem_union]
        obtain ⟨g₀, hg₀, hs⟩ := h
        rcases List.mem_cons.mp hg₀ with rfl | htail
        · exact Or.inl hs
        · exact Or.inr (ih ⟨g₀, htail, hs⟩)
    apply hmem_fold
    -- Every site `s : Fin (m * ξ)` lies in block `q = s.1 / ξ < m`.
    set q := s.1 / ξ
    have hq_lt : q < m := Nat.div_lt_of_lt_mul (by have hs := s.2; nlinarith)
    have hrem_lt : s.1 % ξ < ξ := Nat.mod_lt s.1 (by omega)
    have hdiv_eq : q * ξ + s.1 % ξ = s.1 := by
      have hdm := Nat.div_add_mod s.1 ξ
      dsimp only [q]
      rw [mul_comm]
      exact hdm
    by_cases hlast : q = m - 1
    · -- Covered by the last patch `j = m - 2`: even (Layer 1) if `m` is even, odd (Layer 2)
      -- if `m` is odd.
      rcases Nat.even_or_odd' (m - 2) with ⟨r, hr | hr⟩
      · have hr_lt : r < m / 2 := by omega
        refine ⟨⟨patchEmb m ξ ⟨2 * r, by omega⟩, ν0 ⟨2 * r, by omega⟩⟩, ?_, ?_⟩
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨r, hr_lt⟩, List.mem_finRange _, rfl⟩)
        · refine Finset.mem_image.mpr ⟨⟨ξ + s.1 % ξ, by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          rw [patchEmb_apply]
          dsimp only
          have h2r : 2 * r + 1 = q := by omega
          nlinarith
      · have hr_lt : r < (m - 1) / 2 := by omega
        refine ⟨⟨patchEmb m ξ ⟨2 * r + 1, by omega⟩, ν0 ⟨2 * r + 1, by omega⟩⟩, ?_, ?_⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨r, hr_lt⟩, List.mem_finRange _, rfl⟩)
        · refine Finset.mem_image.mpr ⟨⟨ξ + s.1 % ξ, by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          rw [patchEmb_apply]
          dsimp only
          have h2r : (2 * r + 1) + 1 = q := by omega
          nlinarith
    · -- Covered by patch `j = q < m - 1` at offset `s.1 % ξ < 2 * ξ`.
      rcases Nat.even_or_odd' q with ⟨r, hr | hr⟩
      · have hr_lt : r < m / 2 := by omega
        refine ⟨⟨patchEmb m ξ ⟨2 * r, by omega⟩, ν0 ⟨2 * r, by omega⟩⟩, ?_, ?_⟩
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨r, hr_lt⟩, List.mem_finRange _, rfl⟩)
        · refine Finset.mem_image.mpr ⟨⟨s.1 % ξ, by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          rw [patchEmb_apply]
          dsimp only
          nlinarith
      · have hr_lt : r < (m - 1) / 2 := by omega
        refine ⟨⟨patchEmb m ξ ⟨2 * r + 1, by omega⟩, ν0 ⟨2 * r + 1, by omega⟩⟩, ?_, ?_⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨r, hr_lt⟩, List.mem_finRange _, rfl⟩)
        · refine Finset.mem_image.mpr ⟨⟨s.1 % ξ, by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          rw [patchEmb_apply]
          dsimp only
          nlinarith
  have hchoi : choiMatrix (patchworkHaarEnsemble m ξ d) 1 =
      choiMatrix (haarProbUnitary (Fin (m * ξ) → Fin d)) 1 := by
    ext p q
    simp only [choiMatrix_apply, hmom, haarMomentOp_eq_momentOp]
  rw [isRelativeApproxUnitaryDesign_iff]
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp [hchoi]

/-- Unconditional `t = 1` non-Haar patchwork design theorem (no external Haar-patchwork assumption
needed): if every `2 * \xi`-qudit patch on `m * \xi` qudits (`m \ge 2`, `\xi \ge 1`, `d \ge 1`) is
a relative-error `\delta`-approximate `1`-design (`0 \le \delta \le 1`), then the global non-Haar
patchwork circuit is a relative-error `((1 + \delta)^{m-1} - 1)`-approximate unitary `1`-design. -/
theorem patchwork_one_design_unconditional {m ξ d : ℕ} (hm : 2 ≤ m) (hξ : 1 ≤ ξ) (hd : 1 ≤ d)
    (ν_patch : Fin (m - 1) → Measure (Matrix.unitaryGroup (Fin (2 * ξ) → Fin d) ℂ))
    (hprob : ∀ j, IsProbabilityMeasure (ν_patch j))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hrel : ∀ j, IsRelativeApproxUnitaryDesign (ν_patch j) 1 δ) :
    IsRelativeApproxUnitaryDesign (patchworkEnsemble ν_patch) 1 ((1 + δ) ^ (m - 1) - 1) := by
  have hbase := patchwork_relativeApproxDesign_of_haar (by omega) ν_patch hprob 1 hδ0
    hδ1 (patchworkHaarEnsemble_exact_one_design hm hξ hd) hrel
  refine hbase.mono ?_
  have hle : 1 - (1 - δ) ^ (m - 1) ≤ (1 + δ) ^ (m - 1) - 1 := by
    have hsum : ∀ k : ℕ, 2 ≤ (1 + δ) ^ k + (1 - δ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have h1 : (1 - δ) ^ k ≤ (1 + δ) ^ k := pow_le_pow_left₀ (sub_nonneg.mpr hδ1) (by linarith) k
        rw [pow_succ, pow_succ]
        nlinarith
    linarith [hsum (m - 1)]
  simpa using hle

end ExactOneDesignGluing

end Papers.arxiv_2504_07390
