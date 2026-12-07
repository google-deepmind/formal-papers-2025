module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.CliffordPinGroups

/-!
# Orthochronous Spin Group `Spin(V, g)^+`, `K`-Unitarity, and Adjoint Spinors

Formalization of the orthochronous spin group results in Section 3.3 of Gaston Nieuviarts,
*Emergence of Lorentz symmetry from an almost-commutative twisted spectral triple*
(`arXiv:2502.18105v3`), under standard Lean axioms:

1. Orthochronous spin lists `IsOrthochronousSpinList` and group `Spin(V, g)^+`
   (`orthochronousSpinGroup`), with inclusions into `Pin(V, g)` and `P(V, g)`.
2. Agreement of `tad_x` and `ad_x` on `Spin(V, g)` (`L1376`) and orientation-preserving reflection
   behavior on `V⁺ ⊕ V⁻` (`L1378–1390`).
3. Exact inverse identity `x⁻¹ = ρ(x†)` (`\label{EqformSpin}`, `L1397`), `K`-unitarity and Krein
   invariance of `Spin(V, g)^+` (`L1401`), `K`-self-adjointness `v^{†_K} = v` and `Spin(V, g)^+`-
   invariance (`\label{RelVadj}`, `L1404–1406`).
4. Dirac-adjoint spinors `ψ̄ := ψ† K` (`L1411–1413`), `K`-unitary invariance of `ψ̄ φ`, and
   self-adjointness symmetry identities `K = K† = (K̄)ᵀ = ε' Kᵀ = ε' K̄` (`L1434`).

## Main declarations

* `Papers.arxiv_2502_18105.IsOrthochronousSpinList`
* `Papers.arxiv_2502_18105.orthochronousSpinGroup`
* `Papers.arxiv_2502_18105.orthochronousSpin_inv_eq_twist_conjTranspose`
* `Papers.arxiv_2502_18105.orthochronousSpin_isKUnitary`
* `Papers.arxiv_2502_18105.realVec_kSelfAdjoint`
* `Papers.arxiv_2502_18105.adjointSpinor`
* `Papers.arxiv_2502_18105.fundamentalTwist_conj_transpose_eq`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §3.3 (`L1371–1436`, `Spin(V,g)^+`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open Complex Matrix
open scoped InnerProductSpace ComplexStarModule Matrix TensorProduct

namespace Papers.arxiv_2502_18105

/-! ### Orthochronous Spin Group `Spin(V, g)^+`, `K`-Unitarity, and Adjoint Spinors -/

section OrthochronousSpin

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Predicate on a list `l` of vectors specifying an element of `Spin(V, g)^+`: each vector lies
on the unit sphere `S`, the list length `k` is even, and the negative-metric count `q(l)` is even
(`L1392`). -/
@[expose] def IsOrthochronousSpinList (g : LinearMap.BilinForm ℝ V) (l : List V) : Prop :=
  (∀ v ∈ l, v ∈ cliffordUnitSphere g) ∧ Even l.length ∧ Even (negNormCount g l)

/-- Definitional characterization of `IsOrthochronousSpinList`. -/
theorem isOrthochronousSpinList_iff (g : LinearMap.BilinForm ℝ V) (l : List V) :
    IsOrthochronousSpinList g l ↔
      (∀ v ∈ l, v ∈ cliffordUnitSphere g) ∧ Even l.length ∧ Even (negNormCount g l) :=
  Iff.rfl

/-- Orthochronous spin group `Spin(V, g)^+` in
`CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)ˣ`. -/
@[expose] def orthochronousSpinGroup (g : LinearMap.BilinForm ℝ V) :
    Subgroup (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ where
  carrier := {u | ∃ l : List V, IsOrthochronousSpinList g l ∧
    (u : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
      (l.map (realVec (bilinQuadForm g))).prod}
  mul_mem' := by
    rintro u₁ u₂ ⟨l₁, ⟨hs₁, hlen₁, hq₁⟩, hu₁⟩ ⟨l₂, ⟨hs₂, hlen₂, hq₂⟩, hu₂⟩
    refine ⟨l₁ ++ l₂, ⟨fun v hv ↦ ?_, ?_, ?_⟩, ?_⟩
    · rcases List.mem_append.mp hv with hv | hv
      · exact hs₁ v hv
      · exact hs₂ v hv
    · rw [List.length_append]; exact hlen₁.add hlen₂
    · rw [negNormCount_append]; exact hq₁.add hq₂
    · rw [Units.val_mul, hu₁, hu₂, List.map_append, List.prod_append]
  one_mem' := ⟨[], ⟨fun _ h ↦ absurd h List.not_mem_nil, Even.zero, Even.zero⟩, by simp⟩
  inv_mem' := by
    rintro u ⟨l, ⟨hs, hlen, hq⟩, hu⟩
    let l_inv : List V := l.reverse.map fun v ↦ g v v • v
    refine ⟨l_inv, ⟨fun w hw ↦ ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have hv_rev := List.mem_reverse.mp hv
      rcases hs v hv_rev with h1 | hneg
      · left
        rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, h1]
        norm_num
      · right
        rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, hneg]
        norm_num
    · simpa [l_inv] using hlen
    · have hrev_q : negNormCount g l_inv = negNormCount g l := by
        have hinvol : ∀ v : V, v ∈ cliffordUnitSphere g →
            (g (g v v • v) (g v v • v) < 0 ↔ g v v < 0) := fun v hv ↦ by
          rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul]
          rcases hv with h1 | hn1
          · simp [h1]
          · simp [hn1]
        have hflt : ∀ r : List V, (∀ v ∈ r, v ∈ cliffordUnitSphere g) →
            negNormCount g (r.map fun v ↦ g v v • v) = negNormCount g r := by
          intro r hr
          induction r with
          | nil => rfl
          | cons v r ih =>
            simp only [List.map_cons, negNormCount_cons]
            rw [ih fun w hw ↦ hr w (List.mem_cons_of_mem v hw)]
            simp only [hinvol v (hr v (List.mem_cons_self ..))]
        have hfl := hflt l.reverse fun v hv ↦ hs v (List.mem_reverse.mp hv)
        exact hfl.trans (negNormCount_reverse g l)
      rw [hrev_q]; exact hq
    · have hu_eq : u = unitProdOfList g l fun v hv ↦
          ne_zero_of_mem_cliffordUnitSphere (hs v hv) := Units.ext (by
        rw [coe_unitProdOfList]; exact hu)
      rw [hu_eq, coe_inv_unitProdOfList]
      clear hu_eq hu hlen hq
      have hprod_eq : ∀ (m : List V), (∀ v ∈ m, v ∈ cliffordUnitSphere g) →
          ((m.map fun v ↦ (g v v)⁻¹).prod : ℂ) •
            (m.reverse.map (realVec (bilinQuadForm g))).prod =
          ((m.reverse.map fun v ↦ g v v • v).map (realVec (bilinQuadForm g))).prod := by
        intro m hm
        induction m with
        | nil => simp
        | cons v m ih =>
          simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
            List.map_nil, List.prod_append, List.prod_nil, mul_one]
          rw [Complex.ofReal_mul, mul_comm (((g v v)⁻¹ : ℝ) : ℂ), ← smul_smul,
            ← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc,
            ih (fun w hw ↦ hm w (List.mem_cons_of_mem v hw)), realVec_smul_eq_complex_smul]
          congr 2
          rcases hm v (List.mem_cons_self ..) with h1 | hn1
          · simp [h1]
          · simp [hn1]
      exact hprod_eq l hs

theorem orthochronousSpinGroup_le_cliffordPinGroup (g : LinearMap.BilinForm ℝ V) :
    orthochronousSpinGroup g ≤ cliffordPinGroup g := by
  rintro u ⟨l, ⟨hs, _, _⟩, hu⟩
  have hmem : ∀ (l : List V) (u : (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ),
      (∀ v ∈ l, v ∈ cliffordUnitSphere g) →
      (u : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
        (l.map (realVec (bilinQuadForm g))).prod →
      u ∈ cliffordPinGroup g := by
    intro l
    induction l with
    | nil =>
      intro u _ hu0
      have h1 : u = 1 := Units.ext (by simpa using hu0)
      rw [h1]
      exact (cliffordPinGroup g).one_mem
    | cons v l ih =>
      intro u hsl hu0
      let hv := ne_zero_of_mem_cliffordUnitSphere (hsl v (List.mem_cons_self ..))
      let u₁ := unitRealVec g v hv
      let u₂ := u₁⁻¹ * u
      have hu₂ : (u₂ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
          (l.map (realVec (bilinQuadForm g))).prod := by
        dsimp only [u₂]
        rw [Units.val_mul]
        calc (↑(u₁⁻¹) : _) * (u : _)
            = (↑(u₁⁻¹) : _) * (realVec (bilinQuadForm g) v *
                (l.map (realVec (bilinQuadForm g))).prod) := by
                rw [hu0, List.map_cons, List.prod_cons]
          _ = ((↑(u₁⁻¹) : _) * (u₁ : _)) * (l.map (realVec (bilinQuadForm g))).prod := by
                rw [coe_unitRealVec, mul_assoc]
          _ = (l.map (realVec (bilinQuadForm g))).prod := by rw [Units.inv_mul, one_mul]
      have hu₁_mem : u₁ ∈ cliffordPinGroup g :=
        Subgroup.subset_closure ⟨v, hsl v (List.mem_cons_self ..), coe_unitRealVec _ _ _⟩
      have hu₂_mem : u₂ ∈ cliffordPinGroup g :=
        ih u₂ (fun w hw ↦ hsl w (List.mem_cons_of_mem v hw)) hu₂
      have hEq : u = u₁ * u₂ := by simp [u₂]
      rw [hEq]
      exact (cliffordPinGroup g).mul_mem hu₁_mem hu₂_mem
  exact hmem l u hs hu

theorem orthochronousSpinGroup_le_cliffordPGroup (g : LinearMap.BilinForm ℝ V) :
    orthochronousSpinGroup g ≤ cliffordPGroup g :=
  (orthochronousSpinGroup_le_cliffordPinGroup g).trans (cliffordPinGroup_le_cliffordPGroup g)

theorem involute_list_prod_realVec (Q : QuadraticForm ℝ V) (l : List V) :
    CliffordAlgebra.involute ((l.map (realVec Q)).prod) =
      ((-1 : ℂ) ^ l.length) • (l.map (realVec Q)).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, realVec_apply, CliffordAlgebra.involute_ι,
      ← realVec_apply, neg_mul, Algebra.mul_smul_comm, ← neg_smul, ← neg_one_mul ((-1 : ℂ) ^ _),
      ← pow_succ', List.length_cons]

/-- For an even-length product `x ∈ Spin(V, g)`, the twisted adjoint action coincides with the
ordinary adjoint action: `tad_x(y) = ad_x(y) = x y x⁻¹` (`L1376`). -/
theorem twistedAdjointAct_eq_adjoint_of_even_length (g : LinearMap.BilinForm ℝ V) (l : List V)
    (hl : ∀ v ∈ l, g v v ≠ 0) (heven : Even l.length)
    (y : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :
    let u := unitProdOfList g l hl
    CliffordAlgebra.involute (u : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
        (u : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) ∧
      twistedAdjointAct u y = (u : _) * y * (↑(u⁻¹) : _) := by
  intro u
  have hinv : CliffordAlgebra.involute (u : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
      (u : _) := by
    dsimp only [u]
    rw [coe_unitProdOfList, involute_list_prod_realVec, heven.neg_one_pow, one_smul]
  refine ⟨hinv, ?_⟩
  rw [twistedAdjointAct_def, hinv]

/-- Orientation-preserving behavior on `V⁺ ⊕ V⁻` (`L1378–1390`): a unit-sphere reflection
`tad_{v±}` reverses the line spanned by `v±`, acts as identity on `V∓` (since `V⁺ ⊥ V⁻`), and
maps `V±` to `V±`. -/
theorem twistedAdjointAct_unitSphere_pm_orientation {d : ℕ} {g : LinearMap.BilinForm ℝ V}
    (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0) :
    let Vpos : Submodule ℝ V := Submodule.span ℝ {x : V | ∃ a : Fin d, sig a = 1 ∧ x = e a}
    let Vneg : Submodule ℝ V := Submodule.span ℝ {x : V | ∃ a : Fin d, sig a ≠ 1 ∧ x = e a}
    (∀ v ∈ Vpos, ∀ u ∈ Vneg, g v u = 0) ∧
      (∀ v : V, (hv : v ∈ cliffordUnitSphere g) → v ∈ Vpos →
        let hnz := ne_zero_of_mem_cliffordUnitSphere hv
        twistedAdjointAct (unitRealVec g v hnz) (realVec (bilinQuadForm g) v) =
          -realVec (bilinQuadForm g) v ∧
        (∀ u ∈ Vneg,
          twistedAdjointAct (unitRealVec g v hnz) (realVec (bilinQuadForm g) u) =
            realVec (bilinQuadForm g) u)) ∧
      (∀ v : V, (hv : v ∈ cliffordUnitSphere g) → v ∈ Vneg →
        let hnz := ne_zero_of_mem_cliffordUnitSphere hv
        twistedAdjointAct (unitRealVec g v hnz) (realVec (bilinQuadForm g) v) =
          -realVec (bilinQuadForm g) v ∧
        (∀ u ∈ Vpos,
          twistedAdjointAct (unitRealVec g v hnz) (realVec (bilinQuadForm g) u) =
            realVec (bilinQuadForm g) u)) := by
  intro Vpos Vneg
  have horth : ∀ v ∈ Vpos, ∀ u ∈ Vneg, g v u = 0 := by
    intro v hv u hu
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      induction hu using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, rfl⟩ := hy
        have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
        rw [he a b, ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, zero_add]
      | smul r y _ ih => rw [map_smul, ih, smul_zero]
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul r x _ ih => simp [ih]
  refine ⟨horth, fun v hv hvpos ↦ ?_, fun v hv hvneg ↦ ?_⟩
  · have href := twistedAdjointAct_unitSphere_apply hg hv
    exact ⟨href.2, fun u hu ↦ href.1 u (horth v hvpos u hu)⟩
  · have href := twistedAdjointAct_unitSphere_apply hg hv
    exact ⟨href.2, fun u hu ↦ href.1 u (by rw [hg.eq]; exact horth u hu v hvneg)⟩

/-- Exact inverse identity `\label{EqformSpin}` (`L1397`): for every `x ∈ Spin(V, g)^+`,
`x⁻¹ = ρ(x†)` (with positive sign `+1` since `q(x)` is even). -/
theorem orthochronousSpin_inv_eq_twist_conjTranspose {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ)
    {u : (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ}
    (hu : u ∈ orthochronousSpinGroup g) :
    (↑(u⁻¹) : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
      cliffordTwistAlg e hsig he (Ψ.symm (Matrix.conjTranspose (Ψ (u : _)))) := by
  obtain ⟨l, hl, hval⟩ := hu
  have hnz := fun v hv ↦ ne_zero_of_mem_cliffordUnitSphere (hl.1 v hv)
  have hu_eq : u = unitProdOfList g l hnz :=
    Units.ext (by rw [coe_unitProdOfList]; exact hval)
  subst hu_eq
  have hrel := (prod_unitSphere_inv_eq e hsig he Ψ hadj l hl.1).2
  rwa [hl.2.2.neg_one_pow, one_smul] at hrel

private lemma isFundamentalTwist_toEuclideanCLM_of_matrix {N : Type*} [Fintype N] [DecidableEq N]
    {K : Matrix N N ℂ} (hK : K ∈ Matrix.unitaryGroup N ℂ) (hKadj : Matrix.conjTranspose K = K) :
    IsFundamentalTwist (Matrix.toEuclideanCLM (𝕜 := ℂ) K) := by
  rw [isFundamentalTwist_iff, Unitary.mem_iff, IsSelfAdjoint,
    ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)), Matrix.star_eq_conjTranspose, hKadj,
    ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))]
  have hsq : K * K = 1 := by
    have h : Matrix.conjTranspose K * K = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hK
    rwa [hKadj] at h
  exact ⟨⟨congrArg _ hsq, congrArg _ hsq⟩, rfl⟩

/-- Every `x ∈ Spin(V, g)^+` acts as a `K`-unitary operator on `EuclideanSpace ℂ N`, preserving
the Krein inner product `⟨·, ·⟩_K` (`L1401`). -/
theorem orthochronousSpin_isKUnitary {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {g : LinearMap.BilinForm ℝ V} (e : Module.Basis (Fin d) ℝ V) {sig : Fin d → ℝ}
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) {K : Matrix N N ℂ}
    (hK : K ∈ Matrix.unitaryGroup N ℂ) (hKadj : Matrix.conjTranspose K = K)
    (hKimpl : ∀ y : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ),
      Ψ (cliffordTwistAlg e hsig he y) = K * Ψ y * Matrix.conjTranspose K)
    {u : (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ}
    (hu : u ∈ orthochronousSpinGroup g) :
    let K_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) K
    let U_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ (u : _))
    IsKUnitary K_CLM U_CLM ∧
      ∀ ψ φ : EuclideanSpace ℂ N, kreinInner K_CLM (U_CLM ψ) (U_CLM φ) = kreinInner K_CLM ψ φ := by
  intro K_CLM U_CLM
  have hKfund := isFundamentalTwist_toEuclideanCLM_of_matrix hK hKadj
  have hinv := orthochronousSpin_inv_eq_twist_conjTranspose e hsig he Ψ hadj hu
  have hinvΨ := congrArg Ψ hinv
  rw [hKimpl, Ψ.apply_symm_apply, hKadj] at hinvΨ
  have hadj_eq : twistAdjoint K_CLM U_CLM = Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ (↑(u⁻¹) : _)) := by
    rw [hKfund.twistAdjoint_eq, hinvΨ]
    simp only [U_CLM, ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)),
      Matrix.star_eq_conjTranspose, ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ))]
  have hmul1 : Ψ (u : _) * Ψ (↑(u⁻¹) : _) = 1 := by rw [← map_mul]; simp
  have hmul2 : Ψ (↑(u⁻¹) : _) * Ψ (u : _) = 1 := by rw [← map_mul]; simp
  have hKU : IsKUnitary K_CLM U_CLM := by
    rw [isKUnitary_iff, hadj_eq]
    refine ⟨?_, ?_⟩ <;>
      rw [← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))]
    · exact congrArg _ hmul1
    · exact congrArg _ hmul2
  refine ⟨hKU, fun ψ φ ↦ ?_⟩
  have hpres := ((isKUnitary_iff_star_mul_K_mul hKfund U_CLM).mp hKU).2
  exact (preserves_kreinInner_iff K_CLM U_CLM).mpr hpres ψ φ

theorem cliffordPGroup_preserves_realVec {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    {u : (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ} (hu : u ∈ cliffordPGroup g)
    (v : V) :
    ∃ w : V,
      (u : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) * realVec (bilinQuadForm g) v *
          (↑(u⁻¹) : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
        realVec (bilinQuadForm g) w := by
  let P : (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ))ˣ → Prop := fun u ↦
    (∀ v : V, ∃ w : V,
      (u : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) * realVec (bilinQuadForm g) v *
          (↑(u⁻¹) : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
        realVec (bilinQuadForm g) w) ∧
    (∀ v : V, ∃ w : V,
      (↑(u⁻¹) : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) * realVec (bilinQuadForm g) v *
          (u : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
        realVec (bilinQuadForm g) w)
  have hP : P u := by
    refine Subgroup.closure_induction (p := fun u _ ↦ P u) ?mem ?one ?mul ?inv hu
    case mem =>
      rintro x ⟨v₀, hv₀, hxval⟩
      have hx_eq : x = unitRealVec g v₀ hv₀ := Units.ext (by rw [coe_unitRealVec, hxval])
      subst hx_eq
      refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
      · have href := (twistedAdjointAct_unitRealVec hg v₀ v hv₀).2
        rw [(twistedAdjointAct_unitRealVec hg v₀ v hv₀).1] at href
        refine ⟨-(v - (2 * g v₀ v / g v₀ v₀) • v₀), ?_⟩
        rw [map_neg]
        exact (neg_eq_iff_eq_neg.mpr href).symm
      · have href := (twistedAdjointAct_unitRealVec hg v₀ v hv₀).2
        rw [(twistedAdjointAct_unitRealVec hg v₀ v hv₀).1] at href
        refine ⟨-(v - (2 * g v₀ v / g v₀ v₀) • v₀), ?_⟩
        have hconj : (↑((unitRealVec g v₀ hv₀)⁻¹) : _) * realVec (bilinQuadForm g) v *
            (unitRealVec g v₀ hv₀ : _) =
            (unitRealVec g v₀ hv₀ : _) * realVec (bilinQuadForm g) v *
              (↑((unitRealVec g v₀ hv₀)⁻¹) : _) := by
          rw [coe_inv_unitRealVec, coe_unitRealVec, Algebra.smul_mul_assoc,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
        rw [hconj, map_neg]
        exact (neg_eq_iff_eq_neg.mpr href).symm
    case one => exact ⟨fun v ↦ ⟨v, by simp⟩, fun v ↦ ⟨v, by simp⟩⟩
    case mul =>
      intro x y _ _ ihx ihy
      refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
      · obtain ⟨w₁, hw₁⟩ := ihy.1 v
        obtain ⟨w₂, hw₂⟩ := ihx.1 w₁
        refine ⟨w₂, ?_⟩
        rw [Units.val_mul, _root_.mul_inv_rev, Units.val_mul]
        calc (x : _) * (y : _) * realVec (bilinQuadForm g) v * ((↑(y⁻¹) : _) * (↑(x⁻¹) : _))
            = (x : _) * ((y : _) * realVec (bilinQuadForm g) v * (↑(y⁻¹) : _)) *
                (↑(x⁻¹) : _) := by simp only [mul_assoc]
          _ = realVec (bilinQuadForm g) w₂ := by rw [hw₁, hw₂]
      · obtain ⟨w₁, hw₁⟩ := ihx.2 v
        obtain ⟨w₂, hw₂⟩ := ihy.2 w₁
        refine ⟨w₂, ?_⟩
        rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
        calc (↑(y⁻¹) : _) * (↑(x⁻¹) : _) * realVec (bilinQuadForm g) v * ((x : _) * (y : _))
            = (↑(y⁻¹) : _) * ((↑(x⁻¹) : _) * realVec (bilinQuadForm g) v * (x : _)) *
                (y : _) := by simp only [mul_assoc]
          _ = realVec (bilinQuadForm g) w₂ := by rw [hw₁, hw₂]
    case inv =>
      intro x _ ihx
      refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
      · simpa only [inv_inv] using ihx.2 v
      · simpa only [inv_inv] using ihx.1 v
  exact hP.1 v

/-- Every embedded real vector `v ∈ V` is `K`-self-adjoint (`v = v^{†_K}`),
and this property is invariant under `GL(V)` and `Spin(V, g)^+` (`L1404–1406`). -/
theorem realVec_kSelfAdjoint {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (e : Module.Basis (Fin d) ℝ V)
    {sig : Fin d → ℝ} (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (he : ∀ a b : Fin d, g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hadj : IsSignedHermitianRep g e sig Ψ) {K : Matrix N N ℂ}
    (hK : K ∈ Matrix.unitaryGroup N ℂ) (hKadj : Matrix.conjTranspose K = K)
    (hKimpl : ∀ y : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ),
      Ψ (cliffordTwistAlg e hsig he y) = K * Ψ y * Matrix.conjTranspose K) :
    let K_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) K
    (∀ v : V,
      twistAdjoint K_CLM (Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ (realVec (bilinQuadForm g) v))) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ (realVec (bilinQuadForm g) v))) ∧
      (∀ u ∈ orthochronousSpinGroup g, ∀ v : V,
        let w := (u : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) *
          realVec (bilinQuadForm g) v * (↑(u⁻¹) : _)
        twistAdjoint K_CLM (Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ w)) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ w)) := by
  intro K_CLM
  have hKfund := isFundamentalTwist_toEuclideanCLM_of_matrix hK hKadj
  have hsingle : ∀ v : V,
      twistAdjoint K_CLM (Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ (realVec (bilinQuadForm g) v))) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ (realVec (bilinQuadForm g) v)) := fun v ↦ by
    have hρ := cliffordTwistAlg_realVec_eq_conjTranspose e hsig he Ψ hadj v
    have hρ' := hKimpl (realVec (bilinQuadForm g) v)
    rw [hρ, hKadj] at hρ'
    have hKsq : K * K = 1 := by
      have h : Matrix.conjTranspose K * K = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hK
      rwa [hKadj] at h
    have hmat : K * Matrix.conjTranspose (Ψ (realVec (bilinQuadForm g) v)) * K =
        Ψ (realVec (bilinQuadForm g) v) := by
      calc K * Matrix.conjTranspose (Ψ (realVec (bilinQuadForm g) v)) * K
          = K * (K * Ψ (realVec (bilinQuadForm g) v) * K) * K := by rw [← hρ']
        _ = (K * K) * Ψ (realVec (bilinQuadForm g) v) * (K * K) := by
            simp only [Matrix.mul_assoc]
        _ = Ψ (realVec (bilinQuadForm g) v) := by rw [hKsq, Matrix.one_mul, Matrix.mul_one]
    rw [hKfund.twistAdjoint_eq]
    simp only [← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)), Matrix.star_eq_conjTranspose,
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hmat]
  refine ⟨hsingle, fun u hu v ↦ ?_⟩
  obtain ⟨w, hw⟩ :=
    cliffordPGroup_preserves_realVec hg (orthochronousSpinGroup_le_cliffordPGroup g hu) v
  rw [hw]
  exact hsingle w

/-- Dirac-adjoint spinor linear functional `ψ̄ := ψ† K : H →L[ℂ] ℂ` satisfying
`ψ̄(φ) = ⟨ψ, φ⟩_K` (`L1411–1413`). -/
@[expose] def adjointSpinor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : H →L[ℂ] H) (ψ : H) : H →L[ℂ] ℂ :=
  (innerSL ℂ ψ).comp K

@[simp] theorem adjointSpinor_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : H →L[ℂ] H) (ψ φ : H) :
    adjointSpinor K ψ φ = kreinInner K ψ φ := rfl

theorem adjointSpinor_eq_innerSL_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : H →L[ℂ] H} (hK : IsSelfAdjoint K) (ψ : H) :
    adjointSpinor K ψ = innerSL ℂ (K ψ) := by
  ext φ
  rw [adjointSpinor_apply, kreinInner_def, innerSL_apply_apply]
  calc ⟪ψ, K φ⟫_ℂ = ⟪ψ, (star K) φ⟫_ℂ := by rw [hK.star_eq]
    _ = ⟪K ψ, φ⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem adjointSpinor_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ψ : H) :
    adjointSpinor (1 : H →L[ℂ] H) ψ = innerSL ℂ ψ := rfl

theorem adjointSpinor_kUnitary_invariant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K S : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (hS : IsKUnitary K S) (ψ φ : H) :
    adjointSpinor K (S ψ) (S φ) = adjointSpinor K ψ φ := by
  have hpres := ((isKUnitary_iff_star_mul_K_mul hK S).mp hS).2
  exact (preserves_kreinInner_iff K S).mpr hpres ψ φ

/-- Symmetry relations `K = K† = (K̄)ᵀ = ε' Kᵀ = ε' K̄` for a fundamental twist matrix `K` with
`K† = K` and `matConj K = ε' • K` (`ε' = ±1`, `L1434`). -/
theorem fundamentalTwist_conj_transpose_eq {N : Type*}
    {K : Matrix N N ℂ} (hKadj : Matrix.conjTranspose K = K) {ε' : ℂ} (hε' : ε' ^ 2 = 1)
    (hKbar : matConj K = ε' • K) :
    K = Matrix.conjTranspose K ∧
      K = Matrix.transpose (matConj K) ∧
      K = ε' • Matrix.transpose K ∧
      K = ε' • matConj K := by
  have hct : Matrix.transpose (matConj K) = Matrix.conjTranspose K := by
    ext i j; rfl
  have hT : Matrix.transpose (matConj K) = ε' • Matrix.transpose K := by
    rw [hKbar, Matrix.transpose_smul]
  refine ⟨hKadj.symm, (hct.trans hKadj).symm, ?_, ?_⟩
  · rw [← hT, hct, hKadj]
  · rw [hKbar, smul_smul, ← sq, hε', one_smul]

end OrthochronousSpin

end Papers.arxiv_2502_18105
