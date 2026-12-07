module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Tian, Y. Zheng, Xiaoting Wang, Ching-Yi
   Lai, "Enhancing Fault-Tolerant Surface Code Decoding with Iterative Lattice Reweighting",
   arXiv:2509.06756 (v2), https://arxiv.org/abs/2509.06756. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.HypergraphProduct
public import Papers.arxiv_2509_06756.PauliStabilizer

/-!
# Planar Surface Code $[[L^2 + (L - 1)^2, 1, L]]$: Lattice, Stabilizers, and Logicals

Formalizes the planar surface code of lattice length $L \ge 1$ on $n = L^2 + (L - 1)^2$ data qubits
and $2L(L - 1) = n - 1$ stabilizer check qubits (Section IV.A.2 and Fig. 1), establishes
commutativity of all weight-3 and weight-4 $X$- and $Z$-stabilizer generators, constructs the
weight-$L$ logical $\overline{X}$ and $\overline{Z}$ operators, establishes the local check
expansion identities used in the distance proof, and bridges `surfaceCSSCode L` to PaperLib's
canonical `QuantumCoding.CSSCode.surfaceCode`.

## Main declarations

- `Papers.arxiv_2509_06756.surfaceDataCount`,
  `Papers.arxiv_2509_06756.surfaceAncillaCount`,
  `Papers.arxiv_2509_06756.surfaceQubitEquiv`.
- `Papers.arxiv_2509_06756.surfaceZCheck`,
  `Papers.arxiv_2509_06756.surfaceXCheck`,
  `Papers.arxiv_2509_06756.surfaceCSSCode`.
- `Papers.arxiv_2509_06756.surfaceLogicalX`,
  `Papers.arxiv_2509_06756.surfaceLogicalZ`,
  `Papers.arxiv_2509_06756.hasTrivialSyndrome_surfaceLogicalX`,
  `Papers.arxiv_2509_06756.not_inStabilizerModPhase_surfaceLogicalX`.
- `Papers.arxiv_2509_06756.CSSCode.toQuantumCodingCSSCode`,
  `Papers.arxiv_2509_06756.surfaceCodeQubitEquiv`,
  `Papers.arxiv_2509_06756.surfaceCSSCode_hX_eq_surfaceCode_dual_hX`,
  `Papers.arxiv_2509_06756.surfaceCSSCode_hZ_eq_surfaceCode_dual_hZ`.

## Source correspondence

- `main_v1.4.tex` (`arXiv:2509.06756v2`, Section IV.A.2, Fig. 1):
  $[[L^2 + (L - 1)^2, 1, L]]$ planar surface code layout, weight-3 boundary and weight-4 bulk
  $X$/$Z$ stabilizers, and logical $X$ string.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_06756

open QuantumInformation

/-! ### 1. Lattice Qubit Coordinates and Stabilizer Generators -/

section SurfaceLattice

/-- Number of physical data qubits $L^2 + (L - 1)^2$ in a distance-$L$ planar surface code. -/
def surfaceDataCount (L : ℕ) : ℕ :=
  L ^ 2 + (L - 1) ^ 2

/-- Number of measurement (ancilla) qubits $L(L - 1) + (L - 1)L$ in a distance-$L$ planar
surface code. -/
def surfaceAncillaCount (L : ℕ) : ℕ :=
  L * (L - 1) + (L - 1) * L

theorem surfaceAncillaCount_eq (L : ℕ) :
    surfaceAncillaCount L = 2 * L * (L - 1) := by
  unfold surfaceAncillaCount
  ring

theorem surfaceDataCount_eq_ancilla_add_one {L : ℕ} (hL : 1 ≤ L) :
    surfaceDataCount L = surfaceAncillaCount L + 1 := by
  unfold surfaceDataCount surfaceAncillaCount
  zify [hL]
  ring

/-- Canonical bijection between `(Fin L × Fin L) ⊕ (Fin (L - 1) × Fin (L - 1))` (horizontal-edge
and vertical-edge data qubits) and `Fin (surfaceDataCount L)`. -/
def surfaceQubitEquiv (L : ℕ) :
    (Fin L × Fin L) ⊕ (Fin (L - 1) × Fin (L - 1)) ≃ Fin (surfaceDataCount L) :=
  ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by simp [surfaceDataCount, sq]))

/-- Data qubit at horizontal lattice coordinate `(r, c) : Fin L × Fin L`. -/
def hQubit (L : ℕ) (r c : Fin L) : Fin (surfaceDataCount L) :=
  surfaceQubitEquiv L (Sum.inl (r, c))

lemma hQubit_def (L : ℕ) (r c : Fin L) :
    hQubit L r c = surfaceQubitEquiv L (Sum.inl (r, c)) := rfl

/-- Data qubit at vertical lattice coordinate `(r, c) : Fin (L - 1) × Fin (L - 1)`. -/
def vQubit (L : ℕ) (r c : Fin (L - 1)) : Fin (surfaceDataCount L) :=
  surfaceQubitEquiv L (Sum.inr (r, c))

lemma vQubit_def (L : ℕ) (r c : Fin (L - 1)) :
    vQubit L r c = surfaceQubitEquiv L (Sum.inr (r, c)) := rfl

/-- Support indicator of the $Z$-stabilizer at `(rz, cz) : Fin L × Fin (L - 1)` (green plaquette
in Fig. 1). -/
def surfaceZCheck (L : ℕ) (p : Fin L × Fin (L - 1)) : Fin (surfaceDataCount L) → Bool :=
  fun q ↦
    match (surfaceQubitEquiv L).symm q with
    | Sum.inl (r, c) =>
      decide (r = p.1 ∧ (c.val = p.2.val ∨ c.val = p.2.val + 1))
    | Sum.inr (r, c) =>
      decide (c = p.2 ∧ (r.val + 1 = p.1.val ∨ r.val = p.1.val))

/-- Support indicator of the $X$-stabilizer at `(rx, cx) : Fin (L - 1) × Fin L` (orange plaquette
in Fig. 1). -/
def surfaceXCheck (L : ℕ) (p : Fin (L - 1) × Fin L) : Fin (surfaceDataCount L) → Bool :=
  fun q ↦
    match (surfaceQubitEquiv L).symm q with
    | Sum.inl (r, c) =>
      decide ((r.val = p.1.val ∨ r.val = p.1.val + 1) ∧ c = p.2)
    | Sum.inr (r, c) =>
      decide (r = p.1 ∧ (c.val + 1 = p.2.val ∨ c.val = p.2.val))

@[simp]
lemma surfaceZCheck_hQubit (L : ℕ) (rz : Fin L) (cz : Fin (L - 1)) (r c : Fin L) :
    surfaceZCheck L (rz, cz) (hQubit L r c) =
      decide (r = rz ∧ (c.val = cz.val ∨ c.val = cz.val + 1)) := by
  simp [surfaceZCheck, hQubit]

@[simp]
lemma surfaceZCheck_vQubit (L : ℕ) (rz : Fin L) (cz : Fin (L - 1)) (r c : Fin (L - 1)) :
    surfaceZCheck L (rz, cz) (vQubit L r c) =
      decide (c = cz ∧ (r.val + 1 = rz.val ∨ r.val = rz.val)) := by
  simp [surfaceZCheck, vQubit]

@[simp]
lemma surfaceXCheck_hQubit (L : ℕ) (rx : Fin (L - 1)) (cx : Fin L) (r c : Fin L) :
    surfaceXCheck L (rx, cx) (hQubit L r c) =
      decide ((r.val = rx.val ∨ r.val = rx.val + 1) ∧ c = cx) := by
  simp [surfaceXCheck, hQubit]

@[simp]
lemma surfaceXCheck_vQubit (L : ℕ) (rx : Fin (L - 1)) (cx : Fin L) (r c : Fin (L - 1)) :
    surfaceXCheck L (rx, cx) (vQubit L r c) =
      decide (r = rx ∧ (c.val + 1 = cx.val ∨ c.val = cx.val)) := by
  simp [surfaceXCheck, vQubit]

/-- Every $X$-stabilizer and $Z$-stabilizer of the planar surface code intersect on `0` or `2`
data qubits, hence commute mod 2. -/
theorem surfaceChecks_commute (L : ℕ) (px : Fin (L - 1) × Fin L) (pz : Fin L × Fin (L - 1)) :
    binaryDot (surfaceXCheck L px) (surfaceZCheck L pz) = 0 := by
  rcases px with ⟨rx, cx⟩
  rcases pz with ⟨rz, cz⟩
  rw [binaryDot_def]
  rw [← Equiv.sum_comp (surfaceQubitEquiv L), Fintype.sum_sum_type]
  have hL_sum :
      (∑ rc : Fin L × Fin L,
        boolToZMod2 (surfaceXCheck L (rx, cx) (surfaceQubitEquiv L (Sum.inl rc)) &&
          surfaceZCheck L (rz, cz) (surfaceQubitEquiv L (Sum.inl rc)))) =
      if (rz.val = rx.val ∨ rz.val = rx.val + 1) ∧ (cx.val = cz.val ∨ cx.val = cz.val + 1) then
        (1 : ZMod 2)
      else 0 := by
    have hterm : ∀ rc : Fin L × Fin L,
        boolToZMod2 (surfaceXCheck L (rx, cx) (surfaceQubitEquiv L (Sum.inl rc)) &&
          surfaceZCheck L (rz, cz) (surfaceQubitEquiv L (Sum.inl rc))) =
        if rc = (rz, cx) ∧
            (rz.val = rx.val ∨ rz.val = rx.val + 1) ∧
            (cx.val = cz.val ∨ cx.val = cz.val + 1) then
          (1 : ZMod 2)
        else 0 := by
      rintro ⟨r, c⟩
      change boolToZMod2 (surfaceXCheck L (rx, cx) (hQubit L r c) &&
        surfaceZCheck L (rz, cz) (hQubit L r c)) = _
      rw [surfaceXCheck_hQubit, surfaceZCheck_hQubit]
      by_cases hrc : (r, c) = (rz, cx)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
        by_cases hp : (r.val = rx.val ∨ r.val = rx.val + 1) ∧
            (c.val = cz.val ∨ c.val = cz.val + 1) <;> simp [hp, boolToZMod2_def]
      · have hne : ¬(r = rz ∧ c = cx) := fun ⟨hr, hc⟩ ↦ hrc (Prod.ext hr hc)
        by_cases hr : r = rz
        · subst hr
          have hc : c ≠ cx := fun hc ↦ hne ⟨rfl, hc⟩
          simp [hrc, hc]
        · simp [hrc, hr]
    simp_rw [hterm]
    by_cases hp : (rz.val = rx.val ∨ rz.val = rx.val + 1) ∧
        (cx.val = cz.val ∨ cx.val = cz.val + 1) <;> simp [hp]
  have hV_sum :
      (∑ rc : Fin (L - 1) × Fin (L - 1),
        boolToZMod2 (surfaceXCheck L (rx, cx) (surfaceQubitEquiv L (Sum.inr rc)) &&
          surfaceZCheck L (rz, cz) (surfaceQubitEquiv L (Sum.inr rc)))) =
      if (rz.val = rx.val ∨ rz.val = rx.val + 1) ∧ (cx.val = cz.val ∨ cx.val = cz.val + 1) then
        (1 : ZMod 2)
      else 0 := by
    have hterm : ∀ rc : Fin (L - 1) × Fin (L - 1),
        boolToZMod2 (surfaceXCheck L (rx, cx) (surfaceQubitEquiv L (Sum.inr rc)) &&
          surfaceZCheck L (rz, cz) (surfaceQubitEquiv L (Sum.inr rc))) =
        if rc = (rx, cz) ∧
            (rz.val = rx.val ∨ rz.val = rx.val + 1) ∧
            (cx.val = cz.val ∨ cx.val = cz.val + 1) then
          (1 : ZMod 2)
        else 0 := by
      rintro ⟨r, c⟩
      change boolToZMod2 (surfaceXCheck L (rx, cx) (vQubit L r c) &&
        surfaceZCheck L (rz, cz) (vQubit L r c)) = _
      rw [surfaceXCheck_vQubit, surfaceZCheck_vQubit]
      by_cases hrc : (r, c) = (rx, cz)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
        by_cases h1 : c.val + 1 = cx.val ∨ c.val = cx.val <;>
          by_cases h2 : r.val + 1 = rz.val ∨ r.val = rz.val <;>
          simp_all [boolToZMod2_def] <;> omega
      · have hne : ¬(r = rx ∧ c = cz) := fun ⟨hr, hc⟩ ↦ hrc (Prod.ext hr hc)
        by_cases hr : r = rx
        · subst hr
          have hc : c ≠ cz := fun hc ↦ hne ⟨rfl, hc⟩
          simp [hrc, hc]
        · simp [hrc, hr]
    simp_rw [hterm]
    by_cases hp : (rz.val = rx.val ∨ rz.val = rx.val + 1) ∧
        (cx.val = cz.val ∨ cx.val = cz.val + 1) <;> simp [hp]
  rw [hL_sum, hV_sum]
  split_ifs <;> decide

/-- The $[[L^2 + (L - 1)^2, 1, L]]$ planar surface code as a `CSSCode`. -/
def surfaceCSSCode (L : ℕ) : CSSCode (surfaceDataCount L) where
  numXChecks := (L - 1) * L
  numZChecks := L * (L - 1)
  xChecks i := surfaceXCheck L (finProdFinEquiv.symm i)
  zChecks j := surfaceZCheck L (finProdFinEquiv.symm j)
  checks_commute _ _ := surfaceChecks_commute L _ _

@[simp]
lemma surfaceCSSCode_xChecks (L : ℕ) (i : Fin (surfaceCSSCode L).numXChecks) :
    (surfaceCSSCode L).xChecks i = surfaceXCheck L (finProdFinEquiv.symm i) := rfl

@[simp]
lemma surfaceCSSCode_zChecks (L : ℕ) (j : Fin (surfaceCSSCode L).numZChecks) :
    (surfaceCSSCode L).zChecks j = surfaceZCheck L (finProdFinEquiv.symm j) := rfl

lemma surfaceCSSCode_xGenerator (L : ℕ) (p : Fin (L - 1) × Fin L) :
    (surfaceCSSCode L).xGenerator (finProdFinEquiv p) =
      mkPauli 0 (surfaceXCheck L p) (fun _ ↦ false) := by
  dsimp only [surfaceCSSCode]
  rw [CSSCode.xGenerator_def]
  simp

lemma surfaceCSSCode_zGenerator (L : ℕ) (p : Fin L × Fin (L - 1)) :
    (surfaceCSSCode L).zGenerator (finProdFinEquiv p) =
      mkPauli 0 (fun _ ↦ false) (surfaceZCheck L p) := by
  dsimp only [surfaceCSSCode]
  rw [CSSCode.zGenerator_def]
  simp

lemma surfaceCSSCode_zSyndrome_apply (L : ℕ) (E : pauliQubitGroup (surfaceDataCount L))
    (p : Fin L × Fin (L - 1)) :
    (surfaceCSSCode L).zSyndrome E (finProdFinEquiv p) =
      binaryDot (pauliXVec E) (surfaceZCheck L p) := by
  dsimp only [surfaceCSSCode]
  rw [CSSCode.zSyndrome_apply]
  simp

lemma surfaceCSSCode_xSyndrome_apply (L : ℕ) (E : pauliQubitGroup (surfaceDataCount L))
    (p : Fin (L - 1) × Fin L) :
    (surfaceCSSCode L).xSyndrome E (finProdFinEquiv p) =
      binaryDot (surfaceXCheck L p) (pauliZVec E) := by
  dsimp only [surfaceCSSCode]
  rw [CSSCode.xSyndrome_apply]
  simp

end SurfaceLattice

/-! ### 2. Logical Operators $\overline{X}$ and $\overline{Z}$ -/

section LogicalOperators

/-- Logical $\overline{X}$ operator acting along the bottom horizontal row `(L - 1, c)`
(for $L = 3$, qubits `{10, 11, 12}` in Fig. 1). -/
noncomputable def surfaceLogicalX (L : ℕ) : pauliQubitGroup (surfaceDataCount L) :=
  mkPauli 0
    (fun q ↦
      match (surfaceQubitEquiv L).symm q with
      | Sum.inl (r, _) => decide (r.val = L - 1)
      | Sum.inr _ => false)
    (fun _ ↦ false)

lemma surfaceLogicalX_def (L : ℕ) :
    surfaceLogicalX L =
      mkPauli 0
        (fun q ↦
          match (surfaceQubitEquiv L).symm q with
          | Sum.inl (r, _) => decide (r.val = L - 1)
          | Sum.inr _ => false)
        (fun _ ↦ false) := rfl

/-- Logical $\overline{Z}$ operator acting along the left vertical column `(r, 0)`
(for $L = 3$, qubits `{0, 5, 10}` in Fig. 1). -/
noncomputable def surfaceLogicalZ (L : ℕ) : pauliQubitGroup (surfaceDataCount L) :=
  mkPauli 0
    (fun _ ↦ false)
    (fun q ↦
      match (surfaceQubitEquiv L).symm q with
      | Sum.inl (_, c) => decide (c.val = 0)
      | Sum.inr _ => false)

theorem pauliWeight_surfaceLogicalX {L : ℕ} (hL : 1 ≤ L) :
    pauliWeight (surfaceLogicalX L) = L := by
  rw [surfaceLogicalX, pauliWeight_mkPauli]
  let r₀ : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩
  have hbij :
      (Finset.univ.filter fun q : Fin (surfaceDataCount L) ↦
        (match (surfaceQubitEquiv L).symm q with
          | Sum.inl (r, _) => decide (r.val = L - 1)
          | Sum.inr _ => false) || false) =
        Finset.univ.image (fun c : Fin L ↦ hQubit L r₀ c) := by
    ext q
    simp only [Bool.or_false, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      hQubit]
    constructor
    · intro hq
      rcases h : (surfaceQubitEquiv L).symm q with ⟨r, c⟩ | ⟨r, c⟩
      · simp only [h, decide_eq_true_eq] at hq
        refine ⟨c, ?_⟩
        have hr : r = r₀ := Fin.ext hq
        have hq' := (surfaceQubitEquiv L).apply_symm_apply q
        rw [h, hr] at hq'
        exact hq'
      · simp [h] at hq
    · rintro ⟨c, rfl⟩
      simp [r₀]
  rw [hbij, Finset.card_image_of_injective _ fun c₁ c₂ h ↦ by
    have h' := (surfaceQubitEquiv L).injective h
    exact (Prod.mk.inj (Sum.inl.inj h')).2]
  simp

theorem pauliWeight_surfaceLogicalZ {L : ℕ} (hL : 1 ≤ L) :
    pauliWeight (surfaceLogicalZ L) = L := by
  rw [surfaceLogicalZ, pauliWeight_mkPauli]
  let c₀ : Fin L := ⟨0, hL⟩
  have hbij :
      (Finset.univ.filter fun q : Fin (surfaceDataCount L) ↦
        false ||
          match (surfaceQubitEquiv L).symm q with
          | Sum.inl (_, c) => decide (c.val = 0)
          | Sum.inr _ => false) =
        Finset.univ.image (fun r : Fin L ↦ hQubit L r c₀) := by
    ext q
    simp only [Bool.false_or, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      hQubit]
    constructor
    · intro hq
      rcases h : (surfaceQubitEquiv L).symm q with ⟨r, c⟩ | ⟨r, c⟩
      · simp only [h, decide_eq_true_eq] at hq
        refine ⟨r, ?_⟩
        have hc : c = c₀ := Fin.ext hq
        have hq' := (surfaceQubitEquiv L).apply_symm_apply q
        rw [h, hc] at hq'
        exact hq'
      · simp [h] at hq
    · rintro ⟨r, rfl⟩
      simp [c₀]
  rw [hbij, Finset.card_image_of_injective _ fun r₁ r₂ h ↦ by
    have h' := (surfaceQubitEquiv L).injective h
    exact (Prod.mk.inj (Sum.inl.inj h')).1]
  simp

theorem hasTrivialSyndrome_surfaceLogicalX (L : ℕ) :
    (surfaceCSSCode L).hasTrivialSyndrome (surfaceLogicalX L) := by
  refine ⟨funext fun j ↦ ?_, funext fun _ ↦ ?_⟩
  · rcases hj : finProdFinEquiv.symm (j : Fin (L * (L - 1))) with ⟨rz, cz⟩
    simp only [CSSCode.zSyndrome_apply, surfaceCSSCode_zChecks, hj, surfaceLogicalX,
      pauliXVec_mkPauli, binaryDot_def, Pi.zero_apply]
    rw [← Equiv.sum_comp (surfaceQubitEquiv L), Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Bool.false_and, boolToZMod2_false, Finset.sum_const_zero,
      add_zero]
    by_cases hrz : rz.val = L - 1
    · let c0 : Fin L := ⟨cz.val, by omega⟩
      let c1 : Fin L := ⟨cz.val + 1, by omega⟩
      have hterm : ∀ rc : Fin L × Fin L,
          boolToZMod2 (decide (rc.1.val = L - 1) &&
            surfaceZCheck L (rz, cz) (surfaceQubitEquiv L (Sum.inl rc))) =
          if rc = (rz, c0) ∨ rc = (rz, c1) then (1 : ZMod 2) else 0 := by
        rintro ⟨r, c⟩
        change boolToZMod2 (decide (r.val = L - 1) &&
          surfaceZCheck L (rz, cz) (hQubit L r c)) = _
        rw [surfaceZCheck_hQubit]
        by_cases hr : r = rz
        · subst hr
          simp only [hrz, decide_true, Bool.true_and, true_and]
          by_cases hc1 : c = c0
          · subst hc1; simp [c0]
          · by_cases hc2 : c = c1
            · subst hc2; simp [hc1, c1]
            · have hv1 : c.val ≠ cz.val := fun h ↦ hc1 (Fin.ext h)
              have hv2 : c.val ≠ cz.val + 1 := fun h ↦ hc2 (Fin.ext h)
              simp [hc1, hc2, hv1, hv2]
        · have hrval : r.val ≠ L - 1 := fun h ↦ hr (Fin.ext (h.trans hrz.symm))
          simp [hr, hrval]
      simp_rw [hterm]
      have hne : (rz, c0) ≠ (rz, c1) := by
        intro h
        have := congrArg (fun p : Fin L × Fin L ↦ p.2.val) h
        simp [c0, c1] at this
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt :
          (Finset.univ.filter fun rc : Fin L × Fin L ↦
            rc = (rz, c0) ∨ rc = (rz, c1)) =
            {(rz, c0), (rz, c1)} := by
        ext rc; simp
      rw [hfilt, Finset.sum_pair hne]
      decide
    · have hterm : ∀ rc : Fin L × Fin L,
          boolToZMod2 (decide (rc.1.val = L - 1) &&
            surfaceZCheck L (rz, cz) (surfaceQubitEquiv L (Sum.inl rc))) = 0 := by
        rintro ⟨r, c⟩
        change boolToZMod2 (decide (r.val = L - 1) &&
          surfaceZCheck L (rz, cz) (hQubit L r c)) = 0
        rw [surfaceZCheck_hQubit]
        by_cases hr : r = rz
        · subst hr; simp [hrz, boolToZMod2_def]
        · simp [hr, boolToZMod2_def]
      simp [hterm]
  · simp [CSSCode.xSyndrome_apply, surfaceLogicalX, binaryDot_def, boolToZMod2_def]

theorem not_inStabilizerModPhase_surfaceLogicalX {L : ℕ} (hL : 1 ≤ L) :
    ¬(surfaceCSSCode L).InStabilizerModPhase (surfaceLogicalX L) := by
  intro hmem
  have hcomm : Commute (surfaceLogicalX L) (surfaceLogicalZ L) := by
    obtain ⟨k, hk⟩ := hmem
    have hcomm_prod : Commute (mkPauli k (fun _ ↦ false) (fun _ ↦ false) * surfaceLogicalX L)
        (surfaceLogicalZ L) := by
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hk
      · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · rw [CSSCode.xGenerator_def, surfaceLogicalZ, commute_mkPauli_iff]
          have hsymp :
              symplecticInner ((surfaceCSSCode L).xChecks i) (fun _ ↦ false)
                (fun _ ↦ false)
                (fun q ↦ match (surfaceQubitEquiv L).symm q with
                  | Sum.inl (_, c) => decide (c.val = 0)
                  | Sum.inr _ => false) =
                (surfaceCSSCode L).xSyndrome (surfaceLogicalZ L) i := by
            simp [symplecticInner_def, binaryDot_def, CSSCode.xSyndrome_apply, surfaceLogicalZ]
          rw [hsymp]
          have htrivZ : (surfaceCSSCode L).xSyndrome (surfaceLogicalZ L) = 0 := by
            ext i'
            rcases hi : finProdFinEquiv.symm (i' : Fin ((L - 1) * L)) with ⟨rx, cx⟩
            simp only [CSSCode.xSyndrome_apply, surfaceCSSCode_xChecks, hi, surfaceLogicalZ,
              pauliZVec_mkPauli, binaryDot_def, Pi.zero_apply]
            rw [← Equiv.sum_comp (surfaceQubitEquiv L), Fintype.sum_sum_type]
            simp only [Equiv.symm_apply_apply, Bool.and_false, boolToZMod2_false,
              Finset.sum_const_zero, add_zero]
            by_cases hcx : cx.val = 0
            · let r0 : Fin L := ⟨rx.val, by omega⟩
              let r1 : Fin L := ⟨rx.val + 1, by omega⟩
              have hterm : ∀ rc : Fin L × Fin L,
                  boolToZMod2 (surfaceXCheck L (rx, cx) (surfaceQubitEquiv L (Sum.inl rc)) &&
                    decide (rc.2.val = 0)) =
                  if rc = (r0, cx) ∨ rc = (r1, cx) then (1 : ZMod 2) else 0 := by
                rintro ⟨r, c⟩
                change boolToZMod2 (surfaceXCheck L (rx, cx) (hQubit L r c) &&
                  decide (c.val = 0)) = _
                rw [surfaceXCheck_hQubit]
                by_cases hc : c = cx
                · subst hc
                  simp only [hcx, decide_true, Bool.and_true, and_true]
                  by_cases hr1 : r = r0
                  · subst hr1; simp [r0]
                  · by_cases hr2 : r = r1
                    · subst hr2; simp [hr1, r1]
                    · have hv1 : r.val ≠ rx.val := fun h ↦ hr1 (Fin.ext h)
                      have hv2 : r.val ≠ rx.val + 1 := fun h ↦ hr2 (Fin.ext h)
                      simp [hr1, hr2, hv1, hv2]
                · have hcval : c.val ≠ 0 := fun h ↦ hc (Fin.ext (h.trans hcx.symm))
                  simp [hc, hcval]
              simp_rw [hterm]
              have hne : (r0, cx) ≠ (r1, cx) := by
                intro h
                have := congrArg (fun p : Fin L × Fin L ↦ p.1.val) h
                simp [r0, r1] at this
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
              have hfilt :
                  (Finset.univ.filter fun rc : Fin L × Fin L ↦
                    rc = (r0, cx) ∨ rc = (r1, cx)) =
                    {(r0, cx), (r1, cx)} := by
                ext rc; simp
              rw [hfilt, Finset.sum_pair hne]
              decide
            · have hterm : ∀ rc : Fin L × Fin L,
                  boolToZMod2 (surfaceXCheck L (rx, cx) (surfaceQubitEquiv L (Sum.inl rc)) &&
                    decide (rc.2.val = 0)) = 0 := by
                rintro ⟨r, c⟩
                change boolToZMod2 (surfaceXCheck L (rx, cx) (hQubit L r c) &&
                  decide (c.val = 0)) = 0
                rw [surfaceXCheck_hQubit]
                by_cases hc : c = cx
                · subst hc; simp [hcx, boolToZMod2_def]
                · simp [hc, boolToZMod2_def]
              simp [hterm]
          rw [htrivZ]
          rfl
        · rw [CSSCode.zGenerator_def, surfaceLogicalZ, commute_mkPauli_iff]
          simp [symplecticInner_def, binaryDot_def]
      · exact Commute.one_left _
      · intro _ _ _ _ h₁ h₂
        exact h₁.mul_left h₂
      · intro _ _ h
        exact h.inv_left
    have hinv :
        surfaceLogicalX L =
          mkPauli (-k) (fun _ ↦ false) (fun _ ↦ false) *
            (mkPauli k (fun _ ↦ false) (fun _ ↦ false) * surfaceLogicalX L) := by
      rw [← mul_assoc, mkPauli_mul]
      simp only [pauliMulPhase_false_false_left, Finset.sum_const_zero, neg_add_cancel, add_zero,
        Bool.false_xor]
      have h1 : mkPauli 0 (fun _ : Fin (surfaceDataCount L) ↦ false) (fun _ ↦ false) = 1 :=
        Subtype.ext pauliNUnitary_zero_false_false
      rw [h1, one_mul]
    have hcomm_neg : Commute (mkPauli (-k) (fun _ : Fin (surfaceDataCount L) ↦ false)
        (fun _ ↦ false)) (surfaceLogicalZ L) := by
      rw [surfaceLogicalZ, commute_mkPauli_iff]
      simp [symplecticInner_def, binaryDot_def]
    rw [hinv]
    exact hcomm_neg.mul_left hcomm_prod
  rw [surfaceLogicalX, surfaceLogicalZ, commute_mkPauli_iff] at hcomm
  let r₀ : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩
  let c₀ : Fin L := ⟨0, hL⟩
  have hinter :
      symplecticInner
        (fun q ↦ match (surfaceQubitEquiv L).symm q with
          | Sum.inl (r, _) => decide (r.val = L - 1)
          | Sum.inr _ => false)
        (fun _ ↦ false)
        (fun _ ↦ false)
        (fun q ↦ match (surfaceQubitEquiv L).symm q with
          | Sum.inl (_, c) => decide (c.val = 0)
          | Sum.inr _ => false) = 1 := by
    simp only [symplecticInner_def, binaryDot_def, Bool.false_and, boolToZMod2_false,
      Finset.sum_const_zero, add_zero]
    rw [← Equiv.sum_comp (surfaceQubitEquiv L), Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Bool.false_and, boolToZMod2_false, Finset.sum_const_zero,
      add_zero]
    have hterm : ∀ rc : Fin L × Fin L,
        boolToZMod2 (decide (rc.1.val = L - 1) && decide (rc.2.val = 0)) =
        if rc = (r₀, c₀) then (1 : ZMod 2) else 0 := by
      rintro ⟨r, c⟩
      by_cases hrc : (r, c) = (r₀, c₀)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc
        simp [r₀, c₀]
      · have hne : ¬(r.val = L - 1 ∧ c.val = 0) := fun ⟨hr, hc⟩ ↦
          hrc (Prod.ext (Fin.ext hr) (Fin.ext hc))
        by_cases hr : r.val = L - 1
        · have hc : c.val ≠ 0 := fun hc ↦ hne ⟨hr, hc⟩
          simp [hrc, hr, hc]
        · simp [hrc, hr]
    simp_rw [hterm]
    simp
  rw [hinter] at hcomm
  exact absurd hcomm (by decide)

end LogicalOperators

/-! ### 3. Local Plaquette Parity Expansion Lemmas -/

section CheckExpansions

private lemma sum_fin_prod_ite_two {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (f : α × β → ZMod 2) (p₁ p₂ : α × β) (v₁ v₂ : ZMod 2)
    (hf : ∀ x, f x = (if x = p₁ then v₁ else 0) + (if x = p₂ then v₂ else 0)) :
    ∑ x : α × β, f x = v₁ + v₂ := by
  simp_rw [hf, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_fin_prod_nat_eq {m n : ℕ} (p : ℕ × ℕ) (v : ZMod 2) :
    (∑ rc : Fin m × Fin n, if (rc.1.val, rc.2.val) = p then v else 0) =
      if p.1 < m ∧ p.2 < n then v else 0 := by
  by_cases hp : p.1 < m ∧ p.2 < n
  · have hq : ∀ rc : Fin m × Fin n,
        ((rc.1.val, rc.2.val) = p) ↔ rc = (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) := fun ⟨r, c⟩ ↦ by
      simp [Prod.ext_iff, Fin.ext_iff]
    simp [hp, hq]
  · have hq : ∀ rc : Fin m × Fin n, (rc.1.val, rc.2.val) ≠ p := fun ⟨r, c⟩ h ↦
      hp ⟨h ▸ r.isLt, h ▸ c.isLt⟩
    simp [hp, hq]

/-- Expansion of `binaryDot x (surfaceZCheck L (rz, cz))` into its 2 horizontal and up to 2
vertical incident data qubits. -/
theorem zCheck_binaryDot_expand (L : ℕ) (x : Fin (surfaceDataCount L) → Bool)
    (rz : Fin L) (cz : Fin (L - 1)) :
    binaryDot x (surfaceZCheck L (rz, cz)) =
      boolToZMod2 (x (hQubit L rz ⟨cz.val, by omega⟩)) +
        boolToZMod2 (x (hQubit L rz ⟨cz.val + 1, by omega⟩)) +
        (if hr0 : 0 < rz.val then
          boolToZMod2 (x (vQubit L ⟨rz.val - 1, by omega⟩ cz)) else 0) +
        (if hrL : rz.val + 1 < L then
          boolToZMod2 (x (vQubit L ⟨rz.val, by omega⟩ cz)) else 0) := by
  have hL2 : 2 ≤ L := by have := cz.isLt; omega
  have hrz : rz.val < L := rz.isLt
  have hcz : cz.val < L - 1 := cz.isLt
  let c0 : Fin L := ⟨cz.val, by omega⟩
  let c1 : Fin L := ⟨cz.val + 1, by omega⟩
  let v₁ : ZMod 2 := if hr0 : 0 < rz.val then
    boolToZMod2 (x (vQubit L ⟨rz.val - 1, by omega⟩ cz)) else 0
  let v₂ : ZMod 2 := if hrL : rz.val + 1 < L then
    boolToZMod2 (x (vQubit L ⟨rz.val, by omega⟩ cz)) else 0
  rw [binaryDot_def, ← Equiv.sum_comp (surfaceQubitEquiv L), Fintype.sum_sum_type]
  have hH := sum_fin_prod_ite_two
    (fun rc ↦ boolToZMod2 (x (surfaceQubitEquiv L (Sum.inl rc)) &&
      surfaceZCheck L (rz, cz) (surfaceQubitEquiv L (Sum.inl rc))))
    (rz, c0) (rz, c1) (boolToZMod2 (x (hQubit L rz c0))) (boolToZMod2 (x (hQubit L rz c1)))
    (fun ⟨r, c⟩ ↦ by
      change boolToZMod2 (x (hQubit L r c) && surfaceZCheck L (rz, cz) (hQubit L r c)) = _
      rw [surfaceZCheck_hQubit]
      by_cases h1 : (r, c) = (rz, c0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        have hne : c0 ≠ c1 := fun h ↦ by have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
        simp [hne, c0]
      · by_cases h2 : (r, c) = (rz, c1)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; simp [h1, c1]
        · have hv : ¬(r = rz ∧ (c.val = cz.val ∨ c.val = cz.val + 1)) := by
            rintro ⟨rfl, hc | hc⟩
            · exact h1 (Prod.ext rfl (Fin.ext hc))
            · exact h2 (Prod.ext rfl (Fin.ext hc))
          simp [h1, h2, hv])
  have hV : (∑ rc : Fin (L - 1) × Fin (L - 1),
      boolToZMod2 (x (surfaceQubitEquiv L (Sum.inr rc)) &&
        surfaceZCheck L (rz, cz) (surfaceQubitEquiv L (Sum.inr rc)))) = v₁ + v₂ := by
    have hpt : ∀ rc : Fin (L - 1) × Fin (L - 1),
        boolToZMod2 (x (surfaceQubitEquiv L (Sum.inr rc)) &&
          surfaceZCheck L (rz, cz) (surfaceQubitEquiv L (Sum.inr rc))) =
        (if (rc.1.val, rc.2.val) = (rz.val - 1, cz.val) then v₁ else 0) +
        (if (rc.1.val, rc.2.val) = (rz.val, cz.val) then v₂ else 0) := by
      rintro ⟨r, c⟩
      change boolToZMod2 (x (vQubit L r c) && surfaceZCheck L (rz, cz) (vQubit L r c)) = _
      rw [surfaceZCheck_vQubit]
      by_cases h1 : (r.val, c.val) = (rz.val - 1, cz.val)
      · obtain ⟨hr, hc⟩ := Prod.mk.inj h1
        have hc' : c = cz := Fin.ext hc
        by_cases hr0 : 0 < rz.val
        · have hr' : (⟨rz.val - 1, by omega⟩ : Fin (L - 1)) = r := Fin.ext hr.symm
          have hne : rz.val - 1 ≠ rz.val := by omega
          have hstep : rz.val - 1 + 1 = rz.val := by omega
          simp [v₁, hr0, hr', hc', hr, hne, hstep]
        · have hr' : (⟨0, by omega⟩ : Fin (L - 1)) = r := Fin.ext (by simp [hr]; omega)
          have hrz0 : rz.val = 0 := by omega
          have h1L : 1 < L := by omega
          simp [v₁, v₂, hrz0, h1L, hc', hr', hr]
      · by_cases h2 : (r.val, c.val) = (rz.val, cz.val)
        · obtain ⟨hr, hc⟩ := Prod.mk.inj h2
          have hrL : rz.val + 1 < L := by have := r.isLt; omega
          have hr' : (⟨rz.val, by omega⟩ : Fin (L - 1)) = r := Fin.ext hr.symm
          have hne : rz.val ≠ rz.val - 1 := fun h ↦ h1 (Prod.ext (hr.trans h) hc)
          simp [v₂, hrL, hr', Fin.ext hc, hr, hne]
        · have hv : ¬(c = cz ∧ (r.val + 1 = rz.val ∨ r.val = rz.val)) := by
            rintro ⟨rfl, hr | hr⟩
            · exact h1 (Prod.ext (by omega) rfl)
            · exact h2 (Prod.ext hr rfl)
          simp [h1, h2, hv]
    simp_rw [hpt, Finset.sum_add_distrib, sum_fin_prod_nat_eq]
    have hsub : rz.val - 1 < L - 1 := by omega
    by_cases hr0 : 0 < rz.val <;> by_cases hrL : rz.val + 1 < L <;>
      simp [v₁, v₂, hr0, hrL, hcz, hsub]
  rw [hH, hV]; dsimp [c0, c1, v₁, v₂]; ring

/-- Expansion of `binaryDot (surfaceXCheck L (rx, cx)) z` into its 2 horizontal and up to 2
vertical incident data qubits. -/
theorem xCheck_binaryDot_expand (L : ℕ) (z : Fin (surfaceDataCount L) → Bool)
    (rx : Fin (L - 1)) (cx : Fin L) :
    binaryDot (surfaceXCheck L (rx, cx)) z =
      boolToZMod2 (z (hQubit L ⟨rx.val, by omega⟩ cx)) +
        boolToZMod2 (z (hQubit L ⟨rx.val + 1, by omega⟩ cx)) +
        (if hc0 : 0 < cx.val then
          boolToZMod2 (z (vQubit L rx ⟨cx.val - 1, by omega⟩)) else 0) +
        (if hcL : cx.val + 1 < L then
          boolToZMod2 (z (vQubit L rx ⟨cx.val, by omega⟩)) else 0) := by
  have hL2 : 2 ≤ L := by have := rx.isLt; omega
  have hrx : rx.val < L - 1 := rx.isLt
  have hcx : cx.val < L := cx.isLt
  let r0 : Fin L := ⟨rx.val, by omega⟩
  let r1 : Fin L := ⟨rx.val + 1, by omega⟩
  let v₁ : ZMod 2 := if hc0 : 0 < cx.val then
    boolToZMod2 (z (vQubit L rx ⟨cx.val - 1, by omega⟩)) else 0
  let v₂ : ZMod 2 := if hcL : cx.val + 1 < L then
    boolToZMod2 (z (vQubit L rx ⟨cx.val, by omega⟩)) else 0
  rw [binaryDot_def, ← Equiv.sum_comp (surfaceQubitEquiv L), Fintype.sum_sum_type]
  have hH := sum_fin_prod_ite_two
    (fun rc ↦ boolToZMod2 (surfaceXCheck L (rx, cx) (surfaceQubitEquiv L (Sum.inl rc)) &&
      z (surfaceQubitEquiv L (Sum.inl rc))))
    (r0, cx) (r1, cx) (boolToZMod2 (z (hQubit L r0 cx))) (boolToZMod2 (z (hQubit L r1 cx)))
    (fun ⟨r, c⟩ ↦ by
      change boolToZMod2 (surfaceXCheck L (rx, cx) (hQubit L r c) && z (hQubit L r c)) = _
      rw [surfaceXCheck_hQubit]
      by_cases h1 : (r, c) = (r0, cx)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        have hne : r0 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
        simp [hne, r0]
      · by_cases h2 : (r, c) = (r1, cx)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; simp [h1, r1]
        · have hv : ¬((r.val = rx.val ∨ r.val = rx.val + 1) ∧ c = cx) := by
            rintro ⟨hr | hr, rfl⟩
            · exact h1 (Prod.ext (Fin.ext hr) rfl)
            · exact h2 (Prod.ext (Fin.ext hr) rfl)
          simp [h1, h2, hv])
  have hV : (∑ rc : Fin (L - 1) × Fin (L - 1),
      boolToZMod2 (surfaceXCheck L (rx, cx) (surfaceQubitEquiv L (Sum.inr rc)) &&
        z (surfaceQubitEquiv L (Sum.inr rc)))) = v₁ + v₂ := by
    have hpt : ∀ rc : Fin (L - 1) × Fin (L - 1),
        boolToZMod2 (surfaceXCheck L (rx, cx) (surfaceQubitEquiv L (Sum.inr rc)) &&
          z (surfaceQubitEquiv L (Sum.inr rc))) =
        (if (rc.1.val, rc.2.val) = (rx.val, cx.val - 1) then v₁ else 0) +
        (if (rc.1.val, rc.2.val) = (rx.val, cx.val) then v₂ else 0) := by
      rintro ⟨r, c⟩
      change boolToZMod2 (surfaceXCheck L (rx, cx) (vQubit L r c) && z (vQubit L r c)) = _
      rw [surfaceXCheck_vQubit]
      by_cases h1 : (r.val, c.val) = (rx.val, cx.val - 1)
      · obtain ⟨hr, hc⟩ := Prod.mk.inj h1
        have hr' : r = rx := Fin.ext hr
        by_cases hc0 : 0 < cx.val
        · have hc' : (⟨cx.val - 1, by omega⟩ : Fin (L - 1)) = c := Fin.ext hc.symm
          have hne : cx.val - 1 ≠ cx.val := by omega
          have hstep : cx.val - 1 + 1 = cx.val := by omega
          simp [v₁, hc0, hr', hc', hc, hne, hstep]
        · have hc' : (⟨0, by omega⟩ : Fin (L - 1)) = c := Fin.ext (by simp [hc]; omega)
          have hcx0 : cx.val = 0 := by omega
          have h1L : 1 < L := by omega
          simp [v₁, v₂, hcx0, h1L, hr', hc', hc]
      · by_cases h2 : (r.val, c.val) = (rx.val, cx.val)
        · obtain ⟨hr, hc⟩ := Prod.mk.inj h2
          have hcL : cx.val + 1 < L := by have := c.isLt; omega
          have hc' : (⟨cx.val, by omega⟩ : Fin (L - 1)) = c := Fin.ext hc.symm
          have hne : cx.val ≠ cx.val - 1 := fun h ↦ h1 (Prod.ext hr (hc.trans h))
          simp [v₂, hcL, Fin.ext hr, hc', hc, hne]
        · have hv : ¬(r = rx ∧ (c.val + 1 = cx.val ∨ c.val = cx.val)) := by
            rintro ⟨rfl, hc | hc⟩
            · exact h1 (Prod.ext rfl (by omega))
            · exact h2 (Prod.ext rfl hc)
          simp [h1, h2, hv]
    simp_rw [hpt, Finset.sum_add_distrib, sum_fin_prod_nat_eq]
    have hsub : cx.val - 1 < L - 1 := by omega
    by_cases hc0 : 0 < cx.val <;> by_cases hcL : cx.val + 1 < L <;>
      simp [v₁, v₂, hc0, hcL, hrx, hsub]
  rw [hH, hV]; dsimp [r0, r1, v₁, v₂]; ring

end CheckExpansions

/-! ### 4. Bridge to Canonical `QuantumCoding.CSSCode.surfaceCode` -/

section CanonicalSurfaceBridge

/-- Embed a `CSSCode n` into PaperLib's canonical `QuantumCoding.CSSCode` over `ZMod 2`. -/
def CSSCode.toQuantumCodingCSSCode {n : ℕ} (C : CSSCode n) :
    QuantumCoding.CSSCode (Fin n) (Fin C.numXChecks) (Fin C.numZChecks) where
  hX := Matrix.of fun i q ↦ boolToZMod2 (C.xChecks i q)
  hZ := Matrix.of fun j q ↦ boolToZMod2 (C.zChecks j q)

@[simp]
lemma CSSCode.toQuantumCodingCSSCode_hX_apply {n : ℕ} (C : CSSCode n)
    (i : Fin C.numXChecks) (q : Fin n) :
    C.toQuantumCodingCSSCode.hX i q = boolToZMod2 (C.xChecks i q) := rfl

@[simp]
lemma CSSCode.toQuantumCodingCSSCode_hZ_apply {n : ℕ} (C : CSSCode n)
    (j : Fin C.numZChecks) (q : Fin n) :
    C.toQuantumCodingCSSCode.hZ j q = boolToZMod2 (C.zChecks j q) := rfl

private lemma boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- `C.toQuantumCodingCSSCode` satisfies PaperLib's matrix orthogonality condition
`hX * hZᵀ = 0`. -/
theorem CSSCode.toQuantumCodingCSSCode_commutes {n : ℕ} (C : CSSCode n) :
    C.toQuantumCodingCSSCode.Commutes := by
  rw [QuantumCoding.CSSCode.commutes_iff_dotProduct]
  intro i j
  have h := C.checks_commute i j
  simpa [Matrix.row_apply, dotProduct, binaryDot_def, boolToZMod2_and] using h

/-- Qubit index equivalence identifying `Fin (surfaceDataCount L)` with the hypergraph-product
qubit index set of `QuantumCoding.CSSCode.surfaceCode (L - 1) (L - 1)`. -/
def surfaceCodeQubitEquiv {L : ℕ} (hL : 1 ≤ L) :
    Fin (surfaceDataCount L) ≃
      (Fin ((L - 1) + 1) × Fin ((L - 1) + 1)) ⊕ (Fin (L - 1) × Fin (L - 1)) :=
  (surfaceQubitEquiv L).symm.trans
    ((Equiv.prodCongr (finCongr (by omega)) (finCongr (by omega))).sumCongr (Equiv.refl _))

/-- Under Hadamard duality (`hX ↔ hZ`), each $X$-stabilizer row of `surfaceCSSCode L` agrees
entrywise with the corresponding $Z$-check row of
`QuantumCoding.CSSCode.surfaceCode (L - 1) (L - 1)`. -/
theorem surfaceCSSCode_hX_eq_surfaceCode_dual_hX {L : ℕ} (hL : 1 ≤ L)
    (rx : Fin (L - 1)) (cx : Fin L) (q : Fin (surfaceDataCount L)) :
    (surfaceCSSCode L).toQuantumCodingCSSCode.hX (finProdFinEquiv (rx, cx)) q =
      (QuantumCoding.CSSCode.surfaceCode (L - 1) (L - 1)).hZ
        (rx, ⟨cx.val, by omega⟩) (surfaceCodeQubitEquiv hL q) := by
  change boolToZMod2 (surfaceXCheck L (finProdFinEquiv.symm (finProdFinEquiv (rx, cx))) q) = _
  rw [Equiv.symm_apply_apply]
  simp only [surfaceXCheck, surfaceCodeQubitEquiv, Equiv.trans_apply,
    QuantumCoding.CSSCode.surfaceCode_def, QuantumCoding.CSSCode.hgpCode_hZ]
  rcases (surfaceQubitEquiv L).symm q with ⟨r, c⟩ | ⟨r, c⟩
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply, Prod.map_apply,
      finCongr_apply, QuantumCoding.CSSCode.hgpHZ_apply_inl,
      QuantumCoding.CSSCode.repetitionParityCheck_apply, boolToZMod2_def, Fin.val_cast]
    split_ifs <;> simp_all [Fin.ext_iff]
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
      QuantumCoding.CSSCode.hgpHZ_apply_inr, QuantumCoding.CSSCode.repetitionParityCheck_apply,
      boolToZMod2_def]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- Under Hadamard duality (`hX ↔ hZ`), each $Z$-stabilizer row of `surfaceCSSCode L` agrees
entrywise with the corresponding $X$-check row of
`QuantumCoding.CSSCode.surfaceCode (L - 1) (L - 1)`. -/
theorem surfaceCSSCode_hZ_eq_surfaceCode_dual_hZ {L : ℕ} (hL : 1 ≤ L)
    (rz : Fin L) (cz : Fin (L - 1)) (q : Fin (surfaceDataCount L)) :
    (surfaceCSSCode L).toQuantumCodingCSSCode.hZ (finProdFinEquiv (rz, cz)) q =
      (QuantumCoding.CSSCode.surfaceCode (L - 1) (L - 1)).hX
        (⟨rz.val, by omega⟩, cz) (surfaceCodeQubitEquiv hL q) := by
  change boolToZMod2 (surfaceZCheck L (finProdFinEquiv.symm (finProdFinEquiv (rz, cz))) q) = _
  rw [Equiv.symm_apply_apply]
  simp only [surfaceZCheck, surfaceCodeQubitEquiv, Equiv.trans_apply,
    QuantumCoding.CSSCode.surfaceCode_def, QuantumCoding.CSSCode.hgpCode_hX]
  rcases (surfaceQubitEquiv L).symm q with ⟨r, c⟩ | ⟨r, c⟩
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply, Prod.map_apply,
      finCongr_apply, QuantumCoding.CSSCode.hgpHX_apply_inl,
      QuantumCoding.CSSCode.repetitionParityCheck_apply, boolToZMod2_def, Fin.val_cast]
    split_ifs <;> simp_all [Fin.ext_iff]
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
      QuantumCoding.CSSCode.hgpHX_apply_inr, QuantumCoding.CSSCode.repetitionParityCheck_apply,
      boolToZMod2_def]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

end CanonicalSurfaceBridge

end Papers.arxiv_2509_06756
