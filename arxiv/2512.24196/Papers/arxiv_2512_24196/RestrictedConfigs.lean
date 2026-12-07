module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24196.PyramidPartitions
public import PaperLib.AlgebraicGeometry.DonaldsonThomas.InterlacingMaya

/-!
# Restricted Pyramid Configurations and Signed Slice Interlacing

Formalization of Section 3.1 of Yijie Lin, *On the 1-leg Donaldson-Thomas
$\mathbb{Z}_2\times\mathbb{Z}_2$-vertex* (`arXiv:2512.24196v2`), together with the $l$-shifted
grids, restricted pyramid configurations, and slice-realization results from Section 3.3, under
standard Lean axioms.

## Source correspondence
- Def 3.1 & slices: `IsRestrictedPyramidConfig`, `rpcDiagSlice`, `rpcAntiDiagSlice`.
- `\label{charge0}`, Def 3.3, Def 3.5, `\label{interlacing-emptyset}`:
  `mayaEdgeSeq_charge_zero`, `IsInterlacingFirstType`, `IsInterlacingSecondType`, `IsDiagType`,
  `IsAntiDiagType`, `HasSymmetricInterlacing`, `PyramidPartition.hasSymmetricInterlacing_bot`.
- `\label{antidiagonal-diagonal}`: `antiDiagBrick_two_mul_le_zero_of_le` ..
  `antiDiagBrick_two_mul_sub_one_pos_of_ge` (all 8 cases).
- `\label{empty-case}`, `\label{generalization of RPC notions}`:
  `eps1`..`eps4`, `eps1Inf`..`eps4Inf`, `rho1`, `rho2`, `eq_bot_iff_epsInf_eq_zero`,
  `eq_bot_iff_rho_eq_zero`, `antiDiagGridSetL`, `diagGridSetL`, `antiDiagUniformGrid`,
  `diagUniformGrid`.
- `\label{dfn-antidiag-diag-RPC}`,
  `\label{generalized-RPC-interlacing}`: `antiDiagRPCL`, `diagRPCL`, `antiDiagRPCSliceL`,
  `diagRPCSliceL`, `isInterlacingSecondType_antiDiagRPCSliceL`,
  `isInterlacingSecondType_diagRPCSliceL`, `rpcClassPlusL`, `rpcClassMinusL`,
  `exists_pyramidPartition_antiDiagRPCSliceL_eq`, `exists_pyramidPartition_diagRPCSliceL_eq`,
  `rpcClassPlusLEquiv`, `rpcClassMinusLEquiv`.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2512_24196

open scoped BigOperators

/-! ### 1. Restricted pyramid configurations and slices (Definition 3.1) -/

private lemma zero_mem_of_ne_bot {η : YoungDiagram} (h : η ≠ ⊥) : (0, 0) ∈ η := by
  by_contra hnot; refine h (YoungDiagram.ext (Finset.ext fun ⟨r, c⟩ ↦ ?_))
  simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
  exact fun hrc ↦ hnot (η.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le r, Nat.zero_le c⟩) hrc)
/-- **Definition 3.1**: $\bm{\wp} \subseteq \mathfrak{B}$ is a **restricted pyramid configuration**
if $\bm{\wp} \subseteq \pi$ for some pyramid partition $\pi \in \mathfrak{P}$. -/
@[expose] def IsRestrictedPyramidConfig (℘ : Finset Brick) : Prop :=
  ∃ π : PyramidPartition, ℘ ⊆ π.bricks
theorem PyramidPartition.isRestrictedPyramidConfig_bricks (π : PyramidPartition) :
    IsRestrictedPyramidConfig π.bricks := ⟨π, Finset.Subset.rfl⟩
@[simp] theorem isRestrictedPyramidConfig_empty : IsRestrictedPyramidConfig ∅ :=
  ⟨⊥, Finset.empty_subset _⟩
theorem IsRestrictedPyramidConfig.mono {℘₁ ℘₂ : Finset Brick} (h : ℘₁ ⊆ ℘₂)
    (h₂ : IsRestrictedPyramidConfig ℘₂) : IsRestrictedPyramidConfig ℘₁ :=
  let ⟨π, hπ⟩ := h₂; ⟨π, h.trans hπ⟩
/-- A restricted pyramid configuration need not be a pyramid partition: $\{\mathbf{S}_1(0, 0)\}$
lies inside a pyramid partition but omits the origin brick $[\,]$. -/
theorem exists_isRestrictedPyramidConfig_not_pyramidPartition :
    ∃ ℘ : Finset Brick, IsRestrictedPyramidConfig ℘ ∧ ¬ ∃ π : PyramidPartition, π.bricks = ℘ := by
  obtain ⟨π, _, _, h1, _, _⟩ := exists_nontrivial_multiSlice_pyramidPartition
  have hne : π.diagYoungDiagram 1 ≠ ⊥ := fun hb ↦ by rw [hb] at h1; exact absurd h1 (by decide)
  have hmem : diagBrick 1 0 0 ∈ π.bricks := PyramidPartition.mem_bricks.mpr
    (PyramidPartition.mem_diagYoungDiagram.mp (zero_mem_of_ne_bot hne))
  refine ⟨{diagBrick 1 0 0}, ⟨π, Finset.singleton_subset_iff.mpr hmem⟩, fun ⟨π₀, hπ₀⟩ ↦ ?_⟩
  have hempty := π₀.emptyBrick_mem_of_nonempty (hπ₀ ▸ Finset.singleton_nonempty _)
  rw [← PyramidPartition.mem_bricks, hπ₀, Finset.mem_singleton] at hempty
  have hz := congrArg (fun b ↦ (brickPos b).2.2) hempty; simp at hz
/-- The $k$-th diagonal slice $\bm{\wp}_k = \{b \in \bm{\wp} \mid x - y = k\}$. -/
@[expose] def rpcDiagSlice (℘ : Finset Brick) (k : ℤ) : Finset Brick :=
  ℘.filter fun b ↦ (brickPos b).1 - (brickPos b).2.1 = k
/-- The $k$-th antidiagonal slice $\widetilde{\bm{\wp}}_k = \{b \in \bm{\wp} \mid x + y = k\}$. -/
@[expose] def rpcAntiDiagSlice (℘ : Finset Brick) (k : ℤ) : Finset Brick :=
  ℘.filter fun b ↦ (brickPos b).1 + (brickPos b).2.1 = k
@[simp] theorem mem_rpcDiagSlice {℘ : Finset Brick} {k : ℤ} {b : Brick} :
    b ∈ rpcDiagSlice ℘ k ↔ b ∈ ℘ ∧ (brickPos b).1 - (brickPos b).2.1 = k := Finset.mem_filter
@[simp] theorem mem_rpcAntiDiagSlice {℘ : Finset Brick} {k : ℤ} {b : Brick} :
    b ∈ rpcAntiDiagSlice ℘ k ↔ b ∈ ℘ ∧ (brickPos b).1 + (brickPos b).2.1 = k := Finset.mem_filter
theorem rpcDiagSlice_eq_inter_of_subset {℘ : Finset Brick} {π : PyramidPartition}
    (h : ℘ ⊆ π.bricks) (k : ℤ) : rpcDiagSlice ℘ k = ℘ ∩ π.diagSliceSet k := by
  ext b; simp only [mem_rpcDiagSlice, Finset.mem_inter, PyramidPartition.mem_diagSliceSet,
    ← PyramidPartition.mem_bricks]
  exact ⟨fun ⟨hb, hk⟩ ↦ ⟨hb, h hb, hk⟩, fun ⟨hb, _, hk⟩ ↦ ⟨hb, hk⟩⟩
theorem rpcAntiDiagSlice_eq_inter_of_subset {℘ : Finset Brick} {π : PyramidPartition}
    (h : ℘ ⊆ π.bricks) (k : ℤ) : rpcAntiDiagSlice ℘ k = ℘ ∩ π.antiDiagSliceSet k := by
  ext b; simp only [mem_rpcAntiDiagSlice, Finset.mem_inter, PyramidPartition.mem_antiDiagSliceSet,
    ← PyramidPartition.mem_bricks]
  exact ⟨fun ⟨hb, hk⟩ ↦ ⟨hb, h hb, hk⟩, fun ⟨hb, _, hk⟩ ↦ ⟨hb, hk⟩⟩
@[simp] theorem rpcDiagSlice_bricks (π : PyramidPartition) (k : ℤ) :
    rpcDiagSlice π.bricks k = π.diagSliceSet k := by
  ext b; simp [mem_rpcDiagSlice, PyramidPartition.mem_diagSliceSet]
@[simp] theorem rpcAntiDiagSlice_bricks (π : PyramidPartition) (k : ℤ) :
    rpcAntiDiagSlice π.bricks k = π.antiDiagSliceSet k := by
  ext b; simp [mem_rpcAntiDiagSlice, PyramidPartition.mem_antiDiagSliceSet]

/-! ### 2. Maya charge zero and signed interlacing types (Remark 3.2, Defs 3.3–3.6, Remark 3.7) -/

/-- **Remark 3.2**: $S(\nu)_+ = \{t \in \mathbb{Z} \mid \nu(t)=1, t\ge 0\}$. -/
theorem mayaPosBeads_coe_eq (ν : YoungDiagram) :
    (ν.mayaPosBeads : Set ℤ) = {t : ℤ | ν.edgeSeq t = 1 ∧ 0 ≤ t} := by ext t; simp [and_comm]
/-- **Remark 3.2**: $S(\nu)_- = \{t \in \mathbb{Z} \mid \nu(t)=-1, t<0\}$. -/
theorem mayaNegHoles_coe_eq (ν : YoungDiagram) :
    (ν.mayaNegHoles : Set ℤ) = {t : ℤ | ν.edgeSeq t = -1 ∧ t < 0} := by ext t; simp [and_comm]
/-- **Remark 3.2**: stabilization and $|S(\nu)_+| = |S(\nu)_-|$ for $\nu(t)$. -/
theorem mayaEdgeSeq_charge_zero (ν : YoungDiagram) :
    (∀ t : ℤ, (ν.rowLen 0 : ℤ) ≤ t → ν.edgeSeq t = -1) ∧
    (∀ t : ℤ, t < -(ν.colLen 0 : ℤ) → ν.edgeSeq t = 1) ∧
    ν.mayaPosBeads.card = ν.mayaNegHoles.card :=
  ⟨fun _ ↦ YoungDiagram.edgeSeq_eq_neg_one_of_ge, fun _ ↦ YoungDiagram.edgeSeq_eq_one_of_lt,
   ν.card_mayaPosBeads_eq_card_mayaNegHoles⟩

/-- **Definition 3.4**: interlacing property of the first type $\nu$,
$\eta_k \prec\succ_{\nu'(-k)} \eta_{k-1}$ for all $k \in \mathbb{Z}$. -/
@[expose] def IsInterlacingFirstType (ν : YoungDiagram) (η : ℤ → YoungDiagram) : Prop :=
  ∀ k : ℤ, YoungDiagram.SignedInterlaced (ν.transpose.edgeSeq (-k)) (η k) (η (k - 1))
/-- **Definition 3.4**: interlacing property of the second type $\nu$,
$\eta_{2k} \prec\succ'_{\nu'(-2k)} \eta_{2k-1}$ and
$\eta_{2k+1} \prec\succ_{\nu'(-2k-1)} \eta_{2k}$ for all $k \in \mathbb{Z}$. -/
@[expose] def IsInterlacingSecondType (ν : YoungDiagram) (η : ℤ → YoungDiagram) : Prop :=
  ∀ k : ℤ,
    YoungDiagram.SignedColInterlaced (ν.transpose.edgeSeq (-2 * k)) (η (2 * k)) (η (2 * k - 1)) ∧
    YoungDiagram.SignedInterlaced (ν.transpose.edgeSeq (-2 * k - 1)) (η (2 * k + 1)) (η (2 * k))

private lemma transpose_bot : (⊥ : YoungDiagram).transpose = ⊥ :=
  YoungDiagram.ext (Finset.ext fun ⟨_, _⟩ ↦ by simp)
private lemma transpose_eq_bot_iff {ν : YoungDiagram} : ν.transpose = ⊥ ↔ ν = ⊥ :=
  ⟨fun h ↦ by simpa [transpose_bot] using congrArg YoungDiagram.transpose h,
   fun h ↦ h ▸ transpose_bot⟩
@[simp] theorem isInterlacingSecondType_bot_iff (η : ℤ → YoungDiagram) :
    IsInterlacingSecondType ⊥ η ↔ IsPyramidInterlacingChain η := by
  rw [IsInterlacingSecondType, transpose_bot, isPyramidInterlacingChain_iff_signedInterlaced_bot]

/-- Slice $\bm{\wp}_k$ forms $\eta$ shifted by $(i_0, j_0) \in \mathbb{N}^2$. -/
@[expose] def IsShiftedDiagSlice (℘ : Finset Brick) (k : ℤ) (η : YoungDiagram) : Prop :=
  ∃ i₀ j₀ : ℕ, ∀ i j : ℕ, diagBrick k i j ∈ ℘ ↔ i₀ ≤ i ∧ j₀ ≤ j ∧ (i - i₀, j - j₀) ∈ η
/-- Slice $\widetilde{\bm{\wp}}_k$ forms $\eta$ shifted by $(i_0, j_0) \in \mathbb{N}^2$. -/
@[expose] def IsShiftedAntiDiagSlice (℘ : Finset Brick) (k : ℤ) (η : YoungDiagram) : Prop :=
  ∃ i₀ j₀ : ℕ, ∀ i j : ℕ, antiDiagBrick k i j ∈ ℘ ↔ i₀ ≤ i ∧ j₀ ≤ j ∧ (i - i₀, j - j₀) ∈ η

private lemma shifted_youngDiagram_unique {P : ℕ → ℕ → Prop} {η₁ η₂ : YoungDiagram}
    {i₁ j₁ i₂ j₂ : ℕ}
    (h₁ : ∀ i j, P i j ↔ i₁ ≤ i ∧ j₁ ≤ j ∧ (i - i₁, j - j₁) ∈ η₁)
    (h₂ : ∀ i j, P i j ↔ i₂ ≤ i ∧ j₂ ≤ j ∧ (i - i₂, j - j₂) ∈ η₂) : η₁ = η₂ := by
  by_cases hemp1 : η₁ = ⊥
  · by_contra hne2; have h0 := zero_mem_of_ne_bot (hemp1 ▸ Ne.symm hne2)
    have hp : P i₂ j₂ := (h₂ i₂ j₂).mpr ⟨le_rfl, le_rfl, by simpa using h0⟩
    exact YoungDiagram.notMem_bot _ (hemp1 ▸ ((h₁ i₂ j₂).mp hp).2.2)
  · have hp1 : P i₁ j₁ :=
      (h₁ i₁ j₁).mpr ⟨le_rfl, le_rfl, by simpa using zero_mem_of_ne_bot hemp1⟩
    obtain ⟨hi₂₁, hj₂₁, hmem2⟩ := (h₂ i₁ j₁).mp hp1
    have h0_2 : (0, 0) ∈ η₂ :=
      η₂.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩) hmem2
    obtain ⟨hi₁₂, hj₁₂, _⟩ := (h₁ i₂ j₂).mp ((h₂ i₂ j₂).mpr ⟨le_rfl, le_rfl, by simpa using h0_2⟩)
    obtain rfl : i₁ = i₂ := le_antisymm hi₁₂ hi₂₁
    obtain rfl : j₁ = j₂ := le_antisymm hj₁₂ hj₂₁
    refine YoungDiagram.ext (Finset.ext fun ⟨r, c⟩ ↦ ?_)
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]
    have eq1 := h₁ (r + i₁) (c + j₁); have eq2 := h₂ (r + i₁) (c + j₁)
    simp only [Nat.le_add_left, Nat.add_sub_cancel, true_and] at eq1 eq2; exact eq1.symm.trans eq2

theorem IsShiftedDiagSlice.unique {℘ : Finset Brick} {k : ℤ} {η₁ η₂ : YoungDiagram}
    (h₁ : IsShiftedDiagSlice ℘ k η₁) (h₂ : IsShiftedDiagSlice ℘ k η₂) : η₁ = η₂ :=
  let ⟨_, _, h₁⟩ := h₁; let ⟨_, _, h₂⟩ := h₂; shifted_youngDiagram_unique h₁ h₂
theorem IsShiftedAntiDiagSlice.unique {℘ : Finset Brick} {k : ℤ} {η₁ η₂ : YoungDiagram}
    (h₁ : IsShiftedAntiDiagSlice ℘ k η₁) (h₂ : IsShiftedAntiDiagSlice ℘ k η₂) : η₁ = η₂ :=
  let ⟨_, _, h₁⟩ := h₁; let ⟨_, _, h₂⟩ := h₂; shifted_youngDiagram_unique h₁ h₂

/-- **Definition 3.5**: $\bm{\wp}$ is of **diagonal type $\nu$**. -/
@[expose] def IsDiagType (ν : YoungDiagram) (℘ : Finset Brick) : Prop :=
  IsRestrictedPyramidConfig ℘ ∧
    ∃ η : ℤ → YoungDiagram, (∀ k : ℤ, IsShiftedDiagSlice ℘ k (η k)) ∧ IsInterlacingSecondType ν η
/-- **Definition 3.5**: $\bm{\wp}$ is of **antidiagonal type $\nu$**. -/
@[expose] def IsAntiDiagType (ν : YoungDiagram) (℘ : Finset Brick) : Prop :=
  IsRestrictedPyramidConfig ℘ ∧
    ∃ η : ℤ → YoungDiagram,
      (∀ k : ℤ, IsShiftedAntiDiagSlice ℘ k (η k)) ∧ IsInterlacingSecondType ν η
/-- **Definition 3.6**: symmetric interlacing of $\nu$. -/
@[expose] def HasSymmetricInterlacing (ν : YoungDiagram) (℘ : Finset Brick) : Prop :=
  IsAntiDiagType ν ℘ ∧ IsDiagType ν ℘
/-- **Remark 3.7**: every $\pi \in \mathfrak{P}$ has the
symmetric interlacing property of type $\emptyset$. -/
theorem PyramidPartition.hasSymmetricInterlacing_bot (π : PyramidPartition) :
    HasSymmetricInterlacing ⊥ π.bricks :=
  ⟨⟨π.isRestrictedPyramidConfig_bricks, π.antiDiagYoungDiagram,
      fun k ↦ ⟨0, 0, fun i j ↦ by simp [PyramidPartition.mem_antiDiagYoungDiagram]⟩,
      (isInterlacingSecondType_bot_iff _).mpr π.isPyramidInterlacingChain_antiDiagYoungDiagram⟩,
    ⟨π.isRestrictedPyramidConfig_bricks, π.diagYoungDiagram,
      fun k ↦ ⟨0, 0, fun i j ↦ by simp [PyramidPartition.mem_diagYoungDiagram]⟩,
      (isInterlacingSecondType_bot_iff _).mpr π.isPyramidInterlacingChain_diagYoungDiagram⟩⟩

/-! ### 3. Antidiagonal-to-diagonal brick transformation (Lemma 3.8) -/

private lemma sliceParitySign_even (m : ℤ) (h : m % 2 = 0) : sliceParitySign m = 0 :=
  ite_eq_left h
private lemma sliceParitySign_odd_pos (m : ℤ) (h : m % 2 ≠ 0) (hp : 0 < m) :
    sliceParitySign m = 1 := (ite_eq_right h).trans (ite_eq_left hp)
private lemma sliceParitySign_odd_le (m : ℤ) (h : m % 2 ≠ 0) (hn : ¬(0 < m)) :
    sliceParitySign m = -1 := (ite_eq_right h).trans (ite_eq_right hn)
/-- **Lemma 3.8, case 1** ($k \le 0, i \le j$). -/
theorem antiDiagBrick_two_mul_le_zero_of_le {k : ℤ} {i j : ℕ} (hk : k ≤ 0) (hij : i ≤ j) :
    antiDiagBrick (2 * k) i j = diagBrick (-2 * ((j : ℤ) - (i : ℤ))) i (i + (-k).toNat) := by
  apply brickPos_injective; rw [brickPos_antiDiagBrick, brickPos_diagBrick,
    sliceParitySign_even _ (by omega), sliceParitySign_even _ (by omega), Prod.ext_iff,
    Prod.ext_iff]; dsimp only; exact ⟨by omega, by omega, by omega⟩
/-- **Lemma 3.8, case 2** ($k \le 0, j \le i$). -/
theorem antiDiagBrick_two_mul_le_zero_of_ge {k : ℤ} {i j : ℕ} (hk : k ≤ 0) (hij : j ≤ i) :
    antiDiagBrick (2 * k) i j = diagBrick (2 * ((i : ℤ) - (j : ℤ))) j (j + (-k).toNat) := by
  apply brickPos_injective; rw [brickPos_antiDiagBrick, brickPos_diagBrick,
    sliceParitySign_even _ (by omega), sliceParitySign_even _ (by omega), Prod.ext_iff,
    Prod.ext_iff]; dsimp only; exact ⟨by omega, by omega, by omega⟩
/-- **Lemma 3.8, case 3** ($k \le 0, i \le j$). -/
theorem antiDiagBrick_two_mul_sub_one_le_zero_of_le {k : ℤ} {i j : ℕ} (hk : k ≤ 0) (hij : i ≤ j) :
    antiDiagBrick (2 * k - 1) i j =
      diagBrick (-2 * ((j : ℤ) - (i : ℤ)) - 1) i (i + (-k).toNat) := by
  apply brickPos_injective; rw [brickPos_antiDiagBrick, brickPos_diagBrick,
    sliceParitySign_odd_le _ (by omega) (by omega), sliceParitySign_odd_le _ (by omega) (by omega),
    Prod.ext_iff, Prod.ext_iff]; dsimp only; exact ⟨by omega, by omega, by omega⟩
/-- **Lemma 3.8, case 4** ($k \le 0, j < i$). -/
theorem antiDiagBrick_two_mul_sub_one_le_zero_of_gt {k : ℤ} {i j : ℕ} (hk : k ≤ 0) (hij : j < i) :
    antiDiagBrick (2 * k - 1) i j =
      diagBrick (2 * ((i : ℤ) - (j : ℤ)) - 1) j (j + (-k).toNat + 1) := by
  apply brickPos_injective; rw [brickPos_antiDiagBrick, brickPos_diagBrick,
    sliceParitySign_odd_le _ (by omega) (by omega), sliceParitySign_odd_pos _ (by omega) (by omega),
    Prod.ext_iff, Prod.ext_iff]; dsimp only; exact ⟨by omega, by omega, by omega⟩
/-- **Lemma 3.8, case 5** ($0 < k, i \le j$). -/
theorem antiDiagBrick_two_mul_pos_of_le {k : ℤ} {i j : ℕ} (hk : 0 < k) (hij : i ≤ j) :
    antiDiagBrick (2 * k) i j = diagBrick (-2 * ((j : ℤ) - (i : ℤ))) (i + k.toNat) i := by
  apply brickPos_injective; rw [brickPos_antiDiagBrick, brickPos_diagBrick,
    sliceParitySign_even _ (by omega), sliceParitySign_even _ (by omega), Prod.ext_iff,
    Prod.ext_iff]; dsimp only; exact ⟨by omega, by omega, by omega⟩
/-- **Lemma 3.8, case 6** ($0 < k, j \le i$). -/
theorem antiDiagBrick_two_mul_pos_of_ge {k : ℤ} {i j : ℕ} (hk : 0 < k) (hij : j ≤ i) :
    antiDiagBrick (2 * k) i j = diagBrick (2 * ((i : ℤ) - (j : ℤ))) (j + k.toNat) j := by
  apply brickPos_injective; rw [brickPos_antiDiagBrick, brickPos_diagBrick,
    sliceParitySign_even _ (by omega), sliceParitySign_even _ (by omega), Prod.ext_iff,
    Prod.ext_iff]; dsimp only; exact ⟨by omega, by omega, by omega⟩
/-- **Lemma 3.8, case 7** ($0 < k, i < j$). -/
theorem antiDiagBrick_two_mul_sub_one_pos_of_lt {k : ℤ} {i j : ℕ} (hk : 0 < k) (hij : i < j) :
    antiDiagBrick (2 * k - 1) i j =
      diagBrick (-2 * ((j : ℤ) - (i : ℤ) - 1) - 1) (i + k.toNat) i := by
  apply brickPos_injective; rw [brickPos_antiDiagBrick, brickPos_diagBrick,
    sliceParitySign_odd_pos _ (by omega) (by omega), sliceParitySign_odd_le _ (by omega) (by omega),
    Prod.ext_iff, Prod.ext_iff]; dsimp only; exact ⟨by omega, by omega, by omega⟩
/-- **Lemma 3.8, case 8** ($0 < k, j \le i$). -/
theorem antiDiagBrick_two_mul_sub_one_pos_of_ge {k : ℤ} {i j : ℕ} (hk : 0 < k) (hij : j ≤ i) :
    antiDiagBrick (2 * k - 1) i j =
      diagBrick (2 * ((i : ℤ) - (j : ℤ) + 1) - 1) (j + (k - 1).toNat) j := by
  apply brickPos_injective; rw [brickPos_antiDiagBrick, brickPos_diagBrick,
    sliceParitySign_odd_pos _ (by omega) (by omega),
    sliceParitySign_odd_pos _ (by omega) (by omega), Prod.ext_iff, Prod.ext_iff]
  dsimp only; exact ⟨by omega, by omega, by omega⟩

/-! ### 4. Shift counters $\varepsilon_1..\varepsilon_4$, $\rho_1, \rho_2$, and grid regions -/

/-- Shift counter $\varepsilon_1(\nu; i) = \sum_{t=0}^i \frac{\nu'(2t)+1}{2}$ ($0$ for $i < 0$). -/
@[expose] def eps1 (ν : YoungDiagram) (i : ℤ) : ℕ :=
  ∑ t ∈ Finset.Icc 0 i, ((ν.transpose.edgeSeq (2 * t) + 1) / 2).toNat
/-- Shift counter $\varepsilon_2(\nu; i) = \sum_{t=0}^i \frac{\nu'(2t+1)+1}{2}$ ($0$ for $i<0$). -/
@[expose] def eps2 (ν : YoungDiagram) (i : ℤ) : ℕ :=
  ∑ t ∈ Finset.Icc 0 i, ((ν.transpose.edgeSeq (2 * t + 1) + 1) / 2).toNat
/-- Shift counter $\varepsilon_3(\nu; j) = \sum_{t=1}^j \frac{1-\nu'(-2t)}{2}$ ($0$ for $j<1$). -/
@[expose] def eps3 (ν : YoungDiagram) (j : ℤ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 j, ((1 - ν.transpose.edgeSeq (-2 * t)) / 2).toNat
/-- Shift counter $\varepsilon_4(\nu; j) = \sum_{t=1}^j \frac{1-\nu'(-2t+1)}{2}$ ($0$ for $j<1$). -/
@[expose] def eps4 (ν : YoungDiagram) (j : ℤ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 j, ((1 - ν.transpose.edgeSeq (-2 * t + 1)) / 2).toNat

@[simp] theorem eps1_of_lt_zero (ν : YoungDiagram) {i : ℤ} (hi : i < 0) : eps1 ν i = 0 := by
  simp [eps1, Finset.Icc_eq_empty (by omega : ¬(0 ≤ i))]
@[simp] theorem eps2_of_lt_zero (ν : YoungDiagram) {i : ℤ} (hi : i < 0) : eps2 ν i = 0 := by
  simp [eps2, Finset.Icc_eq_empty (by omega : ¬(0 ≤ i))]
@[simp] theorem eps3_of_lt_one (ν : YoungDiagram) {j : ℤ} (hj : j < 1) : eps3 ν j = 0 := by
  simp [eps3, Finset.Icc_eq_empty (by omega : ¬(1 ≤ j))]
@[simp] theorem eps4_of_lt_one (ν : YoungDiagram) {j : ℤ} (hj : j < 1) : eps4 ν j = 0 := by
  simp [eps4, Finset.Icc_eq_empty (by omega : ¬(1 ≤ j))]

@[simp] theorem eps1_bot (i : ℤ) : eps1 ⊥ i = 0 := Finset.sum_eq_zero fun _ ht ↦ by
  have := (Finset.mem_Icc.mp ht).1; rw [transpose_bot, YoungDiagram.edgeSeq_bot]; split_ifs<;>omega
@[simp] theorem eps2_bot (i : ℤ) : eps2 ⊥ i = 0 := Finset.sum_eq_zero fun _ ht ↦ by
  have := (Finset.mem_Icc.mp ht).1; rw [transpose_bot, YoungDiagram.edgeSeq_bot]; split_ifs<;>omega
@[simp] theorem eps3_bot (j : ℤ) : eps3 ⊥ j = 0 := Finset.sum_eq_zero fun _ ht ↦ by
  have := (Finset.mem_Icc.mp ht).1; rw [transpose_bot, YoungDiagram.edgeSeq_bot]; split_ifs<;>omega
@[simp] theorem eps4_bot (j : ℤ) : eps4 ⊥ j = 0 := Finset.sum_eq_zero fun _ ht ↦ by
  have := (Finset.mem_Icc.mp ht).1; rw [transpose_bot, YoungDiagram.edgeSeq_bot]; split_ifs<;>omega

private lemma sum_Icc_step {a i : ℤ} (g : ℤ → ℤ) (hg : ∀ t, g t = 0 ∨ g t = 1) :
    ((∑ t ∈ Finset.Icc a (i + 1), (g t).toNat : ℕ) : ℤ) -
      ∑ t ∈ Finset.Icc a i, (g t).toNat = if a ≤ i + 1 then g (i + 1) else 0 := by
  by_cases h : a ≤ i + 1
  · have hsub : Finset.Icc a (i + 1) = insert (i + 1) (Finset.Icc a i) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcast : ((g (i + 1)).toNat : ℤ) = g (i + 1) := by
      rcases hg (i + 1) with h0 | h1 <;> omega
    rw [ite_eq_left h, hsub, Finset.sum_insert (by simp), Nat.cast_add, hcast]; ring
  · rw [ite_eq_right h, Finset.Icc_eq_empty h, Finset.Icc_eq_empty (by omega)]; rfl

theorem eps1_add_one (ν : YoungDiagram) (i : ℤ) :
    (eps1 ν (i + 1) : ℤ) - eps1 ν i =
      if 0 ≤ i + 1 then (ν.transpose.edgeSeq (2 * (i + 1)) + 1) / 2 else 0 :=
  sum_Icc_step _ fun t ↦ by rcases ν.transpose.edgeSeq_mem_pair (2 * t) with h | h <;> omega
theorem eps2_add_one (ν : YoungDiagram) (i : ℤ) :
    (eps2 ν (i + 1) : ℤ) - eps2 ν i =
      if 0 ≤ i + 1 then (ν.transpose.edgeSeq (2 * (i + 1) + 1) + 1) / 2 else 0 :=
  sum_Icc_step _ fun t ↦ by rcases ν.transpose.edgeSeq_mem_pair (2 * t + 1) with h | h <;> omega
theorem eps3_add_one (ν : YoungDiagram) (j : ℤ) :
    (eps3 ν (j + 1) : ℤ) - eps3 ν j =
      if 1 ≤ j + 1 then (1 - ν.transpose.edgeSeq (-2 * (j + 1))) / 2 else 0 :=
  sum_Icc_step _ fun t ↦ by rcases ν.transpose.edgeSeq_mem_pair (-2 * t) with h | h <;> omega
theorem eps4_add_one (ν : YoungDiagram) (j : ℤ) :
    (eps4 ν (j + 1) : ℤ) - eps4 ν j =
      if 1 ≤ j + 1 then (1 - ν.transpose.edgeSeq (-2 * (j + 1) + 1)) / 2 else 0 :=
  sum_Icc_step _ fun t ↦ by rcases ν.transpose.edgeSeq_mem_pair (-2 * t + 1) with h | h <;> omega

theorem eps1_step_bounds (ν : YoungDiagram) (i : ℤ) :
    0 ≤ (eps1 ν (i + 1) : ℤ) - eps1 ν i ∧ (eps1 ν (i + 1) : ℤ) - eps1 ν i ≤ 1 := by
  rw [eps1_add_one]; rcases ν.transpose.edgeSeq_mem_pair (2 * (i + 1)) with h | h <;>
    rw [h] <;> split_ifs <;> omega
theorem eps2_step_bounds (ν : YoungDiagram) (i : ℤ) :
    0 ≤ (eps2 ν (i + 1) : ℤ) - eps2 ν i ∧ (eps2 ν (i + 1) : ℤ) - eps2 ν i ≤ 1 := by
  rw [eps2_add_one]; rcases ν.transpose.edgeSeq_mem_pair (2 * (i + 1) + 1) with h | h <;>
    rw [h] <;> split_ifs <;> omega
theorem eps3_step_bounds (ν : YoungDiagram) (j : ℤ) :
    0 ≤ (eps3 ν (j + 1) : ℤ) - eps3 ν j ∧ (eps3 ν (j + 1) : ℤ) - eps3 ν j ≤ 1 := by
  rw [eps3_add_one]; rcases ν.transpose.edgeSeq_mem_pair (-2 * (j + 1)) with h | h <;>
    rw [h] <;> split_ifs <;> omega
theorem eps4_step_bounds (ν : YoungDiagram) (j : ℤ) :
    0 ≤ (eps4 ν (j + 1) : ℤ) - eps4 ν j ∧ (eps4 ν (j + 1) : ℤ) - eps4 ν j ≤ 1 := by
  rw [eps4_add_one]; rcases ν.transpose.edgeSeq_mem_pair (-2 * (j + 1) + 1) with h | h <;>
    rw [h] <;> split_ifs <;> omega

theorem eps1_mono (ν : YoungDiagram) : Monotone (eps1 ν) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)
theorem eps2_mono (ν : YoungDiagram) : Monotone (eps2 ν) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)
theorem eps3_mono (ν : YoungDiagram) : Monotone (eps3 ν) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)
theorem eps4_mono (ν : YoungDiagram) : Monotone (eps4 ν) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

/-- Positive stabilization threshold $\varrho(\nu) \ge 1$ for $\varepsilon_1..\varepsilon_4$. -/
@[expose] def varrho (ν : YoungDiagram) : ℕ :=
  max (ν.transpose.rowLen 0) (ν.transpose.colLen 0) + 1
theorem varrho_pos (ν : YoungDiagram) : 0 < varrho ν := Nat.succ_pos _
/-- Asymptotic value $\varepsilon_1(\nu; +\infty) = \varepsilon_1(\nu; \varrho(\nu))$. -/
@[expose] def eps1Inf (ν : YoungDiagram) : ℕ := eps1 ν (varrho ν)
/-- Asymptotic value $\varepsilon_2(\nu; +\infty) = \varepsilon_2(\nu; \varrho(\nu))$. -/
@[expose] def eps2Inf (ν : YoungDiagram) : ℕ := eps2 ν (varrho ν)
/-- Asymptotic value $\varepsilon_3(\nu; +\infty) = \varepsilon_3(\nu; \varrho(\nu))$. -/
@[expose] def eps3Inf (ν : YoungDiagram) : ℕ := eps3 ν (varrho ν)
/-- Asymptotic value $\varepsilon_4(\nu; +\infty) = \varepsilon_4(\nu; \varrho(\nu))$. -/
@[expose] def eps4Inf (ν : YoungDiagram) : ℕ := eps4 ν (varrho ν)

private lemma sum_Icc_eq_of_tail_zero {f : ℤ → ℕ} {a b₁ b₂ : ℤ}
    (h₁ : ∀ t : ℤ, b₁ < t → f t = 0) (h₂ : ∀ t : ℤ, b₂ < t → f t = 0) :
    ∑ t ∈ Finset.Icc a b₁, f t = ∑ t ∈ Finset.Icc a b₂, f t := by
  have eq1 : ∑ t ∈ Finset.Icc a b₁, f t = ∑ t ∈ Finset.Icc a (max b₁ b₂), f t :=
    Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun t ht hnot ↦
      h₁ t (by simp only [Finset.mem_Icc, not_and_or, not_le] at ht hnot; omega)
  have eq2 : ∑ t ∈ Finset.Icc a b₂, f t = ∑ t ∈ Finset.Icc a (max b₁ b₂), f t :=
    Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun t ht hnot ↦
      h₂ t (by simp only [Finset.mem_Icc, not_and_or, not_le] at ht hnot; omega)
  exact eq1.trans eq2.symm

theorem eps1_eq_eps1Inf_of_ge (ν : YoungDiagram) {i : ℤ}
    (hi : (ν.transpose.rowLen 0 : ℤ) ≤ 2 * (i + 1)) : eps1 ν i = eps1Inf ν := by
  have := le_max_left (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
  exact sum_Icc_eq_of_tail_zero
    (fun t ht ↦ by rw [ν.transpose.edgeSeq_eq_neg_one_of_ge (by omega)]; rfl)
    (fun t ht ↦ by rw [ν.transpose.edgeSeq_eq_neg_one_of_ge (by unfold varrho at ht; omega)]; rfl)
theorem eps2_eq_eps2Inf_of_ge (ν : YoungDiagram) {i : ℤ}
    (hi : (ν.transpose.rowLen 0 : ℤ) ≤ 2 * (i + 1) + 1) : eps2 ν i = eps2Inf ν := by
  have := le_max_left (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
  exact sum_Icc_eq_of_tail_zero
    (fun t ht ↦ by rw [ν.transpose.edgeSeq_eq_neg_one_of_ge (by omega)]; rfl)
    (fun t ht ↦ by rw [ν.transpose.edgeSeq_eq_neg_one_of_ge (by unfold varrho at ht; omega)]; rfl)
theorem eps3_eq_eps3Inf_of_ge (ν : YoungDiagram) {j : ℤ}
    (hj : (ν.transpose.colLen 0 : ℤ) < 2 * (j + 1)) : eps3 ν j = eps3Inf ν := by
  have := le_max_right (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
  exact sum_Icc_eq_of_tail_zero
    (fun t ht ↦ by rw [ν.transpose.edgeSeq_eq_one_of_lt (by omega)]; rfl)
    (fun t ht ↦ by rw [ν.transpose.edgeSeq_eq_one_of_lt (by unfold varrho at ht; omega)]; rfl)
theorem eps4_eq_eps4Inf_of_ge (ν : YoungDiagram) {j : ℤ}
    (hj : (ν.transpose.colLen 0 : ℤ) < 2 * (j + 1) - 1) : eps4 ν j = eps4Inf ν := by
  have := le_max_right (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
  exact sum_Icc_eq_of_tail_zero
    (fun t ht ↦ by rw [ν.transpose.edgeSeq_eq_one_of_lt (by omega)]; rfl)
    (fun t ht ↦ by rw [ν.transpose.edgeSeq_eq_one_of_lt (by unfold varrho at ht; omega)]; rfl)

theorem eps1_le_eps1Inf (ν : YoungDiagram) (i : ℤ) : eps1 ν i ≤ eps1Inf ν := by
  by_cases hi : i ≤ varrho ν; · exact eps1_mono ν hi
  have := le_max_left (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
  exact (eps1_eq_eps1Inf_of_ge ν (by unfold varrho at hi; omega)).le
theorem eps2_le_eps2Inf (ν : YoungDiagram) (i : ℤ) : eps2 ν i ≤ eps2Inf ν := by
  by_cases hi : i ≤ varrho ν; · exact eps2_mono ν hi
  have := le_max_left (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
  exact (eps2_eq_eps2Inf_of_ge ν (by unfold varrho at hi; omega)).le
theorem eps3_le_eps3Inf (ν : YoungDiagram) (j : ℤ) : eps3 ν j ≤ eps3Inf ν := by
  by_cases hj : j ≤ varrho ν; · exact eps3_mono ν hj
  have := le_max_right (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
  exact (eps3_eq_eps3Inf_of_ge ν (by unfold varrho at hj; omega)).le
theorem eps4_le_eps4Inf (ν : YoungDiagram) (j : ℤ) : eps4 ν j ≤ eps4Inf ν := by
  by_cases hj : j ≤ varrho ν; · exact eps4_mono ν hj
  have := le_max_right (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
  exact (eps4_eq_eps4Inf_of_ge ν (by unfold varrho at hj; omega)).le

/-- Row-shift bound $\rho_1(\nu) = \max\{\varepsilon_2(\nu; +\infty),
\varepsilon_4(\nu; +\infty)\}$. -/
@[expose] def rho1 (ν : YoungDiagram) : ℕ := max (eps2Inf ν) (eps4Inf ν)
/-- Column-shift bound $\rho_2(\nu) = \max\{\varepsilon_1(\nu; +\infty),
\varepsilon_3(\nu; +\infty)\}$. -/
@[expose] def rho2 (ν : YoungDiagram) : ℕ := max (eps1Inf ν) (eps3Inf ν)
theorem eps2_le_rho1 (ν : YoungDiagram) (i : ℤ) : eps2 ν i ≤ rho1 ν :=
  (eps2_le_eps2Inf ν i).trans (le_max_left _ _)
theorem eps4_le_rho1 (ν : YoungDiagram) (j : ℤ) : eps4 ν j ≤ rho1 ν :=
  (eps4_le_eps4Inf ν j).trans (le_max_right _ _)
theorem eps1_le_rho2 (ν : YoungDiagram) (i : ℤ) : eps1 ν i ≤ rho2 ν :=
  (eps1_le_eps1Inf ν i).trans (le_max_left _ _)
theorem eps3_le_rho2 (ν : YoungDiagram) (j : ℤ) : eps3 ν j ≤ rho2 ν :=
  (eps3_le_eps3Inf ν j).trans (le_max_right _ _)
@[simp] theorem eps1Inf_bot : eps1Inf ⊥ = 0 := eps1_bot _
@[simp] theorem eps2Inf_bot : eps2Inf ⊥ = 0 := eps2_bot _
@[simp] theorem eps3Inf_bot : eps3Inf ⊥ = 0 := eps3_bot _
@[simp] theorem eps4Inf_bot : eps4Inf ⊥ = 0 := eps4_bot _
@[simp] theorem rho1_bot : rho1 ⊥ = 0 := by simp [rho1]
@[simp] theorem rho2_bot : rho2 ⊥ = 0 := by simp [rho2]

/-- **Remark 3.9**: $\nu = \emptyset$ iff
$\varepsilon_1(\nu; +\infty) = \varepsilon_2(\nu; +\infty) = \varepsilon_3(\nu; +\infty) =
\varepsilon_4(\nu; +\infty) = 0$. -/
theorem eq_bot_iff_epsInf_eq_zero (ν : YoungDiagram) :
    ν = ⊥ ↔ eps1Inf ν = 0 ∧ eps2Inf ν = 0 ∧ eps3Inf ν = 0 ∧ eps4Inf ν = 0 := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨h1, h2, _, _⟩ ↦ ?_⟩
  rw [← transpose_eq_bot_iff, ← YoungDiagram.mayaPosBeads_eq_empty_iff,
    Finset.eq_empty_iff_forall_notMem]
  intro m hm; rw [YoungDiagram.mem_mayaPosBeads, ← YoungDiagram.edgeSeq_eq_one_iff] at hm
  obtain ⟨hm0, hseq⟩ := hm; let t : ℤ := m / 2
  by_cases hpar : m % 2 = 0
  · have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans (eps1_le_eps1Inf ν t)
    rw [show 2 * t = m by omega, hseq, h1] at hle; norm_num at hle
  · have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans (eps2_le_eps2Inf ν t)
    rw [show 2 * t + 1 = m by omega, hseq, h2] at hle; norm_num at hle

/-- **Remark 3.9**:
$\nu = \emptyset$ iff $\rho_1(\nu) = \rho_2(\nu) = 0$. -/
theorem eq_bot_iff_rho_eq_zero (ν : YoungDiagram) :
    ν = ⊥ ↔ rho1 ν = 0 ∧ rho2 ν = 0 := by rw [eq_bot_iff_epsInf_eq_zero, rho1, rho2]; omega

/-- Row corner offset $l + \widehat{\varepsilon}_{2/4}$ of $\widetilde{\mathcal{S}}_m(\nu, l)$
and $\mathcal{S}_m(\nu, l)$. -/
@[expose] def sliceOffsetI (ν : YoungDiagram) (l : ℕ) (m : ℤ) : ℕ :=
  if m % 2 = 0 then
    if m / 2 ≤ 0 then l + rho1 ν - eps2 ν (-(m / 2) - 1) else l + rho1 ν - eps4 ν (m / 2)
  else
    if (m + 1) / 2 ≤ 0 then l + rho1 ν - eps2 ν (-((m + 1) / 2) - 1)
    else l + rho1 ν - eps4 ν ((m + 1) / 2)
/-- Column corner offset $l + \widehat{\varepsilon}_{1/3}$ of $\widetilde{\mathcal{S}}_m(\nu, l)$
and $\mathcal{S}_m(\nu, l)$. -/
@[expose] def sliceOffsetJ (ν : YoungDiagram) (l : ℕ) (m : ℤ) : ℕ :=
  if m % 2 = 0 then
    if m / 2 ≤ 0 then l + rho2 ν - eps1 ν (-(m / 2) - 1) else l + rho2 ν - eps3 ν (m / 2)
  else
    if (m + 1) / 2 ≤ 0 then l + rho2 ν - eps1 ν (-((m + 1) / 2))
    else l + rho2 ν - eps3 ν ((m + 1) / 2 - 1)

theorem sliceOffsetI_two_mul (ν : YoungDiagram) (l : ℕ) (k : ℤ) :
    sliceOffsetI ν l (2 * k) =
      if k ≤ 0 then l + rho1 ν - eps2 ν (-k - 1) else l + rho1 ν - eps4 ν k := by
  dsimp only [sliceOffsetI]; rw [ite_eq_left (by omega), show (2 * k) / 2 = k by omega]
theorem sliceOffsetI_two_mul_sub_one (ν : YoungDiagram) (l : ℕ) (k : ℤ) :
    sliceOffsetI ν l (2 * k - 1) =
      if k ≤ 0 then l + rho1 ν - eps2 ν (-k - 1) else l + rho1 ν - eps4 ν k := by
  dsimp only [sliceOffsetI]; rw [ite_eq_right (by omega), show (2 * k - 1 + 1) / 2 = k by omega]
theorem sliceOffsetJ_two_mul (ν : YoungDiagram) (l : ℕ) (k : ℤ) :
    sliceOffsetJ ν l (2 * k) =
      if k ≤ 0 then l + rho2 ν - eps1 ν (-k - 1) else l + rho2 ν - eps3 ν k := by
  dsimp only [sliceOffsetJ]; rw [ite_eq_left (by omega), show (2 * k) / 2 = k by omega]
theorem sliceOffsetJ_two_mul_sub_one (ν : YoungDiagram) (l : ℕ) (k : ℤ) :
    sliceOffsetJ ν l (2 * k - 1) =
      if k ≤ 0 then l + rho2 ν - eps1 ν (-k) else l + rho2 ν - eps3 ν (k - 1) := by
  dsimp only [sliceOffsetJ]; rw [ite_eq_right (by omega), show (2 * k - 1 + 1) / 2 = k by omega]
@[simp] theorem sliceOffsetI_bot (l : ℕ) (m : ℤ) : sliceOffsetI ⊥ l m = l := by
  dsimp only [sliceOffsetI]; split_ifs <;> simp
@[simp] theorem sliceOffsetJ_bot (l : ℕ) (m : ℤ) : sliceOffsetJ ⊥ l m = l := by
  dsimp only [sliceOffsetJ]; split_ifs <;> simp

/-- Generalized antidiagonal grid region $\widetilde{\mathcal{S}}_k(\nu, l)$. -/
@[expose] def antiDiagGridSetL (ν : YoungDiagram) (l : ℕ) (k : ℤ) : Set Brick :=
  {b : Brick | ∃ i j : ℕ,
    sliceOffsetI ν l k ≤ i ∧ sliceOffsetJ ν l k ≤ j ∧ b = antiDiagBrick k i j}
/-- Generalized diagonal grid region $\mathcal{S}_k(\nu, l)$. -/
@[expose] def diagGridSetL (ν : YoungDiagram) (l : ℕ) (k : ℤ) : Set Brick :=
  {b : Brick | ∃ i j : ℕ,
    sliceOffsetI ν l k ≤ i ∧ sliceOffsetJ ν l k ≤ j ∧ b = diagBrick k i j}
/-- Antidiagonal grid $\widetilde{\mathcal{S}}_k(\nu) = \widetilde{\mathcal{S}}_k(\nu, 0)$. -/
abbrev antiDiagGridSet (ν : YoungDiagram) (k : ℤ) : Set Brick := antiDiagGridSetL ν 0 k
/-- Diagonal grid $\mathcal{S}_k(\nu) = \mathcal{S}_k(\nu, 0)$. -/
abbrev diagGridSet (ν : YoungDiagram) (k : ℤ) : Set Brick := diagGridSetL ν 0 k
/-- Slice-relative complement $(\widetilde{\mathcal{S}}_k(\nu, l))^c$ in slice $k$. -/
@[expose] def antiDiagGridComplL (ν : YoungDiagram) (l : ℕ) (k : ℤ) : Set Brick :=
  {b : Brick | ∃ i j : ℕ,
    ¬(sliceOffsetI ν l k ≤ i ∧ sliceOffsetJ ν l k ≤ j) ∧ b = antiDiagBrick k i j}
/-- Slice-relative complement $(\mathcal{S}_k(\nu, l))^c$ in slice $k$. -/
@[expose] def diagGridComplL (ν : YoungDiagram) (l : ℕ) (k : ℤ) : Set Brick :=
  {b : Brick | ∃ i j : ℕ,
    ¬(sliceOffsetI ν l k ≤ i ∧ sliceOffsetJ ν l k ≤ j) ∧ b = diagBrick k i j}
/-- Slice-relative complement $(\widetilde{\mathcal{S}}_k(\nu))^c$. -/
abbrev antiDiagGridCompl (ν : YoungDiagram) (k : ℤ) : Set Brick := antiDiagGridComplL ν 0 k
/-- Slice-relative complement $(\mathcal{S}_k(\nu))^c$. -/
abbrev diagGridCompl (ν : YoungDiagram) (k : ℤ) : Set Brick := diagGridComplL ν 0 k

private lemma exists_antiDiagBrick (b : Brick) : ∃ m i j, b = antiDiagBrick m i j :=
  let ⟨⟨m, i, j⟩, h⟩ := antiDiagBrickEquiv.surjective b
  ⟨m, i, j, h.symm.trans (antiDiagBrickEquiv_apply (m, i, j))⟩
private lemma exists_diagBrick (b : Brick) : ∃ m i j, b = diagBrick m i j :=
  let ⟨⟨m, i, j⟩, h⟩ := diagBrickEquiv.surjective b; ⟨m, i, j, h.symm⟩
private lemma antiDiagBrick_inj {k₁ k₂ : ℤ} {i₁ j₁ i₂ j₂ : ℕ}
    (h : antiDiagBrick k₁ i₁ j₁ = antiDiagBrick k₂ i₂ j₂) : k₁ = k₂ ∧ i₁ = i₂ ∧ j₁ = j₂ := by
  have heq : antiDiagBrickEquiv (k₁, i₁, j₁) = antiDiagBrickEquiv (k₂, i₂, j₂) := by
    simpa [antiDiagBrickEquiv_apply] using h
  have hinj := antiDiagBrickEquiv.injective heq
  exact ⟨(Prod.mk.inj hinj).1, (Prod.mk.inj (Prod.mk.inj hinj).2).1,
    (Prod.mk.inj (Prod.mk.inj hinj).2).2⟩
private lemma diagBrick_inj {k₁ k₂ : ℤ} {i₁ j₁ i₂ j₂ : ℕ}
    (h : diagBrick k₁ i₁ j₁ = diagBrick k₂ i₂ j₂) : k₁ = k₂ ∧ i₁ = i₂ ∧ j₁ = j₂ := by
  have hinj := diagBrickEquiv.injective (a₁ := (k₁, i₁, j₁)) (a₂ := (k₂, i₂, j₂)) h
  exact ⟨(Prod.mk.inj hinj).1, (Prod.mk.inj (Prod.mk.inj hinj).2).1,
    (Prod.mk.inj (Prod.mk.inj hinj).2).2⟩

@[simp] theorem antiDiagBrick_mem_antiDiagGridSetL
    {ν : YoungDiagram} {l : ℕ} {k : ℤ} {i j : ℕ} :
    antiDiagBrick k i j ∈ antiDiagGridSetL ν l k ↔
      sliceOffsetI ν l k ≤ i ∧ sliceOffsetJ ν l k ≤ j :=
  ⟨fun ⟨_, _, hi, hj, heq⟩ ↦ by obtain ⟨_, rfl, rfl⟩ := antiDiagBrick_inj heq; exact ⟨hi, hj⟩,
   fun ⟨hi, hj⟩ ↦ ⟨i, j, hi, hj, rfl⟩⟩
@[simp] theorem diagBrick_mem_diagGridSetL {ν : YoungDiagram} {l : ℕ} {k : ℤ} {i j : ℕ} :
    diagBrick k i j ∈ diagGridSetL ν l k ↔
      sliceOffsetI ν l k ≤ i ∧ sliceOffsetJ ν l k ≤ j :=
  ⟨fun ⟨_, _, hi, hj, heq⟩ ↦ by obtain ⟨_, rfl, rfl⟩ := diagBrick_inj heq; exact ⟨hi, hj⟩,
   fun ⟨hi, hj⟩ ↦ ⟨i, j, hi, hj, rfl⟩⟩
@[simp] theorem antiDiagBrick_mem_antiDiagGridComplL
    {ν : YoungDiagram} {l : ℕ} {k : ℤ} {i j : ℕ} :
    antiDiagBrick k i j ∈ antiDiagGridComplL ν l k ↔
      ¬(sliceOffsetI ν l k ≤ i ∧ sliceOffsetJ ν l k ≤ j) :=
  ⟨fun ⟨_, _, hnot, heq⟩ ↦ by obtain ⟨_, rfl, rfl⟩ := antiDiagBrick_inj heq; exact hnot,
   fun hnot ↦ ⟨i, j, hnot, rfl⟩⟩
@[simp] theorem diagBrick_mem_diagGridComplL {ν : YoungDiagram} {l : ℕ} {k : ℤ} {i j : ℕ} :
    diagBrick k i j ∈ diagGridComplL ν l k ↔
      ¬(sliceOffsetI ν l k ≤ i ∧ sliceOffsetJ ν l k ≤ j) :=
  ⟨fun ⟨_, _, hnot, heq⟩ ↦ by obtain ⟨_, rfl, rfl⟩ := diagBrick_inj heq; exact hnot,
   fun hnot ↦ ⟨i, j, hnot, rfl⟩⟩

/-- **Remark 3.10**: $\widetilde{\mathcal{S}}_k(\emptyset)$ is the full
$k$-th antidiagonal grid. -/
theorem antiDiagGridSet_bot (k : ℤ) :
    antiDiagGridSet ⊥ k = {b : Brick | ∃ i j : ℕ, b = antiDiagBrick k i j} := by
  ext b; simp [antiDiagGridSet, antiDiagGridSetL]
/-- **Remark 3.10**: $\mathcal{S}_k(\emptyset)$ is the full $k$-th
diagonal grid. -/
theorem diagGridSet_bot (k : ℤ) :
    diagGridSet ⊥ k = {b : Brick | ∃ i j : ℕ, b = diagBrick k i j} := by
  ext b; simp [diagGridSet, diagGridSetL]
/-- Uniform $l$-shifted antidiagonal grid $\widetilde{\mathcal{T}}_k(l)$ (Section 3.3). -/
@[expose] def antiDiagUniformGrid (l : ℕ) (k : ℤ) : Set Brick :=
  {b : Brick | ∃ i j : ℕ, l ≤ i ∧ l ≤ j ∧ b = antiDiagBrick k i j}
/-- Uniform $l$-shifted diagonal grid $\mathcal{T}_k(l)$ (Section 3.3). -/
@[expose] def diagUniformGrid (l : ℕ) (k : ℤ) : Set Brick :=
  {b : Brick | ∃ i j : ℕ, l ≤ i ∧ l ≤ j ∧ b = diagBrick k i j}
/-- **Remark**:
$\widetilde{\mathcal{S}}_k(\emptyset, l) = \widetilde{\mathcal{T}}_k(l)$ and
$\mathcal{S}_k(\emptyset, l) = \mathcal{T}_k(l)$. -/
@[simp] theorem antiDiagGridSetL_bot (l : ℕ) (k : ℤ) :
    antiDiagGridSetL ⊥ l k = antiDiagUniformGrid l k := by
  ext b; simp [antiDiagGridSetL, antiDiagUniformGrid]
@[simp] theorem diagGridSetL_bot (l : ℕ) (k : ℤ) :
    diagGridSetL ⊥ l k = diagUniformGrid l k := by
  ext b; simp [diagGridSetL, diagUniformGrid]

/-! ### 5. Restricted configurations $\widetilde{\bm{\wp}}_\pi(\nu, l)$, $\bm{\wp}_\pi(\nu, l)$,
classes $\mathfrak{RP}_\pm(\nu, l)$, Lemma 3.12, and Realization Lemma 3.17 -/

private def shiftSubDiagram (μ : YoungDiagram) (a b : ℕ) : YoungDiagram where
  cells := (Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0)).filter
    fun c ↦ (c.1 + a, c.2 + b) ∈ μ
  isLowerSet := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ h₂ ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₂ ⊢
    exact ⟨⟨by omega, by omega⟩, μ.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) h₂.2⟩
private lemma mem_shiftSubDiagram {μ : YoungDiagram} {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ shiftSubDiagram μ a b ↔ (c.1 + a, c.2 + b) ∈ μ := by
  change c ∈ (shiftSubDiagram μ a b).cells ↔ _
  simp only [shiftSubDiagram, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have := YoungDiagram.mem_iff_lt_colLen.mp h
    have := μ.colLen_anti 0 (c.2 + b) (Nat.zero_le _); omega
  · have := YoungDiagram.mem_iff_lt_rowLen.mp h
    have := μ.rowLen_anti 0 (c.1 + a) (Nat.zero_le _); omega
private lemma shiftSubDiagram_zero (μ : YoungDiagram) : shiftSubDiagram μ 0 0 = μ :=
  YoungDiagram.ext (Finset.ext fun ⟨_, _⟩ ↦ by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_shiftSubDiagram]; simp)
private lemma shiftSubDiagram_shiftSubDiagram (μ : YoungDiagram) (a₁ b₁ a₂ b₂ : ℕ) :
    shiftSubDiagram (shiftSubDiagram μ a₁ b₁) a₂ b₂ = shiftSubDiagram μ (a₁ + a₂) (b₁ + b₂) :=
  YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ by
    simp only [YoungDiagram.mem_cells, mem_shiftSubDiagram]
    rw [show i + a₂ + a₁ = i + (a₁ + a₂) by omega, show j + b₂ + b₁ = j + (b₁ + b₂) by omega])
private lemma shiftSubDiagram_le_self (μ : YoungDiagram) (a b : ℕ) :
    shiftSubDiagram μ a b ≤ μ := fun ⟨i, j⟩ h ↦
  μ.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_add_right i a, Nat.le_add_right j b⟩)
    (mem_shiftSubDiagram.mp h)
private lemma nat_eq_of_forall_lt_iff {m n : ℕ} (h : ∀ x : ℕ, x < m ↔ x < n) : m = n :=
  le_antisymm (not_lt.mp fun hm ↦ lt_irrefl _ ((h n).mp hm))
    (not_lt.mp fun hn ↦ lt_irrefl _ ((h m).mpr hn))
private lemma rowLen_shiftSubDiagram (μ : YoungDiagram) (a b i : ℕ) :
    (shiftSubDiagram μ a b).rowLen i = μ.rowLen (i + a) - b :=
  nat_eq_of_forall_lt_iff fun j ↦ by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_shiftSubDiagram,
      YoungDiagram.mem_iff_lt_rowLen]; dsimp only; omega
private lemma colLen_shiftSubDiagram (μ : YoungDiagram) (a b j : ℕ) :
    (shiftSubDiagram μ a b).colLen j = μ.colLen (j + b) - a :=
  nat_eq_of_forall_lt_iff fun i ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_shiftSubDiagram,
      YoungDiagram.mem_iff_lt_colLen]; dsimp only; omega
private lemma isVerticalStrip_iff_sub_rowLen_mem {μ ν : YoungDiagram} :
    μ.IsVerticalStrip ν ↔ ∀ i : ℕ, (μ.rowLen i : ℤ) - (ν.rowLen i : ℤ) = 0 ∨
      (μ.rowLen i : ℤ) - (ν.rowLen i : ℤ) = 1 := by
  rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose,
    YoungDiagram.interlacedBy_iff_sub_colLen_mem]
  exact forall_congr' fun _ ↦ by simp

/-- **Definition 3.11 & Section 3.3**:
$\widetilde{\bm{\wp}}_\pi(\nu, l) = \bigcup_{k \in \mathbb{Z}}
\widetilde{\mathcal{S}}_k(\nu, l) \cap \widetilde{\pi}_k$. -/
@[expose] def antiDiagRPCL (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) : Finset Brick :=
  π.bricks.filter fun b ↦
    let x := antiDiagBrickEquiv.symm b
    sliceOffsetI ν l x.1 ≤ x.2.1 ∧ sliceOffsetJ ν l x.1 ≤ x.2.2
/-- **Definition 3.11 & Section 3.3**:
$\bm{\wp}_\pi(\nu, l) = \bigcup_{k \in \mathbb{Z}} \mathcal{S}_k(\nu, l) \cap \pi_k$. -/
@[expose] def diagRPCL (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) : Finset Brick :=
  π.bricks.filter fun b ↦
    let x := diagBrickEquiv.symm b
    sliceOffsetI ν l x.1 ≤ x.2.1 ∧ sliceOffsetJ ν l x.1 ≤ x.2.2
/-- Antidiagonal restricted pyramid configuration $\widetilde{\bm{\wp}}_\pi(\nu)$ ($l = 0$). -/
abbrev antiDiagRPC (π : PyramidPartition) (ν : YoungDiagram) : Finset Brick := antiDiagRPCL π ν 0
/-- Diagonal restricted pyramid configuration $\bm{\wp}_\pi(\nu)$ ($l = 0$). -/
abbrev diagRPC (π : PyramidPartition) (ν : YoungDiagram) : Finset Brick := diagRPCL π ν 0
theorem antiDiagRPCL_subset_bricks (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    antiDiagRPCL π ν l ⊆ π.bricks := Finset.filter_subset _ _
theorem diagRPCL_subset_bricks (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    diagRPCL π ν l ⊆ π.bricks := Finset.filter_subset _ _
theorem isRestrictedPyramidConfig_antiDiagRPCL (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    IsRestrictedPyramidConfig (antiDiagRPCL π ν l) := ⟨π, antiDiagRPCL_subset_bricks π ν l⟩
theorem isRestrictedPyramidConfig_diagRPCL (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    IsRestrictedPyramidConfig (diagRPCL π ν l) := ⟨π, diagRPCL_subset_bricks π ν l⟩

@[simp] theorem antiDiagBrick_mem_antiDiagRPCL {π : PyramidPartition} {ν : YoungDiagram}
    {l : ℕ} {k : ℤ} {i j : ℕ} :
    antiDiagBrick k i j ∈ antiDiagRPCL π ν l ↔
      antiDiagBrick k i j ∈ π ∧ sliceOffsetI ν l k ≤ i ∧ sliceOffsetJ ν l k ≤ j := by
  rw [antiDiagRPCL, Finset.mem_filter, PyramidPartition.mem_bricks,
    ← antiDiagBrickEquiv_apply (x := (k, i, j)), antiDiagBrickEquiv.symm_apply_apply]
@[simp] theorem diagBrick_mem_diagRPCL {π : PyramidPartition} {ν : YoungDiagram}
    {l : ℕ} {k : ℤ} {i j : ℕ} :
    diagBrick k i j ∈ diagRPCL π ν l ↔
      diagBrick k i j ∈ π ∧ sliceOffsetI ν l k ≤ i ∧ sliceOffsetJ ν l k ≤ j := by
  rw [diagRPCL, Finset.mem_filter, PyramidPartition.mem_bricks,
    ← diagBrickEquiv_apply (x := (k, i, j)), diagBrickEquiv.symm_apply_apply]

/-- Set-theoretic union formula $\widetilde{\bm{\wp}}_\pi(\nu, l) =
\bigcup_{k \in \mathbb{Z}} \widetilde{\mathcal{S}}_k(\nu, l) \cap \widetilde{\pi}_k$. -/
theorem coe_antiDiagRPCL_eq_iUnion (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    (antiDiagRPCL π ν l : Set Brick) =
      ⋃ k : ℤ, antiDiagGridSetL ν l k ∩ (π.antiDiagSliceSet k : Set Brick) := by
  ext b; obtain ⟨m, i, j, rfl⟩ := exists_antiDiagBrick b
  rw [Finset.mem_coe, antiDiagBrick_mem_antiDiagRPCL, Set.mem_iUnion]
  refine ⟨fun ⟨hb, hi, hj⟩ ↦ ⟨m, antiDiagBrick_mem_antiDiagGridSetL.mpr ⟨hi, hj⟩,
      PyramidPartition.mem_antiDiagSliceSet.mpr ⟨hb, brickPos_antiDiagBrick_add m i j⟩⟩, ?_⟩
  rintro ⟨k, hgrid, hslice⟩; obtain ⟨hb, hadd⟩ := PyramidPartition.mem_antiDiagSliceSet.mp hslice
  rw [brickPos_antiDiagBrick_add] at hadd; subst hadd
  exact ⟨hb, antiDiagBrick_mem_antiDiagGridSetL.mp hgrid⟩

/-- Set-theoretic union formula $\bm{\wp}_\pi(\nu, l) =
\bigcup_{k \in \mathbb{Z}} \mathcal{S}_k(\nu, l) \cap \pi_k$. -/
theorem coe_diagRPCL_eq_iUnion (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    (diagRPCL π ν l : Set Brick) =
      ⋃ k : ℤ, diagGridSetL ν l k ∩ (π.diagSliceSet k : Set Brick) := by
  ext b; obtain ⟨m, i, j, rfl⟩ := exists_diagBrick b
  rw [Finset.mem_coe, diagBrick_mem_diagRPCL, Set.mem_iUnion]
  refine ⟨fun ⟨hb, hi, hj⟩ ↦ ⟨m, diagBrick_mem_diagGridSetL.mpr ⟨hi, hj⟩,
      PyramidPartition.mem_diagSliceSet.mpr ⟨hb, brickPos_diagBrick_sub m i j⟩⟩, ?_⟩
  rintro ⟨k, hgrid, hslice⟩; obtain ⟨hb, hsub⟩ := PyramidPartition.mem_diagSliceSet.mp hslice
  rw [brickPos_diagBrick_sub] at hsub; subst hsub
  exact ⟨hb, diagBrick_mem_diagGridSetL.mp hgrid⟩

/-- Antidiagonal slice Young diagram $\widetilde{\bm{\wp}}_\pi(\nu, l)_k$. -/
def antiDiagRPCSliceL (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) (k : ℤ) : YoungDiagram :=
  shiftSubDiagram (π.antiDiagYoungDiagram k) (sliceOffsetI ν l k) (sliceOffsetJ ν l k)
/-- Diagonal slice Young diagram $\bm{\wp}_\pi(\nu, l)_k$. -/
def diagRPCSliceL (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) (k : ℤ) : YoungDiagram :=
  shiftSubDiagram (π.diagYoungDiagram k) (sliceOffsetI ν l k) (sliceOffsetJ ν l k)
/-- Antidiagonal slice Young diagram $\widetilde{\bm{\wp}}_\pi(\nu)_k$ ($l = 0$). -/
abbrev antiDiagRPCSlice (π : PyramidPartition) (ν : YoungDiagram) (k : ℤ) : YoungDiagram :=
  antiDiagRPCSliceL π ν 0 k
/-- Diagonal slice Young diagram $\bm{\wp}_\pi(\nu)_k$ ($l = 0$). -/
abbrev diagRPCSlice (π : PyramidPartition) (ν : YoungDiagram) (k : ℤ) : YoungDiagram :=
  diagRPCSliceL π ν 0 k

@[simp] theorem mem_antiDiagRPCSliceL {π : PyramidPartition} {ν : YoungDiagram} {l : ℕ}
    {k : ℤ} {c : ℕ × ℕ} :
    c ∈ antiDiagRPCSliceL π ν l k ↔
      antiDiagBrick k (c.1 + sliceOffsetI ν l k) (c.2 + sliceOffsetJ ν l k) ∈ π := by
  rw [antiDiagRPCSliceL, mem_shiftSubDiagram, PyramidPartition.mem_antiDiagYoungDiagram]
@[simp] theorem mem_diagRPCSliceL {π : PyramidPartition} {ν : YoungDiagram} {l : ℕ}
    {k : ℤ} {c : ℕ × ℕ} :
    c ∈ diagRPCSliceL π ν l k ↔
      diagBrick k (c.1 + sliceOffsetI ν l k) (c.2 + sliceOffsetJ ν l k) ∈ π := by
  rw [diagRPCSliceL, mem_shiftSubDiagram, PyramidPartition.mem_diagYoungDiagram]
@[simp] theorem diagRPCSliceL_pyramidSwapW (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ)
    (k : ℤ) : diagRPCSliceL (pyramidSwapW π) ν l k = antiDiagRPCSliceL π ν l k := by
  ext ⟨i, j⟩; simp [YoungDiagram.mem_cells, mem_diagRPCSliceL, mem_antiDiagRPCSliceL]
@[simp] theorem antiDiagRPCSliceL_pyramidSwapW (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ)
    (k : ℤ) : antiDiagRPCSliceL (pyramidSwapW π) ν l k = diagRPCSliceL π ν l k := by
  rw [← diagRPCSliceL_pyramidSwapW, pyramidSwapW_pyramidSwapW]

theorem isShiftedAntiDiagSlice_antiDiagRPCL (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ)
    (k : ℤ) : IsShiftedAntiDiagSlice (antiDiagRPCL π ν l) k (antiDiagRPCSliceL π ν l k) :=
  ⟨sliceOffsetI ν l k, sliceOffsetJ ν l k, fun i j ↦ by
    rw [antiDiagBrick_mem_antiDiagRPCL, mem_antiDiagRPCSliceL]
    exact ⟨fun ⟨hb, hi, hj⟩ ↦ ⟨hi, hj, by rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]⟩,
      fun ⟨hi, hj, hb⟩ ↦ ⟨by rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at hb, hi, hj⟩⟩⟩
theorem isShiftedDiagSlice_diagRPCL (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) (k : ℤ) :
    IsShiftedDiagSlice (diagRPCL π ν l) k (diagRPCSliceL π ν l k) :=
  ⟨sliceOffsetI ν l k, sliceOffsetJ ν l k, fun i j ↦ by
    rw [diagBrick_mem_diagRPCL, mem_diagRPCSliceL]
    exact ⟨fun ⟨hb, hi, hj⟩ ↦ ⟨hi, hj, by rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]⟩,
      fun ⟨hi, hj, hb⟩ ↦ ⟨by rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at hb, hi, hj⟩⟩⟩

theorem antiDiagBrick_shift_injective (k : ℤ) (a b : ℕ) :
    Function.Injective (fun c : ℕ × ℕ ↦ antiDiagBrick k (c.1 + a) (c.2 + b)) :=
  fun _ _ h ↦ by obtain ⟨_, h1, h2⟩ := antiDiagBrick_inj h; exact Prod.ext (by omega) (by omega)
theorem diagBrick_shift_injective (k : ℤ) (a b : ℕ) :
    Function.Injective (fun c : ℕ × ℕ ↦ diagBrick k (c.1 + a) (c.2 + b)) :=
  fun _ _ h ↦ by obtain ⟨_, h1, h2⟩ := diagBrick_inj h; exact Prod.ext (by omega) (by omega)

/-- Explicit brick-map description of the $k$-th antidiagonal slice of
$\widetilde{\bm{\wp}}_\pi(\nu, l)$. -/
theorem rpcAntiDiagSlice_antiDiagRPCL_eq_map (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ)
    (k : ℤ) :
    rpcAntiDiagSlice (antiDiagRPCL π ν l) k =
      (antiDiagRPCSliceL π ν l k).cells.map
        ⟨fun c ↦ antiDiagBrick k (c.1 + sliceOffsetI ν l k) (c.2 + sliceOffsetJ ν l k),
         antiDiagBrick_shift_injective k _ _⟩ := by
  ext b; obtain ⟨m, i, j, rfl⟩ := exists_antiDiagBrick b
  rw [mem_rpcAntiDiagSlice, brickPos_antiDiagBrick_add, antiDiagBrick_mem_antiDiagRPCL,
    Finset.mem_map]
  refine ⟨fun ⟨⟨hb, hi, hj⟩, rfl⟩ ↦ ⟨(i - sliceOffsetI ν l m, j - sliceOffsetJ ν l m), ?_, ?_⟩,
    fun ⟨⟨r, c⟩, hrc, heq⟩ ↦ ?_⟩
  · rwa [YoungDiagram.mem_cells, mem_antiDiagRPCSliceL,
      Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
  · simp only [Function.Embedding.coeFn_mk, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
  · simp only [Function.Embedding.coeFn_mk] at heq
    obtain ⟨rfl, rfl, rfl⟩ := antiDiagBrick_inj heq.symm
    rw [YoungDiagram.mem_cells, mem_antiDiagRPCSliceL] at hrc
    exact ⟨⟨hrc, Nat.le_add_left _ _, Nat.le_add_left _ _⟩, rfl⟩

/-- Explicit brick-map description of the $k$-th diagonal slice of $\bm{\wp}_\pi(\nu, l)$. -/
theorem rpcDiagSlice_diagRPCL_eq_map (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) (k : ℤ) :
    rpcDiagSlice (diagRPCL π ν l) k =
      (diagRPCSliceL π ν l k).cells.map
        ⟨fun c ↦ diagBrick k (c.1 + sliceOffsetI ν l k) (c.2 + sliceOffsetJ ν l k),
         diagBrick_shift_injective k _ _⟩ := by
  ext b; obtain ⟨m, i, j, rfl⟩ := exists_diagBrick b
  rw [mem_rpcDiagSlice, brickPos_diagBrick_sub, diagBrick_mem_diagRPCL, Finset.mem_map]
  refine ⟨fun ⟨⟨hb, hi, hj⟩, rfl⟩ ↦ ⟨(i - sliceOffsetI ν l m, j - sliceOffsetJ ν l m), ?_, ?_⟩,
    fun ⟨⟨r, c⟩, hrc, heq⟩ ↦ ?_⟩
  · rwa [YoungDiagram.mem_cells, mem_diagRPCSliceL, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
  · simp only [Function.Embedding.coeFn_mk, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
  · simp only [Function.Embedding.coeFn_mk] at heq
    obtain ⟨rfl, rfl, rfl⟩ := diagBrick_inj heq.symm
    rw [YoungDiagram.mem_cells, mem_diagRPCSliceL] at hrc
    exact ⟨⟨hrc, Nat.le_add_left _ _, Nat.le_add_left _ _⟩, rfl⟩

private lemma shift_signedColInterlaced {μ₁ μ₂ : YoungDiagram} (h : μ₁.IsVerticalStrip μ₂)
    (a b₁ b₂ : ℕ) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (hb : (b₁ : ℤ) - b₂ = (τ + 1) / 2) :
    YoungDiagram.SignedColInterlaced τ (shiftSubDiagram μ₁ a b₁) (shiftSubDiagram μ₂ a b₂) := by
  rcases hτ with rfl | rfl <;>
    [rw [YoungDiagram.signedColInterlaced_one]; rw [YoungDiagram.signedColInterlaced_neg_one]] <;>
  · rw [isVerticalStrip_iff_sub_rowLen_mem]; intro i
    have := isVerticalStrip_iff_sub_rowLen_mem.mp h (i + a)
    rw [rowLen_shiftSubDiagram, rowLen_shiftSubDiagram]; omega

private lemma shift_signedInterlaced {μ₁ μ₂ : YoungDiagram} (h : μ₁.InterlacedBy μ₂)
    (a₁ a₂ b : ℕ) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (ha : (a₁ : ℤ) - a₂ = (τ + 1) / 2) :
    YoungDiagram.SignedInterlaced τ (shiftSubDiagram μ₁ a₁ b) (shiftSubDiagram μ₂ a₂ b) := by
  rcases hτ with rfl | rfl <;>
    [rw [YoungDiagram.signedInterlaced_one]; rw [YoungDiagram.signedInterlaced_neg_one]] <;>
  · rw [YoungDiagram.interlacedBy_iff_sub_colLen_mem]; intro j
    have := YoungDiagram.interlacedBy_iff_sub_colLen_mem.mp h (j + b)
    rw [colLen_shiftSubDiagram, colLen_shiftSubDiagram]; omega

private lemma sliceOffsetI_two_mul_nonneg (ν : YoungDiagram) (l : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    sliceOffsetI ν l (2 * k) = l + rho1 ν - eps4 ν k := by
  rw [sliceOffsetI_two_mul]; by_cases h0 : k ≤ 0
  · obtain rfl : k = 0 := by omega
    simp
  · rw [ite_eq_right h0]
private lemma sliceOffsetJ_two_mul_nonneg (ν : YoungDiagram) (l : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    sliceOffsetJ ν l (2 * k) = l + rho2 ν - eps3 ν k := by
  rw [sliceOffsetJ_two_mul]; by_cases h0 : k ≤ 0
  · obtain rfl : k = 0 := by omega
    simp
  · rw [ite_eq_right h0]

private lemma offset_step_neg_even (ν : YoungDiagram) (l r : ℕ) :
    sliceOffsetI ν l (-2 * (r : ℤ) - 1) = sliceOffsetI ν l (-2 * (r : ℤ)) ∧
    (sliceOffsetJ ν l (-2 * (r : ℤ)) : ℤ) - sliceOffsetJ ν l (-2 * (r : ℤ) - 1) =
      (ν.transpose.edgeSeq (2 * (r : ℤ)) + 1) / 2 := by
  have h1 : -2 * (r : ℤ) = 2 * -(r : ℤ) := by ring
  have h2 : -2 * (r : ℤ) - 1 = 2 * -(r : ℤ) - 1 := by ring
  have hn : -(r : ℤ) ≤ 0 := by omega
  refine ⟨by rw [h2, h1, sliceOffsetI_two_mul_sub_one, sliceOffsetI_two_mul], ?_⟩
  rw [h2, h1, sliceOffsetJ_two_mul, sliceOffsetJ_two_mul_sub_one, ite_eq_left hn, ite_eq_left hn,
    show - -(r : ℤ) - 1 = (r : ℤ) - 1 by ring, show - -(r : ℤ) = (r : ℤ) by ring]
  have hstep := eps1_add_one ν ((r : ℤ) - 1)
  have := eps1_le_rho2 ν ((r : ℤ) - 1); have := eps1_le_rho2 ν (r : ℤ)
  rw [show (r : ℤ) - 1 + 1 = (r : ℤ) by ring] at hstep
  rcases ν.transpose.edgeSeq_mem_pair (2 * (r : ℤ)) with hp | hp <;>
    rw [hp] at hstep ⊢ <;> split_ifs at hstep <;> omega

private lemma offset_step_pos_even (ν : YoungDiagram) (l r : ℕ) :
    sliceOffsetI ν l (2 * (r : ℤ) + 1) = sliceOffsetI ν l (2 * (r : ℤ) + 2) ∧
    (sliceOffsetJ ν l (2 * (r : ℤ) + 1) : ℤ) - sliceOffsetJ ν l (2 * (r : ℤ) + 2) =
      (-ν.transpose.edgeSeq (-2 * ((r : ℤ) + 1)) + 1) / 2 := by
  have h1 : 2 * (r : ℤ) + 1 = 2 * ((r : ℤ) + 1) - 1 := by ring
  have h2 : 2 * (r : ℤ) + 2 = 2 * ((r : ℤ) + 1) := by ring
  have hpos : ¬((r : ℤ) + 1 ≤ 0) := by omega
  refine ⟨by rw [h1, h2, sliceOffsetI_two_mul_sub_one, sliceOffsetI_two_mul], ?_⟩
  rw [h1, h2, sliceOffsetJ_two_mul_sub_one, sliceOffsetJ_two_mul, ite_eq_right hpos,
    ite_eq_right hpos, add_sub_cancel_right]
  have hstep := eps3_add_one ν (r : ℤ)
  have := eps3_le_rho2 ν (r : ℤ); have := eps3_le_rho2 ν ((r : ℤ) + 1)
  rcases ν.transpose.edgeSeq_mem_pair (-2 * ((r : ℤ) + 1)) with hp | hp <;>
    rw [hp] at hstep ⊢ <;> split_ifs at hstep <;> omega

private lemma offset_step_neg_odd (ν : YoungDiagram) (l r : ℕ) :
    sliceOffsetJ ν l (-2 * (r : ℤ) - 1) = sliceOffsetJ ν l (-2 * (r : ℤ) - 2) ∧
    (sliceOffsetI ν l (-2 * (r : ℤ) - 1) : ℤ) - sliceOffsetI ν l (-2 * (r : ℤ) - 2) =
      (ν.transpose.edgeSeq (2 * (r : ℤ) + 1) + 1) / 2 := by
  have h1 : -2 * (r : ℤ) - 1 = 2 * -(r : ℤ) - 1 := by ring
  have h2 : -2 * (r : ℤ) - 2 = 2 * (-(r : ℤ) - 1) := by ring
  have hn1 : -(r : ℤ) ≤ 0 := by omega
  have hn2 : -(r : ℤ) - 1 ≤ 0 := by omega
  refine ⟨by
    rw [h1, h2, sliceOffsetJ_two_mul_sub_one, sliceOffsetJ_two_mul, ite_eq_left hn1,
      ite_eq_left hn2]; congr 2; ring, ?_⟩
  rw [h1, h2, sliceOffsetI_two_mul_sub_one, sliceOffsetI_two_mul, ite_eq_left hn1, ite_eq_left hn2,
    show - -(r : ℤ) - 1 = (r : ℤ) - 1 by ring, show -(-(r : ℤ) - 1) - 1 = (r : ℤ) by ring]
  have hstep := eps2_add_one ν ((r : ℤ) - 1)
  have := eps2_le_rho1 ν ((r : ℤ) - 1); have := eps2_le_rho1 ν (r : ℤ)
  rw [show (r : ℤ) - 1 + 1 = (r : ℤ) by ring] at hstep
  rcases ν.transpose.edgeSeq_mem_pair (2 * (r : ℤ) + 1) with hp | hp <;>
    rw [hp] at hstep ⊢ <;> split_ifs at hstep <;> omega

private lemma offset_step_nonneg_odd (ν : YoungDiagram) (l r : ℕ) :
    sliceOffsetJ ν l (2 * (r : ℤ) + 1) = sliceOffsetJ ν l (2 * (r : ℤ)) ∧
    (sliceOffsetI ν l (2 * (r : ℤ)) : ℤ) - sliceOffsetI ν l (2 * (r : ℤ) + 1) =
      (-ν.transpose.edgeSeq (-2 * (r : ℤ) - 1) + 1) / 2 := by
  have h1 : 2 * (r : ℤ) + 1 = 2 * ((r : ℤ) + 1) - 1 := by ring
  have hpos : ¬((r : ℤ) + 1 ≤ 0) := by omega
  refine ⟨by
    rw [h1, sliceOffsetJ_two_mul_sub_one, sliceOffsetJ_two_mul_nonneg ν l (Nat.cast_nonneg r),
      ite_eq_right hpos, add_sub_cancel_right], ?_⟩
  rw [h1, sliceOffsetI_two_mul_sub_one, sliceOffsetI_two_mul_nonneg ν l (Nat.cast_nonneg r),
    ite_eq_right hpos]
  have hstep := eps4_add_one ν (r : ℤ)
  have := eps4_le_rho1 ν (r : ℤ); have := eps4_le_rho1 ν ((r : ℤ) + 1)
  rw [show -2 * ((r : ℤ) + 1) + 1 = -2 * (r : ℤ) - 1 by ring] at hstep
  rcases ν.transpose.edgeSeq_mem_pair (-2 * (r : ℤ) - 1) with hp | hp <;>
    rw [hp] at hstep ⊢ <;> split_ifs at hstep <;> omega

/-- **Lemma 3.12 & §3.3**
for antidiagonal slices $\{\widetilde{\bm{\wp}}_\pi(\nu, l)_k\}_{k \in \mathbb{Z}}$. -/
theorem isInterlacingSecondType_antiDiagRPCSliceL (π : PyramidPartition) (ν : YoungDiagram)
    (l : ℕ) : IsInterlacingSecondType ν (antiDiagRPCSliceL π ν l) := by
  have hY := π.isPyramidInterlacingChain_antiDiagYoungDiagram
  intro k; refine ⟨?_, ?_⟩
  · by_cases hk : k ≤ 0
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = -(r : ℤ) := ⟨(-k).toNat, by omega⟩
      obtain ⟨ha, hb⟩ := offset_step_neg_even ν l r
      have hτ := ν.transpose.edgeSeq_mem_pair (2 * (r : ℤ))
      have hgoal : YoungDiagram.SignedColInterlaced (ν.transpose.edgeSeq (2 * (r : ℤ)))
          (antiDiagRPCSliceL π ν l (-2 * (r : ℤ)))
          (antiDiagRPCSliceL π ν l (-2 * (r : ℤ) - 1)) := by
        dsimp only [antiDiagRPCSliceL]; rw [ha]
        exact shift_signedColInterlaced (hY r).2.2.1 _ _ _ hτ hb
      convert hgoal using 2 <;> ring
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = (r : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      obtain ⟨ha, hb⟩ := offset_step_pos_even ν l r
      have hτ := ν.transpose.edgeSeq_mem_pair (-2 * ((r : ℤ) + 1))
      have hτ' : -ν.transpose.edgeSeq (-2 * ((r : ℤ) + 1)) = 1 ∨
          -ν.transpose.edgeSeq (-2 * ((r : ℤ) + 1)) = -1 := by rcases hτ with h | h <;> omega
      have hgoal : YoungDiagram.SignedColInterlaced (ν.transpose.edgeSeq (-2 * ((r : ℤ) + 1)))
          (antiDiagRPCSliceL π ν l (2 * (r : ℤ) + 2))
          (antiDiagRPCSliceL π ν l (2 * (r : ℤ) + 1)) := by
        rw [← YoungDiagram.signedColInterlaced_neg]; dsimp only [antiDiagRPCSliceL]; rw [ha]
        exact shift_signedColInterlaced (hY r).2.1 _ _ _ hτ' hb
      convert hgoal using 2 <;> ring
  · by_cases hk : k < 0
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = -(r : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
      obtain ⟨hb, ha⟩ := offset_step_neg_odd ν l r
      have hτ := ν.transpose.edgeSeq_mem_pair (2 * (r : ℤ) + 1)
      have hgoal : YoungDiagram.SignedInterlaced (ν.transpose.edgeSeq (2 * (r : ℤ) + 1))
          (antiDiagRPCSliceL π ν l (-2 * (r : ℤ) - 1))
          (antiDiagRPCSliceL π ν l (-2 * (r : ℤ) - 2)) := by
        dsimp only [antiDiagRPCSliceL]; rw [hb]
        exact shift_signedInterlaced (hY r).2.2.2 _ _ _ hτ ha
      convert hgoal using 2 <;> ring
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = (r : ℤ) := ⟨k.toNat, by omega⟩
      obtain ⟨hb, ha⟩ := offset_step_nonneg_odd ν l r
      have hτ := ν.transpose.edgeSeq_mem_pair (-2 * (r : ℤ) - 1)
      have hτ' : -ν.transpose.edgeSeq (-2 * (r : ℤ) - 1) = 1 ∨
          -ν.transpose.edgeSeq (-2 * (r : ℤ) - 1) = -1 := by rcases hτ with h | h <;> omega
      rw [← YoungDiagram.signedInterlaced_neg]; dsimp only [antiDiagRPCSliceL]; rw [hb]
      exact shift_signedInterlaced (hY r).1 _ _ _ hτ' ha

/-- **Lemma 3.12 & §3.3**
for diagonal slices $\{\bm{\wp}_\pi(\nu, l)_k\}_{k \in \mathbb{Z}}$. -/
theorem isInterlacingSecondType_diagRPCSliceL (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    IsInterlacingSecondType ν (diagRPCSliceL π ν l) := by
  have hfn : diagRPCSliceL π ν l = antiDiagRPCSliceL (pyramidSwapW π) ν l :=
    funext fun k ↦ (antiDiagRPCSliceL_pyramidSwapW π ν l k).symm
  rw [hfn]; exact isInterlacingSecondType_antiDiagRPCSliceL (pyramidSwapW π) ν l
theorem isInterlacingSecondType_antiDiagRPCSlice (π : PyramidPartition) (ν : YoungDiagram) :
    IsInterlacingSecondType ν (antiDiagRPCSlice π ν) :=
  isInterlacingSecondType_antiDiagRPCSliceL π ν 0
theorem isInterlacingSecondType_diagRPCSlice (π : PyramidPartition) (ν : YoungDiagram) :
    IsInterlacingSecondType ν (diagRPCSlice π ν) :=
  isInterlacingSecondType_diagRPCSliceL π ν 0
/-- **Lemma**: $\widetilde{\bm{\wp}}_\pi(\nu, l)$ is of
antidiagonal type $\nu$. -/
theorem isAntiDiagType_antiDiagRPCL (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    IsAntiDiagType ν (antiDiagRPCL π ν l) :=
  ⟨isRestrictedPyramidConfig_antiDiagRPCL π ν l, antiDiagRPCSliceL π ν l,
   isShiftedAntiDiagSlice_antiDiagRPCL π ν l, isInterlacingSecondType_antiDiagRPCSliceL π ν l⟩
/-- **Lemma**: $\bm{\wp}_\pi(\nu, l)$ is of diagonal type
$\nu$. -/
theorem isDiagType_diagRPCL (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    IsDiagType ν (diagRPCL π ν l) :=
  ⟨isRestrictedPyramidConfig_diagRPCL π ν l, diagRPCSliceL π ν l,
   isShiftedDiagSlice_diagRPCL π ν l, isInterlacingSecondType_diagRPCSliceL π ν l⟩
/-- **Lemma 3.12**: $\widetilde{\bm{\wp}}_\pi(\nu)$ is of
antidiagonal type $\nu$. -/
theorem isAntiDiagType_antiDiagRPC (π : PyramidPartition) (ν : YoungDiagram) :
    IsAntiDiagType ν (antiDiagRPC π ν) := isAntiDiagType_antiDiagRPCL π ν 0
/-- **Lemma 3.12**: $\bm{\wp}_\pi(\nu)$ is of diagonal type $\nu$. -/
theorem isDiagType_diagRPC (π : PyramidPartition) (ν : YoungDiagram) :
    IsDiagType ν (diagRPC π ν) := isDiagType_diagRPCL π ν 0

/-- **Definition 3.14 & Section 3.3**:
$\mathfrak{RP}_+(\nu, l) = \{\widetilde{\bm{\wp}}_\pi(\nu, l) \mid \pi \in \mathfrak{P}\}$. -/
@[expose] def rpcClassPlusL (ν : YoungDiagram) (l : ℕ) : Set (Finset Brick) :=
  Set.range fun π : PyramidPartition ↦ antiDiagRPCL π ν l
/-- **Definition 3.14 & Section 3.3**:
$\mathfrak{RP}_-(\nu, l) = \{\bm{\wp}_\pi(\nu, l) \mid \pi \in \mathfrak{P}\}$. -/
@[expose] def rpcClassMinusL (ν : YoungDiagram) (l : ℕ) : Set (Finset Brick) :=
  Set.range fun π : PyramidPartition ↦ diagRPCL π ν l
/-- Class $\mathfrak{RP}_+(\nu) = \mathfrak{RP}_+(\nu, 0)$
(Remark 3.15 `\label{v-0-type-classes}`). -/
abbrev rpcClassPlus (ν : YoungDiagram) : Set (Finset Brick) := rpcClassPlusL ν 0
/-- Class $\mathfrak{RP}_-(\nu) = \mathfrak{RP}_-(\nu, 0)$
(Remark 3.15 `\label{v-0-type-classes}`). -/
abbrev rpcClassMinus (ν : YoungDiagram) : Set (Finset Brick) := rpcClassMinusL ν 0

/-- **Remark 3.16**: $\widetilde{\bm{\wp}}_\pi(\emptyset) = \pi$. -/
@[simp] theorem antiDiagRPC_bot (π : PyramidPartition) : antiDiagRPC π ⊥ = π.bricks := by
  ext b; obtain ⟨m, i, j, rfl⟩ := exists_antiDiagBrick b; simp [antiDiagRPC]
/-- **Remark 3.16**: $\bm{\wp}_\pi(\emptyset) = \pi$. -/
@[simp] theorem diagRPC_bot (π : PyramidPartition) : diagRPC π ⊥ = π.bricks := by
  ext b; obtain ⟨m, i, j, rfl⟩ := exists_diagBrick b; simp [diagRPC]
/-- **Remark 3.16**: $\mathfrak{RP}_+(\emptyset) = \mathfrak{P}$ and
$\mathfrak{RP}_-(\emptyset) = \mathfrak{P}$. -/
theorem rpcClassPlus_bot : rpcClassPlus ⊥ = Set.range PyramidPartition.bricks := by
  ext ℘; simp [rpcClassPlus, rpcClassPlusL]
theorem rpcClassMinus_bot : rpcClassMinus ⊥ = Set.range PyramidPartition.bricks := by
  ext ℘; simp [rpcClassMinus, rpcClassMinusL]

private lemma pathPos_z_nonneg {u v : ConifoldVertex} (p : Quiver.Path u v) :
    0 ≤ (pathPos p).2.2 := by
  induction p with
  | nil => simp
  | cons q f ih =>
    rw [pathPos_cons]; have : (f.label.vec3).2.2 = 1 := by cases f.label <;> rfl
    dsimp only [Prod.snd_add]; omega

/-- **Remark 3.16**: for any $\nu \neq \emptyset$, distinct pyramid partitions
$\pi_1 \neq \pi_2$ can yield
$\widetilde{\bm{\wp}}_{\pi_1}(\nu) = \widetilde{\bm{\wp}}_{\pi_2}(\nu)$ and
$\bm{\wp}_{\pi_1}(\nu) = \bm{\wp}_{\pi_2}(\nu)$. -/
theorem exists_ne_pyramidPartition_rpc_eq {ν : YoungDiagram} (hν : ν ≠ ⊥) :
    ∃ π₁ π₂ : PyramidPartition, π₁ ≠ π₂ ∧
      antiDiagRPC π₁ ν = antiDiagRPC π₂ ν ∧ diagRPC π₁ ν = diagRPC π₂ ν := by
  have hrho : rho1 ν ≠ 0 ∨ rho2 ν ≠ 0 := by
    by_contra h; exact hν ((eq_bot_iff_rho_eq_zero ν).mpr ⟨by omega, by omega⟩)
  let π₀ : PyramidPartition := PyramidPartition.ofConsClosed {emptyBrick} fun _ _ p e hp ↦ by
    have hz := congrArg (fun b ↦ (brickPos b).2.2) (Finset.mem_singleton.mp hp)
    rw [brickPos_emptyBrick, brickPos_mkBrick, pathPos_cons] at hz
    have : (e.label.vec3).2.2 = 1 := by cases e.label <;> rfl
    have := pathPos_z_nonneg p; dsimp only [Prod.snd_add] at hz; omega
  have hbricks : π₀.bricks = {emptyBrick} := rfl
  have hI : sliceOffsetI ν 0 0 = rho1 ν := by simp [sliceOffsetI]
  have hJ : sliceOffsetJ ν 0 0 = rho2 ν := by simp [sliceOffsetJ]
  refine ⟨⊥, π₀, fun h ↦ ?_, ?_, ?_⟩
  · have := (congrArg PyramidPartition.bricks h).trans hbricks; simp at this
  · ext b; dsimp only [antiDiagRPC, antiDiagRPCL]; rw [hbricks]
    simp only [PyramidPartition.bricks_bot, Finset.filter_empty, Finset.notMem_empty, false_iff,
      Finset.mem_filter, not_and]
    intro hb; obtain rfl := Finset.mem_singleton.mp hb
    have heq : emptyBrick = antiDiagBrick 0 0 0 := brickPos_injective (by
      rw [brickPos_emptyBrick, brickPos_antiDiagBrick, sliceParitySign_even 0 rfl]; decide)
    rw [heq, ← antiDiagBrickEquiv_apply (x := (0, 0, 0)), antiDiagBrickEquiv.symm_apply_apply]
    dsimp only; rw [hI, hJ]; omega
  · ext b; dsimp only [diagRPC, diagRPCL]; rw [hbricks]
    simp only [PyramidPartition.bricks_bot, Finset.filter_empty, Finset.notMem_empty, false_iff,
      Finset.mem_filter, not_and]
    intro hb; obtain rfl := Finset.mem_singleton.mp hb
    have heq : emptyBrick = diagBrick 0 0 0 := brickPos_injective (by
      rw [brickPos_emptyBrick, brickPos_diagBrick, sliceParitySign_even 0 rfl]; decide)
    rw [heq, ← diagBrickEquiv_apply (x := (0, 0, 0)), diagBrickEquiv.symm_apply_apply]
    dsimp only; rw [hI, hJ]; omega

private def padDiagram (η : YoungDiagram) (A B Θ Ξ : ℕ) : YoungDiagram where
  cells := (Finset.range (A + Θ) ×ˢ Finset.range (B + Ξ)).filter
    fun c ↦ c.1 < A ∨ c.2 < B ∨ (c.1 - A, c.2 - B) ∈ η
  isLowerSet := fun ⟨_, _⟩ ⟨i₁, j₁⟩ ⟨_, _⟩ h₂ ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₂ ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases hA : i₁ < A; · exact Or.inl hA
    by_cases hB : j₁ < B; · exact Or.inr (Or.inl hB)
    rcases h₂.2 with hA₂ | hB₂ | hm <;>
      [omega; omega;
       exact Or.inr (Or.inr (η.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) hm))]
private lemma mem_padDiagram {η : YoungDiagram} {A B Θ Ξ : ℕ} {i j : ℕ} :
    (i, j) ∈ padDiagram η A B Θ Ξ ↔
      i < A + Θ ∧ j < B + Ξ ∧ (i < A ∨ j < B ∨ (i - A, j - B) ∈ η) := by
  change (i, j) ∈ (padDiagram η A B Θ Ξ).cells ↔ _; simp [padDiagram, and_assoc]
private lemma shiftSubDiagram_padDiagram {η : YoungDiagram} {A B Θ Ξ : ℕ}
    (hΘ : η.colLen 0 ≤ Θ) (hΞ : η.rowLen 0 ≤ Ξ) :
    shiftSubDiagram (padDiagram η A B Θ Ξ) A B = η := by
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_shiftSubDiagram, mem_padDiagram]
  dsimp only; simp only [Nat.add_sub_cancel]
  refine ⟨fun ⟨_, _, h⟩ ↦ by rcases h with hA | hB | hm <;> [omega; omega; exact hm],
    fun h ↦ ⟨?_, ?_, Or.inr (Or.inr h)⟩⟩
  · have := YoungDiagram.mem_iff_lt_colLen.mp h; have := η.colLen_anti 0 j (Nat.zero_le j); omega
  · have := YoungDiagram.mem_iff_lt_rowLen.mp h; have := η.rowLen_anti 0 i (Nat.zero_le i); omega
private lemma shiftSubDiagram_padDiagram_bot_of_le {A B Θ Ξ a b : ℕ}
    (ha : A ≤ a) (hb : B ≤ b) : shiftSubDiagram (padDiagram ⊥ A B Θ Ξ) a b = ⊥ := by
  rw [show a = A + (a - A) by omega, show b = B + (b - B) by omega,
    ← shiftSubDiagram_shiftSubDiagram, shiftSubDiagram_padDiagram (by simp) (by simp)]
  exact le_bot_iff.mp (shiftSubDiagram_le_self ⊥ _ _)
private lemma shiftSubDiagram_padDiagram_eq_bot {η : YoungDiagram} {A B Θ Ξ a b : ℕ}
    (h : A + Θ ≤ a ∨ B + Ξ ≤ b) : shiftSubDiagram (padDiagram η A B Θ Ξ) a b = ⊥ :=
  YoungDiagram.ext (Finset.ext fun ⟨_, _⟩ ↦ by
    simp only [YoungDiagram.mem_cells, mem_shiftSubDiagram, mem_padDiagram,
      YoungDiagram.notMem_bot, iff_false]; omega)
private lemma rowLen_padDiagram {η : YoungDiagram} {A B Θ Ξ : ℕ} (hΞ : η.rowLen 0 ≤ Ξ) (i : ℕ) :
    (padDiagram η A B Θ Ξ).rowLen i =
      if i < A then B + Ξ else if i < A + Θ then B + η.rowLen (i - A) else 0 :=
  nat_eq_of_forall_lt_iff fun j ↦ by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_padDiagram]
    have := (η.rowLen_anti 0 (i - A) (Nat.zero_le _)).trans hΞ
    split_ifs <;> simp only [YoungDiagram.mem_iff_lt_rowLen] <;> omega
private lemma colLen_padDiagram {η : YoungDiagram} {A B Θ Ξ : ℕ} (hΘ : η.colLen 0 ≤ Θ) (j : ℕ) :
    (padDiagram η A B Θ Ξ).colLen j =
      if j < B then A + Θ else if j < B + Ξ then A + η.colLen (j - B) else 0 :=
  nat_eq_of_forall_lt_iff fun i ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_padDiagram]
    have := (η.colLen_anti 0 (j - B) (Nat.zero_le _)).trans hΘ
    split_ifs <;> simp only [YoungDiagram.mem_iff_lt_colLen] <;> omega
private lemma pad_isVerticalStrip {η₁ η₂ : YoungDiagram} {A B₁ B₂ Θ Ξ : ℕ} {τ : ℤ}
    (hΞ₁ : η₁.rowLen 0 ≤ Ξ) (hΞ₂ : η₂.rowLen 0 ≤ Ξ)
    (hτ : τ = 1 ∨ τ = -1) (hs : YoungDiagram.SignedColInterlaced τ η₁ η₂)
    (hB : (B₁ : ℤ) - B₂ = (τ + 1) / 2) :
    (padDiagram η₁ A B₁ Θ Ξ).IsVerticalStrip (padDiagram η₂ A B₂ Θ Ξ) := by
  rw [isVerticalStrip_iff_sub_rowLen_mem]; intro i
  rw [rowLen_padDiagram hΞ₁, rowLen_padDiagram hΞ₂]
  rcases hτ with rfl | rfl <;>
    [rw [YoungDiagram.signedColInterlaced_one, isVerticalStrip_iff_sub_rowLen_mem] at hs;
     rw [YoungDiagram.signedColInterlaced_neg_one, isVerticalStrip_iff_sub_rowLen_mem] at hs] <;>
    (have := hs (i - A); split_ifs <;> omega)
private lemma pad_interlacedBy {η₁ η₂ : YoungDiagram} {A₁ A₂ B Θ Ξ : ℕ} {τ : ℤ}
    (hΘ₁ : η₁.colLen 0 ≤ Θ) (hΘ₂ : η₂.colLen 0 ≤ Θ)
    (hτ : τ = 1 ∨ τ = -1) (hs : YoungDiagram.SignedInterlaced τ η₁ η₂)
    (hA : (A₁ : ℤ) - A₂ = (τ + 1) / 2) :
    (padDiagram η₁ A₁ B Θ Ξ).InterlacedBy (padDiagram η₂ A₂ B Θ Ξ) := by
  rw [YoungDiagram.interlacedBy_iff_sub_colLen_mem]; intro j
  rw [colLen_padDiagram hΘ₁, colLen_padDiagram hΘ₂]
  rcases hτ with rfl | rfl <;>
    [rw [YoungDiagram.signedInterlaced_one, YoungDiagram.interlacedBy_iff_sub_colLen_mem] at hs;
     rw [YoungDiagram.signedInterlaced_neg_one, YoungDiagram.interlacedBy_iff_sub_colLen_mem] at hs]
    <;> (have := hs (j - B); split_ifs <;> omega)

/-- **Lemma 3.17 & Section 3.3**:
every eventually-empty sequence $\{\eta_k\}_{k \in \mathbb{Z}}$ satisfying
`IsInterlacingSecondType ν η` is realized as $\widetilde{\bm{\wp}}_\pi(\nu, l)_k = \eta_k$ for
some pyramid partition $\pi \in \mathfrak{P}$. -/
theorem exists_pyramidPartition_antiDiagRPCSliceL_eq (ν : YoungDiagram) (l : ℕ)
    (η : ℤ → YoungDiagram) (hη : IsInterlacingSecondType ν η)
    (hsupp : ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥) :
    ∃ π : PyramidPartition, ∀ k : ℤ, antiDiagRPCSliceL π ν l k = η k := by
  obtain ⟨N, hN⟩ := hsupp
  let h : ℕ := max N (varrho ν + 1)
  have hh_pos : 1 ≤ h := le_trans (by omega) (le_max_right N (varrho ν + 1))
  have hη_out (m : ℤ) (hm : 2 * h ≤ m.natAbs) : η m = ⊥ :=
    hN m ((le_max_left N (varrho ν + 1)).trans (by omega))
  let S := Finset.Icc (-2 * (h : ℤ)) (2 * (h : ℤ))
  let Θ : ℕ := S.sup fun m ↦ (η m).colLen 0; let Ξ : ℕ := S.sup fun m ↦ (η m).rowLen 0
  have hΘ (m : ℤ) : (η m).colLen 0 ≤ Θ := by
    by_cases hm : m ∈ S; · exact Finset.le_sup (f := fun x ↦ (η x).colLen 0) hm
    rw [Finset.mem_Icc] at hm; rw [hη_out m (by omega)]; simp
  have hΞ (m : ℤ) : (η m).rowLen 0 ≤ Ξ := by
    by_cases hm : m ∈ S; · exact Finset.le_sup (f := fun x ↦ (η x).rowLen 0) hm
    rw [Finset.mem_Icc] at hm; rw [hη_out m (by omega)]; simp
  let Aneg : ℕ := l + rho1 ν - eps2Inf ν; let Bneg : ℕ := l + rho2 ν - eps1Inf ν
  let Apos : ℕ := l + rho1 ν - eps4Inf ν; let Bpos : ℕ := l + rho2 ν - eps3Inf ν
  let μneg : YoungDiagram := padDiagram ⊥ Aneg Bneg Θ Ξ
  let μpos : YoungDiagram := padDiagram ⊥ Apos Bpos Θ Ξ
  have hoff_neg (m : ℤ) (hm : m ≤ -2 * (h : ℤ)) :
      sliceOffsetI ν l m = Aneg ∧ sliceOffsetJ ν l m = Bneg := by
    have hvr : varrho ν + 1 ≤ h := le_max_right N (varrho ν + 1)
    have := le_max_left (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
    obtain ⟨k, rfl | rfl⟩ : ∃ k : ℤ, m = 2 * k ∨ m = 2 * k - 1 := ⟨(m + 1) / 2, by omega⟩
    · have hk : k ≤ 0 := by omega
      rw [sliceOffsetI_two_mul, sliceOffsetJ_two_mul, ite_eq_left hk, ite_eq_left hk,
        eps2_eq_eps2Inf_of_ge ν (by unfold varrho at hvr; omega),
        eps1_eq_eps1Inf_of_ge ν (by unfold varrho at hvr; omega)]; exact ⟨rfl, rfl⟩
    · have hk : k ≤ 0 := by omega
      rw [sliceOffsetI_two_mul_sub_one, sliceOffsetJ_two_mul_sub_one, ite_eq_left hk,
        ite_eq_left hk, eps2_eq_eps2Inf_of_ge ν (by unfold varrho at hvr; omega),
        eps1_eq_eps1Inf_of_ge ν (by unfold varrho at hvr; omega)]; exact ⟨rfl, rfl⟩
  have hoff_pos (m : ℤ) (hm : 2 * (h : ℤ) ≤ m) :
      sliceOffsetI ν l m = Apos ∧ sliceOffsetJ ν l m = Bpos := by
    have hvr : varrho ν + 1 ≤ h := le_max_right N (varrho ν + 1)
    have := le_max_right (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
    obtain ⟨k, rfl | rfl⟩ : ∃ k : ℤ, m = 2 * k ∨ m = 2 * k - 1 := ⟨(m + 1) / 2, by omega⟩
    · have hk : ¬(k ≤ 0) := by omega
      rw [sliceOffsetI_two_mul, sliceOffsetJ_two_mul, ite_eq_right hk, ite_eq_right hk,
        eps4_eq_eps4Inf_of_ge ν (by unfold varrho at hvr; omega),
        eps3_eq_eps3Inf_of_ge ν (by unfold varrho at hvr; omega)]; exact ⟨rfl, rfl⟩
    · have hk : ¬(k ≤ 0) := by omega
      rw [sliceOffsetI_two_mul_sub_one, sliceOffsetJ_two_mul_sub_one, ite_eq_right hk,
        ite_eq_right hk, eps4_eq_eps4Inf_of_ge ν (by unfold varrho at hvr; omega),
        eps3_eq_eps3Inf_of_ge ν (by unfold varrho at hvr; omega)]; exact ⟨rfl, rfl⟩
  let Y : ℤ → YoungDiagram := fun m ↦
    if m < -2 * (h : ℤ) - 1 then shiftSubDiagram μneg 0 ((-2 * (h : ℤ) - 1 - m) / 2).toNat
    else if m ≤ 2 * (h : ℤ) then padDiagram (η m) (sliceOffsetI ν l m) (sliceOffsetJ ν l m) Θ Ξ
    else shiftSubDiagram μpos ((m - 2 * (h : ℤ) + 1) / 2).toNat 0
  have hY_core {m : ℤ} (h1 : -2 * (h : ℤ) - 1 ≤ m) (h2 : m ≤ 2 * (h : ℤ)) :
      Y m = padDiagram (η m) (sliceOffsetI ν l m) (sliceOffsetJ ν l m) Θ Ξ := by
    dsimp only [Y]; rw [ite_eq_right (not_lt.mpr h1), ite_eq_left h2]
  have hY_neg {m : ℤ} (hm : m < -2 * (h : ℤ) - 1) :
      Y m = shiftSubDiagram μneg 0 ((-2 * (h : ℤ) - 1 - m) / 2).toNat := by
    dsimp only [Y]; rw [ite_eq_left hm]
  have hY_pos {m : ℤ} (hm : 2 * (h : ℤ) < m) :
      Y m = shiftSubDiagram μpos ((m - 2 * (h : ℤ) + 1) / 2).toNat 0 := by
    dsimp only [Y]; rw [ite_eq_right (by omega), ite_eq_right (not_le.mpr hm)]
  have hY_neg_end : Y (-2 * (h : ℤ) - 1) = μneg := by
    rw [hY_core le_rfl (by omega), hη_out _ (by omega),
      (hoff_neg _ (by omega)).1, (hoff_neg _ (by omega)).2]
  have hY_pos_end : Y (2 * (h : ℤ)) = μpos := by
    rw [hY_core (by omega) le_rfl, hη_out _ (by omega),
      (hoff_pos _ le_rfl).1, (hoff_pos _ le_rfl).2]
  have hchain : IsPyramidInterlacingChain Y := fun r ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hr : r < h
      · rw [hY_core (by omega) (by omega), hY_core (by omega) (by omega)]
        obtain ⟨hb, ha⟩ := offset_step_nonneg_odd ν l r
        have hτ := ν.transpose.edgeSeq_mem_pair (-2 * (r : ℤ) - 1)
        have hτ' : -ν.transpose.edgeSeq (-2 * (r : ℤ) - 1) = 1 ∨
            -ν.transpose.edgeSeq (-2 * (r : ℤ) - 1) = -1 := by rcases hτ with t | t <;> omega
        rw [hb]; exact pad_interlacedBy (hΘ _) (hΘ _) hτ'
          ((YoungDiagram.signedInterlaced_neg _ _ _).mpr (hη r).2) ha
      · have h1 : Y (2 * (r : ℤ)) = shiftSubDiagram μpos (r - h) 0 := by
          by_cases heq : r = h; · subst heq; rw [hY_pos_end, Nat.sub_self, shiftSubDiagram_zero]
          rw [hY_pos (by omega)]; congr 2; omega
        have h2 : Y (2 * (r : ℤ) + 1) = shiftSubDiagram μpos (r - h + 1) 0 := by
          rw [hY_pos (by omega)]; congr 2; omega
        rw [h1, h2, YoungDiagram.interlacedBy_iff_sub_colLen_mem]; intro _
        rw [colLen_shiftSubDiagram, colLen_shiftSubDiagram]; omega
    · by_cases hr : r + 1 ≤ h
      · rw [hY_core (by omega) (by omega), hY_core (by omega) (by omega)]
        obtain ⟨ha, hb⟩ := offset_step_pos_even ν l r
        have hτ := ν.transpose.edgeSeq_mem_pair (-2 * ((r : ℤ) + 1))
        have hτ' : -ν.transpose.edgeSeq (-2 * ((r : ℤ) + 1)) = 1 ∨
            -ν.transpose.edgeSeq (-2 * ((r : ℤ) + 1)) = -1 := by rcases hτ with t | t <;> omega
        have hs : YoungDiagram.SignedColInterlaced (-ν.transpose.edgeSeq (-2 * ((r : ℤ) + 1)))
            (η (2 * (r : ℤ) + 1)) (η (2 * (r : ℤ) + 2)) := by
          convert (YoungDiagram.signedColInterlaced_neg _ _ _).mpr (hη ((r : ℤ) + 1)).1
            using 2 <;> ring
        rw [← ha]; exact pad_isVerticalStrip (hΞ _) (hΞ _) hτ' hs hb
      · have h1 : Y (2 * (r : ℤ) + 1) = shiftSubDiagram μpos (r - h + 1) 0 := by
          rw [hY_pos (by omega)]; congr 2; omega
        have h2 : Y (2 * (r : ℤ) + 2) = shiftSubDiagram μpos (r - h + 1) 0 := by
          rw [hY_pos (by omega)]; congr 2; omega
        rw [h1, h2, isVerticalStrip_iff_sub_rowLen_mem]; intro _; simp
    · by_cases hr : r ≤ h
      · rw [hY_core (by omega) (by omega), hY_core (by omega) (by omega)]
        obtain ⟨ha, hb⟩ := offset_step_neg_even ν l r
        have hτ := ν.transpose.edgeSeq_mem_pair (2 * (r : ℤ))
        have hs : YoungDiagram.SignedColInterlaced (ν.transpose.edgeSeq (2 * (r : ℤ)))
            (η (-2 * (r : ℤ))) (η (-2 * (r : ℤ) - 1)) := by
          convert (hη (-(r : ℤ))).1 using 2 <;> ring
        rw [ha]; exact pad_isVerticalStrip (hΞ _) (hΞ _) hτ hs hb
      · have h1 : Y (-2 * (r : ℤ)) = shiftSubDiagram μneg 0 (r - h - 1) := by
          rw [hY_neg (by omega)]; congr 2; omega
        have h2 : Y (-2 * (r : ℤ) - 1) = shiftSubDiagram μneg 0 (r - h) := by
          rw [hY_neg (by omega)]; congr 2; omega
        rw [h1, h2, isVerticalStrip_iff_sub_rowLen_mem]; intro _
        rw [rowLen_shiftSubDiagram, rowLen_shiftSubDiagram]; omega
    · by_cases hr : r < h
      · rw [hY_core (by omega) (by omega), hY_core (by omega) (by omega)]
        obtain ⟨hb, ha⟩ := offset_step_neg_odd ν l r
        have hτ := ν.transpose.edgeSeq_mem_pair (2 * (r : ℤ) + 1)
        have hs : YoungDiagram.SignedInterlaced (ν.transpose.edgeSeq (2 * (r : ℤ) + 1))
            (η (-2 * (r : ℤ) - 1)) (η (-2 * (r : ℤ) - 2)) := by
          convert (hη (-(r : ℤ) - 1)).2 using 2 <;> ring
        rw [← hb]; exact pad_interlacedBy (hΘ _) (hΘ _) hτ hs ha
      · have h1 : Y (-2 * (r : ℤ) - 1) = shiftSubDiagram μneg 0 (r - h) := by
          by_cases heq : r = h; · subst heq; rw [hY_neg_end, Nat.sub_self, shiftSubDiagram_zero]
          rw [hY_neg (by omega)]; congr 2; omega
        have h2 : Y (-2 * (r : ℤ) - 2) = shiftSubDiagram μneg 0 (r - h) := by
          rw [hY_neg (by omega)]; congr 2; omega
        rw [h1, h2, YoungDiagram.interlacedBy_iff_sub_colLen_mem]; intro _; simp
  let M : ℕ := 2 * h + 2 * (Apos + Θ + Bneg + Ξ) + 4
  have hY_supp (m : ℤ) (hm : M ≤ m.natAbs) : Y m = ⊥ := by
    dsimp only [Y]; split_ifs with hlt hle
    · exact shiftSubDiagram_padDiagram_eq_bot (Or.inr (by dsimp only [M] at hm; omega))
    · exfalso; dsimp only [M] at hm; omega
    · exact shiftSubDiagram_padDiagram_eq_bot (Or.inl (by dsimp only [M] at hm; omega))
  refine ⟨PyramidPartition.ofAntiDiagChain Y hchain M hY_supp, fun m ↦ ?_⟩
  rw [antiDiagRPCSliceL, PyramidPartition.antiDiagYoungDiagram_ofAntiDiagChain]
  by_cases hlt : m < -2 * (h : ℤ) - 1
  · rw [hY_neg hlt, (hoff_neg m (by omega)).1, (hoff_neg m (by omega)).2, hη_out m (by omega),
      shiftSubDiagram_shiftSubDiagram]
    exact shiftSubDiagram_padDiagram_bot_of_le (by omega) (by omega)
  · by_cases hle : m ≤ 2 * (h : ℤ)
    · rw [hY_core (not_lt.mp hlt) hle]; exact shiftSubDiagram_padDiagram (hΘ m) (hΞ m)
    · rw [hY_pos (not_le.mp hle), (hoff_pos m (by omega)).1, (hoff_pos m (by omega)).2,
        hη_out m (by omega), shiftSubDiagram_shiftSubDiagram]
      exact shiftSubDiagram_padDiagram_bot_of_le (by omega) (by omega)

/-- **Lemma 3.17 & Section 3.3**:
every eventually-empty sequence $\{\eta_k\}_{k \in \mathbb{Z}}$ satisfying
`IsInterlacingSecondType ν η` is realized as $\bm{\wp}_\vartheta(\nu, l)_k = \eta_k$ for some
pyramid partition $\vartheta \in \mathfrak{P}$. -/
theorem exists_pyramidPartition_diagRPCSliceL_eq (ν : YoungDiagram) (l : ℕ)
    (η : ℤ → YoungDiagram) (hη : IsInterlacingSecondType ν η)
    (hsupp : ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥) :
    ∃ ϑ : PyramidPartition, ∀ k : ℤ, diagRPCSliceL ϑ ν l k = η k := by
  obtain ⟨π, hπ⟩ := exists_pyramidPartition_antiDiagRPCSliceL_eq ν l η hη hsupp
  exact ⟨pyramidSwapW π, fun k ↦ (diagRPCSliceL_pyramidSwapW π ν l k).trans (hπ k)⟩
theorem exists_pyramidPartition_antiDiagRPCSlice_eq (ν : YoungDiagram)
    (η : ℤ → YoungDiagram) (hη : IsInterlacingSecondType ν η)
    (hsupp : ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥) :
    ∃ π : PyramidPartition, ∀ k : ℤ, antiDiagRPCSlice π ν k = η k :=
  exists_pyramidPartition_antiDiagRPCSliceL_eq ν 0 η hη hsupp
theorem exists_pyramidPartition_diagRPCSlice_eq (ν : YoungDiagram)
    (η : ℤ → YoungDiagram) (hη : IsInterlacingSecondType ν η)
    (hsupp : ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥) :
    ∃ ϑ : PyramidPartition, ∀ k : ℤ, diagRPCSlice ϑ ν k = η k :=
  exists_pyramidPartition_diagRPCSliceL_eq ν 0 η hη hsupp

theorem antiDiagRPCL_eq_iff_slice_eq (π₁ π₂ : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    antiDiagRPCL π₁ ν l = antiDiagRPCL π₂ ν l ↔
      antiDiagRPCSliceL π₁ ν l = antiDiagRPCSliceL π₂ ν l := by
  refine ⟨fun h ↦ funext fun k ↦ (isShiftedAntiDiagSlice_antiDiagRPCL π₁ ν l k).unique
    (h ▸ isShiftedAntiDiagSlice_antiDiagRPCL π₂ ν l k), fun h ↦ Finset.ext fun b ↦ ?_⟩
  obtain ⟨k, i, j, rfl⟩ := exists_antiDiagBrick b
  rw [antiDiagBrick_mem_antiDiagRPCL, antiDiagBrick_mem_antiDiagRPCL]
  refine and_congr_left fun ⟨hi, hj⟩ ↦ ?_
  have h1 := mem_antiDiagRPCSliceL (π := π₁) (ν := ν) (l := l) (k := k)
    (c := (i - sliceOffsetI ν l k, j - sliceOffsetJ ν l k))
  have h2 := mem_antiDiagRPCSliceL (π := π₂) (ν := ν) (l := l) (k := k)
    (c := (i - sliceOffsetI ν l k, j - sliceOffsetJ ν l k))
  dsimp only at h1 h2; rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at h1 h2
  rw [← h1, ← h2, congrFun h k]

theorem diagRPCL_eq_iff_slice_eq (π₁ π₂ : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    diagRPCL π₁ ν l = diagRPCL π₂ ν l ↔ diagRPCSliceL π₁ ν l = diagRPCSliceL π₂ ν l := by
  refine ⟨fun h ↦ funext fun k ↦ (isShiftedDiagSlice_diagRPCL π₁ ν l k).unique
    (h ▸ isShiftedDiagSlice_diagRPCL π₂ ν l k), fun h ↦ Finset.ext fun b ↦ ?_⟩
  obtain ⟨k, i, j, rfl⟩ := exists_diagBrick b
  rw [diagBrick_mem_diagRPCL, diagBrick_mem_diagRPCL]
  refine and_congr_left fun ⟨hi, hj⟩ ↦ ?_
  have h1 := mem_diagRPCSliceL (π := π₁) (ν := ν) (l := l) (k := k)
    (c := (i - sliceOffsetI ν l k, j - sliceOffsetJ ν l k))
  have h2 := mem_diagRPCSliceL (π := π₂) (ν := ν) (l := l) (k := k)
    (c := (i - sliceOffsetI ν l k, j - sliceOffsetJ ν l k))
  dsimp only at h1 h2; rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at h1 h2
  rw [← h1, ← h2, congrFun h k]

private lemma diagRPCSliceL_eq_bot_of_gt (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) (k : ℤ)
    (hk : (π.bricks.sup fun b ↦ ((brickPos b).1 - (brickPos b).2.1).natAbs) + 1 ≤ k.natAbs) :
    diagRPCSliceL π ν l k = ⊥ := by
  rw [diagRPCSliceL, π.diagYoungDiagram_eq_bot_of_gt k hk]
  exact le_bot_iff.mp (shiftSubDiagram_le_self ⊥ _ _)
private lemma antiDiagRPCSliceL_eq_bot_of_gt (π : PyramidPartition) (ν : YoungDiagram) (l : ℕ) :
    ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → antiDiagRPCSliceL π ν l k = ⊥ :=
  ⟨_, fun k hk ↦ (diagRPCSliceL_pyramidSwapW π ν l k).symm.trans
    (diagRPCSliceL_eq_bot_of_gt (pyramidSwapW π) ν l k hk)⟩

private noncomputable def rangeEquivOfFactor {α β γ : Type*} (F : α → β) (S : α → γ)
    (P : γ → Prop) (hFS : ∀ a₁ a₂, F a₁ = F a₂ ↔ S a₁ = S a₂)
    (hP : ∀ a, P (S a)) (hsurj : ∀ c, P c → ∃ a, S a = c) :
    Set.range F ≃ {c : γ // P c} where
  toFun b := ⟨S b.2.choose, hP b.2.choose⟩
  invFun c := ⟨F (hsurj c.1 c.2).choose, ⟨(hsurj c.1 c.2).choose, rfl⟩⟩
  left_inv b := by
    apply Subtype.ext; dsimp only
    have hspec := (hsurj (S b.2.choose) (hP b.2.choose)).choose_spec
    exact ((hFS _ b.2.choose).mpr hspec).trans b.2.choose_spec
  right_inv c := by
    apply Subtype.ext; dsimp only
    set a₀ := (hsurj c.1 c.2).choose
    have hp : F (⟨a₀, rfl⟩ : ∃ a, F a = F a₀).choose = F a₀ :=
      (⟨a₀, rfl⟩ : ∃ a, F a = F a₀).choose_spec
    exact ((hFS _ a₀).mp hp).trans (hsurj c.1 c.2).choose_spec

/-- **Bundled slice-chain bijection for $\mathfrak{RP}_+(\nu, l)$** (Lemmas 3.12 & 3.17, §3.3):
canonical equivalence between $\mathfrak{RP}_+(\nu, l)$ and eventually-empty partition chains
satisfying `IsInterlacingSecondType ν`. -/
noncomputable def rpcClassPlusLEquiv (ν : YoungDiagram) (l : ℕ) :
    rpcClassPlusL ν l ≃ {η : ℤ → YoungDiagram //
      IsInterlacingSecondType ν η ∧ ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥} :=
  rangeEquivOfFactor (fun π ↦ antiDiagRPCL π ν l) (fun π ↦ antiDiagRPCSliceL π ν l) _
    (fun π₁ π₂ ↦ antiDiagRPCL_eq_iff_slice_eq π₁ π₂ ν l)
    (fun π ↦ ⟨isInterlacingSecondType_antiDiagRPCSliceL π ν l,
      antiDiagRPCSliceL_eq_bot_of_gt π ν l⟩)
    (fun η ⟨h1, h2⟩ ↦ by
      obtain ⟨π, hπ⟩ := exists_pyramidPartition_antiDiagRPCSliceL_eq ν l η h1 h2
      exact ⟨π, funext hπ⟩)

/-- **Bundled slice-chain bijection for $\mathfrak{RP}_-(\nu, l)$** (Lemmas 3.12 & 3.17, §3.3):
canonical equivalence between $\mathfrak{RP}_-(\nu, l)$ and eventually-empty partition chains
satisfying `IsInterlacingSecondType ν`. -/
noncomputable def rpcClassMinusLEquiv (ν : YoungDiagram) (l : ℕ) :
    rpcClassMinusL ν l ≃ {η : ℤ → YoungDiagram //
      IsInterlacingSecondType ν η ∧ ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥} :=
  rangeEquivOfFactor (fun π ↦ diagRPCL π ν l) (fun π ↦ diagRPCSliceL π ν l) _
    (fun π₁ π₂ ↦ diagRPCL_eq_iff_slice_eq π₁ π₂ ν l)
    (fun π ↦ ⟨isInterlacingSecondType_diagRPCSliceL π ν l,
      ⟨_, diagRPCSliceL_eq_bot_of_gt π ν l⟩⟩)
    (fun η ⟨h1, h2⟩ ↦ by
      obtain ⟨ϑ, hϑ⟩ := exists_pyramidPartition_diagRPCSliceL_eq ν l η h1 h2
      exact ⟨ϑ, funext hϑ⟩)

@[simp] theorem rpcClassPlusLEquiv_apply_antiDiagRPCL (π : PyramidPartition) (ν : YoungDiagram)
    (l : ℕ) :
    (rpcClassPlusLEquiv ν l ⟨antiDiagRPCL π ν l, ⟨π, rfl⟩⟩).1 = antiDiagRPCSliceL π ν l := by
  simp only [rpcClassPlusLEquiv, rangeEquivOfFactor]
  exact (antiDiagRPCL_eq_iff_slice_eq _ π ν l).mp
    (⟨π, rfl⟩ : ∃ π', antiDiagRPCL π' ν l = antiDiagRPCL π ν l).choose_spec
@[simp] theorem rpcClassMinusLEquiv_apply_diagRPCL (π : PyramidPartition) (ν : YoungDiagram)
    (l : ℕ) :
    (rpcClassMinusLEquiv ν l ⟨diagRPCL π ν l, ⟨π, rfl⟩⟩).1 = diagRPCSliceL π ν l := by
  simp only [rpcClassMinusLEquiv, rangeEquivOfFactor]
  exact (diagRPCL_eq_iff_slice_eq _ π ν l).mp
    (⟨π, rfl⟩ : ∃ π', diagRPCL π' ν l = diagRPCL π ν l).choose_spec

/-- Specialization of `rpcClassPlusLEquiv` at $l = 0$ ($\mathfrak{RP}_+(\nu)$). -/
noncomputable abbrev rpcClassPlusEquiv (ν : YoungDiagram) :
    rpcClassPlus ν ≃ {η : ℤ → YoungDiagram //
      IsInterlacingSecondType ν η ∧ ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥} :=
  rpcClassPlusLEquiv ν 0
/-- Specialization of `rpcClassMinusLEquiv` at $l = 0$ ($\mathfrak{RP}_-(\nu)$). -/
noncomputable abbrev rpcClassMinusEquiv (ν : YoungDiagram) :
    rpcClassMinus ν ≃ {η : ℤ → YoungDiagram //
      IsInterlacingSecondType ν η ∧ ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥} :=
  rpcClassMinusLEquiv ν 0

end Papers.arxiv_2512_24196
