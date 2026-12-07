module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kulbatov, Jan Lang, Cornelia
   Schneider, Jan Vybíral, "Bases of Lebesgue spaces formed by neural networks",
   arXiv:2511.23179v1, https://arxiv.org/abs/2511.23179v1, DOI:
   https://doi.org/10.1007/s00041-026-10308-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.PNat.Interval
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import TauCeti.Analysis.Normed.Module.Bases.Map

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Module.Bases.Basic

/-!
# Schauder Sequences, Pringsheim Convergence, and Hilbert-Space Riesz Transfer

Formalization of the sequential and multivariate Schauder basis definitions from
Kulbatov–Lang–Schneider–Vybíral (`arXiv:2511.23179`), together with:

1. **Classical Schauder sequences and Banach's isomorphism theorem**:
   `IsSchauderSeq`, `IsSchauderSeqPNat`, their continuous linear equivalence invariance, and the
   equivalence `isSchauderSeq_iff_exists_schauderBasis` between the paper's unique-expansion
   definition and Mathlib's `SchauderBasis` (via completeness of the series-coefficient Banach
   space `ConvSeq` and `ContinuousLinearEquiv.ofBijective`).
2. **Pringsheim multivariate Schauder bases and directed exhaustions**:
   `IsPringsheimSchauderSeq`, `tendsto_pi_pnat_atTop_iff_min_ge`, and the general exhaustion
   predicate `IsExhaustionSchauderSeq` with CLE transfer.
3. **Hilbert-space Riesz basis transfer and Neumann series invertibility**:
   `isRieszBasis_of_hilbertBasis_cle`, `neumannSubCLE` for `a • Id - M` with `‖M‖ < a`,
   sharp inverse norm bounds, and `isRieszBasis_of_hilbertBasis_neumannSub`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2511_23179

/-! ### Classical Schauder sequences and 1-based indexing -/

section SchauderSeq

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

variable (𝕜) in
/-- A sequence `φ : ℕ → X` is a Schauder sequence of `X` over `𝕜` if every `x : X` admits a
unique scalar sequence `α : ℕ → 𝕜` whose partial sums `∑ j < N, α j • φ j` converge to `x`. -/
def IsSchauderSeq (φ : ℕ → X) : Prop :=
  ∀ x : X, ∃! α : ℕ → 𝕜,
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, α j • φ j) atTop (𝓝 x)

variable (𝕜) in
/-- Definitional equation for `IsSchauderSeq`. -/
theorem isSchauderSeq_def (φ : ℕ → X) :
    IsSchauderSeq 𝕜 φ =
      (∀ x : X, ∃! α : ℕ → 𝕜,
        Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, α j • φ j) atTop (𝓝 x)) := by
  rfl

/-- Characterization of `IsSchauderSeq`. -/
@[simp]
theorem isSchauderSeq_iff {φ : ℕ → X} :
    IsSchauderSeq 𝕜 φ ↔
      ∀ x : X, ∃! α : ℕ → 𝕜,
        Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, α j • φ j) atTop (𝓝 x) := by
  rfl

/-- Every term of a Schauder sequence is nonzero. -/
theorem IsSchauderSeq.ne_zero {φ : ℕ → X} (hφ : IsSchauderSeq 𝕜 φ) (j : ℕ) : φ j ≠ 0 := by
  classical
  intro hj0
  obtain ⟨α, -, huniq⟩ := hφ 0
  have h0 : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (0 : ℕ → 𝕜) i • φ i) atTop (𝓝 0) := by
    simp
  have h1 : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N,
      (Pi.single j (1 : 𝕜) : ℕ → 𝕜) i • φ i) atTop (𝓝 0) := by
    have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N,
        (Pi.single j (1 : 𝕜) : ℕ → 𝕜) i • φ i = 0 := fun N ↦
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : i = j
        · subst hi; simp [hj0]
        · simp [hi]
    simp_rw [hsum]
    exact tendsto_const_nhds
  have heq := congrArg (fun f : ℕ → 𝕜 ↦ f j)
    ((huniq 0 h0).trans (huniq (Pi.single j (1 : 𝕜)) h1).symm)
  simp at heq

/-- Transporting a Schauder sequence along a continuous linear equivalence `T : X ≃L[𝕜] Y`
yields a Schauder sequence in `Y`. -/
theorem IsSchauderSeq.map_cle (T : X ≃L[𝕜] Y) {φ : ℕ → X} (hφ : IsSchauderSeq 𝕜 φ) :
    IsSchauderSeq 𝕜 (T ∘ φ) := by
  intro y
  obtain ⟨α, hα, huniq⟩ := hφ (T.symm y)
  refine ⟨α, ?_, fun β hβ ↦ huniq β ?_⟩
  · have hT : Tendsto (fun N : ℕ ↦ T (∑ j ∈ Finset.range N, α j • φ j))
        atTop (𝓝 (T (T.symm y))) := (T.continuous.tendsto _).comp hα
    rw [T.apply_symm_apply] at hT
    refine hT.congr fun N ↦ ?_
    simp [map_sum, map_smul, Function.comp_apply]
  · have hTs : Tendsto (fun N : ℕ ↦ T.symm (∑ j ∈ Finset.range N, β j • T (φ j)))
        atTop (𝓝 (T.symm y)) := (T.symm.continuous.tendsto _).comp hβ
    refine hTs.congr fun N ↦ ?_
    simp [map_sum, map_smul, ContinuousLinearEquiv.symm_apply_apply]

/-- Equivalence of `IsSchauderSeq` under composition with a continuous linear equivalence. -/
theorem isSchauderSeq_comp_cle_iff (T : X ≃L[𝕜] Y) (φ : ℕ → X) :
    IsSchauderSeq 𝕜 (T ∘ φ) ↔ IsSchauderSeq 𝕜 φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_cle T⟩
  have hcomp : φ = T.symm ∘ (T ∘ φ) := by ext j; simp
  rw [hcomp]
  exact h.map_cle T.symm

variable (𝕜) in
/-- A 1-based sequence `φ : ℕ+ → X` is a Schauder sequence if every `x : X` admits a unique
scalar sequence `α : ℕ+ → 𝕜` whose finite partial sums `∑ j ∈ Icc 1 N, α j • φ j` converge to
`x`. -/
def IsSchauderSeqPNat (φ : ℕ+ → X) : Prop :=
  ∀ x : X, ∃! α : ℕ+ → 𝕜,
    Tendsto (fun N : ℕ+ ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N, α j • φ j) atTop (𝓝 x)

variable (𝕜) in
/-- Definitional equation for `IsSchauderSeqPNat`. -/
theorem isSchauderSeqPNat_def (φ : ℕ+ → X) :
    IsSchauderSeqPNat 𝕜 φ =
      (∀ x : X, ∃! α : ℕ+ → 𝕜,
        Tendsto (fun N : ℕ+ ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N, α j • φ j) atTop (𝓝 x)) := by
  rfl

private lemma tendsto_pnat_atTop_iff_nat {Z : Type*} [TopologicalSpace Z] {f : ℕ+ → Z} {z : Z} :
    Tendsto f atTop (𝓝 z) ↔ Tendsto (fun n : ℕ ↦ f n.succPNat) atTop (𝓝 z) := by
  constructor
  · intro hf
    refine hf.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨(M : ℕ), fun n hn ↦ ?_⟩)
    change (M : ℕ) ≤ n + 1
    omega
  · intro hf
    have hcomp : f = (fun n : ℕ ↦ f n.succPNat) ∘ PNat.natPred := by
      ext N; simp [PNat.succPNat_natPred]
    rw [hcomp]
    refine hf.comp (tendsto_atTop_atTop.mpr fun n ↦ ⟨n.succPNat, fun N hN ↦ ?_⟩)
    have hle : n + 1 ≤ (N : ℕ) := hN
    change n ≤ (N : ℕ) - 1
    omega

private lemma sum_Icc_pnat_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (g : ℕ+ → M) (n : ℕ) :
    ∑ j ∈ Finset.Icc (1 : ℕ+) n.succPNat, g j = ∑ k ∈ Finset.range (n + 1), g k.succPNat := by
  have hmap : Finset.Icc (1 : ℕ+) n.succPNat =
      (Finset.range (n + 1)).map ⟨Nat.succPNat, Nat.succPNat_injective⟩ := by
    ext k
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro hk
      have hk_le : (k : ℕ) ≤ n + 1 := (Finset.mem_Icc.mp hk).2
      refine ⟨k.natPred, ?_, PNat.succPNat_natPred k⟩
      change (k : ℕ) - 1 < n + 1
      omega
    · rintro ⟨m, hm, rfl⟩
      exact Finset.mem_Icc.mpr
        ⟨one_le, Nat.succPNat_le_succPNat.mpr (Nat.lt_succ_iff.mp hm)⟩
  rw [hmap, Finset.sum_map]
  rfl

/-- A 1-based sequence `φ : ℕ+ → X` is a Schauder sequence iff `φ ∘ Nat.succPNat` is a 0-based
`IsSchauderSeq`. -/
theorem isSchauderSeqPNat_iff {φ : ℕ+ → X} :
    IsSchauderSeqPNat 𝕜 φ ↔ IsSchauderSeq 𝕜 (φ ∘ Nat.succPNat) := by
  simp only [isSchauderSeqPNat_def, isSchauderSeq_iff]
  constructor
  · intro h x
    obtain ⟨α, hα, huniq⟩ := h x
    refine ⟨α ∘ Nat.succPNat, ?_, fun β hβ ↦ ?_⟩
    · have h1 := (tendsto_pnat_atTop_iff_nat.mp hα).congr (fun n ↦
        sum_Icc_pnat_eq_sum_range_succ (fun j ↦ α j • φ j) n)
      exact (tendsto_add_atTop_iff_nat 1).mp h1
    · have hβ' : Tendsto (fun N : ℕ+ ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N, β j.natPred • φ j)
          atTop (𝓝 x) := by
        rw [tendsto_pnat_atTop_iff_nat]
        refine ((tendsto_add_atTop_iff_nat 1).mpr hβ).congr fun n ↦ ?_
        rw [sum_Icc_pnat_eq_sum_range_succ]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Nat.natPred_succPNat, Function.comp_apply]
      have heq := huniq (fun j ↦ β j.natPred) hβ'
      ext n
      simpa [Nat.natPred_succPNat] using congrArg (fun f : ℕ+ → 𝕜 ↦ f n.succPNat) heq
  · intro h x
    obtain ⟨β, hβ, huniq⟩ := h x
    refine ⟨fun j ↦ β j.natPred, ?_, fun α hα ↦ ?_⟩
    · dsimp only
      rw [tendsto_pnat_atTop_iff_nat]
      refine ((tendsto_add_atTop_iff_nat 1).mpr hβ).congr fun n ↦ ?_
      rw [sum_Icc_pnat_eq_sum_range_succ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Nat.natPred_succPNat, Function.comp_apply]
    · have hα' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (α ∘ Nat.succPNat) k •
          (φ ∘ Nat.succPNat) k) atTop (𝓝 x) := by
        refine (tendsto_add_atTop_iff_nat 1).mp ?_
        exact (tendsto_pnat_atTop_iff_nat.mp hα).congr (fun n ↦
          sum_Icc_pnat_eq_sum_range_succ (fun j ↦ α j • φ j) n)
      have heq := huniq (α ∘ Nat.succPNat) hα'
      ext j
      simpa [PNat.succPNat_natPred] using congrArg (fun f : ℕ → 𝕜 ↦ f j.natPred) heq

/-- Every term of a 1-based Schauder sequence is nonzero. -/
theorem IsSchauderSeqPNat.ne_zero {φ : ℕ+ → X} (hφ : IsSchauderSeqPNat 𝕜 φ) (j : ℕ+) :
    φ j ≠ 0 := by
  have h := (isSchauderSeqPNat_iff.mp hφ).ne_zero j.natPred
  simpa [PNat.succPNat_natPred] using h

/-- Transporting a 1-based Schauder sequence along a continuous linear equivalence yields a
1-based Schauder sequence. -/
theorem IsSchauderSeqPNat.map_cle (T : X ≃L[𝕜] Y) {φ : ℕ+ → X} (hφ : IsSchauderSeqPNat 𝕜 φ) :
    IsSchauderSeqPNat 𝕜 (T ∘ φ) := by
  rw [isSchauderSeqPNat_iff] at hφ ⊢
  exact hφ.map_cle T

end SchauderSeq

/-! ### Banach isomorphism bridging `IsSchauderSeq` and `SchauderBasis` -/

section BanachSchauderBridge

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Every Mathlib `SchauderBasis` gives a Schauder sequence in the paper's sense. -/
theorem SchauderBasis.isSchauderSeq (b : SchauderBasis 𝕜 X) : IsSchauderSeq 𝕜 b := by
  intro x
  refine ⟨fun j ↦ b.coord j x, ?_, fun β hβ ↦ ?_⟩
  · simpa [SchauderBasis.proj_apply] using b.tendsto_proj x
  · have hsum : HasSum (fun j ↦ β j • b j) x (SummationFilter.conditional ℕ) := by
      rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
      exact hβ
    ext j
    exact (b.coord_eq_of_hasSum hsum j).symm

/-- Transport a `SchauderBasis` through a continuous linear equivalence `T : X ≃L[𝕜] Y`. -/
def schauderBasisMapCLE (b : SchauderBasis 𝕜 X) (T : X ≃L[𝕜] Y) : SchauderBasis 𝕜 Y :=
  GeneralSchauderBasis.map b T

/-- Definitional equation for `schauderBasisMapCLE`. -/
theorem schauderBasisMapCLE_def (b : SchauderBasis 𝕜 X) (T : X ≃L[𝕜] Y) :
    schauderBasisMapCLE b T = GeneralSchauderBasis.map b T := by
  rfl

/-- Basis vectors of `schauderBasisMapCLE b T` are `T (b i)`. -/
@[simp]
theorem schauderBasisMapCLE_apply (b : SchauderBasis 𝕜 X) (T : X ≃L[𝕜] Y) (i : ℕ) :
    schauderBasisMapCLE b T i = T (b i) := by
  simp [schauderBasisMapCLE]

/-- Underlying function coercion of `schauderBasisMapCLE b T`. -/
theorem coe_schauderBasisMapCLE (b : SchauderBasis 𝕜 X) (T : X ≃L[𝕜] Y) :
    ⇑(schauderBasisMapCLE b T) = T ∘ ⇑b := by
  ext i
  simp [schauderBasisMapCLE]

/-- Coordinate functionals of `schauderBasisMapCLE b T` compose `b.coord i` with `T.symm`. -/
@[simp]
theorem schauderBasisMapCLE_coord_apply (b : SchauderBasis 𝕜 X) (T : X ≃L[𝕜] Y) (i : ℕ)
    (y : Y) : (schauderBasisMapCLE b T).coord i y = b.coord i (T.symm y) := by
  simp [schauderBasisMapCLE]

/-- Initial projections of `schauderBasisMapCLE b T` conjugate `b.proj n` by `T`. -/
theorem schauderBasisMapCLE_proj_apply (b : SchauderBasis 𝕜 X) (T : X ≃L[𝕜] Y) (n : ℕ)
    (y : Y) : (schauderBasisMapCLE b T).proj n y = T (b.proj n (T.symm y)) := by
  rw [SchauderBasis.proj, SchauderBasis.proj, schauderBasisMapCLE_def]
  exact GeneralSchauderBasis.map_proj_apply b T (Finset.range n) y

section ConvSeqSpace

private def partialSum (φ : ℕ → X) (α : ℕ → 𝕜) (N : ℕ) : X :=
  ∑ j ∈ Finset.range N, α j • φ j

private lemma partialSum_zero (φ : ℕ → X) (N : ℕ) : partialSum φ (0 : ℕ → 𝕜) N = 0 := by
  simp [partialSum]

private lemma partialSum_add (φ : ℕ → X) (α β : ℕ → 𝕜) (N : ℕ) :
    partialSum φ (α + β) N = partialSum φ α N + partialSum φ β N := by
  simp [partialSum, add_smul, Finset.sum_add_distrib]

private lemma partialSum_neg (φ : ℕ → X) (α : ℕ → 𝕜) (N : ℕ) :
    partialSum φ (-α) N = -partialSum φ α N := by
  simp [partialSum, Finset.sum_neg_distrib]

private lemma partialSum_sub (φ : ℕ → X) (α β : ℕ → 𝕜) (N : ℕ) :
    partialSum φ (α - β) N = partialSum φ α N - partialSum φ β N := by
  simp [partialSum, sub_smul, Finset.sum_sub_distrib]

private lemma partialSum_smul (φ : ℕ → X) (c : 𝕜) (α : ℕ → 𝕜) (N : ℕ) :
    partialSum φ (c • α) N = c • partialSum φ α N := by
  simp [partialSum, smul_smul, Finset.smul_sum]

variable (𝕜) in
private structure ConvSeq (φ : ℕ → X) (hφ_ne : ∀ j : ℕ, φ j ≠ 0) where
  toFun : ℕ → 𝕜
  hasLimit : ∃ x : X, Tendsto (partialSum φ toFun) atTop (𝓝 x)

@[ext]
private lemma ConvSeq.ext {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    {α β : ConvSeq 𝕜 φ hφ_ne} (h : α.toFun = β.toFun) : α = β := by
  cases α
  cases β
  simp only at h
  subst h
  rfl

private instance instZeroConvSeq {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} :
    Zero (ConvSeq 𝕜 φ hφ_ne) where
  zero := ⟨0, ⟨0, (tendsto_const_nhds (x := (0 : X))).congr fun N ↦ (partialSum_zero φ N).symm⟩⟩

private instance instAddConvSeq {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} :
    Add (ConvSeq 𝕜 φ hφ_ne) where
  add α β := ⟨α.toFun + β.toFun, by
    obtain ⟨x, hx⟩ := α.hasLimit
    obtain ⟨y, hy⟩ := β.hasLimit
    refine ⟨x + y, (hx.add hy).congr fun N ↦ (partialSum_add φ α.toFun β.toFun N).symm⟩⟩

private instance instNegConvSeq {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} :
    Neg (ConvSeq 𝕜 φ hφ_ne) where
  neg α := ⟨-α.toFun, by
    obtain ⟨x, hx⟩ := α.hasLimit
    refine ⟨-x, hx.neg.congr fun N ↦ (partialSum_neg φ α.toFun N).symm⟩⟩

private instance instSubConvSeq {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} :
    Sub (ConvSeq 𝕜 φ hφ_ne) where
  sub α β := ⟨α.toFun - β.toFun, by
    obtain ⟨x, hx⟩ := α.hasLimit
    obtain ⟨y, hy⟩ := β.hasLimit
    refine ⟨x - y, (hx.sub hy).congr fun N ↦ (partialSum_sub φ α.toFun β.toFun N).symm⟩⟩

private instance instSMulConvSeq {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} :
    SMul 𝕜 (ConvSeq 𝕜 φ hφ_ne) where
  smul c α := ⟨c • α.toFun, by
    obtain ⟨x, hx⟩ := α.hasLimit
    refine ⟨c • x, (tendsto_const_nhds.smul hx).congr fun N ↦
      (partialSum_smul φ c α.toFun N).symm⟩⟩

@[simp]
private lemma ConvSeq.toFun_zero {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} :
    (0 : ConvSeq 𝕜 φ hφ_ne).toFun = 0 :=
  rfl

@[simp]
private lemma ConvSeq.toFun_add {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    (α β : ConvSeq 𝕜 φ hφ_ne) : (α + β).toFun = α.toFun + β.toFun :=
  rfl

@[simp]
private lemma ConvSeq.toFun_neg {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    (α : ConvSeq 𝕜 φ hφ_ne) : (-α).toFun = -α.toFun :=
  rfl

@[simp]
private lemma ConvSeq.toFun_sub {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    (α β : ConvSeq 𝕜 φ hφ_ne) : (α - β).toFun = α.toFun - β.toFun :=
  rfl

@[simp]
private lemma ConvSeq.toFun_smul {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    (c : 𝕜) (α : ConvSeq 𝕜 φ hφ_ne) : (c • α).toFun = c • α.toFun :=
  rfl

private instance instAddCommGroupConvSeq {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} :
    AddCommGroup (ConvSeq 𝕜 φ hφ_ne) where
  add_assoc _ _ _ := ConvSeq.ext (add_assoc _ _ _)
  zero_add _ := ConvSeq.ext (zero_add _)
  add_zero _ := ConvSeq.ext (add_zero _)
  neg_add_cancel _ := ConvSeq.ext (neg_add_cancel _)
  add_comm _ _ := ConvSeq.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ConvSeq.ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance instModuleConvSeq {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} :
    Module 𝕜 (ConvSeq 𝕜 φ hφ_ne) where
  one_smul _ := ConvSeq.ext (one_smul _ _)
  mul_smul _ _ _ := ConvSeq.ext (mul_smul _ _ _)
  smul_zero _ := ConvSeq.ext (smul_zero _)
  smul_add _ _ _ := ConvSeq.ext (smul_add _ _ _)
  add_smul _ _ _ := ConvSeq.ext (add_smul _ _ _)
  zero_smul _ := ConvSeq.ext (zero_smul _ _)

private lemma ConvSeq.bddAbove_norm_partialSum {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    (α : ConvSeq 𝕜 φ hφ_ne) :
    BddAbove (Set.range fun N : ℕ ↦ ‖partialSum φ α.toFun N‖) := by
  obtain ⟨_, hx⟩ := α.hasLimit
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hx)
  exact ⟨M, by rintro _ ⟨N, rfl⟩; exact hM _ ⟨N, rfl⟩⟩

private def convSeqNorm {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    (α : ConvSeq 𝕜 φ hφ_ne) : ℝ :=
  ⨆ N : ℕ, ‖partialSum φ α.toFun N‖

private lemma norm_partialSum_le_convSeqNorm {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    (α : ConvSeq 𝕜 φ hφ_ne) (N : ℕ) :
    ‖partialSum φ α.toFun N‖ ≤ convSeqNorm α :=
  le_ciSup (ConvSeq.bddAbove_norm_partialSum α) N

private def convSeqAddGroupNorm {φ : ℕ → X} (hφ_ne : ∀ j, φ j ≠ 0) :
    AddGroupNorm (ConvSeq 𝕜 φ hφ_ne) where
  toFun := convSeqNorm
  map_zero' := by simp [convSeqNorm, partialSum_zero]
  neg' α := by simp [convSeqNorm, partialSum_neg]
  add_le' α β := ciSup_le fun N ↦ by
    rw [ConvSeq.toFun_add, partialSum_add]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_partialSum_le_convSeqNorm α N) (norm_partialSum_le_convSeqNorm β N))
  eq_zero_of_map_eq_zero' α h0 := by
    have hN : ∀ N : ℕ, partialSum φ α.toFun N = 0 := fun N ↦
      norm_le_zero_iff.mp (h0 ▸ norm_partialSum_le_convSeqNorm α N)
    ext j
    have hj : α.toFun j • φ j = 0 := by
      have hdiff : partialSum φ α.toFun (j + 1) - partialSum φ α.toFun j = α.toFun j • φ j := by
        simp [partialSum, Finset.sum_range_succ]
      rw [← hdiff, hN (j + 1), hN j, sub_zero]
    exact (smul_eq_zero.mp hj).resolve_right (hφ_ne j)

private instance instNormedAddCommGroupConvSeq {φ : ℕ → X}
    {hφ_ne : ∀ j, φ j ≠ 0} : NormedAddCommGroup (ConvSeq 𝕜 φ hφ_ne) :=
  AddGroupNorm.toNormedAddCommGroup (convSeqAddGroupNorm hφ_ne)

private lemma convSeq_norm_eq {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} (α : ConvSeq 𝕜 φ hφ_ne) :
    ‖α‖ = ⨆ N : ℕ, ‖partialSum φ α.toFun N‖ :=
  rfl

private lemma norm_partialSum_le_norm {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    (α : ConvSeq 𝕜 φ hφ_ne) (N : ℕ) : ‖partialSum φ α.toFun N‖ ≤ ‖α‖ :=
  norm_partialSum_le_convSeqNorm α N

private instance instNormedSpaceConvSeq {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} :
    NormedSpace 𝕜 (ConvSeq 𝕜 φ hφ_ne) where
  norm_smul_le c α := by
    rw [convSeq_norm_eq]
    refine ciSup_le fun N ↦ ?_
    rw [ConvSeq.toFun_smul, partialSum_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_partialSum_le_norm α N) (norm_nonneg c)

private lemma convSeq_norm_coord_le {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    (α : ConvSeq 𝕜 φ hφ_ne) (j : ℕ) : ‖α.toFun j‖ ≤ (2 / ‖φ j‖) * ‖α‖ := by
  have hdiff : α.toFun j • φ j = partialSum φ α.toFun (j + 1) - partialSum φ α.toFun j := by
    simp [partialSum, Finset.sum_range_succ]
  have h1 : ‖α.toFun j‖ * ‖φ j‖ ≤ 2 * ‖α‖ := by
    calc ‖α.toFun j‖ * ‖φ j‖ = ‖α.toFun j • φ j‖ := (norm_smul _ _).symm
      _ = ‖partialSum φ α.toFun (j + 1) - partialSum φ α.toFun j‖ := by rw [hdiff]
      _ ≤ ‖partialSum φ α.toFun (j + 1)‖ + ‖partialSum φ α.toFun j‖ := norm_sub_le _ _
      _ ≤ ‖α‖ + ‖α‖ :=
          add_le_add (norm_partialSum_le_norm α (j + 1)) (norm_partialSum_le_norm α j)
      _ = 2 * ‖α‖ := (two_mul _).symm
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr (hφ_ne j))]
  exact h1

private def convSeqCoordEval {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} (j : ℕ) :
    StrongDual 𝕜 (ConvSeq 𝕜 φ hφ_ne) :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ α.toFun j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (2 / ‖φ j‖) (fun α ↦ convSeq_norm_coord_le α j)

private instance instCompleteSpaceConvSeq [CompleteSpace 𝕜] [CompleteSpace X]
    {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0} : CompleteSpace (ConvSeq 𝕜 φ hφ_ne) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord : ∀ j : ℕ, ∃ a : 𝕜, Tendsto (fun n : ℕ ↦ (u n).toFun j) atTop (𝓝 a) := by
    intro j
    let ev : StrongDual 𝕜 (ConvSeq 𝕜 φ hφ_ne) := convSeqCoordEval j
    exact cauchySeq_tendsto_of_complete (ev.uniformContinuous.comp_cauchySeq hu)
  let α : ℕ → 𝕜 := fun j ↦ Classical.choose (hcoord j)
  have hα_lim : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ (u n).toFun j) atTop (𝓝 (α j)) :=
    fun j ↦ Classical.choose_spec (hcoord j)
  have hpart_lim : ∀ N : ℕ, Tendsto (fun n : ℕ ↦ partialSum φ (u n).toFun N) atTop
      (𝓝 (partialSum φ α N)) := by
    intro N
    induction N with
    | zero => simp [partialSum]
    | succ N ih =>
      simp only [partialSum, Finset.sum_range_succ]
      exact ih.add ((hα_lim N).smul_const (φ N))
  have hunif : ∀ ε > 0, ∃ K : ℕ, ∀ n ≥ K, ∀ N : ℕ,
      ‖partialSum φ (u n).toFun N - partialSum φ α N‖ ≤ ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨K, fun n hn N ↦ ?_⟩
    have hnorm_lim :
        Tendsto (fun m : ℕ ↦ ‖partialSum φ (u n).toFun N - partialSum φ (u m).toFun N‖)
          atTop (𝓝 ‖partialSum φ (u n).toFun N - partialSum φ α N‖) :=
      (tendsto_const_nhds.sub (hpart_lim N)).norm
    refine le_of_tendsto hnorm_lim (eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩)
    rw [← partialSum_sub]
    have hdist : ‖u n - u m‖ < ε := by simpa [dist_eq_norm] using hK n hn m hm
    exact (norm_partialSum_le_norm (u n - u m) N).trans hdist.le
  have hα_cauchy : CauchySeq (partialSum φ α) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hunif (ε / 4) (by positivity)
    obtain ⟨xK, hxK⟩ := (u K).hasLimit
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hxK.cauchySeq (ε / 4) (by positivity)
    refine ⟨N₀, fun P hP Q hQ ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖partialSum φ α P - partialSum φ α Q‖
        = ‖(partialSum φ α P - partialSum φ (u K).toFun P) +
            (partialSum φ (u K).toFun P - partialSum φ (u K).toFun Q) +
            (partialSum φ (u K).toFun Q - partialSum φ α Q)‖ := by congr 1; abel
      _ ≤ ‖partialSum φ α P - partialSum φ (u K).toFun P‖ +
            ‖partialSum φ (u K).toFun P - partialSum φ (u K).toFun Q‖ +
            ‖partialSum φ (u K).toFun Q - partialSum φ α Q‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ε / 4 + ε / 4 + ε / 4 := by
          gcongr
          · rw [norm_sub_rev]; exact hK K le_rfl P
          · rw [← dist_eq_norm]; exact (hN₀ P hP Q hQ).le
          · exact hK K le_rfl Q
      _ < ε := by linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hα_cauchy
  let α₀ : ConvSeq 𝕜 φ hφ_ne := ⟨α, ⟨x, hx⟩⟩
  refine ⟨α₀, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := hunif (ε / 2) (by positivity)
  refine ⟨K, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, convSeq_norm_eq]
  refine (ciSup_le fun N ↦ ?_).trans_lt (by linarith : ε / 2 < ε)
  rw [ConvSeq.toFun_sub, partialSum_sub]
  exact hK n hn N

private def convSeqSumVal {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    (α : ConvSeq 𝕜 φ hφ_ne) : X :=
  Classical.choose α.hasLimit

private lemma convSeq_tendsto_sumVal {φ : ℕ → X} {hφ_ne : ∀ j, φ j ≠ 0}
    (α : ConvSeq 𝕜 φ hφ_ne) : Tendsto (partialSum φ α.toFun) atTop (𝓝 (convSeqSumVal α)) :=
  Classical.choose_spec α.hasLimit

private def convSeqSumCLM {φ : ℕ → X} (hφ_ne : ∀ j, φ j ≠ 0) :
    ConvSeq 𝕜 φ hφ_ne →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := convSeqSumVal
      map_add' := fun α β ↦ tendsto_nhds_unique (convSeq_tendsto_sumVal (α + β)) <|
        ((convSeq_tendsto_sumVal α).add (convSeq_tendsto_sumVal β)).congr fun N ↦
          (partialSum_add φ α.toFun β.toFun N).symm
      map_smul' := fun c α ↦ tendsto_nhds_unique (convSeq_tendsto_sumVal (c • α)) <|
        (tendsto_const_nhds.smul (convSeq_tendsto_sumVal α)).congr fun N ↦
          (partialSum_smul φ c α.toFun N).symm }
    1 (fun α ↦ by
      rw [one_mul]
      exact le_of_tendsto (convSeq_tendsto_sumVal α).norm
        (Eventually.of_forall fun N ↦ norm_partialSum_le_norm α N))

end ConvSeqSpace

/-- **Banach's basis isomorphism theorem**: in a Banach space over a complete nontrivially normed
field, a sequence `φ : ℕ → X` is a Schauder sequence iff it is the underlying sequence of a
Mathlib `SchauderBasis 𝕜 X` (with bounded coordinate functionals). -/
theorem isSchauderSeq_iff_exists_schauderBasis [CompleteSpace 𝕜] [CompleteSpace X]
    {φ : ℕ → X} : IsSchauderSeq 𝕜 φ ↔ ∃ b : SchauderBasis 𝕜 X, ⇑b = φ := by
  refine ⟨fun hφ ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ SchauderBasis.isSchauderSeq b⟩
  classical
  have hφ_ne : ∀ j : ℕ, φ j ≠ 0 := hφ.ne_zero
  let S := convSeqSumCLM (𝕜 := 𝕜) hφ_ne
  have hker : LinearMap.ker S.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro α hα
    have h0 : convSeqSumVal α = 0 := hα
    have hlim : Tendsto (partialSum φ α.toFun) atTop (𝓝 0) :=
      h0 ▸ convSeq_tendsto_sumVal α
    obtain ⟨β, -, huniq⟩ := hφ 0
    have h0' : Tendsto (partialSum φ (0 : ℕ → 𝕜)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : X))).congr fun N ↦ (partialSum_zero φ N).symm
    exact ConvSeq.ext ((huniq α.toFun hlim).trans (huniq 0 h0').symm)
  have hrange : LinearMap.range S.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    obtain ⟨α, hα, -⟩ := hφ x
    refine ⟨⟨α, ⟨x, hα⟩⟩, ?_⟩
    exact tendsto_nhds_unique (convSeq_tendsto_sumVal ⟨α, ⟨x, hα⟩⟩) hα
  let E : ConvSeq 𝕜 φ hφ_ne ≃L[𝕜] X := ContinuousLinearEquiv.ofBijective S hker hrange
  let coord : ℕ → StrongDual 𝕜 X := fun i ↦
    (convSeqCoordEval i).comp (E.symm : X →L[𝕜] ConvSeq 𝕜 φ hφ_ne)
  have he_basis : ∀ j : ℕ, ∃ e : ConvSeq 𝕜 φ hφ_ne,
      e.toFun = (Pi.single j (1 : 𝕜) : ℕ → 𝕜) ∧ E e = φ j := by
    intro j
    have hlim : Tendsto (partialSum φ (Pi.single j (1 : 𝕜) : ℕ → 𝕜)) atTop (𝓝 (φ j)) := by
      refine tendsto_atTop_of_eventually_const (i₀ := j + 1) fun N hN ↦ ?_
      simp only [partialSum]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact (hj (Finset.mem_range.mpr hN)).elim
    refine ⟨⟨Pi.single j (1 : 𝕜), ⟨φ j, hlim⟩⟩, rfl, ?_⟩
    exact tendsto_nhds_unique
      (convSeq_tendsto_sumVal ⟨Pi.single j (1 : 𝕜), ⟨φ j, hlim⟩⟩) hlim
  refine ⟨{
    basis := φ
    coord := coord
    ortho := fun i j ↦ by
      obtain ⟨e, he_fun, he_eq⟩ := he_basis j
      have hsymm : E.symm (φ j) = e := by rw [← he_eq, E.symm_apply_apply]
      have hval : coord i (φ j) = e.toFun i :=
        congrArg (fun z : ConvSeq 𝕜 φ hφ_ne ↦ z.toFun i) hsymm
      rw [hval, he_fun]
      by_cases hij : i = j <;> simp [hij]
    expansion := fun x ↦ by
      rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
      have hx : E (E.symm x) = x := E.apply_symm_apply x
      have hlim := convSeq_tendsto_sumVal (E.symm x)
      change Tendsto (partialSum φ (E.symm x).toFun) atTop (𝓝 (E (E.symm x))) at hlim
      rw [hx] at hlim
      exact hlim
  }, rfl⟩

end BanachSchauderBridge

/-! ### Pringsheim multivariate Schauder sequences and directed exhaustions -/

section MultivariateSchauder

variable {ι β 𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

variable (𝕜) in
/-- A multivariate family `φ : (ι → ℕ+) → X` is a Pringsheim Schauder sequence if every `x : X`
has a unique scalar expansion `α : (ι → ℕ+) → 𝕜` whose rectangular partial sums over
`∏ i, [1, m i]` converge to `x` along `(atTop : Filter (ι → ℕ+))`. -/
def IsPringsheimSchauderSeq [DecidableEq ι] [Fintype ι] (φ : (ι → ℕ+) → X) : Prop :=
  ∀ x : X, ∃! α : (ι → ℕ+) → 𝕜,
    Tendsto
      (fun m : ι → ℕ+ ↦ ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (m i)), α k • φ k)
      atTop (𝓝 x)

variable (𝕜) in
/-- Definitional equation for `IsPringsheimSchauderSeq`. -/
theorem isPringsheimSchauderSeq_def [DecidableEq ι] [Fintype ι] (φ : (ι → ℕ+) → X) :
    IsPringsheimSchauderSeq 𝕜 φ =
      (∀ x : X, ∃! α : (ι → ℕ+) → 𝕜,
        Tendsto
          (fun m : ι → ℕ+ ↦
            ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (m i)), α k • φ k)
          atTop (𝓝 x)) := by
  rfl

/-- Characterization of `IsPringsheimSchauderSeq`. -/
@[simp]
theorem isPringsheimSchauderSeq_iff [DecidableEq ι] [Fintype ι] {φ : (ι → ℕ+) → X} :
    IsPringsheimSchauderSeq 𝕜 φ ↔
      ∀ x : X, ∃! α : (ι → ℕ+) → 𝕜,
        Tendsto
          (fun m : ι → ℕ+ ↦
            ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (m i)), α k • φ k)
          atTop (𝓝 x) := by
  rfl

/-- Pringsheim `atTop` convergence on `ι → ℕ+` is equivalent to uniform convergence as
`∀ i, M ≤ m i` (i.e. `min_i m_i → ∞`). -/
theorem tendsto_pi_pnat_atTop_iff_min_ge [Finite ι] {Z : Type*} [PseudoMetricSpace Z]
    {g : (ι → ℕ+) → Z} {x : Z} :
    Tendsto g atTop (𝓝 x) ↔
      ∀ ε > 0, ∃ M : ℕ+, ∀ m : ι → ℕ+, (∀ i : ι, M ≤ m i) → dist (g m) x < ε := by
  cases nonempty_fintype ι
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨m₀, hm₀⟩ := h ε hε
    refine ⟨Finset.univ.sup m₀, fun m hm ↦ hm₀ m fun i ↦ ?_⟩
    exact (Finset.le_sup (Finset.mem_univ i)).trans (hm i)
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    exact ⟨fun _ ↦ M, fun m hm ↦ hM m hm⟩

/-- Equivalent formulation of `tendsto_pi_pnat_atTop_iff_min_ge` using `Finset.univ.inf'`. -/
theorem tendsto_pi_pnat_atTop_iff_inf'_ge [Fintype ι] [Nonempty ι] {Z : Type*}
    [PseudoMetricSpace Z] {g : (ι → ℕ+) → Z} {x : Z} :
    Tendsto g atTop (𝓝 x) ↔
      ∀ ε > 0, ∃ M : ℕ+, ∀ m : ι → ℕ+,
        M ≤ Finset.univ.inf' Finset.univ_nonempty m → dist (g m) x < ε := by
  rw [tendsto_pi_pnat_atTop_iff_min_ge]
  simp_rw [Finset.le_inf'_iff, Finset.mem_univ, forall_const]

/-- Pringsheim `atTop` convergence on `ι → ℕ` is equivalent to uniform convergence as
`∀ i, M ≤ m i`. -/
theorem tendsto_pi_nat_atTop_iff_min_ge [Finite ι] {Z : Type*} [PseudoMetricSpace Z]
    {g : (ι → ℕ) → Z} {x : Z} :
    Tendsto g atTop (𝓝 x) ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ m : ι → ℕ, (∀ i : ι, M ≤ m i) → dist (g m) x < ε := by
  cases nonempty_fintype ι
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨m₀, hm₀⟩ := h ε hε
    refine ⟨Finset.univ.sup m₀, fun m hm ↦ hm₀ m fun i ↦ ?_⟩
    exact (Finset.le_sup (Finset.mem_univ i)).trans (hm i)
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    exact ⟨fun _ ↦ M, fun m hm ↦ hM m hm⟩

variable (𝕜) in
/-- A family `φ : β → X` is an exhaustion Schauder sequence with respect to a net of finite index
sets `box : (ι → ℕ) → Finset β` if every `x : X` admits a unique scalar family `α : β → 𝕜`
whose `box m`-partial sums converge to `x` along `(atTop : Filter (ι → ℕ))`. -/
def IsExhaustionSchauderSeq (box : (ι → ℕ) → Finset β) (φ : β → X) : Prop :=
  ∀ x : X, ∃! α : β → 𝕜,
    Tendsto (fun m : ι → ℕ ↦ ∑ k ∈ box m, α k • φ k) atTop (𝓝 x)

variable (𝕜) in
/-- Definitional equation for `IsExhaustionSchauderSeq`. -/
theorem isExhaustionSchauderSeq_def (box : (ι → ℕ) → Finset β) (φ : β → X) :
    IsExhaustionSchauderSeq 𝕜 box φ =
      (∀ x : X, ∃! α : β → 𝕜,
        Tendsto (fun m : ι → ℕ ↦ ∑ k ∈ box m, α k • φ k) atTop (𝓝 x)) := by
  rfl

/-- Characterization of `IsExhaustionSchauderSeq`. -/
@[simp]
theorem isExhaustionSchauderSeq_iff {box : (ι → ℕ) → Finset β} {φ : β → X} :
    IsExhaustionSchauderSeq 𝕜 box φ ↔
      ∀ x : X, ∃! α : β → 𝕜,
        Tendsto (fun m : ι → ℕ ↦ ∑ k ∈ box m, α k • φ k) atTop (𝓝 x) := by
  rfl

/-- Every term of an exhaustion Schauder sequence is nonzero. -/
theorem IsExhaustionSchauderSeq.ne_zero {box : (ι → ℕ) → Finset β} {φ : β → X}
    (hφ : IsExhaustionSchauderSeq 𝕜 box φ) (k : β) : φ k ≠ 0 := by
  classical
  intro hk0
  obtain ⟨α, -, huniq⟩ := hφ 0
  have h0 : Tendsto (fun m : ι → ℕ ↦ ∑ j ∈ box m, (0 : β → 𝕜) j • φ j) atTop (𝓝 0) := by
    simp
  have h1 : Tendsto (fun m : ι → ℕ ↦ ∑ j ∈ box m,
      (Pi.single k (1 : 𝕜) : β → 𝕜) j • φ j) atTop (𝓝 0) := by
    have hsum : ∀ m : ι → ℕ, ∑ j ∈ box m,
        (Pi.single k (1 : 𝕜) : β → 𝕜) j • φ j = 0 := fun m ↦
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j = k
        · subst hj; simp [hk0]
        · simp [hj]
    simp_rw [hsum]
    exact tendsto_const_nhds
  have heq := congrArg (fun f : β → 𝕜 ↦ f k)
    ((huniq 0 h0).trans (huniq (Pi.single k (1 : 𝕜)) h1).symm)
  simp at heq

/-- Every index `k : β` of an exhaustion Schauder sequence belongs to at least one `box m`. -/
theorem IsExhaustionSchauderSeq.exists_mem_box {box : (ι → ℕ) → Finset β} {φ : β → X}
    (hφ : IsExhaustionSchauderSeq 𝕜 box φ) (k : β) : ∃ m : ι → ℕ, k ∈ box m := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨α, -, huniq⟩ := hφ 0
  have h0 : Tendsto (fun m : ι → ℕ ↦ ∑ j ∈ box m, (0 : β → 𝕜) j • φ j) atTop (𝓝 0) := by
    simp
  have h1 : Tendsto (fun m : ι → ℕ ↦ ∑ j ∈ box m,
      (Pi.single k (1 : 𝕜) : β → 𝕜) j • φ j) atTop (𝓝 0) := by
    have hsum : ∀ m : ι → ℕ, ∑ j ∈ box m,
        (Pi.single k (1 : 𝕜) : β → 𝕜) j • φ j = 0 := fun m ↦
      Finset.sum_eq_zero fun j hj ↦ by
        have hjk : j ≠ k := fun hjk ↦ hnone m (hjk ▸ hj)
        simp [hjk]
    simp_rw [hsum]
    exact tendsto_const_nhds
  have heq := congrArg (fun f : β → 𝕜 ↦ f k)
    ((huniq 0 h0).trans (huniq (Pi.single k (1 : 𝕜)) h1).symm)
  simp at heq

/-- Transporting an exhaustion Schauder sequence along a continuous linear equivalence
`T : X ≃L[𝕜] Y` yields an exhaustion Schauder sequence in `Y`. -/
theorem IsExhaustionSchauderSeq.map_cle (T : X ≃L[𝕜] Y) {box : (ι → ℕ) → Finset β}
    {φ : β → X} (hφ : IsExhaustionSchauderSeq 𝕜 box φ) :
    IsExhaustionSchauderSeq 𝕜 box (T ∘ φ) := by
  intro y
  obtain ⟨α, hα, huniq⟩ := hφ (T.symm y)
  refine ⟨α, ?_, fun β' hβ' ↦ huniq β' ?_⟩
  · have hT : Tendsto (fun m : ι → ℕ ↦ T (∑ k ∈ box m, α k • φ k))
        atTop (𝓝 (T (T.symm y))) := (T.continuous.tendsto _).comp hα
    rw [T.apply_symm_apply] at hT
    refine hT.congr fun m ↦ ?_
    simp [map_sum, map_smul, Function.comp_apply]
  · have hTs : Tendsto (fun m : ι → ℕ ↦ T.symm (∑ k ∈ box m, β' k • T (φ k)))
        atTop (𝓝 (T.symm y)) := (T.symm.continuous.tendsto _).comp hβ'
    refine hTs.congr fun m ↦ ?_
    simp [map_sum, map_smul, ContinuousLinearEquiv.symm_apply_apply]

/-- Equivalence of `IsExhaustionSchauderSeq` under composition with a continuous linear
equivalence. -/
theorem isExhaustionSchauderSeq_comp_cle_iff (T : X ≃L[𝕜] Y) (box : (ι → ℕ) → Finset β)
    (φ : β → X) :
    IsExhaustionSchauderSeq 𝕜 box (T ∘ φ) ↔ IsExhaustionSchauderSeq 𝕜 box φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_cle T⟩
  have hcomp : φ = T.symm ∘ (T ∘ φ) := by ext k; simp
  rw [hcomp]
  exact h.map_cle T.symm

variable (𝕜) in
/-- Bridge between Pringsheim multivariate Schauder sequences (`ι → ℕ+`) and
`IsExhaustionSchauderSeq` indexed by `ι → ℕ`. -/
theorem isPringsheimSchauderSeq_iff_isExhaustionSchauderSeq [DecidableEq ι] [Fintype ι]
    (φ : (ι → ℕ+) → X) :
    IsPringsheimSchauderSeq 𝕜 φ ↔
      IsExhaustionSchauderSeq 𝕜
        (fun m : ι → ℕ ↦ Fintype.piFinset (fun i ↦ Finset.Icc (1 : ℕ+) (m i).succPNat)) φ := by
  have hcomp_iff : ∀ (g : (ι → ℕ+) → X) (x : X),
      Tendsto g atTop (𝓝 x) ↔
        Tendsto (fun m : ι → ℕ ↦ g (fun i ↦ (m i).succPNat)) atTop (𝓝 x) := by
    intro g x
    constructor
    · intro hg
      refine hg.comp (tendsto_atTop_atTop.mpr fun m₀ ↦ ⟨fun i ↦ (m₀ i : ℕ), fun m hm i ↦ ?_⟩)
      have hmi : (m₀ i : ℕ) ≤ m i := hm i
      change (m₀ i : ℕ) ≤ m i + 1
      omega
    · intro hg
      have hrew : g = (fun m : ι → ℕ ↦ g (fun i ↦ (m i).succPNat)) ∘
          (fun p : ι → ℕ+ ↦ fun i ↦ (p i).natPred) := by
        ext p; simp [PNat.succPNat_natPred]
      rw [hrew]
      refine hg.comp (tendsto_atTop_atTop.mpr fun m₀ ↦ ⟨fun i ↦ (m₀ i).succPNat, fun p hp i ↦ ?_⟩)
      have hpi : m₀ i + 1 ≤ (p i : ℕ) := hp i
      change m₀ i ≤ (p i : ℕ) - 1
      omega
  simp only [isPringsheimSchauderSeq_iff, isExhaustionSchauderSeq_iff, hcomp_iff]

/-- Every term of a Pringsheim Schauder sequence is nonzero. -/
theorem IsPringsheimSchauderSeq.ne_zero [DecidableEq ι] [Fintype ι] {φ : (ι → ℕ+) → X}
    (hφ : IsPringsheimSchauderSeq 𝕜 φ) (k : ι → ℕ+) : φ k ≠ 0 :=
  ((isPringsheimSchauderSeq_iff_isExhaustionSchauderSeq 𝕜 φ).mp hφ).ne_zero k

/-- Transporting a Pringsheim Schauder sequence along a continuous linear equivalence
`T : X ≃L[𝕜] Y` yields a Pringsheim Schauder sequence in `Y`. -/
theorem IsPringsheimSchauderSeq.map_cle [DecidableEq ι] [Fintype ι] (T : X ≃L[𝕜] Y)
    {φ : (ι → ℕ+) → X} (hφ : IsPringsheimSchauderSeq 𝕜 φ) :
    IsPringsheimSchauderSeq 𝕜 (T ∘ φ) := by
  rw [isPringsheimSchauderSeq_iff_isExhaustionSchauderSeq] at hφ ⊢
  exact hφ.map_cle T

/-- Equivalence of `IsPringsheimSchauderSeq` under composition with a continuous linear
equivalence. -/
theorem isPringsheimSchauderSeq_comp_cle_iff [DecidableEq ι] [Fintype ι] (T : X ≃L[𝕜] Y)
    (φ : (ι → ℕ+) → X) :
    IsPringsheimSchauderSeq 𝕜 (T ∘ φ) ↔ IsPringsheimSchauderSeq 𝕜 φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_cle T⟩
  have hcomp : φ = T.symm ∘ (T ∘ φ) := by ext k; simp
  rw [hcomp]
  exact h.map_cle T.symm

end MultivariateSchauder

/-! ### Hilbert-space Riesz basis transfer and Neumann series invertibility -/

section HilbertRieszNeumann

/-- Monotonicity of Riesz basis constants in `A` and `B`. -/
theorem isRieszBasis_mono {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : ι → H} {A A' B B' : ℝ} (hv : InnerProductSpace.IsRieszBasis ℝ v A B)
    (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    InnerProductSpace.IsRieszBasis ℝ v A' B' := by
  rw [InnerProductSpace.isRieszBasis_iff, InnerProductSpace.isRieszSequence_iff] at hv ⊢
  refine ⟨⟨hA', hAA'.trans (hv.1.2.1.trans hBB'), fun c ↦ ?_⟩, hv.2⟩
  have hc := hv.1.2.2 c
  have hs : 0 ≤ ∑ i ∈ c.support, ‖c i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right hAA' hs).trans hc.1,
    hc.2.trans (mul_le_mul_of_nonneg_right hBB' hs)⟩

/-- Transferring a `HilbertBasis` through an invertible bounded linear operator `R : H ≃L[ℝ] H`
with two-sided quadratic bounds `A ‖y‖² ≤ ‖R y‖² ≤ B ‖y‖²` yields an `(A, B)`-Riesz basis. -/
theorem isRieszBasis_of_hilbertBasis_cle {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (R : H ≃L[ℝ] H)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (h_low : ∀ y : H, A * ‖y‖ ^ 2 ≤ ‖R y‖ ^ 2)
    (h_up : ∀ y : H, ‖R y‖ ^ 2 ≤ B * ‖y‖ ^ 2) :
    InnerProductSpace.IsRieszBasis ℝ (fun i ↦ R (b i)) A B := by
  rw [InnerProductSpace.isRieszBasis_iff, InnerProductSpace.isRieszSequence_iff]
  refine ⟨⟨hA, hAB, fun c ↦ ?_⟩, ?_⟩
  · let y : H := ∑ i ∈ c.support, c i • b i
    have hRy : ∑ i ∈ c.support, c i • R (b i) = R y := by
      simp [y, map_sum, map_smul]
    have hb_seq := (InnerProductSpace.isRieszBasis_iff.mp b.isRieszBasis).1
    have hb_norm : ‖y‖ ^ 2 = ∑ i ∈ c.support, ‖c i‖ ^ 2 := by
      have hrb := (InnerProductSpace.isRieszSequence_iff.mp hb_seq).2.2 c
      simp only [one_mul] at hrb
      exact le_antisymm hrb.2 hrb.1
    rw [hRy, ← hb_norm]
    exact ⟨h_low y, h_up y⟩
  · have hd : Dense (Submodule.span ℝ (Set.range b) : Set H) :=
      (InnerProductSpace.isRieszBasis_iff.mp b.isRieszBasis).2
    have hrange : (Submodule.span ℝ (Set.range fun i ↦ R (b i)) : Set H) =
        R.toHomeomorph '' (Submodule.span ℝ (Set.range b) : Set H) := by
      have hset : Set.range (fun i ↦ R (b i)) = R.toLinearMap '' Set.range b := by
        ext z; simp [Set.mem_image]
      rw [hset, ← Submodule.map_span]
      rfl
    rw [dense_iff_closure_eq, hrange, ← R.toHomeomorph.image_closure,
      dense_iff_closure_eq.mp hd, Set.image_univ, R.toHomeomorph.surjective.range_eq]

/-- Corollary of `isRieszBasis_of_hilbertBasis_cle` using the operator norms `‖R⁻¹‖² ≤ A⁻¹` and
`‖R‖² ≤ B`. -/
theorem isRieszBasis_of_hilbertBasis_cle_opNorm {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (R : H ≃L[ℝ] H)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (h_inv : ‖(R.symm : H →L[ℝ] H)‖ ^ 2 ≤ A⁻¹)
    (h_norm : ‖(R : H →L[ℝ] H)‖ ^ 2 ≤ B) :
    InnerProductSpace.IsRieszBasis ℝ (fun i ↦ R (b i)) A B := by
  refine isRieszBasis_of_hilbertBasis_cle b R hA hAB (fun y ↦ ?_) (fun y ↦ ?_)
  · have hy : ‖y‖ ≤ ‖(R.symm : H →L[ℝ] H)‖ * ‖R y‖ := by
      simpa using (R.symm : H →L[ℝ] H).le_opNorm (R y)
    have hsq : ‖y‖ ^ 2 ≤ A⁻¹ * ‖R y‖ ^ 2 := by
      calc ‖y‖ ^ 2 ≤ (‖(R.symm : H →L[ℝ] H)‖ * ‖R y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
        _ = ‖(R.symm : H →L[ℝ] H)‖ ^ 2 * ‖R y‖ ^ 2 := mul_pow _ _ 2
        _ ≤ A⁻¹ * ‖R y‖ ^ 2 := mul_le_mul_of_nonneg_right h_inv (sq_nonneg _)
    calc A * ‖y‖ ^ 2 ≤ A * (A⁻¹ * ‖R y‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hA.le
      _ = ‖R y‖ ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  · calc ‖R y‖ ^ 2 ≤ (‖(R : H →L[ℝ] H)‖ * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((R : H →L[ℝ] H).le_opNorm y) 2
      _ = ‖(R : H →L[ℝ] H)‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2
      _ ≤ B * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right h_norm (sq_nonneg _)

private lemma norm_inv_smul_lt_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : ℝ} (ha : 0 < a) {M : X →L[ℝ] X} (hM : ‖M‖ < a) : ‖a⁻¹ • M‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_lt_iff₀ ha, mul_one]
  exact hM

/-- Invertible continuous linear equivalence `a • Id - M` constructed via Neumann series
`Units.oneSub (a⁻¹ • M)` whenever `0 < a` and `‖M‖ < a`. -/
def neumannSubCLE {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (a : ℝ) (ha : 0 < a) (M : X →L[ℝ] X) (hM : ‖M‖ < a) : X ≃L[ℝ] X :=
  let u : (X →L[ℝ] X)ˣ := Units.oneSub (a⁻¹ • M) (norm_inv_smul_lt_one ha hM)
  have hu_eq : a • (u : X →L[ℝ] X) = a • (1 : X →L[ℝ] X) - M := by
    change a • (1 - a⁻¹ • M) = a • 1 - M
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  ContinuousLinearEquiv.unitsEquiv ℝ X
    { val := a • (1 : X →L[ℝ] X) - M
      inv := a⁻¹ • ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)
      val_inv := by
        rw [← hu_eq, smul_mul_smul_comm, mul_inv_cancel₀ ha.ne', one_smul]
        exact u.val_inv
      inv_val := by
        rw [← hu_eq, smul_mul_smul_comm, inv_mul_cancel₀ ha.ne', one_smul]
        exact u.inv_val }

/-- Underlying continuous linear map of `neumannSubCLE` is `a • 1 - M`. -/
theorem coe_neumannSubCLE {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (a : ℝ) (ha : 0 < a) (M : X →L[ℝ] X) (hM : ‖M‖ < a) :
    (neumannSubCLE a ha M hM : X →L[ℝ] X) = a • (1 : X →L[ℝ] X) - M := by
  ext x
  rfl

/-- Pointwise action of `neumannSubCLE`: `neumannSubCLE a ha M hM x = a • x - M x`. -/
@[simp]
theorem neumannSubCLE_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (a : ℝ) (ha : 0 < a) (M : X →L[ℝ] X) (hM : ‖M‖ < a) (x : X) :
    neumannSubCLE a ha M hM x = a • x - M x := by
  rfl

/-- Operator norm bound `‖neumannSubCLE a ha M hM‖ ≤ a + ‖M‖`. -/
theorem norm_neumannSubCLE_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (a : ℝ) (ha : 0 < a) (M : X →L[ℝ] X) (hM : ‖M‖ < a) :
    ‖(neumannSubCLE a ha M hM : X →L[ℝ] X)‖ ≤ a + ‖M‖ := by
  rw [coe_neumannSubCLE]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  exact mul_le_of_le_one_right ha.le ContinuousLinearMap.norm_id_le

/-- Neumann-series inverse operator norm bound
`‖(neumannSubCLE a ha M hM).symm‖ ≤ (a - ‖M‖)⁻¹`. -/
theorem norm_neumannSubCLE_symm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (a : ℝ) (ha : 0 < a) (M : X →L[ℝ] X) (hM : ‖M‖ < a) :
    ‖((neumannSubCLE a ha M hM).symm : X →L[ℝ] X)‖ ≤ (a - ‖M‖)⁻¹ := by
  have hlt : ‖a⁻¹ • M‖ < 1 := norm_inv_smul_lt_one ha hM
  have hsymm : ((neumannSubCLE a ha M hM).symm : X →L[ℝ] X) =
      a⁻¹ • ((Units.oneSub (a⁻¹ • M) hlt)⁻¹ : (X →L[ℝ] X)ˣ).val := by
    ext y; rfl
  rw [hsymm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  have hinv_eq : (((Units.oneSub (a⁻¹ • M) hlt)⁻¹ : (X →L[ℝ] X)ˣ).val) =
      ∑' n : ℕ, (a⁻¹ • M) ^ n := by
    rw [← NormedRing.inverse_one_sub (a⁻¹ • M) hlt, ← geom_series_eq_inverse (a⁻¹ • M) hlt]
  have hgeom : ‖∑' n : ℕ, (a⁻¹ • M) ^ n‖ ≤ (1 - a⁻¹ * ‖M‖)⁻¹ := by
    have hle := tsum_geometric_le_of_norm_lt_one (a⁻¹ • M) hlt
    have hnorm1 : ‖(1 : X →L[ℝ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hnorm_sm : ‖a⁻¹ • M‖ = a⁻¹ * ‖M‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    rw [hnorm_sm] at hle
    linarith
  calc a⁻¹ * ‖((Units.oneSub (a⁻¹ • M) hlt)⁻¹ : (X →L[ℝ] X)ˣ).val‖
      = a⁻¹ * ‖∑' n : ℕ, (a⁻¹ • M) ^ n‖ := by rw [hinv_eq]
    _ ≤ a⁻¹ * (1 - a⁻¹ * ‖M‖)⁻¹ := mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr ha.le)
    _ = (a - ‖M‖)⁻¹ := by
        rw [← mul_inv]
        congr 1
        field_simp [ha.ne']

/-- Lower norm-squared bound `(a - ‖M‖) ^ 2 * ‖y‖ ^ 2 ≤ ‖neumannSubCLE a ha M hM y‖ ^ 2`. -/
theorem mul_norm_sq_le_neumannSubCLE {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (a : ℝ) (ha : 0 < a) (M : X →L[ℝ] X) (hM : ‖M‖ < a) (y : X) :
    (a - ‖M‖) ^ 2 * ‖y‖ ^ 2 ≤ ‖neumannSubCLE a ha M hM y‖ ^ 2 := by
  have hlow : (a - ‖M‖) * ‖y‖ ≤ ‖neumannSubCLE a ha M hM y‖ := by
    rw [neumannSubCLE_apply]
    calc (a - ‖M‖) * ‖y‖ = a * ‖y‖ - ‖M‖ * ‖y‖ := by ring
      _ ≤ ‖a • y‖ - ‖M y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
          exact sub_le_sub_left (M.le_opNorm y) _
      _ ≤ ‖a • y - M y‖ := norm_sub_norm_le _ _
  calc (a - ‖M‖) ^ 2 * ‖y‖ ^ 2 = ((a - ‖M‖) * ‖y‖) ^ 2 := by ring
    _ ≤ ‖neumannSubCLE a ha M hM y‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hM.le) (norm_nonneg y)) hlow 2

/-- Combining a `HilbertBasis` with `R = a • Id - M` (`‖M‖ < a`, `‖R‖² ≤ B`) gives a Riesz basis
with Riesz constants `((a - ‖M‖) ^ 2, B)`. -/
theorem isRieszBasis_of_hilbertBasis_neumannSub {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    (a : ℝ) (ha : 0 < a) (M : H →L[ℝ] H) (hM : ‖M‖ < a)
    {B : ℝ} (hAB : (a - ‖M‖) ^ 2 ≤ B)
    (hB : ‖(neumannSubCLE a ha M hM : H →L[ℝ] H)‖ ^ 2 ≤ B) :
    InnerProductSpace.IsRieszBasis ℝ
      (fun i ↦ neumannSubCLE a ha M hM (b i)) ((a - ‖M‖) ^ 2) B := by
  refine isRieszBasis_of_hilbertBasis_cle b (neumannSubCLE a ha M hM)
    (pow_pos (sub_pos.mpr hM) 2) hAB
    (fun y ↦ mul_norm_sq_le_neumannSubCLE a ha M hM y) (fun y ↦ ?_)
  calc ‖neumannSubCLE a ha M hM y‖ ^ 2
      ≤ (‖(neumannSubCLE a ha M hM : H →L[ℝ] H)‖ * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((neumannSubCLE a ha M hM : H →L[ℝ] H).le_opNorm y) 2
    _ = ‖(neumannSubCLE a ha M hM : H →L[ℝ] H)‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2
    _ ≤ B * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)

end HilbertRieszNeumann

end Papers.arxiv_2511_23179
