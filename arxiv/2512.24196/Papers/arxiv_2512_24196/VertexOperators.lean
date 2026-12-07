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

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.InterlacingMaya
public import PaperLib.AlgebraicGeometry.DonaldsonThomas.MacMahon
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import PaperLib.Combinatorics.SymmetricFunction.StablePieri
public import PaperLib.Combinatorics.Young.RimHookRemoval
public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.FermionFock
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import PaperLib.Combinatorics.SymmetricFunction.Bases
import PaperLib.Combinatorics.SymmetricFunction.Omega
import PaperLib.RepresentationTheory.Symmetric.PlethysmHeisenberg
import Mathlib.Algebra.Lie.OfAssociative
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MurnaghanNakayama

/-!
# Partition Fock-Space Vertex Operators and Exchange Laws (`arXiv:2512.24196v2`, Section 2.1)

Formalization of Section 2.1 (lines 237–328) of Yijie Lin, *"On the 1-leg Donaldson-Thomas
$\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), under standard Lean axioms:
`\label{interlacing}`, `PartFock`/`CompPartFock` and `dualEnd`, $\Gamma_\pm, \Gamma'_\pm$, color
weights, Heisenberg modes $\alpha_{\pm n}$, $E_\pm(x)$,
$\Gamma_\pm = \Gamma'_\pm E_\pm$, Lemma 2.3,
and `\label{vertex-exchange3}`.

## Formalization Notes
- **`\label{interlacing}` (`arXiv:2512.24196v2`, line 253)**: Section 2.1 uses `0`-indexed columns,
  while condition `(ii)` writes $\lambda'_i - \mu'_i \in \{0, 1\}$ for $i \ge 1$, omitting $i = 0$
  (`lemma2_1_unrepaired_counterexample`); including $i = 0$ restores equivalence.
-/
@[expose] public section
namespace Papers.arxiv_2512_24196
open scoped BigOperators
open MvPowerSeries (coeff constantCoeff)
open TauCeti.SymmetricFunction hiding omega
open TauCeti (stableSchur stableSkewSchur stableEsymm stableHsymm stablePsum shapePartition
  ofPartition_shapePartition)
attribute [local instance 100] LieRing.ofAssociativeRing
/-! ### 1. Interlacing characterizations and column-zero counterexample -/
/-- Three-way equivalence of interlacing, `0`-indexed column differences, and diagonal slices
(Lemma 2.1). -/
theorem lemma2_1_interlacing_tfae (lam μ : YoungDiagram) : List.TFAE [lam.InterlacedBy μ,
    μ ≤ lam ∧ ∀ i : ℕ, lam.colLen i - μ.colLen i = 0 ∨ lam.colLen i - μ.colLen i = 1,
    ∃ π : PlanePartition, π.diagSlice 0 = lam ∧ π.diagSlice 1 = μ] := by
  tfae_have 1 ↔ 2 := by
    rw [YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one]
    exact and_congr_right' (forall_congr' fun _ ↦ by omega)
  tfae_have 1 ↔ 3 := YoungDiagram.interlacedBy_iff_exists_planePartition_diagSlice; tfae_finish
/-- Three-way equivalence of row interlacing using integer column differences over all `i : ℕ`. -/
theorem lemma2_1_interlacing_int_tfae (lam μ : YoungDiagram) : List.TFAE [lam.InterlacedBy μ,
    ∀ i : ℕ, (lam.colLen i : ℤ) - (μ.colLen i : ℤ) = 0 ∨ (lam.colLen i : ℤ) - (μ.colLen i : ℤ) = 1,
    ∃ π : PlanePartition, π.diagSlice 0 = lam ∧ π.diagSlice 1 = μ] := by
  tfae_have 1 ↔ 2 := YoungDiagram.interlacedBy_iff_sub_colLen_mem
  tfae_have 1 ↔ 3 := YoungDiagram.interlacedBy_iff_exists_planePartition_diagSlice; tfae_finish
/-- Counterexample refuting `1 ≤ i` on `0`-indexed column differences: `[1, 1]` and `⊥`. -/
theorem lemma2_1_unrepaired_counterexample :
    let lam := YoungDiagram.ofRowLens [1, 1] (by decide); let μ := (⊥ : YoungDiagram)
    (∀ i : ℕ, 1 ≤ i → (lam.colLen i : ℤ) - (μ.colLen i : ℤ) = 0 ∨
      (lam.colLen i : ℤ) - (μ.colLen i : ℤ) = 1) ∧ ¬ lam.InterlacedBy μ :=
  let ⟨hcol, hnot⟩ := YoungDiagram.not_interlacedBy_bot_ofRowLens_two_ones
  ⟨fun i hi ↦ Or.inl (hcol i hi), hnot⟩
/-! ### 2. Partition Fock space, completed Fock space, and formal adjoint duality -/
/-- Finite partition Fock space over `R`, spanned by `YoungDiagram` basis kets. -/
abbrev PartFock (R : Type*) [Zero R] := YoungDiagram →₀ R
/-- Completed partition Fock space `YoungDiagram → R` of formal partition series. -/
abbrev CompPartFock (R : Type*) := YoungDiagram → R
/-- Endomorphism ring on `PartFock R`. -/
abbrev PartEnd (R : Type*) [Semiring R] := Module.End R (PartFock R)
/-- Endomorphism ring on `CompPartFock R`. -/
abbrev CompEnd (R : Type*) [Semiring R] := Module.End R (CompPartFock R)
/-- Basis ket `|lam⟩` in `PartFock R`. -/
noncomputable def partKet (R : Type*) [Semiring R] (l : YoungDiagram) : PartFock R :=
  Finsupp.single l 1
/-- Vacuum ket `|∅⟩ = |⊥⟩` in `PartFock R`. -/
noncomputable def partVacuum (R : Type*) [Semiring R] : PartFock R := partKet R ⊥
private lemma card_le_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) : μ.card ≤ lam.card :=
  Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h)
private lemma ofPartition_inj {n : ℕ} {p q : n.Partition}
    (h : YoungDiagram.ofPartition p = YoungDiagram.ofPartition q) : p = q := by
  have h1 : ∀ {a b : YoungDiagram} (e : a = b) (ha : a.card = n) (hb : b.card = n),
      a.toPartition ha = b.toPartition hb := fun e _ _ ↦ by subst e; rfl
  rw [← YoungDiagram.toPartition_ofPartition (p := p),
    ← YoungDiagram.toPartition_ofPartition (p := q)]; exact h1 h _ _
private lemma partFock_lhom_ext {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {f g : PartFock R →ₗ[R] M} (h : ∀ lam, f (partKet R lam) = g (partKet R lam)) : f = g :=
  Finsupp.lhom_ext fun lam c ↦ by
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
    exact congrArg (c • ·) (h lam)
private lemma partFock_eq_sum_support {R : Type*} [Semiring R] (v : PartFock R) :
    v = ∑ η ∈ v.support, v η • partKet R η := by
  classical
  ext ξ; simp [partKet, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]
private lemma sum_filter_smul_partKet_apply {R : Type*} [CommSemiring R] {s : Finset YoungDiagram}
    {P : YoungDiagram → Prop} [DecidablePred P] (f : YoungDiagram → R)
    (hmem : ∀ μ, P μ → μ ∈ s) (μ : YoungDiagram) :
    (∑ η ∈ s with P η, f η • partKet R η) μ = if P μ then f μ else 0 := by
  classical
  simp only [Finsupp.finsetSum_apply, partKet, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter]
  by_cases h : P μ <;> [simp [h, hmem μ h]; simp [h]]
private lemma sum_eq_sum_of_zero {α β : Type*} [AddCommMonoid β] (s t : Finset α) (f : α → β)
    (hs : ∀ x ∈ s, x ∉ t → f x = 0) (ht : ∀ x ∈ t, x ∉ s → f x = 0) :
    ∑ x ∈ s, f x = ∑ x ∈ t, f x := by
  classical
  have h (a b : Finset α) (ha : ∀ x ∈ a, x ∉ b → f x = 0) : ∑ x ∈ a, f x = ∑ x ∈ a ∩ b, f x :=
    (Finset.sum_subset Finset.inter_subset_left fun x hx hn ↦
      ha x hx fun hb ↦ hn (Finset.mem_inter.mpr ⟨hx, hb⟩)).symm
  rw [h s t hs, h t s ht, Finset.inter_comm]
private lemma linearCombination_diag_apply {R : Type*} [CommSemiring R] (w : YoungDiagram → R)
    (v : PartFock R) (lam : YoungDiagram) :
    (Finsupp.linearCombination R fun ξ ↦ w ξ • partKet R ξ) v lam = w lam * v lam := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  simp only [partKet, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs with h <;> [exact mul_comm _ _; rw [Finsupp.notMem_support_iff.mp h, mul_zero]]
/-- Canonical `R`-linear inclusion `PartFock R →ₗ[R] CompPartFock R`. -/
def toCompPartFock (R : Type*) [Semiring R] : PartFock R →ₗ[R] CompPartFock R where
  toFun v lam := v lam; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Pointwise evaluation of `toCompPartFock`. -/
@[simp] lemma toCompPartFock_apply {R : Type*} [Semiring R] (v : PartFock R) (l) :
    toCompPartFock R v l = v l := rfl
/-- Completed basis ket `|lam⟩` in `CompPartFock R`. -/
noncomputable def compKet (R : Type*) [Semiring R] (l : YoungDiagram) : CompPartFock R :=
  toCompPartFock R (partKet R l)
/-- Coordinate evaluation of `compKet`. -/
@[simp] lemma compKet_apply {R : Type*} [Semiring R] (lam μ : YoungDiagram) :
    compKet R lam μ = if μ = lam then 1 else 0 := by
  classical
  simp [compKet, partKet, Finsupp.single_apply, eq_comm]
/-- Completed vacuum ket `|∅⟩` in `CompPartFock R`. -/
noncomputable def compVacuum (R : Type*) [Semiring R] : CompPartFock R := compKet R ⊥
/-- Orthonormal bilinear pairing on `PartFock R` with `⟨μ | lam⟩ = δ_{μ, lam}`. -/
noncomputable def partInner (R : Type*) [CommSemiring R] : PartFock R →ₗ[R] PartFock R →ₗ[R] R :=
  Finsupp.linearCombination R fun μ ↦ Finsupp.lapply μ
/-- Bilinear pairing `⟨u | Ψ⟩` between a finite bra `u` and a completed ket `Ψ`. -/
noncomputable def compPair (R : Type*) [CommSemiring R] : PartFock R →ₗ[R] CompPartFock R →ₗ[R] R :=
  Finsupp.linearCombination R fun μ ↦ LinearMap.proj μ
/-- Vacuum bra `⟨∅|` evaluating a completed ket at `⊥`. -/
noncomputable def vacuumBra (R : Type*) [CommSemiring R] : CompPartFock R →ₗ[R] R :=
  compPair R (partVacuum R)
section FockDuality
variable {R : Type*} [CommSemiring R]
/-- Evaluating `partInner R (partKet R μ)` extracts the `μ`-coordinate. -/
@[simp] lemma partInner_partKet_left (μ : YoungDiagram) (v : PartFock R) :
    partInner R (partKet R μ) v = v μ := by simp [partInner, partKet]
/-- Orthonormality of basis kets under `partInner R`. -/
lemma partInner_partKet (μ lam : YoungDiagram) :
    partInner R (partKet R μ) (partKet R lam) = if μ = lam then 1 else 0 := by
  classical
  simp [partInner, partKet, Finsupp.single_apply, eq_comm]
/-- Symmetry of `partInner R`. -/
lemma partInner_comm (u v : PartFock R) : partInner R u v = partInner R v u :=
  LinearMap.congr_fun (LinearMap.congr_fun (partFock_lhom_ext (f := partInner R)
    (g := (partInner R).flip) fun _ ↦ partFock_lhom_ext fun _ ↦ by
      classical
      simp only [LinearMap.flip_apply, partInner_partKet, eq_comm]) u) v
/-- Pairing `partKet R μ` with `Ψ` extracts `Ψ μ`. -/
@[simp] lemma compPair_partKet (μ : YoungDiagram) (Ψ : CompPartFock R) :
    compPair R (partKet R μ) Ψ = Ψ μ := by simp [compPair, partKet]
/-- Compatibility of `compPair` with `partInner` along `toCompPartFock`. -/
@[simp] lemma compPair_toCompPartFock (u v : PartFock R) :
    compPair R u (toCompPartFock R v) = partInner R u v :=
  LinearMap.congr_fun (partFock_lhom_ext (f := (compPair R).flip (toCompPartFock R v))
    (g := (partInner R).flip v) fun _ ↦ by simp) u
/-- Evaluating `vacuumBra R` on `Ψ` returns `Ψ ⊥`. -/
@[simp] lemma vacuumBra_apply (Ψ : CompPartFock R) : vacuumBra R Ψ = Ψ ⊥ := compPair_partKet ⊥ Ψ
/-- Formal adjoint `dualEnd A` on `CompPartFock R`, with `⟨u | dualEnd A Ψ⟩ = ⟨A u | Ψ⟩`. -/
noncomputable def dualEnd (A : PartEnd R) : CompEnd R where
  toFun Ψ μ := compPair R (A (partKet R μ)) Ψ
  map_add' _ _ := funext fun μ ↦ map_add (compPair R (A (partKet R μ))) _ _
  map_smul' c _ := funext fun μ ↦ map_smul (compPair R (A (partKet R μ))) c _
/-- Coordinate evaluation of `dualEnd`. -/
@[simp] lemma dualEnd_apply (A : PartEnd R) (Ψ : CompPartFock R) (μ : YoungDiagram) :
    dualEnd A Ψ μ = compPair R (A (partKet R μ)) Ψ := rfl
/-- Exact duality identity `⟨u | dualEnd A Ψ⟩ = ⟨A u | Ψ⟩`. -/
@[simp] theorem compPair_dualEnd (A : PartEnd R) (u : PartFock R) (Ψ : CompPartFock R) :
    compPair R u (dualEnd A Ψ) = compPair R (A u) Ψ :=
  LinearMap.congr_fun (partFock_lhom_ext (f := (compPair R).flip (dualEnd A Ψ))
    (g := ((compPair R).flip Ψ).comp A) fun _ ↦ by simp) u
/-- `dualEnd 1 = 1`. -/
@[simp] lemma dualEnd_one : dualEnd (1 : PartEnd R) = 1 :=
  LinearMap.ext fun Ψ ↦ funext fun μ ↦ compPair_partKet μ Ψ
/-- Reversal of multiplication under `dualEnd`: `dualEnd (A * B) = dualEnd B * dualEnd A`. -/
theorem dualEnd_mul (A B : PartEnd R) : dualEnd (A * B) = dualEnd B * dualEnd A :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by
    rw [dualEnd_apply, mul_apply_eq_comp, mul_apply_eq_comp, dualEnd_apply, compPair_dualEnd]
/-- `dualEnd` preserves operator commutativity. -/
lemma commute_dualEnd {A B : PartEnd R} (h : Commute A B) : Commute (dualEnd A) (dualEnd B) :=
  show dualEnd A * dualEnd B = dualEnd B * dualEnd A by rw [← dualEnd_mul, ← dualEnd_mul, h.symm.eq]
private lemma dualEnd_compKet (A : PartEnd R) (lam μ : YoungDiagram) :
    dualEnd A (compKet R lam) μ = A (partKet R μ) lam := by
  rw [dualEnd_apply, compKet, compPair_toCompPartFock, partInner_comm, partInner_partKet_left]
end FockDuality

/-! ### 3. Interlacing vertex operators $\Gamma_\pm, \Gamma'_\pm$ and color weight operators -/

section VertexAndWeightOps
variable {R : Type*} [CommRing R]
/-- Row-interlacing lowering operator $\Gamma_+(x)$ on `PartFock R`. -/
noncomputable def gammaPlus (x : R) : PartEnd R := Finsupp.linearCombination R fun lam ↦
  ∑ μ ∈ lam.subdiagrams with lam.InterlacedBy μ, (x ^ (lam.card - μ.card)) • partKet R μ
/-- Action of `gammaPlus x` on `partKet R lam`. -/
@[simp] lemma gammaPlus_partKet (x : R) (lam : YoungDiagram) : gammaPlus x (partKet R lam) =
    ∑ μ ∈ lam.subdiagrams with lam.InterlacedBy μ, (x ^ (lam.card - μ.card)) • partKet R μ := by
  simp [gammaPlus, partKet]
/-- Matrix element `⟨μ | Γ_+(x) | lam⟩`. -/
lemma gammaPlus_partKet_apply (x : R) (lam μ : YoungDiagram) : gammaPlus x (partKet R lam) μ =
    if lam.InterlacedBy μ then x ^ (lam.card - μ.card) else 0 := gammaPlus_partKet x lam ▸
  sum_filter_smul_partKet_apply _ (fun _ h ↦ YoungDiagram.mem_subdiagrams.mpr h.le) μ
/-- Column-interlacing lowering operator $\Gamma'_+(x)$ on `PartFock R`. -/
noncomputable def gammaPrimePlus (x : R) : PartEnd R := Finsupp.linearCombination R fun lam ↦
  ∑ μ ∈ lam.subdiagrams with lam.IsVerticalStrip μ, (x ^ (lam.card - μ.card)) • partKet R μ
/-- Action of `gammaPrimePlus x` on `partKet R lam`. -/
@[simp] lemma gammaPrimePlus_partKet (x : R) (l : YoungDiagram) : gammaPrimePlus x (partKet R l) =
    ∑ μ ∈ l.subdiagrams with l.IsVerticalStrip μ, (x ^ (l.card - μ.card)) • partKet R μ := by
  simp [gammaPrimePlus, partKet]
/-- Matrix element `⟨μ | Γ'_+(x) | lam⟩`. -/
lemma gammaPrimePlus_partKet_apply (x : R) (lam μ : YoungDiagram) : gammaPrimePlus x (partKet R lam)
    μ = if lam.IsVerticalStrip μ then x ^ (lam.card - μ.card) else 0 := gammaPrimePlus_partKet x _ ▸
  sum_filter_smul_partKet_apply _ (fun _ h ↦ YoungDiagram.mem_subdiagrams.mpr h.le) μ
/-- Row-interlacing raising operator $\Gamma_-(x) = \mathrm{dualEnd}(\Gamma_+(x))$. -/
noncomputable def gammaMinus (x : R) : CompEnd R := dualEnd (gammaPlus x)
/-- Explicit finite subdiagram sum for `gammaMinus x Ψ μ`. -/
theorem gammaMinus_apply (x : R) (Ψ : CompPartFock R) (μ : YoungDiagram) : gammaMinus x Ψ μ =
    ∑ lam ∈ μ.subdiagrams with μ.InterlacedBy lam, x ^ (μ.card - lam.card) * Ψ lam := by
  simp [gammaMinus, dualEnd_apply, gammaPlus_partKet]
/-- Matrix element of `gammaMinus x` on `compKet R lam`. -/
@[simp] theorem gammaMinus_compKet (x : R) (lam μ : YoungDiagram) : gammaMinus x (compKet R lam) μ =
    if μ.InterlacedBy lam then x ^ (μ.card - lam.card) else 0 := by
  rw [gammaMinus, dualEnd_compKet, gammaPlus_partKet_apply]
/-- Column-interlacing raising operator $\Gamma'_-(x) = \mathrm{dualEnd}(\Gamma'_+(x))$. -/
noncomputable def gammaPrimeMinus (x : R) : CompEnd R := dualEnd (gammaPrimePlus x)
/-- Explicit finite subdiagram sum for `gammaPrimeMinus x Ψ μ`. -/
theorem gammaPrimeMinus_apply (x : R) (Ψ : CompPartFock R) (μ : YoungDiagram) :
    gammaPrimeMinus x Ψ μ = ∑ l ∈ μ.subdiagrams with μ.IsVerticalStrip l,
    x ^ (μ.card - l.card) * Ψ l := by simp [gammaPrimeMinus, dualEnd_apply, gammaPrimePlus_partKet]
/-- Matrix element of `gammaPrimeMinus x` on `compKet R lam`. -/
@[simp] theorem gammaPrimeMinus_compKet (x : R) (lam μ : YoungDiagram) :
    gammaPrimeMinus x (compKet R lam) μ = if μ.IsVerticalStrip lam then x ^ (μ.card - lam.card)
      else 0 := by rw [gammaPrimeMinus, dualEnd_compKet, gammaPrimePlus_partKet_apply]
/-- Number of cells `(i, j) ∈ lam` with `i ≡ j (mod 2)`. -/
def evenParityCount (lam : YoungDiagram) : ℕ := (lam.cells.filter fun c ↦ c.1 % 2 = c.2 % 2).card
/-- Number of cells `(i, j) ∈ lam` with `i ≢ j (mod 2)`. -/
def oddParityCount (lam : YoungDiagram) : ℕ := (lam.cells.filter fun c ↦ c.1 % 2 ≠ c.2 % 2).card
/-- Partition of `lam.card` into even-parity and odd-parity cells. -/
theorem evenParityCount_add_oddParityCount (lam : YoungDiagram) :
    evenParityCount lam + oddParityCount lam = lam.card := Finset.card_filter_add_card_filter_not _
/-- Single-color diagonal weight operator $Q_q$ on `PartFock R`. -/
noncomputable def weightOp (q : R) : PartEnd R :=
  Finsupp.linearCombination R fun lam ↦ (q ^ lam.card) • partKet R lam
/-- Action of `weightOp q` on `partKet R lam`. -/
@[simp] lemma weightOp_partKet (q : R) (lam : YoungDiagram) :
    weightOp q (partKet R lam) = (q ^ lam.card) • partKet R lam := by simp [weightOp, partKet]
/-- Coordinatewise action of `weightOp q`. -/
@[simp] lemma weightOp_apply (q : R) (v : PartFock R) (lam : YoungDiagram) :
    weightOp q v lam = q ^ lam.card * v lam := linearCombination_diag_apply _ v lam
/-- Completed single-color diagonal weight operator $Q_q$ on `CompPartFock R`. -/
noncomputable def compWeightOp (q : R) : CompEnd R := dualEnd (weightOp q)
/-- Coordinatewise action of `compWeightOp q`. -/
@[simp] lemma compWeightOp_apply (q : R) (Ψ : CompPartFock R) (lam : YoungDiagram) :
    compWeightOp q Ψ lam = q ^ lam.card * Ψ lam := by simp [compWeightOp]
/-- Checkerboard two-color diagonal weight operator $Q_{q_1, q_2}$ on `PartFock R`. -/
noncomputable def checkerWeightOp (q1 q2 : R) : PartEnd R := Finsupp.linearCombination R fun lam ↦
  (q1 ^ evenParityCount lam * q2 ^ oddParityCount lam) • partKet R lam
/-- Action of `checkerWeightOp q1 q2` on `partKet R lam`. -/
@[simp] lemma checkerWeightOp_partKet (q1 q2 : R) (lam : YoungDiagram) : checkerWeightOp q1 q2
    (partKet R lam) = (q1 ^ evenParityCount lam * q2 ^ oddParityCount lam) • partKet R lam := by
  simp [checkerWeightOp, partKet]
/-- Coordinatewise action of `checkerWeightOp q1 q2`. -/
@[simp] lemma checkerWeightOp_apply (q1 q2 : R) (v : PartFock R) (lam : YoungDiagram) :
    checkerWeightOp q1 q2 v lam = (q1 ^ evenParityCount lam * q2 ^ oddParityCount lam) * v lam :=
  linearCombination_diag_apply _ v lam
/-- Completed checkerboard two-color diagonal weight operator on `CompPartFock R`. -/
noncomputable def compCheckerWeightOp (q1 q2 : R) : CompEnd R := dualEnd (checkerWeightOp q1 q2)
/-- Coordinatewise action of `compCheckerWeightOp q1 q2`. -/
@[simp] lemma compCheckerWeightOp_apply (q1 q2 : R) (Ψ : CompPartFock R) (l : YoungDiagram) :
    compCheckerWeightOp q1 q2 Ψ l = (q1 ^ evenParityCount l * q2 ^ oddParityCount l) * Ψ l := by
  simp [compCheckerWeightOp]
end VertexAndWeightOps
/-! ### 4. Rim-hook Heisenberg modes $\alpha_{\pm n}$, $E_\pm(x)$, vacuum equations, and weights -/
section RimHookDefs
variable (R : Type*) [CommRing R]
/-- Border-strip annihilation operator $\alpha_n$ on `PartFock R`. -/
noncomputable def alphaPos (n : ℕ) : PartEnd R := Finsupp.linearCombination R fun μ ↦
  ∑ η ∈ μ.rimHookSubdiagrams with η.card + n = μ.card, ((-1 : R) ^ μ.rimHookHeight η) • partKet R η
/-- Action of `alphaPos R n` on `partKet R μ`. -/
@[simp] lemma alphaPos_partKet (n : ℕ) (μ : YoungDiagram) : alphaPos R n (partKet R μ) =
    ∑ η ∈ μ.rimHookSubdiagrams with η.card + n = μ.card,
      ((-1 : R) ^ μ.rimHookHeight η) • partKet R η := by simp [alphaPos, partKet]
/-- Matrix element `⟨η | α_n | μ⟩`. -/
lemma alphaPos_partKet_apply (n : ℕ) (μ η : YoungDiagram) : alphaPos R n (partKet R μ) η =
    if η ∈ μ.rimHookSubdiagrams ∧ η.card + n = μ.card then (-1 : R) ^ μ.rimHookHeight η else 0 := by
  rw [alphaPos_partKet,
    Finset.filter_congr (s := μ.rimHookSubdiagrams) fun _ h ↦ (and_iff_right h).symm]
  exact sum_filter_smul_partKet_apply _ (fun _ h ↦ h.1) η
/-- Border-strip creation operator $\alpha_{-n}$ on `PartFock R`. -/
noncomputable def alphaNeg (n : ℕ) : PartEnd R := Finsupp.linearCombination R fun η ↦
  ∑ μ : {μ : YoungDiagram // μ.IsRimHook η ∧ μ.card = η.card + n},
    ((-1 : R) ^ μ.1.rimHookHeight η) • partKet R μ.1
/-- Action of `alphaNeg R n` on `partKet R η`. -/
@[simp] lemma alphaNeg_partKet (n : ℕ) (η : YoungDiagram) : alphaNeg R n (partKet R η) =
    ∑ μ : {μ : YoungDiagram // μ.IsRimHook η ∧ μ.card = η.card + n},
      ((-1 : R) ^ μ.1.rimHookHeight η) • partKet R μ.1 := by simp [alphaNeg, partKet]
/-- Matrix element `⟨μ | α_{-n} | η⟩`. -/
lemma alphaNeg_partKet_apply (n : ℕ) (η μ : YoungDiagram) : alphaNeg R n (partKet R η) μ =
    if η ∈ μ.rimHookSubdiagrams ∧ μ.card = η.card + n then (-1 : R) ^ μ.rimHookHeight η else 0 := by
  classical
  rw [alphaNeg_partKet, Finsupp.finsetSum_apply]
  simp only [partKet, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
  by_cases h : η ∈ μ.rimHookSubdiagrams ∧ μ.card = η.card + n
  · rw [Fintype.sum_eq_single ⟨μ, YoungDiagram.mem_rimHookSubdiagrams.mp h.1, h.2⟩
      (fun _ hne ↦ ite_eq_right fun e ↦ hne (Subtype.ext e)), ite_eq_left rfl, ite_eq_left h]
  · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun ξ _ ↦ ite_eq_right fun e ↦ by
      subst e; exact h ⟨YoungDiagram.mem_rimHookSubdiagrams.mpr ξ.2.1, ξ.2.2⟩
private noncomputable def partToSym : PartFock R →ₗ[R] TauCeti.SymmetricFunction R :=
  Finsupp.linearCombination R fun lam ↦ DirectSum.of _ lam.card (stableSchur R (shapePartition lam))
end RimHookDefs

section RimHookModes
variable {R : Type*} [CommRing R]
/-- The row-count border-strip sign `(-1) ^ (#rows + 1)` equals `(-1) ^ (μ.rimHookHeight η)`. -/
theorem neg_one_pow_card_rimHookRows_add_one {μ η : YoungDiagram} (h : μ.IsRimHook η) :
    (-1 : R) ^ ((μ.rimHookRows η).card + 1) = (-1 : R) ^ (μ.rimHookHeight η) := by
  obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
  rw [YoungDiagram.rimHookHeight_eq_sub hab, hab, Nat.card_Icc,
    show b + 1 - a + 1 = (b - a) + 2 by omega, pow_add, neg_one_sq, mul_one]
/-- Exact adjointness between `alphaPos R n` and `alphaNeg R n` under `partInner R`. -/
theorem partInner_alphaPos_eq_alphaNeg (n : ℕ) (u v : PartFock R) :
    partInner R (alphaPos R n u) v = partInner R u (alphaNeg R n v) :=
  LinearMap.congr_fun (LinearMap.congr_fun (partFock_lhom_ext
    (f := (partInner R).comp (alphaPos R n)) (g := ((partInner R).flip.comp (alphaNeg R n)).flip)
    fun μ ↦ partFock_lhom_ext fun η ↦ by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, partInner_partKet_left]
      rw [partInner_comm (alphaPos R n (partKet R μ)), partInner_partKet_left,
        alphaPos_partKet_apply, alphaNeg_partKet_apply]; simp only [eq_comm (a := μ.card)]) u) v
private lemma partToSym_partKet (lam : YoungDiagram) :
    partToSym R (partKet R lam) = DirectSum.of _ lam.card (stableSchur R (shapePartition lam)) := by
  simp [partToSym, partKet]
private lemma hallInner_partToSym (u v : PartFock R) :
    hallInner R (partToSym R u) (partToSym R v) = partInner R u v :=
  LinearMap.congr_fun (LinearMap.congr_fun (partFock_lhom_ext
    (f := (hallInner R).compl₁₂ (partToSym R) (partToSym R)) (g := partInner R) fun _ ↦
      partFock_lhom_ext fun _ ↦ by
        classical
        have hof {n m : ℕ} (p : n.Partition) (q : m.Partition) :
            hallInner R (DirectSum.of _ n (stableSchur R p)) (DirectSum.of _ m (stableSchur R q)) =
              if YoungDiagram.ofPartition p = YoungDiagram.ofPartition q then 1 else 0 := by
          rw [hallInner_of_of]; by_cases h : n = m
          · subst h; simp only [↓reduceDIte, TauCeti.stableHallInner_stableSchur]
            congr 1; exact propext ⟨congrArg YoungDiagram.ofPartition, ofPartition_inj⟩
          · rw [dite_eq_right h, ite_eq_right fun e ↦ h <| by
              rw [← YoungDiagram.card_ofPartition p, ← YoungDiagram.card_ofPartition q, e]]
        simp only [LinearMap.compl₁₂_apply, partToSym_partKet, partInner_partKet, hof,
          ofPartition_shapePartition]) u) v
private lemma partToSym_injective : Function.Injective (partToSym R) := fun u v huv ↦
  Finsupp.ext fun lam ↦ by
    rw [← partInner_partKet_left lam u, ← partInner_partKet_left lam v,
      ← hallInner_partToSym, ← hallInner_partToSym, huv]
private lemma partToSym_surjective : Function.Surjective (partToSym R) := fun f ↦ by
  induction f using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ hx hy => obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u + v, map_add _ _ _⟩
  | of n g =>
    refine ⟨∑ μ : n.Partition, (TauCeti.stableSchurBasis R n).repr g μ •
        partKet R (YoungDiagram.ofPartition μ), ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun μ _ ↦ show partToSym R _ = DirectSum.lof R ℕ
        (fun m ↦ TauCeti.stableSymmetricSubmodule R m) n
        ((TauCeti.stableSchurBasis R n).repr g μ • stableSchur R μ) by
        rw [map_smul, map_smul]; congr 1; rw [partToSym_partKet, DirectSum.lof_eq_of]
        exact ext_specialization fun _ ↦ by
          simp [TauCeti.schurPoly_eq_rename, ofPartition_shapePartition], ← map_sum]
    exact congrArg (DirectSum.lof R ℕ _ n)
      (by simpa [TauCeti.stableSchurBasis_apply] using (TauCeti.stableSchurBasis R n).sum_repr g)
private lemma partToSym_alphaNeg (m : ℕ+) (v : PartFock R) :
    partToSym R (alphaNeg R m v) = psumMulOp R m (partToSym R v) :=
  LinearMap.congr_fun (partFock_lhom_ext (f := (partToSym R).comp (alphaNeg R m))
    (g := (psumMulOp R m).comp (partToSym R)) fun η ↦ by
      classical
      simp only [LinearMap.comp_apply, psumMulOp_apply, alphaNeg_partKet, map_sum, map_smul,
        partToSym_partKet]
      refine ext_specialization fun _ ↦ ?_
      rw [map_sum, map_mul, specialization_of, specialization_of,
        TauCeti.coe_stableSymmetricProj_stablePsum, TauCeti.coe_stableSymmetricProj_stableSchur,
        TauCeti.psum_mul_schurPoly (shapePartition η) m.pos]; symm
      refine Finset.sum_bij (fun p hp ↦ ⟨YoungDiagram.ofPartition p,
          by simpa [ofPartition_shapePartition] using (Finset.mem_filter.mp hp).2,
          YoungDiagram.card_ofPartition p⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ ofPartition_inj (congrArg Subtype.val h))
        (fun q _ ↦ ⟨q.1.toPartition q.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [ofPartition_shapePartition, YoungDiagram.ofPartition_toPartition] using q.2.1⟩,
          Subtype.ext (YoungDiagram.ofPartition_toPartition q.2.2)⟩) fun _ _ ↦ by
          rw [map_smul, specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur]
          simp [ofPartition_shapePartition, TauCeti.schurPoly_eq_rename, Algebra.smul_def]) v
private lemma partToSym_alphaPos [Algebra ℚ R] (m : ℕ+) (u : PartFock R) :
    partToSym R (alphaPos R m u) = psumAdjOp R m (partToSym R u) :=
  sub_eq_zero.mp (nondegenerate_hallInner.1 _ fun g ↦ by
    obtain ⟨v, rfl⟩ := partToSym_surjective g
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hallInner_partToSym,
      partInner_alphaPos_eq_alphaNeg, ← hallInner_partToSym, partToSym_alphaNeg,
      hallInner_comm, hallInner_psumMulOp, hallInner_comm])
/-- Border-strip creation modes $\alpha_{-m}$ and $\alpha_{-n}$ commute pairwise. -/
theorem commute_alphaNeg {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Commute (alphaNeg R m) (alphaNeg R n) := partFock_lhom_ext fun lam ↦ partToSym_injective <| by
  let m' : ℕ+ := ⟨m, hm⟩; let n' : ℕ+ := ⟨n, hn⟩
  change partToSym R (alphaNeg R m' (alphaNeg R n' (partKet R lam))) =
    partToSym R (alphaNeg R n' (alphaNeg R m' (partKet R lam)))
  rw [partToSym_alphaNeg m', partToSym_alphaNeg n', partToSym_alphaNeg n', partToSym_alphaNeg m']
  simp_rw [psumMulOp_apply]; exact mul_left_comm _ _ _
/-- Border-strip annihilation modes $\alpha_m$ and $\alpha_n$ commute pairwise. -/
theorem commute_alphaPos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Commute (alphaPos R m) (alphaPos R n) := partFock_lhom_ext fun lam ↦ Finsupp.ext fun μ ↦ by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← partInner_partKet_left μ, ← partInner_partKet_left μ,
    partInner_comm (partKet R μ), partInner_comm (partKet R μ), partInner_alphaPos_eq_alphaNeg,
    partInner_alphaPos_eq_alphaNeg, partInner_alphaPos_eq_alphaNeg, partInner_alphaPos_eq_alphaNeg,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, (commute_alphaNeg hn hm).eq]
private lemma lie_alpha_intCast (m n : ℕ) (lam μ : YoungDiagram) :
    ⁅alphaPos R m, alphaNeg R n⁆ (partKet R lam) μ =
      ((⁅alphaPos ℤ m, alphaNeg ℤ n⁆ (partKet ℤ lam) μ : ℤ) : R) := by
  rw [Ring.lie_def, Ring.lie_def, LinearMap.sub_apply, LinearMap.sub_apply, Finsupp.sub_apply,
    Finsupp.sub_apply, Int.cast_sub]; congr 1
  · simp only [mul_apply_eq_comp, alphaNeg_partKet, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Int.cast_sum, alphaPos_partKet_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  · simp only [mul_apply_eq_comp, alphaPos_partKet, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Int.cast_sum, alphaNeg_partKet_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
/-- Heisenberg commutation relation $[\alpha_m, \alpha_{-n}] = m \delta_{m, n}$ ($m, n \ge 1$). -/
theorem lie_alphaPos_alphaNeg {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ⁅alphaPos R m, alphaNeg R n⁆ = if m = n then (m : R) • 1 else 0 := by
  classical
  have hQ : ⁅alphaPos ℚ m, alphaNeg ℚ n⁆ = if m = n then (m : ℚ) • 1 else 0 :=
    partFock_lhom_ext fun lam ↦ partToSym_injective <| by
      let m' : ℕ+ := ⟨m, hm⟩; let n' : ℕ+ := ⟨n, hn⟩
      have hlie := LinearMap.congr_fun (lie_psumAdjOp_psumMulOp ℚ m' n')
        (partToSym ℚ (partKet ℚ lam))
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at hlie ⊢
      change partToSym ℚ (alphaPos ℚ m' (alphaNeg ℚ n' (partKet ℚ lam)) -
          alphaNeg ℚ n' (alphaPos ℚ m' (partKet ℚ lam))) = _
      rw [map_sub, partToSym_alphaPos m', partToSym_alphaNeg n', partToSym_alphaNeg n',
        partToSym_alphaPos m', hlie]; by_cases hmn : m = n
      · subst hmn; simp only [show m' = n' from Subtype.ext rfl, ↓reduceIte, LinearMap.smul_apply,
          one_apply_eq_self, map_smul]; rfl
      · simp [hmn, show m' ≠ n' from fun h ↦ hmn (congrArg PNat.val h)]
  refine partFock_lhom_ext fun lam ↦ Finsupp.ext fun μ ↦ ?_
  have hZ : ⁅alphaPos ℤ m, alphaNeg ℤ n⁆ (partKet ℤ lam) μ =
      if m = n then (if lam = μ then (m : ℤ) else 0) else 0 := Int.cast_injective (α := ℚ) <| by
    rw [← lie_alpha_intCast, hQ]; by_cases h1 : m = n <;> by_cases h2 : lam = μ <;>
      simp [h1, h2, partKet]
  rw [lie_alpha_intCast, hZ]; by_cases h1 : m = n <;> by_cases h2 : lam = μ <;>
    simp [h1, h2, partKet]
end RimHookModes
section ExpAndWeightExchange
variable {R : Type*} [CommRing R] [Algebra ℚ R]
/-- Logarithmic lowering generator $\sum_{k \ge 1} \frac{x^{2k}}{k} \alpha_{2k}$ on `PartFock R`. -/
noncomputable def logEPlus (x : R) : PartEnd R := Finsupp.linearCombination R fun lam ↦
  ∑ k ∈ Finset.Icc 1 (lam.card / 2),
    (algebraMap ℚ R (k : ℚ)⁻¹ * x ^ (2 * k)) • alphaPos R (2 * k) (partKet R lam)
/-- Cutoff-independence of `logEPlus x` on `partKet R lam` for `N ≥ lam.card / 2`. -/
lemma logEPlus_partKet_eq_sum_Icc (x : R) (lam : YoungDiagram) {N : ℕ} (hN : lam.card / 2 ≤ N) :
    logEPlus x (partKet R lam) = ∑ k ∈ Finset.Icc 1 N,
      (algebraMap ℚ R (k : ℚ)⁻¹ * x ^ (2 * k)) • alphaPos R (2 * k) (partKet R lam) := by
  conv_lhs => rw [logEPlus, partKet, Finsupp.linearCombination_single, one_smul]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun k hk hnot ↦ ?_
  rw [Finset.mem_Icc] at hk hnot; rw [show alphaPos R (2 * k) (partKet R lam) = 0 from by
    rw [alphaPos_partKet]; exact Finset.sum_eq_zero fun _ hη ↦ by
      have := (Finset.mem_filter.mp hη).2; omega, smul_zero]
private lemma card_add_two_mul_le_of_mem_support_logEPlus_pow (x : R) (m : ℕ) :
    ∀ {lam μ : YoungDiagram}, μ ∈ ((logEPlus x ^ m) (partKet R lam)).support →
      μ.card + 2 * m ≤ lam.card ∧ μ ≤ lam := by
  classical
  induction m with
  | zero =>
    intro lam μ hμ; rw [pow_zero, one_apply_eq_self, partKet, Finsupp.mem_support_iff,
      Finsupp.single_apply] at hμ
    by_cases h : lam = μ
    · subst h; exact ⟨by omega, le_rfl⟩
    · simp [h] at hμ
  | succ m ih =>
    intro lam μ hμ; rw [pow_succ', mul_apply_eq_comp, Finsupp.mem_support_iff,
      partFock_eq_sum_support ((logEPlus x ^ m) (partKet R lam)), map_sum,
      Finsupp.finsetSum_apply] at hμ
    obtain ⟨η, hηv, hημ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    rw [map_smul, Finsupp.smul_apply] at hημ; have hlog := right_ne_zero_of_mul hημ
    rw [logEPlus_partKet_eq_sum_Icc x η le_rfl, Finsupp.finsetSum_apply] at hlog
    obtain ⟨k, hk, hkμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlog
    rw [Finset.mem_Icc] at hk; rw [Finsupp.smul_apply, alphaPos_partKet_apply] at hkμ
    split_ifs at hkμ with hrim; swap; · exact absurd (smul_zero _) hkμ
    exact ⟨by have := (ih hηv).1; omega,
      (YoungDiagram.mem_rimHookSubdiagrams.mp hrim.1).le.trans (ih hηv).2⟩
/-- Lowering exponential vertex operator $E_+(x) = \exp(\log E_+(x))$ on `PartFock R`. -/
noncomputable def opEPlus (x : R) : PartEnd R := Finsupp.linearCombination R fun lam ↦
  ∑ m ∈ Finset.range (lam.card / 2 + 1),
    algebraMap ℚ R (m.factorial : ℚ)⁻¹ • ((logEPlus x ^ m) (partKet R lam))
/-- Truncated exponential formula for `opEPlus x` at any `M ≥ lam.card / 2`. -/
theorem opEPlus_partKet_eq_sum_range (x : R) (lam : YoungDiagram) {M : ℕ} (hM : lam.card / 2 ≤ M) :
    opEPlus x (partKet R lam) = ∑ m ∈ Finset.range (M + 1),
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ • ((logEPlus x ^ m) (partKet R lam)) := by
  conv_lhs => rw [opEPlus, partKet, Finsupp.linearCombination_single, one_smul]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM)) fun m hm hnot ↦ ?_
  rw [Finset.mem_range] at hm hnot; rw [show (logEPlus x ^ m) (partKet R lam) = 0 from
    Finsupp.ext fun _ ↦ by by_contra hne; have := (card_add_two_mul_le_of_mem_support_logEPlus_pow
      x m (Finsupp.mem_support_iff.mpr hne)).1; omega, smul_zero]
/-- Raising exponential vertex operator $E_-(x) = \mathrm{dualEnd}(E_+(x))$ on `CompPartFock R`. -/
noncomputable def opEMinus (x : R) : CompEnd R := dualEnd (opEPlus x)
/-- Truncated exponential formula for `opEMinus x` at target `μ` and `M ≥ μ.card / 2`. -/
theorem opEMinus_apply_eq_sum_range (x : R) (Ψ : CompPartFock R) (μ : YoungDiagram) {M : ℕ}
    (hM : μ.card / 2 ≤ M) : opEMinus x Ψ μ = ∑ m ∈ Finset.range (M + 1),
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ * ((dualEnd (logEPlus x) ^ m) Ψ μ) := by
  rw [opEMinus, dualEnd_apply, opEPlus_partKet_eq_sum_range x μ hM, map_sum, LinearMap.sum_apply]
  have hpow : ∀ n : ℕ, dualEnd (logEPlus x ^ n) = dualEnd (logEPlus x) ^ n :=
    Nat.rec (by simp) fun _ ih ↦ by rw [pow_succ', dualEnd_mul, ih, pow_succ]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hpow m, dualEnd_apply]
/-- Right vacuum equation $E_+(x) |\emptyset\rangle = |\emptyset\rangle$. -/
@[simp] theorem opEPlus_vacuum (x : R) : opEPlus x (partVacuum R) = partVacuum R := by
  rw [partVacuum, opEPlus_partKet_eq_sum_range x ⊥ le_rfl]; simp [YoungDiagram.card]
/-- Left vacuum equation `opEMinus x Ψ ⊥ = Ψ ⊥`. -/
@[simp] theorem vacuum_opEMinus (x : R) (Ψ : CompPartFock R) : opEMinus x Ψ ⊥ = Ψ ⊥ := by
  rw [opEMinus, dualEnd_apply, ← partVacuum, opEPlus_vacuum, partVacuum, compPair_partKet]
/-- Left vacuum equation in functional bra form: `⟨∅| ∘ E_-(x) = ⟨∅|`. -/
@[simp] theorem vacuumBra_opEMinus (x : R) : vacuumBra R ∘ₗ opEMinus x = vacuumBra R :=
  LinearMap.ext fun _ ↦ by simp
/-- Any $2k$-cell rim hook `μ / η` adds $k$ even-parity cells and $k$ odd-parity cells. -/
theorem rimHook_two_mul_parity_counts {μ η : YoungDiagram} {k : ℕ} (h : μ.IsRimHook η)
    (hcard : η.card + 2 * k = μ.card) :
    evenParityCount μ = evenParityCount η + k ∧ oddParityCount μ = oddParityCount η + k := by
  obtain ⟨a, b, hab_le, hab⟩ := h.exists_rimHookRows_eq_Icc
  have hrow (i u v : ℕ) (huv : u ≤ v) : 2 * (∑ j ∈ Finset.Ico u v, (-1 : ℤ) ^ (i + j)) =
      (-1 : ℤ) ^ (i + u) - (-1 : ℤ) ^ (i + v) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv; induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega),
        show i + (u + d + 1) = i + (u + d) + 1 by omega, pow_succ]; ring
  have hbal (ξ : YoungDiagram) : (evenParityCount ξ : ℤ) - (oddParityCount ξ : ℤ) =
      ∑ c ∈ ξ.cells, (-1 : ℤ) ^ (c.1 + c.2) := by
    rw [evenParityCount, oddParityCount, Finset.card_filter, Finset.card_filter, Nat.cast_sum,
      Nat.cast_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by
      by_cases hp : c.1 % 2 = c.2 % 2 <;>
        [simp [hp, Even.neg_one_pow (show Even (c.1 + c.2) from ⟨(c.1 + c.2) / 2, by omega⟩)];
         simp [hp, Odd.neg_one_pow (show Odd (c.1 + c.2) from ⟨(c.1 + c.2) / 2, by omega⟩)]]
  have hcells : μ.cells \ η.cells = (Finset.Icc a b).biUnion fun i ↦
      (Finset.Ico (η.rowLen i) (μ.rowLen i)).map ⟨(i, ·), fun _ _ e ↦ (Prod.mk.inj e).2⟩ := by
    ext ⟨i, j⟩; simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      Finset.mem_biUnion, Finset.mem_map, Finset.mem_Ico]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨i, ?_, j, ⟨not_lt.mp h2, h1⟩, rfl⟩,
      fun ⟨_, _, _, ⟨h1, h2⟩, e⟩ ↦ by cases e; exact ⟨h2, not_lt.mpr h1⟩⟩
    by_contra hn; have := YoungDiagram.rowLen_eq_of_notMem_rimHookRows h.le (by rwa [hab]); omega
  have htele : ∀ d : ℕ, a + d ≤ b → (∑ i ∈ Finset.Icc a (a + d),
      ((-1 : ℤ) ^ (i + η.rowLen i) - (-1 : ℤ) ^ (i + μ.rowLen i))) =
      (-1 : ℤ) ^ (a + d + η.rowLen (a + d)) - (-1 : ℤ) ^ (a + μ.rowLen a) := fun d ↦ by
    have hlt {i} := YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc (i := i) hab
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd; rw [show a + (d + 1) = a + d + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        ih (by omega), h.rowLen_succ (a + d) (hlt (by omega) (by omega)) (hlt (by omega) hd),
        show a + d + 1 + (η.rowLen (a + d) + 1) = (a + d + η.rowLen (a + d)) + 2 by omega,
        pow_add (-1 : ℤ) _ 2, neg_one_sq, mul_one]; ring
  have hdiff : 2 * ((∑ c ∈ μ.cells, (-1 : ℤ) ^ (c.1 + c.2)) -
      ∑ c ∈ η.cells, (-1 : ℤ) ^ (c.1 + c.2)) = 0 := by
    rw [← Finset.sum_sdiff (YoungDiagram.cells_subset_iff.mpr h.le), add_sub_cancel_right, hcells,
      Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, _, h1⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, h2⟩ := Finset.mem_map.mp h2
        exact hne (congrArg Prod.fst (h1.trans h2.symm)),
      Finset.mul_sum, Finset.sum_congr rfl (g := fun i ↦ (-1 : ℤ) ^ (i + η.rowLen i) -
        (-1 : ℤ) ^ (i + μ.rowLen i)) fun i _ ↦ by
        rw [Finset.sum_map]; exact hrow i _ _ (YoungDiagram.rowLen_le_of_le h.le i)]
    have htel := htele (b - a) (by omega); rw [Nat.add_sub_of_le hab_le] at htel
    rw [htel, sub_eq_zero]; have hlen := h.card_add_rowLen hab
    rcases Nat.even_or_odd (b + η.rowLen b) with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      [rw [Even.neg_one_pow ⟨u, hu⟩, Even.neg_one_pow ⟨u + k + a - b, by omega⟩];
       rw [Odd.neg_one_pow ⟨u, hu⟩, Odd.neg_one_pow ⟨u + k + a - b, by omega⟩]]
  have := hbal μ; have := hbal η
  have := evenParityCount_add_oddParityCount μ; have := evenParityCount_add_oddParityCount η; omega
private lemma diag_mul_opEPlus {Q : PartEnd R} {x s : R} (w : YoungDiagram → R)
    (hQ : ∀ lam, Q (partKet R lam) = w lam • partKet R lam) (hQa : ∀ v lam, Q v lam = w lam * v lam)
    (hw : ∀ {lam μ k}, μ ∈ lam.rimHookSubdiagrams → μ.card + 2 * k = lam.card →
      w μ * (x * s) ^ (2 * k) = x ^ (2 * k) * w lam) : Q * opEPlus (x * s) = opEPlus x * Q := by
  have hlog : Q * logEPlus (x * s) = logEPlus x * Q := partFock_lhom_ext fun lam ↦
    Finsupp.ext fun μ ↦ by
      simp only [mul_apply_eq_comp, hQa, hQ, map_smul, Finsupp.smul_apply, smul_eq_mul,
        logEPlus_partKet_eq_sum_Icc _ lam le_rfl, Finsupp.finsetSum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [alphaPos_partKet_apply]; split_ifs with h
      · rw [show w μ * (algebraMap ℚ R (k : ℚ)⁻¹ * (x * s) ^ (2 * k) * (-1 : R) ^
            (lam.rimHookHeight μ)) = algebraMap ℚ R (k : ℚ)⁻¹ * (w μ * (x * s) ^ (2 * k)) *
            (-1 : R) ^ (lam.rimHookHeight μ) by ring, hw h.1 h.2]; ring
      · ring
  exact partFock_lhom_ext fun lam ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hQ lam, map_smul,
      opEPlus_partKet_eq_sum_range _ lam le_rfl, opEPlus_partKet_eq_sum_range x lam le_rfl,
      map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [map_smul, smul_comm]; congr 1; simpa only [mul_apply_eq_comp, hQ lam, map_smul] using
        LinearMap.congr_fun (SemiconjBy.pow_right hlog m) (partKet R lam)
/-- Checkerboard weight exchange (Lemma 2.7, $E_+$). -/
theorem checkerWeightOp_mul_opEPlus (x sq_g sq_h : R) :
    checkerWeightOp (sq_g ^ 2) (sq_h ^ 2) * opEPlus (x * (sq_g * sq_h)) =
      opEPlus x * checkerWeightOp (sq_g ^ 2) (sq_h ^ 2) :=
  diag_mul_opEPlus _ (checkerWeightOp_partKet _ _) (checkerWeightOp_apply _ _) fun h1 h2 ↦ by
    obtain ⟨he, ho⟩ := rimHook_two_mul_parity_counts (YoungDiagram.mem_rimHookSubdiagrams.mp h1) h2
    rw [he, ho, pow_add, pow_add, mul_pow, mul_pow, ← pow_mul sq_g 2, ← pow_mul sq_h 2]; ring
/-- Checkerboard weight exchange (Lemma 2.7, $E_-$). -/
theorem opEMinus_mul_compCheckerWeightOp (x sq_g sq_h : R) :
    opEMinus (x * (sq_g * sq_h)) * compCheckerWeightOp (sq_g ^ 2) (sq_h ^ 2) =
      compCheckerWeightOp (sq_g ^ 2) (sq_h ^ 2) * opEMinus x :=
  (dualEnd_mul ..).symm.trans <| (congrArg dualEnd (checkerWeightOp_mul_opEPlus ..)).trans
    (dualEnd_mul ..)
/-- Single-color weight exchange (Lemma 2.8, $E_+$): $Q_q E_+(x q) = E_+(x) Q_q$. -/
theorem weightOp_mul_opEPlus (x q : R) : weightOp q * opEPlus (x * q) = opEPlus x * weightOp q :=
  diag_mul_opEPlus _ (weightOp_partKet q) (weightOp_apply q) fun _ h2 ↦ by
    rw [mul_pow, ← h2, pow_add]; ring
/-- Single-color weight exchange (Lemma 2.8, $E_-$): $E_-(x q) Q_q = Q_q E_-(x)$. -/
theorem opEMinus_mul_compWeightOp (x q : R) :
    opEMinus (x * q) * compWeightOp q = compWeightOp q * opEMinus x :=
  (dualEnd_mul ..).symm.trans <| (congrArg dualEnd (weightOp_mul_opEPlus ..)).trans (dualEnd_mul ..)
end ExpAndWeightExchange
/-- Checkerboard weight exchange (Lemma 2.7) on `ZMod 2 × ZMod 2` via `doubleExpRingHom`. -/
theorem lemma2_7_z2z2_doubleExp (x : MvPowerSeries ((ZMod 2 × ZMod 2) ⊕ Fin 2) ℚ)
    (g h : ZMod 2 × ZMod 2) : let q (c) : MvPowerSeries ((ZMod 2 × ZMod 2) ⊕ Fin 2) ℚ :=
      MvPowerSeries.doubleExpRingHom (ZMod 2 × ZMod 2) (MvPowerSeries.X c)
    let s : MvPowerSeries ((ZMod 2 × ZMod 2) ⊕ Fin 2) ℚ :=
      MvPowerSeries.X (Sum.inl g) * MvPowerSeries.X (Sum.inl h)
    checkerWeightOp (q g) (q h) * opEPlus (x * s) = opEPlus x * checkerWeightOp (q g) (q h) ∧
    opEMinus (x * s) * compCheckerWeightOp (q g) (q h) =
      compCheckerWeightOp (q g) (q h) * opEMinus x := by
  intro q s; let X := MvPowerSeries.X (R := ℚ) (σ := (ZMod 2 × ZMod 2) ⊕ Fin 2)
  exact ⟨by simpa [q, s, X] using checkerWeightOp_mul_opEPlus x (X (.inl g)) (X (.inl h)),
    by simpa [q, s, X] using opEMinus_mul_compCheckerWeightOp x (X (.inl g)) (X (.inl h))⟩
/-! ### 5. Bialgebra shifts, factorizations $\Gamma_\pm = \Gamma'_\pm E_\pm$, and same-sign laws -/
section BialgebraAndFactorizations
variable {R : Type*} [CommRing R]
private noncomputable def evOne (x : R) : TauCeti.SymmetricFunction R →ₐ[R] R :=
  (MvPolynomial.aeval fun _ : Fin 1 ↦ x).comp (specialization R 1)
private lemma evOne_of_stableEsymm (x : R) : ∀ n : ℕ,
    evOne x (DirectSum.of _ n (stableEsymm R n)) = match n with | 0 => 1 | 1 => x | _ + 2 => 0
  | 0 | 1 => by simp [evOne]
  | _ + 2 => by
    simp only [evOne, AlgHom.comp_apply, specialization_of,
      TauCeti.coe_stableSymmetricProj_stableEsymm, MvPolynomial.esymm, map_sum]
    exact Finset.sum_eq_zero fun t ht ↦ by
      have := (Finset.mem_powersetCard.mp ht).2
      have h2 : t.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ t; simp at h2; omega
private lemma evOne_of_stableHsymm (x : R) (n : ℕ) :
    evOne x (DirectSum.of _ n (stableHsymm R n)) = x ^ n := by
  simp only [evOne, AlgHom.comp_apply, specialization_of,
    TauCeti.coe_stableSymmetricProj_stableHsymm, MvPolynomial.hsymm, map_sum]
  rw [Finset.sum_eq_single (Sym.replicate n (0 : Fin 1)) (fun s _ hne ↦ absurd (Subtype.ext
    (Multiset.eq_replicate.mpr ⟨s.2, fun a _ ↦ Subsingleton.elim a 0⟩)) hne)
    (fun hn ↦ absurd (Finset.mem_univ _) hn)]; simp [Sym.replicate]
private lemma evOne_of_stableSkewSchur (x : R) {μ lam : YoungDiagram} (hle : μ ≤ lam) :
    evOne x (DirectSum.of _ (lam.card - μ.card) (stableSkewSchur R μ lam)) =
      if lam.InterlacedBy μ then x ^ (lam.card - μ.card) else 0 := by
  classical
  simp only [evOne, AlgHom.comp_apply, specialization_of,
    TauCeti.coe_stableSymmetricProj_stableSkewSchur]
  change MvPolynomial.eval (fun _ : Fin 1 ↦ x) (TauCeti.skewSchurPoly 1 R μ lam) = _
  rw [TauCeti.eval_skewSchurPoly]
  have : Subsingleton (TauCeti.BoundedSkewSSYT 1 μ lam) := ⟨fun T U ↦
    TauCeti.BoundedSkewSSYT.ext fun _ _ hc ↦ by have := T.entry_lt hc; have := U.entry_lt hc; omega⟩
  by_cases hi : lam.InterlacedBy μ
  · have hcol := (YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one.mp hi).2
    let T0 : TauCeti.BoundedSkewSSYT 1 μ lam := ⟨{
      entry := fun _ _ ↦ 0, le := hle, row_weak' := fun _ _ _ ↦ le_rfl,
      zeros_inner' := fun _ ↦ rfl, zeros' := fun _ ↦ rfl,
      col_strict' := fun {_ _ j} _ h1 h2 ↦ by
        have := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr h1)
        have := YoungDiagram.mem_iff_lt_colLen.mp h2; have := hcol j; omega },
      fun _ _ _ ↦ Nat.zero_lt_one⟩
    rw [ite_eq_left hi, Fintype.sum_subsingleton _ T0]
    have hs := T0.sum_weight; simp only [Fin.prod_univ_one, Fin.sum_univ_one] at hs ⊢; rw [hs]
  · have : IsEmpty (TauCeti.BoundedSkewSSYT 1 μ lam) := ⟨fun T ↦ hi <|
      YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one.mpr ⟨hle, fun j ↦ by
        by_contra hgt
        have h1 : (μ.colLen j, j) ∉ μ := by rw [YoungDiagram.mem_iff_lt_colLen]; omega
        have h2 : (μ.colLen j + 1, j) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
        have := T.1.col_strict (show μ.colLen j < μ.colLen j + 1 by omega) h1 h2
        have : T.1 (μ.colLen j + 1) j < 1 := T.entry_lt <| Finset.mem_sdiff.mpr
          ⟨(YoungDiagram.mem_cells _).mpr h2,
            by rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]; omega⟩; omega⟩⟩
    rw [ite_eq_right hi, Fintype.sum_empty]
private noncomputable def symShift (e : TauCeti.SymmetricFunction R →ₐ[R] R) :
    TauCeti.SymmetricFunction R →ₐ[R] TauCeti.SymmetricFunction R :=
  (Algebra.TensorProduct.productMap (AlgHom.id R _) ((Algebra.ofId R _).comp e)).comp
    (Bialgebra.comulAlgHom R _)
private lemma symShift_tmul (e : TauCeti.SymmetricFunction R →ₐ[R] R)
    (a b : TauCeti.SymmetricFunction R) :
    Algebra.TensorProduct.productMap (AlgHom.id R _) ((Algebra.ofId R _).comp e) (a ⊗ₜ[R] b) =
      e b • a := by
  rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
    Algebra.ofId_apply, mul_comm, ← Algebra.smul_def]
private noncomputable abbrev symGammaPlus (x : R) := symShift (evOne x)
private noncomputable abbrev symGammaPrimePlus (x : R) :=
  symShift ((evOne x).comp (TauCeti.SymmetricFunction.omega R).toAlgHom)
private lemma partToSym_of_strip {L : PartEnd R} (e : TauCeti.SymmetricFunction R →ₐ[R] R)
    (P : YoungDiagram → YoungDiagram → Prop) [∀ l m, Decidable (P l m)] (x : R)
    (hL : ∀ lam, L (partKet R lam) = ∑ μ ∈ lam.subdiagrams with P lam μ,
      (x ^ (lam.card - μ.card)) • partKet R μ)
    (he : ∀ {μ lam}, μ ≤ lam → e (DirectSum.of _ (lam.card - μ.card)
      (stableSkewSchur R μ lam)) = if P lam μ then x ^ (lam.card - μ.card) else 0)
    (v : PartFock R) : partToSym R (L v) = symShift e (partToSym R v) :=
  LinearMap.congr_fun (partFock_lhom_ext (f := (partToSym R).comp L)
    (g := (symShift e).toLinearMap.comp (partToSym R)) fun lam ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hL, map_sum, partToSym_partKet,
        symShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        comul_of_stableSchur_shapePartition, Finset.sum_filter, symShift_tmul]
      exact Finset.sum_congr rfl fun μ hμ ↦ by
        rw [he (YoungDiagram.mem_subdiagrams.mp hμ)]
        split_ifs <;> [rw [map_smul, partToSym_partKet]; rw [zero_smul, map_zero]]) v
private lemma partToSym_gammaPlus (x : R) (v : PartFock R) : partToSym R (gammaPlus x v) =
    symGammaPlus x (partToSym R v) := partToSym_of_strip (evOne x) _ x (gammaPlus_partKet x)
  (fun h ↦ evOne_of_stableSkewSchur x h) v
private lemma partToSym_gammaPrimePlus (x : R) (v : PartFock R) : partToSym R (gammaPrimePlus x v) =
    symGammaPrimePlus x (partToSym R v) :=
  partToSym_of_strip _ _ x (gammaPrimePlus_partKet x) (fun {μ lam} h ↦ by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_of_stableSkewSchur,
      evOne_of_stableSkewSchur x (fun _ hc ↦ YoungDiagram.mem_transpose.mpr
        (h (YoungDiagram.mem_transpose.mp hc))), YoungDiagram.card_transpose,
      YoungDiagram.card_transpose]
    simp only [← YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose]) v
private lemma symGammaPlus_of_stableEsymm (x : R) (n : ℕ) :
    symGammaPlus x (DirectSum.of _ n (stableEsymm R n)) = DirectSum.of _ n (stableEsymm R n) +
      match n with | 0 => 0 | k + 1 => x • DirectSum.of _ k (stableEsymm R k) := by
  rw [symGammaPlus, symShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    comul_of_stableEsymm, map_sum]; simp only [symShift_tmul, evOne_of_stableEsymm]; cases n with
  | zero => simp
  | succ k =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
        obtain ⟨d, hd⟩ : ∃ d, k + 1 - i = d + 2 := ⟨k - 1 - i, by
          have := Finset.mem_range.mp hi; omega⟩; rw [hd]; simp,
      zero_add, Nat.sub_self, show k + 1 - k = 1 by omega, one_smul, add_comm]
private lemma symGammaPrimePlus_of_stableEsymm (x : R) (n : ℕ) :
    symGammaPrimePlus x (DirectSum.of _ n (stableEsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n, x ^ p.2 • DirectSum.of _ p.1 (stableEsymm R p.1) := by
  rw [symGammaPrimePlus, symShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    comul_of_stableEsymm, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [symShift_tmul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_of_stableEsymm,
      evOne_of_stableHsymm]
private lemma symGammaPlus_of_stablePsum (x : R) {k : ℕ} (hk : k ≠ 0) :
    symGammaPlus x (DirectSum.of _ k (stablePsum R hk)) =
      DirectSum.of _ k (stablePsum R hk) + algebraMap R (TauCeti.SymmetricFunction R) (x ^ k) := by
  rw [symGammaPlus, symShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_of_stablePsum,
    map_add, symShift_tmul, symShift_tmul, map_one, one_smul, Algebra.algebraMap_eq_smul_one]
  simp [evOne, MvPolynomial.psum]
/-- Lowering vertex operators $\Gamma_+(x)$ and $\Gamma_+(y)$ commute pairwise. -/
theorem commute_gammaPlus (x y : R) : Commute (gammaPlus x) (gammaPlus y) :=
  partFock_lhom_ext fun lam ↦ partToSym_injective <| by
    simp only [mul_apply_eq_comp, partToSym_gammaPlus]
    exact DFunLike.congr_fun (algHom_ext (f := (symGammaPlus x).comp (symGammaPlus y))
      (g := (symGammaPlus y).comp (symGammaPlus x)) fun n ↦ by
      simp only [AlgHom.comp_apply, symGammaPlus_of_stableEsymm, map_add, map_smul]
      rcases n with _ | _ <;> [simp only [add_zero]; simp only [smul_add, smul_smul, mul_comm x y]]
      all_goals abel) (partToSym R (partKet R lam))
/-- Exact two-sided inverse identity $\Gamma_+(x) \Gamma'_+(-x) = 1$ on `PartFock R`. -/
@[simp] theorem gammaPlus_mul_gammaPrimePlus_neg (x : R) :
    gammaPlus x * gammaPrimePlus (-x) = 1 := partFock_lhom_ext fun lam ↦ partToSym_injective <| by
  rw [mul_apply_eq_comp, one_apply_eq_self, partToSym_gammaPlus, partToSym_gammaPrimePlus]
  exact DFunLike.congr_fun (algHom_ext (f := (symGammaPlus x).comp (symGammaPrimePlus (-x)))
    (g := AlgHom.id R _) fun n ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, symGammaPrimePlus_of_stableEsymm, map_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp_rw [map_smul,
        symGammaPlus_of_stableEsymm, smul_add]; rw [Finset.sum_add_distrib, Finset.sum_range_succ,
        Nat.sub_self, pow_zero, one_smul]
      conv_lhs => arg 2; rw [Finset.sum_range_succ', smul_zero, add_zero]
      rw [add_comm _ (DirectSum.of _ _ _), add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero
        fun j hj ↦ by have := Finset.mem_range.mp hj; rw [smul_smul, ← add_smul,
          show n + 1 - j = n - j + 1 by omega, show n + 1 - (j + 1) = n - j by omega, pow_succ,
          show (-x) ^ (n - j) * -x + (-x) ^ (n - j) * x = 0 by ring, zero_smul], add_zero]) _
/-- Exact two-sided inverse identity $\Gamma'_+(-x) \Gamma_+(x) = 1$. -/
@[simp] theorem gammaPrimePlus_neg_mul_gammaPlus (x : R) :
    gammaPrimePlus (-x) * gammaPlus x = 1 := partFock_lhom_ext fun lam ↦ partToSym_injective <| by
  rw [mul_apply_eq_comp, one_apply_eq_self, partToSym_gammaPrimePlus, partToSym_gammaPlus]
  exact DFunLike.congr_fun (algHom_ext (f := (symGammaPrimePlus (-x)).comp (symGammaPlus x))
    (g := AlgHom.id R _) fun n ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, symGammaPlus_of_stableEsymm, map_add, map_smul,
        symGammaPrimePlus_of_stableEsymm, symGammaPrimePlus_of_stableEsymm,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
        pow_zero, one_smul, add_comm _ (DirectSum.of _ _ _), add_assoc, Finset.smul_sum,
        ← Finset.sum_add_distrib, Finset.sum_eq_zero fun i hi ↦ by
          have := Finset.mem_range.mp hi; rw [smul_smul, ← add_smul,
            show n + 1 - i = n - i + 1 by omega, pow_succ,
            show (-x) ^ (n - i) * -x + x * (-x) ^ (n - i) = 0 by ring, zero_smul], add_zero]) _
private lemma commute_of_inv {M : Type*} [Monoid M] {a b b' : M}
    (h1 : b * b' = 1) (h2 : b' * b = 1) (hc : Commute a b) : Commute a b' := show a * b' = b' * a by
  rw [← one_mul (a * b'), ← h2, mul_assoc, ← mul_assoc b, hc.symm.eq, mul_assoc a, h1, mul_one]
/-- Lowering vertex operators $\Gamma_+(x)$ and $\Gamma'_+(y)$ commute pairwise. -/
theorem commute_gammaPlus_gammaPrimePlus (x y : R) : Commute (gammaPlus x) (gammaPrimePlus y) :=
  commute_of_inv (by simpa using gammaPlus_mul_gammaPrimePlus_neg (-y))
    (by simpa using gammaPrimePlus_neg_mul_gammaPlus (-y)) (commute_gammaPlus x (-y))
/-- All same-sign commutativity laws among $\Gamma_\pm$ and $\Gamma'_\pm$. -/
theorem commute_gamma_same_sign (x y : R) :
    Commute (gammaPlus x) (gammaPlus y) ∧ Commute (gammaMinus x) (gammaMinus y) ∧
    Commute (gammaPlus x) (gammaPrimePlus y) ∧ Commute (gammaPrimePlus x) (gammaPrimePlus y) ∧
    Commute (gammaPrimeMinus x) (gammaPrimeMinus y) ∧
    Commute (gammaMinus x) (gammaPrimeMinus y) :=
  have hpp := (commute_of_inv (by simpa using gammaPlus_mul_gammaPrimePlus_neg (-x))
    (by simpa using gammaPrimePlus_neg_mul_gammaPlus (-x))
    (commute_gammaPlus_gammaPrimePlus (-x) y).symm).symm
  ⟨commute_gammaPlus x y, commute_dualEnd (commute_gammaPlus x y), commute_gammaPlus_gammaPrimePlus
    x y, hpp, commute_dualEnd hpp, commute_dualEnd (commute_gammaPlus_gammaPrimePlus x y)⟩
/-- Exact two-sided inverse identity $\Gamma_-(x) \Gamma'_-(-x) = 1$ on `CompPartFock R`. -/
@[simp] theorem gammaMinus_mul_gammaPrimeMinus_neg (x : R) :
    gammaMinus x * gammaPrimeMinus (-x) = 1 := by
  rw [gammaMinus, gammaPrimeMinus, ← dualEnd_mul, gammaPrimePlus_neg_mul_gammaPlus, dualEnd_one]
/-- Exact two-sided inverse identity $\Gamma'_-(-x) \Gamma_-(x) = 1$ on `CompPartFock R`. -/
@[simp] theorem gammaPrimeMinus_neg_mul_gammaMinus (x : R) :
    gammaPrimeMinus (-x) * gammaMinus x = 1 := by
  rw [gammaPrimeMinus, gammaMinus, ← dualEnd_mul, gammaPlus_mul_gammaPrimePlus_neg, dualEnd_one]
private lemma partToSym_partVacuum : partToSym R (partVacuum R) = 1 := by
  rw [partVacuum, partToSym_partKet]; exact ext_specialization fun _ ↦ by
    rw [specialization_of, map_one, TauCeti.coe_stableSymmetricProj_stableSchur,
      TauCeti.schurPoly_fin_shapePartition, TauCeti.diagramSchurPoly_bot]
section FactorizationsQ
variable [Algebra ℚ R]
/-- Exact identity $E_+(x) = \Gamma_+(-x) \Gamma_+(x)$ on `PartFock R`. -/
theorem opEPlus_eq_gammaPlus_neg_mul_gammaPlus (x : R) :
    opEPlus x = gammaPlus (-x) * gammaPlus x := by
  classical
  let c (j : ℕ+) : R := if Even (j : ℕ) then 2 * x ^ (j : ℕ) else 0
  have hFub (s : Finset ℕ) (f : ℕ → R) (A : ℕ → PartEnd R) (T : PartEnd R) (lam : YoungDiagram)
      (j : ℕ+) (hT : ∀ μ, μ.card = lam.card + j →
        T (partKet R μ) = ∑ i ∈ s, f i • A i (partKet R μ)) :
      T (alphaNeg R j (partKet R lam)) = ∑ i ∈ s, f i • (A i * alphaNeg R j) (partKet R lam) := by
    rw [alphaNeg_partKet, map_sum, Finset.sum_congr rfl fun μ _ ↦ by
      rw [map_smul, hT μ.1 μ.2.2, Finset.smul_sum], Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [smul_comm ((-1 : R) ^ _), ← Finset.smul_sum,
      mul_apply_eq_comp, alphaNeg_partKet, map_sum, map_smul]
  have hlog_comm (j : ℕ+) : logEPlus x * alphaNeg R j = alphaNeg R j * logEPlus x + c j • 1 :=
    partFock_lhom_ext fun lam ↦ sub_eq_iff_eq_add'.mp <| by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
        hFub (Finset.Icc 1 (lam.card + j)) (fun k ↦ algebraMap ℚ R (k : ℚ)⁻¹ * x ^ (2 * k))
          (fun k ↦ alphaPos R (2 * k)) (logEPlus x) lam j fun μ hμ ↦
            logEPlus_partKet_eq_sum_Icc x μ (N := lam.card + j) (by omega),
        logEPlus_partKet_eq_sum_Icc x lam (N := lam.card + j) (by omega), map_sum,
        Finset.sum_congr rfl fun _ _ ↦ map_smul (alphaNeg R j) _ _, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub, ← mul_apply_eq_comp (alphaNeg R j), ← LinearMap.sub_apply]
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [← Ring.lie_def,
        lie_alphaPos_alphaNeg (by have := (Finset.mem_Icc.mp hk).1; omega) j.pos]]
      by_cases hev : Even (j : ℕ)
      · obtain ⟨k, hk⟩ := hev; have hkpos : 0 < k := by have := j.pos; omega
        rw [Finset.sum_eq_single k (fun r _ hne ↦ by rw [ite_eq_right (by omega),
            LinearMap.zero_apply, smul_zero]) (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨by omega,
            by omega⟩) hn), ite_eq_left (by omega), LinearMap.smul_apply, one_apply_eq_self,
          smul_smul]; congr 1; dsimp only [c]; rw [ite_eq_left ⟨k, hk⟩, Nat.cast_mul,
          Nat.cast_ofNat, show 2 * k = (j : ℕ) by omega, show algebraMap ℚ R (k : ℚ)⁻¹ * x ^ (j : ℕ)
            * (2 * (k : R)) = (algebraMap ℚ R (k : ℚ)⁻¹ * (k : R)) * (2 * x ^ (j : ℕ)) by ring,
          show algebraMap ℚ R (k : ℚ)⁻¹ * (k : R) = 1 by rw [← map_natCast (algebraMap ℚ R),
            ← map_mul, inv_mul_cancel₀ (by positivity), map_one], one_mul]
      · dsimp only [c]; rw [ite_eq_right hev, zero_smul]; exact Finset.sum_eq_zero fun r _ ↦ by
          rw [ite_eq_right fun e ↦ hev ⟨r, by omega⟩, LinearMap.zero_apply, smul_zero]
  have hpow_comm (j : ℕ+) : ∀ m : ℕ, (logEPlus x ^ m) * alphaNeg R j =
      alphaNeg R j * (logEPlus x ^ m) +
        match m with | 0 => 0 | r + 1 => ((r + 1 : ℕ) : R) • c j • (logEPlus x ^ r) :=
    Nat.rec (by simp) fun m ih ↦ by
      rw [pow_succ', mul_assoc, ih, mul_add, ← mul_assoc, hlog_comm j, add_mul, mul_assoc,
        smul_mul_assoc, one_mul, ← pow_succ']; cases m with
      | zero => simp
      | succ r =>
        dsimp only; rw [mul_smul_comm, mul_smul_comm, ← pow_succ', add_assoc,
          smul_comm ((r + 1 : ℕ) : R), ← smul_add, smul_comm ((r + 1 + 1 : ℕ) : R)]; congr 2
        rw [show ((r + 1 + 1 : ℕ) : R) = 1 + ((r + 1 : ℕ) : R) by push_cast; ring, add_smul,
          one_smul]
  have hopE_comm (j : ℕ+) : opEPlus x * alphaNeg R j =
      alphaNeg R j * opEPlus x + c j • opEPlus x := partFock_lhom_ext fun lam ↦ by
    rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      hFub (Finset.range ((lam.card + j) / 2 + 2)) (fun m ↦ algebraMap ℚ R (m.factorial : ℚ)⁻¹)
        (fun m ↦ logEPlus x ^ m) (opEPlus x) lam j fun μ hμ ↦
          opEPlus_partKet_eq_sum_range x μ (M := (lam.card + j) / 2 + 1) (by omega)]
    simp_rw [hpow_comm j, LinearMap.add_apply, smul_add, Finset.sum_add_distrib]; congr 1
    · rw [opEPlus_partKet_eq_sum_range x lam (M := (lam.card + j) / 2 + 1) (by omega), map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul]; rfl
    · rw [Finset.sum_range_succ', LinearMap.zero_apply, smul_zero, add_zero,
        opEPlus_partKet_eq_sum_range x lam (M := (lam.card + j) / 2) (by omega), Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [LinearMap.smul_apply]; rw [smul_smul, smul_comm _ (c j)]; congr 2
        rw [← map_natCast (algebraMap ℚ R) (r + 1), ← map_mul]; congr 1
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
        field_simp [show ((r + 1 : ℕ) : ℚ) ≠ 0 by positivity]
  have hG_comm (j : ℕ+) : (gammaPlus (-x) * gammaPlus x) * alphaNeg R j =
      alphaNeg R j * (gammaPlus (-x) * gammaPlus x) + c j • (gammaPlus (-x) * gammaPlus x) :=
    partFock_lhom_ext fun lam ↦ partToSym_injective <| by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp]
      rw [map_add, map_smul, partToSym_gammaPlus, partToSym_gammaPlus, partToSym_alphaNeg,
        partToSym_alphaNeg, partToSym_gammaPlus, partToSym_gammaPlus, psumMulOp_apply,
        psumMulOp_apply, map_mul, map_mul, symGammaPlus_of_stablePsum x j.ne_zero, map_add,
        symGammaPlus_of_stablePsum (-x) j.ne_zero, AlgHom.commutes, add_assoc, ← map_add, add_mul,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      congr 2; dsimp only [c]; rcases Nat.even_or_odd (j : ℕ) with hj | hj <;>
        [rw [ite_eq_left hj, hj.neg_pow, two_mul];
         rw [ite_eq_right (Nat.not_even_iff_odd.mpr hj), hj.neg_pow, neg_add_cancel]]
  have hmain : ∀ (p : MvPolynomial ℕ+ R) (w : PartFock R), partToSym R w = psumAlgEquiv R p →
      opEPlus x w = (gammaPlus (-x) * gammaPlus x) w := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro w hw; have hg (y : R) : gammaPlus y (partVacuum R) = partVacuum R :=
        partToSym_injective (by rw [partToSym_gammaPlus, partToSym_partVacuum, map_one])
      rw [show w = a • partVacuum R from partToSym_injective (by rw [hw, map_smul,
        partToSym_partVacuum, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
        Algebra.algebraMap_eq_smul_one]), map_smul, map_smul, opEPlus_vacuum, mul_apply_eq_comp,
        hg, hg]
    | add p q hp hq =>
      intro w hw; obtain ⟨u, hu⟩ := partToSym_surjective (psumAlgEquiv R p)
      obtain ⟨v, hv⟩ := partToSym_surjective (psumAlgEquiv R q)
      rw [show w = u + v from partToSym_injective (by rw [hw, map_add, map_add, hu, hv]),
        map_add, map_add, hp u hu, hq v hv]
    | mul_X p j ih =>
      intro w hw; obtain ⟨u, hu⟩ := partToSym_surjective (psumAlgEquiv R p)
      rw [show w = alphaNeg R j u from partToSym_injective (by rw [hw, map_mul, ← hu,
        psumAlgEquiv_X, partToSym_alphaNeg, psumMulOp_apply, mul_comm]), ← mul_apply_eq_comp,
        hopE_comm, ← mul_apply_eq_comp, hG_comm]
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, ih u hu]
  exact partFock_lhom_ext fun lam ↦
    let ⟨p, hp⟩ := (psumAlgEquiv R).surjective (partToSym R (partKet R lam)); hmain p _ hp.symm
/-- Factorization $\Gamma_+(x) = \Gamma'_+(x) E_+(x)$ on `PartFock R`. -/
theorem gammaPlus_eq_gammaPrimePlus_mul_opEPlus (x : R) :
    gammaPlus x = gammaPrimePlus x * opEPlus x := by
  rw [opEPlus_eq_gammaPlus_neg_mul_gammaPlus, ← mul_assoc,
    show gammaPrimePlus x * gammaPlus (-x) = 1 by simpa using gammaPrimePlus_neg_mul_gammaPlus (-x),
    one_mul]
/-- Factorization $\Gamma_-(x) = \Gamma'_-(x) E_-(x)$ on `CompPartFock R`. -/
theorem gammaMinus_eq_gammaPrimeMinus_mul_opEMinus (x : R) :
    gammaMinus x = gammaPrimeMinus x * opEMinus x := show dualEnd _ = dualEnd _ * dualEnd _ by
  rw [← dualEnd_mul, opEPlus_eq_gammaPlus_neg_mul_gammaPlus, mul_assoc,
    (commute_gammaPlus_gammaPrimePlus x x).eq, ← mul_assoc,
    show gammaPlus (-x) * gammaPrimePlus x = 1 by simpa using gammaPlus_mul_gammaPrimePlus_neg (-x),
    one_mul]
/-- Exact identity $E_-(x) = \Gamma_-(-x) \Gamma_-(x)$ on `CompPartFock R`. -/
theorem opEMinus_eq_gammaMinus_neg_mul_gammaMinus (x : R) :
    opEMinus x = gammaMinus (-x) * gammaMinus x := show dualEnd _ = dualEnd _ * dualEnd _ by
  rw [← dualEnd_mul, (commute_gammaPlus x (-x)).eq, opEPlus_eq_gammaPlus_neg_mul_gammaPlus]
/-- Same-sign commutativity and Lie brackets for $E_\pm$ with $\Gamma_\pm, \Gamma'_\pm, E_\pm$
(Lemma 2.6). -/
theorem lemma2_6_same_sign_commute (x y : R) :
    Commute (opEPlus x) (gammaPlus y) ∧ Commute (opEMinus x) (gammaMinus y) ∧
    Commute (opEPlus x) (gammaPrimePlus y) ∧ Commute (opEMinus x) (gammaPrimeMinus y) ∧
    Commute (opEPlus x) (opEPlus y) ∧ Commute (opEMinus x) (opEMinus y) ∧
    ⁅opEPlus x, gammaPlus y⁆ = 0 ∧ ⁅opEMinus x, gammaMinus y⁆ = 0 ∧
    ⁅opEPlus x, gammaPrimePlus y⁆ = 0 ∧ ⁅opEMinus x, gammaPrimeMinus y⁆ = 0 := by
  have h1 := opEPlus_eq_gammaPlus_neg_mul_gammaPlus x ▸
    (commute_gammaPlus (-x) y).mul_left (commute_gammaPlus x y)
  have h2 := opEPlus_eq_gammaPlus_neg_mul_gammaPlus x ▸
    (commute_gammaPlus_gammaPrimePlus (-x) y).mul_left (commute_gammaPlus_gammaPrimePlus x y)
  have h3 := opEPlus_eq_gammaPlus_neg_mul_gammaPlus y ▸ (opEPlus_eq_gammaPlus_neg_mul_gammaPlus x ▸
    (commute_gammaPlus (-x) (-y)).mul_left (commute_gammaPlus x (-y))).mul_right h1
  exact ⟨h1, commute_dualEnd h1, h2, commute_dualEnd h2, h3, commute_dualEnd h3,
    sub_eq_zero.mpr h1.eq, sub_eq_zero.mpr (commute_dualEnd h1).eq,
    sub_eq_zero.mpr h2.eq, sub_eq_zero.mpr (commute_dualEnd h2).eq⟩
end FactorizationsQ
end BialgebraAndFactorizations
/-! ### 6. Completed formal-series lowering operators, weight-graded kets, and exchange laws -/
/-- The finite set of all Young diagrams of cardinality at most `N`. -/
def youngDiagramsLeCard (N : ℕ) : Finset YoungDiagram := (Finset.range (N + 1)).biUnion fun n ↦
  (Finset.univ : Finset n.Partition).image YoungDiagram.ofPartition
/-- Membership characterization of `youngDiagramsLeCard`. -/
@[simp] lemma mem_youngDiagramsLeCard {N : ℕ} {lam : YoungDiagram} :
    lam ∈ youngDiagramsLeCard N ↔ lam.card ≤ N := by
  simp only [youngDiagramsLeCard, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, _, _, hp⟩ ↦ by rw [← hp, YoungDiagram.card_ofPartition]; omega,
    fun hle ↦ ⟨lam.card, by omega, lam.toPartition rfl, YoungDiagram.ofPartition_toPartition rfl⟩⟩
section CompletedLowering
variable {σ : Type*}
/-- Formally convergent lowering operator predicate on `PartFock (MvPowerSeries σ ℚ)`. -/
def IsFormalLowering (L : PartEnd (MvPowerSeries σ ℚ)) : Prop := ∀ lam μ : YoungDiagram,
  (L (partKet (MvPowerSeries σ ℚ) lam) μ ≠ 0 → μ ≤ lam) ∧
  ∀ d : σ →₀ ℕ, d.degree < lam.card - μ.card → coeff d (L (partKet (MvPowerSeries σ ℚ) lam) μ) = 0
/-- Weight-graded completed ket predicate: `coeff d (Ψ lam) = 0` for `d.degree < lam.card`. -/
def IsWeightGradedKet (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : Prop :=
  ∀ (lam : YoungDiagram) (d : σ →₀ ℕ), d.degree < lam.card → coeff d (Ψ lam) = 0
/-- Coefficientwise action of a lowering operator `L` on a completed ket `Ψ`. -/
noncomputable def evalLoweringFn (L : PartEnd (MvPowerSeries σ ℚ))
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : CompPartFock (MvPowerSeries σ ℚ) := fun μ d ↦
  ∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree), coeff d (L (partKet _ lam) μ * Ψ lam)
private lemma coeff_mul_eq_zero_of_lt {f g : MvPowerSeries σ ℚ} {d : σ →₀ ℕ} {a b : ℕ}
    (hab : d.degree < a + b) (hf : ∀ r : σ →₀ ℕ, r.degree < a → coeff r f = 0)
    (hg : ∀ r : σ →₀ ℕ, r.degree < b → coeff r g = 0) : coeff d (f * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]; exact Finset.sum_eq_zero fun p hp ↦ by
    have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
    by_cases h : p.1.degree < a <;> [rw [hf p.1 h, zero_mul]; rw [hg p.2 (by omega), mul_zero]]
private lemma evalLoweringFn_eq_sum {L : PartEnd (MvPowerSeries σ ℚ)}
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hconv : IsFormalLowering L ∨ IsWeightGradedKet Ψ)
    (μ : YoungDiagram) (d : σ →₀ ℕ) {N : ℕ} (hN : μ.card + d.degree ≤ N) :
    coeff d (evalLoweringFn L Ψ μ) = ∑ lam ∈ youngDiagramsLeCard N,
      coeff d (L (partKet (MvPowerSeries σ ℚ) lam) μ * Ψ lam) :=
  Finset.sum_subset (fun _ h ↦ mem_youngDiagramsLeCard.mpr
    ((mem_youngDiagramsLeCard.mp h).trans hN)) fun lam _ hn ↦ by
      have := not_le.mp (mt mem_youngDiagramsLeCard.mpr hn); rcases hconv with hL | hΨ
      · exact coeff_mul_eq_zero_of_lt (a := lam.card - μ.card) (b := 0) (by omega)
          (hL lam μ).2 fun _ h ↦ by omega
      · exact coeff_mul_eq_zero_of_lt (a := 0) (b := lam.card) (by omega)
          (fun _ h ↦ by omega) (hΨ lam)
/-- Scalar linearity of `evalLoweringFn` under formal convergence or weight-grading. -/
lemma evalLoweringFn_smul {L : PartEnd (MvPowerSeries σ ℚ)} {Ψ : CompPartFock (MvPowerSeries σ ℚ)}
    (hconv : IsFormalLowering L ∨ IsWeightGradedKet Ψ) (c : MvPowerSeries σ ℚ) :
    evalLoweringFn L (c • Ψ) = c • evalLoweringFn L Ψ := by
  classical
  funext μ; ext d; change (∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
    coeff d (L (partKet _ lam) μ * (c * Ψ lam))) = coeff d (c * evalLoweringFn L Ψ μ)
  rw [MvPowerSeries.coeff_mul]; simp_rw [mul_left_comm (L (partKet _ _) μ) c (Ψ _)]
  rw [Finset.sum_congr rfl fun _ _ ↦ MvPowerSeries.coeff_mul _ _ _, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p hp ↦ by
    have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
    rw [← Finset.mul_sum]; exact congrArg _ (evalLoweringFn_eq_sum hconv μ p.2 (by omega)).symm
/-- `evalLoweringFn` of any diagonal operator on `PartFock` acts pointwise by its weights. -/
lemma evalLoweringFn_diag {L : PartEnd (MvPowerSeries σ ℚ)}
    (w : YoungDiagram → MvPowerSeries σ ℚ) (hL : ∀ lam, L (partKet _ lam) = w lam • partKet _ lam)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : evalLoweringFn L Ψ = fun μ ↦ w μ * Ψ μ := by
  classical
  funext μ; ext d; change (∑ lam ∈ youngDiagramsLeCard _, coeff d (L (partKet _ lam) μ * Ψ lam)) = _
  simp_rw [hL, Finsupp.smul_apply, smul_eq_mul, partKet, Finsupp.single_apply]
  rw [Finset.sum_eq_single μ (fun _ _ hne ↦ by rw [ite_eq_right hne, mul_zero, zero_mul, map_zero])
    (fun hn ↦ absurd (mem_youngDiagramsLeCard.mpr (by omega)) hn), ite_eq_left rfl, mul_one]
/-- `evalLoweringFn 1 = id` on `CompPartFock (MvPowerSeries σ ℚ)`. -/
@[simp] lemma evalLoweringFn_one (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    evalLoweringFn (1 : PartEnd (MvPowerSeries σ ℚ)) Ψ = Ψ := by
  simpa using evalLoweringFn_diag (fun _ ↦ 1) (fun _ ↦ by simp) Ψ
/-- `evalLoweringFn` of `weightOp q` coincides with `compWeightOp q`. -/
@[simp] lemma evalLoweringFn_weightOp (q : MvPowerSeries σ ℚ) (Ψ) :
    evalLoweringFn (weightOp q) Ψ = compWeightOp q Ψ :=
  (evalLoweringFn_diag _ (weightOp_partKet q) Ψ).trans <|
    funext fun _ ↦ (compWeightOp_apply ..).symm
/-- `evalLoweringFn` of `checkerWeightOp q1 q2` coincides with `compCheckerWeightOp q1 q2`. -/
@[simp] lemma evalLoweringFn_checkerWeightOp (q1 q2 : MvPowerSeries σ ℚ) (Ψ) :
    evalLoweringFn (checkerWeightOp q1 q2) Ψ = compCheckerWeightOp q1 q2 Ψ :=
  (evalLoweringFn_diag _ (checkerWeightOp_partKet q1 q2) Ψ).trans <|
    funext fun _ ↦ (compCheckerWeightOp_apply ..).symm
/-- Completed operator `compLowering L hL` on `CompPartFock (MvPowerSeries σ ℚ)`. -/
noncomputable def compLowering (L : PartEnd (MvPowerSeries σ ℚ)) (hL : IsFormalLowering L) :
    CompEnd (MvPowerSeries σ ℚ) where
  toFun := evalLoweringFn L; map_smul' c _ := evalLoweringFn_smul (Or.inl hL) c
  map_add' Ψ₁ Ψ₂ := funext fun μ ↦ MvPowerSeries.ext fun d ↦ by
    change (∑ lam ∈ youngDiagramsLeCard _, coeff d (L (partKet _ lam) μ * (Ψ₁ lam + Ψ₂ lam))) = _
    simp_rw [mul_add, map_add, Finset.sum_add_distrib]; rfl
private lemma coeff_pow_eq_zero_of_lt {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) :
    ∀ {n : ℕ} {d : σ →₀ ℕ}, d.degree < n → coeff d (x ^ n) = 0
  | 0, _, hd => by omega
  | n + 1, _, hd => by
    rw [pow_succ']; exact coeff_mul_eq_zero_of_lt (a := 1) (b := n) (by omega)
      (fun r hr ↦ by rw [(Finsupp.degree_eq_zero_iff r).mp (by omega),
        MvPowerSeries.coeff_zero_eq_constantCoeff, hx]) fun _ ↦ coeff_pow_eq_zero_of_lt hx
private lemma isFormalLowering_mul {A B : PartEnd (MvPowerSeries σ ℚ)}
    (hA : IsFormalLowering A) (hB : IsFormalLowering B) : IsFormalLowering (A * B) := fun lam μ ↦ by
  classical
  refine ⟨fun hne ↦ ?_, fun d hd ↦ ?_⟩
  · rw [mul_apply_eq_comp, partFock_eq_sum_support (B (partKet _ lam)), map_sum,
      Finsupp.finsetSum_apply] at hne
    obtain ⟨η, hη, hηne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [map_smul, Finsupp.smul_apply] at hηne; exact ((hA η μ).1 (right_ne_zero_of_mul hηne)).trans
      ((hB lam η).1 (Finsupp.mem_support_iff.mp hη))
  · rw [mul_apply_eq_comp, partFock_eq_sum_support (B (partKet _ lam)), map_sum,
      Finsupp.finsetSum_apply, map_sum]; exact Finset.sum_eq_zero fun η hη ↦ by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have := card_le_of_le ((hB lam η).1 (Finsupp.mem_support_iff.mp hη))
      exact coeff_mul_eq_zero_of_lt (a := lam.card - η.card) (b := η.card - μ.card) (by omega)
        (hB lam η).2 (hA η μ).2
private lemma isFormalLowering_of_strip {L : PartEnd (MvPowerSeries σ ℚ)}
    {P : YoungDiagram → YoungDiagram → Prop} [∀ l m, Decidable (P l m)]
    (hP : ∀ l m, P l m → m ≤ l) {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0)
    (hL : ∀ l m, L (partKet _ l) m = if P l m then x ^ (l.card - m.card) else 0) :
    IsFormalLowering L := fun l m ↦
  ⟨fun h ↦ by rw [hL] at h; split_ifs at h with hp; exacts [hP l m hp, absurd rfl h],
    fun _ hd ↦ by rw [hL]; split_ifs <;> [exact coeff_pow_eq_zero_of_lt hx hd; simp]⟩
/-- `gammaPlus x` is formally convergent whenever `constantCoeff x = 0`. -/
lemma isFormalLowering_gammaPlus {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) :
    IsFormalLowering (gammaPlus x) :=
  isFormalLowering_of_strip (fun _ _ h ↦ h.le) hx (gammaPlus_partKet_apply x)
/-- `gammaPrimePlus x` is formally convergent whenever `constantCoeff x = 0`. -/
lemma isFormalLowering_gammaPrimePlus {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) :
    IsFormalLowering (gammaPrimePlus x) :=
  isFormalLowering_of_strip (fun _ _ h ↦ h.le) hx (gammaPrimePlus_partKet_apply x)
/-- `opEPlus x` is formally convergent whenever `constantCoeff x = 0`. -/
lemma isFormalLowering_opEPlus {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) :
    IsFormalLowering (opEPlus x) := opEPlus_eq_gammaPlus_neg_mul_gammaPlus x ▸
  isFormalLowering_mul (isFormalLowering_gammaPlus (by simp [hx])) (isFormalLowering_gammaPlus hx)
/-- Completed lowering operator $\Gamma_+(x)$ on `CompPartFock (MvPowerSeries σ ℚ)`. -/
noncomputable def compGammaPlus {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) :
    CompEnd (MvPowerSeries σ ℚ) := compLowering (gammaPlus x) (isFormalLowering_gammaPlus hx)
/-- Completed lowering operator $\Gamma'_+(x)$ on `CompPartFock (MvPowerSeries σ ℚ)`. -/
noncomputable def compGammaPrimePlus {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) :
    CompEnd (MvPowerSeries σ ℚ) :=
  compLowering (gammaPrimePlus x) (isFormalLowering_gammaPrimePlus hx)
/-- Completed lowering operator $E_+(x)$ on `CompPartFock (MvPowerSeries σ ℚ)`. -/
noncomputable def compOpEPlus {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) :
    CompEnd (MvPowerSeries σ ℚ) := compLowering (opEPlus x) (isFormalLowering_opEPlus hx)
/-- `compVacuum` is weight-graded. -/
lemma isWeightGradedKet_compVacuum : IsWeightGradedKet (compVacuum (MvPowerSeries σ ℚ)) :=
  fun _ _ hd ↦ by
    rw [compVacuum, compKet_apply]; split_ifs with h
    · subst h; simp [YoungDiagram.card] at hd
    · exact map_zero _
/-- Pointwise diagonal scaling preserves `IsWeightGradedKet`. -/
lemma isWeightGradedKet_mul_left (w : YoungDiagram → MvPowerSeries σ ℚ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (fun lam ↦ w lam * Ψ lam) := fun lam _ hd ↦
  coeff_mul_eq_zero_of_lt (a := 0) (b := lam.card) (by omega) (fun _ h ↦ by omega) (hΨ lam)
/-- `compWeightOp q` produces a weight-graded ket when `constantCoeff q = 0`. -/
lemma isWeightGradedKet_compWeightOp_of_zero {q : MvPowerSeries σ ℚ} (hq : constantCoeff q = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : IsWeightGradedKet (compWeightOp q Ψ) := fun l _ hd ↦ by
  rw [compWeightOp_apply]; exact coeff_mul_eq_zero_of_lt (a := l.card) (b := 0) (by omega)
    (fun _ ↦ coeff_pow_eq_zero_of_lt hq) fun _ h ↦ by omega
/-- `compCheckerWeightOp q1 q2` produces a weight-graded ket when both constant coeffs vanish. -/
lemma isWeightGradedKet_compCheckerWeightOp_of_zero {q1 q2 : MvPowerSeries σ ℚ}
    (hq1 : constantCoeff q1 = 0) (hq2 : constantCoeff q2 = 0) (Ψ) :
    IsWeightGradedKet (compCheckerWeightOp q1 q2 Ψ) := fun lam _ hd ↦ by
  rw [compCheckerWeightOp_apply]; exact coeff_mul_eq_zero_of_lt (a := lam.card) (b := 0) (by omega)
    (fun _ _ ↦ coeff_mul_eq_zero_of_lt (a := evenParityCount lam) (b := oddParityCount lam)
      (by have := evenParityCount_add_oddParityCount lam; omega)
      (fun _ ↦ coeff_pow_eq_zero_of_lt hq1) fun _ ↦ coeff_pow_eq_zero_of_lt hq2) fun _ h ↦ by omega
/-- `evalLoweringFn L` preserves `IsWeightGradedKet` whenever `L` is lower-triangular. -/
lemma isWeightGradedKet_evalLoweringFn {L : PartEnd (MvPowerSeries σ ℚ)}
    (hL : ∀ lam μ, L (partKet (MvPowerSeries σ ℚ) lam) μ ≠ 0 → μ ≤ lam)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (evalLoweringFn L Ψ) := fun μ _ hd ↦ Finset.sum_eq_zero fun lam _ ↦ by
  by_cases h0 : L (partKet _ lam) μ = 0
  · rw [h0, zero_mul, map_zero]
  · have := card_le_of_le (hL lam μ h0)
    exact coeff_mul_eq_zero_of_lt (a := 0) (b := lam.card) (by omega) (fun _ h ↦ by omega) (hΨ lam)
/-- `dualEnd C` preserves `IsWeightGradedKet` whenever `C` is formally convergent. -/
lemma isWeightGradedKet_dualEnd_of_formal {C : PartEnd (MvPowerSeries σ ℚ)}
    (hC : IsFormalLowering C) {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (dualEnd C Ψ) := fun lam _ hdeg ↦ by
  rw [dualEnd_apply, partFock_eq_sum_support (C (partKet _ lam)), map_sum, LinearMap.sum_apply,
    map_sum]; exact Finset.sum_eq_zero fun η hη ↦ by
    rw [map_smul, LinearMap.smul_apply, compPair_partKet, smul_eq_mul]
    have := card_le_of_le ((hC lam η).1 (Finsupp.mem_support_iff.mp hη))
    exact coeff_mul_eq_zero_of_lt (a := lam.card - η.card) (b := η.card) (by omega)
      (hC lam η).2 (hΨ η)
/-- `gammaMinus y`, `gammaPrimeMinus y`, and `opEMinus y` preserve `IsWeightGradedKet`. -/
lemma isWeightGradedKet_raising_ops {y : MvPowerSeries σ ℚ} (hy : constantCoeff y = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (gammaMinus y Ψ) ∧ IsWeightGradedKet (gammaPrimeMinus y Ψ) ∧
    IsWeightGradedKet (opEMinus y Ψ) :=
  ⟨isWeightGradedKet_dualEnd_of_formal (isFormalLowering_gammaPlus hy) hΨ,
   isWeightGradedKet_dualEnd_of_formal (isFormalLowering_gammaPrimePlus hy) hΨ,
   isWeightGradedKet_dualEnd_of_formal (isFormalLowering_opEPlus hy) hΨ⟩
/-- Multiplicativity of `evalLoweringFn` for lower-triangular operators. -/
theorem evalLoweringFn_mul {A B : PartEnd (MvPowerSeries σ ℚ)} {Ψ}
    (hA_le : ∀ lam μ, A (partKet (MvPowerSeries σ ℚ) lam) μ ≠ 0 → μ ≤ lam)
    (hB_le : ∀ lam μ, B (partKet (MvPowerSeries σ ℚ) lam) μ ≠ 0 → μ ≤ lam)
    (hconv : (IsFormalLowering A ∧ IsFormalLowering B) ∨ IsWeightGradedKet Ψ) :
    evalLoweringFn (A * B) Ψ = evalLoweringFn A (evalLoweringFn B Ψ) := by
  classical
  funext μ; ext d
  rw [evalLoweringFn_eq_sum (hconv.imp (fun ⟨hA, hB⟩ ↦ isFormalLowering_mul hA hB) id) μ d le_rfl,
    evalLoweringFn_eq_sum (hconv.imp And.left (isWeightGradedKet_evalLoweringFn hB_le)) μ d le_rfl,
    Finset.sum_congr rfl fun lam hlam ↦ by
      rw [show (A * B) (partKet _ lam) μ = ∑ η ∈ youngDiagramsLeCard (μ.card + d.degree),
          B (partKet _ lam) η * A (partKet _ η) μ by
        rw [mul_apply_eq_comp]; conv_lhs =>
          rw [partFock_eq_sum_support (B (partKet _ lam)), map_sum, Finsupp.finsetSum_apply]
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact Finset.sum_subset (fun η hη ↦ mem_youngDiagramsLeCard.mpr <| (card_le_of_le
          (hB_le lam η (Finsupp.mem_support_iff.mp hη))).trans (mem_youngDiagramsLeCard.mp hlam))
          fun _ _ hn ↦ by rw [Finsupp.notMem_support_iff.mp hn, zero_mul], Finset.sum_mul, map_sum],
    Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ ↦ ?_; rw [MvPowerSeries.coeff_mul]
  simp_rw [show ∀ lam, B (partKet _ lam) η * A (partKet _ η) μ * Ψ lam =
    A (partKet _ η) μ * (B (partKet _ lam) η * Ψ lam) by intro; ring]
  rw [Finset.sum_congr rfl fun _ _ ↦ MvPowerSeries.coeff_mul _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [← Finset.mul_sum]
  by_cases hA0 : coeff p.1 (A (partKet _ η) μ) = 0; · rw [hA0, zero_mul, zero_mul]
  have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
  have := card_le_of_le (hA_le η μ fun h0 ↦ hA0 (by rw [h0, map_zero])); congr 1
  rcases hconv with ⟨hA, hB⟩ | hΨ
  · have := not_lt.mp fun hlt ↦ hA0 ((hA η μ).2 p.1 hlt)
    exact (evalLoweringFn_eq_sum (Or.inl hB) η p.2 (by omega)).symm
  · have hcut (N : ℕ) (hN : p.2.degree ≤ N) : (∑ lam ∈ youngDiagramsLeCard N,
        coeff p.2 (B (partKet _ lam) η * Ψ lam)) = ∑ lam ∈ youngDiagramsLeCard p.2.degree,
          coeff p.2 (B (partKet _ lam) η * Ψ lam) := (Finset.sum_subset (fun _ hl ↦
        mem_youngDiagramsLeCard.mpr ((mem_youngDiagramsLeCard.mp hl).trans hN)) fun lam _ hn ↦
        coeff_mul_eq_zero_of_lt (a := 0) (b := lam.card) (by
          have := not_le.mp (mt mem_youngDiagramsLeCard.mpr hn); omega)
          (fun _ h ↦ by omega) (hΨ lam)).symm
    rw [evalLoweringFn_eq_sum (Or.inr hΨ) η p.2 le_rfl, hcut (μ.card + d.degree) (by omega),
      hcut (η.card + p.2.degree) (by omega)]
/-- `compLowering A hA * compLowering B hB = 1` whenever `A * B = 1`. -/
lemma compLowering_mul_eq_one {A B : PartEnd (MvPowerSeries σ ℚ)} (hA : IsFormalLowering A)
    (hB : IsFormalLowering B) (hAB : A * B = 1) : compLowering A hA * compLowering B hB = 1 :=
  LinearMap.ext fun Ψ ↦ show evalLoweringFn A (evalLoweringFn B Ψ) = Ψ by
    rw [← evalLoweringFn_mul (fun l m ↦ (hA l m).1) (fun l m ↦ (hB l m).1) (Or.inl ⟨hA, hB⟩),
      hAB, evalLoweringFn_one]
private lemma card_le_of_interlacedBy_of_isVerticalStrip {lam μ η : YoungDiagram}
    (h1 : lam.InterlacedBy μ) (h2 : lam.IsVerticalStrip η) : lam.card ≤ μ.card + η.card + 1 := by
  let img := μ.cells.image fun c : ℕ × ℕ ↦ (c.1 + 1, c.2)
  have h0 : lam.cells.card ≤ (img ∪ η.cells ∪ {(0, η.rowLen 0)}).card :=
    Finset.card_le_card fun ⟨i, j⟩ hij ↦ by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, YoungDiagram.mem_cells,
        img]; rcases eq_zero_or_pos i with rfl | hi
      · have := YoungDiagram.mem_iff_lt_rowLen.mp hij; have := h2.rowLen_le_succ 0
        by_cases hj : j < η.rowLen 0 <;>
          [exact Or.inl (Or.inr (YoungDiagram.mem_iff_lt_rowLen.mpr hj));
           exact Or.inr (Prod.ext rfl (by omega))]
      · have := YoungDiagram.mem_iff_lt_colLen.mp hij
        have := (YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one.mp h1).2 j
        exact Or.inl (Or.inl ⟨(i - 1, j), YoungDiagram.mem_iff_lt_colLen.mpr (by omega),
          Prod.ext (by omega) rfl⟩)
  have := Finset.card_union_le (img ∪ η.cells) {(0, η.rowLen 0)}
  have := Finset.card_union_le img η.cells; have : img.card ≤ μ.cells.card := Finset.card_image_le
  simp only [Finset.card_singleton] at *; change lam.cells.card ≤ μ.cells.card + η.cells.card + 1
  omega
private lemma gammaPlus_gammaPrimeMinus_matrix_eq {R : Type*} [CommRing R] (x y : R)
    (μ η : YoungDiagram) {N : ℕ} (hN : μ.card + η.card + 1 ≤ N) :
    (∑ l ∈ youngDiagramsLeCard N, gammaPlus x (partKet R l) μ * gammaPrimePlus y (partKet R l) η) =
      (1 + x * y) * ∑ ξ ∈ μ.subdiagrams,
        gammaPrimePlus y (partKet R μ) ξ * gammaPlus x (partKet R η) ξ := by
  classical
  let ip := hallInner R (partToSym R (partKet R μ))
  let e (d : ℕ) : TauCeti.SymmetricFunction R := DirectSum.of _ d (stableEsymm R d)
  have hvan (g : TauCeti.SymmetricFunction R) : ip (e N * g) = 0 := by
    induction g using DirectSum.induction_on with
    | zero => simp
    | add _ _ h1 h2 => rw [mul_add, map_add, h1, h2, add_zero]
    | of k _ =>
      dsimp only [ip, e]; rw [partToSym_partKet, DirectSum.of_mul_of, hallInner_of_ne (by omega)]
  have heMul (d : ℕ) (ξ : YoungDiagram) : e d * partToSym R (partKet R ξ) =
      ∑ lam ∈ youngDiagramsLeCard (ξ.card + d) with lam.IsVerticalStrip ξ ∧ ξ.card + d = lam.card,
        partToSym R (partKet R lam) := by
    dsimp only [e]; rw [partToSym_partKet, of_stableEsymm_mul_of_stableSchur,
      ofPartition_shapePartition]
    refine Finset.sum_bij (fun p _ ↦ YoungDiagram.ofPartition p) (fun p hp ↦ Finset.mem_filter.mpr
      ⟨mem_youngDiagramsLeCard.mpr (by rw [YoungDiagram.card_ofPartition]),
        (Finset.mem_filter.mp hp).2, (YoungDiagram.card_ofPartition p).symm⟩) (fun _ _ _ _ ↦
        ofPartition_inj) (fun lam hlam ↦ let h := (Finset.mem_filter.mp hlam).2
        ⟨lam.toPartition h.2.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [YoungDiagram.ofPartition_toPartition]; exact h.1⟩,
          YoungDiagram.ofPartition_toPartition _⟩) fun _ _ ↦ by
      rw [partToSym_partKet]; exact ext_specialization fun _ ↦ by simp [TauCeti.schurPoly_eq_rename]
  have hsum_vs (a b : YoungDiagram) (hb : b.card ≤ N) (c : R) :
      (∑ d ∈ Finset.range (N + 1), y ^ d *
        (c * if b.IsVerticalStrip a ∧ a.card + d = b.card then 1 else 0)) =
      c * gammaPrimePlus y (partKet R b) a := by
    rw [gammaPrimePlus_partKet_apply]; by_cases hv : b.IsVerticalStrip a
    · have := card_le_of_le hv.le; rw [ite_eq_left hv, Finset.sum_eq_single (b.card - a.card)
        (fun _ _ hn ↦ by rw [ite_eq_right fun hc ↦ hn (by omega), mul_zero, mul_zero])
        (fun hn ↦ absurd (Finset.mem_range.mpr (by omega)) hn), ite_eq_left ⟨hv, by omega⟩,
        mul_one, mul_comm]
    · rw [ite_eq_right hv, mul_zero]; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right fun hc ↦ hv hc.1, mul_zero, mul_zero]
  have hLHS_d (d : ℕ) : ip (symGammaPlus x (e d * partToSym R (partKet R η))) =
      ∑ lam ∈ youngDiagramsLeCard N, gammaPlus x (partKet R lam) μ *
        if lam.IsVerticalStrip η ∧ η.card + d = lam.card then 1 else 0 := by
    rw [heMul, map_sum, map_sum]; simp_rw [← partToSym_gammaPlus, ip, hallInner_partToSym,
      partInner_partKet_left, mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter]
    refine sum_eq_sum_of_zero _ _ _ (fun lam hlam hn ↦ by
      by_contra hne; apply hn; have h := (Finset.mem_filter.mp hlam).2
      have hi : lam.InterlacedBy μ := by
        rw [gammaPlus_partKet_apply] at hne; split_ifs at hne with hi; exacts [hi, absurd rfl hne]
      have := card_le_of_interlacedBy_of_isVerticalStrip hi h.1
      exact Finset.mem_filter.mpr ⟨mem_youngDiagramsLeCard.mpr (by omega), h⟩) fun _ hlam hn ↦
        absurd (Finset.mem_filter.mpr ⟨mem_youngDiagramsLeCard.mpr
          (Finset.mem_filter.mp hlam).2.2.symm.le, (Finset.mem_filter.mp hlam).2⟩) hn
  have hRHS_d (d : ℕ) (v : PartFock R) : ip (e d * partToSym R v) = ∑ ξ ∈ μ.subdiagrams,
      v ξ * if μ.IsVerticalStrip ξ ∧ ξ.card + d = μ.card then 1 else 0 := by
    conv_lhs => rw [partFock_eq_sum_support v]
    rw [map_sum, Finset.mul_sum, map_sum]; simp_rw [map_smul, mul_smul_comm, map_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl fun ξ _ ↦ congrArg (v ξ * ·) (show ip (e d * partToSym R
        (partKet R ξ)) = if μ.IsVerticalStrip ξ ∧ ξ.card + d = μ.card then 1 else 0 by
      rw [heMul, map_sum]; simp_rw [ip, hallInner_partToSym, partInner_partKet]
      rw [Finset.sum_ite_eq]; simp only [Finset.mem_filter, mem_youngDiagramsLeCard]
      by_cases h : μ.IsVerticalStrip ξ ∧ ξ.card + d = μ.card <;>
        [rw [ite_eq_left h, ite_eq_left ⟨h.2.symm.le, h⟩];
         rw [ite_eq_right h, ite_eq_right fun hc ↦ h hc.2]])]
    exact sum_eq_sum_of_zero v.support μ.subdiagrams _ (fun _ _ hn ↦ by
        rw [ite_eq_right fun h ↦ hn (YoungDiagram.mem_subdiagrams.mpr h.1.le), mul_zero])
      (fun _ _ hn ↦ by rw [Finsupp.notMem_support_iff.mp hn, zero_mul])
  have hmid : (∑ d ∈ Finset.range (N + 1), y ^ d *
        ip (symGammaPlus x (e d * partToSym R (partKet R η)))) =
      (1 + x * y) * ∑ d ∈ Finset.range (N + 1),
        y ^ d * ip (e d * symGammaPlus x (partToSym R (partKet R η))) := by
    simp_rw [map_mul, e, symGammaPlus_of_stableEsymm, add_mul, map_add, mul_add]
    rw [Finset.sum_add_distrib, show (∑ d ∈ Finset.range (N + 1), y ^ d *
          ip ((match d with | 0 => 0 | k + 1 => x • e k) *
            symGammaPlus x (partToSym R (partKet R η)))) = (x * y) * ∑ d ∈ Finset.range (N + 1),
          y ^ d * ip (e d * symGammaPlus x (partToSym R (partKet R η))) by
        rw [Finset.sum_range_succ', zero_mul, map_zero, mul_zero, add_zero, Finset.sum_range_succ,
          hvan, mul_zero, add_zero, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [smul_mul_assoc, map_smul, smul_eq_mul, pow_succ]; ring]; ring
  rw [show (∑ lam ∈ youngDiagramsLeCard N, gammaPlus x (partKet R lam) μ *
        gammaPrimePlus y (partKet R lam) η) = ∑ d ∈ Finset.range (N + 1), y ^ d *
        ip (symGammaPlus x (e d * partToSym R (partKet R η))) by
        simp_rw [hLHS_d, Finset.mul_sum]; rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun lam hlam ↦
          hsum_vs η lam (mem_youngDiagramsLeCard.mp hlam) _).symm, hmid]
  congr 1; simp_rw [← partToSym_gammaPlus, hRHS_d, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [hsum_vs ξ μ (by omega), mul_comm]
private lemma gammaPlus_le {R : Type*} [CommRing R] (x : R) (lam μ : YoungDiagram)
    (h : gammaPlus x (partKet R lam) μ ≠ 0) : μ ≤ lam := by
  rw [gammaPlus_partKet_apply] at h; split_ifs at h with hi; exacts [hi.le, absurd rfl h]
private lemma gammaPrimePlus_le {R : Type*} [CommRing R] (x : R) (lam μ : YoungDiagram)
    (h : gammaPrimePlus x (partKet R lam) μ ≠ 0) : μ ≤ lam := by
  rw [gammaPrimePlus_partKet_apply] at h; split_ifs at h with hv; exacts [hv.le, absurd rfl h]
private lemma constantCoeff_mul_zero_of_conv {x y : MvPowerSeries σ ℚ}
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)}
    (hconv : constantCoeff x = 0 ∨ (IsWeightGradedKet Ψ ∧ constantCoeff y = 0)) :
    constantCoeff (x * y) = 0 := by rcases hconv with hx | ⟨_, hy⟩ <;> [simp [hx]; simp [hy]]
private lemma inv_one_sub_sq {x y : MvPowerSeries σ ℚ} (hcc : constantCoeff (x * y) = 0) :
    (1 + x * y)⁻¹ * (1 - x * y)⁻¹ = (1 - (x * y) ^ 2)⁻¹ := by
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [hcc]), show ((1 + x * y)⁻¹ * (1 - x * y)⁻¹) *
    (1 - (x * y) ^ 2) = ((1 + x * y)⁻¹ * (1 + x * y)) * ((1 - x * y)⁻¹ * (1 - x * y)) by ring,
    MvPowerSeries.inv_mul_cancel _ (by simp [hcc]), MvPowerSeries.inv_mul_cancel _ (by simp [hcc]),
    one_mul]
private lemma evalLoweringFn_swap_right {A : PartEnd (MvPowerSeries σ ℚ)}
    {B B' : CompEnd (MvPowerSeries σ ℚ)} {c : MvPowerSeries σ ℚ}
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hc : constantCoeff c ≠ 0) (hBB' : B * B' = 1)
    (hB'B : B' * B = 1) (hbase : evalLoweringFn A (B' (B Ψ)) = c • B' (evalLoweringFn A (B Ψ))) :
    evalLoweringFn A (B Ψ) = c⁻¹ • B (evalLoweringFn A Ψ) := by
  rw [← mul_apply_eq_comp, hB'B, one_apply_eq_self] at hbase
  have happ := congrArg (fun Φ ↦ c⁻¹ • B Φ) hbase
  rw [map_smul, ← mul_apply_eq_comp, hBB', one_apply_eq_self, smul_smul,
    MvPowerSeries.inv_mul_cancel _ hc, one_smul] at happ; exact happ.symm
section ExchangeLaws
variable (x y : MvPowerSeries σ ℚ) (Ψ : CompPartFock (MvPowerSeries σ ℚ))
/-- Lemma 2.3 (i): $\Gamma_+(x) \Gamma'_-(y) = (1 + x y) \Gamma'_-(y) \Gamma_+(x)$. -/
theorem evalLoweringFn_gammaPlus_gammaPrimeMinus
    (hconv : constantCoeff x = 0 ∨ (IsWeightGradedKet Ψ ∧ constantCoeff y = 0)) :
    evalLoweringFn (gammaPlus x) (gammaPrimeMinus y Ψ) =
      (1 + x * y) • gammaPrimeMinus y (evalLoweringFn (gammaPlus x) Ψ) := by
  classical
  funext μ; ext deg; let M := μ.card + deg.degree; let N := 2 * M + 1
  have hDual (Φ : CompPartFock (MvPowerSeries σ ℚ)) (ν : YoungDiagram) : gammaPrimeMinus y Φ ν =
      ∑ η ∈ ν.subdiagrams, gammaPrimePlus y (partKet _ ν) η * Φ η := by
    rw [gammaPrimeMinus_apply, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [gammaPrimePlus_partKet_apply]; split_ifs <;> simp
  rw [evalLoweringFn_eq_sum (hconv.imp isFormalLowering_gammaPlus fun ⟨hΨ, hy⟩ ↦
      (isWeightGradedKet_raising_ops hy hΨ).2.1) μ deg (by omega : μ.card + deg.degree ≤ N)]
  simp_rw [hDual Ψ, Finset.mul_sum, map_sum]
  rw [Finset.sum_congr rfl fun lam _ ↦ sum_eq_sum_of_zero lam.subdiagrams (youngDiagramsLeCard M) _
      (fun η hη hnot ↦ by
        have := not_le.mp (mt mem_youngDiagramsLeCard.mpr hnot)
        have := card_le_of_le (YoungDiagram.mem_subdiagrams.mp hη); rcases hconv with hx | ⟨hΨ, _⟩
        · exact coeff_mul_eq_zero_of_lt (a := lam.card - μ.card) (b := 0) (by omega)
            (isFormalLowering_gammaPlus hx lam μ).2 fun _ h ↦ by omega
        · rw [← mul_assoc]; exact coeff_mul_eq_zero_of_lt (a := 0) (b := η.card) (by omega)
            (fun _ h ↦ by omega) (hΨ η)) (fun η _ hnot ↦ by
        rw [gammaPrimePlus_partKet_apply, ite_eq_right fun hv ↦ hnot
          (YoungDiagram.mem_subdiagrams.mpr hv.le), zero_mul, mul_zero, map_zero]),
    Finset.sum_comm, Finset.sum_congr rfl fun η hη ↦ show _ = coeff deg (((1 + x * y) *
        ∑ ξ ∈ μ.subdiagrams, gammaPrimePlus y (partKet _ μ) ξ * gammaPlus x (partKet _ η) ξ) *
          Ψ η) by
      have := mem_youngDiagramsLeCard.mp hη; rw [← map_sum]; simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, gammaPlus_gammaPrimeMinus_matrix_eq x y μ η (by omega)]]
  change _ = coeff deg ((1 + x * y) * gammaPrimeMinus y (evalLoweringFn (gammaPlus x) Ψ) μ)
  rw [hDual _ μ, Finset.mul_sum, map_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul, map_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
  have := card_le_of_le (YoungDiagram.mem_subdiagrams.mp hξ)
  simp_rw [show ∀ η, (1 + x * y) * (gammaPrimePlus y (partKet _ μ) ξ * gammaPlus x (partKet _ η) ξ)
      * Ψ η = ((1 + x * y) * gammaPrimePlus y (partKet _ μ) ξ) * (gammaPlus x (partKet _ η) ξ * Ψ η)
    by intro; ring]
  rw [← mul_assoc (1 + x * y), MvPowerSeries.coeff_mul, Finset.sum_congr rfl fun _ _ ↦
    MvPowerSeries.coeff_mul _ _ _, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p hp ↦ by
    have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
    rw [← Finset.mul_sum, evalLoweringFn_eq_sum (hconv.imp isFormalLowering_gammaPlus And.left)
      ξ p.2 (N := M) (by omega)]
/-- Lemma 2.3 (iii): $\Gamma_+(x) \Gamma_-(y) = (1 - x y)^{-1} \Gamma_-(y) \Gamma_+(x)$. -/
theorem evalLoweringFn_gammaPlus_gammaMinus
    (hconv : constantCoeff x = 0 ∨ (IsWeightGradedKet Ψ ∧ constantCoeff y = 0)) :
    evalLoweringFn (gammaPlus x) (gammaMinus y Ψ) =
      (1 - x * y)⁻¹ • gammaMinus y (evalLoweringFn (gammaPlus x) Ψ) :=
  evalLoweringFn_swap_right (by simp [constantCoeff_mul_zero_of_conv hconv])
    (gammaMinus_mul_gammaPrimeMinus_neg y) (gammaPrimeMinus_neg_mul_gammaMinus y) <| by
      simpa [← sub_eq_add_neg] using evalLoweringFn_gammaPlus_gammaPrimeMinus x (-y)
        (gammaMinus y Ψ) (hconv.imp id fun ⟨hΨ, hy⟩ ↦
          ⟨(isWeightGradedKet_raising_ops hy hΨ).1, by simp [hy]⟩)
/-- Lemma 2.3 (ii): $\Gamma'_+(x) \Gamma_-(y) = (1 + x y) \Gamma_-(y) \Gamma'_+(x)$. -/
theorem evalLoweringFn_gammaPrimePlus_gammaMinus
    (hconv : constantCoeff x = 0 ∨ (IsWeightGradedKet Ψ ∧ constantCoeff y = 0)) :
    evalLoweringFn (gammaPrimePlus x) (gammaMinus y Ψ) =
      (1 + x * y) • gammaMinus y (evalLoweringFn (gammaPrimePlus x) Ψ) := by
  have hx0 (h : constantCoeff x = 0) : constantCoeff (-x) = 0 := by simp [h]
  have hwg (h : IsWeightGradedKet Ψ ∧ constantCoeff y = 0) := (isWeightGradedKet_raising_ops h.2
    (isWeightGradedKet_evalLoweringFn (gammaPrimePlus_le x) h.1)).1
  have hbase := evalLoweringFn_gammaPlus_gammaMinus (-x) y (evalLoweringFn (gammaPrimePlus x) Ψ)
    (hconv.imp hx0 fun ⟨hΨ, hy⟩ ↦ ⟨isWeightGradedKet_evalLoweringFn (gammaPrimePlus_le x) hΨ, hy⟩)
  rw [← evalLoweringFn_mul (gammaPlus_le (-x)) (gammaPrimePlus_le x) (hconv.imp (fun hx ↦
      ⟨isFormalLowering_gammaPlus (hx0 hx), isFormalLowering_gammaPrimePlus hx⟩) And.left),
    show gammaPlus (-x) * gammaPrimePlus x = 1 by simpa using gammaPlus_mul_gammaPrimePlus_neg (-x),
    evalLoweringFn_one, show 1 - -x * y = 1 + x * y by ring] at hbase
  have happ := congrArg (fun Φ ↦ evalLoweringFn (gammaPrimePlus x) ((1 + x * y) • Φ)) hbase
  rw [smul_smul, MvPowerSeries.mul_inv_cancel _ (by simp [constantCoeff_mul_zero_of_conv hconv]),
    one_smul, evalLoweringFn_smul (hconv.imp isFormalLowering_gammaPrimePlus fun h ↦
      isWeightGradedKet_evalLoweringFn (gammaPlus_le (-x)) (hwg h)),
    ← evalLoweringFn_mul (gammaPrimePlus_le x) (gammaPlus_le (-x)) (hconv.imp (fun hx ↦
      ⟨isFormalLowering_gammaPrimePlus hx, isFormalLowering_gammaPlus (hx0 hx)⟩) hwg),
    show gammaPrimePlus x * gammaPlus (-x) = 1 by simpa using gammaPrimePlus_neg_mul_gammaPlus (-x),
    evalLoweringFn_one] at happ; exact happ.symm
/-- Lemma 2.3 (iv): $\Gamma'_+(x) \Gamma'_-(y) = (1 - x y)^{-1} \Gamma'_-(y) \Gamma'_+(x)$. -/
theorem evalLoweringFn_gammaPrimePlus_gammaPrimeMinus
    (hconv : constantCoeff x = 0 ∨ (IsWeightGradedKet Ψ ∧ constantCoeff y = 0)) :
    evalLoweringFn (gammaPrimePlus x) (gammaPrimeMinus y Ψ) =
      (1 - x * y)⁻¹ • gammaPrimeMinus y (evalLoweringFn (gammaPrimePlus x) Ψ) :=
  evalLoweringFn_swap_right (by simp [constantCoeff_mul_zero_of_conv hconv])
    (by simpa using gammaPrimeMinus_neg_mul_gammaMinus (-y))
    (by simpa using gammaMinus_mul_gammaPrimeMinus_neg (-y)) <| by
      simpa [← sub_eq_add_neg] using evalLoweringFn_gammaPrimePlus_gammaMinus x (-y)
        (gammaPrimeMinus y Ψ) (hconv.imp id fun ⟨hΨ, hy⟩ ↦
          ⟨(isWeightGradedKet_raising_ops hy hΨ).2.1, by simp [hy]⟩)
/-- Lemma 2.6 (iv): $E_+(x) \Gamma_-(y) = (1 - (x y)^2)^{-1} \Gamma_-(y) E_+(x)$. -/
theorem evalLoweringFn_opEPlus_gammaMinus
    (hconv : constantCoeff x = 0 ∨ (IsWeightGradedKet Ψ ∧ constantCoeff y = 0)) :
    evalLoweringFn (opEPlus x) (gammaMinus y Ψ) =
      (1 - (x * y) ^ 2)⁻¹ • gammaMinus y (evalLoweringFn (opEPlus x) Ψ) := by
  have hx0 (h : constantCoeff x = 0) : constantCoeff (-x) = 0 := by simp [h]
  have hm := fun Φ (h : constantCoeff x = 0 ∨ IsWeightGradedKet Φ) ↦ evalLoweringFn_mul
    (gammaPlus_le (-x)) (gammaPlus_le x) (h.imp (fun hx ↦
      ⟨isFormalLowering_gammaPlus (hx0 hx), isFormalLowering_gammaPlus hx⟩) id)
  rw [opEPlus_eq_gammaPlus_neg_mul_gammaPlus, hm _ (hconv.imp id fun ⟨hΨ, hy⟩ ↦
      (isWeightGradedKet_raising_ops hy hΨ).1), evalLoweringFn_gammaPlus_gammaMinus x y Ψ hconv,
    evalLoweringFn_smul (hconv.imp (fun hx ↦ isFormalLowering_gammaPlus (hx0 hx)) fun ⟨hΨ, hy⟩ ↦
      (isWeightGradedKet_raising_ops hy (isWeightGradedKet_evalLoweringFn (gammaPlus_le x) hΨ)).1),
    evalLoweringFn_gammaPlus_gammaMinus (-x) y _ (hconv.imp hx0 fun ⟨hΨ, hy⟩ ↦
      ⟨isWeightGradedKet_evalLoweringFn (gammaPlus_le x) hΨ, hy⟩), smul_smul,
    show 1 - -x * y = 1 + x * y by ring, mul_comm (1 - x * y)⁻¹,
    inv_one_sub_sq (constantCoeff_mul_zero_of_conv hconv), ← hm _ (hconv.imp id And.left)]
/-- Lemma 2.6 (v): $\Gamma_+(x) E_-(y) = (1 - (x y)^2)^{-1} E_-(y) \Gamma_+(x)$. -/
theorem evalLoweringFn_gammaPlus_opEMinus
    (hconv : constantCoeff x = 0 ∨ (IsWeightGradedKet Ψ ∧ constantCoeff y = 0)) :
    evalLoweringFn (gammaPlus x) (opEMinus y Ψ) =
      (1 - (x * y) ^ 2)⁻¹ • opEMinus y (evalLoweringFn (gammaPlus x) Ψ) := by
  rw [opEMinus_eq_gammaMinus_neg_mul_gammaMinus, mul_apply_eq_comp, mul_apply_eq_comp,
    evalLoweringFn_gammaPlus_gammaMinus x (-y) (gammaMinus y Ψ) (hconv.imp id fun ⟨hΨ, hy⟩ ↦
      ⟨(isWeightGradedKet_raising_ops hy hΨ).1, by simp [hy]⟩),
    evalLoweringFn_gammaPlus_gammaMinus x y Ψ hconv, map_smul, smul_smul,
    show 1 - x * -y = 1 + x * y by ring, inv_one_sub_sq (constantCoeff_mul_zero_of_conv hconv)]
/-- Lemma 2.6 (vi): $\Gamma'_+(x) E_-(y) = (1 - (x y)^2) E_-(y) \Gamma'_+(x)$. -/
theorem evalLoweringFn_gammaPrimePlus_opEMinus
    (hconv : constantCoeff x = 0 ∨ (IsWeightGradedKet Ψ ∧ constantCoeff y = 0)) :
    evalLoweringFn (gammaPrimePlus x) (opEMinus y Ψ) =
      (1 - (x * y) ^ 2) • opEMinus y (evalLoweringFn (gammaPrimePlus x) Ψ) := by
  rw [opEMinus_eq_gammaMinus_neg_mul_gammaMinus, mul_apply_eq_comp, mul_apply_eq_comp,
    evalLoweringFn_gammaPrimePlus_gammaMinus x (-y) (gammaMinus y Ψ) (hconv.imp id fun ⟨hΨ, hy⟩ ↦
      ⟨(isWeightGradedKet_raising_ops hy hΨ).1, by simp [hy]⟩),
    evalLoweringFn_gammaPrimePlus_gammaMinus x y Ψ hconv, map_smul, smul_smul,
    show (1 + x * -y) * (1 + x * y) = 1 - (x * y) ^ 2 by ring]
end ExchangeLaws
/-- All four operator-level exchange laws of Lemma 2.3 on `CompEnd (MvPowerSeries σ ℚ)`. -/
theorem lemma2_3_comp_exchange {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) (y) :
    compGammaPlus hx * gammaPrimeMinus y = (1 + x * y) • (gammaPrimeMinus y * compGammaPlus hx) ∧
    compGammaPrimePlus hx * gammaMinus y = (1 + x * y) • (gammaMinus y * compGammaPrimePlus hx) ∧
    compGammaPlus hx * gammaMinus y = (1 - x * y)⁻¹ • (gammaMinus y * compGammaPlus hx) ∧
    compGammaPrimePlus hx * gammaPrimeMinus y =
      (1 - x * y)⁻¹ • (gammaPrimeMinus y * compGammaPrimePlus hx) :=
  ⟨LinearMap.ext fun Ψ ↦ evalLoweringFn_gammaPlus_gammaPrimeMinus x y Ψ (Or.inl hx),
   LinearMap.ext fun Ψ ↦ evalLoweringFn_gammaPrimePlus_gammaMinus x y Ψ (Or.inl hx),
   LinearMap.ext fun Ψ ↦ evalLoweringFn_gammaPlus_gammaMinus x y Ψ (Or.inl hx),
   LinearMap.ext fun Ψ ↦ evalLoweringFn_gammaPrimePlus_gammaPrimeMinus x y Ψ (Or.inl hx)⟩
/-- All four multiplicative unit commutators `[A, B] = A B A⁻¹ B⁻¹` of Lemma 2.3. -/
theorem lemma2_3_unit_commutators {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) (y) :
    let hx' : constantCoeff (-x) = 0 := by simp [hx]
    let Gp : (CompEnd (MvPowerSeries σ ℚ))ˣ := ⟨compGammaPlus hx, compGammaPrimePlus hx',
      compLowering_mul_eq_one _ _ (gammaPlus_mul_gammaPrimePlus_neg x),
      compLowering_mul_eq_one _ _ (gammaPrimePlus_neg_mul_gammaPlus x)⟩
    let Gpp : (CompEnd (MvPowerSeries σ ℚ))ˣ := ⟨compGammaPrimePlus hx, compGammaPlus hx',
      compLowering_mul_eq_one _ _ (by simpa using gammaPrimePlus_neg_mul_gammaPlus (-x)),
      compLowering_mul_eq_one _ _ (by simpa using gammaPlus_mul_gammaPrimePlus_neg (-x))⟩
    let Gm : (CompEnd (MvPowerSeries σ ℚ))ˣ := ⟨gammaMinus y, gammaPrimeMinus (-y),
      gammaMinus_mul_gammaPrimeMinus_neg y, gammaPrimeMinus_neg_mul_gammaMinus y⟩
    let Gpm : (CompEnd (MvPowerSeries σ ℚ))ˣ := ⟨gammaPrimeMinus y, gammaMinus (-y),
      by simpa using gammaPrimeMinus_neg_mul_gammaMinus (-y),
      by simpa using gammaMinus_mul_gammaPrimeMinus_neg (-y)⟩
    (Gp * Gpm * Gp⁻¹ * Gpm⁻¹).val = (1 + x * y) • 1 ∧
    (Gpp * Gm * Gpp⁻¹ * Gm⁻¹).val = (1 + x * y) • 1 ∧
    (Gp * Gm * Gp⁻¹ * Gm⁻¹).val = (1 - x * y)⁻¹ • 1 ∧
    (Gpp * Gpm * Gpp⁻¹ * Gpm⁻¹).val = (1 - x * y)⁻¹ • 1 :=
  have hmk {u v : (CompEnd (MvPowerSeries σ ℚ))ˣ} {c} (h : u.val * v.val = c • (v.val * u.val)) :
      (u * v * u⁻¹ * v⁻¹).val = c • 1 := by
    simp only [Units.val_mul]; rw [h, smul_mul_assoc, smul_mul_assoc, mul_assoc v.val,
      Units.mul_inv, mul_one, Units.mul_inv]
  let ⟨h1, h2, h3, h4⟩ := lemma2_3_comp_exchange hx y; ⟨hmk h1, hmk h2, hmk h3, hmk h4⟩
/-- All three mixed operator-level exchange laws of Lemma 2.6 on `CompEnd (MvPowerSeries σ ℚ)`. -/
theorem lemma2_6_comp_exchange {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) (y) :
    compOpEPlus hx * gammaMinus y = (1 - (x * y) ^ 2)⁻¹ • (gammaMinus y * compOpEPlus hx) ∧
    compGammaPlus hx * opEMinus y = (1 - (x * y) ^ 2)⁻¹ • (opEMinus y * compGammaPlus hx) ∧
    compGammaPrimePlus hx * opEMinus y = (1 - (x * y) ^ 2) • (opEMinus y * compGammaPrimePlus hx) :=
  ⟨LinearMap.ext fun Ψ ↦ evalLoweringFn_opEPlus_gammaMinus x y Ψ (Or.inl hx), LinearMap.ext fun Ψ ↦
    evalLoweringFn_gammaPlus_opEMinus x y Ψ (Or.inl hx), LinearMap.ext fun Ψ ↦
      evalLoweringFn_gammaPrimePlus_opEMinus x y Ψ (Or.inl hx)⟩
end CompletedLowering
end Papers.arxiv_2512_24196
