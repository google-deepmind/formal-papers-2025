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

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.AsymptoticPartition
public import PaperLib.AlgebraicGeometry.DonaldsonThomas.MacMahon
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import Papers.arxiv_2512_24196.MacMahonRatios

/-!
# Orbifold Topological Vertex Colorings and $\mathbb{Z}_n$ Notations (`arXiv:2512.24196v2`, §2.3)

First part of Section 2.3 (lines 477–567) of Yijie Lin, *"On the 1-leg Donaldson-Thomas
$\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under standard Lean axioms
(with the finite-window transfer-matrix proof of Theorem 2.21 and the line-560 counterexample in
`OrbifoldZnFormula.lean`):

- **Definitions 2.17–2.18 & Remark 2.19** (`\label{coloring}`, lines 481–524):
  monoid-homomorphism characterizations of
  `znColoring` and `z2z2Coloring`, explicit leg/box-weight/renormalized-count expansion of
  `dtZ2Z2Vertex`, and cyclic $C_3$-symmetries of
  $V_{\lambda\mu\nu}^{\mathbb{Z}_2\times\mathbb{Z}_2}$.
- **Bryan–Cadman–Young $\mathbb{Z}_n$-vertex notations** (lines 539–567): formal variables `znQ`,
  `znTotalQ`, conjugation `znConjEquiv`, recursive products `znBoldQ` and conjugation-inversion
  duality, leg factors `znLegExpA` and `znLegFactorA`, color counts `znDiagColorCount` and
  `znHookColorCount` on `YoungDiagram.bcyCells`, the contiguous hook-interval identity, `znFactorH`,
  `znZeroLegFormula`, `znShiftEquiv`, `znFactorO`, and degreewise-stabilized formal skew Schur
  specializations `znSkewSchurEval`.

## Formalization Notes

None in Definitions 2.17–2.18, Remark 2.19, or the $\mathbb{Z}_n$ notation definitions (see
`OrbifoldZnFormula.lean` for the swapped $(\nu', \nu)$ transcription in Theorem 2.21 line 560).
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 1. Definitions 2.17–2.18 and Remark 2.19 (`\label{coloring}`–`\label{Z2Z2-symmetry}`) -/

section ColoringAndZ2Z2Vertex

private lemma prod3_decomp (x : ℕ × ℕ × ℕ) :
    x = x.1 • (1, 0, 0) + x.2.1 • (0, 1, 0) + x.2.2 • (0, 0, 1) := by
  rcases x with ⟨i, j, k⟩; ext <;> simp

/-- **Definition 2.17 ($\mathbb{Z}_n$-coloring)**: `znColoring n` is the unique
additive monoid homomorphism `ℕ × ℕ × ℕ →+ ZMod n` sending `(1, 0, 0) ↦ 1`, `(0, 1, 0) ↦ -1`, and
`(0, 0, 1) ↦ 0`. -/
theorem znColoring_characterization (n : ℕ) (K : (ℕ × ℕ × ℕ) →+ ZMod n) :
    K = znColoring n ↔ K (1, 0, 0) = 1 ∧ K (0, 1, 0) = -1 ∧ K (0, 0, 1) = 0 := by
  refine ⟨fun h ↦ h ▸ ⟨znColoring_e1 n, znColoring_e2 n, znColoring_e3 n⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  ext x; rw [prod3_decomp x, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, h1, h2, h3,
    znColoring_apply]; simp [sub_eq_add_neg]

/-- **Definition 2.17 ($\mathbb{Z}_2 \times \mathbb{Z}_2$-coloring)**:
`z2z2Coloring` is the unique additive monoid homomorphism `ℕ × ℕ × ℕ →+ Z2Z2` sending
`(1, 0, 0) ↦ colorA`, `(0, 1, 0) ↦ colorB`, and `(0, 0, 1) ↦ colorC`. -/
theorem dtZ2Z2Coloring_characterization (K : (ℕ × ℕ × ℕ) →+ Z2Z2) :
    K = z2z2Coloring ↔ K (1, 0, 0) = colorA ∧ K (0, 1, 0) = colorB ∧ K (0, 0, 1) = colorC := by
  refine ⟨fun h ↦ h ▸ ⟨z2z2Coloring_e1_eq, z2z2Coloring_e2_eq, z2z2Coloring_e3_eq⟩,
    fun ⟨ha, hb, hc⟩ ↦ ?_⟩
  ext x : 1; rw [prod3_decomp x, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, ha, hb, hc,
    ← prod3_decomp x]
  conv_rhs => rw [prod3_decomp x, map_add, map_add, map_nsmul, map_nsmul, map_nsmul,
    z2z2Coloring_e1_eq, z2z2Coloring_e2_eq, z2z2Coloring_e3_eq]

/-- Linear formula $K_{\mathbb{Z}_2\times\mathbb{Z}_2}(i, j, k) = i a + j b + k c$ in `Z2Z2`. -/
theorem dtZ2Z2Coloring_eq_nsmul (i j k : ℕ) :
    z2z2Coloring (i, j, k) = i • colorA + j • colorB + k • colorC := by
  conv_rhs => rw [← z2z2Coloring_e1_eq, ← z2z2Coloring_e2_eq, ← z2z2Coloring_e3_eq,
    ← map_nsmul, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← prod3_decomp (i, j, k)]

/-- **Definition 2.18 (`\label{Z2Z2-vertex}`, lines 496–518)**: for every asymptotic 3D partition
`π : Asymptotic3DPartition lam μ ν` and color `l : Z2Z2`, `π` contains the three BCY leg cylinders,
`π.renormCount z2z2Coloring l` sums $\xi_\pi(i, j, k)$ over boxes $(i, j, k) \in \pi$ of color
$i a + j b + k c = l$, and `dtZ2Z2Vertex lam μ ν` expands in $(q_0, q_a, q_b, q_c)$. -/
theorem dtZ2Z2Vertex_characterization (lam μ ν : YoungDiagram) :
    (∀ π : Asymptotic3DPartition lam μ ν,
      {(x : ℕ × ℕ × ℕ) | (x.2.1, x.2.2) ∈ lam.bcyCells} ⊆ (π : Set (ℕ × ℕ × ℕ)) ∧
      {(x : ℕ × ℕ × ℕ) | (x.2.2, x.1) ∈ μ.bcyCells} ⊆ (π : Set (ℕ × ℕ × ℕ)) ∧
      {(x : ℕ × ℕ × ℕ) | (x.1, x.2.1) ∈ ν.bcyCells} ⊆ (π : Set (ℕ × ℕ × ℕ))) ∧
    (∀ (π : Asymptotic3DPartition lam μ ν) (l : Z2Z2), π.renormCount z2z2Coloring l =
      ∑ᶠ x : {x : ℕ × ℕ × ℕ // x ∈ π ∧ x.1 • colorA + x.2.1 • colorB + x.2.2 • colorC = l},
        Asymptotic3DPartition.boxWeight lam μ ν x.1) ∧
    dtZ2Z2Vertex lam μ ν =
      q0 ^ ((⊥ : Asymptotic3DPartition lam μ ν).renormCount z2z2Coloring color0) *
        qa ^ ((⊥ : Asymptotic3DPartition lam μ ν).renormCount z2z2Coloring colorA) *
        qb ^ ((⊥ : Asymptotic3DPartition lam μ ν).renormCount z2z2Coloring colorB) *
        qc ^ ((⊥ : Asymptotic3DPartition lam μ ν).renormCount z2z2Coloring colorC) *
        algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
          (extraPartitionSeries z2z2Coloring lam μ ν) := by
  refine ⟨fun π ↦ ?_, fun π l ↦ ?_, ?_⟩
  · simp only [YoungDiagram.mem_bcyCells, ← Asymptotic3DPartition.legCylinder1_def,
      ← Asymptotic3DPartition.legCylinder2_def, ← Asymptotic3DPartition.legCylinder3_def]
    exact ⟨π.leg1_subset, π.leg2_subset, π.leg3_subset⟩
  · rw [π.renormCount_eq_finsum, show (z2z2Coloring : (ℕ × ℕ × ℕ) → Z2Z2) =
      fun x ↦ x.1 • colorA + x.2.1 • colorB + x.2.2 • colorC from
        funext fun ⟨i, j, k⟩ ↦ dtZ2Z2Coloring_eq_nsmul i j k]
  · rw [dtZ2Z2Vertex_def, orbifoldVertex_eq_prod, prod_univ_z2z2, ← qVar_def, ← qVar_def,
      ← qVar_def, ← qVar_def, ← q0_def, ← qa_def, ← qb_def, ← qc_def]

/-- **Remark 2.19 (`\label{Z2Z2-symmetry}`, lines 519–524)**: cyclic symmetries
$V_{\lambda\mu\nu}^{\mathbb{Z}_2\times\mathbb{Z}_2}(q_0, q_a, q_b, q_c) =
V_{\nu\lambda\mu}^{\mathbb{Z}_2\times\mathbb{Z}_2}(q_0, q_c, q_a, q_b) =
V_{\mu\nu\lambda}^{\mathbb{Z}_2\times\mathbb{Z}_2}(q_0, q_b, q_c, q_a)$. -/
theorem dtZ2Z2Vertex_cyclic_symmetry (lam μ ν : YoungDiagram) :
    let σ₁ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2)
    let σ₂ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm
    (σ₁ q0 = q0 ∧ σ₁ qa = qc ∧ σ₁ qb = qa ∧ σ₁ qc = qb) ∧
    (σ₂ q0 = q0 ∧ σ₂ qa = qb ∧ σ₂ qb = qc ∧ σ₂ qc = qa) ∧
    dtZ2Z2Vertex lam μ ν = σ₁ (dtZ2Z2Vertex ν lam μ) ∧
    dtZ2Z2Vertex lam μ ν = σ₂ (dtZ2Z2Vertex μ ν lam) := by
  refine ⟨⟨cycle_q0, cycle_qa, cycle_qb, cycle_qc⟩,
    ⟨cycle_symm_q0, cycle_symm_qa, cycle_symm_qb, cycle_symm_qc⟩,
    (renameFormalSeriesFieldEquiv_dtZ2Z2Vertex_cycle lam μ ν).symm, ?_⟩
  exact ((renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2)).symm_apply_eq.mpr
    (renameFormalSeriesFieldEquiv_dtZ2Z2Vertex_cycle μ ν lam).symm).symm

end ColoringAndZ2Z2Vertex

/-! ### 2. Bryan–Cadman–Young $\mathbb{Z}_n$-vertex notations and hook-interval identity -/

section BCYNotations

/-- Formal color indeterminate $\tilde{q}_k \in \mathcal{F}(\mathbb{Z}_n)$ (`k : ZMod n`). -/
noncomputable def znQ (n : ℕ) (k : ZMod n) : FormalSeriesField (ZMod n) := qVar k
theorem znQ_def (n : ℕ) (k : ZMod n) : znQ n k = qVar k := by rfl
theorem znQ_ne_zero (n : ℕ) (k : ZMod n) : znQ n k ≠ 0 := qVar_ne_zero k

/-- Total product indeterminate $\tilde{q} = \prod_{k \in \mathbb{Z}_n} \tilde{q}_k$. -/
noncomputable def znTotalQ (n : ℕ) [NeZero n] : FormalSeriesField (ZMod n) := ∏ k : ZMod n, znQ n k
theorem znTotalQ_def (n : ℕ) [NeZero n] : znTotalQ n = ∏ k : ZMod n, znQ n k := by rfl
theorem znTotalQ_ne_zero (n : ℕ) [NeZero n] : znTotalQ n ≠ 0 :=
  znTotalQ_def n ▸ Finset.prod_ne_zero_iff.mpr fun k _ ↦ znQ_ne_zero n k

/-- Variable-conjugation involution $\overline{(\cdot)}$ exchanging $\tilde{q}_k \leftrightarrow
\tilde{q}_{-k}$ in `FormalSeriesField (ZMod n)` (line 562). -/
noncomputable def znConjEquiv (n : ℕ) : FormalSeriesField (ZMod n) ≃+* FormalSeriesField (ZMod n) :=
  renameFormalSeriesFieldEquiv (Equiv.neg (ZMod n))
theorem znConjEquiv_def (n : ℕ) :
    znConjEquiv n = renameFormalSeriesFieldEquiv (Equiv.neg (ZMod n)) := by rfl
@[simp] theorem znConjEquiv_znQ (n : ℕ) (k : ZMod n) : znConjEquiv n (znQ n k) = znQ n (-k) := by
  simp [znConjEquiv_def, znQ_def]
@[simp] theorem znConjEquiv_apply_apply (n : ℕ) (x : FormalSeriesField (ZMod n)) :
    znConjEquiv n (znConjEquiv n x) = x := by
  have heq : ((znConjEquiv n).trans (znConjEquiv n)).toRingHom =
      RingHom.id (FormalSeriesField (ZMod n)) :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPowerSeries (ZMod n) ℚ)) <| by
      ext f; simp [znConjEquiv_def, rename_rename]
  exact RingHom.congr_fun heq x
@[simp] theorem znConjEquiv_znTotalQ (n : ℕ) [NeZero n] : znConjEquiv n (znTotalQ n) = znTotalQ n :=
  by simp only [znTotalQ_def, map_prod, znConjEquiv_znQ]; exact Equiv.prod_comp (Equiv.neg _) _

/-- Cyclic index-shift equivalence sending $\tilde{q}_r \mapsto \tilde{q}_{k + r}$ (line 566). -/
noncomputable def znShiftEquiv (n : ℕ) (k : ZMod n) :
    FormalSeriesField (ZMod n) ≃+* FormalSeriesField (ZMod n) :=
  renameFormalSeriesFieldEquiv (Equiv.addLeft k)
theorem znShiftEquiv_def (n : ℕ) (k : ZMod n) :
    znShiftEquiv n k = renameFormalSeriesFieldEquiv (Equiv.addLeft k) := by rfl
@[simp] theorem znShiftEquiv_znQ (n : ℕ) (k r : ZMod n) :
    znShiftEquiv n k (znQ n r) = znQ n (k + r) := by simp [znShiftEquiv_def, znQ_def]
@[simp] theorem znShiftEquiv_znTotalQ (n : ℕ) [NeZero n] (k : ZMod n) :
    znShiftEquiv n k (znTotalQ n) = znTotalQ n := by
  simp only [znTotalQ_def, map_prod, znShiftEquiv_znQ]; exact Equiv.prod_comp (Equiv.addLeft k) _

/-- Recursive bi-infinite sequence $\tilde{\mathbf{q}}_t$ (`t : ℤ`, lines 540–543), satisfying
$\tilde{\mathbf{q}}_0 = 1$ and $\tilde{\mathbf{q}}_t = \tilde{q}_t \cdot \tilde{\mathbf{q}}_{t-1}$.
-/
noncomputable def znBoldQ (n : ℕ) (t : ℤ) : FormalSeriesField (ZMod n) :=
  if 0 ≤ t then ∏ s ∈ Finset.Icc 1 t.toNat, znQ n (s : ZMod n)
  else (∏ s ∈ Finset.range (-t).toNat, znQ n (-(s : ZMod n)))⁻¹
theorem znBoldQ_def (n : ℕ) (t : ℤ) :
    znBoldQ n t = if 0 ≤ t then ∏ s ∈ Finset.Icc 1 t.toNat, znQ n (s : ZMod n)
      else (∏ s ∈ Finset.range (-t).toNat, znQ n (-(s : ZMod n)))⁻¹ := by rfl
@[simp] theorem znBoldQ_zero (n : ℕ) : znBoldQ n 0 = 1 := by simp [znBoldQ_def]
theorem znBoldQ_of_nonneg (n : ℕ) {t : ℤ} (ht : 0 ≤ t) :
    znBoldQ n t = ∏ s ∈ Finset.Icc 1 t.toNat, znQ n (s : ZMod n) := by
  rw [znBoldQ_def, ite_eq_left ht]
theorem znBoldQ_of_neg (n : ℕ) {t : ℤ} (ht : t < 0) :
    znBoldQ n t = (∏ s ∈ Finset.range (-t).toNat, znQ n (-(s : ZMod n)))⁻¹ := by
  rw [znBoldQ_def, ite_eq_right (not_le.mpr ht)]
theorem znBoldQ_ne_zero (n : ℕ) (t : ℤ) : znBoldQ n t ≠ 0 := by
  rw [znBoldQ_def]; split_ifs
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ znQ_ne_zero n _
  · exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ znQ_ne_zero n _)

/-- **Defining recursion** $\tilde{\mathbf{q}}_t = \tilde{q}_t \cdot \tilde{\mathbf{q}}_{t - 1}$ for
all $t \in \mathbb{Z}$ (line 540). -/
theorem znBoldQ_eq_mul_sub_one (n : ℕ) (t : ℤ) :
    znBoldQ n t = znQ n (t : ZMod n) * znBoldQ n (t - 1) := by
  by_cases ht1 : 1 ≤ t
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = (m : ℤ) + 1 := ⟨(t - 1).toNat, by omega⟩
    rw [znBoldQ_of_nonneg n (by omega), add_sub_cancel_right, znBoldQ_of_nonneg n (by omega),
      show ((m : ℤ) + 1).toNat = m + 1 by omega, Int.toNat_natCast,
      Finset.prod_Icc_succ_top (by omega), mul_comm]; push_cast; rfl
  · by_cases ht0 : t = 0
    · subst ht0; simp [znBoldQ_def, mul_inv_cancel₀ (znQ_ne_zero n 0)]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, -t = (m : ℤ) + 1 := ⟨(-t - 1).toNat, by omega⟩
      rw [znBoldQ_of_neg n (by omega), znBoldQ_of_neg n (by omega),
        show (-t).toNat = m + 1 by omega, show (-(t - 1)).toNat = m + 2 by omega,
        Finset.prod_range_succ _ (m + 1), mul_inv_rev,
        show (t : ZMod n) = -(((m + 1 : ℕ) : ZMod n)) by
          rw [show t = -((m : ℤ) + 1) by omega]; push_cast; ring]
      have := znQ_ne_zero n (-(((m + 1 : ℕ) : ZMod n))); field_simp

/-- Ratio $\tilde{\mathbf{q}}_b / \tilde{\mathbf{q}}_a = \prod_{s \in [a + 1, b]} \tilde{q}_s$ for
all integers $a \le b$. -/
theorem znBoldQ_div_znBoldQ_of_le (n : ℕ) {a b : ℤ} (hab : a ≤ b) :
    znBoldQ n b / znBoldQ n a = ∏ s ∈ Finset.Icc (a + 1) b, znQ n (s : ZMod n) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩; clear hab
  induction d with
  | zero => simp [div_self (znBoldQ_ne_zero n a)]
  | succ d ih =>
    have hstep := znBoldQ_eq_mul_sub_one n (a + ((d + 1 : ℕ) : ℤ))
    rw [show a + ((d + 1 : ℕ) : ℤ) - 1 = a + (d : ℤ) by omega] at hstep
    rw [hstep, mul_div_assoc, ih, show Finset.Icc (a + 1) (a + ((d + 1 : ℕ) : ℤ)) =
      insert (a + ((d + 1 : ℕ) : ℤ)) (Finset.Icc (a + 1) (a + (d : ℤ))) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by rw [Finset.mem_Icc]; omega)]

private lemma znBoldQ_duality_step (n : ℕ) (u : ℤ) :
    (znBoldQ n (-(u + 1) - 1))⁻¹ = znQ n 0 * znConjEquiv n (znBoldQ n (u + 1)) ↔
      (znBoldQ n (-u - 1))⁻¹ = znQ n 0 * znConjEquiv n (znBoldQ n u) := by
  have h1 := znBoldQ_eq_mul_sub_one n (-u - 1)
  rw [show -u - 1 - 1 = -(u + 1) - 1 by ring] at h1
  have h2 := znBoldQ_eq_mul_sub_one n (u + 1); rw [add_sub_cancel_right] at h2
  have hinv : (znBoldQ n (-(u + 1) - 1))⁻¹ =
      znQ n ((-u - 1 : ℤ) : ZMod n) * (znBoldQ n (-u - 1))⁻¹ := by
    have := znBoldQ_ne_zero n (-u - 1); have := znBoldQ_ne_zero n (-(u + 1) - 1)
    have := znQ_ne_zero n ((-u - 1 : ℤ) : ZMod n); field_simp; linear_combination h1
  rw [hinv, show znConjEquiv n (znBoldQ n (u + 1)) =
      znQ n ((-u - 1 : ℤ) : ZMod n) * znConjEquiv n (znBoldQ n u) by
    rw [h2, map_mul, znConjEquiv_znQ]; congr 2; push_cast; ring, mul_left_comm (znQ n 0)]
  exact mul_right_inj' (znQ_ne_zero n ((-u - 1 : ℤ) : ZMod n))

/-- **Fundamental conjugation-inversion duality**
$(\tilde{\mathbf{q}}_{-t - 1})^{-1} = \tilde{q}_0 \cdot \overline{\tilde{\mathbf{q}}_t}$ for all
$t \in \mathbb{Z}$. -/
theorem znBoldQ_neg_sub_one_inv (n : ℕ) (t : ℤ) :
    (znBoldQ n (-t - 1))⁻¹ = znQ n 0 * znConjEquiv n (znBoldQ n t) := by
  induction t using Int.induction_on with
  | zero =>
    have h0 := znBoldQ_eq_mul_sub_one n 0; simp only [znBoldQ_zero, Int.cast_zero, zero_sub] at h0
    simpa using (inv_eq_of_mul_eq_one_left h0.symm : (znBoldQ n (-1))⁻¹ = znQ n 0)
  | succ m ihm => exact (znBoldQ_duality_step n (m : ℤ)).mpr ihm
  | pred m ihm =>
    have h := (znBoldQ_duality_step n (-(m : ℤ) - 1)).mp
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at h; exact h ihm

/-- Leg-exponent sum $A_\lambda(k, n) = \sum_{(i, j) \in \lambda_{\mathrm{BCY}}} \lfloor (i + k) / n
\rfloor$ (line 551). -/
def znLegExpA (lam : YoungDiagram) (k n : ℕ) : ℤ := ∑ p ∈ lam.bcyCells, (((p.1 + k) / n : ℕ) : ℤ)
theorem znLegExpA_def (lam : YoungDiagram) (k n : ℕ) :
    znLegExpA lam k n = ∑ p ∈ lam.bcyCells, (((p.1 + k) / n : ℕ) : ℤ) := by rfl
@[simp] theorem znLegExpA_bot (k n : ℕ) : znLegExpA ⊥ k n = 0 := by simp [znLegExpA_def]

/-- Leg monomial factor $\tilde{q}^{-A_\lambda} = \prod_{k = 0}^{n - 1} \tilde{q}_k^{-A_\lambda(k,
n)}$ (line 550). -/
noncomputable def znLegFactorA (n : ℕ) (lam : YoungDiagram) : FormalSeriesField (ZMod n) :=
  ∏ k : Fin n, (znQ n (k.1 : ZMod n)) ^ (-znLegExpA lam k.1 n)
theorem znLegFactorA_def (n : ℕ) (lam : YoungDiagram) :
    znLegFactorA n lam = ∏ k : Fin n, (znQ n (k.1 : ZMod n)) ^ (-znLegExpA lam k.1 n) := by rfl
@[simp] theorem znLegFactorA_bot (n : ℕ) : znLegFactorA n ⊥ = 1 := by simp [znLegFactorA_def]
theorem znLegFactorA_ne_zero (n : ℕ) (lam : YoungDiagram) : znLegFactorA n lam ≠ 0 :=
  znLegFactorA_def n lam ▸ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ (znQ_ne_zero n _)

/-- Color-residue box count $|\nu|_{\overline{k}} = |\{(i, j) \in \nu_{\mathrm{BCY}} \mid i - j
\equiv k \pmod{n}\}|$ (line 552). -/
def znDiagColorCount (n : ℕ) (ν : YoungDiagram) (k : ZMod n) : ℕ :=
  (ν.bcyCells.filter fun p ↦ (p.1 : ZMod n) - (p.2 : ZMod n) = k).card
theorem znDiagColorCount_def (n : ℕ) (ν : YoungDiagram) (k : ZMod n) :
    znDiagColorCount n ν k =
      (ν.bcyCells.filter fun p ↦ (p.1 : ZMod n) - (p.2 : ZMod n) = k).card := by rfl
@[simp] theorem znDiagColorCount_bot (n : ℕ) (k : ZMod n) : znDiagColorCount n ⊥ k = 0 := by
  simp [znDiagColorCount_def]

/-- The $(i, j)$-hook cell set inside `ν.bcyCells` for `p = (i, j)`:
$\{(i', j) \mid i \le i' < \nu_j\} \cup \{(i, j') \mid j < j' < \nu'_i\}$. -/
def bcyHookCells (ν : YoungDiagram) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico p.1 (ν.rowLen p.2)).map ⟨fun i' ↦ (i', p.2), fun _ _ h ↦ (Prod.mk.inj h).1⟩) ∪
    ((Finset.Ico (p.2 + 1) (ν.colLen p.1)).map ⟨fun j' ↦ (p.1, j'), fun _ _ h ↦ (Prod.mk.inj h).2⟩)
theorem bcyHookCells_def (ν : YoungDiagram) (p : ℕ × ℕ) :
    bcyHookCells ν p =
      ((Finset.Ico p.1 (ν.rowLen p.2)).map ⟨fun i' ↦ (i', p.2), fun _ _ h ↦ (Prod.mk.inj h).1⟩) ∪
        ((Finset.Ico (p.2 + 1) (ν.colLen p.1)).map
          ⟨fun j' ↦ (p.1, j'), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by rfl

/-- Hook color multiplicity $h^k_\nu(i, j)$ counting cells of color $\overline{k} \in \mathbb{Z}_n$
in `bcyHookCells ν p` (line 553). -/
def znHookColorCount (n : ℕ) (ν : YoungDiagram) (p : ℕ × ℕ) (k : ZMod n) : ℕ :=
  ((bcyHookCells ν p).filter fun q ↦ (q.1 : ZMod n) - (q.2 : ZMod n) = k).card
theorem znHookColorCount_def (n : ℕ) (ν : YoungDiagram) (p : ℕ × ℕ) (k : ZMod n) :
    znHookColorCount n ν p k =
      ((bcyHookCells ν p).filter fun q ↦ (q.1 : ZMod n) - (q.2 : ZMod n) = k).card := by rfl

/-- As `q` traverses `bcyHookCells ν p` for `p ∈ ν.bcyCells`, the content difference `q.1 - q.2`
bijects onto `[p.1 - ν.colLen p.1 + 1, ν.rowLen p.2 - p.2 - 1]`. -/
theorem image_sub_bcyHookCells {ν : YoungDiagram} {p : ℕ × ℕ} (hp : p ∈ ν.bcyCells) :
    Set.InjOn (fun q : ℕ × ℕ ↦ (q.1 : ℤ) - (q.2 : ℤ)) (bcyHookCells ν p) ∧
      (bcyHookCells ν p).image (fun q : ℕ × ℕ ↦ (q.1 : ℤ) - (q.2 : ℤ)) =
        Finset.Icc ((p.1 : ℤ) - (ν.colLen p.1 : ℤ) + 1) ((ν.rowLen p.2 : ℤ) - (p.2 : ℤ) - 1) := by
  have hrow : p.1 < ν.rowLen p.2 := YoungDiagram.memBCY_iff.mp (YoungDiagram.mem_bcyCells.mp hp)
  have hcol := YoungDiagram.memBCY_iff_lt_colLen.mp (YoungDiagram.mem_bcyCells.mp hp)
  have hmem {q : ℕ × ℕ} : q ∈ bcyHookCells ν p ↔
      (p.1 ≤ q.1 ∧ q.1 < ν.rowLen p.2 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ p.2 + 1 ≤ q.2 ∧ q.2 < ν.colLen p.1) := by
    simp only [bcyHookCells_def, Finset.mem_union, Finset.mem_map, Finset.mem_Ico]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2, hq⟩ ↦ Or.inl ⟨q.1, ⟨h1, h2⟩,
        Prod.ext rfl hq.symm⟩) fun ⟨hq, h1, h2⟩ ↦ Or.inr ⟨q.2, ⟨h1, h2⟩, Prod.ext hq.symm rfl⟩⟩
    rcases h with ⟨_, ⟨h1, h2⟩, rfl⟩ | ⟨_, ⟨h1, h2⟩, rfl⟩ <;> [exact Or.inl ⟨h1, h2, rfl⟩;
      exact Or.inr ⟨rfl, h1, h2⟩]
  refine ⟨fun q₁ h₁ q₂ h₂ heq ↦ ?_, Finset.ext fun m ↦ ?_⟩
  · rw [Finset.mem_coe, hmem] at h₁ h₂
    rcases h₁ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases h₂ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      ext <;> dsimp only at heq <;> omega
  · simp only [Finset.mem_image, hmem, Finset.mem_Icc]
    refine ⟨fun ⟨q, hq, hm⟩ ↦ by rcases hq with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega,
      fun ⟨hlow, hhigh⟩ ↦ ?_⟩
    by_cases hmid : (p.1 : ℤ) - (p.2 : ℤ) ≤ m
    · exact ⟨((m + p.2).toNat, p.2), Or.inl ⟨by omega, by omega, rfl⟩, by dsimp only; omega⟩
    · exact ⟨(p.1, (p.1 - m).toNat), Or.inr ⟨rfl, by omega, by omega⟩, by dsimp only; omega⟩

/-- **Hook-product identity**: for every cell `p ∈ ν.bcyCells`,
$\prod_{k \in \mathbb{Z}_n} \tilde{q}_k^{h^k_\nu(p)} =
\tilde{\mathbf{q}}_{\nu_{p_2} - p_2 - 1} / \tilde{\mathbf{q}}_{p_1 - \nu'_{p_1}}$. -/
theorem znHookProduct_eq_znBoldQ_div (n : ℕ) [NeZero n] {ν : YoungDiagram} {p : ℕ × ℕ}
    (hp : p ∈ ν.bcyCells) :
    (∏ k : ZMod n, (znQ n k) ^ (znHookColorCount n ν p k)) =
      znBoldQ n ((ν.rowLen p.2 : ℤ) - (p.2 : ℤ) - 1) /
        znBoldQ n ((p.1 : ℤ) - (ν.colLen p.1 : ℤ)) := by
  have := YoungDiagram.memBCY_iff.mp (YoungDiagram.mem_bcyCells.mp hp)
  have := YoungDiagram.memBCY_iff_lt_colLen.mp (YoungDiagram.mem_bcyCells.mp hp)
  obtain ⟨hinj, himg⟩ := image_sub_bcyHookCells hp
  have hfiber : (∏ k : ZMod n, (znQ n k) ^ (znHookColorCount n ν p k)) =
      ∏ q ∈ bcyHookCells ν p, znQ n ((q.1 : ZMod n) - (q.2 : ZMod n)) := by
    simp_rw [znHookColorCount_def, ← Finset.prod_const]
    refine (Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun q hq ↦ ?_).trans
      (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _)
    rw [(Finset.mem_filter.mp hq).2]
  rw [hfiber, znBoldQ_div_znBoldQ_of_le n (by omega), ← himg, Finset.prod_image hinj]
  exact Finset.prod_congr rfl fun q _ ↦ by push_cast; rfl

/-- Hook product factor $H_\nu = \prod_{(i, j) \in \nu_{\mathrm{BCY}}} (1 - \prod_{k = 0}^{n - 1}
\tilde{q}_k^{h^k_\nu(i, j)})^{-1}$ (line 565). -/
noncomputable def znFactorH (n : ℕ) [NeZero n] (ν : YoungDiagram) : FormalSeriesField (ZMod n) :=
  ∏ p ∈ ν.bcyCells, (1 - ∏ k : ZMod n, (znQ n k) ^ (znHookColorCount n ν p k))⁻¹
theorem znFactorH_def (n : ℕ) [NeZero n] (ν : YoungDiagram) :
    znFactorH n ν =
      ∏ p ∈ ν.bcyCells, (1 - ∏ k : ZMod n, (znQ n k) ^ (znHookColorCount n ν p k))⁻¹ := by rfl
@[simp] theorem znFactorH_bot (n : ℕ) [NeZero n] : znFactorH n ⊥ = 1 := by simp [znFactorH_def]

/-- Rewriting `znFactorH n ν` as a product over Maya edge-sequence hook inversions of
`ν.transpose`. -/
theorem znFactorH_eq_prod_edgeHookInversions (n : ℕ) [NeZero n] (ν : YoungDiagram) :
    znFactorH n ν = ∏ inv ∈ ν.transpose.edgeHookInversions,
      (1 - znBoldQ n (-inv.1 - 1) / znBoldQ n (-inv.2 - 1))⁻¹ := by
  rw [znFactorH_def, ν.transpose.prod_edgeHookInversions, YoungDiagram.bcyCells_def]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [znHookProduct_eq_znBoldQ_div n (by rwa [YoungDiagram.bcyCells_def]),
    YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose]; congr 2; ring_nf

/-- Zero-leg closed-form $\mathbb{Z}_n$-vertex expression
$V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_n} = \mathbf{M}(1, \tilde{q})^n
\prod_{0 < a \le b < n} \widetilde{\mathbf{M}}(\tilde{q}_a \cdots \tilde{q}_b, \tilde{q})$
(line 564). -/
noncomputable def znZeroLegFormula (n : ℕ) [NeZero n] : FormalSeriesField (ZMod n) :=
  macMahon 1 (znTotalQ n) ^ n * ∏ a ∈ Finset.Ico 1 n, ∏ b ∈ Finset.Ico a n,
    macMahonTilde (∏ c ∈ Finset.Icc a b, znQ n (c : ZMod n)) (znTotalQ n)
theorem znZeroLegFormula_def (n : ℕ) [NeZero n] :
    znZeroLegFormula n = macMahon 1 (znTotalQ n) ^ n * ∏ a ∈ Finset.Ico 1 n, ∏ b ∈ Finset.Ico a n,
      macMahonTilde (∏ c ∈ Finset.Icc a b, znQ n (c : ZMod n)) (znTotalQ n) := by rfl

/-- At $n = 4$, `znZeroLegFormula 4` coincides with `z4ZeroLegFormula` from `MacMahonRatios.lean`.
-/
theorem znZeroLegFormula_four_eq_z4ZeroLegFormula :
    znZeroLegFormula 4 = z4ZeroLegFormula (znQ 4 0) (znQ 4 1) (znQ 4 2) (znQ 4 3) := by
  have htot : znTotalQ 4 = znQ 4 0 * znQ 4 1 * znQ 4 2 * znQ 4 3 := by
    rw [znTotalQ_def, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
    simp only [Finset.prod_insert (by decide : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4))),
      Finset.prod_insert (by decide : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4))),
      Finset.prod_insert (by decide : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4))),
      Finset.prod_singleton]; ring
  change znZeroLegFormula 4 =
    let q := znQ 4 0 * znQ 4 1 * znQ 4 2 * znQ 4 3
    macMahon 1 q ^ 4 * macMahonTilde (znQ 4 1) q * macMahonTilde (znQ 4 2) q *
      macMahonTilde (znQ 4 3) q * macMahonTilde (znQ 4 1 * znQ 4 2) q *
      macMahonTilde (znQ 4 2 * znQ 4 3) q * macMahonTilde (znQ 4 1 * znQ 4 2 * znQ 4 3) q
  dsimp only
  rw [znZeroLegFormula_def, htot, show Finset.Ico 1 4 = {1, 2, 3} by decide]
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.prod_singleton,
    show Finset.Ico 1 4 = {1, 2, 3} by decide, show Finset.Ico 2 4 = {2, 3} by decide,
    show Finset.Ico 3 4 = {3} by decide, show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
    show Finset.Icc 2 2 = ({2} : Finset ℕ) by decide,
    show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide,
    show Finset.Icc 3 3 = ({3} : Finset ℕ) by decide]
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.prod_singleton]
  rw [show ((1 : ℕ) : ZMod 4) = 1 from rfl, show ((2 : ℕ) : ZMod 4) = 2 from rfl,
    show ((3 : ℕ) : ZMod 4) = 3 from rfl,
    show znQ 4 1 * (znQ 4 2 * znQ 4 3) = znQ 4 1 * znQ 4 2 * znQ 4 3 by ring]; ring

/-- Orbifold zero-leg shift product $O_\nu$ (line 566). -/
noncomputable def znFactorO (n : ℕ) [NeZero n] (ν : YoungDiagram) : FormalSeriesField (ZMod n) :=
  ∏ k : ZMod n, (znShiftEquiv n k (znZeroLegFormula n)) ^
    (-2 * (znDiagColorCount n ν k : ℤ) + (znDiagColorCount n ν (k + 1) : ℤ) +
      (znDiagColorCount n ν (k - 1) : ℤ))
theorem znFactorO_def (n : ℕ) [NeZero n] (ν : YoungDiagram) :
    znFactorO n ν = ∏ k : ZMod n, (znShiftEquiv n k (znZeroLegFormula n)) ^
      (-2 * (znDiagColorCount n ν k : ℤ) + (znDiagColorCount n ν (k + 1) : ℤ) +
        (znDiagColorCount n ν (k - 1) : ℤ)) := by rfl
@[simp] theorem znFactorO_bot (n : ℕ) [NeZero n] : znFactorO n ⊥ = 1 := by simp [znFactorO_def]

/-- Denominator-clearing monomial $W_0 = \prod_{s = 0}^{\eta_0 - 1} \tilde{q}_{-s}$ in
`MvPowerSeries (ZMod n) ℚ`. -/
noncomputable def znClearW (n : ℕ) (η : YoungDiagram) : MvPowerSeries (ZMod n) ℚ :=
  ∏ s ∈ Finset.range (η.rowLen 0), MvPowerSeries.X (-(s : ZMod n))
theorem znClearW_def (n : ℕ) (η : YoungDiagram) :
    znClearW n η = ∏ s ∈ Finset.range (η.rowLen 0), MvPowerSeries.X (-(s : ZMod n)) := by rfl
/-- Cleared skew-Schur evaluation variable $w_r = W_0 \cdot \tilde{\mathbf{q}}_{r - \eta_r}$ in
`MvPowerSeries (ZMod n) ℚ`. -/
noncomputable def znClearedVar (n : ℕ) (η : YoungDiagram) (r : ℕ) :
    MvPowerSeries (ZMod n) ℚ :=
  let u : ℤ := (r : ℤ) - (η.rowLen r : ℤ)
  if 0 ≤ u then znClearW n η * ∏ s ∈ Finset.Icc 1 u.toNat, MvPowerSeries.X (s : ZMod n)
  else ∏ s ∈ Finset.Ico (-u).toNat (η.rowLen 0), MvPowerSeries.X (-(s : ZMod n))
theorem algebraMap_znClearW_ne_zero (n : ℕ) (η : YoungDiagram) :
    algebraMap (MvPowerSeries (ZMod n) ℚ) (FormalSeriesField (ZMod n)) (znClearW n η) ≠ 0 := by
  rw [znClearW_def, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ qVar_ne_zero _
theorem algebraMap_znClearedVar (n : ℕ) (η : YoungDiagram) (r : ℕ) :
    algebraMap (MvPowerSeries (ZMod n) ℚ) (FormalSeriesField (ZMod n)) (znClearedVar n η r) =
      algebraMap (MvPowerSeries (ZMod n) ℚ) (FormalSeriesField (ZMod n)) (znClearW n η) *
        znBoldQ n ((r : ℤ) - (η.rowLen r : ℤ)) := by
  dsimp only [znClearedVar]; set u : ℤ := (r : ℤ) - (η.rowLen r : ℤ)
  have hle0 : η.rowLen r ≤ η.rowLen 0 := η.rowLen_anti 0 r (Nat.zero_le r)
  by_cases hu : 0 ≤ u
  · rw [ite_eq_left hu, znBoldQ_of_nonneg n hu, map_mul, map_prod]; rfl
  · rw [ite_eq_right hu, znBoldQ_of_neg n (not_le.mp hu), znClearW_def,
      show Finset.range (η.rowLen 0) = Finset.range (-u).toNat ∪ Finset.Ico (-u).toNat (η.rowLen 0)
        by ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.prod_union (Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
        rw [Finset.mem_range] at hs1; rw [Finset.mem_Ico] at hs2; omega), map_mul, map_prod,
      map_prod]
    simp_rw [← qVar_def, ← znQ_def]
    rw [mul_right_comm, mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ znQ_ne_zero n _),
      one_mul]
private lemma prod_X_eq_monomial_sum {σ ι : Type*} (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (MvPowerSeries.X (f i) : MvPowerSeries σ ℚ)) =
      monomial (∑ i ∈ s, Finsupp.single (f i) 1) (1 : ℚ) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_def, monomial_mul_monomial, one_mul]
private lemma coeff_prod_X_eq_zero_of_lt {σ ι : Type*} (s : Finset ι) (f : ι → σ)
    {d : σ →₀ ℕ} (hd : d.degree < s.card) :
    coeff d (∏ i ∈ s, (MvPowerSeries.X (f i) : MvPowerSeries σ ℚ)) = 0 := by
  classical rw [prod_X_eq_monomial_sum, coeff_monomial, ite_eq_right_iff]; intro heq
  have hdeg := congrArg Finsupp.degree heq; rw [map_sum] at hdeg
  simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one] at hdeg; omega
private lemma coeff_znClearedVar_eq_zero_of_lt (n : ℕ) (η : YoungDiagram) {r : ℕ}
    {d : ZMod n →₀ ℕ} (hd : d.degree < r) : coeff d (znClearedVar n η r) = 0 := by
  dsimp only [znClearedVar]; set u : ℤ := (r : ℤ) - (η.rowLen r : ℤ)
  have hle0 : η.rowLen r ≤ η.rowLen 0 := η.rowLen_anti 0 r (Nat.zero_le r)
  by_cases hu : 0 ≤ u
  · classical rw [ite_eq_left hu, coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at hdeg
    by_cases hp1 : p.1.degree < η.rowLen 0
    · rw [znClearW_def, coeff_prod_X_eq_zero_of_lt _ _ (by simpa using hp1), zero_mul]
    · rw [coeff_prod_X_eq_zero_of_lt _ _ (by simp; omega), mul_zero]
  · rw [ite_eq_right hu]; exact coeff_prod_X_eq_zero_of_lt _ _ (by simp; omega)
private lemma coeff_mul_znClearedVar_eq_zero_of_lt (n : ℕ) (η : YoungDiagram)
    (g : MvPowerSeries (ZMod n) ℚ) {r : ℕ} {d : ZMod n →₀ ℕ} (hd : d.degree < r) :
    coeff d (g * znClearedVar n η r) = 0 := by
  classical rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at hdeg
  rw [coeff_znClearedVar_eq_zero_of_lt n η (by omega), mul_zero]
private lemma coeff_aeval_skewSchurPoly_znClearedVar_succ (n : ℕ)
    (outer inner η : YoungDiagram) {M : ℕ} {d : ZMod n →₀ ℕ} (hd : d.degree < M) :
    coeff d (MvPolynomial.aeval (fun r : Fin (M + 1) ↦ znClearedVar n η r.1)
        (TauCeti.skewSchurPoly (M + 1) ℚ inner outer)) =
      coeff d (MvPolynomial.aeval (fun r : Fin M ↦ znClearedVar n η r.1)
        (TauCeti.skewSchurPoly M ℚ inner outer)) := by
  let ev : MvPolynomial (Fin M) ℚ →ₐ[ℚ] MvPowerSeries (ZMod n) ℚ :=
    MvPolynomial.aeval (fun r : Fin M ↦ znClearedVar n η r.1)
  have hzero : ev (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin M → _) 0)
      (TauCeti.skewSchurPoly (M + 1) ℚ inner outer)) =
      ev (TauCeti.skewSchurPoly M ℚ inner outer) := by rw [TauCeti.aeval_snoc_zero_skewSchurPoly]
  let snocFn : Fin (M + 1) → MvPowerSeries (ZMod n) ℚ :=
    Fin.snoc (fun r : Fin M ↦ znClearedVar n η r.1) 0
  have hcomp : ev.comp (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin M → _) 0)) =
      MvPolynomial.aeval snocFn :=
    MvPolynomial.algHom_ext fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [ev, snocFn]
  have hev := DFunLike.congr_fun hcomp (TauCeti.skewSchurPoly (M + 1) ℚ inner outer)
  simp only [AlgHom.comp_apply] at hev
  rw [← hzero, hev, TauCeti.skewSchurPoly_eq_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
    ← (show (∏ i : Fin M, znClearedVar n η i.castSucc.1 ^ T.weight i.castSucc) =
      ∏ i : Fin M, snocFn i.castSucc ^ T.weight i.castSucc by simp [snocFn]),
    show snocFn (Fin.last M) = 0 by simp [snocFn]]
  rcases Nat.eq_zero_or_pos (T.weight (Fin.last M)) with hw | hw
  · simp [hw]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    rw [hk, zero_pow (Nat.succ_ne_zero k), mul_zero, map_zero, pow_succ, ← mul_assoc]
    exact coeff_mul_znClearedVar_eq_zero_of_lt n η _ hd
/-- Degreewise-stabilized cleared skew-Schur series in `MvPowerSeries (ZMod n) ℚ`. -/
noncomputable def znSkewSchurCleared (n : ℕ) (outer inner η : YoungDiagram) :
    MvPowerSeries (ZMod n) ℚ :=
  fun d ↦ coeff d (MvPolynomial.aeval (fun r : Fin (d.degree + 1) ↦ znClearedVar n η r.1)
    (TauCeti.skewSchurPoly (d.degree + 1) ℚ inner outer))
theorem coeff_znSkewSchurCleared_eq (n : ℕ) (outer inner η : YoungDiagram)
    {d : ZMod n →₀ ℕ} {M : ℕ} (hM : d.degree < M) :
    coeff d (znSkewSchurCleared n outer inner η) =
      coeff d (MvPolynomial.aeval (fun r : Fin M ↦ znClearedVar n η r.1)
        (TauCeti.skewSchurPoly M ℚ inner outer)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hM); clear hM
  induction k with
  | zero => rfl
  | succ k ih => rw [ih, ← add_assoc]; exact (coeff_aeval_skewSchurPoly_znClearedVar_succ n
      outer inner η (d := d) (M := d.degree + 1 + k) (by omega)).symm

/-- **Formal infinite-variable skew Schur specialization**
$s_{\mathrm{outer}/\mathrm{inner}}(\tilde{\mathbf{q}}_{\bullet - \eta})$ in
`FormalSeriesField (ZMod n)` (lines 546 & 560). -/
noncomputable def znSkewSchurEval (n : ℕ) (outer inner η : YoungDiagram) :
    FormalSeriesField (ZMod n) :=
  algebraMap (MvPowerSeries (ZMod n) ℚ) (FormalSeriesField (ZMod n))
      (znSkewSchurCleared n outer inner η) /
    (algebraMap (MvPowerSeries (ZMod n) ℚ) (FormalSeriesField (ZMod n)) (znClearW n η)) ^
      (outer.card - inner.card)
theorem znSkewSchurEval_def (n : ℕ) (outer inner η : YoungDiagram) :
    znSkewSchurEval n outer inner η =
      algebraMap (MvPowerSeries (ZMod n) ℚ) (FormalSeriesField (ZMod n))
          (znSkewSchurCleared n outer inner η) /
        (algebraMap (MvPowerSeries (ZMod n) ℚ) (FormalSeriesField (ZMod n)) (znClearW n η)) ^
          (outer.card - inner.card) := by rfl

/-- When `inner` is not contained in `outer`, `znSkewSchurEval n outer inner η = 0` (line 562). -/
theorem znSkewSchurEval_of_not_le (n : ℕ) {outer inner : YoungDiagram}
    (h : ¬ inner ≤ outer) (η : YoungDiagram) : znSkewSchurEval n outer inner η = 0 := by
  have h0 : znSkewSchurCleared n outer inner η = 0 := by
    ext d; change coeff d (MvPolynomial.aeval _ (TauCeti.skewSchurPoly _ ℚ inner outer)) = 0
    rw [TauCeti.skewSchurPoly_eq_zero_of_not_le h, map_zero, map_zero]
  rw [znSkewSchurEval_def, h0, map_zero, zero_div]

@[simp] theorem znSkewSchurEval_self (n : ℕ) (η ν : YoungDiagram) :
    znSkewSchurEval n η η ν = 1 := by
  have h1 : znSkewSchurCleared n η η ν = 1 := by
    ext d; change coeff d (MvPolynomial.aeval _ (TauCeti.skewSchurPoly _ ℚ η η)) = coeff d 1
    rw [TauCeti.skewSchurPoly_self, map_one]
  rw [znSkewSchurEval_def, h1, Nat.sub_self, pow_zero, map_one, div_one]

end BCYNotations

end Papers.arxiv_2512_24196
