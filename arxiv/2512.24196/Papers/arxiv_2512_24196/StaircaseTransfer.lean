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

public import Papers.arxiv_2512_24196.TransferMatrix
public import Papers.arxiv_2512_24196.OrbifoldZnNotations

/-!
# Weight Operators and Staircase Transfer-Matrix Factorizations (`arXiv:2512.24196v2`, Section 4.1)

Second half of Section 4.1 (lines 1926–2295) of Yijie Lin, *"On the 1-leg Donaldson-Thomas
$\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), under standard Lean axioms:

1. **Color weight operators**: `diagCellCount` ($|\nu|_k$), Eq. (26) (`tildeQOp`), `mhoCount`
   ($\mho(k, \nu)$), Eq. (27) (`barQOp`), `z4ToZ2Z2Equiv`, `z4InZ2Z2`, and `hatQOp` / `rpcMinusQOp`.
2. **General $1$-leg operator products**: Lemma 4.1 (`lemma4_1_dtZ2Z2Vertex_operator_prod`),
   Lemma 4.4 (`lemma4_4_rpcGenFunPlus_operator_prod`, `lemma4_4_rpcGenFunMinus_operator_prod`),
   Remarks 4.5–4.6 (`remark4_5_rpcGenFunL_eq`, `remark4_6_dtZ2Z2_and_rpcPlus_paired`), Eq. (28)
   (`eq28_z4InZ2Z2_operator_prod`), and `IsOrderPreservingSeriesHom` covariance.
3. **Staircase weight relations**: Lemma 4.8 (`lemma4_8_rpcGenFunPlus_eq_minus_staircase`),
   `\label{v-color1}`–`\label{v-color2}`, Lemma 4.10 (`lemma4_10_mho_sub_diagCellCount_mod_two`),
   Lemma 4.11 (`lemma4_11_tildeQOp_staircase`), and Cor. 4.12 (`cor4_12_barQOp_eq_tildeQOp_swap`).
4. **Factored staircase products**: Lemmas 4.13–4.15 (`\label{Z2Z2-0}`, and $m \equiv 2, 3 \pmod
4$) and Remark 4.16 (`remark4_16_macMahon_identity1`;
   ratios $\mathbf{M}_0, \mathbf{M}_1, \mathbf{M}_2, \widehat{\mathbf{M}}_1, \widehat{\mathbf{M}}_2$
   are in `MacMahonRatios.lean`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2512_24196
open scoped BigOperators
open MvPowerSeries (coeff constantCoeff FormalSeriesField IsFormalQPair macMahon qPochhammerInf
  renameFormalSeriesFieldEquiv)
open AlgebraicGeometry

/-! ### 1. Color weight operators and $\mathbb{Z}_4 \simeq \mathbb{Z}_2\times\mathbb{Z}_2$ map -/
section WeightOperators
variable {σ : Type*}
private lemma antiDiagSliceColor_eq (k : ℤ) (i j : ℕ) : antiDiagSliceColor k i j =
    if k % 2 = 0 then (if (i + j) % 2 = 0 then (0, 0) else (1, 1)) else if 0 < k then
      (if (i + j) % 2 = 0 then (0, 1) else (1, 0))
    else (if (i + j) % 2 = 0 then (1, 0) else (0, 1)) := rfl
private lemma diagSliceColor_eq (k : ℤ) : diagSliceColor k = if k % 4 = 0 then (0, 0)
    else if k % 4 = 1 then (0, 1) else if k % 4 = 2 then (1, 1) else (1, 0) := rfl
/-- Number $|\nu|_k = |\{(i, j) \in \nu_{\mathrm{BCY}} \mid i - j = k\}|$ of diagonal-$k$ cells. -/
@[expose] def diagCellCount (ν : YoungDiagram) (k : ℤ) : ℕ := ν.bcyDiagCount k
theorem diagCellCount_def (ν : YoungDiagram) (k : ℤ) : diagCellCount ν k =
    (ν.bcyCells.filter fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = k).card := ν.bcyDiagCount_def k
theorem diagCellCount_eq_bcyDiagCount (ν : YoungDiagram) (k : ℤ) :
    diagCellCount ν k = ν.bcyDiagCount k := rfl
@[simp] theorem diagCellCount_bot (k : ℤ) : diagCellCount ⊥ k = 0 := YoungDiagram.bcyDiagCount_bot k
/-- Ordered checkerboard color pair $(g_0, g_1)$ of $\widetilde{Q}_{k,\nu}$ in Eq. (26). -/
@[expose] def tildeColorPair (ν : YoungDiagram) (k : ℤ) : Z2Z2 × Z2Z2 :=
  if k % 2 = 0 then if diagCellCount ν k % 2 = 0 then (color0, colorC) else (colorC, color0)
  else if (0 < k ∧ diagCellCount ν k % 2 = 0) ∨ (k < 0 ∧ diagCellCount ν k % 2 = 1) then
    (colorA, colorB) else (colorB, colorA)
theorem tildeColorPair_def (ν : YoungDiagram) (k : ℤ) : tildeColorPair ν k = if k % 2 = 0 then
    if diagCellCount ν k % 2 = 0 then (color0, colorC) else (colorC, color0)
  else if (0 < k ∧ diagCellCount ν k % 2 = 0) ∨ (k < 0 ∧ diagCellCount ν k % 2 = 1) then
    (colorA, colorB) else (colorB, colorA) := rfl
/-- **Equation (26) (`\label{Z2Z2coloring}`, lines 1926–1935)**: weight $\widetilde{Q}_{k,\nu}$. -/
@[expose] noncomputable def tildeQOp (q : Z2Z2 → MvPowerSeries σ ℚ) (k : ℤ) (ν : YoungDiagram) :
    CompEnd (MvPowerSeries σ ℚ) := z2z2CheckerWeight q (tildeColorPair ν k).1 (tildeColorPair ν k).2
theorem tildeQOp_def (q : Z2Z2 → MvPowerSeries σ ℚ) (k : ℤ) (ν : YoungDiagram) :
    tildeQOp q k ν = z2z2CheckerWeight q (tildeColorPair ν k).1 (tildeColorPair ν k).2 := rfl
/-- Six-clause piecewise characterization of $\widetilde{Q}_{k,\nu}$ matching Eq. (26). -/
theorem eq26_tildeQOp_piecewise (q : Z2Z2 → MvPowerSeries σ ℚ) (k : ℤ) (ν : YoungDiagram) :
    (k % 2 = 0 → diagCellCount ν k % 2 = 0 → tildeQOp q k ν = z2z2CheckerWeight q color0 colorC) ∧
    (k % 2 = 0 → diagCellCount ν k % 2 = 1 → tildeQOp q k ν = z2z2CheckerWeight q colorC color0) ∧
    (k % 2 = 1 → 0 < k → diagCellCount ν k % 2 = 0 →
      tildeQOp q k ν = z2z2CheckerWeight q colorA colorB) ∧
    (k % 2 = 1 → k < 0 → diagCellCount ν k % 2 = 1 →
      tildeQOp q k ν = z2z2CheckerWeight q colorA colorB) ∧
    (k % 2 = 1 → 0 < k → diagCellCount ν k % 2 = 1 →
      tildeQOp q k ν = z2z2CheckerWeight q colorB colorA) ∧
    (k % 2 = 1 → k < 0 → diagCellCount ν k % 2 = 0 →
      tildeQOp q k ν = z2z2CheckerWeight q colorB colorA) := by
  dsimp only [tildeQOp, tildeColorPair]; refine ⟨fun a b ↦ by simp [a, b], fun a b ↦ by simp [a, b],
    fun a b c ↦ by simp [a, b, c], fun a b c ↦ by simp [a, b, c], fun a b c ↦ by simp [a, b, c,
      show ¬(k < 0) by omega], fun a b c ↦ by simp [a, b, c, show ¬(0 < k) by omega]⟩
/-- Agreement of `z2z2Coloring` along `ν.sliceRay m` with `tildeColorPair ν m`. -/
theorem z2z2Coloring_sliceRay_eq_tildeColorPair (ν : YoungDiagram) (m : ℤ) (r z : ℕ) :
    z2z2Coloring ((ν.sliceRay m r).1, (ν.sliceRay m r).2, z) =
      if (r + z) % 2 = 0 then (tildeColorPair ν m).1 else (tildeColorPair ν m).2 := by
  have hz (n : ℕ) : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by
    rw [show n = 2 * (n / 2) + n % 2 by omega]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
  rw [z2z2Coloring_sliceCell, z2z2Coloring_sliceOrigin, ← diagCellCount_eq_bcyDiagCount,
    tildeColorPair_def, hz (r + z), hz (diagCellCount ν m), hz m.toNat, hz (-m).toNat]
  by_cases hm : m % 2 = 0
  · rw [show m.toNat % 2 = 0 by omega, show (-m).toNat % 2 = 0 by omega]
    rcases Nat.mod_two_eq_zero_or_one (r + z) with hp | hp <;> rcases Nat.mod_two_eq_zero_or_one
      (diagCellCount ν m) with hd | hd <;> simp only [hp, hd, hm, ↓reduceIte] <;> decide
  · rcases (by omega : m < 0 ∨ 0 < m) with h | h
    · simp only [h, show ¬(0 < m) by omega, show m.toNat % 2 = 0 by omega, show (-m).toNat % 2 = 1
        by omega]; rcases Nat.mod_two_eq_zero_or_one (r + z) with hp | hp <;>
        rcases Nat.mod_two_eq_zero_or_one (diagCellCount ν m) with hd | hd <;>
        simp only [hp, hd, hm, ↓reduceIte] <;> decide
    · simp only [h, show ¬(m < 0) by omega, show m.toNat % 2 = 1 by omega, show (-m).toNat % 2 = 0
        by omega]; rcases Nat.mod_two_eq_zero_or_one (r + z) with hp | hp <;>
        rcases Nat.mod_two_eq_zero_or_one (diagCellCount ν m) with hd | hd <;>
        simp only [hp, hd, hm, ↓reduceIte] <;> decide
/-- Origin-color parity counter $\mho(k, \nu)$ of $\widetilde{\bm{\wp}}_\pi(\nu)_k$. -/
@[expose] def mhoCount (k : ℤ) (ν : YoungDiagram) : ℕ := if k % 2 = 0 then
    if k ≤ 0 then rho1 ν + rho2 ν - eps1 ν (-(k / 2) - 1) - eps2 ν (-(k / 2) - 1)
    else rho1 ν + rho2 ν - eps3 ν (k / 2) - eps4 ν (k / 2)
  else if k ≤ 0 then rho1 ν + rho2 ν - eps1 ν (-((k + 1) / 2)) - eps2 ν (-((k + 1) / 2) - 1)
    else rho1 ν + rho2 ν - eps3 ν ((k + 1) / 2 - 1) - eps4 ν ((k + 1) / 2)
theorem mhoCount_def (k : ℤ) (ν : YoungDiagram) : mhoCount k ν = if k % 2 = 0 then
    if k ≤ 0 then rho1 ν + rho2 ν - eps1 ν (-(k / 2) - 1) - eps2 ν (-(k / 2) - 1)
    else rho1 ν + rho2 ν - eps3 ν (k / 2) - eps4 ν (k / 2)
  else if k ≤ 0 then rho1 ν + rho2 ν - eps1 ν (-((k + 1) / 2)) - eps2 ν (-((k + 1) / 2) - 1)
    else rho1 ν + rho2 ν - eps3 ν ((k + 1) / 2 - 1) - eps4 ν ((k + 1) / 2) := rfl
@[simp] theorem mhoCount_bot (k : ℤ) : mhoCount k ⊥ = 0 := by dsimp [mhoCount]; split_ifs <;> simp
/-- Exact integer-subtraction formula for `mhoCount` matching lines 1978–1983. -/
theorem natCast_mhoCount (k : ℤ) (ν : YoungDiagram) : (mhoCount k ν : ℤ) = if k % 2 = 0 then
    if k ≤ 0 then (rho1 ν : ℤ) + rho2 ν - eps1 ν (-(k / 2) - 1) - eps2 ν (-(k / 2) - 1)
    else (rho1 ν : ℤ) + rho2 ν - eps3 ν (k / 2) - eps4 ν (k / 2)
  else if k ≤ 0 then (rho1 ν : ℤ) + rho2 ν - eps1 ν (-((k + 1) / 2)) - eps2 ν (-((k + 1) / 2) - 1)
    else (rho1 ν : ℤ) + rho2 ν - eps3 ν ((k + 1) / 2 - 1) - eps4 ν ((k + 1) / 2) := by
  dsimp only [mhoCount]; split_ifs <;> first
    | (have := eps1_le_rho2 ν (-(k / 2) - 1); have := eps2_le_rho1 ν (-(k / 2) - 1); omega)
    | (have := eps3_le_rho2 ν (k / 2); have := eps4_le_rho1 ν (k / 2); omega)
    | (have := eps1_le_rho2 ν (-((k + 1) / 2)); have := eps2_le_rho1 ν (-((k + 1) / 2) - 1); omega)
    | (have := eps3_le_rho2 ν ((k + 1) / 2 - 1); have := eps4_le_rho1 ν ((k + 1) / 2); omega)
/-- Identity $\mho(k,\nu) = \mathrm{sliceOffsetI}(\nu,0,k) + \mathrm{sliceOffsetJ}(\nu,0,k)$. -/
theorem mhoCount_eq_sliceOffset_add (k : ℤ) (ν : YoungDiagram) :
    mhoCount k ν = sliceOffsetI ν 0 k + sliceOffsetJ ν 0 k := by
  rcases Int.even_or_odd' k with ⟨u, rfl | rfl⟩
  · have := eps1_le_rho2 ν (-u - 1); have := eps2_le_rho1 ν (-u - 1); have := eps3_le_rho2 ν u
    have := eps4_le_rho1 ν u; rw [mhoCount_def, sliceOffsetI_two_mul, sliceOffsetJ_two_mul,
      ite_eq_left (by omega : (2 * u) % 2 = 0), show (2 * u) / 2 = u by omega]; split_ifs <;> omega
  · have := eps1_le_rho2 ν (-(u + 1)); have := eps2_le_rho1 ν (-(u + 1) - 1)
    have := eps3_le_rho2 ν (u + 1 - 1); have := eps4_le_rho1 ν (u + 1)
    rw [show 2 * u + 1 = 2 * (u + 1) - 1 by ring, mhoCount_def, sliceOffsetI_two_mul_sub_one,
      sliceOffsetJ_two_mul_sub_one, ite_eq_right (by omega : (2 * (u + 1) - 1) % 2 ≠ 0),
      show (2 * (u + 1) - 1 + 1) / 2 = u + 1 by omega]; split_ifs <;> omega
/-- Ordered checkerboard color pair $(g_0, g_1)$ of $\overline{Q}_{k,\nu}$ in Eq. (27). -/
@[expose] def barColorPair (ν : YoungDiagram) (k : ℤ) : Z2Z2 × Z2Z2 :=
  if k % 2 = 0 then if mhoCount k ν % 2 = 0 then (color0, colorC) else (colorC, color0)
  else if (0 < k ∧ mhoCount k ν % 2 = 0) ∨ (k < 0 ∧ mhoCount k ν % 2 = 1) then
    (colorB, colorA) else (colorA, colorB)
theorem barColorPair_def (ν : YoungDiagram) (k : ℤ) : barColorPair ν k = if k % 2 = 0 then
    if mhoCount k ν % 2 = 0 then (color0, colorC) else (colorC, color0)
  else if (0 < k ∧ mhoCount k ν % 2 = 0) ∨ (k < 0 ∧ mhoCount k ν % 2 = 1) then
    (colorB, colorA) else (colorA, colorB) := rfl
/-- **Equation (27) (`\label{RPC+coloring}`, lines 1966–1975)**: operator $\overline{Q}_{k,\nu}$. -/
@[expose] noncomputable def barQOp (q : Z2Z2 → MvPowerSeries σ ℚ) (k : ℤ) (ν : YoungDiagram) :
    CompEnd (MvPowerSeries σ ℚ) := z2z2CheckerWeight q (barColorPair ν k).1 (barColorPair ν k).2
theorem barQOp_def (q : Z2Z2 → MvPowerSeries σ ℚ) (k : ℤ) (ν : YoungDiagram) :
    barQOp q k ν = z2z2CheckerWeight q (barColorPair ν k).1 (barColorPair ν k).2 := rfl
/-- Six-clause piecewise characterization of $\overline{Q}_{k,\nu}$ matching Eq. (27). -/
theorem eq27_barQOp_piecewise (q : Z2Z2 → MvPowerSeries σ ℚ) (k : ℤ) (ν : YoungDiagram) :
    (k % 2 = 0 → mhoCount k ν % 2 = 0 → barQOp q k ν = z2z2CheckerWeight q color0 colorC) ∧
    (k % 2 = 0 → mhoCount k ν % 2 = 1 → barQOp q k ν = z2z2CheckerWeight q colorC color0) ∧
    (k % 2 = 1 → 0 < k → mhoCount k ν % 2 = 0 → barQOp q k ν = z2z2CheckerWeight q colorB colorA) ∧
    (k % 2 = 1 → k < 0 → mhoCount k ν % 2 = 1 → barQOp q k ν = z2z2CheckerWeight q colorB colorA) ∧
    (k % 2 = 1 → 0 < k → mhoCount k ν % 2 = 1 → barQOp q k ν = z2z2CheckerWeight q colorA colorB) ∧
    (k % 2 = 1 → k < 0 → mhoCount k ν % 2 = 0 →
      barQOp q k ν = z2z2CheckerWeight q colorA colorB) := by
  dsimp only [barQOp, barColorPair]; refine ⟨fun a b ↦ by simp [a, b], fun a b ↦ by simp [a, b],
    fun a b c ↦ by simp [a, b, c], fun a b c ↦ by simp [a, b, c], fun a b c ↦ by simp [a, b, c,
      show ¬(k < 0) by omega], fun a b c ↦ by simp [a, b, c, show ¬(0 < k) by omega]⟩
/-- Brick color in $\widetilde{\bm{\wp}}_\pi(\nu, l)_k$ is independent of $l$. -/
theorem brickColor_antiDiagBrick_sliceOffset (ν : YoungDiagram) (l : ℕ) (k : ℤ) (r z : ℕ) :
    brickColor (antiDiagBrick k (r + sliceOffsetI ν l k) (z + sliceOffsetJ ν l k)) =
      if (r + z) % 2 = 0 then (barColorPair ν k).1 else (barColorPair ν k).2 := by
  have hsum : (r + sliceOffsetI ν l k + (z + sliceOffsetJ ν l k)) % 2 =
      (r + z + mhoCount k ν) % 2 := by
    rw [sliceOffsetI_eq_add ν l k, sliceOffsetJ_eq_add ν l k, mhoCount_eq_sliceOffset_add]; omega
  rw [brickColor_antiDiagBrick, antiDiagSliceColor_eq, hsum]; dsimp only [barColorPair]
  split_ifs <;> first | omega | rfl
/-- Variable bijection $\mathbb{Z}_4 \simeq \mathbb{Z}_2 \times \mathbb{Z}_2$ (lines 2024–2026). -/
@[expose] def z4ToZ2Z2Equiv : ZMod 4 ≃ Z2Z2 where
  toFun x := match x.val with | 0 => color0 | 1 => colorB | 2 => colorC | _ => colorA
  invFun g := if g.1 = 0 then (if g.2 = 0 then 0 else 1) else (if g.2 = 0 then 3 else 2)
  left_inv x := by revert x; decide
  right_inv g := by rcases z2z2_cases g with rfl | rfl | rfl | rfl <;> decide
@[simp] theorem z4ToZ2Z2Equiv_zero : z4ToZ2Z2Equiv 0 = color0 := rfl
@[simp] theorem z4ToZ2Z2Equiv_one : z4ToZ2Z2Equiv 1 = colorB := rfl
@[simp] theorem z4ToZ2Z2Equiv_two : z4ToZ2Z2Equiv 2 = colorC := rfl
@[simp] theorem z4ToZ2Z2Equiv_three : z4ToZ2Z2Equiv 3 = colorA := rfl
@[simp] theorem z4ToZ2Z2Equiv_symm_color0 : z4ToZ2Z2Equiv.symm color0 = 0 := by decide
@[simp] theorem z4ToZ2Z2Equiv_symm_colorB : z4ToZ2Z2Equiv.symm colorB = 1 := by decide
@[simp] theorem z4ToZ2Z2Equiv_symm_colorC : z4ToZ2Z2Equiv.symm colorC = 2 := by decide
@[simp] theorem z4ToZ2Z2Equiv_symm_colorA : z4ToZ2Z2Equiv.symm colorA = 3 := by decide
/-- Agreement of `z4ToZ2Z2Equiv (k : ZMod 4)` with `diagSliceColor k`. -/
theorem z4ToZ2Z2Equiv_intCast (k : ℤ) : z4ToZ2Z2Equiv (k : ZMod 4) = diagSliceColor k := by
  rw [show k = 4 * (k / 4) + k % 4 by omega]; push_cast
  rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, zero_add, diagSliceColor_eq]
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
    · rw [h]; split_ifs <;> first | omega | decide
/-- Variable evaluations $\tilde{q}_0 = q_0, \dots, \tilde{q}_3 = q_a$ (lines 2024–2025). -/
theorem z4ToZ2Z2_znQ_eval : let ι := renameFormalSeriesFieldEquiv z4ToZ2Z2Equiv
    ι (znQ 4 0) = q0 ∧ ι (znQ 4 1) = qb ∧ ι (znQ 4 2) = qc ∧ ι (znQ 4 3) = qa ∧
      ι (znTotalQ 4) = qProd := by
  refine ⟨by simp [znQ_def, q0_def], by simp [znQ_def, qb_def], by simp [znQ_def, qc_def],
    by simp [znQ_def, qa_def], ?_⟩
  rw [znTotalQ_def, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp only [map_mul, znQ_def, renameFormalSeriesFieldEquiv_qVar, z4ToZ2Z2Equiv_zero,
    z4ToZ2Z2Equiv_one, z4ToZ2Z2Equiv_two, z4ToZ2Z2Equiv_three]
  rw [← q0_def, ← qb_def, ← qc_def, ← qa_def, qProd_def]; ring
/-- Power-series model of $V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}(q_0, q_b, q_c, q_a)$. -/
@[expose] noncomputable def z4InZ2Z2Series (ν : YoungDiagram) : MvPowerSeries Z2Z2 ℚ :=
  MvPowerSeries.rename z4ToZ2Z2Equiv (extraPartitionSeries (znColoring 4) ⊥ ⊥ ν)
theorem z4InZ2Z2Series_def (ν : YoungDiagram) : z4InZ2Z2Series ν =
    MvPowerSeries.rename z4ToZ2Z2Equiv (extraPartitionSeries (znColoring 4) ⊥ ⊥ ν) := rfl
/-- $1$-leg DT $\mathbb{Z}_4$-vertex $V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}$ in
`FormalSeriesField Z2Z2`. -/
@[expose] noncomputable def z4InZ2Z2 (ν : YoungDiagram) : FormalSeriesField Z2Z2 :=
  renameFormalSeriesFieldEquiv z4ToZ2Z2Equiv (dtZnVertex 4 ⊥ ⊥ ν)
theorem z4InZ2Z2_def (ν : YoungDiagram) :
    z4InZ2Z2 ν = renameFormalSeriesFieldEquiv z4ToZ2Z2Equiv (dtZnVertex 4 ⊥ ⊥ ν) := rfl
/-- Monochromatic weight operator $\widehat{Q}_k$ (`Q_0, Q_b, Q_c, Q_a` on $k \bmod 4$). -/
@[expose] noncomputable def hatQOp (q : Z2Z2 → MvPowerSeries σ ℚ) (k : ℤ) :
    CompEnd (MvPowerSeries σ ℚ) := z2z2SingleWeight q (diagSliceColor k)
theorem hatQOp_def (q : Z2Z2 → MvPowerSeries σ ℚ) (k : ℤ) :
    hatQOp q k = z2z2SingleWeight q (diagSliceColor k) := rfl
/-- Monochromatic diagonal-slice weight operator for $Z_{\mathfrak{RP}_-(\nu)}$. -/
noncomputable abbrev rpcMinusQOp (q : Z2Z2 → MvPowerSeries σ ℚ) (k : ℤ) :
    CompEnd (MvPowerSeries σ ℚ) := hatQOp q k
theorem rpcMinusQOp_def (q : Z2Z2 → MvPowerSeries σ ℚ) (k : ℤ) : rpcMinusQOp q k = hatQOp q k := rfl
/-- Four-clause evaluation of $\widehat{Q}_k$ on $k \bmod 4 \in \{0, 1, 2, 3\}$. -/
theorem hatQOp_piecewise (q : Z2Z2 → MvPowerSeries σ ℚ) (k : ℤ) :
    (k % 4 = 0 → hatQOp q k = z2z2SingleWeight q color0) ∧
    (k % 4 = 1 → hatQOp q k = z2z2SingleWeight q colorB) ∧
    (k % 4 = 2 → hatQOp q k = z2z2SingleWeight q colorC) ∧
    (k % 4 = 3 → hatQOp q k = z2z2SingleWeight q colorA) := by
  rw [hatQOp_def, diagSliceColor_eq]; refine ⟨fun h ↦ by simp [h, color0_def], fun h ↦ by
    simp [h, colorB_def], fun h ↦ by simp [h, colorC_def], fun h ↦ by simp [h, colorA_def]⟩
/-- Evaluation of $\widehat{Q}_{-s}$ on $s \bmod 4 \in \{0, 1, 2, 3\}$ (`Q_0, Q_a, Q_c, Q_b`). -/
theorem hatQOp_neg_mod4 (q : Z2Z2 → MvPowerSeries σ ℚ) (s : ℤ) :
    (s % 4 = 0 → hatQOp q (-s) = z2z2SingleWeight q color0) ∧
    (s % 4 = 1 → hatQOp q (-s) = z2z2SingleWeight q colorA) ∧
    (s % 4 = 2 → hatQOp q (-s) = z2z2SingleWeight q colorC) ∧
    (s % 4 = 3 → hatQOp q (-s) = z2z2SingleWeight q colorB) :=
  have hp := hatQOp_piecewise q (-s); ⟨fun _ ↦ hp.1 (by omega), fun _ ↦ hp.2.2.2 (by omega),
    fun _ ↦ hp.2.2.1 (by omega), fun _ ↦ hp.2.1 (by omega)⟩
end WeightOperators

/-! ### 2. General $1$-leg operator-product formulas (Lemmas 4.1, 4.4, Remarks 4.5–4.6, Eq. (28)) -/
section GeneralOperatorProducts
variable {σ τ : Type*}
private lemma z2z2CheckerWeight_eq (q : Z2Z2 → MvPowerSeries σ ℚ) (g h : Z2Z2) :
    z2z2CheckerWeight q g h = compCheckerWeightOp (q g) (q h) := rfl
private lemma isWeightGradedKet_checker_step {a b : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (isPrime : Bool) (s : ℤ) (Ψ) :
    IsWeightGradedKet (transferStep (compCheckerWeightOp a b) isPrime s Ψ) := by
  rcases le_or_gt 0 s with hs | hs
  · rw [transferStep_of_nonneg _ _ hs]; exact isWeightGradedKet_compCheckerWeightOp_of_zero ha hb _
  · rw [transferStep_of_neg _ _ hs]; exact isWeightGradedKet_compCheckerWeightOp_of_zero ha hb _
/-- Canonical stabilization cutoff $\max(\nu'_0, \nu_0) + 1$ for $\nu'$-transfer products. -/
@[expose] def transferCutoff (ν : YoungDiagram) : ℕ :=
  max (ν.transpose.rowLen 0) (ν.transpose.colLen 0) + 1
theorem transferCutoff_def (ν : YoungDiagram) :
    transferCutoff ν = max (ν.transpose.rowLen 0) (ν.transpose.colLen 0) + 1 := rfl
@[simp] theorem transferCutoff_staircase (m : ℕ) :
    transferCutoff (YoungDiagram.staircase m) = m + 1 := by
  rw [transferCutoff_def, YoungDiagram.staircase_transpose]
  have hr : (YoungDiagram.staircase m).rowLen 0 = m := by rw [YoungDiagram.rowLen_staircase]; omega
  have hc : (YoungDiagram.staircase m).colLen 0 = m := by
    have := congrArg (fun η : YoungDiagram ↦ η.rowLen 0) (YoungDiagram.staircase_transpose m)
    rwa [YoungDiagram.rowLen_transpose, hr] at this
  rw [hr, hc, max_self]
private lemma edgeSeq_pos_below_cutoff (ν : YoungDiagram) {s : ℤ}
    (hs : s < -(transferCutoff ν : ℤ)) : ν.transpose.edgeSeq s = 1 :=
  have := le_max_right (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
  ν.transpose.edgeSeq_eq_one_of_lt (by dsimp only [transferCutoff] at hs; omega)
private lemma edgeSeq_neg_above_cutoff (ν : YoungDiagram) {s : ℤ}
    (hs : (transferCutoff ν : ℤ) < s) : ν.transpose.edgeSeq s = -1 :=
  have := le_max_left (ν.transpose.rowLen 0) (ν.transpose.colLen 0)
  ν.transpose.edgeSeq_eq_neg_one_of_ge (by dsimp only [transferCutoff] at hs; omega)
private lemma isLowerChecker (ν : YoungDiagram) (isPrime : ℤ → Bool) (a b : ℤ → MvPowerSeries σ ℚ)
    (ha : ∀ s, constantCoeff (a s) = 0) (hb : ∀ s, constantCoeff (b s) = 0) : ∀ s : ℤ,
    s < -(transferCutoff ν : ℤ) → IsLoweringBlock
      (transferStep (compCheckerWeightOp (a s) (b s)) (isPrime s) (ν.transpose.edgeSeq s)) :=
  fun s hs ↦ isLoweringBlock_transferStep_checker (ha s) (hb s) _
    (by rw [edgeSeq_pos_below_cutoff ν hs]; omega)
private lemma isRaiseChecker (ν : YoungDiagram) (isPrime : ℤ → Bool) (a b : ℤ → MvPowerSeries σ ℚ)
    (ha : ∀ s, constantCoeff (a s) = 0) (hb : ∀ s, constantCoeff (b s) = 0) : ∀ s : ℤ,
    (transferCutoff ν : ℤ) < s → IsRaisingBlock
      (transferStep (compCheckerWeightOp (a s) (b s)) (isPrime s) (ν.transpose.edgeSeq s)) :=
  fun s hs ↦ isRaisingBlock_transferStep_checker (ha s) (hb s) _
    (by rw [edgeSeq_neg_above_cutoff ν hs]; omega)
private lemma transferRangeProd_pair_eq
    (S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (a : ℤ) (n : ℕ) (Ψ) : transferRangeProd (fun t ↦ S (2 * t) ∘ S (2 * t + 1)) a
      (a + (n : ℤ) - 1) Ψ = transferRangeProd S (2 * a) (2 * a + 2 * (n : ℤ) - 1) Ψ := by
  induction n generalizing a with
  | zero => rw [transferRangeProd_of_gt _ (by omega), transferRangeProd_of_gt _ (by omega)]
  | succ n ih =>
    rw [transferRangeProd_cons_left _ (by omega), Function.comp_apply,
      show a + ((n + 1 : ℕ) : ℤ) - 1 = (a + 1) + (n : ℤ) - 1 by omega, ih (a + 1),
      show 2 * (a + 1) = 2 * a + 1 + 1 by ring,
      show 2 * a + 1 + 1 + 2 * (n : ℤ) - 1 = 2 * a + 2 * ((n + 1 : ℕ) : ℤ) - 1 by omega,
      ← transferRangeProd_cons_left S (by omega), ← transferRangeProd_cons_left S (by omega)]
/-- Two-step `(2t, 2t + 1)` pairing identity for `biInfTransferExpect`. -/
theorem biInfTransferExpect_pair
    {S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)} {T₀ : ℕ}
    (hL : ∀ s : ℤ, s < -(T₀ : ℤ) → IsLoweringBlock (S s))
    (hR : ∀ s : ℤ, (T₀ : ℤ) < s → IsRaisingBlock (S s))
    (hEqS : ∀ s : ℤ, ∀ {N : ℕ} {Ψ Φ}, IsWeightGradedKet Ψ → IsWeightGradedKet Φ →
      KetEqBelow N Ψ Φ → KetEqBelow N (S s Ψ) (S s Φ))
    (hWgS : ∀ s : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → IsWeightGradedKet (S s Ψ)) :
    biInfTransferExpect S T₀ = biInfTransferExpect (fun t ↦ S (2 * t) ∘ S (2 * t + 1)) T₀ := by
  ext d; let M : ℕ := T₀ + d.degree + 1
  rw [coeff_biInfTransferExpect_eq_transferRangeProd hL hR hEqS hWgS d (M₁ := 2 * M)
      (M₂ := 2 * M + 1) (by omega) (by omega),
    coeff_biInfTransferExpect_eq_transferRangeProd
      (fun _ _ ↦ (hL _ (by omega)).comp (hL _ (by omega)))
      (fun _ _ ↦ (hR _ (by omega)).comp (hR _ (by omega)))
      (fun _ {_ _ _} h1 h2 h3 ↦ hEqS _ (hWgS _ _ h1) (hWgS _ _ h2) (hEqS _ h1 h2 h3))
      (fun _ _ hΨ ↦ hWgS _ _ (hWgS _ _ hΨ)) d (M₁ := M) (M₂ := M) (by omega) (by omega)]
  have h := transferRangeProd_pair_eq S (-(M : ℤ)) (2 * M + 1) (compVacuum (MvPowerSeries σ ℚ))
  rw [show -(M : ℤ) + ((2 * M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) by omega,
    show 2 * -(M : ℤ) = -((2 * M : ℕ) : ℤ) by omega,
    show -((2 * M : ℕ) : ℤ) + 2 * ((2 * M + 1 : ℕ) : ℤ) - 1 = ((2 * M + 1 : ℕ) : ℤ) by omega] at h
  rw [h]
/-- Four-step `(4t, 4t + 1, 4t + 2, 4t + 3)` grouping identity for `biInfTransferExpect`. -/
theorem biInfTransferExpect_quad
    {S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)} {T₀ : ℕ}
    (hl : ∀ s : ℤ, s < -(T₀ : ℤ) → IsLoweringBlock (S s))
    (hr : ∀ s : ℤ, (T₀ : ℤ) < s → IsRaisingBlock (S s))
    (hEqS : ∀ s : ℤ, ∀ {N : ℕ} {Ψ Φ}, IsWeightGradedKet Ψ → IsWeightGradedKet Φ →
      KetEqBelow N Ψ Φ → KetEqBelow N (S s Ψ) (S s Φ))
    (hWgS : ∀ s : ℤ, ∀ Ψ, IsWeightGradedKet Ψ → IsWeightGradedKet (S s Ψ)) :
    biInfTransferExpect S T₀ = biInfTransferExpect
      (fun t ↦ S (4 * t) ∘ S (4 * t + 1) ∘ S (4 * t + 2) ∘ S (4 * t + 3)) T₀ := by
  rw [biInfTransferExpect_pair hl hr hEqS hWgS, biInfTransferExpect_pair
    (fun _ _ ↦ (hl _ (by omega)).comp (hl _ (by omega)))
    (fun _ _ ↦ (hr _ (by omega)).comp (hr _ (by omega)))
    (fun _ {_ _ _} h1 h2 h3 ↦ hEqS _ (hWgS _ _ h1) (hWgS _ _ h2) (hEqS _ h1 h2 h3))
    (fun _ _ hΨ ↦ hWgS _ _ (hWgS _ _ hΨ))]
  congr 1; funext t Ψ; dsimp only [Function.comp_apply]
  rw [show 2 * (2 * t) = 4 * t by ring, show 2 * (2 * t + 1) = 4 * t + 2 by ring,
    show 4 * t + 2 + 1 = 4 * t + 3 by ring, show 4 * t + 1 = 2 * (2 * t) + 1 by ring]
/-- Every $1$-leg `orbifoldVertex K ⊥ ⊥ ν` equals the image of `extraPartitionSeries K ⊥ ⊥ ν`. -/
theorem orbifoldVertex_one_leg_eq_algebraMap {G : Type*} (K : (ℕ × ℕ × ℕ) → G) (ν : YoungDiagram) :
    orbifoldVertex K ⊥ ⊥ ν =
      algebraMap (MvPowerSeries G ℚ) (FormalSeriesField G) (extraPartitionSeries K ⊥ ⊥ ν) := by
  have hzero (g : G) : (⊥ : Asymptotic3DPartition ⊥ ⊥ ν).renormCount K g = 0 := by
    rw [Asymptotic3DPartition.renormCount_eq_finsum]
    refine finsum_eq_zero_of_forall_eq_zero fun ⟨x, hx, _⟩ ↦ ?_
    rw [Asymptotic3DPartition.mem_bot, Asymptotic3DPartition.mem_legUnion] at hx
    simp only [YoungDiagram.rowLen_bot, not_lt_zero, false_or] at hx
    rw [Asymptotic3DPartition.boxWeight_def]; simp [YoungDiagram.memBCY_iff, hx]
  rw [orbifoldVertex_def]; simp [hzero]
/-- $1$-leg `dtZ2Z2Vertex ⊥ ⊥ ν` as the image of `extraPartitionSeries z2z2Coloring ⊥ ⊥ ν`. -/
theorem dtZ2Z2Vertex_one_leg_eq_algebraMap (ν : YoungDiagram) :
    dtZ2Z2Vertex ⊥ ⊥ ν = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (extraPartitionSeries z2z2Coloring ⊥ ⊥ ν) := by
  rw [dtZ2Z2Vertex_def, orbifoldVertex_one_leg_eq_algebraMap]
/-- `z4InZ2Z2 ν` as the image of `z4InZ2Z2Series ν` in `FormalSeriesField Z2Z2`. -/
theorem z4InZ2Z2_eq_algebraMap (ν : YoungDiagram) : z4InZ2Z2 ν =
    algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) (z4InZ2Z2Series ν) := by
  rw [z4InZ2Z2_def, dtZnVertex_def, orbifoldVertex_one_leg_eq_algebraMap, z4InZ2Z2Series_def,
    MvPowerSeries.renameFormalSeriesFieldEquiv_algebraMap]
private lemma finsum_checker_eq_biUnion_slices {G α : Type*} (℘ : Finset α)
    (S : ℤ → Finset α) (idx : α → ℤ) (col : α → G) (c₀ c₁ : ℤ → G) (η : ℤ → YoungDiagram)
    (N : ℕ) (hS : ∀ k, S k = ℘.filter fun b ↦ idx b = k) (hN : ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥)
    (hslice : ∀ k : ℤ, ∑ b ∈ S k, Finsupp.single (col b) 1 = checkerFinsupp (c₀ k) (c₁ k) (η k)) :
    (∑ b ∈ ℘, Finsupp.single (col b) 1) =
      ∑ᶠ s : ℤ, checkerFinsupp (c₀ (-s)) (c₁ (-s)) (η (-s)) := by
  classical
  have hsub : Function.support (fun s : ℤ ↦ checkerFinsupp (c₀ (-s)) (c₁ (-s)) (η (-s))) ⊆
      (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) := fun s hs ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
    rw [Function.mem_support, hN (-s) (by omega), checkerFinsupp_bot] at hs; exact hs rfl
  have hbi : ℘ = (Finset.Icc (-(N : ℤ)) (N : ℤ)).biUnion (fun s ↦ S (-s)) := by
    ext b; simp only [Finset.mem_biUnion, Finset.mem_Icc, hS, Finset.mem_filter]
    refine ⟨fun hb ↦ ⟨-idx b, ?_, hb, (neg_neg (idx b)).symm⟩, fun ⟨_, _, hb, _⟩ ↦ hb⟩
    by_contra hnot; have hmem : b ∈ S (idx b) := by rw [hS]; exact Finset.mem_filter.mpr ⟨hb, rfl⟩
    have hdeg := congrArg Finsupp.degree (hslice (idx b))
    rw [hN (idx b) (by omega), checkerFinsupp_bot, map_zero, map_sum] at hdeg
    have hpos : 1 ≤ ∑ x ∈ S (idx b), (Finsupp.single (col x) 1).degree :=
      (show 1 ≤ (Finsupp.single (col b) 1).degree by simp [Finsupp.degree_single]).trans
        (Finset.single_le_sum (f := fun x ↦ (Finsupp.single (col x) 1).degree)
          (fun _ _ ↦ Nat.zero_le _) hmem)
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ) (fun s ↦ S (-s)) :=
    fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun b h₁ h₂ ↦ hne <| by
      dsimp only at h₁ h₂; rw [hS, Finset.mem_filter] at h₁ h₂; have := h₁.2.symm.trans h₂.2; omega
  rw [finsum_eq_sum_of_support_subset _ hsub, hbi, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun s _ ↦ hslice (-s)
private lemma extraColorFinsupp_one_leg_eq_finsum {G : Type*} (ν : YoungDiagram)
    (c₀ c₁ : ℤ → G) (K : (ℕ × ℕ × ℕ) → G)
    (hK : ∀ (m : ℤ) (r z : ℕ), K ((ν.sliceRay m r).1, (ν.sliceRay m r).2, z) =
      if (r + z) % 2 = 0 then c₀ m else c₁ m) (π : Asymptotic3DPartition ⊥ ⊥ ν) :
    π.extraColorFinsupp K = ∑ᶠ t : ℤ, checkerFinsupp (c₀ (-t)) (c₁ (-t)) (π.diagSlice (-t)) := by
  classical
  obtain ⟨_, ⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ :=
    (Asymptotic3DPartition.isDiagSliceChain_def ..).mp π.isDiagSliceChain_diagSlice
  have hbot_tr : (⊥ : YoungDiagram).transpose = ⊥ := by ext ⟨_, _⟩; simp
  let S : ℤ → Finset (ℕ × ℕ × ℕ) := fun k ↦ π.extraCells.filter fun b ↦ (b.1 : ℤ) - b.2.1 = k
  rw [π.extraColorFinsupp_def K]
  refine finsum_checker_eq_biUnion_slices π.extraCells S (fun b ↦ (b.1 : ℤ) - b.2.1) K c₀ c₁
    π.diagSlice (max M₁.natAbs M₂.natAbs + 1) (fun _ ↦ rfl) (fun k hk ↦ by
      by_cases hpos : M₁ ≤ k <;> [exact (hM₁ k hpos).trans hbot_tr; exact hM₂ k (by omega)])
    fun k ↦ ?_
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ ((ν.sliceRay k p.1).1, (ν.sliceRay k p.1).2,
      p.2)) := fun ⟨r₁, z₁⟩ ⟨r₂, z₂⟩ h ↦ by
    have h1 := congrArg (fun x : ℕ × ℕ × ℕ ↦ min x.1 x.2.1 - ν.bcyDiagCount k) h
    dsimp only at h1; rw [ν.min_sliceRay_sub_bcyDiagCount, ν.min_sliceRay_sub_bcyDiagCount] at h1
    exact Prod.ext h1 (Prod.mk.inj (Prod.mk.inj h).2).2
  have hsk : S k = (π.diagSlice k).cells.map
      ⟨fun p ↦ ((ν.sliceRay k p.1).1, (ν.sliceRay k p.1).2, p.2), hinj⟩ := by
    ext ⟨i, j, z⟩; simp only [S, Finset.mem_filter, Asymptotic3DPartition.mem_extraCells,
      Asymptotic3DPartition.mem_legUnion, YoungDiagram.rowLen_bot, not_lt_zero, false_or,
      Finset.mem_map, YoungDiagram.mem_cells]
    refine ⟨fun ⟨⟨hx, hnot⟩, hsub⟩ ↦ ?_, fun ⟨⟨r, z'⟩, hrz, heq⟩ ↦ ?_⟩
    · have hnot' : ¬ν.memBCY (i, j) := mt YoungDiagram.memBCY_iff.mp hnot
      have hray : ν.sliceRay k (min i j - ν.bcyDiagCount k) = (i, j) := by
        subst hsub; exact ν.sliceRay_sub_bcyDiagCount hnot'
      have hx' := (Asymptotic3DPartition.mem_iff_lt_colHeight hnot').mp hx
      have hcol := (Asymptotic3DPartition.rowLen_diagSlice π k (min i j - ν.bcyDiagCount k)).symm
      rw [congrArg Prod.fst hray, congrArg Prod.snd hray] at hcol
      rw [hcol, ← YoungDiagram.mem_iff_lt_rowLen] at hx'
      exact ⟨(_, z), hx', by rw [Function.Embedding.coeFn_mk, hray]⟩
    · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      have hnot := ν.not_memBCY_sliceRay k r
      rw [YoungDiagram.mem_iff_lt_rowLen, Asymptotic3DPartition.rowLen_diagSlice] at hrz
      exact ⟨⟨(Asymptotic3DPartition.mem_iff_lt_colHeight hnot).mpr hrz,
        mt YoungDiagram.memBCY_iff.mpr hnot⟩, ν.fst_sub_snd_sliceRay k r⟩
  rw [hsk, Finset.sum_map, checkerFinsupp_eq_sum_cells]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Function.Embedding.coeFn_mk, hK k p.1 p.2]
private lemma chain_iff_signedStepRel (ν : YoungDiagram) (ζ : ℤ → YoungDiagram) :
    Asymptotic3DPartition.IsDiagSliceChain ⊥ ⊥ ν (fun m ↦ ζ (-m)) ↔
      (∀ t : ℤ, signedStepRel false (ν.transpose.edgeSeq t) (ζ t) (ζ (t + 1))) ∧
      (∃ N : ℕ, ∀ t : ℤ, N ≤ t.natAbs → ζ t = ⊥) := by
  have hbot_tr : (⊥ : YoungDiagram).transpose = ⊥ := by ext ⟨_, _⟩; simp
  rw [Asymptotic3DPartition.isDiagSliceChain_def, hbot_tr]
  refine ⟨fun ⟨h1, ⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ ↦ ⟨fun t ↦ ?_,
      ⟨max M₁.natAbs M₂.natAbs + 1, fun t ht ↦ ?_⟩⟩,
    fun ⟨h1, ⟨N, hN⟩⟩ ↦ ⟨fun m ↦ ?_, ⟨N, fun m _ ↦ hN (-m) (by omega)⟩,
      ⟨-(N : ℤ), fun m _ ↦ hN (-m) (by omega)⟩⟩⟩
  · change YoungDiagram.SignedInterlaced _ _ _; convert h1 (-t) using 2 <;> ring
  · by_cases hp : 0 ≤ -t <;> [simpa using hM₁ (-t) (by omega); simpa using hM₂ (-t) (by omega)]
  · have hs : YoungDiagram.SignedInterlaced (ν.transpose.edgeSeq (-m)) (ζ (-m)) (ζ (-m + 1)) :=
      h1 (-m); convert hs using 2; ring
/-- Master $1$-leg transfer-matrix theorem for `extraPartitionSeries K ⊥ ⊥ ν`. -/
theorem extraPartitionSeries_one_leg_eq_biInfTransferExpect {G : Type*} (ν : YoungDiagram)
    (c₀ c₁ : ℤ → G) (K : (ℕ × ℕ × ℕ) → G)
    (hK : ∀ (m : ℤ) (r z : ℕ), K ((ν.sliceRay m r).1, (ν.sliceRay m r).2, z) =
      if (r + z) % 2 = 0 then c₀ m else c₁ m) :
    extraPartitionSeries K ⊥ ⊥ ν = biInfTransferExpect (fun t ↦ transferStep
      (compCheckerWeightOp (MvPowerSeries.X (c₀ (-t))) (MvPowerSeries.X (c₁ (-t))))
      false (ν.transpose.edgeSeq t)) (transferCutoff ν) := by
  ext d; rw [coeff_extraPartitionSeries, coeff_biInfTransferExpect_X_eq_card (fun _ ↦ false)
    ν.transpose.edgeSeq (transferCutoff ν) ν.transpose.edgeSeq_mem_pair
    (fun _ ↦ edgeSeq_pos_below_cutoff ν) (fun _ ↦ edgeSeq_neg_above_cutoff ν)
    (fun t ↦ c₀ (-t)) (fun t ↦ c₁ (-t)) d]; congr 1
  have hc (π : Asymptotic3DPartition ⊥ ⊥ ν) : (∀ t : ℤ, signedStepRel false
      (ν.transpose.edgeSeq t) (π.diagSlice (-t)) (π.diagSlice (-(t + 1)))) ∧
      (∃ N : ℕ, ∀ t : ℤ, N ≤ t.natAbs → π.diagSlice (-t) = ⊥) :=
    (chain_iff_signedStepRel ν _).mp (by simpa [neg_neg] using π.isDiagSliceChain_diagSlice)
  refine Nat.card_congr
    { toFun := fun ⟨π, hπ⟩ ↦ ⟨fun t ↦ π.diagSlice (-t), (hc π).1, (hc π).2,
        (extraColorFinsupp_one_leg_eq_finsum ν c₀ c₁ K hK π).symm.trans hπ⟩
      invFun := fun ⟨ζ, hrel, hev, hsum⟩ ↦ by
        set π := (Asymptotic3DPartition.diagSliceEquiv ⊥ ⊥ ν).symm
          ⟨fun m ↦ ζ (-m), (chain_iff_signedStepRel ν ζ).mpr ⟨hrel, hev⟩⟩
        have hslice (m : ℤ) : π.diagSlice m = ζ (-m) :=
          (Asymptotic3DPartition.diagSliceEquiv_apply π m).symm.trans (congrFun (congrArg
            Subtype.val ((Asymptotic3DPartition.diagSliceEquiv ⊥ ⊥ ν).apply_symm_apply _)) m)
        exact ⟨π, by rw [extraColorFinsupp_one_leg_eq_finsum ν c₀ c₁ K hK π]; simpa [hslice]⟩
      left_inv := fun ⟨π, _⟩ ↦ Subtype.ext <| (Asymptotic3DPartition.diagSliceEquiv ⊥ ⊥ ν).injective
        <| by rw [Equiv.apply_symm_apply]; exact Subtype.ext (funext fun m ↦ by
          dsimp only; rw [neg_neg, Asymptotic3DPartition.diagSliceEquiv_apply])
      right_inv := fun ⟨ζ, hrel, hev, _⟩ ↦ Subtype.ext <| funext fun t ↦ by
        have hval := congrFun (congrArg Subtype.val
          ((Asymptotic3DPartition.diagSliceEquiv ⊥ ⊥ ν).apply_symm_apply
            ⟨fun m ↦ ζ (-m), (chain_iff_signedStepRel ν ζ).mpr ⟨hrel, hev⟩⟩)) (-t)
        rw [Asymptotic3DPartition.diagSliceEquiv_apply] at hval; simpa [neg_neg] using hval }
/-- Power-series operator-product formula for `extraPartitionSeries z2z2Coloring ⊥ ⊥ ν`. -/
theorem extraPartitionSeries_z2z2_eq_biInfTransferExpect (ν : YoungDiagram) :
    extraPartitionSeries z2z2Coloring ⊥ ⊥ ν = biInfTransferExpect
      (fun t ↦ transferStep (tildeQOp MvPowerSeries.X (-t) ν) false (ν.transpose.edgeSeq t))
      (transferCutoff ν) := by
  simp_rw [tildeQOp_def, z2z2CheckerWeight_eq]
  exact extraPartitionSeries_one_leg_eq_biInfTransferExpect ν (fun m ↦ (tildeColorPair ν m).1)
    (fun m ↦ (tildeColorPair ν m).2) z2z2Coloring (z2z2Coloring_sliceRay_eq_tildeColorPair ν)
/-- **Lemma 4.1 (`\label{general-Z2Z2-vertex expression}`, lines 1938–1946)**. -/
theorem lemma4_1_dtZ2Z2Vertex_operator_prod (ν : YoungDiagram) : dtZ2Z2Vertex ⊥ ⊥ ν =
    algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) (biInfTransferExpect
      (fun t ↦ transferStep (tildeQOp MvPowerSeries.X (-t) ν) false (ν.transpose.edgeSeq t))
      (max (ν.transpose.rowLen 0) (ν.transpose.colLen 0) + 1)) := by
  rw [dtZ2Z2Vertex_one_leg_eq_algebraMap, extraPartitionSeries_z2z2_eq_biInfTransferExpect,
    transferCutoff_def]
private lemma secondType_iff_signedStepRel (ν : YoungDiagram) (ζ : ℤ → YoungDiagram) :
    IsInterlacingSecondType ν (fun k ↦ ζ (-k)) ↔
      ∀ s : ℤ, signedStepRel (decide (s % 2 = 0)) (ν.transpose.edgeSeq s) (ζ s) (ζ (s + 1)) := by
  have hrel (p : Bool) (s : ℤ) (μ lam : YoungDiagram) : signedStepRel p s μ lam = if p then
      YoungDiagram.SignedColInterlaced s μ lam else YoungDiagram.SignedInterlaced s μ lam := rfl
  refine ⟨fun h s ↦ ?_, fun h k ↦ ⟨?_, ?_⟩⟩
  · rcases Int.even_or_odd' s with ⟨r, rfl | rfl⟩
    · rw [hrel, ite_eq_left (decide_eq_true (by omega))]; convert (h (-r)).1 using 2 <;> ring
    · rw [hrel, decide_eq_false (by omega), ite_eq_right Bool.false_ne_true]
      convert (h (-r - 1)).2 using 2 <;> ring
  · have hs := h (-2 * k); rw [hrel, ite_eq_left (by simp)] at hs; convert hs using 2 <;> ring
  · have hs := h (-2 * k - 1); rw [hrel, decide_eq_false (by omega),
      ite_eq_right Bool.false_ne_true] at hs; convert hs using 2 <;> ring
private lemma rpcPowerSeries_eq_chains_aux (ν : YoungDiagram) {C : Set (Finset Brick)}
    (equiv : C ≃ {η : ℤ → YoungDiagram //
      IsInterlacingSecondType ν η ∧ ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → η k = ⊥})
    (c₀ c₁ : ℤ → Z2Z2) (hcolor : ∀ ℘ : C, rpcColorFinsupp ℘.1 =
      ∑ᶠ s : ℤ, checkerFinsupp (c₀ (-s)) (c₁ (-s)) ((equiv ℘).1 (-s)))
    (P : MvPowerSeries Z2Z2 ℚ) (hP : ∀ d, MvPowerSeries.coeff d P =
      (Nat.card {℘ : Finset Brick // ℘ ∈ C ∧ rpcColorFinsupp ℘ = d} : ℚ)) :
    P = biInfTransferExpect (fun s ↦ transferStep
      (compCheckerWeightOp (MvPowerSeries.X (c₀ (-s))) (MvPowerSeries.X (c₁ (-s))))
      (decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν) := by
  ext d; rw [hP d, coeff_biInfTransferExpect_X_eq_card (fun s ↦ decide (s % 2 = 0))
    ν.transpose.edgeSeq (transferCutoff ν) ν.transpose.edgeSeq_mem_pair
    (fun _ ↦ edgeSeq_pos_below_cutoff ν) (fun _ ↦ edgeSeq_neg_above_cutoff ν)
    (fun s ↦ c₀ (-s)) (fun s ↦ c₁ (-s)) d]; congr 1
  exact Nat.card_congr <| (⟨fun ⟨℘, hm, hd⟩ ↦ ⟨⟨℘, hm⟩, hd⟩, fun ⟨⟨℘, hm⟩, hd⟩ ↦ ⟨℘, hm, hd⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : {℘ : Finset Brick // ℘ ∈ C ∧ rpcColorFinsupp ℘ = d} ≃
      {℘ : C // rpcColorFinsupp ℘.1 = d}).trans
    { toFun := fun ⟨℘, hd⟩ ↦ ⟨fun s ↦ (equiv ℘).1 (-s),
        (secondType_iff_signedStepRel ν _).mp (by simpa [neg_neg] using (equiv ℘).2.1),
        by obtain ⟨N, hN⟩ := (equiv ℘).2.2; exact ⟨N, fun s hs ↦ hN (-s) (by omega)⟩,
        (hcolor ℘).symm.trans hd⟩
      invFun := fun ⟨ζ, hrel, hev, hsum⟩ ↦
        ⟨equiv.symm ⟨fun k ↦ ζ (-k), (secondType_iff_signedStepRel ν ζ).mpr hrel,
          by obtain ⟨N, hN⟩ := hev; exact ⟨N, fun k hk ↦ hN (-k) (by omega)⟩⟩,
         by rw [hcolor, Equiv.apply_symm_apply]; simpa using hsum⟩
      left_inv := fun ⟨℘, _⟩ ↦ Subtype.ext <| equiv.injective <|
        Subtype.ext <| funext fun k ↦ by rw [Equiv.apply_symm_apply]; simp
      right_inv := fun ⟨ζ, _, _, _⟩ ↦ Subtype.ext <| funext fun s ↦ by
        change (equiv (equiv.symm _)).1 (-s) = ζ s; rw [Equiv.apply_symm_apply]; simp }
/-- **$l$-generalized operator-product formula for `rpcPlusPowerSeries ν l`** (Lemma 4.4). -/
theorem rpcPlusPowerSeries_eq_biInfTransferExpect (ν : YoungDiagram) (l : ℕ) :
    rpcPlusPowerSeries ν l = biInfTransferExpect (fun s ↦ transferStep (barQOp MvPowerSeries.X
      (-s) ν) (decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν) := by
  simp_rw [barQOp_def, z2z2CheckerWeight_eq]
  refine rpcPowerSeries_eq_chains_aux ν (rpcClassPlusLEquiv ν l) (fun k ↦ (barColorPair ν k).1)
    (fun k ↦ (barColorPair ν k).2) (fun ⟨_, ⟨π, rfl⟩⟩ ↦ ?_) _ (coeff_rpcPlusPowerSeries ν l)
  obtain ⟨N, hN⟩ := (rpcClassPlusLEquiv ν l ⟨antiDiagRPCL π ν l, ⟨π, rfl⟩⟩).2.2
  rw [rpcClassPlusLEquiv_apply_antiDiagRPCL] at hN ⊢; rw [rpcColorFinsupp_def]
  exact finsum_checker_eq_biUnion_slices (antiDiagRPCL π ν l)
    (rpcAntiDiagSlice (antiDiagRPCL π ν l)) (fun b ↦ (brickPos b).1 + (brickPos b).2.1)
    brickColor _ _ _ N (fun _ ↦ rfl) hN fun k ↦ by
      rw [rpcAntiDiagSlice_antiDiagRPCL_eq_map, Finset.sum_map, checkerFinsupp_eq_sum_cells]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [Function.Embedding.coeFn_mk,
        brickColor_antiDiagBrick_sliceOffset]
/-- **$l$-generalized operator-product formula for `rpcMinusPowerSeries ν l`** (Lemma 4.4). -/
theorem rpcMinusPowerSeries_eq_biInfTransferExpect (ν : YoungDiagram) (l : ℕ) :
    rpcMinusPowerSeries ν l = biInfTransferExpect (fun s ↦ transferStep
      (hatQOp MvPowerSeries.X (-s)) (decide (s % 2 = 0)) (ν.transpose.edgeSeq s))
      (transferCutoff ν) := by
  simp_rw [hatQOp_def, z2z2SingleWeight_eq_checker, z2z2CheckerWeight_eq]
  refine rpcPowerSeries_eq_chains_aux ν (rpcClassMinusLEquiv ν l) diagSliceColor diagSliceColor
    (fun ⟨_, ⟨π, rfl⟩⟩ ↦ ?_) _ (coeff_rpcMinusPowerSeries ν l)
  change rpcColorFinsupp (diagRPCL π ν l) = ∑ᶠ s : ℤ, checkerFinsupp (diagSliceColor (-s))
    (diagSliceColor (-s)) ((rpcClassMinusLEquiv ν l ⟨diagRPCL π ν l, ⟨π, rfl⟩⟩).1 (-s))
  obtain ⟨N, hN⟩ := (rpcClassMinusLEquiv ν l ⟨diagRPCL π ν l, ⟨π, rfl⟩⟩).2.2
  rw [rpcClassMinusLEquiv_apply_diagRPCL] at hN ⊢; rw [rpcColorFinsupp_def]
  refine finsum_checker_eq_biUnion_slices (diagRPCL π ν l) (rpcDiagSlice (diagRPCL π ν l))
    (fun b ↦ (brickPos b).1 - (brickPos b).2.1) brickColor _ _ _ N (fun _ ↦ rfl) hN fun k ↦ ?_
  rw [rpcDiagSlice_diagRPCL_eq_map, Finset.sum_map, checkerFinsupp_eq_sum_cells]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [Function.Embedding.coeFn_mk, brickColor_diagBrick,
    ite_self]
private lemma biInfTransferExpect_checker_pair (ν : YoungDiagram) (altPrime : Bool)
    (c₀ c₁ : ℤ → Z2Z2) : biInfTransferExpect (fun s ↦ transferStep
      (z2z2CheckerWeight MvPowerSeries.X (c₀ (-s)) (c₁ (-s)))
      (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν) =
    biInfTransferExpect (fun t ↦
      transferStep (z2z2CheckerWeight MvPowerSeries.X (c₀ (-2 * t)) (c₁ (-2 * t))) altPrime
        (ν.transpose.edgeSeq (2 * t)) ∘
      transferStep (z2z2CheckerWeight MvPowerSeries.X (c₀ (-2 * t - 1)) (c₁ (-2 * t - 1))) false
        (ν.transpose.edgeSeq (2 * t + 1))) (transferCutoff ν) := by
  have hX := MvPowerSeries.constantCoeff_X (R := ℚ) (σ := Z2Z2); simp_rw [z2z2CheckerWeight_eq]
  rw [biInfTransferExpect_pair (isLowerChecker ν _ _ _ (fun _ ↦ hX _) (fun _ ↦ hX _))
    (isRaiseChecker ν _ _ _ (fun _ ↦ hX _) (fun _ ↦ hX _))
    (fun _ ↦ transferStep_checker_preserves_eq_below (hX _) (hX _) _ _)
    (fun _ Ψ _ ↦ isWeightGradedKet_checker_step (hX _) (hX _) _ _ Ψ)]
  congr 1; funext t; rw [decide_eq_true (by omega : (2 * t) % 2 = 0), Bool.and_true,
    decide_eq_false (by omega : (2 * t + 1) % 2 ≠ 0), Bool.and_false,
    show -(2 * t) = -2 * t by ring, show -(2 * t + 1) = -2 * t - 1 by ring]
private lemma biInfTransferExpect_hatQOp_quad (ν : YoungDiagram) (altPrime : Bool) :
    biInfTransferExpect (fun s ↦ transferStep (hatQOp MvPowerSeries.X (-s))
        (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν) =
      biInfTransferExpect (fun t ↦
        transferStep (z2z2SingleWeight MvPowerSeries.X color0) altPrime
          (ν.transpose.edgeSeq (4 * t)) ∘
        transferStep (z2z2SingleWeight MvPowerSeries.X colorA) false
          (ν.transpose.edgeSeq (4 * t + 1)) ∘
        transferStep (z2z2SingleWeight MvPowerSeries.X colorC) altPrime
          (ν.transpose.edgeSeq (4 * t + 2)) ∘
        transferStep (z2z2SingleWeight MvPowerSeries.X colorB) false
          (ν.transpose.edgeSeq (4 * t + 3))) (transferCutoff ν) := by
  have hX := MvPowerSeries.constantCoeff_X (R := ℚ) (σ := Z2Z2)
  have hS : (fun s ↦ transferStep (hatQOp (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ) (-s))
      (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) = fun s ↦ transferStep
      (compCheckerWeightOp (MvPowerSeries.X (diagSliceColor (-s)))
        (MvPowerSeries.X (diagSliceColor (-s))))
      (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s) := by
    funext s; rw [hatQOp_def, z2z2SingleWeight_eq_checker, z2z2CheckerWeight_eq]
  rw [hS, biInfTransferExpect_quad (isLowerChecker ν _ _ _ (fun _ ↦ hX _) (fun _ ↦ hX _))
    (isRaiseChecker ν _ _ _ (fun _ ↦ hX _) (fun _ ↦ hX _))
    (fun s ↦ transferStep_checker_preserves_eq_below (hX _) (hX _) _ _)
    (fun s Ψ _ ↦ isWeightGradedKet_checker_step (hX _) (hX _) _ _ Ψ)]
  congr 1; funext t; simp_rw [← z2z2CheckerWeight_eq, ← z2z2SingleWeight_eq_checker, ← hatQOp_def]
  have hp := hatQOp_neg_mod4 (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
  rw [(hp (4 * t)).1 (by omega), (hp (4 * t + 1)).2.1 (by omega),
    (hp (4 * t + 2)).2.2.1 (by omega), (hp (4 * t + 3)).2.2.2 (by omega),
    decide_eq_true (by omega : (4 * t) % 2 = 0), Bool.and_true,
    decide_eq_false (by omega : (4 * t + 1) % 2 ≠ 0), Bool.and_false,
    decide_eq_true (by omega : (4 * t + 2) % 2 = 0), Bool.and_true,
    decide_eq_false (by omega : (4 * t + 3) % 2 ≠ 0), Bool.and_false]
/-- **Lemma 4.4 (`\label{vertex-expressions-RPC+-}`, line 1991)** for $Z_{\mathfrak{RP}_+(\nu)}$. -/
theorem lemma4_4_rpcGenFunPlus_operator_prod (ν : YoungDiagram) :
    rpcGenFunPlus ν = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (biInfTransferExpect (fun s ↦ transferStep (barQOp MvPowerSeries.X (-s) ν)
        (decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν)) ∧
    rpcGenFunPlus ν = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (biInfTransferExpect (fun t ↦
        transferStep (barQOp MvPowerSeries.X (-2 * t) ν) true (ν.transpose.edgeSeq (2 * t)) ∘
        transferStep (barQOp MvPowerSeries.X (-2 * t - 1) ν) false
          (ν.transpose.edgeSeq (2 * t + 1))) (transferCutoff ν)) := by
  rw [rpcGenFunPlus_def, rpcGenFunPlusL_def, rpcPlusPowerSeries_eq_biInfTransferExpect]
  exact ⟨rfl, congrArg _ <| by simpa only [barQOp_def, Bool.true_and] using
    (biInfTransferExpect_checker_pair ν true (fun k ↦ (barColorPair ν k).1)
      (fun k ↦ (barColorPair ν k).2))⟩
/-- **Lemma 4.4 (`\label{vertex-expressions-RPC+-}`, line 1992)** for $Z_{\mathfrak{RP}_-(\nu)}$. -/
theorem lemma4_4_rpcGenFunMinus_operator_prod (ν : YoungDiagram) :
    rpcGenFunMinus ν = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (biInfTransferExpect (fun s ↦ transferStep (hatQOp MvPowerSeries.X (-s))
        (decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν)) ∧
    rpcGenFunMinus ν = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (biInfTransferExpect (fun t ↦
        transferStep (z2z2SingleWeight MvPowerSeries.X color0) true (ν.transpose.edgeSeq (4 * t)) ∘
        transferStep (z2z2SingleWeight MvPowerSeries.X colorA) false
          (ν.transpose.edgeSeq (4 * t + 1)) ∘
        transferStep (z2z2SingleWeight MvPowerSeries.X colorC) true
          (ν.transpose.edgeSeq (4 * t + 2)) ∘
        transferStep (z2z2SingleWeight MvPowerSeries.X colorB) false
          (ν.transpose.edgeSeq (4 * t + 3))) (transferCutoff ν)) := by
  rw [rpcGenFunMinus_def, rpcGenFunMinusL_def, rpcMinusPowerSeries_eq_biInfTransferExpect]
  exact ⟨rfl, congrArg _ <| by
    simpa only [Bool.true_and] using (biInfTransferExpect_hatQOp_quad ν true)⟩
/-- Power-series $l$-independence for `rpcPlusPowerSeries` and `rpcMinusPowerSeries`. -/
theorem rpcPowerSeries_independent_of_l (ν : YoungDiagram) (l : ℕ) :
    rpcPlusPowerSeries ν l = rpcPlusPowerSeries ν 0 ∧
      rpcMinusPowerSeries ν l = rpcMinusPowerSeries ν 0 :=
  ⟨(rpcPlusPowerSeries_eq_biInfTransferExpect ν l).trans
      (rpcPlusPowerSeries_eq_biInfTransferExpect ν 0).symm,
   (rpcMinusPowerSeries_eq_biInfTransferExpect ν l).trans
      (rpcMinusPowerSeries_eq_biInfTransferExpect ν 0).symm⟩
/-- **Remark 4.5 (`\label{Independent-of-l}`, lines 2000–2010)**: $Z_{\mathfrak{RP}_\pm(\nu, l)} =
Z_{\mathfrak{RP}_\pm(\nu)}$ for all $\nu$ and $l \ge 0$. -/
theorem remark4_5_rpcGenFunL_eq (ν : YoungDiagram) (l : ℕ) :
    rpcGenFunPlusL ν l = rpcGenFunPlus ν ∧ rpcGenFunMinusL ν l = rpcGenFunMinus ν := by
  obtain ⟨hp, hm⟩ := rpcPowerSeries_independent_of_l ν l
  rw [rpcGenFunPlus_def, rpcGenFunMinus_def, rpcGenFunPlusL_def, rpcGenFunPlusL_def,
    rpcGenFunMinusL_def, rpcGenFunMinusL_def, hp, hm]; exact ⟨rfl, rfl⟩
/-- **Remark 4.6 (`\label{general-Z2Z2-RPC+}`, lines 2012–2020)**: paired operator products. -/
theorem remark4_6_dtZ2Z2_and_rpcPlus_paired (ν : YoungDiagram) :
    (dtZ2Z2Vertex ⊥ ⊥ ν = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (biInfTransferExpect (fun t ↦
        transferStep (tildeQOp MvPowerSeries.X (-2 * t) ν) false (ν.transpose.edgeSeq (2 * t)) ∘
        transferStep (tildeQOp MvPowerSeries.X (-2 * t - 1) ν) false
          (ν.transpose.edgeSeq (2 * t + 1))) (transferCutoff ν))) ∧
    (rpcGenFunPlus ν = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (biInfTransferExpect (fun t ↦
        transferStep (barQOp MvPowerSeries.X (-2 * t) ν) true (ν.transpose.edgeSeq (2 * t)) ∘
        transferStep (barQOp MvPowerSeries.X (-2 * t - 1) ν) false
          (ν.transpose.edgeSeq (2 * t + 1))) (transferCutoff ν))) := by
  refine ⟨?_, (lemma4_4_rpcGenFunPlus_operator_prod ν).2⟩
  rw [dtZ2Z2Vertex_one_leg_eq_algebraMap, extraPartitionSeries_z2z2_eq_biInfTransferExpect]
  exact congrArg _ <| by simpa only [tildeQOp_def, Bool.false_and] using
    (biInfTransferExpect_checker_pair ν false (fun k ↦ (tildeColorPair ν k).1)
      (fun k ↦ (tildeColorPair ν k).2))
/-- Power-series operator-product formula for `z4InZ2Z2Series ν` (Eq. (28)). -/
theorem z4InZ2Z2Series_eq_biInfTransferExpect (ν : YoungDiagram) : z4InZ2Z2Series ν =
    biInfTransferExpect (fun s ↦ transferStep (hatQOp MvPowerSeries.X (-s)) false
      (ν.transpose.edgeSeq s)) (transferCutoff ν) := by
  rw [z4InZ2Z2Series_def, rename_extraPartitionSeries,
    extraPartitionSeries_one_leg_eq_biInfTransferExpect ν diagSliceColor diagSliceColor
      (z4ToZ2Z2Equiv ∘ znColoring 4) fun m r z ↦ by
        rw [Function.comp_apply, znColoring_sliceCell, z4ToZ2Z2Equiv_intCast, ite_self]]
  simp_rw [hatQOp_def, z2z2SingleWeight_eq_checker, z2z2CheckerWeight_eq]
/-- **Equation (28) (`\label{Z4-coloring}`, lines 2037–2040)** for
$V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}$. -/
theorem eq28_z4InZ2Z2_operator_prod (ν : YoungDiagram) :
    z4InZ2Z2 ν = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (biInfTransferExpect (fun s ↦ transferStep (hatQOp MvPowerSeries.X (-s)) false
        (ν.transpose.edgeSeq s)) (max (ν.transpose.rowLen 0) (ν.transpose.colLen 0) + 1)) ∧
    z4InZ2Z2 ν = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (biInfTransferExpect (fun t ↦
        transferStep (z2z2SingleWeight MvPowerSeries.X color0) false (ν.transpose.edgeSeq (4 * t)) ∘
        transferStep (z2z2SingleWeight MvPowerSeries.X colorA) false
          (ν.transpose.edgeSeq (4 * t + 1)) ∘
        transferStep (z2z2SingleWeight MvPowerSeries.X colorC) false
          (ν.transpose.edgeSeq (4 * t + 2)) ∘
        transferStep (z2z2SingleWeight MvPowerSeries.X colorB) false
          (ν.transpose.edgeSeq (4 * t + 3)))
        (max (ν.transpose.rowLen 0) (ν.transpose.colLen 0) + 1)) := by
  rw [z4InZ2Z2_eq_algebraMap, z4InZ2Z2Series_eq_biInfTransferExpect, transferCutoff_def]
  exact ⟨rfl, congrArg _ <| by rw [← transferCutoff_def]; simpa only [Bool.false_and] using
    (biInfTransferExpect_hatQOp_quad ν false)⟩
/-- Covariance of a checkerboard `biInfTransferExpect` under `IsOrderPreservingSeriesHom`. -/
theorem map_biInfTransferExpect_checker {φ : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ}
    (hφ : IsOrderPreservingSeriesHom φ) (ν : YoungDiagram) (isPrime : ℤ → Bool)
    (a b : ℤ → MvPowerSeries σ ℚ)
    (ha : ∀ s, constantCoeff (a s) = 0) (hb : ∀ s, constantCoeff (b s) = 0) :
    φ (biInfTransferExpect (fun s ↦ transferStep (compCheckerWeightOp (a s) (b s)) (isPrime s)
        (ν.transpose.edgeSeq s)) (transferCutoff ν)) =
      biInfTransferExpect (fun s ↦ transferStep (compCheckerWeightOp (φ (a s)) (φ (b s)))
        (isPrime s) (ν.transpose.edgeSeq s)) (transferCutoff ν) :=
  have ha' (s : ℤ) : constantCoeff (φ (a s)) = 0 := (hφ.map_constantCoeff _).trans (ha s)
  have hb' (s : ℤ) : constantCoeff (φ (b s)) = 0 := (hφ.map_constantCoeff _).trans (hb s)
  map_biInfTransferExpect hφ (isLowerChecker ν isPrime a b ha hb)
    (isRaiseChecker ν isPrime a b ha hb)
    (fun s ↦ transferStep_checker_preserves_eq_below (ha s) (hb s) _ _)
    (fun s Ψ _ ↦ isWeightGradedKet_checker_step (ha s) (hb s) _ _ Ψ)
    (isLowerChecker ν isPrime (fun s ↦ φ (a s)) (fun s ↦ φ (b s)) ha' hb')
    (isRaiseChecker ν isPrime (fun s ↦ φ (a s)) (fun s ↦ φ (b s)) ha' hb')
    (fun s ↦ transferStep_checker_preserves_eq_below (ha' s) (hb' s) _ _)
    (fun s Ψ _ ↦ isWeightGradedKet_checker_step (ha' s) (hb' s) _ _ Ψ)
    (fun s _ hΨ ↦ mapKet_transferStep_checker hφ (a s) (b s) _ _ hΨ)
/-- Ring-homomorphism covariance for Section 4.1 generating power series. -/
theorem map_section4_1_series {φ : MvPowerSeries Z2Z2 ℚ →+* MvPowerSeries σ ℚ}
    (hφ : IsOrderPreservingSeriesHom φ) (ν : YoungDiagram) (l : ℕ) :
    let q : Z2Z2 → MvPowerSeries σ ℚ := fun g ↦ φ (MvPowerSeries.X g)
    φ (extraPartitionSeries z2z2Coloring ⊥ ⊥ ν) = biInfTransferExpect (fun s ↦ transferStep
      (tildeQOp q (-s) ν) false (ν.transpose.edgeSeq s)) (transferCutoff ν) ∧
    φ (rpcPlusPowerSeries ν l) = biInfTransferExpect (fun s ↦ transferStep
      (barQOp q (-s) ν) (decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν) ∧
    φ (rpcMinusPowerSeries ν l) = biInfTransferExpect (fun s ↦ transferStep
      (hatQOp q (-s)) (decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν) ∧
    φ (z4InZ2Z2Series ν) = biInfTransferExpect (fun s ↦ transferStep
      (hatQOp q (-s)) false (ν.transpose.edgeSeq s)) (transferCutoff ν) := by
  have hX := MvPowerSeries.constantCoeff_X (R := ℚ) (σ := Z2Z2); refine ⟨?_, ?_, ?_, ?_⟩
  · rw [extraPartitionSeries_z2z2_eq_biInfTransferExpect]
    simp_rw [tildeQOp_def, z2z2CheckerWeight_eq]
    exact map_biInfTransferExpect_checker hφ ν _ _ _ (fun _ ↦ hX _) (fun _ ↦ hX _)
  · rw [rpcPlusPowerSeries_eq_biInfTransferExpect]; simp_rw [barQOp_def, z2z2CheckerWeight_eq]
    exact map_biInfTransferExpect_checker hφ ν _ _ _ (fun _ ↦ hX _) (fun _ ↦ hX _)
  · rw [rpcMinusPowerSeries_eq_biInfTransferExpect]
    simp_rw [hatQOp_def, z2z2SingleWeight_eq_checker, z2z2CheckerWeight_eq]
    exact map_biInfTransferExpect_checker hφ ν _ _ _ (fun _ ↦ hX _) (fun _ ↦ hX _)
  · rw [z4InZ2Z2Series_eq_biInfTransferExpect]
    simp_rw [hatQOp_def, z2z2SingleWeight_eq_checker, z2z2CheckerWeight_eq]
    exact map_biInfTransferExpect_checker hφ ν _ _ _ (fun _ ↦ hX _) (fun _ ↦ hX _)
end GeneralOperatorProducts

/-! ### 3. Staircase weight-operator relations (Lemmas 4.8, 4.10–4.11, Cor. 4.12) -/
section StaircaseWeightRelations
variable {σ : Type*}
/-- Power-series identity `rpcPlusPowerSeries = rpcMinusPowerSeries` on staircase partitions. -/
theorem rpcPlusPowerSeries_staircase_eq_minus (m l : ℕ) :
    rpcPlusPowerSeries (YoungDiagram.staircase m) l =
      rpcMinusPowerSeries (YoungDiagram.staircase m) l := by
  ext d; rw [coeff_rpcPlusPowerSeries, coeff_rpcMinusPowerSeries,
    rpcClassPlusL_staircase_eq_rpcClassMinusL]
/-- **Lemma 4.8 (`\label{RPC+RPC-}`, lines 2046–2054)**: $Z_{\mathfrak{RP}_+(\nu)} =
Z_{\mathfrak{RP}_-(\nu)}$ for $\nu = (m, m-1, \dots, 2, 1)$ ($m \ge 0$). -/
theorem lemma4_8_rpcGenFunPlus_eq_minus_staircase (m : ℕ) :
    rpcGenFunPlus (YoungDiagram.staircase m) = rpcGenFunMinus (YoungDiagram.staircase m) := by
  rw [rpcGenFunPlus_def, rpcGenFunMinus_def, rpcGenFunPlusL_def, rpcGenFunMinusL_def,
    rpcPlusPowerSeries_staircase_eq_minus]
/-- Closed uniform evaluation `diagCellCount (staircase m) k = (m + 1 - k.natAbs) / 2`. -/
theorem diagCellCount_staircase (m : ℕ) (k : ℤ) :
    diagCellCount (YoungDiagram.staircase m) k = (m + 1 - k.natAbs) / 2 := by
  rw [diagCellCount_def]
  have hset : ((YoungDiagram.staircase m).bcyCells.filter fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = k) =
      (Finset.range ((m + 1 - k.natAbs) / 2)).map ⟨fun s ↦ (k.toNat + s, (-k).toNat + s),
        fun _ _ h ↦ by have := (Prod.mk.inj h).1; omega⟩ := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, YoungDiagram.mem_bcyCells, YoungDiagram.memBCY_iff,
      YoungDiagram.rowLen_staircase, Finset.mem_map, Finset.mem_range]
    refine ⟨fun ⟨hij, hsub⟩ ↦ ⟨min i j, by omega, ?_⟩, fun ⟨s, hs, heq⟩ ↦ ?_⟩
    · change (k.toNat + min i j, (-k).toNat + min i j) = (i, j)
      by_cases hk : 0 ≤ k <;> exact Prod.ext (by omega) (by omega)
    · change (k.toNat + s, (-k).toNat + s) = (i, j) at heq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      by_cases hk : 0 ≤ k <;> exact ⟨by omega, by omega⟩
  rw [hset, Finset.card_map, Finset.card_range]
/-- **Equation `\label{v-color1}` (lines 2077–2082)** for $|\nu|_k$ on `staircase m`. -/
theorem eq_v_color1_diagCellCount_staircase (m : ℕ) (k : ℤ) :
    diagCellCount (YoungDiagram.staircase m) k = if (m : ℤ) < k.natAbs then 0
      else if m % 2 = 0 then m / 2 - k.natAbs / 2 else (m + 1) / 2 - (1 + k.natAbs) / 2 := by
  rw [diagCellCount_staircase]; split_ifs <;> omega
/-- Shift identity $\mho(k, \nu) = |\nu|_k + \lfloor (m + 1) / 2 \rfloor$ on `staircase m`. -/
theorem mhoCount_staircase_eq_add (m : ℕ) (k : ℤ) : mhoCount k (YoungDiagram.staircase m) =
    diagCellCount (YoungDiagram.staircase m) k + (m + 1) / 2 := by
  rw [mhoCount_def, diagCellCount_staircase]; rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · simp only [rho1_staircase_two_mul, rho2_staircase_two_mul, eps1_staircase_two_mul,
      eps2_staircase_two_mul, eps3_staircase_two_mul, eps4_staircase_two_mul]; split_ifs <;> omega
  · simp only [rho1_staircase_two_mul_add_one, rho2_staircase_two_mul_add_one,
      eps1_staircase_two_mul_add_one, eps2_staircase_two_mul_add_one,
      eps3_staircase_two_mul_add_one, eps4_staircase_two_mul_add_one]; split_ifs <;> omega
/-- **Equation `\label{v-color2}` (lines 2085–2091)** for $\mho(k, \nu)$ on `staircase m`. -/
theorem eq_v_color2_mhoCount_staircase (m : ℕ) (k : ℤ) : mhoCount k (YoungDiagram.staircase m) =
    if m % 2 = 0 then if (m : ℤ) < k.natAbs then m / 2 else m - k.natAbs / 2
    else if (m : ℤ) < k.natAbs then (m + 1) / 2 else m + 1 - (1 + k.natAbs) / 2 := by
  rw [mhoCount_staircase_eq_add, diagCellCount_staircase]; split_ifs <;> omega
/-- **Lemma 4.10 (`\label{operator-relation}`, lines 2065–2074)** on `staircase m`. -/
theorem lemma4_10_mho_sub_diagCellCount_mod_two (m : ℕ) (k : ℤ) :
    ((mhoCount k (YoungDiagram.staircase m) : ℤ) -
        (diagCellCount (YoungDiagram.staircase m) k : ℤ)) % 2 =
      if m % 4 = 0 ∨ m % 4 = 3 then 0 else 1 := by
  rw [mhoCount_staircase_eq_add]; push_cast; split_ifs <;> omega
/-- Six-regime evaluation of `tildeColorPair (staircase m) k` underlying Lemma 4.11. -/
theorem tildeColorPair_staircase (m : ℕ) (k : ℤ) :
    (m % 4 = 0 → -(m : ℤ) ≤ k → k ≤ (m : ℤ) → tildeColorPair (YoungDiagram.staircase m) k =
      if k % 4 = 0 then (color0, colorC) else if k % 4 = 1 then (colorA, colorB)
      else if k % 4 = 2 then (colorC, color0) else (colorB, colorA)) ∧
    (m % 4 = 1 → -(m : ℤ) ≤ k → k ≤ (m : ℤ) → tildeColorPair (YoungDiagram.staircase m) k =
      if k % 4 = 0 then (colorC, color0) else if k % 4 = 1 then (colorA, colorB)
      else if k % 4 = 2 then (color0, colorC) else (colorB, colorA)) ∧
    (m % 4 = 2 → -(m : ℤ) ≤ k → k ≤ (m : ℤ) → tildeColorPair (YoungDiagram.staircase m) k =
      if k % 4 = 0 then (colorC, color0) else if k % 4 = 1 then (colorB, colorA)
      else if k % 4 = 2 then (color0, colorC) else (colorA, colorB)) ∧
    (m % 4 = 3 → -(m : ℤ) ≤ k → k ≤ (m : ℤ) → tildeColorPair (YoungDiagram.staircase m) k =
      if k % 4 = 0 then (color0, colorC) else if k % 4 = 1 then (colorB, colorA)
      else if k % 4 = 2 then (colorC, color0) else (colorA, colorB)) ∧
    ((m : ℤ) < k → tildeColorPair (YoungDiagram.staircase m) k =
      if k % 2 = 0 then (color0, colorC) else (colorA, colorB)) ∧
    (k < -(m : ℤ) → tildeColorPair (YoungDiagram.staircase m) k =
      if k % 2 = 0 then (color0, colorC) else (colorB, colorA)) := by
  dsimp only [tildeColorPair]; rw [diagCellCount_staircase]
  refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ ↦ ?_,
    fun _ ↦ ?_⟩ <;> (split_ifs <;> first | omega | rfl)
/-- **Lemma 4.11 (`\label{weight-operator1}`, lines 2097–2146)** across regimes `(i)–(vi)`. -/
theorem lemma4_11_tildeQOp_staircase (q : Z2Z2 → MvPowerSeries σ ℚ) (m : ℕ) (k : ℤ) :
    (m % 4 = 0 → -(m : ℤ) ≤ k → k ≤ (m : ℤ) → tildeQOp q k (YoungDiagram.staircase m) =
      if k % 4 = 0 then z2z2CheckerWeight q color0 colorC
      else if k % 4 = 1 then z2z2CheckerWeight q colorA colorB
      else if k % 4 = 2 then z2z2CheckerWeight q colorC color0
      else z2z2CheckerWeight q colorB colorA) ∧
    (m % 4 = 1 → -(m : ℤ) ≤ k → k ≤ (m : ℤ) → tildeQOp q k (YoungDiagram.staircase m) =
      if k % 4 = 0 then z2z2CheckerWeight q colorC color0
      else if k % 4 = 1 then z2z2CheckerWeight q colorA colorB
      else if k % 4 = 2 then z2z2CheckerWeight q color0 colorC
      else z2z2CheckerWeight q colorB colorA) ∧
    (m % 4 = 2 → -(m : ℤ) ≤ k → k ≤ (m : ℤ) → tildeQOp q k (YoungDiagram.staircase m) =
      if k % 4 = 0 then z2z2CheckerWeight q colorC color0
      else if k % 4 = 1 then z2z2CheckerWeight q colorB colorA
      else if k % 4 = 2 then z2z2CheckerWeight q color0 colorC
      else z2z2CheckerWeight q colorA colorB) ∧
    (m % 4 = 3 → -(m : ℤ) ≤ k → k ≤ (m : ℤ) → tildeQOp q k (YoungDiagram.staircase m) =
      if k % 4 = 0 then z2z2CheckerWeight q color0 colorC
      else if k % 4 = 1 then z2z2CheckerWeight q colorB colorA
      else if k % 4 = 2 then z2z2CheckerWeight q colorC color0
      else z2z2CheckerWeight q colorA colorB) ∧
    ((m : ℤ) < k → tildeQOp q k (YoungDiagram.staircase m) =
      if k % 2 = 0 then z2z2CheckerWeight q color0 colorC else z2z2CheckerWeight q colorA colorB) ∧
    (k < -(m : ℤ) → tildeQOp q k (YoungDiagram.staircase m) = if k % 2 = 0 then
      z2z2CheckerWeight q color0 colorC else z2z2CheckerWeight q colorB colorA) := by
  have hp := tildeColorPair_staircase m k
  refine ⟨fun a b c ↦ by rw [tildeQOp_def, hp.1 a b c]; split_ifs <;> rfl,
    fun a b c ↦ by rw [tildeQOp_def, hp.2.1 a b c]; split_ifs <;> rfl,
    fun a b c ↦ by rw [tildeQOp_def, hp.2.2.1 a b c]; split_ifs <;> rfl,
    fun a b c ↦ by rw [tildeQOp_def, hp.2.2.2.1 a b c]; split_ifs <;> rfl,
    fun a ↦ by rw [tildeQOp_def, hp.2.2.2.2.1 a]; split_ifs <;> rfl,
    fun a ↦ by rw [tildeQOp_def, hp.2.2.2.2.2 a]; split_ifs <;> rfl⟩
/-- Color-pair exchange identity underlying Corollary 4.12 (`barColorPair` vs `tildeColorPair`). -/
theorem barColorPair_staircase_eq_map (m : ℕ) (k : ℤ) : barColorPair (YoungDiagram.staircase m) k =
    if m % 4 = 0 ∨ m % 4 = 3 then
      (swapABEquiv (tildeColorPair (YoungDiagram.staircase m) k).1,
       swapABEquiv (tildeColorPair (YoungDiagram.staircase m) k).2)
    else (swap0CEquiv (tildeColorPair (YoungDiagram.staircase m) k).1,
          swap0CEquiv (tildeColorPair (YoungDiagram.staircase m) k).2) := by
  dsimp only [barColorPair, tildeColorPair]; rw [mhoCount_staircase_eq_add]
  by_cases hm4 : m % 4 = 0 ∨ m % 4 = 3
  · rw [ite_eq_left hm4, show (diagCellCount (YoungDiagram.staircase m) k + (m + 1) / 2) % 2 =
      diagCellCount (YoungDiagram.staircase m) k % 2 by omega]; split_ifs <;> simp
  · rw [ite_eq_right hm4, show (diagCellCount (YoungDiagram.staircase m) k + (m + 1) / 2) % 2 =
      1 - diagCellCount (YoungDiagram.staircase m) k % 2 by omega]
    split_ifs <;> first | omega | simp
/-- **Corollary 4.12 (`\label{weight-operator2}`, lines 2149–2166)** on `staircase m`. -/
theorem cor4_12_barQOp_eq_tildeQOp_swap (q : Z2Z2 → MvPowerSeries σ ℚ) (m : ℕ) (k : ℤ) :
    (m % 4 = 0 ∨ m % 4 = 3 → barQOp q k (YoungDiagram.staircase m) =
      tildeQOp (q ∘ swapABEquiv) k (YoungDiagram.staircase m)) ∧
    (m % 4 = 1 ∨ m % 4 = 2 → barQOp q k (YoungDiagram.staircase m) =
      tildeQOp (q ∘ swap0CEquiv) k (YoungDiagram.staircase m)) :=
  have hp := barColorPair_staircase_eq_map m k
  ⟨fun hm ↦ by rw [ite_eq_left hm] at hp; rw [barQOp_def, hp, tildeQOp_def]; rfl,
   fun hm ↦ by rw [ite_eq_right (by omega)] at hp; rw [barQOp_def, hp, tildeQOp_def]; rfl⟩
end StaircaseWeightRelations

/-! ### 4. Factored staircase operator products (Lemmas 4.13–4.15 & Remark 4.16) -/
section StaircaseFactorizations
variable {σ : Type*}
/-- Checkerboard transfer step $Q_{gh} \Gamma^{\sharp}_{\mathrm{sign}(s)}(1)$. -/
@[expose] noncomputable def checkerStep (q : Z2Z2 → MvPowerSeries σ ℚ) (g h : Z2Z2)
    (isPrime : Bool) (s : ℤ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    CompPartFock (MvPowerSeries σ ℚ) := transferStep (z2z2CheckerWeight q g h) isPrime s Ψ
theorem checkerStep_def (q : Z2Z2 → MvPowerSeries σ ℚ) (g h : Z2Z2) (isPrime : Bool) (s : ℤ) :
    checkerStep q g h isPrime s = transferStep (z2z2CheckerWeight q g h) isPrime s := rfl
/-- Single-color transfer step $Q_g \Gamma^{\sharp}_{\mathrm{sign}(s)}(1)$. -/
@[expose] noncomputable def singleStep (q : Z2Z2 → MvPowerSeries σ ℚ) (g : Z2Z2)
    (isPrime : Bool) (s : ℤ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    CompPartFock (MvPowerSeries σ ℚ) := transferStep (z2z2SingleWeight q g) isPrime s Ψ
theorem singleStep_def (q : Z2Z2 → MvPowerSeries σ ℚ) (g : Z2Z2) (isPrime : Bool) (s : ℤ) :
    singleStep q g isPrime s = transferStep (z2z2SingleWeight q g) isPrime s := rfl
private lemma trProd4 (S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (a b : ℤ) (h : b = a + 3) (Ψ) :
    transferRangeProd S a b Ψ = S a (S (a + 1) (S (a + 2) (S (a + 3) Ψ))) := by
  subst h; rw [transferRangeProd_cons_left S (by omega), transferRangeProd_cons_left S (by omega),
    transferRangeProd_cons_left S (by omega), show a + 1 + 1 + 1 = a + 3 by ring,
    show a + 1 + 1 = a + 2 by ring, transferRangeProd_self]
private lemma trProd4_iter
    (S : ℤ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (BM : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)) (a : ℤ) (l : ℕ)
    (hBM : ∀ j : ℕ, j < l → ∀ Ψ, S (a + 4 * (j : ℤ)) (S (a + 4 * (j : ℤ) + 1)
      (S (a + 4 * (j : ℤ) + 2) (S (a + 4 * (j : ℤ) + 3) Ψ))) = BM Ψ) (Ψ) :
    transferRangeProd S a (a + 4 * (l : ℤ) - 1) Ψ = BM^[l] Ψ := by
  induction l generalizing a with
  | zero => rw [Int.ofNat_zero, mul_zero, add_zero, transferRangeProd_of_gt _ (by omega)]; rfl
  | succ l ih =>
    rw [transferRangeProd_append S (m := a + 3) (by omega) (by omega), trProd4 S a (a + 3) rfl,
      show a + 3 + 1 = a + 4 by ring,
      show a + 4 * ((l + 1 : ℕ) : ℤ) - 1 = (a + 4) + 4 * (l : ℤ) - 1 by omega, ih (a + 4)
        (fun j hj Φ ↦ by simpa [show a + 4 + 4 * (j : ℤ) = a + 4 * ((j + 1 : ℕ) : ℤ) by omega,
          add_assoc] using hBM (j + 1) (by omega) Φ), Function.iterate_succ_apply']
    simpa using hBM 0 (Nat.succ_pos l) (BM^[l] Ψ)
private lemma biInfTransferExpect_staircase_tails {a b : ℤ → MvPowerSeries σ ℚ}
    (ha : ∀ s, constantCoeff (a s) = 0) (hb : ∀ s, constantCoeff (b s) = 0)
    (isPrime : ℤ → Bool) (m p : ℕ) (hp : 1 ≤ p)
    (BL BR : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ))
    (hBL : IsLoweringBlock BL) (hBR : IsRaisingBlock BR)
    (hL : ∀ k : ℕ, ∀ Ψ, transferRangeProd
      (fun s ↦ transferStep (compCheckerWeightOp (a s) (b s)) (isPrime s) 1)
      (-(m : ℤ) - (p : ℤ) * ((k + 1 : ℕ) : ℤ)) (-(m : ℤ) - (p : ℤ) * (k : ℤ) - 1) Ψ = BL Ψ)
    (hR : ∀ k : ℕ, ∀ Ψ, transferRangeProd
      (fun s ↦ transferStep (compCheckerWeightOp (a s) (b s)) (isPrime s) (-1))
      ((m : ℤ) + (p : ℤ) * (k : ℤ)) ((m : ℤ) - 1 + (p : ℤ) * ((k + 1 : ℕ) : ℤ)) Ψ = BR Ψ) :
    let ν := YoungDiagram.staircase m
    biInfTransferExpect (fun s ↦ transferStep (compCheckerWeightOp (a s) (b s)) (isPrime s)
      (ν.transpose.edgeSeq s)) (transferCutoff ν) = infLeftTailBra (fun _ ↦ BL)
        (transferRangeProd (fun s ↦ transferStep (compCheckerWeightOp (a s) (b s)) (isPrime s)
          (ν.transpose.edgeSeq s)) (-(m : ℤ)) ((m : ℤ) - 1) (infRightTailKet (fun _ ↦ BR))) := by
  intro ν; have htr := YoungDiagram.staircase_transpose m
  refine biInfTransferExpect_eq_periodic_tails (isLowerChecker ν isPrime a b ha hb)
    (isRaiseChecker ν isPrime a b ha hb)
    (fun s ↦ transferStep_checker_preserves_eq_below (ha s) (hb s) _ _)
    (fun s Ψ _ ↦ isWeightGradedKet_checker_step (ha s) (hb s) _ _ Ψ) hp (by omega) hBL hBR
    (fun k Ψ ↦ ?_) (fun k Ψ ↦ ?_)
  · rw [transferRangeProd_congr (g := fun s ↦ transferStep (compCheckerWeightOp (a s) (b s))
      (isPrime s) 1) fun s _ hs _ ↦ by
        have hlt : s < -(m : ℤ) := by nlinarith
        rw [htr, YoungDiagram.edgeSeq_eq_one_of_lt (by rw [YoungDiagram.colLen_staircase]; omega)]]
    exact hL k Ψ
  · rw [transferRangeProd_congr (g := fun s ↦ transferStep (compCheckerWeightOp (a s) (b s))
      (isPrime s) (-1)) fun s hs _ _ ↦ by
        have hle : (m : ℤ) ≤ s := by nlinarith
        rw [htr, YoungDiagram.edgeSeq_eq_neg_one_of_ge
          (by rw [YoungDiagram.rowLen_staircase]; omega)]]
    simpa only [show (m : ℤ) - 1 + 1 + (p : ℤ) * (k : ℤ) = (m : ℤ) + (p : ℤ) * (k : ℤ) by ring]
      using hR k Ψ
private lemma edgeSeq_staircase_mid {m : ℕ} {s : ℤ} (h1 : -(m : ℤ) ≤ s) (h2 : s < (m : ℤ)) :
    (YoungDiagram.staircase m).transpose.edgeSeq s = if (s + (m : ℤ)) % 2 = 0 then -1 else 1 := by
  rw [YoungDiagram.staircase_transpose]; rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · rw [YoungDiagram.edgeSeq_staircase_two_mul (by omega) (by omega)]; split_ifs <;> omega
  · rw [YoungDiagram.edgeSeq_staircase_two_mul_add_one (by omega) (by omega)]; split_ifs <;> omega
private lemma edgeSeq_four {m : ℕ} {s : ℤ} (h1 : -(m : ℤ) ≤ s) (h2 : s + 3 < (m : ℤ))
    (hp : (s + (m : ℤ)) % 2 = 0) : (YoungDiagram.staircase m).transpose.edgeSeq s = -1 ∧
      (YoungDiagram.staircase m).transpose.edgeSeq (s + 1) = 1 ∧
      (YoungDiagram.staircase m).transpose.edgeSeq (s + 2) = -1 ∧
      (YoungDiagram.staircase m).transpose.edgeSeq (s + 3) = 1 :=
  ⟨by rw [edgeSeq_staircase_mid (by omega) (by omega), ite_eq_left (by omega)],
   by rw [edgeSeq_staircase_mid (by omega) (by omega), ite_eq_right (by omega)],
   by rw [edgeSeq_staircase_mid (by omega) (by omega), ite_eq_left (by omega)],
   by rw [edgeSeq_staircase_mid (by omega) (by omega), ite_eq_right (by omega)]⟩
/-- Even-staircase checkerboard transfer expectation. -/
noncomputable abbrev checkerStaircaseEvenExpect (q : Z2Z2 → MvPowerSeries σ ℚ) (altPrime : Bool)
    (r : ℕ) : MvPowerSeries σ ℚ := infLeftTailBra
  (fun _ ↦ checkerStep q color0 colorC altPrime 1 ∘ checkerStep q colorA colorB false 1)
  (((checkerStep q color0 colorC altPrime (-1) ∘ checkerStep q colorB colorA false 1 ∘
      checkerStep q colorC color0 altPrime (-1) ∘ checkerStep q colorA colorB false 1)^[r])
    (infRightTailKet (fun _ ↦
      checkerStep q color0 colorC altPrime (-1) ∘ checkerStep q colorB colorA false (-1))))
/-- Odd-staircase checkerboard transfer expectation. -/
noncomputable abbrev checkerStaircaseOddExpect (q : Z2Z2 → MvPowerSeries σ ℚ) (altPrime : Bool)
    (r : ℕ) : MvPowerSeries σ ℚ := infLeftTailBra
  (fun _ ↦ checkerStep q colorA colorB false 1 ∘ checkerStep q color0 colorC altPrime 1)
  (((checkerStep q colorA colorB false (-1) ∘ checkerStep q colorC color0 altPrime 1 ∘
      checkerStep q colorB colorA false (-1) ∘ checkerStep q color0 colorC altPrime 1)^[r])
    (checkerStep q colorA colorB false (-1) (checkerStep q colorC color0 altPrime 1
      (infRightTailKet (fun _ ↦
        checkerStep q colorB colorA false (-1) ∘ checkerStep q color0 colorC altPrime (-1))))))
/-- Even-$m$ single-color staircase expectation. -/
noncomputable abbrev diagStaircaseEvenExpect (q : Z2Z2 → MvPowerSeries σ ℚ)
    (z₁ z₂ z₃ z₄ : Z2Z2) (altPrime : Bool) (l : ℕ) : MvPowerSeries σ ℚ := infLeftTailBra
  (fun _ ↦ singleStep q z₁ altPrime 1 ∘ singleStep q z₂ false 1 ∘
    singleStep q z₃ altPrime 1 ∘ singleStep q z₄ false 1)
  (((singleStep q z₁ altPrime (-1) ∘ singleStep q z₂ false 1 ∘
      singleStep q z₃ altPrime (-1) ∘ singleStep q z₄ false 1)^[l])
    (infRightTailKet (fun _ ↦ singleStep q z₁ altPrime (-1) ∘ singleStep q z₂ false (-1) ∘
      singleStep q z₃ altPrime (-1) ∘ singleStep q z₄ false (-1))))
theorem diagStaircaseEvenExpect_def (q : Z2Z2 → MvPowerSeries σ ℚ)
    (z₁ z₂ z₃ z₄ : Z2Z2) (altPrime : Bool) (l : ℕ) :
    diagStaircaseEvenExpect q z₁ z₂ z₃ z₄ altPrime l = infLeftTailBra
      (fun _ ↦ singleStep q z₁ altPrime 1 ∘ singleStep q z₂ false 1 ∘
        singleStep q z₃ altPrime 1 ∘ singleStep q z₄ false 1)
      (((singleStep q z₁ altPrime (-1) ∘ singleStep q z₂ false 1 ∘
          singleStep q z₃ altPrime (-1) ∘ singleStep q z₄ false 1)^[l])
        (infRightTailKet (fun _ ↦ singleStep q z₁ altPrime (-1) ∘ singleStep q z₂ false (-1) ∘
          singleStep q z₃ altPrime (-1) ∘ singleStep q z₄ false (-1)))) := rfl
/-- Odd-$m$ single-color staircase expectation. -/
noncomputable abbrev diagStaircaseOddExpect (q : Z2Z2 → MvPowerSeries σ ℚ)
    (z₁ z₂ z₃ z₄ : Z2Z2) (altPrime : Bool) (l : ℕ) : MvPowerSeries σ ℚ := infLeftTailBra
  (fun _ ↦ singleStep q z₁ false 1 ∘ singleStep q z₂ altPrime 1 ∘
    singleStep q z₃ false 1 ∘ singleStep q z₄ altPrime 1)
  (((singleStep q z₁ false (-1) ∘ singleStep q z₂ altPrime 1 ∘
      singleStep q z₃ false (-1) ∘ singleStep q z₄ altPrime 1)^[l])
    (singleStep q z₁ false (-1) (singleStep q z₂ altPrime 1
      (infRightTailKet (fun _ ↦ singleStep q z₃ false (-1) ∘ singleStep q z₄ altPrime (-1) ∘
        singleStep q z₁ false (-1) ∘ singleStep q z₂ altPrime (-1))))))
theorem diagStaircaseOddExpect_def (q : Z2Z2 → MvPowerSeries σ ℚ)
    (z₁ z₂ z₃ z₄ : Z2Z2) (altPrime : Bool) (l : ℕ) :
    diagStaircaseOddExpect q z₁ z₂ z₃ z₄ altPrime l = infLeftTailBra
      (fun _ ↦ singleStep q z₁ false 1 ∘ singleStep q z₂ altPrime 1 ∘
        singleStep q z₃ false 1 ∘ singleStep q z₄ altPrime 1)
      (((singleStep q z₁ false (-1) ∘ singleStep q z₂ altPrime 1 ∘
          singleStep q z₃ false (-1) ∘ singleStep q z₄ altPrime 1)^[l])
        (singleStep q z₁ false (-1) (singleStep q z₂ altPrime 1
          (infRightTailKet (fun _ ↦ singleStep q z₃ false (-1) ∘ singleStep q z₄ altPrime (-1) ∘
            singleStep q z₁ false (-1) ∘ singleStep q z₂ altPrime (-1)))))) := rfl
private lemma tildePair_out (m : ℕ) (s : ℤ) :
    (s < -(m : ℤ) → tildeColorPair (YoungDiagram.staircase m) (-s) =
      if s % 2 = 0 then (color0, colorC) else (colorA, colorB)) ∧
    ((m : ℤ) ≤ s → tildeColorPair (YoungDiagram.staircase m) (-s) =
      if s % 2 = 0 then (color0, colorC) else (colorB, colorA)) := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have h := (tildeColorPair_staircase m (-s)).2.2.2.2.1 (by omega)
    by_cases hs2 : s % 2 = 0 <;> [simpa [hs2, show (-s) % 2 = 0 by omega] using h;
      simpa [hs2, show (-s) % 2 ≠ 0 by omega] using h]
  · dsimp only [tildeColorPair]; rw [diagCellCount_staircase]; split_ifs <;> first | omega | rfl
private lemma tildePair_mid (m : ℕ) {s : ℤ} (h1 : -(m : ℤ) ≤ s) (h2 : s ≤ (m : ℤ))
    {c : Z2Z2 × Z2Z2}
    (hc : (m % 2 = 0 ∧ ((s + m) % 4 = 0 ∧ c = (color0, colorC) ∨
        (s + m) % 4 = 1 ∧ c = (colorB, colorA) ∨ (s + m) % 4 = 2 ∧ c = (colorC, color0) ∨
        (s + m) % 4 = 3 ∧ c = (colorA, colorB))) ∨
      (m % 2 = 1 ∧ ((s + m) % 4 = 0 ∧ c = (colorA, colorB) ∨
        (s + m) % 4 = 1 ∧ c = (colorC, color0) ∨ (s + m) % 4 = 2 ∧ c = (colorB, colorA) ∨
        (s + m) % 4 = 3 ∧ c = (color0, colorC)))) :
    tildeColorPair (YoungDiagram.staircase m) (-s) = c := by
  have hp := tildeColorPair_staircase m (-s)
  rcases hc with ⟨hm, hc⟩ | ⟨hm, hc⟩
  · rcases (by omega : m % 4 = 0 ∨ m % 4 = 2) with hm4 | hm4
    · have := hp.1 hm4 (by omega) (by omega); rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
        ⟨h, rfl⟩ <;> (rw [this]; split_ifs <;> first | omega | rfl)
    · have := hp.2.2.1 hm4 (by omega) (by omega); rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
        ⟨h, rfl⟩ <;> (rw [this]; split_ifs <;> first | omega | rfl)
  · rcases (by omega : m % 4 = 1 ∨ m % 4 = 3) with hm4 | hm4
    · have := hp.2.1 hm4 (by omega) (by omega); rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
        ⟨h, rfl⟩ <;> (rw [this]; split_ifs <;> first | omega | rfl)
    · have := hp.2.2.2.1 hm4 (by omega) (by omega); rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩ |
        ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> (rw [this]; split_ifs <;> first | omega | rfl)
private lemma tildeStep_at (q : Z2Z2 → MvPowerSeries σ ℚ) (m : ℕ) (altPrime p : Bool)
    (s : ℤ) (c : Z2Z2 × Z2Z2) (e : ℤ) (hc : tildeColorPair (YoungDiagram.staircase m) (-s) = c)
    (hp : (altPrime && decide (s % 2 = 0)) = p) :
    transferStep (compCheckerWeightOp (q (tildeColorPair (YoungDiagram.staircase m) (-s)).1)
        (q (tildeColorPair (YoungDiagram.staircase m) (-s)).2))
      (altPrime && decide (s % 2 = 0)) e = checkerStep q c.1 c.2 p e := by
  simp_rw [checkerStep_def, z2z2CheckerWeight_eq]; rw [hc, hp]
private lemma staircase_block {a b : ℤ → MvPowerSeries σ ℚ} (isPrime : ℤ → Bool) (m r k : ℕ)
    (hm : m = 2 * r + k) (hk : k = 0 ∨ k = 1)
    (BM : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)) (Ψ)
    (hBM : ∀ j : ℕ, j < r → ∀ Φ,
      let S := fun s e ↦ transferStep (compCheckerWeightOp (a s) (b s)) (isPrime s) e
      let t := -(m : ℤ) + 4 * j
      S t (-1) (S (t + 1) 1 (S (t + 2) (-1) (S (t + 3) 1 Φ))) = BM Φ) :
    let S := fun s ↦ transferStep (compCheckerWeightOp (a s) (b s)) (isPrime s)
      ((YoungDiagram.staircase m).transpose.edgeSeq s)
    transferRangeProd S (-(m : ℤ)) ((m : ℤ) - 1) Ψ = if k = 0 then BM^[r] Ψ
      else BM^[r] (transferStep (compCheckerWeightOp (a (-(m : ℤ) + 4 * r)) (b (-(m : ℤ) + 4 * r)))
        (isPrime (-(m : ℤ) + 4 * r)) (-1) (transferStep (compCheckerWeightOp
          (a (-(m : ℤ) + 4 * r + 1)) (b (-(m : ℤ) + 4 * r + 1)))
          (isPrime (-(m : ℤ) + 4 * r + 1)) 1 Ψ)) := by
  intro S; subst hm
  have hmid (j : ℕ) (hj : j < r) (Φ) : S (-((2 * r + k : ℕ) : ℤ) + 4 * j)
      (S (-((2 * r + k : ℕ) : ℤ) + 4 * j + 1) (S (-((2 * r + k : ℕ) : ℤ) + 4 * j + 2)
        (S (-((2 * r + k : ℕ) : ℤ) + 4 * j + 3) Φ))) = BM Φ := by
    obtain ⟨e0, e1, e2, e3⟩ := edgeSeq_four (m := 2 * r + k) (s := -(2 * (r : ℤ) + k) + 4 * j)
      (by omega) (by omega) (by rcases hk with rfl | rfl <;> omega)
    dsimp only [S]; push_cast; rw [e0, e1, e2, e3]; exact hBM j hj Φ
  rcases hk with rfl | rfl
  · rw [ite_eq_left rfl, show ((2 * r + 0 : ℕ) : ℤ) - 1 = -((2 * r + 0 : ℕ) : ℤ) + 4 * (r : ℤ) - 1
      by push_cast; omega]; exact trProd4_iter S BM (-((2 * r + 0 : ℕ) : ℤ)) r hmid Ψ
  · rw [ite_eq_right one_ne_zero, show ((2 * r + 1 : ℕ) : ℤ) - 1 =
        -((2 * r + 1 : ℕ) : ℤ) + 4 * (r : ℤ) + 1 by push_cast; omega,
      transferRangeProd_append S (m := -((2 * r + 1 : ℕ) : ℤ) + 4 * (r : ℤ) - 1)
        (by omega) (by omega), trProd4_iter S BM (-((2 * r + 1 : ℕ) : ℤ)) r hmid,
      show -((2 * r + 1 : ℕ) : ℤ) + 4 * (r : ℤ) - 1 + 1 = -((2 * r + 1 : ℕ) : ℤ) + 4 * (r : ℤ)
        by ring, transferRangeProd_cons_left S (by omega), transferRangeProd_self]
    congr 1; dsimp only [S]; push_cast; rw [edgeSeq_staircase_mid (by omega) (by omega),
      ite_eq_left (by omega), edgeSeq_staircase_mid (by omega) (by omega), ite_eq_right (by omega)]
private lemma tildeTail2 (q : Z2Z2 → MvPowerSeries σ ℚ) (altPrime p₁ p₂ : Bool) (m : ℕ)
    (a b e : ℤ) (c₁ c₂ : Z2Z2 × Z2Z2) (hb : b = a + 1)
    (h1 : tildeColorPair (YoungDiagram.staircase m) (-a) = c₁)
    (h2 : tildeColorPair (YoungDiagram.staircase m) (-(a + 1)) = c₂)
    (q1 : (altPrime && decide (a % 2 = 0)) = p₁)
    (q2 : (altPrime && decide ((a + 1) % 2 = 0)) = p₂) (Ψ) : transferRangeProd (fun s ↦
      transferStep (compCheckerWeightOp (q (tildeColorPair (YoungDiagram.staircase m) (-s)).1)
        (q (tildeColorPair (YoungDiagram.staircase m) (-s)).2))
      (altPrime && decide (s % 2 = 0)) e) a b Ψ =
      (checkerStep q c₁.1 c₁.2 p₁ e ∘ checkerStep q c₂.1 c₂.2 p₂ e) Ψ := by
  subst hb; rw [transferRangeProd_cons_left _ (by omega), transferRangeProd_self]
  dsimp only [Function.comp_apply]
  rw [tildeStep_at q m altPrime p₁ a c₁ e h1 q1, tildeStep_at q m altPrime p₂ (a + 1) c₂ e h2 q2]
private lemma alt_true {altPrime : Bool} {s : ℤ} (hs : s % 2 = 0) :
    (altPrime && decide (s % 2 = 0)) = altPrime := by rw [decide_eq_true hs, Bool.and_true]
private lemma alt_false {altPrime : Bool} {s : ℤ} (hs : s % 2 ≠ 0) :
    (altPrime && decide (s % 2 = 0)) = false := by rw [decide_eq_false hs, Bool.and_false]
private lemma biInfTransferExpect_tildeQOp_aux {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (altPrime : Bool) (r k : ℕ) (hk : k = 0 ∨ k = 1) :
    let ν := YoungDiagram.staircase (2 * r + k)
    biInfTransferExpect (fun s ↦ transferStep (tildeQOp q (-s) ν)
        (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν) =
      if k = 0 then checkerStaircaseEvenExpect q altPrime r
      else checkerStaircaseOddExpect q altPrime r := by
  intro ν; have hfn : (fun s ↦ transferStep (tildeQOp q (-s) ν) (altPrime && decide (s % 2 = 0))
      (ν.transpose.edgeSeq s)) = fun s ↦ transferStep (compCheckerWeightOp
        (q (tildeColorPair ν (-s)).1) (q (tildeColorPair ν (-s)).2))
        (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s) := by
    funext s; rw [tildeQOp_def, z2z2CheckerWeight_eq]
  have hL (c₁ c₂ : Z2Z2 × Z2Z2) (p₁ p₂ : Bool) : IsLoweringBlock (checkerStep q c₁.1 c₁.2 p₁ 1 ∘
      checkerStep q c₂.1 c₂.2 p₂ 1) :=
    (isLoweringBlock_transferStep_checker (hq _) (hq _) _ (by omega)).comp
      (isLoweringBlock_transferStep_checker (hq _) (hq _) _ (by omega))
  have hR (c₁ c₂ : Z2Z2 × Z2Z2) (p₁ p₂ : Bool) : IsRaisingBlock (checkerStep q c₁.1 c₁.2 p₁ (-1) ∘
      checkerStep q c₂.1 c₂.2 p₂ (-1)) :=
    (isRaisingBlock_transferStep_checker (hq _) (hq _) _ (by omega)).comp
      (isRaisingBlock_transferStep_checker (hq _) (hq _) _ (by omega))
  rcases hk with rfl | rfl
  · rw [ite_eq_left rfl, hfn, biInfTransferExpect_staircase_tails (fun _ ↦ hq _) (fun _ ↦ hq _) _
        (2 * r + 0) 2 (by omega) _ _ (hL (color0, colorC) (colorA, colorB) altPrime false)
        (hR (color0, colorC) (colorB, colorA) altPrime false)
        (fun j Ψ ↦ by
          push_cast; exact tildeTail2 q altPrime altPrime false (2 * r + 0) _ _ 1
            (color0, colorC) (colorA, colorB) (by omega)
            (((tildePair_out (2 * r + 0) _).1 (by omega)).trans (ite_eq_left (by omega)))
            (((tildePair_out (2 * r + 0) _).1 (by omega)).trans (ite_eq_right (by omega)))
            (alt_true (by omega)) (alt_false (by omega)) Ψ)
        (fun j Ψ ↦ by
          push_cast; exact tildeTail2 q altPrime altPrime false (2 * r + 0) _ _ (-1)
            (color0, colorC) (colorB, colorA) (by omega)
            (((tildePair_out (2 * r + 0) _).2 (by omega)).trans (ite_eq_left (by omega)))
            (((tildePair_out (2 * r + 0) _).2 (by omega)).trans (ite_eq_right (by omega)))
            (alt_true (by omega)) (alt_false (by omega)) Ψ)]
    congr 1; rw [staircase_block _ (2 * r + 0) r 0 rfl (.inl rfl) _ _ fun j hj Φ ↦ by
      dsimp only [Function.comp_apply]
      rw [tildeStep_at q (2 * r + 0) altPrime altPrime _ (color0, colorC) (-1)
          (tildePair_mid _ (by omega) (by omega) (.inl ⟨by omega, .inl ⟨by omega, rfl⟩⟩))
          (alt_true (by omega)),
        tildeStep_at q (2 * r + 0) altPrime false _ (colorB, colorA) 1
          (tildePair_mid _ (by omega) (by omega) (.inl ⟨by omega, .inr <| .inl ⟨by omega, rfl⟩⟩))
          (alt_false (by omega)),
        tildeStep_at q (2 * r + 0) altPrime altPrime _ (colorC, color0) (-1)
          (tildePair_mid _ (by omega) (by omega)
            (.inl ⟨by omega, .inr <| .inr <| .inl ⟨by omega, rfl⟩⟩)) (alt_true (by omega)),
        tildeStep_at q (2 * r + 0) altPrime false _ (colorA, colorB) 1
          (tildePair_mid _ (by omega) (by omega)
            (.inl ⟨by omega, .inr <| .inr <| .inr ⟨by omega, rfl⟩⟩)) (alt_false (by omega))]]
    rw [ite_eq_left rfl]; rfl
  · rw [ite_eq_right one_ne_zero, hfn, biInfTransferExpect_staircase_tails (fun _ ↦ hq _)
        (fun _ ↦ hq _) _ (2 * r + 1) 2 (by omega) _ _
        (hL (colorA, colorB) (color0, colorC) false altPrime)
        (hR (colorB, colorA) (color0, colorC) false altPrime)
        (fun j Ψ ↦ by
          push_cast; exact tildeTail2 q altPrime false altPrime (2 * r + 1) _ _ 1
            (colorA, colorB) (color0, colorC) (by omega)
            (((tildePair_out (2 * r + 1) _).1 (by omega)).trans (ite_eq_right (by omega)))
            (((tildePair_out (2 * r + 1) _).1 (by omega)).trans (ite_eq_left (by omega)))
            (alt_false (by omega)) (alt_true (by omega)) Ψ)
        (fun j Ψ ↦ by
          push_cast; exact tildeTail2 q altPrime false altPrime (2 * r + 1) _ _ (-1)
            (colorB, colorA) (color0, colorC) (by omega)
            (((tildePair_out (2 * r + 1) _).2 (by omega)).trans (ite_eq_right (by omega)))
            (((tildePair_out (2 * r + 1) _).2 (by omega)).trans (ite_eq_left (by omega)))
            (alt_false (by omega)) (alt_true (by omega)) Ψ)]
    congr 1; rw [staircase_block _ (2 * r + 1) r 1 rfl (.inr rfl) _ _ fun j hj Φ ↦ by
      dsimp only [Function.comp_apply]
      rw [tildeStep_at q (2 * r + 1) altPrime false _ (colorA, colorB) (-1)
          (tildePair_mid _ (by omega) (by omega) (.inr ⟨by omega, .inl ⟨by omega, rfl⟩⟩))
          (alt_false (by omega)),
        tildeStep_at q (2 * r + 1) altPrime altPrime _ (colorC, color0) 1
          (tildePair_mid _ (by omega) (by omega) (.inr ⟨by omega, .inr <| .inl ⟨by omega, rfl⟩⟩))
          (alt_true (by omega)),
        tildeStep_at q (2 * r + 1) altPrime false _ (colorB, colorA) (-1)
          (tildePair_mid _ (by omega) (by omega)
            (.inr ⟨by omega, .inr <| .inr <| .inl ⟨by omega, rfl⟩⟩)) (alt_false (by omega)),
        tildeStep_at q (2 * r + 1) altPrime altPrime _ (color0, colorC) 1
          (tildePair_mid _ (by omega) (by omega)
            (.inr ⟨by omega, .inr <| .inr <| .inr ⟨by omega, rfl⟩⟩)) (alt_true (by omega))]]
    rw [ite_eq_right one_ne_zero]; congr 1
    rw [tildeStep_at q (2 * r + 1) altPrime false _ (colorA, colorB) (-1) (tildePair_mid _
        (by omega) (by omega) (.inr ⟨by omega, .inl ⟨by omega, rfl⟩⟩)) (alt_false (by omega)),
      tildeStep_at q (2 * r + 1) altPrime altPrime _ (colorC, color0) 1 (tildePair_mid _
        (by omega) (by omega) (.inr ⟨by omega, .inr <| .inl ⟨by omega, rfl⟩⟩))
        (alt_true (by omega))]
/-- Periodic-tail factorization of $\widetilde{Q}_{-s,\nu}$ on $\nu = (2r, \dots, 1)$. -/
theorem biInfTransferExpect_tildeQOp_even {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (altPrime : Bool) (r : ℕ) :
    let ν := YoungDiagram.staircase (2 * r)
    biInfTransferExpect (fun s ↦ transferStep (tildeQOp q (-s) ν)
        (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν) =
      checkerStaircaseEvenExpect q altPrime r := by
  simpa only [Nat.add_zero, ↓reduceIte] using
    biInfTransferExpect_tildeQOp_aux hq altPrime r 0 (.inl rfl)
/-- Periodic-tail factorization of $\widetilde{Q}_{-s,\nu}$ on $\nu = (2r+1, \dots, 1)$. -/
theorem biInfTransferExpect_tildeQOp_odd {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (altPrime : Bool) (r : ℕ) :
    let ν := YoungDiagram.staircase (2 * r + 1)
    biInfTransferExpect (fun s ↦ transferStep (tildeQOp q (-s) ν)
        (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν) =
      checkerStaircaseOddExpect q altPrime r := by
  simpa only [one_ne_zero, ↓reduceIte] using
    biInfTransferExpect_tildeQOp_aux hq altPrime r 1 (.inr rfl)
/-- **Lemma 4.13 `(i)` (`\label{Z2Z2-0}`, lines 2173–2179)** for $m \equiv 0 \pmod 2$. -/
theorem lemma4_13_dtZ2Z2_even {m : ℕ} (hm : m % 2 = 0) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ)
      (FormalSeriesField Z2Z2) (checkerStaircaseEvenExpect q false (m / 2)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = 2 * r := ⟨m / 2, by omega⟩
  rw [dtZ2Z2Vertex_one_leg_eq_algebraMap, extraPartitionSeries_z2z2_eq_biInfTransferExpect,
    show 2 * r / 2 = r by omega]
  exact congrArg _ (biInfTransferExpect_tildeQOp_even MvPowerSeries.constantCoeff_X false r)
/-- **Lemma 4.13 `(ii)` (`\label{Z2Z2-1}`, lines 2180–2187)** for $m \equiv 1 \pmod 2$. -/
theorem lemma4_13_dtZ2Z2_odd {m : ℕ} (hm : m % 2 = 1) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ)
      (FormalSeriesField Z2Z2) (checkerStaircaseOddExpect q false ((m - 1) / 2)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = 2 * r + 1 := ⟨(m - 1) / 2, by omega⟩
  rw [dtZ2Z2Vertex_one_leg_eq_algebraMap, extraPartitionSeries_z2z2_eq_biInfTransferExpect,
    show (2 * r + 1 - 1) / 2 = r by omega]
  exact congrArg _ (biInfTransferExpect_tildeQOp_odd MvPowerSeries.constantCoeff_X false r)
/-- Polymorphic periodic-tail factorizations of $\overline{Q}_{-s,\nu}$ across $m \bmod 4$. -/
theorem biInfTransferExpect_barQOp_staircase {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (m : ℕ) : let ν := YoungDiagram.staircase m
    let E := biInfTransferExpect (fun s ↦ transferStep (barQOp q (-s) ν)
      (decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν)
    (m % 4 = 0 → E = checkerStaircaseEvenExpect (q ∘ swapABEquiv) true (m / 2)) ∧
    (m % 4 = 1 → E = checkerStaircaseOddExpect (q ∘ swap0CEquiv) true ((m - 1) / 2)) ∧
    (m % 4 = 2 → E = checkerStaircaseEvenExpect (q ∘ swap0CEquiv) true (m / 2)) ∧
    (m % 4 = 3 → E = checkerStaircaseOddExpect (q ∘ swapABEquiv) true ((m - 1) / 2)) := by
  intro ν E; have h12 := cor4_12_barQOp_eq_tildeQOp_swap q m
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 2 * k := ⟨m / 2, by omega⟩
    simp_rw [E, ν, fun s ↦ (h12 (-s)).1 (.inl hm), show 2 * k / 2 = k by omega]
    exact biInfTransferExpect_tildeQOp_even (fun _ ↦ hq _) true k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    simp_rw [E, ν, fun s ↦ (h12 (-s)).2 (.inl hm), show (2 * k + 1 - 1) / 2 = k by omega]
    exact biInfTransferExpect_tildeQOp_odd (fun _ ↦ hq _) true k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 2 * k := ⟨m / 2, by omega⟩
    simp_rw [E, ν, fun s ↦ (h12 (-s)).2 (.inr hm), show 2 * k / 2 = k by omega]
    exact biInfTransferExpect_tildeQOp_even (fun _ ↦ hq _) true k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    simp_rw [E, ν, fun s ↦ (h12 (-s)).1 (.inr hm), show (2 * k + 1 - 1) / 2 = k by omega]
    exact biInfTransferExpect_tildeQOp_odd (fun _ ↦ hq _) true k
/-- **Lemma 4.14 `(i)` (`\label{RPC+0}`, lines 2195–2202)** for $m \equiv 0 \pmod 4$. -/
theorem lemma4_14_rpcPlus_mod4_0 {m : ℕ} (hm : m % 4 = 0) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    rpcGenFunPlus (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ)
      (FormalSeriesField Z2Z2) (checkerStaircaseEvenExpect (q ∘ swapABEquiv) true (m / 2)) :=
  (lemma4_4_rpcGenFunPlus_operator_prod _).1.trans <| congrArg _
    ((biInfTransferExpect_barQOp_staircase MvPowerSeries.constantCoeff_X m).1 hm)
/-- **Lemma 4.14 `(ii)` (`\label{RPC+1}`, lines 2203–2210)** for $m \equiv 1 \pmod 4$. -/
theorem lemma4_14_rpcPlus_mod4_1 {m : ℕ} (hm : m % 4 = 1) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    rpcGenFunPlus (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ)
      (FormalSeriesField Z2Z2)
      (checkerStaircaseOddExpect (q ∘ swap0CEquiv) true ((m - 1) / 2)) :=
  (lemma4_4_rpcGenFunPlus_operator_prod _).1.trans <| congrArg _
    ((biInfTransferExpect_barQOp_staircase MvPowerSeries.constantCoeff_X m).2.1 hm)
/-- **Lemma 4.14 `(iii)` (lines 2211–2217)** for $m \equiv 2 \pmod 4$. -/
theorem lemma4_14_rpcPlus_mod4_2 {m : ℕ} (hm : m % 4 = 2) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    rpcGenFunPlus (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ)
      (FormalSeriesField Z2Z2) (checkerStaircaseEvenExpect (q ∘ swap0CEquiv) true (m / 2)) :=
  (lemma4_4_rpcGenFunPlus_operator_prod _).1.trans <| congrArg _
    ((biInfTransferExpect_barQOp_staircase MvPowerSeries.constantCoeff_X m).2.2.1 hm)
/-- **Lemma 4.14 `(iv)` (lines 2218–2225)** for $m \equiv 3 \pmod 4$. -/
theorem lemma4_14_rpcPlus_mod4_3 {m : ℕ} (hm : m % 4 = 3) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    rpcGenFunPlus (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ)
      (FormalSeriesField Z2Z2) (checkerStaircaseOddExpect (q ∘ swapABEquiv) true ((m - 1) / 2)) :=
  (lemma4_4_rpcGenFunPlus_operator_prod _).1.trans <| congrArg _
    ((biInfTransferExpect_barQOp_staircase MvPowerSeries.constantCoeff_X m).2.2.2 hm)
private lemma hatQOp_step (q : Z2Z2 → MvPowerSeries σ ℚ) (altPrime p : Bool) {s a : ℤ} (e : ℤ)
    {z : Z2Z2} (hm : s % 4 = (-a) % 4) (hz : diagSliceColor a = z)
    (hp : (altPrime && decide (s % 2 = 0)) = p) :
    transferStep (compCheckerWeightOp (q (diagSliceColor (-s))) (q (diagSliceColor (-s))))
      (altPrime && decide (s % 2 = 0)) e = singleStep q z p e := by
  simp_rw [singleStep_def, z2z2SingleWeight_eq_checker, z2z2CheckerWeight_eq]
  rw [← hz, diagSliceColor_eq, diagSliceColor_eq, show (-s) % 4 = a % 4 by omega, hp]
private lemma hatQOp_tr4 (q : Z2Z2 → MvPowerSeries σ ℚ) (altPrime : Bool)
    {z₁ z₂ z₃ z₄ : Z2Z2} {a₁ a₂ a₃ a₄ c e : ℤ} {p₁ p₂ : Bool}
    (h1 : diagSliceColor a₁ = z₁) (h2 : diagSliceColor a₂ = z₂)
    (h3 : diagSliceColor a₃ = z₃) (h4 : diagSliceColor a₄ = z₄)
    (m1 : c % 4 = (-a₁) % 4) (m2 : (c + 1) % 4 = (-a₂) % 4)
    (m3 : (c + 2) % 4 = (-a₃) % 4) (m4 : (c + 3) % 4 = (-a₄) % 4)
    (b1 : (altPrime && decide (c % 2 = 0)) = p₁)
    (b2 : (altPrime && decide ((c + 1) % 2 = 0)) = p₂) (Ψ) :
    transferRangeProd (fun s ↦ transferStep (compCheckerWeightOp (q (diagSliceColor (-s)))
      (q (diagSliceColor (-s)))) (altPrime && decide (s % 2 = 0)) e) c (c + 3) Ψ =
      (singleStep q z₁ p₁ e ∘ singleStep q z₂ p₂ e ∘ singleStep q z₃ p₁ e ∘
       singleStep q z₄ p₂ e) Ψ := by
  rw [trProd4 _ _ _ rfl]; dsimp only [Function.comp_apply]
  rw [hatQOp_step q altPrime p₁ e m1 h1 b1, hatQOp_step q altPrime p₂ e m2 h2 b2,
    hatQOp_step q altPrime p₁ e m3 h3 (by rwa [show (c + 2) % 2 = c % 2 by omega]),
    hatQOp_step q altPrime p₂ e m4 h4 (by rwa [show (c + 3) % 2 = (c + 1) % 2 by omega])]
private lemma biInfTransferExpect_hatQOp_aux {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (altPrime : Bool) {m : ℕ} (r k : ℕ)
    (hm : m = 2 * r + k) (hk : k = 0 ∨ k = 1) {z₁ z₂ z₃ z₄ : Z2Z2}
    (h1 : diagSliceColor (m : ℤ) = z₁) (h2 : diagSliceColor ((m : ℤ) - 1) = z₂)
    (h3 : diagSliceColor ((m : ℤ) - 2) = z₃) (h4 : diagSliceColor ((m : ℤ) - 3) = z₄) :
    let ν := YoungDiagram.staircase m
    biInfTransferExpect (fun s ↦ transferStep (hatQOp q (-s))
        (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν) =
      if k = 0 then diagStaircaseEvenExpect q z₁ z₂ z₃ z₄ altPrime r
      else diagStaircaseOddExpect q z₁ z₂ z₃ z₄ altPrime r := by
  intro ν; subst hm
  have hfn : (fun s ↦ transferStep (hatQOp q (-s)) (altPrime && decide (s % 2 = 0))
      (ν.transpose.edgeSeq s)) = fun s ↦ transferStep (compCheckerWeightOp (q (diagSliceColor (-s)))
        (q (diagSliceColor (-s)))) (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s) := by
    funext s; rw [hatQOp_def, z2z2SingleWeight_eq_checker, z2z2CheckerWeight_eq]
  have hLw (z : Z2Z2) (p : Bool) : IsLoweringBlock (singleStep q z p 1) :=
    isLoweringBlock_transferStep_weight (hq _) _ (by omega)
  have hRw (z : Z2Z2) (p : Bool) : IsRaisingBlock (singleStep q z p (-1)) :=
    isRaisingBlock_transferStep_weight (hq _) _ (by omega)
  rcases hk with rfl | rfl
  · rw [ite_eq_left rfl, hfn, biInfTransferExpect_staircase_tails (fun _ ↦ hq _) (fun _ ↦ hq _) _
        (2 * r + 0) 4 (by omega) _ _
        ((hLw z₁ altPrime).comp ((hLw z₂ false).comp ((hLw z₃ altPrime).comp (hLw z₄ false))))
        ((hRw z₁ altPrime).comp ((hRw z₂ false).comp ((hRw z₃ altPrime).comp (hRw z₄ false))))
        (fun j Ψ ↦ by
          rw [show (-((2 * r + 0 : ℕ) : ℤ) - ↑(4 : ℕ) * (j : ℤ) - 1) =
            (-((2 * r + 0 : ℕ) : ℤ) - ↑(4 : ℕ) * ↑(j + 1)) + 3 by push_cast; omega]
          exact hatQOp_tr4 q altPrime h1 h2 h3 h4 (by push_cast; omega) (by push_cast; omega)
            (by push_cast; omega) (by push_cast; omega) (alt_true (by push_cast; omega))
            (alt_false (by push_cast; omega)) Ψ)
        (fun j Ψ ↦ by
          rw [show (((2 * r + 0 : ℕ) : ℤ) - 1 + ↑(4 : ℕ) * ↑(j + 1)) =
            (((2 * r + 0 : ℕ) : ℤ) + ↑(4 : ℕ) * (j : ℤ)) + 3 by push_cast; omega]
          exact hatQOp_tr4 q altPrime h1 h2 h3 h4 (by push_cast; omega) (by push_cast; omega)
            (by push_cast; omega) (by push_cast; omega) (alt_true (by push_cast; omega))
            (alt_false (by push_cast; omega)) Ψ)]
    congr 1; rw [staircase_block _ (2 * r + 0) r 0 rfl (Or.inl rfl) _ _ fun j hj Φ ↦ by
      dsimp only [Function.comp_apply]; rw [hatQOp_step q altPrime altPrime (-1) (by omega) h1
        (alt_true (by omega)), hatQOp_step q altPrime false 1 (by omega) h2 (alt_false (by omega)),
        hatQOp_step q altPrime altPrime (-1) (by omega) h3 (alt_true (by omega)),
        hatQOp_step q altPrime false 1 (by omega) h4 (alt_false (by omega))]]
    rw [ite_eq_left rfl]; rfl
  · rw [ite_eq_right one_ne_zero, hfn, biInfTransferExpect_staircase_tails (fun _ ↦ hq _)
        (fun _ ↦ hq _) _ (2 * r + 1) 4 (by omega) _ _
        ((hLw z₁ false).comp ((hLw z₂ altPrime).comp ((hLw z₃ false).comp (hLw z₄ altPrime))))
        ((hRw z₃ false).comp ((hRw z₄ altPrime).comp ((hRw z₁ false).comp (hRw z₂ altPrime))))
        (fun j Ψ ↦ by
          rw [show (-((2 * r + 1 : ℕ) : ℤ) - ↑(4 : ℕ) * (j : ℤ) - 1) =
            (-((2 * r + 1 : ℕ) : ℤ) - ↑(4 : ℕ) * ↑(j + 1)) + 3 by push_cast; omega]
          exact hatQOp_tr4 q altPrime h1 h2 h3 h4 (by push_cast; omega) (by push_cast; omega)
            (by push_cast; omega) (by push_cast; omega) (alt_false (by push_cast; omega))
            (alt_true (by push_cast; omega)) Ψ)
        (fun j Ψ ↦ by
          rw [show (((2 * r + 1 : ℕ) : ℤ) - 1 + ↑(4 : ℕ) * ↑(j + 1)) =
            (((2 * r + 1 : ℕ) : ℤ) + ↑(4 : ℕ) * (j : ℤ)) + 3 by push_cast; omega]
          exact hatQOp_tr4 q altPrime h3 h4 h1 h2 (by push_cast; omega) (by push_cast; omega)
            (by push_cast; omega) (by push_cast; omega) (alt_false (by push_cast; omega))
            (alt_true (by push_cast; omega)) Ψ)]
    congr 1; rw [staircase_block _ (2 * r + 1) r 1 rfl (Or.inr rfl) _ _ fun j hj Φ ↦ by
      dsimp only [Function.comp_apply]
      rw [hatQOp_step q altPrime false (-1) (by omega) h1 (alt_false (by omega)),
        hatQOp_step q altPrime altPrime 1 (by omega) h2 (alt_true (by omega)),
        hatQOp_step q altPrime false (-1) (by omega) h3 (alt_false (by omega)),
        hatQOp_step q altPrime altPrime 1 (by omega) h4 (alt_true (by omega))]]
    rw [ite_eq_right one_ne_zero]; congr 1; rw [hatQOp_step q altPrime false (-1) (by omega) h1
      (alt_false (by omega)), hatQOp_step q altPrime altPrime 1 (by omega) h2 (alt_true (by omega))]
/-- Polymorphic periodic-tail factorizations of $\widehat{Q}_{-s}$ across $m \bmod 4$. -/
theorem biInfTransferExpect_hatQOp_staircase {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (altPrime : Bool) (m : ℕ) :
    let ν := YoungDiagram.staircase m
    let E := biInfTransferExpect (fun s ↦ transferStep (hatQOp q (-s))
      (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν)
    (m % 4 = 0 → E = diagStaircaseEvenExpect q color0 colorA colorC colorB altPrime (m / 2)) ∧
    (m % 4 = 1 →
      E = diagStaircaseOddExpect q colorB color0 colorA colorC altPrime ((m - 1) / 2)) ∧
    (m % 4 = 2 → E = diagStaircaseEvenExpect q colorC colorB color0 colorA altPrime (m / 2)) ∧
    (m % 4 = 3 →
      E = diagStaircaseOddExpect q colorA colorC colorB color0 altPrime ((m - 1) / 2)) := by
  have hc (a b : ℤ) {z : Z2Z2} (h : a % 4 = b % 4) (hz : diagSliceColor b = z) :
      diagSliceColor a = z := by rwa [diagSliceColor_eq, h, ← diagSliceColor_eq]
  have h0 : diagSliceColor 0 = color0 := by rw [diagSliceColor_eq, color0_def]; rfl
  have h1 : diagSliceColor 1 = colorB := by rw [diagSliceColor_eq, colorB_def]; rfl
  have h2 : diagSliceColor 2 = colorC := by rw [diagSliceColor_eq, colorC_def]; rfl
  have h3 : diagSliceColor 3 = colorA := by rw [diagSliceColor_eq, colorA_def]; rfl
  intro ν E; refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have h := biInfTransferExpect_hatQOp_aux hq altPrime (m := m) (m / 2) 0 (by omega) (.inl rfl)
      (hc _ 0 (by omega) h0) (hc _ 3 (by omega) h3) (hc _ 2 (by omega) h2) (hc _ 1 (by omega) h1)
    rwa [ite_eq_left rfl] at h
  · have h := biInfTransferExpect_hatQOp_aux hq altPrime (m := m) ((m - 1) / 2) 1 (by omega)
      (.inr rfl) (hc _ 1 (by omega) h1) (hc _ 0 (by omega) h0) (hc _ 3 (by omega) h3)
      (hc _ 2 (by omega) h2)
    rwa [ite_eq_right one_ne_zero] at h
  · have h := biInfTransferExpect_hatQOp_aux hq altPrime (m := m) (m / 2) 0 (by omega) (.inl rfl)
      (hc _ 2 (by omega) h2) (hc _ 1 (by omega) h1) (hc _ 0 (by omega) h0) (hc _ 3 (by omega) h3)
    rwa [ite_eq_left rfl] at h
  · have h := biInfTransferExpect_hatQOp_aux hq altPrime (m := m) ((m - 1) / 2) 1 (by omega)
      (.inr rfl) (hc _ 3 (by omega) h3) (hc _ 2 (by omega) h2) (hc _ 1 (by omega) h1)
      (hc _ 0 (by omega) h0)
    rwa [ite_eq_right one_ne_zero] at h
/-- **Lemma 4.15 `(i)` (`\label{RPC-0}`, lines 2234–2237)** for $Z_{\mathfrak{RP}_-(\nu)}$. -/
theorem lemma4_15_rpcMinus_mod4_0 {m : ℕ} (hm : m % 4 = 0) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    rpcGenFunMinus (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ)
      (FormalSeriesField Z2Z2) (diagStaircaseEvenExpect q color0 colorA colorC colorB true (m/2)) :=
  (lemma4_4_rpcGenFunMinus_operator_prod _).1.trans <| congrArg _
    ((biInfTransferExpect_hatQOp_staircase MvPowerSeries.constantCoeff_X true m).1 hm)
/-- **Lemma 4.15 `(i)` (`\label{Z4-0}`, lines 2239–2241)** ($m \equiv 0 \pmod 4$). -/
theorem lemma4_15_z4_mod4_0 {m : ℕ} (hm : m % 4 = 0) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    z4InZ2Z2 (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (diagStaircaseEvenExpect q color0 colorA colorC colorB false (m / 2)) :=
  (z4InZ2Z2_eq_algebraMap _).trans <| congrArg _ <| (z4InZ2Z2Series_eq_biInfTransferExpect _).trans
    ((biInfTransferExpect_hatQOp_staircase MvPowerSeries.constantCoeff_X false m).1 hm)
/-- **Lemma 4.15 `(ii)` (`\label{RPC--1}`, lines 2245–2248)** for $Z_{\mathfrak{RP}_-(\nu)}$. -/
theorem lemma4_15_rpcMinus_mod4_1 {m : ℕ} (hm : m % 4 = 1) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    rpcGenFunMinus (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ)
      (FormalSeriesField Z2Z2)
      (diagStaircaseOddExpect q colorB color0 colorA colorC true ((m - 1) / 2)) :=
  (lemma4_4_rpcGenFunMinus_operator_prod _).1.trans <| congrArg _
    ((biInfTransferExpect_hatQOp_staircase MvPowerSeries.constantCoeff_X true m).2.1 hm)
/-- **Lemma 4.15 `(ii)` (`\label{Z4-1}`, lines 2250–2252)** ($m \equiv 1 \pmod 4$). -/
theorem lemma4_15_z4_mod4_1 {m : ℕ} (hm : m % 4 = 1) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    z4InZ2Z2 (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (diagStaircaseOddExpect q colorB color0 colorA colorC false ((m - 1) / 2)) :=
  (z4InZ2Z2_eq_algebraMap _).trans <| congrArg _ <| (z4InZ2Z2Series_eq_biInfTransferExpect _).trans
    ((biInfTransferExpect_hatQOp_staircase MvPowerSeries.constantCoeff_X false m).2.1 hm)
/-- **Lemma 4.15 `(iii)` (lines 2256–2259)** for $Z_{\mathfrak{RP}_-(\nu)}$. -/
theorem lemma4_15_rpcMinus_mod4_2 {m : ℕ} (hm : m % 4 = 2) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    rpcGenFunMinus (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ)
      (FormalSeriesField Z2Z2) (diagStaircaseEvenExpect q colorC colorB color0 colorA true (m/2)) :=
  (lemma4_4_rpcGenFunMinus_operator_prod _).1.trans <| congrArg _
    ((biInfTransferExpect_hatQOp_staircase MvPowerSeries.constantCoeff_X true m).2.2.1 hm)
/-- **Lemma 4.15 `(iii)` (lines 2260–2262)** ($m \equiv 2 \pmod 4$). -/
theorem lemma4_15_z4_mod4_2 {m : ℕ} (hm : m % 4 = 2) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    z4InZ2Z2 (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (diagStaircaseEvenExpect q colorC colorB color0 colorA false (m / 2)) :=
  (z4InZ2Z2_eq_algebraMap _).trans <| congrArg _ <| (z4InZ2Z2Series_eq_biInfTransferExpect _).trans
    ((biInfTransferExpect_hatQOp_staircase MvPowerSeries.constantCoeff_X false m).2.2.1 hm)
/-- **Lemma 4.15 `(iv)` (lines 2266–2269)** for $Z_{\mathfrak{RP}_-(\nu)}$. -/
theorem lemma4_15_rpcMinus_mod4_3 {m : ℕ} (hm : m % 4 = 3) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    rpcGenFunMinus (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ)
      (FormalSeriesField Z2Z2)
      (diagStaircaseOddExpect q colorA colorC colorB color0 true ((m - 1) / 2)) :=
  (lemma4_4_rpcGenFunMinus_operator_prod _).1.trans <| congrArg _
    ((biInfTransferExpect_hatQOp_staircase MvPowerSeries.constantCoeff_X true m).2.2.2 hm)
/-- **Lemma 4.15 `(iv)` (lines 2270–2273)** ($m \equiv 3 \pmod 4$). -/
theorem lemma4_15_z4_mod4_3 {m : ℕ} (hm : m % 4 = 3) :
    let q := (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    z4InZ2Z2 (YoungDiagram.staircase m) = algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
      (diagStaircaseOddExpect q colorA colorC colorB color0 false ((m - 1) / 2)) :=
  (z4InZ2Z2_eq_algebraMap _).trans <| congrArg _ <| (z4InZ2Z2Series_eq_biInfTransferExpect _).trans
    ((biInfTransferExpect_hatQOp_staircase MvPowerSeries.constantCoeff_X false m).2.2.2 hm)
/-- **Remark 4.16 (`\label{identity1}`, lines 2288–2294)**: MacMahon shift identity. -/
theorem remark4_16_macMahon_identity1 {x q : FormalSeriesField σ} (hx : IsFormalQPair x q)
    (hq0 : q ≠ 0) (hne : ∀ n : ℕ, x * q ^ n ≠ 1) :
    macMahon x q = macMahon (x * q⁻¹) q * qPochhammerInf x q :=
  MvPowerSeries.macMahon_eq_shift_inv_mul_qPochhammerInf hx hq0 hne
/-- Unconditional specialization of **Remark 4.16** on formal indeterminates `qVar i, qVar j`. -/
theorem remark4_16_macMahon_identity1_qVar (i j : σ) : macMahon (qVar i) (qVar j) =
    macMahon (qVar i * (qVar j)⁻¹) (qVar j) * qPochhammerInf (qVar i) (qVar j) := by
  refine remark4_16_macMahon_identity1 (x := qVar i) (q := qVar j) ((by
    rw [qVar_def, qVar_def]
    exact MvPowerSeries.isFormalQPair_algebraMap (MvPowerSeries.X i)
      (MvPowerSeries.constantCoeff_X j))) (qVar_ne_zero j) fun n h ↦ ?_
  rw [qVar_def, qVar_def, ← map_pow, ← map_mul, ← map_one (algebraMap (MvPowerSeries σ ℚ) _)] at h
  have hc := congrArg constantCoeff (MvPowerSeries.algebraMap_injective_formalSeriesField σ h)
  rw [map_mul, MvPowerSeries.constantCoeff_X, zero_mul, map_one] at hc; exact zero_ne_one hc
end StaircaseFactorizations
end Papers.arxiv_2512_24196
