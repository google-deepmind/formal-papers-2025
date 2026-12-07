module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lambert, David Simmons, Jiajie Zheng,
   "McMullen's game for equicontinuously-twisted badly approximable points in continued
   fractions and beta expansions", arXiv:2512.04236 (v1), https://arxiv.org/abs/2512.04236.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04236.GameCommon

/-! # Section 2.2: McMullen Winning Strategy for System I (`x ↦ γ x mod 1`, `γ ≥ 2`)

Complete formalization of Section 2.2 (`secproof2`, `main-4.tex:345-507`, `arXiv:2512.04236v1`)
for System I with an integer base `γ ≥ 2` (`2 ≤ γ`), proving:

- Exact integer-base vertex and affine-branch lemmas for `systemIMap (γ : ℝ)`: for all `n : ℕ` and
  `x ∈ (0, 1)`, `((systemIMap (γ : ℝ))^[n] x : ℝ) = Int.fract ((γ : ℝ) ^ n * (x : ℝ))`; an
  interior point `x ∈ (0, 1)` satisfies `IsOrderVertex (systemIMap γ) n x` iff `(γ : ℝ) ^ n * x`
  is an integer; and on any `IsInteriorBall P` free of order-`m` vertices, `(systemIMap γ)^[m]` is
  strictly affine `x ↦ γ ^ m * x - k` of slope `γ ^ m` and diameter `γ ^ m * (2 * P.radius)`.
- Constant selection (`exists_sysIConstants`) repairing the sign/threshold discrepancy in
  `main-4.tex:380, 410-413, 465-466` (documented in `README.md` under
  `## Formalization Notes`): using the scale-free Type II /
  Type III threshold `(β / 2) / γ`, doubly exponential growth of `γ ^ (2 ^ k)` over `(1 / β) ^ k`
  yields `(ρ, λ)` (`λ = 2 ^ k`) satisfying both the Case III projection bound
  `β ^ (k + 3) / 2 ≥ ρ` (`Iradiusproj`) and the expansion bound `β * γ ^ (λ - 1) * ρ > 1` (`ih.3`).
- Explicit Moore-machine strategy `sysIStrategy`, level-classification predicates (`IsSysITypeI`,
  `IsSysITypeII`, `IsSysITypeIII`), Statement 1 (`sysI_trichotomy`), and legality
  (`isLegalAbsAliceStrategy_sysIStrategy`). The infinite-play block induction, Lemma 2
  (`sysI_lemmanoconsec2`), Lemma 1 (`sysI_indlemma`), and Proposition 5 (`sysI_resultprop`) are
  established in `SystemIProof.lean`.
-/

public section

namespace Papers.arxiv_2512_04236

open Filter Function Metric Set Topology
open MetricSchmidtGame McMullenGame

/-! ### Exact affine branches and order-$n$ vertices of `systemIMap (γ : ℝ)` (`2 ≤ γ`) -/

/-- For an integer base `γ : ℕ`, iterates of `Dynamics.betaMap (γ : ℝ)` satisfy
`(Dynamics.betaMap (γ : ℝ))^[n] y = Int.fract ((γ : ℝ) ^ n * y)` for every `n ≥ 1` and `y : ℝ`. -/
theorem iterate_betaMap_natCast_eq_fract (γ : ℕ) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    (Dynamics.betaMap (γ : ℝ))^[n] y = Int.fract ((γ : ℝ) ^ n * y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k generalizing y with
  | zero => simp [Dynamics.betaMap_apply]
  | succ j ih =>
    rw [show j + 1 + 1 = (j + 1) + 1 from rfl, Function.iterate_succ_apply', ih y,
      Dynamics.betaMap_apply]
    have hsplit : (γ : ℝ) * Int.fract ((γ : ℝ) ^ (j + 1) * y) =
        (γ : ℝ) ^ (j + 2) * y - ((γ : ℤ) * ⌊(γ : ℝ) ^ (j + 1) * y⌋ : ℤ) := by
      rw [Int.fract]; push_cast; ring
    rw [hsplit, Int.fract_sub_intCast]

/-- For every `x : UnitInterval` with `(x : ℝ) < 1` and every `n : ℕ` (including `n = 0`),
`((systemIMap (γ : ℝ))^[n] x : ℝ) = Int.fract ((γ : ℝ) ^ n * (x : ℝ))`. -/
theorem coe_iterate_systemIMap_natCast_of_lt_one (γ : ℕ) (n : ℕ) {x : UnitInterval}
    (hx1 : (x : ℝ) < 1) :
    ((systemIMap (γ : ℝ))^[n] x : ℝ) = Int.fract ((γ : ℝ) ^ n * (x : ℝ)) := by
  cases n with
  | zero =>
    simp [Int.fract_eq_self.mpr ⟨x.2.1, hx1⟩]
  | succ k =>
    rw [coe_iterate_systemIMap, iterate_betaMap_natCast_eq_fract γ (Nat.succ_pos k)]

/-- On `(0, 1)`, `x` is an order-`n` vertex of `systemIMap (γ : ℝ)` iff `(γ : ℝ) ^ n * (x : ℝ)` is
an integer. -/
theorem isOrderVertex_systemIMap_iff_exists_int {γ : ℕ} (n : ℕ) {x : UnitInterval}
    (hx1 : (x : ℝ) < 1) :
    IsOrderVertex (systemIMap (γ : ℝ)) n x ↔ ∃ k : ℤ, (γ : ℝ) ^ n * (x : ℝ) = k := by
  rw [isOrderVertex_iff, Subtype.ext_iff, coe_unitZero,
    coe_iterate_systemIMap_natCast_of_lt_one γ n hx1, Int.fract_eq_iff]
  refine ⟨fun ⟨_, _, k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨le_rfl, zero_lt_one, k, ?_⟩⟩
  linarith

/-- Every order-`n` vertex is also an order-`m` vertex for all `m ≥ n`. -/
theorem IsOrderVertex.mono_systemIMap {γ : ℕ} {n m : ℕ} (hnm : n ≤ m) {x : UnitInterval}
    (hx : IsOrderVertex (systemIMap (γ : ℝ)) n x) :
    IsOrderVertex (systemIMap (γ : ℝ)) m x := by
  rw [isOrderVertex_iff] at hx ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  rw [Nat.add_comm n d, Function.iterate_add_apply, hx]
  induction d with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, systemIMap_zero]

/-- Two distinct interior points `x ≠ y` that are order-`n` and order-`m` vertices (`n ≤ m`) of
`systemIMap (γ : ℝ)` (`1 ≤ γ`) are separated by at least `1 / (γ : ℝ) ^ m`. -/
theorem dist_ge_inv_pow_of_isOrderVertex_systemIMap {γ : ℕ} (hγ : 1 ≤ γ) {n m : ℕ} (hnm : n ≤ m)
    {x y : UnitInterval} (hx1 : (x : ℝ) < 1) (hy1 : (y : ℝ) < 1)
    (hx : IsOrderVertex (systemIMap (γ : ℝ)) n x) (hy : IsOrderVertex (systemIMap (γ : ℝ)) m y)
    (hne : x ≠ y) :
    1 / (γ : ℝ) ^ m ≤ dist x y := by
  have hxm : IsOrderVertex (systemIMap (γ : ℝ)) m x := hx.mono_systemIMap hnm
  obtain ⟨kx, hkx⟩ := (isOrderVertex_systemIMap_iff_exists_int m hx1).mp hxm
  obtain ⟨ky, hky⟩ := (isOrderVertex_systemIMap_iff_exists_int m hy1).mp hy
  have hγpos : (0 : ℝ) < (γ : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hγ) m
  have hk_ne : kx ≠ ky := fun heq ↦ hne <| Subtype.ext <| by
    have : (γ : ℝ) ^ m * (x : ℝ) = (γ : ℝ) ^ m * (y : ℝ) := by rw [hkx, hky, heq]
    exact mul_left_cancel₀ hγpos.ne' this
  have hk_abs : (1 : ℝ) ≤ |(kx : ℝ) - (ky : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk_ne)
  rw [dist_unitInterval_eq, div_le_iff₀' hγpos]
  calc (1 : ℝ) ≤ |(kx : ℝ) - (ky : ℝ)| := hk_abs
    _ = |(γ : ℝ) ^ m * ((x : ℝ) - (y : ℝ))| := by congr 1; linarith
    _ = (γ : ℝ) ^ m * |(x : ℝ) - (y : ℝ)| := by rw [abs_mul, abs_of_pos hγpos]

/-- **Exact affine branch on vertex-free interior balls**: if `P` is an `IsInteriorBall` containing
no order-`m` vertex of `systemIMap (γ : ℝ)` (`1 ≤ γ`), then with `k := ⌊(γ : ℝ) ^ m * ballLeft P⌋`,
every `x ∈ P.toSet` satisfies `((systemIMap (γ : ℝ))^[m] x : ℝ) = (γ : ℝ) ^ m * (x : ℝ) - k`, and
`0 < (γ : ℝ) ^ m * ballLeft P - k < (γ : ℝ) ^ m * ballRight P - k < 1`. -/
theorem systemIMap_affine_on_vertexFree_ball {γ : ℕ} (hγ : 1 ≤ γ) {m : ℕ}
    {P : ClosedBall UnitInterval} (hP : IsInteriorBall P)
    (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m z) :
    let k : ℤ := ⌊(γ : ℝ) ^ m * ballLeft P⌋
    0 < (γ : ℝ) ^ m * ballLeft P - (k : ℝ) ∧
      (γ : ℝ) ^ m * ballRight P - (k : ℝ) < 1 ∧
      ∀ x ∈ P.toSet, ((systemIMap (γ : ℝ))^[m] x : ℝ) = (γ : ℝ) ^ m * (x : ℝ) - (k : ℝ) := by
  intro k
  obtain ⟨_, hPL, hPR⟩ := isInteriorBall_iff.mp hP
  have hγpos : (0 : ℝ) < (γ : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hγ) m
  have hL_ge : (k : ℝ) ≤ (γ : ℝ) ^ m * ballLeft P := Int.floor_le _
  have hL_gt : (k : ℝ) < (γ : ℝ) ^ m * ballLeft P := by
    refine lt_of_le_of_ne hL_ge fun heq ↦ ?_
    have hv : IsOrderVertex (systemIMap (γ : ℝ)) m hP.leftUnit :=
      (isOrderVertex_systemIMap_iff_exists_int m (hP.coe_mem_Ioo hP.leftUnit_mem).2).mpr
        ⟨k, by simpa using heq.symm⟩
    exact hfree hP.leftUnit hP.leftUnit_mem hv
  have hR_lt : (γ : ℝ) ^ m * ballRight P < (k : ℝ) + 1 := by
    by_contra hge
    push Not at hge
    let zval : ℝ := ((k + 1 : ℤ) : ℝ) / (γ : ℝ) ^ m
    have hzL : ballLeft P < zval := by
      dsimp [zval]; rw [lt_div_iff₀ hγpos, mul_comm]; push_cast
      exact Int.lt_floor_add_one _
    have hzR : zval ≤ ballRight P := by
      dsimp [zval]; rw [div_le_iff₀ hγpos, mul_comm]; push_cast; exact hge
    let z : UnitInterval := ⟨zval, (hPL.trans hzL).le, (hzR.trans_lt hPR).le⟩
    have hz_mem : z ∈ P.toSet := mem_ball_toSet_iff.mpr ⟨hzL.le, hzR⟩
    have hv : IsOrderVertex (systemIMap (γ : ℝ)) m z :=
      (isOrderVertex_systemIMap_iff_exists_int m (hzR.trans_lt hPR)).mpr
        ⟨k + 1, by dsimp [z, zval]; field_simp [hγpos.ne']⟩
    exact hfree z hz_mem hv
  refine ⟨by linarith, by linarith, fun x hx ↦ ?_⟩
  obtain ⟨hxL, hxR⟩ := mem_ball_toSet_iff.mp hx
  have hx_lt1 := (hP.coe_mem_Ioo hx).2
  rw [coe_iterate_systemIMap_natCast_of_lt_one γ m hx_lt1]
  have hlo : (k : ℝ) ≤ (γ : ℝ) ^ m * (x : ℝ) :=
    hL_gt.le.trans (mul_le_mul_of_nonneg_left hxL hγpos.le)
  have hhi : (γ : ℝ) ^ m * (x : ℝ) < (k : ℝ) + 1 :=
    (mul_le_mul_of_nonneg_left hxR hγpos.le).trans_lt hR_lt
  have hfl : ⌊(γ : ℝ) ^ m * (x : ℝ)⌋ = k := Int.floor_eq_iff.mpr ⟨hlo, hhi⟩
  rw [Int.fract, hfl]

/-- Exact diameter of `(systemIMap γ)^[m] '' P.toSet` on an order-`m` vertex-free interior ball:
`Metric.diam ((systemIMap γ)^[m] '' P.toSet) = (γ : ℝ) ^ m * (2 * P.radius)`. -/
theorem diam_image_iterate_systemIMap {γ : ℕ} (hγ : 1 ≤ γ) {m : ℕ} {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P)
    (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m z) :
    Metric.diam ((systemIMap (γ : ℝ))^[m] '' P.toSet) = (γ : ℝ) ^ m * (2 * P.radius) := by
  obtain ⟨_, hPL, hPR⟩ := isInteriorBall_iff.mp hP
  obtain ⟨_, _, haff⟩ := systemIMap_affine_on_vertexFree_ball hγ hP hfree
  set k : ℤ := ⌊(γ : ℝ) ^ m * ballLeft P⌋
  have hγpos : (0 : ℝ) < (γ : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hγ) m
  have hiso : Isometry (Subtype.val : UnitInterval → ℝ) := Isometry.of_dist_eq fun _ _ ↦ rfl
  rw [← hiso.diam_image]
  have himg : (Subtype.val '' ((systemIMap (γ : ℝ))^[m] '' P.toSet) : Set ℝ) =
      Set.Icc ((γ : ℝ) ^ m * ballLeft P - (k : ℝ)) ((γ : ℝ) ^ m * ballRight P - (k : ℝ)) := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨hxL, hxR⟩ := mem_ball_toSet_iff.mp hx
      rw [haff x hx]
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hyL, hyR⟩
      let xval : ℝ := (y + (k : ℝ)) / (γ : ℝ) ^ m
      have hxL : ballLeft P ≤ xval := by dsimp [xval]; rw [le_div_iff₀ hγpos]; linarith
      have hxR : xval ≤ ballRight P := by dsimp [xval]; rw [div_le_iff₀ hγpos]; linarith
      let x : UnitInterval := ⟨xval, hPL.le.trans hxL, hxR.trans hPR.le⟩
      have hx_mem : x ∈ P.toSet := mem_ball_toSet_iff.mpr ⟨hxL, hxR⟩
      refine ⟨(systemIMap (γ : ℝ))^[m] x, ⟨x, hx_mem, rfl⟩, ?_⟩
      rw [haff x hx_mem]
      dsimp [x, xval]; field_simp [hγpos.ne']; ring
  have hle_end : (γ : ℝ) ^ m * ballLeft P - (k : ℝ) ≤ (γ : ℝ) ^ m * ballRight P - (k : ℝ) := by
    nlinarith [hP.ballLeft_lt_ballRight]
  rw [himg, Real.diam_Icc hle_end]
  have hdiff := ballRight_sub_ballLeft P
  calc (γ : ℝ) ^ m * ballRight P - (k : ℝ) - ((γ : ℝ) ^ m * ballLeft P - (k : ℝ))
      = (γ : ℝ) ^ m * (ballRight P - ballLeft P) := by ring
    _ = (γ : ℝ) ^ m * (2 * P.radius) := by rw [hdiff]

/-- If `(γ : ℝ) ^ m * (2 * P.radius) < 1`, then `P` contains **at most one** order-`m` vertex of
`systemIMap (γ : ℝ)`. -/
theorem subsingleton_orderVertices_of_diam_lt {γ : ℕ} (hγ : 1 ≤ γ) {m : ℕ}
    {P : ClosedBall UnitInterval} (hP : IsInteriorBall P)
    (hlt : (γ : ℝ) ^ m * (2 * P.radius) < 1)
    {z₁ z₂ : UnitInterval} (hz₁ : z₁ ∈ P.toSet) (hz₂ : z₂ ∈ P.toSet)
    (hv₁ : IsOrderVertex (systemIMap (γ : ℝ)) m z₁)
    (hv₂ : IsOrderVertex (systemIMap (γ : ℝ)) m z₂) : z₁ = z₂ := by
  by_contra hne
  have hdist := dist_ge_inv_pow_of_isOrderVertex_systemIMap hγ le_rfl
    (hP.coe_mem_Ioo hz₁).2 (hP.coe_mem_Ioo hz₂).2 hv₁ hv₂ hne
  have hle : dist z₁ z₂ ≤ 2 * P.radius := by
    rw [← hP.diam_toSet]
    exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr
      (IsCompact.isBounded P.isClosed_toSet.isCompact).ediam_ne_top) hz₁ hz₂
  have hγpos : (0 : ℝ) < (γ : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hγ) m
  have h1 : 1 ≤ (γ : ℝ) ^ m * (2 * P.radius) :=
    (div_le_iff₀' hγpos).mp (hdist.trans hle)
  linarith

/-- Clamp point `z ∈ P.toSet` for `(systemIMap γ)^[m]` on an order-`m` vertex-free interior ball:
for any target `y : UnitInterval`, there exists `z ∈ P.toSet` such that for **every**
`x ∈ P.toSet`, `(γ : ℝ) ^ m * dist x z ≤ dist ((systemIMap γ)^[m] x) y`. -/
noncomputable def sysIClampPoint (γ : ℕ) (m : ℕ) (P : ClosedBall UnitInterval)
    (y : UnitInterval) : UnitInterval :=
  let k : ℤ := ⌊(γ : ℝ) ^ m * ballLeft P⌋
  let u : ℝ := (γ : ℝ) ^ m * ballLeft P - (k : ℝ)
  let v : ℝ := (γ : ℝ) ^ m * ballRight P - (k : ℝ)
  clampToUnit ((max u (min v (y : ℝ)) + (k : ℝ)) / (γ : ℝ) ^ m)

theorem sysIClampPoint_mem_and_bound {γ : ℕ} (hγ : 1 ≤ γ) {m : ℕ} {P : ClosedBall UnitInterval}
    (hP : IsInteriorBall P)
    (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m z) (y : UnitInterval) :
    sysIClampPoint γ m P y ∈ P.toSet ∧
      ∀ x ∈ P.toSet,
        (γ : ℝ) ^ m * dist x (sysIClampPoint γ m P y) ≤
          dist ((systemIMap (γ : ℝ))^[m] x) y := by
  obtain ⟨_, hPL, hPR⟩ := isInteriorBall_iff.mp hP
  obtain ⟨_, _, haff⟩ := systemIMap_affine_on_vertexFree_ball hγ hP hfree
  set k : ℤ := ⌊(γ : ℝ) ^ m * ballLeft P⌋
  set u : ℝ := (γ : ℝ) ^ m * ballLeft P - (k : ℝ)
  set v : ℝ := (γ : ℝ) ^ m * ballRight P - (k : ℝ)
  have hγpos : (0 : ℝ) < (γ : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hγ) m
  have huv : u ≤ v := by dsimp [u, v]; nlinarith [hP.ballLeft_lt_ballRight]
  set w : ℝ := max u (min v (y : ℝ))
  have hw_lo : u ≤ w := le_max_left _ _
  have hw_hi : w ≤ v := max_le huv (min_le_left _ _)
  let zval : ℝ := (w + (k : ℝ)) / (γ : ℝ) ^ m
  have hzL : ballLeft P ≤ zval := by dsimp [zval, u] at hw_lo ⊢; rw [le_div_iff₀ hγpos]; linarith
  have hzR : zval ≤ ballRight P := by dsimp [zval, v] at hw_hi ⊢; rw [div_le_iff₀ hγpos]; linarith
  have hz_coe : (sysIClampPoint γ m P y : ℝ) = zval :=
    coe_clampToUnit_of_mem (hPL.le.trans hzL) (hzR.trans hPR.le)
  have hz_mem : sysIClampPoint γ m P y ∈ P.toSet :=
    mem_ball_toSet_iff.mpr ⟨hz_coe ▸ hzL, hz_coe ▸ hzR⟩
  refine ⟨hz_mem, fun x hx ↦ ?_⟩
  obtain ⟨hxL, hxR⟩ := mem_ball_toSet_iff.mp hx
  have htx_lo : u ≤ (γ : ℝ) ^ m * (x : ℝ) - (k : ℝ) := by dsimp [u]; nlinarith
  have htx_hi : (γ : ℝ) ^ m * (x : ℝ) - (k : ℝ) ≤ v := by dsimp [v]; nlinarith
  have hcl := (abs_sub_clamp_le htx_lo htx_hi (y := (y : ℝ))).2.2
  rw [dist_unitInterval_eq, dist_unitInterval_eq, haff x hx, hz_coe]
  have hid : (γ : ℝ) ^ m * |(x : ℝ) - zval| = |((γ : ℝ) ^ m * (x : ℝ) - (k : ℝ)) - w| := by
    have hlin : ((γ : ℝ) ^ m * (x : ℝ) - (k : ℝ)) - w = (γ : ℝ) ^ m * ((x : ℝ) - zval) := by
      dsimp [zval]; field_simp [hγpos.ne']; ring
    rw [hlin, abs_mul, abs_of_pos hγpos]
  rw [hid]
  exact hcl

/-! ### System I constant selection (`(ρ, λ)` via `2 ^ k`) -/

/-- Constant pair `(ρ, k)` for System I with `λ = 2 ^ k` and `K = k + 1` (`λ < 2 ^ K`). -/
structure SysIConstants (γ : ℕ) (β d₀ : ℝ) where
  /-- Positive lower diameter scale `ρ > 0`. -/
  rho : ℝ
  /-- Exponent `k : ℕ` setting `lam = 2 ^ k` (`K = k + 1` halving rounds). -/
  expK : ℕ
  rho_pos : 0 < rho
  rho_le_d0 : rho ≤ d₀
  proj_bound : rho ≤ β ^ (expK + 3) / 2
  expand_bound : 1 < β * (γ : ℝ) ^ (2 ^ expK - 1) * rho

/-- Existence of valid System I constants `(ρ, k)` for every integer `γ ≥ 2`, `β > 0`, and
`d₀ > 0`, proved via the doubly exponential domination of `γ ^ (2 ^ k)` over `(1 / β) ^ k`. -/
theorem exists_sysIConstants {γ : ℕ} (hγ : 2 ≤ γ) {β d₀ : ℝ} (hβ : 0 < β) (hd₀ : 0 < d₀) :
    Nonempty (SysIConstants γ β d₀) := by
  have hγ_real : (2 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 / β ≤ (2 : ℝ) ^ M := by
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / β)
    refine ⟨N, hN.trans ?_⟩
    have : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast this
  obtain ⟨D, hD⟩ : ∃ D : ℕ, max (4 / β ^ 4) (2 / (β * d₀)) < (2 : ℝ) ^ D := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max (4 / β ^ 4) (2 / (β * d₀)))
    refine ⟨N, hN.trans_le ?_⟩
    have : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast this
  have hquad2 : ∀ m : ℕ, m * (m + 1) + 2 ≤ 2 ^ (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ j ih =>
      have hj2 : 2 * (j + 1) ≤ 2 ^ (j + 1) := by
        have h1 : j + 1 ≤ 2 ^ j := Nat.succ_le_of_lt Nat.lt_two_pow_self
        rw [pow_succ]; omega
      calc (j + 1) * (j + 1 + 1) + 2 = (j * (j + 1) + 2) + 2 * (j + 1) := by ring
        _ ≤ 2 ^ (j + 1) + 2 ^ (j + 1) := Nat.add_le_add ih hj2
        _ = 2 ^ (j + 1 + 1) := by rw [pow_succ]; ring
  let m₀ : ℕ := 2 * M + D + 4
  let k : ℕ := m₀ + 1
  have hk : M * k + D ≤ 2 ^ k - 1 := by
    have hq := hquad2 m₀
    have hmul : 2 * (M * (m₀ + 1) + D + 1) ≤ m₀ * (m₀ + 1) + 2 := by
      dsimp [m₀]; nlinarith
    have h2 : M * k + D + 1 ≤ 2 ^ k := by
      dsimp [k]
      have : 2 * (M * (m₀ + 1) + D + 1) ≤ 2 ^ (m₀ + 1) := hmul.trans hq
      omega
    omega
  let ρ : ℝ := min d₀ (β ^ (k + 3) / 2)
  have hρ_pos : 0 < ρ := lt_min hd₀ (by positivity)
  refine ⟨⟨ρ, k, hρ_pos, min_le_left _ _, min_le_right _ _, ?_⟩⟩
  have hpow2 : (2 : ℝ) ^ (M * k + D) ≤ (γ : ℝ) ^ (2 ^ k - 1) := by
    calc (2 : ℝ) ^ (M * k + D) ≤ (2 : ℝ) ^ (2 ^ k - 1) :=
          pow_le_pow_right₀ (by norm_num) hk
      _ ≤ (γ : ℝ) ^ (2 ^ k - 1) := pow_le_pow_left₀ (by norm_num) hγ_real _
  rcases le_total d₀ (β ^ (k + 3) / 2) with hle | hle
  · have hρ_eq : ρ = d₀ := min_eq_left hle
    rw [hρ_eq]
    have hD1 : 2 / (β * d₀) < (2 : ℝ) ^ D := (le_max_right _ _).trans_lt hD
    have h1 : 1 ≤ (2 : ℝ) ^ (M * k) := one_le_pow₀ (by norm_num)
    have h2 : 2 / (β * d₀) < (γ : ℝ) ^ (2 ^ k - 1) := by
      calc 2 / (β * d₀) < (2 : ℝ) ^ D := hD1
        _ ≤ (2 : ℝ) ^ (M * k) * (2 : ℝ) ^ D := le_mul_of_one_le_left (by positivity) h1
        _ = (2 : ℝ) ^ (M * k + D) := (pow_add 2 (M * k) D).symm
        _ ≤ (γ : ℝ) ^ (2 ^ k - 1) := hpow2
    have hbd_pos : 0 < β * d₀ := mul_pos hβ hd₀
    have hmul := (div_lt_iff₀ hbd_pos).mp h2
    linarith
  · have hρ_eq : ρ = β ^ (k + 3) / 2 := min_eq_right hle
    rw [hρ_eq]
    have hD2 : 4 / β ^ 4 < (2 : ℝ) ^ D := (le_max_left _ _).trans_lt hD
    have hMk : (1 / β) ^ k ≤ (2 : ℝ) ^ (M * k) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hM k
    have hβk_pos : 0 < β ^ k := pow_pos hβ k
    have h1 : 1 ≤ β ^ k * (2 : ℝ) ^ (M * k) := by
      have : (1 / β) ^ k = (β ^ k)⁻¹ := by rw [one_div, inv_pow]
      rw [this] at hMk
      exact (inv_le_iff_one_le_mul₀' hβk_pos).mp hMk
    have hβ4_pos : 0 < β ^ 4 := pow_pos hβ 4
    have h2 : 4 < β ^ 4 * (2 : ℝ) ^ D := by
      have := (div_lt_iff₀ hβ4_pos).mp hD2
      linarith
    have hprod : 4 < (β ^ k * β ^ 4) * (2 : ℝ) ^ (M * k + D) := by
      calc (4 : ℝ) = 1 * 4 := (one_mul 4).symm
        _ < (β ^ k * (2 : ℝ) ^ (M * k)) * (β ^ 4 * (2 : ℝ) ^ D) :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 h2 (by norm_num)
              (mul_pos hβk_pos (by positivity))
        _ = (β ^ k * β ^ 4) * ((2 : ℝ) ^ (M * k) * (2 : ℝ) ^ D) := by ring
        _ = (β ^ k * β ^ 4) * (2 : ℝ) ^ (M * k + D) := by rw [pow_add 2 (M * k) D]
    have hprod' : 4 < (β ^ k * β ^ 4) * (γ : ℝ) ^ (2 ^ k - 1) :=
      hprod.trans_le (mul_le_mul_of_nonneg_left hpow2 (mul_pos hβk_pos hβ4_pos).le)
    have hrew : β * (γ : ℝ) ^ (2 ^ k - 1) * (β ^ (k + 3) / 2) =
        ((β ^ k * β ^ 4) * (γ : ℝ) ^ (2 ^ k - 1)) / 2 := by ring
    rw [hrew]
    linarith

/-! ### Level classification (`Statement s1`, `main-4.tex:347-353`) -/

/-- Level `m` (`0`-indexed, corresponding to `1`-indexed level `n = m + 1`) is
of **Type I** in System I if `P` contains no order-`(m + 1)` vertex of `systemIMap γ`. -/
def IsSysITypeI (γ : ℕ) (m : ℕ) (P : ClosedBall UnitInterval) : Prop :=
  ∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) (m + 1) z

@[simp] theorem isSysITypeI_iff {γ : ℕ} {m : ℕ} {P : ClosedBall UnitInterval} :
    IsSysITypeI γ m P ↔ ∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) (m + 1) z := .rfl

/-- Level `m` (`n = m + 1`) is of **Type II** in System I if `P` contains no order-`m` vertex,
contains a unique order-`(m + 1)` vertex, and `Metric.diam (T^[m] '' P.toSet) < (β / 2) / γ`. -/
def IsSysITypeII (γ : ℕ) (β : ℝ) (m : ℕ) (P : ClosedBall UnitInterval) : Prop :=
  (∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m z) ∧
    (∃! z : UnitInterval, z ∈ P.toSet ∧ IsOrderVertex (systemIMap (γ : ℝ)) (m + 1) z) ∧
    Metric.diam ((systemIMap (γ : ℝ))^[m] '' P.toSet) < (β / 2) / (γ : ℝ)

@[simp] theorem isSysITypeII_iff {γ : ℕ} {β : ℝ} {m : ℕ} {P : ClosedBall UnitInterval} :
    IsSysITypeII γ β m P ↔
      (∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m z) ∧
        (∃! z : UnitInterval, z ∈ P.toSet ∧ IsOrderVertex (systemIMap (γ : ℝ)) (m + 1) z) ∧
        Metric.diam ((systemIMap (γ : ℝ))^[m] '' P.toSet) < (β / 2) / (γ : ℝ) := .rfl

/-- Level `m` (`n = m + 1`) is of **Type III** in System I if `P` contains no order-`m` vertex,
contains at least one order-`(m + 1)` vertex, and `(β / 2) / γ ≤ Metric.diam (T^[m] '' P.toSet)`. -/
def IsSysITypeIII (γ : ℕ) (β : ℝ) (m : ℕ) (P : ClosedBall UnitInterval) : Prop :=
  (∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m z) ∧
    (∃ z ∈ P.toSet, IsOrderVertex (systemIMap (γ : ℝ)) (m + 1) z) ∧
    (β / 2) / (γ : ℝ) ≤ Metric.diam ((systemIMap (γ : ℝ))^[m] '' P.toSet)

@[simp] theorem isSysITypeIII_iff {γ : ℕ} {β : ℝ} {m : ℕ} {P : ClosedBall UnitInterval} :
    IsSysITypeIII γ β m P ↔
      (∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m z) ∧
        (∃ z ∈ P.toSet, IsOrderVertex (systemIMap (γ : ℝ)) (m + 1) z) ∧
        (β / 2) / (γ : ℝ) ≤ Metric.diam ((systemIMap (γ : ℝ))^[m] '' P.toSet) := .rfl

/-- For `2 ≤ γ` and `β < 1 / 3`, every order-`m` vertex-free `IsInteriorBall P` belongs to Type I,
Type II, or Type III. -/
theorem sysI_trichotomy {γ : ℕ} (hγ : 2 ≤ γ) {β : ℝ} (hβ1 : β < 1 / 3) {m : ℕ}
    {P : ClosedBall UnitInterval} (hP : IsInteriorBall P)
    (hfree : ∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m z) :
    IsSysITypeI γ m P ∨ IsSysITypeII γ β m P ∨ IsSysITypeIII γ β m P := by
  by_cases hex : ∃ z ∈ P.toSet, IsOrderVertex (systemIMap (γ : ℝ)) (m + 1) z
  · by_cases hdiam : (β / 2) / (γ : ℝ) ≤ Metric.diam ((systemIMap (γ : ℝ))^[m] '' P.toSet)
    · exact Or.inr (Or.inr ⟨hfree, hex, hdiam⟩)
    · push Not at hdiam
      obtain ⟨z₀, hz₀_mem, hz₀_v⟩ := hex
      have hγ1 : 1 ≤ γ := by omega
      have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ1
      have hd_eq := diam_image_iterate_systemIMap hγ1 hP hfree
      have hlt1 : (γ : ℝ) ^ (m + 1) * (2 * P.radius) < 1 := by
        rw [pow_succ', mul_assoc, ← hd_eq]
        have : (γ : ℝ) * ((β / 2) / (γ : ℝ)) = β / 2 := mul_div_cancel₀ _ hγpos.ne'
        nlinarith
      refine Or.inr (Or.inl ⟨hfree, ⟨z₀, ⟨hz₀_mem, hz₀_v⟩, fun z ⟨hz_mem, hz_v⟩ ↦
        (subsingleton_orderVertices_of_diam_lt hγ1 hP hlt1 hz_mem hz₀_mem hz_v hz₀_v)⟩, hdiam⟩)
  · push Not at hex
    exact Or.inl hex

/-! ### Stateful Moore-machine controller for System I -/

/-- Controller phase of Alice's System I Moore machine. -/
inductive SysIPhase where
  /-- Round 0: remove `unitZero`. -/
  | trimZero : SysIPhase
  /-- Round 1: remove `unitOne`. -/
  | trimOne : SysIPhase
  /-- Start of game round at level `m` (fast-forwarding past all Type-I levels!). -/
  | atLevelStart : SysIPhase
  /-- Inside Case III Sub-phase IIIa (median halving + shrinking until `< 1/γ` and `active = ∅`). -/
  | caseIIIShrink (targets : Finset UnitInterval) : SysIPhase
  /-- Inside Case III Sub-phase IIIb (1 final move removing any remaining order-`(m+1)` vertex). -/
  | caseIIIClearVertex : SysIPhase

/-- Full machine state for System I: current phase, current `0`-indexed level `m`, chosen `(ρ, k)`
parameters (initialized at `B 2`), and history `m' ↦ B_start m'` for `m' ≤ m`. -/
structure SysIState (γ : ℕ) (β : ℝ) where
  /-- Current sub-phase. -/
  phase : SysIPhase
  /-- Current active `0`-indexed level `m`. -/
  level : ℕ
  /-- Parameter `ρ > 0` (set upon observing `B 2`). -/
  rho : ℝ
  /-- Exponent `k` with `λ = 2 ^ k` (set upon observing `B 2`). -/
  expK : ℕ
  /-- Recorded starting balls `B_start j` for `j ≤ level`. -/
  hist : ℕ → ClosedBall UnitInterval

/-- Smallest `m' ≥ m` where `P` contains an order-`(m' + 1)` vertex of `systemIMap γ`. -/
noncomputable def nextNonTypeILevel (γ : ℕ) (m : ℕ) (P : ClosedBall UnitInterval) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, ∃ z ∈ P.toSet, IsOrderVertex (systemIMap (γ : ℝ)) (m + d + 1) z
    then m + Nat.find h else m

private lemma exists_orderVertex_eventually {γ : ℕ} (hγ : 2 ≤ γ) (m : ℕ)
    {P : ClosedBall UnitInterval} (hP : IsInteriorBall P) :
    ∃ d : ℕ, ∃ z ∈ P.toSet, IsOrderVertex (systemIMap (γ : ℝ)) (m + d + 1) z := by
  obtain ⟨hPr, _, _⟩ := isInteriorBall_iff.mp hP
  have hγ_real : (2 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * P.radius))
  refine ⟨N, ?_⟩
  by_contra hnone
  push Not at hnone
  have hd_eq := diam_image_iterate_systemIMap (by omega : 1 ≤ γ) hP hnone
  have hd_le1 : Metric.diam ((systemIMap (γ : ℝ))^[m + N + 1] '' P.toSet) ≤ 1 := by
    refine Metric.diam_le_of_forall_dist_le zero_le_one fun u hu v hv ↦ ?_
    rcases hu with ⟨x, _, rfl⟩
    rcases hv with ⟨y, _, rfl⟩
    rw [dist_unitInterval_eq]
    have hux := ((systemIMap (γ : ℝ))^[m + N + 1] x).2
    have hvy := ((systemIMap (γ : ℝ))^[m + N + 1] y).2
    rw [abs_le]; constructor <;> linarith [hux.1, hux.2, hvy.1, hvy.2]
  have hpow : (N : ℝ) < (γ : ℝ) ^ (m + N + 1) := by
    have hlt2 : (N : ℝ) < ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    calc (N : ℝ) < ((2 ^ N : ℕ) : ℝ) := hlt2
      _ ≤ (2 : ℝ) ^ (m + N + 1) := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (γ : ℝ) ^ (m + N + 1) := pow_le_pow_left₀ (by norm_num) hγ_real _
  have hgt1 : 1 < (γ : ℝ) ^ (m + N + 1) * (2 * P.radius) := by
    have hrpos : 0 < 2 * P.radius := by linarith
    have h1 := (div_lt_iff₀ hrpos).mp hN
    nlinarith
  linarith

theorem nextNonTypeILevel_spec {γ : ℕ} (hγ : 2 ≤ γ) (m : ℕ)
    {P : ClosedBall UnitInterval} (hP : IsInteriorBall P) :
    let m' := nextNonTypeILevel γ m P
    m ≤ m' ∧ (∀ j, m ≤ j → j < m' → IsSysITypeI γ j P) ∧
      ∃ z ∈ P.toSet, IsOrderVertex (systemIMap (γ : ℝ)) (m' + 1) z := by
  classical
  have hex := exists_orderVertex_eventually hγ m hP
  set d := Nat.find hex
  have hd_spec := Nat.find_spec hex
  have hm'_eq : nextNonTypeILevel γ m P = m + d := by
    dsimp only [nextNonTypeILevel]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  refine ⟨by rw [hm'_eq]; omega, fun j hmj hjlt ↦ ?_, by rw [hm'_eq]; exact hd_spec⟩
  rw [hm'_eq] at hjlt
  have hmin := Nat.find_min hex (show j - m < d by omega)
  intro z hz hv
  exact hmin ⟨z, hz, by simpa [show m + (j - m) = j by omega] using hv⟩

/-- Choose an order-`k` vertex in `P.toSet` if one exists, else `P.center`. -/
noncomputable def pickOrderVertexOrCenter (γ k : ℕ) (P : ClosedBall UnitInterval) :
    UnitInterval := by
  classical
  exact if h : ∃ z ∈ P.toSet, IsOrderVertex (systemIMap (γ : ℝ)) k z
    then h.choose else P.center

theorem pickOrderVertexOrCenter_spec {γ k : ℕ} {P : ClosedBall UnitInterval}
    {z : UnitInterval} (hz : z ∈ P.toSet) (hv : IsOrderVertex (systemIMap (γ : ℝ)) k z) :
    pickOrderVertexOrCenter γ k P ∈ P.toSet ∧
      IsOrderVertex (systemIMap (γ : ℝ)) k (pickOrderVertexOrCenter γ k P) := by
  classical
  have hex : ∃ w ∈ P.toSet, IsOrderVertex (systemIMap (γ : ℝ)) k w := ⟨z, hz, hv⟩
  have heq : pickOrderVertexOrCenter γ k P = hex.choose := by
    dsimp only [pickOrderVertexOrCenter]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [heq]
  exact hex.choose_spec

/-- Extending history `hist` constantly by `P` across a fast-forwarded block `[m, m']`. -/
def extendHist (hist : ℕ → ClosedBall UnitInterval) (m : ℕ)
    (P : ClosedBall UnitInterval) (j : ℕ) : ClosedBall UnitInterval :=
  if j < m then hist j else P

theorem extendHist_def (hist : ℕ → ClosedBall UnitInterval) (m : ℕ)
    (P : ClosedBall UnitInterval) (j : ℕ) :
    extendHist hist m P j = if j < m then hist j else P := by rfl

/-- Build the Case III target `Finset` of size `≤ 2 ^ k` from `hist` over `[m + 1 - 2 ^ k, m]`. -/
noncomputable def buildSysITargets (γ : ℕ) (f : ℕ → UnitInterval → UnitInterval)
    (hist : ℕ → ClosedBall UnitInterval) (m expK : ℕ) : Finset UnitInterval := by
  classical
  exact (Finset.Icc (m + 1 - 2 ^ expK) m).image
    (fun j ↦ sysIClampPoint γ j (hist j) (f j (hist j).center))

theorem mem_buildSysITargets_of_mem_Icc {γ : ℕ} (f : ℕ → UnitInterval → UnitInterval)
    (hist : ℕ → ClosedBall UnitInterval) {m expK j : ℕ}
    (hj : j ∈ Finset.Icc (m + 1 - 2 ^ expK) m) :
    sysIClampPoint γ j (hist j) (f j (hist j).center) ∈ buildSysITargets γ f hist m expK := by
  classical
  exact Finset.mem_image_of_mem _ hj

theorem card_buildSysITargets_lt (γ : ℕ) (f : ℕ → UnitInterval → UnitInterval)
    (hist : ℕ → ClosedBall UnitInterval) (m expK : ℕ) :
    (buildSysITargets γ f hist m expK).card < 2 ^ (expK + 1) := by
  classical
  have h1 : m + 1 - 2 ^ expK ≤ m := by
    have : 1 ≤ 2 ^ expK := Nat.one_le_two_pow
    omega
  have h2 : m + 1 - (m + 1 - 2 ^ expK) ≤ 2 ^ expK := Nat.sub_le_of_le_add (by omega)
  calc (buildSysITargets γ f hist m expK).card
      ≤ (Finset.Icc (m + 1 - 2 ^ expK) m).card := Finset.card_image_le
    _ = m + 1 - (m + 1 - 2 ^ expK) := Nat.card_Icc _ _
    _ ≤ 2 ^ expK := h2
    _ < 2 ^ (expK + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self expK)

/-- Canonical `(ρ, expK)` pair chosen at `B 2` (`0 < P.radius`). -/
noncomputable def chooseSysIRhoExpK (γ : ℕ) (β : ℝ) (hγ : 2 ≤ γ) (hβ : 0 < β)
    (P : ClosedBall UnitInterval) : ℝ × ℕ :=
  if hp : 0 < P.radius then
    let p := Classical.choice (exists_sysIConstants hγ hβ (show 0 < 2 * P.radius by linarith))
    (p.rho, p.expK)
  else (1, 0)

theorem chooseSysIRhoExpK_of_pos {γ : ℕ} {β : ℝ} (hγ : 2 ≤ γ) (hβ : 0 < β)
    {P : ClosedBall UnitInterval} (hp : 0 < P.radius) :
    ∃ p : SysIConstants γ β (2 * P.radius), chooseSysIRhoExpK γ β hγ hβ P = (p.rho, p.expK) := by
  refine ⟨Classical.choice (exists_sysIConstants hγ hβ (by linarith)), ?_⟩
  dsimp only [chooseSysIRhoExpK]
  rw [dite_eq_left_of_eq_true (eq_true hp)]

/-- Single-round transition function for System I's Moore machine (`2 ≤ γ`, `0 < β < 1 / 3`). -/
noncomputable def sysIStep (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ : 0 < β) (s : SysIState γ β) (P : ClosedBall UnitInterval) :
    UnitInterval × SysIState γ β := by
  classical
  exact match s.phase with
  | .trimZero => (unitZero, { s with phase := .trimOne })
  | .trimOne => (unitOne, { s with phase := .atLevelStart, level := 0 })
  | .atLevelStart =>
    let rk := chooseSysIRhoExpK γ β hγ hβ P
    let rho := if s.level = 0 then rk.1 else s.rho
    let expK := if s.level = 0 then rk.2 else s.expK
    let m' := nextNonTypeILevel γ s.level P
    let hist' := extendHist s.hist s.level P
    if (γ : ℝ) ^ m' * (2 * P.radius) < (β / 2) / (γ : ℝ) then
      (pickOrderVertexOrCenter γ (m' + 1) P, ⟨.atLevelStart, m' + 1, rho, expK, hist'⟩)
    else
      let F := buildSysITargets γ f hist' m' expK
      let active := activeTargets β P F
      if ¬ ((γ : ℝ) ^ m' * (2 * P.radius) < 1 / (γ : ℝ) ∧ active = ∅) then
        let c := if active.Nonempty then finsetMedian P.center active else P.center
        (c, ⟨.caseIIIShrink F, m', rho, expK, hist'⟩)
      else
        (pickOrderVertexOrCenter γ (m' + 1) P, ⟨.atLevelStart, m' + 1, rho, expK, hist'⟩)
  | .caseIIIShrink F =>
    let active := activeTargets β P F
    if ¬ ((γ : ℝ) ^ s.level * (2 * P.radius) < 1 / (γ : ℝ) ∧ active = ∅) then
      let c := if active.Nonempty then finsetMedian P.center active else P.center
      (c, ⟨.caseIIIShrink F, s.level, s.rho, s.expK, s.hist⟩)
    else
      (pickOrderVertexOrCenter γ (s.level + 1) P,
        ⟨.atLevelStart, s.level + 1, s.rho, s.expK, s.hist⟩)
  | .caseIIIClearVertex =>
    (pickOrderVertexOrCenter γ (s.level + 1) P,
      ⟨.atLevelStart, s.level + 1, s.rho, s.expK, s.hist⟩)

@[simp] theorem sysIStep_trimZero (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ : 0 < β) (lv : ℕ) (rh : ℝ) (ek : ℕ) (hi : ℕ → ClosedBall UnitInterval)
    (P : ClosedBall UnitInterval) :
    sysIStep γ β f hγ hβ ⟨.trimZero, lv, rh, ek, hi⟩ P =
      (unitZero, ⟨.trimOne, lv, rh, ek, hi⟩) := by rfl

@[simp] theorem sysIStep_trimOne (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ : 0 < β) (lv : ℕ) (rh : ℝ) (ek : ℕ) (hi : ℕ → ClosedBall UnitInterval)
    (P : ClosedBall UnitInterval) :
    sysIStep γ β f hγ hβ ⟨.trimOne, lv, rh, ek, hi⟩ P =
      (unitOne, ⟨.atLevelStart, 0, rh, ek, hi⟩) := by rfl

theorem sysIStep_atLevelStart (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ : 0 < β) (lv : ℕ) (rh : ℝ) (ek : ℕ) (hi : ℕ → ClosedBall UnitInterval)
    (P : ClosedBall UnitInterval) :
    sysIStep γ β f hγ hβ ⟨.atLevelStart, lv, rh, ek, hi⟩ P = (by
      classical
      exact
        let rk := chooseSysIRhoExpK γ β hγ hβ P
        let rho := if lv = 0 then rk.1 else rh
        let expK := if lv = 0 then rk.2 else ek
        let m' := nextNonTypeILevel γ lv P
        let hist' := extendHist hi lv P
        if (γ : ℝ) ^ m' * (2 * P.radius) < (β / 2) / (γ : ℝ) then
          (pickOrderVertexOrCenter γ (m' + 1) P, ⟨.atLevelStart, m' + 1, rho, expK, hist'⟩)
        else
          let F := buildSysITargets γ f hist' m' expK
          let active := activeTargets β P F
          if ¬ ((γ : ℝ) ^ m' * (2 * P.radius) < 1 / (γ : ℝ) ∧ active = ∅) then
            let c := if active.Nonempty then finsetMedian P.center active else P.center
            (c, ⟨.caseIIIShrink F, m', rho, expK, hist'⟩)
          else
            (pickOrderVertexOrCenter γ (m' + 1) P, ⟨.atLevelStart, m' + 1, rho, expK, hist'⟩)) := by
  rfl

theorem sysIStep_caseIIIShrink (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ : 0 < β) (F : Finset UnitInterval) (lv : ℕ) (rh : ℝ) (ek : ℕ)
    (hi : ℕ → ClosedBall UnitInterval) (P : ClosedBall UnitInterval) :
    sysIStep γ β f hγ hβ ⟨.caseIIIShrink F, lv, rh, ek, hi⟩ P = (by
      classical
      exact
        let active := activeTargets β P F
        if ¬ ((γ : ℝ) ^ lv * (2 * P.radius) < 1 / (γ : ℝ) ∧ active = ∅) then
          let c := if active.Nonempty then finsetMedian P.center active else P.center
          (c, ⟨.caseIIIShrink F, lv, rh, ek, hi⟩)
        else
          (pickOrderVertexOrCenter γ (lv + 1) P, ⟨.atLevelStart, lv + 1, rh, ek, hi⟩)) := by
  rfl

/-- Initial state of System I's Moore machine. -/
def sysIInitState (γ : ℕ) (β : ℝ) : SysIState γ β :=
  ⟨.trimZero, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩⟩

theorem sysIInitState_def (γ : ℕ) (β : ℝ) :
    sysIInitState γ β = ⟨.trimZero, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩⟩ := by rfl

/-- Alice's full-history McMullen strategy for System I. -/
noncomputable def sysIStrategy (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ : 0 < β) : AliceStrategy UnitInterval :=
  machineStrategy β (sysIInitState γ β) (sysIStep γ β f hγ hβ)

theorem sysIStrategy_def (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ : 0 < β) :
    sysIStrategy γ β f hγ hβ = machineStrategy β (sysIInitState γ β) (sysIStep γ β f hγ hβ) := by
  rfl

/-- `sysIStrategy` is unconditionally a legal McMullen `β`-strategy. -/
theorem isLegalAbsAliceStrategy_sysIStrategy {γ : ℕ} {β : ℝ}
    (f : ℕ → UnitInterval → UnitInterval) (hγ : 2 ≤ γ) (hβ : 0 < β) :
    IsLegalAbsAliceStrategy β (sysIStrategy γ β f hγ hβ) :=
  isLegalAbsAliceStrategy_machineStrategy hβ _ _

end Papers.arxiv_2512_04236
