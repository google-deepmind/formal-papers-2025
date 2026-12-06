module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wang's Nonnegative Linear-System Lemma (Lemma 3.4)

Self-contained proof of Wang's lemma (Wang (Lemma 3.4), cited in
`arXiv:2512.07373v3`, `main.tex:1795-1854`) for guaranteeing a nonnegative solution to a real
linear system $M \delta = c^+$ from rank and submatrix-solvability conditions, formalized under
standard Lean axioms.

## Main declarations

- `exists_nonneg_of_finrank_le`: coordinate-elimination induction on an affine subspace of
  dimension at most $r - 2$ containing vectors $u_j$ with $u_{j,k} \ge 0$ for all $k \neq j$.
- `exists_nonneg_mulVec_eq_of_submatrix_conditions`: Wang's Lemma 3.4.

## Source correspondence

Source: E. Feliu, J. Ferrer, M. L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex:1795-1854`), citing
Wang (Lemma 3.4).

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2512_07373

/-- Inductive affine-subspace step for Wang's Lemma 3.4: if $r \ge 2$, $\dim K + 2 \le r$, and
$u_0, \dots, u_{r-1} \in z_0 + K$ satisfy $(u_j)_k \ge 0$ for all $k \neq j$, then there exists a
nonnegative vector $\delta \in z_0 + K$, formalized under standard Lean axioms. -/
theorem exists_nonneg_of_finrank_le :
    ∀ r : ℕ, ∀ (z₀ : Fin r → ℝ) (K : Submodule ℝ (Fin r → ℝ)),
      2 ≤ r → Module.finrank ℝ K + 2 ≤ r →
      ∀ u : Fin r → (Fin r → ℝ), (∀ j : Fin r, u j - z₀ ∈ K) →
      (∀ j k : Fin r, k ≠ j → 0 ≤ u j k) →
      ∃ δ : Fin r → ℝ, (δ - z₀ ∈ K) ∧ ∀ k : Fin r, 0 ≤ δ k
  | 0, _, _, hr, _, _, _, _ => by omega
  | 1, _, _, hr, _, _, _, _ => by omega
  | 2, z₀, K, _, hdim, u, huK, hunn => by
    have hK0 : Module.finrank ℝ K = 0 := by omega
    have hKbot : K = ⊥ := Submodule.finrank_eq_zero.mp hK0
    have hu0 : u 0 = z₀ := sub_eq_zero.mp (by simpa [hKbot] using huK 0)
    have hu1 : u 1 = z₀ := sub_eq_zero.mp (by simpa [hKbot] using huK 1)
    refine ⟨u 0, huK 0, fun k ↦ ?_⟩
    fin_cases k
    · rw [hu0, ← hu1]; exact hunn 1 0 (by decide)
    · exact hunn 0 1 (by decide)
  | n + 3, z₀, K, hr, hdim, u, huK, hunn => by
    have hm2 : 2 ≤ n + 2 := by omega
    let last : Fin (n + 3) := Fin.last (n + 2)
    by_cases hlast : 0 ≤ u last last
    · exact ⟨u last, huK last, fun k ↦ if hk : k = last then hk ▸ hlast else hunn last k hk⟩
    · have hlast_neg : u last last < 0 := lt_of_not_ge hlast
      let s : Fin (n + 2) → ℝ := fun j ↦
        u j.castSucc last / (u j.castSucc last - u last last)
      let t : Fin (n + 2) → ℝ := fun j ↦
        (-u last last) / (u j.castSucc last - u last last)
      let w : Fin (n + 2) → (Fin (n + 3) → ℝ) := fun j ↦ s j • u last + t j • u j.castSucc
      have hdenom : ∀ j : Fin (n + 2), 0 < u j.castSucc last - u last last := fun j ↦
        sub_pos.mpr (lt_of_lt_of_le hlast_neg (hunn j.castSucc last (Fin.castSucc_lt_last j).ne'))
      have hs_nn : ∀ j : Fin (n + 2), 0 ≤ s j := fun j ↦ div_nonneg
        (hunn j.castSucc last (Fin.castSucc_lt_last j).ne') (hdenom j).le
      have ht_nn : ∀ j : Fin (n + 2), 0 ≤ t j := fun j ↦
        div_nonneg (neg_pos.mpr hlast_neg).le (hdenom j).le
      have hst : ∀ j : Fin (n + 2), s j + t j = 1 := fun j ↦ by
        dsimp [s, t]; field_simp [(hdenom j).ne']; ring
      have hw_last : ∀ j : Fin (n + 2), w j last = 0 := fun j ↦ by
        dsimp [w, s, t]; field_simp [(hdenom j).ne']; ring
      have hwK : ∀ j : Fin (n + 2), w j - z₀ ∈ K := fun j ↦ by
        have hcomb : w j - z₀ = s j • (u last - z₀) + t j • (u j.castSucc - z₀) := by
          ext i
          simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc s j * u last i + t j * u j.castSucc i - z₀ i
              = s j * u last i + t j * u j.castSucc i - (s j + t j) * z₀ i := by
                rw [hst j, one_mul]
            _ = s j * (u last i - z₀ i) + t j * (u j.castSucc i - z₀ i) := by ring
        rw [hcomb]
        exact K.add_mem (K.smul_mem (s j) (huK last)) (K.smul_mem (t j) (huK j.castSucc))
      let evalLast : (Fin (n + 3) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj last
      let L : K →ₗ[ℝ] ℝ := evalLast.comp K.subtype
      let j₀ : Fin (n + 2) := ⟨0, by omega⟩
      have hu_diff_K : u last - w j₀ ∈ K := by
        simpa [sub_sub_sub_cancel_right] using K.sub_mem (huK last) (hwK j₀)
      have hL_ne : L ≠ 0 := fun h0 ↦ by
        have h1 := LinearMap.congr_fun h0 ⟨u last - w j₀, hu_diff_K⟩
        simp only [L, evalLast, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearMap.proj_apply, LinearMap.zero_apply, Pi.sub_apply, hw_last j₀, sub_zero] at h1
        exact hlast_neg.ne h1
      have hker_dim : Module.finrank ℝ (LinearMap.ker L) + 1 = Module.finrank ℝ K :=
        Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne
      let dropLast : (Fin (n + 3) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
        LinearMap.funLeft ℝ ℝ Fin.castSucc
      let K₀ : Submodule ℝ (Fin (n + 3) → ℝ) := Submodule.map K.subtype (LinearMap.ker L)
      let K' : Submodule ℝ (Fin (n + 2) → ℝ) := Submodule.map dropLast K₀
      have hK₀_dim : Module.finrank ℝ K₀ = Module.finrank ℝ (LinearMap.ker L) :=
        Submodule.finrank_map_subtype_eq K (LinearMap.ker L)
      have hdrop_inj : Function.Injective (dropLast.domRestrict K₀) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨d, hd⟩ hker
        apply Subtype.ext
        obtain ⟨⟨x, hxK⟩, hxL, rfl⟩ := Submodule.mem_map.mp hd
        have hxlast : x last = 0 := by simpa [L, evalLast] using LinearMap.mem_ker.mp hxL
        have hxcast : ∀ k : Fin (n + 2), x k.castSucc = 0 := fun k ↦ by
          have := congrFun (LinearMap.mem_ker.mp hker) k
          simpa [dropLast] using this
        ext i
        refine Fin.lastCases hxlast hxcast i
      have hK'_dim : Module.finrank ℝ K' = Module.finrank ℝ K₀ := by
        rw [show K' = LinearMap.range (dropLast.domRestrict K₀) from by
          ext y; simp [K', Submodule.mem_map]]
        exact LinearMap.finrank_range_of_inj hdrop_inj
      have hdim' : Module.finrank ℝ K' + 2 ≤ n + 2 := by omega
      have huK' : ∀ j : Fin (n + 2), dropLast (w j) - dropLast (w j₀) ∈ K' := fun j ↦ by
        rw [← map_sub]
        refine Submodule.mem_map.mpr ⟨w j - w j₀, ?_, rfl⟩
        have hmemK : w j - w j₀ ∈ K := by
          simpa [sub_sub_sub_cancel_right] using K.sub_mem (hwK j) (hwK j₀)
        refine Submodule.mem_map.mpr ⟨⟨w j - w j₀, hmemK⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
        simp [L, evalLast, hw_last j, hw_last j₀]
      have hunn' : ∀ j k : Fin (n + 2), k ≠ j → 0 ≤ dropLast (w j) k := fun j k hkj ↦ by
        simp only [dropLast, LinearMap.funLeft_apply, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hk_last : k.castSucc ≠ last := (Fin.castSucc_lt_last k).ne
        have hk_j : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_inj.mp h)
        exact add_nonneg (mul_nonneg (hs_nn j) (hunn last k.castSucc hk_last))
          (mul_nonneg (ht_nn j) (hunn j.castSucc k.castSucc hk_j))
      obtain ⟨δ', hδ'K, hδ'nn⟩ := exists_nonneg_of_finrank_le (n + 2) (dropLast (w j₀)) K' hm2
        hdim' (fun j ↦ dropLast (w j)) huK' hunn'
      obtain ⟨d, hdK₀, hd_eq⟩ := Submodule.mem_map.mp hδ'K
      obtain ⟨⟨d₀, hd₀K⟩, hd₀L, rfl⟩ := Submodule.mem_map.mp hdK₀
      have hd₀_last : d₀ last = 0 := by simpa [L, evalLast] using LinearMap.mem_ker.mp hd₀L
      refine ⟨w j₀ + d₀, ?_, fun i ↦ ?_⟩
      · rw [show w j₀ + d₀ - z₀ = (w j₀ - z₀) + d₀ by abel]
        exact K.add_mem (hwK j₀) hd₀K
      · refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · simp [last, hw_last j₀, hd₀_last]
        · have hk := congrFun hd_eq k
          simp only [dropLast, LinearMap.funLeft_apply, Pi.sub_apply, Submodule.coe_subtype] at hk
          have hval : (w j₀ + d₀) k.castSucc = δ' k := by
            simp only [Pi.add_apply]; linarith
          rw [hval]; exact hδ'nn k

/-- **Wang's Lemma 3.4** (Wang (Lemma 3.4)): given $M \in \mathbb{R}^{I \times
\mathrm{Fin}\,r}$ and $c^+ \in \mathbb{R}^I$ with $\mathrm{rank}\,M > 1$,
$\mathrm{rank}\,M_j = \mathrm{rank}\,M - 1$ for every $j$ (where $M_j$ deletes column $j$ and all
rows where $M_{\cdot, j} \neq 0$), a real solution $M \delta_0 = c^+$, and nonnegative solutions
$M_j \hat{\delta} = c^+_j$ for every $j$, there exists a nonnegative solution $M \delta = c^+$,
formalized under standard Lean axioms. -/
theorem exists_nonneg_mulVec_eq_of_submatrix_conditions {I : Type*} [Finite I] {r : ℕ}
    (M : Matrix I (Fin r) ℝ) (cplus : I → ℝ) (hrank : 1 < M.rank)
    (hsub_rank : ∀ j : Fin r,
      (M.submatrix (Subtype.val : {a : I // M a j = 0} → I)
        (Subtype.val : {k : Fin r // k ≠ j} → Fin r)).rank + 1 = M.rank)
    (hsol : ∃ δ₀ : Fin r → ℝ, M *ᵥ δ₀ = cplus)
    (hsub_nonneg : ∀ j : Fin r,
      ∃ δhat : {k : Fin r // k ≠ j} → ℝ, (∀ k, 0 ≤ δhat k) ∧
        (M.submatrix (Subtype.val : {a : I // M a j = 0} → I)
          (Subtype.val : {k : Fin r // k ≠ j} → Fin r)) *ᵥ δhat =
          fun a ↦ cplus a.1) :
    ∃ δ : Fin r → ℝ, (∀ j : Fin r, 0 ≤ δ j) ∧ M *ᵥ δ = cplus := by
  classical
  cases nonempty_fintype I
  obtain ⟨δ₀, hδ₀⟩ := hsol
  have hr2 : 2 ≤ r := by
    have := M.rank_le_card_width; rw [Fintype.card_fin] at this; omega
  let W : Submodule ℝ (I → ℝ) := LinearMap.range M.mulVecLin
  have hWdim : Module.finrank ℝ W = M.rank := rfl
  have hex_u : ∀ j : Fin r, ∃ u : Fin r → ℝ, M *ᵥ u = cplus ∧ ∀ k : Fin r, k ≠ j → 0 ≤ u k := by
    intro j
    let Mj := M.submatrix (Subtype.val : {a : I // M a j = 0} → I)
      (Subtype.val : {k : Fin r // k ≠ j} → Fin r)
    let πj : (I → ℝ) →ₗ[ℝ] ({a : I // M a j = 0} → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
    let φj : W →ₗ[ℝ] ({a : I // M a j = 0} → ℝ) := πj.comp W.subtype
    have hrange_eq : LinearMap.range φj = LinearMap.range Mj.mulVecLin := by
      ext y; simp only [LinearMap.mem_range, φj, πj, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists]
      refine ⟨fun ⟨v, ⟨x, hxv⟩, hy⟩ ↦ ⟨fun k ↦ x k.1, ?_⟩,
        fun ⟨xhat, hy⟩ ↦ ⟨M *ᵥ (fun k ↦ if hk : k = j then 0 else xhat ⟨k, hk⟩),
          ⟨_, rfl⟩, ?_⟩⟩
      · ext a; rw [← hy, ← hxv]; simp only [LinearMap.funLeft_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, Mj, Matrix.submatrix_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r ↦ k ≠ j)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬ k ≠ j), M a.1 k * x k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hkj : k = j := not_ne_iff.mp (Finset.mem_filter.mp hk).2
            rw [hkj, a.2, zero_mul]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun (k : {k : Fin r // k ≠ j}) _ ↦ k.1)
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      · ext a; rw [← hy]; simp only [LinearMap.funLeft_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, Mj, Matrix.submatrix_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r ↦ k ≠ j)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬ k ≠ j),
            M a.1 k * (if hk : k = j then 0 else xhat ⟨k, hk⟩) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hkj : k = j := not_ne_iff.mp (Finset.mem_filter.mp hk).2
            simp [hkj]
        rw [hzero, add_zero]
        refine (Finset.sum_bij (fun (k : {k : Fin r // k ≠ j}) _ ↦ k.1)
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          fun k _ ↦ by simp [k.2]).symm
    have hker_dim : Module.finrank ℝ (LinearMap.ker φj) = 1 := by
      have hrn := φj.finrank_range_add_finrank_ker
      rw [hrange_eq, hWdim] at hrn
      have hs := hsub_rank j
      change Mj.rank + 1 = M.rank at hs
      change Mj.rank + Module.finrank ℝ (LinearMap.ker φj) = M.rank at hrn
      omega
    let colj : I → ℝ := M *ᵥ Pi.single j 1
    have hcol_W : colj ∈ W := ⟨Pi.single j 1, rfl⟩
    have hcol_ker : (⟨colj, hcol_W⟩ : W) ∈ LinearMap.ker φj := by
      rw [LinearMap.mem_ker]; ext a
      simp [φj, πj, colj, Matrix.mulVec_single, a.2]
    have hcol_ne : (⟨colj, hcol_W⟩ : W) ≠ 0 := fun h0 ↦ by
      have hcol0 : ∀ a : I, M a j = 0 := fun a ↦ by
        have := congrFun (congrArg Subtype.val h0) a
        simpa [colj, Matrix.mulVec_single] using this
      have hbot : LinearMap.ker φj = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro ⟨y, _⟩ hy
        apply Subtype.ext; ext a
        have := congrFun (LinearMap.mem_ker.mp hy) ⟨a, hcol0 a⟩
        simpa [φj, πj] using this
      rw [hbot, finrank_bot] at hker_dim
      exact one_ne_zero hker_dim.symm
    obtain ⟨δhat, hδhat_nn, hδhat_eq⟩ := hsub_nonneg j
    let δext : Fin r → ℝ := fun k ↦ if hk : k = j then 0 else δhat ⟨k, hk⟩
    have hy_W : M *ᵥ δext - cplus ∈ W := ⟨δext - δ₀, by simp [Matrix.mulVec_sub, hδ₀]⟩
    have hy_ker : (⟨M *ᵥ δext - cplus, hy_W⟩ : W) ∈ LinearMap.ker φj := by
      rw [LinearMap.mem_ker]; ext a
      have ha_eq := congrFun hδhat_eq a
      simp only [φj, πj, LinearMap.comp_apply, LinearMap.funLeft_apply, Submodule.coe_subtype,
        Pi.sub_apply, Pi.zero_apply]
      have hrow : (M *ᵥ δext) a.1 = (Mj *ᵥ δhat) a := by
        simp only [Matrix.mulVec, dotProduct, Mj, Matrix.submatrix_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r ↦ k ≠ j)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬ k ≠ j),
            M a.1 k * δext k = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have hkj : k = j := not_ne_iff.mp (Finset.mem_filter.mp hk).2
          simp [δext, hkj]
        rw [hzero, add_zero]
        exact (Finset.sum_bij (fun (k : {k : Fin r // k ≠ j}) _ ↦ k.1)
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          fun k _ ↦ by simp [δext, k.2]).symm
      rw [hrow, ha_eq, sub_self]
    have hcol_ker_ne : (⟨⟨colj, hcol_W⟩, hcol_ker⟩ : LinearMap.ker φj) ≠ 0 := fun h0 ↦
      hcol_ne (congrArg Subtype.val h0)
    obtain ⟨β, hβ⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨⟨colj, hcol_W⟩, hcol_ker⟩ hcol_ker_ne).mp
      hker_dim ⟨⟨M *ᵥ δext - cplus, hy_W⟩, hy_ker⟩
    have hβ_eq : β • colj = M *ᵥ δext - cplus :=
      congrArg (fun z : LinearMap.ker φj ↦ z.1.1) hβ
    refine ⟨δext - β • Pi.single j 1, ?_, fun k hk ↦ ?_⟩
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      change M *ᵥ δext - β • colj = cplus
      rw [hβ_eq, sub_sub_cancel]
    · simp [δext, hk, hδhat_nn ⟨k, hk⟩]
  choose u hu_eq hu_nn using hex_u
  let K : Submodule ℝ (Fin r → ℝ) := LinearMap.ker M.mulVecLin
  have hrn : M.rank + Module.finrank ℝ K = r := by
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    change Module.finrank ℝ W + Module.finrank ℝ K = Module.finrank ℝ (Fin r → ℝ) at h
    simpa [hWdim, Module.finrank_fin_fun] using h
  have hdim : Module.finrank ℝ K + 2 ≤ r := by omega
  obtain ⟨δ, hδK, hδ_nn⟩ := exists_nonneg_of_finrank_le r δ₀ K hr2 hdim u
    (fun j ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hu_eq j, hδ₀, sub_self])
    hu_nn
  refine ⟨δ, hδ_nn, ?_⟩
  have h0 : M *ᵥ (δ - δ₀) = 0 := LinearMap.mem_ker.mp hδK
  rw [Matrix.mulVec_sub, sub_eq_zero] at h0
  exact h0.trans hδ₀

end Papers.arxiv_2512_07373
