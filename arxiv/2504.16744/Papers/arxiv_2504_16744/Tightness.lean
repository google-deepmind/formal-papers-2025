module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen,
   "Traffic-Oblivious Multi-Commodity Flow Network Design", arXiv:2504.16744,
   https://arxiv.org/abs/2504.16744, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2025.32. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16744.TightnessHighDefs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Excess

/-!
# Tightness for High `α > 1/2` and Combined Tightness (Section 6)

Completes **Lemma 3** (`th:mcfs_approx_tightness_high`, `main.tex:1418-1490`) and **Corollary 5**
(`th:mcfs_approx_tightness`, `main.tex:1494-1498`) of `arXiv:2504.16744`:

- **Lemma 3 (`approx_ratio_tight_two_family`, `tendsto_tight_two_ratio`,
  `approx_ratio_tight_two`)**: on the `(5k + 1)`-vertex simple DAG `tightHighGraph`, the optimal
  integral MMCFS solution `O` has `|O| ≤ k^2 + 7k`, `(tightHighPrimalX, tightHighPrimalF)` is both
  a projected extreme point (`IsProjectedBasicLPOptimal`) and an `(x, f)`-space basic optimal
  solution (`IsBasicLPOptimal`) with direct flow on all low edges, and *every* LP-optimal solution
  `(x, f)` satisfies `|roundedEdges x| ≥ 2k^2 + 5k`, giving asymptotic ratio `2`.
- **Corollary 5 (`approx_ratio_tight`)**: combines Theorem 4 with Lemmas 2 and 3 to establish
  tightness of `max(1 / α, 2)` for all `α ∈ (1/2, 1)` and all `α = 1 / q` (`q > 1`).
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Part 3: Flow-Vanishing, MED Direct Flow, and Forced `x*(x_i, z_j) > 0` -/

/-- Every LP-feasible solution on `tightHighGraph` routes every MED edge's demand directly on
itself, forcing `x e ≥ α` for all `e ∈ E_1 ∪ E_B`. -/
private theorem tightHigh_med_direct {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) {s : (tightHighGraph hα_half hα1 hk).LPState}
    (hs : (tightHighGraph hα_half hα1 hk).LPFeasible α s) :
    (∀ i j, s.2 (thXY hα_half hα1 hk i j) (thXY hα_half hα1 hk i j) = α ∧
      α ≤ s.1 (thXY hα_half hα1 hk i j)) ∧
    (∀ j, s.2 (thYZ hα_half hα1 hk j) (thYZ hα_half hα1 hk j) = α * tightHighB α k ∧
      α ≤ s.1 (thYZ hα_half hα1 hk j)) ∧
    (∀ i, s.2 (thXU hα_half hα1 hk i) (thXU hα_half hα1 hk i) = α ∧
      α ≤ s.1 (thXU hα_half hα1 hk i)) ∧
    (∀ i, s.2 (thUV hα_half hα1 hk i) (thUV hα_half hα1 hk i) = α ∧
      α ≤ s.1 (thUV hα_half hα1 hk i)) ∧
    (∀ j, s.2 (thVW hα_half hα1 hk j) (thVW hα_half hα1 hk j) = α ∧
      α ≤ s.1 (thVW hα_half hα1 hk j)) ∧
    (∀ j, s.2 (thWZ hα_half hα1 hk j) (thWZ hα_half hα1 hk j) = α ∧
      α ≤ s.1 (thWZ hα_half hα1 hk j)) := by
  let G := tightHighGraph hα_half hα1 hk
  have hge_of_dir : ∀ (e : G.Edge), s.2 e e = α * G.ecap e → α ≤ s.1 e := fun e hd ↦ by
    have h1 : α * G.ecap e ≤ s.1 e * G.ecap e :=
      hd ▸ (Finset.single_le_sum (fun c _ ↦ hs.2.2.1 c e) (Finset.mem_univ e)).trans (hs.2.2.2.2 e)
    exact le_of_mul_le_mul_right h1 (G.ecap_pos e)
  have hxy : ∀ i j, s.2 (thXY hα_half hα1 hk i j) (thXY hα_half hα1 hk i j) = α := fun i j ↦ by
    have hc := hs.2.2.2.1 (thXY hα_half hα1 hk i j) (.vy j)
    rw [excessAt_def] at hc
    simp only [CapacitatedDigraph.toAssignment_apply] at hc
    simp only [thXY_fst, thXY_snd_fst, reduceCtorEq, ↓reduceIte, sub_zero] at hc
    have hcap1 : α * G.ecap ⟨.vx i, .vy j, ⟨trivial⟩⟩ = α := mul_one α
    change (∑ y, ∑ a : G.Hom y (.vy j), s.2 (thXY hα_half hα1 hk i j) ⟨y, .vy j, a⟩) -
      (∑ y, ∑ a : G.Hom (.vy j) y, s.2 (thXY hα_half hα1 hk i j) ⟨.vy j, y, a⟩) =
      α * G.ecap ⟨.vx i, .vy j, ⟨trivial⟩⟩ at hc
    rw [hcap1] at hc
    have hin : ∑ y, ∑ a : G.Hom y (.vy j), s.2 (thXY hα_half hα1 hk i j) ⟨y, .vy j, a⟩ =
        s.2 (thXY hα_half hα1 hk i j) (thXY hα_half hα1 hk i j) := by
      rw [Finset.sum_eq_single (.vx i)]
      · exact th_sum_hom_single hα_half hα1 hk trivial _
      · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
          cases y with
          | vx r =>
            exact th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
              (by simpa using hne) (by simp) _ a
          | _ => exact a.down.elim
      · intro h; exact absurd (Finset.mem_univ _) h
    have hout : ∑ y, ∑ a : G.Hom (.vy j) y, s.2 (thXY hα_half hα1 hk i j) ⟨.vy j, y, a⟩ = 0 :=
      Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦ by
        cases y with
        | vz r =>
          exact th_in_zero_vz hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
            (by simp) (by simp) _ a
        | _ => exact a.down.elim
    linarith
  have hyz : ∀ j,
      s.2 (thYZ hα_half hα1 hk j) (thYZ hα_half hα1 hk j) = α * tightHighB α k := fun j ↦ by
    have hc := hs.2.2.2.1 (thYZ hα_half hα1 hk j) (.vy j)
    rw [excessAt_def] at hc
    simp only [CapacitatedDigraph.toAssignment_apply] at hc
    simp only [thYZ_fst, thYZ_snd_fst, reduceCtorEq, ↓reduceIte, zero_sub] at hc
    have hin : ∑ y, ∑ a : G.Hom y (.vy j), s.2 (thYZ hα_half hα1 hk j) ⟨y, .vy j, a⟩ = 0 :=
      Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦ by
        cases y with
        | vx r =>
          exact th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
            (by simp) (by simp) _ a
        | _ => exact a.down.elim
    have hout : ∑ y, ∑ a : G.Hom (.vy j) y, s.2 (thYZ hα_half hα1 hk j) ⟨.vy j, y, a⟩ =
        s.2 (thYZ hα_half hα1 hk j) (thYZ hα_half hα1 hk j) := by
      rw [Finset.sum_eq_single (.vz j)]
      · exact th_sum_hom_single hα_half hα1 hk rfl _
      · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
          cases y with
          | vz r => exact absurd (congrArg TightHighVertex.vz a.down) hne.symm
          | _ => exact a.down.elim
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ y, ∑ a : G.Hom y (.vy j), s.2 (thYZ hα_half hα1 hk j) ⟨y, .vy j, a⟩) -
      (∑ y, ∑ a : G.Hom (.vy j) y, s.2 (thYZ hα_half hα1 hk j) ⟨.vy j, y, a⟩) =
      -(α * tightHighB α k) at hc
    linarith
  have hxu : ∀ i, s.2 (thXU hα_half hα1 hk i) (thXU hα_half hα1 hk i) = α := fun i ↦ by
    have hc := hs.2.2.2.1 (thXU hα_half hα1 hk i) (.vu i)
    rw [excessAt_def] at hc
    simp only [CapacitatedDigraph.toAssignment_apply] at hc
    simp only [thXU_fst, thXU_snd_fst, reduceCtorEq, ↓reduceIte, sub_zero] at hc
    have hcap1 : α * G.ecap ⟨.vx i, .vu i, ⟨rfl⟩⟩ = α := mul_one α
    change (∑ y, ∑ a : G.Hom y (.vu i), s.2 (thXU hα_half hα1 hk i) ⟨y, .vu i, a⟩) -
      (∑ y, ∑ a : G.Hom (.vu i) y, s.2 (thXU hα_half hα1 hk i) ⟨.vu i, y, a⟩) =
      α * G.ecap ⟨.vx i, .vu i, ⟨rfl⟩⟩ at hc
    rw [hcap1] at hc
    have hin : ∑ y, ∑ a : G.Hom y (.vu i), s.2 (thXU hα_half hα1 hk i) ⟨y, .vu i, a⟩ =
        s.2 (thXU hα_half hα1 hk i) (thXU hα_half hα1 hk i) := by
      rw [Finset.sum_eq_single (.vx i)]
      · exact th_sum_hom_single hα_half hα1 hk rfl _
      · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
          cases y with
          | vx r => exact absurd (congrArg TightHighVertex.vx a.down) hne
          | _ => exact a.down.elim
      · intro h; exact absurd (Finset.mem_univ _) h
    have hout_vv : ∀ w (a : G.Hom .vv w),
        s.2 (thXU hα_half hα1 hk i) ⟨.vv, w, a⟩ = 0 := fun w a ↦ by
      cases w with
      | vz r =>
        exact th_in_zero_vz hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
          (by simp) (by simp) _ a
      | vw r =>
        have hcw := hs.2.2.2.1 (thXU hα_half hα1 hk i) (.vw r)
        rw [excessAt_def] at hcw
        simp only [CapacitatedDigraph.toAssignment_apply] at hcw
        simp only [thXU_fst, thXU_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hcw
        have hout_w : ∑ y, ∑ b : G.Hom (.vw r) y, s.2 (thXU hα_half hα1 hk i) ⟨.vw r, y, b⟩ = 0 :=
          Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun b _ ↦ by
            cases y with
            | vz r' =>
              exact th_in_zero_vz hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r'
                (by simp) (by simp) _ b
            | _ => exact b.down.elim
        have hin_w : ∑ y, ∑ b : G.Hom y (.vw r), s.2 (thXU hα_half hα1 hk i) ⟨y, .vw r, b⟩ = 0 := by
          change (∑ y, ∑ b : G.Hom y (.vw r), s.2 (thXU hα_half hα1 hk i) ⟨y, .vw r, b⟩) -
            (∑ y, ∑ b : G.Hom (.vw r) y, s.2 (thXU hα_half hα1 hk i) ⟨.vw r, y, b⟩) = 0 at hcw
          linarith
        have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
          Finset.sum_nonneg fun b _ ↦ hs.2.2.1 _ _).1 hin_w TightHighVertex.vv
            (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hs.2.2.1 _ _).1 hw0 a (Finset.mem_univ a)
      | _ => exact a.down.elim
    have hout : ∑ y, ∑ a : G.Hom (.vu i) y, s.2 (thXU hα_half hα1 hk i) ⟨.vu i, y, a⟩ = 0 :=
      Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦ by
        cases y with
        | vv =>
          have hcv := hs.2.2.2.1 (thXU hα_half hα1 hk i) .vv
          rw [excessAt_def] at hcv
          simp only [CapacitatedDigraph.toAssignment_apply] at hcv
          simp only [thXU_fst, thXU_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hcv
          have hout_v : ∑ z, ∑ b : G.Hom .vv z, s.2 (thXU hα_half hα1 hk i) ⟨.vv, z, b⟩ = 0 :=
            Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun b _ ↦ hout_vv z b
          have hin_v : ∑ z, ∑ b : G.Hom z .vv, s.2 (thXU hα_half hα1 hk i) ⟨z, .vv, b⟩ = 0 := by
            change (∑ z, ∑ b : G.Hom z .vv, s.2 (thXU hα_half hα1 hk i) ⟨z, .vv, b⟩) -
              (∑ z, ∑ b : G.Hom .vv z, s.2 (thXU hα_half hα1 hk i) ⟨.vv, z, b⟩) = 0 at hcv
            linarith
          have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
            Finset.sum_nonneg fun b _ ↦ hs.2.2.1 _ _).1 hin_v (.vu i) (Finset.mem_univ _)
          exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hs.2.2.1 _ _).1 hv0 a
            (Finset.mem_univ a)
        | _ => exact a.down.elim
    linarith
  have huv : ∀ i, s.2 (thUV hα_half hα1 hk i) (thUV hα_half hα1 hk i) = α := fun i ↦ by
    have hc := hs.2.2.2.1 (thUV hα_half hα1 hk i) (.vu i)
    rw [excessAt_def] at hc
    simp only [CapacitatedDigraph.toAssignment_apply] at hc
    simp only [thUV_fst, thUV_snd_fst, reduceCtorEq, ↓reduceIte, zero_sub] at hc
    have hcap1 : α * G.ecap ⟨.vu i, .vv, ⟨trivial⟩⟩ = α := mul_one α
    change (∑ y, ∑ a : G.Hom y (.vu i), s.2 (thUV hα_half hα1 hk i) ⟨y, .vu i, a⟩) -
      (∑ y, ∑ a : G.Hom (.vu i) y, s.2 (thUV hα_half hα1 hk i) ⟨.vu i, y, a⟩) =
      -(α * G.ecap ⟨.vu i, .vv, ⟨trivial⟩⟩) at hc
    rw [hcap1] at hc
    have hin : ∑ y, ∑ a : G.Hom y (.vu i), s.2 (thUV hα_half hα1 hk i) ⟨y, .vu i, a⟩ = 0 :=
      Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦ by
        cases y with
        | vx r =>
          exact th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
            (by simp) (by simp) _ a
        | _ => exact a.down.elim
    have hout : ∑ y, ∑ a : G.Hom (.vu i) y, s.2 (thUV hα_half hα1 hk i) ⟨.vu i, y, a⟩ =
        s.2 (thUV hα_half hα1 hk i) (thUV hα_half hα1 hk i) := by
      rw [Finset.sum_eq_single .vv]
      · exact th_sum_hom_single hα_half hα1 hk trivial _
      · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
          cases y with
          | vv => exact absurd rfl hne
          | _ => exact a.down.elim
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  have hvw : ∀ j, s.2 (thVW hα_half hα1 hk j) (thVW hα_half hα1 hk j) = α := fun j ↦ by
    have hc := hs.2.2.2.1 (thVW hα_half hα1 hk j) (.vw j)
    rw [excessAt_def] at hc
    simp only [CapacitatedDigraph.toAssignment_apply] at hc
    simp only [thVW_fst, thVW_snd_fst, reduceCtorEq, ↓reduceIte, sub_zero] at hc
    have hcap1 : α * G.ecap ⟨.vv, .vw j, ⟨trivial⟩⟩ = α := mul_one α
    change (∑ y, ∑ a : G.Hom y (.vw j), s.2 (thVW hα_half hα1 hk j) ⟨y, .vw j, a⟩) -
      (∑ y, ∑ a : G.Hom (.vw j) y, s.2 (thVW hα_half hα1 hk j) ⟨.vw j, y, a⟩) =
      α * G.ecap ⟨.vv, .vw j, ⟨trivial⟩⟩ at hc
    rw [hcap1] at hc
    have hin : ∑ y, ∑ a : G.Hom y (.vw j), s.2 (thVW hα_half hα1 hk j) ⟨y, .vw j, a⟩ =
        s.2 (thVW hα_half hα1 hk j) (thVW hα_half hα1 hk j) := by
      rw [Finset.sum_eq_single .vv]
      · exact th_sum_hom_single hα_half hα1 hk trivial _
      · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
          cases y with
          | vv => exact absurd rfl hne
          | _ => exact a.down.elim
      · intro h; exact absurd (Finset.mem_univ _) h
    have hout : ∑ y, ∑ a : G.Hom (.vw j) y, s.2 (thVW hα_half hα1 hk j) ⟨.vw j, y, a⟩ = 0 :=
      Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦ by
        cases y with
        | vz r =>
          exact th_in_zero_vz hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
            (by simp) (by simp) _ a
        | _ => exact a.down.elim
    linarith
  have hwz : ∀ j, s.2 (thWZ hα_half hα1 hk j) (thWZ hα_half hα1 hk j) = α := fun j ↦ by
    have hc := hs.2.2.2.1 (thWZ hα_half hα1 hk j) (.vw j)
    rw [excessAt_def] at hc
    simp only [CapacitatedDigraph.toAssignment_apply] at hc
    simp only [thWZ_fst, thWZ_snd_fst, reduceCtorEq, ↓reduceIte, zero_sub] at hc
    have hcap1 : α * G.ecap ⟨.vw j, .vz j, ⟨rfl⟩⟩ = α := mul_one α
    change (∑ y, ∑ a : G.Hom y (.vw j), s.2 (thWZ hα_half hα1 hk j) ⟨y, .vw j, a⟩) -
      (∑ y, ∑ a : G.Hom (.vw j) y, s.2 (thWZ hα_half hα1 hk j) ⟨.vw j, y, a⟩) =
      -(α * G.ecap ⟨.vw j, .vz j, ⟨rfl⟩⟩) at hc
    rw [hcap1] at hc
    have hin : ∑ y, ∑ a : G.Hom y (.vw j), s.2 (thWZ hα_half hα1 hk j) ⟨y, .vw j, a⟩ = 0 :=
      Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦ by
        cases y with
        | vv =>
          have hcv := hs.2.2.2.1 (thWZ hα_half hα1 hk j) .vv
          rw [excessAt_def] at hcv
          simp only [CapacitatedDigraph.toAssignment_apply] at hcv
          simp only [thWZ_fst, thWZ_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hcv
          have hin_v : ∑ z, ∑ b : G.Hom z .vv, s.2 (thWZ hα_half hα1 hk j) ⟨z, .vv, b⟩ = 0 :=
            Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun b _ ↦ by
              cases z with
              | vx r =>
                exact th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
                  (by simp) (by simp) _ b
              | vu r =>
                have hcu := hs.2.2.2.1 (thWZ hα_half hα1 hk j) (.vu r)
                rw [excessAt_def] at hcu
                simp only [CapacitatedDigraph.toAssignment_apply] at hcu
                simp only [thWZ_fst, thWZ_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hcu
                have hin_u : ∑ q, ∑ d : G.Hom q (.vu r),
                    s.2 (thWZ hα_half hα1 hk j) ⟨q, .vu r, d⟩ = 0 :=
                  Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun d _ ↦ by
                    cases q with
                    | vx r' =>
                      exact th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r'
                        (by simp) (by simp) _ d
                    | _ => exact d.down.elim
                have hout_u : ∑ q, ∑ d : G.Hom (.vu r) q,
                    s.2 (thWZ hα_half hα1 hk j) ⟨.vu r, q, d⟩ = 0 := by
                  change (∑ q, ∑ d : G.Hom q (.vu r), s.2 (thWZ hα_half hα1 hk j) ⟨q, .vu r, d⟩) -
                    (∑ q, ∑ d : G.Hom (.vu r) q, s.2 (thWZ hα_half hα1 hk j) ⟨.vu r, q, d⟩) = 0
                    at hcu
                  linarith
                have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
                  Finset.sum_nonneg fun d _ ↦ hs.2.2.1 _ _).1 hout_u TightHighVertex.vv
                    (Finset.mem_univ _)
                exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ hs.2.2.1 _ _).1 hu0 b
                  (Finset.mem_univ b)
              | _ => exact b.down.elim
          have hout_v : ∑ z, ∑ b : G.Hom .vv z, s.2 (thWZ hα_half hα1 hk j) ⟨.vv, z, b⟩ = 0 := by
            change (∑ z, ∑ b : G.Hom z .vv, s.2 (thWZ hα_half hα1 hk j) ⟨z, .vv, b⟩) -
              (∑ z, ∑ b : G.Hom .vv z, s.2 (thWZ hα_half hα1 hk j) ⟨.vv, z, b⟩) = 0 at hcv
            linarith
          have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
            Finset.sum_nonneg fun b _ ↦ hs.2.2.1 _ _).1 hout_v (.vw j) (Finset.mem_univ _)
          exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hs.2.2.1 _ _).1 hv0 a
            (Finset.mem_univ a)
        | _ => exact a.down.elim
    have hout : ∑ y, ∑ a : G.Hom (.vw j) y, s.2 (thWZ hα_half hα1 hk j) ⟨.vw j, y, a⟩ =
        s.2 (thWZ hα_half hα1 hk j) (thWZ hα_half hα1 hk j) := by
      rw [Finset.sum_eq_single (.vz j)]
      · exact th_sum_hom_single hα_half hα1 hk rfl _
      · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
          cases y with
          | vz r => exact absurd (congrArg TightHighVertex.vz a.down) hne.symm
          | _ => exact a.down.elim
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  exact ⟨fun i j ↦ ⟨hxy i j, hge_of_dir _ (by change _ = α * 1; rw [mul_one]; exact hxy i j)⟩,
    fun j ↦ ⟨hyz j, hge_of_dir _ (hyz j)⟩,
    fun i ↦ ⟨hxu i, hge_of_dir _ (by change _ = α * 1; rw [mul_one]; exact hxu i)⟩,
    fun i ↦ ⟨huv i, hge_of_dir _ (by change _ = α * 1; rw [mul_one]; exact huv i)⟩,
    fun j ↦ ⟨hvw j, hge_of_dir _ (by change _ = α * 1; rw [mul_one]; exact hvw j)⟩,
    fun j ↦ ⟨hwz j, hge_of_dir _ (by change _ = α * 1; rw [mul_one]; exact hwz j)⟩⟩

/-- In EVERY LP-optimal solution on `tightHighGraph`, every `x_i → z_j` edge carries at least `ε`
units of direct flow, hence `x*(x_i, z_j) > 0` and `|roundedEdges x*| ≥ 2k^2 + 5k`. -/
private theorem tightHigh_xz_pos_and_round_ge {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) {s : (tightHighGraph hα_half hα1 hk).LPState}
    (hs : (tightHighGraph hα_half hα1 hk).IsLPOptimal α s) :
    (∀ i j : Fin k, tightHighEps α k ≤ s.2 (thXZ hα_half hα1 hk i j) (thXZ hα_half hα1 hk i j) ∧
      0 < s.1 (thXZ hα_half hα1 hk i j)) ∧
    2 * k * k + 5 * k ≤ ((tightHighGraph hα_half hα1 hk).roundedEdges s.1).card := by
  classical
  obtain ⟨hα0, h1α, hε0, _, _, _, _, _, hcxz_lt_cv, _, hLuw_nn, _⟩ :=
    tightHighParams_spec hα_half hα1 hk
  have hcv0 : 0 < tightHighCv α := div_pos hα0 h1α
  obtain ⟨hlam_nn, hpot, _, hx₀_feas, hobj_eq⟩ := tightHigh_primal_dual hα_half hα1 hk
  let G := tightHighGraph hα_half hα1 hk
  let lam := tightHighLam hα_half hα1 hk
  let φ := tightHighPhi hα_half hα1 hk
  have hdual_le := (G.lp_potential_duality lam hlam_nn φ hpot hs.1).1
  have hobj_s : G.lpObj s.1 =
      ∑ c : G.Edge, (α * G.ecap c) * (φ c c.2.1 - φ c c.1) - ∑ e : G.Edge, lam e * G.ecap e :=
    le_antisymm (hobj_eq ▸ hs.2 _ hx₀_feas) hdual_le
  have hcs := (G.lp_potential_duality lam hlam_nn φ hpot hs.1).2 hobj_s
  have hmd := tightHigh_med_direct hα_half hα1 hk hs.1
  have hxz_pos : ∀ i j : Fin k,
      tightHighEps α k ≤ s.2 (thXZ hα_half hα1 hk i j) (thXZ hα_half hα1 hk i j) ∧
      0 < s.1 (thXZ hα_half hα1 hk i j) := by
    intro i j
    have hfz0 : s.2 (thXZ hα_half hα1 hk i j) (thVZ hα_half hα1 hk j) = 0 := by
      have h0 := hcs.2.2 (thXZ hα_half hα1 hk i j) (thVZ hα_half hα1 hk j)
      have hw : (G.ecap (thVZ hα_half hα1 hk j))⁻¹ + lam (thVZ hα_half hα1 hk j) -
          (φ (thXZ hα_half hα1 hk i j) (thVZ hα_half hα1 hk j).2.1 -
           φ (thXZ hα_half hα1 hk i j) (thVZ hα_half hα1 hk j).1) =
          2 * tightHighCv α - tightHighCxz α k := by
        rw [tightHigh_cap_inv]
        dsimp only [φ, lam]
        simp only [thVZ_fst, thVZ_snd_fst]
        rw [tightHighPhi_xz_vz, tightHighPhi_xz_vv, tightHighLam_vz]
        ring
      rw [hw] at h0
      exact (mul_eq_zero.1 h0).resolve_left (by linarith)
    have hfw0 : s.2 (thXZ hα_half hα1 hk i j) (thWZ hα_half hα1 hk j) = 0 := by
      have h0 := hcs.2.2 (thXZ hα_half hα1 hk i j) (thWZ hα_half hα1 hk j)
      have hw : (G.ecap (thWZ hα_half hα1 hk j))⁻¹ + lam (thWZ hα_half hα1 hk j) -
          (φ (thXZ hα_half hα1 hk i j) (thWZ hα_half hα1 hk j).2.1 -
           φ (thXZ hα_half hα1 hk i j) (thWZ hα_half hα1 hk j).1) =
          2 * (1 + tightHighLuw α) + tightHighCv α - tightHighCxz α k := by
        rw [tightHigh_cap_inv]
        dsimp only [φ, lam]
        simp only [thWZ_fst, thWZ_snd_fst]
        rw [tightHighPhi_xz_vz, tightHighPhi_xz_vw, tightHighLam_wz]
        ring
      rw [hw] at h0
      exact (mul_eq_zero.1 h0).resolve_left (by linarith)
    have hy_eq : s.2 (thXZ hα_half hα1 hk i j) (thYZ hα_half hα1 hk j) =
        s.2 (thXZ hα_half hα1 hk i j) (thXY hα_half hα1 hk i j) := by
      have hc := hs.1.2.2.2.1 (thXZ hα_half hα1 hk i j) (.vy j)
      rw [excessAt_def] at hc
      simp only [CapacitatedDigraph.toAssignment_apply] at hc
      simp only [thXZ_fst, thXZ_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hc
      have hin : ∑ y, ∑ a : G.Hom y (.vy j), s.2 (thXZ hα_half hα1 hk i j) ⟨y, .vy j, a⟩ =
          s.2 (thXZ hα_half hα1 hk i j) (thXY hα_half hα1 hk i j) := by
        rw [Finset.sum_eq_single (.vx i)]
        · exact th_sum_hom_single hα_half hα1 hk trivial _
        · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
            cases y with
            | vx r =>
              exact th_out_zero_vx hα_half hα1 hk (hs.1.2.2.1 _) (hs.1.2.2.2.1 _) r
                (by simpa using hne) (by simp) _ a
            | _ => exact a.down.elim
        · intro h; exact absurd (Finset.mem_univ _) h
      have hout : ∑ y, ∑ a : G.Hom (.vy j) y, s.2 (thXZ hα_half hα1 hk i j) ⟨.vy j, y, a⟩ =
          s.2 (thXZ hα_half hα1 hk i j) (thYZ hα_half hα1 hk j) := by
        rw [Finset.sum_eq_single (.vz j)]
        · exact th_sum_hom_single hα_half hα1 hk rfl _
        · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
            cases y with
            | vz r => exact absurd (congrArg TightHighVertex.vz a.down) hne.symm
            | _ => exact a.down.elim
        · intro h; exact absurd (Finset.mem_univ _) h
      change (∑ y, ∑ a : G.Hom y (.vy j), s.2 (thXZ hα_half hα1 hk i j) ⟨y, .vy j, a⟩) -
        (∑ y, ∑ a : G.Hom (.vy j) y, s.2 (thXZ hα_half hα1 hk i j) ⟨.vy j, y, a⟩) = 0 at hc
      linarith
    have hxy_le : s.2 (thXZ hα_half hα1 hk i j) (thXY hα_half hα1 hk i j) ≤ 1 - α := by
      have hdir := (hmd.1 i j).1
      have hcap := hs.1.2.2.2.2 (thXY hα_half hα1 hk i j)
      have hx1 := hs.1.2.1 (thXY hα_half hα1 hk i j)
      have hne : thXY hα_half hα1 hk i j ≠ thXZ hα_half hα1 hk i j := by
        rw [ne_eq, th_edge_eq_iff]; simp
      have h2 : s.2 (thXY hα_half hα1 hk i j) (thXY hα_half hα1 hk i j) +
          s.2 (thXZ hα_half hα1 hk i j) (thXY hα_half hα1 hk i j) ≤
          ∑ c : G.Edge, s.2 c (thXY hα_half hα1 hk i j) := by
        have hp := Finset.sum_le_univ_sum_of_nonneg
          (f := fun c : G.Edge ↦ s.2 c (thXY hα_half hα1 hk i j))
          (s := {thXY hα_half hα1 hk i j, thXZ hα_half hα1 hk i j})
          fun c ↦ hs.1.2.2.1 c (thXY hα_half hα1 hk i j)
        rwa [Finset.sum_pair hne] at hp
      have hcap1 : G.ecap (thXY hα_half hα1 hk i j) = 1 := rfl
      rw [hcap1, mul_one] at hcap; linarith
    have hz_cons := hs.1.2.2.2.1 (thXZ hα_half hα1 hk i j) (.vz j)
    rw [excessAt_def] at hz_cons
    simp only [CapacitatedDigraph.toAssignment_apply] at hz_cons
    simp only [thXZ_fst, thXZ_snd_fst, reduceCtorEq, ↓reduceIte, sub_zero] at hz_cons
    have hcap_xz : α * G.ecap ⟨.vx i, .vz j, ⟨trivial⟩⟩ = 1 - α + tightHighEps α k := by
      change α * ((1 - α + tightHighEps α k) / α) = _; field_simp [hα0.ne']
    change (∑ y, ∑ a : G.Hom y (.vz j), s.2 (thXZ hα_half hα1 hk i j) ⟨y, .vz j, a⟩) -
      (∑ y, ∑ a : G.Hom (.vz j) y, s.2 (thXZ hα_half hα1 hk i j) ⟨.vz j, y, a⟩) =
      α * G.ecap ⟨.vx i, .vz j, ⟨trivial⟩⟩ at hz_cons
    rw [hcap_xz] at hz_cons
    have hout_z : ∑ y, ∑ a : G.Hom (.vz j) y, s.2 (thXZ hα_half hα1 hk i j) ⟨.vz j, y, a⟩ = 0 :=
      Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦
        by cases y <;> exact a.down.elim
    have hin_z : ∑ y, ∑ a : G.Hom y (.vz j), s.2 (thXZ hα_half hα1 hk i j) ⟨y, .vz j, a⟩ =
        s.2 (thXZ hα_half hα1 hk i j) (thXZ hα_half hα1 hk i j) +
        s.2 (thXZ hα_half hα1 hk i j) (thYZ hα_half hα1 hk j) := by
      rw [tightHigh_sum_vertex]
      have hx_s : ∑ r, ∑ a : G.Hom (.vx r) (.vz j),
            s.2 (thXZ hα_half hα1 hk i j) ⟨.vx r, .vz j, a⟩ =
          s.2 (thXZ hα_half hα1 hk i j) (thXZ hα_half hα1 hk i j) := by
        rw [Finset.sum_eq_single i]
        · exact th_sum_hom_single hα_half hα1 hk trivial _
        · intro r _ hne; exact Finset.sum_eq_zero fun a _ ↦
            th_out_zero_vx hα_half hα1 hk (hs.1.2.2.1 _) (hs.1.2.2.2.1 _) r
              (by simp [hne]) (by simp) _ a
        · intro h; exact absurd (Finset.mem_univ i) h
      have hy_s : ∑ r, ∑ a : G.Hom (.vy r) (.vz j),
            s.2 (thXZ hα_half hα1 hk i j) ⟨.vy r, .vz j, a⟩ =
          s.2 (thXZ hα_half hα1 hk i j) (thYZ hα_half hα1 hk j) := by
        rw [Finset.sum_eq_single j]
        · exact th_sum_hom_single hα_half hα1 hk rfl _
        · intro r _ hne; exact Finset.sum_eq_zero fun a _ ↦ absurd a.down hne
        · intro h; exact absurd (Finset.mem_univ j) h
      have hz_s : ∑ r, ∑ a : G.Hom (.vz r) (.vz j),
            s.2 (thXZ hα_half hα1 hk i j) ⟨.vz r, .vz j, a⟩ = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun a _ ↦
          a.down.elim
      have hu_s : ∑ r, ∑ a : G.Hom (.vu r) (.vz j),
            s.2 (thXZ hα_half hα1 hk i j) ⟨.vu r, .vz j, a⟩ = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun a _ ↦
          a.down.elim
      have hw_s : ∑ r, ∑ a : G.Hom (.vw r) (.vz j),
            s.2 (thXZ hα_half hα1 hk i j) ⟨.vw r, .vz j, a⟩ = 0 := by
        rw [Finset.sum_eq_single j]
        · rw [th_sum_hom_single hα_half hα1 hk rfl]; exact hfw0
        · intro r _ hne; exact Finset.sum_eq_zero fun a _ ↦ absurd a.down hne
        · intro h; exact absurd (Finset.mem_univ j) h
      have hv_s : ∑ a : G.Hom .vv (.vz j), s.2 (thXZ hα_half hα1 hk i j) ⟨.vv, .vz j, a⟩ = 0 := by
        rw [th_sum_hom_single hα_half hα1 hk trivial]; exact hfz0
      rw [hx_s, hy_s, hz_s, hu_s, hw_s, hv_s]; ring
    have hge_ε : tightHighEps α k ≤ s.2 (thXZ hα_half hα1 hk i j) (thXZ hα_half hα1 hk i j) := by
      linarith
    have hx_pos : 0 < s.1 (thXZ hα_half hα1 hk i j) := by
      have hle : tightHighEps α k ≤
          s.1 (thXZ hα_half hα1 hk i j) * G.ecap (thXZ hα_half hα1 hk i j) :=
        hge_ε.trans ((Finset.single_le_sum (fun c _ ↦ hs.1.2.2.1 c _) (Finset.mem_univ _)).trans
          (hs.1.2.2.2.2 _))
      exact pos_of_mul_pos_left (lt_of_lt_of_le hε0 hle) (G.ecap_pos _).le
    exact ⟨hge_ε, hx_pos⟩
  refine ⟨hxz_pos, ?_⟩
  let E_must : Finset G.Edge := Finset.univ.filter fun e : G.Edge ↦
    match e.1, e.2.1 with
    | .vx _, .vv => False
    | .vv, .vz _ => False
    | _, _ => True
  have hsub : E_must ⊆ G.roundedEdges s.1 := by
    rintro ⟨u, v, ⟨hadj⟩⟩ he
    rw [CapacitatedDigraph.mem_roundedEdges]
    simp only [E_must, Finset.mem_filter, Finset.mem_univ, true_and] at he
    match u, v, hadj with
    | .vx i, .vy j, _ => exact lt_of_lt_of_le hα0 (hmd.1 i j).2
    | .vx i, .vz j, _ => exact (hxz_pos i j).2
    | .vx i, .vu _, rfl => exact lt_of_lt_of_le hα0 (hmd.2.2.1 i).2
    | .vx _, .vv, _ => exact False.elim he
    | .vy j, .vz _, rfl => exact lt_of_lt_of_le hα0 (hmd.2.1 j).2
    | .vu i, .vv, _ => exact lt_of_lt_of_le hα0 (hmd.2.2.2.1 i).2
    | .vw j, .vz _, rfl => exact lt_of_lt_of_le hα0 (hmd.2.2.2.2.2 j).2
    | .vv, .vz _, _ => exact False.elim he
    | .vv, .vw j, _ => exact lt_of_lt_of_le hα0 (hmd.2.2.2.2.1 j).2
  have hcard_must : E_must.card = 2 * k * k + 5 * k := by
    have hsum1 : (E_must.card : K) = ∑ e : G.Edge, if e ∈ E_must then (1 : K) else 0 := by
      simp
    rw [tightHigh_sum_edge] at hsum1
    have hval : (E_must.card : K) = 2 * (k : K) * (k : K) + 5 * (k : K) := by
      simp [E_must, nsmul_eq_mul] at hsum1
      linarith
    exact Nat.cast_injective (show (E_must.card : K) = ((2 * k * k + 5 * k : ℕ) : K) by
      push_cast; exact hval)
  exact hcard_must ▸ Finset.card_le_card hsub

/-! ### Part 4: Boundary Uniqueness and Extremality of `(x₀, f₀)` -/

/-- Any LP-optimal solution `s` on `tightHighGraph` achieving the boundary condition
`s.1 (e_xu i) = α` and `s.1 (e_vw j) = α` when `c_v ≤ 2` must coincide with
`(tightHighPrimalX, tightHighPrimalF)`. -/
private theorem tightHigh_uniq_of_boundary {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) {s : (tightHighGraph hα_half hα1 hk).LPState}
    (hs : (tightHighGraph hα_half hα1 hk).LPFeasible α s)
    (hobj : (tightHighGraph hα_half hα1 hk).lpObj s.1 =
      (tightHighGraph hα_half hα1 hk).lpObj (tightHighPrimalX hα_half hα1 hk))
    (hbd : tightHighCv α ≤ 2 →
      (∀ i, s.1 (thXU hα_half hα1 hk i) = α) ∧ (∀ j, s.1 (thVW hα_half hα1 hk j) = α)) :
    s.1 = tightHighPrimalX hα_half hα1 hk ∧ s.2 = tightHighPrimalF hα_half hα1 hk := by
  obtain ⟨hα0, _, _, _, _, _, hdenom_pos, _, _, hLxy0, hLuw_nn, _⟩ :=
    tightHighParams_spec hα_half hα1 hk
  obtain ⟨hlam_nn, hpot, hφ_diag, hx₀_feas, hobj_eq⟩ := tightHigh_primal_dual hα_half hα1 hk
  let G := tightHighGraph hα_half hα1 hk
  let lam := tightHighLam hα_half hα1 hk
  let φ := tightHighPhi hα_half hα1 hk
  let x₀ := tightHighPrimalX hα_half hα1 hk
  let f₀ := tightHighPrimalF hα_half hα1 hk
  have hEdge_ext := @tightHigh_edge_ext K _ _ _ α hα_half hα1 k hk
  have hopt_s : G.IsLPOptimal α s :=
    ⟨hs, fun s' hs' ↦ (hobj.trans hobj_eq).symm ▸ (G.lp_potential_duality lam hlam_nn φ hpot hs').1⟩
  have hcs := (G.lp_potential_duality lam hlam_nn φ hpot hs).2 (hobj.trans hobj_eq)
  have hmd := tightHigh_med_direct hα_half hα1 hk hs
  have hw_pos : ∀ b : G.Edge, 0 < (G.ecap b)⁻¹ + lam b := fun b ↦
    add_pos_of_pos_of_nonneg (inv_pos.2 (G.ecap_pos b)) (hlam_nn b)
  have hcost_eq : ∀ c : G.Edge,
      ∑ a : G.Edge, ((G.ecap a)⁻¹ + lam a) * s.2 c a =
        (α * G.ecap c) * ((G.ecap c)⁻¹ + lam c) := fun c ↦ by
    have hterm : ∀ a : G.Edge, ((G.ecap a)⁻¹ + lam a) * s.2 c a =
        (φ c a.2.1 - φ c a.1) * s.2 c a := fun a ↦ by have := hcs.2.2 c a; linarith
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a,
      G.sum_potential_diff_mul_flow (hs.2.2.2.1 c) (φ c), hφ_diag c]
  have hmed_flow : ∀ c : G.Edge, s.2 c c = α * G.ecap c →
      s.2 c = CapacitatedDigraph.singleEdgeFlow c (α * G.ecap c) := fun c hcc ↦ by
    ext a; simp only [CapacitatedDigraph.singleEdgeFlow_eq_ite]
    by_cases hac : a = c
    · subst hac; simp [hcc]
    · simp only [hac, ↓reduceIte]
      have hsum0 : ∑ b ∈ Finset.univ.erase c, ((G.ecap b)⁻¹ + lam b) * s.2 c b = 0 := by
        have hsp := Finset.add_sum_erase Finset.univ
          (fun b ↦ ((G.ecap b)⁻¹ + lam b) * s.2 c b) (Finset.mem_univ c)
        rw [hcost_eq c, hcc] at hsp; linarith
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (hw_pos b).le (hs.2.2.1 c b)).1 hsum0 a
          (Finset.mem_erase.2 ⟨hac, Finset.mem_univ a⟩)
      exact (mul_eq_zero.1 h0).resolve_left (hw_pos a).ne'
  have hf_xy : ∀ i j, s.2 (thXY hα_half hα1 hk i j) = f₀ (thXY hα_half hα1 hk i j) := fun i j ↦
    hmed_flow _ (by change _ = α * 1; rw [mul_one]; exact (hmd.1 i j).1)
  have hf_yz : ∀ j, s.2 (thYZ hα_half hα1 hk j) = f₀ (thYZ hα_half hα1 hk j) := fun j ↦
    hmed_flow _ (hmd.2.1 j).1
  have hf_xu : ∀ i, s.2 (thXU hα_half hα1 hk i) = f₀ (thXU hα_half hα1 hk i) := fun i ↦
    hmed_flow _ (by change _ = α * 1; rw [mul_one]; exact (hmd.2.2.1 i).1)
  have hf_uv : ∀ i, s.2 (thUV hα_half hα1 hk i) = f₀ (thUV hα_half hα1 hk i) := fun i ↦
    hmed_flow _ (by change _ = α * 1; rw [mul_one]; exact (hmd.2.2.2.1 i).1)
  have hf_vw : ∀ j, s.2 (thVW hα_half hα1 hk j) = f₀ (thVW hα_half hα1 hk j) := fun j ↦
    hmed_flow _ (by change _ = α * 1; rw [mul_one]; exact (hmd.2.2.2.2.1 j).1)
  have hf_wz : ∀ j, s.2 (thWZ hα_half hα1 hk j) = f₀ (thWZ hα_half hα1 hk j) := fun j ↦
    hmed_flow _ (by change _ = α * 1; rw [mul_one]; exact (hmd.2.2.2.2.2 j).1)
  have hx_xy : ∀ i j, s.1 (thXY hα_half hα1 hk i j) = 1 := fun i j ↦ by
    have h0 := hcs.2.1 (thXY hα_half hα1 hk i j)
    have hlam_xy : lam (thXY hα_half hα1 hk i j) = tightHighLxy α k := rfl
    rw [hlam_xy] at h0
    have h1 := (mul_eq_zero.1 h0).resolve_left hLxy0.ne'; linarith
  have hf_xv_xy : ∀ i i' j', s.2 (thXV hα_half hα1 hk i) (thXY hα_half hα1 hk i' j') = 0 := by
    intro i i' j'
    have hcy := hs.2.2.2.1 (thXV hα_half hα1 hk i) (.vy j')
    rw [excessAt_def] at hcy
    simp only [CapacitatedDigraph.toAssignment_apply] at hcy
    simp only [thXV_fst, thXV_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hcy
    have hout_y : ∑ w, ∑ a : G.Hom (.vy j') w, s.2 (thXV hα_half hα1 hk i) ⟨.vy j', w, a⟩ = 0 :=
      Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun a _ ↦ by
        cases w with
        | vz r =>
          exact th_in_zero_vz hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
            (by simp) (by simp) _ a
        | _ => exact a.down.elim
    have hin_y : ∑ w, ∑ a : G.Hom w (.vy j'), s.2 (thXV hα_half hα1 hk i) ⟨w, .vy j', a⟩ = 0 := by
      change (∑ w, ∑ a : G.Hom w (.vy j'), s.2 (thXV hα_half hα1 hk i) ⟨w, .vy j', a⟩) -
        (∑ w, ∑ a : G.Hom (.vy j') w, s.2 (thXV hα_half hα1 hk i) ⟨.vy j', w, a⟩) = 0 at hcy
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      Finset.sum_nonneg fun a _ ↦ hs.2.2.1 _ _).1 hin_y (.vx i') (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hs.2.2.1 _ _).1 h0 ⟨trivial⟩
      (Finset.mem_univ _)
  have hf_xz : ∀ i j, s.2 (thXZ hα_half hα1 hk i j) = f₀ (thXZ hα_half hα1 hk i j) := fun i j ↦ by
    have ht := hcs.1 (thXY hα_half hα1 hk i j)
    rw [hx_xy i j, show G.ecap (thXY hα_half hα1 hk i j) = 1 from rfl, mul_one, tightHigh_sum_edge]
      at ht
    have hxy_sum : ∑ i', ∑ j', s.2 (thXY hα_half hα1 hk i' j') (thXY hα_half hα1 hk i j) = α := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · exact (hmd.1 i j).1
        · intro j' _ hne; rw [hf_xy]; dsimp only [f₀]
          rw [tightHighPrimalF_xy]; simp [th_edge_eq_iff, hne.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hne; exact Finset.sum_eq_zero fun j' _ ↦ by
          rw [hf_xy]; dsimp only [f₀]
          rw [tightHighPrimalF_xy]; simp [th_edge_eq_iff, hne.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hxz_sum : ∑ i', ∑ j', s.2 (thXZ hα_half hα1 hk i' j') (thXY hα_half hα1 hk i j) =
        s.2 (thXZ hα_half hα1 hk i j) (thXY hα_half hα1 hk i j) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · intro j' _ hne
          have hcy := hs.2.2.2.1 (thXZ hα_half hα1 hk i j') (.vy j)
          rw [excessAt_def] at hcy
          simp only [CapacitatedDigraph.toAssignment_apply] at hcy
          simp only [thXZ_fst, thXZ_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hcy
          have hout_y : ∑ w, ∑ a : G.Hom (.vy j) w,
              s.2 (thXZ hα_half hα1 hk i j') ⟨.vy j, w, a⟩ = 0 :=
            Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun a _ ↦ by
              cases w with
              | vz r =>
                have hr : r = j := a.down.symm; subst hr
                exact th_in_zero_vz hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
                  (by simp) (by simp [hne.symm]) _ a
              | _ => exact a.down.elim
          have hin_y : ∑ w, ∑ a : G.Hom w (.vy j),
              s.2 (thXZ hα_half hα1 hk i j') ⟨w, .vy j, a⟩ = 0 := by
            change (∑ w, ∑ a : G.Hom w (.vy j), s.2 (thXZ hα_half hα1 hk i j') ⟨w, .vy j, a⟩) -
              (∑ w, ∑ a : G.Hom (.vy j) w, s.2 (thXZ hα_half hα1 hk i j') ⟨.vy j, w, a⟩) = 0 at hcy
            linarith
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
            Finset.sum_nonneg fun a _ ↦ hs.2.2.1 _ _).1 hin_y (.vx i) (Finset.mem_univ _)
          exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hs.2.2.1 _ _).1 h0 ⟨trivial⟩
            (Finset.mem_univ _)
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hne; exact Finset.sum_eq_zero fun j' _ ↦
          th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) i
            (by simp [hne.symm]) (by simp) _ ⟨trivial⟩
      · intro h; exact absurd (Finset.mem_univ i) h
    have h0_xu : ∑ r, s.2 (thXU hα_half hα1 hk r) (thXY hα_half hα1 hk i j) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [hf_xu]; dsimp only [f₀]; rw [tightHighPrimalF_xu]; simp [th_edge_eq_iff]
    have h0_uv : ∑ r, s.2 (thUV hα_half hα1 hk r) (thXY hα_half hα1 hk i j) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [hf_uv]; dsimp only [f₀]; rw [tightHighPrimalF_uv]; simp [th_edge_eq_iff]
    have h0_vw : ∑ r, s.2 (thVW hα_half hα1 hk r) (thXY hα_half hα1 hk i j) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [hf_vw]; dsimp only [f₀]; rw [tightHighPrimalF_vw]; simp [th_edge_eq_iff]
    have h0_wz : ∑ r, s.2 (thWZ hα_half hα1 hk r) (thXY hα_half hα1 hk i j) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [hf_wz]; dsimp only [f₀]; rw [tightHighPrimalF_wz]; simp [th_edge_eq_iff]
    have h0_yz : ∑ r, s.2 (thYZ hα_half hα1 hk r) (thXY hα_half hα1 hk i j) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [hf_yz]; dsimp only [f₀]; rw [tightHighPrimalF_yz]; simp [th_edge_eq_iff]
    have h0_xv : ∑ r, s.2 (thXV hα_half hα1 hk r) (thXY hα_half hα1 hk i j) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hf_xv_xy r i j
    have h0_vz : ∑ r, s.2 (thVZ hα_half hα1 hk r) (thXY hα_half hα1 hk i j) = 0 :=
      Finset.sum_eq_zero fun r _ ↦
        th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) i
          (by simp) (by simp) _ ⟨trivial⟩
    rw [hxy_sum, hxz_sum, h0_xu, h0_uv, h0_vw, h0_wz, h0_yz, h0_xv, h0_vz] at ht
    have hval_xy : s.2 (thXZ hα_half hα1 hk i j) (thXY hα_half hα1 hk i j) = 1 - α := by linarith
    have hval_yz : s.2 (thXZ hα_half hα1 hk i j) (thYZ hα_half hα1 hk j) = 1 - α := by
      have hcy := hs.2.2.2.1 (thXZ hα_half hα1 hk i j) (.vy j)
      rw [excessAt_def] at hcy
      simp only [CapacitatedDigraph.toAssignment_apply] at hcy
      simp only [thXZ_fst, thXZ_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hcy
      have hin : ∑ y, ∑ a : G.Hom y (.vy j),
          s.2 (thXZ hα_half hα1 hk i j) ⟨y, .vy j, a⟩ = 1 - α := by
        rw [Finset.sum_eq_single (.vx i)]
        · rw [th_sum_hom_single hα_half hα1 hk trivial]; exact hval_xy
        · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
            cases y with
            | vx r =>
              exact th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
                (by simpa using hne) (by simp) _ a
            | _ => exact a.down.elim
        · intro h; exact absurd (Finset.mem_univ _) h
      have hout : ∑ y, ∑ a : G.Hom (.vy j) y, s.2 (thXZ hα_half hα1 hk i j) ⟨.vy j, y, a⟩ =
          s.2 (thXZ hα_half hα1 hk i j) (thYZ hα_half hα1 hk j) := by
        rw [Finset.sum_eq_single (.vz j)]
        · exact th_sum_hom_single hα_half hα1 hk rfl _
        · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
            cases y with
            | vz r => exact absurd (congrArg TightHighVertex.vz a.down) hne.symm
            | _ => exact a.down.elim
        · intro h; exact absurd (Finset.mem_univ _) h
      change (∑ y, ∑ a : G.Hom y (.vy j), s.2 (thXZ hα_half hα1 hk i j) ⟨y, .vy j, a⟩) -
        (∑ y, ∑ a : G.Hom (.vy j) y, s.2 (thXZ hα_half hα1 hk i j) ⟨.vy j, y, a⟩) = 0 at hcy
      linarith
    have hge_ε := ((tightHigh_xz_pos_and_round_ge hα_half hα1 hk hopt_s).1 i j).1
    have hcost_xz : ∑ a : G.Edge, ((G.ecap a)⁻¹ + lam a) * s.2 (thXZ hα_half hα1 hk i j) a =
        (1 - α + tightHighEps α k) * tightHighCxz α k := by
      rw [hcost_eq (thXZ hα_half hα1 hk i j), tightHigh_cap_inv]
      have hcap_xz : α * G.ecap (thXZ hα_half hα1 hk i j) = 1 - α + tightHighEps α k := by
        change α * ((1 - α + tightHighEps α k) / α) = _; field_simp [hα0.ne']
      rw [hcap_xz]; dsimp only [lam]; simp only [thXZ_fst, thXZ_snd_fst]
      rw [tightHighLam_xz]; ring
    let S3 : Finset G.Edge :=
      {thXY hα_half hα1 hk i j, thYZ hα_half hα1 hk j, thXZ hα_half hα1 hk i j}
    have hne12 : thXY hα_half hα1 hk i j ≠ thYZ hα_half hα1 hk j := by
      rw [ne_eq, th_edge_eq_iff]; simp
    have hne13 : thXY hα_half hα1 hk i j ≠ thXZ hα_half hα1 hk i j := by
      rw [ne_eq, th_edge_eq_iff]; simp
    have hne23 : thYZ hα_half hα1 hk j ≠ thXZ hα_half hα1 hk i j := by
      rw [ne_eq, th_edge_eq_iff]; simp
    have hS3 : ∑ a ∈ S3, ((G.ecap a)⁻¹ + lam a) * s.2 (thXZ hα_half hα1 hk i j) a =
        (1 - α) * tightHighCxz α k +
        tightHighCxz α k * s.2 (thXZ hα_half hα1 hk i j) (thXZ hα_half hα1 hk i j) := by
      have hnot1 : thXY hα_half hα1 hk i j ∉
          ({thYZ hα_half hα1 hk j, thXZ hα_half hα1 hk i j} : Finset G.Edge) := by
        simp [hne12, hne13]
      have hnot2 : thYZ hα_half hα1 hk j ∉ ({thXZ hα_half hα1 hk i j} : Finset G.Edge) := by
        simp [hne23]
      dsimp only [S3]
      rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
        tightHigh_cap_inv, tightHigh_cap_inv, tightHigh_cap_inv, hval_xy, hval_yz]
      dsimp only [lam]
      rw [tightHighLam_xy, tightHighLam_yz, tightHighLam_xz]
      simp only [thXY_fst, thXY_snd_fst, thYZ_fst, thYZ_snd_fst, thXZ_fst, thXZ_snd_fst]
      rw [← tightHighLxy_add_inv_B α k]; ring
    have hsp := Finset.sum_add_sum_compl S3
      (fun a ↦ ((G.ecap a)⁻¹ + lam a) * s.2 (thXZ hα_half hα1 hk i j) a)
    rw [hcost_xz, hS3] at hsp
    have hcompl_nn : 0 ≤ ∑ a ∈ S3ᶜ,
        ((G.ecap a)⁻¹ + lam a) * s.2 (thXZ hα_half hα1 hk i j) a :=
      Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw_pos b).le (hs.2.2.1 _ b)
    have hcxz_pos : 0 < tightHighCxz α k := div_pos hα0 hdenom_pos
    have hmul_le : tightHighCxz α k * tightHighEps α k ≤
        tightHighCxz α k * s.2 (thXZ hα_half hα1 hk i j) (thXZ hα_half hα1 hk i j) :=
      mul_le_mul_of_nonneg_left hge_ε hcxz_pos.le
    have hsplit_rhs : (1 - α + tightHighEps α k) * tightHighCxz α k =
        (1 - α) * tightHighCxz α k + tightHighCxz α k * tightHighEps α k := by ring
    rw [hsplit_rhs] at hsp
    have hval_xz : s.2 (thXZ hα_half hα1 hk i j) (thXZ hα_half hα1 hk i j) = tightHighEps α k :=
      mul_left_cancel₀ hcxz_pos.ne' (by linarith)
    have hcompl0 : ∑ a ∈ S3ᶜ,
        ((G.ecap a)⁻¹ + lam a) * s.2 (thXZ hα_half hα1 hk i j) a = 0 := by
      rw [hval_xz] at hsp; linarith
    ext a
    have hf0_eq : f₀ (thXZ hα_half hα1 hk i j) a =
        (CapacitatedDigraph.singleEdgeFlow (thXY hα_half hα1 hk i j) (1 - α) a +
          CapacitatedDigraph.singleEdgeFlow (thYZ hα_half hα1 hk j) (1 - α) a) +
        CapacitatedDigraph.singleEdgeFlow (thXZ hα_half hα1 hk i j) (tightHighEps α k) a := rfl
    rw [hf0_eq]; simp only [CapacitatedDigraph.singleEdgeFlow_eq_ite]
    by_cases ha1 : a = thXY hα_half hα1 hk i j
    · subst ha1; simp [hval_xy, hne12, hne13]
    · by_cases ha2 : a = thYZ hα_half hα1 hk j
      · subst ha2; simp [hval_yz, hne12.symm, hne23]
      · by_cases ha3 : a = thXZ hα_half hα1 hk i j
        · subst ha3; simp [hval_xz, hne13.symm, hne23.symm]
        · simp only [ha1, ha2, ha3, ↓reduceIte, add_zero]
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
            mul_nonneg (hw_pos b).le (hs.2.2.1 _ b)).1 hcompl0 a (by simp [S3, ha1, ha2, ha3])
          exact (mul_eq_zero.1 h0).resolve_left (hw_pos a).ne'
  have hf_xv : ∀ i, s.2 (thXV hα_half hα1 hk i) = f₀ (thXV hα_half hα1 hk i) := fun i ↦ by
    have hxv_xu : s.2 (thXV hα_half hα1 hk i) (thXU hα_half hα1 hk i) =
        if tightHighCv α ≤ 2 then 0 else 1 - α := by
      have ht := hcs.1 (thXU hα_half hα1 hk i)
      rw [show G.ecap (thXU hα_half hα1 hk i) = 1 from rfl, mul_one, tightHigh_sum_edge] at ht
      have h0_xy : ∑ i', ∑ j', s.2 (thXY hα_half hα1 hk i' j') (thXU hα_half hα1 hk i) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [hf_xy]; dsimp only [f₀]; rw [tightHighPrimalF_xy]; simp [th_edge_eq_iff]
      have h0_xz : ∑ i', ∑ j', s.2 (thXZ hα_half hα1 hk i' j') (thXU hα_half hα1 hk i) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [hf_xz]; dsimp only [f₀]; rw [tightHighPrimalF_xz]; simp [th_edge_eq_iff]
      have h1_xu : ∑ r, s.2 (thXU hα_half hα1 hk r) (thXU hα_half hα1 hk i) = α := by
        rw [Finset.sum_eq_single i]
        · exact (hmd.2.2.1 i).1
        · intro r _ hne; rw [hf_xu]; dsimp only [f₀]
          rw [tightHighPrimalF_xu]; simp [th_edge_eq_iff, hne.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      have h0_uv : ∑ r, s.2 (thUV hα_half hα1 hk r) (thXU hα_half hα1 hk i) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [hf_uv]; dsimp only [f₀]; rw [tightHighPrimalF_uv]; simp [th_edge_eq_iff]
      have h0_vw : ∑ r, s.2 (thVW hα_half hα1 hk r) (thXU hα_half hα1 hk i) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [hf_vw]; dsimp only [f₀]; rw [tightHighPrimalF_vw]; simp [th_edge_eq_iff]
      have h0_wz : ∑ r, s.2 (thWZ hα_half hα1 hk r) (thXU hα_half hα1 hk i) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [hf_wz]; dsimp only [f₀]; rw [tightHighPrimalF_wz]; simp [th_edge_eq_iff]
      have h0_yz : ∑ r, s.2 (thYZ hα_half hα1 hk r) (thXU hα_half hα1 hk i) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [hf_yz]; dsimp only [f₀]; rw [tightHighPrimalF_yz]; simp [th_edge_eq_iff]
      have h0_vz : ∑ r, s.2 (thVZ hα_half hα1 hk r) (thXU hα_half hα1 hk i) = 0 :=
        Finset.sum_eq_zero fun r _ ↦
          th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) i
            (by simp) (by simp) _ ⟨rfl⟩
      have h1_xv : ∑ r, s.2 (thXV hα_half hα1 hk r) (thXU hα_half hα1 hk i) =
          s.2 (thXV hα_half hα1 hk i) (thXU hα_half hα1 hk i) := by
        rw [Finset.sum_eq_single i]
        · intro r _ hne
          exact th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) i
            (by simp [hne.symm]) (by simp) _ ⟨rfl⟩
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [h0_xy, h0_xz, h1_xu, h0_uv, h0_vw, h0_wz, h0_yz, h0_vz, h1_xv] at ht
      by_cases hle : tightHighCv α ≤ 2
      · simp only [hle, ↓reduceIte]; have := (hbd hle).1 i; linarith
      · simp only [hle, ↓reduceIte]
        have hLpos : 0 < tightHighLuw α := lt_max_of_lt_right (by linarith)
        have h0 := hcs.2.1 (thXU hα_half hα1 hk i)
        have hlam_xu : lam (thXU hα_half hα1 hk i) = tightHighLuw α := rfl
        rw [hlam_xu] at h0
        have hx1 := (mul_eq_zero.1 h0).resolve_left hLpos.ne'; linarith
    have huv_eq : s.2 (thXV hα_half hα1 hk i) (thUV hα_half hα1 hk i) =
        s.2 (thXV hα_half hα1 hk i) (thXU hα_half hα1 hk i) := by
      have hcu := hs.2.2.2.1 (thXV hα_half hα1 hk i) (.vu i)
      rw [excessAt_def] at hcu
      simp only [CapacitatedDigraph.toAssignment_apply] at hcu
      simp only [thXV_fst, thXV_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hcu
      have hin : ∑ y, ∑ a : G.Hom y (.vu i), s.2 (thXV hα_half hα1 hk i) ⟨y, .vu i, a⟩ =
          s.2 (thXV hα_half hα1 hk i) (thXU hα_half hα1 hk i) := by
        rw [Finset.sum_eq_single (.vx i)]
        · exact th_sum_hom_single hα_half hα1 hk rfl _
        · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
            cases y with
            | vx r => exact absurd (congrArg TightHighVertex.vx a.down) hne
            | _ => exact a.down.elim
        · intro h; exact absurd (Finset.mem_univ _) h
      have hout : ∑ y, ∑ a : G.Hom (.vu i) y, s.2 (thXV hα_half hα1 hk i) ⟨.vu i, y, a⟩ =
          s.2 (thXV hα_half hα1 hk i) (thUV hα_half hα1 hk i) := by
        rw [Finset.sum_eq_single .vv]
        · exact th_sum_hom_single hα_half hα1 hk trivial _
        · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
            cases y with
            | vv => exact absurd rfl hne
            | _ => exact a.down.elim
        · intro h; exact absurd (Finset.mem_univ _) h
      change (∑ y, ∑ a : G.Hom y (.vu i), s.2 (thXV hα_half hα1 hk i) ⟨y, .vu i, a⟩) -
        (∑ y, ∑ a : G.Hom (.vu i) y, s.2 (thXV hα_half hα1 hk i) ⟨.vu i, y, a⟩) = 0 at hcu
      linarith
    have hxv_val : s.2 (thXV hα_half hα1 hk i) (thXV hα_half hα1 hk i) =
        if tightHighCv α ≤ 2 then 1 - α else 0 := by
      have hcx := hs.2.2.2.1 (thXV hα_half hα1 hk i) (.vx i)
      rw [excessAt_def] at hcx
      simp only [CapacitatedDigraph.toAssignment_apply] at hcx
      simp only [thXV_fst, thXV_snd_fst, reduceCtorEq, ↓reduceIte, zero_sub] at hcx
      have hcap_xv : α * G.ecap ⟨.vx i, .vv, ⟨trivial⟩⟩ = 1 - α := by
        change α * ((1 - α) / α) = _; field_simp [hα0.ne']
      change (∑ y, ∑ a : G.Hom y (.vx i), s.2 (thXV hα_half hα1 hk i) ⟨y, .vx i, a⟩) -
        (∑ y, ∑ a : G.Hom (.vx i) y, s.2 (thXV hα_half hα1 hk i) ⟨.vx i, y, a⟩) =
        -(α * G.ecap ⟨.vx i, .vv, ⟨trivial⟩⟩) at hcx
      rw [hcap_xv] at hcx
      have hin : ∑ y, ∑ a : G.Hom y (.vx i), s.2 (thXV hα_half hα1 hk i) ⟨y, .vx i, a⟩ = 0 :=
        Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦
          by cases y <;> exact a.down.elim
      have hout : ∑ y, ∑ a : G.Hom (.vx i) y, s.2 (thXV hα_half hα1 hk i) ⟨.vx i, y, a⟩ =
          s.2 (thXV hα_half hα1 hk i) (thXU hα_half hα1 hk i) +
          s.2 (thXV hα_half hα1 hk i) (thXV hα_half hα1 hk i) := by
        rw [tightHigh_sum_vertex]
        have h1 : ∑ r, ∑ a : G.Hom (.vx i) (.vx r),
            s.2 (thXV hα_half hα1 hk i) ⟨.vx i, .vx r, a⟩ = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun a _ ↦
            a.down.elim
        have h2 : ∑ r, ∑ a : G.Hom (.vx i) (.vy r),
            s.2 (thXV hα_half hα1 hk i) ⟨.vx i, .vy r, a⟩ = 0 :=
          Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ by
            rw [hEdge_ext a ⟨trivial⟩]; exact hf_xv_xy i i r
        have h3 : ∑ r, ∑ a : G.Hom (.vx i) (.vz r),
            s.2 (thXV hα_half hα1 hk i) ⟨.vx i, .vz r, a⟩ = 0 :=
          Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦
            th_in_zero_vz hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
              (by simp) (by simp) _ a
        have h4 : ∑ r, ∑ a : G.Hom (.vx i) (.vu r),
              s.2 (thXV hα_half hα1 hk i) ⟨.vx i, .vu r, a⟩ =
            s.2 (thXV hα_half hα1 hk i) (thXU hα_half hα1 hk i) := by
          rw [Finset.sum_eq_single i]
          · exact th_sum_hom_single hα_half hα1 hk rfl _
          · intro r _ hne; exact Finset.sum_eq_zero fun a _ ↦ absurd a.down hne.symm
          · intro h; exact absurd (Finset.mem_univ i) h
        have h5 : ∑ r, ∑ a : G.Hom (.vx i) (.vw r),
            s.2 (thXV hα_half hα1 hk i) ⟨.vx i, .vw r, a⟩ = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun a _ ↦
            a.down.elim
        have h6 : ∑ a : G.Hom (.vx i) .vv, s.2 (thXV hα_half hα1 hk i) ⟨.vx i, .vv, a⟩ =
            s.2 (thXV hα_half hα1 hk i) (thXV hα_half hα1 hk i) :=
          th_sum_hom_single hα_half hα1 hk trivial _
        rw [h1, h2, h3, h4, h5, h6]; ring
      split_ifs at hxv_xu ⊢ <;> linarith
    have hcost_xv : ∑ a : G.Edge, ((G.ecap a)⁻¹ + lam a) * s.2 (thXV hα_half hα1 hk i) a =
        (1 - α) * tightHighCv α := by
      rw [hcost_eq (thXV hα_half hα1 hk i), tightHigh_cap_inv]
      have hcap_xv : α * G.ecap (thXV hα_half hα1 hk i) = 1 - α := by
        change α * ((1 - α) / α) = _; field_simp [hα0.ne']
      rw [hcap_xv]; dsimp only [lam]; simp only [thXV_fst, thXV_snd_fst]
      rw [tightHighLam_xv]; ring
    by_cases hle : tightHighCv α ≤ 2
    · simp only [hle, ↓reduceIte] at hxv_val
      have hsum0 : ∑ b ∈ Finset.univ.erase (thXV hα_half hα1 hk i),
          ((G.ecap b)⁻¹ + lam b) * s.2 (thXV hα_half hα1 hk i) b = 0 := by
        have hsp := Finset.add_sum_erase Finset.univ
          (fun b ↦ ((G.ecap b)⁻¹ + lam b) * s.2 (thXV hα_half hα1 hk i) b)
          (Finset.mem_univ (thXV hα_half hα1 hk i))
        have hwxv : (G.ecap (thXV hα_half hα1 hk i))⁻¹ + lam (thXV hα_half hα1 hk i) =
            tightHighCv α := by
          rw [tightHigh_cap_inv]; dsimp only [lam]; simp only [thXV_fst, thXV_snd_fst]
          rw [tightHighLam_xv]; ring
        rw [hcost_xv, hxv_val, hwxv] at hsp; linarith
      ext a
      have hf0_eq : f₀ (thXV hα_half hα1 hk i) a =
          CapacitatedDigraph.singleEdgeFlow (thXV hα_half hα1 hk i) (1 - α) a := by
        change (if tightHighCv α ≤ 2 then _ else _) = _; simp [hle]
      rw [hf0_eq]; simp only [CapacitatedDigraph.singleEdgeFlow_eq_ite]
      by_cases ha : a = thXV hα_half hα1 hk i
      · subst ha; simp [hxv_val]
      · simp only [ha, ↓reduceIte]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          mul_nonneg (hw_pos b).le (hs.2.2.1 _ b)).1 hsum0 a
            (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)
        exact (mul_eq_zero.1 h0).resolve_left (hw_pos a).ne'
    · simp only [hle, ↓reduceIte] at hxv_xu huv_eq
      have hLpos : tightHighLuw α = (tightHighCv α - 2) / 2 := max_eq_right (by linarith)
      let S2 : Finset G.Edge := {thXU hα_half hα1 hk i, thUV hα_half hα1 hk i}
      have hne12 : thXU hα_half hα1 hk i ≠ thUV hα_half hα1 hk i := by
        rw [ne_eq, th_edge_eq_iff]; simp
      have hS2 : ∑ b ∈ S2, ((G.ecap b)⁻¹ + lam b) * s.2 (thXV hα_half hα1 hk i) b =
          (1 - α) * tightHighCv α := by
        have hwxu : (G.ecap (thXU hα_half hα1 hk i))⁻¹ + lam (thXU hα_half hα1 hk i) =
            1 + tightHighLuw α := by
          rw [tightHigh_cap_inv]; rfl
        have hwuv : (G.ecap (thUV hα_half hα1 hk i))⁻¹ + lam (thUV hα_half hα1 hk i) =
            1 + tightHighLuw α := by
          rw [tightHigh_cap_inv]; rfl
        dsimp only [S2]
        rw [Finset.sum_pair hne12, hwxu, hwuv, huv_eq, hxv_xu, hLpos]; ring
      have hcompl0 : ∑ b ∈ S2ᶜ,
          ((G.ecap b)⁻¹ + lam b) * s.2 (thXV hα_half hα1 hk i) b = 0 := by
        have hsp := Finset.sum_add_sum_compl S2
          (fun b ↦ ((G.ecap b)⁻¹ + lam b) * s.2 (thXV hα_half hα1 hk i) b)
        rw [hcost_xv, hS2] at hsp; linarith
      ext a
      have hf0_eq : f₀ (thXV hα_half hα1 hk i) a =
          CapacitatedDigraph.singleEdgeFlow (thXU hα_half hα1 hk i) (1 - α) a +
          CapacitatedDigraph.singleEdgeFlow (thUV hα_half hα1 hk i) (1 - α) a := by
        change (if tightHighCv α ≤ 2 then _ else _) = _; simp [hle]
      rw [hf0_eq]; simp only [CapacitatedDigraph.singleEdgeFlow_eq_ite]
      by_cases ha1 : a = thXU hα_half hα1 hk i
      · subst ha1; simp [hxv_xu, hne12]
      · by_cases ha2 : a = thUV hα_half hα1 hk i
        · subst ha2; simp [huv_eq, hxv_xu, hne12.symm]
        · simp only [ha1, ha2, ↓reduceIte, add_zero]
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
            mul_nonneg (hw_pos b).le (hs.2.2.1 _ b)).1 hcompl0 a (by simp [S2, ha1, ha2])
          exact (mul_eq_zero.1 h0).resolve_left (hw_pos a).ne'
  have hf_vz : ∀ j, s.2 (thVZ hα_half hα1 hk j) = f₀ (thVZ hα_half hα1 hk j) := fun j ↦ by
    have hvz_vw : s.2 (thVZ hα_half hα1 hk j) (thVW hα_half hα1 hk j) =
        if tightHighCv α ≤ 2 then 0 else 1 - α := by
      have ht := hcs.1 (thVW hα_half hα1 hk j)
      rw [show G.ecap (thVW hα_half hα1 hk j) = 1 from rfl, mul_one, tightHigh_sum_edge] at ht
      have h0_xy : ∑ i', ∑ j', s.2 (thXY hα_half hα1 hk i' j') (thVW hα_half hα1 hk j) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [hf_xy]; dsimp only [f₀]; rw [tightHighPrimalF_xy]; simp [th_edge_eq_iff]
      have h0_xz : ∑ i', ∑ j', s.2 (thXZ hα_half hα1 hk i' j') (thVW hα_half hα1 hk j) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [hf_xz]; dsimp only [f₀]; rw [tightHighPrimalF_xz]; simp [th_edge_eq_iff]
      have h0_xu : ∑ r, s.2 (thXU hα_half hα1 hk r) (thVW hα_half hα1 hk j) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [hf_xu]; dsimp only [f₀]; rw [tightHighPrimalF_xu]; simp [th_edge_eq_iff]
      have h0_uv : ∑ r, s.2 (thUV hα_half hα1 hk r) (thVW hα_half hα1 hk j) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [hf_uv]; dsimp only [f₀]; rw [tightHighPrimalF_uv]; simp [th_edge_eq_iff]
      have h1_vw : ∑ r, s.2 (thVW hα_half hα1 hk r) (thVW hα_half hα1 hk j) = α := by
        rw [Finset.sum_eq_single j]
        · exact (hmd.2.2.2.2.1 j).1
        · intro r _ hne; rw [hf_vw]; dsimp only [f₀]
          rw [tightHighPrimalF_vw]; simp [th_edge_eq_iff, hne.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      have h0_wz : ∑ r, s.2 (thWZ hα_half hα1 hk r) (thVW hα_half hα1 hk j) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [hf_wz]; dsimp only [f₀]; rw [tightHighPrimalF_wz]; simp [th_edge_eq_iff]
      have h0_yz : ∑ r, s.2 (thYZ hα_half hα1 hk r) (thVW hα_half hα1 hk j) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [hf_yz]; dsimp only [f₀]; rw [tightHighPrimalF_yz]; simp [th_edge_eq_iff]
      have h0_xv : ∑ r, s.2 (thXV hα_half hα1 hk r) (thVW hα_half hα1 hk j) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [hf_xv]; dsimp only [f₀]; rw [tightHighPrimalF_xv]
          split_ifs <;> simp [th_edge_eq_iff]
      have h1_vz : ∑ r, s.2 (thVZ hα_half hα1 hk r) (thVW hα_half hα1 hk j) =
          s.2 (thVZ hα_half hα1 hk j) (thVW hα_half hα1 hk j) := by
        rw [Finset.sum_eq_single j]
        · intro r _ hne
          have hcw := hs.2.2.2.1 (thVZ hα_half hα1 hk r) (.vw j)
          rw [excessAt_def] at hcw
          simp only [CapacitatedDigraph.toAssignment_apply] at hcw
          simp only [thVZ_fst, thVZ_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hcw
          have hout_w : ∑ y, ∑ a : G.Hom (.vw j) y,
              s.2 (thVZ hα_half hα1 hk r) ⟨.vw j, y, a⟩ = 0 :=
            Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦ by
              cases y with
              | vz r' =>
                have hr' : r' = j := a.down.symm; subst hr'
                exact th_in_zero_vz hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r'
                  (by simp) (by simp [hne.symm]) _ a
              | _ => exact a.down.elim
          have hin_w : ∑ y, ∑ a : G.Hom y (.vw j),
              s.2 (thVZ hα_half hα1 hk r) ⟨y, .vw j, a⟩ = 0 := by
            change (∑ y, ∑ a : G.Hom y (.vw j), s.2 (thVZ hα_half hα1 hk r) ⟨y, .vw j, a⟩) -
              (∑ y, ∑ a : G.Hom (.vw j) y, s.2 (thVZ hα_half hα1 hk r) ⟨.vw j, y, a⟩) = 0 at hcw
            linarith
          have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
            Finset.sum_nonneg fun a _ ↦ hs.2.2.1 _ _).1 hin_w TightHighVertex.vv
              (Finset.mem_univ _)
          exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hs.2.2.1 _ _).1 hw0 ⟨trivial⟩
            (Finset.mem_univ _)
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h0_xy, h0_xz, h0_xu, h0_uv, h1_vw, h0_wz, h0_yz, h0_xv, h1_vz] at ht
      by_cases hle : tightHighCv α ≤ 2
      · simp only [hle, ↓reduceIte]; have := (hbd hle).2 j; linarith
      · simp only [hle, ↓reduceIte]
        have hLpos : 0 < tightHighLuw α := lt_max_of_lt_right (by linarith)
        have h0 := hcs.2.1 (thVW hα_half hα1 hk j)
        have hlam_vw : lam (thVW hα_half hα1 hk j) = tightHighLuw α := rfl
        rw [hlam_vw] at h0
        have hx1 := (mul_eq_zero.1 h0).resolve_left hLpos.ne'; linarith
    have hwz_eq : s.2 (thVZ hα_half hα1 hk j) (thWZ hα_half hα1 hk j) =
        s.2 (thVZ hα_half hα1 hk j) (thVW hα_half hα1 hk j) := by
      have hcw := hs.2.2.2.1 (thVZ hα_half hα1 hk j) (.vw j)
      rw [excessAt_def] at hcw
      simp only [CapacitatedDigraph.toAssignment_apply] at hcw
      simp only [thVZ_fst, thVZ_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hcw
      have hin : ∑ y, ∑ a : G.Hom y (.vw j), s.2 (thVZ hα_half hα1 hk j) ⟨y, .vw j, a⟩ =
          s.2 (thVZ hα_half hα1 hk j) (thVW hα_half hα1 hk j) := by
        rw [Finset.sum_eq_single .vv]
        · exact th_sum_hom_single hα_half hα1 hk trivial _
        · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
            cases y with
            | vv => exact absurd rfl hne
            | _ => exact a.down.elim
        · intro h; exact absurd (Finset.mem_univ _) h
      have hout : ∑ y, ∑ a : G.Hom (.vw j) y, s.2 (thVZ hα_half hα1 hk j) ⟨.vw j, y, a⟩ =
          s.2 (thVZ hα_half hα1 hk j) (thWZ hα_half hα1 hk j) := by
        rw [Finset.sum_eq_single (.vz j)]
        · exact th_sum_hom_single hα_half hα1 hk rfl _
        · intro y _ hne; exact Finset.sum_eq_zero fun a _ ↦ by
            cases y with
            | vz r => exact absurd (congrArg TightHighVertex.vz a.down) hne.symm
            | _ => exact a.down.elim
        · intro h; exact absurd (Finset.mem_univ _) h
      change (∑ y, ∑ a : G.Hom y (.vw j), s.2 (thVZ hα_half hα1 hk j) ⟨y, .vw j, a⟩) -
        (∑ y, ∑ a : G.Hom (.vw j) y, s.2 (thVZ hα_half hα1 hk j) ⟨.vw j, y, a⟩) = 0 at hcw
      linarith
    have hvz_val : s.2 (thVZ hα_half hα1 hk j) (thVZ hα_half hα1 hk j) =
        if tightHighCv α ≤ 2 then 1 - α else 0 := by
      have hcz := hs.2.2.2.1 (thVZ hα_half hα1 hk j) (.vz j)
      rw [excessAt_def] at hcz
      simp only [CapacitatedDigraph.toAssignment_apply] at hcz
      simp only [thVZ_fst, thVZ_snd_fst, reduceCtorEq, ↓reduceIte, sub_zero] at hcz
      have hcap_vz : α * G.ecap ⟨.vv, .vz j, ⟨trivial⟩⟩ = 1 - α := by
        change α * ((1 - α) / α) = _; field_simp [hα0.ne']
      change (∑ y, ∑ a : G.Hom y (.vz j), s.2 (thVZ hα_half hα1 hk j) ⟨y, .vz j, a⟩) -
        (∑ y, ∑ a : G.Hom (.vz j) y, s.2 (thVZ hα_half hα1 hk j) ⟨.vz j, y, a⟩) =
        α * G.ecap ⟨.vv, .vz j, ⟨trivial⟩⟩ at hcz
      rw [hcap_vz] at hcz
      have hout : ∑ y, ∑ a : G.Hom (.vz j) y, s.2 (thVZ hα_half hα1 hk j) ⟨.vz j, y, a⟩ = 0 :=
        Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun a _ ↦
          by cases y <;> exact a.down.elim
      have hin : ∑ y, ∑ a : G.Hom y (.vz j), s.2 (thVZ hα_half hα1 hk j) ⟨y, .vz j, a⟩ =
          s.2 (thVZ hα_half hα1 hk j) (thWZ hα_half hα1 hk j) +
          s.2 (thVZ hα_half hα1 hk j) (thVZ hα_half hα1 hk j) := by
        rw [tightHigh_sum_vertex]
        have h1 : ∑ r, ∑ a : G.Hom (.vx r) (.vz j),
            s.2 (thVZ hα_half hα1 hk j) ⟨.vx r, .vz j, a⟩ = 0 :=
          Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦
            th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r
              (by simp) (by simp) _ a
        have h2 : ∑ r, ∑ a : G.Hom (.vy r) (.vz j),
            s.2 (thVZ hα_half hα1 hk j) ⟨.vy r, .vz j, a⟩ = 0 :=
          Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ by
            have hcy := hs.2.2.2.1 (thVZ hα_half hα1 hk j) (.vy r)
            rw [excessAt_def] at hcy
            simp only [CapacitatedDigraph.toAssignment_apply] at hcy
            simp only [thVZ_fst, thVZ_snd_fst, reduceCtorEq, ↓reduceIte, sub_self] at hcy
            have hin_y : ∑ q, ∑ d : G.Hom q (.vy r),
                s.2 (thVZ hα_half hα1 hk j) ⟨q, .vy r, d⟩ = 0 :=
              Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun d _ ↦ by
                cases q with
                | vx r' =>
                  exact th_out_zero_vx hα_half hα1 hk (hs.2.2.1 _) (hs.2.2.2.1 _) r'
                    (by simp) (by simp) _ d
                | _ => exact d.down.elim
            have hout_y : ∑ q, ∑ d : G.Hom (.vy r) q,
                s.2 (thVZ hα_half hα1 hk j) ⟨.vy r, q, d⟩ = 0 := by
              change (∑ q, ∑ d : G.Hom q (.vy r), s.2 (thVZ hα_half hα1 hk j) ⟨q, .vy r, d⟩) -
                (∑ q, ∑ d : G.Hom (.vy r) q, s.2 (thVZ hα_half hα1 hk j) ⟨.vy r, q, d⟩) = 0 at hcy
              linarith
            have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
              Finset.sum_nonneg fun d _ ↦ hs.2.2.1 _ _).1 hout_y (.vz j) (Finset.mem_univ _)
            exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ hs.2.2.1 _ _).1 hy0 a
              (Finset.mem_univ a)
        have h3 : ∑ r, ∑ a : G.Hom (.vz r) (.vz j),
            s.2 (thVZ hα_half hα1 hk j) ⟨.vz r, .vz j, a⟩ = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun a _ ↦
            a.down.elim
        have h4 : ∑ r, ∑ a : G.Hom (.vu r) (.vz j),
            s.2 (thVZ hα_half hα1 hk j) ⟨.vu r, .vz j, a⟩ = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun a _ ↦
            a.down.elim
        have h5 : ∑ r, ∑ a : G.Hom (.vw r) (.vz j),
              s.2 (thVZ hα_half hα1 hk j) ⟨.vw r, .vz j, a⟩ =
            s.2 (thVZ hα_half hα1 hk j) (thWZ hα_half hα1 hk j) := by
          rw [Finset.sum_eq_single j]
          · exact th_sum_hom_single hα_half hα1 hk rfl _
          · intro r _ hne; exact Finset.sum_eq_zero fun a _ ↦ absurd a.down hne
          · intro h; exact absurd (Finset.mem_univ j) h
        have h6 : ∑ a : G.Hom .vv (.vz j), s.2 (thVZ hα_half hα1 hk j) ⟨.vv, .vz j, a⟩ =
            s.2 (thVZ hα_half hα1 hk j) (thVZ hα_half hα1 hk j) :=
          th_sum_hom_single hα_half hα1 hk trivial _
        rw [h1, h2, h3, h4, h5, h6]; ring
      split_ifs at hvz_vw hwz_eq ⊢ <;> linarith
    have hcost_vz : ∑ a : G.Edge, ((G.ecap a)⁻¹ + lam a) * s.2 (thVZ hα_half hα1 hk j) a =
        (1 - α) * tightHighCv α := by
      rw [hcost_eq (thVZ hα_half hα1 hk j), tightHigh_cap_inv]
      have hcap_vz : α * G.ecap (thVZ hα_half hα1 hk j) = 1 - α := by
        change α * ((1 - α) / α) = _; field_simp [hα0.ne']
      rw [hcap_vz]; dsimp only [lam]; simp only [thVZ_fst, thVZ_snd_fst]
      rw [tightHighLam_vz]; ring
    by_cases hle : tightHighCv α ≤ 2
    · simp only [hle, ↓reduceIte] at hvz_val
      have hsum0 : ∑ b ∈ Finset.univ.erase (thVZ hα_half hα1 hk j),
          ((G.ecap b)⁻¹ + lam b) * s.2 (thVZ hα_half hα1 hk j) b = 0 := by
        have hsp := Finset.add_sum_erase Finset.univ
          (fun b ↦ ((G.ecap b)⁻¹ + lam b) * s.2 (thVZ hα_half hα1 hk j) b)
          (Finset.mem_univ (thVZ hα_half hα1 hk j))
        have hwvz : (G.ecap (thVZ hα_half hα1 hk j))⁻¹ + lam (thVZ hα_half hα1 hk j) =
            tightHighCv α := by
          rw [tightHigh_cap_inv]; dsimp only [lam]; simp only [thVZ_fst, thVZ_snd_fst]
          rw [tightHighLam_vz]; ring
        rw [hcost_vz, hvz_val, hwvz] at hsp; linarith
      ext a
      have hf0_eq : f₀ (thVZ hα_half hα1 hk j) a =
          CapacitatedDigraph.singleEdgeFlow (thVZ hα_half hα1 hk j) (1 - α) a := by
        change (if tightHighCv α ≤ 2 then _ else _) = _; simp [hle]
      rw [hf0_eq]; simp only [CapacitatedDigraph.singleEdgeFlow_eq_ite]
      by_cases ha : a = thVZ hα_half hα1 hk j
      · subst ha; simp [hvz_val]
      · simp only [ha, ↓reduceIte]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          mul_nonneg (hw_pos b).le (hs.2.2.1 _ b)).1 hsum0 a
            (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)
        exact (mul_eq_zero.1 h0).resolve_left (hw_pos a).ne'
    · simp only [hle, ↓reduceIte] at hvz_vw hwz_eq
      have hLpos : tightHighLuw α = (tightHighCv α - 2) / 2 := max_eq_right (by linarith)
      let S2 : Finset G.Edge := {thVW hα_half hα1 hk j, thWZ hα_half hα1 hk j}
      have hne12 : thVW hα_half hα1 hk j ≠ thWZ hα_half hα1 hk j := by
        rw [ne_eq, th_edge_eq_iff]; simp
      have hS2 : ∑ b ∈ S2, ((G.ecap b)⁻¹ + lam b) * s.2 (thVZ hα_half hα1 hk j) b =
          (1 - α) * tightHighCv α := by
        have hwvw : (G.ecap (thVW hα_half hα1 hk j))⁻¹ + lam (thVW hα_half hα1 hk j) =
            1 + tightHighLuw α := by
          rw [tightHigh_cap_inv]; rfl
        have hwwz : (G.ecap (thWZ hα_half hα1 hk j))⁻¹ + lam (thWZ hα_half hα1 hk j) =
            1 + tightHighLuw α := by
          rw [tightHigh_cap_inv]; rfl
        dsimp only [S2]
        rw [Finset.sum_pair hne12, hwvw, hwwz, hwz_eq, hvz_vw, hLpos]; ring
      have hcompl0 : ∑ b ∈ S2ᶜ,
          ((G.ecap b)⁻¹ + lam b) * s.2 (thVZ hα_half hα1 hk j) b = 0 := by
        have hsp := Finset.sum_add_sum_compl S2
          (fun b ↦ ((G.ecap b)⁻¹ + lam b) * s.2 (thVZ hα_half hα1 hk j) b)
        rw [hcost_vz, hS2] at hsp; linarith
      ext a
      have hf0_eq : f₀ (thVZ hα_half hα1 hk j) a =
          CapacitatedDigraph.singleEdgeFlow (thVW hα_half hα1 hk j) (1 - α) a +
          CapacitatedDigraph.singleEdgeFlow (thWZ hα_half hα1 hk j) (1 - α) a := by
        change (if tightHighCv α ≤ 2 then _ else _) = _; simp [hle]
      rw [hf0_eq]; simp only [CapacitatedDigraph.singleEdgeFlow_eq_ite]
      by_cases ha1 : a = thVW hα_half hα1 hk j
      · subst ha1; simp [hvz_vw, hne12]
      · by_cases ha2 : a = thWZ hα_half hα1 hk j
        · subst ha2; simp [hwz_eq, hvz_vw, hne12.symm]
        · simp only [ha1, ha2, ↓reduceIte, add_zero]
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
            mul_nonneg (hw_pos b).le (hs.2.2.1 _ b)).1 hcompl0 a (by simp [S2, ha1, ha2])
          exact (mul_eq_zero.1 h0).resolve_left (hw_pos a).ne'
  have hf_eq : s.2 = f₀ := by
    ext ⟨u, v, ⟨hadj⟩⟩ a
    match u, v, hadj with
    | .vx i, .vy j, _ => exact congrFun (hf_xy i j) a
    | .vx i, .vz j, _ => exact congrFun (hf_xz i j) a
    | .vx i, .vu _, rfl => exact congrFun (hf_xu i) a
    | .vx i, .vv, _ => exact congrFun (hf_xv i) a
    | .vy j, .vz _, rfl => exact congrFun (hf_yz j) a
    | .vu i, .vv, _ => exact congrFun (hf_uv i) a
    | .vw j, .vz _, rfl => exact congrFun (hf_wz j) a
    | .vv, .vz j, _ => exact congrFun (hf_vz j) a
    | .vv, .vw j, _ => exact congrFun (hf_vw j) a
  have hx_eq : s.1 = x₀ := by
    have hcs0 := (G.lp_potential_duality lam hlam_nn φ hpot hx₀_feas).2 hobj_eq
    ext e
    have ht1 := hcs.1 e; have ht0 := hcs0.1 e
    rw [hf_eq] at ht1
    exact mul_right_cancel₀ (G.ecap_pos e).ne' (ht1.symm.trans ht0)
  exact ⟨hx_eq, hf_eq⟩

/-! ### Lemma 3 (`th:mcfs_approx_tightness_high`) and Corollary 5 (`th:mcfs_approx_tightness`) -/

/-- Explicit finite-`k` family theorem for **Lemma 3** (`th:mcfs_approx_tightness_high`,
`main.tex:1418-1490`): for every `α ∈ (1/2, 1)` and `k ≥ 1`, there exists a simple DAG `G` with an
optimal integral MMCFS solution `O` of cardinality at most `k^2 + 7k` and an LP solution `(x₀, f₀)`
that is both a projected extreme point and an `(x, f)`-space basic optimal solution with direct
flow on all low edges, such that *every* LP-optimal solution `(x, f)` satisfies
`2k^2 + 5k ≤ |roundedEdges x|`. -/
theorem approx_ratio_tight_two_family {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 0 < k) :
    ∃ (hα0 : 0 < α)
      (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : CapacitatedDigraph.{_, 0, 0} K V) (_ : ∀ u v, Fintype (G.Hom u v))
      (x₀ : G.Edge → K) (f₀ : G.Edge → G.Edge → K) (O : Finset G.Edge),
      G.IsSimple ∧ G.IsDAG ∧
      G.IsProjectedBasicLPOptimal α x₀ ∧
      G.IsBasicLPOptimal α (x₀, f₀) ∧
      (∀ e ∈ G.lowEdges α x₀, 0 < f₀ e e) ∧
      G.IsMMCFSOptimal hα0.le O ∧
      0 < O.card ∧ O.card ≤ k * k + 7 * k ∧
      ∀ s : G.LPState, G.IsLPOptimal α s →
        2 * k * k + 5 * k ≤ (G.roundedEdges s.1).card := by
  classical
  obtain ⟨hα0, _, hε0, _, _, _, _, _, _, _, _, _⟩ := tightHighParams_spec hα_half hα1 hk
  obtain ⟨O, hO_opt, hO_pos, hO_le⟩ := tightHigh_exists_opt_integral hα_half hα1 hk
  obtain ⟨hlam_nn, hpot, _, hx₀_feas, hobj_eq⟩ := tightHigh_primal_dual hα_half hα1 hk
  let G := tightHighGraph hα_half hα1 hk
  let x₀ := tightHighPrimalX hα_half hα1 hk
  let f₀ := tightHighPrimalF hα_half hα1 hk
  have hopt_lb : ∀ s : G.LPState, G.LPFeasible α s → G.lpObj x₀ ≤ G.lpObj s.1 := fun s hs ↦
    hobj_eq.symm ▸ (G.lp_potential_duality _ hlam_nn _ hpot hs).1
  have hcomb_eq : ∀ (x₁ x₂ : G.Edge → K) (f₁ f₂ : G.Edge → G.Edge → K) {a b : K},
      0 < a → 0 < b → a + b = 1 →
      G.LPFeasible α (x₁, f₁) → G.LPFeasible α (x₂, f₂) →
      (∀ e, a * x₁ e + b * x₂ e = x₀ e) →
      (x₁ = x₀ ∧ f₁ = f₀) ∧ (x₂ = x₀ ∧ f₂ = f₀) := by
    intro x₁ x₂ f₁ f₂ a b ha hb hab h1 h2 hcomb
    have hlin : a * G.lpObj x₁ + b * G.lpObj x₂ = G.lpObj x₀ := by
      rw [G.lpObj_eq_sum, G.lpObj_eq_sum, G.lpObj_eq_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ hcomb e
    have hge1 := hopt_lb (x₁, f₁) h1
    have hge2 := hopt_lb (x₂, f₂) h2
    have hconv_eq : ∀ {u v c : K}, c ≤ u → c ≤ v → a * u + b * v = c → u = c ∧ v = c := by
      intro u v c hu hv huv
      have h1' : a * c ≤ a * u := mul_le_mul_of_nonneg_left hu ha.le
      have h2' : b * c ≤ b * v := mul_le_mul_of_nonneg_left hv hb.le
      have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      exact ⟨mul_left_cancel₀ ha.ne' (by linarith), mul_left_cancel₀ hb.ne' (by linarith)⟩
    obtain ⟨hobj1, hobj2⟩ := hconv_eq hge1 hge2 hlin
    have hmd1 := tightHigh_med_direct hα_half hα1 hk h1
    have hmd2 := tightHigh_med_direct hα_half hα1 hk h2
    have hbd12 : tightHighCv α ≤ 2 →
        ((∀ i, x₁ (thXU hα_half hα1 hk i) = α) ∧ (∀ j, x₁ (thVW hα_half hα1 hk j) = α)) ∧
        ((∀ i, x₂ (thXU hα_half hα1 hk i) = α) ∧ (∀ j, x₂ (thVW hα_half hα1 hk j) = α)) := by
      intro hle
      have hxu : ∀ i, x₁ (thXU hα_half hα1 hk i) = α ∧ x₂ (thXU hα_half hα1 hk i) = α := fun i ↦ by
        have hc := hcomb (thXU hα_half hα1 hk i)
        have hx0 : x₀ (thXU hα_half hα1 hk i) = α := by
          change (if tightHighCv α ≤ 2 then α else 1) = α; simp [hle]
        rw [hx0] at hc
        exact hconv_eq (hmd1.2.2.1 i).2 (hmd2.2.2.1 i).2 hc
      have hvw : ∀ j, x₁ (thVW hα_half hα1 hk j) = α ∧ x₂ (thVW hα_half hα1 hk j) = α := fun j ↦ by
        have hc := hcomb (thVW hα_half hα1 hk j)
        have hx0 : x₀ (thVW hα_half hα1 hk j) = α := by
          change (if tightHighCv α ≤ 2 then α else 1) = α; simp [hle]
        rw [hx0] at hc
        exact hconv_eq (hmd1.2.2.2.2.1 j).2 (hmd2.2.2.2.2.1 j).2 hc
      exact ⟨⟨fun i ↦ (hxu i).1, fun j ↦ (hvw j).1⟩, ⟨fun i ↦ (hxu i).2, fun j ↦ (hvw j).2⟩⟩
    exact ⟨tightHigh_uniq_of_boundary hα_half hα1 hk h1 hobj1 (fun h ↦ (hbd12 h).1),
      tightHigh_uniq_of_boundary hα_half hα1 hk h2 hobj2 (fun h ↦ (hbd12 h).2)⟩
  have hproj_basic : G.IsProjectedBasicLPOptimal α x₀ := by
    refine ⟨⟨⟨f₀, hx₀_feas⟩, ?_⟩, fun x' ⟨f', hf'⟩ ↦ hopt_lb (x', f') hf'⟩
    rintro x₁ ⟨f₁, h1⟩ x₂ ⟨f₂, h2⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    have hc := hcomb_eq x₁ x₂ f₁ f₂ ha hb hab h1 h2 fun e ↦ by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb e
    exact hc.1.1
  have hfull_basic : G.IsBasicLPOptimal α (x₀, f₀) := by
    refine ⟨⟨hx₀_feas, fun s' hs' ↦ hopt_lb s' hs'⟩, ⟨hx₀_feas, ?_⟩⟩
    rintro ⟨x₁, f₁⟩ h1 ⟨x₂, f₂⟩ h2 ⟨a, b, ha, hb, hab, hcomb⟩
    have hc := hcomb_eq x₁ x₂ f₁ f₂ ha hb hab h1 h2 fun e ↦ by
      have hfst := congrFun (congrArg Prod.fst hcomb) e
      simpa [Prod.fst_add, Prod.fst_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hfst
    exact Prod.ext hc.1.1 hc.1.2
  have hdir_low : ∀ e ∈ G.lowEdges α x₀, 0 < f₀ e e := by
    rintro ⟨u, v, ⟨hadj⟩⟩ he
    obtain ⟨hx_pos, hx_lt⟩ := CapacitatedDigraph.mem_lowEdges.1 he
    obtain ⟨_, h1α, _, hB0, _, _, _, _, _, _, _, _⟩ := tightHighParams_spec hα_half hα1 hk
    match u, v, hadj with
    | .vx i, .vy j, _ =>
      change tightHighPrimalX hα_half hα1 hk (thXY hα_half hα1 hk i j) < α at hx_lt
      rw [tightHighPrimalX_xy] at hx_lt; linarith
    | .vx i, .vz j, _ =>
      change 0 < tightHighPrimalF hα_half hα1 hk (thXZ hα_half hα1 hk i j)
        (thXZ hα_half hα1 hk i j)
      rw [tightHighPrimalF_xz]; simp [th_edge_eq_iff, hε0]
    | .vx i, .vu _, rfl =>
      change tightHighPrimalX hα_half hα1 hk (thXU hα_half hα1 hk i) < α at hx_lt
      rw [tightHighPrimalX_xu] at hx_lt; split_ifs at hx_lt <;> linarith
    | .vx i, .vv, _ =>
      change 0 < tightHighPrimalX hα_half hα1 hk (thXV hα_half hα1 hk i) at hx_pos
      change tightHighPrimalX hα_half hα1 hk (thXV hα_half hα1 hk i) < α at hx_lt
      rw [tightHighPrimalX_xv] at hx_pos hx_lt; split_ifs at hx_pos hx_lt <;> linarith
    | .vu i, .vv, _ =>
      change tightHighPrimalX hα_half hα1 hk (thUV hα_half hα1 hk i) < α at hx_lt
      rw [tightHighPrimalX_uv] at hx_lt; split_ifs at hx_lt <;> linarith
    | .vw j, .vz _, rfl =>
      change tightHighPrimalX hα_half hα1 hk (thWZ hα_half hα1 hk j) < α at hx_lt
      rw [tightHighPrimalX_wz] at hx_lt; split_ifs at hx_lt <;> linarith
    | .vv, .vz j, _ =>
      change 0 < tightHighPrimalX hα_half hα1 hk (thVZ hα_half hα1 hk j) at hx_pos
      change tightHighPrimalX hα_half hα1 hk (thVZ hα_half hα1 hk j) < α at hx_lt
      rw [tightHighPrimalX_vz] at hx_pos hx_lt; split_ifs at hx_pos hx_lt <;> linarith
    | .vv, .vw j, _ =>
      change tightHighPrimalX hα_half hα1 hk (thVW hα_half hα1 hk j) < α at hx_lt
      rw [tightHighPrimalX_vw] at hx_lt; split_ifs at hx_lt <;> linarith
    | .vy j, .vz _, rfl =>
      change tightHighPrimalX hα_half hα1 hk (thYZ hα_half hα1 hk j) < α at hx_lt
      rw [tightHighPrimalX_yz] at hx_lt
      have : 0 < (k : K) * (1 - α) / tightHighB α k := by positivity
      linarith
  exact ⟨hα0, TightHighVertex k, inferInstance, inferInstance, G, inferInstance, x₀, f₀, O,
    tightHigh_isSimple hα_half hα1 hk, tightHigh_isDAG hα_half hα1 hk, hproj_basic, hfull_basic,
    hdir_low, hO_opt, hO_pos, hO_le, fun s hs ↦ (tightHigh_xz_pos_and_round_ge hα_half hα1 hk hs).2⟩

/-- The Lemma 3 worst-case ratio sequence `(2k^2 + 5k) / (k^2 + 7k)` converges to `2` as
`k → ∞` (`main.tex:1487-1489`). -/
theorem tendsto_tight_two_ratio :
    Filter.Tendsto (fun k : ℕ ↦ ((2 * k * k + 5 * k : ℝ) / (k * k + 7 * k : ℝ)))
      Filter.atTop (nhds 2) := by
  have h_inv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hnum : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) + 5 * ((1 : ℝ) / (k : ℝ)))
      Filter.atTop (nhds (2 + 5 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h_inv)
  have hden : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + 7 * ((1 : ℝ) / (k : ℝ)))
      Filter.atTop (nhds (1 + 7 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h_inv)
  have hq : Filter.Tendsto
      (fun k : ℕ ↦ ((2 : ℝ) + 5 * ((1 : ℝ) / (k : ℝ))) / (1 + 7 * ((1 : ℝ) / (k : ℝ))))
      Filter.atTop (nhds 2) := by
    have hdiv := hnum.div hden (by norm_num)
    simpa [Pi.div_def] using hdiv
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hden0 : (k : ℝ) * (k : ℝ) + 7 * (k : ℝ) ≠ 0 := by positivity
  field_simp [hk0, hden0]

/-- **Lemma 3 (`th:mcfs_approx_tightness_high`, `main.tex:1418-1490`)**: For every `α ∈ (1/2, 1)`
and every `δ > 0`, there exists a simple DAG `G` with an optimal integral solution `O` and a
projected + direct basic optimal LP solution `(x₀, f₀)` such that *every* LP-optimal solution
`(x, f)` satisfies `(2 - δ) * |O| < |roundedEdges x|`. -/
theorem approx_ratio_tight_two [Archimedean K]
    {α : K} (hα_half : (1 : K) / 2 < α) (hα1 : α < 1) {δ : K} (hδ : 0 < δ) :
    ∃ (hα0 : 0 < α)
      (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : CapacitatedDigraph.{_, 0, 0} K V) (_ : ∀ u v, Fintype (G.Hom u v))
      (x₀ : G.Edge → K) (f₀ : G.Edge → G.Edge → K) (O : Finset G.Edge),
      G.IsSimple ∧ G.IsDAG ∧
      G.IsProjectedBasicLPOptimal α x₀ ∧
      G.IsBasicLPOptimal α (x₀, f₀) ∧
      (∀ e ∈ G.lowEdges α x₀, 0 < f₀ e e) ∧
      G.IsMMCFSOptimal hα0.le O ∧
      (2 - δ) * (O.card : K) < ((G.roundedEdges x₀).card : K) ∧
      ∀ s : G.LPState, G.IsLPOptimal α s →
        (2 - δ) * (O.card : K) < ((G.roundedEdges s.1).card : K) := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (9 / δ)
  let k : ℕ := max 1 k₀
  have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 k₀)
  have hk_gt : 9 / δ < (k : K) := lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_right 1 k₀)
  have hk_pos : (0 : K) < (k : K) := by exact_mod_cast hk
  have h9 : (9 : K) < δ * (k : K) := by have := (div_lt_iff₀ hδ).1 hk_gt; linarith
  obtain ⟨hα0, V, hFV, hDV, G, hFH, x₀, f₀, O, hsimp, hdag, hproj, hfull, hdir, hO_opt,
    _, hO_le, hround_all⟩ := approx_ratio_tight_two_family hα_half hα1 hk
  have hstrict : ∀ s : G.LPState, G.IsLPOptimal α s →
      (2 - δ) * (O.card : K) < ((G.roundedEdges s.1).card : K) := by
    intro s hs
    have hge : (2 * (k : K) * (k : K) + 5 * (k : K)) ≤ ((G.roundedEdges s.1).card : K) := by
      exact_mod_cast hround_all s hs
    have hle : (O.card : K) ≤ (k : K) * (k : K) + 7 * (k : K) := by exact_mod_cast hO_le
    by_cases h2δ : 0 ≤ 2 - δ
    · have h1 : (2 - δ) * (O.card : K) ≤ (2 - δ) * ((k : K) * (k : K) + 7 * (k : K)) :=
        mul_le_mul_of_nonneg_left hle h2δ
      have h2 : (2 - δ) * ((k : K) * (k : K) + 7 * (k : K)) <
          2 * (k : K) * (k : K) + 5 * (k : K) := by
        have hkk : 9 * (k : K) < δ * (k : K) * (k : K) := by
          have := mul_lt_mul_of_pos_right h9 hk_pos; linarith
        have h7 : 0 < 7 * δ * (k : K) := by positivity
        nlinarith
      linarith
    · have hneg : (2 - δ) * (O.card : K) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h2δ) (Nat.cast_nonneg _)
      have hpos : (0 : K) < 2 * (k : K) * (k : K) + 5 * (k : K) := by positivity
      linarith
  exact ⟨hα0, V, hFV, hDV, G, hFH, x₀, f₀, O, hsimp, hdag, hproj, hfull, hdir, hO_opt,
    hstrict (x₀, f₀) hfull.1, hstrict⟩

/-- **Corollary 5 (`th:mcfs_approx_tightness`, `main.tex:1494-1498`)**: Combining Theorem 4 with
Lemmas 2 and 3, the approximation ratio `max(1 / α, 2)` of the LP-rounding algorithm is tight for
every `α ∈ (1/2, 1)` (asymptotically, up to any `δ > 0`) and every `α = 1 / q` with `q ∈ ℕ_{>1}`
(exactly). -/
theorem approx_ratio_tight [Archimedean K] {α : K} (hα0 : 0 < α) (hα1 : α < 1) :
    ((1 / 2 < α → ∀ δ : K, 0 < δ →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
          (G : CapacitatedDigraph.{_, 0, 0} K V) (_ : ∀ u v, Fintype (G.Hom u v))
          (x : G.Edge → K) (f : G.Edge → G.Edge → K) (O : Finset G.Edge),
          G.IsSimple ∧ G.IsDAG ∧
          G.IsProjectedBasicLPOptimal α x ∧ G.IsBasicLPOptimal α (x, f) ∧
          (∀ e ∈ G.lowEdges α x, 0 < f e e) ∧ G.IsMMCFSOptimal hα0.le O ∧
          (max (1 / α) 2 - δ) * (O.card : K) < ((G.roundedEdges x).card : K) ∧
          ((G.roundedEdges x).card : K) ≤ max (1 / α) 2 * (O.card : K)) ∧
      ((∃ q : ℕ, 1 < q ∧ α = 1 / (q : K)) →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
          (G : CapacitatedDigraph.{_, 0, 0} K V) (_ : ∀ u v, Fintype (G.Hom u v))
          (x : G.Edge → K) (f : G.Edge → G.Edge → K) (O : Finset G.Edge),
          G.IsSimple ∧
          G.IsProjectedBasicLPOptimal α x ∧ G.IsBasicLPOptimal α (x, f) ∧
          (∀ e ∈ G.lowEdges α x, 0 < f e e) ∧ G.IsMMCFSOptimal hα0.le O ∧
          0 < O.card ∧
          ((G.roundedEdges x).card : K) = max (1 / α) 2 * (O.card : K))) := by
  refine ⟨fun hhalf δ hδ ↦ ?_, fun ⟨q, hq, hαq⟩ ↦ ?_⟩
  · have hmax : max (1 / α) 2 = 2 := max_eq_right (by rw [div_le_iff₀ hα0]; linarith)
    obtain ⟨_, V, hFV, hDV, G, hFH, x, f, O, hsimp, hdag, hproj, hfull, hdir, hO_opt,
      hgt, _⟩ := approx_ratio_tight_two hhalf hα1 hδ
    have hub := (G.lp_rounding_approx_of_projected_basic hα0 hα1 hproj).2 O hO_opt.1
    rw [hmax]
    exact ⟨V, hFV, hDV, G, hFH, x, f, O, hsimp, hdag, hproj, hfull, hdir, hO_opt, hgt, hmax ▸ hub⟩
  · subst hαq
    have hq_ge2 : (2 : K) ≤ (q : K) := by exact_mod_cast (by omega : 2 ≤ q)
    have hmax : max (1 / ((1 : K) / (q : K))) 2 = 1 / ((1 : K) / (q : K)) := by
      have h1 : (1 : K) / ((1 : K) / (q : K)) = (q : K) := one_div_one_div (q : K)
      rw [h1, max_eq_left hq_ge2]
    obtain ⟨_, _, V, hFV, hDV, G, hFH, x, f, H, hsimp, hproj, hfull, hdir, hH_opt, hH_pos, hEq⟩ :=
      approx_ratio_tight_inv_alpha (K := K) hq
    rw [hmax]
    exact ⟨V, hFV, hDV, G, hFH, x, f, H, hsimp, hproj, hfull, hdir, hH_opt, hH_pos, hEq⟩

end Papers.arxiv_2504_16744
