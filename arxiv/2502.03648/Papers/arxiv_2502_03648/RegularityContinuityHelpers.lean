module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Balázs, Ábel Garab, "Discrete
   Lyapunov functional for cyclic systems of differential equations with time-variable or
   state-dependent delay", arXiv:2502.03648, https://arxiv.org/abs/2502.03648, DOI:
   https://doi.org/10.1016/j.jde.2025.113768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03648.RegularityNeighbourhood

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Local Sign-Change Comparison Helpers on the Regularity Set $\mathcal{R}_a$

Supporting sign-change bounds on monotone intervals, small discrete sets, and regular-neighborhood
subintervals used in the proof of Lemma 2.1(ii) (`tendsto_lyapunovVAt_of_mem_regularSet`).

## Main declarations

- `signChanges_le_one_of_strictMonoOn_or_strictAntiOn`: at most $1$ sign change on any set where
  $f$ is strictly monotone or strictly antitone.
- `signChanges_le_one_of_pair`: at most $1$ sign change on a two-point set $\{x, y\}$.
- `signChanges_triple_le_one_of_opp_ends`: at most $1$ sign change on $\{x, y, z\}$ when
  $f(x) f(z) < 0$.
- `signChanges_congr_mul_pos`: sign-change equality under pointwise positive product.
- `signChanges_Icc_le_of_regularSet_nbhd`: inductive interval comparison
  $\mathrm{sc}(\psi, [u, v]) \le \mathrm{sc}(\varphi, [u, v])$ on a $\mathcal{C}_{\mathbb{K}}^1$
  neighborhood of $\varphi \in \mathcal{R}_a$.
- `signChanges_le_one_of_mono_Icc_and_one`: at most $1$ sign change on subsets of
  $[u_0, 0] \cup \{1\}$ when $f$ is strictly monotone/antitone on $[u_0, 0]$ and $f(u_0) f(1) < 0$.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 2.2 ( (ii)): local sign-change estimates supporting Lemma 2.1(ii).
-/

@[expose] public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

section ContinuityHelpers

/-- Unpacks `signChanges f A ≤ 1` into ruling out a strictly decreasing alternating triple
$x_2 < x_1 < x_0$ in $A$. -/
private lemma signChanges_le_one_of_not_triple {f : ℝ → ℝ} {A : Set ℝ}
    (h : ∀ x₀ x₁ x₂ : ℝ, x₀ ∈ A → x₁ ∈ A → x₂ ∈ A →
      x₁ < x₀ → x₂ < x₁ → f x₁ * f x₀ < 0 → f x₂ * f x₁ < 0 → False) :
    signChanges f A ≤ 1 :=
  signChanges_le_natCast_of_not_isAltSeq fun θ halt ↦
    h (θ 0) (θ 1) (θ 2) (halt.1 0) (halt.1 1) (halt.1 2)
      (halt.2.1 0) (halt.2.1 1) (halt.2.2 0) (halt.2.2 1)

/-- A function that is strictly monotone or strictly antitone on $A$ has at most $1$ sign change
on $A$. -/
lemma signChanges_le_one_of_strictMonoOn_or_strictAntiOn {f : ℝ → ℝ} {A : Set ℝ}
    (hmono : StrictMonoOn f A ∨ StrictAntiOn f A) :
    signChanges f A ≤ 1 := by
  refine signChanges_le_one_of_not_triple fun x₀ x₁ x₂ h0 h1 h2 hlt1 hlt2 hs1 hs2 ↦ ?_
  rcases hmono with hinc | hdec
  · have hf10 : f x₁ < f x₀ := hinc h1 h0 hlt1
    have hf21 : f x₂ < f x₁ := hinc h2 h1 hlt2
    have hf1_neg : f x₁ < 0 := by nlinarith
    have hf2_pos : 0 < f x₂ := by nlinarith
    linarith
  · have hf10 : f x₀ < f x₁ := hdec h1 h0 hlt1
    have hf21 : f x₁ < f x₂ := hdec h2 h1 hlt2
    have hf1_pos : 0 < f x₁ := by nlinarith
    have hf2_neg : f x₂ < 0 := by nlinarith
    linarith

/-- Any set of at most $2$ real points has at most $1$ sign change. -/
lemma signChanges_le_one_of_pair {f : ℝ → ℝ} (x y : ℝ) :
    signChanges f {x, y} ≤ 1 := by
  refine signChanges_le_one_of_not_triple fun x₀ x₁ x₂ h0 h1 h2 hlt1 hlt2 _ _ ↦ ?_
  simp only [mem_insert_iff, mem_singleton_iff] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-- Any set of at most $3$ real points $\{x, y, z\}$ with $x < y < z$ and $f(x) f(z) < 0$ has
`signChanges f {x, y, z} ≤ 1`. -/
lemma signChanges_triple_le_one_of_opp_ends {f : ℝ → ℝ} {x y z : ℝ}
    (hxy : x < y) (hyz : y < z) (hopp : f x * f z < 0) :
    signChanges f {x, y, z} ≤ 1 := by
  refine signChanges_le_one_of_not_triple fun x₀ x₁ x₂ h0 h1 h2 hlt1 hlt2 hs1 hs2 ↦ ?_
  simp only [mem_insert_iff, mem_singleton_iff] at h0 h1 h2
  have hθ0 : x₀ = z := by
    rcases h0 with h0 | h0 | h0 <;>
      rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 <;> linarith
  have hθ1 : x₁ = y := by
    rcases h0 with h0 | h0 | h0 <;>
      rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 <;> linarith
  have hθ2 : x₂ = x := by
    rcases h0 with h0 | h0 | h0 <;>
      rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 <;> linarith
  rw [hθ0, hθ1] at hs1
  rw [hθ1, hθ2] at hs2
  have hy_ne : f y ≠ 0 := fun h ↦ by simp [h] at hs1
  have hsq : 0 < f y ^ 2 := sq_pos_of_ne_zero hy_ne
  have hp := mul_pos_of_neg_of_neg hs1 hs2
  have hid : (f y * f z) * (f x * f y) = f y ^ 2 * (f x * f z) := by ring
  rw [hid] at hp
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hsq.le hopp.le) hp

/-- Two functions whose pointwise product is strictly positive on $A$ have the same number of
sign changes on $A$. -/
lemma signChanges_congr_mul_pos {φ ψ : ℝ → ℝ} {A : Set ℝ}
    (h : ∀ s ∈ A, 0 < ψ s * φ s) :
    signChanges ψ A = signChanges φ A := by
  refine signChanges_congr_sign fun x hx y hy ↦ ?_
  have hx' := h x hx
  have hy' := h y hy
  have hp := mul_pos hx' hy'
  have hid : (ψ x * φ x) * (ψ y * φ y) = (ψ x * ψ y) * (φ x * φ y) := by ring
  rw [hid] at hp
  constructor
  · intro hψ_neg
    by_contra hφ_ge; push Not at hφ_ge
    exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hψ_neg.le hφ_ge) hp
  · intro hφ_neg
    by_contra hψ_ge; push Not at hψ_ge
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hψ_ge hφ_neg.le) hp

/-- Interval sign-change comparison on $[u, v] \subseteq [\max(-r, a - \varepsilon_1), 0]$ when
$u, v \notin \bigcup_{z \in Z} (z - \varepsilon_1, z + \varepsilon_1)$: by strong induction on the
number of zeros of $\varphi$ in $(u, v)$, $\mathrm{sc}(\psi, [u, v]) \le
\mathrm{sc}(\varphi, [u, v])$. -/
lemma signChanges_Icc_le_of_regularSet_nbhd {r a ε₁ : ℝ}
    (hε₁ : 0 < ε₁) {N : ℕ} {φ ψ : PhaseSpace r N} (hφ : IsC1Segment r N φ)
    {Zfin : Finset ℝ} (hZ_mem : ∀ s, s ∈ Zfin ↔ s ∈ truncKSet a N ∧ extendByZero r N φ s = 0)
    (hZ_sep : ∀ z₁ ∈ Zfin, ∀ z₂ ∈ Zfin, z₁ ≠ z₂ → 4 * ε₁ < |z₁ - z₂|)
    (hZ_deriv : ∀ z ∈ Zfin, z ∈ Icc a 0 →
      2 * ε₁ ≤ |segDeriv r N φ z| ∧
      ∀ s ∈ Icc (-r) 0, |s - z| ≤ 2 * ε₁ →
        0 < segDeriv r N φ s * segDeriv r N φ z ∧ ε₁ ≤ |segDeriv r N φ s|)
    (hKout_same : ∀ s ∈ truncKSet (max (-r) (a - ε₁)) N \ ⋃ z ∈ Zfin, Ioo (z - ε₁) (z + ε₁),
      0 < extendByZero r N ψ s * extendByZero r N φ s)
    (hZ_mono : ∀ z ∈ Zfin, z ∈ Icc a 0 →
      ∀ u v : ℝ, u ∈ Icc (-r) 0 → v ∈ Icc (-r) 0 →
        |u - z| ≤ ε₁ → |v - z| ≤ ε₁ → u ≤ v →
        StrictMonoOn (extendByZero r N ψ) (Icc u v) ∨
          StrictAntiOn (extendByZero r N ψ) (Icc u v)) :
    ∀ (k : ℕ) (u v : ℝ),
      (Zfin.filter (fun z ↦ z ∈ Ioo u v)).card ≤ k →
      max (-r) (a - ε₁) ≤ u → v ≤ 0 → u ≤ v →
      (∀ z ∈ Zfin, u ∉ Ioo (z - ε₁) (z + ε₁)) →
      (∀ z ∈ Zfin, v ∉ Ioo (z - ε₁) (z + ε₁)) →
      signChanges (extendByZero r N ψ) (Icc u v) ≤
        signChanges (extendByZero r N φ) (Icc u v) := by
  classical
  have hφ_cont : ContinuousOn (extendByZero r N φ) (Icc (-r) 0) := hφ.continuousOn
  intro k
  induction k with
  | zero =>
    intro u v hcard hu_low hv_hi huv hu_out hv_out
    have hno_z : ∀ z ∈ Zfin, z ∉ Ioo u v := by
      intro z hz hzIoo
      have hpos : 0 < (Zfin.filter (fun w ↦ w ∈ Ioo u v)).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzIoo⟩⟩
      omega
    refine (signChanges_congr_mul_pos fun s hs ↦ ?_).le
    refine hKout_same s ⟨Or.inl ⟨hu_low.trans hs.1, hs.2.trans hv_hi⟩, ?_⟩
    simp only [mem_iUnion, mem_Ioo, not_exists, not_and]
    intro z hz h1 h2
    have hzu : z ≤ u := by
      by_contra hgt; push Not at hgt
      have hzv : v ≤ z := by
        by_contra hlt; push Not at hlt
        exact hno_z z hz ⟨hgt, hlt⟩
      exact hv_out z hz ⟨by linarith [h1, hs.2], by linarith [hzv, hε₁]⟩
    exact hu_out z hz ⟨by linarith [hzu, hε₁], by linarith [hs.1, h2]⟩
  | succ k ih =>
    intro u v hcard hu_low hv_hi huv hu_out hv_out
    by_cases hemp : (Zfin.filter (fun z ↦ z ∈ Ioo u v)).Nonempty
    · obtain ⟨z, hz_filt⟩ := hemp
      obtain ⟨hz, hzIoo⟩ := Finset.mem_filter.mp hz_filt
      have hzu_le : u ≤ z - ε₁ := by
        by_contra hgt; push Not at hgt
        exact hu_out z hz ⟨hgt, by linarith [hzIoo.1]⟩
      have hzv_le : z + ε₁ ≤ v := by
        by_contra hgt; push Not at hgt
        exact hv_out z hz ⟨by linarith [hzIoo.2], hgt⟩
      have hz_Icc_a : z ∈ Icc a 0 := by
        rcases ((hZ_mem z).mp hz).1 with hIcc | ⟨p, hp, rfl⟩
        · exact hIcc
        · exfalso; have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.1; linarith [hzIoo.2]
      have hz0 : extendByZero r N φ z = 0 := ((hZ_mem z).mp hz).2
      have hzm_Kout : z - ε₁ ∈
          truncKSet (max (-r) (a - ε₁)) N \ ⋃ w ∈ Zfin, Ioo (w - ε₁) (w + ε₁) := by
        refine ⟨Or.inl ⟨hu_low.trans hzu_le, by linarith [hzIoo.2]⟩, ?_⟩
        simp only [mem_iUnion, mem_Ioo, not_exists, not_and]
        intro w hw h1 h2
        by_cases hwz : w = z
        · subst hwz; linarith
        · have hsep := hZ_sep w hw z hz hwz
          rw [lt_abs] at hsep; rcases hsep with hsep | hsep <;> linarith
      have hzp_Kout : z + ε₁ ∈
          truncKSet (max (-r) (a - ε₁)) N \ ⋃ w ∈ Zfin, Ioo (w - ε₁) (w + ε₁) := by
        refine ⟨Or.inl ⟨by linarith [hzIoo.1], hzv_le.trans hv_hi⟩, ?_⟩
        simp only [mem_iUnion, mem_Ioo, not_exists, not_and]
        intro w hw h1 h2
        by_cases hwz : w = z
        · subst hwz; linarith
        · have hsep := hZ_sep w hw z hz hwz
          rw [lt_abs] at hsep; rcases hsep with hsep | hsep <;> linarith
      have hzm_out : ∀ w ∈ Zfin, z - ε₁ ∉ Ioo (w - ε₁) (w + ε₁) := by
        have h2 := hzm_Kout.2; simp only [mem_iUnion, mem_Ioo, not_exists, not_and] at h2
        exact fun w hw h ↦ h2 w hw h.1 h.2
      have hzp_out : ∀ w ∈ Zfin, z + ε₁ ∉ Ioo (w - ε₁) (w + ε₁) := by
        have h2 := hzp_Kout.2; simp only [mem_iUnion, mem_Ioo, not_exists, not_and] at h2
        exact fun w hw h ↦ h2 w hw h.1 h.2
      have hzm_ne_φ : extendByZero r N φ (z - ε₁) ≠ 0 :=
        fun h ↦ by have := hKout_same _ hzm_Kout; simp [h] at this
      have hzp_ne_φ : extendByZero r N φ (z + ε₁) ≠ 0 :=
        fun h ↦ by have := hKout_same _ hzp_Kout; simp [h] at this
      have hzm_ne_ψ : extendByZero r N ψ (z - ε₁) ≠ 0 :=
        fun h ↦ by have := hKout_same _ hzm_Kout; simp [h] at this
      have hzp_ne_ψ : extendByZero r N ψ (z + ε₁) ≠ 0 :=
        fun h ↦ by have := hKout_same _ hzp_Kout; simp [h] at this
      -- Opposite signs of φ(z - ε₁) and φ(z + ε₁) by MVT:
      have hopp_φ : extendByZero r N φ (z - ε₁) * extendByZero r N φ (z + ε₁) < 0 := by
        have hzm_ge : -r ≤ z - ε₁ := (le_max_left _ _).trans (hu_low.trans hzu_le)
        have hzp_le : z + ε₁ ≤ 0 := hzv_le.trans hv_hi
        have hsub_z : Icc (z - ε₁) (z + ε₁) ⊆ Icc (-r) 0 := Icc_subset_Icc hzm_ge hzp_le
        obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope (extendByZero r N φ)
          (segDeriv r N φ) (by linarith : z - ε₁ < z)
          (hφ_cont.mono (Icc_subset_Icc hzm_ge (by linarith)))
          (fun s hs ↦ ((hasDerivWithinAt_extendByZero N hφ
            (Icc_subset_Icc hzm_ge (by linarith) (Ioo_subset_Icc_self hs))).mono
            (Icc_subset_Icc hzm_ge (by linarith))).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
        obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope (extendByZero r N φ)
          (segDeriv r N φ) (by linarith : z < z + ε₁)
          (hφ_cont.mono (Icc_subset_Icc (by linarith) hzp_le))
          (fun s hs ↦ ((hasDerivWithinAt_extendByZero N hφ
            (Icc_subset_Icc (by linarith) hzp_le (Ioo_subset_Icc_self hs))).mono
            (Icc_subset_Icc (by linarith) hzp_le)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
        rw [hz0, zero_sub, sub_sub_cancel, neg_div] at hξ₁_eq
        rw [hz0, sub_zero, add_sub_cancel_left] at hξ₂_eq
        have hξ₁_same : 0 < segDeriv r N φ ξ₁ * segDeriv r N φ z :=
          ((hZ_deriv z hz hz_Icc_a).2 ξ₁ (hsub_z ⟨hξ₁.1.le, by linarith [hξ₁.2]⟩)
            (by rw [abs_le]; constructor <;> linarith [hξ₁.1, hξ₁.2])).1
        have hξ₂_same : 0 < segDeriv r N φ ξ₂ * segDeriv r N φ z :=
          ((hZ_deriv z hz hz_Icc_a).2 ξ₂ (hsub_z ⟨by linarith [hξ₂.1], hξ₂.2.le⟩)
            (by rw [abs_le]; constructor <;> linarith [hξ₂.1, hξ₂.2])).1
        have h1_eq : extendByZero r N φ (z - ε₁) = -ε₁ * segDeriv r N φ ξ₁ := by
          have := congrArg (· * ε₁) hξ₁_eq; field_simp at this ⊢; linarith
        have h2_eq : extendByZero r N φ (z + ε₁) = ε₁ * segDeriv r N φ ξ₂ := by
          have := congrArg (· * ε₁) hξ₂_eq; field_simp at this ⊢; linarith
        rw [h1_eq, h2_eq]
        have hmul12 : 0 < segDeriv r N φ ξ₁ * segDeriv r N φ ξ₂ := by
          have hp := mul_pos hξ₁_same hξ₂_same
          have hsq : 0 < segDeriv r N φ z ^ 2 :=
            sq_pos_of_ne_zero (by
              have := (hZ_deriv z hz hz_Icc_a).1; intro h0; simp [h0] at this; linarith)
          have hid : (segDeriv r N φ ξ₁ * segDeriv r N φ z) *
              (segDeriv r N φ ξ₂ * segDeriv r N φ z) =
              segDeriv r N φ z ^ 2 * (segDeriv r N φ ξ₁ * segDeriv r N φ ξ₂) := by ring
          rw [hid] at hp
          by_contra hle; push Not at hle
          exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hsq.le hle) hp
        have hneg_prod := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε₁)
          (mul_pos hε₁ hmul12)
        exact (congrArg (· < 0) (by ring)).mpr hneg_prod
      -- Split [u, v] at z - ε₁ and z + ε₁:
      have hsplit_ψ1 := signChanges_eq_add_of_ne_zero (φ := extendByZero r N ψ)
        (A := Icc u v) (a := z - ε₁) ⟨hzu_le, by linarith⟩ hzm_ne_ψ
      have hL1 : Icc u v ∩ Iic (z - ε₁) = Icc u (z - ε₁) := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩
      have hR1 : Icc u v ∩ Ici (z - ε₁) = Icc (z - ε₁) v := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
      rw [hL1, hR1] at hsplit_ψ1
      have hsplit_ψ2 := signChanges_eq_add_of_ne_zero (φ := extendByZero r N ψ)
        (A := Icc (z - ε₁) v) (a := z + ε₁) ⟨by linarith, hzv_le⟩ hzp_ne_ψ
      have hL2 : Icc (z - ε₁) v ∩ Iic (z + ε₁) = Icc (z - ε₁) (z + ε₁) := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩
      have hR2 : Icc (z - ε₁) v ∩ Ici (z + ε₁) = Icc (z + ε₁) v := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
      rw [hL2, hR2] at hsplit_ψ2
      have hsplit_φ1 := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ)
        (A := Icc u v) (a := z - ε₁) ⟨hzu_le, by linarith⟩ hzm_ne_φ
      rw [hL1, hR1] at hsplit_φ1
      have hsplit_φ2 := signChanges_eq_add_of_ne_zero (φ := extendByZero r N φ)
        (A := Icc (z - ε₁) v) (a := z + ε₁) ⟨by linarith, hzv_le⟩ hzp_ne_φ
      rw [hL2, hR2] at hsplit_φ2
      -- Monotonicity on [z - ε₁, z + ε₁] gives sc(ψ, ...) ≤ 1 ≤ sc(φ, ...):
      have hmid_ψ : signChanges (extendByZero r N ψ) (Icc (z - ε₁) (z + ε₁)) ≤ 1 :=
        signChanges_le_one_of_strictMonoOn_or_strictAntiOn
          (hZ_mono z hz hz_Icc_a (z - ε₁) (z + ε₁)
            ⟨(le_max_left _ _).trans (hu_low.trans hzu_le), by linarith⟩
            ⟨by linarith [(le_max_left _ _).trans (hu_low.trans hzu_le)], hzv_le.trans hv_hi⟩
            (by simp only [sub_sub_cancel_left, abs_of_neg (neg_lt_zero.mpr hε₁), neg_neg, le_rfl])
            (by simp only [add_sub_cancel_left, abs_of_pos hε₁, le_rfl]) (by linarith))
      have hmid_φ : (1 : ℕ∞) ≤ signChanges (extendByZero r N φ) (Icc (z - ε₁) (z + ε₁)) := by
        let θ : Fin 2 → ℝ := ![z + ε₁, z - ε₁]
        have halt : IsAltSeq (extendByZero r N φ) (Icc (z - ε₁) (z + ε₁)) 1 θ := by
          refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
          · fin_cases i <;> dsimp [θ] <;> constructor <;> linarith
          · fin_cases i; dsimp [θ]; linarith
          · fin_cases i; dsimp [θ]; exact hopp_φ
        exact natCast_le_signChanges_of_isAltSeq halt
      -- Apply IH to [u, z - ε₁] and [z + ε₁, v]:
      have hcard_L : (Zfin.filter (fun w ↦ w ∈ Ioo u (z - ε₁))).card ≤ k := by
        have hsub : Zfin.filter (fun w ↦ w ∈ Ioo u (z - ε₁)) ⊂
            Zfin.filter (fun w ↦ w ∈ Ioo u v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hwZ, hwIoo⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨hwZ, ⟨hwIoo.1, by linarith [hwIoo.2]⟩⟩
          · have hz_in : z ∈ Zfin.filter (fun w ↦ w ∈ Ioo u (z - ε₁)) := by
              rw [heq]; exact hz_filt
            have := (Finset.mem_filter.mp hz_in).2.2
            linarith
        exact Nat.lt_succ_iff.mp ((Finset.card_lt_card hsub).trans_le hcard)
      have hcard_R : (Zfin.filter (fun w ↦ w ∈ Ioo (z + ε₁) v)).card ≤ k := by
        have hsub : Zfin.filter (fun w ↦ w ∈ Ioo (z + ε₁) v) ⊂
            Zfin.filter (fun w ↦ w ∈ Ioo u v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hwZ, hwIoo⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨hwZ, ⟨by linarith [hwIoo.1], hwIoo.2⟩⟩
          · have hz_in : z ∈ Zfin.filter (fun w ↦ w ∈ Ioo (z + ε₁) v) := by
              rw [heq]; exact hz_filt
            have := (Finset.mem_filter.mp hz_in).2.1
            linarith
        exact Nat.lt_succ_iff.mp ((Finset.card_lt_card hsub).trans_le hcard)
      have hL_le := ih u (z - ε₁) hcard_L hu_low (by linarith) hzu_le hu_out hzm_out
      have hR_le := ih (z + ε₁) v hcard_R (by linarith) hv_hi hzv_le hzp_out hv_out
      rw [hsplit_ψ1, hsplit_ψ2, hsplit_φ1, hsplit_φ2]
      exact add_le_add hL_le (add_le_add (hmid_ψ.trans hmid_φ) hR_le)
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hcard0 : (Zfin.filter (fun z ↦ z ∈ Ioo u v)).card ≤ 0 := by rw [hemp]; simp
      exact ih u v (hcard0.trans (Nat.zero_le k)) hu_low hv_hi huv hu_out hv_out

/-- If $f$ is strictly monotone or strictly antitone on $[u_0, 0]$ ($u_0 < 0$) and
$f(u_0) f(1) < 0$, then any subset $A \subseteq [u_0, 0] \cup \{1\}$ has
$\mathrm{sc}(f, A) \le 1$. -/
lemma signChanges_le_one_of_mono_Icc_and_one {f : ℝ → ℝ} {u₀ : ℝ} {A : Set ℝ}
    (hmono : StrictMonoOn f (Icc u₀ 0) ∨ StrictAntiOn f (Icc u₀ 0))
    (hopp : f u₀ * f 1 < 0)
    (hA : ∀ x ∈ A, x ∈ Icc u₀ 0 ∨ x = 1) :
    signChanges f A ≤ 1 := by
  refine signChanges_le_one_of_not_triple fun x₀ x₁ x₂ h0 h1 h2 hlt1 hlt2 hs1 hs2 ↦ ?_
  rcases hA x₀ h0 with h0Icc | h0_one
  · have h1Icc : x₁ ∈ Icc u₀ 0 := by
      rcases hA x₁ h1 with h | h
      · exact h
      · linarith [h0Icc.2]
    have h2Icc : x₂ ∈ Icc u₀ 0 := by
      rcases hA x₂ h2 with h | h
      · exact h
      · linarith [h1Icc.2]
    let θ : Fin 3 → ℝ := ![x₀, x₁, x₂]
    have halt' : IsAltSeq f (Icc u₀ 0) 2 θ := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> dsimp [θ] <;> assumption
      · fin_cases i <;> dsimp [θ] <;> assumption
      · fin_cases i <;> dsimp [θ] <;> assumption
    exact not_lt_of_ge (signChanges_le_one_of_strictMonoOn_or_strictAntiOn hmono)
      (lt_of_lt_of_le (by decide : (1 : ℕ∞) < (2 : ℕ)) (natCast_le_signChanges_of_isAltSeq halt'))
  · rw [h0_one] at hs1
    have h1Icc : x₁ ∈ Icc u₀ 0 := by
      rcases hA x₁ h1 with h | h
      · exact h
      · linarith
    have h2Icc : x₂ ∈ Icc u₀ 0 := by
      rcases hA x₂ h2 with h | h
      · exact h
      · linarith [h1Icc.2]
    have hu₀_le : u₀ ≤ x₂ := h2Icc.1
    have hu₀_ne : u₀ ≠ x₂ := by
      intro heq
      rw [← heq] at hs2
      have h1_ne : f x₁ ≠ 0 := fun h ↦ by simp [h] at hs1
      have hsq : 0 < f x₁ ^ 2 := sq_pos_of_ne_zero h1_ne
      have hp := mul_pos_of_neg_of_neg hs1 hs2
      have hid : (f x₁ * f 1) * (f u₀ * f x₁) = f x₁ ^ 2 * (f u₀ * f 1) := by ring
      rw [hid] at hp
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hsq.le hopp.le) hp
    have hu₀_lt : u₀ < x₂ := lt_of_le_of_ne hu₀_le hu₀_ne
    have hu₀Icc : u₀ ∈ Icc u₀ 0 := ⟨le_rfl, le_of_lt (hu₀_lt.trans (lt_of_lt_of_le hlt2 h1Icc.2))⟩
    have hf1_ne : f 1 ≠ 0 := fun h ↦ by simp [h] at hopp
    rcases lt_or_gt_of_ne hf1_ne with hf1_neg | hf1_pos
    · have hfu_pos : 0 < f u₀ := by nlinarith
      have hfθ1_pos : 0 < f x₁ := by nlinarith
      have hfθ2_neg : f x₂ < 0 := by nlinarith
      rcases hmono with hinc | hdec
      · exact not_lt_of_ge (by linarith) (hinc hu₀Icc h2Icc hu₀_lt)
      · exact not_lt_of_ge (hfθ2_neg.le.trans hfθ1_pos.le) (hdec h2Icc h1Icc hlt2)
    · have hfu_neg : f u₀ < 0 := by nlinarith
      have hfθ1_neg : f x₁ < 0 := by nlinarith
      have hfθ2_pos : 0 < f x₂ := by nlinarith
      rcases hmono with hinc | hdec
      · exact not_lt_of_ge (hfθ1_neg.le.trans hfθ2_pos.le) (hinc h2Icc h1Icc hlt2)
      · exact not_lt_of_ge (hfu_neg.le.trans hfθ2_pos.le) (hdec hu₀Icc h2Icc hu₀_lt)

end ContinuityHelpers

end Papers.arxiv_2502_03648
