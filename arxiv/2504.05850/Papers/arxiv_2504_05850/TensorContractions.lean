module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.LoopStringForms
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Metric and External-Vector Tensor Contractions

Formalizes the Kronecker-delta metric tensors $g^{\pi}$, two-point tensors
$g^{\pi^0} \hat z_1^{\pi^1}$, canonical frame vectors $\hat z_1, \hat z_2$ (`\label{eqzdef}`),
scalar-product identities (`\label{zij}`), and three-point tensors
$g^{\pi^0} \hat z_1^{\pi^1} \hat z_2^{\pi^2}$, proving that full index contraction reproduces
the loop-string bilinear forms $\langle \pi_1, \pi_2 \rangle_k$ ($k = 0, 1, 2$).

## Main declarations

* `pairTensor`, `pairTensor0`, `pairTensor1`, `pairTensor2`, `openStringPairProd`.
* `sum_pairTensor_mul_prod_eq`: master contraction identity over any commutative ring.
* `sum_pairTensor0_mul_eq_real`, `sum_pairTensor0_mul_eq`.
* `sum_pairTensor1_mul_eq_real`, `sum_pairTensor1_mul_eq`.
* `z1Vec`, `z2Vec`, `sum_pairTensor2_bilinear_mul_eq`, `sum_pairTensor2_mul_eq`,
  `sum_pairTensor2_canonical_mul_eq`, `sum_pairTensor2_canonical_bilinear_mul_eq`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 4
(lines 480--489), Section 5 (`\label{gzpi}`, lines 578--581 & 615--631), and Section 6
(`\label{eqzdef}`, `\label{zij}`, lines 695--731 & 748--758).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_05850

section TensorDefinitions

variable {I : Type*}

/-- Kronecker-delta pair tensor `∏_{{i, j}} δ_{α i, α j}` for an involution `σ : Equiv.Perm I`
with `hσ : Function.Involutive σ`. -/
noncomputable def pairTensor (R : Type*) [CommRing R] [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (hσ : Function.Involutive σ) (D : ℕ) (α : I → Fin D) : R := by
  classical
  let S : Finset I := Finset.univ.filter fun x => σ x ≠ x
  have hiff : ∀ x, σ x ∈ S ↔ x ∈ S := fun x => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h hx => h (by rw [hx, hx]), fun h hx => h (by rw [← hx, hσ x])⟩
  let M : TauCeti.PerfectMatching S :=
    TauCeti.PerfectMatching.mk (σ.subtypePerm hiff)
      (fun x => Subtype.ext (hσ x.1))
      (fun x h => (Finset.mem_filter.mp x.2).2 (congrArg Subtype.val h))
  exact ∏ q : Quotient (Equiv.Perm.SameCycle.setoid M.val),
    Quotient.liftOn q
      (fun x => if α x.1 = α (M.val x).1 then (1 : R) else 0)
      (fun x₁ x₂ h => by
        rcases (involutive_sameCycle_iff M.val M.apply_apply x₁ x₂).mp h with rfl | rfl
        · rfl
        · rw [M.apply_apply x₁]
          simp_rw [eq_comm])

/-- Characterization of `pairTensor` as an indicator `if ∀ x, α (σ x) = α x then 1 else 0`. -/
theorem pairTensor_eq_ite (R : Type*) [CommRing R] [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (hσ : Function.Involutive σ) (D : ℕ) (α : I → Fin D) :
    pairTensor R σ hσ D α = if ∀ x, α (σ x) = α x then 1 else 0 := by
  classical
  dsimp only [pairTensor]
  split_ifs with h
  · refine Finset.prod_eq_one fun q _ => ?_
    induction q using Quotient.ind with | _ x
    change (if α x.1 = α _ then (1 : R) else 0) = 1
    rw [TauCeti.PerfectMatching.val_mk, Equiv.Perm.subtypePerm_apply, ite_eq_left (h x.1).symm]
  · push Not at h
    obtain ⟨x, hx⟩ := h
    have hxS : σ x ≠ x := fun hfx => hx (congrArg α hfx)
    let S : Finset I := Finset.univ.filter fun y => σ y ≠ y
    have hxmem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩
    refine Finset.prod_eq_zero (Finset.mem_univ (Quotient.mk'' ⟨x, hxmem⟩)) ?_
    change (if α x = α _ then (1 : R) else 0) = 0
    rw [TauCeti.PerfectMatching.val_mk, Equiv.Perm.subtypePerm_apply, ite_eq_right (Ne.symm hx)]

/-- For the identity involution `1`, `pairTensor` evaluates identically to `1`. -/
@[simp]
theorem pairTensor_one (R : Type*) [CommRing R] [Fintype I] [DecidableEq I]
    (D : ℕ) (α : I → Fin D) :
    pairTensor R (1 : Equiv.Perm I) (fun _ => rfl) D α = 1 :=
  (pairTensor_eq_ite R (1 : Equiv.Perm I) (fun _ => rfl) D α).trans (by simp)

/-- Index-labeled tensor product `T_π : (I → Fin D) → R` for `π : PairPartition0 I`. -/
noncomputable def pairTensor0 (R : Type*) [CommRing R] [Fintype I] [DecidableEq I]
    (π : PairPartition0 I) (D : ℕ) (α : I → Fin D) : R :=
  pairTensor R π.toPerfectMatching.val π.involutive D α

/-- Unfolding `pairTensor0`. -/
theorem pairTensor0_def (R : Type*) [CommRing R] [Fintype I] [DecidableEq I]
    (π : PairPartition0 I) (D : ℕ) (α : I → Fin D) :
    pairTensor0 R π D α = pairTensor R π.toPerfectMatching.val π.involutive D α := rfl

/-- Index-labeled tensor product `T_π : (I → Fin D) → R` for `π : PairPartition1 I` and vector
`u : EuclideanSpace R (Fin D)`. -/
noncomputable def pairTensor1 (R : Type*) [RCLike R] [Fintype I] [DecidableEq I] {D : ℕ}
    (u : EuclideanSpace R (Fin D)) (π : PairPartition1 I) (α : I → Fin D) : R :=
  pairTensor R π.pair π.involutive D α *
    ∏ x ∈ Finset.univ.filter fun x => π.pair x = x, u (α x)

/-- Unfolding `pairTensor1`. -/
theorem pairTensor1_def (R : Type*) [RCLike R] [Fintype I] [DecidableEq I] {D : ℕ}
    (u : EuclideanSpace R (Fin D)) (π : PairPartition1 I) (α : I → Fin D) :
    pairTensor1 R u π α = pairTensor R π.pair π.involutive D α *
      ∏ x ∈ Finset.univ.filter fun x => π.pair x = x, u (α x) := rfl

/-- Index-labeled tensor product `T_π : (I → Fin D) → R` for `π : PairPartition2 I` and vectors
`v : Fin 2 → EuclideanSpace R (Fin D)`. -/
noncomputable def pairTensor2 (R : Type*) [RCLike R] [Fintype I] [DecidableEq I] {D : ℕ}
    (v : Fin 2 → EuclideanSpace R (Fin D)) (π : PairPartition2 I) (α : I → Fin D) : R := by
  classical
  exact pairTensor R π.pair π.involutive D α *
    ∏ x ∈ Finset.univ.filter fun x => π.pair x = x,
      if hx : π.pair x = x then v (fixedSlot π ⟨x, hx⟩) (α x) else 1

/-- Unfolding `pairTensor2`. -/
theorem pairTensor2_def (R : Type*) [RCLike R] [Fintype I] [DecidableEq I] {D : ℕ}
    (v : Fin 2 → EuclideanSpace R (Fin D)) (π : PairPartition2 I) (α : I → Fin D) :
    pairTensor2 R v π α = pairTensor R π.pair π.involutive D α *
      @Finset.prod I R _
        (@Finset.filter I (fun x => π.pair x = x) (by classical infer_instance) Finset.univ)
        (fun x => by
          classical
          exact if hx : π.pair x = x then v (fixedSlot π ⟨x, hx⟩) (α x) else 1) := by
  classical
  rfl

/-- Product over open strings of `(σ₁, σ₂)` of the endpoint inner products
`∑ μ : Fin D, W v μ * W (M v) μ`. -/
noncomputable def openStringPairProd (R : Type*) [CommRing R] [Fintype I] [DecidableEq I]
    (σ₁ σ₂ : Equiv.Perm I) (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂)
    (D : ℕ) (w₁ w₂ : I → Fin D → R) : R := by
  classical
  let M := openStringMatching hσ₁ hσ₂
  let W : ({x : I // σ₁ x = x} ⊕ {y : I // σ₂ y = y}) → Fin D → R :=
    fun v μ => Sum.elim (fun x : {x : I // σ₁ x = x} => w₁ x.1 μ)
      (fun y : {y : I // σ₂ y = y} => w₂ y.1 μ) v
  exact ∏ q : Quotient (Equiv.Perm.SameCycle.setoid M.val),
    Quotient.liftOn q
      (fun v => ∑ μ : Fin D, W v μ * W (M.val v) μ)
      (fun v₁ v₂ h => by
        rcases (involutive_sameCycle_iff M.val M.apply_apply v₁ v₂).mp h with rfl | rfl
        · rfl
        · rw [M.apply_apply v₁]
          simp_rw [mul_comm])

end TensorDefinitions

section MasterContraction

variable {I : Type*}

/-- Master factorization identity for contracting two involutions `σ₁, σ₂` with endpoint
weights `w₁, w₂ : I → Fin D → R` over any commutative ring `R`. -/
theorem sum_pairTensor_mul_prod_eq (R : Type*) [CommRing R] [Fintype I] [DecidableEq I]
    (σ₁ σ₂ : Equiv.Perm I) (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂)
    (D : ℕ) (w₁ w₂ : I → Fin D → R) :
    (∑ α : I → Fin D,
      pairTensor R σ₁ hσ₁ D α * pairTensor R σ₂ hσ₂ D α *
        (∏ x ∈ Finset.univ.filter fun x => σ₁ x = x, w₁ x (α x)) *
        (∏ y ∈ Finset.univ.filter fun y => σ₂ y = y, w₂ y (α y))) =
    (D : R) ^ loopCount σ₁ σ₂ * openStringPairProd R σ₁ σ₂ hσ₁ hσ₂ D w₁ w₂ := by
  classical
  let Q := MulAction.orbitRel.Quotient (pairClosure σ₁ σ₂) I
  let M := openStringMatching hσ₁ hσ₂
  let W : ({x : I // σ₁ x = x} ⊕ {y : I // σ₂ y = y}) → Fin D → R :=
    fun v μ => Sum.elim (fun x : {x : I // σ₁ x = x} => w₁ x.1 μ)
      (fun y : {y : I // σ₂ y = y} => w₂ y.1 μ) v
  have hconst_inv : ∀ α : I → Fin D,
      (∀ x, α (σ₁ x) = α x) → (∀ x, α (σ₂ x) = α x) →
        ∀ x y : I, (Quotient.mk'' x : Q) = Quotient.mk'' y → α x = α y := by
    intro α h1 h2 x y hxy
    have hcl : ∀ g ∈ pairClosure σ₁ σ₂, ∀ z, α (g z) = α z := by
      apply Subgroup.closure_induction
      · rintro k (hk | hk) z
        · rw [hk]
          exact h1 z
        · rw [hk]
          exact h2 z
      · exact fun _ => rfl
      · intro g₁ g₂ _ _ ih₁ ih₂ z
        rw [Equiv.Perm.mul_apply, ih₁ (g₂ z), ih₂ z]
      · rintro g _ ih z
        have hback := ih (g⁻¹ z)
        simpa using hback.symm
    obtain ⟨⟨g, hg⟩, hgy⟩ := Quotient.exact hxy
    change g y = x at hgy
    subst hgy
    exact hcl g hg y
  have hterm : ∀ α : I → Fin D,
      pairTensor R σ₁ hσ₁ D α * pairTensor R σ₂ hσ₂ D α *
        (∏ x ∈ Finset.univ.filter fun x => σ₁ x = x, w₁ x (α x)) *
        (∏ y ∈ Finset.univ.filter fun y => σ₂ y = y, w₂ y (α y)) =
      if (∀ x, α (σ₁ x) = α x) ∧ (∀ x, α (σ₂ x) = α x) then
        ∏ v : {x : I // σ₁ x = x} ⊕ {y : I // σ₂ y = y}, W v (α (endpointVal σ₁ σ₂ v))
      else 0 := by
    intro α
    rw [pairTensor_eq_ite R σ₁ hσ₁ D α, pairTensor_eq_ite R σ₂ hσ₂ D α]
    by_cases h1 : ∀ x, α (σ₁ x) = α x <;> by_cases h2 : ∀ x, α (σ₂ x) = α x
    · rw [ite_eq_left h1, ite_eq_left h2, one_mul, one_mul, ite_eq_left ⟨h1, h2⟩,
        Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun a _ => ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.prod_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun a _ => ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
          (fun _ _ => rfl)
    · rw [ite_eq_right h2, mul_zero, zero_mul, zero_mul, ite_eq_right (fun h => h2 h.2)]
    · rw [ite_eq_right h1, zero_mul, zero_mul, zero_mul, ite_eq_right (fun h => h1 h.1)]
    · rw [ite_eq_right h1, zero_mul, zero_mul, zero_mul, ite_eq_right (fun h => h1 h.1)]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hsum_beta :
      (∑ α ∈ Finset.univ.filter (fun α : I → Fin D =>
          (∀ x, α (σ₁ x) = α x) ∧ (∀ x, α (σ₂ x) = α x)),
        ∏ v : {x : I // σ₁ x = x} ⊕ {y : I // σ₂ y = y}, W v (α (endpointVal σ₁ σ₂ v))) =
      ∑ β : Q → Fin D,
        ∏ v : {x : I // σ₁ x = x} ⊕ {y : I // σ₂ y = y},
          W v (β (Quotient.mk'' (endpointVal σ₁ σ₂ v))) := by
    refine Finset.sum_bij (fun α hα => Quotient.lift α (fun x y hxy =>
      hconst_inv α (Finset.mem_filter.mp hα).2.1 (Finset.mem_filter.mp hα).2.2 x y
        (Quotient.sound hxy))) ?_ ?_ ?_ ?_
    · exact fun _ _ => Finset.mem_univ _
    · intro α₁ _ α₂ _ heq
      funext x
      exact congr_fun heq (Quotient.mk'' x)
    · intro β _
      refine ⟨fun x => β (Quotient.mk'' x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun x => by dsimp only; rw [mk_mem_orbit_left],
           fun x => by dsimp only; rw [mk_mem_orbit_right]⟩⟩, ?_⟩
      ext q
      induction q using Quotient.ind with | _ x
      rfl
    · intro _ _
      rfl
  rw [hsum_beta]
  let fibV : Q → Finset ({x : I // σ₁ x = x} ⊕ {y : I // σ₂ y = y}) :=
    fun q => Finset.univ.filter fun v => Quotient.mk'' (endpointVal σ₁ σ₂ v) = q
  have hdisjV : (↑(Finset.univ : Finset Q) : Set Q).PairwiseDisjoint fibV := by
    intro q₁ _ q₂ _ hne
    change Disjoint (fibV q₁) (fibV q₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_filter] at hv₁ hv₂
    exact hne (hv₁.2.symm.trans hv₂.2)
  have hunionV : (Finset.univ : Finset Q).biUnion fibV = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨Quotient.mk'' (endpointVal σ₁ σ₂ v),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hgroup : ∀ β : Q → Fin D,
      (∏ v : {x : I // σ₁ x = x} ⊕ {y : I // σ₂ y = y},
        W v (β (Quotient.mk'' (endpointVal σ₁ σ₂ v)))) =
      ∏ q : Q, ∏ v ∈ fibV q, W v (β q) := by
    intro β
    calc
      (∏ v, W v (β (Quotient.mk'' (endpointVal σ₁ σ₂ v))))
        = ∏ v ∈ (Finset.univ : Finset Q).biUnion fibV,
            W v (β (Quotient.mk'' (endpointVal σ₁ σ₂ v))) := by rw [hunionV]
      _ = ∏ q : Q, ∏ v ∈ fibV q, W v (β (Quotient.mk'' (endpointVal σ₁ σ₂ v))) :=
          Finset.prod_biUnion hdisjV
      _ = ∏ q : Q, ∏ v ∈ fibV q, W v (β q) := by
          refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun v hv => ?_
          rw [(Finset.mem_filter.mp hv).2]
  simp_rw [hgroup]
  rw [← Fintype.prod_sum (fun (q : Q) (μ : Fin D) => ∏ v ∈ fibV q, W v μ)]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset Q))
    (p := IsClosedLoop σ₁ σ₂)]
  have hloop_prod :
      (∏ q ∈ Finset.univ.filter (IsClosedLoop σ₁ σ₂), ∑ μ : Fin D, ∏ v ∈ fibV q, W v μ) =
      (D : R) ^ loopCount σ₁ σ₂ := by
    have hterm_loop : ∀ q ∈ Finset.univ.filter (IsClosedLoop σ₁ σ₂),
        (∑ μ : Fin D, ∏ v ∈ fibV q, W v μ) = (D : R) := by
      intro q hq
      have hq_loop := (Finset.mem_filter.mp hq).2
      have hfib_empty : fibV q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro (⟨x, hx⟩ | ⟨y, hy⟩) hv
        · exact (hq_loop x (Finset.mem_filter.mp hv).2).1 hx
        · exact (hq_loop y (Finset.mem_filter.mp hv).2).2 hy
      simp [hfib_empty]
    rw [Finset.prod_congr rfl hterm_loop, Finset.prod_const, ← loopCount_eq_card]
  rw [hloop_prod]
  congr 1
  dsimp only [openStringPairProd]
  symm
  refine Finset.prod_bij
    (s := (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid
      (openStringMatching hσ₁ hσ₂).val))))
    (t := Finset.univ.filter (fun q : Q => ¬ IsClosedLoop σ₁ σ₂ q))
    (fun c _ => (openStringOrbitEquiv hσ₁ hσ₂ c).1) ?_ ?_ ?_ ?_
  · intro c _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (openStringOrbitEquiv hσ₁ hσ₂ c).2⟩
  · intro c₁ _ c₂ _ h
    exact (openStringOrbitEquiv hσ₁ hσ₂).injective (Subtype.ext h)
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(openStringOrbitEquiv hσ₁ hσ₂).symm ⟨q, hq.2⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val ((openStringOrbitEquiv hσ₁ hσ₂).apply_symm_apply ⟨q, hq.2⟩)
  · intro c _
    induction c using Quotient.ind with | _ v
    rw [openStringOrbitEquiv_mk]
    have hfib_pair : fibV (Quotient.mk'' (endpointVal σ₁ σ₂ v)) = {v, M.val v} :=
      filter_endpointVal_eq_pair hσ₁ hσ₂ v
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hfib_pair, Finset.prod_pair (M.apply_ne v).symm]

end MasterContraction

section ContractionSpecializations

variable {I : Type*}

private theorem openStringPairProd_eq_one_of_isEmpty (R : Type*) [CommRing R] [Fintype I]
    [DecidableEq I] {σ₁ σ₂ : Equiv.Perm I} (hσ₁ : Function.Involutive σ₁)
    (hσ₂ : Function.Involutive σ₂) (h1 : ∀ x, σ₁ x ≠ x) (h2 : ∀ y, σ₂ y ≠ y)
    (D : ℕ) (w₁ w₂ : I → Fin D → R) :
    openStringPairProd R σ₁ σ₂ hσ₁ hσ₂ D w₁ w₂ = 1 := by
  classical
  dsimp only [openStringPairProd]
  have hempty : IsEmpty ({x : I // σ₁ x = x} ⊕ {y : I // σ₂ y = y}) := by
    refine ⟨?_⟩
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact h1 x hx
    · exact h2 y hy
  have hq : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid (openStringMatching hσ₁ hσ₂).val)) :=
    ⟨fun q => Quotient.inductionOn q hempty.elim⟩
  rw [Finset.univ_eq_empty, Finset.prod_empty]

private theorem sum_pairTensor0_mul_eq_commRing (R : Type*) [CommRing R] [Fintype I] [DecidableEq I]
    (π₁ π₂ : PairPartition0 I) (D : ℕ) :
    (∑ α : I → Fin D, pairTensor0 R π₁ D α * pairTensor0 R π₂ D α) =
      (D : R) ^ loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val := by
  have h := sum_pairTensor_mul_prod_eq R π₁.toPerfectMatching.val π₂.toPerfectMatching.val
    π₁.involutive π₂.involutive D (fun _ _ => 1) (fun _ _ => 1)
  have hempty1 : (Finset.univ.filter fun x => π₁.toPerfectMatching.val x = x) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact π₁.apply_ne x (Finset.mem_filter.mp hx).2
  have hempty2 : (Finset.univ.filter fun y => π₂.toPerfectMatching.val y = y) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    exact π₂.apply_ne y (Finset.mem_filter.mp hy).2
  rw [openStringPairProd_eq_one_of_isEmpty R π₁.involutive π₂.involutive
    π₁.apply_ne π₂.apply_ne, hempty1, hempty2, Finset.prod_empty] at h
  simpa [pairTensor0_def] using h

/-- Real Euclidean tensor contraction for `PairPartition0`. -/
theorem sum_pairTensor0_mul_eq_real [Fintype I] [DecidableEq I]
    (π₁ π₂ : PairPartition0 I) (D : ℕ) :
    (∑ α : I → Fin D, pairTensor0 ℝ π₁ D α * pairTensor0 ℝ π₂ D α) =
      evalPairBilin0Real (D : ℝ) π₁ π₂ := by
  rw [evalPairBilin0Real_def]
  exact sum_pairTensor0_mul_eq_commRing ℝ π₁ π₂ D

/-- Complex Hermitian tensor contraction for `PairPartition0`. -/
theorem sum_pairTensor0_mul_eq [Fintype I] [DecidableEq I]
    (π₁ π₂ : PairPartition0 I) (D : ℕ) :
    (∑ α : I → Fin D, starRingEnd ℂ (pairTensor0 ℂ π₁ D α) * pairTensor0 ℂ π₂ D α) =
      evalPairBilin0 (D : ℂ) π₁ π₂ := by
  have hstar : ∀ α : I → Fin D, starRingEnd ℂ (pairTensor0 ℂ π₁ D α) = pairTensor0 ℂ π₁ D α := by
    intro α
    rw [pairTensor0_def, pairTensor_eq_ite]
    split_ifs <;> simp
  simp_rw [hstar]
  rw [evalPairBilin0_def]
  exact sum_pairTensor0_mul_eq_commRing ℂ π₁ π₂ D

private theorem openStringPairProd_eq_one_of_unit (R : Type*) [CommRing R] [Fintype I]
    [DecidableEq I] (π₁ π₂ : PairPartition1 I) (D : ℕ) (u : Fin D → R)
    (hunorm : (∑ μ : Fin D, u μ * u μ) = 1) :
    openStringPairProd R π₁.pair π₂.pair π₁.involutive π₂.involutive D
      (fun _ μ => u μ) (fun _ μ => u μ) = 1 := by
  classical
  dsimp only [openStringPairProd]
  refine Finset.prod_eq_one fun q _ => ?_
  induction q using Quotient.ind with | _ v
  change (∑ μ : Fin D, _ * _) = 1
  have hfac : ∀ μ : Fin D,
      Sum.elim (fun _ : {x : I // π₁.pair x = x} => u μ)
        (fun _ : {y : I // π₂.pair y = y} => u μ) v *
      Sum.elim (fun _ : {x : I // π₁.pair x = x} => u μ)
        (fun _ : {y : I // π₂.pair y = y} => u μ)
        ((openStringMatching π₁.involutive π₂.involutive).val v) = u μ * u μ := by
    intro μ
    rcases v with x | x <;>
      rcases (openStringMatching π₁.involutive π₂.involutive).val _ with y | y <;> rfl
  simp_rw [hfac, hunorm]

private theorem euclideanSpace_sum_mul_eq_inner {R : Type*} [RCLike R] {D : ℕ}
    (x y : EuclideanSpace R (Fin D)) (hx : ∀ μ, starRingEnd R (x μ) = x μ) :
    (∑ μ : Fin D, x μ * y μ) = @inner R (EuclideanSpace R (Fin D)) _ x y := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [RCLike.inner_apply, starRingEnd_apply, show star (x μ) = starRingEnd R (x μ) from rfl,
    hx μ, mul_comm]

/-- Real Euclidean tensor contraction for `PairPartition1` with a unit vector
`u : EuclideanSpace ℝ (Fin D)`. -/
theorem sum_pairTensor1_mul_eq_real [Fintype I] [DecidableEq I] {D : ℕ}
    (u : EuclideanSpace ℝ (Fin D)) (hu : ‖u‖ = 1) (π₁ π₂ : PairPartition1 I) :
    (∑ α : I → Fin D, pairTensor1 ℝ u π₁ α * pairTensor1 ℝ u π₂ α) =
      evalPairBilin1Real (D : ℝ) π₁ π₂ := by
  have hunorm : (∑ μ : Fin D, u μ * u μ) = 1 := by
    rw [euclideanSpace_sum_mul_eq_inner u u (fun _ => rfl), real_inner_self_eq_norm_sq, hu, one_pow]
  have h := sum_pairTensor_mul_prod_eq ℝ π₁.pair π₂.pair π₁.involutive π₂.involutive D
    (fun _ μ => u μ) (fun _ μ => u μ)
  rw [openStringPairProd_eq_one_of_unit ℝ π₁ π₂ D u hunorm, mul_one] at h
  rw [evalPairBilin1Real_def, ← h]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pairTensor1_def, pairTensor1_def]
  ring

/-- Complex Hermitian tensor contraction for `PairPartition1` with a real-coordinate unit vector
`u : EuclideanSpace ℂ (Fin D)`. -/
theorem sum_pairTensor1_mul_eq [Fintype I] [DecidableEq I] {D : ℕ}
    (u : EuclideanSpace ℂ (Fin D)) (hu : ‖u‖ = 1) (hreal : ∀ μ, starRingEnd ℂ (u μ) = u μ)
    (π₁ π₂ : PairPartition1 I) :
    (∑ α : I → Fin D, starRingEnd ℂ (pairTensor1 ℂ u π₁ α) * pairTensor1 ℂ u π₂ α) =
      evalPairBilin1 (D : ℂ) π₁ π₂ := by
  have hunorm : (∑ μ : Fin D, u μ * u μ) = 1 := by
    rw [euclideanSpace_sum_mul_eq_inner u u hreal, inner_self_eq_norm_sq_to_K, hu]
    simp
  have h := sum_pairTensor_mul_prod_eq ℂ π₁.pair π₂.pair π₁.involutive π₂.involutive D
    (fun _ μ => u μ) (fun _ μ => u μ)
  rw [openStringPairProd_eq_one_of_unit ℂ π₁ π₂ D u hunorm, mul_one] at h
  rw [evalPairBilin1_def, ← h]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hstar_t : starRingEnd ℂ (pairTensor ℂ π₁.pair π₁.involutive D α) =
      pairTensor ℂ π₁.pair π₁.involutive D α := by
    rw [pairTensor_eq_ite]
    split_ifs <;> simp
  rw [pairTensor1_def, pairTensor1_def]
  simp only [map_mul, map_prod, hstar_t, hreal]
  ring

/-- Canonical first basis vector `z₁ = e₀ ∈ EuclideanSpace ℂ (Fin D)` for `2 ≤ D`. -/
noncomputable def z1Vec (D : ℕ) (hD : 2 ≤ D) : EuclideanSpace ℂ (Fin D) :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)

/-- Unfolding `z1Vec`. -/
theorem z1Vec_def (D : ℕ) (hD : 2 ≤ D) :
    z1Vec D hD = EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ) := rfl

/-- Coordinate values of `z1Vec`. -/
@[simp]
theorem z1Vec_apply (D : ℕ) (hD : 2 ≤ D) (μ : Fin D) :
    z1Vec D hD μ = if μ = ⟨0, by omega⟩ then 1 else 0 := by
  simp [z1Vec_def, PiLp.single_apply]

/-- Canonical second vector `z₂ = (Re z) e₀ + (Im z) e₁ ∈ EuclideanSpace ℂ (Fin D)` for `2 ≤ D`. -/
noncomputable def z2Vec (D : ℕ) (hD : 2 ≤ D) (z : ℂ) : EuclideanSpace ℂ (Fin D) :=
  (z.re : ℂ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ) +
    (z.im : ℂ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℂ)

/-- Unfolding `z2Vec`. -/
theorem z2Vec_def (D : ℕ) (hD : 2 ≤ D) (z : ℂ) :
    z2Vec D hD z = (z.re : ℂ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ) +
      (z.im : ℂ) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℂ) := rfl

/-- Coordinate values of `z2Vec`. -/
@[simp]
theorem z2Vec_apply (D : ℕ) (hD : 2 ≤ D) (z : ℂ) (μ : Fin D) :
    z2Vec D hD z μ =
      (if μ = ⟨0, by omega⟩ then (z.re : ℂ) else 0) +
      (if μ = ⟨1, by omega⟩ then (z.im : ℂ) else 0) := by
  simp [z2Vec_def, PiLp.single_apply]

private theorem zVec_real (D : ℕ) (hD : 2 ≤ D) (z : ℂ) (a : Fin 2) (μ : Fin D) :
    starRingEnd ℂ ((![z1Vec D hD, z2Vec D hD z] a) μ) =
      (![z1Vec D hD, z2Vec D hD z] a) μ := by
  fin_cases a
  · simp [z1Vec_def, PiLp.single_apply]
  · simp [z2Vec_def, PiLp.single_apply]
    split_ifs <;> simp

private theorem zVec_dot_00 (D : ℕ) (hD : 2 ≤ D) (z : ℂ) :
    (∑ μ : Fin D, (![z1Vec D hD, z2Vec D hD z] 0) μ * (![z1Vec D hD, z2Vec D hD z] 0) μ) = 1 := by
  simp

private theorem zVec_dot_01 (D : ℕ) (hD : 2 ≤ D) (z : ℂ) :
    (∑ μ : Fin D, (![z1Vec D hD, z2Vec D hD z] 0) μ * (![z1Vec D hD, z2Vec D hD z] 1) μ) =
      (z + starRingEnd ℂ z) / 2 := by
  have hinner := euclideanSpace_sum_mul_eq_inner (z1Vec D hD) (z2Vec D hD z)
    (fun μ => zVec_real D hD z 0 μ)
  have hval : @inner ℂ (EuclideanSpace ℂ (Fin D)) _ (z1Vec D hD) (z2Vec D hD z) =
      (z + starRingEnd ℂ z) / 2 := by
    rw [z1Vec_def, EuclideanSpace.inner_single_left]
    simp [z2Vec_def, Complex.add_conj]
  simpa using hinner.trans hval

private theorem zVec_dot_11 (D : ℕ) (hD : 2 ≤ D) (z : ℂ) :
    (∑ μ : Fin D, (![z1Vec D hD, z2Vec D hD z] 1) μ * (![z1Vec D hD, z2Vec D hD z] 1) μ) =
      z * starRingEnd ℂ z := by
  have hinner := euclideanSpace_sum_mul_eq_inner (z2Vec D hD z) (z2Vec D hD z)
    (fun μ => zVec_real D hD z 1 μ)
  have hne : (⟨1, by omega⟩ : Fin D) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have hval : @inner ℂ (EuclideanSpace ℂ (Fin D)) _ (z2Vec D hD z) (z2Vec D hD z) =
      z * starRingEnd ℂ z := by
    simp only [z2Vec_def, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, PiLp.single_apply, ite_true, hne, ite_false, hne.symm,
      mul_one, mul_zero, Complex.conj_ofReal, map_one, add_zero, zero_add]
    rw [Complex.mul_conj, Complex.normSq_apply]
    push_cast
    ring
  simpa using hinner.trans hval

/-- Complex Euclidean bilinear tensor contraction for `PairPartition2` with arbitrary vectors
`v : Fin 2 → EuclideanSpace ℂ (Fin D)` realizing the Gram matrix of `z`. -/
theorem sum_pairTensor2_bilinear_mul_eq [Fintype I] [DecidableEq I] {D : ℕ} (z : ℂ)
    (v : Fin 2 → EuclideanSpace ℂ (Fin D))
    (h00 : (∑ μ : Fin D, v 0 μ * v 0 μ) = 1)
    (h01 : (∑ μ : Fin D, v 0 μ * v 1 μ) = (z + starRingEnd ℂ z) / 2)
    (h11 : (∑ μ : Fin D, v 1 μ * v 1 μ) = z * starRingEnd ℂ z)
    (π₁ π₂ : PairPartition2 I) :
    (∑ α : I → Fin D, pairTensor2 ℂ v π₁ α * pairTensor2 ℂ v π₂ α) =
      evalPairBilin2 (D : ℂ) z π₁ π₂ := by
  classical
  let w₁ : I → Fin D → ℂ := fun x μ =>
    if hx : π₁.pair x = x then v (fixedSlot π₁ ⟨x, hx⟩) μ else 1
  let w₂ : I → Fin D → ℂ := fun y μ =>
    if hy : π₂.pair y = y then v (fixedSlot π₂ ⟨y, hy⟩) μ else 1
  have h := sum_pairTensor_mul_prod_eq ℂ π₁.pair π₂.pair π₁.involutive π₂.involutive D w₁ w₂
  have hgram : ∀ a b : Fin 2, (∑ μ : Fin D, v a μ * v b μ) =
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z]
        (openStringWeightPoly a b) := by
    intro a b
    fin_cases a <;> fin_cases b
    · simpa using h00
    · change (∑ μ : Fin D, v 0 μ * v 1 μ) =
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z] (openStringWeightPoly 0 1)
      rw [h01, openStringWeightPoly_zero_one]
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_X, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
      ring
    · change (∑ μ : Fin D, v 1 μ * v 0 μ) =
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z] (openStringWeightPoly 1 0)
      simp_rw [mul_comm (v 1 _) (v 0 _)]
      rw [h01, openStringWeightPoly_one_zero]
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_X, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
      ring
    · simpa using h11
  have hopen : openStringPairProd ℂ π₁.pair π₂.pair π₁.involutive π₂.involutive D w₁ w₂ =
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z] (openStringPoly π₁ π₂) := by
    dsimp only [openStringPairProd]
    rw [eval₂_openStringPoly]
    convert Finset.prod_congr rfl fun q _ => ?_
    induction q using Quotient.ind with | _ u
    change (∑ μ : Fin D, _ * _) = MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z]
      (openStringWeightPoly (endpointSlot π₁ π₂ u)
        (endpointSlot π₁ π₂ ((openStringMatching π₁.involutive π₂.involutive).val u)))
    have hw_eq : ∀ (u' : {x : I // π₁.pair x = x} ⊕ {y : I // π₂.pair y = y}) (μ : Fin D),
        Sum.elim (fun x : {x : I // π₁.pair x = x} => w₁ x.1 μ)
          (fun y : {y : I // π₂.pair y = y} => w₂ y.1 μ) u' =
        v (endpointSlot π₁ π₂ u') μ := by
      rintro (⟨x, hx⟩ | ⟨y, hy⟩) μ
      · simp [w₁, hx]
      · simp [w₂, hy]
    simp_rw [hw_eq]
    exact hgram _ _
  rw [evalPairBilin2_def, pairBilinPoly2_def]
  change _ = (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z])
    ((MvPolynomial.X 0) ^ loopCount π₁.pair π₂.pair * openStringPoly π₁ π₂)
  rw [map_mul, map_pow, MvPolynomial.eval₂Hom_X']
  simp only [Matrix.cons_val_zero]
  change _ = (D : ℂ) ^ loopCount π₁.pair π₂.pair *
    MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z] (openStringPoly π₁ π₂)
  rw [← hopen, ← h]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [pairTensor2_def, w₁, w₂]
  ring

/-- Complex Hermitian tensor contraction for `PairPartition2` with real-coordinate vectors
`v : Fin 2 → EuclideanSpace ℂ (Fin D)` realizing the Gram matrix of `z`. -/
theorem sum_pairTensor2_mul_eq [Fintype I] [DecidableEq I] {D : ℕ} (z : ℂ)
    (v : Fin 2 → EuclideanSpace ℂ (Fin D))
    (hreal : ∀ a μ, starRingEnd ℂ (v a μ) = v a μ)
    (h00 : (∑ μ : Fin D, v 0 μ * v 0 μ) = 1)
    (h01 : (∑ μ : Fin D, v 0 μ * v 1 μ) = (z + starRingEnd ℂ z) / 2)
    (h11 : (∑ μ : Fin D, v 1 μ * v 1 μ) = z * starRingEnd ℂ z)
    (π₁ π₂ : PairPartition2 I) :
    (∑ α : I → Fin D, starRingEnd ℂ (pairTensor2 ℂ v π₁ α) * pairTensor2 ℂ v π₂ α) =
      evalPairBilin2 (D : ℂ) z π₁ π₂ := by
  have hstar : ∀ α : I → Fin D, starRingEnd ℂ (pairTensor2 ℂ v π₁ α) = pairTensor2 ℂ v π₁ α := by
    intro α
    have hstar_t : starRingEnd ℂ (pairTensor ℂ π₁.pair π₁.involutive D α) =
        pairTensor ℂ π₁.pair π₁.involutive D α := by
      rw [pairTensor_eq_ite]
      split_ifs <;> simp
    simp only [pairTensor2_def, map_mul, map_prod, hstar_t]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    split_ifs <;> simp [hreal]
  simp_rw [hstar]
  exact sum_pairTensor2_bilinear_mul_eq z v h00 h01 h11 π₁ π₂

/-- Complex Hermitian tensor contraction for `PairPartition2` with the canonical vectors
`z1Vec D hD` and `z2Vec D hD z` in `EuclideanSpace ℂ (Fin D)` (`2 ≤ D`). -/
theorem sum_pairTensor2_canonical_mul_eq [Fintype I] [DecidableEq I] {D : ℕ} (hD : 2 ≤ D)
    (z : ℂ) (π₁ π₂ : PairPartition2 I) :
    (∑ α : I → Fin D,
      starRingEnd ℂ (pairTensor2 ℂ ![z1Vec D hD, z2Vec D hD z] π₁ α) *
        pairTensor2 ℂ ![z1Vec D hD, z2Vec D hD z] π₂ α) =
      evalPairBilin2 (D : ℂ) z π₁ π₂ :=
  sum_pairTensor2_mul_eq z ![z1Vec D hD, z2Vec D hD z] (zVec_real D hD z)
    (zVec_dot_00 D hD z) (zVec_dot_01 D hD z) (zVec_dot_11 D hD z) π₁ π₂

/-- Complex Euclidean bilinear tensor contraction for `PairPartition2` with the canonical vectors
`z1Vec D hD` and `z2Vec D hD z` in `EuclideanSpace ℂ (Fin D)` (`2 ≤ D`). -/
theorem sum_pairTensor2_canonical_bilinear_mul_eq [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 2 ≤ D) (z : ℂ) (π₁ π₂ : PairPartition2 I) :
    (∑ α : I → Fin D,
      pairTensor2 ℂ ![z1Vec D hD, z2Vec D hD z] π₁ α *
        pairTensor2 ℂ ![z1Vec D hD, z2Vec D hD z] π₂ α) =
      evalPairBilin2 (D : ℂ) z π₁ π₂ :=
  sum_pairTensor2_bilinear_mul_eq z ![z1Vec D hD, z2Vec D hD z]
    (zVec_dot_00 D hD z) (zVec_dot_01 D hD z) (zVec_dot_11 D hD z) π₁ π₂

end ContractionSpecializations

end Papers.arxiv_2504_05850
