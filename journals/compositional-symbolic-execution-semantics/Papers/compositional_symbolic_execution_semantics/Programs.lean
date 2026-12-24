module

/- Source paper attribution (adapted work):
Erik Voogd, Åsmund Aqissiaq Arild Kløvstad, Einar Broch Johnsen and Andrzej Wąsowski,
“Compositional symbolic execution semantics”, https://doi.org/10.1016/j.tcs.2025.115263.
Copyright © 2025 the authors. The article and Åsmund Kløvstad's accompanying Rocq development
(https://doi.org/10.5281/zenodo.14698419) are licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/) and provided without warranties.
This AI-assisted Lean 4 adaptation translates the development and documents discrepancies.
No endorsement by the original authors is implied. See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_semantics.Traces

public section

namespace Papers.compositional_symbolic_execution_semantics

open Trace Trc NonDet Prg Bexpr

/-- The final valuations reachable from the given input by a finite execution. -/
@[expose] def denotFunNondet : Prg → Valuation → Ensemble Valuation
  | PSkip,v => Singleton v
  | PAsgn x e,v => Singleton (update v x (Aeval v e))
  | PAsrt b,v => bif Beval v b then Singleton v else emptySet
  | PChoice p q,v => Union (denotFunNondet p v) (denotFunNondet q v)
  | PStar p,v => Union_Fam (fun n => nFoldSet n (denotFunNondet p) v)
  | PSeq p q,v => setCompose (denotFunNondet p) (denotFunNondet q) v

theorem unfolding_iterations (p : Prg) :
    denotFunNondet (PStar p) = denotFunNondet (PChoice PSkip (PSeq p (PStar p))) := by
  funext v w; apply propext
  simp only [denotFunNondet,Union,setCompose,fam_iff]
  constructor
  · rintro ⟨_|n,h⟩
    · exact .inl h
    · obtain ⟨u,i,j⟩ := h; exact .inr ⟨u,i,n,j⟩
  · rintro (h|⟨u,i,n,j⟩)
    · exact ⟨0,h⟩
    · exact ⟨n+1,u,i,j⟩

theorem choice_distributes (p q r : Prg) :
    denotFunNondet (PSeq (PChoice p q) r) =
    denotFunNondet (PChoice (PSeq p r) (PSeq q r)) := by
  funext v w; simp only [denotFunNondet,Union,setCompose,or_and_right,exists_or]

theorem denot_fun_unit_l (t : Trc) : denotFun t = denotFun (TSeq TSkip t) := rfl
theorem denot_fun_unit_r (t : Trc) : denotFun t = denotFun (TSeq t TSkip) := by
  funext v; rw [denotFun]; cases denotFun t v <;> rfl

/-- All right-nested sequences of `n` traces from the given set, ending in `TSkip`. -/
@[expose] def nFoldSeq : Nat → Ensemble Trc → Ensemble Trc
  | 0,_ => Singleton TSkip
  | n+1,ts => fun t => ∃ u v, ts u ∧ nFoldSeq n ts v ∧ t = TSeq u v

/-- The finite traces of a program, including those with unsatisfiable assertions. -/
@[expose] def tracesOf : Prg → Ensemble Trc
  | PSkip => Singleton TSkip
  | PAsgn x e => Singleton (TAsgn x e)
  | PAsrt b => Singleton (TAsrt b)
  | PChoice p q => Union (tracesOf p) (tracesOf q)
  | PStar p => Union_Fam (fun n => nFoldSeq n (tracesOf p))
  | PSeq p q => fun x => ∃ t u, tracesOf p t ∧ tracesOf q u ∧ x = TSeq t u

theorem traces_of_loop_step (p : Prg) (n : Nat) (u v : Trc)
    (i : tracesOf p u) (j : nFoldSeq n (tracesOf p) v) :
    nFoldSeq (n+1) (tracesOf p) (TSeq u v) := ⟨u,v,i,j,rfl⟩

private theorem seq_runs (f g : Valuation → Ensemble Valuation) (a b : Ensemble Trc)
    (i : ∀ v w, f v w ↔ ∃ t, denotFun t v = some w ∧ a t)
    (j : ∀ v w, g v w ↔ ∃ t, denotFun t v = some w ∧ b t) (v w : Valuation) :
    setCompose f g v w ↔ ∃ t, denotFun t v = some w ∧ ∃ u r, a u ∧ b r ∧ t = TSeq u r := by
  constructor
  · rintro ⟨x,h,k⟩
    obtain ⟨u,c,d⟩ := (i _ _).mp h
    obtain ⟨r,e,l⟩ := (j _ _).mp k
    exact ⟨TSeq u r,option_inversion' ⟨x,c,e⟩,u,r,d,l,rfl⟩
  · rintro ⟨_,h,u,r,d,l,rfl⟩
    rw [denotFun] at h
    obtain ⟨x,c,e⟩ := option_inversion h
    exact ⟨x,(i _ _).mpr ⟨u,c,d⟩,(j _ _).mpr ⟨r,e,l⟩⟩

theorem traces_of_correspondence (p : Prg) (v : Valuation) :
    denotFunNondet p v = fun w => ∃ t, denotFun t v = some w ∧ tracesOf p t := by
  funext w; apply propext
  induction p generalizing v w with
  | PSkip | PAsgn => simp [denotFunNondet,Singleton,tracesOf,denotFun,eq_comm]
  | PAsrt b => cases h : Beval v b <;>
    simp [denotFunNondet,Singleton,emptySet,tracesOf,denotFun,h,eq_comm]
  | PSeq p q i j => exact seq_runs _ _ _ _ i j v w
  | PChoice p q i j => simp only [denotFunNondet,Union,tracesOf,i,j,and_or_left,exists_or]
  | PStar p i =>
    have iter (n : Nat) (x y : Valuation) : nFoldSet n (denotFunNondet p) x y ↔
        ∃ t, denotFun t x = some y ∧ nFoldSeq n (tracesOf p) t := by
      induction n generalizing x y with
      | zero => simp [nFoldSet,nFoldSeq,Singleton,denotFun,eq_comm]
      | succ n j => exact seq_runs _ _ _ _ i j x y
    simp only [denotFunNondet,tracesOf,fam_iff,iter]
    constructor
    · rintro ⟨n,t,h,k⟩; exact ⟨t,h,n,k⟩
    · rintro ⟨t,h,n,k⟩; exact ⟨n,t,h,k⟩

theorem denot_sub_sound (s : sub) (v : Valuation) (e : Aexpr) :
    Aeval (denotSub s v) e = Aeval v (Aapply s e) := comp_sub v s e
theorem inverse_denotB (s : sub) (g : Bexpr) :
    denotB (Bapply s g) = inverseImage (denotSub s) (denotB g) := by
  funext v; simp [denotB, inverseImage, denotSub, comp_subB]


/-- A symbolic substitution paired with the path condition on the initial valuation. -/
abbrev Branch := sub × Bexpr
/-- The symbolic branches of all finite traces of `p`, including infeasible traces. -/
@[expose] def denotS (p : Prg) : Ensemble Branch :=
  fun (s,b) => ∃ t, tracesOf p t ∧ s = Sub t ∧ b = PC t

theorem Sub_skip_unit_l (t : Trc) : Sub (TSeq TSkip t) = Sub t := Sub_unit_l t
theorem Sub_skip_unit_r (t : Trc) : Sub (TSeq t TSkip) = Sub t := Sub_unit_r t
theorem sub_trace_app (u v : Trc) : Sub (TSeq u v) = composeSubs (Sub u) (Sub v) := rfl
theorem pc_trace_app (u v : Trc) : PC (TSeq u v) = BAnd (PC u) (Bapply (Sub u) (PC v)) := rfl

theorem denotS_spec_seq (p q : Prg) :
    denotS (PSeq p q) = fun (s,b) => ∃ u v a c, denotS p (u,a) ∧ denotS q (v,c) ∧
      s = composeSubs u v ∧ b = BAnd a (Bapply u c) := by
  funext ⟨s,b⟩; apply propext
  constructor
  · rintro ⟨_,⟨t,r,i,j,rfl⟩,rfl,rfl⟩
    exact ⟨_,_,_,_,⟨t,i,rfl,rfl⟩,⟨r,j,rfl,rfl⟩,rfl,rfl⟩
  · rintro ⟨_,_,_,_,⟨t,i,rfl,rfl⟩,⟨r,j,rfl,rfl⟩,rfl,rfl⟩
    exact ⟨_,⟨t,r,i,j,rfl⟩,rfl,rfl⟩

theorem denotS_spec_choice (p q : Prg) :
    denotS (PChoice p q) = Union (denotS p) (denotS q) := by
  funext ⟨s,b⟩; simp only [denotS,tracesOf,Union,or_and_right,exists_or]

/-- The program formed by sequencing `n` copies of `p` with a final `PSkip`. -/
@[expose] def nFoldPSeq : Nat → Prg → Prg
  | 0,_ => PSkip
  | n+1,p => PSeq p (nFoldPSeq n p)

theorem n_fold_prg_trace (n : Nat) (p : Prg) (t : Trc) :
    nFoldSeq n (tracesOf p) t ↔ tracesOf (nFoldPSeq n p) t := by
  induction n generalizing t with
  | zero => exact Iff.rfl
  | succ n i => simp only [nFoldSeq,nFoldPSeq,tracesOf,i]

theorem denotS_spec_ind (p : Prg) :
    denotS (PStar p) = Union_Fam (fun n => denotS (nFoldPSeq n p)) := by
  funext ⟨s,b⟩; apply propext
  simp only [denotS,tracesOf,fam_iff,n_fold_prg_trace]
  constructor
  · rintro ⟨t,⟨n,i⟩,h,k⟩; exact ⟨n,t,i,h,k⟩
  · rintro ⟨n,t,i,h,k⟩; exact ⟨t,⟨n,i⟩,h,k⟩

theorem denotS_spec_unfold (p : Prg) :
    denotS (PStar p) = Union (denotS PSkip) (denotS (PSeq p (PStar p))) := by
  funext ⟨s,b⟩; apply propext
  simp only [denotS,tracesOf,fam_iff,Union]
  constructor
  · rintro ⟨t,⟨_|n,i⟩,h,k⟩
    · exact .inl ⟨t,i,h,k⟩
    · obtain ⟨u,v,a,c,e⟩ := i
      exact .inr ⟨t,⟨u,v,a,⟨n,c⟩,e⟩,h,k⟩
  · rintro (⟨t,i,h,k⟩|⟨t,⟨u,v,a,⟨n,c⟩,e⟩,h,k⟩)
    · exact ⟨t,⟨0,i⟩,h,k⟩
    · exact ⟨t,⟨n+1,u,v,a,c,e⟩,h,k⟩

theorem SE_complete (p : Prg) (v w : Valuation) (h : denotFunNondet p v w) :
    ∃ s b, denotS p (s,b) ∧ Beval v b = true ∧ denotSub s v = w := by
  rw [traces_of_correspondence] at h
  obtain ⟨t,c,i⟩ := h
  exact ⟨_,_,⟨t,i,rfl,rfl⟩,(trace_correspondence _ _ _).mp c⟩

theorem SE_correct (p : Prg) (v : Valuation) (s : sub) (b : Bexpr)
    (h : denotS p (s,b)) (k : Beval v b = true) : denotFunNondet p v (denotSub s v) := by
  rw [traces_of_correspondence]
  obtain ⟨t,i,rfl,rfl⟩ := h
  exact ⟨t,(trace_correspondence _ _ _).mpr ⟨k,rfl⟩,i⟩

end Papers.compositional_symbolic_execution_semantics
