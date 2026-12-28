import Kernels.FA4Backward.Pre.SafeCore
import Kernels.FA4Backward.Barrier

/-! # Argument reads and rendezvous

The byte of a kernel argument is read-only. Every other access here
is to one resource word. The offer also names that word but is not
a memory operation. This covers both kinds of barrier used by the
converters and a failed collective in any of the three texts. -/

namespace Lachesis.Backward
open Front Setup Script Exec Warp
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {S : Launches} {D : Setup S} {H : History S} {e w : H.E} {l : Place}
  {t : S.Thread} {v : Var} {i k m pc x n o : Nat} {u : Told}
  {j : Fin 32} {y : Ev Place} {r : Record} {b : BarId}

def Auxiliary (H : History S) (e : H.E) (l : Place) : Prop :=
  H.X.space l = .param ∧ ¬H.X.Writes e ∧ S.prog.init l ≠ .leftover ∨
  H.X.space l = .res ∧ (H.X.IsMemOp e → H.X.obj e ∧ H.X.fp e = [l])

namespace Auxiliary

theorem not_global (h : Auxiliary H e l) : H.X.space l ≠ .global := by
  rcases h with ⟨sp,_⟩ | ⟨sp,_⟩ <;> rw [sp] <;> decide

theorem not_shared (h : Auxiliary H e l) : H.X.space l ≠ .shared := by
  rcases h with ⟨sp,_⟩ | ⟨sp,_⟩ <;> rw [sp] <;> decide

theorem atomic (a : Auxiliary H w l) (c : Auxiliary H e l)
    (wr : H.X.Writes w) (mem : H.X.IsMemOp e) : H.X.AtomicWith w e := by
  rcases a with ⟨_,no,_⟩ | ⟨sp,slot⟩
  · exact (no wr).elim
  rcases c with ⟨bad,_⟩ | ⟨_,next⟩
  · cases sp.symm.trans bad
  obtain ⟨left,one⟩ := slot (.inr wr)
  obtain ⟨right,two⟩ := next mem
  exact .inr ⟨left,right,fun z => by rw [In,In,one,two]⟩

theorem initialized (h : Auxiliary H e l) (D : Setup S)
    (rf : H.X.rf w l e) (ord : H.X.obj e = false) : H.X.wv w ≠ .leftover := by
  obtain ⟨_,rd,inside,_⟩ := H.ok.wf.rf_wf w l e rf
  rcases h with ⟨sp,_,init⟩|⟨_,slot⟩
  · obtain ⟨p,v,ev⟩ := H.parameter D sp rf
    simp only [In,fp,ev,List.mem_singleton] at inside
    subst p
    exact fun x => init ((H.graph.initial_value ev).symm.trans (by simpa [wv,ev] using x))
  have obj := (slot (.inl rd)).1
  rw [ord] at obj
  cases obj

theorem quiet (D : Setup S) (q : Quiet t r)
    (he : H.X.ev e = .own t (t,i) k y) (mem : y ∈ r.own.flatten)
    (hi : H.X.In e l) : Auxiliary H e l := by
  rcases q with rfl|⟨_,st,head,fetch⟩
  · simp at mem
  rw [head,List.flatten_singleton] at mem
  obtain ⟨v,hv,o,n,val,rfl⟩ := fetch _ mem
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hv
  have hf : H.X.fp e = History.paramBytes t.1.val v o n := by
    rw [fp_own he]
    simp only [Fields.read,Ev.fp,History.paramBytes,List.map_map]; rfl
  rw [In,hf] at hi
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hi
  refine .inl ⟨?_,?_,?_⟩
  · rw [H.graph.space]
    change ((some t.1.val).bind (S.launches[·]?)).elim Space.global
      (·.d.V.spaceOf (.byte v.name none (o+p))) = .param
    rw [Option.bind_some,List.getElem?_eq_getElem t.1.isLt]
    exact param_space (d:=(job t).d) hv (o+p)
  · simp [Writes,acc?,he,Fields.read,Op.writes]
  have nd : ((job t).d.params.map (·.name)).Nodup := by
    have checked := ReadOnly.verified _ (D.adm.2.1 _ (List.getElem_mem t.1.isLt)).1
    have names := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
    exact names.sublist (List.filter_sublist.map _)
  change ((some t.1.val).bind (S.launches[·]?)).elim Val.leftover
    (fun g => g.ℓ.init g.d (.byte v.name none (o+p))) ≠ .leftover
  rw [Option.bind_some,List.getElem?_eq_getElem t.1.isLt]
  change (job t).ℓ.init (job t).d (.byte v.name none (o+p)) ≠ .leftover
  rw [KLaunch.init_arg (D.admitted t) nd hj]
  nofun

private def slot (t : S.Thread) (y : Ev Place) :=
  y.fp = [] ∨ ∃ z, y.fp = [(some t.1.val,z)] ∧
    (∀ a b, z ≠ Loc.heap a b) ∧ (∀ V : Vars, V.spaceOf z = .res) ∧
    ∀ a, y = .acc a → a.op.obj

private theorem of_slot (h : slot t y) (he : H.X.ev e = .own t (t,i) k y)
    (hi : H.X.In e l) : Auxiliary H e l := by
  rcases h with empty|⟨z,fp',lo,sp,obj⟩
  · simp [In,fp_own he,empty] at hi
  have one : H.X.fp e = [(some t.1.val,z)] := by
    rw [fp_own he,fp',List.map_singleton,Launches.byte_own lo]
  rw [In,one,List.mem_singleton] at hi
  subst l
  refine .inr ⟨?_,fun mem => ⟨?_,one⟩⟩
  · rw [H.graph.space]
    change ((some t.1.val).bind (S.launches[·]?)).elim Space.global (·.d.V.spaceOf z) = .res
    rw [Option.bind_some,List.getElem?_eq_getElem t.1.isLt]
    exact sp _
  cases y with
  | acc a =>
    have test := obj a rfl
    cases a with
    | mk fp op =>
      cases op with
      | read strength use value => cases use <;> rw [Exec.obj,acc?,he] <;> exact test
      | _ => rw [Exec.obj,acc?,he]; exact test
  | _ => simp [IsMemOp,Exec.Reads,Writes,acc?,he] at mem

theorem shuffle (he : H.X.ev e = .own t (t,i) k y)
    (mem : y ∈ (shuffleRecord t m pc x j u).own.flatten) (hi : H.X.In e l) :
    Auxiliary H e l := by
  apply of_slot _ he hi
  unfold shuffleRecord at mem
  dsimp only at mem
  split at mem
  · split at mem
    · simp [syncEvs,meetEv] at mem
      rcases mem with rfl|rfl|rfl <;>
        simp [slot,Ev.fp,shuffle_slot,Vars.spaceOf,Op.obj,Upd.obj,Cond.obj]
    simp [StepOut.fail,syncEvs,meetEv] at mem
    rcases mem with rfl|rfl|rfl|rfl <;>
      simp [slot,Ev.fp,shuffle_slot,Vars.spaceOf,Op.obj,Upd.obj,Cond.obj]
  simp [StepOut.fail,meetEv] at mem
  rcases mem with rfl|rfl <;> simp [slot,Ev.fp,shuffle_slot,Vars.spaceOf]

theorem barrier (he : H.X.ev e = .own t (t,i) k y)
    (mem : y ∈ (barRecord t m pc b n u).own.flatten) (hi : H.X.In e l) :
    Auxiliary H e l := by
  apply of_slot _ he hi
  unfold barRecord at mem
  dsimp only at mem
  split at mem
  · simp [syncEvs,meetEv,barEvs] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;>
      simp [slot,Ev.fp,shuffle_slot,bar_slot,Vars.spaceOf,Op.obj,Upd.obj,Cond.obj]
  simp [meetEv] at mem
  rcases mem with rfl|rfl <;> simp [slot,Ev.fp,shuffle_slot,Vars.spaceOf]

end Auxiliary
end Lachesis.Backward
#print axioms Lachesis.Backward.Auxiliary.quiet
#print axioms Lachesis.Backward.Auxiliary.shuffle
#print axioms Lachesis.Backward.Auxiliary.barrier
