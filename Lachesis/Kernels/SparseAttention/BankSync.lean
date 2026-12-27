import Kernels.SparseAttention.BankRules
import Kernels.SparseAttention.MemorySync

/-! # Release and acquire on a pipeline word in its home CTA -/

namespace Lachesis.SparseAttention.Bank
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k} {w : Address}
  {i j m n o p s : Nat} {e a q z : H.E} {v : Val} {b : MbCount} {c : Fin k.nctas}
open CLC
private theorem signal_home {s : H.E} {o c : Nat} {op : Upd} {y : AsyncOp}
    (he : H.X.ev a = .unit s (.signal (mb c o) op v))
    (hs : H.X.ev s = .own t (t,i) 0 (.issue y)) : H.X.ctaOf a = c := by
  obtain ⟨_,_,_,_,_,_,_,hsp,hh,_⟩ := H.graph
  have hsh : H.X.space (sm c o) = .shared := by rw [hsp]; rfl
  have hho : H.X.home (sm c o) = c := by rw [hh]; rfl
  have hfp : mb c o = sm c o :: ((List.range 7).map fun j => sm c (o+(j+1))) := by
    unfold mb smBytesAt
    simp [List.range_succ_eq_map]
  have ht : H.X.thOf a = some t := by unfold thOf; rw [he]; simp only [hs]
  unfold ctaOf
  rw [ht,he]
  simp only [Access.signal,hfp]
  rw [List.find?_cons_of_pos (by simpa using hsh),Option.map_some,Option.getD_some,hho]

theorem Seat.strong (h : Seat H t i o n p a s) (hc : t.1 = u.1)
    (he : H.X.ev q = .own u (u,j) 1 (waited u.1 o m v)) : H.X.MorallyStrong a q := by
  have hq : H.X.ctaOf q = u.1.val := H.graph.own_cta he
  have ha : H.X.ctaOf a = u.1.val := by
    rw [← hc]
    cases h.pay with
    | own h _ => exact H.graph.own_cta h
    | signal hs h => exact signal_home h hs
  have hfp := h.pay.fp
  rw [hc] at hfp
  have hfq : H.X.fp q = mb u.1 o := by simp [Exec.fp,he,waited,Ev.fp]
  have hp : H.X.proxy a = .generic := by
    cases h.pay with
    | own h _ => exact proxy_own h nofun
    | signal _ h => simp [Exec.proxy,h,Access.signal,Op.obj,Op.operand?]
  have hs : ∃ sc, H.X.scope? a = some sc := by
    cases h.pay with
    | own h _ => simp [scope?,Exec.acc?,h,Op.scope?]
    | signal _ h => simp [scope?,Exec.acc?,h,Access.signal,Op.scope?]
  refine ⟨.inr ⟨?_,?_⟩,?_,fun _ _ => ⟨fun l => by rw [Exec.In,Exec.In,hfp,hfq],.inl ?_⟩⟩
  · obtain ⟨sc,hs⟩ := hs
    cases sc <;> simp [ScopeIncludes,hs,deviceOf,launchAt,cluOf,hq,ha]
  · simp [ScopeIncludes,scope?,Exec.acc?,he,waited,Op.scope?,hq,ha]
  · rw [hp,proxy_own he (by simp [waited])]
  · have addr : H.X.address a = (ids (Thread k) Nat Nat Loc).host.address (H.X.fp a) := by
      cases h.pay with
      | own h _ => simp [Exec.address,h,Exec.fp,Ev.fp]
      | signal _ h => simp [Exec.address,h,Exec.fp,Access.signal]
    rw [addr,hfp]
    simp [Exec.address,he,waited,Ev.fp]

theorem Pays.object {op : Upd} (C : Clock H) (h : Pays H t i w.val e op) : op.obj := by
  have hi : ¬H.X.IsInit e := by
    rintro ⟨_,_,r⟩
    cases h with
    | own he _ | signal _ he => cases he.symm.trans r
  have hr : H.X.Reads e := by
    cases h with
    | own he _ | signal _ he => simp [Reads,Exec.acc?,he,Access.signal,Op.reads]
  obtain ⟨_,_,_,g⟩ := C.contact (w := w) (c := t.1) (p := w.val) hi ⟨le_rfl,by omega⟩
    (by rw [Exec.In,h.fp,mb,mem_word]; omega)
  have obj := g.obj hr
  cases h with
  | own he _ | signal _ he => simpa [Exec.obj,Exec.acc?,he,Access.signal,Op.obj] using obj

theorem Clock.synced (C : Clock H) : Synced H := by
  intro t u i j o n s a q op v hc cell site wait ha rel he
  obtain ⟨_,_,tag,_⟩ := C.tag site
  let w : Address := ⟨o,cell,tag.word.2.2⟩
  have hw : (plan H t.1).wait w (n+1) q := ⟨u,j,v,hc.symm,wait,he⟩
  obtain ⟨p,hp⟩ := C.label site cell
  have waitOK := ((C.rules t.1).good H.ok q).wait hw
  obtain ⟨x,⟨l,j',s',hl,h⟩,_,obs⟩ := waitOK.reached n (by omega) p hp.bound
  have eq := h.index
  rw [hl] at eq
  obtain rfl : s = s' := hp.raw eq
  obtain ⟨rfl,rfl⟩ := C.by_seat site h.site cell hl.symm
  have one := ha.one C site cell h.pay (ha.object (w := w) C) (by simp)
  subst x
  exact (obs (h.strong hc he)).2 rel (by simp [acq,Exec.acc?,he,waited,Op.acq])

end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Clock.synced
