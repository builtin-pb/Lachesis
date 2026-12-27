import Kernels.MoeDispatch.Exchange.Record
import Kernels.MoeDispatch.Exchange.Clock
import Kernels.MoeDispatch.Entry
import Kernels.AllReduce.Push.Turn

/-! # The phase updates as records

Block zero lane zero owns each update. Locate the two actions in this
thread and identify the only possible store by its name in the graph. -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {t : S.Thread} {i r : Nat} {e w : H.E}

def tickAt (k i : Nat) : Nat := entry k + (if i%2 = 0 then 17 else 26)

def Tick (H : History S C) (i r : Nat) (w : H.E) : Prop :=
  ∃ t : S.Thread, t.1.val = updater i r ∧ t.2.1.val = 0 ∧ t.2.2.val = 0 ∧
    AtStep H t (tickAt t.1.val i) 0 w

structure Updating (P : H.Prefix t (fun _ => True)) (i r : Nat) (a : AllReduce.VectorRead) : Prop where
  read : P.recd (entry t.1.val+15) = readVec (heapVec t.1.val r 0 4 1) (updateRead i) a.told
  write : P.recd (tickAt t.1.val i) =
    writeVec (heapVec t.1.val r 0 4 1) (updateWrite i) 4 [(a.get 0+1)%2^32]
  exit : ∀ {q k x}, H.X.ev x = .own t (t,q) k .exit → tickAt t.1.val i < q

def Updates (H : History S C) : Prop :=
  ∀ {t : S.Thread} {i r}, r < 8 → t.1.val = updater i r → t.2.1.val = 0 → t.2.2.val = 0 →
    ∃ P : H.Prefix t (fun _ => True), ∃ a, P.Aligned ∧ Updating P i r a

def TickCoverage (H : History S C) : Prop :=
  ∀ {r e l}, r < 8 → l ∈ globalBytes r 0 4 →
    H.X.Writes e → ¬H.X.IsInit e → H.X.In e l → ∃ i, Tick H i r e

theorem Updating.word {P : H.Prefix t (fun _ => True)} {a : AllReduce.VectorRead}
    (p : Updating P i r a) : (P.recd (tickAt t.1.val i)).own[0]? = some
    [.acc ⟨heapBytes t.1.val r 0 4,.write (updateWrite i) ((a.get 0+1)%2^32)⟩] := by
  rw [p.write]
  change some [Ev.acc ⟨heapBytes t.1.val r 0 4,.write (updateWrite i) (((a.get 0+1)%2^32)%2^32)⟩] = _
  rw [Nat.mod_mod]

def Updates.clock (traces : Updates H) (covers : TickCoverage H) : Clock H where
  tick i r w := r < 8 ∧ Tick H i r w
  writes hr mem wr ni hit := by
    obtain ⟨i,tick⟩ := covers hr mem wr ni hit
    exact ⟨i,hr,tick⟩
  once := by
    rintro i r e w ⟨hr,t,ht,ct,ut,a⟩ ⟨_,v,hv,cv,uv,b⟩
    obtain rfl := AllReduce.thread_ext (t:=t) (u:=v) (ht.trans hv.symm) (ct.trans cv.symm) (ut.trans uv.symm)
    obtain ⟨P,_,pa,p⟩ := traces hr ht ct ut
    exact a.once b pa p.word
  update := by
    rintro i r w ⟨hr,t,ht,ct,ut,h⟩
    obtain ⟨P,a,pa,p⟩ := traces hr ht ct ut
    have hw := h.action pa p.word
    have lt : entry t.1.val+15 < tickAt t.1.val i := by unfold tickAt; split <;> omega
    have recd : (P.recd (entry t.1.val+15)).own[0]? = some
        [.acc ⟨heapBytes t.1.val r 0 4,.read (updateRead i) .ret (a.told.own 0)⟩] := by
      rw [p.read]
      rfl
    obtain ⟨x,hx,po⟩ := previous pa hw lt recd
    exact ⟨t,x,_,_,_,_,_,a.pick.num 0,ht,hx,hw,po⟩
  finished := by
    intro i r hi hr finished
    let κ : Fin S.launches.length := ⟨updater i r,by rw [H.contract.length]; unfold updater launch; omega⟩
    have pos := (H.admits κ).launchable
    let t : S.Thread := ⟨κ,⟨0,pos.1⟩,⟨0,pos.2.1⟩⟩
    obtain ⟨P,_,pa,p⟩ := traces (t := t) (i := i) hr rfl rfl rfl
    obtain ⟨q,k,e,ev⟩ := finished t rfl
    obtain ⟨m,rfl,_⟩ := H.exit_pos ev
    obtain ⟨w,hw,_⟩ := previous pa ev (p.exit ev) p.word
    exact ⟨w,hr,t,rfl,rfl,rfl,_,hw⟩

end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.Updates.clock
