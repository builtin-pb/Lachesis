import Kernels.MoeDispatch.Exchange.Record
import Kernels.MoeDispatch.Exchange.Clock
import Kernels.MoeDispatch.Prepare.Trace
import Kernels.AllReduce.Push.Turn

/-! # The phase updates as records

Block zero lane zero owns each update. Locate the two actions in this
thread and identify the only possible store by its name in the graph. -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {t : S.Thread} {i r : Nat} {e w : H.E}

def Tick (H : History S C) (i r : Nat) (w : H.E) : Prop :=
  ∃ t : S.Thread, t.1.val = launch i 0 r ∧ t.2.1.val = 0 ∧ t.2.2.val = 0 ∧
    AtStep H t (entry t.1.val+17) 0 w

def Prepares (H : History S C) : Prop :=
  ∀ {t : S.Thread} {j r}, r < 8 → t.1.val = launch j 0 r → t.2.2.val = 0 →
    ∃ P : H.Prefix t (fun _ => True), P.Aligned ∧ Nonempty (Prepare.Plan P r 0)

theorem prepares
    (aligned : ∀ t : S.Thread, t.1.val/8%6 = 0 → ∃ P : H.Prefix t (fun _ => True), P.Aligned) :
    Prepares H := by
  intro t j r hr idx u
  unfold launch at idx
  have code : t.1.val/8%6 = 0 := by omega
  obtain ⟨P,pa⟩ := aligned t code
  have tr := Prepare.trace P code
  rw [show t.1.val%8 = r by omega,u] at tr
  exact ⟨P,pa,tr⟩

def TickCoverage (H : History S C) : Prop :=
  ∀ {r e l}, r < 8 → l ∈ globalBytes r 0 4 →
    H.X.Writes e → ¬H.X.IsInit e → H.X.In e l → ∃ i, Tick H i r e

theorem prepare_word {P : H.Prefix t (fun _ => True)}
    (p : Prepare.Plan P r 0) : (P.recd (entry t.1.val+17)).own[0]? = some
    [.acc ⟨heapBytes t.1.val r 0 4,.write .weak ((p.prev.get 0+2)%2^32)⟩] := by
  have recd : P.recd (entry t.1.val+17) =
      writeVec (heapVec t.1.val r 0 4 1) .weak 4 [(p.prev.get 0+2)%2^32] := by
    apply fun hm => (p.walk.path.record hm).2.2
    simp [Prepare.actions,Prepare.update]
  rw [recd]
  change some [Ev.acc ⟨heapBytes t.1.val r 0 4,.write .weak (((p.prev.get 0+2)%2^32)%2^32)⟩] = _
  rw [Nat.mod_mod]

def Prepares.clock (traces : Prepares H) (covers : TickCoverage H) : Clock H where
  tick i r w := r < 8 ∧ Tick H i r w
  writes hr mem wr ni hit := by
    obtain ⟨i,tick⟩ := covers hr mem wr ni hit
    exact ⟨i,hr,tick⟩
  once := by
    rintro i r e w ⟨hr,t,ht,ct,ut,a⟩ ⟨_,v,hv,cv,uv,b⟩
    obtain rfl := AllReduce.thread_ext (t:=t) (u:=v) (ht.trans hv.symm) (ct.trans cv.symm) (ut.trans uv.symm)
    obtain ⟨P,pa,⟨p⟩⟩ := traces hr ht ut
    exact a.once b pa (prepare_word p)
  update := by
    rintro i r w ⟨hr,t,ht,ct,ut,h⟩
    obtain ⟨P,pa,⟨p⟩⟩ := traces hr ht ut
    have hw := h.action pa (prepare_word p)
    have lt : entry t.1.val+15 < entry t.1.val+17 := by omega
    have rd : P.recd (entry t.1.val+15) =
        readVec (heapVec t.1.val r 0 4 1) .weak p.prev.told := by
      apply fun hm => (p.walk.path.record hm).2.2
      simp [Prepare.actions,Prepare.update]
    have recd : (P.recd (entry t.1.val+15)).own[0]? = some
        [.acc ⟨heapBytes t.1.val r 0 4,.read .weak .ret (p.prev.told.own 0)⟩] := by
      rw [rd]
      rfl
    obtain ⟨x,hx,po⟩ := previous pa hw lt recd
    exact ⟨t,x,_,_,_,_,_,p.prev.pick.num 0,ht,hx,hw,po⟩
  finished := by
    intro i r hi hr finished
    let κ : Fin S.launches.length := ⟨launch i 0 r,by rw [H.contract.length]; unfold launch; omega⟩
    have pos := (H.admits κ).launchable
    let t : S.Thread := ⟨κ,⟨0,pos.1⟩,⟨0,pos.2.1⟩⟩
    obtain ⟨P,pa,⟨p⟩⟩ := traces (t := t) (j := i) hr rfl rfl
    obtain ⟨q,k,e,ev⟩ := finished t rfl
    obtain ⟨m,rfl,_⟩ := H.exit_pos ev
    have lo := History.Prefix.exit_lower pa ev p.walk
    simp [Prepare.joinAt,Site.prepareBarrier] at lo
    obtain ⟨w,hw,_⟩ := previous pa ev (by omega : entry t.1.val+17 < m) (prepare_word p)
    exact ⟨w,hr,t,rfl,rfl,rfl,_,hw⟩

end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.Prepares.clock
