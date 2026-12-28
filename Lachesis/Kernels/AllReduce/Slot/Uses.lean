import Kernels.AllReduce.Slot.Unique
import Kernels.AllReduce.Poll.Posted

/-! # All noninitial accesses to a slot word -/

namespace Lachesis.AllReduce.History.Buffers
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control}
  {r b i j : Nat} {e : H.E}

private theorem intersect {u c z : Nat}
    (fp : H.X.fp e = globalBytes u c 4) (hit : H.X.In e (none,.heap r (b+z)))
    (al : b%4 = 0) (ca : c%4 = 0) (hz : z < 4) : r = u ∧ b = c := by
  rw [In,fp,globalBytes.mem] at hit
  obtain ⟨m,hm,eq⟩ := hit
  obtain ⟨rfl,off⟩ := Loc.heap.inj (Prod.mk.inj eq).2
  omega

private theorem buffer {t : S.Thread} {k a op} (hr : r < 8)
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val a b 4,op⟩))
    (ha : a = r ∨ a = 14+r) : H.X.fp e = globalBytes r b 4 := by
  have call := H.contract.call t.1
  rcases ha with rfl|rfl
  · exact H.heap_own he (call.buffers_at (H.admits t.1) hr).memory
  · have h := call.multicast.2 _ hr
    rw [call.length] at h
    exact H.heap_own he h

variable (B : Buffers A)
include B

theorem uses {l} (hr : r < 8) (al : b%4 = 0) (hl : l ∈ globalBytes r b 4)
    (he : H.X.IsMemOp e) (ni : ¬H.X.IsInit e) (mem : H.X.In e l) :
    ∃ j, (H.slotSend j r b e ∨ H.slotClear j r b e) ∨ H.slotRead j r b e := by
  obtain ⟨z,hz,rfl⟩ := globalBytes.mem.mp hl
  obtain ⟨t,i,_,live,src⟩ := A.source he ni
  have only := (B.classify live).resolve_left fun off => src.exclude off hr mem
  obtain ⟨k,d,a,hit,ev⟩ := src.own_component only.1
  refine ⟨t.1.val/16,?_⟩
  cases only.2 hit with
  | store hp hq _ _ site eq _ _ =>
    rw [eq] at ev
    obtain ⟨_,u⟩ := site.route
    obtain ⟨rfl,rfl⟩ := intersect (buffer hq ev u.allocation) mem al (u.bounds H.contract).2 hz
    exact .inl (.inl ⟨hr,t,i,k,_,_,rfl,u.allocation,ev⟩)
  | read hq u _ eq _ =>
    rw [eq] at ev
    obtain ⟨rfl,rfl⟩ := intersect (buffer hq ev (.inl rfl)) mem al (u.bounds H.contract).2 hz
    exact .inr ⟨hr,t,i,k,_,_,rfl,ev⟩
  | clear hp part rank _ _ _ given visit eq =>
    rw [eq,rank] at ev
    rw [rank] at visit
    obtain ⟨_,_,active,_,_,offset⟩ := clear_position given visit
    have := (H.contract.clear_range given.valid active).1
    obtain ⟨rfl,rfl⟩ := intersect
      (buffer (Nat.mod_lt _ (by decide : 0 < 8)) ev (.inl rfl)) mem al (by omega) hz
    exact .inl (.inr ⟨hr,t,i,k,_,rfl,ev⟩)

theorem sends (he : H.slotSend j r b e) : H.PastGrid e ∧
    ∃ t : S.Thread, ∃ q k a s reader v, Route C j r b s a reader ∧ t.1.val = push j s ∧
      H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val a b 4,.write (.strong .relaxed .sys) v⟩) ∧
      v < 2^32 ∧ v ≠ 2^31 := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨t,hp,i,d,a,v,_,rfl,site,ev,past,bound,full⟩ := B.sent hn he
  obtain ⟨_,u⟩ := site.route
  exact ⟨past,t,_,_,_,_,_,_,u,by unfold push; omega,ev,bound,full⟩

theorem clears (he : H.slotClear j r b e) : H.PastGrid e ∧ Due (C.prior j) b ∧
    ∃ t : S.Thread, ∃ q k v, t.1.val = push j r ∧
      H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r b 4,
        .rmw (.strong (.relaxed,.relaxed) .sys) (.atom (.alu (.min 32 true)) [2^31] 4)
          (some .ret) v⟩) := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨t,hp,i,p,v,_,rfl,rfl,given,visit,ev,past⟩ := B.erased hn he
  obtain ⟨_,_,active,lt,hw,eq⟩ := clear_position given visit
  exact ⟨past,eq.symm ▸ H.contract.clear_due given.valid active (Calls.word_lt lt hw),t,_,_,_,
    by unfold push; omega,ev⟩

end Lachesis.AllReduce.History.Buffers
