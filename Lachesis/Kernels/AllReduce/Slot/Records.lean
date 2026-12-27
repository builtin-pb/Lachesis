import Kernels.AllReduce.Slot.Site

/-! # Components of the issuing records -/

namespace Lachesis.AllReduce
open Front

namespace Push
variable {κ a o d r v : Nat}

theorem unicast_at (u : VectorRead) (hd : d < 4) :
    ((unicast κ a o u).own[0]?).bind (·[d]?) =
      some (.acc ⟨heapBytes κ a (o+4*d) 4,.write (.strong .relaxed .sys) (pair u d)⟩) := by
  have : pair u d %2^32 = pair u d := Nat.mod_eq_of_lt (pair_value u d).1
  rw [← this]
  interval_cases d <;> rfl

theorem broadcast_at (hr : r < 8) (hd : d < 4) :
    ((broadcast κ o v).own[0]?).bind (·[4*r+d]?) =
      some (.acc ⟨heapBytes κ (14+r) (o+4*d) 4,
        .write (.strong .relaxed .sys) (bits v (32*d) 32)⟩) := by
  change ((copies κ o).map _)[4*r+d]? = _
  rw [List.getElem?_map,copy_at _ _ hr hd,Nat.mul_comm d 4]
  rfl

private theorem index {κ o v k d : Nat} {x : Ev Location}
    (h : ((broadcast κ o v).own[k]?).bind (·[d]?) = some x) : k = 0 ∧ d < 32 := by
  obtain ⟨s,hs,hd⟩ := Option.bind_eq_some_iff.mp h
  cases k <;> simp [broadcast] at hs
  subst s
  exact ⟨rfl,by simpa only [List.length_map,copies_length] using
    (List.getElem?_eq_some_iff.mp hd).1⟩

end Push

namespace History.Buffers
open Push

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} (B : Buffers A)
  {t : S.Thread} {i : Nat}

theorem unicast (hp : t.1.val%16 < 8) (grid : entry t.1.val+11 < i)
    (idx : i = (B.plan t hp).z+15) (u : VectorRead) :
    B.Only t i (Push.unicast t.1.val (row (S:=S) C t % 8)
      (C.shardSlot (t.1.val/16) (row (S:=S) C t) (t.1.val%8) (lane (S:=S) C t)) u) := by
  refine ⟨rfl,?_⟩
  intro k d x h
  obtain ⟨s,hs,hd⟩ := Option.bind_eq_some_iff.mp h
  have hk : k = 0 := by cases k <;> simp [Push.unicast,writeVec] at hs ⊢
  subst k
  have len : s.length = 4 := by
    obtain rfl := (Option.some.inj hs).symm
    rfl
  have lt : d < 4 := len ▸ (List.getElem?_eq_some_iff.mp hd).1
  have eq := Option.some.inj (h.symm.trans (unicast_at u lt))
  exact .store hp (Nat.mod_lt _ (by decide : 0 < 8)) grid rfl
    (.shard idx lt rfl rfl rfl) eq (pair_value u d).1 (pair_value u d).2.1

theorem broadcast (hp : t.1.val%16 < 8) (grid : entry t.1.val+11 < i)
    (last : ∃ rec, (B.plan t hp).sums.getLast? = some (i,rec))
    (owner : row (S:=S) C t % 8 = t.1.val%8) {R : Nat → Nat}
    (narrow : PushNarrow R) (pack : PushPack R) :
    B.Only t i (Push.broadcast t.1.val
      (C.sumSlot (t.1.val/16) (row (S:=S) C t) (lane (S:=S) C t)) (R 581)) := by
  refine ⟨rfl,?_⟩
  intro k d x h
  obtain ⟨rfl,lt⟩ := Push.index h
  have hr : d/4 < 8 := by omega
  have hw : d%4 < 4 := by omega
  have eq : d = 4*(d/4)+d%4 := by omega
  have matchAt := broadcast_at (κ:=t.1.val)
    (o:=C.sumSlot (t.1.val/16) (row (S:=S) C t) (lane (S:=S) C t)) (v:=R 581) hr hw
  rw [←eq] at matchAt
  have good := pack.full narrow _ hw
  exact .store hp hr grid rfl (.sum last eq hw owner rfl rfl)
    (Option.some.inj (h.symm.trans matchAt)) good.1 good.2

theorem erase (hp : t.1.val%16 < 8) (grid : entry t.1.val+11 < i)
    (given : (B.worker t hp).Given (t.1.val/16)) (part : Bool) {rc : Record}
    (mem : (i,rc) ∈ B.sweep t hp part) : B.Only t i rc := by
  obtain ⟨_,_,v,_,_,_,rfl⟩ := (B.swept t hp part).uses H.contract given mem
  refine ⟨rfl,?_⟩
  intro k d x h
  cases k <;> cases d <;> simp [Clear.erase] at h
  exact .clear hp part rfl grid rfl rfl given mem h.symm

theorem read {n r : Nat} {off : Nat → Nat → Nat} {rc : Record}
    (hr : r < 8) (grid : t.1.val%16 < 8 → entry t.1.val+11 < i)
    (action : Poll.Action n (fun q w => heapBytes t.1.val r (off q w) 4) rc)
    (place : ∀ q < n, ∀ w < 4, ∃ s a, Route C (t.1.val/16) r (off q w) s a t.1.val) :
    B.Only t i rc := by
  constructor
  · rcases action with ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
  intro k d x h
  obtain ⟨q,hq,w,hw,_,_,eq,kind⟩ := action.component h
  obtain ⟨_,_,u⟩ := place _ hq _ hw
  exact .read hr u grid eq kind

end History.Buffers
end Lachesis.AllReduce
