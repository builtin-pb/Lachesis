import Kernels.FA4SplitContext.MatrixLifetimeIndices
import Kernels.FA4SplitContext.MatrixFollowOffer
import Proofs.Kit.Warp.Protect

/-! # Only the allocator lane performs operations on the allocator word -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {b : Access Location Empty .thread} {u : Told}

theorem holder (F : Frame H) (hi : ¬H.X.IsInit e) (hl : H.X.In e (Room.word x)) :
    ∃ t : S.Thread, ∃ i k b, t.1.val=1 ∧ x=t.2.1.val ∧ t.2.2.val=384 ∧
      H.X.ev e=.own t (t,i) k (.acc b) ∧ Room.word x ∈ b.fp := by
  cases ev : H.X.ev e with
  | init => exact (hi ⟨_,_,ev⟩).elim
  | unit => exact (Room.no_unit ev hl).elim
  | own t q k y =>
    have ht := (Option.some.inj (H.owner ev hl)).symm
    obtain ⟨i,j,rfl,hit⟩ := H.own ev
    have lone : (Lachesis.ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
        (some 1,.alloc x 1) := inferInstance
    rw [In,fp_own ev] at hl
    have raw := lone.mem.mp hl
    obtain ⟨b,rfl⟩ := raw_acc H hit raw (by simp [History.meet])
    obtain ⟨_,hr,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨eq,lead⟩ := Room.owner F ht ev hr h (x:=x) raw
    exact ⟨_,_,_,_,ht,eq,lead,rfl,raw⟩

theorem word_site (H : History c S p f a) (ht : t.1.val=1) (hr : (H.runs t)[i]?=some r)
    (hit : (r.own[k]?).bind (·[j]?)=some (.acc b)) (mem : Room.word x ∈ b.fp) :
    ∃ pc, Site t pc r := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨a,z,_,step,_⟩ := Dispatch.issues_at run hr
  cases Room.issued H ht step (x:=x) with
  | clear q =>
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
    exact (q.1 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hj) mem).elim
  | @grant s arg u _ _ lead site own =>
    have mark : (r.own[0]?).bind (·[0]?) =
        some (.meet ((S.prog.env t).meet full s.meets) ⟨s.pc,arg⟩ u.ins) := by rw [own];rfl
    have eq : a.pc=s.pc := (Follow.issued H ht step ⟨0,0,mark⟩).1
    exact ⟨s.pc,lead,eq ▸ site,_,_,_,mark⟩

inductive Move (x : Nat) : Nat → Access Location Empty .thread → Prop
  | enter {d v} (fits : (Cond.room 16).eval v = some true → v.fits d 16) :
    Move x 0 ⟨[Room.word x],.rmw .weak (.alloc d 16) (some (.wait (.room 16))) v⟩
  | give {v} :
    Move x 1 ⟨[Room.word x],.rmw .weak (.relinquish 0) none v⟩
  | leave {v} :
    Move x 2 ⟨[Room.word x],.rmw .weak (.dealloc 0 0 16) none v⟩

theorem Move.single (h : Move x n b) : b.fp = [Room.word x] := by cases h <;> rfl

private theorem disjoint (h : Room.word x ∈ Matrix.cells n i j) : False := by
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp h
  obtain rfl : l = .alloc x 1 := (Prod.mk.inj eq).2
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hl
  obtain ⟨_,_,h⟩ := List.mem_map.mp h
  contradiction

private theorem from_gift (fits : (Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits n 16)
    (raw : ((gift t s u n).own[k]?).bind (·[j]?)=some (.acc b))
    (mem : Room.word t.2.1.val ∈ b.fp) :
    k=2 ∧ j=0 ∧ Move t.2.1.val 0 b := by
  rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
    simp only [gift,syncEvs,meetEv,Room.ask,List.cons_append,List.nil_append,List.getElem?_cons_zero,
      List.getElem?_cons_succ,List.getElem?_nil,Option.bind_some,Option.bind_none,
      Option.some.injEq,Ev.acc.injEq] at raw
  all_goals first | contradiction | subst b
  all_goals dsimp only at mem
  all_goals try (simp [History.meet,Room.word] at mem; done)
  · exact ⟨rfl,rfl,.enter fits⟩
  · exact (disjoint mem).elim
  obtain ⟨_,_,bad⟩ := W15.shared_byte mem
  cases bad

private theorem from_permit
    (raw : ((permit t s u).own[k]?).bind (·[j]?)=some (.acc b))
    (mem : Room.word t.2.1.val ∈ b.fp) :
    k=2 ∧ j=0 ∧ Move t.2.1.val 1 b := by
  rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [permit,syncEvs,meetEv] at raw
  all_goals subst b
  all_goals dsimp only at mem
  all_goals try (simp [History.meet,Room.word] at mem; done)
  exact ⟨rfl,rfl,.give⟩

private theorem from_drop
    (raw : ((drop t s u).own[k]?).bind (·[j]?)=some (.acc b))
    (mem : Room.word t.2.1.val ∈ b.fp) :
    k=2 ∧ j=0 ∧ Move t.2.1.val 2 b := by
  rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [drop,syncEvs,meetEv] at raw
  all_goals subst b
  all_goals dsimp only at mem
  all_goals try (simp [History.meet,Room.word] at mem; done)
  · exact ⟨rfl,rfl,.leave⟩
  exact (disjoint mem).elim

noncomputable def slot (B : Book H t) : Nat → Nat
  | 0 => (requesting c t).length
  | 1 => B.rest.length
  | _ => B.rest.length+2

theorem operation (B : Book H t) (ev : H.X.ev e=.own t (t,i) k (.acc b))
    (raw : ownAt H.runs t i k j=some (.acc b)) (mem : Room.word t.2.1.val ∈ b.fp) :
    k=2 ∧ j=0 ∧ ∃ n, Move t.2.1.val n b ∧ Combine.Point B.path i (slot B n) := by
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp raw
  obtain ⟨pc,site⟩ := word_site H B.launch hr h mem
  rcases shape B ev hr h site with ⟨pt,s,u,n,rfl,fits⟩|⟨pt,s,u,rfl⟩|⟨pt,s,u,rfl⟩
  · obtain ⟨h,j,tag⟩ := from_gift fits h mem
    exact ⟨h,j,_,tag,pt⟩
  · obtain ⟨h,j,tag⟩ := from_permit h mem
    exact ⟨h,j,_,tag,pt⟩
  obtain ⟨h,j,tag⟩ := from_drop h mem
  exact ⟨h,j,_,tag,pt⟩

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.operation
