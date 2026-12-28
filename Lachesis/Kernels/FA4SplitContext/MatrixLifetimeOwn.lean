import Kernels.FA4SplitContext.MatrixLifetimeShape

/-! # Synchronous accesses all have the same full-tile footprint -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat

variable {b : Access Location Empty .thread} {u : Told}

theorem seat_mem (hit : (some 1,Loc.cell x row col) ∈ Matrix.cells n i j) :
    n=x ∧ row<128 ∧ i ≤ col ∧ col < i+j := by
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp hit
  obtain rfl : l = Loc.cell x row col := (Prod.mk.inj eq).2
  exact (cell_rectangle.mp hl).imp_left Eq.symm

theorem gift_mem
    (raw : ((gift t s u n).own[k]?).bind (·[j]?) = some (.acc b))
    (hit : (some 1,Loc.cell x row col) ∈ b.fp) :
    k = 3 ∧ j = 0 ∧ t.2.1.val = x ∧ b =
      ⟨Matrix.cells x 0 512,.rmw .weak (.alloc n 16) none (u.own 4)⟩ := by
  rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
    simp only [gift,Room.ask,syncEvs,meetEv,List.cons_append,List.nil_append,List.getElem?_cons_zero,
      List.getElem?_cons_succ,List.getElem?_nil,Option.bind_some,Option.bind_none,
      Option.some.injEq,Ev.acc.injEq] at raw
  all_goals first | contradiction | subst b
  all_goals dsimp only at hit
  all_goals try (simp [History.meet,Room.ask,Room.word] at hit; done)
  · have eq := (seat_mem (x:=x) (row:=row) (col:=col) (n:=t.2.1.val) (i:=0) (j:=512) hit).1; subst x
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨_,_,bad⟩ := W15.shared_byte hit
  cases bad

theorem drop_mem
    (raw : ((drop t s u).own[k]?).bind (·[j]?) = some (.acc b))
    (hit : (some 1,Loc.cell x row col) ∈ b.fp) :
    k = 2 ∧ j = 1 ∧ t.2.1.val = x ∧ b =
      ⟨Matrix.cells x 0 512,.rmw .weak (.dealloc 0 0 16) none (u.own 3)⟩ := by
  rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [drop,syncEvs,meetEv] at raw
  all_goals subst b
  all_goals dsimp only at hit
  all_goals try (simp [History.meet,Room.word] at hit; done)
  have eq := (seat_mem (x:=x) (row:=row) (col:=col) (n:=t.2.1.val) (i:=0) (j:=512) hit).1; subst x
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem no_permit
    (raw : ((permit t s u).own[k]?).bind (·[j]?) = some (.acc b))
    (hit : (some 1,Loc.cell x row col) ∈ b.fp) : False := by
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp raw
  have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩
  simp [permit,syncEvs,meetEv] at mem
  rcases mem with rfl|rfl|rfl <;> simp [Room.word,History.meet] at hit

def GiftAt (H : History c S p f a) (x : Nat) (w : H.E) : Prop :=
  ∃ t : S.Thread, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val=384 ∧
    ∃ i n v, H.X.ev w = .own t (t,i) 3
      (.acc ⟨Matrix.cells x 0 512,.rmw .weak (.alloc n 16) none v⟩)

def DropAt (H : History c S p f a) (x : Nat) (w : H.E) : Prop :=
  ∃ t : S.Thread, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val=384 ∧
    ∃ i v, H.X.ev w = .own t (t,i) 2
      (.acc ⟨Matrix.cells x 0 512,.rmw .weak (.dealloc 0 0 16) none v⟩)

theorem cell_cases (F : Frame H) (E : W15.Election H)
    {q} (ev : H.X.ev w = .own t q k y) (mem : H.X.In w (some 1,.cell x row col)) :
    GiftAt H x w ∨ DropAt H x w := by
  have ht := (Option.some.inj (H.owner ev mem)).symm
  obtain ⟨i,j,rfl,hit⟩ := H.own ev
  have lone : (Lachesis.ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.cell x row col) := inferInstance
  rw [In,fp_own ev] at mem
  have raw := lone.mem.mp mem
  obtain ⟨b,rfl⟩ := raw_acc H hit raw (by simp [History.meet])
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨tid,m,site⟩ := actor F ht ev hr h raw
  obtain ⟨B⟩ := book F E ht (by omega)
  rcases shape B ev hr h site with ⟨_,s,u,n,rfl,_⟩|⟨_,s,u,rfl⟩|⟨_,s,u,rfl⟩
  · obtain ⟨rfl,rfl,cta,rfl⟩ := gift_mem h raw
    exact .inl ⟨t,ht,cta,tid,i,_,_,ev⟩
  · exact (no_permit h raw).elim
  obtain ⟨rfl,rfl,cta,rfl⟩ := drop_mem h raw
  exact .inr ⟨t,ht,cta,tid,i,_,ev⟩

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.cell_cases
