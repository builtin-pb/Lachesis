import Kernels.SpeculativeTree.ChunkReached
import Kernels.SpeculativeTree.ChunkLocalAccess
import Kernels.SpeculativeTree.BufferInitial

/-! # A shared access has one CTA, one 32-bit word and one phase -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Exec
open AllReduce (sharedBytes)

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t u : S.Thread} {i j k s g w p : Nat} {a e : H.E}

structure Put (H : History S programs n calls) (e : H.E) (t : S.Thread) (s : Nat) : Prop where
  grid : t.1.val%3 = 1
  leader : t.2.2.val%32 = 0
  slot : s < 3
  ev : ∃ v, H.X.ev e = .own t (t,storeAt (calls (t.1.val/3)) t s) 0
    (.acc ⟨smem t (t.2.2.val/32),.write .weak v⟩)

structure Get (H : History S programs n calls) (e : H.E) (t : S.Thread) (s g w : Nat) : Prop where
  grid : t.1.val%3 = 1
  leader : t.2.2.val = 0
  slot : s < 3
  group : g < 9
  bound : w < 32
  ev : ∃ v, H.X.ev e = .own t (t,readAt (calls (t.1.val/3)) t s g) 0
    (.acc ⟨smem t w,.read .weak .ret v⟩)

variable {κ c b : Nat} {nm : String}
theorem cell (ok : Through H κ) (ht : κ%3 = 1)
    (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e)
    (hit : H.X.In e (some κ,.byte nm (some (c,none)) b)) :
    (∃ t : S.Thread, ∃ s, t.1.val = κ ∧ Put H e t s) ∨
    (∃ t : S.Thread, ∃ s g w, t.1.val = κ ∧ Get H e t s g w) := by
  obtain ⟨t,i,k,y,hk,he,hl⟩ := H.local_access ni mem hit
  have grid : t.1.val%3 = 1 := by rw [hk,ht]
  let Q := view H t grid
  have local_ : LocalByte y := ⟨_,_,_,_,hl⟩
  have cut := ok hk Q he (.inr (.inr ⟨_,rfl,.inl local_⟩))
  obtain ⟨r,j,hr,hx⟩ := Q.event he cut
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
  rcases touch hr ⟨_,List.mem_of_getElem? hs,_,List.mem_of_getElem? hj,local_⟩ with
    ⟨h,slot,lt,rfl,rfl⟩|⟨h,slot,lt,group,bound,rfl,rfl⟩
  · obtain ⟨rfl,_,rfl⟩ := stored_at hx
    exact .inl ⟨t,slot,hk,grid,h,lt,_,he⟩
  · obtain ⟨rfl,hj2,rfl⟩ := fetched_at hx
    exact .inr ⟨t,slot,group,_,hk,grid,h,lt,bound,read_offset bound hj2,_,he⟩

theorem smem_local (t : S.Thread) (w : Nat) (op : Op Empty .thread) :
    LocalByte ⟨smem t w,op⟩ :=
  ⟨_,_,_,_,sharedBytes.mem.mpr ⟨0,by decide,rfl⟩⟩

theorem Put.phase (p : Put H a t s) (ok : Through H t.1.val) :
    let i := storeAt (calls (t.1.val/3)) t s
    H.barIndex t i = 2*s ∧ ¬H.barAt t i := by
  obtain ⟨v,ev⟩ := p.ev
  let Q := view H t p.grid
  have cut := ok rfl Q ev (.inr (.inr ⟨_,rfl,.inl (smem_local _ _ _)⟩))
  obtain ⟨eq,h⟩ := store_phase (calls (t.1.val/3)) p.leader p.slot
  exact ⟨(Q.phase cut.le).trans eq,mt (Q.barrier cut).mp h⟩

theorem Get.phase (p : Get H a t s g w) (ok : Through H t.1.val) :
    let i := readAt (calls (t.1.val/3)) t s g
    H.barIndex t i = 2*s+1 ∧ ¬H.barAt t i := by
  obtain ⟨v,ev⟩ := p.ev
  let Q := view H t p.grid
  have cut := ok rfl Q ev (.inr (.inr ⟨_,rfl,.inl (smem_local _ _ _)⟩))
  obtain ⟨eq,h⟩ := read_phase (calls (t.1.val/3)) p.leader p.slot p.group
  exact ⟨(Q.phase cut.le).trans eq,mt (Q.barrier cut).mp h⟩

theorem Put.fp (p : Put H a t s) : H.X.fp a = smem t (t.2.2.val/32) := by
  obtain ⟨_,ev⟩ := p.ev
  rw [fp_own ev]
  exact sharedBytes.mapped

theorem Get.fp (p : Get H a t s g w) : H.X.fp a = smem t w := by
  obtain ⟨_,ev⟩ := p.ev
  rw [fp_own ev]
  exact sharedBytes.mapped

theorem Put.not_read (p : Put H a t s) : ¬H.X.Reads a := by
  obtain ⟨_,ev⟩ := p.ev
  simp [Reads,acc?,ev,Op.reads]

theorem Get.not_write (p : Get H a t s g w) : ¬H.X.Writes a := by
  obtain ⟨_,ev⟩ := p.ev
  intro hw
  unfold Exec.Writes Exec.acc? at hw
  rw [ev] at hw
  exact Bool.false_ne_true hw

theorem same_word {l : Location} (h : l ∈ smem t w) (h' : l ∈ smem u p) :
    t.1 = u.1 ∧ t.2.1.val = u.2.1.val ∧ w = p := by
  obtain ⟨i,hi,rfl⟩ := sharedBytes.mem.mp h
  obtain ⟨j,hj,e⟩ := sharedBytes.mem.mp h'
  simp only [Prod.mk.injEq,Option.some.injEq,Loc.byte.injEq] at e
  exact ⟨Fin.ext e.1,e.2.2.1.1,by omega⟩

end Lachesis.SpeculativeTree.Chunk
