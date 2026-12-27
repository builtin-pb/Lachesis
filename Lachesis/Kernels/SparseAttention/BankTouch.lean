import Kernels.SparseAttention.BankPacket
import Kernels.SparseAttention.CancelContact

/-! # Recovering the author of a shared byte access -/

namespace Lachesis.SparseAttention.Bank
open Front

variable {boot : Prop} {k : KLaunch} {t : Thread k} {c o s : Nat} {r : Rec} {tick : Option MbOp}
    {a : MbOp}

theorem Slot.away (h : Slot o) : ¬Cell o := by
  unfold Slot Soft.PeerByte Mask at h
  unfold Cell
  omega

theorem Word.away {b : Nat} (h : Word s) (hx : sm c o ∈ mb b s) : ¬Slot o := by
  rw [mb,CLC.mem_word] at hx
  unfold Word at h
  unfold Slot Soft.PeerByte Mask
  omega

theorem Packet.touch (pkt : Packet boot t tick r) (ho : Cell o) (ht : Touch r (sm c o)) :
    (∃ w, tick = none ∧ r = History.fresh t.1 w) ∨ ∃ b, tick = some b ∧ Tag t.1 b r := by
  cases pkt with
  | fresh range => exact .inl ⟨_,rfl,rfl⟩
  | tick tag => exact .inr ⟨_,rfl,tag⟩
  | idle h =>
    rcases ht with ⟨i,hi,x,hx,hl⟩|⟨i,hi,x,hx,hl⟩
    · exact ((h.own _ hi _ hx _ hl _ _ rfl).1 ho).elim
    · exact ((h.unit _ hi _ hx _ hl _ _ rfl).1 ho).elim
  | fetch hw slots =>
    rcases ht with ⟨st,hs,x,hx,hl⟩|⟨st,hs,_⟩
    · obtain rfl := List.mem_singleton.mp hs
      obtain ⟨⟨fp,j⟩,hj,eq⟩ := List.mem_map.mp hx
      cases eq
      obtain ⟨p,hp,h⟩ := slots _ (List.fst_mem_of_mem_zipIdx hj) _ hl
      unfold sm at hp
      cases hp
      exact (h.away ho).elim
    · cases hs
  | soft hw away =>
    simp [Touch] at ht
    exact (Slot.away (.inl (away _ ht _ _ rfl)) ho).elim
  | mask hw hl hs =>
    simp [Touch,sm] at ht
    unfold Cell at ho
    omega

def Write (r : Rec) (l : Loc) : Prop :=
  (∃ st ∈ r.own, ∃ a : Access Loc Empty .thread, .acc a ∈ st ∧ a.op.writes = true ∧ l ∈ a.fp) ∨
  (∃ st ∈ r.unit, ∃ a ∈ st, a.op.writes = true ∧ l ∈ a.fp)

theorem Write.touch {l : Loc} (ht : Write r l) : Touch r l := by
  rcases ht with ⟨i,hi,x,hx,_,hl⟩|⟨i,hi,x,hx,_,hl⟩
  · exact .inl ⟨i,hi,x,hx,hl⟩
  · exact .inr ⟨i,hi,x,hx,hl⟩

private theorem Clean.away {ls : List Loc} (h : Clean ls) (hl : sm c o ∈ ls) : ¬Slot o :=
  (h _ hl _ _ rfl).2.1 rfl

theorem Tag.at_word (tag : Tag s a r) (ht : Touch r (sm c o)) :
    ¬Slot o := by
  cases tag with
  | wait h =>
    simp [Touch,Shield.waitRec] at ht
    exact h.away ht
  | arrive h _ =>
    simp [Touch,Shield.arriveRec] at ht
    exact h.away ht
  | commit h _ | complete h _ _ =>
    simp [Touch,Access.signal] at ht
    exact h.away ht
  | rotary =>
    simp [Touch,Access.signal] at ht
    exact Word.away (s := 229536) (by unfold Word; decide) ht
  | request =>
    simp [Touch,Shield.askRec,Access.signal,mb,CLC.mem_word] at ht
    unfold Slot Soft.PeerByte Mask
    omega
  | tile h _ _ read write zero =>
    unfold tileRec at ht
    split at ht <;> simp [Touch,Access.signal] at ht
    all_goals
      repeat' first | exact read.away ht | exact write.away ht | exact zero.away ht |
        exact h.away ht | rcases ht with ht|ht

theorem Packet.writer (pkt : Packet boot t tick r) (ho : Slot o) (ht : Write r (sm c o)) :
    (Soft.PeerByte o ∧ wp t < 4 ∧ ∃ fp n, r = ⟨[[.acc ⟨fp,.write .weak n⟩]],[]⟩) ∨
    (Mask o ∧ wp t = 9 ∧ ln t < 8 ∧ ∃ stage < 3, ∃ n,
      r = ⟨[[.acc ⟨[sm t.1 (229376+8*stage+ln t)],.write .weak n⟩]],[]⟩) := by
  cases pkt with
  | fresh h =>
    have hl := ht.touch
    simp [Touch,History.fresh] at hl
    exact (h.away hl ho).elim
  | tick tag => exact (tag.at_word ht.touch ho).elim
  | idle h =>
    rcases ht with ⟨i,hi,x,hx,hw,hl⟩|⟨i,hi,x,hx,hw,hl⟩
    · exact ((h.own _ hi _ hx _ hl _ _ rfl).2.1 hw ho).elim
    · exact ((h.unit _ hi _ hx _ hl _ _ rfl).2.1 rfl ho).elim
  | fetch hw slots =>
    rcases ht with ⟨st,hs,x,hx,wr,_⟩|⟨st,hs,_⟩
    · obtain rfl := List.mem_singleton.mp hs
      obtain ⟨⟨fp,j⟩,hj,eq⟩ := List.mem_map.mp hx
      cases eq
      cases wr
    · cases hs
  | soft hw away =>
    have hl := ht.touch
    simp [Touch] at hl
    exact .inl ⟨away _ hl _ _ rfl,hw,_,_,rfl⟩
  | mask hw hl hs =>
    have hm := ht.touch
    simp [Touch,sm] at hm
    exact .inr ⟨by unfold Mask; omega,hw,hl,_,hs,_,rfl⟩

end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Packet.writer
