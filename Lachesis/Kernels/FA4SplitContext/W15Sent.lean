import Kernels.FA4SplitContext.W15Seen

/-! # The two release positions and the four-word store -/
namespace Lachesis.FA4SplitContext.W15.Check
open Front Exec
open Dispatch (Record Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k h n x : Nat} {r : Record}
  {e w : H.E} {d : Packet} {l : Location} (C : Checked H t)
include C

theorem given (h : Giving H t i e) :
    Position H t i 5 ∧ ∃ y, (H.runs t)[i]? = some ⟨[[y]],[]⟩ := by
  obtain ⟨v,ev⟩ := h
  obtain ⟨r,hr,mem⟩ := occurs ev
  have law := C ev hr (observed (here (by decide)) (.inr (.inr (here (by decide)))) mem)
  cases law with
  | other free => exact Bool.false_ne_true (free _ mem) |>.elim
  | take _ sh | hear _ sh => obtain ⟨_,_,rfl⟩ := sh; simp at mem
  | tell _ _ sh => obtain ⟨_,rfl⟩ := sh; simp [distinct] at mem
  | give count sh =>
    obtain ⟨_,rfl⟩ := sh
    exact ⟨prior count hr rfl,_,hr⟩
  | store _ _ _ eq => subst r; simp [Packet.stores] at mem

theorem told (h : Telling H t i e) :
    Position H t i 2 ∧ Elected H t ∧ ∃ y, (H.runs t)[i]? = some ⟨[[y]],[]⟩ := by
  obtain ⟨v,ev⟩ := h
  obtain ⟨r,hr,mem⟩ := occurs ev
  have law := C ev hr (observed (here (by decide)) (.inr (.inl (here (by decide)))) mem)
  cases law with
  | other free => exact Bool.false_ne_true (free _ mem) |>.elim
  | take _ sh | hear _ sh => obtain ⟨_,_,rfl⟩ := sh; simp at mem
  | give _ sh => obtain ⟨_,rfl⟩ := sh; simp [Ne.symm distinct] at mem
  | tell count lead sh =>
    obtain ⟨_,rfl⟩ := sh
    exact ⟨prior count hr rfl,lead,_,hr⟩
  | store _ _ _ eq => subst r; simp [Packet.stores] at mem

theorem packed (h : Stored H t i d) : Position H t i 1 ∧ d.Valid c := by
  obtain ⟨hr,w,k,y,hy⟩ := h
  have mem : Ev.acc ⟨Tile.shared t.2.1.val 2384 4,.write .weak d.tile⟩ ∈
      (d.stores t.2.1.val).own.flatten := by simp [Packet.stores]
  have law := C hy hr (observed (here (by decide)) (.inl (here (by decide))) mem)
  cases law with
  | other free => exact Bool.false_ne_true (free _ mem) |>.elim
  | take _ sh | hear _ sh => obtain ⟨_,_,eq⟩ := sh; cases eq
  | give _ sh | tell _ _ sh => obtain ⟨_,eq⟩ := sh; cases eq
  | store count _ ok eq =>
    have same := Stored.same ⟨hr,w,k,y,hy⟩
      ⟨hr.trans (congrArg some eq),w,k,y,hy⟩
    exact ⟨prior count hr rfl,same.symm ▸ ok⟩

theorem written {op : Access Location Empty .thread}
    (event : H.X.ev e = .own t (t,i) k (.acc op))
    (weak : ∃ n, op.op = .write .weak n)
    (hit : l ∈ op.fp) (mail : l ∈ Tile.shared t.2.1.val 2384 16) :
    Elected H t ∧ ∃ d, Stored H t i d := by
  obtain ⟨fp,op⟩ := op
  obtain ⟨n,rfl⟩ : ∃ n, op = .write .weak n := weak
  obtain ⟨r,hr,mem⟩ := occurs event
  have law := C event hr (observed hit (.inl mail) mem)
  cases law with
  | other free => exact Bool.false_ne_true (free _ mem) |>.elim
  | take _ sh | hear _ sh => obtain ⟨_,_,rfl⟩ := sh; simp at mem
  | give _ sh | tell _ _ sh => obtain ⟨_,rfl⟩ := sh; simp at mem
  | store _ lead _ eq => subst r; exact ⟨lead,_,hr,e,k,_,event⟩

end Lachesis.FA4SplitContext.W15.Check

#print axioms Lachesis.FA4SplitContext.W15.Check.written
