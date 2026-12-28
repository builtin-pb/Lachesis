import Kernels.FA4SplitContext.MatrixRoomIssued

/-! # No earlier operation in the requesting thread can touch this allocator -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Room
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {u : Told} {v : Pick} {x i j k m n d pc : Nat}
  {r : Record} {op : Instr Reg}
variable {w : Val} {r' : Record} {a' : Access Location Empty .thread}

private theorem after (H : History c S p f a) (ht : t.1.val = 1)
    (hit : (r.own[k]?).bind (·[j]?) = some (ask x d w))
    {rs : List Record} (run : Issues (S.prog.env t) s rs z)
    (lo : 1362 < s.pc) (ok : body s.pc) (hr : rs[i]? = some r) : False := by
  induction rs generalizing s i with
  | nil => simp at hr
  | cons q qs ih =>
    obtain ⟨y,step,go⟩ := run
    cases i with
    | zero =>
      cases Option.some.inj hr
      exact lo.ne ((issued H ht step).request hit).1.symm
    | succ i =>
      exact ih go (passed H ht step lo.le (Gate.limit ok H ht step)) (inside H ht step ok) hr

theorem first (H : History c S p f a) (ht : t.1.val = 1)
    (hr : (H.runs t)[i]? = some r)
    (hit : (r.own[k]?).bind (·[j]?) = some (ask x d w))
    {l : Nat} (earlier : (H.runs t)[l]? = some r')
    (raw : (r'.own[m]?).bind (·[n]?) = some (.acc a')) (mem : word x ∈ a'.fp)
    (lt : l < i) : False := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨s,y,_,next,rest⟩ := Dispatch.issues_at run earlier
  have site := ((issued H ht next).actor raw mem).2.2
  obtain ⟨ok,lo,hi⟩ : body s.pc ∧ 1362 ≤ s.pc ∧ s.pc < 5309 := by
    rcases site with eq|eq|eq <;> rw [eq] <;> decide
  apply after H ht hit rest (passed H ht next lo hi) (inside H ht next ok) (i:=i-(l+1))
  rwa [List.getElem?_drop,Nat.add_sub_of_le lt]

end Lachesis.FA4SplitContext.Tile.Matrix.Room
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Room.first
