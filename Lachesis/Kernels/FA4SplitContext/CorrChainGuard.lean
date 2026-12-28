import Kernels.FA4SplitContext.CorrNoUnits
import Kernels.FA4SplitContext.MatrixWalk

/-! # A value instruction has a lower wait and an after fence
Within the short run from the wait through the four products, no
instruction publishes a score. This local fact will suffice even if
the execution stops before the next commit. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Prepare Tile Matrix
open Tile.Loader (NoCopy Quiet)
open Dispatch (Location Record)
variable {e : Env Reg Location} {x u i j k pc st : Nat}
  {y : Entry Location} {xs ys : List (Entry Location)}

def Packet (x u : Nat) (y : Entry Location) :=
  NoCopy y ∨ ∃ pc st d ac, d<4 ∧ y=Matrix.sum pc x u st d ac

def Watched (x u j : Nat) (xs : List (Entry Location)) :=
  ∃ a b pc odd pc', a<b ∧ b<j ∧
    xs[a]?=some (observe pc (shared x (112+8*u) 8) odd) ∧
    xs[b]?=some (fenceAt pc' .tcAfter) ∧
    ∀ ⦃l y⦄, a≤l → l<j → xs[l]?=some y → Packet x u y

theorem Packet.no_commit (h : Packet x u y) {m r} (shape : y.shape m r)
    (active : r.unit ≠ []) : Ev.issue .commit ∉ r.own.flatten := by
  rcases h with no|⟨_,_,_,_,_,rfl⟩
  · exact (active (no shape)).elim
  obtain ⟨_,_,_,_,rfl⟩ := shape
  simp [Mma.issue]

def Plain (x : Nat) (y : Entry Location) :=
  NoCopy y ∨ (∃ pc off, y=Matrix.signal pc x off) ∨
    ∃ pc u st i, u<2 ∧ y=Matrix.score pc x u st i

def Checked (x : Nat) (xs : List (Entry Location)) :=
  ∀ ⦃j y⦄, xs[j]?=some y →
    Plain x y ∨ ∃ pc u st d ac, u<2 ∧ d<4 ∧ y=Matrix.sum pc x u st d ac ∧ Watched x u j xs

theorem Watched.left (h : Watched x u j xs) (lt : j<xs.length) :
    Watched x u j (xs++ys) := by
  obtain ⟨a,b,pc,odd,pc',ab,bj,get,after,good⟩ := h
  refine ⟨a,b,pc,odd,pc',ab,bj,?_,?_,?_⟩
  · rwa [List.getElem?_append_left (by omega)]
  · rwa [List.getElem?_append_left (by omega)]
  intro l y lo hi hy
  rw [List.getElem?_append_left (by omega)] at hy
  exact good lo hi hy

theorem Watched.right (h : Watched x u j ys) :
    Watched x u (xs.length+j) (xs++ys) := by
  obtain ⟨a,b,pc,odd,pc',ab,bj,get,after,good⟩ := h
  refine ⟨xs.length+a,xs.length+b,pc,odd,pc',by omega,by omega,?_,?_,?_⟩
  · rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  · rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  intro l y lo hi hy
  rw [List.getElem?_append_right (by omega)] at hy
  exact good (l:=l-xs.length) (by omega) (by omega) hy

theorem Checked.append (a : Checked x xs) (b : Checked x ys) : Checked x (xs++ys) := by
  intro j y h
  by_cases lt : j<xs.length
  · rw [List.getElem?_append_left lt] at h
    rcases a h with plain|⟨_,_,_,_,_,hu,hd,rfl,watch⟩
    · exact .inl plain
    exact .inr ⟨_,_,_,_,_,hu,hd,rfl,watch.left lt⟩
  rw [List.getElem?_append_right (by omega)] at h
  rcases b h with plain|⟨_,_,_,_,_,hu,hd,rfl,watch⟩
  · exact .inl plain
  refine .inr ⟨_,_,_,_,_,hu,hd,rfl,?_⟩
  simpa only [Nat.add_sub_of_le (le_of_not_gt lt)] using watch.right (xs:=xs)

theorem checked_of_quiet (q : Quiet xs) : Checked x xs := by
  intro j y h
  exact .inl (.inl (q y (List.mem_of_getElem? h)))

theorem Checked.before (h : Checked x xs) (no : NoCopy y) : Checked x (y::xs) := by
  exact (checked_of_quiet (xs:=[y]) (Quiet.cons.mpr ⟨no,Quiet.nil⟩)).append h

private theorem protect {zs : List (Entry Location)} {odd : Bool}
    (hu : u<2) (h : Quiet xs) (all : ∀ y∈ys, Packet x u y) {pc' : Nat}
    (shape : zs = (observe pc (shared x (112+8*u) 8) odd :: xs)
      ++ fenceAt pc' .tcAfter :: ys) : Checked x zs := by
  subst zs
  let front := observe pc (shared x (112+8*u) 8) odd :: xs
  have clear : Quiet front := Quiet.cons.mpr ⟨NoCopy.wait,h⟩
  intro j y hy
  change (front ++ fenceAt pc' .tcAfter :: ys)[j]?=some y at hy
  rcases lt_or_ge j front.length with lt|after
  · rw [List.getElem?_append_left lt] at hy
    exact .inl (.inl (clear y (List.mem_of_getElem? hy)))
  rw [List.getElem?_append_right after] at hy
  by_cases eq : j=front.length
  · subst j
    rw [Nat.sub_self,List.getElem?_cons_zero] at hy
    cases Option.some.inj hy
    exact .inl (.inl NoCopy.fence)
  have lt : front.length<j := by omega
  rw [show j-front.length=(j-front.length-1)+1 by omega,List.getElem?_cons_succ] at hy
  rcases all _ (List.mem_of_getElem? hy) with no|⟨p,s,d,ac,hd,rfl⟩
  · exact .inl (.inl no)
  have lead : 0<front.length := Nat.succ_pos _
  refine .inr ⟨p,u,s,d,ac,hu,hd,rfl,0,front.length,pc,odd,pc',lead,lt,?_,?_,?_⟩
  · rw [List.getElem?_append_left lead];rfl
  · rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  intro l y _ _ hget
  rcases List.mem_append.mp (List.mem_of_getElem? hget) with fresh|used
  · exact .inl (clear _ fresh)
  rcases List.mem_cons.mp used with rfl|in_
  · exact .inl NoCopy.fence
  exact all _ in_


private theorem packet {odd : Bool} {p par : Nat} (hu : u<2) (quiet : Quiet xs) :
    Checked x ((observe pc (shared x (112+8*u) 8) odd :: xs) ++ Matrix.sums e e.lane p x u st par j) := by
  let ys := [Matrix.sum (p+9) x u st 0 (decide (j ≠ 0)),Matrix.sum (p+12) x u st 1 true,
    observe (p+13) (shared x (128+8*u) 8) (Phase.odd .parity par),fenceAt (p+14) .tcAfter,
    Matrix.sum (p+17) x u st 2 true,Matrix.sum (p+20) x u st 3 true]
  refine protect (pc:=pc) (pc':=p+7) (odd:=odd) (ys:=ys)
    (xs:=xs ++ [exchange e p (fun _ => 0)]) hu
    (Quiet.append.mpr ⟨quiet,Quiet.cons.mpr ⟨NoCopy.meeting,Quiet.nil⟩⟩) ?_ ?_
  · intro y hit
    simp only [ys,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr ⟨_,_,0,_,by decide,rfl⟩
    · exact .inr ⟨_,_,1,_,by decide,rfl⟩
    · exact .inl NoCopy.wait
    · exact .inl NoCopy.fence
    · exact .inr ⟨_,_,2,_,by decide,rfl⟩
    exact .inr ⟨_,_,3,_,by decide,rfl⟩
  simp only [Matrix.sums,only,if_true,ys,List.cons_append,List.nil_append,List.append_assoc]

theorem leader_packet {odd : Bool} {p par : Nat} {win : Fin 32}
    (hu : u<2) (quiet : Quiet xs) :
    Checked x ((observe pc (shared x (112+8*u) 8) odd :: xs) ++ Matrix.sums e win p x u st par j) := by
  by_cases won : win=e.lane
  · subst win; exact packet hu quiet
  apply checked_of_quiet
  simp [Matrix.sums,only,won,Quiet.append,Quiet.cons,Quiet.nil,quiet,NoCopy.wait,NoCopy.meeting,
    NoCopy.fence]

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.leader_packet
