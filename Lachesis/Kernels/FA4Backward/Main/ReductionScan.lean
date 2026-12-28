import Kernels.FA4Backward.Main.ReductionRounds
import Kernels.FA4Backward.Main.TrafficPayload

/-! # Indexing every observed dQ access

Refine the role census at barrier 4 to the global strip number and
the actual store vector or bulk read in that strip. -/

namespace Lachesis.Backward.Main.Reduce.Shared
open Front Setup Exec Script
open FA4Causal (sm sm_eq)
open Load (Evidence Book)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p s b g : Nat}
  {x y q f : H.E} {a : Act} {v : Val} {r : Record}


open Traffic


inductive EntryAt (D : Setup S) (t : S.Thread) : Nat → Act → Prop where
  | store {n j : Nat} (hn : n < 8*work D t) (hj : j < 2) :
      EntryAt D t (startAt D t n+j) (.store4 t (offset t (n%8) j))
  | bulk {n : Nat} (hn : n < 8*work D t) (hw : warp t = 0) (el : lane t = leader D t) :
      EntryAt D t (startAt D t n+5) (copy D t (n/8) (n%8))

def Scan (D : Setup S) (t : S.Thread) (n : Nat) (l : List Act) :=
  ∀ ⦃j a m r⦄, l[j]? = some a → shape t a m r → ¬ Fits skip r → EntryAt D t (n+j) a

namespace Scan

variable {l part : List Act}

theorem join (left : Scan D t n l) (right : Scan D t (n+l.length) part) :
    Scan D t n (l++part) := by
  intro j a m r h hs target
  by_cases hit : j < l.length
  · rw [List.getElem?_append_left hit] at h
    exact left h hs target
  rw [List.getElem?_append_right (by omega)] at h
  rw [show n+j=n+l.length+(j-l.length) by omega]
  exact right h hs target

theorem empty (h : ∀ a ∈ l, Section t (fun _ => False) a) : Scan D t n l :=
  fun {_ a _ _} ha hs target =>
    False.elim (((h a (List.mem_of_getElem? ha)).fits hs).resolve_left target)

theorem step (head : EntryAt D t n a ∨ Section t (fun _ => False) a)
    (tail : Scan D t (n+1) l) : Scan D t n (a::l) := by
  intro j b m r get form loc
  cases j with
  | zero =>
    obtain rfl := Option.some.inj get
    exact head.resolve_right (fun h => ((h.fits form).resolve_left loc))
  | succ j =>
    rw [show n+j.succ=n+1+j by omega]
    exact tail get form loc

theorem body (hn : n < 8*work D t) :
    Scan D t (startAt D t n) (Reduce.strip D t (n/8) (n%8)) := by
  unfold Reduce.strip writes4 issueActs
  refine join (join ?_ ?_) (empty (Section.one .bar))
  · exact step (.inl (.store hn (by decide : 0 < 2)))
      (step (.inl (.store hn (by decide : 1 < 2))) (empty (Section.cons .fence (Section.one .bar))))
  by_cases hw : warp t = 0
  · rw [gate,ite_eq_left hw]
    refine join ?_ (empty (Section.cons .commit (Section.cons .wait (Section.one .fence))))
    unfold Main.picked
    refine step (.inr .elect) ?_
    unfold gate
    split
    · exact step (.inl (.bulk hn hw (by assumption))) (empty (by simp))
    exact empty (by simp)
  rw [gate,ite_eq_right hw]
  exact empty (by simp)

theorem set (hi : i < work D t) (hs : s ≤ 8) :
    Scan D t ((Load.lead D t).length+3+i*stride D t+leading D t) (strips D t i 0 s) := by
  induction s with
  | zero => exact empty (by simp [strips])
  | succ s ih =>
    have ok : s < 8 := hs
    rw [strips,List.range'_concat,List.flatMap_append,List.flatMap_singleton,zero_add,one_mul]
    refine join (ih (by omega)) ?_
    rw [run_size,List.length_range']
    have sh := body (D:=D) (t:=t) (n:=8*i+s) (by omega)
    rw [startAt,show (8*i+s)/8 = i by omega,show (8*i+s)%8 = s by omega] at sh
    exact sh

theorem turn (hi : i < work D t) :
    Scan D t ((Load.lead D t).length+3+i*stride D t) (iteration D t i) := by
  unfold iteration
  refine join (empty ?_) (set hi le_rfl)
  unfold loadActs Issuer.waitAt retire Reduce.release
  exact Section.append (Section.cons (.poll (by decide)) (Section.cons .fence (Section.cons .tcLoad (Section.one .tcLoad))))
    (Section.cons .tcWait (Section.cons .fence (Section.cons .warpBarrier
      (Section.cons .fence (Section.cons .fence (Section.chosen (Section.one (.signal (by decide)))))))))

theorem turns (hi : i ≤ work D t) :
    Scan D t ((Load.lead D t).length+3) (iterations D t 0 i) := by
  induction i with
  | zero => exact empty (by simp [iterations])
  | succ i ih =>
    rw [iterations,List.range'_concat,List.flatMap_append,List.flatMap_singleton,zero_add,one_mul]
    refine join (ih (by omega)) ?_
    rw [turns_size,List.length_range']
    exact turn hi

theorem role (D : Setup S) (t : S.Thread) :
    Scan D t (Load.lead D t).length (program D t) := by
  unfold program start trailer
  exact join (empty (Section.cons .bar (Section.cons .broadcast (Section.one .broadcast))))
    (join (turns le_rfl)
      (empty (Section.append (Section.optional (Section.one .wait)) (Section.cons .bar (Section.cons .wait (Section.cons .bar (Section.one .exit)))))))

end Scan
end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.Scan.role
