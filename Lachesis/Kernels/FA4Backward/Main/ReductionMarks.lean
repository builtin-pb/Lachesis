import Kernels.FA4Backward.Main.ReductionRounds
import Kernels.FA4Backward.Main.NamedPending

/-! # Counting barrier 4 on the dQ path -/

namespace Lachesis.Backward.Main.Reduce.Shared
open Front Setup Exec Script
open FA4Causal (sm sm_eq)
open Load (Evidence Book)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p s b g : Nat}
  {x y q f : H.E} {a : Act} {v : Val} {r : Record}


theorem seat (hw : warp t < 4) : Named.Seat t 4 := by
  unfold warp at hw
  exact ⟨by decide,Nat.zero_le _,show tid t < 128 by omega⟩

open Classical in
noncomputable def mark (t : S.Thread) (a : Act) :=
  if ∃ pc, a = arrive4 t pc then some () else none

theorem phase_four (D : Setup S) (t : S.Thread) (hj : j ≤ (Main.actions D t).length) :
    Named.phase D t 4 j = (((Main.actions D t).take j).filterMap (mark t)).length := by
  classical
  induction j with
  | zero => simp [Named.phase]
  | succ i ih =>
    have hi : i < (Main.actions D t).length := hj
    rw [Named.phase,ih hi.le,List.take_succ_eq_append_getElem hi,List.filterMap_append,List.length_append]
    let a := (Main.actions D t)[i]
    have eq : (∃ w, Named.Tag D t 4 i w) ↔ ∃ pc, a = arrive4 t pc := by
      constructor
      · rintro ⟨w,h,pc,r⟩
        obtain rfl : w = true := by
          cases w
          · exact False.elim ((by decide : (4 : BarId) ≠ 5) (h rfl))
          rfl
        rw [List.getElem?_eq_getElem hi] at r
        exact ⟨pc,Option.some.inj r⟩
      rintro ⟨pc,e⟩
      exact ⟨true,nofun,pc,by rw [List.getElem?_eq_getElem hi]; exact congrArg some e⟩
    rw [ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)]
    change _ + _ = _ + ([a].filterMap (mark t)).length
    simp only [List.filterMap_cons,List.filterMap_nil,mark]
    split <;> rfl

theorem mark_four (t : S.Thread) (pc : Nat) :
    mark t (arrive4 t pc) = some () := by unfold mark; exact ite_eq_left ⟨pc,rfl⟩

theorem miss (ne : ∀ pc, point a ≠ some (.check pc 4)) : mark t a = none := by
  unfold mark
  apply ite_eq_right
  rintro ⟨pc,rfl⟩
  exact ne pc rfl

theorem mark_fixed {f : Record → Prop} : mark t (.localStep f) = none :=
  miss fun _ => nofun

theorem mark_zero {f : Nat → Record → Prop} : mark t (.check p 0 f) = none :=
  miss fun _ => nofun

theorem load_free (t : S.Thread) (pc q : Nat) (hq : q%16 = 0) :
    mark t (.tcLoad t pc q) = none := by
  apply miss
  intro k e
  have eq : Reduce.address t q = 4 := (Point.check.inj (Option.some.inj e)).2
  unfold Reduce.address FA4Causal.Act.tcAdr at eq
  omega

open private Named.Common Named.program from Kernels.FA4Backward.Main.NamedPending in
theorem pre_free (D : Setup S) (t : S.Thread) :
    (Pulse.reduceBook D t).pre.filterMap (mark t) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro a ha
  apply miss
  intro pc
  change a ∈ Load.lead D t ++ start t at ha
  rcases List.mem_append.mp ha with left|right
  · cases Named.program D t a left <;> simp [point,fixed,Main.elect,together,firstAction]
  simp only [start,List.mem_cons,List.not_mem_nil,or_false] at right
  rcases right with rfl|rfl|rfl <;> simp [point,Act.barrier]

theorem lead_free (D : Setup S) (t : S.Thread) (i : Nat) :
    (loadActs t i ++ retire D t).filterMap (mark t) = [] := by
  by_cases el : lane t = leader D t <;>
    simp only [loadActs,Issuer.waitAt,Issuer.after,retire,release,picked,gate,el,Main.elect,
      Act.poll,Act.signal,Act.warpBarrier,Act.tcWait,together,fixed,↓reduceIte,
      List.filterMap_append,List.filterMap_cons,List.filterMap_nil,
      load_free t 2940 64 (by decide),load_free t 2957 96 (by decide),mark_zero,mark_fixed] <;> rfl

theorem issue_free (D : Setup S) (t : S.Thread) (i j : Nat) :
    (issueActs D t i j).filterMap (mark t) = [] := by
  by_cases hw : warp t = 0 <;> by_cases el : lane t = leader D t <;>
    simp only [issueActs,gate,picked,copy,Act.cpReduce,hw,el,Main.elect,together,fixed,↓reduceIte,
      List.filterMap_append,List.filterMap_cons,List.filterMap_nil,mark_zero,mark_fixed] <;> rfl

theorem strip_pair (D : Setup S) (t : S.Thread) (i j : Nat) :
    (strip D t i j).filterMap (mark t) = [(),()] := by
  simp only [strip,writes4,Act.store4,fixed,List.filterMap_append,List.filterMap_cons,
    List.filterMap_nil,issue_free,mark_four,mark_fixed] <;> rfl

theorem strip_marks (D : Setup S) (t : S.Thread) (i : Nat) (l : List Nat) :
    ((l.flatMap (strip D t i)).filterMap (mark t)).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.filterMap_append,List.length_append,strip_pair,ih,List.length_cons]
    simp; omega

theorem page_marks (D : Setup S) (t : S.Thread) (l : List Nat) :
    ((l.flatMap (iteration D t)).filterMap (mark t)).length = 16*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.filterMap_append,List.length_append,ih,List.length_cons,iteration,
      List.filterMap_append,lead_free,List.nil_append,strips,strip_marks,List.length_range']
    omega

theorem prefix_marks (D : Setup S) (t : S.Thread) (n : Nat) :
    ((before D t n).filterMap (mark t)).length = 2*n := by
  rw [before]
  rw [List.filterMap_append,List.filterMap_append,lead_free,List.append_nil,
    List.filterMap_append,pre_free,List.nil_append]
  rw [List.length_append,strips,strip_marks,List.length_range']
  simp only [Pulse.reduceBook,Book.page,page_marks,List.length_range']
  omega

end Lachesis.Backward.Main.Reduce.Shared
#print axioms Lachesis.Backward.Main.Reduce.Shared.prefix_marks
