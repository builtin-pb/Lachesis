import Kernels.FA4SplitContext.CombineOffer
import Kernels.FA4SplitContext.CombineBarrier

/-! # The first barrier and the log load -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b : Nat} {z : State}
  {es : List (Entry (Option Nat × Loc))} {x : Entry (Option Nat × Loc)}
  {r : StepOut (Option Nat × Loc)} {R : Replies}

structure Active (c : Call) (t : S.Thread) (b : Nat) : Prop where
  third : t.1.val = 2
  request : b < c.batch
  lo : 2*c.q b ≤ t.2.1.val
  hi : t.2.1.val < 2*c.q (b+1)

theorem Active.peer (g : Active c t b) {u : S.Thread}
    (same : u.1.val = t.1.val) (sameX : u.2.1.val = t.2.1.val) : Active c u b :=
  ⟨same.trans g.third,g.request,sameX.symm ▸ g.lo,sameX.symm ▸ g.hi⟩

def startRow (c : Call) (t : S.Thread) (b : Nat) := 8*(t.2.1.val-2*c.q b)
def flat (c : Call) (t : S.Thread) (b : Nat) := startRow c t b + t.2.2.val/32
def token (c : Call) (t : S.Thread) (b : Nat) := c.q b + flat c t b % c.nq b
def head (c : Call) (t : S.Thread) (b : Nat) := flat c t b / c.nq b
def logBytes (t : S.Thread) := localBytes t (4*slot (producer t.2.2.val)) 4

noncomputable def early (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) :=
  CScan.front t c p a b ++ beginning c p.ℓ b (c.count b) (startRow c t b) t

noncomputable def firstBar (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) :=
  (early t c p a b).length

theorem unfolded (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) (R : Replies) :
    trace t c p a b R = early t c p a b ++
      (reduction t c p.ℓ (token c t b) (head c t b) (R.padded (c.count b)) R.max R.sums ++
       R.ending c p.ℓ t (token c t b) (head c t b) (c.count b)) := by
  rw [early,List.append_assoc]
  rfl

theorem first_index :
    (trace t c p a b R)[firstBar t c p a b]? = some (barrier (S.prog.env t) 243) := by
  rw [unfolded,firstBar,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem read_index :
    (trace t c p a b R)[firstBar t c p a b + 1]? = some
      (read 250 (logBytes t) (R.padded (c.count b) (S.prog.env t).lane)) := by
  rw [unfolded,firstBar,List.getElem?_append_right (Nat.le_succ _),Nat.succ_eq_add_one,Nat.add_sub_cancel_left]
  rfl

theorem first_size (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) :
    23 ≤ firstBar t c p a b := by
  simp only [firstBar,early,CScan.front,CScan.prefixScan,CScan.args,List.length_append,
    List.length_cons,List.length_nil,beginning,first_groups]
  omega

theorem prefill_quiet {start d : Nat} {u : KLaunch}
    (mem : x ∈ beginning c u b d start t) :
    x.meets = 0 ∧ ∀ m r, x.shape m r → x.reply r ∧ ∀ l o ins, Ev.meet l o ins ∉ r.own.flatten := by
  let Q (x : Entry (Option Nat × Loc)) :=
    x.meets = 0 ∧ ∀ m r, x.shape m r → x.reply r ∧ ∀ l o ins, Ev.meet l o ins ∉ r.own.flatten
  have cp (pc src dst) : Q (transfer pc src dst) := by
    refine ⟨rfl,?_⟩
    rintro _ _ ⟨_,rfl⟩
    exact ⟨trivial,by simp [copiedBytes]⟩
  have cm (pc) : Q (commit pc) := by
    refine ⟨rfl,?_⟩
    rintro _ _ rfl
    exact ⟨trivial,by simp⟩
  have dn (pc n) : Q (drain pc n) := by
    refine ⟨rfl,?_⟩
    rintro _ _ rfl
    exact ⟨trivial,by simp⟩
  have lg (s d l r) : Q (logs s d l r) := by
    unfold logs
    split
    · exact cp ..
    refine ⟨rfl,?_⟩
    rintro _ _ rfl
    exact ⟨trivial,by simp⟩
  have ok : ∀ x ∈ beginning c u b d start t, Q x := by
    simp only [beginning,first_groups,candidate]
    split_ifs <;> simp [cp,cm,dn,lg]
  exact ok x mem

theorem meeting_append (es xs : List (Entry (Option Nat × Loc))) :
    meetings (es ++ xs) = meetings es + meetings xs := by
  simp [meetings]

variable (A : Active c t b) (P : Path H t (trace t c p a b R) z 790)
include A

theorem first_number (H : History c S p f a) :
    meetings ((trace t c p a b R).take (firstBar t c p a b)) = scanCount b := by
  rw [unfolded,firstBar,List.take_append_of_le_length le_rfl,List.take_length]
  have count : meetings (CScan.front t c p a b) = scanCount b :=
    (Nat.zero_add _).symm.trans (CScan.front_script H A.third A.request).total
  have zero : meetings (beginning c p.ℓ b (c.count b) (startRow c t b) t) = 0 := by
    simp only [beginning,first_groups,candidate,logs]
    split_ifs <;> rfl
  rw [early,meeting_append,count,zero,add_zero]

include P

theorem first_checked (F : Frame H) (G : Supply H) :
    Checked P (firstBar t c p a b) := by
  have ready : Checked P (CScan.front t c p a b).length := by
    intro r hr vis
    apply CScan.past_front P F A.third A.request A.lo A.hi G.scan
    · intro eq; simp [P.steps_eq,eq] at hr
    intro s hs
    cases Option.some.inj (hs.symm.trans hr)
    exact vis
  refine ready.advance ?_
  intro i lo hi x hx j r pt hr shape vis
  rw [firstBar,early,List.length_append] at hi
  rw [trace,List.getElem?_append_right lo] at hx
  simp only [Replies.suffix] at hx
  rw [List.getElem?_append_left (by unfold startRow at hi; omega)] at hx
  exact ((prefill_quiet (List.mem_of_getElem? hx)).2 _ _ shape).1

theorem first_past : Past P (firstBar t c p a b) (scanCount b) := by
  intro i j pt lt k d q o ins hit
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp (id hit)
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
  have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  have small : j < (trace t c p a b R).length := by
    rw [unfolded,List.length_append]
    exact lt.trans_le (Nat.le_add_right _ _)
  let x := (trace t c p a b R)[j]
  have hx : (trace t c p a b R)[j]? = some x := List.getElem?_eq_getElem small
  have shape := pt.shape hx hr
  by_cases front : j < (CScan.front t c p a b).length
  · obtain ⟨role,lim⟩ := CScan.prefix_point P ⟨_,rfl⟩ (CScan.front_script H A.third A.request) front hx
    obtain ⟨rfl,_⟩ := role.identify shape mem
    cases role with
    | plain _ quiet => exact (quiet _ shape _ _ _ mem).elim
    | shfl eq => rw [eq] at lim; exact lim
  rw [firstBar,early,List.length_append] at lt
  rw [trace,List.getElem?_append_right (Nat.le_of_not_lt front)] at hx
  simp only [Replies.suffix] at hx
  rw [List.getElem?_append_left (by unfold startRow at lt; omega)] at hx
  exact (((prefill_quiet (List.mem_of_getElem? hx)).2 _ _ shape).2 _ _ _ mem).elim

theorem first_seat (F : Frame H) (G : Supply H) :
    Seat P (firstBar t c p a b) (scanCount b) 243 (fun _ => 0) :=
  Meeting.barrier0.seat A.third first_index (first_number A H) (first_checked A P F G) (first_past A P)

theorem log_checked (F : Frame H) (G : Supply H) :
    Checked P (firstBar t c p a b+1) := by
  refine Meeting.barrier0.advance F A.third first_index (first_seat A P F G) ?_
  intro u same sameX warp i k j o ins hit seen
  have B := A.peer same sameX
  obtain ⟨y,⟨Q⟩⟩ := path H B.third B.request B.lo B.hi R
  have loc : (S.prog.env t).meet full (scanCount b) = (S.prog.env u).meet full (scanCount b) := by
    rw [History.meet,History.meet,same,sameX,warp]
  rw [loc] at hit
  exact (first_seat B Q F G).identify hit seen

end Lachesis.FA4SplitContext.Combine
