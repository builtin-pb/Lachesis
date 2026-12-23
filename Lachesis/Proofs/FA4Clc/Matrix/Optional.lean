import Proofs.FA4Clc.Paths.Visits
import Proofs.FA4Clc.Matrix.Trace

/-!
# A conditional transfer forces its fences and waits

Between two recorded points, one predicate controls a set of forward
skips. Read the skipped intervals from the branches. With the predicate
set, a lane stays outside these intervals. With the predicate clear, no
jump crosses a point in them. The predicate can change only before the
first such interval. A transfer in any interval therefore forces every
earlier marker, and every later marker the lane gets past.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow
open FA4 (Point Profile Thread)
open FA4.Matrix (Lane LaneOp Marker)

namespace Optional

/-- A segment between recorded positions. The gaps are open intervals
between a guarded jump and its destination. -/
structure Segment where
  lo : Nat
  hi : Nat
  pred : Nat
  gaps : List (Nat × Nat)

private def segment (code : List Flow.Line) (lo hi : Nat) : Segment :=
  let jumps := code.zipIdx.filterMap fun ((g,i),pc) =>
    match g,i with
    | some (r,true),.bra dst => if lo ≤ pc ∧ pc < hi then some (r,pc,dst) else none
    | _,_ => none
  let pred := (jumps.head?.map Prod.fst).getD 0
  ⟨lo,hi,pred,jumps.filterMap fun (r,pc,dst) =>
    if r = pred then some (pc,dst) else none⟩

private def scale (code : List Flow.Line) (g : Nat) :=
  segment code (5403+229*g) (5629+230*g)

private def drain (code : List Flow.Line) (g : Nat) :=
  segment code (5873+352*g) (6212+354*g)

namespace Segment

variable (s : Segment)

def active (pc : Nat) :=
  s.gaps.any fun (a,b) => a < pc && pc < b

def inside (pc : Nat) := s.lo < pc && pc < s.hi && s.active pc

def choices (pc : Nat) (g : Guard Nat) (i : Instr Nat) (skip : Bool) :=
  match i with
  | .bra dst =>
    if g = some (s.pred,true) then [if skip then dst else pc+1]
    else Warp.succs pc g i
  | _ => Warp.succs pc g i

def edge (pc : Nat) (g : Guard Nat) (i : Instr Nat) : Bool :=
  if (Instr.dsts i).contains s.pred then
    (Warp.succs pc g i).all fun q => s.gaps.all fun ab => q ≤ ab.1
  else
    (s.active pc || (s.choices pc g i true).all fun q => !s.active q) &&
    (s.choices pc g i false).all fun q =>
      (List.range' (pc+1) (q-(pc+1))).all fun y => !s.active y

def check (code : List Flow.Line) :=
  !s.active s.lo && code.zipIdx.all fun ((g,i),pc) =>
    if s.lo ≤ pc ∧ pc < s.hi then s.edge pc g i else true

def skips (env : Env Nat Loc) (a : State) :=
  (Guard.eval env a (some (s.pred,true))).getD false

/-- In the absence of marker `p`, a lane on the skip path cannot have
reached the observed transfer at index `n`. On the other path it cannot
have passed the marker. -/
def Holds (env : Env Nat Loc) (p n k : Nat) (a : State) : Prop :=
  (s.skips env a = true → s.active a.pc = false ∧ k < n) ∧
  (s.skips env a = false → a.pc ≤ p)

variable {s} {env : Env Nat Loc} {a b : State} {g : Guard Nat} {i : Instr Nat}
  {q p x k n : Nat} {r : StepOut Loc}

private theorem choice (s : Segment) (step : Warp.nextPc env a g i = some q)
    (mem : q ∈ Warp.succs a.pc g i) :
    q ∈ s.choices a.pc g i (s.skips env a) := by
  unfold choices
  split
  · split
    · subst g
      unfold Warp.nextPc at step
      unfold skips
      cases h : Guard.eval env a (some (s.pred,true)) with
      | none => simp [h] at step
      | some v =>
        cases v <;> simp [h] at step ⊢ <;> exact step.symm
    exact mem
  exact mem

private theorem below (early : s.gaps.all fun ab => q ≤ ab.1) (hx : s.active x) :
    q < x := by
  obtain ⟨⟨u,v⟩,mem,yes⟩ := List.any_eq_true.mp hx
  have first : q ≤ u := of_decide_eq_true (List.all_eq_true.mp early _ mem)
  exact first.trans_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1)

private theorem advance (test : s.edge a.pc g i) (facts : Warp.StepFacts env a g i r b)
    (live : b.fault = false) (mem : b.pc ∈ Warp.succs a.pc g i)
    (hot : s.active p) (used : s.active x)
    (absent : a.pc ≠ p) (prior : b.pc < x → k+1 < n) (atN : k+1 = n → b.pc = x)
    (prev : s.Holds env p n k a) : s.Holds env p n (k+1) b := by
  unfold edge at test
  split at test
  · have early := List.all_eq_true.mp test _ mem
    exact ⟨fun _ => ⟨Bool.eq_false_iff.mpr fun h => Nat.lt_irrefl _ (below early h),
      prior (below early used)⟩,fun _ => (below early hot).le⟩
  rename_i unchanged
  have frame := facts.regs live s.pred (fun h => unchanged (List.contains_iff_mem.mpr h))
  have same : s.skips env b = s.skips env a := by simp [skips,Guard.eval,TState.val,frame]
  have next := choice s (facts.pc live) mem
  obtain ⟨skipped,clear⟩ := Bool.and_eq_true_iff.mp test
  constructor
  · intro h
    rw [same] at h
    obtain ⟨cold,le⟩ := prev.1 h
    rw [h] at next
    have miss : s.active b.pc = false := by
      have all := (Bool.or_eq_true_iff.mp skipped).resolve_left (by simp [cold])
      simpa using List.all_eq_true.mp all _ next
    refine ⟨miss,?_⟩
    by_contra no
    rw [atN (by omega)] at miss
    exact Bool.false_ne_true (miss.symm.trans used)
  intro h
  rw [same] at h
  have le := prev.2 h
  rw [h] at next
  by_contra past
  have gap : p ∈ List.range' (a.pc+1) (b.pc-(a.pc+1)) :=
    List.mem_range'.mpr ⟨p-(a.pc+1),by omega,by omega⟩
  have miss := List.all_eq_true.mp (List.all_eq_true.mp clear _ next) _ gap
  simp [hot] at miss

private theorem transition {rs : List (StepOut Loc)} {tape : Tape env rs}
    (test : s.check env.code) (hit : k+1 < rs.length)
    (range : s.lo ≤ (tape.st k).pc ∧ (tape.st k).pc < s.hi)
    (hot : s.active p) (used : s.active x)
    (absent : (tape.st k).pc ≠ p) (prior : (tape.st (k+1)).pc < x → k+1 < n)
    (atN : k+1 = n → (tape.st (k+1)).pc = x)
    (prev : s.Holds env p n k (tape.st k)) : s.Holds env p n (k+1) (tape.st (k+1)) := by
  obtain ⟨_,guard,op,line,facts⟩ := Warp.stepFacts
    (tape.step (List.getElem?_eq_getElem (Nat.lt_of_succ_lt hit)))
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).2 _
    (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  have pass : s.edge (tape.st k).pc guard op := by simpa only [if_pos range] using checked
  rcases Warp.nextPc_mem (facts.pc (tape.fault_free hit)) with edge|last
  · exact advance pass facts (tape.fault_free hit) edge hot used absent prior atN prev
  obtain ⟨_,_,_,lookup,_⟩ := Warp.stepFacts (tape.step (List.getElem?_eq_getElem hit))
  simp [last] at lookup

end Segment

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Thread ℓ} {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Flow.Barriers.Mailbox.Stream}
  {f : Profile ℓ runs} {w : Work ℓ}
  {a z lo hi x p : Nat}

private theorem position {u : Point} (left : ¬u < ⟨a,z,lo⟩)
    (right : ¬(⟨a,z,hi⟩ : Point) < u) (pc : u.pc = x) :
    u = ⟨a,z,x⟩ ∧ lo ≤ x ∧ x ≤ hi := by
  cases u
  change ¬Point.Lt _ _ at left right
  simp only [Point.Lt,Point.mk.injEq] at left right pc ⊢
  omega

private theorem forward {i j : Nat} (lt : i < j) : (⟨a,z,i⟩ : Point) < ⟨a,z,j⟩ :=
  .inr ⟨rfl,.inr ⟨rfl,lt⟩⟩

private theorem increasing {i j : Nat} (lt : (⟨a,z,i⟩ : Point) < ⟨a,z,j⟩) : i < j := by
  change Point.Lt _ _ at lt
  simpa [Point.Lt] using lt

set_option maxHeartbeats 600000 in
private theorem forces (H : Paths.ProfileOf tape win v f) {s : Segment}
    (test : s.check d.body)
    (left : f.Prior d t ⟨a,z,s.lo⟩) (right : f.Prior d t ⟨a,z,s.hi⟩)
    (mark : s.inside p) (data : s.inside x) (used : f.reached t ⟨a,z,x⟩) :
    f.Prior d t ⟨a,z,p⟩ := by
  simp only [Segment.inside,Bool.and_eq_true,decide_eq_true_eq] at mark data
  obtain ⟨n,hn,pn⟩ := used
  obtain ⟨m,mn,pm⟩ := left.prior hn (by rw [pn]; exact forward data.1.1)
  have hm := mn.trans hn
  have through {j : Nat} (hj : j < (runs t).length) (nj : n ≤ j)
      (past : (⟨a,z,p⟩ : Point) < f.pos t j) (last : ¬(⟨a,z,s.hi⟩ : Point) < f.pos t j) :
      f.reached t ⟨a,z,p⟩ := by
    by_contra absent
    have row {k : Nat} (mk : m ≤ k) (kj : k ≤ j) :
        f.pos t k = ⟨a,z,((tape t).st k).pc⟩ ∧
        s.lo ≤ ((tape t).st k).pc ∧ ((tape t).st k).pc ≤ s.hi := by
      have hk := kj.trans_lt hj
      refine position ?_ ?_ (H.pc hk)
      · rw [← pm]
        exact fun h => Nat.not_lt_of_ge mk ((f.lt hk hm).mp h)
      intro h
      rcases kj.eq_or_lt with rfl|lt
      · exact last h
      exact last (Point.trans h (f.mono hj lt))
    have mj := mn.le.trans nj
    obtain ⟨endpt,_,cap⟩ := row mj le_rfl
    have hold (k : Nat) (mk : m ≤ k) (kj : k ≤ j) :
        s.Holds ((ℓ.prog d).env t) p n k ((tape t).st k) := by
      induction k,mk using Nat.le_induction with
      | base =>
        have pc : ((tape t).st m).pc = s.lo := (H.pc hm).symm.trans (congrArg Point.pc pm)
        refine ⟨fun _ => ⟨?_,mn⟩,fun _ => pc.le.trans mark.1.1.le⟩
        rw [pc]
        simpa using (Bool.and_eq_true_iff.mp test).1
      | succ k mk ih =>
        have hk := kj.trans_lt hj
        obtain ⟨here,lo,_⟩ := row mk (by omega)
        have next := (row (by omega : m ≤ k+1) kj).1
        have lt := f.mono hj (show k < j from kj)
        rw [here,endpt] at lt
        refine Segment.transition (tape := tape t) test hk ⟨lo,(increasing lt).trans_le cap⟩
          mark.2 data.2 ?_ ?_ ?_ (ih (by omega))
        · intro eq
          exact absent ⟨k,by omega,by rw [here,eq]⟩
        · intro early
          exact (f.lt hk hn).mp (by rw [next,pn]; exact forward early)
        intro eq
        rw [eq,← H.pc hn,pn]
    have inv := hold j mj le_rfl
    rw [endpt] at past
    cases flag : s.skips ((ℓ.prog d).env t) ((tape t).st j) with
    | true => exact Nat.not_lt_of_ge nj (inv.1 flag).2
    | false => exact Nat.not_lt_of_ge (inv.2 flag) (increasing past)
  have finish {j : Nat} (hj : j < (runs t).length) (past : (⟨a,z,p⟩ : Point) < f.pos t j)
      (last : ¬(⟨a,z,s.hi⟩ : Point) < f.pos t j) : f.reached t ⟨a,z,p⟩ := by
    rcases le_or_gt n j with nj|jn
    · exact through hj nj past last
    apply through hn le_rfl (Point.trans past (f.mono hn jn))
    rw [pn]
    intro h
    exact Nat.not_lt_of_ge data.1.2.le (increasing h)
  have atEnd (arrived : f.reached t ⟨a,z,s.hi⟩) : f.reached t ⟨a,z,p⟩ := by
    obtain ⟨j,hj,eq⟩ := arrived
    exact finish hj (by rw [eq]; exact forward mark.1.2) (by rw [eq]; exact Point.irrefl _)
  constructor
  · intro j hj past
    have reached : f.reached t ⟨a,z,p⟩ := by
      by_cases later : (⟨a,z,s.hi⟩ : Point) < f.pos t j
      · obtain ⟨k,lt,eq⟩ := right.prior hj later
        exact atEnd ⟨_,lt.trans hj,eq⟩
      exact finish hj past later
    obtain ⟨k,hk,eq⟩ := reached
    exact ⟨k,(f.lt hk hj).mp (by rw [eq]; exact past),eq⟩
  intro st run exited
  exact atEnd (right.exit run exited)

/-- Check whole intervals. The rescale arm contains all sixteen
transfers. A drain has four pairs of loads and a wait immediately
after the last pair. -/
private def audit (d : KDecoded) :=
  (List.range 2).all fun g =>
    let r := scale d.body g
    let u := drain d.body g
    r.check d.body && u.check d.body &&
    (List.range' (5415+230*g) 213).all r.inside &&
    (List.range 4).all fun j => (List.range' (5877+353*g+84*j) 38).all u.inside

private theorem verified :
    (decodeKernelText text).toOption.map audit = some true := by native_decide

private theorem segments {g : Nat} (hd : decodeKernelText text = .ok d) (hg : g < 2) :
    (scale d.body g).check d.body ∧ (drain d.body g).check d.body ∧
    (∀ pc, 5415+230*g ≤ pc → pc ≤ 5627+230*g → (scale d.body g).inside pc) ∧
    ∀ j, j < 4 → ∀ pc, 5877+353*g+84*j ≤ pc → pc ≤ 5914+353*g+84*j →
      (drain d.body g).inside pc := by
  have pass := FA4.of_decode verified hd
  unfold audit at pass
  have sub := List.all_eq_true.mp pass g (List.mem_range.mpr hg)
  simp only [Bool.and_eq_true] at sub
  obtain ⟨⟨⟨r,u⟩,scale_ok⟩,drain_ok⟩ := sub
  refine ⟨r,u,?_,?_⟩
  · intro pc lo hi
    exact List.all_eq_true.mp scale_ok pc (List.mem_range'.mpr ⟨pc-(5415+230*g),by omega,by omega⟩)
  intro j hj pc lo hi
  exact List.all_eq_true.mp (List.all_eq_true.mp drain_ok j (List.mem_range.mpr hj)) pc
    (List.mem_range'.mpr ⟨pc-(5877+353*g+84*j),by omega,by omega⟩)

private theorem scale_row (b : Block w) (group : t.2.val/128 = 2) (key : b.z+1 < 1+w.extra b.tile)
    {pc : Nat} (site : pc ∈ [5403,5629,5632,5859]) :
    Paths.listed w t.2 (f.wins t) (b.afterKey pc) := by
  have low : ¬t.2.val/32 < 8 := by omega
  have high : t.2.val/32 < 12 := by omega
  have lt : b.z < w.extra b.tile := by omega
  apply Paths.listed_sync
  apply (Routing.marked_key (t := t.2) (won := f.wins t) (pc := pc) (Nat.le_of_lt_succ b.ht) lt).mpr
  simp [Routing.repeatKey,low,high] at site ⊢
  omega

private theorem drain_row (b : Block w) (group : t.2.val/128 = 2)
    {pc : Nat} (site : pc ∈ [5873,6212,6225,6566]) :
    Paths.listed w t.2 (f.wins t) (b.tail pc) := by
  have low : ¬t.2.val/32 < 8 := by omega
  have high : t.2.val/32 < 12 := by omega
  have bound := Nat.le_of_lt_succ b.ht
  have last : Paths.rowAt w b.tile (1+w.extra b.tile) =
      .tail (decide (w.extra b.tile ≤ w.masks b.tile)) := by
    simp [Paths.rowAt,bound,show 1+w.extra b.tile ≠ 0 by omega,
      show ¬1+w.extra b.tile ≤ w.extra b.tile by omega]
  refine ⟨.inl ⟨bound,by omega⟩,?_⟩
  rw [last,Paths.Row.pcs,List.mem_mergeSort,List.mem_append]
  simp [Paths.Row.sync,Paths.Row.extra,Routing.tail,low,high] at site ⊢
  omega

variable (hd : decodeKernelText text = .ok d) (H : Paths.ProfileOf tape win v f)
  (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home)) (atC : t.1 = w.home)

include hd H home atC

theorem scale_prior (b : Block w) {op : LaneOp} {j : Nat}
    (valid : Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t.2 b.z)
    (arm : op = .rescaleLd ∨ op = .rescaleSt) (used : f.reached t (b.lane op j))
    {u : Point} {m : Marker}
    (endpt : (u,m) ∈ [(b.afterRescale,.after),(b.waitRescale true,.wait true),
      (b.waitRescale false,.wait false),(b.doneRescale,.before)]) : f.Prior d t u := by
  obtain ⟨check,_,has,_⟩ := segments hd b.hg
  obtain ⟨group,limit,key⟩ : t.2.val/128 = 2 ∧ j < 8 ∧ b.z+1 < 1+w.extra b.tile := by
    rcases arm with rfl|rfl <;> exact valid.2.2
  have first := H.earlier home atC
    (scale_row (f := f) (pc := 5403+229*b.g) b group key (by rcases b.halves with h|h <;> simp [h]))
  have last := H.earlier home atC
    (scale_row (f := f) (pc := 5629+230*b.g) b group key (by rcases b.halves with h|h <;> simp [h]))
  have shape : b.lane op j = b.afterKey (b.lane op j).pc := by rcases arm with rfl|rfl <;> rfl
  have data : (scale d.body b.g).inside (b.lane op j).pc := by
    apply has <;> rcases arm with rfl|rfl <;>
      simp only [Block.lane,Block.afterKey] <;> (try split) <;> omega
  rw [shape] at used
  have visit (pc : Nat) (lo : 5415+230*b.g ≤ pc) (hi : pc ≤ 5627+230*b.g) :
      f.Prior d t (b.afterKey pc) :=
    forces H check first last (has _ lo hi) data used
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at endpt
  rcases endpt with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact visit (5415+230*b.g) le_rfl (by omega)
  · exact visit (5625+230*b.g) (by omega) (by omega)
  · exact visit (5626+230*b.g) (by omega) (by omega)
  exact visit (5627+230*b.g) (by omega) le_rfl

theorem drain_prior (b : Block w) {j : Nat}
    (valid : Lane.valid ⟨.drain,b.g,j⟩ (1+w.extra b.tile) t.2 b.z)
    (used : f.reached t (b.lane .drain j)) : f.Prior d t b.afterO ∧ f.Prior d t b.waitDrain := by
  obtain ⟨_,check,_,has⟩ := segments hd b.hg
  obtain ⟨group,limit,key⟩ : t.2.val/128 = 2 ∧ j < 8 ∧ b.z+1 = 1+w.extra b.tile := valid.2.2
  have first := H.earlier home atC
    (drain_row (f := f) (pc := 5873+352*b.g) b group (by rcases b.halves with h|h <;> simp [h]))
  have last := H.earlier home atC
    (drain_row (f := f) (pc := 6212+354*b.g) b group (by rcases b.halves with h|h <;> simp [h]))
  have shape : b.lane .drain j = b.tail (5878+353*b.g+84*(j/2)+35*(j%2)) := by
    simp [Block.lane,Block.afterKey,Block.tail,key]
  rw [shape] at used
  have data := has (j/2) (by omega) (5878+353*b.g+84*(j/2)+35*(j%2)) (by omega) (by omega)
  have after := has 0 (by decide) (5877+353*b.g) (by omega) (by omega)
  have wait := has 3 (by decide) (6166+353*b.g) (by omega) (by omega)
  exact ⟨forces H check first last after data used,forces H check first last wait data used⟩

end Optional
end Lachesis.FA4Clc.Proof.Matrix
