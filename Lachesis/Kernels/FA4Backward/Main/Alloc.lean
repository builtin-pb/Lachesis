import Kernels.FA4Backward.Main.AllocSpan
import Kernels.FA4Backward.Main.Rounds

/-! # The allocator warp in both CTAs

PC 761 meets with a destination in the issuer's window. Lane zero
grants both rectangles or receives the base through the pair's byte.
All lanes wait for arrival 33. PCs 1595 and 1609 perform the local
update in lane zero and allow each lane to wait for the peer.

Keep the arbitrary choices. A successful span constrains the bits
of the grant address, while an allocator with room also constrains
the grant number itself. The value read back into r742 is a separate
obligation of the intervening barrier and load.
-/

namespace Lachesis.Backward.Main
open Front Setup Script Warp Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t : S.Thread} {n pc x m k : Nat}
    {s : State} {b : Regs} {f : List Act} {done : List Record → Prop} {log : List Record}

namespace Alloc

/-- The allocator's aligned meeting compares the operands too. An
illegal choice has no step. A disagreement has a failure record. -/
def request (t : S.Thread) (pc x : Nat)
    (after : Nat → Told → Pick → List (List (Ev Place)))
    (valid : Told → Pick → Bool := fun _ _ => true) : Act :=
  .check pc x fun m r => ∃ u v, valid u v ∧
    r = sync t m pc x false u (after m u v) (ArgOk x u.ins)

theorem passed {after : Nat → Told → Pick → List (List (Ev Place))}
    {valid : Told → Pick → Bool} {r : Record}
    (clean : ∀ u v, Simple (after m u v))
    (hr : shape t (request t pc x after valid) m r) (ok : r.fails = false) :
    ∃ u v, valid u v ∧ r =
      ⟨syncEvs (S.prog.env t) {pc := pc,meets := m} full x false u ++ after m u v,[]⟩ := by
  obtain ⟨⟨u,v,legal,rfl⟩,_⟩ := hr
  have good := (sync_pass (clean u v)).mp ok
  exact ⟨u,v,legal,by simp only [sync,good,↓reduceIte]⟩

private theorem walk (h : Active D t) {i : Instr Reg}
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,i))
    (mask : i.mask = some (.imm full))
    (after : Nat → Told → Pick → List (List (Ev Place)))
    (valid : Told → Pick → Bool) (defaultOk : valid .all .all)
    (clean : ∀ u v, Simple (after m u v))
    (step : ∀ s, At (round k) s pc m b → ∀ u v, Instr.step (S.prog.env t) s u v i =
      if valid u v then meetStep (S.prog.env t) s i x false u v (after m u v)
        (some s) (ArgOk x u.ins) else none)
    (cont : ∀ u v, valid u v → (script t done).Walk t (round k) n (pc+1) (m+1) b f
      (sync t m pc x false u (after m u v) (ArgOk x u.ins) :: log)) :
    (script t done).Walk t (round k) (n+1) pc m b (request t pc x after valid :: f) log := by
  refine Script.record h.text hp hc ?_ ?_
  · intro s hs
    refine ⟨.all,.all,?_⟩
    rw [step s hs,ite_eq_left defaultOk]
    have named : (full % 2^32).testBit (S.prog.env t).lane = true := full_names _
    simp only [meetStep,mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,named,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,v,did⟩
  rw [step s hs] at did
  split at did
  swap
  · cases did
  rename_i ok
  obtain ⟨_,hr,hz⟩ := meetStep_read did
  have eq : r = sync t m pc x false u (after m u v) (ArgOk x u.ins) := by
    rw [← hr]
    cases ArgOk x u.ins with
    | false =>
      simp only [maskAt_full mask,sync,meetEv,hs.pc,hs.mt,Bool.and_false] <;> rfl
    | true =>
      simp only [maskAt_full mask,MeetOk,sync,syncEvs,meetEv,hs.pc,hs.mt,Bool.and_true]
      split <;> rfl
  rw [eq]
  refine ⟨⟨⟨u,v,ok,rfl⟩,checks (clean u v) ?_⟩,?_⟩
  · intro agree
    simp only [ArgOk,Offers.all,List.all_eq_true]
    intro j _
    cases e : u.ins j with
    | none => rfl
    | some o => rw [agree j o e]; simp
  intro yes
  have pass := Act.pass yes
  have accept : (MeetOk s u.ins && ArgOk x u.ins) = true := by
    simpa only [MeetOk,hs.pc] using (sync_pass (clean u v)).mp pass
  refine ⟨pass,_,_,?_,cont u v ok⟩
  simp only [accept,↓reduceIte] at hz
  rw [← hz]
  exact ⟨hs.next.pc,congrArg (·+1) hs.mt,hs.kn,hs.rest⟩

def permit (t : S.Thread) (u : Told) (v : Pick) : Bool :=
  if lane t = 0 ∧ block t%2 = 0 then
    decide (((Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits (v.num 0) 16 = true) ∧
      32 * v.num 0 % 2^32 = 0)
  else true

/-- The four stored bytes and the one hand-over byte are already
determined by the successful span, before resolving the allocator
read. This also applies to a grant in a partial execution. -/
theorem permit_bytes {u : Told} {v : Pick} (ok : permit t u v)
    (lead : lane t = 0) (even : block t%2 = 0) :
    32 * v.num 0 % 2^32 = 0 ∧ (v.num 0 + 1) % 2^8 = 1 := by
  rw [permit,ite_eq_left ⟨lead,even⟩,decide_eq_true_eq] at ok
  exact ⟨ok.2,by omega⟩

theorem permit_zero {u : Told} {v : Pick} (ok : permit t u v)
    (lead : lane t = 0) (even : block t%2 = 0) {a : TmemState} {as : List TmemState}
    (states : u.own 2 = .tmem (a::as)) (room : (Cond.room 16).eval (u.own 2) = some true) :
    v.num 0 = 0 := by
  rw [permit,ite_eq_left ⟨lead,even⟩,decide_eq_true_eq] at ok
  have fit := ok.1 room
  rw [states,Val.fits,List.all_cons,Bool.and_eq_true] at fit
  have bound := fit.1
  simp only [TmemState.fits,Bool.and_eq_true,decide_eq_true_eq] at bound
  have lim : allocUnits = 16 := rfl
  omega

def grant (t : S.Thread) (m : Nat) (u : Told) (v : Pick) : List (List (Ev Place)) :=
  let c := block t
  let slot := (S.prog.env t).meet full m
  let get (cmp : Cmp) (j : Nat) : List (Ev Place) :=
    [.acc ⟨[hand c],.read (.strong .relaxed .cluster) (.wait (.cmp cmp 8 false 0 false)) (u.own j)⟩]
  let put (n : Nat) : List (Ev Place) := [.acc ⟨[hand c],.write (.strong .relaxed .cluster) n⟩]
  let store (b : Nat) : List (Ev Place) := [.acc ⟨sharedBytes c 288 4,.write .weak (32*b)⟩]
  let sent : List (Ev Place) := [.acc ⟨[slot],.rmw .weak .rendezvousArrive none (u.own 5)⟩]
  let b := v.num 0
  (if lane t = 0 then
     (if c%2 = 1 then [get .ne 7,store ((u.own 7).loaded 1 0 - 1),put 0]
      else [[.acc ⟨[word c],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) (u.own 2)⟩],
            [.acc ⟨cells c ++ cells (c+1),.rmw .weak (.alloc b 16) none (u.own 4)⟩],
            get .eq 7,put (b+1),store b] ++ (if v.num 1 = 0 then [] else [get .eq 8])) ++ [sent]
   else []) ++ [[.acc ⟨[slot],.read .weak (.wait (.reached 33)) (u.own 6)⟩]]

def giveUp (t : S.Thread) (_ : Nat) (u : Told) (v : Pick) : List (List (Ev Place)) :=
  let l := word (block t)
  let q := block t%2
  (if lane t = 0 then [[.acc ⟨[l],.rmw .weak (.relinquish q) none (u.own 2)⟩]] else []) ++
    (if v.num 0 != 0 then [[.acc ⟨[l],.read .weak (.wait (.relinquished (1-q))) (u.own 3)⟩]] else [])

def free (t : S.Thread) (_ : Nat) (u : Told) (v : Pick) : List (List (Ev Place)) :=
  let l := word (block t)
  let q := block t%2
  (if lane t = 0 then
     [[.acc ⟨[l],.rmw .weak (.dealloc q 0 16) none (u.own 2)⟩,
       .acc ⟨cells (block t),.rmw .weak (.dealloc q 0 16) none (u.own 3)⟩]]
   else []) ++
    (if v.num 0 != 0 then [[.acc ⟨[l],.read .weak (.wait (.freed (1-q) 0 16)) (u.own 4)⟩]] else [])

theorem grant_clean (t : S.Thread) (m : Nat) (u : Told) (v : Pick) :
    Simple (grant t m u v) := by
  unfold grant
  dsimp only
  split_ifs <;> simp [Simple]

theorem giveUp_clean (t : S.Thread) (m : Nat) (u : Told) (v : Pick) :
    Simple (giveUp t m u v) := by
  unfold giveUp
  dsimp only
  split_ifs <;> simp [Simple]

theorem free_clean (t : S.Thread) (m : Nat) (u : Told) (v : Pick) :
    Simple (free t m u v) := by
  unfold free
  dsimp only
  split_ifs <;> simp [Simple]

theorem giveUp_step (h : Active D t) (s : State) (m : Nat) (u : Told) (v : Pick) :
    Instr.step (S.prog.env t) s u v .relinquish =
      meetStep (S.prog.env t) s .relinquish 0 false u v (giveUp t m u v) (some s) (ArgOk 0 u.ins) := by
  obtain ⟨p,hp,_⟩ := h.alloc_pair
  by_cases lead : lane t = 0 <;>
    simp only [Instr.step,h.allocator,h.alloc_side,tcStep,h.leads,Env.peerWait,hp,
      Option.isSome_some,Bool.and_true,Option.bind_eq_bind,Option.bind_some,lead,decide_true,
      decide_false,Bool.false_eq_true,↓reduceIte,giveUp]

theorem free_step (h : Active D t) (ha : s.regs 654 = some 0) (hb : s.regs 1193 = some 512)
    (m : Nat) (u : Told) (v : Pick) :
    let i : Instr Reg := .dealloc (.reg 654) (.reg 1193)
    Instr.step (S.prog.env t) s u v i =
      meetStep (S.prog.env t) s i (Nat.pair 512 0) false u v (free t m u v) (some s)
        (ArgOk (Nat.pair 512 0) u.ins) := by
  intro i
  obtain ⟨p,hp,_⟩ := h.alloc_pair
  have span : (S.prog.env t).span 0 128 512 = some (cells (block t)) :=
    (h.alloc_span 0).trans (ite_eq_left rfl)
  by_cases lead : lane t = 0 <;>
    simp only [i,Instr.step,TState.val,ha,hb,show nUnits 512 = some 16 from rfl,
      show unitCols * 16 = 512 from rfl,show tmemLanes = 128 from rfl,span,h.allocator,
      h.alloc_side,tcStep,h.leads,Env.peerWait,hp,Option.isSome_some,Bool.and_true,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,lead,decide_true,decide_false,
      Bool.false_eq_true,↓reduceIte,free]

theorem grant_step (h : Active D t) (ha : s.regs 32 = some (base t)) (hb : s.regs 653 = some 512)
    (hm : s.meets = m) (u : Told) (v : Pick) :
    let i : Instr Reg := .alloc (.disp 32 32 288) (.reg 653)
    let x := Nat.pair 512 (base t + 288)
    Instr.step (S.prog.env t) s u v i = if permit t u v then
      meetStep (S.prog.env t) s i x false u v (grant t m u v) (some s) (ArgOk x u.ins)
      else none := by
  intro i x
  have dst : s.val (S.prog.env t) (.disp 32 32 288) = some (base t + 288) :=
    h.shared_disp (p:=0) ha (by decide) (by decide)
  have len : s.val (S.prog.env t) (.reg 653) = some 512 := hb
  have bytes := h.shared_bytes (p:=288) (n:=4) (al:=4) (by decide) (by decide) rfl rfl
  have count := History.full_peers (t:=t) (by rw [h.threads])
  obtain ⟨p,hp,handEq,_⟩ := h.alloc_pair
  obtain ⟨ss,hs,span⟩ := h.alloc_sides
  simp only [i,x,Instr.step,dst,len,show nUnits 512 = some 16 from rfl,h.allocator,bytes,hs,
    h.alloc_side,hp,Option.toList_some,List.map_cons,List.map_nil,handEq,hm,tcStep,h.leads,
    count,show unitCols = 32 from rfl,show 32 * 16 = 512 from rfl,show tmemLanes = 128 from rfl,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  by_cases lead : lane t = 0
  swap
  · simp only [lead,decide_false,Bool.false_eq_true,↓reduceIte,grant,permit,false_and]
  rcases (show block t%2 = 0 ∨ block t%2 = 1 by omega) with even|odd
  · simp only [lead,even,decide_true,show ((0 : Nat) == 1) = false from rfl,
      Bool.false_eq_true,↓reduceIte,span _ even,grant,permit,true_and,
      decide_eq_true_eq,show ¬(0 : Nat) = 1 by decide]
    by_cases room : (Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits (v.num 0) 16 = true
    swap
    · simp only [guard,Option.failure_eq_none,Option.bind_none,room,false_and,↓reduceIte]
    simp only [guard,ite_eq_left room,Option.pure_def,Option.bind_some]
    split
    · next aligned =>
        rw [ite_eq_left (And.intro room aligned)]
        simp only [Option.bind_some,List.flatten_cons,List.flatten_nil,
          List.append_nil,List.cons_append,List.nil_append]
    next bad =>
      simp only [Option.bind_none]
      symm
      apply ite_eq_right
      exact fun both => bad both.2
  simp only [lead,odd,decide_true,beq_self_eq_true,↓reduceIte,Option.bind_some,
    permit,grant,show ¬(1 : Nat) = 0 by decide,and_false,List.cons_append,List.nil_append]

end Alloc

def Act.alloc (t : S.Thread) :=
  Alloc.request t 761 (Nat.pair 512 (base t + 288)) (Alloc.grant t) (Alloc.permit t)

def Act.relinquish (t : S.Thread) := Alloc.request t 1595 0 (Alloc.giveUp t)

def Act.dealloc (t : S.Thread) := Alloc.request t 1609 (Nat.pair 512 0) (Alloc.free t)

namespace Alloc

/-- The optional second wait in rank zero occurs after its local
store and changes neither of these stage numbers. -/
theorem even_stores {r : Record} (lead : lane t = 0) (even : block t%2 = 0)
    (hr : shape t (.alloc t) m r) (ok : r.fails = false) :
    ∃ b, 32*b % 2^32 = 0 ∧ (b+1) % 2^8 = 1 ∧
      r.own[5]? = some [.acc ⟨[hand (block t)],.write (.strong .relaxed .cluster) (b+1)⟩] ∧
      r.own[6]? = some [.acc ⟨sharedBytes (block t) 288 4,.write .weak (32*b)⟩] := by
  obtain ⟨u,v,legal,rr⟩ := passed (grant_clean t m) hr ok
  have bits := permit_bytes legal lead even
  refine ⟨v.num 0,bits.1,bits.2,?_⟩
  simp only [rr,grant,lead,even,show ¬(0 : Nat) = 1 by decide,↓reduceIte]
  exact ⟨rfl,rfl⟩

theorem odd_stores {r : Record} (lead : lane t = 0) (odd : block t%2 = 1)
    (hr : shape t (.alloc t) m r) (ok : r.fails = false) :
    ∃ w, r.own[2]? = some [.acc ⟨[hand (block t)],.read (.strong .relaxed .cluster)
          (.wait (.cmp .ne 8 false 0 false)) w⟩] ∧
      r.own[3]? = some [.acc ⟨sharedBytes (block t) 288 4,.write .weak (32*(w.loaded 1 0-1))⟩] ∧
      r.own[4]? = some [.acc ⟨[hand (block t)],.write (.strong .relaxed .cluster) 0⟩] := by
  obtain ⟨u,v,_,rr⟩ := passed (grant_clean t m) hr ok
  refine ⟨u.own 7,?_⟩
  simp only [rr,grant,lead,odd,↓reduceIte]
  exact ⟨rfl,rfl,rfl⟩

end Alloc

theorem alloc (h : Active D t) (ha : b.lookup 32 = some (base t)) (hb : b.lookup 653 = some 512)
    (cont : ∀ u v, Alloc.permit t u v → (script t done).Walk t (round k) n 762 (m+1) b f
      (sync t m 761 (Nat.pair 512 (base t + 288)) false u (Alloc.grant t m u v)
        (ArgOk (Nat.pair 512 (base t + 288)) u.ins) :: log)) :
    (script t done).Walk t (round k) (n+1) 761 m b (.alloc t :: f) log := by
  refine Alloc.walk h rfl (i:=.alloc (.disp 32 32 288) (.reg 653)) rfl rfl
    (Alloc.grant t) (Alloc.permit t) ?_ (Alloc.grant_clean t m) ?_ cont
  · unfold Alloc.permit
    split <;> decide
  intro s hs
  exact Alloc.grant_step h (hs.kn ha) (hs.kn hb) hs.mt

theorem relinquish (h : Active D t)
    (cont : ∀ u v, (script t done).Walk t (round k) n 1596 (m+1) b f
      (sync t m 1595 0 false u (Alloc.giveUp t m u v) (ArgOk 0 u.ins) :: log)) :
    (script t done).Walk t (round k) (n+1) 1595 m b (.relinquish t :: f) log :=
  Alloc.walk h rfl (i:=.relinquish) rfl rfl (Alloc.giveUp t) (fun _ _ => true) rfl
    (Alloc.giveUp_clean t m) (fun s _ => Alloc.giveUp_step h s m) (fun u v _ => cont u v)

theorem dealloc (h : Active D t) (ha : b.lookup 654 = some 0) (hb : b.lookup 1193 = some 512)
    (cont : ∀ u v, (script t done).Walk t (round k) n 1610 (m+1) b f
      (sync t m 1609 (Nat.pair 512 0) false u (Alloc.free t m u v)
        (ArgOk (Nat.pair 512 0) u.ins) :: log)) :
    (script t done).Walk t (round k) (n+1) 1609 m b (.dealloc t :: f) log :=
  Alloc.walk h rfl (i:=.dealloc (.reg 654) (.reg 1193)) rfl rfl (Alloc.free t)
    (fun _ _ => true) rfl (Alloc.free_clean t m)
    (fun _ hs => Alloc.free_step h (hs.kn ha) (hs.kn hb) m) (fun u v _ => cont u v)

end Lachesis.Backward.Main

#print axioms Lachesis.Backward.Main.alloc
#print axioms Lachesis.Backward.Main.relinquish
#print axioms Lachesis.Backward.Main.dealloc
