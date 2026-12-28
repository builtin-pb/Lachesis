import Kernels.FA4SplitContext.TileLoads

/-! # Exactly one candidate per visit

Lane zero issues F642. The expected answer j appears only in the plan's
reply, never the shape of the request. The other lanes offer zero to
the same broadcast. Given j below the number of active CTAs the plan
contains no further candidate.
-/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

def increment {L} (bytes : List L) (j : Nat) : Entry L where
  pc := 547
  shape _ r := ∃ v, r = ⟨[[.acc ⟨bytes,.rmw (.strong (.relaxed,.relaxed) .gpu)
    (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩]],[]⟩
  reply r := r = ⟨[[.acc ⟨bytes,.rmw (.strong (.relaxed,.relaxed) .gpu)
    (.atom (.alu (.add 32)) [1] 4) (some .ret) (.num j)⟩]],[]⟩

variable {L : Type} {e : Env Nat L} {n m : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched} {b j : Nat}
  (text : OfText e forward.line 5309 0) (H : Host c p f a)
  (G : Layout e c M A)

include text G in
theorem atomic {r : Regs} (addr : r.lookup 35 = some (c.base .counter)) (hj : j < 2^32)
    (next : Walk e n 548 m ((472,j)::r) tail) :
    Walk e (n+1) 547 m r (increment (M .counter 0) j :: tail) := by
  let i : Instr Reg := .atom (.strong (.relaxed,.relaxed) .gpu) (.sp .global) 4
    (.alu (.add 32)) 472 (.disp 35 64 0) [.imm 1]
  have loc := G.data .counter (by simp) 0 le_rfl
  have step (s : State) (hs : At (fun _ => True) s 547 m r) (u : Told) (d : Pick) :
      Instr.step e s u d i = some (⟨[[.acc ⟨M .counter 0,.rmw (.strong (.relaxed,.relaxed) .gpu)
        (.atom (.alu (.add 32)) [1] 4) (some .ret) (u.own 0)⟩]],[]⟩,
        (s.set 472 ((u.own 0).loaded 4 (d.num 0))).adv) := by
    have mem : e.bytes (.sp .global) 4 4 (c.base .counter) = _ := loc.1
    simp only [i,Instr.step,hs.kn.opd text (disp addr loc.2),mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine act text rfl (i:=i) rfl (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s out z hs ⟨u,d,h⟩
  rw [step _ hs] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  refine ⟨⟨_,rfl⟩,fun reply => ?_⟩
  have ok : u.own 0 = .num j := by simpa [increment] using reply
  rw [ok,Val.loaded,Nat.mod_eq_of_lt hj]
  exact ⟨_,_,(hs.set _ _).next,next⟩

def asked (c : FA4SplitContext.Call) (l b : Nat) : Regs :=
  [(369,b),(424,c.tickets b),(338,16),(466,1),(469,0),(468,c.grid)] ++ common c l

def offered (c : FA4SplitContext.Call) (j l : Nat) := if l = 0 then j+c.grid else 0

def finishScan (e : Env Reg L) (c : FA4SplitContext.Call) (M : Buffer → Nat → List L)
    (A : Nat → List L) (b j : Nat) :=
  exchange e 550 (offered c j) :: (loads e M .suffix c b ++
    (rounds e 586 3 (c.contribution b) ++ [read 607 (A 17) c.batch]))

def responses (e : Env Reg L) (c : FA4SplitContext.Call) (M : Buffer → Nat → List L)
    (A : Nat → List L) (b j : Nat) :=
  (if e.lane.val = 0 then [increment (M .counter 0) j] else []) ++ finishScan e c M A b j

include text H G
variable (hb : b < c.batch) (hj : j < c.tickets c.batch)
include hb hj

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1900000 in
private theorem broadcast
    (next : Walk e n 727 (m+8) (message c) tail) :
    Walk e (n+76) 549 m ((471,offered c j e.lane)::asked c e.lane b)
      (finishScan e c M A b j ++ tail) := by
  obtain ⟨last,size,_⟩ := H.no_next_ticket hj
  have lane := e.lane.isLt
  have le := H.batch_le
  have fit : offered c j e.lane < 2^32 := by unfold offered; split <;> omega
  have live : (e.lane.val ≠ 31 ∧ b + e.lane.val < c.batch) ↔ b + e.lane.val < c.batch := by omega
  simp only [finishScan,List.cons_append,List.append_assoc,List.singleton_append]
  refine Go.alu (pc:=549) (ns:=[e.lane,31]) (w:=ind (e.lane.val ≠ 31)) text rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show e.lane.val < 2^32 by omega)]; rfl) ?_
  refine gather (pc:=550) (j:=0) text (offered c j) rfl rfl rfl rfl fit (by decide) ?_
  refine Go.alu (pc:=551) (ns:=[b,e.lane]) (w:=b+e.lane.val) text rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc:=552) (w:=ind (b+e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by omega)]; simp only [Int.ofNat_lt]) ?_
  refine Go.alu (pc:=553) (w:=ind (b+e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [ind_and]; simp only [live]) ?_
  refine Go.sel (b':=(478,ind (b+e.lane.val < c.batch))::(476,b+e.lane.val)::
    suffix c e.lane b (j+c.grid)) ?_ ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine inputs (x:=j+c.grid) text H G hb.le .suffix (fun h => (h rfl).elim) ?_
  exact second_scan text H G hb last size next

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem ask
    (next : Walk e n 727 (m+8) (message c) tail) :
    Walk e (n+81) 544 m (asked c e.lane b) (responses e c M A b j ++ tail) := by
  have end' := broadcast text H G hb hj next
  have lane := e.lane.isLt
  have small := H.tickets_le le_rfl
  have size := (H.no_next_ticket hj).2.1
  refine Go.alu (pc:=544) (ns:=[e.lane,0]) (w:=ind (e.lane.val ≠ 0)) text rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show e.lane.val < 2^32 by omega)]; rfl) ?_
  refine Go.alu (pc:=545) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  unfold responses
  by_cases lead : e.lane.val = 0
  · rw [ite_eq_left lead,List.singleton_append,List.cons_append]
    refine Go.past (pc:=546) (w:=ind (e.lane.val ≠ 0)) text rfl rfl rfl
      (ind_zero (by omega)) ?_
    refine atomic (j:=j) text G rfl (by omega) ?_
    refine Go.alu (pc:=548) (w:=j+c.grid) text rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
    rw [show offered c j e.lane = j+c.grid from ite_eq_left lead] at end'
    refine Go.sel ?_ end'
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [ite_eq_right lead,List.nil_append]
    refine Go.taken (pc:=546) (w:=ind (e.lane.val ≠ 0)) text rfl rfl rfl (ind_ne.mpr lead) ?_
    rw [show offered c j e.lane = 0 from ite_eq_right lead] at end'
    refine Go.sel ?_ (Go.mono end' (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.ask
