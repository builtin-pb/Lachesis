import Kernels.FA4Backward.Main.Workgroup
import Kernels.FA4Backward.Main.Counted
import Kernels.FA4Causal.Acts

/-! # Register transfers to and from tensor memory

The meeting offers the common address. Each lane touches a distinct row
within its warp's group of 32. Retain both the read answers and the picks
used for missing answers, so that subsequent stores can be traced back to
the actual issued reads.
-/

namespace Lachesis.Backward.Main
open Front Setup Script Warp Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {t : S.Thread} {D : Setup S} {pc m n d a k : Nat}
    {K : State → Prop} {b : Regs} {log : List Record} {f : List Act}
    {done : List Record → Prop}

namespace Reduce

def address (t : S.Thread) (a : Nat) := FA4Causal.Act.tcAdr (warp t) a

def cells (t : S.Thread) (a k : Nat) : List Place :=
  (List.range k).map fun j => (some 1,.cell (block t) (32*(warp t%4)+lane t) (a+j))

def word (u : Told) (v : Pick) (j : Nat) := (u.unit 0 j).loaded 4 (v.num j)

def tcRegs (d : Nat) (u : Told) (v : Pick) : Regs :=
  ((List.range' d 32).zip ((List.range 32).map (word u v))).reverse

def issue (t : S.Thread) (m pc a : Nat) (u : Told) (op : AsyncOp)
    (xs : List (Lachesis.Access Place Nat .unit)) : Record :=
  let x := address t a
  ⟨[.issue op] :: (sync t m pc x false u [] (ArgOk x u.ins)).own,[xs]⟩

def tcRead (t : S.Thread) (m pc a : Nat) (u : Told) :=
  issue t m pc a u .tcLd ((cells t a 32).zipIdx.map fun (l,j) =>
    ⟨[l],.read .weak (.feed .tmem) (u.unit 0 j)⟩)

def writes (t : S.Thread) (a : Nat) (ws : List Nat) : List (Lachesis.Access Place Nat .unit) :=
  ((cells t a 16).zip (ws.flatMap (tcUnpack false))).map fun (l,w) => ⟨[l],.write .weak w⟩

def tcWrite (t : S.Thread) (m pc a : Nat) (u : Told) (ws : List Nat) :=
  issue t m pc a u .tcSt (writes t a ws)

private theorem locate (h : Active D t) {r c : Nat} (hr : r < 128) (hc : c < 512) :
    (S.prog.env t).locate (.sp .tmem) 1 (r*2^16+c) = some (some 1,.cell (block t) r c) := by
  have lift (z : Nat) : (S.prog.env t).locate (.sp .tmem) 1 z =
      ((job t).ℓ.locate (job t).d (block t) (tid t) (.sp .tmem) 1 z).map
        (fun l => (some t.1.val,l)) := by
    obtain ⟨κ,o,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  rw [lift,h.launch]
  have e2 : tmemLane (r*2^16+c) = r := by unfold tmemLane; omega
  have e3 : tmemCol (r*2^16+c) = c := by unfold tmemCol; omega
  simp only [KLaunch.locate,Vars.locateIn,e2,e3]
  rw [ite_eq_left (by unfold tmemLanes tmemCols; omega)]
  rfl

theorem row (h : Active D t) (ha : a+k ≤ 512) :
    (S.prog.env t).tcCells .s32x32b false k (address t a) 0 = some (cells t a k) := by
  have ht : (S.prog.env t).tid % wgThreads / 32 = warp t%4 := by
    rw [h.wg.2.1]
    change tid t % 128 / 32 = tid t / 32 % 4
    omega
  have hl : lane t < 32 := Nat.mod_lt _ (by decide)
  unfold Env.tcCells cells
  simp only [Bool.false_eq_true,↓reduceIte,List.range_one,List.map_cons,List.map_nil,
    reduceCtorEq,false_and,Nat.one_mul,Nat.add_zero]
  rw [show ((List.range k).flatMap fun j => [tmemAt (address t a)
       (TcShape.s32x32b.off (S.prog.env t).lane j).1
       (TcShape.s32x32b.off (S.prog.env t).lane j).2]) =
      (List.range k).map fun j => (32*(warp t%4)+lane t)*2^16+(a+j) from ?_,List.mapM_map]
  · refine mapM_some fun j hj => ?_
    rw [List.mem_range] at hj
    have e : tmemLane ((32*(warp t%4)+lane t)*2^16+(a+j)) =
        32*(warp t%4)+lane t := by unfold tmemLane; omega
    simp only [Function.comp,e,ht]
    rw [ite_eq_left (by omega)]
    exact locate h (by omega) (by omega)
  have one (f g : Nat → Nat) (hfg : ∀ j < k, f j = g j) :
      (List.range k).flatMap (fun j => [f j]) = (List.range k).map g := by
    rw [show (fun j => [f j]) = pure ∘ f from rfl,List.flatMap_pure_eq_map]
    exact List.map_congr_left fun j hj => hfg j (List.mem_range.1 hj)
  refine one _ _ fun j hj => ?_
  change tmemAt (address t a) (S.prog.env t).lane.val j = _
  rw [lane_val]
  unfold tmemAt address FA4Causal.Act.tcAdr
  omega

private theorem sets {s : State} (xs : Regs) (hs : At K s pc m b) :
    At K (xs.foldl (fun t x => t.set x.1 x.2) s) pc m (xs.reverse ++ b) := by
  induction xs generalizing s b with
  | nil => exact hs
  | cons x xs ih =>
    simpa only [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      using ih (hs.set x.1 x.2)

private theorem issued (op : AsyncOp) (xs : List (Lachesis.Access Place Nat .unit))
    (u : Told) : Checks t m pc (address t a) (issue t m pc a u op xs) := by
  let x := address t a
  let r := sync t m pc x false u [] (ArgOk x u.ins)
  have ok : Checks t m pc x r := by
    refine checks simple_empty ?_
    intro agree
    simp only [ArgOk,Offers.all,List.all_eq_true]
    intro j _
    cases eq : u.ins j with
    | none => rfl
    | some v => simp [agree j v eq]
  have tail : ∀ {l o ins}, MeetR (issue t m pc a u op xs) l o ins → MeetR r l o ins := by
    rintro l o ins ⟨_|i,j,h⟩
    · cases j <;> simp [issue] at h
    exact ⟨i,j,h⟩
  refine ⟨?_,fun _ _ _ q => ok.offer (tail q),fun _ q eq => ok.pass (tail q) eq⟩
  obtain ⟨ins,i,j,hi⟩ := ok.head
  exact ⟨ins,i+1,j,hi⟩

private theorem tc (h : Active D t) {i : Instr Reg} (op : AsyncOp)
    (xs : Told → List (Lachesis.Access Place Nat .unit)) (regs : Told → Pick → Regs)
    (shape : Nat → Record → Prop)
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,i))
    (mask : i.mask = some (.imm full))
    (body : ∀ s, At K s pc m b → ∀ u v, ∃ z, At K z pc m (regs u v) ∧
      Instr.step (S.prog.env t) s u v i = tcIssue (S.prog.env t) s i (address t a)
        u v op (xs u) z)
    (action : ∀ u, shape m (issue t m pc a u op (xs u)))
    (cont : ∀ u v, (script t done).Walk t (fun s => K {s with meets := m}) n (pc+1) (m+1)
      (regs u v) f (issue t m pc a u op (xs u)::log)) :
    (script t done).Walk t K (n+1) pc m b (.check pc (address t a) shape :: f) log := by
  let e := S.prog.env t
  let x := address t a
  refine Script.record h.text hp hc ?_ ?_
  · intro s hs
    obtain ⟨z,_,step⟩ := body s hs .all .all
    refine ⟨.all,.all,?_⟩
    rw [step]
    have named : (full % 2^32).testBit (S.prog.env t).lane = true := full_names _
    simp only [tcIssue,meetStep,mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,named,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,v,did⟩
  obtain ⟨y,hy,step⟩ := body s hs u v
  rw [step] at did
  obtain ⟨⟨r',z'⟩,hit,did⟩ := Option.bind_eq_some_iff.mp did
  cases did
  obtain ⟨_,hr,hz⟩ := meetStep_read hit
  have eq : r' = sync t m pc x false u [] (ArgOk x u.ins) := by
    rw [← hr]
    change _ = sync t m pc (address t a) false u [] (ArgOk (address t a) u.ins)
    cases ArgOk (address t a) u.ins with
    | false =>
      simp only [maskAt_full mask,sync,meetEv,hs.pc,hs.mt,Bool.and_false]; rfl
    | true =>
      simp only [maskAt_full mask,MeetOk,sync,syncEvs,meetEv,hs.pc,hs.mt,Bool.and_true]
      split <;> rfl
  rw [eq]
  refine ⟨⟨action u,issued op (xs u) u⟩,?_⟩
  intro yes
  have pass := Act.pass yes
  have accepted := (sync_pass (t:=t) (m:=m) (pc:=pc) (x:=x) (ord:=false)
    (u:=u) (test:=ArgOk x u.ins) simple_empty).mp pass
  refine ⟨pass,_,_,?_,cont u v⟩
  have good : (MeetOk s u.ins && ArgOk (address t a) u.ins) = true := by
    simpa only [MeetOk,hs.pc] using accepted
  rw [← hz]
  simp only [good,↓reduceIte]
  refine ⟨hy.next.pc,congrArg (·+1) hs.mt,hy.kn,?_⟩
  change K {y with pc:=0,regs:=fun _ => none,meets:=m}
  rw [← hy.mt]
  exact hy.rest

end Reduce

open Reduce

def Act.tcLoad (t : S.Thread) (pc a : Nat) : Act :=
  .check pc (address t a) fun m r => ∃ u, r = tcRead t m pc a u

def Act.tcStore (t : S.Thread) (pc a : Nat) : Act :=
  .check pc (address t a) fun m r => ∃ u ws, r = tcWrite t m pc a u ws

variable {src : Src Reg} {xs : List (Src Reg)} {ws : List Nat}

theorem Active.tcLoad (h : Active D t)
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.tcLd .s32x32b false (List.range' d 32) src 0 0))
    (ha : opd (block t%2*PTX.ctaSharedWindow) b src = some (address t a))
    (bound : a+32 ≤ 512)
    (cont : ∀ u v, (script t done).Walk t (fun s => K {s with meets := m}) n (pc+1) (m+1)
      (tcRegs d u v ++ b) f (tcRead t m pc a u::log)) :
    (script t done).Walk t K (n+1) pc m b (.tcLoad t pc a::f) log := by
  refine Reduce.tc (a:=a) h .tcLd (fun u => (cells t a 32).zipIdx.map
    fun (l,j) => ⟨[l],.read .weak (.feed .tmem) (u.unit 0 j)⟩)
    (fun u v => tcRegs d u v ++ b) (fun m r => ∃ u, r = tcRead t m pc a u)
    hp hc rfl ?_ (fun u => ⟨u,rfl⟩) cont
  intro s hs u v
  refine ⟨_,Reduce.sets ((List.range' d 32).zip ((List.range 32).map (word u v))) hs,?_⟩
  have addr : tmemAt (address t a) 0 0 = address t a := by
    unfold tmemAt address FA4Causal.Act.tcAdr; omega
  have len : (cells t a 32).length = 32 := by simp [cells]
  simp only [Instr.step,hs.kn.opd h.text ha,Option.bind_eq_bind,Option.bind_some,
    List.length_range',addr,Reduce.row h bound,len]
  rfl

theorem Active.tcStore (h : Active D t)
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.tcSt .s32x32b false src 0 0 xs))
    (ha : opd (block t%2*PTX.ctaSharedWindow) b src = some (address t a))
    (hx : vals (block t%2*PTX.ctaSharedWindow) b xs = some ws)
    (len : xs.length = 16) (bound : a+16 ≤ 512)
    (cont : ∀ u, (script t done).Walk t (fun s => K {s with meets := m}) n (pc+1) (m+1)
      b f (tcWrite t m pc a u ws::log)) :
    (script t done).Walk t K (n+1) pc m b (.tcStore t pc a::f) log := by
  refine Reduce.tc (a:=a) h .tcSt (fun _ => writes t a ws)
    (fun _ _ => b) (fun m r => ∃ u ws, r = tcWrite t m pc a u ws)
    hp hc rfl ?_ (fun u => ⟨u,ws,rfl⟩) (fun u _ => cont u)
  intro s hs u v
  refine ⟨s,hs,?_⟩
  have addr : tmemAt (address t a) 0 0 = address t a := by
    unfold tmemAt address FA4Causal.Act.tcAdr; omega
  simp only [Instr.step,hs.kn.opd h.text ha,hs.kn.opds h.text hx,Option.bind_eq_bind,
    Option.bind_some,len,addr,Reduce.row h bound,writes]

def Act.tcWait (t : S.Thread) (pc : Nat) (w : Bool) :=
  together t pc false (fun _ => [[.asyncWait (.tc w)]])

def Act.warpBarrier (t : S.Thread) (pc : Nat) := together t pc true (fun _ => [])

theorem Active.tcWait (h : Active D t) {w : Bool} (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.tcWait w))
    (cont : ∀ u, (script t done).Walk t (fun s => K {s with meets := m}) n (pc+1) (m+1)
      b f (sync t m pc 0 false u [[.asyncWait (.tc w)]] :: log)) :
    (script t done).Walk t K (n+1) pc m b (.tcWait t pc w::f) log :=
  collective (K':=K) h hp hc rfl false _ (fun _ => by simp [Simple])
    (fun s hs => ⟨s,hs.next,fun _ _ => rfl⟩) cont

theorem Active.warpBarrier (h : Active D t) (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.barWarp (.imm full)))
    (cont : ∀ u, (script t done).Walk t (fun s => K {s with meets := m}) n (pc+1) (m+1)
      b f (sync t m pc 0 true u [] :: log)) :
    (script t done).Walk t K (n+1) pc m b (.warpBarrier t pc::f) log :=
  collective (K':=K) h hp hc rfl true _ (fun _ => simple_empty)
    (fun s hs => ⟨s,hs.next,fun _ _ => rfl⟩) cont

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Active.tcLoad
