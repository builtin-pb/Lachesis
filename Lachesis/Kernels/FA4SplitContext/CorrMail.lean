import Kernels.FA4SplitContext.CorrGuard
import Kernels.FA4SplitContext.TileWait

/-! # A subsequent job can be entered only after a visible wait and vector read

We keep the four words and both observations together. A read retaining
the batch sentinel exits, regardless of its other three words. -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {s z : State} {i n m par : Nat} {r : Record} (ht : t.1.val = 1)

def mailbox (c : FA4SplitContext.Call) (tid par : Nat) : Regs :=
  (3152,par)::fixed c tid

def opening (c : FA4SplitContext.Call) (tid par : Nat) : Regs :=
  (5361,3392)::mailbox c tid par

include ht

private theorem wait_shape
    (pc : s.pc = 5299) (kn : Knows s (opening c t.2.2.val par))
    (step : Next (S.prog.env t) s r z) (vis : H.Visible t i r) :
    z.pc = 5300 ∧ Knows z (mailbox c t.2.2.val par) ∧
    ∃ (e : H.E), ∃ w, H.X.ev e = .own t (t,i) 1 (.acc ⟨Tile.shared t.2.1.val 2368 8,
      .read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity par))) w⟩) := by
  let a : Src Reg := .disp 5361 32 0
  let q : Src Reg := .reg 3152
  let op : Instr Reg := .waitLoop .acquire .cta 5362 a .parity q [] 5362 false (some (.imm 10000000))
  let e := S.prog.env t
  let ls := Tile.shared t.2.1.val 2368 8
  let odd := Phase.odd .parity par
  have line : e.code[s.pc]? = some (none,op) := by rw [pc]; exact (Tile.text H ht).code rfl
  have mem : e.mbar (.sp .shared) 3392 = some ls := (Tile.mail H ht).full
  have addr : s.val e a = some 3392 := kn.opd (Tile.text H ht) rfl
  have arg : s.val e q = some par := kn rfl
  have action (u : Told) (d : Pick) :
      Instr.step e s u d op =
        some (⟨[[.acc ⟨ls, .read (.strong .relaxed .cta) (.test (.parity odd)) (u.own 0)⟩],
                [.acc ⟨ls, .read (.strong .acquire .cta) (.wait (.parity odd)) (u.own 1)⟩]],[]⟩,
          (s.set 5362 1).adv) := by
    have done : (Exits e 5362 false (s.set 5362 1) &&
        (some (s.set 5362 0)).any (!Exits e 5362 false ·)) = true := by
      simp [Exits,Guard.eval,TState.val,TState.set]
    change ((s.val e a).bind fun A => (e.mbar (.sp .shared) A).bind fun bytes =>
      (guard ((Exits e 5362 false (s.set 5362 1) &&
        (some (s.set 5362 0)).any (!Exits e 5362 false ·)) = true) :
        Option Unit).bind fun _ => (s.val e q).bind fun B =>
        some ((⟨[[.acc ⟨bytes,.read (.strong .relaxed .cta) (.test (.parity (Phase.odd .parity B))) (u.own 0)⟩],
          [.acc ⟨bytes,.read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity B))) (u.own 1)⟩]],[]⟩ :
            StepOut Location), (s.set 5362 1).adv)) = _
    rw [addr,Option.bind_some,mem,Option.bind_some,done,arg]
    rfl
  have can : Can e s op := ⟨.all,.all,_,_,action .all .all⟩
  obtain ⟨u,d,did⟩ := took line rfl (Combine.Control.real step (can.valid line rfl))
  rw [action] at did
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj did)
  obtain ⟨w,ew⟩ := vis (k:=1) (j:=0) rfl
  refine ⟨congrArg (· + 1) pc,?_,w,_,ew⟩
  have saved : Keeps ((5362,1)::opening c t.2.2.val par) (mailbox c t.2.2.val par) := by
    repeat' first | exact True.intro | refine And.intro rfl ?_
  exact fun _ _ h => kn.add 5362 1 (saved.lookup h)

private def readback (c : FA4SplitContext.Call) (tid par m h b packed : Nat) : Regs :=
  (3146,packed)::(3044,b)::(3102,h)::(3101,m)::mailbox c tid par

private theorem response (R : Receipt H t) {odd w} {e : H.E}
    (wait : H.X.ev e = .own t (t,i) 1 (.acc ⟨Tile.shared t.2.1.val 2368 8,
      .read (.strong .acquire .cta) (.wait (.parity odd)) w⟩))
    (pc : s.pc = 5300) (kn : Knows s (mailbox c t.2.2.val par))
    (step : Next (S.prog.env t) s r z) (vis : H.Visible t (i+1) r) :
    z.pc = 5301 ∧ ∃ m h b packed, Knows z (readback c t.2.2.val par m h b packed) ∧
      (b ≠ c.batch → h%2^32 < 16 ∧ packed%65536 < c.splits) := by
  let a : Src Reg := .disp 37 32 2384
  let op : Instr Reg := .ld .weak (.sp .shared) 4 [3101,3102,3044,3146] a
  let env := S.prog.env t
  let B := Tile.shared t.2.1.val
  have line : env.code[s.pc]? = some (none,op) := by rw [pc]; exact (Tile.text H ht).code rfl
  have mem : env.elems (.sp .shared) 4 4 3408 =
      some [B 2384 4,B 2388 4,B 2392 4,B 2396 4] := (Tile.mail H ht).words
  have addr : s.val env a = some 3408 := kn.opd (Tile.text H ht) rfl
  let y (u : Told) (d : Pick) (j : Nat) := (u.own j).loaded 4 (d.num j)
  have action (u : Told) (d : Pick) :
      Instr.step env s u d op = some
        (⟨[[.acc ⟨B 2384 4,.read .weak .ret (u.own 0)⟩,.acc ⟨B 2388 4,.read .weak .ret (u.own 1)⟩,
            .acc ⟨B 2392 4,.read .weak .ret (u.own 2)⟩,.acc ⟨B 2396 4,.read .weak .ret (u.own 3)⟩]],[]⟩,
          ((((s.set 3101 (y u d 0)).set 3102 (y u d 1)).set 3044 (y u d 2)).set 3146 (y u d 3)).adv) := by
    simp only [op,Instr.step,loadStep,addr,show [3101,3102,3044,3146].length = 4 by rfl,
      mem,Option.bind_eq_bind,Option.bind_some]
    rfl
  have can : Can env s op := ⟨.all,.all,_,_,action .all .all⟩
  obtain ⟨u,d,did⟩ := took line rfl (Combine.Control.real step (can.valid line rfl))
  rw [action] at did
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj did)
  refine ⟨congrArg (· + 1) pc,y u d 0,y u d 1,y u d 2,y u d 3,
    (((kn.add 3101 _).add 3102 _).add 3044 _).add 3146 _,?_⟩
  intro live
  have notsentinel : u.own 2 ≠ .num c.batch := by
    intro eq
    apply live
    rw [show y u d 2 = (u.own 2).loaded 4 (d.num 2) from rfl,eq,Val.loaded]
    exact Nat.mod_eq_of_lt (H.contract.batch_le.trans_lt (by decide))
  obtain ⟨d₂,ed₂⟩ := vis (k:=0) (j:=2) rfl
  obtain ⟨d₁,ed₁⟩ := vis (k:=0) (j:=1) rfl
  obtain ⟨d₃,ed₃⟩ := vis (k:=0) (j:=3) rfl
  obtain ⟨h,head,hh⟩ := R wait ed₂ notsentinel (k:=1) (.inl rfl) ed₁
  obtain ⟨s,split,ss⟩ := R wait ed₂ notsentinel (k:=3) (.inr rfl) ed₃
  change h < 16 at hh
  change s%65536 < c.splits at ss
  simp only [y,head,split,Val.loaded]
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private theorem again (next : Visits H t n) {b h packed : Nat}
    (ok : b ≠ c.batch → h%2^32 < 16 ∧ packed%65536 < c.splits) :
    Proof H t n 5301 (readback c t.2.2.val par m h b packed) := by
  let go := toInt 32 b < toInt 32 c.batch
  refine alu (v:=ind go) ht rfl rfl rfl rfl rfl (a_lts ..) ?_
  refine skip ht (j:=5304)
    (ds:=[5363,3146,3044,3102,3101,3152,0,17,18,19,20,22,23,24,25,27,28,29,37,2983])
    rfl (by decide +kernel) ?_
  refine alu (v:=(par ^^^ 1)%2^32) ht rfl rfl rfl rfl rfl rfl ?_
  refine branch (v:=ind go) ht rfl rfl rfl ?_ (fun _ => halt ht)
  intro active
  obtain ⟨hh,hs⟩ := ok (by
    intro eq
    have lt := ind_ne.mp active
    unfold go at lt
    rw [eq] at lt
    exact lt_irrefl _ lt)
  let j : Job c := ⟨m,h,b,packed,hh,hs⟩
  refine sel ?_ (next j ((par ^^^ 1)%2^32))
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem reply (R : Receipt H t) (next : ∀ m < n, Visits H t m) :
    Proof H t n 5290 (mailbox c t.2.2.val par) := by
  refine skip ht (j:=5298) (ds:=[3152,0,17,18,19,20,22,23,24,25,27,28,29,37,2983])
    rfl (by decide +kernel) ?_
  refine alu (v:=3392) ht rfl rfl rfl rfl rfl rfl ?_
  intro s eq kn i m z le path
  change s.pc = 5299 at eq
  cases path with
  | done =>
    have fetch := (Tile.text H ht).code (pc:=5299) rfl
    rw [← eq] at fetch
    exact clean_fits fetch (by rw [eq]; rfl)
  | @step _ _ _ _ y _ run vis rest =>
    obtain ⟨pc,save,e,w,he⟩ := wait_shape ht eq kn run vis
    cases rest with
    | done =>
      have fetch := (Tile.text H ht).code (pc:=5300) rfl
      rw [← pc] at fetch
      exact clean_fits fetch (by rw [pc]; rfl)
    | @step _ _ r _ _ _ read seen tail =>
      obtain ⟨pc',m,h,b,packed,save',ok⟩ := response ht R he pc save read seen
      exact again ht (next r (by omega)) ok pc' save' le_rfl tail

end Lachesis.FA4SplitContext.Corr

#print axioms Lachesis.FA4SplitContext.Corr.reply
