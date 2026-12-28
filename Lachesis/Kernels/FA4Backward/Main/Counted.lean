import Kernels.FA4Backward.Main.Rounds

/-! # Counted CTA barrier instructions in the main kernel

A sync and an arrival send the same count and differ in the final
wait. Each validates both the site and the barrier identifier across
the warp, including the register-selected identifiers in the epilogue. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {pc k m n : Nat} {w : Bool} {bid : BarId} {b : Regs} {K : State → Prop}
  {f : List Act} {done : List Record → Prop} {log : List Record}

def counted (t : S.Thread) (bid : BarId) (k : Nat) (w : Bool) (u : Told) :=
  let e := S.prog.env t
  barEvs (e.bar bid) (k,none) 0 k (Lachesis.weight e) w (u.own 2) (u.own 3)

def Act.barrier (t : S.Thread) (pc : Nat) (bid : BarId) (k : Nat) (w : Bool) : Act :=
  .check pc bid.val fun m r =>
    ∃ u, r = sync t m pc bid.val false u (counted t bid k w u) (ArgOk bid.val u.ins)

theorem simple_counted (u : Told) : Simple (counted (S:=S) t bid k w u) := by
  cases w <;> simp [Simple,counted,barEvs]

theorem barrier (h : Active D t) {a : Src Reg}
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.bar a (.imm k) (if w then .sync else .arrive)))
    (ha : opd (block t%2*PTX.ctaSharedWindow) b a = some bid.val)
    (cont : ∀ u, (script t done).Walk t (fun s => K {s with meets := m}) n (pc+1) (m+1) b f
      (sync t m pc bid.val false u (counted t bid k w u) (ArgOk bid.val u.ins)::log))
    (hk : k < 2^32 ∧ k ≠ 0 ∧ k%32 = 0 := by decide) :
    (script t done).Walk t K (n+1) pc m b (.barrier t pc bid k w::f) log := by
  let e := S.prog.env t
  let i : Instr Reg := .bar a (.imm k) (if w then .sync else .arrive)
  have mask : i.mask = some (.imm full) := rfl
  have step (s : State) (hs : At K s pc m b) (u : Told) (v : Pick) :
      Instr.step e s u v i = meetStep e s i bid.val false u v
        (counted t bid k w u) (some s) (ArgOk bid.val u.ins) := by
    have hid : s.barId e a = some bid := by
      have small := bid.isLt
      have id : bid.val % 2^32 = bid.val := Nat.mod_eq_of_lt (by omega)
      simp only [TState.barId,e,hs.kn.opd h.text ha,Option.bind_eq_bind,Option.bind_some,id,
        dite_eq_left small]
    have small : k % 4294967296 = k := Nat.mod_eq_of_lt hk.1
    cases w <;> simp [i,Instr.step,hid,TState.val,small,Env.barCount,
      counted,hk.2.1,hk.2.2,e]
  refine Script.record h.text hp hc ?_ ?_
  · intro s hs
    change Can e s i
    refine ⟨.all,.all,?_⟩
    rw [step s hs]
    have named : (full % 2^32).testBit e.lane = true := full_names _
    simp only [meetStep,mask,show s.val e (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,named,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,v,did⟩
  change Instr.step e s u v i = some (r,z) at did
  rw [step s hs] at did
  obtain ⟨_,hr,hz⟩ := meetStep_read did
  have eq : r = sync t m pc bid.val false u (counted t bid k w u) (ArgOk bid.val u.ins) := by
    rw [← hr]
    cases ArgOk bid.val u.ins with
    | false =>
      simp only [maskAt_full mask,sync,meetEv,hs.pc,hs.mt,Bool.and_false]; rfl
    | true =>
      simp only [maskAt_full mask,MeetOk,sync,syncEvs,meetEv,hs.pc,hs.mt,Bool.and_true]
      split <;> rfl
  rw [eq]
  refine ⟨⟨⟨u,rfl⟩,checks (simple_counted u) ?_⟩,?_⟩
  · intro agree
    simp only [ArgOk,Offers.all,List.all_eq_true]
    intro j _
    cases eq : u.ins j with
    | none => rfl
    | some v => simp [agree j v eq]
  intro yes
  have pass := Act.pass yes
  have accepted := (sync_pass (simple_counted u)).mp pass
  refine ⟨pass,b,fun s => K {s with meets := m},?_,cont u⟩
  have good : (MeetOk s u.ins && ArgOk bid.val u.ins) = true := by
    simpa only [MeetOk,hs.pc] using accepted
  rw [← hz]
  simp only [good,↓reduceIte]
  refine ⟨hs.next.pc,congrArg (·+1) hs.mt,hs.kn,?_⟩
  change K {s with pc:=0,regs:=fun _ => none,meets:=m}
  rw [← hs.mt]
  exact hs.rest

theorem plain (h : Active D t) {o : Fence}
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,.fence o))
    (cont : (script t done).Walk t K n (pc+1) m b f (⟨[[.fence o]],[]⟩::log)) :
    (script t done).Walk t K (n+1) pc m b (fixed ⟨[[.fence o]],[]⟩::f) log :=
  fixed_step h hp hc (fun _ _ _ _ => rfl) (by simp [Simple]) cont

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.barrier
