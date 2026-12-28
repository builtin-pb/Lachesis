import Kernels.FA4Backward.Main.Warps

/-! # Stepping over a full-mask collective

The warp stages are consecutive. A differing offer produces an offer
and failure, without the normal suffix. The caller describes only the
additional stages. All of them are unconditional after agreement. -/

namespace Lachesis.Backward.Main
open Front Setup Script Warp Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {pc m x n : Nat} {r : Record} {u : Told} {ord : Bool} {ins : Offers}
  {after : List (List (Ev Place))} {log : List Record} {f : List Act}
  {K : State → Prop} {b : Regs} {done : List Record → Prop}

def sync (t : S.Thread) (m pc x : Nat) (ord : Bool) (u : Told)
    (after : List (List (Ev Place))) (test : Bool := true) : Record :=
  let e := S.prog.env t
  let s : State := {pc := pc,meets := m}
  if MeetOk s u.ins && test then ⟨syncEvs e s full x ord u ++ after,[]⟩
  else ⟨[[meetEv e s full x u.ins],[.fail]],[]⟩

/-- A suffix with no failure and no second offer, as in elections,
register counts and cluster rounds. -/
def Simple (after : List (List (Ev Place))) : Prop :=
  (∀ st ∈ after, Ev.fail ∉ st) ∧ ∀ st ∈ after, ∀ l o ins, Ev.meet l o ins ∉ st

theorem simple_empty : Simple [] := by simp [Simple]

theorem simple_access {a : Lachesis.Access Place Empty .thread} :
    Simple [[.acc a]] := by simp [Simple]

variable {test : Bool}

theorem sync_head :
    ((sync (S:=S) t m pc x ord u after test).own[0]?).bind (·[0]?) =
      some (.meet ((S.prog.env t).meet full m) ⟨pc,x⟩ u.ins) := by
  unfold sync
  dsimp only
  split <;> rfl

theorem sync_offer {l o} (ok : Simple after)
    (h : MeetR (sync (S:=S) t m pc x ord u after test) l o ins) :
    l = (S.prog.env t).meet full m ∧ o = ⟨pc,x⟩ ∧ ins = u.ins := by
  obtain ⟨st,hs,he⟩ := h.mem
  unfold sync at hs
  dsimp only at hs
  split at hs
  · rcases List.mem_append.mp hs with hs|hs
    · simp [syncEvs] at hs
      rcases hs with rfl|rfl <;> simp [meetEv] at he
      exact he
    exact (ok.2 st hs _ _ _ he).elim
  simp [meetEv] at hs
  rcases hs with rfl|rfl <;> simp [eq_comm] at he
  exact he

theorem sync_pass (ok : Simple after) :
    (sync (S:=S) t m pc x ord u after test).fails = false ↔
      (MeetOk ({pc := pc,meets := m} : State) u.ins && test) = true := by
  unfold sync
  dsimp only
  split
  · next ht =>
    simp only [ht,eq_self,iff_true]
    cases hf : (⟨syncEvs (S.prog.env t) {pc := pc,meets := m} full x ord u ++ after,[]⟩ : Record).fails with
    | false => rfl
    | true =>
      obtain ⟨st,hs,he⟩ := StepOut.fails_iff.mp hf
      rcases List.mem_append.mp hs with hs|hs
      · simp [syncEvs] at hs
        rcases hs with rfl|rfl <;> simp [meetEv] at he
      exact (ok.1 _ hs he).elim
  next ht => simp [StepOut.fails,ht]

theorem checks (ok : Simple after) (agree : (∀ j v, u.ins j = some v → v = ⟨pc,x⟩) → test) :
    Checks t m pc x (sync (S:=S) t m pc x ord u after test) := by
  refine ⟨⟨_,0,0,sync_head⟩,fun _ _ _ h => ?_,?_⟩
  · have eq := sync_offer ok h
    exact ⟨eq.1,eq.2.1⟩
  intro ins h equal
  obtain rfl := (sync_offer ok h).2.2
  refine (sync_pass ok).mpr (Bool.and_eq_true_iff.mpr ⟨?_,agree equal⟩)
  simp only [MeetOk,Offers.all,List.all_eq_true]
  intro j _
  cases eq : u.ins j with
  | none => rfl
  | some o => rw [equal j o eq]; simp

def together (t : S.Thread) (pc : Nat) (ord : Bool)
    (rest : Told → List (List (Ev Place))) : Act :=
  .check pc 0 fun m r => ∃ u, r = sync t m pc 0 ord u (rest u)

theorem Act.pass {p : Nat → Record → Prop}
    (yes : (script t done).reply (.check pc x p) m r) : r.fails = false :=
  yes _ rfl

theorem collective (h : Active D t) {i : Instr Reg} {b' : Regs} {K' : State → Prop}
    (hp : Nat.blt pc 3164 = true)
    (hc : backward.line pc = (none,i)) (mask : i.mask = some (.imm full))
    (ord : Bool) (rest : Told → List (List (Ev Place))) (clean : ∀ u, Simple (rest u))
    (body : ∀ s, At K s pc m b → ∃ z, At K' z.adv (pc+1) m b' ∧
      ∀ u v, Instr.step (S.prog.env t) s u v i = meetStep (S.prog.env t)
        s i 0 ord u v (rest u) (some z))
    (cont : ∀ u, (script t done).Walk t (fun s => K' {s with meets := m}) n (pc+1) (m+1)
      b' f (sync t m pc 0 ord u (rest u) :: log)) :
    (script t done).Walk t K (n+1) pc m b (together t pc ord rest :: f) log := by
  refine Script.record h.text hp hc ?_ ?_
  · intro s hs
    obtain ⟨z,hz,step⟩ := body s hs
    refine ⟨.all,.all,?_⟩
    rw [step]
    have named : (full % 2^32).testBit (S.prog.env t).lane = true := full_names _
    simp only [meetStep,mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,named,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,v,did⟩
  obtain ⟨z',hz',step⟩ := body s hs
  rw [step] at did
  obtain ⟨_,hr,hz⟩ := meetStep_read did
  have eq : r = sync t m pc 0 ord u (rest u) := by
    rw [← hr]
    simp only [maskAt_full mask,MeetOk,sync,syncEvs,meetEv,hs.pc,hs.mt,Bool.and_true]
    split <;> rfl
  rw [eq]
  refine ⟨⟨⟨u,rfl⟩,?_⟩,?_⟩
  ·
    exact checks (clean u) (fun _ => rfl)
  intro yes
  have pass := Act.pass yes
  have accepted := (sync_pass (clean u)).mp pass
  refine ⟨pass,_,_,?_,cont u⟩
  have good : MeetOk s u.ins = true := by simpa [MeetOk,hs.pc] using accepted
  simp only [good,Bool.and_true,↓reduceIte] at hz
  rw [← hz]
  refine ⟨hz'.pc,congrArg (·+1) hs.mt,hz'.kn,?_⟩
  change K' {z'.adv with pc := 0, regs := fun _ => none, meets := m}
  rw [← hz'.mt]
  exact hz'.rest

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.collective
