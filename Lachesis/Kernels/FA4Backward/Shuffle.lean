import Kernels.FA4Backward.Steps
import Proofs.Kit.StepFacts

/-! # Full-mask shuffles

The preprocess butterflies at PCs 415, 417, …, 477 select a lane of
the same half warp. The main kernel also broadcasts lane zero. As in
`Kernels.FA4Causal.RulesMeet`, retain the offer on a failed step. A
disagreement about the site fails before arrival. A missing operand
fails after the wait. The walk continues on a complete table and leaves
the actual table in the log for the arithmetic proof. -/

namespace Lachesis.Backward.Script
open Front Lachesis.Flow Setup

variable {S : Launches} {t t' : S.Thread} {m pc x : Nat} {q : Fin 32} {u : Told}

/-- The first event of either failure still records the lane's outgoing
word. The value offered by a shuffle is truncated at the instruction. -/
def shuffleRecord (t : S.Thread) (m pc x : Nat) (q : Fin 32) (u : Told) : Record :=
  let e := S.prog.env t
  let s : State := { pc := pc, meets := m }
  if MeetOk s u.ins then
    let r : Record := ⟨syncEvs e s full (x % 2^32) false u, []⟩
    if (u.ins q).isSome then r else r.fail
  else (⟨[[meetEv e s full (x % 2^32) u.ins]], []⟩ : Record).fail

theorem shuffle_head :
    ((shuffleRecord (S := S) t m pc x q u).own[0]?).bind (·[0]?) =
      some (.meet ((S.prog.env t).meet full m) ⟨pc,x % 2^32⟩ u.ins) := by
  unfold shuffleRecord
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem shuffle_fails :
    (shuffleRecord (S := S) t m pc x q u).fails =
      !(MeetOk ({ pc := pc, meets := m } : State) u.ins && (u.ins q).isSome) := by
  unfold shuffleRecord
  dsimp only
  cases h : MeetOk ({ pc := pc, meets := m } : State) u.ins <;>
    cases hq : (u.ins q).isSome <;> rfl

/-- A reply condition on records, directly usable as `Script.reply`.
Unlike an aligned address, the offered word may vary across lanes. -/
def ShflReply (r : Record) : Prop :=
  ∀ l o ins, (r.own[0]?).bind (·[0]?) = some (.meet l o ins) →
    ∀ j : Fin 32, ∃ y, ins j = some ⟨o.site,y⟩

theorem shuffle_reply :
    ShflReply (shuffleRecord (S := S) t m pc x q u) ↔
      ∀ j : Fin 32, ∃ y, u.ins j = some ⟨pc,y⟩ := by
  constructor
  · intro h
    exact h _ _ _ shuffle_head
  intro h l o ins he
  rw [shuffle_head] at he
  obtain ⟨rfl,rfl,rfl⟩ := Ev.meet.inj (Option.some.inj he)
  exact h

private theorem same_site {s : State} {ins : Offers} (hp : s.pc = pc)
    (h : ∀ j : Fin 32, ∃ y, ins j = some ⟨pc,y⟩) :
    MeetOk s ins = true := by
  simp only [MeetOk,Offers.all,List.all_eq_true]
  intro j _
  obtain ⟨y,hy⟩ := h j
  simp [hy,hp]

section Matched
variable {runs : S.Thread → List Record} {i i' x' : Nat} {q' : Fin 32} {u' : Told}

theorem shuffle_offer (hr : (runs t)[i]? = some (shuffleRecord (S := S) t m pc x q u)) :
    ownAt runs t i 0 0 =
      some (.meet ((S.prog.env t).meet full m) ⟨pc,x % 2^32⟩ u.ins) := by
  rw [ownAt,hr,Option.bind_some]
  exact shuffle_head

/-- Join any two actual records of the same warp instance. In particular,
with `j = q` this recovers the received word from the other lane's register. -/
theorem shuffle_from (hm : S.prog.Met runs)
    (mine : (runs t)[i]? = some (shuffleRecord (S := S) t m pc x q u))
    (other : (runs t')[i']? = some (shuffleRecord (S := S) t' m pc x' q' u'))
    (slot : (S.prog.env t').meet full m = (S.prog.env t).meet full m)
    {j : Fin 32} (src : (S.prog.env t').lane = j) :
    u.ins j = some ⟨pc,x' % 2^32⟩ := by
  have sent := shuffle_offer other
  rw [slot] at sent
  exact (hm t i 0 0 _ _ _ (shuffle_offer mine) j _).2 ⟨t',i',0,0,_,sent,src⟩

theorem shuffle_full (hm : S.prog.Met runs)
    (mine : (runs t)[i]? = some (shuffleRecord (S := S) t m pc x q u))
    (all : ∀ j : Fin 32, ∃ v : S.Thread, ∃ k : Nat, ∃ y d w,
      (runs v)[k]? = some (shuffleRecord (S := S) v m pc y d w) ∧
      (S.prog.env v).meet full m = (S.prog.env t).meet full m ∧ (S.prog.env v).lane = j) :
    ShflReply (shuffleRecord (S := S) t m pc x q u) := by
  apply shuffle_reply.mpr
  intro j
  obtain ⟨v,k,y,d,w,hr,slot,src⟩ := all j
  exact ⟨_,shuffle_from hm mine hr slot src⟩

end Matched

theorem shuffle_slot (t : S.Thread) (m : Nat) :
    (S.prog.env t).meet full m = (some t.1.val, .meet (block t) (warp t) full m) := by
  obtain ⟨κ,c,i⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem lane_val (t : S.Thread) : (S.prog.env t).lane.val = lane t := by
  obtain ⟨κ,c,i⟩ := t
  simp only [Launches.prog]
  split <;> rfl

def partner (t : S.Thread) (k : Nat) : Fin 32 :=
  ⟨lane t ^^^ (k % 32), Nat.xor_lt_two_pow (n := 5) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide))⟩

theorem bfly (t : S.Thread) (k : Nat) :
    shflSrc .bfly (S.prog.env t).lane k 31 = ((partner t k).val,true) := by
  have h : lane t ^^^ (k % 32) ≤ 31 := Nat.le_of_lt_succ (partner t k).isLt
  simp [shflSrc,partner,lane_val,h]

theorem idx_zero (t : S.Thread) :
    shflSrc .idx (S.prog.env t).lane 0 31 = ((0 : Fin 32).val,true) := by
  simp [shflSrc]

/-- In each of the four preprocess rounds the argument in
`Prepared.of_trace` is the actual source lane inside the same row. -/
theorem pre_partner {s : Nat} (hs : s < 4) (row : tid t' / 16 = tid t / 16)
    (peer : tid t' % 16 = tid t % 16 ^^^ 2^s) :
    (S.prog.env t').lane = partner t (2^s) := by
  have table : ∀ i : Fin 32, ∀ k : Fin 4,
      i.val ^^^ (2^k.val % 32) = 16 * (i.val / 16) + (i.val % 16 ^^^ 2^k.val) := by
    decide +kernel
  have h := table ⟨tid t % 32,Nat.mod_lt _ (by decide)⟩ ⟨s,hs⟩
  change tid t % 32 ^^^ (2^s % 32) =
    16 * (tid t % 32 / 16) + (tid t % 32 % 16 ^^^ 2^s) at h
  apply Fin.ext
  rw [lane_val]
  change tid t' % 32 = tid t % 32 ^^^ (2^s % 32)
  rw [h,show tid t % 32 % 16 = tid t % 16 by omega,← peer]
  omega

variable {A : Type} {p : Script A} {a : A} {f : List A} {log : List Record}
    {line : Nat → Flow.Line} {N W n : Nat} {K : State → Prop} {b : Regs}

/-- Use `bfly t k` or `idx_zero t` for the source equation. The continuation
retains the original auxiliary invariant at the old meeting count. When
it tracks the cluster round alone this is definitionally the same invariant.
The answer is the selected lane's actual word, even when different lanes
chose different results for the preceding floating-point instruction. -/
theorem shfl (tx : OfText (S.prog.env t) line N W) {md : ShflMode}
    {d pred k : Nat} {src : Src Reg}
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.shfl md d pred src (.imm k) (.imm 31) (.imm full)))
    (hv : opd W b src = some x)
    (hq : shflSrc md (S.prog.env t).lane k 31 = (q.val,true))
    (meet : p.meetings a = 1)
    (shape : ∀ u, p.shape a m (shuffleRecord (S := S) t m pc x q u))
    (reply : ∀ u, p.reply a m (shuffleRecord (S := S) t m pc x q u) →
      ShflReply (shuffleRecord (S := S) t m pc x q u))
    (cont : ∀ (u : Told) y, u.ins q = some ⟨pc,y⟩ →
      p.reply a m (shuffleRecord (S := S) t m pc x q u) →
      p.Walk t (fun s => K {s with meets := m}) n (pc+1) (m+1) ((pred,1)::(d,y)::b) f
        (shuffleRecord (S := S) t m pc x q u :: log)) :
    p.Walk t K (n+1) pc m b (a::f) log := by
  let i : Instr Reg := .shfl md d pred src (.imm k) (.imm 31) (.imm full)
  have mask : i.mask = some (.imm full) := rfl
  have step (s : State) (hs : At K s pc m b) (u : Told) (c : Pick) :
      Instr.step (S.prog.env t) s u c i =
        meetStep (S.prog.env t) s i (x % 2^32) false u c []
          ((u.ins q).map fun o => (s.set d o.arg).set pred 1) := by
    have hq' : (⟨q.val % 32,Nat.mod_lt _ (by decide)⟩ : Fin 32) = q :=
      Fin.ext (Nat.mod_eq_of_lt q.isLt)
    simp only [i,Instr.step,hs.kn.opd tx hv,
      show ∀ w, s.val (S.prog.env t) (.imm w) = some w from fun _ => rfl,
      Option.bind_eq_bind,Option.bind_some,hq,hq']
    rfl
  refine record tx hp hc ?_ ?_
  · intro s hs
    change Can (S.prog.env t) s i
    refine ⟨.all,.all,?_⟩
    rw [step s hs]
    have named : (full % 2^32).testBit (S.prog.env t).lane = true := full_names _
    simp only [meetStep,mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,named,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,c,h⟩
  change Instr.step (S.prog.env t) s u c i = some (r,z) at h
  rw [step s hs] at h
  obtain ⟨-,hr,hz⟩ := meetStep_read h
  let base : State := { pc := pc, meets := m }
  have test : MeetOk s u.ins = MeetOk base u.ins := by simp only [MeetOk,base,hs.pc]
  have sync : syncEvs (S.prog.env t) s full (x % 2^32) false u =
      syncEvs (S.prog.env t) base full (x % 2^32) false u := by
    simp only [syncEvs,meetEv,base,hs.pc,hs.mt]
  have offer : meetEv (S.prog.env t) s full (x % 2^32) u.ins =
      meetEv (S.prog.env t) base full (x % 2^32) u.ins := by
    simp only [meetEv,base,hs.pc,hs.mt]
  have rec_eq : r = shuffleRecord (S := S) t m pc x q u := by
    rw [← hr]
    simp only [maskAt_full mask,Bool.and_true,List.append_nil,test,sync,offer,shuffleRecord,base]
    cases ht : MeetOk ({ pc := pc, meets := m } : State) u.ins <;>
      cases ho : u.ins q <;> rfl
  rw [rec_eq,meet]
  refine ⟨shape u,fun yes => ?_⟩
  have all := shuffle_reply.mp (reply u yes)
  have ok := same_site hs.pc all
  obtain ⟨y,hy⟩ := all q
  refine ⟨?_,_,_,?_,cont u y hy yes⟩
  · have hb : MeetOk ({ pc := pc, meets := m } : State) u.ins = true := test.symm.trans ok
    rw [shuffle_fails,hb,hy]
    rfl
  simp only [ok,Bool.and_true,↓reduceIte,hy,Option.map_some] at hz
  rw [← hz]
  have after := ((hs.set d y).set pred 1).next
  refine ⟨after.pc,congrArg (·+1) hs.mt,after.kn,?_⟩
  change K {s with pc := 0, regs := fun _ => none, meets := m}
  rw [← hs.mt]
  exact hs.rest

end Lachesis.Backward.Script

#print axioms Lachesis.Backward.Script.shfl
#print axioms Lachesis.Backward.Script.shuffle_full
#print axioms Lachesis.Backward.Script.pre_partner
