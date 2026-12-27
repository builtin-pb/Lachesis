import Kernels.SparseAttention.ShieldAccess
import Kernels.SparseAttention.ShieldStep

/-! # Only the three allocator instructions touch the allocation word

As with the named barriers, remove this field of the environment.
No other instruction can notice the change. This includes a step
that fails after producing its footprint. -/

namespace Lachesis.SparseAttention.Progress
open Front Lachesis.Flow Shield
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}

structure Uncharged (r : Rec) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ c, Loc.alloc c 1 ∉ a.fp
  unit : ∀ us ∈ r.unit, ∀ a ∈ us, ∀ c, Loc.alloc c 1 ∉ a.fp

theorem Uncharged.nil : Uncharged ⟨[],[]⟩ := ⟨by simp,by simp⟩
theorem Uncharged.fail (h : Uncharged r) : Uncharged r.fail := by
  refine ⟨fun st hs a ha => ?_,h.unit⟩
  rcases List.mem_append.mp (show st ∈ r.own ++ [[.fail]] from hs) with x|x
  · exact h.own st x a ha
  obtain rfl := List.mem_singleton.mp x
  simp at ha

private theorem window {w : Win} {al n c : Nat}
    (hl : (env k d t).locate w al n = some (.alloc c 1)) : False := by
  have ofVar {V : Vars} {x y al n : Nat} {sp : Space}
      (h : V.locate x y sp al n = some (.alloc c 1)) : False := by
    unfold Vars.locate at h
    obtain ⟨_,_,he⟩ := List.exists_of_findSome?_eq_some h
    split at he <;> cases he
  have localAddr (h : (d.vars k.dyn).locateIn k.clusters t.1 t.2 w al n = some (.alloc c 1)) :
      False := by
    by_cases hg : w = .generic
    · subst w
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact ofVar h
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;> first | exact absurd rfl hg | exact ofVar h | cases h
  have alloc (h : k.allocLoc al n = some (.alloc c 1)) : False := by
    obtain ⟨_,_,_,_,_,he⟩ := allocLoc_byte h
    cases he
  change k.locate d t.1 t.2 w al n = some (.alloc c 1) at hl
  simp only [KLaunch.locate] at hl
  split at hl
  all_goals first
    | exact localAddr hl
    | (split at hl
       · cases hl; exact localAddr ‹_›
       · exact alloc hl)

def takes : Instr Reg → Bool
  | .alloc .. | .relinquish | .dealloc .. => true
  | _ => false

private def noAlloc (e : Env Reg Loc) := {e with alloc := none}

set_option maxHeartbeats 1500000 in
private theorem uncharged_instr {i : Instr Reg} {told : Told} {pick : Pick}
    (h : Setup k d) (ok : mine i = true) (no : takes i = false)
    (step : Instr.step (env k d t) s told pick i = some (r,z)) : Uncharged r := by
  let e := noAlloc (env k d t)
  have eq : Instr.step e s told pick i = Instr.step (env k d t) s told pick i := by
    cases i <;> first | (cases ok; done) | rfl | cases no
  have away {wr : Bool} {c : Nat}  (a : Warp.Placed e i wr (.alloc c 1)) : False := by
    rcases a with ⟨w,al,n,addr,_⟩ | ⟨_,addr⟩ | ⟨_,addr⟩ | addr | addr
    · exact window (k := k) (d := d) (t := t) (w := w) (al := al) (n := n) addr
    · cases addr
    · cases addr
    · cases addr
    · cases addr
  obtain ⟨units,pre,sync,post,shape,main,left,right⟩ :=
    Warp.instr_fp (env := e) (show e.pair = none from no_pair h) (eq.trans step)
  have beside {sy la : Bool} {a : Access Loc Empty .thread}
      (hb : Warp.Beside (Warp.Placed e i) e s (i.maskAt e s) sy la (.acc a)) :
      ∀ c, Loc.alloc c 1 ∉ a.fp := by
    intro c mem
    rcases hb with p|⟨_,_,p,_⟩
    · exact away (p _ mem)
    · rw [p] at mem
      cases List.mem_singleton.mp mem
  refine ⟨fun st hs a ha => ?_,fun us hu a ha _ hl => away (units us hu a ha _ hl)⟩
  rw [shape] at hs
  rcases List.mem_append.mp hs with h1|h1
  · rcases List.mem_append.mp h1 with h2|h2
    · exact beside (left st h2 _ ha)
    rcases main with rfl|⟨_,_,_,rfl⟩
    · cases h2
    simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at h2
    rcases h2 with rfl|rfl <;> simp [meetEv] at ha <;> subst ha <;>
      change ∀ c, Loc.alloc c 1 ∉ [Loc.meet _ _ _ _] <;> simp
  · exact beside (right st h1 _ ha)

theorem uncharged (h : Setup k d) (hn : Next (env k d t) s r z)
    (no : takes (line s.pc).2 = false) : Uncharged r := by
  have valid {s' : State} {r : Rec} {z : State} (he : s'.pc = s.pc)
      (hv : Valid (env k d t) s' r z) : Uncharged r := by
    obtain ⟨g,i,hl,_⟩ := Warp.stepFacts hv
    obtain ⟨len,ht⟩ := line_at h hl
    have ok := lines_mine len
    rw [ht] at ok
    rw [he] at ht
    unfold Valid at hv
    rw [hl] at hv
    rcases post_of_step hv with ⟨_,told,pick,hs⟩|⟨_,rfl,rfl⟩
    · rw [ht] at no
      exact uncharged_instr h (Bool.and_eq_true_iff.mp ok).1 no hs
    · exact .nil
  rcases hn with hn|hn
  · exact valid rfl hn
  cases hn with
  | error => exact Uncharged.nil.fail
  | @unset _ _ _ _ full _ _ _ _ does _ =>
    exact (valid (s' := {s with regs := full}) rfl does).fail

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.uncharged
