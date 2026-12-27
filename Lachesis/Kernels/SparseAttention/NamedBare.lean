import Kernels.SparseAttention.NamedCount
import Kernels.SparseAttention.ShieldAccess

/-! # No named barrier footprint on any other instruction

Remove the barrier table from the environment of a non-barrier
instruction. The step is unchanged, and no address window names a
barrier word. This argument includes the records of failed steps. -/

namespace Lachesis.SparseAttention.Named
open Front Lachesis.Flow Shield
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}

structure Bare (r : Rec) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ c b, Loc.bar c b ∉ a.fp
  unit : ∀ us ∈ r.unit, ∀ a ∈ us, ∀ c b, Loc.bar c b ∉ a.fp

theorem Bare.nil : Bare ⟨[],[]⟩ := ⟨by simp,by simp⟩
theorem Bare.fail (h : Bare r) : Bare r.fail := by
  refine ⟨fun st hs a ha => ?_,h.unit⟩
  rcases List.mem_append.mp (show st ∈ r.own ++ [[.fail]] from hs) with x|x
  · exact h.own st x a ha
  obtain rfl := List.mem_singleton.mp x
  simp at ha

private theorem window {w : Win} {al n c : Nat} {b : Fin 16}
    (hl : (env k d t).locate w al n = some (.bar c b)) : False := by
  have ofVar {V : Vars} {x y al n : Nat} {sp : Space}
      (h : V.locate x y sp al n = some (.bar c b)) : False := by
    unfold Vars.locate at h
    obtain ⟨_,_,he⟩ := List.exists_of_findSome?_eq_some h
    split at he <;> cases he
  have localAddr (h : (d.vars k.dyn).locateIn k.clusters t.1 t.2 w al n = some (.bar c b)) :
      False := by
    by_cases hg : w = .generic
    · subst w
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact ofVar h
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;> first | exact absurd rfl hg | exact ofVar h | cases h
  have alloc (h : k.allocLoc al n = some (.bar c b)) : False := by
    obtain ⟨_,_,_,_,_,he⟩ := allocLoc_byte h
    cases he
  change k.locate d t.1 t.2 w al n = some (.bar c b) at hl
  simp only [KLaunch.locate] at hl
  split at hl
  all_goals first
    | exact localAddr hl
    | (split at hl
       · cases hl; exact localAddr ‹_›
       · exact alloc hl)

private def noBars (e : Env Reg Loc) := {e with bar := fun _ => Loc.alloc 0 1}

set_option maxHeartbeats 1500000 in
private theorem bare_instr {i : Instr Reg} {told : Told} {pick : Pick}
    (h : Setup k d) (ok : mine i = true) (no : ∀ a b f, i ≠ .bar a b f)
    (step : Instr.step (env k d t) s told pick i = some (r,z)) : Bare r := by
  let e := noBars (env k d t)
  have eq : Instr.step e s told pick i = Instr.step (env k d t) s told pick i := by
    cases i <;> first | (cases ok; done) | rfl | exact (no _ _ _ rfl).elim
  have away {wr : Bool} {c : Nat} {b : Fin 16} (a : Warp.Placed e i wr (.bar c b)) : False := by
    rcases a with ⟨w,al,n,addr,_⟩ | ⟨_,addr⟩ | ⟨_,addr⟩ | addr | addr
    · exact window (k := k) (d := d) (t := t) (w := w) (al := al) (n := n) addr
    · cases addr
    · cases addr
    · change (env k d t).alloc = _ at addr
      rw [alloc_eq h] at addr; cases addr
    · cases addr
  obtain ⟨units,pre,sync,post,shape,main,left,right⟩ :=
    Warp.instr_fp (env := e) (show e.pair = none from no_pair h) (eq.trans step)
  have beside {sy la : Bool} {a : Access Loc Empty .thread}
      (hb : Warp.Beside (Warp.Placed e i) e s (i.maskAt e s) sy la (.acc a)) :
      ∀ c b, Loc.bar c b ∉ a.fp := by
    intro c b mem
    rcases hb with p|⟨_,_,p,_⟩
    · exact away (p _ mem)
    · rw [p] at mem
      cases List.mem_singleton.mp mem
  refine ⟨fun st hs a ha => ?_,fun us hu a ha _ _ hl => away (units us hu a ha _ hl)⟩
  rw [shape] at hs
  rcases List.mem_append.mp hs with h1|h1
  · rcases List.mem_append.mp h1 with h2|h2
    · exact beside (left st h2 _ ha)
    rcases main with rfl|⟨_,_,_,rfl⟩
    · cases h2
    simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at h2
    rcases h2 with rfl|rfl <;> simp [meetEv] at ha <;> subst ha <;>
      change ∀ c b, Loc.bar c b ∉ [Loc.meet _ _ _ _] <;> simp
  · exact beside (right st h1 _ ha)

theorem bare (h : Setup k d) (hn : Next (env k d t) s r z)
    (no : ∀ a b f, (line s.pc).2 ≠ .bar a b f) : Bare r := by
  have valid {s' : State} {r : Rec} {z : State} (he : s'.pc = s.pc)
      (hv : Valid (env k d t) s' r z) : Bare r := by
    obtain ⟨g,i,hl,_⟩ := Warp.stepFacts hv
    obtain ⟨len,ht⟩ := line_at h hl
    have ok := lines_mine len
    rw [ht] at ok
    rw [he] at ht
    unfold Valid at hv
    rw [hl] at hv
    rcases post_of_step hv with ⟨_,told,pick,hs⟩|⟨_,rfl,rfl⟩
    · rw [ht] at no
      exact bare_instr h (Bool.and_eq_true_iff.mp ok).1 no hs
    · exact .nil
  rcases hn with hn|hn
  · exact valid rfl hn
  cases hn with
  | error => exact Bare.nil.fail
  | @unset _ _ _ _ full _ _ _ _ does _ =>
    exact (valid (s' := {s with regs := full}) rfl does).fail

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.bare
