import Kernels.SparseAttention.HangGroups
import Kernels.SparseAttention.ShieldAccess
import Kernels.SparseAttention.ShieldStep

/-! # Resources this launch can touch

No instruction in the text consults the cluster barrier or warpgroup
word. Replace those two environment fields, preserving every step.
The launch is unpaired, so the only allocator is the CTA's own one.
Warp.Beside and Warp.Placed then suffice even for a failing step. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}

def Channel : Loc → Prop
  | .alloc _ n => n = 1
  | .byte v (some (_,i)) _ => v = smem ∧ i = none
  | .cround .. | .wg .. | .hand .. => False
  | _ => True

private theorem located {l : Loc} {w : Win} {al n : Nat}
    (setup : Setup k d) (hl : (env k d t).locate w al n = some l) : Channel l := by
  have ofVar {x y al n : Nat} {sp : Space}
      (h : (d.vars k.dyn).locate x y sp al n = some l) : Channel l := by
    unfold Vars.locate at h
    obtain ⟨v,hv,he⟩ := List.exists_of_findSome?_eq_some h
    have mem := (List.mem_filter.mp hv).1
    split at he <;> cases he
    cases eq : v.space <;> try trivial
    case «local» =>
      have absent : (d.vars k.dyn).vars.filter (·.space == .local) = [] := by
        rw [setup.host.dyn, setup.program]; decide +kernel
      have bad : v ∈ (d.vars k.dyn).vars.filter (·.space == .local) := List.mem_filter.mpr ⟨mem, show (v.space == Space.local) = true by simp [eq]⟩
      rw [absent] at bad
      cases bad
    case shared =>
      have one : v ∈ (d.vars k.dyn).vars.filter (·.space == .shared) := List.mem_filter.mpr ⟨mem, show (v.space == Space.shared) = true by simp [eq]⟩
      rw [setup.sharedVars] at one
      obtain rfl := List.mem_singleton.mp one
      exact ⟨rfl,rfl⟩
  have localAddr (h : (d.vars k.dyn).locateIn k.clusters t.1 t.2 w al n = some l) :
      Channel l := by
    by_cases hg : w = .generic
    · subst w
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact ofVar h
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;>
      first | exact absurd rfl hg | exact ofVar h | (cases h; trivial) | cases h
  have alloc (h : k.allocLoc al n = some l) : Channel l := by
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte h
    trivial
  change k.locate d t.1 t.2 w al n = some l at hl
  simp only [KLaunch.locate] at hl
  split at hl
  all_goals first
    | exact localAddr hl
    | (split at hl
       · cases hl; exact localAddr ‹_›
       · exact alloc hl)

structure Resources (r : Rec) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Channel l
  unit : ∀ st ∈ r.unit, ∀ a ∈ st, ∀ l ∈ a.fp, Channel l

theorem Resources.nil : Resources ⟨[],[]⟩ := ⟨by simp,by simp⟩
theorem Resources.fail (h : Resources r) : Resources r.fail := by
  refine ⟨fun st hs a ha => ?_,h.unit⟩
  rcases List.mem_append.mp (show st ∈ r.own ++ [[.fail]] from hs) with x|x
  · exact h.own st x a ha
  obtain rfl := List.mem_singleton.mp x
  simp at ha

private def sparse (e : Env Reg Loc) := {e with round := fun _ => .alloc 0 1, wg := none}

set_option maxHeartbeats 1500000 in
private theorem resources_instr {i : Instr Reg} {told : Told} {pick : Pick}
    (h : Setup k d) (ok : mine i = true) (no : i ≠ .setmaxnreg)
    (step : Instr.step (env k d t) s told pick i = some (r,z)) : Resources r := by
  let e := sparse (env k d t)
  have eq : Instr.step e s told pick i = Instr.step (env k d t) s told pick i := by
    cases i <;> first | (cases ok; done) | rfl | contradiction
  have place {wr : Bool} {l : Loc} (a : Warp.Placed e i wr l) : Channel l := by
    rcases a with ⟨w,al,n,addr,_⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | addr | addr
    · exact located (k := k) (d := d) (t := t) (w := w) (al := al) (n := n) h addr
    · exact True.intro
    · rfl
    · change (env k d t).alloc = some l at addr
      rw [alloc_eq h] at addr
      cases addr
      rfl
    · cases addr

  obtain ⟨units,pre,sync,post,shape,main,left,right⟩ :=
    Warp.instr_fp (env := e) (show e.pair = none from no_pair h) (eq.trans step)
  have beside {sy la : Bool} {a : Access Loc Empty .thread}
      (hb : Warp.Beside (Warp.Placed e i) e s (i.maskAt e s) sy la (.acc a)) :
      ∀ l ∈ a.fp, Channel l := by
    intro l mem
    rcases hb with p|⟨_,_,p,_⟩
    · exact place (p _ mem)
    · rw [p] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact True.intro
  refine ⟨fun st hs a ha => ?_,fun us hu a ha _ hl => place (units us hu a ha _ hl)⟩
  rw [shape] at hs
  rcases List.mem_append.mp hs with h1|h1
  · rcases List.mem_append.mp h1 with h2|h2
    · exact beside (left st h2 _ ha)
    rcases main with rfl|⟨_,_,_,rfl⟩
    · cases h2
    simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at h2
    rcases h2 with rfl|rfl <;> simp [meetEv] at ha <;> subst ha <;>
      change ∀ l ∈ [Loc.meet _ _ _ _], Channel l <;> simp [Channel]
  · exact beside (right st h1 _ ha)

theorem resources (h : Setup k d) (hn : Next (env k d t) s r z) : Resources r := by
  have valid {s' : State} {r : Rec} {z : State}
      (hv : Valid (env k d t) s' r z) : Resources r := by
    obtain ⟨g,i,hl,_⟩ := Warp.stepFacts hv
    obtain ⟨len,ht⟩ := line_at h hl
    have ok := lines_mine len
    have no := no_setmaxnreg len
    rw [ht] at ok no
    unfold Valid at hv
    rw [hl] at hv
    rcases post_of_step hv with ⟨_,told,pick,hs⟩|⟨_,rfl,rfl⟩
    · exact resources_instr h (Bool.and_eq_true_iff.mp ok).1 no hs
    · exact .nil
  rcases hn with hn|hn
  · exact valid hn
  cases hn with
  | error => exact Resources.nil.fail
  | @unset _ _ _ _ _ _ _ _ _ does _ => exact (valid does).fail

end Lachesis.SparseAttention.Shield
#print axioms Lachesis.SparseAttention.Shield.resources
