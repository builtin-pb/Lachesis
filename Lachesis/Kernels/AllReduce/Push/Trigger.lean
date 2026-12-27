import Kernels.AllReduce.Push.Send
import Kernels.AllReduce.Push.MathNormalize

/-! # Every push lane reaches the launch of dependents

The source load has a fixed position. The sign checks change the number of silent steps before the guarded send. The trigger's position records both branches. -/

namespace Lachesis.AllReduce
open Front Lachesis.Flow

def trigger (i : Nat) (first : Bool) : Actions := [(i,⟨[[.launchDependents first]],[]⟩)]

theorem Track.Walk.trigger {e : Env Reg Location} {good} {T : Track e good}
    {i j pc m N : Nat} {line : Nat → Flow.Line} {s : Regs} {rs : Actions}
    (p : T.Walk i j pc m s rs) (h : OfText e line N 0)
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.launchDependents)) :
    ∃ first, T.Walk i (j+1) (pc+1) m s (rs ++ AllReduce.trigger j first) := by
  obtain ⟨u,c,hs⟩ := T.took (p.here.fetch h hp hc)
    (show Can e (T.state j) .launchDependents from ⟨.all,.all,⟨[[.launchDependents (Pick.all.num 0 != 0)]],[]⟩,
      (T.state j).adv,rfl⟩)
  have eq : some ((⟨[[.launchDependents (c.num 0 != 0)]],[]⟩ : Record), (T.state j).adv) = _ := hs
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨_,p.path.act (p.live h hp) hr.symm,by rw [← hz]; exact p.here.next⟩

namespace Push

def fields (C : Calls) (r n x y u : Nat) (w : Turn) : Regs :=
  (89,896*x+(128*y+u))::(92,896*n)::ready C r n x y u w

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x y u i : Nat}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)} {w : Turn}

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

theorem notified (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hx : x < n) (hn : n ≤ 2048) (hy : y < 7) (hu : u < 128)
    (p : T.Walk i i Site.trigger 0 (ready C r n x y u w) []) :
    ∃ first, T.Walk i (i+7) 99 0 (fields C r n x y u w) (trigger i first) := by
  obtain ⟨f,p⟩ := p.trigger h rfl rfl
  have p := p.alu (ns := [7]) (w := 7) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [x,7,y]) (w := x*7+y) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [x*7+y,128,u]) (w := 896*x+(128*y+u)) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.mod_eq_of_lt (by omega)]; omega)
  have p := p.alu (ns := [n]) (w := n) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [n,7]) (w := n*7) h rfl rfl rfl rfl rfl (by rw [a_mul,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [n*7,128]) (w := 896*n) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mod_eq_of_lt (by omega)]; omega)
  exact ⟨f,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

theorem contribute (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hr : r < 8) (hn : n ≤ 2048) (hx : x < n) (hy : y < 7) (hu : u < 128)
    (p : T.Walk i i 31 0 (ready C r n x y u w) []) :
    ∃ v z, i+13 ≤ z ∧ z ≤ i+45 ∧ T.Walk i (afterSend C (w.shard x r (128*y+u)) z) Site.trigger 0
      (ready C r n x y u w) (shardReads (S := S) t.1 C j r x (128*y+u) i v ++
        send t.1.val C r x (w.shard x r (128*y+u)) z v) := by
  obtain ⟨v,q⟩ := read_shard H hl h hn hx hy hu p
  let b := (39,C.buffer r (x%8))::ready C r n x y u w
  obtain ⟨z,l,bound⟩ := normalize (b' := b) (x := 49) (V := half v) h q.resume (.inl ⟨rfl,rfl⟩)
    (by intro k hk; interval_cases k <;> rfl) (fun _ _ => half_bound _ _) (by
      intro a b' ha
      have small : a < 49 := by
        obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp ha
        have kv : (a,b') ∈ b := by rw [eq]; simp
        have valid : b.all (fun z => decide (z.1 < 49)) = true := rfl
        exact of_decide_eq_true (List.all_eq_true.mp valid (a,b') kv)
      refine ⟨small,?_⟩
      unfold halves
      simp only [List.cons_append,List.nil_append]
      iterate 8 rw [Poll.lookup_ne (by omega)]
      exact ha)
  have sent := transmit (v := v) H hl h hr (by omega) hy hu l.resume
  have all := (q.join l).join sent
  rw [List.append_nil] at all
  exact ⟨v,z,l.path.le,bound,all⟩

end Push
end Lachesis.AllReduce
