import Kernels.AllReduce.Poll.Lines
import Kernels.AllReduce.Poll.Regs
import Kernels.AllReduce.Poll.Run
import Kernels.AllReduce.Prefix

/-! # Polling, from the first vector load up to the first use of the results -/

namespace Lachesis.AllReduce.Poll
open Front Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} (P : H.Prefix t)
  {start i m : Nat} {b : Regs} {rs : Log}

theorem push (hp : t.1.val % 16 < 8)
    (p : P.toTrack.Walk start i 148 m b rs)
    {v : Nat → Nat}
    (addr : ∀ q < 8, b.lookup (if q = 0 then 127 else 128+q) = some (v q))
    (saved : Regs) (save : Keeps b saved) (safe : ∀ z ∈ saved, z.1 < 136 ∨ 342 ≤ z.1) :
    ∃ j out V, P.toTrack.Walk start j 398 m (pushOutRegs V ++ saved) (rs++out) ∧
      P.toTrack.Path i j out ∧ Result (S.prog.env t) 8 v out V 8 32 ∧ j-i ≤ 250 := by
  let A : Input := ⟨_,_,P.toTrack,_,_,_,push_code,H.push_text t hp,i,m,b,v,p.resume,addr⟩
  obtain ⟨s⟩ := Stage.run A _ le_rfl
  have time : s.j + 148 ≤ i + 398 := s.time
  exact ⟨s.j,s.rs,s.V,p.join (s.walk.keep _ (s.out save safe)),s.walk.path,s.result,by omega⟩

theorem norm (hn : 8 ≤ t.1.val % 16)
    (p : P.toTrack.Walk start i 67 m b rs)
    {v : Nat} (addr : b.lookup 67 = some v)
    (saved : Regs) (save : Keeps b saved) (safe : ∀ z ∈ saved, z.1 < 68 ∨ 94 ≤ z.1) :
    ∃ j out V, P.toTrack.Walk start j 95 m (normOutRegs V ++ saved) (rs++out) ∧
      P.toTrack.Path i j out ∧ Result (S.prog.env t) 1 (fun _ => v) out (fun _ => V) 1 4 ∧
      j-i ≤ 28 := by
  let A : Input := ⟨_,_,P.toTrack,_,_,_,norm_code,H.norm_text t hn,i,m,b,fun _ => v,
    p.resume,fun _ _ => addr⟩
  obtain ⟨s⟩ := Stage.run A _ le_rfl
  have time : s.j + 67 ≤ i + 95 := s.time
  refine ⟨s.j,s.rs,s.V 0,p.join (s.walk.keep _ (s.out save safe)),s.walk.path,
    ⟨s.result.quiet,s.result.actions,?_⟩,by omega⟩
  intro mem loc q hq
  have h : q = 0 := by omega
  subst q
  exact s.result.words loc 0 (show 0 < 1 by decide)

end Lachesis.AllReduce.Poll
#print axioms Lachesis.AllReduce.Poll.push
#print axioms Lachesis.AllReduce.Poll.norm
