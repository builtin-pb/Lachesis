import Kernels.DeepSeekRouter.Cluster.Global
import Kernels.DeepSeekRouter.Isolate

/-! # A store whose address depends on an unconstrained reply

The loose walk continues after a failure to locate this address. Even
then, the failed event cannot alias shared memory. If the index is in
bounds the store has the usual form. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {good : Record → Prop} {T : Track (S.prog.env t) good}
    {i j pc m c : Nat} {b : Regs} {rs : Events}

theorem Segment.anyStore {src addr y w : Nat}
    (q : Segment T i j pc m c b rs) (H : History g S A B) (ht : t.1.val = 1)
    (hp : Nat.blt pc 2228 = true)
    (hc : cluster.line pc = (none,.st .weak (.sp .global) 4 (.disp addr 64 0) [.reg src]))
    (ha : b.lookup addr = some y) (hx : b.lookup src = some w) (hy : y < 2^64) :
    ∃ r, GlobalOrFail (S.prog.env t) r ∧
      (∀ ls, (S.prog.env t).bytes (.sp .global) 4 4 y = some ls → r = writeVec [ls] .weak 4 [w]) ∧
      Segment T i (j+1) (pc+1) m c b (rs ++ [(j,r)]) := by
  have h := text H ht
  have addr' : opd (window t) b (.disp addr 64 0) = some y := by
    simp only [opd,ha]
    exact congrArg some (ofInt_add (by omega) hy)
  have val : vals (window t) b [.reg src] = some [w] := by simp [vals,opd,hx]
  have line := q.here.fetch h hp hc
  cases mem : (S.prog.env t).bytes (.sp .global) 4 4 y with
  | some ls =>
    have lv : (S.prog.env t).elems (.sp .global) 4 1 y = some [ls] := by
      rw [Env.elems_one,mem]; rfl
    refine ⟨_,.inr (.inr ⟨_,_,_,_,_,_,lv,.inl rfl⟩),?_,q.put h hp hc addr' val lv⟩
    intro ls' h'
    cases Option.some.inj h'
    rfl
  | none =>
    have fails : Fails (S.prog.env t) (T.state j) (T.recd j) (T.state (j+1)) := by
      apply (T.next j (q.toWalk.active h hp)).resolve_left
      unfold Valid
      rw [line]
      rintro ⟨u,f,step⟩
      change Instr.step (S.prog.env t) (T.state j) u f
        (.st .weak (.sp .global) 4 (.disp addr 64 0) [.reg src]) = _ at step
      simp only [Instr.step,q.here.kn.opd h addr',Option.bind_eq_bind,Option.bind_some,
        List.length_cons,List.length_nil,Nat.zero_add,Env.elems_one,mem,Option.map_none,
        Option.bind_none,reduceCtorEq] at step
    obtain ⟨eq,hz,same⟩ := fails.of_set line (by
      intro a mem
      simp only [Guard.srcs,List.nil_append,Instr.srcs,List.mem_cons,List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl|rfl
      · rw [q.here.kn.opd h addr']; rfl
      · change ((T.state j).regs src).isSome
        rw [q.here.kn hx]; rfl)
    have adv : T.state (j+1) = (T.state j).adv := by
      have reg : (T.state (j+1)).regs = (T.state j).regs := by
        ext x : 1
        exact same x
      rw [reg] at hz
      exact hz
    refine ⟨_,.inr (.inl rfl),?_,⟨q.path.act (q.toWalk.active h hp) eq,?_⟩,?_⟩
    · intro ls h'
      contradiction
    · rw [adv]; exact q.here.next
    · rw [adv]; exact q.phase

end Lachesis.Router.Cluster
