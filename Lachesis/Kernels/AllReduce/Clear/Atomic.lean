import Kernels.AllReduce.Push.Guard

/-! # One signed minimum

Even with a bad reply to a turn load, a clear is guarded. The guard puts its four bytes inside one of the rank's buffers. Misalignment can only give a failure. -/

namespace Lachesis.AllReduce.Clear
open Front Lachesis.Flow

def erase (κ r o : Nat) (v : Val) : Record :=
  ⟨[[.acc ⟨heapBytes κ r o 4,
    .rmw (.strong (.relaxed,.relaxed) .sys) (.atom (.alu (.min 32 true)) [2^31] 4)
      (some .ret) v⟩]],[]⟩

def atomic (κ r b o : Nat) (v : Val) : Record :=
  if (b+o)%4 = 0 then erase κ r o v else .fail ⟨[],[]⟩

variable {S : Launches} {C : Calls} {t : S.Thread}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)}
    {i j pc d : Nat} {b : Regs} {rs : Actions} {src a : Src Reg}
    {r base len off : Nat}

theorem minimum (H : History S C) (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (g : Region S.launches[t.1] r r base len) (ho : off+4 ≤ len)
    (p : T.Walk i j pc 0 b rs) (hp : Nat.blt pc Site.pushEnd = true)
    (hc : text.line pc = (none,.atom (.strong (.relaxed,.relaxed) .sys) (.sp .global)
      4 (.alu (.min 32 true)) d a [src]))
    (ha : opd 0 b a = some (base+off)) (hv : opd 0 b src = some (2^31)) :
    ∃ y v, T.Walk i (j+1) (pc+1) 0 ((d,y)::b) (rs ++ [(j,atomic t.1.val r base off v)]) := by
  unfold atomic
  by_cases al : (base+off)%4 = 0
  · simp only [al,↓reduceIte]
    have mem := H.bytes_heap t (.inl rfl) g (by decide : 0 < 4) al ho
    have step (u : Told) (c : Pick) :
        Instr.step (S.prog.env t) (T.state j) u c (.atom (.strong (.relaxed,.relaxed) .sys)
          (.sp .global) 4 (.alu (.min 32 true)) d a [src]) =
          some (erase t.1.val r off (u.own 0), ((T.state j).set d (reply u c 0)).adv) := by
      rw [Instr.step,p.here.kn.opd h ha]
      simp only [Option.bind_eq_bind,Option.bind_some,mem,List.mapM_cons,List.mapM_nil,p.here.kn.opd h hv]
      rfl
    obtain ⟨u,c,hs⟩ := T.took (p.here.fetch h hp hc) ⟨.all,.all,_,_,step _ _⟩
    obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
    exact ⟨_,_,p.path.act (p.live h hp) hr,by rw [hz]; exact (p.here.set _ _).next⟩
  · have mem : (S.prog.env t).bytes (.sp .global) 4 4 (base+off) = none := by
      rw [Env.bytes,H.misaligned t al]
      rfl
    obtain ⟨c,hr,hz⟩ := Poll.broken p h hp hc (by
      intro s kn u c
      rw [Instr.step,kn.opd h ha]
      simp only [Option.bind_eq_bind,Option.bind_some,mem,Option.bind_none])
    simp only [ite_eq_right al]
    refine ⟨c.num 0,.num 0,p.path.act (p.live h hp) hr,?_⟩
    rw [hz]
    refine ⟨p.here.next.pc,p.here.mt,?_,trivial⟩
    intro k z hk
    change (if k ∈ [d] then some (c.num ([d].idxOf k)) else (T.state j).regs k) = _
    by_cases eq : k = d
    · subst k
      simp only [List.lookup_cons_self,Option.some.injEq] at hk
      simp [hk]
    · simp only [List.lookup_cons,show (k == d) = false by simpa] at hk
      rw [ite_eq_right (by simpa)]
      exact p.here.kn hk

end Lachesis.AllReduce.Clear
