import Kernels.FA4SplitContext.CombineReply
import Kernels.FA4SplitContext.PrepareBarPath

/-! # Isolating barrier zero

Copies name only bytes and issue tokens. A meeting word and a
block barrier cannot be such bytes.
-/

namespace Lachesis.FA4SplitContext
open Front Exec
variable {S : Launches} {call : Call} {A B C : Launched} (H : History call S A B C)
  {t : S.Thread} {i : Nat} {r : Dispatch.Record}

namespace Combine
private theorem cp_away {a b k y p s z} (size : k = 4 ∨ k = 16)
    (h : Instr.step (S.prog.env t) s y p (.cpAsync a b k (.imm k)) = some (r,z)) :
    Dispatch.Bar.Away ⟨r.own,[]⟩ := by
  have hi : k < 2^32 := by omega
  have hn : k ≠ 0 := by omega
  have imm : s.val (S.prog.env t) (.imm k) = some k := rfl
  simp only [Instr.step,imm,Option.bind_eq_bind,Option.bind_some,Nat.mod_eq_of_lt hi,guard,
    le_refl,↓reduceIte,hn,lt_self_iff_false,List.append_nil,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := h
  simp [Dispatch.Bar.Away,Ev.fp]

variable (ht : t.1.val = 2)
include H ht
private theorem valid_bar {s z} (hv : Valid (S.prog.env t) s r z) :
    Dispatch.Bar.Away ⟨r.own,[]⟩ ∨ (∃ pc m y, r = Dispatch.Bar.arrival (S.prog.env t) pc m y) ∧
      ∀ a : TState Reg, a.pc = s.pc → ∃ w b, Valid (S.prog.env t) a w b := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases kind H ht hl with hbar|⟨a,b,k,rfl,sz⟩|rfl|⟨fn,ftz,d,xs,rfl⟩|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Dispatch.Bar.step (S.prog.env t)] at h
        split at h
        · cases h
          refine .inr ⟨⟨_,_,_,rfl⟩,?_⟩
          intro a heq
          unfold Valid
          rw [heq,hl]
          have h := Dispatch.Bar.step (S.prog.env t) a Told.all Pick.all
          split at h <;> exact ⟨_,_,Told.all,Pick.all,h⟩
        · cases h
          exact .inl (by simp [Dispatch.Bar.Away,Dispatch.Bar.failed,Ev.fp,History.meet])
      · exact .inl (cp_away sz h)
      · cases h
        exact .inl (by simp [Dispatch.Bar.Away,Ev.fp])
      · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨_,_,_,_,_,_,rfl,_⟩ := h
        exact .inl (by simp [Dispatch.Bar.Away])
      exact .inl ⟨rfl,(Dispatch.Bar.away other h).2⟩
    · exact .inl (by simp [Dispatch.Bar.Away])
  next => contradiction

theorem bar_shape (hr : (H.runs t)[i]? = some r) :
    Dispatch.Bar.Away ⟨r.own,[]⟩ ∨ ∃ pc m y, r = Dispatch.Bar.arrival (S.prog.env t) pc m y := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨s,z,_,h,_⟩ := issues_at hz hr
  rcases h with h|h
  · exact (valid_bar H ht h).imp_right And.left
  cases h with
  | error => exact .inl (by simp [Dispatch.Bar.Away,StepOut.fail,Ev.fp])
  | unset _ stuck _ hv _ =>
    rcases valid_bar H ht hv with h|⟨_,can⟩
    · exact .inl h.failed
    obtain ⟨w,a,h⟩ := can s rfl
    exact (stuck w a h).elim


omit ht in
theorem barriers : H.Barriers (thirdIndex H) where
  shape {_ _ _} ht hr {_ _ _} _ := bar_shape H ht hr
  units {e a b x} he hl := by
    obtain ⟨u,_,_,_,_,loc⟩ := unit_loc H (l:=.bar x 0) he hl
    rw [History.locate] at loc
    obtain ⟨l,h,eq⟩ := Option.map_eq_some_iff.mp loc
    obtain rfl : l = .bar x 0 := (Prod.mk.inj eq).2
    exact (Realizable.Layout.locate h).not_bar

end Combine
end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Combine.barriers
