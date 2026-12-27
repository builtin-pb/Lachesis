import Kernels.SparseAttention.Quiet
import Kernels.SparseAttention.ShieldAccess

/-! # Even a bad reply to the handle load cannot write a barrier

For these five instructions we need no fact about the word read. The
only possible intervening effects are the handle read itself, a trap,
and relinquishing the permit. -/

namespace Lachesis.SparseAttention.History
open Front Lachesis.Flow Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {r : Rec} {s z : State} {i : Nat}

theorem away_handle (c : Nat) : ∀ l ∈ handle c, Away l := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hj
  refine ⟨by simp [sm],fun b p h => ?_,by simp [sm]⟩
  simp [sm] at h
  omega

theorem rectangle_handle {c a m n : Nat} {op : Op Empty .thread}
        : HandleWrite ⟨rectangle c a m n,op⟩ := by
  intro b o hl
  change sm b o ∈ rectangle c a m n at hl
  obtain ⟨_,_,_,_,e⟩ := mem_rectangle.mp hl
  cases e

set_option maxRecDepth 16000 in
theorem quiet_grant {x : Tree.Item} (hx : x.AtNode 2 (Tree.grant t 118) x.recd) :
    Quiet x.recd := by
  rw [hx.2.2.2.1]
  apply Quiet.meeting
  unfold Tree.allocTail
  split
  · refine ⟨rfl,?_⟩
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
    intro st hs
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · simp [QuietStage,HandleWrite,Away,sm]
    · simp only [QuietStage,List.mem_singleton,forall_eq]
      constructor
      · intro l hl
        obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp hl
        simp [Away,sm]
      · exact rectangle_handle
    · rename_i lead
      simp only [QuietStage,List.mem_singleton,forall_eq]
      refine ⟨away_handle t.1,?_⟩
      intro c o hl _ _ _
      obtain ⟨j,_,eq⟩ := List.mem_map.mp hl
      simp only [sm,Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at eq
      obtain rfl := eq.2.1.1
      exact ⟨_,rfl,(hx.2.2.2.2 lead).1⟩
    · simp [QuietStage,HandleWrite,Away,sm]
    · simp [QuietStage,HandleWrite,Away,sm]
  · exact ⟨rfl,by simp [QuietStage,HandleWrite,Away,sm]⟩

private theorem permit (h : Setup k d) {u : Told} {v : Pick}
    (hv : Instr.step (env k d t) s u v .relinquish = some (r,z)) : Quiet r := by
  have e : Instr.step (env k d t) s u v .relinquish =
      meetStep (env k d t) s .relinquish 0 false u v
        (if (env k d t).leads then
          [[.acc ⟨[.alloc t.1 1], .rmw .weak (.relinquish (env k d t).side) none (u.own 2)⟩]]
          else []) (some s) (ArgOk 0 u.ins) := by
    simp only [Instr.step,Shield.alloc_eq h,tcStep,Env.peerWait,Shield.no_pair h,Shield.sides_eq h,
      Option.isSome_none,Bool.and_false,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
    cases (env k d t).leads <;> simp
  rw [e] at hv
  have hs : At (fun _ => True) s s.pc s.meets [] := ⟨rfl,rfl,by simp [Knows],trivial⟩
  obtain ⟨hr,_⟩ := Walk.meet_result h hs rfl rfl hv
  rw [hr]
  apply Quiet.meeting
  split
  · exact ⟨rfl,by simp [QuietStage,HandleWrite,Away,sm]⟩
  · exact Quiet.empty

private theorem valid (h : Setup k d) (lo : 120 ≤ s.pc) (hi : s.pc < 125)
    (hv : Valid (env k d t) s r z) : Quiet r := by
  have code := h.code t (i := s.pc) (Nat.blt_eq.mpr (by unfold Site.length; omega))
  have key {p : Nat} (e : s.pc = p) {g : Guard Reg} {op : Instr Reg}
      (eq : line p = (g,op)) :
      r = ⟨[],[]⟩ ∨ ∃ u v, Instr.step (env k d t) s u v op = some (r,z) := by
    unfold Valid at hv
    rw [code, e,eq] at hv
    obtain ⟨u,v,hv⟩ := hv
    simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
    obtain ⟨b,_,hv⟩ := hv
    cases b
    · cases hv; exact .inl rfl
    · exact .inr ⟨u,v,hv⟩
  have : s.pc = 120 ∨ s.pc = 121 ∨ s.pc = 122 ∨ s.pc = 123 ∨ s.pc = 124 := by omega
  rcases this with e|e|e|e|e
  all_goals
    obtain rfl|⟨u,v,hv⟩ := key e rfl
    · exact Quiet.empty
  · have he : (env k d t).elems (.sp .shared) 4 1 (adr 229648) = some [handle t.1] := by
      rw [Env.elems_one,h.handleBytes t]; rfl
    simp only [Instr.step,loadStep,
      show s.val (env k d t) (.shared 230672) = some (adr 229648) by
        change some ((env k d t).window+230672) = _
        rw [(h.ofText t).window]; rfl,
      List.length_singleton,he,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hv
    rw [← hv.1]
    exact Quiet.only (away_handle t.1) (by simp [HandleWrite,Op.writes])
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hv
    obtain ⟨_,_,_,_,rfl,_⟩ := hv
    exact Quiet.empty
  · cases hv; exact Quiet.empty
  · cases hv
  · exact permit h hv

theorem permit_next (h : Setup k d) (lo : 120 ≤ s.pc) (hi : s.pc < 125)
    (hn : Next (env k d t) s r z) : Quiet r := by
  rcases hn with hv|hf
  · exact valid h lo hi hv
  cases hf with
  | error => exact Quiet.empty.fail
  | unset _ _ _ hv => exact (valid h (s := _) (by exact lo) (by exact hi) hv).fail

end Lachesis.SparseAttention.History
