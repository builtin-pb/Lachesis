import Kernels.FA4SplitContext.MapProtectGlobal

/-! # Global writes of forward have allocation addresses -/
namespace Lachesis.FA4SplitContext
open Front Flow Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {l : Location} {w : H.E}

namespace Tile.Effect
variable {s z : State} {r : Record} {e : Env Reg Location} {b : Access Location Empty .thread}
  {g : Guard Reg} {op : Instr Reg}

private theorem located (valid : Valid e s r z)
    (line : e.code[s.pc]? = some (g,op))
    (kind : op = W15.Check.addTicket ∨ MapProtect.modifies op)
    (ev : Ev.acc b ∈ r.own.flatten) (hit : l ∈ b.fp) :
    ∃ n, e.locate (.sp .global) 1 n = some l := by
  unfold Valid at valid
  rw [line] at valid
  rcases post_of_step valid with ⟨u,v,_,step⟩ | ⟨_,rfl,_⟩
  swap
  · simp at ev
  rcases kind with rfl|hw
  · simp only [W15.Check.addTicket,Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,ls,hls,_,_,_,_,rfl,_⟩ := step
    simp at ev
    subst b
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (show l ∈ ls from hit)
    exact ⟨_,(Env.bytes_get hls).2 j _ hj⟩
  unfold MapProtect.modifies at hw
  split at hw <;> try contradiction
  all_goals simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  · obtain ⟨_,_,ls,hls,ns,_,rfl,_⟩ := step
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at ev
    obtain ⟨⟨row,d⟩,mem,eq⟩ := List.mem_map.mp ev
    cases eq
    obtain ⟨_,_,_,_,loc⟩ := Env.elems_loc hls (List.of_mem_zip mem).1 hit
    exact ⟨_,loc⟩
  obtain ⟨_,_,ls,hls,_,_,_,_,rfl,_⟩ := step
  simp at ev
  subst b
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (show l ∈ ls from hit)
  exact ⟨_,(Env.bytes_get hls).2 j _ hj⟩

private theorem external_loc (step : Next e s r z)
    (line : e.code[s.pc]? = some (g,op))
    (kind : op = W15.Check.addTicket ∨ MapProtect.modifies op)
    (ev : Ev.acc b ∈ r.own.flatten) (hit : l ∈ b.fp) :
    ∃ n, e.locate (.sp .global) 1 n = some l := by
  rcases step with valid|bad
  · exact located valid line kind ev hit
  cases bad with
  | error => simp [StepOut.fail] at ev
  | @unset _ _ _ _ full _ _ _ _ valid _ =>
    simp [StepOut.fail] at ev
    exact located valid line kind (List.mem_flatten.mpr ev) hit

private theorem permitted_op {pc : Nat} (ok : permitted pc (lineAt pc).2) :
    (lineAt pc).2 = W15.Check.addTicket ∨ MapProtect.modifies (lineAt pc).2 := by
  simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true'] at ok
  rcases ok with (rfl|⟨_,h⟩)|⟨_,h⟩
  · exact .inl rfl
  · exact .inr h
  right
  unfold Corr.clean at h
  split at h
  · rename_i eq; rw [eq]; rfl
  contradiction

theorem heap_tag (ht : t.1.val = 1) (who : H.X.thOf w = some t)
    (wr : H.X.Writes w) (hit : H.X.In w l) (sp : H.X.space l = .global) :
    l.1 = none := by
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at who
  | unit j d =>
    obtain ⟨u,_,_,_,_,_,issue⟩ := H.issuer ev
    obtain rfl : u = t := by simpa [thOf,ev,issue] using who
    exact (unit_not_global H ht ev issue wr hit sp).elim
  | own u q k y =>
    obtain rfl : u = t := by simpa [thOf,ev] using who
    obtain ⟨j,h,rfl,own⟩ := H.own ev
    obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp own
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d,rfl⟩ : ∃ d, y = .acc d := by cases y <;> simp [Writes,acc?,ev] at wr ⊢
    simp only [Writes,acc?,ev,Option.any_some,Warp.writes_mapR] at wr
    rw [In,fp_own ev] at hit
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,run⟩ := H.issued.1 u
    obtain ⟨s,_,_,step,_⟩ := issues_at run hr
    have mem : Ev.acc d ∈ r.own.flatten :=
      List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
    obtain ⟨lt,line,_⟩ := decoded_step H ht step
    rw [H.graph.space] at sp
    have ext := ((placement H ht step).1 d mem).2 wr a ha
    have kind := permitted_op ((sites lt).2.2 (ext.resolve_left (fun h => h sp)))
    obtain ⟨n,loc⟩ := external_loc step line kind mem ha
    rw [History.locate] at loc
    obtain ⟨d,yes,rfl⟩ := Option.map_eq_some_iff.mp loc
    simp only [KLaunch.locate,Vars.locateIn,H.global_none] at yes
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap yes
    rw [Launches.byte_heap (List.getElem?_eq_getElem u.1.isLt)]

end Tile.Effect
end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.Tile.Effect.heap_tag
