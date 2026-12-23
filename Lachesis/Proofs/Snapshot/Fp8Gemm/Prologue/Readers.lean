import Proofs.Snapshot.Fp8Gemm.Prologue.Publication
import Proofs.Snapshot.Shared.Project.Locality

/-! # Shared object queries come after publication -/
namespace Lachesis.Gemm.Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {m p q r₀ w addr : Nat}
  {win : Nat → Nat → Fin 32}

def pre (i : Instr Nat) : Bool :=
  avoidsShared i || (i matches .ld _ (.sp .param) .. | .mbInit ..)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem onlySeeds : (program.body.take 372).all (fun (_,i) => pre i) := by by_reduction

private theorem notEarly {s z : State} {row : StepOut Loc} {name : String} {off : Nat}
    (step : Issued ((ℓ.prog program).env t) s row z)
    (hit : Touch row (.byte name (some (u.val,none)) off) false) :
    372 ≤ s.pc := by
  by_contra! early
  obtain ⟨g,i,line,_,run⟩ := hit.issued step
  have site : (g,i) ∈ program.body.take 372 :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt early]; exact line)
  have pass : pre i := List.all_eq_true.mp onlySeeds _ site
  unfold pre at pass
  have uses := hit.shared (t := t.2.val) (c := t.1.val) (d := program) run
  rw [uses,Bool.false_or] at pass
  split at pass <;> try contradiction
  · obtain ⟨ch,inst⟩ := run
    have hidden := Warp.noShared (ℓ := ℓ) (t := t.2.val) (c := t.1.val) (d := program)
      (name := name) (home := u.val) (byte := off) (s := s) (s' := z) (r := row) (x := ch)
      (lookup := fun _ _ _ => none) inst
    cases hit with
    | own h m b => exact hidden.1 _ h _ m b
    | unit h m b => exact hidden.2 _ h _ m b
  obtain ⟨⟨⟩,inst⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at inst
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := inst
  rcases hit with ⟨h,m,_,bad⟩ | ⟨h,_⟩
  · cases List.mem_singleton.mp h
    cases List.mem_singleton.mp m
    contradiction
  contradiction

private theorem query {e : E} (obj : G.obj e) (nw : ¬G.Writes e) :
    ∃ t i k ls s d y, G.ev e = .own t i k (.acc ⟨ls,.read s d y⟩) := by
  cases ev : G.ev e with
  | init => simp [Exec.obj,Exec.acc?,ev] at obj
  | unit f a =>
    obtain ⟨ls,o⟩ := a
    cases o <;> simp [Exec.obj,Exec.Writes,Exec.acc?,ev,Op.obj,Op.writes] at obj nw
  | own t i k op =>
    cases op <;> simp [Exec.obj,Exec.acc?,ev] at obj
    rename_i a
    obtain ⟨ls,o⟩ := a
    cases o <;> first | exact ⟨_,_,_,_,_,_,_,rfl⟩ |
      simp [Exec.acc?,Exec.Writes,ev,Op.obj,Op.writes,Op.mapR] at obj nw

theorem read_late {e : E} {name : String} {off : Nat} (v : View h runs G)
    (obj : G.obj e) (nw : ¬ G.Writes e)
    (atByte : G.In e (.byte name (some (u.val,none)) off)) : Uses v u e := by
  obtain ⟨t,i,k,ls,s,d,y,ev⟩ := query obj nw
  obtain ⟨j,l,rfl,na,slot⟩ := Prog.own_name v.index.atName ev
  simp only [ownAt,Option.bind_eq_some_iff] at slot
  obtain ⟨r,row,st,hs,ha⟩ := slot
  simp only [Exec.In,Exec.fp,ev,Ev.fp] at atByte
  have touch : Touch r (.byte name (some (u.val,none)) off) false :=
    .own (List.mem_of_getElem? hs) (List.mem_of_getElem? ha) atByte rfl
  have step := (v.run t).step row
  have same := touch.locality (d := program) h.admits.tiles t.1.isLt step
  exact ⟨t,j,e,k,_,same.symm,by rw [na]; rfl,notEarly step touch,
    ev,.inl (by rw [Exec.tcgen05,ev]),.inl rfl⟩

end Lachesis.Gemm.Prologue
