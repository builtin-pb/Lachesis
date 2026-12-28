import Kernels.GemmFp4.Owned

/-! # Direct accesses during a Tensor Memory allocation and release -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

private theorem cells_nonempty {env : Env Reg Loc} {ss : List (Side Loc)} {a : Nat} {lists : List (List Loc)}
    (pair : ss ≠ []) (cs : ss.mapM (fun c => (env.span a tmemLanes (unitCols * 16)).bind fun row => row.mapM c.tm) = some lists) :
    lists.flatten ≠ [] := by
  cases ss with
  | nil => contradiction
  | cons hd tl =>
    rw [List.mapM_cons] at cs
    obtain ⟨ls,hl,rest⟩ := Option.bind_eq_some_iff.mp cs
    obtain ⟨data,span,map⟩ := Option.bind_eq_some_iff.mp hl
    have nonzero : ls ≠ [] := by
      intro eq
      have len := (Front.mapM_getElem? map).1
      rw [eq,List.length_nil,(Front.mapM_getElem? span).1] at len
      have large : (List.range tmemLanes).flatMap (fun r => (List.range (unitCols*16)).map (tmemAt a r)) ≠ [] := by
        intro nope
        have mem : tmemAt a 0 0 ∈ (List.range tmemLanes).flatMap (fun r => (List.range (unitCols*16)).map (tmemAt a r)) :=
          List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by decide),List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩⟩
        rw [nope] at mem; contradiction
      exact large (List.length_eq_zero_iff.mp len.symm)
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [nonzero]

theorem take_owned (h : Contract ℓ text.program) (zero : kind t = 0)
    (run : Took Eₜ s (callAt t grantAt (data s)) r z) (ok : r.fails = false) : Owned 646 t.1.val r := by
  obtain ⟨told,key,b,cs,late,mapped,other,fit,eq⟩ := (take_record h zero run).2 (.inl ok)
  have base {n : Nat} : Own 646 t.1.val (bytes t.1 hand 4) (.write .weak n) :=
    .data (hand_direct (wr := true) rfl) rfl
  have grant (lead : t.2.val = 0) (even : rank t ≠ 1) : Own 646 t.1.val cs (.rmw .weak (.alloc b 16) none (told.own 4)) := by
    obtain ⟨ss,ls,hs,hl,rfl⟩ := mapped lead (by have := rank_lt t; omega)
    exact .cells other (cells_nonempty (by cases Option.some.inj ((h.sides t).symm.trans hs); simp) hl) (.inl ⟨_,_,rfl⟩) (by decide)
  rw [Owned,eq]
  by_cases lead : t.2.val = 0
  swap
  · simp [syncEvs,meetEv,lead,env_meet]
    exact ⟨.sync trivial,.sync trivial,.sync trivial⟩
  by_cases odd : rank t = 1
  · simp [lead,odd,syncEvs,meetEv,env_meet]
    repeat' first | apply And.intro | exact .sync trivial | exact base | exact .hand (fun _ => ⟨_,_,_,rfl⟩) | exact .hand nofun
  cases late <;> simp [lead,odd,syncEvs,meetEv,env_meet]
  all_goals repeat' first | apply And.intro | exact .sync trivial | exact base | exact grant lead odd | exact .pool rfl nofun | exact .hand (fun _ => ⟨_,_,_,rfl⟩) | exact .hand nofun

theorem leave_owned (h : Contract ℓ text.program) (zero : kind t = 0) {pc : Nat}
    (site : pc = 875 ∨ pc = 888)
    (run : Took Eₜ s (callAt t (farewell t pc) (data s)) r z) (ok : r.fails = false) : Owned pc t.1.val r := by
  obtain ⟨told,key,x,y,blk,rest,last,_,eq⟩ := (leave_record h zero site run).2 (.inl ok)
  have extra : ∀ b : Access Loc Empty .thread, Ev.acc b ∈ rest → Own pc t.1.val b.fp b.op := by
    intro b mem
    rcases last with rfl | ⟨_,w,rfl⟩
    · contradiction
    cases List.mem_singleton.mp mem
    refine .cells ?_ ?_ (.inr ⟨_,_,rfl⟩) (by rcases site with rfl|rfl <;> decide)
    · intro l hl
      obtain ⟨_,_,_,_,eq⟩ := mem_rectangle.mp hl
      exact ⟨_,_,_,eq⟩
    intro empty
    have mem' : Loc.cell t.1 0 0 ∈ rectangle t.1 0 128 512 :=
      mem_rectangle.mpr ⟨0,by decide,0,by decide,rfl⟩
    change rectangle t.1 0 128 512 = [] at empty
    rw [empty] at mem'
    contradiction
  have op : (leaveOp pc (rank t)).obj := by rcases site with rfl|rfl <;> rfl
  have query : (leaveTest pc (1-rank t)).obj := by rcases site with rfl|rfl <;> rfl
  rw [Owned,eq]
  cases blk <;> by_cases lead : t.2.val = 0 <;> simp [lead,syncEvs,meetEv,env_meet]
  all_goals repeat' first | apply And.intro | exact .sync trivial | exact extra | exact .pool op nofun | exact .pool query (fun _ => ⟨_,_,_,rfl⟩)

end Lachesis.GemmFp4
