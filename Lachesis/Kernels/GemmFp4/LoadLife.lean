import Kernels.GemmFp4.UnitLocal

/-! # The signal following the last byte of a load -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j k q : Nat} {r r' : StepOut Loc}

  {l : Loc} {b : Access Loc E .unit} {z : Access Loc Nat .unit} {s v : Flow.State}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

include a h hr hx ad named inj done cover
theorem load_life {inst : Instr Nat} (ev : X.ev e = .unit g b) (mem : X.In e l)
    (d : Did runs t p m r) (ng : name g = .own t m 0 i)
    (hit : (r.unit[i]?).bind (·[j]?) = some z) (eq : b.fp = z.fp)
    (data : X.obj e = false) (one : ¬(X.Reads e ∧ X.Writes e))
    (mv : moves z.op) (inside : ¬Outside l)
    (gives : Gives t p inst) (run : Flow.Took ((ℓ.prog text.program).env t) s inst r v) :
    X.InLifetime (X.home l) e := by
  obtain ⟨us,hu,at_⟩ := Option.bind_eq_some_iff.mp hit
  have visit := List.mem_of_getElem? at_
  have loc : l ∈ z.fp := by simpa [Exec.In,fp,ev,eq] using mem
  cases gives with
  | arrive real due names pay told =>
    obtain ⟨_,rfl⟩ := arrival_record (h.mbar names real.off.1 real.off.2) told.2 run
    simp at hu
  | commit all =>
    obtain ⟨w,n,x,real,_,_,rfl,_⟩ := all 0 (by decide)
    obtain ⟨_,_,rfl⟩ := h.commit_record real.off.1 real.off.2 run
    have list := List.mem_of_getElem? hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at list
    rcases list with rfl|rfl <;> cases List.mem_singleton.mp visit <;> contradiction
  | @load k n dst a' total tileMap tile f cast hk big pay brings into placed box =>
    obtain ⟨ls,ld,lf,x,y,rfl,hs,dest,_⟩ := h.box_record hk into placed box run
    have i1 : i < 1 := (List.getElem?_eq_some_iff.mp hu).1
    obtain rfl : i = 0 := by omega
    obtain rfl := (Option.some.inj hu).symm
    have here : l.home = t.1.val := by
      have onDisk : l ∈ ld ++ lf := by
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at visit
        rcases visit with (rfl|rfl|rfl)|rest
        · obtain ⟨_,_,_,at_⟩ := hs _ loc
          obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap at_
          exact (inside trivial).elim
        · exact List.mem_append_left _ loc
        · contradiction
        split at rest
        · contradiction
        cases List.mem_singleton.mp rest
        exact List.mem_append_right _ loc
      obtain ⟨_,_,rfl⟩ := (dest l).mp onDisk
      rfl
    have real : Word.Real ℓ (.full t.1.val k) := ⟨big,hk⟩
    have due := (brings_due (u := t.1.val) (g := k) brings).1
    obtain ⟨sg,g',ns,ng',issue,sig⟩ := d.signal named cover (op := .bulkMb) (i := 0) (j := 2)
      (ls := bytes t.1.val (full' k) 8) (upd := .mb 0 (-(total : Int))) (val := y) rfl rfl
    have same := inj (ng'.trans ng.symm)
    subst g'
    have issued : X.issueOf e = some g := by rw [issueOf,ev]
    have comp : X.CompletedBy e sg := ⟨data,.inl ⟨⟨g,issued,by rw [issueOf,sig]⟩,by rw [obj,acc?,sig];rfl⟩⟩
    rw [location_home hx]
    obtain ⟨w,exit,home,path⟩ := paid_exit a h hr hx ad named inj done (d.arr (X := X) (name := name) real due pay ns)
    exact ⟨d.started a h hr hx ad (pay.late due) issue issued (by rw [here]; rfl),w,exit,home.trans here.symm,.inr ((completed comp one).trans path)⟩

end Lachesis.GemmFp4
