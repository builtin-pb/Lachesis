import Kernels.GemmFp4.Sums

/-! # All and only the four matrix instruction sites -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Cells
open Flow (Took State)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {nm : E → Name (Thread ℓ) Loc}
  (adm : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs G) (ad : G.Admitted)
  (key : ∀ e, (ℓ.prog text.program).evAt runs (nm e) = some ((G.ev e).mapE nm))
  (inj : Function.Injective nm)
  (total : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, nm e = v)
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b p : Nat} {p' : Spot}
  {e f g g' x y w : E} {o : Nat} {X Y : Access Loc E .unit} {r r' : StepOut Loc}


include adm h hr hx ad in
theorem active_unit {us} (row : (runs t)[m]? = some r) (hit : r.unit[q]? = some us) :
    ∃ p, Did runs t p m r := by
  obtain ⟨_,run⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run run
  have lt := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨pre,end_⟩ := Flow.of_run (x.prior lt.le)
  have len := List.length_take_of_le lt.le
  have ans := (checked_prefix adm h hr.issued (Window.full hx) ad t (List.take_prefix _ _) (len.le.trans lt.le) pre).1
  have v := x.step row
  rw [← end_] at v
  obtain ⟨c,now,at_⟩ := next_slot h adm ans v
  rw [len] at now
  have op : c.op.isSome := by
    cases no : c.op
    · have none' := at_.2
      simp only [no] at none'
      simp [none'.2 _ _ v] at hit
    rfl
  exact ⟨_,row,⟨_,now,op,rfl⟩,_,_,did_call h adm (List.mem_of_getElem? now) op at_ v⟩

include h in
theorem Did.multiplies {dst : Nat} {shape : Nat × Nat} {us}
    (d : Did runs t p' m r) (hit : r.unit[q]? = some us)
    (issue : (r.own[0]?).bind (·[q]?) = some (.issue (.mma dst shape))) :
    p'.pc ∈ sums := by
  obtain ⟨s,z,run⟩ := d.took
  rcases d.unit_line h (List.mem_of_getElem? hit) with pay|work|out|load
  · have call := gives (x := data s) h d.made pay
    generalize callAt t p' (data s) = inst at run call
    cases call with
    | arrive real due names pay told =>
      obtain ⟨_,rfl⟩ := arrival_record (h.mbar names real.off.1 real.off.2) told.2 run
      simp at hit
    | commit all =>
      obtain ⟨w,n,x,real,_,_,rfl,_⟩ := all 0 (by decide)
      obtain ⟨_,_,rfl⟩ := h.commit_record real.off.1 real.off.2 run
      rcases q with _|_|q <;> simp at issue
    | load hi big pay brings into placed box =>
      obtain ⟨_,_,_,_,_,rfl,_⟩ := h.box_record hi into placed box run
      rcases q with _|q <;> simp at issue
  · obtain ⟨_,_,_,eq⟩ := (feeds_iff work).mp d.made
    rcases List.mem_append.mp work with fill|sum
    · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp fill
      rw [eq,fill_call hj] at run
      obtain ⟨own,_,_⟩ := h.copy_list (List.getElem?_eq_some_iff.mp hj).1 run
      rw [own] at issue
      simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_replicate] at issue
      split at issue <;> cases issue
    exact sum
  · obtain ⟨V,_,eq,_⟩ := (Stage.made_out (p := p') (by rw [out];decide)).mp d.made
    rw [eq,out] at d
    obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := d.shipped h
    rcases q with _|q <;> simp [storeRec] at issue
  obtain ⟨low,hi,hk,place⟩ := made_strip load d.made
  rw [place] at run
  have lane := Stage.low_warp h low
  have col : GemmFp4.strip p'.i p'.k < 8 := by unfold GemmFp4.strip; split <;> omega
  obtain ⟨own,_,_⟩ := strip_units col lane run
  rw [own] at issue
  rcases q with _|q <;> simp at issue

include adm h hr hx ad key inj total
/-- Every write of a multiply is a running sum of its block. -/
theorem sums_all {f : E} {dst : Nat} {shape : Nat × Nat} (wr : G.Writes w) (iss : G.Issued w f (.mma dst shape)) :
    ∃ m n q, Chain ℓ text.program G m n q w := by
  cases ev : G.ev w with
  | init | own => simp [Exec.Issued,Exec.issueOf,ev] at iss
  | unit f' X =>
  obtain ⟨iw,kind⟩ := iss
  obtain rfl : f' = f := by simpa [Exec.issueOf,ev] using iw
  obtain ⟨t,m,q,p,r,b,name,row,hit,who,_⟩ := Prog.unit_name key ev
  obtain ⟨us,hu,_⟩ := Option.bind_eq_some_iff.mp hit
  have lt := (List.getElem?_eq_some_iff.mp hu).1
  obtain ⟨s,D⟩ := active_unit adm h hr hx ad row hu
  have raw := key f'
  rw [who,Prog.evAt,ownAt,row,Option.bind_some] at raw
  have is : (r.own[0]?).bind (·[q]?) = some (.issue (.mma dst shape)) := by
    obtain ⟨z,hz,eq⟩ := Option.map_eq_some_iff.mp raw
    rw [hz]
    cases ef : G.ev f' with
    | unit | init => simp [asyncOp,ef] at kind
    | own _ _ _ v =>
      rw [ef] at eq
      cases Event.own.inj eq |>.2.2.2
      cases z <;> simp [asyncOp,ef] at kind
      rw [kind]
  have line := D.multiplies h hu is
  obtain ⟨_,_,_,place⟩ := (feeds_iff (p := s) (List.mem_append_right _ line)).mp D.made
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp line
  rw [place] at D
  have hq : q < 2 := by
    obtain ⟨s,z,run⟩ := D.took
    obtain ⟨_,_,_,few⟩ := sums_line at_
    rw [sum_call at_] at run
    have := (h.multiply_list (Nat.mod_lt _ (by decide)) few (show 464 + 4 * j + 4 ≤ 512 by omega) (show 480 + 8 * j + 8 ≤ 512 by omega) run).2.1
    omega
  obtain ⟨w₁,_,_,nw,_,_,only⟩ := D.writeSum h key inj total at_ hq
  obtain rfl := only _ _ name wr
  exact ⟨_,_,_,chain adm h hr hx ad key inj total D at_ hq nw⟩


end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.sums_all
