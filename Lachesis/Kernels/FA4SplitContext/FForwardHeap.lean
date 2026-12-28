import Kernels.FA4SplitContext.FGlobalValue
import Kernels.FA4SplitContext.MapProtectGlobal

/-! # Forward heap updates preserve the kind of value read -/
namespace Lachesis.FA4SplitContext.Numeric
open Front Exec Flow Tile
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {w : H.E} {l : Loc} {q k o n : Nat} {x : Buffer}

theorem atom_link (ht : t.1.val = 1) {sem op vs wid dest v}
    (ev : H.X.ev w = .own t (t,q) k (.acc ⟨(arrayBytes c p.ℓ x o n).map (some 1,·),
      .rmw sem (.atom op vs wid) dest v⟩)) (fit : o+n ≤ c.bytes x) : Link H w := by
  intro obj
  refine ⟨w,.inl rfl,by rw [Exec.Reads,acc?,ev]; rfl,?_,?_⟩
  · rw [wv,acc?,ev] at obj
    rw [rv,acc?,ev]
    cases v <;> try rfl
    all_goals cases obj
  intro y hit
  have fp := H.array_fp (x:=x) (o:=o) (n:=n) (e:=w) (t:=t)
    (q:=(t,q)) (k:=k) (op:=.rmw sem (.atom op vs wid) dest v) fit (by rw [ht]; exact ev)
  rw [In,fp] at hit
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp hj
  obtain ⟨_,_,_,_,eq⟩ := KLaunch.allocLoc_heap (H.array_loc x (o+j) (by omega))
  rw [eq]
  exact .heap _ _

set_option maxHeartbeats 1200000 in
theorem heap_link (F : Frame H) (ht : t.1.val = 1) (who : H.X.thOf w = some t)
    (wr : H.X.Writes w) (hit : H.X.In w (none,l)) : Link H w := by
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at who
  | unit j d =>
    obtain ⟨u,_,_,_,_,_,issue⟩ := H.issuer ev
    have same : u=t := by simpa [thOf,ev,issue] using who
    subst u
    exact (unit_not_global H ht ev issue wr hit (by rw [H.graph.space]; rfl)).elim
  | own u rec k y =>
    have same : u=t := by simpa [thOf,ev] using who
    subst u
    obtain ⟨j,b,s,r,z,d,rfl,rfl,hr,seed,kn,path,step,line,good⟩ := heap_step H F ht ev wr hit
    simp only [Effect.permitted,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq,
      Nat.ble_eq,Bool.not_eq_true'] at good
    rcases good with (site|⟨⟨lo,hi⟩,map⟩)|⟨⟨lo,hi⟩,corr⟩
    · have warp := (atDispatch ht path seed kn).1 (by omega) (by omega)
      have code : lineAt s.pc = (none,W15.Check.addTicket) := by rw [site]; rfl
      rw [code] at line
      obtain ⟨v,lane,rfl,rfl⟩ := W15.ticketEvent ht warp path seed kn site line hr step ev
      exact atom_link ht (x:=.counter) (o:=0) (n:=4) ev le_rfl
    · cases eq : lineAt s.pc with
      | mk g op =>
        rw [eq] at map line
        obtain ⟨_,eqd,raw⟩ := MapProtect.event H ht path seed kn lo hi line map step hr ev wr
        cases eqd
        rcases raw with ⟨_,_,_,_,rfl⟩|⟨_,_,v,rfl⟩
        · intro obj
          rw [wv,acc?,ev] at obj
          cases obj
        refine atom_link ht (x:=.maps) (o:=128*t.2.1.val+0) (n:=128) ev ?_
        change _ ≤ 128*c.slots
        have := (map_slot H ht).1
        omega
    cases eq : lineAt s.pc with
    | mk g op =>
      rw [eq] at corr line
      change Corr.clean op = false at corr
      unfold Corr.clean at corr
      split at corr
      · obtain ⟨i,_,same,at_⟩ := H.own ev
        obtain rfl : i = j := by cases same; rfl
        rw [ownAt,hr,Option.bind_some] at at_
        obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp at_
        obtain ⟨v,eq⟩ := stored line step
          (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
        cases d
        cases eq
        intro obj
        rw [wv,acc?,ev] at obj
        cases obj
      contradiction

end Lachesis.FA4SplitContext.Numeric
#print axioms Lachesis.FA4SplitContext.Numeric.heap_link
