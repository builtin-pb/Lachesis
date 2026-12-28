import Kernels.FA4SplitContext.PrepareOwner

/-! # Common addresses of distinct launches

Only allocation bytes lose their launch identifier. Even an
asynchronous unit touches only that launch's other locations.
The stream entry orders both kinds of memory operation. -/

namespace Lachesis.FA4SplitContext.History
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  (H : History c S p f a) {t u : S.Thread} {w d : H.E} {l : Location}

local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host

private theorem maps (t : S.Thread) (x : Loc) :
    ((I).byte (some t.1.val,x)).1 = none ∨ ((I).byte (some t.1.val,x)).1 = some t.1.val := by
  cases x with
  | heap => left; rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)]
  | _ => exact .inr rfl

theorem address_tag (who : H.X.thOf w = some t) (hit : H.X.In w l) :
    l.1 = none ∨ l.1 = some t.1.val := by
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at who
  | own u q k y =>
    obtain rfl : u=t := by simpa [thOf,ev] using who
    obtain ⟨_,_,_,step⟩ := H.own ev
    rw [In,fp_own ev] at hit
    obtain ⟨⟨κ,x⟩,mem,rfl⟩ := List.mem_map.mp hit
    rw [H.raw_owner step mem]
    exact maps u x
  | unit i b =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,n,j,k,r,x,_,hr,hx,hi,hb⟩ := Prog.unit_name hn ev
    obtain ⟨v,_,_,_,_,_,issue⟩ := H.issuer ev
    obtain rfl : v=t := by simpa [thOf,ev,issue] using who
    obtain ⟨_,_,_,name,_⟩ := Prog.own_name hn issue
    obtain rfl : u=v := (Name.own.inj (hi.symm.trans name)).1
    simp only [Access.mk.injEq] at hb
    rw [In,fp_unit ev,hb.1] at hit
    obtain ⟨q,rfl⟩ := H.raw_record hr
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨y,_,rfl⟩ := Launches.mem_unit
      (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩ :
        x ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact maps u v

theorem overlap_global (ne : t.1.val ≠ u.1.val)
    (who : H.X.thOf w = some t) (other : H.X.thOf d = some u)
    (hit : H.X.In w l) (atD : H.X.In d l) : H.X.space l = .global := by
  obtain ⟨κ,x⟩ := l
  have tag : κ = none := by
    rcases H.address_tag who hit with h|h
    · exact h
    rcases H.address_tag other atD with k|k
    · exact k
    exact (ne (Option.some.inj (h.symm.trans k))).elim
  subst κ
  rw [H.graph.space]
  rfl

theorem stream_access (lt : t.1.val < u.1.val)
    (who : H.X.thOf w = some t) (other : H.X.thOf d = some u)
    (mem : H.X.IsMemOp d) (plain : H.X.Plain d) (nt : H.X.proxy d ≠ .tensormap) :
    H.X.Cause w d := by
  have diff : w ≠ d := by
    rintro rfl
    cases Option.some.inj (who.symm.trans other)
    exact lt_irrefl _ lt
  cases ev : H.X.ev d with
  | init => simp [thOf,ev] at other
  | own v q k y =>
    obtain rfl : v=u := by simpa [thOf,ev] using other
    refine H.stream lt who ev ?_ (.inl rfl) plain nt diff
    rintro rfl
    simp [IsMemOp,Reads,Writes,acc?,ev] at mem
  | unit i b =>
    obtain ⟨v,n,r,y,hr,hu,issue⟩ := H.issuer ev
    obtain rfl : v=u := by simpa [thOf,ev,issue] using other
    obtain ⟨z,hz,po⟩ := H.after_entry (Nat.zero_le _ |>.trans_lt lt) issue
      (.inr ⟨n,r,rfl,hr,hu⟩)
    have st : H.X.IsStart z := ⟨_,_,_,hz⟩
    have grid : H.X.AfterGrid w z :=
      ⟨t,who,v,by simp [thOf,hz],.inl ⟨st,H.prereq lt⟩⟩
    exact .inl ((Come.of grid st).later (.inr ⟨i,by simp [issueOf,ev],po⟩) plain nt diff)

end Lachesis.FA4SplitContext.History
#print axioms Lachesis.FA4SplitContext.History.stream_access
