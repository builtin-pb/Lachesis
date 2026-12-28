import Kernels.FA4SplitContext.CorrWriterStep
import Kernels.FA4SplitContext.CorrSoftPC
import Kernels.FA4SplitContext.CorrWarp
import Kernels.FA4SplitContext.StreamSource

/-! # Origin of each data array write

The ordinary shared stores are assigned to their warp groups.
Asynchronous writes cannot touch statistics. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Exec Tile
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {e : H.E} {x j : Nat}

theorem writers (F : Frame H) (ht : t.1.val = 1) {d : H.E} {i k : Nat}
    {r : Record} {y : Ev Location} (ev : H.X.ev d = .own t (t,i) k y)
    (hr : (H.runs t)[i]? = some r) :
    ∃ pc, Output.Writers t pc r ∧
      (2165 ≤ pc → pc < 3318 → t.2.2.val < 256) ∧
      (3321 ≤ pc → pc < 5307 → t.2.2.val/128 = 2) := by
  by_cases quiet : Seed.Quiet r
  · refine ⟨0,⟨?_,by simp [quiet.1]⟩,by omega,by omega⟩
    intro st hst a ha _ x j _ hit
    rcases quiet.2 st hst _ ha _ hit with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;>
      simp [Output.atByte] at eq
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr quiet
  exact ⟨s.pc,(Output.check H ht).route ht pc kn run next,
    atSoft ht run pc kn,atCorrection ht run pc kn⟩

theorem output_owner (F : Frame H) (yes : Output.used j) (wr : H.X.Writes e)
    (ni : ¬H.X.IsInit e) (hl : H.X.In e (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j)) :
    (∃ t : S.Thread, ∃ i k fp v, t.1.val=1 ∧ t.2.1.val=x ∧
      ((j<2368 ∧ t.2.2.val < 256) ∨ (2432 ≤ j ∧ t.2.2.val/128=2)) ∧
      H.X.ev e = .own t (t,i) k (.acc ⟨fp,.write .weak v⟩)) ∨
    2432 ≤ j ∧ ∃ i b, H.X.ev e = .unit i b := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | own t q k y =>
    have ht := (Option.some.inj (H.owner he hl)).symm
    obtain ⟨i,h,rfl,own⟩ := H.own he
    obtain ⟨r,hr,he'⟩ := Option.bind_eq_some_iff.mp own
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he'
    obtain ⟨b,rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Writes,acc?,he] at wr ⊢
    rw [In,fp_own he] at hl
    have raw := lone.mem.mp hl
    simp only [Writes,acc?,he,Option.any_some,Warp.writes_mapR] at wr
    obtain ⟨pc,P,soft,corr⟩ := writers F ht he hr
    obtain ⟨cta,role,v,op⟩ := P.own st (List.mem_of_getElem? hs) b
        (List.mem_of_getElem? hj) wr yes (x:=x) raw
    obtain ⟨fp,op'⟩ := b
    cases op
    refine .inl ⟨t,i,k,fp,v,ht,cta,?_,rfl⟩
    rcases role with ⟨low,high,lo⟩|⟨low,high,hi⟩
    · exact .inl ⟨lo,soft low high⟩
    exact .inr ⟨hi,corr low high⟩
  | unit i b =>
    obtain ⟨name,inj,_,hn,_⟩ := H.graph
    obtain ⟨u,n,d,j',r,y,_,hr,hy,hi',hb⟩ := Prog.unit_name hn he
    simp only [Access.mk.injEq] at hb
    rw [In,fp_unit he,hb.1] at hl
    have raw := lone.mem.mp hl
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
    have mem := List.mem_of_getElem? hj
    have at_ := List.mem_of_getElem? hs
    have ht : u.1.val = 1 := by
      obtain ⟨q,rfl⟩ := H.raw_record hr
      obtain ⟨y,_,rfl⟩ := Launches.mem_unit
        (List.mem_flatten.mpr ⟨st,at_,mem⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
      obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
      exact Option.some.inj (Prod.mk.inj eq).1
    obtain ⟨w,n',_,z,_,_,issue⟩ := H.issuer he
    obtain ⟨n'',m,eq,em,_⟩ := Prog.own_name hn issue
    have idx := (Prod.mk.inj eq).2
    subst n''
    cases em.symm.trans hi'
    simp only [Writes,acc?,he,Option.any_some] at wr
    rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR] at wr
    obtain ⟨_,P,_⟩ := writers F ht issue hr
    exact .inr ⟨(P.unit st at_ y mem wr yes (x:=x) raw).2,i,b,rfl⟩

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.output_owner
