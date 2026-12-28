import Kernels.FA4SplitContext.MatrixWardCheck
import Kernels.FA4SplitContext.MapProtectOrigin

/-! # The shared handle can only come from the allocator -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {e : H.E} {x j : Nat}

private theorem excluded (lo : 312 ≤ j) (hi : j < 316) :
    keep (1024+j) = false := by
  by_contra h
  have yes : keep (1024+j) := by cases eq : keep (1024+j) <;> simp_all
  simp only [keep,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq] at yes
  omega

private theorem no_unit (F : Frame H) (wr : H.X.Writes e)
    (lo : 312 ≤ j) (hi : j < 316)
    (hl : H.X.In e (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j))
    {i b} (he : H.X.ev e = .unit i b) : False := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨u,i,d,j',r,y,_,hr,hy,hi',hb⟩ := Prog.unit_name hn he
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
  obtain ⟨w,n,_,z,_,_,issue⟩ := H.issuer he
  obtain ⟨n',m,eq,em,_⟩ := Prog.own_name hn issue
  have idx := (Prod.mk.inj eq).2
  subst n'
  cases em.symm.trans hi'
  simp only [Writes,acc?,he,Option.any_some] at wr
  rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR] at wr
  exact (verified F ht issue hr).unit st at_ y mem wr _ raw x j (excluded lo hi) rfl

theorem written (F : Frame H) (wr : H.X.Writes e)
    (lo : 312 ≤ j) (hi : j < 316) (ni : ¬H.X.IsInit e)
    (hl : H.X.In e (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j)) :
    ∃ v, H.X.fp e = shared x 312 4 ∧ H.X.wv e = .num v ∧ v%2^32 = 0 := by
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | unit => exact (no_unit F wr lo hi hl he).elim
  | own t q k y =>
    have ht := (Option.some.inj (H.owner he hl)).symm
    obtain ⟨i,h,rfl,own⟩ := H.own he
    obtain ⟨r,hr,he'⟩ := Option.bind_eq_some_iff.mp own
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he'
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
        (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
    rw [In,fp_own he] at hl
    have raw := lone.mem.mp hl
    have acc : ∃ a, y = .acc a := by
      cases y <;> simp [Writes,acc?,he] at wr ⊢
    obtain ⟨b,rfl⟩ := acc
    simp only [Writes,acc?,he,Option.any_some,Warp.writes_mapR] at wr
    rcases (verified F ht he hr).own st (List.mem_of_getElem? hs) b
      (List.mem_of_getElem? hj) wr with out|⟨v,rfl,zero⟩
    · exact (out _ raw x j (excluded lo hi) rfl).elim
    obtain ⟨_,_,eq⟩ := W15.shared_byte raw
    have hx : x = t.2.1.val := by simp at eq; exact eq.1
    rw [hx]
    exact ⟨v,W15.shared_fp he,by rw [wv,acc?,he]; rfl,zero⟩

end Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.WordGuard.written
