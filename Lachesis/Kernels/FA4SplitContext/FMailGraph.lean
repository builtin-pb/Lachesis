import Kernels.FA4SplitContext.FVerified
import Kernels.FA4SplitContext.MapProtectOrigin

/-! # From a mailbox byte in the execution back to a forward instruction -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {e : H.E} {x j : Nat}
  {l : Location}

def MailAccess (H : History c S p f a) (x : Nat) (e : H.E) :=
  H.X.Writes e ∨ ∃ empty, ∀ b, H.X.In e b ↔ b ∈ shared x (W15.offset empty) 8

private theorem no_unit (F : Frame H) (use : MailAccess H x e)
    (lo : 2368 ≤ j) (hi : j < 2400)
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
  obtain ⟨pc,ok⟩ := verified F ht issue hr
  obtain ⟨away,wide⟩ := ok.unit st at_ y mem
  rcases use with wr|⟨empty,word⟩
  · simp only [Writes,acc?,he,Option.any_some] at wr
    rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR] at wr
    exact away wr _ raw x j lo hi rfl
  simp only [In,fp_unit he,hb.1] at word
  have same : y.fp.map (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte = y.fp := by
    apply Ids.Lone.map
    intro l h
    obtain ⟨n,_,rfl⟩ := W15.shared_byte ((word _).mp h)
    infer_instance
  exact wide ⟨x,empty,fun l => by rw [← word l,same]⟩

theorem mail_access (F : Frame H) (use : MailAccess H x e)
    (lo : 2368 ≤ j) (hi : j < 2400) (ni : ¬H.X.IsInit e)
    (hl : H.X.In e (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j)) :
    ∃ t : S.Thread, ∃ i k pc b, t.1.val = 1 ∧ H.X.ev e = .own t (t,i) k (.acc b) ∧
      Traffic t pc k b ∧
      (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) j) ∈ b.fp := by
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | unit => exact (no_unit F use lo hi hl he).elim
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
      rcases use with wr|⟨empty,word⟩
      · cases y <;> simp [Writes,acc?,he] at wr ⊢
      cases y <;> simp only [Ev.fp,List.not_mem_nil] at raw <;> try contradiction
      · exact ⟨_,rfl⟩
      simp only [In,fp_own he,Ev.fp,List.map_singleton,List.mem_singleton] at word
      have hit (n : Nat) (hn : n < 8) := (word _).mpr
        (List.mem_map.mpr ⟨n,List.mem_range.mpr hn,rfl⟩)
      have bad := (hit 0 (by decide)).trans (hit 1 (by decide)).symm
      simp at bad
    obtain ⟨b,rfl⟩ := acc
    obtain ⟨pc,ok⟩ := verified F ht he hr
    exact ⟨_,_,_,_,_,ht,rfl,ok.own hs _ (List.mem_of_getElem? hj),raw⟩

end Lachesis.FA4SplitContext.Tile
