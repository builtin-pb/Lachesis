import Kernels.FA4SplitContext.CorrLowRoute
import Kernels.FA4SplitContext.SoftOrigin

/-! # Every reader of a low barrier participates in its object history -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Exec Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {e : H.E} {x j o : Nat} {l : Location}

private def allowed {R : Type} {τ : Perf} (q : Op R τ) (o : Nat) : Prop :=
  q.reads → q.obj ∧ (q.writes → o<160 ∨ 176≤o)

private theorem mapped {R B : Type} {τ : Perf} (f : R → B) (q : Op R τ) :
    allowed (q.mapR f) o = allowed q o := by
  cases q <;> try rfl
  case read s v u => cases u <;> rfl

set_option maxHeartbeats 1500000 in
theorem read_kind
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (small : j<272) (rd : H.X.Reads e)
    (hit : H.X.In e (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j)) :
    H.X.obj e ∧ (H.X.Writes e → 160≤j → j<176 →
      ∃ (t : S.Thread) (i : H.E) (k : Nat) (ls : List Location) (v : Val),
        t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val/32=12 ∧
        H.X.ev i = .own t (t,k) 0 (.issue .commit) ∧
        H.X.ev e = .unit i (.signal ls (.mb 1 0) v)) := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
  cases he : H.X.ev e with
  | init => exact (rd.not_init ⟨_,_,he⟩).elim
  | own t q k y =>
    have ht := (Option.some.inj (H.owner he hit)).symm
    obtain ⟨i,h,rfl,own⟩ := H.own he
    obtain ⟨r,hr,he'⟩ := Option.bind_eq_some_iff.mp own
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he'
    obtain ⟨b,rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Exec.Reads,acc?,he] at rd ⊢
    rw [In,fp_own he] at hit
    have raw := lone.mem.mp hit
    have ok := (guard_events F D G R ht he hr).1 _ (List.mem_of_getElem? hs) b
      (List.mem_of_getElem? hj)
    have valid : allowed (b.op.mapR (Empty.elim : Empty → H.E)) j := by
      rw [mapped]
      exact ok x j small raw
    simp only [Writes,obj,Exec.Reads,acc?,he,Option.any_some] at rd ⊢
    refine ⟨(valid rd).1,?_⟩
    intro wr lo hi
    rcases (valid rd).2 wr with h|h <;> omega
  | unit i b =>
    obtain ⟨name,inj,_,hn,_⟩ := H.graph
    obtain ⟨u,n,d,j',r,y,_,hr,hy,hi',hb⟩ := Prog.unit_name hn he
    simp only [Access.mk.injEq] at hb
    rw [In,fp_unit he,hb.1] at hit
    have raw := lone.mem.mp hit
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
    have member := List.mem_of_getElem? hj
    have at_ := List.mem_of_getElem? hs
    have ht : u.1.val = 1 := by
      obtain ⟨q,rfl⟩ := H.raw_record hr
      obtain ⟨y,_,rfl⟩ := Launches.mem_unit
        (List.mem_flatten.mpr ⟨st,at_,member⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
      obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
      exact Option.some.inj (Prod.mk.inj eq).1
    obtain ⟨w,n',_,z,_,_,issue⟩ := H.issuer he
    obtain ⟨n'',m,eq,em,own⟩ := Prog.own_name hn issue
    have idx := (Prod.mk.inj eq).2
    subst n''
    cases em.symm.trans hi'
    rcases (guard_events F D G R ht issue hr).2 with ⟨warp,ok⟩|other
    · obtain ⟨same,shape,v,sig⟩ :=
        ok y (List.mem_flatten.mpr ⟨st,at_,member⟩) x j small raw
      have sig' : b = .signal b.fp (.mb 1 0) v := by
        have op := hb.2
        rw [sig] at op
        obtain ⟨ls,o⟩ := b
        cases o <;> simp [Op.mapR,Access.signal] at op
        rcases op with ⟨rfl,rfl,rfl,rfl⟩
        rfl
      rw [sig'] at he
      rw [ownAt,hr,Option.bind_some,shape] at own
      cases List.mem_singleton.mp (List.mem_of_getElem? own)
      exact ⟨by rw [obj,acc?,he]; rfl,fun _ _ _ => ⟨_,_,_,b.fp,v,ht,same,warp,issue,congrArg (Event.unit i) sig'⟩⟩
    have valid : allowed b.op j := by
      rw [← mapped name,hb.2,mapped]
      exact other st at_ y member x j small raw
    simp only [Writes,obj,Exec.Reads,acc?,he,Option.any_some] at rd ⊢
    refine ⟨(valid rd).1,?_⟩
    intro wr lo hi
    rcases (valid rd).2 wr with h|h <;> omega

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.read_kind
