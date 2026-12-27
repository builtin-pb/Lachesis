import Kernels.SparseAttention.Points

/-! # The shuffle and election replies used for routing

All masks here are full. A lane at a given meeting contributes even
when its own meeting does not return. -/

namespace Lachesis.SparseAttention.History
open Front Flow Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j m pc x y p v : Nat} {r : Rec} {b : Regs} {a : Src Nat}

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem shuffle_at (hr : (H.runs t)[i]? = some r)
    (hs : At (fun _ => True) (H.st t i) pc m b)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .shfl .idx x p a (.imm 0) (.imm 31) (.imm full)))
    (ha : opd 0 b a = some v) :
    ∃ u : Told, r = Tree.meetRecord t m pc (v % 2^32) false true [] (u.ins 0).isSome u ∧
      (r.fails = false → ∀ o, u.ins 0 = some o →
       At (fun _ => True) (H.st t (i+1)) (pc+1) (m+1) ((p,1)::(x,o.arg)::b)) := by
  let s := H.st t i
  let e := env k d t
  let op : Instr Reg := .shfl .idx x p a (.imm 0) (.imm 31) (.imm full)
  have T := H.setup.ofText t
  have step (u : Told) (w : Pick) : Instr.step e s u w op =
      meetStep e s op (v%2^32) false u w []
        ((u.ins 0).map fun o => (s.set x o.arg).set p 1) true := by
    have src : shflSrc .idx (ln t) 0 31 = (0,true) := by simp [shflSrc]
    simp only [e,s,op,Instr.step,hs.kn.opd T ha,
      show (H.st t i).val (env k d t) (.imm 0) = some 0 from rfl,
      show (H.st t i).val (env k d t) (.imm 31) = some 31 from rfl,
      show (env k d t).lane.val = ln t from rfl,src,Option.bind_eq_bind,Option.bind_some]
    rfl
  have fetch := hs.fetch T hp hc
  rcases (H.st_tape t).next hr with hv | hf
  · obtain ⟨u,w,ht⟩ := took fetch rfl hv
    rw [step] at ht
    obtain ⟨h,hz⟩ := Walk.meet_result H.setup hs rfl rfl ht
    rw [Option.isSome_map] at h
    refine ⟨u,h,?_⟩
    intro pass o ho
    obtain ⟨z,he,eq⟩ := hz pass
    rw [ho,Option.map_some] at he
    cases he
    rw [eq]
    have next := ((hs.set x o.arg).set p 1).next
    exact ⟨next.pc,rfl,next.kn,trivial⟩
  · have can : Can e s op := by
      refine ⟨.all,.all,?_⟩
      rw [step]
      exact Walk.meet_can rfl rfl
    obtain ⟨_,_,hv⟩ := can.valid fetch rfl
    exact (hf.noStep.2 _ _ hv).elim

theorem Point.shflOffers {f : Thread k → Nat}
    {bs : Thread k → Regs}
    (point : ∀ u : Thread k, wp u = wp t → H.Point u i pc m (bs u))
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .shfl .idx x p a (.imm 0) (.imm 31) (.imm full)))
    (ha : ∀ u, opd 0 (bs u) a = some (f u))
    (eq : ∀ u, wp u = wp t → f u % 2^32 = y) :
    H.PastOffers t m (fun _ o => o = ⟨pc,y⟩) := by
  intro u j r o ins hr hx past
  obtain ⟨_,he⟩ := H.count hr hx
  obtain ⟨hc',hw,_,_⟩ := Loc.meet.inj he
  have hit {r'} (h : (H.runs u)[i]? = some r')
      (hs : At (fun _ => True) (H.st u i) pc m (bs u)) :
      ∃ l o ins, MeetR r' l o ins := by
    obtain ⟨w,rfl,-⟩ := shuffle_at h hs hp hc (ha u)
    exact ⟨_,_,_,0,0,Tree.meetRecord_offer ..⟩
  obtain ⟨rfl,hs⟩ := (point u hw.symm).at_offer hr hx past hit
  obtain ⟨w,rfl,-⟩ := shuffle_at hr hs hp hc (ha u)
  rw [hc',hw] at hx
  rw [← eq u hw.symm]
  exact H.same_offer hr hx ⟨0,0,Tree.meetRecord_offer ..⟩

theorem shuffle_done (off : H.PastOffers t m (fun _ o => o = ⟨pc,y⟩))
    (hr : (H.runs t)[i]? = some r) (here : H.Here t i)
    (hs : At (fun _ => True) (H.st t i) pc m b)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .shfl .idx x p a (.imm 0) (.imm 31) (.imm full)))
    (ha : opd 0 b a = some v) :
    At (fun _ => True) (H.st t (i+1)) (pc+1) (m+1) ((p,1)::(x,y)::b) := by
  obtain ⟨u,rfl,h⟩ := shuffle_at hr hs hp hc ha
  obtain ⟨site,_,all⟩ := off.record (pre := []) (arg := v%2^32) (ord := false)
    (tail := []) (ok := true) (present := (u.ins 0).isSome) (v := u) (pc := pc) hr rfl here
    (fun _ _ e => congrArg Offer.site e) (fun _ => rfl) id
  obtain ⟨o,ho,rfl⟩ := all 0
  refine h ?_ _ ho
  unfold Tree.meetRecord
  rw [site,ho]; rfl

theorem Point.shfl (h : H.Point t i pc m b) (off : H.PastOffers t m (fun _ o => o = ⟨pc,y⟩))
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .shfl .idx x p a (.imm 0) (.imm 31) (.imm full)))
    (ha : opd 0 b a = some v) :
    H.Point t (i+1) (pc+1) (m+1) ((p,1)::(x,y)::b) :=
  h.next (by omega) (fun hr hs here => shuffle_done off hr here hs hp hc ha)
    (fun _ _ _ => Nat.lt_succ_self _)

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.Point.shfl
