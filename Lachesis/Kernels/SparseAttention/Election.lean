import Kernels.SparseAttention.Give

/-! # Full-warp election on an issued path -/

namespace Lachesis.SparseAttention.History
open Front Flow Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j m pc x p : Nat} {r : Rec} {b : Regs} {a : Src Nat}

theorem elected_at (hr : (H.runs t)[i]? = some r)
    (hs : At (fun _ => True) (H.st t i) pc m b)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .elect x p a))
    (ha : opd 0 b a = some full) :
    ∃ u : Told, r = Tree.meetRecord t m pc 0 false true [] true u ∧
      (r.fails = false →
       At (fun _ => True) (H.st t (i+1)) (pc+1) (m+1)
        ((p,if elected t then 1 else 0)::(x,k.leader t.1 (wp t) full % 32)::b)) := by
  let s := H.st t i
  let e := env k d t
  let op : Instr Reg := .elect x p a
  let y := k.leader t.1 (wp t) full % 32
  have T := H.setup.ofText t
  have step (u : Told) (w : Pick) : Instr.step e s u w op =
      meetStep e s op 0 false u w []
        (some ((s.set x y).set p (if elected t then 1 else 0))) true := by
    simp only [e,s,op,Instr.step,hs.kn.opd T ha,Option.bind_eq_bind,Option.bind_some,
      show full % 2^32 = full from rfl]
    rw [show (env k d t).elected full = _ from k.env_elected d t.1
      (by have := H.setup.thread t; have := H.setup.nthreads; omega)]
    simp only [Option.bind_some,Fin.ext_iff]
    rfl
  have fetch := hs.fetch T hp hc
  rcases (H.st_tape t).next hr with hv | hf
  · obtain ⟨u,w,ht⟩ := took fetch rfl hv
    rw [step] at ht
    obtain ⟨h,hz⟩ := Walk.meet_result H.setup hs rfl (hs.kn.opd T ha) ht
    refine ⟨u,h,fun pass => ?_⟩
    obtain ⟨z,he,eq⟩ := hz pass
    cases he
    rw [eq]
    have next := ((hs.set x y).set p (if elected t then 1 else 0)).next
    exact ⟨next.pc,rfl,next.kn,trivial⟩
  · have can : Can e s op := by
      refine ⟨.all,.all,?_⟩
      rw [step]
      exact Walk.meet_can rfl (hs.kn.opd T ha)
    obtain ⟨_,_,hv⟩ := can.valid fetch rfl
    exact (hf.noStep.2 _ _ hv).elim

theorem Point.electOffers {bs : Thread k → Regs}
    (point : ∀ u : Thread k, wp u = wp t → H.Point u i pc m (bs u))
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .elect x p a))
    (ha : ∀ u, opd 0 (bs u) a = some full) :
    H.PastOffers t m (fun _ o => o = ⟨pc,0⟩) := by
  intro u j r o ins hr hx past
  obtain ⟨_,he⟩ := H.count hr hx
  obtain ⟨hc',hw,_,_⟩ := Loc.meet.inj he
  obtain ⟨rfl,hs⟩ := (point u hw.symm).at_offer hr hx past (by
    intro s hs hs'
    obtain ⟨w,rfl,-⟩ := elected_at hs hs' hp hc (ha u)
    exact ⟨_,_,_,0,0,Tree.meetRecord_offer ..⟩)
  obtain ⟨w,rfl,-⟩ := elected_at hr hs hp hc (ha u)
  rw [hc',hw] at hx
  exact H.same_offer hr hx ⟨0,0,Tree.meetRecord_offer ..⟩

theorem elected_done (off : H.PastOffers t m (fun _ o => o = ⟨pc,0⟩))
    (hr : (H.runs t)[i]? = some r) (here : H.Here t i)
    (hs : At (fun _ => True) (H.st t i) pc m b)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .elect x p a))
    (ha : opd 0 b a = some full) :
    At (fun _ => True) (H.st t (i+1)) (pc+1) (m+1)
        ((p,if elected t then 1 else 0)::(x,k.leader t.1 (wp t) full % 32)::b) := by
  obtain ⟨u,rfl,h⟩ := elected_at hr hs hp hc ha
  obtain ⟨site,_,_⟩ := off.record (pre := []) (arg := 0) (ord := false)
    (tail := []) (ok := true) (present := true) (v := u) (pc := pc) hr rfl here
    (fun _ _ e => congrArg Offer.site e) (fun _ => rfl) id
  apply h
  rw [Tree.meetRecord,site]; rfl

end Lachesis.SparseAttention.History
