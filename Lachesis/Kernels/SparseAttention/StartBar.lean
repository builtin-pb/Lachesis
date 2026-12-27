import Kernels.SparseAttention.Fork
import Kernels.SparseAttention.Sync

/-! # First CTA rendezvous, before any distributed work -/

namespace Lachesis.SparseAttention.History
open Front Flow Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {i m : Nat} {r : Rec}

def launchTail (t : Thread k) (u : Told) : List (List (Ev Loc)) :=
  barEvs (.bar t.1 0) (0,none) 0 384 1 true (u.own 2) (u.own 3)


private theorem bar_failed {s z : State} {u : Told} {v : Pick}
    (h : Setup k d) (hv : meetStep (env k d t) s (.bar (.imm 0) (.imm 0) .sync)
      0 false u v (launchTail t u) (some s) (ArgOk 0 u.ins) = some (r,z))
    (bad : r.fails = true) : z.pc = 3212 := by
  simp only [meetStep,show (Instr.bar (.imm 0) (.imm 0) (.sync : BarForm Reg)).mask = some (.imm full) from rfl,
    show s.val (env k d t) (.imm full) = some full from rfl, Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hv
  obtain ⟨_,_,rfl,rfl⟩ := hv
  cases e : MeetOk s u.ins && ArgOk 0 u.ins with
  | false => exact h.length t
  | true =>
    rw [e] at bad
    cases bad

theorem start_meeting (hr : (H.runs t)[i]? = some r)
    (hs : At (fun _ => True) (H.st t i) 125 m (common t)) :
    ∃ u : Told, r = Tree.meetRecord t m 125 0 false (ArgOk 0 u.ins) (launchTail t u) true u ∧
      (r.fails = false → At (fun _ => True) (H.st t (i+1)) 126 (m+1) (common t)) ∧
      (r.fails = true → (H.st t (i+1)).pc = 3212) := by
  let s := H.st t i
  let e := env k d t
  let op : Instr Reg := .bar (.imm 0) (.imm 0) .sync
  have T := H.setup.ofText t
  have step (u : Told) (w : Pick) : Instr.step e s u w op =
      meetStep e s op 0 false u w (launchTail t u) (some s) (ArgOk 0 u.ins) := by
    have hsz : e.ctaSize = 384 := by
      change 32 * ((k.nthreads + 31) / 32) = 384
      rw [H.setup.nthreads]
    have hw : weight e = 1 := by unfold weight e; rw [H.setup.peers t]; split <;> rfl
    have hc : e.barCount (0%2^32) true = some 384 := by simp [Env.barCount, hsz]
    change ((s.barId e (.imm 0)).bind fun id => (s.val e (.imm 0)).bind fun cnt =>
      (e.barCount (cnt % 2 ^ 32) true).bind fun c => _) = _
    rw [show s.barId e (.imm 0) = some 0 from rfl, show s.val e (.imm 0) = some 0 from rfl,
      Option.bind_some,Option.bind_some,hc,Option.bind_some,hw]
    simp only [show ((BarForm.sync : BarForm Reg) != BarForm.arrive) = true from rfl,hc,Option.bind_eq_bind,Option.bind_some]
    rfl
  have fetch := hs.fetch T (l := (none,op)) rfl rfl
  rcases (H.st_tape t).next hr with hv | hf
  · obtain ⟨u,v,ht⟩ := took fetch rfl hv
    rw [step] at ht
    obtain ⟨h,hz⟩ := Walk.meet_result H.setup hs rfl rfl ht
    refine ⟨u,h,(fun pass => ?_),bar_failed H.setup ht⟩
    obtain ⟨z,he,eq⟩ := hz pass
    cases he
    rw [eq]
    exact ⟨hs.next.pc,rfl,hs.kn,trivial⟩
  · have can : Can e s op := by
      refine ⟨.all,.all,?_⟩
      rw [step]
      exact Walk.meet_can rfl rfl
    obtain ⟨_,_,hv⟩ := can.valid fetch rfl
    exact (hf.noStep.2 _ _ hv).elim

theorem Point.startOffers
    (point : ∀ u : Thread k, wp u = wp t → ∃ j, H.Point u j 125 m (common u)) :
    H.PastOffers t m (fun _ o => o = ⟨125,0⟩) := by
  intro u j r o ins hr hx past
  obtain ⟨_,he⟩ := H.count hr hx
  obtain ⟨hc,hw,_,_⟩ := Loc.meet.inj he
  obtain ⟨i,hp⟩ := point u hw.symm
  obtain ⟨rfl,hs⟩ := hp.at_offer hr hx past (by
    intro s hr hs
    obtain ⟨w,rfl,-⟩ := start_meeting hr hs
    exact ⟨_,_,_,0,0,Tree.meetRecord_offer ..⟩)
  obtain ⟨w,rfl,-⟩ := start_meeting hr hs
  rw [hc,hw] at hx
  exact H.same_offer hr hx ⟨0,0,Tree.meetRecord_offer ..⟩

theorem Point.start (h : H.Point t i 125 m (common t))
    (off : H.PastOffers t m (fun _ o => o = ⟨125,0⟩)) :
    H.Point t (i+1) 126 (m+1) (common t) := by
  refine h.next (by omega) ?_ (fun _ _ _ => Nat.lt_succ_self _)
  intro r hr hs here
  obtain ⟨u,rfl,hz,-⟩ := start_meeting hr hs
  obtain ⟨site,ok,-⟩ := off.record (pre := []) (pc := 125) (arg := 0) (ord := false)
    (tail := launchTail t u) (ok := ArgOk 0 u.ins) (present := true) (v := u) hr rfl here
    (fun _ _ e => congrArg Offer.site e) (fun heard => arg_agrees heard
      (fun _ _ e => congrArg Offer.arg e)) id
  apply hz
  rw [Tree.meetRecord,site,ok]; rfl

theorem start_simple (H : History k d) (large : 3 ≤ wp t) :
    H.Point t 15 126 3 (common t) :=
  (H.simple large).start (Point.startOffers (fun _ h => ⟨_,H.simple (h.symm ▸ large)⟩))

end Lachesis.SparseAttention.History
