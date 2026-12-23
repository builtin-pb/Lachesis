import Proofs.Snapshot.Fp8Gemm.Moves.Level

/-! # Nobody passes a meeting that a stopped lane has not reached

If an event kept in the stall lies past a warp meeting of its lane, every lane of the warp has arrived there, so none
of them is stopped at an earlier wait. This is what a payment by an elected lane says about the lanes that wait beside
it. -/
namespace Lachesis.Project.Stall
open Front Warp Flow

variable {ℓ : KLaunch} {d : KDecoded} {c : Stall (ℓ.prog d)} {x y : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k : Nat}

theorem crossed (hw : ℓ.nthreads % 32 = 0) (I : Index (ℓ.prog d) c.runs c.H c.label) (cta : x.1 = y.1)
    (warp : x.2.val/32 = y.2.val/32) {e : {e // c.D e}} (held : Held c.H y j e) (live : j < (c.runs y).length)
    (ok : plainly d.body) (wait : c.Waiting x k) (quiet : Trace.meeting d.body ((c.tape x).st k).pc = false) :
    c.clock y j ≤ c.clock x k := by
  by_contra! low
  obtain ⟨i,lt,same,out,_,_,atY,msg⟩ := before low live.le
  have le := same.ge
  have step := (c.tape y).step atY
  have clean := (c.tape y).fault_free (show i+1 < (c.runs y).length by omega)
  rw [← same] at msg
  obtain ⟨n,short,sm,v,there⟩ := (arrival_or_fault step msg).resolve_right (by
    rintro ⟨fault,_⟩; rw [clean] at fault; cases fault)
  obtain ⟨pre,_,ord,mt,post,own,_⟩ := meet_word step there (List.mem_singleton_self _)
  have reads : ownAt c.runs y i (pre.length+1) 0 = Option.some (.acc ⟨[.meet y.1 (y.2.val/32) (c.clock y i)],
      .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached ((ℓ.prog d).env y).peers)) mt.2.2⟩) := by
    rw [ownAt,atY,Option.bind_some,own,List.append_assoc,List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left,syncEvs]
    rfl
  obtain ⟨q,hq,_⟩ := held.prior I.part lt reads
  rw [peers hw] at hq
  have cov : Covered c.runs c.H := by
    intro a t i k l sm y k' j' sem n v ha lt there
    exact I.part.earlier ha (by rw [Exec.obj,Exec.acc?,ha]; rfl) (by rw [Exec.Reads,Exec.acc?,ha]; rfl) (.inr ⟨rfl,lt⟩) there
  obtain ⟨_,_,_,a,⟨i',k',_,_,ha,_⟩,_⟩ := joined hw c.run.later I.part.events cov c.admitted hq (u := x)
    (congrArg Fin.val cta) warp
  obtain ⟨n',j',eq,pos,occ⟩ := Prog.own_name I.atName ha
  obtain rfl := (Prod.mk.inj eq).2
  obtain ⟨r,atX,part⟩ := Option.bind_eq_some_iff.mp occ
  have stepX := (c.tape x).step atX
  obtain ⟨pre',z,_,mt',post',own',⟨_,_,number⟩,_⟩ := meet_word stepX part (List.mem_singleton_self _)
  have liveX := (List.getElem?_eq_some_iff.mp atX).1
  obtain ⟨_,g',o',site',facts'⟩ := stepFacts stepX
  have hit : Trace.meeting d.body ((c.tape x).st i').pc := by
    have msg : MeetR r (((ℓ.prog d).env x).meet (c.clock x i')) ⟨((c.tape x).st i').pc,z⟩ mt'.1 :=
      ⟨pre'.length,0,by simp [own',syncEvs,meetEv,clock]⟩
    change d.body[_]? = _ at site'
    simpa [Trace.meeting,site'] using (facts'.meet _ _ _ msg).1
  rcases lt_trichotomy i' k with before|rfl|after
  · have cut := c.at_wait wait
    have tick := cut.ticks (x := ⟨(c.tape x).st,fun _ _ row => .inl ((c.tape x).step row)⟩) rfl ok 0
      (Nat.zero_le _) before
    have one := tick.1
    change c.clock x (i'+1) = c.clock x i' + (Trace.meeting d.body _).toNat at one
    dsimp only at one
    rw [hit] at one
    have := c.mono (show i'+1 ≤ k from before) cut.bound
    change c.clock x i' = _ at number
    simp at one
    omega
  · rw [quiet] at hit; cases hit
  obtain ⟨b,kb,jb,pause,posb⟩ := wait
  obtain ⟨yb,occb,evb⟩ := c.current pause posb
  have hx := c.restricted.own_iff.mp ha
  exact pause.1 (c.events.before c.stuck b a.1 a.2 (c.index.part.events.order evb hx (.inl after)))

end Lachesis.Project.Stall
