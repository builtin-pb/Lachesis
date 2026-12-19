import Proofs.FA4.Warp.Optional
import Proofs.FA4.Protocol.Rank
import Proofs.Kit.Warp.Frame
import Proofs.Kit.Warp.Idle
import Proofs.Kit.Warp.Answer

/-! # All peers have arrived at a least-ranked warp rendezvous

A peer missing from the run must itself have a lower-ranked pending wait.
A failed meeting cannot be the end of an exited thread and its record
does not block, so it too would require an earlier pending wait.
-/

namespace Lachesis.FA4.ProgressPoints

open Lachesis.Front Lachesis.Warp Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {D : E → Prop} {rank : E → Nat} {t u : Thread ℓ} {i j k l m : Nat} {b : E} {p : Point}

theorem peer_done (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hk : Ranked f G rank) (hb : At f G t p k b)
    (hm : ∀ b', G.WaitsAt D b' → rank b ≤ rank b')
    (hu : u.1 = t.1) (hw : u.2.val/32 = t.2.val/32)
    (hpos : f.pos u j = p) {a : E} {y} (ha : G.ev a = .own u (u,j) l y)
    (hle : l ≤ k) (hn : ¬G.blocks a) : D a := by
  by_contra hna
  obtain ⟨q,hq,rfl | hpo⟩ := hh.2.2.2.1 a ⟨_,_,_,_,ha⟩ hna
  · exact hn hq.2.1
  obtain ⟨z,r,k',x,he⟩ := hq.thread
  obtain ⟨i',_,_,rfl,_,_⟩ := hx.upTo.own_at he
  obtain ⟨rfl,hl⟩ := hx.upTo.po_at hpo he ha
  have hq' : At f G _ (f.pos _ i') k' q := ⟨_,_,hx.upTo.own_lt he,rfl,he⟩
  apply Nat.not_lt_of_ge (hm _ hq) (hk.before hq' hb hu hw ?_)
  rcases hl with hl | ⟨rfl,hl⟩
  · exact .inl (hpos ▸ f.mono (hx.upTo.own_lt ha) hl)
  · exact .inr ⟨hpos,lt_of_lt_of_le hl hle⟩

private theorem peer_reaches (h : ProgressPoints d f)
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (ex : ∀ t, (∀ e, G.thOf e = some t → D e) →
      ∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧ Exited ((ℓ.prog d).env t) s)
    (hk : Ranked f G rank) (hb : At f G t p k b)
    (hm : ∀ b', G.WaitsAt D b' → rank b ≤ rank b')
    (hu : u.1 = t.1) (hw : u.2.val/32 = t.2.val/32) (hs : Meeting d p.pc) :
    ∃ j, j < (runs u).length ∧ f.pos u j = p ∧
      (∀ (x : Lachesis.Flow.Tape ((ℓ.prog d).env u) (runs u)),
        ((∃ s, Run ((ℓ.prog d).env u) ((ℓ.prog d).env u).start (runs u) s ∧ Exited ((ℓ.prog d).env u) s) →
          Exited ((ℓ.prog d).env u) (x.st (runs u).length)) →
        (x.st (j+1)).fault = true → ¬Exited ((ℓ.prog d).env u) (x.st (j+1)) →
        ∃ k' b' a, G.ev b' = .own u (u,j) k' (.acc a)) := by
  have hp := (h.meetings hd hc hr hP).prior hb.reached hs hu hw
  by_cases he : ∀ b', G.WaitsAt D b' → G.thOf b' = some u → False
  · obtain ⟨s,hx',he'⟩ := ex u (hh.done_if_no_wait he)
    obtain ⟨j,hj,hpos⟩ := hp.exit hx' he'
    refine ⟨j,hj,hpos,fun x h' hf hn => ?_⟩
    rw [x.fault_last (by omega) hf] at hn
    exact (hn (h' ⟨s,hx',he'⟩)).elim
  push Not at he
  obtain ⟨q,hq,hth⟩ := he
  obtain ⟨z,r,k',y,he⟩ := hq.thread
  simp [Exec.thOf,he] at hth
  subst z
  obtain ⟨j',_,_,rfl,_,_⟩ := hx.upTo.own_at he
  have hj' := hx.upTo.own_lt he
  have hq' : At f G u (f.pos u j') k' q := ⟨_,_,hj',rfl,he⟩
  rcases Point.trichotomy (f.pos u j') p with hl | heq | hg
  · exact (Nat.not_lt_of_ge (hm _ hq) (hk.before hq' hb hu hw (.inl hl))).elim
  · refine ⟨j',hj',heq,fun _ _ _ _ => ?_⟩
    have hblk := hq.2.1
    cases y <;> try simp [Exec.blocks,Exec.acc?,he] at hblk
    exact ⟨_,_,_,he⟩
  · obtain ⟨j,hj,hpos⟩ := hp.prior hj' hg
    refine ⟨j,lt_trans hj hj',hpos,fun x _ hf _ => ?_⟩
    have := x.fault_last (by omega) hf
    omega

theorem peer_arrives (h : ProgressPoints d f)
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (ex : ∀ t, (∀ e, G.thOf e = some t → D e) →
      ∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧ Exited ((ℓ.prog d).env t) s)
    (hk : Ranked f G rank) (hb : At f G t (f.pos t i) k b) (hle : 0 < k)
    (hm : ∀ b', G.WaitsAt D b' → rank b ≤ rank b')
    (hv : Visit (runs t) i (.meet t.1 (t.2.val/32) m))
    (hu : u.1 = t.1) (hw : u.2.val/32 = t.2.val/32) :
    f.reached u (f.pos t i) ∧ Early G D u (.meet t.1 (t.2.val/32) m) := by
  have hs := (h.mark hd hv.length).mpr ⟨m,hv⟩
  obtain ⟨j,hj,hpos,hj'⟩ := h.peer_reaches hd hc hr hP hx hh ex hk hb hm hu hw hs
  refine ⟨⟨j,hj,hpos⟩,?_⟩
  obtain ⟨n,hv'⟩ := (h.mark hd hj).mp (hpos.symm ▸ hs)
  rw [hu,hw] at hv'
  have := (h.meetings hd hc hr hP).word hd hc hr hP hv hv' hs hpos.symm
  subst n
  obtain ⟨x,_,hex⟩ := h.tapes u
  obtain ⟨r,hr',o,ins,hmeet⟩ := hv'
  have plain : ¬∃ g a b, ((ℓ.prog d).env u).code[(x.st j).pc]? = some (g,.cpFenceProxy a b) := by
    have hcode : (decodeKernelText text).toOption.map (fun d =>
        d.body.all fun x => !x.2 matches .cpFenceProxy ..) = some true := by native_decide
    rw [hd] at hcode
    rintro ⟨_,_,_,h⟩
    simpa using List.all_eq_true.mp (Option.some.inj hcode) _ (List.mem_of_getElem? h)
  rcases arrival_or_fault (x.step hr') hmeet with ⟨l,h1,sm,v,harr⟩ | ⟨hf,hn,hna⟩
  · replace h1 := h1.resolve_right plain
    have ho : ownAt runs u j l 1 = some (.acc ⟨[.meet t.1 (t.2.val/32) m],.rmw sm .rendezvousArrive none v⟩) :=
      by simpa [ownAt,hr'] using harr
    obtain ⟨a,ha⟩ := hx.own_event ho
    have hD := peer_done hx hh hk hb hm hu hw hpos ha (by omega)
      (by simp [Exec.blocks,Exec.acc?,ha,Op.blocks])
    exact ⟨_,_,_,_,_,hD,h1,ha⟩
  replace hna := hna.resolve_left plain
  obtain ⟨k',b',a,he⟩ := hj' x hex hf hn
  obtain ⟨_,q,r',heq,hr'',hacc⟩ := hx.upTo.own_at he
  cases heq
  rw [hr'] at hr''
  cases hr''
  exact (hna k' q a hacc).elim

end Lachesis.FA4.ProgressPoints
