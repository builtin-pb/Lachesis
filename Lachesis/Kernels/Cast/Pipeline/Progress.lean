import Kernels.Cast.Pipeline.Defined
import Kernels.Cast.Pipeline.Present
import Kernels.Cast.Pipeline.Unit
import Proofs.Kit.Warp.Answer
import Proofs.Kit.Barriers.Wait.Minimal

/-! # Where a stall would be

Take a waiting event of a stall at the least line. Every thread has done its events at the lines before, so the lanes of
its warp have all come to its rendezvous and the threads of its block to its bar: neither can be what waits. -/

namespace Lachesis.Pipeline
open Exec

section
variable {I : Ids} {E : Type} {X : Exec I E} {D : E → Prop} {H : Exec I {e // D e}}

/-- The barrier need only be well formed among the events already done. -/
private theorem answer_done [Fintype I.Th] {R : I.Clu → Prop} (hh : X.HangAt D R)
    (hp : X.RestrictsTo D H) (hH : H.Admitted) {l : I.Loc} [lone : I.Lone l] {c : I.Cta} {q n : Nat} {wt : I.Th → Nat} {ι : E → Nat}
    (hH' : H.BarWord l c q n wt (fun x => ι x.1)) {t : I.Th} (ht0 : X.cta t = c) {w1 : E} (hw1i : X.IsInit w1) (hw1l : X.In w1 l) {a b : E}
    (hb : X.WaitsAt D b) (ha : X.Arrives l q n (wt t) t a) (hbw : X.WaitsOn l (X.rv a).phase t b) (hab : X.po a b)
    (hall : ∀ t', X.cta t' = c → ∃ a', X.Arrives l q n (wt t') t' a' ∧ ι a' = ι a ∧ D a') : X.AnswersLast H b := by
  classical
  have hDi := hh.1
  obtain ⟨r, k, v0, hbe⟩ := hbw
  have hbl : X.In b l := by simp [Exec.In, fp_own hbe, Ev.fp, lone.byte]
  have hph : (X.rv a).phase = ι a := by
    rw [← hp.rv ⟨a, hb.2.2 a hab⟩]; exact hH'.phase hH (hp.arrives.2 ha)
  rw [hph] at hbe
  have hall' : ∀ t', H.cta t' = c → ∃ a', H.Arrives l q n (wt t') t' a' ∧ (fun x : {e // D e} => ι x.1) a' = ι a :=
    fun t' ht' => by
      rw [hp.2.2.1] at ht'
      obtain ⟨a', ha', hap, hD⟩ := hall t' ht'
      exact ⟨⟨a', hD⟩, hp.arrives.2 ha', hap⟩
  obtain ⟨AH, hAH⟩ := hH'.finset
  let x1 : {e // D e} := ⟨w1, hDi w1 hw1i⟩
  obtain ⟨wl, hwl1, hwl2, hwl3⟩ := last_write (G := H) (A := AH) (l := l) hH
    (fun x hx hl => (hH'.writes hx hl).imp_right fun ⟨t, ht⟩ => (hAH x).2 ⟨t, ht⟩)
    (fun x hx => let ⟨_, ht⟩ := (hAH x).1 hx; ⟨(BarWord.arr_ev ht).2.1, (BarWord.arr_ev ht).2.2.1⟩)
    (w0 := x1) ((hp.IsInit x1).2 hw1i) ((hp.In x1 l).2 hw1l)
  obtain ⟨sl, hsl, -⟩ := hH'.wv_bar hH hwl1 hwl2
  have hlast := hH'.last hH hall' (t0 := t) (by rw [hp.2.2.1]; exact ht0) hwl1 hwl2 hwl3
  rw [hsl] at hlast
  refine ⟨.bar sl, rfl, ⟨wl, l, hbl, hwl1, hwl2, hwl3⟩, fun w' l' hbl' hw'1 hw'2 hw'3 => ?_, ?_⟩
  · obtain rfl : l' = l := by simpa [Exec.In, fp_own hbe, Ev.fp, lone.byte] using hbl'
    by_cases he : w' = wl
    · rw [he, hsl]
    rcases hH.wf.co_total w' wl hw'1 hwl1 ⟨l', hw'2, hwl2⟩ he with h | h
    · exact (hw'3 wl hwl1 hwl2 h).elim
    · exact (hwl3 w' hw'1 hw'2 h).elim
  · simp [Exec.acc?, hbe, Op.withVal, Op.answers, Cond.eval, Val.phase] at hlast ⊢
    omega

end

open Front Flow Exec Warp

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc} {D : E → Prop}

namespace Story
variable {S : Story ℓ d runs} {t u : Thread ℓ} {i k p q : Nat} {a a' : Act Term} {r : StepOut Loc} {x : Ev Loc} {b : E}

/-- The record starts with a rendezvous. -/
def Syncs (S : Story ℓ d runs) (t : Thread ℓ) (i : Nat) (r : StepOut Loc) : Prop :=
  ∃ z mt post, r.own = syncEvs ((ℓ.prog d).env t) ((S.tape t).st i) full z false mt ++ post

theorem Row.syncs (h : S.Row t i p a r) (m : a.meets) : S.Syncs t i r := by
  have shape := h.record
  cases a <;> cases m
  · obtain ⟨mt,v,w,rfl⟩ := shape; exact ⟨0,mt,_,rfl⟩
  · obtain ⟨mt,rfl,-⟩ := shape; exact ⟨_,mt,[],(List.append_nil _).symm⟩

/-- **What a thread waits at**: its warp's rendezvous, its block's barrier or an mbarrier. -/
theorem waits (live : (S.tape t).Live i) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hb : G.ev b = .own t (t,i) k x) (bl : G.blocks b) : ∃ r a, (runs t)[i]? = some r ∧ (((S.tape t).st i).pc,a) ∈ S.w t ∧
      ((a.meets ∧ S.Syncs t i r ∧ k = 1 ∧ ∃ v, x = .acc ⟨[((ℓ.prog d).env t).meet full ((S.tape t).st i).meets],.read .weak (.wait (.reached (((ℓ.prog d).env t).peers full))) v⟩) ∨
        (S.Row t i ((S.tape t).st i).pc .bar r ∧ a = .bar ∧ k = 3) ∨
        ∃ m fp w, a = .wait m ∧ S.Row t i ((S.tape t).st i).pc a r ∧ k = 1 ∧ ((ℓ.prog d).env t).mbar (.sp .shared) (m.eval (S.ρ t)) = some fp ∧
          x = .acc ⟨fp,.read (.strong .acquire .cta) (.wait (.parity false)) w⟩) := by
  obtain ⟨n,j,r,eq,row,hj⟩ := hx.own_at hb
  cases eq
  have lt := (List.getElem?_eq_some_iff.mp row).1
  have step := (S.tape t).step row
  obtain ⟨a,mem,at_⟩ := (S.follows t).row lt live
  obtain ⟨g,z,site,facts⟩ := stepFacts step
  -- the one wait of a rendezvous
  have sync {z mt} (h : ((syncEvs ((ℓ.prog d).env t) ((S.tape t).st i) full z false mt)[k]?).bind (·[j]?) = some x) :
      k = 1 ∧ ∃ v, x = .acc ⟨[((ℓ.prog d).env t).meet full ((S.tape t).st i).meets],.read .weak (.wait (.reached (((ℓ.prog d).env t).peers full))) v⟩ := by
    match k, j, h with
    | 0, 0, h => cases h; simp [Exec.blocks,Exec.acc?,hb,meetEv] at bl
    | 0, 1, h => cases h; simp [Exec.blocks,Exec.acc?,hb,Op.mapR,Op.blocks] at bl
    | 1, 0, h => cases h; exact ⟨rfl,_,rfl⟩
  cases hf : r.fails with
  | true =>
    obtain ⟨-,z,mt,-,why⟩ := fault_cause site (List.all_eq_true.mp S.lines _ (List.mem_of_getElem? site)) step hf
    have am : a.meets = true := by
      have hm : MeetR r (((ℓ.prog d).env t).meet full ((S.tape t).st i).meets) ⟨((S.tape t).st i).pc,z⟩ mt.ins := by
        refine ⟨0,0,?_⟩
        rcases why with ⟨h,-⟩|⟨h,-⟩ <;> rw [h] <;> rfl
      obtain ⟨mask,on,-⟩ := facts.meet _ _ _ hm
      have := (at_.clock lt).symm.trans facts.meets
      cases h : a.meets with
      | false => simp [on,mask,h] at this
      | true => rfl
    refine ⟨r,a,row,mem.resolve_left (by rintro rfl; cases am),.inl ⟨am,?_⟩⟩
    rcases why with ⟨h,-⟩|⟨h,-⟩ <;> rw [h] at hj
    · match k, j, hj with
      | 0, 0, hj | 1, 0, hj => cases hj; simp [Exec.blocks,Exec.acc?,hb,meetEv] at bl
    · refine ⟨⟨z,mt,_,h⟩,?_⟩
      match k, j, hj with
      | 0, 0, hj | 0, 1, hj | 1, 0, hj => exact sync (z := z) (mt := mt) hj
      | 2, 0, hj => cases hj; simp [Exec.blocks,Exec.acc?,hb] at bl
  | false =>
    have shape := at_.record row hf
    have go : a.waits = true := by
      by_contra no
      obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hj
      cases x <;> simp only [Exec.blocks,Exec.acc?,hb] at bl <;> try contradiction
      have := shape.free (by cases a <;> first | rfl | exact absurd rfl no) st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hj)
      simp [this] at bl
    have mem := mem.resolve_left (by rintro rfl; cases go)
    have R : S.Row t i _ a r := ⟨row,rfl,live.succ row hf,mem,shape⟩
    refine ⟨r,a,row,mem,?_⟩
    cases a <;> cases go
    · obtain ⟨mt,v,w,rfl⟩ := id shape
      match k, j, hj with
      | 0, _, hj | 1, _, hj => exact .inl ⟨rfl,R.syncs rfl,sync (z := 0) (mt := mt) hj⟩
      | 2, 0, hj => cases hj; simp [Exec.blocks,Exec.acc?,hb,Op.mapR,Op.blocks] at bl
      | 3, 0, hj => exact .inr (.inl ⟨R,rfl,rfl⟩)
    · obtain ⟨mt,rfl,-⟩ := id shape
      exact .inl ⟨rfl,R.syncs rfl,sync hj⟩
    · obtain ⟨fp,v,w,hm,rfl⟩ := id shape
      match k, j, hj with
      | 0, 0, hj => cases hj; simp [Exec.blocks,Exec.acc?,hb,Op.mapR,Op.blocks] at bl
      | 1, 0, hj => cases hj; exact .inr (.inr ⟨_,_,_,rfl,R,rfl,hm,rfl⟩)

/-- **A stall at its least line `p`**: no thread waits at a line before it, nor at one stage before `k` there, and a thread
whose events are all done has left. -/
structure Front (S : Story ℓ d runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (D : E → Prop) (p k : Nat) : Prop where
  pass : ∀ e t r k, D e → G.ev e ≠ .own t r k .fail
  events : (ℓ.prog d).Executes runs G
  hang : G.HangAt D
  gone : ∀ u, (∀ e, G.thOf e = some u → D e) → Exited ((ℓ.prog d).env u) ((S.tape u).st (runs u).length)
  least : ∀ {b u i j x}, G.WaitsAt D b → G.ev b = .own u (u,i) j x →
    p < ((S.tape u).st i).pc ∨ ((S.tape u).st i).pc = p ∧ k ≤ j
  small : p < d.body.length

namespace Front
variable (F : S.Front G D p k)
include F

theorem live {k' : Nat} (wait : G.WaitsAt D b) (hb : G.ev b = .own t (t,i) k' x) : (S.tape t).Live i := by
  obtain ⟨m,_,_,eq,row,-⟩ := F.events.upTo.own_at hb
  cases eq
  exact ⟨(List.getElem?_eq_some_iff.mp row).1.le,quiet_before F.events F.pass fun he lt => wait.2.2 _ (F.events.upTo.order he hb (.inl lt))⟩

/-- **A thread has come to every line of its script up to `p`**, and has done its events there but at `p` itself, where
it may wait. -/
theorem reach (act : (q,a) ∈ S.w u) (le : q ≤ p) : (∃ i r, S.Row u i q a r ∧ ∀ j y e, G.ev e = .own u (u,i) j y → D e) ∨
    q = p ∧ ∃ b i j y, G.WaitsAt D b ∧ G.ev b = .own u (u,i) j y ∧ ((S.tape u).st i).pc = p ∧ k ≤ j := by
  by_cases all : ∀ e, G.thOf e = some u → D e
  · have out := F.gone u all
    have : d.body.length ≤ ((S.tape u).st (runs u).length).pc := List.getElem?_eq_none_iff.mp out
    have small := F.small
    obtain ⟨i,-,r,row⟩ := S.ran act ⟨le_rfl,quiet_before F.events F.pass fun he _ => all _ (by simp [Exec.thOf,he])⟩ (by omega)
    exact .inl ⟨i,r,row,fun j y e he => all e (by simp [Exec.thOf,he])⟩
  push Not at all
  obtain ⟨e,th,un⟩ := all
  obtain ⟨e,s,j,y,he,un⟩ : ∃ e s j y, G.ev e = .own u s j y ∧ ¬D e := by
    unfold Exec.thOf at th
    split at th
    · cases th; exact ⟨e,_,_,_,by assumption,un⟩
    · rename_i f _ he
      split at th <;> cases th
      exact ⟨f,_,_,_,by assumption,fun df => un (F.hang.2.2.1 e f df (by simp [Exec.issueOf,he]))⟩
    · cases th
  obtain ⟨b,wait,eq⟩ := F.hang.held e ⟨_,_,_,_,he⟩ un
  obtain ⟨i,j,y,hb⟩ : ∃ i j y, G.ev b = .own u (u,i) j y := by
    rcases eq with rfl|po
    · obtain ⟨i,_,_,rfl,-⟩ := F.events.upTo.own_at he; exact ⟨_,_,_,he⟩
    · obtain ⟨t,_,_,j',_,y',_,hb,-⟩ := id po
      obtain ⟨i,_,_,rfl,-⟩ := F.events.upTo.own_at hb
      obtain ⟨n,_,_,rfl,-⟩ := F.events.upTo.own_at he
      obtain ⟨rfl,-⟩ := F.events.upTo.po_at po hb he
      exact ⟨_,_,_,hb⟩
  obtain ⟨_,_,_,eq,row,-⟩ := F.events.upTo.own_at hb
  cases eq
  have lt := (List.getElem?_eq_some_iff.mp row).1
  rcases F.least wait hb with after|⟨here,ge⟩
  · obtain ⟨n,before,r,row⟩ := S.ran act (F.live wait hb) (by omega)
    exact .inl ⟨n,r,row,fun j' y' e he => wait.2.2 e (F.events.upTo.order he hb (.inl before))⟩
  rcases le.eq_or_lt with rfl|before
  · exact .inr ⟨rfl,b,i,j,y,wait,hb,here,ge⟩
  · obtain ⟨n,before,r,row⟩ := S.ran act (F.live wait hb) (by omega)
    exact .inl ⟨n,r,row,fun j' y' e he => wait.2.2 e (F.events.upTo.order he hb (.inl before))⟩

variable {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}} {b : E} {v : Val}

/-- What a thread does at a line before `p` is done. -/
theorem did (P : Layout d runs G name) (cov : ∀ n, ((ℓ.prog d).evAt runs n).isSome → ∃ e, name e = n) (res : G.RestrictsTo D H) (act : (q,a) ∈ S.w u) (lt : q < p) :
    ∃ i r, S.Row u i q a r ∧ ∀ {j m y}, (r.own[j]?).bind (·[m]?) = some y → ∃ e : {e // D e}, name e.1 = .own u i j m ∧ S.Own H (fun e => name e.1) u q j y e := by
  obtain ⟨i,r,R,done⟩|⟨eq,-⟩ := F.reach act lt.le
  · refine ⟨i,r,R,fun {j m y} hy => ?_⟩
    obtain ⟨e,he⟩ := cov (.own u i j m) (by simp [Prog.evAt,ownAt,R.row,hy])
    exact ⟨⟨e,done _ _ _ (Prog.ev_own P.at_ he (by simp only [ownAt,R.row,Option.bind_some]; exact hy))⟩,he,R.own (P.stall F.events F.hang F.pass res) hy he⟩
  · omega

/-- **No thread is left waiting at its warp's rendezvous.** -/
theorem warp (hd : Warp.Apart ℓ d) (hr : (ℓ.prog d).Runs runs) (res : G.RestrictsTo D H) (ad : H.Admitted)
    (one : ∀ t u : Thread ℓ, t.1 = u.1 → t.2.val/32 = u.2.val/32 → meetings (S.w t) = meetings (S.w u))
    (at_ : ((S.tape t).st i).pc = p) (act : (p,a) ∈ S.w t) (m : a.meets) (sync : S.Syncs t i r) (row : (runs t)[i]? = some r)
    (waiting : G.WaitsAt D b) (hb : G.ev b = .own t (t,i) j (.acc ⟨[((ℓ.prog d).env t).meet full ((S.tape t).st i).meets],.read .weak (.wait (.reached (((ℓ.prog d).env t).peers full))) v⟩)) :
    G.AnswersLast H b := by
  -- a record of the lane's at line `p` that starts with a rendezvous arrives at this word
  have early {u : Thread ℓ} (hc : u.1 = t.1) (hw : u.2.val/32 = t.2.val/32) {n : Nat} {r' : StepOut Loc} (row' : (runs u)[n]? = some r')
      (live : (S.tape u).Live n) (line : ((S.tape u).st n).pc = p) (sync' : S.Syncs u n r') (done : ∀ y e, G.ev e = .own u (u,n) 0 y → D e) :
      Early G D u (.meet t.1 (t.2/32) full ((S.tape t).st i).meets) := by
    obtain ⟨z,mt,post,eq⟩ := sync
    obtain ⟨z',mt',post',eq'⟩ := sync'
    obtain ⟨-,-,word⟩ := S.meets (F.live waiting hb) row (l := ((ℓ.prog d).env t).meet full ((S.tape t).st i).meets) (o := ⟨_,z⟩) (ins := mt.ins) ⟨0,0,by rw [eq]; rfl⟩
    obtain ⟨-,-,word'⟩ := S.meets live row' (l := ((ℓ.prog d).env u).meet full ((S.tape u).st n).meets) (o := ⟨_,z'⟩) (ins := mt'.ins) ⟨0,0,by rw [eq']; rfl⟩
    have ev : ownAt runs u n 0 1 = some (.acc ⟨[((ℓ.prog d).env u).meet full ((S.tape u).st n).meets],.rmw .weak .rendezvousArrive none (mt'.own 0)⟩) := by
      rw [ownAt,row',Option.bind_some,eq']; rfl
    obtain ⟨e,he⟩ := F.events.own_event ev
    rw [word',line,hc,hw,one u t hc hw,← at_,← word] at he
    exact ⟨e,_,0,_,_,done _ e he,by decide,he⟩
  refine answer hd hr F.events F.hang res ad hb (fun u hc hw _ => ?_) (.inl rfl)
  have mine : p ∈ meetings (S.w u) := by
    rw [one u t hc hw]; exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨act,m⟩,rfl⟩
  obtain ⟨⟨_,a'⟩,mem,rfl⟩ := List.mem_map.mp mine
  obtain ⟨act',m'⟩ := List.mem_filter.mp mem
  rcases F.reach act' le_rfl with ⟨n,r',R,done⟩|⟨-,b',n,j',y,wait,hb',line,-⟩
  · exact early hc hw R.row (R.live.earlier (Nat.le_succ _)) R.line (R.syncs m') (done 0)
  · obtain ⟨r',a'',row',mem',kind⟩ := S.waits (F.live wait hb') F.events.upTo hb' wait.2.1
    rw [line] at mem' kind
    obtain rfl := act_eq act' mem'
    have pos : S.Syncs u n r' ∧ 0 < j' := by
      rcases kind with ⟨-,s,rfl,-⟩|⟨R,rfl,rfl⟩|⟨_,_,_,rfl,-⟩
      · exact ⟨s,by decide⟩
      · exact ⟨R.syncs rfl,by decide⟩
      · cases m'
    exact early hc hw row' (F.live wait hb') line pos.1 fun y e he => wait.2.2 e (F.events.upTo.order he hb' (.inr ⟨rfl,pos.2⟩))

omit F in
/-- **Nor at its block's barrier.** -/
theorem bar (F : S.Front G D p 3) (P : Layout d runs G name) {B : List Nat} (M : S.Meets t.1 B) (res : G.RestrictsTo D H)
    (ad : H.Admitted) (R : S.Row t i p .bar r) (wait : G.WaitsAt D b) (hb : G.ev b = .own t (t,i) 3 x) : G.AnswersLast H b := by
  have part := P.stall F.events F.hang F.pass res
  have word := M.word part ((whole part (Protocol.Prefix.stall F.events F.hang res)).kept _) t.1.isLt
  have mem := (M.lines t rfl p).mp R.act
  -- a thread's record of the bar arrives there
  have arrive {u : Thread ℓ} (hu : u.1.val = t.1.val) {n : Nat} {r' : StepOut Loc} (R' : S.Row u n p .bar r') :
      ∃ a v w, G.ev a = .own u (u,n) 2 (.acc ⟨[.bar t.1 0],.rmw (.strong (.relaxed,.release) .cta)
        (.bar (0,none) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight ((ℓ.prog d).env u))) none v⟩) ∧
        (r'.own[3]?) = some [.acc ⟨[.bar t.1 0],.read (.strong .acquire .cta) (.wait (.past v.phase)) w⟩] ∧
        S.round name B a = (B.filter (· < p)).length := by
    obtain ⟨mt,v,w,rfl⟩ := R'.record
    obtain ⟨a,ha⟩ := F.events.own_event (t := u) (i := n) (k := 2) (j := 0) (by rw [ownAt,R'.row]; rfl)
    obtain ⟨_,_,eq,hn,-⟩ := Prog.own_name P.at_ ha
    cases eq
    refine ⟨a,v,w,?_,?_,by rw [Story.round,R'.lineOf hn]⟩ <;> rw [← hu]
    · exact ha
    · rfl
  obtain ⟨a,v,w,ha,last,turn⟩ := arrive rfl R
  obtain ⟨w₁,init⟩ := F.events.initial (.bar t.1 0)
  obtain ⟨_,j,_,eq,row,hx⟩ := F.events.upTo.own_at hb
  cases eq
  cases R.row.symm.trans row
  rw [last] at hx
  obtain rfl : _ = x := by
    match j, hx with
    | 0, hx => exact Option.some.inj hx
  refine answer_done (ι := S.round name B) F.hang res ad word (by rw [P.cta]; rfl) ⟨_,_,init⟩ (by simp [Exec.In,Exec.fp,init]) wait ⟨_,_,v,ha⟩
    (by rw [show G.rv a = v by simp [Exec.rv,Exec.acc?,ha]]; exact ⟨_,_,_,hb⟩) (F.events.upTo.order ha hb (.inr ⟨rfl,by decide⟩)) fun u hu => ?_
  have hu : u.1.val = t.1.val := by rw [P.cta] at hu; exact hu
  rcases F.reach ((M.lines u hu p).mpr mem) le_rfl with ⟨n,r',R',done⟩|⟨-,b',n,j,y,wait',hb',line,late⟩
  · obtain ⟨a',v',w',ha',-,turn'⟩ := arrive hu R'
    exact ⟨a',⟨_,_,v',ha'⟩,turn'.trans turn.symm,done _ _ _ ha'⟩
  · obtain ⟨r',_,-,mem',⟨-,-,rfl,-⟩|⟨R',-,rfl⟩|⟨_,_,_,-,-,rfl,-⟩⟩ := S.waits (F.live wait' hb') F.events.upTo hb' wait'.2.1
    · omega
    · rw [line] at R'
      obtain ⟨a',v',w',ha',-,turn'⟩ := arrive hu R'
      exact ⟨a',⟨_,_,v',ha'⟩,turn'.trans turn.symm,wait'.2.2 _ (F.events.upTo.order ha' hb' (.inr ⟨rfl,by decide⟩))⟩
    · omega

end Front

/-- **A stall has a least line.** -/
theorem front (S : Story ℓ d runs) (pl : ∀ e t r k, D e → G.ev e ≠ .own t r k .fail) (hx : (ℓ.prog d).Executes runs G) (hang : G.HangAt D)
    (gone : ∀ u, (∀ e, G.thOf e = some u → D e) → Exited ((ℓ.prog d).env u) ((S.tape u).st (runs u).length)) :
    ∃ t i p k x b, G.WaitsAt D b ∧ G.ev b = .own t (t,i) k x ∧ ((S.tape t).st i).pc = p ∧ S.Front G D p k := by
  let P (z : ℕ ×ₗ ℕ) := ∃ t i x b, G.WaitsAt D b ∧ G.ev b = .own t (t,i) (ofLex z).2 x ∧ ((S.tape t).st i).pc = (ofLex z).1
  have some_ : ∃ z, P z := by
    obtain ⟨e,⟨_,_,_,_,he⟩,un⟩ := hang.2.2.2.1
    obtain ⟨b,wait,eq⟩ := hang.held e ⟨_,_,_,_,he⟩ un
    obtain ⟨t,s,k,x,hb⟩ : G.IsThread b := by
      rcases eq with rfl|⟨_,_,_,_,_,_,_,hb,-⟩
      · exact ⟨_,_,_,_,he⟩
      · exact ⟨_,_,_,_,hb⟩
    obtain ⟨i,_,_,rfl,-⟩ := hx.upTo.own_at hb
    exact ⟨toLex (((S.tape t).st i).pc,k),t,i,x,b,wait,hb,rfl⟩
  obtain ⟨z,⟨t,i,x,b,wait,hb,at_⟩,min⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ ×ₗ ℕ)) {z | P z} some_
  obtain ⟨_,_,_,eq,row,-⟩ := hx.upTo.own_at hb
  cases eq
  obtain ⟨_,_,site,-⟩ := stepFacts ((S.tape t).step row)
  refine ⟨t,i,_,_,x,b,wait,hb,at_,pl,hx,hang,gone,fun {b' u n j y} wait' hb' => ?_,at_ ▸ (List.getElem?_eq_some_iff.mp site).1⟩
  have := min (toLex (((S.tape u).st n).pc,j)) ⟨u,n,y,b',wait',hb',rfl⟩
  rw [Prod.Lex.lt_iff] at this
  change ¬(((S.tape u).st n).pc < (ofLex z).1 ∨ ((S.tape u).st n).pc = (ofLex z).1 ∧ j < (ofLex z).2) at this
  omega

#print axioms Front.warp
#print axioms Front.bar
#print axioms front
end Story
end Lachesis.Pipeline
