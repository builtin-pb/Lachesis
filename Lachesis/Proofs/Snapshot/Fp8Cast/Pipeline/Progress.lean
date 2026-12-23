import Proofs.Snapshot.Fp8Cast.Pipeline.Defined
import Proofs.Snapshot.Fp8Cast.Pipeline.Present
import Proofs.Snapshot.Fp8Cast.Pipeline.Unit
import Proofs.Kit.Warp.Answer
import Proofs.Kit.Barriers.Wait.Minimal

/-! # Where a stall would be

Take a waiting event of a stall at the least line. Every thread has done its events at the lines before, so the lanes of
its warp have all come to its rendezvous and the threads of its block to its bar: neither can be what waits. -/

namespace Lachesis.Pipeline
open Front Flow Exec Warp

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc} {D : E → Prop}

namespace Story
variable {S : Story ℓ d runs} {t u : Thread ℓ} {i k p q : Nat} {a a' : Act Term} {r : StepOut Loc} {x : Ev Loc} {b : E}

/-- The record starts with a rendezvous. -/
def Syncs (S : Story ℓ d runs) (t : Thread ℓ) (i : Nat) (r : StepOut Loc) : Prop :=
  ∃ z mt post, r.own = syncEvs ((ℓ.prog d).env t) ((S.tape t).st i) z false mt ++ post

theorem Row.syncs (h : S.Row t i p a r) (m : a.meets) : S.Syncs t i r := by
  have shape := h.record
  cases a <;> cases m
  · obtain ⟨mt,v,w,rfl⟩ := shape; exact ⟨0,mt,_,rfl⟩
  · obtain ⟨mt,rfl,-⟩ := shape; exact ⟨_,mt,[],(List.append_nil _).symm⟩

/-- **What a thread waits at**: its warp's rendezvous, its block's barrier or an mbarrier. -/
theorem waits (pl : (d.body.all fun l => plain l.2) = true) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hb : G.ev b = .own t (t,i) k x) (bl : G.blocks b) : ∃ r a, (runs t)[i]? = some r ∧ (((S.tape t).st i).pc,a) ∈ S.w t ∧
      ((a.meets ∧ S.Syncs t i r ∧ k = 1 ∧ ∃ v, x = .acc ⟨[((ℓ.prog d).env t).meet ((S.tape t).st i).meets],.read .weak (.wait (.reached ((ℓ.prog d).env t).peers)) v⟩) ∨
        (S.Row t i ((S.tape t).st i).pc .bar r ∧ a = .bar ∧ k = 3) ∨
        ∃ m fp w, a = .wait m ∧ S.Row t i ((S.tape t).st i).pc a r ∧ k = 1 ∧ ((ℓ.prog d).env t).mbar (.sp .shared) (m.eval (S.ρ t)) = some fp ∧
          x = .acc ⟨fp,.read (.strong .acquire .cta) (.wait (.parity false)) w⟩) := by
  obtain ⟨n,j,r,eq,row,hj⟩ := hx.own_at hb
  cases eq
  have lt := (List.getElem?_eq_some_iff.mp row).1
  have step := (S.tape t).step row
  obtain ⟨a,mem,at_⟩ := (S.follows t).row lt
  obtain ⟨-,g,z,site,-⟩ := stepFacts step
  -- the one wait of a rendezvous
  have sync {z mt} (h : ((syncEvs ((ℓ.prog d).env t) ((S.tape t).st i) z false mt)[k]?).bind (·[j]?) = some x) :
      k = 1 ∧ ∃ v, x = .acc ⟨[((ℓ.prog d).env t).meet ((S.tape t).st i).meets],.read .weak (.wait (.reached ((ℓ.prog d).env t).peers)) v⟩ := by
    match k, j, h with
    | 0, 0, h => cases h; simp [Exec.blocks,Exec.acc?,hb,meetEv] at bl
    | 0, 1, h => cases h; simp [Exec.blocks,Exec.acc?,hb,Op.mapR,Op.blocks] at bl
    | 1, 0, h => cases h; exact ⟨rfl,_,rfl⟩
  cases hf : ((S.tape t).st (i+1)).fault with
  | true =>
    have am := (at_.fault row hf).1
    refine ⟨r,a,row,mem.resolve_left (by rintro rfl; cases am),.inl ⟨am,?_⟩⟩
    obtain ⟨z,mt,⟨h,-⟩|⟨h,-⟩⟩ := fault_cause site (List.all_eq_true.mp pl _ (List.mem_of_getElem? site)) step hf <;> rw [h] at hj
    · match k, j, hj with
      | 0, 0, hj => cases hj; simp [Exec.blocks,Exec.acc?,hb,meetEv] at bl
    · exact ⟨⟨z,mt,[],by rw [h,List.append_nil]⟩,sync hj⟩
  | false =>
    have shape := at_.record row hf
    have go : a.waits = true := by
      by_contra no
      obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hj
      cases x <;> simp only [Exec.blocks,Exec.acc?,hb] at bl <;> try contradiction
      have := shape.free (by cases a <;> first | rfl | exact absurd rfl no) st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hj)
      simp [this] at bl
    have mem := mem.resolve_left (by rintro rfl; cases go)
    have R : S.Row t i _ a r := ⟨row,rfl,hf,mem,shape⟩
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
  plain : (d.body.all fun l => plain l.2) = true
  events : (ℓ.prog d).Executes runs G
  hang : G.HangAt D
  gone : ∀ u, (∀ e, G.thOf e = some u → D e) → Exited ((ℓ.prog d).env u) ((S.tape u).st (runs u).length)
  least : ∀ {b u i j x}, G.WaitsAt D b → G.ev b = .own u (u,i) j x →
    p < ((S.tape u).st i).pc ∨ ((S.tape u).st i).pc = p ∧ k ≤ j
  small : p < d.body.length

namespace Front
variable (F : S.Front G D p k)
include F

/-- **A thread has come to every line of its script up to `p`**, and has done its events there but at `p` itself, where
it may wait. -/
theorem reach (act : (q,a) ∈ S.w u) (le : q ≤ p) : (∃ i r, S.Row u i q a r ∧ ∀ j y e, G.ev e = .own u (u,i) j y → D e) ∨
    q = p ∧ ∃ b i j y, G.WaitsAt D b ∧ G.ev b = .own u (u,i) j y ∧ ((S.tape u).st i).pc = p ∧ k ≤ j := by
  by_cases all : ∀ e, G.thOf e = some u → D e
  · have out := F.gone u all
    have : d.body.length ≤ ((S.tape u).st (runs u).length).pc := List.getElem?_eq_none_iff.mp out
    have small := F.small
    obtain ⟨i,-,r,row⟩ := S.ran act ⟨le_rfl,(S.tape u).until_exit out⟩ (by omega)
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
  · obtain ⟨n,before,r,row⟩ := S.ran act ((S.tape u).live_of_lt lt) (by omega)
    exact .inl ⟨n,r,row,fun j' y' e he => wait.2.2 e (F.events.upTo.order he hb (.inl before))⟩
  rcases le.eq_or_lt with rfl|before
  · exact .inr ⟨rfl,b,i,j,y,wait,hb,here,ge⟩
  · obtain ⟨n,before,r,row⟩ := S.ran act ((S.tape u).live_of_lt lt) (by omega)
    exact .inl ⟨n,r,row,fun j' y' e he => wait.2.2 e (F.events.upTo.order he hb (.inl before))⟩

variable {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}} {b : E} {v : Val}

/-- What a thread does at a line before `p` is done. -/
theorem did (P : Part d runs G name) (cov : ∀ n, ((ℓ.prog d).evAt runs n).isSome → ∃ e, name e = n) (res : G.RestrictsTo D H) (act : (q,a) ∈ S.w u) (lt : q < p) :
    ∃ i r, S.Row u i q a r ∧ ∀ {j m y}, (r.own[j]?).bind (·[m]?) = some y → ∃ e : {e // D e}, name e.1 = .own u i j m ∧ S.Own H (fun e => name e.1) u q j y e := by
  obtain ⟨i,r,R,done⟩|⟨eq,-⟩ := F.reach act lt.le
  · refine ⟨i,r,R,fun {j m y} hy => ?_⟩
    obtain ⟨e,he⟩ := cov (.own u i j m) (by simp [Prog.evAt,ownAt,R.row,hy])
    exact ⟨⟨e,done _ _ _ (Prog.ev_own P.at_ he (by simp only [ownAt,R.row,Option.bind_some]; exact hy))⟩,he,R.own (P.restrict res) hy he⟩
  · omega

/-- **No thread is left waiting at its warp's rendezvous.** -/
theorem warp (whole : ℓ.nthreads % 32 = 0) (hr : (ℓ.prog d).Runs runs) (res : G.RestrictsTo D H) (ad : H.Admitted)
    (one : ∀ t u : Thread ℓ, t.1 = u.1 → t.2.val/32 = u.2.val/32 → meetings (S.w t) = meetings (S.w u))
    (at_ : ((S.tape t).st i).pc = p) (act : (p,a) ∈ S.w t) (m : a.meets) (sync : S.Syncs t i r) (row : (runs t)[i]? = some r)
    (hb : G.ev b = .own t (t,i) j (.acc ⟨[((ℓ.prog d).env t).meet ((S.tape t).st i).meets],.read .weak (.wait (.reached ((ℓ.prog d).env t).peers)) v⟩)) :
    G.AnswersLast H b := by
  -- a record of the lane's at line `p` that starts with a rendezvous arrives at this word
  have early {u : Thread ℓ} (hc : u.1 = t.1) (hw : u.2.val/32 = t.2.val/32) {n : Nat} {r' : StepOut Loc} (row' : (runs u)[n]? = some r')
      (line : ((S.tape u).st n).pc = p) (sync' : S.Syncs u n r') (done : ∀ y e, G.ev e = .own u (u,n) 0 y → D e) :
      Early G D u (.meet t.1 (t.2/32) ((S.tape t).st i).meets) := by
    obtain ⟨z,mt,post,eq⟩ := sync
    obtain ⟨z',mt',post',eq'⟩ := sync'
    obtain ⟨-,-,word⟩ := S.meets row (l := ((ℓ.prog d).env t).meet ((S.tape t).st i).meets) (o := ⟨_,z⟩) (ins := mt.1) ⟨0,0,by rw [eq]; rfl⟩
    obtain ⟨-,-,word'⟩ := S.meets row' (l := ((ℓ.prog d).env u).meet ((S.tape u).st n).meets) (o := ⟨_,z'⟩) (ins := mt'.1) ⟨0,0,by rw [eq']; rfl⟩
    have ev : ownAt runs u n 0 1 = some (.acc ⟨[((ℓ.prog d).env u).meet ((S.tape u).st n).meets],.rmw .weak .rendezvousArrive none mt'.2.1⟩) := by
      rw [ownAt,row',Option.bind_some,eq']; rfl
    obtain ⟨e,he⟩ := F.events.own_event ev
    rw [word',line,hc,hw,one u t hc hw,← at_,← word] at he
    exact ⟨e,_,0,_,_,done _ e he,by decide,he⟩
  rw [peers whole] at hb
  refine answer whole hr F.events F.hang res ad hb (fun u hc hw => ?_) (.inl rfl)
  have mine : p ∈ meetings (S.w u) := by
    rw [one u t hc hw]; exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨act,m⟩,rfl⟩
  obtain ⟨⟨_,a'⟩,mem,rfl⟩ := List.mem_map.mp mine
  obtain ⟨act',m'⟩ := List.mem_filter.mp mem
  rcases F.reach act' le_rfl with ⟨n,r',R,done⟩|⟨-,b',n,j',y,wait,hb',line,-⟩
  · exact early hc hw R.row R.line (R.syncs m') (done 0)
  · obtain ⟨r',a'',row',mem',kind⟩ := S.waits F.plain F.events.upTo hb' wait.2.1
    rw [line] at mem' kind
    obtain rfl := act_eq act' mem'
    have pos : S.Syncs u n r' ∧ 0 < j' := by
      rcases kind with ⟨-,s,rfl,-⟩|⟨R,rfl,rfl⟩|⟨_,_,_,rfl,-⟩
      · exact ⟨s,by decide⟩
      · exact ⟨R.syncs rfl,by decide⟩
      · cases m'
    exact early hc hw row' line pos.1 fun y e he => wait.2.2 e (F.events.upTo.order he hb' (.inr ⟨rfl,pos.2⟩))

omit F in
/-- **Nor at its block's barrier.** -/
theorem bar (F : S.Front G D p 3) (P : Part d runs G name) {B : List Nat} (M : S.Meets t.1 B) (res : G.RestrictsTo D H)
    (ad : H.Admitted) (R : S.Row t i p .bar r) (wait : G.WaitsAt D b) (hb : G.ev b = .own t (t,i) 3 x) : G.AnswersLast H b := by
  have word := M.word P ((whole P (Protocol.Prefix.full F.events)).kept _) t.1.isLt
  have mem := (M.lines t rfl p).mp R.act
  -- a thread's record of the bar arrives there
  have arrive {u : Thread ℓ} (hu : u.1.val = t.1.val) {n : Nat} {r' : StepOut Loc} (R' : S.Row u n p .bar r') :
      ∃ a v w, G.ev a = .own u (u,n) 2 (.acc ⟨[.bar t.1 0],.rmw (.strong (.relaxed,.release) .cta)
        (.bar (0,none) 0 (32 * ((ℓ.nthreads + 31) / 32)) (weight ((ℓ.prog d).env u))) none v⟩) ∧
        (r'.own[3]?) = some [.acc ⟨[.bar t.1 0],.read (.strong .acquire .cta) (.wait (.past v.phase)) w⟩] ∧
        S.round name B a = (B.filter (· < p)).length := by
    obtain ⟨mt,v,w,rfl⟩ := R'.record
    obtain ⟨a,ha⟩ := F.events.own_event (t := u) (i := n) (k := 2) (j := 0) (by rw [ownAt,R'.row]; rfl)
    have own := R'.event P ha
    refine ⟨a,v,w,?_,?_,by rw [Story.round,own.line]⟩ <;> rw [← hu]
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
  refine word.answer F.hang (fun _ _ _ => F.events.upTo.po_trans) res ad ⟨_,_,init⟩ (by simp [Exec.In,Exec.fp,init]) wait ⟨_,_,v,ha⟩
    (by rw [show G.rv a = v by simp [Exec.rv,Exec.acc?,ha]]; exact ⟨_,_,_,hb⟩) (F.events.upTo.order ha hb (.inr ⟨rfl,by decide⟩)) fun u hu => ?_
  have hu : u.1.val = t.1.val := by rw [P.cta] at hu; exact hu
  rcases F.reach ((M.lines u hu p).mpr mem) le_rfl with ⟨n,r',R',done⟩|⟨-,b',n,j,y,wait',hb',line,late⟩
  · obtain ⟨a',v',w',ha',-,turn'⟩ := arrive hu R'
    exact ⟨a',⟨_,_,v',ha'⟩,turn'.trans turn.symm,done _ _ _ ha'⟩
  · obtain ⟨r',_,-,mem',⟨-,-,rfl,-⟩|⟨R',-,rfl⟩|⟨_,_,_,-,-,rfl,-⟩⟩ := S.waits F.plain F.events.upTo hb' wait'.2.1
    · omega
    · rw [line] at R'
      obtain ⟨a',v',w',ha',-,turn'⟩ := arrive hu R'
      exact ⟨a',⟨_,_,v',ha'⟩,turn'.trans turn.symm,wait'.2.2 _ (F.events.upTo.order ha' hb' (.inr ⟨rfl,by decide⟩))⟩
    · omega

end Front

/-- **A stall has a least line.** -/
theorem front (S : Story ℓ d runs) (pl : (d.body.all fun l => plain l.2) = true) (hx : (ℓ.prog d).Executes runs G) (hang : G.HangAt D)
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
  obtain ⟨-,_,_,site,-⟩ := stepFacts ((S.tape t).step row)
  refine ⟨t,i,_,_,x,b,wait,hb,at_,pl,hx,hang,gone,fun {b' u n j y} wait' hb' => ?_,at_ ▸ (List.getElem?_eq_some_iff.mp site).1⟩
  have := min (toLex (((S.tape u).st n).pc,j)) ⟨u,n,y,b',wait',hb',rfl⟩
  rw [Prod.Lex.lt_iff] at this
  change ¬(((S.tape u).st n).pc < (ofLex z).1 ∨ ((S.tape u).st n).pc = (ofLex z).1 ∧ j < (ofLex z).2) at this
  omega

end Story
end Lachesis.Pipeline
