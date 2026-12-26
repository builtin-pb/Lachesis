import Kernels.Cast.Protocol.Debt
import Proofs.Kit.Restrict
import Proofs.Kit.LemSync
import Tools.Cert
import Kernels.Cast.Pipeline.Cells

/-! # An mbarrier used once

One maker, one phase: each party pays once, a thread by its arrival, a copy by its bytes. A wait that returned has every
payment in the history it reads, and a wait that cannot return lacks one. An `mbarrier.inval` past the phase is cut
off: no event of the phase can have seen it. -/

namespace Lachesis.Exec
variable {I : Ids} {E : Type} {G : Exec I E} {D : E → Prop}

/-- Events that hold all they read from, their issues and what they copy are an execution by themselves. -/
theorem Closed.exists (source : ∀ a l b, D b → G.rf a l b → D a) (issue : ∀ e i b, D e → G.ev e = .unit i b → D i)
    (copy : ∀ e i fp s, D e → G.ev e = .unit i ⟨fp,.copy s⟩ → D s) : ∃ H, G.Closed D H := by
  classical
  refine ⟨Cert.subOf G D,⟨⟨fun x => ?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,source,fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩
  change ((G.ev x.1).mapE _).mapE _ = _
  cases he : G.ev x.1 with
  | init | own => rfl
  | unit i b =>
    have hi := issue _ _ _ x.2 he
    obtain ⟨fp,op⟩ := b
    cases op with
    | copy s => simp [Event.mapE,Op.mapR,hi,copy _ _ _ _ x.2 he]
    | _ => simp [Event.mapE,Op.mapR,hi]

end Lachesis.Exec

namespace Lachesis.Pipeline
open Exec Protocol

variable {I : Ids} {E R : Type} [Fintype R] {G : Exec I E} {b : Batch R} {c : MbCount} {fp : List I.Loc} {z a q v : E}
  {pay : R → E → Prop} {ask : E → Prop} {i : R}

/-- One use of the mbarrier `fp` that `z` makes: `pay i` is party `i`'s payment, `ask` the waits. -/
structure Gate (G : Exec I E) (b : Batch R) (c : MbCount) (fp : List I.Loc) (z : E) (pay : R → E → Prop) (ask : E → Prop) : Prop where
  all : b.due = Finset.univ
  valid : b.Balanced (.mbar c) 0
  make : ∃ t r k, G.ev z = .own t r k (.acc ⟨fp,.fresh c⟩)
  some : fp ≠ []
  act : ∀ {i a}, pay i a → G.fp a = fp ∧ G.upd? a = .some (.mb (b.weight i) (b.bytes i))
  one : ∀ {i a a'}, pay i a → pay i a' → a = a'
  who : ∀ {i j a}, pay i a → pay j a → i = j
  wait : ∀ {q}, ask q → ∃ t r k s v, G.ev q = .own t r k (.acc ⟨fp,.read s (.wait (.parity false)) v⟩)
  cover : ∀ a, G.Writes a → ¬G.IsInit a → (∃ l ∈ fp, G.In a l) → a = z ∨ ∃ i, pay i a
  first : ∀ a, G.obj a → (∃ l ∈ fp, G.In a l) → G.Cause z a
  finite : {q | ask q}.Finite

namespace Gate

/-- Its visits: the parties' payments are the first phase, and a wait asks for it complete. -/
def trace (b : Batch R) (c : MbCount) (pay : R → E → Prop) (ask : E → Prop) : Trace Unit R E where
  kind _ := .mbar c
  batch _ _ := b
  mark _ n i a := n = 0 ∧ pay i a ∧ ∀ a', pay i a' → a = a'
  Ask _ n q := n = 1 ∧ ask q
  unique h h' := h.2.2 _ h'.2.1

theorem post (g : Gate G b c fp z pay ask) (h : pay i a) : (trace b c pay ask).Post () 0 i a :=
  ⟨by rw [trace,g.all]; exact Finset.mem_univ _,rfl,h,fun _ h' => g.one h h'⟩

variable [I.One] (g : Gate G b c fp z pay ask)
include g

private theorem same_fp (h : G.fp a = fp) : G.SameFp a z := by
  obtain ⟨t,r,k,hz⟩ := g.make
  intro l
  rw [Exec.In,Exec.In,h]
  simp [Exec.fp,hz,Ev.fp]

private theorem object : Object G z ((trace b c pay ask).Edit ()) := by
  obtain ⟨t,r,k,hz⟩ := g.make
  have fz : G.fp z = fp := by simp [Exec.fp,hz,Ev.fp]
  have real : ¬G.IsInit z := by rintro ⟨_,_,h⟩; rw [hz] at h; cases h
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ g.some
  refine ⟨⟨l,by rwa [Exec.In,fz]⟩,by simp [Exec.Writes,Exec.acc?,hz,Op.mapR,Op.writes],
    by simp [Exec.Reads,Exec.acc?,hz,Op.mapR,Op.reads],fun a wr ⟨l,ha,hz⟩ => ?_,fun a ⟨_,_,_,_,h,_⟩ => g.same_fp (g.act h).1,
    fun a ho eq => .inr (g.first a ho ⟨l,hl,(eq l).mpr (by rwa [Exec.In,fz])⟩)⟩
  by_cases ia : G.IsInit a
  · exact .inl ⟨ia,real⟩
  rcases g.cover a wr ia ⟨l,by rwa [← fz],ha⟩ with rfl|⟨i,h⟩
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨0,i,g.post h⟩)

omit [I.One] in
private theorem started : G.wv z = ((trace b c pay ask).batch () 0).state (.mbar c) 0 ∅ := by
  obtain ⟨t,r,k,hz⟩ := g.make
  simp [Exec.wv,Exec.acc?,hz,Op.mapR,trace,Batch.state,Batch.arrivals,Batch.balance,MbState.fresh]

private theorem projects : (trace b c pay ask).Projects G where
  finite := by
    have fin : {e | ∃ i, pay i e}.Finite := by
      rw [show {e | ∃ i, pay i e} = ⋃ i, {e | pay i e} by ext; simp]
      exact Set.finite_iUnion fun i => Set.Subsingleton.finite fun a h a' h' => g.one h h'
    exact (fin.union g.finite).subset fun e ⟨_,h⟩ => h.imp (fun ⟨_,i,_,_,h,_⟩ => ⟨i,h⟩) fun ⟨_,_,h⟩ => h
  object _ _ := ⟨z,g.object,g.started,fun _ _ h => by
    obtain ⟨_,_,_,_,_,he⟩ := g.wait h.2
    exact g.same_fp (by simp [Exec.fp,he,Ev.fp])⟩
  payment h := (g.act h.2.2.1).2
  operand h := by
    obtain ⟨rfl,h⟩ := h
    obtain ⟨_,_,_,_,_,he⟩ := g.wait h
    exact ⟨⟨_,_,.inl (by simp [Exec.acc?,he,Op.mapR]; exact ⟨rfl,rfl⟩)⟩,by omega⟩
  reuse h := absurd h.2.1 (Nat.succ_ne_zero _)
  valid _ _ := ⟨g.valid.positive,g.valid.contributes,g.valid.settled,g.valid.charge,g.valid.count⟩
  label h h' := ⟨h.2.1.trans h'.2.1.symm,g.who h.2.2.1 h'.2.2.1⟩

/-- **A wait that returned has every payment in the history it reads.** -/
theorem paid (ad : G.Admitted) (h : ask q) (i : R) : ∃ a, pay i a ∧ Carries G a q := by
  obtain ⟨le,all⟩ := (g.projects.matched ad).acquired (w := ()) (n := 1) (q := q) ⟨rfl,h⟩
  obtain ⟨a,p,h⟩ := all 0 le i (by rw [trace,g.all]; exact Finset.mem_univ _)
  exact ⟨a,p.2.2.1,h⟩

/-- **Every payment finds the first phase open**, so PTX defines it. -/
theorem open_ (ad : G.Admitted) (h : pay i a) :
    ∃ s : MbState, G.rv a = .mbar s ∧ s.phase = 0 ∧ ((Upd.mb (b.weight i) (b.bytes i)).eval (G.rv a)).isSome := by
  obtain ⟨paid,-,-,rv,ok⟩ := (g.projects.matched ad).atPost (g.post h)
  exact ⟨_,rv,rfl,ok⟩

omit g in
/-- **A wait that cannot return lacks a payment.** -/
theorem lacks {F : Type} {X : Exec I F} {D : F → Prop} {H : Exec I {e // D e}} {z : {e // D e}} {pay : R → {e // D e} → Prop}
    {ask : {e // D e} → Prop} (g : Gate H b c fp z pay ask) (ad : H.Admitted) {q : F} {t : I.Th} {r k s w}
    (hq : X.ev q = .own t r k (.acc ⟨fp,.read s (.wait (.parity false)) w⟩)) (stuck : X.Blocked D H q) : ∃ i, ¬∃ a, pay i a := by
  obtain ⟨_,_,_,hz⟩ := id g.make
  obtain ⟨n,lt,i,-,no⟩ := g.projects.missing (w := ()) (n := 1) ad g.object g.started
    (fun l => by simp [Exec.In,Exec.fp,hq,hz,Ev.fp]) (c := .parity false) (strength := s) (v := w)
    (by simp [Exec.acc?,hq,Op.mapR]) (.inl ⟨c,rfl,rfl,by
      obtain ⟨i,hi⟩ : b.due.Nonempty := by
        by_contra ne
        have := g.valid.positive
        simp [Finset.not_nonempty_iff_eq_empty.mp ne,Batch.arrivals] at this
      exact ⟨i,hi,fun ⟨_,_,h,_⟩ => absurd h (by decide)⟩⟩) stuck
  obtain rfl : n = 0 := by omega
  exact ⟨i,fun ⟨a,h⟩ => no ⟨a,g.post h⟩⟩

omit [I.One] [Fintype R] g in
private theorem obj_eq {D : E → Prop} {H : Exec I {e // D e}} (res : G.RestrictsTo D H) (x : {e // D e}) : H.obj x = G.obj x.1 := by
  have h := res.1 x
  unfold Exec.obj Exec.acc?
  rw [← h]
  cases H.ev x with
  | init => rfl
  | own t r k x =>
    cases x with
    | acc a => obtain ⟨fp,op⟩ := a; cases op <;> first | rfl | (cases ‹Use _› <;> rfl)
    | _ => rfl
  | unit i a => obtain ⟨fp,op⟩ := a; cases op <;> rfl

omit g in
/-- **What the phase saw is there with what came after it.** The gate of a closed part of an execution, one that leaves
out the mbarrier's end, holds of the execution. -/
theorem within (ad : G.Admitted) {D : E → Prop} (gate : ∀ H, G.Closed D H → H.Admitted → ∃ z, Gate H b c fp z (fun i a => pay i a.1) (fun q => ask q.1))
    (source : ∀ a l b, D b → G.rf a l b → D a) (issue : ∀ e i b, D e → G.ev e = .unit i b → D i)
    (copy : ∀ e i fp s, D e → G.ev e = .unit i ⟨fp,.copy s⟩ → D s) :
    (∀ q, D q → ask q → ∀ i, ∃ a, D a ∧ pay i a ∧ Carries G a q) ∧
      ∀ i a, D a → pay i a → ∃ s : MbState, G.rv a = .mbar s ∧ s.phase = 0 ∧ ((Upd.mb (b.weight i) (b.bytes i)).eval (G.rv a)).isSome := by
  obtain ⟨H,cl⟩ := Closed.exists source issue copy
  have hd := cl.admitted ad
  obtain ⟨z,g⟩ := gate H cl hd
  have obj := obj_eq cl.res
  have fp_ (x) := (cl.res.agree x).1
  refine ⟨fun q dq hq i => ?_,fun i a da h => ?_⟩
  · obtain ⟨a,h,path⟩ := g.paid hd (q := ⟨q,dq⟩) hq i
    refine ⟨a.1,a.2,h,?_⟩
    have ho : H.obj a = true := (update_facts (g.act h).2 rfl).2.2.1
    have hop {x y} (hx : H.obj x = true) (st : H.ReadsFrom x y ∧ H.AtomicWith x y ∧ H.obj y) :
        G.ReadsFrom x.1 y.1 ∧ G.AtomicWith x.1 y.1 ∧ G.obj y.1 := by
      obtain ⟨⟨⟨l,hf⟩,all⟩,at_,hy⟩ := st
      refine ⟨⟨⟨l,(cl.rf ..).mp hf⟩,fun l h => (cl.rf ..).mp (all l (by rwa [Exec.In,fp_]))⟩,.inr ⟨by rw [← obj,hx],by rw [← obj,hy],?_⟩,by rw [← obj,hy]⟩
      have : H.SameFp x y := by
        rcases at_ with m|m
        · obtain ⟨w,r,-⟩ := hd.wf.rf_wf _ _ _ hf
          exact (m.2.2 (.inr w) (.inl r)).1
        · exact m.2.2
      intro l
      have := this l
      rwa [Exec.In,Exec.In,fp_,fp_] at this
    have : ∀ y, Carries H a y → Carries G a.1 y.1 ∧ H.obj y = true := fun y path => by
      induction path with
      | single st => exact ⟨.single (hop ho st),st.2.2⟩
      | tail _ st ih => exact ⟨ih.1.tail (hop ih.2 st),st.2.2⟩
    exact (this _ path).1
  · obtain ⟨s,rv,ok⟩ := g.open_ hd (a := ⟨a,da⟩) h
    rw [(cl.res.agree ⟨a,da⟩).2.2.2.2.1] at rv ok
    exact ⟨s,rv,ok⟩

/-- What read from one of `V`, at any remove. -/
def Stained (G : Exec I E) (V : E → Prop) (e : E) : Prop := ∃ v, V v ∧ Relation.ReflTransGen (fun a b => ∃ l, G.rf a l b) v e

omit g in
/-- **The mbarrier's end changes nothing before it.** The one who ends it (`V`) waited first, so no wait and no payment
can have read from the end, and the gate holds as if it were not there. -/
theorem ended (ad : G.Admitted) {V : E → Prop} (lone : ∀ v w, V v → V w → v = w) (apart : ∀ q, ask q → ¬V q)
    (gate : ∀ D H, G.Closed D H → H.Admitted → (∀ e, D e → ¬V e) → (∀ e, ¬Stained G V e → D e) → ∃ z, Gate H b c fp z (fun i a => pay i a.1) (fun q => ask q.1))
    (issue : ∀ e i b, Stained G V i → G.ev e ≠ .unit i b) (copy : ∀ e i f s, Stained G V s → G.ev e ≠ .unit i ⟨f,.copy s⟩)
    (before : ∀ v, V v → ∃ x, ask x ∧ G.Before x v) (after : ∀ v x l, V v → ask x → ¬G.rf v l x)
    (source : ∀ x w l, ask x → G.rf w l x → V w ∨ (∃ i, pay i w) ∨ ¬G.Reads w) (one : ∀ i a a', pay i a → pay i a' → a = a') :
    (∀ q, ask q → ∀ i, ∃ a, pay i a ∧ Carries G a q) ∧
      ∀ i a, pay i a → ∃ s : MbState, G.rv a = .mbar s ∧ s.phase = 0 ∧ ((Upd.mb (b.weight i) (b.bytes i)).eval (G.rv a)).isSome := by
  obtain ⟨paid,ok⟩ := within (D := fun e => ¬Stained G V e) ad
    (fun H cl hd => gate _ H cl hd (fun e he hv => he ⟨e,hv,.refl⟩) fun _ h => h)
    (fun a l b hb hf ⟨v,hv,path⟩ => hb ⟨v,hv,path.tail ⟨l,hf⟩⟩) (fun e i b _ he hi => issue e i b hi he)
    (fun e i f s _ he hs => copy e i f s hs he)
  have dep {v x} (path : Relation.ReflTransGen (fun a b => ∃ l, G.rf a l b) v x) :
      Relation.ReflTransGen (fun a b => G.Enables a b ∨ G.Dep a b) v x := path.lift id fun _ _ h => .inr (.inr h)
  have pays (i a) (h : pay i a) : ¬Stained G V a := by
    rintro ⟨v,hv,path⟩
    obtain ⟨x,hx,bx⟩ := before v hv
    have clear : ¬Stained G V x := by
      rintro ⟨w,hw,path⟩
      obtain rfl := lone v w hv hw
      exact ad.noThinAir v (Relation.TransGen.trans_right (dep path) bx)
    obtain ⟨a',ha',hp,-⟩ := paid x clear hx i
    exact ha' (one _ _ _ hp h ▸ ⟨v,hv,path⟩)
  refine ⟨fun q hq i => ?_,fun i a h => ok i a (pays i a h) h⟩
  have clear : ¬Stained G V q := by
    rintro ⟨v,hv,path⟩
    rcases Relation.ReflTransGen.cases_tail path with rfl|⟨w,path,l,hf⟩
    · exact apart _ hq hv
    rcases source q w l hq hf with h|⟨i,h⟩|h
    · exact after w q l h hq hf
    · exact pays i w h ⟨v,hv,path⟩
    · rcases Relation.ReflTransGen.cases_tail path with rfl|⟨x,-,l',hf'⟩
      · exact after _ q l hv hq hf
      · exact h (ad.wf.rf_wf _ _ _ hf').2.1
  obtain ⟨a,-,h,path⟩ := paid q clear hq i
  exact ⟨a,h,path⟩

end Gate

/-! ## The mbarrier is safe -/

/-- What touches the mbarrier besides its maker: its end, a payment, or a look at the phase. -/
inductive Touches (G : Exec I E) (V : E → Prop) (pay : R → E → Prop) (e : E) : Prop
  | drop {p s v} : V e → G.acc? e = some ⟨p,.rmw s .inval none v⟩ → Touches G V pay e
  | pay {j : R} : pay j e → Touches G V pay e
  | test {s k v} : G.acc? e = some ⟨.thread,.read s (.test (.parity k)) v⟩ → Touches G V pay e
  | wait {s k v} : G.acc? e = some ⟨.thread,.read s (.wait (.parity k)) v⟩ → Touches G V pay e

omit [Fintype R] in
/-- **An mbarrier used once is safe, its end included**: made before all else, ended after all else, and in between
stepped by payments that find its phase open. -/
theorem mbarrier_cell {V : E → Prop} {done : Prop} {l : I.Loc} (ad : G.Admitted)
    (hz : G.acc? z = some ⟨.thread,.fresh c⟩) (fz : G.fp z = fp) (hl : l ∈ fp)
    (touch : ∀ e, ¬G.IsInit e → ∀ l ∈ fp, G.In e l → e = z ∨ G.fp e = fp ∧ Touches G V pay e)
    (act : ∀ i a, pay i a → ∃ m n s, G.upd? a = .some (.mb m n) ∧ G.rv a = .mbar s ∧ ((Upd.mb m n).eval (G.rv a)).isSome)
    (made : ∀ e, ¬G.IsInit e → G.fp e = fp → e ≠ z → G.Cause z e) (over : ∀ v e, V v → ¬G.IsInit e → G.fp e = fp → e ≠ v → G.Cause e v)
    (start : ∀ w, G.IsInit w → ∀ l ∈ fp, G.In w l → G.wv w = .leftover) (space : G.space l = .shared) (near : ∀ {e}, ¬G.Remote e l) : G.Cell l done := by
  have real {e o} (h : G.acc? e = some o) : ¬G.IsInit e := (acc_mem h).1
  have zw : G.Writes z ∧ ¬G.Reads z := by
    have := real hz
    unfold Exec.Writes Exec.Reads
    cases he : G.ev z <;> [exact (this ⟨_,_,he⟩).elim; skip; skip] <;> simp [hz,Op.writes,Op.reads]
  have step {e} (t : Touches G V pay e) : G.Reads e ∧ (V e ∨ G.obj e) := by
    cases t with
    | drop hv h => exact ⟨by simp [Exec.Reads,h,Op.reads],.inl hv⟩
    | pay h => obtain ⟨_,_,_,up,-⟩ := act _ _ h; exact ⟨(update_facts up rfl).1,.inr (update_facts up rfl).2.2.1⟩
    | test h | wait h => exact ⟨by simp [Exec.Reads,h,Op.reads],.inr (by simp [Exec.obj,h,Op.obj,Cond.obj])⟩
  -- nothing but the end leaves the mbarrier without its object
  have state {w} (t : w = z ∨ Touches G V pay w) (hw : G.Writes w) : (V w ∧ ∃ p s v, G.acc? w = some ⟨p,.rmw s .inval none v⟩) ∨ ∃ s, G.wv w = .mbar s := by
    rcases t with rfl|t
    · have := real hz
      refine .inr ⟨.fresh c.1,?_⟩
      unfold Exec.wv
      cases he : G.ev w <;> [exact (this ⟨_,_,he⟩).elim; skip; skip] <;> simp only [hz]
    cases t with
    | drop hv h => exact .inl ⟨hv,_,_,_,h⟩
    | pay h =>
      obtain ⟨m,n,s,up,rv,ok⟩ := act _ _ h
      rw [(update_facts up rfl).2.2.2]
      rw [rv] at ok ⊢
      simp only [Upd.eval,Upd.mbStep] at ok ⊢
      split at ok <;> simp_all
    | test h | wait h =>
      have := real h
      unfold Exec.Writes at hw
      cases he : G.ev w <;> [exact (this ⟨_,_,he⟩).elim; skip; skip] <;> simp [he,h,Op.writes] at hw
  have source {r w l} (hl : l ∈ fp) (t : G.fp r = fp ∧ Touches G V pay r) (hf : G.rf w l r) : ∃ s, G.wv w = .mbar s := by
    obtain ⟨hw,rd,hin,-⟩ := ad.wf.rf_wf _ _ _ hf
    have cz := made r rd.not_init t.1 fun e => zw.2 (e ▸ rd)
    by_cases iw : G.IsInit w
    · exact (ad.no_read_init hf iw zw.1 (by rw [Exec.In,fz]; exact hl) (real hz) (fun e => zw.2 (e ▸ rd)) cz).elim
    have tw := touch w iw l hl hin
    refine (state (tw.imp_right (·.2)) hw).resolve_left fun ⟨hv,_⟩ => ?_
    exact ad.not_cause_rf hf (over w r hv rd.not_init t.1 fun e => ad.rf_self (e ▸ hf) (e ▸ rd.not_init))
  have value {r} (t : G.fp r = fp ∧ Touches G V pay r) : ∃ s, G.rv r = .mbar s := by
    have rd := (step t.2).1
    obtain ⟨w,hf⟩ := ad.wf.rf_total r l rd (by rw [Exec.In,t.1]; exact hl)
    rcases ad.wf.rv_wf r rd with ⟨-,w',l',hf',eq⟩|⟨-,parts⟩
    · obtain ⟨s,hs⟩ := source (t.1 ▸ (ad.wf.rf_wf _ _ _ hf').2.2.2) t hf'; exact ⟨s,eq.trans hs⟩
    · obtain ⟨s,hs⟩ := source hl t hf
      have := (parts w l hf).1
      rw [hs] at this; cases this
  refine ⟨fun {a b} hne _ _ hi hj ha hb _ => ?_,fun {r w} _ hf => ?_,fun {e} hi _ he op ho => ?_,fun {a b} hc _ ho hw hj ha hb => ?_,
    fun _ _ _ _ => by simp [space],fun _ {_} hr => (near hr).elim,fun _ {a} hw hi ha _ => ?_⟩
  · rcases touch a hi l hl ha with rfl|⟨fa,ta⟩ <;> rcases touch b hj l hl hb with rfl|⟨fb,tb⟩
    · exact (hne rfl).elim
    · exact .inr (.inl (made b hj fb hne.symm))
    · exact .inr (.inr (made a hi fa hne))
    rcases (step ta).2 with va|oa
    · exact .inr (.inr (over a b va hj fb hne.symm))
    rcases (step tb).2 with vb|ob
    · exact .inr (.inl (over b a vb hi fa hne))
    · exact .inl (.inr ⟨oa,ob,fun _ => by rw [Exec.In,Exec.In,fa,fb]⟩)
  · obtain ⟨-,rd,-,hin⟩ := ad.wf.rf_wf _ _ _ hf
    obtain ⟨s,hs⟩ := source hl ((touch r rd.not_init l hl hin).resolve_left fun e => zw.2 (e ▸ rd)) hf
    rw [hs]; nofun
  · rcases touch e hi l hl he with rfl|⟨fe,t⟩
    · rw [hz] at ho; cases ho; rfl
    obtain ⟨s,hs⟩ := value ⟨fe,t⟩
    cases t with
    | pay h =>
      obtain ⟨m,n,-,up,-,ok⟩ := act _ _ h
      unfold Exec.upd? at up
      split at up <;> cases up
      rename_i h
      rw [h] at ho; cases ho
      simp only [Exec.rv,h,Option.bind_some,Op.rv?,Option.getD_some] at ok
      exact ok
    | drop _ h | test h | wait h =>
      rw [h] at ho; cases ho
      simp only [Exec.rv,h,Option.bind_some,Op.rv?,Option.getD_some] at hs
      subst hs; rfl
  · obtain rfl := (touch b hj l hl hb).resolve_right fun t => hw.2 (step t.2).1
    by_cases hi : G.IsInit a
    · rw [start a hi l hl ha] at ho; cases ho
    have ne : a ≠ b := by rintro rfl; exact ad.wf.co_irrefl _ hc
    obtain ⟨hwa,hwb,-⟩ := ad.wf.co_wf _ _ hc
    exact ad.co_cycle hc (ad.co_of_cause hwb hwa ⟨_,hb,ha⟩ ne.symm (made a hi ((touch a hi l hl ha).resolve_left ne).1 ne))
  · have t := touch a hi l hl ha
    rcases state (t.imp_right (·.2)) hw with ⟨-,_,_,_,h⟩|⟨s,hs⟩
    · obtain ⟨s,rv⟩ := value (t.resolve_left (by rintro rfl; rw [hz] at h; cases h))
      simp only [Exec.rv,h,Option.bind_some,Op.rv?,Option.getD_some] at rv
      subst rv
      unfold Exec.wv
      cases he : G.ev a <;> [exact (hi ⟨_,_,he⟩).elim; skip; skip] <;> simp only [h] <;> rfl
    · rw [hs]; rfl

end Lachesis.Pipeline
