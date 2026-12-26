import Proofs.Kit.FaultReach

/-!
# What must be shared across a first failure

For a thread's own coherent accesses, a read cannot return an effect issued by
that thread after a failure, but a noncoherent load can. The remaining byte case has two distinct threads. This
turns a proof about read-only inputs and private writes into a projection to
ordinary failure. The argument also covers a record at the failed line itself.
-/

namespace Lachesis.Prog

set_option linter.unusedSectionVars false

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] [DecidableEq R]
  {host : HostProgram Clu L} {P : Prog Th Cta Clu L R host} {rs pre : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L host) E}

private theorem own_access {name : E → Name Th L}
    (hn : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name))
    (hu : ∀ t, ∀ r ∈ rs t, r.unit = []) {w : E} {a : Th × Nat}
    (rec : (name w).record = some a) (mem : G.IsMemOp w) :
    ∃ k j x, ownAt rs a.1 a.2 k j = some (.acc x) ∧ G.ev w = .own a.1 a k (.acc x) := by
  rcases name_cases hn (fun t _ r h => hu t r (List.mem_of_getElem? h)) w with
    ⟨_,he,_⟩ | ⟨t,i,k,j,x,he,atw,ev⟩ <;> rw [he] at rec
  · contradiction
  obtain rfl := Option.some.inj rec
  cases x with
  | acc x => exact ⟨k,j,x,atw,ev⟩
  | _ => simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,ev] at mem

/-- Only a noncoherent read can read a later write of its own thread. -/
private theorem backward [(ids Th Cta Clu L host).One] {w r : E} {l : L} {t : Th} {i i' k k' : Nat}
    {a b : Access L Empty .thread} (ha : G.Admitted) (po : G.po r w) (rf : G.rf w l r)
    (hw : G.ev w = .own t (t,i) k (.acc a)) (hr : G.ev r = .own t (t,i') k' (.acc b)) :
    ∃ v, b.op = .nc v := by
  by_contra no
  have cause := ha.po_acc_cause po hr hw (Exec.proxy_own hr fun fp v h => no ⟨v, by cases h; rfl⟩)
    (Exec.proxy_own hw fun fp v h => by
      cases h
      simpa [Exec.Writes,Exec.acc?,hw,Op.mapR,Op.writes] using (ha.wf.rf_wf w l r rf).1)
  exact ha.not_cause_rf rf cause

/-- A new failure without unit effects needs a meeting across the cut or a byte
written beyond it. In the latter case either another thread reads that byte or a
noncoherent read takes it. These are positions in the
issued records, with the read strictly in an ordinary local prefix. -/
theorem Stuck.ordinary_or_sharing [(ids Th Cta Clu L host).One] (new : pre ≠ rs)
    (hb : ∀ t, ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ rs t = pre t ++ tail ∧ (tail ≠ [] → Halt (P.env t) (pre t) s))
    (hm : P.Met rs) (hs : P.Scheduled rs) (hx : P.Executes rs G) (ha : G.Admitted)
    (hu : ∀ t, ∀ r ∈ rs t, r.unit = []) :
    P.OrdinaryFailure ∨
      (∃ a b, Contributes rs a b ∧ (pre a.1).length ≤ a.2 ∧ b.2 < (pre b.1).length) ∨
      ∃ t i k j a u i' k' j' b l, (pre t).length ≤ i ∧ i' < (pre u).length ∧
        ownAt rs t i k j = some (.acc a) ∧ ownAt pre u i' k' j' = some (.acc b) ∧
        a.op.writes ∧ b.op.reads ∧ l ∈ a.fp ∧ l ∈ b.fp ∧
        (t ≠ u ∨ ∃ v, b.op = .nc v) := by
  rcases Stuck.cut new hb hm hs hx ha with old|⟨name,_,hn,⟨t,i⟩,⟨u,i'⟩,sup,le,lt⟩
  · exact .inl old
  right
  rcases sup.2 with ⟨w,l,r,rf,fw,fr⟩|meet
  case inr => exact .inl ⟨_,_,meet,le,lt⟩
  obtain ⟨hw,hr,wl,rl⟩ := ha.wf.rf_wf _ _ _ rf
  obtain ⟨k,j,a,atw,ew⟩ := own_access hn hu fw (.inr hw)
  obtain ⟨k',j',b,atr,er⟩ := own_access hn hu fr (.inl hr)
  dsimp only at le lt atw atr ew er
  obtain ⟨_,_,_,e,_⟩ := hb u
  rw [ownAt,e,List.getElem?_append_left lt] at atr
  refine .inr ⟨t,i,k,j,a,u,i',k',j',b,l,le,lt,atw,atr,?_,?_,?_,?_,?_⟩
  · rcases a with ⟨fp,o⟩
    cases o <;> simp [Exec.Writes,Exec.acc?,ew,Op.mapR,Op.writes] at hw ⊢
  · rcases b with ⟨fp,o⟩
    cases o <;> simp [Exec.Reads,Exec.acc?,er,Op.mapR,Op.reads] at hr ⊢
  · simpa [Exec.In,Exec.fp_own ew,Ev.fp] using wl
  · simpa [Exec.In,Exec.fp_own er,Ev.fp] using rl
  by_cases eq : t = u
  · subst u
    obtain ⟨_,_,_,_,ro,_⟩ := hx
    exact .inr (backward ha (po_own ro er ew (.inl (lt.trans_le le))) rf ew er)
  exact .inl eq

#print axioms Stuck.ordinary_or_sharing

/-- Only the writing thread may read a byte in its write domain. Readers of such
bytes use coherent operations. Shared read-only inputs require no owner. This
restricts only the records in question, allowing an execution-specific domain. -/
def Isolated (own : Th → L → Prop) (t : Th) (r : StepOut L) : Prop :=
  r.unit = [] ∧ ∀ e ∈ r.own.flatten, match e with
    | .meet .. => False
    | .acc a => (a.op.writes → ∀ l ∈ a.fp, own t l) ∧
        (a.op.reads → ∀ l ∈ a.fp, ∀ u, own u l → u = t ∧ ∀ v, a.op ≠ .nc v)
    | _ => True

private theorem at_isolated {own : Th → L → Prop} {t : Th} {i k j : Nat} {x : Ev L}
    (hi : ∀ t, ∀ r ∈ rs t, Isolated own t r) (h : ownAt rs t i k j = some x) :
    ∃ r, Isolated own t r ∧ x ∈ r.own.flatten := by
  simp only [ownAt,Option.bind_eq_some_iff] at h
  obtain ⟨r,hr,st,hs,hx⟩ := h
  exact ⟨r,hi t r (List.mem_of_getElem? hr),List.mem_flatten.mpr
    ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hx⟩⟩

/-- Recover an ordinary failure from ownership on the issued records. Neither the
alignment of the accesses nor a bound on the number of threads is needed. -/
theorem Stuck.ordinary_of_isolated [(ids Th Cta Clu L host).One] (new : pre ≠ rs)
    (hb : ∀ t, ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ rs t = pre t ++ tail ∧ (tail ≠ [] → Halt (P.env t) (pre t) s))
    (hm : P.Met rs) (hs : P.Scheduled rs) (hx : P.Executes rs G) (ha : G.Admitted)
    {own : Th → L → Prop} (hi : ∀ t, ∀ r ∈ rs t, Isolated own t r) : P.OrdinaryFailure := by
  rcases Stuck.ordinary_or_sharing new hb hm hs hx ha (fun t r hr => (hi t r hr).1) with
    old|⟨a,b,⟨_,_,_,_,_,_,_,_,_,ho,_⟩,_⟩|⟨t,i,k,j,a,u,i',k',j',b,l,_,lt,hw,hr,wr,rd,wl,rl,bad⟩
  · exact old
  · obtain ⟨_,yes,mem⟩ := at_isolated hi ho
    exact False.elim (yes.2 _ mem)
  obtain ⟨_,_,_,he,_⟩ := hb u
  have heq : ownAt rs u i' k' j' = some (.acc b) := by
    rw [ownAt,he,List.getElem?_append_left lt]
    exact hr
  obtain ⟨_,ws,mw⟩ := at_isolated hi hw
  obtain ⟨_,rs',mr⟩ := at_isolated hi heq
  have owned : own t l := (ws.2 _ mw).1 wr l wl
  obtain ⟨eq,coherent⟩ := (rs'.2 _ mr).2 rd l rl t owned
  obtain ⟨v,hv⟩ := bad.resolve_left (fun ne => ne eq)
  exact (coherent v hv).elim

theorem all_records {next : TState R → StepOut L → TState R → Prop} {s z : TState R}
    {xs : List (StepOut L)} {p : StepOut L → Prop}
    (h : RunBy next s xs z) (step : ∀ a x b, next a x b → p x) : ∀ x ∈ xs, p x := by
  induction xs generalizing s with
  | nil => simp
  | cons r xs ih =>
    obtain ⟨v,hv,hr⟩ := h
    intro x mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact step _ _ _ hv
    exact ih hr x mem

/-- If isolation follows from each individual valid step, effects issued past a failure cannot introduce one. -/
theorem undefined_iff_of_isolated [(ids Th Cta Clu L host).One] {own : Th → L → Prop}
    (step : ∀ t s r u, Valid (P.env t) s r u → Isolated own t r) :
    P.Undefined ↔ P.OrdinaryFailure := by
  refine ⟨fun hu => ?_,OrdinaryFailure.undefined⟩
  obtain old|⟨pre,rs,new,hi,hb,E,G,hx,ha⟩ := hu.crossed
  · exact old
  refine Stuck.ordinary_of_isolated new (fun t => ?_) hi.2.1 hi.2.2 hx ha (own := own) fun t r mem => ?_
  · obtain ⟨s,tail,hr,he,k⟩ := hb t
    exact ⟨s,tail,hr,he,fun ne => (k ne).halt⟩
  obtain ⟨z,run⟩ := hi.1 t
  refine all_records run ?_ r mem
  rintro a q b (valid|fails)
  · exact step t _ _ _ valid
  obtain rfl|⟨_,q,_,valid,rfl⟩ := fails.record
  · simp [Isolated,StepOut.fail]
  · obtain ⟨hu,ok⟩ := step t _ _ _ valid
    refine ⟨hu,fun e he => ?_⟩
    simp only [StepOut.fail,List.flatten_append,List.mem_append] at he
    rcases he with he|he
    · exact ok e he
    · obtain rfl : e = .fail := by simpa using he
      trivial

/-- In particular, a lone thread needs no per-address separation proof. -/
theorem undefined_iff_single [(ids Th Cta Clu L host).One] [Subsingleton Th]
    (step : ∀ t s r u, Valid (P.env t) s r u → r.unit = [] ∧ ∀ e ∈ r.own.flatten,
      (∀ l x v, e ≠ .meet l x v) ∧ (∀ fp v, e ≠ .acc ⟨fp,.nc v⟩)) :
    P.Undefined ↔ P.OrdinaryFailure := by
  refine undefined_iff_of_isolated (own := fun _ _ => True) (fun t s r u hv => ?_)
  obtain ⟨hu,ok⟩ := step t s r u hv
  refine ⟨hu,fun e mem => ?_⟩
  obtain ⟨mt,nc⟩ := ok e mem
  cases e with
  | meet l x v => exact mt l x v rfl
  | acc a =>
    refine ⟨fun _ _ _ => trivial,fun _ _ _ _ _ => ⟨Subsingleton.elim ..,fun v eq => nc a.fp v ?_⟩⟩
    cases a
    cases eq
    rfl
  | _ => trivial

#print axioms Stuck.ordinary_of_isolated
#print axioms undefined_iff_of_isolated
#print axioms undefined_iff_single

end Lachesis.Prog
