import Proofs.Kit.FaultReach

/-!
# What must be shared across a first failure

For a thread's own coherent accesses, a read cannot return an effect issued by
that thread after a failure. For a noncoherent load even this is only possible
with partial overlap. The remaining byte case has two distinct threads. This
turns a proof about read-only inputs and private writes into a projection to
ordinary failure. The argument also covers a record at the failed line itself.
-/

namespace Lachesis.Prog

set_option linter.unusedSectionVars false

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] [DecidableEq R]
  {P : Prog Th Cta Clu L R} {rs pre : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}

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

/-- Not even a noncoherent read can read a later write of the same thread
with the same footprint. Program order and communication order would cycle. -/
private theorem backward {w r : E} {l : L} {t : Th} {i i' k k' : Nat}
    {a b : Access L Empty .thread} (ha : G.Admitted) (po : G.po r w) (rf : G.rf w l r)
    (hw : G.ev w = .own t (t,i) k (.acc a)) (hr : G.ev r = .own t (t,i') k' (.acc b)) :
    (∃ v, b.op = .nc v) ∧ ¬(∀ x, x ∈ a.fp ↔ x ∈ b.fp) := by
  have base := (Exec.CausalPo.ordinary po (by rw [Exec.tcgen05,hr]) (by rw [Exec.tcgen05,hw])).base
  have cause := ha.base_cause base (by rw [Exec.proxy,hr]) (by rw [Exec.proxy,hw])
  have nc : G.IsNc r := Classical.byContradiction fun no => ha.not_cause_rf rf no cause
  obtain ⟨_,_,_,fp,v,hv⟩ := nc
  rw [hr] at hv
  cases hv
  refine ⟨⟨v,rfl⟩,fun overlap => ?_⟩
  have same : G.SameFp w r := by
    intro x
    rw [Exec.In,Exec.In,Exec.fp,Exec.fp,hw,hr]
    exact overlap x
  let S := fun z => z = r ∨ z = w
  have strong : ∀ x y, S x → S y → G.MorallyStrong x y := by
    rintro _ _ (rfl|rfl) (rfl|rfl)
    · exact ⟨.inl ⟨t,_,_,_,_,_,_,hr,hr⟩,rfl,fun _ _ _ => Iff.rfl⟩
    · exact ⟨.inl ⟨t,_,_,_,_,_,_,hr,hw⟩,by rw [Exec.proxy,Exec.proxy,hw,hr],
        fun _ _ x => (same x).symm⟩
    · exact ⟨.inl ⟨t,_,_,_,_,_,_,hw,hr⟩,by rw [Exec.proxy,Exec.proxy,hw,hr],fun _ _ => same⟩
    exact ⟨.inl ⟨t,_,_,_,_,_,_,hw,hw⟩,rfl,fun _ _ _ => Iff.rfl⟩
  exact ha.scPerLoc S (fun a b => .inl (strong a b a.property b.property)) ⟨r,.inl rfl⟩
    (.tail (b := ⟨w,.inr rfl⟩) (.single (.inl po)) (.inr (.inl ⟨l,rf⟩)))

/-- A new failure without unit effects needs a meeting across the cut or a byte
written beyond it. In the latter case either another thread reads that byte or a
noncoherent read takes it with incomplete overlap. These are positions in the
issued records, with the read strictly in an ordinary local prefix. -/
theorem Stuck.ordinary_or_sharing (h : P.Stuck pre)
    (hb : ∀ t, ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ rs t = pre t ++ tail)
    (hm : P.Met rs) (hs : P.Scheduled rs) (hx : P.Executes rs G) (ha : G.Admitted)
    (hu : ∀ t, ∀ r ∈ rs t, r.unit = []) :
    P.OrdinaryFailure ∨
      (∃ a b, Contributes rs a b ∧ (pre a.1).length ≤ a.2 ∧ b.2 < (pre b.1).length) ∨
      ∃ t i k j a u i' k' j' b l, (pre t).length ≤ i ∧ i' < (pre u).length ∧
        ownAt rs t i k j = some (.acc a) ∧ ownAt pre u i' k' j' = some (.acc b) ∧
        a.op.writes ∧ b.op.reads ∧ l ∈ a.fp ∧ l ∈ b.fp ∧
        (t ≠ u ∨ (∃ v, b.op = .nc v) ∧ ¬(∀ x, x ∈ a.fp ↔ x ∈ b.fp)) := by
  rcases h.cut hb hm hs hx ha with old|⟨name,_,hn,⟨t,i⟩,⟨u,i'⟩,sup,le,lt⟩
  · exact .inl old
  right
  rcases sup.2 with ⟨w,l,r,rf,fw,fr⟩|meet
  case inr => exact .inl ⟨_,_,meet,le,lt⟩
  obtain ⟨hw,hr,wl,rl⟩ := ha.wf.rf_wf _ _ _ rf
  obtain ⟨k,j,a,atw,ew⟩ := own_access hn hu fw (.inr hw)
  obtain ⟨k',j',b,atr,er⟩ := own_access hn hu fr (.inl hr)
  dsimp only at le lt atw atr ew er
  obtain ⟨_,_,_,e⟩ := hb u
  rw [ownAt,e,List.getElem?_append_left lt] at atr
  refine .inr ⟨t,i,k,j,a,u,i',k',j',b,l,le,lt,atw,atr,?_,?_,?_,?_,?_⟩
  · rcases a with ⟨fp,o⟩
    cases o <;> simp [Exec.Writes,Exec.acc?,ew,Op.mapR,Op.writes] at hw ⊢
  · rcases b with ⟨fp,o⟩
    cases o <;> simp [Exec.Reads,Exec.acc?,er,Op.mapR,Op.reads] at hr ⊢
  · rw [Exec.In,Exec.fp,ew] at wl; exact wl
  · rw [Exec.In,Exec.fp,er] at rl; exact rl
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
theorem Stuck.ordinary_of_isolated (h : P.Stuck pre)
    (hb : ∀ t, ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ rs t = pre t ++ tail)
    (hm : P.Met rs) (hs : P.Scheduled rs) (hx : P.Executes rs G) (ha : G.Admitted)
    {own : Th → L → Prop} (hi : ∀ t, ∀ r ∈ rs t, Isolated own t r) : P.OrdinaryFailure := by
  rcases h.ordinary_or_sharing hb hm hs hx ha (fun t r hr => (hi t r hr).1) with
    old|⟨a,b,⟨_,_,_,_,_,_,_,_,_,ho,_⟩,_⟩|⟨t,i,k,j,a,u,i',k',j',b,l,_,lt,hw,hr,wr,rd,wl,rl,bad⟩
  · exact old
  · obtain ⟨_,yes,mem⟩ := at_isolated hi ho
    exact False.elim (yes.2 _ mem)
  obtain ⟨_,_,_,he⟩ := hb u
  have heq : ownAt rs u i' k' j' = some (.acc b) := by
    rw [ownAt,he,List.getElem?_append_left lt]
    exact hr
  obtain ⟨_,ws,mw⟩ := at_isolated hi hw
  obtain ⟨_,rs',mr⟩ := at_isolated hi heq
  have owned : own t l := (ws.2 _ mw).1 wr l wl
  obtain ⟨eq,coherent⟩ := (rs'.2 _ mr).2 rd l rl t owned
  obtain ⟨⟨v,hv⟩,_⟩ := bad.resolve_left (fun ne => ne eq)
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
theorem undefined_iff_of_isolated {own : Th → L → Prop}
    (step : ∀ t s r u, Valid (P.env t) s r u → Isolated own t r) :
    P.Undefined ↔ P.OrdinaryFailure := by
  refine ⟨?_,OrdinaryFailure.undefined⟩
  rintro ⟨pre,h,rs,hb,hm,hs,E,G,hx,ha⟩
  refine h.ordinary_of_isolated (fun t => ?_) hm hs hx ha (own := own) ?_
  · obtain ⟨s,tail,hr,he,_⟩ := hb t
    exact ⟨s,tail,hr,he⟩
  intro t r mem
  obtain ⟨s,tail,hr,he,how⟩ := hb t
  rw [he] at mem
  rcases List.mem_append.mp mem with prior|later
  · exact all_records hr (step t) _ prior
  rcases how with rfl|⟨_,z,run⟩
  · simp at later
  refine all_records run ?_ r later
  rintro a q b (valid|⟨_,rfl,_⟩)
  · exact step t _ _ _ valid
  · simp [Isolated]

/-- In particular, a lone thread needs no per-address separation proof. -/
theorem undefined_iff_single [Subsingleton Th]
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
