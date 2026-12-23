import Proofs.Kit.Barriers.Access.Physical
import Proofs.Kit.Barriers.Trace.Footprints
import Proofs.Kit.Loops

/-!
# A CTA's named words need no data-layout assumptions

A window can select a byte or cell, never a CTA barrier. Reuse the
step footprint proof. Off the bar instruction its only imprecision
here is the allowance for the unused barrier field of the environment.
-/

namespace Lachesis

open Front Exec.Protocol Prog Flow.Barriers

namespace Warp

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {c : Nat} {b : BarId}

def windowLoc (l : Loc) := l matches .byte .. | .cell .. | .heap ..

/-- A window reaches only addresses, including the host allocations. -/
theorem located {w : Win} {al n : Nat} {l : Loc}
    (hit : ((ℓ.prog d).env t).locate w al n = some l) :
    windowLoc l := by
  change ℓ.locate d t.1 t.2 w al n = _ at hit
  have variable_loc {v : Vars} {c t : Nat} {s : Space} {p : Nat} (h : v.locate c t s al p = some l) :
      windowLoc l := by
    obtain ⟨_,_,eq⟩ := List.exists_of_findSome?_eq_some h
    split at eq <;> cases eq
    rfl
  have var : (d.vars ℓ.dyn).locateIn (ℓ.clusters) t.1 t.2 w al n = some l → windowLoc l := by
    intro h
    by_cases hg : w = .generic
    · subst w
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact variable_loc h
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;> first | exact absurd rfl hg | exact variable_loc h | (cases h; rfl)
  have alloc : ℓ.allocLoc al n = some l → windowLoc l := by
    intro h
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h
    rfl
  simp only [KLaunch.locate] at hit
  split at hit <;> first
    | exact var hit
    | (split at hit
       · cases hit; exact var ‹_›
       · exact alloc hit)

private theorem redirect {e : Env Reg Loc} {s : TState Reg} {i : Instr Reg} {z : Choice i} :
    Instr.step {e with bar := fun _ => e.meet 0} s i z = Instr.step e s i z ∨
      ∃ addr n wait, i = .bar addr n wait := by
  cases i <;> try (left; rfl)
  case bar => exact .inr ⟨_,_,_,rfl⟩
  all_goals
    left
    have val : TState.val (R := Reg) {e with bar := fun _ => e.meet 0} = TState.val e := by
      funext s x; cases x <;> rfl
    have bytes : Env.bytes (R := Reg) {e with bar := fun _ => e.meet 0} = Env.bytes e := rfl
    simp only [Instr.step,iter,val,Cond.loop_congr val,bytes]
    try rfl

/-- Invert the own and unit records even when the meeting failed.
This proof doesn't need alignment, full warps, or the thread's path. -/
theorem named_record (unpaired : d.paired = false) {s s' : TState Reg} {r : StepOut Loc}
    (hv : Valid ((ℓ.prog d).env t) s r s') :
    (∀ {k j : Nat} {a : Access Loc Empty .thread}, (r.own[k]?).bind (·[j]?) = some (.acc a) → Loc.bar c b ∈ a.fp →
      t.1.val = c ∧ a.fp = [.bar c b] ∧
      (∃ g p n wait, ((ℓ.prog d).env t).code[s.pc]? = some (g,.bar p n wait) ∧
        s.barId ((ℓ.prog d).env t) p = some b) ∧
      ((∃ k x n w u, a.op = .rmw (.strong (.relaxed,.release) .cta) (.bar k x n w) none u) ∨
        ∃ p v, a.op = .read (.strong .acquire .cta) (.wait (.past p)) v)) ∧
    ∀ {i j : Nat} {a : Access Loc Nat .unit}, (r.unit[i]?).bind (·[j]?) = some a → Loc.bar c b ∉ a.fp := by
  let e := (ℓ.prog d).env t
  unfold Valid at hv
  split at hv
  next g i hc =>
    rcases post_of_step hv with ⟨_,z,h⟩ | ⟨_,rfl,_⟩
    · rcases redirect (e := e) (s := s) (z := z) with eq | ⟨addr,n,wait,rfl⟩
      · have hf := instr_fp (env := {e with bar := fun _ => e.meet 0}) (eq.trans h)
        have miss : ∀ wr, ¬Placed {e with bar := fun _ => e.meet 0} i wr (.bar c b) := by
          rintro wr (⟨_,_,_,hit,_⟩|⟨_,he⟩|⟨_,he⟩|he|he|⟨_,peer,_⟩)
          rotate_right
          · cases peer.symm.trans (env_pair unpaired t)
          · cases located (ℓ := ℓ) (d := d) (t := t) hit
          · simp [e,env_meet] at he
          · simp [e,env_round] at he
          · have hid : Loc.alloc t.1 = .bar c b := Option.some.inj he
            cases hid
          · have hid : Loc.wg t.1 (t.2 / 128) = .bar c b := Option.some.inj he
            cases hid
        constructor
        · intro k j a ha hl
          obtain ⟨_,_,_,_,_,_,he,_⟩ := hf.meetAt miss ha hl
          simp [e,env_meet] at he
        intro u j a ha hl
        obtain ⟨us,hs,ha⟩ := bind_getElem_mem ha
        exact miss _ (hf.1 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? ha) _ hl)
      obtain ⟨mt,u,v⟩ := z
      cases wait <;>
        simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
          Option.pure_def,Option.bind_some,Option.some.injEq] at h <;>
        obtain ⟨id,hid,h⟩ := h <;>
        repeat obtain ⟨_,_,h⟩ := h
      all_goals split at h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      all_goals try (simp [meetEv]; done)
      all_goals
        refine ⟨?_,by simp⟩
        intro k j a ha hl
        obtain ⟨st,hs,ha⟩ := bind_getElem_mem ha
        have member := List.mem_of_getElem? hs
        have got := List.mem_of_getElem? ha
        simp [syncEvs,barEvs,env_meet,env_bar] at member
        first
          | (rcases member with rfl|rfl|rfl|rfl)
          | (rcases member with rfl|rfl|rfl)
        all_goals simp [meetEv] at got
        all_goals subst a
        all_goals simp at hl
        all_goals obtain ⟨h1,h2⟩ := hl; subst c b; simp [hc,hid]
    simp
  next => contradiction

end Warp

namespace Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {c : Nat} {b : BarId} {a : E}
  (B : Prefix (ℓ.prog d) runs G) (hr : (ℓ.prog d).Runs runs)

include B hr

theorem Prefix.named (unpaired : d.paired = false) (hi : ¬G.IsInit a) (mem : G.Reads a ∨ G.Writes a) (hit : G.In a (.bar c b)) :
    G.ctaOf a = c ∧ G.strong a ∧ G.proxy a = .generic ∧
      G.IsThread a ∧ (G.Writes a → ∃ u, G.upd? a = some u ∧ contribution u) := by
  obtain ⟨name,_,_,hn,_⟩ := B.events
  cases he : G.ev a with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit u y =>
    obtain ⟨t,i,m,j,r,o,_,h,ha,_,eq⟩ := unit_name hn he
    obtain ⟨_,_,hv⟩ := Warp.valid_at (hr.1 t).choose_spec h
    have same := congrArg Access.fp eq
    change y.fp = o.fp at same
    simp only [In,fp,he,same] at hit
    exact ((Warp.named_record unpaired hv).2 ha hit).elim
  | own t rec k x =>
    obtain ⟨n,j,_,_,h⟩ := own_name hn he
    obtain ⟨r,h,ha⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,hv⟩ := Warp.valid_at (hr.1 t).choose_spec h
    cases x with
    | acc y =>
      have inY : Loc.bar c b ∈ y.fp := by simpa [In,fp,he,Ev.fp] using hit
      obtain ⟨hc,_,_,hop⟩ := (Warp.named_record unpaired hv).1 ha inY
      refine ⟨(B.events.own_cta he).trans hc,?_,by rw [proxy,he],⟨_,_,_,_,he⟩,?_⟩
      · rcases hop with ⟨_,_,_,_,_,eq⟩|⟨_,_,eq⟩ <;> rw [strong,scope?,he,acc?,he] <;>
          simp [eq,Op.mapR,Op.scope?]
      rcases hop with ⟨q,z,m,w,_,eq⟩|⟨_,_,eq⟩
      · exact fun _ => ⟨.bar q z m w,by simp [upd?,acc?,he,eq,Op.mapR],trivial⟩
      simp [Writes,acc?,he,eq,Op.mapR,Op.writes]
    | _ => simp [Reads,Writes,acc?,he] at mem

/-- Every retained named barrier is ready to use in the Plan proof,
independently of any shared-memory invariants or initialization. -/
theorem Located.bar (unpaired : d.paired = false) {p : Fin ℓ.nctas → Plan LocalWord E} {keep : LocalWord → Bool}
    {v : String} (h : Located p G (fun j => LocalWord.fp v j) keep)
    {j : Fin ℓ.nctas} (enabled : keep (.bar b.val))
    (kind : ((p j).mode (.bar b.val)).named)
    (update : ∀ {a}, (p j).Arr (.bar b.val) a → ∃ u, Update G a u) :
    ∃ z, (p j).Word G (.bar b.val) z := by
  obtain ⟨z,hz⟩ := B.initial (.bar j b)
  have atZ : G.In z (.bar j b) := by simp [In,fp,hz]
  have props {a} (ha : G.Reads a) (he : G.SameFp a z) :=
    B.named hr unpaired (by rintro ⟨_,_,hi⟩; simp [Reads,acc?,hi] at ha) (.inl ha) ((he _).mpr atZ)
  refine ⟨z,h.word enabled update ⟨.bar j b,by simp [LocalWord.fp,b.isLt]⟩
    (by simp [fp,hz,LocalWord.fp,b.isLt]) (by simp [Writes,hz]) (by simp [Reads,acc?,hz]) ?_
    ?_ (fun _ ha he _ => ⟨.inl ⟨_,_,hz⟩,(props ha he).2.1,(props ha he).2.2.1⟩)
    (fun _ _ ha he hb hf => ScopeIncludes.of_cta ((props ha he).1.trans (props hb hf).1.symm))⟩
  · rw [wv,hz]
    cases eq : (p j).mode (.bar b.val) <;> rw [eq] at kind <;> first | rfl | cases kind
  rintro a ha ⟨l,al,zl⟩
  simp [In,fp,hz] at zl
  subst l
  by_cases hi : G.IsInit a
  · obtain ⟨_,_,eq⟩ := hi
    simp [In,fp,eq] at al
    subst_vars
    exact .inr (.inl (B.events.init_unique eq hz))
  exact .inr (.inr ((B.named hr unpaired hi (.inr ha) al).2.2.2.2 ha))

end Exec.Protocol

end Lachesis
