import Proofs.Kit.Barriers.Program.Reach
import Proofs.Kit.Barriers.Trace.Placement

/-!
# Which issue may need an after-fence for publication

Use the same supported forms as the projection. In particular, a
transfer credit can have a unit step but that step is ordinary.
-/

namespace Lachesis.Flow.Barriers

variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {G : Exec (ids Th Cta Clu L) E} {x : E} {t : Th} {n k : Nat} {o : Ev L}
  {r : StepOut L} {s s' : State} {e : Env Nat L}

/-- The only informing TC issue in the accepted instruction subset. -/
theorem tc_target
    (supports : ∀ {g i}, (g,i) ∈ e.code → ∃ u, uses i = some u)
    (hv : Valid e s r s') (unit : r.unit ≠ []) (post : ¬NoPost r)
    (atIssue : (r.own[0]?).bind (·[k]?) = some o)
    (he : G.ev x = .own t (t,n) 0 o) (tc : G.tcgen05 x) :
    ∃ g i, e.code[s.pc]? = some (g,i) ∧ beforeCommit.dest (g,i) := by
  unfold Valid at hv
  split at hv
  next g i hc =>
    refine ⟨g,i,hc,?_⟩
    rcases post_of_step hv with ⟨_,z,ht⟩|⟨_,rfl,_⟩
    · obtain ⟨u,hu⟩ := supports (List.mem_of_getElem? hc)
      have step : Took e s i r s' := ⟨z,ht⟩
      have reports : u.report ≠ none := fun h => post (NoPost.silent step hu h)
      revert step
      apply cases_report hu reports (goal := fun i => Took e s i r s' → beforeCommit.dest (g,i))
      · rintro a mb ⟨⟨y,ws⟩,ok⟩
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := ok
        simp at atIssue
        obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? atIssue)
        simp [Exec.tcgen05,he,AsyncOp.tcgen05,AsyncOp.committed] at tc
      · rintro _ _ _ _ _ _ ⟨⟨_,_⟩,ok⟩
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := ok
        exact (unit rfl).elim
      · rintro _ _ ⟨⟨⟩,ok⟩
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := ok
        exact (unit rfl).elim
      · rintro _ _ _ _ ⟨⟨_,_⟩,ok⟩
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := ok
        exact (unit rfl).elim
      · rintro _ _ f ⟨⟨_,_,_⟩,ok⟩
        cases f <;>
          simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
            Option.bind_some,Option.some.injEq] at ok <;>
          repeat obtain ⟨_,_,ok⟩ := ok
        all_goals split at ok <;> obtain ⟨rfl,_⟩ := Prod.mk.inj ok <;> exact (unit rfl).elim
      · exact fun _ _ => rfl
      · rintro _ _ _ _ ⟨_,ok⟩
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨_,_,_,_,mb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := ok
        simp at atIssue
        obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? atIssue)
        cases mb <;> simp [Exec.tcgen05,he,AsyncOp.tcgen05,AsyncOp.committed] at tc
    exact (unit rfl).elim
  contradiction

end Lachesis.Flow.Barriers

/-!
## A checked after-fence between entry and commit

The earlier read, the destination issue and the intervening fence
come from the same tape of an actual thread run. On a restriction
use presence of the signaling unit and its issue to recover the fence.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog Front

variable {Q E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {s : Description Q} {g : Schedule Q LocalWord Nat}

private theorem notified {a i : E}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (mb : G.mbUpdate a) (issue : G.issueOf a = some i) :
    ∃ t n k r, name i = .own t n 0 k ∧ (runs t)[n]? = some r ∧ r.unit ≠ [] ∧ ¬NoPost r := by
  obtain ⟨u,hu,hc⟩ : ∃ u, G.upd? a = some u ∧ contribution u := by
    rcases mb with ⟨_,_,h⟩|h <;> exact ⟨_,h,trivial⟩
  cases he : G.ev a with
  | unit j ev =>
    simp [Exec.issueOf,he] at issue
    subst j
    obtain ⟨t,n,k,p,r,⟨_,o⟩,_,hr,hi,hit,eq⟩ := unit_name hn he
    obtain ⟨us,hus,ho⟩ := Option.bind_eq_some_iff.mp hi
    refine ⟨_,_,_,_,hit,hr,fun e => by simp [e] at hus,?_⟩
    intro no
    have diff := no.2 us (List.mem_of_getElem? hus) _ (List.mem_of_getElem? ho)
    obtain ⟨_,op⟩ := ev
    cases op <;> simp [Exec.upd?,Exec.acc?,he] at hu
    subst u
    cases o <;> simp [Op.mapR] at eq
    obtain ⟨_,_,rfl,_⟩ := eq
    exact diff hc
  | _ => simp [Exec.issueOf,he] at issue

private theorem actual_after {e : Env Nat Loc} {rs : List (StepOut Loc)}
    (x : Tape e rs) {k : Nat} (hk : k < rs.length) {line : Line}
    (found : e.code[(x.st k).pc]? = some line) (via : beforeCommit.via line) :
    rs[k]? = some ⟨[[.fence .tcAfter]],[]⟩ := by
  have eq : line = (none,.fence .tcAfter) := by
    simp only [beforeCommit] at via
    split at via <;> first | rfl | contradiction
  subst line
  have hv := x.step (List.getElem?_eq_getElem hk)
  obtain ⟨⟨⟩,h⟩ := took found rfl (x.fault_free hk) hv
  exact (List.getElem?_eq_getElem hk).trans (congrArg some (Prod.mk.inj (Option.some.inj h)).1.symm)

variable [DecidableEq Q]

theorem Description.Evidence.fenced (ready : s.Evidence d g) (unpaired : d.paired = false) (ok : beforeCommit.check d.body)
    (hr : (ℓ.prog d).Runs runs) (B : Exec.Protocol.Prefix (ℓ.prog d) runs G) (entry : BarId) :
    Fenced G entry := by
  intro c y a i byte read po mb issue tc
  have order := po
  obtain ⟨t,_,_,_,_,evt,_,hy,hi,_⟩ := po
  obtain ⟨name,_,_,hn,_⟩ := B.events
  obtain ⟨otherThread,n,u,r,tag,hit,alive,post⟩ := notified hn mb issue
  obtain ⟨_,_,rfl,tag',own⟩ := own_name hn hi
  rw [tag] at tag'
  cases tag'
  rw [ownAt,hit,Option.bind_some] at own
  obtain ⟨m,_,rfl,_,own'⟩ := own_name hn hy
  have lt : m < n := (B.events.po_at order hy hi).2.resolve_right (fun h => Nat.not_lt_zero _ h.2)
  obtain ⟨r',hit',op⟩ := Option.bind_eq_some_iff.mp own'
  obtain ⟨x,_⟩ := of_run (hr.1 t).choose_spec
  obtain ⟨guard,dest,last,target⟩ := tc_target (fun mem => ready.supports mem) (x.step hit)
    alive post own hi tc
  have len := (List.getElem?_eq_some_iff.mp hit).1
  have relays : G.allocator y = false := by
    cases evt with
    | acc ac =>
      have mem : Loc.bar c entry ∈ ac.fp := by simpa [Exec.In,Exec.fp,hy,Ev.fp] using byte
      obtain ⟨fp,o⟩ := ac
      rcases ((Warp.named_record unpaired (x.step hit')).1 op mem).2.2.2 with ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,rfl⟩ <;>
        simp [Exec.allocator,Exec.tcgen05,hy,Op.mapR]
    | _ => simp [Exec.allocator,Exec.acc?,hy]
  have from_bar : ∃ g i, d.body[(x.st m).pc]? = some (g,i) ∧ beforeCommit.source (g,i) := by
    cases evt with
    | acc ac =>
      have mem : Loc.bar c entry ∈ ac.fp := by simpa [Exec.In,Exec.fp,hy,Ev.fp] using byte
      obtain ⟨_,_,⟨g,p,q,w,h,_⟩,_⟩ := (Warp.named_record unpaired (x.step hit')).1 op mem
      exact ⟨g,.bar p q w,h,rfl⟩
    | _ => simp [Exec.Reads,Exec.acc?,hy] at read
  obtain ⟨g',src,first,bar⟩ := from_bar
  obtain ⟨k,mk,kn,_,he,via⟩ := Between.sound (x := x) ok first bar last target lt len
  have fence : ownAt runs t k 0 0 = some (.fence .tcAfter) := by
    rw [ownAt,actual_after x (kn.trans len) he via]; rfl
  have seen : (G.obj i ∧ G.Reads i) ∨ ((∃ u, G.issueOf u = some i) ∧ ¬G.Writes i) := by
    cases o : G.ev i with
    | own _ _ _ ev =>
      cases ev with
      | acc z =>
        obtain ⟨_, op⟩ := z
        cases op <;> simp [Exec.tcgen05,o] at tc
        rename_i u _ _
        cases u <;> simp [Exec.obj,Exec.Reads,Exec.acc?,Op.mapR,Op.obj,Op.reads,Upd.obj,o] at tc ⊢
      | _ => exact .inr ⟨⟨a,issue⟩,by simp [Exec.Writes,Exec.acc?,o]⟩
    | _ => simp [Exec.tcgen05,o] at tc
  obtain ⟨f,hf⟩ := B.prior hi seen (.inl kn) fence
  exact Exec.path_after hf (B.events.order hy hf (.inl mk)) (B.events.order hf hi (.inl kn)) tc relays

end Lachesis.Flow.Barriers
