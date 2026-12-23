import Proofs.Kit.Barriers.Access.Named

/-!
# Only its own instructions touch a CTA barrier's word or a cluster round's

Reuse the footprint proof with the unused environment field redirected.
This works in a paired launch as well.
-/
namespace Lachesis.Project
open Front Warp Exec

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {c : Nat}

/-- The words of one kind: a CTA's barriers (`true`) or a cluster's rounds. -/
def ofKind (b : Bool) : Loc → Bool
  | .bar .. => b
  | .cround .. => !b
  | _ => false

/-- The instructions that touch them. -/
def touchesKind (b : Bool) : Instr Reg → Bool
  | .bar .. => b
  | .cluArrive _ | .cluWait => !b
  | _ => false

private def hide (b : Bool) (e : Env Reg Loc) : Env Reg Loc :=
  match b with
  | true => {e with bar := fun _ => e.meet 0}
  | false => {e with round := fun _ => e.meet 0}

private theorem redirect (b : Bool) {e : Env Reg Loc} {s : TState Reg} {i : Instr Reg} {z : Choice i} :
    Instr.step (hide b e) s i z = Instr.step e s i z ∨ touchesKind b i := by
  have val : TState.val (R := Reg) (hide b e) = TState.val e := by funext s x; cases b <;> cases x <;> rfl
  cases b <;> cases i <;> first | exact .inr rfl | exact .inl rfl | (left; simp only [Instr.step,iter,val,Cond.loop_congr val]; rfl)

theorem onlyKind (b : Bool) {s s' : TState Reg} {r : StepOut Loc} {l : Loc} (which : ofKind b l)
    (hv : Valid ((ℓ.prog d).env t) s r s') :
    ((∀ {k j : Nat} {a : Access Loc Empty .thread}, (r.own[k]?).bind (·[j]?) = some (.acc a) → l ∉ a.fp) ∧
     ∀ {i j : Nat} {a : Access Loc Nat .unit}, (r.unit[i]?).bind (·[j]?) = some a → l ∉ a.fp) ∨
    ∃ g i z, d.body[s.pc]? = some (g,i) ∧ Instr.step ((ℓ.prog d).env t) s i z = some (r,s') ∧ touchesKind b i := by
  let e := (ℓ.prog d).env t
  unfold Valid at hv
  split at hv
  next g i hc =>
    rcases post_of_step hv with ⟨_,z,h⟩ | ⟨_,rfl,_⟩
    swap; · left; simp
    rcases redirect b (e := e) (s := s) (z := z) with eq | yes
    swap; · exact .inr ⟨g,i,z,hc,h,yes⟩
    have hf := instr_fp (env := hide b e) (eq.trans h)
    have miss : ∀ wr, ¬Placed (hide b e) i wr l := by
      rintro wr (⟨_,_,_,hit,_⟩|⟨_,he⟩|⟨_,he⟩|he|he|⟨p,pair,here⟩)
      · have kind : windowLoc l := by
          cases b <;> exact located (ℓ := ℓ) (d := d) (t := t) hit
        cases l <;> first | contradiction | (cases b <;> contradiction)
      iterate 2 cases b <;> cases l <;> first | contradiction | simp [hide,e,env_bar,env_meet,env_round] at he
      · have hid : Loc.alloc t.1 = l := by cases b <;> exact Option.some.inj he
        subst hid; cases b <;> contradiction
      · have hid : Loc.wg t.1 (t.2 / 128) = l := by cases b <;> exact Option.some.inj he
        subst hid; cases b <;> contradiction
      · have pair : e.pair = some p := by cases b <;> exact pair
        simp only [e,KLaunch.prog,KLaunch.env,threadEnv] at pair
        split at pair <;> cases pair
        rcases here with rfl | ⟨a,hp⟩
        · cases b <;> contradiction
        cases a <;> try contradiction
        all_goals
          obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hp
          cases b <;> contradiction
    left
    constructor
    · intro k j a ha hl
      obtain ⟨_,_,_,_,_,_,he,_⟩ := hf.meetAt miss ha hl
      cases b <;> cases l <;> first | contradiction | simp [hide,e,env_meet] at he
    intro u j a ha hl
    obtain ⟨us,hs,ha⟩ := bind_getElem_mem ha
    exact miss _ (hf.1 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? ha) _ hl)
  next => contradiction

namespace Cluster

/-- A successful cluster step appends one access to the warp
rendezvous. A failed meeting emits only its offer. -/
private theorem round_shape {e : Env Reg Loc} {s s' : TState Reg} {r : StepOut Loc}
    {i : Instr Reg} {z : Choice i} (phase : touchesKind false i)
    (step : Instr.step e s i z = some (r,s')) :
    r.unit = [] ∧ ((s'.fault = false ∨ ∃ k j : Nat, ∃ a, (r.own[k]?).bind (·[j]?) = some (.acc a)) →
    ∃ mt op, r.own = syncEvs e s 0 false mt ++ [[.acc ⟨[e.round (s.clu / 2)],op⟩]] ∧
      ((s.clu % 2 = 0 ∧ ∃ o u, i = .cluArrive o ∧
          op = .rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none u) ∨
        s.clu % 2 = 1 ∧ i = .cluWait ∧ ∃ v,
          op = .read (.strong .acquire .cluster) (.wait (.reached e.cluSize)) v)) := by
  cases i <;> try contradiction
  all_goals
    obtain ⟨mt,x⟩ := z
    simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at step
    obtain ⟨_,gate,_,_,_,_,_,_,h⟩ := step
    simp [guard] at gate
    split at h <;> cases h
    · exact ⟨rfl,fun _ => ⟨mt,_,rfl,by simp_all⟩⟩
    refine ⟨rfl,?_⟩
    rintro (bad|⟨k,j,a,hit⟩)
    · contradiction
    cases k <;> cases j <;> simp [meetEv] at hit

/-- Only the arrival and wait of a cluster round access its count. -/
theorem round_record {m : Nat} {s s' : TState Reg} {r : StepOut Loc}
    (hv : Valid ((ℓ.prog d).env t) s r s') :
    (∀ {k j : Nat} {a : Access Loc Empty .thread}, (r.own[k]?).bind (·[j]?) = some (.acc a) → Loc.cround c m ∈ a.fp →
      a.fp = [.cround c m] ∧
      ((∃ o u, a.op = .rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none u ∧
          k = 2 ∧ j = 0 ∧ s.clu = 2*m ∧ (ℓ.clusters).clu t.1 = c ∧
          ∃ g, d.body[s.pc]? = some (g,.cluArrive o)) ∨
        ∃ sm n v, a.op = .read sm (.wait (.reached n)) v)) ∧
    ∀ {i j : Nat} {a : Access Loc Nat .unit}, (r.unit[i]?).bind (·[j]?) = some a → Loc.cround c m ∉ a.fp := by
  rcases onlyKind false (l := .cround c m) rfl hv with ⟨miss,unit⟩|⟨g,i,z,line,h,spec⟩
  · exact ⟨fun ha hl => (miss ha hl).elim,unit⟩
  obtain ⟨none,shape⟩ := round_shape spec h
  refine ⟨?_,by simp [none]⟩
  intro k j a ha hl
  obtain ⟨mt,op,own,kind⟩ := shape (.inr ⟨_,_,_,ha⟩)
  rw [own] at ha
  rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at ha
  all_goals subst a; simp [env_meet] at hl
  refine ⟨by rw [hl],?_⟩
  rcases kind with ⟨even,o,u,rfl,eq⟩|⟨_,_,v,eq⟩
  · simp only [env_round,Loc.cround.injEq] at hl
    exact .inl ⟨_,_,eq,rfl,rfl,by omega,hl.1.symm,g,line⟩
  exact .inr ⟨_,_,_,eq⟩

variable {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- The model initializes this word with zero arrivals. Every other
access is its own arrival or wait. -/
theorem counted
    (path : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (c m : Nat) :
    G.Counted (.cround c m) := by
  constructor
  · rintro w ⟨l,v,hw⟩ hit
    simp only [In,fp,hw,List.mem_singleton] at hit
    subst l
    simp [wv,hw,hx.initial_value hw,KLaunch.prog,KLaunch.init,Loc.init,acc?]
  obtain ⟨name,_,_,hn,_⟩ := hx
  intro e hit ni
  cases ev : G.ev e with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | unit z y =>
    obtain ⟨t,i,_,_,r,o,_,rec,slot,_,eq⟩ := Prog.unit_name hn ev
    have same : y.fp = o.fp := congrArg Access.fp eq
    simp only [In,fp,ev,same] at hit
    obtain ⟨_,_,step⟩|rfl := later_at (path t) rec
    · exact ((round_record step).2 slot hit).elim
    simp at slot
  | own t q k x =>
    obtain ⟨_,_,rfl,_,slot⟩ := Prog.own_name hn ev
    have mem : Loc.cround c m ∈ x.fp := by simpa [In,fp,ev] using hit
    obtain ⟨_,_,_,_,step,atK⟩ := ownAt_step path slot
    clear slot
    cases x
    all_goals try (simp [Ev.fp] at mem; done)
    case meet =>
      simp only [Ev.fp,List.mem_singleton] at mem
      subst mem
      exact .inr (.inl ⟨_,_,_,_,_,rfl⟩)
    case acc a =>
      obtain ⟨fs,op⟩ := a
      obtain ⟨eq,kind⟩ := (round_record step).1 atK mem
      simp only at eq kind
      subst fs
      rcases kind with ⟨_,_,rfl,_⟩|⟨_,_,_,rfl⟩
      · exact .inl ⟨_,_,_,_,_,ev⟩
      exact .inr (.inr ⟨_,_,_,_,_,_,rfl⟩)

end Lachesis.Project.Cluster
