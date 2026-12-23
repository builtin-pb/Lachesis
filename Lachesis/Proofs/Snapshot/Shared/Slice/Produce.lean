import Proofs.Snapshot.Shared.Slice.Select

/-!
# Total definitions on a slice

The checker uses the model's arithmetic through `Flow.compute`. For a
remote address it checks the proposed expression against the launch's
actual `mapa`. A successful check ensures that the line has a step,
so it cannot assign an arbitrary result in an issued suffix.
-/

namespace Lachesis.Slice

open Flow Project

def routed (a r : Term) : Term := .binary (.add 64) (window r) (.part a 0 24)

def routeOK (n : Nat) : List Nat → Bool
  | [a,r,v] => Front.mapaOf n a r == some v
  | _ => false

def Table.produce (b : Table) (cap : Valuation) (pc : Nat) : Line → Option (Nat × Term)
  | (g,.alu o d args) => do
    guard (args.length = o.arity ∧ o.standard ∧ args.all (b.available pc))
    let t ← compute id o ((args.map b.src).map some)
    return (d,← b.select pc d t g)
  | (none,.mapa d a r) => do
    let t := routed (b.src a) (b.src r)
    guard (b.available pc a ∧ b.available pc r ∧
      test cap [b.src a,b.src r,t] (routeOK (cap 0)))
    return (d,t)
  | _ => none

private theorem fits_self (ρ : Valuation) (ts : List Term) :
    List.Forall₂ (Fits ρ) (ts.map some) (ts.map (Term.eval ρ)) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih => exact .cons (fits_term.mpr rfl) ih

variable {L : Type} {b : Table} {e : Env Nat L} {s z : State} {cap ρ : Valuation}
  {g : Guard Nat} {i : Instr Nat} {r : StepOut L} {d : Nat} {t : Term}

theorem Table.produce_ok (h : Holds b s ρ) (fix : Fixed e cap ρ) (cfg : Layout e cap)
    (site : e.code[s.pc]? = some (g,i))
    (found : b.produce cap s.pc (g,i) = some (d,t))
    (unfaulted : i.mask = none → s.fault = false) (next : Issued e s r z) :
    z = (s.set d (t.eval ρ)).adv := by
  cases i <;> try contradiction
  case alu o dst args =>
    simp only [produce,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at found
    obtain ⟨⟨⟩,go,u,hu,_,sel,rfl,rfl⟩ := found
    obtain ⟨ar,std,use⟩ := (Option.guard_eq_some' _).mp go
    obtain ⟨on,fire,set⟩ := selected (e := e) h sel
    rw [set]
    cases on with
    | false =>
      have inactive := Flow.skip site fire (unfaulted rfl)
      have ready : Ready e s := ⟨_,_,inactive.1⟩
      exact (inactive.2 _ _ (ready.valid next)).2
    | true =>
      have vals := h.reads fix cfg use
      have ready : Ready e s := by
        obtain ⟨m,hm⟩ := o.gives_total std ((args.map b.src).map (Term.eval ρ))
        exact Can.valid site fire (unfaulted rfl) ⟨m,⟨[],[]⟩,(s.set dst m).adv,
          by simp [Instr.step,vals,ar,hm,guard,-List.map_map]⟩
      obtain ⟨n,step⟩ := took site fire (unfaulted rfl) (ready.valid next)
      simp only [Instr.step,vals,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨⟨⟩,hg,_,post⟩ := step
      have eq := calc_fits (reduce := id) (fun _ => rfl) (fits_self ρ _)
        ((Option.guard_eq_some' _).mp hg).2
      rw [hu,fits_term] at eq
      simp only [ite_true,eq,← post]
  case mapa dst a j =>
    cases g <;> try contradiction
    simp only [produce,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at found
    obtain ⟨⟨⟩,go,rfl,rfl⟩ := found
    obtain ⟨ua,uj,ok⟩ := (Option.guard_eq_some' _).mp go
    have va := h.read fix cfg ua
    have vj := h.read fix cfg uj
    have hv := test.holds ok fix.bounded
    simp only [List.map_cons,List.map_nil,routeOK,beq_iff_eq,← cfg.route] at hv
    have ready : Ready e s := by
      exact ⟨⟨[],[]⟩,(s.set dst ((routed (b.src a) (b.src j)).eval ρ)).adv,valid_of (c := ()) site (unfaulted rfl)
        (by simp [Instr.step,va,vj,hv])⟩
    obtain ⟨⟨⟩,step⟩ := valid_line site (ready.valid next)
    simp only [Instr.step,va,vj,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at step
    exact step.2.symm

end Lachesis.Slice
