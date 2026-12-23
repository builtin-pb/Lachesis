import Proofs.Snapshot.Fp4Gemm.ValidKinds
import Proofs.Snapshot.Fp4Gemm.Static.Access

/-! # Every access of an execution is of one of the kinds

`seen`: an event that accesses memory is a place's own access or a unit's; `does_at`: at a word that only threads access, what it does
there. `copy_source`: what a copy takes is a plain read's. -/
namespace Lachesis.Fp4.Valid
open Front Static Project Warp Flow

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {e : E}

theorem Work.map {R R' S : Type} {p : Nat} {b : Access Loc R .unit} {b' : Access Loc R' .unit} {f : R → S} {g : R' → S}
    (eq : (⟨b.fp,b.op.mapR f⟩ : Access Loc S .unit) = ⟨b'.fp,b'.op.mapR g⟩) (w : Work p b') : Work p b := by
  obtain ⟨fp,op⟩ := b
  obtain ⟨fp',op'⟩ := b'
  obtain ⟨rfl,same⟩ := Access.mk.inj eq
  cases w with
  | moved h =>
    have feeds : op.operand? = op'.operand? := (operand_mapR f op).symm.trans ((congrArg Op.operand? same).trans (operand_mapR g op'))
    exact .moved ⟨by have := h.1; rwa [← moves_mapR g,← same,moves_mapR] at this,by simpa only [feeds] using h.2⟩
  | pay line word op =>
    obtain rfl : op' = _ := op
    cases op <;> simp [Op.mapR] at same
    obtain ⟨rfl,rfl,rfl,rfl⟩ := same
    exact .pay line word rfl

inductive Seen (T : Tale v (fun t => (runs t).length) wins) (e : E) : Prop
  | own {t : Thread ℓ} {p : Spot} {m k j : Nat} {r : StepOut Loc} {a : Access Loc Empty .thread} (did : Did T t p m r) (name : v.name e = .own t m k j)
      (ev : G.ev e = .own t (t,m) k (.acc a)) (act : Act t p.pc k j a)
  | unit {p : Nat} {g : E} {a : Access Loc E .unit} (ev : G.ev e = .unit g a) (work : Work p a)

/-- **Every access of an execution is a place's own or a unit's.** -/
theorem seen (T : Tale v (fun t => (runs t).length) wins) (total : Total (ℓ.prog program) runs v.name) {x : Σ p, Op E p} (act : G.acc? e = some x) : Seen T e := by
  cases ev : G.ev e with
  | init => simp [Exec.acc?,ev] at act
  | own t q k y =>
    cases y with
    | acc a =>
      obtain ⟨m,j,rfl,name,_⟩ := Prog.own_name v.index.atName ev
      obtain ⟨p,r,D⟩ := did_of T (e := e) (t := t) (m := m) (by rw [name]; rfl)
      obtain ⟨y,hy,ev'⟩ := D.ev name
      cases ev.symm.trans ev'
      exact .own D name ev ((kinds_of total D).own hy)
    | _ => simp [Exec.acc?,ev] at act
  | unit g a =>
    obtain ⟨t,m,u,j,r,b,name,row,there,_,eq⟩ := Prog.unit_name v.index.atName ev
    obtain ⟨p,r',D⟩ := did_of T (e := e) (t := t) (m := m) (by rw [name]; rfl)
    obtain rfl := Option.some.inj (row.symm.trans D.row)
    obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp there
    exact .unit ev (.map eq (((kinds_of total D).work us (List.mem_of_getElem? hu)).2 b (List.mem_of_getElem? hb)).1)

/-- Words of the machine, which only threads access. -/
def Apart : Loc → Prop
  | .meet .. | .cround .. | .bar .. | .wg .. | .hand _ | .alloc _ | .byte _ (some (_,some _)) _ => True
  | _ => False

/-- An access of such a word is a thread's, and what `Does` says of it. -/
theorem does_at (T : Tale v (fun t => (runs t).length) wins) (total : Total (ℓ.prog program) runs v.name) {l : Loc} (is : Apart l) {x : Σ p, Op E p} (act : G.acc? e = some x)
    (at_ : G.In e l) : ∃ t p m k j r a, Did T t p m r ∧ v.name e = .own t m k j ∧ G.ev e = .own t (t,m) k (.acc a) ∧ Does t p.pc k j a l := by
  cases seen T total act with
  | own D name ev A => exact ⟨_,_,_,_,_,_,_,D,name,ev,A.at_ (by rwa [Exec.In,(Exec.own_facts ev).2.1] at at_)⟩
  | unit ev W =>
    rw [Exec.In,Exec.fp,ev] at at_
    rcases W.at_ at_ with s | ⟨_,_,_,rfl⟩ | ⟨_,_,rfl,_⟩
    · rcases l with ⟨_,_ | ⟨_,_ | _⟩,_⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact is.elim | exact s.elim
    · exact is.elim
    · exact is.elim

/-- A copy's source is a read of data. -/
theorem copy_source (T : Tale v (fun t => (runs t).length) wins) (total : Total (ℓ.prog program) runs v.name) {g s : E} {fp : List Loc}
    (ev : G.ev e = .unit g ⟨fp,.copy s⟩) : ∃ fp' x, G.ev s = .unit g ⟨fp',.read .weak (.feed .src) x⟩ := by
  obtain ⟨t,m,u,j,r,b,name,row,there,here,eq⟩ := Prog.unit_name v.index.atName ev
  obtain ⟨p,r',D⟩ := did_of T (e := e) (t := t) (m := m) (by rw [name]; rfl)
  obtain rfl := Option.some.inj (row.symm.trans D.row)
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp there
  obtain ⟨_,op⟩ := b
  have same : Op.copy (v.name s) = op.mapR (.unit t m u) := (Access.mk.inj eq).2
  cases op <;> simp [Op.mapR] at same
  rename_i q
  obtain ⟨b,x,at_,is⟩ := (((kinds_of total D).work us (List.mem_of_getElem? hu)).2 _ (List.mem_of_getElem? hb)).2 q rfl
  obtain ⟨g',b',ev',here',eq'⟩ := Prog.unit_ev v.index.atName same row (by rw [hu]; exact at_)
  obtain rfl := v.index.inj (here'.trans here.symm)
  obtain ⟨fp',op'⟩ := b'
  have h := (Access.mk.inj eq').2
  rw [is] at h
  cases op' <;> simp [Op.mapR] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨fp',_,ev'⟩

end Lachesis.Fp4.Valid
