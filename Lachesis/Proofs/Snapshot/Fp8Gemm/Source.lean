import Proofs.Snapshot.Shared.Project.Index

/-! # The record an access comes from

Every access of a location by a thread or an asynchronous unit is one entry of one record, and a record touches there. -/
namespace Lachesis.Project
open Front Flow

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L} {e : E} {l : L}

/-- Where an access stands: an entry of a stage of its thread's record, or of a unit. -/
inductive Standing (P : Prog Th Cta Clu L R) (rs : Th → List (StepOut L)) (G : Exec (ids Th Cta Clu L) E) (name : E → Name Th L)
    (l : L) (e : E) (t : Th) (k : Nat) (r : StepOut L) : Prop
  | own {st j : Nat} {x : Access L Empty .thread} : name e = .own t k st j → G.ev e = .own t (t,k) st (.acc x) →
      (r.own[st]?).bind (·[j]?) = some (.acc x) → l ∈ x.fp → Standing P rs G name l e t k r
  | unit {q j : Nat} {x : Access L Nat .unit} {g : E} {y : Access L E .unit} : name e = .unit t k q j →
      (r.unit[q]?).bind (·[j]?) = some x → G.ev e = .unit g y → name g = .own t k 0 q →
      (⟨y.fp,y.op.mapR name⟩ : Access L _ .unit) = ⟨x.fp,x.op.mapR (.unit t k q)⟩ → l ∈ x.fp → Standing P rs G name l e t k r

theorem Standing.record {t : Th} {k : Nat} {r : StepOut L} (h : Standing P rs G name l e t k r) :
    (name e).record = some (t,k) := by
  cases h with
  | own name => rw [name]; rfl
  | unit name => rw [name]; rfl

theorem Standing.touch {t : Th} {k : Nat} {r : StepOut L} (h : Standing P rs G name l e t k r) : ∃ w, Touch r l w := by
  cases h with
  | own _ _ at_ mem =>
    obtain ⟨S,hs,hj⟩ := Option.bind_eq_some_iff.mp at_
    exact ⟨_,.own (List.mem_of_getElem? hs) (List.mem_of_getElem? hj) mem rfl⟩
  | unit _ at_ _ _ _ mem =>
    obtain ⟨S,hs,hj⟩ := Option.bind_eq_some_iff.mp at_
    exact ⟨_,.unit (List.mem_of_getElem? hs) (List.mem_of_getElem? hj) mem rfl⟩

theorem Index.standing (m : Index P rs G name) (at_ : G.In e l) (mem : G.IsMemOp e) (init : ¬G.IsInit e) :
    ∃ t k r, (rs t)[k]? = some r ∧ Standing P rs G name l e t k r := by
  cases he : G.ev e with
  | init u v => exact (init ⟨u,v,he⟩).elim
  | own t rec st ev =>
    cases ev <;> simp only [Exec.IsMemOp,Exec.Reads,Exec.Writes,he,Exec.acc?,Option.any,reduceCtorEq,or_self] at mem
    rename_i a
    obtain ⟨k,j,rfl,pos,read⟩ := Prog.own_name m.atName he
    simp only [ownAt,Option.bind_eq_some_iff] at read
    obtain ⟨r,hr,S,hs,ha⟩ := read
    simp only [Exec.In,Exec.fp,he,Ev.fp] at at_
    exact ⟨t,k,r,hr,.own pos he (by rw [hs]; exact ha) at_⟩
  | unit g y =>
    obtain ⟨t,k,u,j,r,b,pos,hr,read,iss,eq⟩ := Prog.unit_name m.atName he
    simp only [Exec.In,Exec.fp,he] at at_
    have fp := (Access.mk.inj eq).1
    exact ⟨t,k,r,hr,.unit pos read he iss eq (fp ▸ at_)⟩

end Lachesis.Project
