import Proofs.Snapshot.Fp8Cast.Pipeline.Unit
import Proofs.Snapshot.Fp8Cast.Pipeline.Present

/-! # The copies a full execution has

An execution of all the records has the events of every copy its threads start. -/

namespace Lachesis.Pipeline
open Front Flow Exec

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}

/-- An initial write holds what the launch put there. -/
theorem Part.init (P : Part d runs G name) {w : E} {l : Loc} (hi : G.IsInit w) (hl : G.In w l) : G.wv w = ℓ.init d l := by
  obtain ⟨m,v,he⟩ := hi
  obtain rfl : m = l := by simpa [Exec.In,Exec.fp,he,eq_comm] using hl
  have h := P.at_ w
  rw [he] at h
  rw [Exec.wv,he]
  cases hn : name w with
  | init l =>
    rw [hn] at h
    simp only [Prog.evAt,Event.mapE,Option.some.injEq,Event.init.injEq] at h
    rw [← h.2,h.1]; rfl
  | own => rw [hn] at h; simp [Prog.evAt,Event.mapE] at h
  | unit => rw [hn] at h; simp [Prog.evAt,Event.mapE,Option.bind_eq_some_iff] at h

namespace Story
variable {S : Story ℓ d runs} {t : Thread ℓ} {i p : Nat} {r : StepOut Loc}

private theorem moves (P : Part d runs G name) (cov : ∀ n, ((ℓ.prog d).evAt runs n).isSome → ∃ e, name e = n) {a : Act Term}
    (row : S.Row t i p a r) {c : AsyncOp} {ls ld : List Loc} {v : Val} {rest : List (Access Loc Nat .unit)}
    (own : r.own = [[.issue c]]) (work : r.unit = [⟨ls,.read .weak (.feed .src) v⟩ :: ⟨ld,.copy 0⟩ :: rest]) :
    ∃ f rd cp, S.Own G name t p 0 (.issue c) f ∧ (∃ v, G.ev rd = .unit f ⟨ls,.read .weak (.feed .src) v⟩) ∧ G.ev cp = .unit f ⟨ld,.copy rd⟩ := by
  obtain ⟨f,hf⟩ := cov (.own t i 0 0) (by simp [Prog.evAt,ownAt,row.row,own])
  obtain ⟨rd,h0⟩ := cov (.unit t i 0 0) (by simp [Prog.evAt,row.row,work])
  obtain ⟨cp,h1⟩ := cov (.unit t i 0 1) (by simp [Prog.evAt,row.row,work])
  obtain ⟨f0,⟨fp0,op0⟩,e0,n0,b0⟩ := Prog.unit_ev P.at_ h0 row.row (b0 := ⟨ls,.read .weak (.feed .src) v⟩) (by simp [work])
  obtain ⟨f1,⟨fp1,op1⟩,e1,n1,b1⟩ := Prog.unit_ev P.at_ h1 row.row (b0 := ⟨ld,.copy 0⟩) (by simp [work])
  obtain rfl := P.inj (n0.trans hf.symm)
  obtain rfl := P.inj (n1.trans hf.symm)
  simp only [Access.mk.injEq] at b0 b1
  obtain ⟨rfl,b0⟩ := b0
  obtain ⟨rfl,b1⟩ := b1
  cases op0 <;> simp [Op.mapR] at b0
  cases op1 <;> simp [Op.mapR] at b1
  obtain ⟨rfl,rfl,rfl⟩ := b0
  obtain rfl := P.inj (b1.trans h0.symm)
  exact ⟨_,_,cp,row.own P (j := 0) (by simp [own]) hf,⟨_,e0⟩,e1⟩

theorem Row.fills (P : Part d runs G name) (cov : ∀ n, ((ℓ.prog d).evAt runs n).isSome → ∃ e, name e = n) {dst src n mb : Term}
    (row : S.Row t i p (.fill dst src n mb) r) : ∃ ls ld f rd cp,
      ((ℓ.prog d).env t).bytes (.sp .global) 16 (n.eval (S.ρ t) % 2^32) (src.eval (S.ρ t)) = some ls ∧
      ((ℓ.prog d).env t).bytes (.sp .shared) 16 (n.eval (S.ρ t) % 2^32) (dst.eval (S.ρ t)) = some ld ∧
      S.Own G name t p 0 (.issue .bulkMb) f ∧
      (∃ v, G.ev rd = .unit f ⟨ls,.read .weak (.feed .src) v⟩) ∧ G.ev cp = .unit f ⟨ld,.copy rd⟩ := by
  obtain ⟨ls,ld,lm,v,w,h1,h2,-,rfl⟩ := row.record
  obtain ⟨f,rd,cp,h⟩ := moves P cov row (c := .bulkMb) rfl rfl
  exact ⟨ls,ld,f,rd,cp,h1,h2,h⟩

theorem Row.drains (P : Part d runs G name) (cov : ∀ n, ((ℓ.prog d).evAt runs n).isSome → ∃ e, name e = n) {dst src n : Term}
    (row : S.Row t i p (.drain dst src n) r) : ∃ ls ld f rd cp,
      ((ℓ.prog d).env t).bytes (.sp .shared) 16 (n.eval (S.ρ t) % 2^32) (src.eval (S.ρ t)) = some ls ∧
      ((ℓ.prog d).env t).bytes (.sp .global) 16 (n.eval (S.ρ t) % 2^32) (dst.eval (S.ρ t)) = some ld ∧
      S.Own G name t p 0 (.issue .bulkGroup) f ∧
      (∃ v, G.ev rd = .unit f ⟨ls,.read .weak (.feed .src) v⟩) ∧ G.ev cp = .unit f ⟨ld,.copy rd⟩ := by
  obtain ⟨ls,ld,v,h1,h2,rfl⟩ := row.record
  obtain ⟨f,rd,cp,h⟩ := moves P cov row (c := .bulkGroup) rfl rfl
  exact ⟨ls,ld,f,rd,cp,h1,h2,h⟩

end Story
end Lachesis.Pipeline
