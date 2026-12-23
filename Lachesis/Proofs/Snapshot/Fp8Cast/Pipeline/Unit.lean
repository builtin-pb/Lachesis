import Proofs.Snapshot.Fp8Cast.Pipeline.Order

/-! # The events of a copy

A copy in (`Act.fill`) reads its source, writes its destination with what it read and signals its mbarrier; a copy out
(`Act.drain`) reads and writes. The issue is the event of the line itself. -/

namespace Lachesis.Pipeline
open Front Flow Exec

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}

/-- `e` is work of the copy in that `f` issues, from the bytes `ls` to `ld`, reported on the mbarrier `lm`. -/
inductive Filling (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (f : E) (n : Nat) (ls ld lm : List Loc) (e : E) : Prop
  | read (v : Val) : G.ev e = .unit f ⟨ls,.read .weak (.feed .src) v⟩ → Filling G f n ls ld lm e
  | write (r : E) (v : Val) : G.ev e = .unit f ⟨ld,.copy r⟩ → G.ev r = .unit f ⟨ls,.read .weak (.feed .src) v⟩ → Filling G f n ls ld lm e
  | signal (w : Val) : G.ev e = .unit f (.signal lm (.mb 0 (-n)) w) → Filling G f n ls ld lm e

inductive Draining (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (f : E) (ls ld : List Loc) (e : E) : Prop
  | read (v : Val) : G.ev e = .unit f ⟨ls,.read .weak (.feed .src) v⟩ → Draining G f ls ld e
  | write (r : E) (v : Val) : G.ev e = .unit f ⟨ld,.copy r⟩ → G.ev r = .unit f ⟨ls,.read .weak (.feed .src) v⟩ → Draining G f ls ld e

namespace Story
variable {S : Story ℓ d runs} {t : Thread ℓ} {i j k p : Nat} {a : Act Term} {r : StepOut Loc} {x : Ev Loc} {e f : E}

theorem Row.event (P : Part d runs G name) (h : S.Row t i p a r) (he : G.ev e = .own t (t,i) k x) : S.Own G name t p k x e := by
  obtain ⟨n,j,eq,hn,hx⟩ := Prog.own_name P.at_ he
  cases eq
  simp only [ownAt,h.row,Option.bind_some] at hx
  exact h.own P hx hn

/-- The copies a thread's line `p` starts, and their events. -/
theorem unit_shape (S : Story ℓ d runs) (P : Part d runs G name) {b : Access Loc E .unit} (he : G.ev e = .unit f b) :
    ∃ t p i r j, name e = .unit t i 0 j ∧ ((∃ dst src n mb ls ld lm, S.Row t i p (.fill dst src n mb) r ∧ S.Own G name t p 0 (.issue .bulkMb) f ∧
        (let v := Term.eval (S.ρ t); let m := v n % 2^32; let e' := (ℓ.prog d).env t
          e'.bytes (.sp .global) 16 m (v src) = some ls ∧ e'.bytes (.sp .shared) 16 m (v dst) = some ld ∧
            e'.bytes (.sp .shared) 8 8 (v mb) = some lm ∧ Filling G f m ls ld lm e)) ∨
      ∃ dst src n ls ld, S.Row t i p (.drain dst src n) r ∧ S.Own G name t p 0 (.issue .bulkGroup) f ∧
        (let v := Term.eval (S.ρ t); let m := v n % 2^32; let e' := (ℓ.prog d).env t
          e'.bytes (.sp .shared) 16 m (v src) = some ls ∧ e'.bytes (.sp .global) 16 m (v dst) = some ld ∧ Draining G f ls ld e)) := by
  obtain ⟨t,i,u,j,p,a,r,b0,row,hn,hf,hb,eq⟩ := S.unit_cases P he
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp hb
  -- what a copy copies is its unit's first event
  have source {ls : List Loc} {v : Val} {fp : List Loc} {s : E} (hb0 : (r.unit[u]?).bind (·[0]?) = some ⟨ls,.read .weak (.feed .src) v⟩)
      (hs : name s = .unit t i u 0) : G.ev s = .unit f ⟨ls,.read .weak (.feed .src) v⟩ := by
    obtain ⟨g,⟨fp',op⟩,hev,hg,hbb⟩ := Prog.unit_ev P.at_ hs row.row hb0
    obtain rfl := P.inj (hg.trans hf.symm)
    rw [hev]
    simp only [Access.mk.injEq] at hbb
    obtain ⟨rfl,ho⟩ := hbb
    cases op <;> simp [Op.mapR] at ho ⊢
    exact ho
  have shape := row.record
  obtain ⟨fp,op⟩ := b
  simp only [Access.mk.injEq] at eq
  obtain ⟨rfl,eq⟩ := eq
  cases a <;> simp only [Act.map,Act.Record] at shape
  case fill dst src n mb =>
    obtain ⟨ls,ld,lm,v,w,h1,h2,h3,rfl⟩ := shape
    obtain rfl : u = 0 := by
      by_contra ne; rw [tileRec,List.getElem?_eq_none (by simp; omega)] at hu; cases hu
    have own : S.Own G name t p 0 (.issue .bulkMb) f := row.own P (j := 0) rfl hf
    refine ⟨t,p,i,_,_,hn,.inl ⟨dst,src,n,mb,ls,ld,lm,row,own,h1,h2,h3,?_⟩⟩
    simp only [tileRec,List.getElem?_cons_zero,Option.some.injEq,List.isEmpty_nil,ite_true,List.append_nil] at hu
    subst hu
    match j, hb with
    | 0, hb => cases hb; cases op <;> simp [Op.mapR] at eq; obtain ⟨rfl,rfl,rfl⟩ := eq; exact .read _ he
    | 1, hb =>
      cases hb; cases op <;> simp [Op.mapR] at eq
      exact .write _ v he (source (fp := ls) (by simp [tileRec]) eq)
    | 2, hb => cases hb; cases op <;> simp [Op.mapR,Access.signal] at eq; obtain ⟨rfl,rfl,rfl,rfl⟩ := eq; exact .signal _ he
  case drain dst src n =>
    obtain ⟨ls,ld,v,h1,h2,rfl⟩ := shape
    obtain rfl : u = 0 := by
      by_contra ne; rw [storeRec,List.getElem?_eq_none (by simp; omega)] at hu; cases hu
    have own : S.Own G name t p 0 (.issue .bulkGroup) f := row.own P (j := 0) rfl hf
    refine ⟨t,p,i,_,_,hn,.inr ⟨dst,src,n,ls,ld,row,own,h1,h2,?_⟩⟩
    simp only [storeRec,List.getElem?_cons_zero,Option.some.injEq] at hu
    subst hu
    match j, hb with
    | 0, hb => cases hb; cases op <;> simp [Op.mapR] at eq; obtain ⟨rfl,rfl,rfl⟩ := eq; exact .read _ he
    | 1, hb =>
      cases hb; cases op <;> simp [Op.mapR] at eq
      exact .write _ v he (source (fp := ls) (by simp [storeRec]) eq)
  all_goals (exfalso; first | (subst shape; simp at hu) | (obtain ⟨rfl,-⟩ := shape; simp at hu) | (obtain ⟨_,rfl,-⟩ := shape; simp at hu) |
    (obtain ⟨_,_,rfl⟩ := shape; simp at hu) | (obtain ⟨_,_,_,rfl⟩ := shape; simp at hu) | (obtain ⟨_,_,_,_,rfl⟩ := shape; simp at hu))

/-- Which of a copy's events an operation is: the read, the write or the report. -/
def _root_.Lachesis.Op.part {R : Type} (o : Op R .unit) : Nat := match o with
  | .read .. => 0
  | .copy .. => 1
  | _ => 2

/-- A copy has one event of each part. -/
theorem unit_eq (S : Story ℓ d runs) (P : Part d runs G name) {e' : E} {b b' : Access Loc E .unit} (he : G.ev e = .unit f b)
    (he' : G.ev e' = .unit f b') (same : b.op.part = b'.op.part) : e = e' := by
  obtain ⟨t,i,u,j,p,a,r,b0,row,hn,hf,hb,eq⟩ := S.unit_cases P he
  obtain ⟨t',i',u',j',p',a',r',b0',row',hn',hf',hb',eq'⟩ := S.unit_cases P he'
  cases hf.symm.trans hf'
  obtain rfl := row.line.symm.trans row'.line
  obtain ⟨-,rfl,rfl⟩ := row.same row'
  have part {R R' : Type} (g : R → R') (o : Op R .unit) : (o.mapR g).part = o.part := by cases o <;> rfl
  have e1 : b0.op.part = b0'.op.part := by
    have h := congrArg Op.part (Access.mk.inj eq).2
    have h' := congrArg Op.part (Access.mk.inj eq').2
    rw [part,part] at h h'
    exact h.symm.trans (same.trans h')
  suffices j = j' by subst this; exact P.inj (hn.trans hn'.symm)
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp hb
  rw [hu,Option.bind_some] at hb'
  have shape := row.record
  have at_ (h : ∀ (j : Nat) (b : Access Loc Nat .unit), us[j]? = some b → b.op.part = j) : j = j' := by rw [← h j _ hb,← h j' _ hb',e1]
  cases a <;> simp only [Act.map,Act.Record] at shape
  case fill =>
    obtain ⟨ls,ld,lm,v,w,-,-,-,rfl⟩ := shape
    match u, hu with
    | 0, hu =>
      cases hu
      refine at_ fun j b h => ?_
      match j, h with
      | 0, h | 1, h | 2, h => cases h; rfl
    | _+1, hu => simp [tileRec] at hu
  case drain =>
    obtain ⟨ls,ld,v,-,-,rfl⟩ := shape
    match u, hu with
    | 0, hu =>
      cases hu
      refine at_ fun j b h => ?_
      match j, h with
      | 0, h | 1, h => cases h; rfl
    | _+1, hu => simp [storeRec] at hu
  all_goals (exfalso; first | (subst shape; simp at hu) | (obtain ⟨rfl,-⟩ := shape; simp at hu) | (obtain ⟨_,rfl,-⟩ := shape; simp at hu) |
    (obtain ⟨_,_,rfl⟩ := shape; simp at hu) | (obtain ⟨_,_,_,rfl⟩ := shape; simp at hu) | (obtain ⟨_,_,_,_,rfl⟩ := shape; simp at hu))

end Story
end Lachesis.Pipeline
