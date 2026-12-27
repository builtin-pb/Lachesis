import Kernels.SparseAttention.CancelStart
import Proofs.Kit.Events

/-! # The events of one request

A thread record's singleton stage can name only one event. For the
unit there are two positions, one write and one signal. All proofs
apply to an execution up to a stall. -/

namespace Lachesis.SparseAttention.CLC
open Front Shield Exec

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {i j n c x : Nat} {r : Rec} {a b e e' : H.E} {y y' : Ev Loc} {v : Val}

theorem one_own (h : H.X.ev a = .own t (t,i) j y) (h' : H.X.ev b = .own t (t,i) j y')
    (hr : (H.runs t)[i]? = some r) (one : ∃ y, r.own[j]? = some [y]) : a = b := by
  obtain ⟨name, hi, _, hn, _⟩ := H.graph
  obtain ⟨_, m, h1, h2, h3⟩ := Prog.own_name hn h
  obtain ⟨_, m', h1', h2', h3'⟩ := Prog.own_name hn h'
  cases h1; cases h1'
  obtain ⟨_,ho⟩ := one
  rw [own_at hr,ho] at h3 h3'
  obtain rfl : m = 0 := by cases m <;> simp_all only [Option.bind_some,List.getElem?_cons_succ,
    List.getElem?_nil,reduceCtorEq]
  obtain rfl : m' = 0 := by cases m' <;> simp_all only [Option.bind_some,List.getElem?_cons_succ,
    List.getElem?_nil,reduceCtorEq]
  exact hi (h2.trans h2'.symm)

def renamed (a : Access Loc H.E .unit) (b : Access Loc Nat .unit) : Prop :=
  ∃ (name : H.E → Name (Thread k) Loc) (t : Thread k) (i u : Nat),
    (⟨a.fp,a.op.mapR name⟩ : Access Loc _ .unit) = ⟨b.fp,b.op.mapR (.unit t i u)⟩

theorem renamed.fp {a : Access Loc H.E .unit} {b : Access Loc Nat .unit}
    (h : renamed (H := H) a b) : a.fp = b.fp ∧ a.op.writes = b.op.writes ∧
      a.op.obj = b.op.obj ∧ a.op.blocks = b.op.blocks := by
  obtain ⟨name,t,i,u,h⟩ := h
  obtain ⟨hf,ho⟩ := Access.mk.inj h
  refine ⟨hf,?_⟩
  cases ha : a.op <;> cases hb : b.op <;>
    simp only [ha,hb,Op.mapR,reduceCtorEq] at ho
  all_goals first | exact ⟨rfl,rfl,rfl⟩ | cases ho; exact ⟨rfl,rfl,rfl⟩

theorem renamed.write {a : Access Loc H.E .unit} {ls : List Loc}
    (h : renamed (H := H) a ⟨ls,.write .weak x⟩) : a = ⟨ls,.write .weak x⟩ := by
  obtain ⟨name,t,i,u,h⟩ := h
  rcases a with ⟨fp,op⟩
  cases op <;> simp [Op.mapR] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

theorem renamed.signal {a : Access Loc H.E .unit} {ls : List Loc} {up : Upd}
    (h : renamed (H := H) a (.signal ls up v)) : a = .signal ls up v := by
  obtain ⟨name,t,i,u,h⟩ := h
  rcases a with ⟨fp,op⟩
  cases op <;> simp [Access.signal,Op.mapR] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem unit_at {x : Access Loc H.E .unit} (h : H.X.ev e = .unit a x) :
    ∃ (t : Thread k) (i : Nat) (r : Rec) (y : Ev Loc) (u j : Nat) (z : Access Loc Nat .unit),
      H.X.ev a = .own t (t,i) 0 y ∧ (H.runs t)[i]? = some r ∧
      (r.unit[u]?).bind (·[j]?) = some z ∧ renamed (H := H) x z := by
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨t,i,u,j,r,z,_,hr,hz,hi,hm⟩ := Prog.unit_name hn h
  have hy := hn a
  rw [hi] at hy
  simp only [Prog.evAt,Option.map_eq_some_iff] at hy
  obtain ⟨y,hy,_⟩ := hy
  exact ⟨_,_,_,_,_,_,_,Prog.ev_own hn hi hy,hr,hz,_,_,_,_,hm⟩

theorem one_unit {z z' : Access Loc H.E .unit}
    (h : H.X.ev e = .unit a z) (h' : H.X.ev e' = .unit a z')
    (ha : H.X.ev a = .own t (t,i) 0 y) (hr : (H.runs t)[i]? = some (askRec c x v))
    (same : z.op.obj = z'.op.obj) : e = e' := by
  obtain ⟨name,hi,_,hn,_⟩ := H.graph
  obtain ⟨_,_,u,j,r,b,he,h1,h2,h3,h4⟩ := Prog.unit_name hn h
  obtain ⟨_,_,u',j',r',b',he',h1',h2',h3',h4'⟩ := Prog.unit_name hn h'
  obtain ⟨_,_,h0,h0',_⟩ := Prog.own_name hn ha
  cases h0
  rw [h0'] at h3 h3'
  cases h3; cases h3'
  rw [hr] at h1 h1'
  cases h1; cases h1'
  have pos {u j : Nat} {z : Access Loc H.E .unit} {b : Access Loc Nat .unit}
      (hz : ((askRec c x v).unit[u]?).bind (·[j]?) = some b) (h : renamed (H := H) z b) :
      j = if z.op.obj then 1 else 0 := by
    rw [h.fp.2.2.1]
    rcases u with _ | u <;> rcases j with _ | _ | j <;> simp [askRec] at hz
    all_goals subst b; rfl
  have hq := pos h2 (z := z) ⟨_,_,_,_,h4⟩
  have hq' := pos h2' (z := z') ⟨_,_,_,_,h4'⟩
  rw [same,← hq'] at hq
  subst j
  exact hi (he.trans he'.symm)

end Lachesis.SparseAttention.CLC
