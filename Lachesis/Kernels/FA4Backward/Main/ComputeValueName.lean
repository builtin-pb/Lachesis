import Kernels.FA4Backward.Main.ComputeValueSeries

/-! # Invert a paired issue

The two issue events print alike. Their event names determine which
rank's unit list to use. In that list the only write lies immediately
after the input tuple, at its length. -/

namespace Lachesis.Backward.Main.Product
open Front Setup Exec

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {p : Product t} {u : Told} {v : Pick} {j n : Nat} {o e : H.E}
  {name : H.E → Name S.Thread Place}

def Issued.Recorded (x : Product.Issued D H j) : Prop :=
  (H.runs x.t)[x.n]? = some (x.p.record x.u x.v)

private theorem unitAt {b : Lachesis.Access Place H.E .unit}
    (named : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (hr : (H.runs t)[n]? = some (p.record u v))
    (own : H.X.ev o = .own t (t,n) 0 (.issue p.x.issue))
    (ev : H.X.ev e = .unit o b) :
    ∃ j < 2, ∃ (a : Lachesis.Access Place Nat .unit), ∃ i, name o = .own t n 0 j ∧ name e = .unit t n j i ∧
      (p.unit j u v)[i]? = some a ∧
      (⟨b.fp,b.op.mapR name⟩ : Lachesis.Access Place _ .unit) =
        ⟨a.fp,a.op.mapR (.unit t n j)⟩ := by
  obtain ⟨m,j,eq,no,hi⟩ := Prog.own_name named own
  obtain rfl : m = n := (Prod.mk.inj eq).2.symm
  have hj : j < 2 := by
    cases j with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ j => simp [ownAt,hr,record] at hi
  obtain ⟨t',n',h,i,r,a,pos,recEq,atIndex,iss,effect⟩ := Prog.unit_name named ev
  rw [no] at iss
  simp only [Name.own.injEq] at iss
  obtain ⟨rfl,rfl,_,rfl⟩ := iss
  rw [hr] at recEq
  obtain rfl := Option.some.inj recEq
  refine ⟨_,hj,a,i,no,pos,?_,effect⟩
  interval_cases j <;> exact atIndex

private theorem classify {i : Nat} {a : Lachesis.Access Place Nat .unit}
    (hit : (p.unit j u v)[i]? = some a) :
    (∃ fp op z, (fp,op) ∈ p.inputs j ∧ a = ⟨fp,.read .weak (.feed op) z⟩) ∨
    (i = (p.inputs j).length ∧ ∃ z, a = ⟨outFp t j p.x,.write .weak z⟩) := by
  rw [unit] at hit
  by_cases h : i < (p.inputs j).length
  · rw [List.getElem?_append_left (by simpa using h)] at hit
    obtain ⟨⟨⟨fp,op⟩,k⟩,mem,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hit)
    exact .inl ⟨fp,op,_,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem),rfl⟩
  rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)] at hit
  have size := (List.getElem?_eq_some_iff.mp hit).1
  simp only [List.length_map,List.length_zipIdx,List.length_cons,List.length_nil] at size
  have eq : i = (p.inputs j).length := by omega
  simp only [List.length_map,List.length_zipIdx,eq,Nat.sub_self,List.getElem?_cons_zero,
    Option.some.injEq] at hit
  exact .inr ⟨eq,_,hit.symm⟩

theorem write_name
    (named : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (hr : (H.runs t)[n]? = some (p.record u v))
    (own : H.X.ev o = .own t (t,n) 0 (.issue p.x.issue))
    (unit : H.X.issueOf e = some o) (wr : H.X.Writes e) :
    ∃ j < 2, ∃ z, name o = .own t n 0 j ∧ name e = .unit t n j (p.inputs j).length ∧
      H.X.ev e = .unit o ⟨outFp t j p.x,.write .weak z⟩ := by
  obtain ⟨⟨fp,op⟩,ev⟩ := Exec.unitOf_some unit
  obtain ⟨j,hj,a,i,ii,ie,hit,eq⟩ := unitAt named hr own ev
  rcases classify hit with ⟨_,_,_,_,rfl⟩ | ⟨rfl,z,rfl⟩
  · cases op <;> simp [Op.mapR] at eq
    simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
  cases op <;> simp [Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact ⟨j,hj,_,ii,ie,ev⟩

theorem read_name
    (named : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (hr : (H.runs t)[n]? = some (p.record u v))
    (own : H.X.ev o = .own t (t,n) 0 (.issue p.x.issue))
    (unit : H.X.issueOf e = some o) (rd : H.X.Reads e) :
    ∃ j < 2, ∃ fp op z, name o = .own t n 0 j ∧
      (fp,op) ∈ p.inputs j ∧ H.X.ev e = .unit o ⟨fp,.read .weak (.feed op) z⟩ := by
  obtain ⟨⟨fp,op⟩,ev⟩ := Exec.unitOf_some unit
  obtain ⟨j,hj,a,i,ii,ie,hit,eq⟩ := unitAt named hr own ev
  rcases classify hit with ⟨fs,k,z,mem,rfl⟩ | ⟨rfl,z,rfl⟩
  · cases op <;> simp [Op.mapR] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    exact ⟨j,hj,_,_,_,ii,mem,ev⟩
  cases op <;> simp [Op.mapR] at eq
  simp [Exec.Reads,Exec.acc?,ev,Op.reads] at rd

end Lachesis.Backward.Main.Product

namespace Lachesis.Backward.Main.Issuer
open Front Setup

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : Nat → Nat} {p : Product t} {j k : Nat}

theorem Elected.recorded (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (hj : j < 2) (hit : (products D t)[k]? = some (.mma p)) (ready : p.Ready) :
    (h.chunk all hj hit ready).Recorded := (h.record hit).choose_spec.choose_spec

end Lachesis.Backward.Main.Issuer

#print axioms Lachesis.Backward.Main.Product.write_name
#print axioms Lachesis.Backward.Main.Product.read_name
