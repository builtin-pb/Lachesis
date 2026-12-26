import Kernels.GemmFp4.UnitByte
import Kernels.GemmFp4.Shared

/-! # Asynchronous units that write or read the input ring -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name) (done : Finishes ℓ runs)

  {p p' : Spot} {N j k q : Nat} {r r' : StepOut Loc}

  {z : Access Loc Nat .unit} {o : Nat} {x y s : E}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

theorem octet_inj {d n : Nat} : octet u o = octet d n ↔ u = d ∧ o = n := by
  constructor
  · intro e;cases e;exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩; rfl

include hx in
theorem octet_home (u o : Nat) : X.space (octet u o) = .shared ∧ X.home (octet u o) = u := by
  rw [hx.space,location_home hx]; exact ⟨rfl,rfl⟩

/-- Write `x` of the load that thread `t` made at line `q` of step `N`, for bytes of CTA `u`: issued by `i`, told by the signal `s`. -/
structure Fill (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (runs : Thread ℓ → List (StepOut Loc)) (name : E → Name (Thread ℓ) Loc) (t : Thread ℓ) (N q m : Nat) (x i s : E) : Prop where
  did : ∃ r, Did runs t (inStep ℓ N q) m r
  ship : q ∈ ships
  signalName : name s = .unit t m 0 2
  signal : ∃ tx y, X.ev s = .unit i (.signal (bytes (2 * pair t) (full' (N % 5)) 8) (.mb 0 tx) y)
  issued : name i = .own t m 0 0
  issue : X.ev i = .own t (t,m) 0 (.issue .bulkMb)
  unit : X.issueOf x = some i
  access : SharedAccess X (other t) x
  writes : X.Writes x ∧ X.operand? x = none
  span : ∀ l, X.In x l → ∃ j < (slab (N % 5) q).2, l = octet (other t) ((slab (N % 5) q).1 + j)

/-- Read `x` of the operation that thread `t` made at line `q` of step `N`, for byte `o` of CTA `u` of its pair. -/
structure Used (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (runs : Thread ℓ → List (StepOut Loc)) (t : Thread ℓ) (N q m u o : Nat) (x i : E) : Prop where
  did : ∃ r, Did runs t (inStep ℓ N q) m r
  feed : q ∈ feeds
  issue : ∃ op : AsyncOp, op.committed ∧ X.ev i = .own t (t,m) 0 (.issue op)
  unit : X.issueOf x = some i
  access : SharedAccess X u x
  reads : ¬X.Writes x
  near : u / 2 = pair t
  span : Spans (N % 5) o 1


theorem op_copy {R S : Type} {f : R → S} {o : Op R .unit} {n : S} (h : o.mapR f = .copy n) : ∃ w, o = .copy w := by
  cases o <;> simp [Op.mapR] at h; exact ⟨_,rfl⟩
theorem op_read {R S : Type} {p : Perf} {f : R → S} {o : Op R p} {st : Strength Rd} {u : Use p} {x : Val} (h : o.mapR f = .read st u x) : o = .read st u x := by
  cases o <;> simp [Op.mapR] at h; obtain ⟨rfl,rfl,rfl⟩ := h; rfl
theorem op_write {R S : Type} {p : Perf} {f : R → S} {o : Op R p} {st : Strength Wr} {n : Nat} (h : o.mapR f = .write st n) : o = .write st n := by
  cases o <;> simp [Op.mapR] at h; obtain ⟨rfl,rfl⟩ := h; rfl

include h hx named inj cover in
theorem filled_of (D : Did runs t (inStep ℓ N q) m r) (hq : q ∈ ships)
    (key : name x = .unit t m k j) (hit : (r.unit[k]?).bind (·[j]?) = some z)
    (far : 104 ≤ o) (at_ : X.In x (octet u o)) :
    ∃ i s, Fill X runs name t N q m x i s := by
  obtain ⟨i,⟨fp,op⟩,ev,ni,eq⟩ := Prog.unit_ev named key D.row hit
  obtain ⟨rfl,ope⟩ := Access.mk.inj eq
  have at' : octet u o ∈ z.fp := by simpa [Exec.In,Exec.fp,ev] using at_
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ls,ld,lf,y,w,rfl,read,span,_⟩ := D.loads h hq
  have i1 : k < 1 := (List.getElem?_eq_some_iff.mp hu).1
  obtain rfl : k = 0 := by omega
  obtain ⟨s,i',ns,ni',issue,ev'⟩ := D.signal named cover (op := .bulkMb) (i := 0) (j := 2)
    (ls := bytes (2 * pair t) (full' (N%5)) 8) (upd := .mb 0 (-((slab (N%5) q).2 : Int))) (val := w) rfl rfl
  obtain rfl := inj (ni.trans ni'.symm)
  have sub : (∀ l ∈ z.fp, l ∈ ld ++ lf) ∧ (z.op = .copy 0 ∨ z.op = .write .weak 0) := by
    obtain rfl := (Option.some.inj hu).symm
    have mem := List.mem_of_getElem? hb
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (rfl|rfl|rfl)|rest
    · obtain ⟨_,_,loc⟩ := read _ at'
      obtain ⟨_,_,_,_,eq⟩ := KLaunch.allocLoc_heap loc; cases eq
    · exact ⟨fun _ h => List.mem_append_left _ h,.inl rfl⟩
    · have := (octet_mem.mp at').2; unfold full' at this; omega
    split at rest
    · contradiction
    cases List.mem_singleton.mp rest
    exact ⟨fun _ h => List.mem_append_right _ h,.inr rfl⟩
  have span' := fun l hl => (span l).mp (sub.1 l hl)
  have key' : (∃ c, op = .copy c) ∨ op = .write .weak 0 := by
    rcases sub.2 with e | e <;> rw [e] at ope
    · exact .inl (op_copy ope)
    · exact .inr (op_write ope)
  refine ⟨i,s,⟨_,D⟩,hq,ns,⟨_,_,ev'⟩,ni,issue,by rw [Exec.issueOf,ev],?_,?_,?_⟩
  · refine shared_access issue rfl ev ?_ at_ (fun l hl => ?_) ?_
    · rcases key' with ⟨c,rfl⟩ | rfl <;> rfl
    · obtain ⟨j,_,rfl⟩ := span' l hl; exact octet_home hx _ _
    · rcases key' with ⟨c,rfl⟩ | rfl <;> simp [Op.operand?]
  · rcases key' with ⟨c,rfl⟩ | rfl <;> simp [Exec.Writes,Exec.acc?,ev,Op.writes,Exec.operand?,Op.operand?]
  intro l hl
  exact span' _ (by simpa [Exec.In,Exec.fp,ev] using hl)

end Lachesis.GemmFp4
