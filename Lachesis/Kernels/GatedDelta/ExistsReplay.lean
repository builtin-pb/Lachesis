import Proofs.Exist.Single

/-! # Serial replay of a tensor copy with a descriptor in memory

A copy with a single destination first reads its map. If the descriptor or
the box is invalid the model emits just that read and a failure. Otherwise
the source read follows, then the data and padding writes, then the signal.
The descriptor is read from the same snapshot in either case. -/

namespace Lachesis.Exist.Single

variable {L R : Type} [DecidableEq L] [DecidableEq R] {d : L → Space} {M : Mem L}
  {fail : Nat} {env : Env R L} {s z : TState R} {r : StepOut L}

/-- What remains of a one-destination copy after the map has been read. -/
private def withMap (lm : List L) (a : Nat) (v : Val) (o : AsyncOp)
    (s : TState R) (copy : Option (List (List (Access L Nat .unit)))) :
    Option (StepOut L × TState R) :=
  let rm : Access L Nat .unit := ⟨lm, .read .weak (.feed (.map a)) v⟩
  let us := copy.getD [[rm]]
  let out := (⟨[us.map fun _ => .issue o],us⟩ : StepOut L)
  some (if copy.isSome then out else out.fail, s.adv)

omit [DecidableEq R] in
private theorem failedRead {lm v} (m : Option Nat) (a : Nat) (h : Mem.Read d M lm v) :
    Accepted d M fail s (withMap lm a v (if m.isSome then .bulkMb else .bulkGroup) s none) := by
  refine ⟨⟨okRead h rfl rfl,trivial⟩,rfl,rfl,?_,?_⟩ <;>
    cases m <;> simp [StepOut.fail]

private theorem bindMap {A B : Type} {x : Option A} {a : A} {f : A → Option B}
    (h : x = some a) : x.bind f = f a := by rw [h]; rfl

set_option maxHeartbeats 1600000 in
theorem mappedCopy {dw sw dst src sz mb g told pick a lm v}
    (h : Instr.step env s told pick (.cpBulk dw sw dst src sz mb none g) = some (r,z))
    (box : ∀ k, sz ≠ .bytes k)
    (addr : s.val env (if sw = .sp .global then src else dst) = some a)
    (mem : env.tmap a = none) (bytes : env.bytes (.sp .global) 128 128 a = some lm)
    (read : Mem.Read d M lm v) :
    ∃ reply, reply.unit 0 0 = v ∧
      Accepted d M fail s (Instr.step env s reply pick (.cpBulk dw sw dst src sz mb none g)) := by
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,g1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,g2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l,hl,-⟩ := Option.bind_eq_some_iff.mp h
  have ea : (if sw = .sp .global then c else b) = a := by
    split at addr <;> simp_all only [↓reduceIte,Option.some.injEq]
  have el : l = some lm := by
    rw [ea] at hl
    cases sz
    · exact (box _ rfl).elim
    all_goals simp [mem,bytes] at hl; exact hl.symm
  subst l
  let tell (x y : Val) : Told := ⟨told.own,fun _ i => if i = 0 then v else if i = 1 then x else y,told.ins⟩
  have made (x y) : Instr.step env s (tell x y) pick (.cpBulk dw sw dst src sz mb none g) = _ :=
    (bindMap hb).trans ((bindMap hc).trans ((bindMap hm).trans ((bindMap hx).trans ((bindMap g1).trans ((bindMap g2).trans
      (bindMap hl))))))
  suffices ∃ x y, Accepted d M fail s (Instr.step env s (tell x y) pick (.cpBulk dw sw dst src sz mb none g)) by
    obtain ⟨x,y,h⟩ := this
    exact ⟨tell x y,rfl,h⟩
  have guardOk : (guard (True ∧ [((dw, some) : Win × (Nat → Option Nat))] ≠ []) : Option Unit) = some () := by simp [guard]
  simp only [made,Option.mapM_none,Option.bind_some,Env.dests,List.zipIdx_cons,List.zipIdx_nil,
    Option.isSome_some,or_true,guardOk,Option.pure_def,Option.toList_some,
    ↓reduceIte,tell,ea,List.map_cons,List.map_nil,List.length_singleton,List.mapM_cons,List.mapM_nil,
    Option.bind_eq_bind]
  generalize env.copies s dw sw b c _ sz = ps
  cases ps with
  | none => exact ⟨v,v,failedRead m a read⟩
  | some ps =>
  simp only [Option.bind_some]
  cases ((ps.partition (·.1.isSome)).1.filterMap (·.1)).mapM (env.locate sw 1) with
  | none => exact ⟨v,v,failedRead m a read⟩
  | some ls =>
  simp only [Option.bind_some]
  cases (ps.partition (·.1.isSome)).1.mapM (fun p => env.locate dw 1 p.2) with
  | none => exact ⟨v,v,failedRead m a read⟩
  | some ld =>
  simp only [Option.bind_some]
  cases (ps.partition (·.1.isSome)).2.mapM (fun p => env.locate dw 1 p.2) with
  | none => exact ⟨v,v,failedRead m a read⟩
  | some lf =>
  simp only [Option.bind_some]
  obtain ⟨x,rx⟩ := Mem.read_exists d M ls
  cases m with
  | none =>
    refine ⟨x,v,?_,rfl,rfl,by simp,by simp⟩
    apply issues
    cases lf.isEmpty
    · exact ⟨okRead read rfl rfl,okRead rx rfl rfl,okWrite rfl rfl,okWrite rfl rfl,trivial⟩
    · exact ⟨okRead read rfl rfl,okRead rx rfl rfl,okWrite rfl rfl,trivial⟩
  | some n =>
    simp only [Option.mapM_some]
    cases g <;> simp only [Bool.false_eq_true,ite_true,ite_false]
    case' true =>
      cases env.rank n
      · exact ⟨v,v,failedRead (some n) a read⟩
      rename_i j
      simp only [Option.bind_some]
      cases env.mapa n (route true j j)
      · exact ⟨v,v,failedRead (some n) a read⟩
      rename_i k
      simp only [Option.bind_some]
      cases env.mbar dw k
      · exact ⟨v,v,failedRead (some n) a read⟩
      rename_i lb
    case' false =>
      cases env.mbar dw n
      · exact ⟨v,v,failedRead (some n) a read⟩
      rename_i lb
    all_goals
      obtain ⟨y,ry⟩ := Mem.read_exists d (if lf.isEmpty then M.put ld x else (M.put ld x).put lf (.num 0)) lb
      refine ⟨x,y,?_,rfl,rfl,by simp,by simp⟩
      apply issues
      by_cases fl : lf.isEmpty <;> simp only [fl,ite_true,ite_false,Bool.false_eq_true] at ry ⊢
      · exact ⟨okRead read rfl rfl,okRead rx rfl rfl,okWrite rfl rfl,okRead ry rfl rfl,trivial⟩
      · exact ⟨okRead read rfl rfl,okRead rx rfl rfl,okWrite rfl rfl,okWrite rfl rfl,okRead ry rfl rfl,trivial⟩

end Lachesis.Exist.Single
