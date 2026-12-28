import Kernels.FA4SplitContext.MatrixPrefix
import Kernels.FA4SplitContext.MatrixGateJoin
import Kernels.FA4SplitContext.CorrReads

/-! # Neither gate two nor the handle load can be mistaken for an earlier action -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m : Nat}
  {y : Ev Location} {e : H.E}

variable {env : Env Reg Location} {pc v b arg : Nat} {xs ys : List Location}

private def before (x : Nat) : Ev Location → Prop
  | .meet _ o _ => o.arg ≠ 2
  | .acc ⟨fp,.read .weak .ret _⟩ => fp ≠ shared x 312 4
  | _ => True

private def Early (x : Nat) (a : Entry Location) : Prop :=
  ∀ ⦃m r⦄, a.shape m r → ∃ y, (r.own[0]?).bind (·[0]?) = some y ∧ before x y

private theorem from_arg {κ : Fin S.launches.length} {p : Front.Var} {n a : Nat} :
    paramBytes (S:=S) κ p a n ≠ shared x 312 4 := by
  intro eq
  have mem : (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) 312) ∈ shared x 312 4 := by
    exact .head _
  rw [← eq] at mem
  obtain ⟨_,_,bad⟩ := List.mem_map.mp mem
  simp at bad

private theorem Early.load {κ : Fin S.launches.length} {p : Front.Var} {n a : Nat} :
    Early x (read pc (paramBytes (S:=S) κ p a n) v) := by
  rintro _ _ ⟨_,rfl⟩
  exact ⟨_,rfl,from_arg⟩

private theorem Early.twin {κ : Fin S.launches.length} {p : Front.Var} {n a : Nat} :
    Early x (twins pc (paramBytes (S:=S) κ p a n) ys v b) := by
  rintro _ _ ⟨_,_,rfl⟩
  exact ⟨_,rfl,from_arg⟩

private theorem Early.swap {values : Nat → Nat} (ne : values env.lane ≠ 2) :
    Early x (exchange env pc values) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> exact ⟨_,rfl,ne⟩

noncomputable def initialGrant (t : S.Thread) :=
  collective (S.prog.env t) 1362 (Nat.pair 512 1336) (grant (S.prog.env t) t.2.1.val)

noncomputable def requesting (c : FA4SplitContext.Call) (t : S.Thread) :=
  boot c t ++ [read 1360 (params t 17) c.batch]

private theorem early :
    ∀ a ∈ requesting c t ++ [initialGrant t], Early t.2.1.val a := by
  simp only [requesting,boot,arguments,field,params,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,true_and,and_true,Early.load,Early.twin]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ _ rfl
    exact ⟨_,rfl,trivial⟩
  · simp only [prologue,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    refine ⟨.swap (by decide),.swap (by decide),.swap (by decide),?_,?_,?_,?_,?_⟩
    · rintro _ _ rfl
      exact ⟨_,rfl,trivial⟩
    · rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ <;> exact ⟨_,rfl,show (0 : Nat) ≠ 2 from by decide⟩
    · rintro _ _ rfl
      exact ⟨_,rfl,trivial⟩
    · rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ <;> exact ⟨_,rfl,show (0 : Nat) ≠ 2 from by decide⟩
    rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ <;> exact ⟨_,rfl,show (0 : Nat) ≠ 2 from by decide⟩
  rintro _ _ ⟨_,_,_,_,_,_,_,rfl|⟨rfl,_⟩⟩ <;>
    exact ⟨_,rfl,show Nat.pair 512 1336 ≠ 2 from by decide⟩

theorem granted_first (F : Frame H) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 12)
    (ev : H.X.ev e = .own t (t,i) k y) (hit : Gate.Hit H t i m) :
    ∃ j < i, ∃ r m, (H.runs t)[j]? = some r ∧
      (initialGrant t).shape m r ∧ (initialGrant t).reply r := by
  obtain ⟨s,u,b,hr,_,_⟩ := hit
  refine earlier F ht warp ev hr (requesting c t) (initialGrant t)
    ⟨[named (S.prog.env t) 1363 2 416 true],?_⟩ ?_
  · simp only [requesting,initialGrant,beforeRead,List.append_assoc,List.cons_append,List.nil_append]
  intro a ha m shape
  obtain ⟨y,eq,ok⟩ := early a ha shape
  cases Option.some.inj (show some (meetEv (S.prog.env t) s full 2 u.ins) = some y from eq)
  exact ok rfl

theorem before_handle (F : Frame H) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 12)
    {v : Val} (ev : H.X.ev e = .own t (t,i) k y)
    (hr : (H.runs t)[i]? =
      some ⟨[[.acc ⟨shared t.2.1.val 312 4,.read .weak .ret v⟩]],[]⟩) :
    ∃ j < i, ∃ w q d z, Gate.At H t.2.1.val t 0 j ∧
      H.X.ev w = .own t (t,j) 2 (Gate.inc t.2.1.val d) ∧
      H.X.ev q = .own t (t,j) 3 (Gate.checkPhase t.2.1.val d z) := by
  have pre : requesting c t ++ [initialGrant t] ++
      [named (S.prog.env t) 1363 2 416 true] = beforeRead c t := by
    simp only [requesting,initialGrant,beforeRead,List.append_assoc,List.cons_append,List.nil_append]
  have seen := earlier F ht warp ev hr _ _ ((by rw [pre]) :
    requesting c t ++ [initialGrant t] ++ [named (S.prog.env t) 1363 2 416 true] <+: beforeRead c t)
  obtain ⟨j,lt,r,m,hj,shape,ok⟩ := seen (by
    intro a ha m shape
    rcases List.mem_append.mp ha with early'|late
    · obtain ⟨y,eq,kind⟩ := early a early' shape
      cases Option.some.inj eq
      exact kind rfl
    obtain rfl := List.mem_singleton.mp late
    obtain ⟨s,u,_,_,eq|⟨eq,_⟩⟩ := shape <;> cases eq)
  obtain ⟨s,u,hs,_,rfl⟩ := named_done shape ok
  have hit : Gate.Hit H t j 0 := ⟨s,u,true,hj,by rw [hs]; rfl,fun _ => rfl⟩
  have vis := H.visible_before ev lt hj
  obtain ⟨_,raw⟩ := vis (k:=0) (j:=0) rfl
  have at_ := Gate.located F ht raw hit
  obtain ⟨d,z,ha,hq⟩ := at_.raw rfl
  obtain ⟨w,arr⟩ := H.earlier ev (.inl lt) ha
  obtain ⟨q,wait⟩ := H.earlier ev (.inl lt) hq
  exact ⟨j,lt,w,q,d,z,at_,arr,wait⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.granted_first
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.before_handle
