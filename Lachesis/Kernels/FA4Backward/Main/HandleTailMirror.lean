import Kernels.FA4Backward.Main.HandleFrontRegs
import Proofs.Kit.StepReads

/-! # Replaying the issue warp with the canonical handle

The shared load writes register 654. Before deallocation no other
instruction reads it or changes it. Replacing that register by zero
therefore leaves every record unchanged, for the *same* Told and Pick,
and only changes that register in the new state. In particular we do
not have to assume that a post-load shuffle returns the right value.

This specializes the operand argument of Kit.StepReads to the stronger
equation on records needed here.
-/

namespace Lachesis.Backward.Main.Handle.Tail
open Front Setup Script Warp Lachesis.Flow
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {e : Env Reg Place} {s : State} {u : Told} {v : Pick}
  {g : Guard Reg} {op : Instr Reg} {d : Nat}

def correct (s : State) := s.set 654 0

private def image (pair : Record × State) := (pair.1,correct pair.2)

private theorem set (s : State) (ne : d ≠ 654) (x : Nat) :
    (correct s).set d x = correct (s.set d x) := by
  simp only [correct,TState.set]
  congr 1
  funext i
  split_ifs <;> first | rfl | omega

private theorem past (e : Env Reg Place) (s : State) (v : Pick) (ne : 654 ∉ op.dsts) :
    (correct s).past e op v = correct (s.past e op v) := by
  simp only [correct,TState.past,TState.set]
  congr 1
  funext i
  by_cases eq : i = 654
  · subst i
    simp [ne]
  simp [eq]

private theorem unchanged (e : Env Reg Place) (s : State) {a : Src Reg}
    (h : a.reg? ≠ some 654) : (correct s).val e a = s.val e a := by
  cases a <;> simp_all [Src.reg?,TState.val,correct,TState.set]

private theorem args {xs : List (Src Reg)}
    (h : ∀ a ∈ xs, (correct s).val e a = s.val e a) :
    xs.mapM ((correct s).val e) = xs.mapM (s.val e) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,h a (.head _),ih fun b hb => h _ (.tail _ hb)]

private theorem bind {α : Type} {x : Option α} {f k : α → Option (Record × State)}
    (h : ∀ a, f a = (k a).map image) : x.bind f = (x.bind k).map image := by
  cases x with
  | none => rfl
  | some a => exact h a

private theorem mapCorrect {α : Type} (opt : Option α) (k : α → State) :
    opt.map (fun a => correct (k a)) = (opt.map k).map correct := by
  cases opt <;> rfl

private theorem meet (ne : 654 ∉ op.dsts) (mask : op.mask = some (.imm full))
    (x : Nat) (ord : Bool) (rest : List (List (Ev Place))) (test : Bool)
    (after : Option State) :
    meetStep e (correct s) op x ord u v rest (after.map correct) test =
      (meetStep e s op x ord u v rest after test).map image := by
  simp only [meetStep,mask,show ∀ s : State, s.val e (.imm full) = some full from fun _ => rfl,
    Option.bind_eq_bind,Option.bind_some,show MeetOk (correct s) u.ins = MeetOk s u.ins from rfl,
    show ∀ m, syncEvs e (correct s) m x ord u = syncEvs e s m x ord u from fun _ => rfl,
    show ∀ m, meetEv e (correct s) m x u.ins = meetEv e s m x u.ins from fun _ => rfl,
    past e s v ne]
  refine bind ?_
  intro _
  cases after <;> split <;> rfl

def fits : Instr Reg → Bool
  | .bra n => 764 ≤ n && n < 1609
  | .bar _ _ .sync | .fence _ | .relinquish | .alu .. | .commit .. |
    .mma _ _ _ _ _ _ _ _ none _ | .mapa .. | .arrive .. => true
  | .waitLoop _ _ d _ _ _ [] p _ _ => d == p
  | .shfl _ _ _ _ _ _ (.imm m) | .elect _ _ (.imm m) => m == full
  | _ => false

def clean (g : Guard Reg) (op : Instr Reg) : Bool :=
  fits op && 38 ∉ op.dsts && 654 ∉ op.dsts &&
    (Guard.srcs g ++ op.srcs).all (fun a => a.reg? != some 654)

theorem checked {p : Nat} (lo : 764 ≤ p) (hi : p < 1609) :
    clean (backward.line p).1 (backward.line p).2 = true := by
  have valid : (List.range' 764 845).all
      (fun p => clean (backward.line p).1 (backward.line p).2) = true := by decide +kernel
  exact List.all_eq_true.mp valid p (List.mem_range'_1.mpr (by omega))


private theorem mirror (ok : fits op) (ne : 654 ∉ op.dsts)
    (agree : ∀ a ∈ op.srcs, (correct s).val e a = s.val e a) :
    Instr.step e (correct s) u v op = (Instr.step e s u v op).map image := by
  cases op with
  | bra | fence => rfl
  | alu o d xs =>
    have nd : d ≠ 654 := fun eq => ne (by rw [eq]; simp [Instr.dsts])
    have same : xs.mapM ((correct s).val e) = xs.mapM (s.val e) := args agree
    simp only [Instr.step,same,set s nd,Option.bind_eq_bind]
    refine bind fun _ => bind fun _ => rfl
  | mapa d a b =>
    have nd : d ≠ 654 := fun eq => ne (by rw [eq]; simp [Instr.dsts])
    have ha := agree a (by simp [Instr.srcs])
    have hb := agree b (by simp [Instr.srcs])
    simp only [Instr.step,ha,hb,set s nd,Option.bind_eq_bind]
    refine bind fun _ => bind fun _ => bind fun _ => rfl
  | arrive sem sp d a k tx =>
    have nd : d ≠ 654 := fun eq => ne (by rw [eq]; simp [Instr.dsts])
    have ha := agree a (by simp [Instr.srcs])
    have hk := agree k (by simp [Instr.srcs])
    have ht := agree tx (by simp [Instr.srcs])
    simp only [Instr.step,ha,hk,ht,set s nd,Option.bind_eq_bind]
    refine bind fun _ => bind fun _ => bind fun _ => bind fun _ => bind fun _ => rfl
  | commit a cm =>
    have ha := agree a (by simp [Instr.srcs])
    have hm : cm.mapM ((correct s).val e) = cm.mapM (s.val e) := by
      cases cm with
      | none => rfl
      | some m => simp only [Option.mapM,agree m (by simp [Instr.srcs])]
    simp only [Instr.step,ha,hm,Option.bind_eq_bind]
    refine bind fun _ => bind fun _ => bind fun _ => bind fun _ => rfl
  | mma k d o a tr b i ms sc en =>
    cases sc with
    | some => cases ok
    | none =>
      have hs : ms.mapM ((correct s).val e) = ms.mapM (s.val e) :=
        args fun x hx => agree x (by simp [Instr.srcs,hx])
      have he : e.mmaOf (correct s) k d o a tr b i ms none en =
          e.mmaOf s k d o a tr b i ms none en := by
        simp only [Instr.srcs,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,
          List.cons_append,or_imp,forall_and,forall_eq] at agree
        simp only [Env.mmaOf,agree,hs]
      simp only [Instr.step,he,Option.bind_eq_bind]
      refine bind fun _ => bind fun _ => bind fun _ => bind fun _ => bind fun _ => rfl
  | waitLoop o sc d a ph q body p pos hint =>
    cases body with
    | cons => cases ok
    | nil =>
      have eq : d = p := beq_iff_eq.mp ok
      subst p
      have nd : d ≠ 654 := fun eq => ne (by rw [eq]; simp [Instr.dsts])
      have ha := agree a (by simp [Instr.srcs])
      have hq := agree q (by simp [Instr.srcs])
      have hm : hint.mapM ((correct s).val e) = hint.mapM (s.val e) := by
        cases hint with
        | none => rfl
        | some m => simp only [Option.mapM,agree m (by simp [Instr.srcs])]
      have exits (x : Nat) : Exits e d pos (correct (s.set d x)) = Exits e d pos (s.set d x) := by
        simp [Exits,Guard.eval,TState.val,correct,TState.set,nd]
      simp only [Instr.step,ha,hq,hm,iter,runBody,set s nd,Option.bind_eq_bind,Option.bind_some,
        Option.any_some,exits]
      refine bind fun _ => bind fun _ => bind fun _ => bind fun _ => bind fun _ => rfl
  | elect d p m =>
    cases m with
    | imm m =>
      have eq : m = full := beq_iff_eq.mp ok
      subst m
      have nd : d ≠ 654 := fun eq => ne (by rw [eq]; simp [Instr.dsts])
      have np : p ≠ 654 := fun eq => ne (by rw [eq]; simp [Instr.dsts])
      simp only [Instr.step,show ∀ s : State, s.val e (.imm full) = some full from fun _ => rfl,
        Option.bind_eq_bind,Option.bind_some,set s nd,set _ np]
      refine bind fun _ => ?_
      exact meet ne rfl _ _ _ _ (some _)
    | _ => cases ok
  | bar b n f =>
    cases f with
    | sync =>
      have he : (correct s).barId e b = s.barId e b := by
        simp only [TState.barId,agree b (by simp [Instr.srcs])]
      simp only [Instr.step,he,agree n (by simp [Instr.srcs]),Option.bind_eq_bind,
        Option.pure_def,Option.bind_some]
      refine bind fun _ => bind fun _ => bind fun _ => ?_
      exact meet ne rfl _ _ _ _ (some s)
    | _ => cases ok
  | relinquish =>
    simp only [Instr.step,tcStep,Option.bind_eq_bind]
    refine bind fun _ => ?_
    split <;> simp only [Option.bind_some] <;> exact meet ne rfl _ _ _ _ (some s)
  | shfl md d p a b c m =>
    cases m with
    | imm m =>
      have eq : m = full := beq_iff_eq.mp ok
      subst m
      have nd : d ≠ 654 := fun eq => ne (by rw [eq]; simp [Instr.dsts])
      have np : p ≠ 654 := fun eq => ne (by rw [eq]; simp [Instr.dsts])
      simp only [Instr.step,agree a (by simp [Instr.srcs]),agree b (by simp [Instr.srcs]),
        agree c (by simp [Instr.srcs]),Option.bind_eq_bind,set s nd,set _ np]
      refine bind fun _ => bind fun _ => bind fun _ => ?_
      rw [mapCorrect]
      exact meet ne rfl _ _ _ _ _
    | _ => cases ok
  | _ => cases ok

theorem guarded (ok : clean g op) :
    step e (correct s) u v g op = (step e s u v g op).map image := by
  simp only [clean,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨yes,_⟩,ne⟩,reads⟩ := ok
  have guard : g.eval e (correct s) = g.eval e s := by
    rcases g with _ | ⟨p,_⟩
    · rfl
    simp only [Guard.eval,unchanged e s (reads (.reg p) (by simp [Guard.srcs]))]
  simp only [step,guard,Option.bind_eq_bind]
  refine bind ?_
  rintro (_|_)
  · rfl
  exact mirror yes ne fun a ha => unchanged e s (reads a (List.mem_append_right _ ha))

end Lachesis.Backward.Main.Handle.Tail
#print axioms Lachesis.Backward.Main.Handle.Tail.guarded
