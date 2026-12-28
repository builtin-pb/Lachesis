import Kernels.FA4SplitContext.CombineRegisters
import Kernels.FA4SplitContext.CombineReply
import Kernels.FA4SplitContext.CScanOrigin

/-! # Where the shared base comes from

The first exchange broadcasts the dynamic base. Its arrival witnesses a
write after the parameter prefix. Uniqueness of meeting number zero
identifies this same exchange in the issued steps.
-/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec

variable {L : Type} {e : Env Reg L} {s z : State} {r : StepOut L}
  {tid q : Nat} {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}

private theorem symbol (T : Text e)
    (at_ : At (fun _ => True) s 19 0 (CScan.loaded c tid q))
    (step : Next e s r z) :
    r = ⟨[],[]⟩ ∧ At (fun _ => True) z 20 0 [(24,1024),(0,tid)] := by
  have line : e.code[s.pc]? = some (none,.alu .mov 24 [.shared 1024]) := by
    rw [at_.pc]; exact T.code.code rfl
  have src : vals 0 (CScan.loaded c tid q) [.shared 1024] = some [1024] := rfl
  have valid := Control.real step ((alu_can (x:=24) (o:=.mov) T.code at_ src rfl
    ((gives_apply rfl).2 (a_mov 1024).symm)).valid line rfl)
  obtain ⟨a,w,gives,hy⟩ := alu_did T.code at_ src rfl (took line rfl valid)
  rw [(gives_apply rfl).1 gives,a_mov] at hy
  exact ⟨a,hy.pc,hy.mt,fun _ _ hx => hy.kn (Keeps.lookup (b':=[(24,1024),(0,tid)])
    ⟨rfl,rfl,trivial⟩ hx),trivial⟩

private theorem broadcast (T : Text e)
    (at_ : At (fun _ => True) s 20 0 [(24,1024),(0,tid)])
    (step : Next e s r z) :
    (∃ ins, (r.own[0]?).bind (·[0]?) = some (.meet (e.meet full 0) ⟨20,1024⟩ ins)) ∧
    (heard 20 (fun _ => 1024) r → StateOk tid z) := by
  let op : Instr Reg := .shfl .idx 25 26 (.reg 24) (.imm 0) (.imm 31) (.imm full)
  let after (y : Told) := (y.ins 0).map fun o => (s.set 25 o.arg).set 26 1
  have line : e.code[s.pc]? = some (none,op) := by rw [at_.pc]; exact T.code.code rfl
  have source : ∀ i : Fin 32, shflSrc .idx i 0 31 = (0,true) := by decide +kernel
  have effect (y : Told) (p : Pick) :
      Instr.step e s y p op = meetStep e s op 1024 false y p [] (after y) := by
    have held : s.val e (.reg 24) = some 1024 := at_.kn (x:=24) rfl
    change ((s.val e (.reg 24)).bind fun _ => _) = _
    rw [held]
    simp only [TState.val,Option.bind_some,Option.bind_eq_bind,source]
    rfl
  have valid := Control.real step (by
    apply Can.valid line rfl
    refine ⟨.all,.all,?_⟩
    rw [effect]
    simp only [meetStep,show op.mask = some (.imm full) from rfl,
      show s.val e (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
      guard,allLanes,show full.testBit e.lane = true from allLanes _,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩)
  obtain ⟨y,p,h⟩ := took line rfl valid
  rw [effect] at h
  simp only [meetStep,show op.mask = some (.imm full) from rfl,
    show s.val e (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
    guard,allLanes,show full.testBit e.lane = true from allLanes _,↓reduceIte,Option.pure_def,show full % 2^32 = full from rfl,
    List.append_nil,Bool.and_true,Option.some.injEq,Prod.mk.injEq] at h
  have head : (r.own[0]?).bind (·[0]?) = some (meetEv e s full 1024 y.ins) := by
    rw [← h.1]
    cases a : MeetOk s y.ins <;> cases b : after y <;> rfl
  refine ⟨⟨y.ins,by simpa only [meetEv,at_.pc,at_.mt] using head⟩,?_⟩
  intro heard_
  have got := heard_ _ _ y.ins head
  have compatible : Compatible 20 (fun _ => 1024) y.ins :=
    fun j _ hj => Option.some.inj (hj.symm.trans (got j))
  have written : after y = some ((s.set 25 1024).set 26 1) := by simp [after,got]
  rw [compatible.site at_.pc,if_pos rfl,written] at h
  rw [← h.2]
  refine ⟨.inl ⟨?_,?_⟩,0,by decide,?_⟩
  · change 21 ≤ s.pc + 1
    rw [at_.pc]
  · change s.pc + 1 < 567
    rw [at_.pc]; decide
  change Holds tid 0 (s.pc+1) _
  rw [at_.pc]
  intro d hd
  change d ∈ [0,25] at hd
  rcases List.mem_cons.mp hd with rfl|hd
  · exact at_.kn (x:=0) (v:=tid) rfl
  cases List.mem_singleton.mp hd
  rfl

variable (H : History c S p f a) (ht : t.1.val = 2)
include H ht

theorem text : Text (S.prog.env t) := by
  refine ⟨CScan.text H ht,?_⟩
  rw [(CScan.code H ht).1,List.length_append,combine.body]
  simp

set_option maxHeartbeats 1000000 in
theorem seed {j : Nat} {r}
    (at_ : (H.runs t)[j]? = some r)
    (shape : (exchange (S.prog.env t) 20 (fun _ => 1024)).shape 0 r)
    (answer : heard 20 (fun _ => 1024) r)
    (visible : H.Visible t j r) :
    j = 22 ∧ ∃ s z, StateOk t.2.2.val s ∧ Issues (S.prog.env t) s ((H.runs t).drop 23) z := by
  obtain ⟨v,u,pc,mt,rfl⟩ := exchange_done shape answer
  obtain ⟨w,ev⟩ := visible (k:=0) (j:=1) rfl
  have writes : H.X.Writes w := by simp [Writes,acc?,ev,Op.writes]
  obtain ⟨s,z,hs,le,run⟩ := CScan.loaded_before H ht ev writes
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have ok : 21 < (H.runs t).length := by omega
  rw [List.drop_eq_getElem_cons ok] at run
  obtain ⟨y,step,rest⟩ := run
  obtain ⟨eq,hy⟩ := symbol (text H ht) hs step
  have gt : 21 < j := by
    rcases le.eq_or_lt with rfl|lt
    · rw [List.getElem?_eq_getElem ok,eq] at at_
      cases at_
    exact lt
  have ok' : 22 < (H.runs t).length := by omega
  rw [List.drop_eq_getElem_cons ok'] at rest
  obtain ⟨z',step',last⟩ := rest
  obtain ⟨⟨ins,hit⟩,next⟩ := broadcast (text H ht) hy step'
  have here : ownAt H.runs t 22 0 0 =
      some (.meet ((S.prog.env t).meet full 0) ⟨20,1024⟩ ins) := by
    rw [ownAt,List.getElem?_eq_getElem ok']; exact hit
  have there : ownAt H.runs t j 0 0 =
      some (.meet ((S.prog.env t).meet full 0) ⟨20,1024⟩ u.ins) := by
    rw [ownAt,at_]
    simp only [Option.bind_some,syncEvs,List.getElem?_cons_zero,List.getElem?_cons_succ,meetEv,pc,mt]
  have same : j = 22 := by
    by_contra ne
    exact (Nat.lt_irrefl _ (ordered H here there (by omega)))
  subst j
  rw [List.getElem?_eq_getElem ok'] at at_
  rw [Option.some.inj at_] at next
  exact ⟨rfl,z',z,next answer,last⟩

end Lachesis.FA4SplitContext.Combine.Shared
