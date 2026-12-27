import Kernels.SparseAttention.BankMark

/-! # The same lane cannot occupy a pipeline turn twice -/

namespace Lachesis.SparseAttention.Bank
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {rs : List Rec} {ts : List (Option Tree.Item)} {m n i j : Nat} {tree last : Tree} {a : MbOp}

structure Clock (H : History k d) : Prop where
  packets : ∀ t : Thread k, Checks True H.runs t (Tree.program t (tasks k H.runs t.1))
  course : ∀ t : Thread k, Course H t 0 (itinerary H t) (Tree.program t (tasks k H.runs t.1))

noncomputable def keptRec (c : Nat) (r : Rec) : Bool :=
  open Classical in decide (Mark c r)

theorem Checks.count (check : Checks True H.runs t tree)
    (path : (Tree.plan (env k d t)).Path m tree rs ts n last) :
    rs.countP (keptRec t.1) = ((ticks ts).filter kept).length := by
  classical
  induction path with
  | nil => rfl
  | skip h _ _ => cases h
  | @does m q r tag _ _ rs ts _ _ h _ ih =>
    cases tag with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      have neg : ¬Mark t.1 ⟨[],[]⟩ := by simp [Mark,Touch]
      rw [List.countP_cons,show keptRec t.1 ⟨[],[]⟩ = false by simp [keptRec,neg],ih check]
      rfl
    | some x =>
      obtain ⟨act,next,rfl,node,_,rfl,rfl⟩ := h
      cases check with
      | step site cont =>
        have pkt := (site _ _ _ _ node.2.2.2).1
        rw [List.countP_cons, ih (cont _ _)]
        unfold ticks
        rw [List.filterMap_cons]
        simp only [Option.bind_some,node.2.1]
        cases h : act.tick with
        | none => simp [keptRec,pkt.mark,h]
        | some op => cases e : kept op <;> simp [keptRec,pkt.mark,h,e]

def line (H : History k d) (t : Thread k) : List MbOp :=
  ((work k H.runs t.1).flatMap (rowTicks t)).filter kept

noncomputable def place (H : History k d) (t : Thread k) (i : Nat) :=
  ((H.runs t).take i).countP (keptRec t.1)

theorem Clock.at_line (C : Clock H) (h : H.AtTick t i a) (cell : Cell a.offset) :
    (line H t)[place H t i]? = some a := by
  obtain ⟨ts,m,act,next,x,path,hr,node,tick⟩ := h
  obtain ⟨rest,eq,now,_⟩ := (C.course t).ticks path
  have head := now _ _ rfl _ tick
  have use : kept a = true := decide_eq_true cell.2
  cases rest with
  | nil => contradiction
  | cons op rest =>
    obtain rfl : op = a := Option.some.inj head
    rw [line,← project,eq,List.filter_append,place,(C.packets t).count path,
      List.getElem?_append_right le_rfl,Nat.sub_self,List.filter_cons_of_pos use]
    rfl

end Lachesis.SparseAttention.Bank
