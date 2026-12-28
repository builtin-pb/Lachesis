import Kernels.FA4Backward.Main.AllocProtectState

/-! # Protection of the pair allocator

Induct in execution precedence. The state read at any update is
determined by exactly its coherence predecessors. Thus both frees
being present when a complete execution exits rules out a leak.
-/

namespace Lachesis.Backward.Main.Alloc.Updates
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {H : History S} {c : Nat} {x y : Tag} {a p : H.E}

open Classical in
noncomputable def seen (H : History S) (c : Nat) (a : H.E) (x : Tag) : Bool :=
  decide (∃ b, Changed H c b x ∧ H.X.co b a)

theorem seen_iff : seen H c a x = true ↔ ∃ b, Changed H c b x ∧ H.X.co b a := by
  simp [seen]

theorem first (ev : Updates H c) (ha : Changed H c a .take) :
    seen H c a = fun _ => false := by
  funext x
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨b,hb,ba⟩ := seen_iff.mp h
  by_cases eq : x = .take
  · subst x
    obtain rfl := ev.once ha hb
    exact H.ok.wf.co_irrefl _ ba
  obtain ⟨z,hz,zb⟩ := ev.leads hb eq
  obtain rfl := ev.once ha hz
  exact H.ok.co_cycle ba zb

private theorem next (ev : Updates H c) (ha : Changed H c a x) (hp : Changed H c p y)
    (rf : H.X.rf p (word c) a) : seen H c a = Tag.mark (seen H c p) y := by
  funext z
  apply Bool.eq_iff_iff.mpr
  rw [seen_iff,Tag.mark]
  split
  · next eq =>
      subst z
      exact iff_of_true ⟨p,hp,(H.ok.rmw_source rf ha.info.2.1).1⟩ rfl
  next ne =>
    rw [seen_iff]
    constructor
    · rintro ⟨b,hb,ba⟩
      rcases (ev.cut hb ha rf).mp ba with rfl|bp
      · exact (ne (hb.tag hp)).elim
      exact ⟨b,hb,bp⟩
    rintro ⟨b,hb,bp⟩
    exact ⟨b,hb,(ev.cut hb ha rf).mpr (.inr bp)⟩

private theorem initial (D : Setup S) (hi : H.X.IsInit p) (hl : H.X.In p (word c)) :
    H.X.wv p = .tmem [.init,.init] := by
  have one : 1 < S.launches.length := by simp [D.ls]
  obtain ⟨l,v,he⟩ := hi
  simp only [In,fp,he,List.mem_singleton] at hl
  subst l
  simp only [wv,he,H.graph.initial_value he]
  exact Launches.init_word (S:=S) ⟨1,one⟩ (l:=.alloc (c-c%2) 2) nofun

private theorem read (ha : Changed H c a x) (rf : H.X.rf p (word c) a)
    (v : Val) (ho : v.obj) (wv : H.X.wv p = v) : H.X.rv a = v := by
  have ret := H.ok.wf.rv_wf a ha.info.1
  have hobj : (H.X.rv a).obj := ret.obj_of rf (by rw [wv]; exact ho)
  refine (H.ok.rv_obj ha.info.1 ?_ hobj).trans wv
  intro l hl
  obtain rfl : l = word c := by simpa [In,ha.info.2.2.2.2] using hl
  exact rf

/-- The grant's base follows from the room check on the *actual*
object state. A span check alone only gives the low bits. -/
theorem update (ev : Updates H c) (ha : Changed H c a x)
    (rv : H.X.rv a = Tag.state (seen H c a)) :
    H.X.wv a = Tag.state (Tag.mark (seen H c a) x) ∧
    (∀ op ∈ H.X.acc? a, op.2.defined) ∧
    (x = .take → H.X.upd? a = some (.alloc 0 16)) := by
  have first' : x = .take → seen H c a = fun _ => false := by
    rintro rfl
    exact ev.first ha
  have later : x ≠ .take → seen H c a .take = true :=
    fun ne => seen_iff.mpr (ev.leads ha ne)
  have fresh : seen H c a x = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨b,hb,co⟩ := seen_iff.mp h
    obtain rfl := ev.once ha hb
    exact H.ok.wf.co_irrefl _ co
  obtain ⟨t,i,b,v,he,fit⟩ := ha
  have read : v = Tag.state (seen H c a) := by
    simpa [Exec.rv,acc?,he,Op.rv?] using rv
  have legal : x = .take → (Tag.state (seen H c a)).fits b 16 = true := by
    intro h
    rw [← read]
    refine fit h ?_
    subst x
    have answer := H.ok.blocks_answers he rfl
    exact beq_iff_eq.mp (show ((Cond.room 16).eval v == some true) = true from answer)
  obtain ⟨done,zero⟩ := Tag.transition first' later fresh legal
  rw [← read] at done
  refine ⟨?_,?_,?_⟩
  · simp [wv,acc?,he,Op.mapR,done]
  · intro op hop
    simp [acc?,he] at hop
    subst op
    simp [Op.defined,done]
  intro h
  rw [zero h,h] at he
  simp [upd?,acc?,he,Tag.update,Tag.test]

theorem values (ev : Updates H c) (D : Setup S) (ha : Changed H c a x) :
    H.X.rv a = Tag.state (seen H c a) ∧ H.X.wv a = Tag.state (Tag.mark (seen H c a) x) := by
  refine Ring.Plan.Protocol.induct_before H.ok H.graph.finite_noninitial
    (P:=fun a => ∀ x, Changed H c a x →
      H.X.rv a = Tag.state (seen H c a) ∧ H.X.wv a = Tag.state (Tag.mark (seen H c a) x))
    ?_ a x ha
  intro b ih y hb
  suffices rv : H.X.rv b = Tag.state (seen H c b) from ⟨rv,(ev.update hb rv).1⟩
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total b _ hb.info.1 hb.hit
  obtain ⟨hw,_,hl,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  refine read hb rf _ (Tag.object _) ?_
  by_cases hi : H.X.IsInit w
  · have empty : seen H c b = fun _ => false := by
      funext z
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨p,hp,co⟩ := seen_iff.mp h
      have ne : w ≠ p := by rintro rfl; exact hp.info.2.2.1 hi
      rcases (ev.cut hp hb rf).mp co with eq|lt
      · exact ne eq.symm
      exact H.ok.co_cycle lt (H.ok.wf.co_init _ _ hi hp.info.2.1 ⟨_,hl,hp.hit⟩ ne)
    rw [empty]
    exact initial D hi hl
  obtain ⟨z,hz⟩ := ev.writer hi hw hl
  rw [ev.next hb hz rf]
  exact (ih w (.single (.inr (.inr ⟨_,rf⟩))) hi z hz).2

theorem grant (ev : Updates H c) (D : Setup S) (ha : Changed H c a .take) :
    H.X.rv a = .tmem [.init,.init] ∧ H.X.upd? a = some (.alloc 0 16) := by
  have rv := (ev.values D ha).1
  refine ⟨?_,(ev.update ha rv).2.2 rfl⟩
  rw [rv,ev.first ha]
  rfl

/-- For a full pair a final write anywhere on this word implies the
presence of both frees. No completion assumption is used for prefixes. -/
theorem protect (ev : Updates H c) (D : Setup S) {done : Prop}
    (complete : done → ∀ ⦃a x⦄, Changed H c a x → ∀ q, ∃ b, Changed H c b (.give q)) :
    H.X.Protected (word c) done := by
  have res : H.X.space (word c) = .res := by
    have one : 1 < S.launches.length := by simp [D.ls]
    rw [H.graph.space]
    simp only [word,Launches.prog,Option.bind_some,List.getElem?_eq_getElem one]
    rfl
  refine .resource res (fun hm ni hl => ⟨(ev.info ni hm hl).1,(ev.info ni hm hl).2.1⟩)
    (fun ha hb na nb la lb => ev.atomic ha hb na nb la lb) ?_ ?_
  · intro a ni hl op hop
    rcases ev.accesses a ni (acc_mem hop).2 hl with ⟨x,hx⟩ | ⟨t,i,k,d,v,he,_⟩
    · exact (ev.update hx (ev.values D hx).1).2.1 op hop
    have ans : d.eval v = some true :=
      beq_iff_eq.mp (show (d.eval v == some true) = true from H.ok.blocks_answers he rfl)
    simp [acc?,he] at hop
    subst op
    simp [Op.defined,ans]
  intro hd a hw ni hl last
  obtain ⟨x,hx⟩ := ev.writer ni hw hl
  rw [(ev.values D hx).2]
  apply Tag.released
  intro q
  rw [Tag.mark]
  split
  · rfl
  next h =>
    obtain ⟨b,hb⟩ := complete hd hx q
    have ne : a ≠ b := by rintro rfl; exact h (hb.tag hx)
    exact seen_iff.mpr ⟨b,hb,(H.ok.wf.co_total a b hw hb.info.2.1 ⟨_,hl,hb.hit⟩ ne).resolve_left
      (last b)⟩

end Lachesis.Backward.Main.Alloc.Updates

#print axioms Lachesis.Backward.Main.Alloc.Updates.protect
