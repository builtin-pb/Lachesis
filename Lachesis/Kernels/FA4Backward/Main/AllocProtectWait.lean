import Kernels.FA4Backward.Main.AllocProtect
import Proofs.Kit.Round

/-! # What a stall can still read from the allocator

In the done graph the last coherence state is determined by exactly
the changes present. This discharges a room wait before the sole
grant and the optional peer checks after the corresponding changes.
-/

namespace Lachesis.Backward.Main.Alloc.Updates
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {H : History S} {c : Nat} {x : Tag} {a : H.E}

open Classical in
noncomputable def present (H : History S) (c : Nat) (x : Tag) : Bool :=
  decide (∃ a, Changed H c a x)

theorem present_iff : present H c x = true ↔ ∃ a, Changed H c a x := by
  simp [present]

theorem latest (ev : Updates H c) (D : Setup S) (hw : H.X.Writes a)
    (hl : H.X.In a (word c)) (last : ∀ b, H.X.Writes b → H.X.In b (word c) → ¬H.X.co a b) :
    H.X.wv a = Tag.state (present H c) := by
  by_cases hi : H.X.IsInit a
  · have no : present H c .take ≠ true := by
      intro h
      obtain ⟨b,hb⟩ := present_iff.mp h
      have ne : a ≠ b := by rintro rfl; exact hb.info.2.2.1 hi
      exact last b hb.info.2.1 hb.hit
        (H.ok.wf.co_init _ _ hi hb.info.2.1 ⟨_,hl,hb.hit⟩ ne)
    have one : 1 < S.launches.length := by simp [D.ls]
    obtain ⟨l,v,he⟩ := hi
    simp only [In,fp,he,List.mem_singleton] at hl
    subst l
    simp only [Tag.state,no,wv,he,H.graph.initial_value he]
    exact Launches.init_word (S:=S) ⟨1,one⟩ (l:=.alloc (c-c%2) 2) nofun
  obtain ⟨x,hx⟩ := ev.writer hi hw hl
  rw [(ev.values D hx).2]
  apply congrArg Tag.state
  funext y
  apply Bool.eq_iff_iff.mpr
  rw [Tag.mark,present_iff]
  split
  · next eq => exact iff_of_true rfl ⟨a,eq.symm ▸ hx⟩
  next ne =>
    rw [seen_iff]
    constructor
    · rintro ⟨b,hb,_⟩
      exact ⟨b,hb⟩
    rintro ⟨b,hb⟩
    have diff : a ≠ b := by rintro rfl; exact ne (hb.tag hx)
    exact ⟨b,hb,(H.ok.wf.co_total _ _ hw hb.info.2.1 ⟨_,hl,hb.hit⟩ diff).resolve_left
      (last b hb.info.2.1 hb.hit)⟩

def Ready (H : History S) (c : Nat) (op : Op Empty .thread) :=
      (∃ b v, op = .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v ∧
        ¬∃ a, Changed H c a .take) ∨
      (∃ q : Fin 2, ∃ v a, op = .read .weak (.wait (.relinquished q.val)) v ∧
        Changed H c a (.stop q)) ∨
      (∃ q : Fin 2, ∃ v a, op = .read .weak (.wait (.freed q.val 0 16)) v ∧
        Changed H c a (.give q))

private theorem enough (ev : Updates H c) (op : Op Empty .thread) (witness : Ready H c op) :
    (op.withVal (Tag.state (present H c))).answers := by
  rcases witness with ⟨b,v,rfl,no⟩ | ⟨q,v,a,rfl,ha⟩ | ⟨q,v,a,rfl,ha⟩
  · rw [Tag.state,ite_eq_right (fun h => no (present_iff.mp h))]
    rfl
  · obtain ⟨w,hw,_⟩ := ev.leads ha nofun
    have ready := present_iff.mpr ⟨a,ha⟩
    rw [Tag.state,ite_eq_left (present_iff.mpr ⟨w,hw⟩)]
    rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
    · change (((some (((if present H c (.stop 0) then 0 else 16 : Nat) == 0))) == some true) = true)
      rw [ready]; rfl
    change (((some (((if present H c (.stop 1) then 0 else 16 : Nat) == 0))) == some true) = true)
    rw [ready]; rfl
  obtain ⟨w,hw,_⟩ := ev.leads ha nofun
  have ready := present_iff.mpr ⟨a,ha⟩
  rw [Tag.state,ite_eq_left (present_iff.mpr ⟨w,hw⟩)]
  let released (d : Bool) : Bool := !(TmemState.holds
    ⟨if d then TmemState.init.sizes else TmemState.init.sizes.set 0 16,0⟩ 0 16)
  rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
  · change (some (released (present H c (.give 0))) == some true) = true
    rw [ready]; rfl
  change (some (released (present H c (.give 1))) == some true) = true
  rw [ready]; rfl

/-- The test belongs to the original graph. Its answer is calculated
in the restriction to the events done, with their own coherence. -/
theorem answer (D : Setup S) {E : Type}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host) E}
    {done : E → Prop} {R : Nat × Nat → Prop}
    {Y : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host) {e // done e}}
    {runs : S.Thread → List Record} {b : E} {op : Op Empty .thread} {t r k}
    (runsOk : S.prog.Runs runs) (graph : S.prog.Executes runs G)
    (hang : G.HangAt done R) (res : G.RestrictsTo done Y) (adm : Y.Admitted)
    (ev : Updates (History.done runsOk graph hang res adm) c)
    (wait : G.ev b = .own t r k (.acc ⟨[word c],op⟩))
    (ready : Ready (History.done runsOk graph hang res adm) c op) : G.AnswersLast Y b := by
  classical
  have origin : ∃ w, G.ev w = .init (word c) (S.prog.init (word c)) := by
    obtain ⟨name,_,all,valid,_⟩ := graph
    obtain ⟨w,hw⟩ := all (.init (word c)) (by simp [Prog.evAt])
    have atw := valid w
    rw [hw] at atw
    refine ⟨w,?_⟩
    cases hg : G.ev w <;> simp [Prog.evAt,hg,Event.mapE] at atw ⊢
    exact ⟨atw.1.symm,atw.2.symm⟩
  obtain ⟨w,hw⟩ := origin
  have iw : G.IsInit w := ⟨_,_,hw⟩
  let z : {e // done e} := ⟨w,hang.1 _ iw⟩
  have init : Y.IsInit z := (res.IsInit z).mpr iw
  have hit : Y.In z (word c) := (res.In z _).mpr (by
    change G.In w (word c)
    simp [In,fp,hw])
  let hist := History.done runsOk graph hang res adm
  let first : hist.E := z
  have finite : {w | ¬hist.X.IsInit w ∧ hist.X.Writes w ∧ hist.X.In w (word c)}.Finite :=
    hist.graph.finite_noninitial.subset (fun _ h => h.1)
  have topWrite : ∃ w, hist.X.Writes w ∧ hist.X.In w (word c) ∧
      ∀ w', hist.X.Writes w' → hist.X.In w' (word c) → ¬hist.X.co w w' := by
    refine last_write (A:=finite.toFinset) (w0:=first) hist.ok ?_ ?_ init hit
    · intro w hw inside
      by_cases hi : hist.X.IsInit w
      · exact .inl hi
      exact .inr (finite.mem_toFinset.mpr ⟨hi,hw,inside⟩)
    intro w hw
    exact (finite.mem_toFinset.mp hw).2
  obtain ⟨a,wa,la,top⟩ := topWrite
  have bytes : G.fp b = [word c] := by rw [fp_own wait]; rfl
  refine ⟨Tag.state (present hist c),Tag.object _,⟨a,word c,by simp [In,bytes],wa,la,top⟩,?_,?_⟩
  · intro a l hl wr loc last
    obtain rfl : l = word c := by simpa [In,bytes] using hl
    exact ev.latest D wr loc last
  have ans := ev.enough op ready
  rcases ready with ⟨b,v,rfl,_⟩ | ⟨q,v,a,rfl,_⟩ | ⟨q,v,a,rfl,_⟩ <;>
    simp only [acc?,wait,Op.mapR,Option.map_some,Option.some.injEq] <;> exact ans

end Lachesis.Backward.Main.Alloc.Updates

#print axioms Lachesis.Backward.Main.Alloc.Updates.answer
