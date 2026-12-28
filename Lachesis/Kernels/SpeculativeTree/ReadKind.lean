import Kernels.SpeculativeTree.ChunkClassify

/-! # Every read-only instruction on a heap byte is a weak load -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch} (H : History S programs n calls)
  {t : S.Thread} {i k : Nat} {e : H.E} {a : Access Location Empty .thread}
  {s z : TState Reg} {r : Record}

def HeapByte (a : Access Location Empty .thread) :=
  ∃ κ m b, (κ,Loc.heap m b) ∈ a.fp

theorem global_access {l : Location} (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e)
    (hit : H.X.In e l) (hg : H.X.space l = .global) :
    ∃ t : S.Thread, ∃ i k a, H.X.ev e = .own t (t,i) k (.acc a) ∧ HeapByte a := by
  obtain ⟨m,b,rfl⟩ := H.global_byte ni mem hit hg
  obtain ⟨t,i,k,a,he,_⟩ := H.shape ni mem
  refine ⟨_,_,_,_,he,?_⟩
  rw [In,fp_own he,Ev.fp] at hit
  obtain ⟨⟨tag,v⟩,hv,eq⟩ := List.mem_map.mp hit
  by_cases h : ∀ m b, v ≠ .heap m b
  · rw [Launches.byte_own h] at eq
    exact (h m b (Prod.mk.inj eq).2).elim
  push Not at h
  obtain ⟨p,q,rfl⟩ := h
  exact ⟨_,_,_,hv⟩

private def simple : Instr Reg → Bool
  | .alu .. | .bra .. | .exit | .st .. | .atom .. | .ld .weak .. |
    .asyncWait .. | .launchDependents .. | .shfl .. | .redux .. => true
  | _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem body (d : KDecoded) (hd : d ∈ programs) :
    d.body.all (fun p => simple p.2 || (p == (none,.bar (.imm 0) (.imm 0) .sync))) = true := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl <;> decide +kernel

private theorem counted {p : Nat} {g d} (hc : (S.prog.env t).code[p]? = some (g,d))
    (hd : d ≠ .bar (.imm 0) (.imm 0) .sync) (H : History S programs n calls) :
    simple d := by
  have h := List.mem_of_getElem? hc
  obtain ⟨κ,c,u⟩ := t
  have good := List.all_eq_true.mp (body _ (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1)
  have ok (h : (g,d) ∈ S.launches[κ].d.body) : simple d := by
    have := good (g,d) h
    simpa [hd] using this
  simp only [Launches.prog] at h
  split at h
  · exact ok h
  rcases List.mem_append.mp h with h|h
  · exact ok h
  simp at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

private theorem warp_miss {u : Told} {c : Pick} {v : Nat} {ok : Bool} {d}
    {post : Option (TState Reg)}
    (h : meetStep (S.prog.env t) s d v false u c [] post ok = some (r,z))
    (ha : Ev.acc a ∈ r.own.flatten) (locality : HeapByte a) : False := by
  obtain ⟨_,eq,_⟩ := meetStep_read h
  subst r
  split at ha
  · cases post <;> simp [StepOut.fail,syncEvs,meetEv] at ha <;>
      rcases ha with rfl|rfl <;> simp [HeapByte,meet] at locality
  · simp [StepOut.fail,meetEv] at ha

include H in
private theorem valid_weak
    (val : Valid (S.prog.env t) s r z)
    (ha : Ev.acc a ∈ r.own.flatten) (loc : HeapByte a)
    (hr : a.op.reads) (hw : ¬a.op.writes) :
    ∃ v, a.op = .read .weak .ret v := by
  unfold Valid at val
  split at val
  next g d hc =>
    rcases post_of_step val with ⟨_,_,_,h⟩|⟨_,rfl,_⟩
    · by_cases sync : d = .bar (.imm 0) (.imm 0) .sync
      · subst d
        rw [Dispatch.Bar.step (S.prog.env t)] at h
        split at h <;> cases h <;> simp [Dispatch.Bar.failed,Dispatch.Bar.arrival,
          syncEvs,barEvs,meetEv] at ha
        rcases ha with rfl|rfl|rfl|rfl <;> simp [HeapByte,bar,meet] at loc
      have hd := counted hc sync H
      cases d <;> simp only [simple,Bool.false_eq_true] at hd
      case ld sem sp k ds addr =>
        have eq : sem = .weak := by cases sem <;> first | rfl | contradiction
        subst sem
        rw [Instr.step] at h
        obtain ⟨_,_,_,_,_,rfl,_⟩ := loadStep_cases h
        simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
        obtain ⟨⟨_,_,_⟩,_,h⟩ := ha
        cases h; exact ⟨_,rfl⟩
      case shfl =>
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨_,_,_,_,_,_,h⟩ := h
        exact (warp_miss h ha loc).elim
      case redux =>
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨_,_,h⟩ := h
        exact (warp_miss h ha loc).elim
      case st =>
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
        obtain ⟨_,_,_,_,_,_,he⟩ := h
        obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj he)
        simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
        obtain ⟨⟨_,_⟩,_,h⟩ := ha
        cases h; exact (hw rfl).elim
      case atom =>
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
        obtain ⟨_,_,_,_,_,_,_,_,he⟩ := h
        obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj he)
        simp at ha; subst a; exact (hw rfl).elim
      case alu =>
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
        obtain ⟨_,_,_,_,he⟩ := h
        obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj he)
        simp at ha
      all_goals cases h; simp at ha
    · simp at ha
  next => contradiction

theorem weak_heap (he : H.X.ev e = .own t (t,i) k (.acc a)) (loc : HeapByte a)
    (hr : H.X.Reads e) (hw : ¬H.X.Writes e) :
    ∃ v, a.op = .read .weak .ret v := by
  have read : a.op.reads := by
    obtain ⟨fp,op⟩ := a
    cases op <;> simpa [Reads,acc?,he,Op.mapR,Op.reads] using hr
  have no : ¬a.op.writes := by simpa [Exec.Writes,acc?,he,Warp.writes_mapR] using hw
  obtain ⟨_,j,tag,hx⟩ := H.own he
  cases tag
  obtain ⟨r,rec,idx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp idx
  have ha := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? ha⟩
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,next,_⟩ := issues_at hz rec
  rcases next with h|h
  · exact H.valid_weak h ha loc read no
  cases h with
  | error => simp [StepOut.fail] at ha
  | unset _ _ _ v _ => exact H.valid_weak v (by simpa [StepOut.fail] using ha) loc read no

end Lachesis.SpeculativeTree.History
