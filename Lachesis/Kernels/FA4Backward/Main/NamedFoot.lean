import Kernels.FA4Backward.Main.WgRounds
import Kernels.FA4Backward.Main.Cluster

/-! # Every access to a cluster rendezvous belongs to an early collective

Hide Env.round in all other instructions, following WgRounds and
MegaMoeEightGpus.BarFoot. This argument needs no assumptions about the script or
the peer's progress. A failed record may retain its meeting offer. -/

namespace Lachesis.Backward.Main.Cluster
open Front Setup Script Warp Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
    {i j k m n pc : Nat} {r : Record} {e : H.E}

private def isRound : Instr Reg → Bool
  | .cluArrive _ | .cluWait => true
  | _ => false

def codes := [129,130]

private theorem lines :
    ((List.range 3164).filter fun p => isRound (backward.line p).2) = codes := by
  decide +kernel

private theorem outside (h : Active D t) (u : S.Thread) (n : Nat) :
    MegaMoeEightGpus.Within { S.prog.env t with round := fun _ => (none,.wg 0 0) } (· ≠ word u n) := by
  have pair : (S.prog.env t).pair =
      ((job t).ℓ.env (job t).d (block t) (tid t)).pair.map fun p =>
        ⟨fun (o,l) => if o = some t.1.val then (p.peer l).map fun x => (some t.1.val,x)
          else none, (some t.1.val,p.hand)⟩ := by
    obtain ⟨κ,b,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  constructor
  · intro w al width l hl
    have eq : (S.prog.env t).locate w al width =
        (((job t).ℓ.env (job t).d (block t) (tid t)).locate w al width).map
          (fun x => (some t.1.val,x)) := by
      obtain ⟨κ,b,i⟩ := t
      simp only [Launches.prog]
      split <;> rfl
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp (eq.symm.trans hl)
    intro hit
    obtain rfl : x = .cround (block u - block u%2) n := (Prod.mk.inj hit).2
    have data := Realizable.Layout.locate hx
    simp [Realizable.Layout.Data,Realizable.Cell,Realizable.Byte,Loc.ByteAt] at data
  · intro f hf
    have plain : (S.prog.env t).multi = [] := by
      rw [Launches.env_own t,Launches.own_plain (D.common t).2.2.2.2.1]
      unfold Launches.late
      split <;> rfl
    change f ∈ (S.prog.env t).multi at hf
    rw [plain] at hf
    cases hf
  · intro b
    obtain ⟨κ,x,i⟩ := t
    simp only [Launches.prog]
    split <;> intro h <;> cases (Prod.mk.inj h).2
  · intro m eq; cases (Prod.mk.inj eq).2
  · intro m n
    change (S.prog.env t).meet m n ≠ _
    rw [Slots.slot_eq]
    intro h; cases (Prod.mk.inj h).2
  · intro l hl
    have eq : (S.prog.env t).alloc =
        ((job t).ℓ.env (job t).d (block t) (tid t)).alloc.map
          (fun x => (some t.1.val,x)) := by
      obtain ⟨κ,b,i⟩ := t
      simp only [Launches.prog]
      split <;> rfl
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp (eq.symm.trans hl)
    obtain ⟨_,_,rfl⟩ := KLaunch.env_alloc hx
    intro h; cases (Prod.mk.inj h).2
  · intro l hl
    change (S.prog.env t).wg = some l at hl
    rw [h.wg.1] at hl
    cases hl
    intro eq; cases (Prod.mk.inj eq).2
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp (pair.symm.trans hp)
    change (if (job t).d.paired then some (pairOf (job t).ℓ.clusters (block t)) else none) =
      some q at hq
    split at hq <;> cases hq
    intro h; cases (Prod.mk.inj h).2
  · intro p hp l l' h
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp (pair.symm.trans hp)
    change (if (job t).d.paired then some (pairOf (job t).ℓ.clusters (block t)) else none) =
      some q at hq
    split at hq <;> cases hq
    obtain ⟨o,x⟩ := l
    dsimp only at h
    split at h
    · obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
      cases x <;> try cases hl
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hl
      intro eq; cases (Prod.mk.inj eq).2
    cases h

private theorem hidden {i : Instr Reg} {s : TState Reg} {u : Told} {v : Pick}
    {a : Env Reg Place} (other : isRound i = false) :
    Instr.step { a with round := fun _ => (none,.wg 0 0) } s u v i = Instr.step a s u v i := by
  have val : TState.val { a with round := fun _ => (none,.wg 0 0) } = TState.val a := by
    funext s x; cases x <;> rfl
  cases i
  case cluArrive | cluWait => cases other
  case waitLoop | spin | casSpin => simp only [Instr.step,iter,Cond.loop_congr val,val]; rfl
  all_goals rfl

private theorem located (h : Active D t) {p : Guard Reg} {i : Instr Reg} (hi : isRound i = true)
    (line : (S.prog.env t).code[pc]? = some (p,i)) :
    pc ∈ codes := by
  rw [(D.dispatch t).1,D.main t h.launch,D.entries.2.1,backward.body,
    ite_eq_right (by rw [h.launch]; decide)] at line
  by_cases hs : pc < 3164
  · rw [List.getElem?_append_left (by simpa using hs),List.getElem?_map,
      List.getElem?_range hs,Option.map_some,Option.some.injEq] at line
    rw [← lines]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hs,by rw [line]; exact hi⟩
  rw [List.getElem?_append_right (by simp only [List.length_map,List.length_range]; omega),
    List.length_map,List.length_range] at line
  rcases hpc : pc-3164 with _|_|x <;> rw [hpc] at line <;> cases line <;> cases hi

private def Early (t : S.Thread) (r : Record) : Prop := r.unit = [] ∧
    ∃ pc ∈ codes, ∃ m ins, MeetR r ((S.prog.env t).meet full m) ⟨pc,0⟩ ins

private theorem offered {s z : TState Reg} {i : Instr Reg} {a : Told} {p : Pick}
    {tail : List (List (Ev Place))} {nxt} {ok}
    (hp : s.pc ∈ codes) (mask : i.mask = some (.imm full))
    (hr : meetStep (S.prog.env t) s i 0 false a p tail nxt ok = some (r,z)) :
    Early t r := by
  obtain ⟨_,eq,_⟩ := meetStep_read hr
  rw [maskAt_full mask] at eq
  refine ⟨meetStep_unit hr, s.pc,hp,s.meets,a.ins,0,0,?_⟩
  rw [← eq]
  dsimp only
  split_ifs <;> rfl

private theorem valid (h : Active D t) {s z : TState Reg}
    (hv : Valid (S.prog.env t) s r z) :
    MegaMoeEightGpus.AllIn (· ≠ word u n) r ∨ Early t r := by
  unfold Valid at hv
  split at hv
  case h_2 => cases hv
  rename_i guard i line
  obtain ⟨a,v,hv⟩ := hv
  cases hi : isRound i with
  | false =>
    apply Or.inl
    apply MegaMoeEightGpus.foot (s:=s) (z:=z) (outside h u n)
    unfold Valid
    rw [show ({ S.prog.env t with round := fun _ => (none,.wg 0 0) } : Env Reg Place).code[s.pc]? = _ from line]
    refine ⟨a,v,?_⟩
    unfold step
    have same : guard.eval { S.prog.env t with round := fun _ => (none,.wg 0 0) } s =
        guard.eval (S.prog.env t) s := by cases guard <;> rfl
    rw [same,hidden hi]
    exact hv
  | true =>
    have hp := located h hi line
    simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
    obtain ⟨b,_,hb⟩ := hv
    cases b with
    | false =>
      change some (⟨[],[]⟩,s.adv) = some (r,z) at hb
      cases hb
      exact .inl (by simp [MegaMoeEightGpus.AllIn])
    | true =>
      change Instr.step (S.prog.env t) s a v i = _ at hb
      cases i <;> cases hi
      all_goals
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hb
        obtain ⟨_,_,hstep⟩ := hb
        exact .inr (offered hp (by rfl) hstep)

private theorem classified (h : Active D t) (hr : r ∈ H.runs t) :
    MegaMoeEightGpus.AllIn (· ≠ word u n) r ∨ Early t r := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨s,z,hn⟩ := Prog.all_records run (fun s r z hn => show
    ∃ s z, Next (S.prog.env t) s r z from ⟨s,z,hn⟩) r hr
  rcases hn with hn | hn
  · exact valid h hn
  cases hn with
  | error => exact .inl (by simp [MegaMoeEightGpus.AllIn,StepOut.fail])
  | unset _ _ _ good =>
    rcases valid (u:=u) (n:=n) h good with q | ⟨hu,pc,hp,m,ins,met⟩
    · refine .inl ⟨q.1,?_⟩
      intro st hs b hb
      rcases List.mem_append.mp hs with hs|hs
      · exact q.2 st hs b hb
      obtain rfl := List.mem_singleton.mp hs
      simp at hb
    obtain ⟨st,hs,hm⟩ := met.mem
    exact .inr ⟨hu,pc,hp,m,ins,Slots.offer_iff.mpr ⟨_,List.mem_append_left _ hs,hm⟩⟩

private theorem meeting {o : Offer} {ins : Offers}
    (hr : r ∈ H.runs t) (met : MeetR r (word u n) o ins) : False := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨s,z,hn⟩ := Prog.all_records run (fun s r z hn => show
    ∃ s z, Next (S.prog.env t) s r z from ⟨s,z,hn⟩) r hr
  obtain ⟨_,_,eq⟩ := (next_meets hn).2 _ _ _ met
  rw [Slots.slot_eq] at eq
  cases (Prod.mk.inj eq).2

theorem early (h : Active D u) (hl : H.X.In e (word u n)) (hi : ¬ H.X.IsInit e) :
    ∃ t : S.Thread, Active D t ∧ ∃ i k j : Nat, ∃ a : Lachesis.Access Place Empty .thread, ∃ r : Record,
      H.X.ev e = .own t (t,i) k (.acc a) ∧ (H.runs t)[i]? = some r ∧
      (r.own[k]?).bind (·[j]?) = some (Ev.acc a) ∧ word u n ∈ a.fp ∧
      ∃ pc ∈ codes, ∃ m ins, MeetR r ((S.prog.env t).meet full m) ⟨pc,0⟩ ins := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (word u n) :=
    inferInstance
  cases he : H.X.ev e with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit i b =>
    obtain ⟨_,_,_,good,_⟩ := H.graph
    obtain ⟨t,n',u',j,rec,b0,_,hrec,hb0,_,hb⟩ := Prog.unit_name good he
    simp only [Lachesis.Access.mk.injEq] at hb
    obtain ⟨us,hus,hj⟩ := Option.bind_eq_some_iff.mp hb0
    rw [In,fp_unit he,hb.1] at hl
    have raw := lone.mem.mp hl
    have who := H.unit_launch (List.mem_of_getElem? hrec) (List.mem_of_getElem? hus)
      (List.mem_of_getElem? hj) raw
    have ht : Active D t := ⟨(Option.some.inj who).symm.trans h.launch⟩
    rcases classified (u:=u) (n:=n) (H:=H) ht (List.mem_of_getElem? hrec) with off|⟨hu,_⟩
    · exact (off.1 us (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hj) _ raw rfl).elim
    simp [hu] at hus
  | own t rr k y =>
    rw [In,fp_own he] at hl
    have hit : word u n ∈ y.fp := lone.mem.mp hl
    obtain ⟨i,j,rfl,hj⟩ := H.own he
    obtain ⟨r,hr,atJ⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨st,hst,ha⟩ := Option.bind_eq_some_iff.mp atJ
    have who := H.own_launch (List.mem_of_getElem? hr) (List.mem_of_getElem? hst)
      (List.mem_of_getElem? ha) hit
    have ht : Active D t := ⟨(Option.some.inj who).symm.trans h.launch⟩
    cases y <;> try contradiction
    case meet l o ins =>
      obtain rfl : word u n = l := List.mem_singleton.mp hit
      exact (meeting (u:=u) (n:=n) (H:=H) (o:=o) (ins:=ins)
        (List.mem_of_getElem? hr) ⟨k,j,atJ⟩).elim
    case acc a =>
      rcases classified (u:=u) (n:=n) (H:=H) ht (List.mem_of_getElem? hr) with off|⟨_,met⟩
      · exact (off.2 st (List.mem_of_getElem? hst) a (List.mem_of_getElem? ha) _ hit rfl).elim
      exact ⟨t,ht,i,k,j,a,r,rfl,hr,atJ,hit,met⟩

end Lachesis.Backward.Main.Cluster
#print axioms Lachesis.Backward.Main.Cluster.early
