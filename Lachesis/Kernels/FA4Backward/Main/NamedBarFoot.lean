import Kernels.FA4Backward.Main.NamedCTA

/-! # Every noninitial access to a named CTA word has a warp offer

Adapt NamedFoot to hide Env.bar. This isolates all possible accesses
even in partial records with a failing or unanswered rendezvous. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Script Warp Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
    {c : Nat} {bid : BarId} {r : Record} {e : H.E}

private def isBar : Instr Reg → Bool
  | .bar .. => true
  | _ => false

private theorem outside (h : Active D t) (c : Nat) (bid : BarId) :
    MegaMoeEightGpus.Within { S.prog.env t with bar := fun _ => (none,.wg 0 0) } (· ≠ loc c bid) := by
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
    obtain rfl : x = .bar c bid := (Prod.mk.inj hit).2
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
  · intro b eq; cases (Prod.mk.inj eq).2
  · intro m eq
    change (S.prog.env t).round m = _ at eq
    rw [Cluster.round_word h] at eq
    cases (Prod.mk.inj eq).2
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
    {a : Env Reg Place} (other : isBar i = false) :
    Instr.step { a with bar := fun _ => (none,.wg 0 0) } s u v i = Instr.step a s u v i := by
  have val : TState.val { a with bar := fun _ => (none,.wg 0 0) } = TState.val a := by
    funext s x; cases x <;> rfl
  cases i
  case bar => cases other
  case waitLoop | spin | casSpin => simp only [Instr.step,iter,Cond.loop_congr val,val]; rfl
  all_goals rfl


private def Offered (r : Record) : Prop := r.unit = [] ∧
    ∃ l o ins, MeetR r l o ins

private theorem offered {s z : TState Reg} {i : Instr Reg} {a : Told} {p : Pick}
    {tail : List (List (Ev Place))} {nxt} {ok} {x : Nat}
    (hr : meetStep (S.prog.env t) s i x false a p tail nxt ok = some (r,z)) :
    Offered r := by
  obtain ⟨_,eq,_⟩ := meetStep_read hr
  refine ⟨meetStep_unit hr,(S.prog.env t).meet (i.maskAt (S.prog.env t) s) s.meets,
    ⟨s.pc,x⟩,a.ins,0,0,?_⟩
  rw [← eq]
  dsimp only
  split_ifs <;> rfl

private theorem valid (h : Active D t) {s z : TState Reg}
    (hv : Valid (S.prog.env t) s r z) :
    MegaMoeEightGpus.AllIn (· ≠ loc c bid) r ∨ Offered r := by
  unfold Valid at hv
  split at hv
  case h_2 => cases hv
  rename_i guard i line
  obtain ⟨a,v,hv⟩ := hv
  cases hi : isBar i with
  | false =>
    apply Or.inl
    apply MegaMoeEightGpus.foot (s:=s) (z:=z) (outside h c bid)
    unfold Valid
    rw [show ({ S.prog.env t with bar := fun _ => (none,.wg 0 0) } : Env Reg Place).code[s.pc]? = _ from line]
    refine ⟨a,v,?_⟩
    unfold step
    have same : guard.eval { S.prog.env t with bar := fun _ => (none,.wg 0 0) } s =
        guard.eval (S.prog.env t) s := by cases guard <;> rfl
    rw [same,hidden hi]
    exact hv
  | true =>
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
        obtain ⟨_,_,_,_,_,_,last⟩ := hb
        split at last <;> simp only [Option.bind_eq_some_iff] at last
        · obtain ⟨_,_,_,_,hstep⟩ := last
          exact .inr (offered hstep)
        obtain ⟨_,_,hstep⟩ := last
        exact .inr (offered hstep)

private theorem classified (h : Active D t) (hr : r ∈ H.runs t) :
    MegaMoeEightGpus.AllIn (· ≠ loc c bid) r ∨ Offered r := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨s,z,hn⟩ := Prog.all_records run (fun s r z hn => show
    ∃ s z, Next (S.prog.env t) s r z from ⟨s,z,hn⟩) r hr
  rcases hn with hn | hn
  · exact valid h hn
  cases hn with
  | error => exact .inl (by simp [MegaMoeEightGpus.AllIn,StepOut.fail])
  | unset _ _ _ good =>
    rcases valid (c:=c) (bid:=bid) h good with q | ⟨hu,l,o,ins,met⟩
    · refine .inl ⟨q.1,?_⟩
      intro st hs b hb
      rcases List.mem_append.mp hs with hs|hs
      · exact q.2 st hs b hb
      obtain rfl := List.mem_singleton.mp hs
      simp at hb
    obtain ⟨st,hs,hm⟩ := met.mem
    exact .inr ⟨hu,l,o,ins,Slots.offer_iff.mpr ⟨_,List.mem_append_left _ hs,hm⟩⟩

private theorem meeting {o : Offer} {ins : Offers}
    (hr : r ∈ H.runs t) (met : MeetR r (loc c bid) o ins) : False := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨s,z,hn⟩ := Prog.all_records run (fun s r z hn => show
    ∃ s z, Next (S.prog.env t) s r z from ⟨s,z,hn⟩) r hr
  obtain ⟨_,_,eq⟩ := (next_meets hn).2 _ _ _ met
  rw [Slots.slot_eq] at eq
  cases (Prod.mk.inj eq).2


theorem access (D : Setup S) (hl : H.X.In e (loc c bid)) (hi : ¬ H.X.IsInit e) :
    ∃ t : S.Thread, Active D t ∧ ∃ i k j : Nat, ∃ a : Lachesis.Access Place Empty .thread, ∃ r : Record,
      H.X.ev e = .own t (t,i) k (.acc a) ∧ (H.runs t)[i]? = some r ∧
      (r.own[k]?).bind (·[j]?) = some (Ev.acc a) ∧ loc c bid ∈ a.fp ∧
      ∃ l o ins, MeetR r l o ins := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (loc c bid) := by
    unfold loc; infer_instance
  have noUnit {u : S.Thread} (hu : u.1.val = 1)
      {r : Record} (hr : r ∈ H.runs u) : ∀ us ∈ r.unit, ∀ b ∈ us, loc c bid ∉ b.fp := by
    rcases classified (H:=H) (c:=c) (bid:=bid) (D:=D) ⟨hu⟩ hr with off|⟨hu,_⟩
    · exact fun us hs b hb mem => off.1 us hs b hb _ mem rfl
    simp [hu]
  obtain ⟨t,ht,i,k,j,y,he,hj,hit⟩ := H.local_event
    (fun _ hu _ _ hr _ => noUnit hu (List.mem_of_getElem? hr)) hl hi
  obtain ⟨r,hr,atJ⟩ := Option.bind_eq_some_iff.mp hj
  have act : Active D t := ⟨ht⟩
  cases y <;> try contradiction
  case meet l o ins =>
    obtain rfl : loc c bid = l := List.mem_singleton.mp hit
    exact (meeting (c:=c) (bid:=bid) (H:=H) (o:=o) (ins:=ins)
      (List.mem_of_getElem? hr) ⟨k,j,atJ⟩).elim
  case acc a =>
    obtain ⟨st,hst,ha⟩ := Option.bind_eq_some_iff.mp atJ
    rcases classified (c:=c) (bid:=bid) (H:=H) act (List.mem_of_getElem? hr) with off|⟨_,met⟩
    · exact (off.2 st (List.mem_of_getElem? hst) a (List.mem_of_getElem? ha) _ hit rfl).elim
    exact ⟨t,act,i,k,j,a,r,he,hr,atJ,hit,met⟩

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.access
