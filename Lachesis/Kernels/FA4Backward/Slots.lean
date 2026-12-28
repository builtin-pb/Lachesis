import Kernels.FA4Backward.Places
import Proofs.Kit.Warp.Later
import Proofs.Kit.Warp.Valid

/-! # Which record can access a warp rendezvous?

This part does not require trusted control flow. Even after a failed line
uses a made-up register, an access to a meeting counter is accompanied by
the corresponding offer. Use Warp.instr_fp except for lines with special
paired semantics, treated in Places. -/

namespace Lachesis.Backward
open Front Exec Setup Warp Exist.PlacedMaps
variable {S : Launches} {t : S.Thread} {r : Record} {s z : TState Reg}
  {κ c w μ m : Nat}

namespace Slots

theorem offer_iff {L : Type} [DecidableEq L] {q : StepOut L} {l o ins} :
    MeetR q l o ins ↔ ∃ st ∈ q.own, Ev.meet l o ins ∈ st := by
  refine ⟨MeetR.mem,?_⟩
  rintro ⟨st,hs,he⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp he
  exact ⟨i,j,by rw [hi,Option.bind_some,hj]⟩

theorem Named.failed {l : Place} (h : Named l r) : Named l r.fail := by
  refine ⟨?_,h.2⟩
  intro st hs b hb hl
  rcases List.mem_append.mp hs with h' | h'
  · obtain ⟨o,ins,ho⟩ := h.1 st h' b hb hl
    obtain ⟨st',hs',hm⟩ := ho.mem
    exact ⟨o,ins,offer_iff.mpr ⟨_,List.mem_append_left _ hs',hm⟩⟩
  obtain rfl := List.mem_singleton.mp h'
  simp at hb

private theorem rename {q : StepOut Loc}
    (h : t.1.val = κ → Named (.meet c w μ m) q) :
    Named (some κ,.meet c w μ m) (q.map (fun l => (some t.1.val,l))) := by
  constructor
  · intro st hs b hb
    obtain ⟨st₀,hs₀,rfl⟩ := List.mem_map.mp hs
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hb
    cases e <;> cases eq
    case acc.refl a =>
      intro hl
      obtain ⟨l,hl,eq⟩ := List.mem_map.mp hl
      obtain ⟨same,rfl⟩ := Prod.mk.inj eq
      obtain ⟨o,ins,off⟩ := (h (Option.some.inj same)).1 _ hs₀ a he hl
      obtain ⟨ys,hy,ho⟩ := off.mem
      refine ⟨o,ins,offer_iff.mpr ⟨_,List.mem_map_of_mem hy,?_⟩⟩
      rw [← same]
      exact List.mem_map_of_mem ho
  intro us hu b hb hl
  obtain ⟨us₀,hu₀,rfl⟩ := List.mem_map.mp hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp hl
  obtain ⟨same,rfl⟩ := Prod.mk.inj eq
  exact (h (Option.some.inj same)).2 _ hu₀ a ha hl

section
open MegaMoeEightGpus
variable {a : KLaunch} {d : KDecoded} {u : Fin a.nctas × Fin a.nthreads}
  {q : StepOut Loc} {i : Instr Reg} {told : Told} {pick : Pick}

private theorem ordinary (hp : pairLine i = false)
    (hs : Instr.step ((a.prog d).env u) s told pick i = some (q,z)) :
    Named (.meet c w μ m) q := by
  rw [← step_unpaired hp] at hs
  have fp := instr_fp rfl hs
  refine ⟨?_,fun us hu b hb hl => placed_nm (t:=u) (d:=d) (i:=i) (fp.1 us hu b hb _ hl) _ _ _ _ rfl⟩
  intro st hs b hb hl
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨pre,y,ord,told,post,eq,slot,_⟩ := fp.meetAt
    (fun _ h => placed_nm (t:=u) (d:=d) (i:=i) h c w μ m rfl) (k:=k) (j:=j) (b:=b)
    (by rw [hk,Option.bind_some,hj]) hl
  rw [← slot]
  refine ⟨⟨s.pc,y⟩,told.ins,offer_iff.mpr ?_⟩
  rw [eq]
  exact ⟨_,List.mem_append_left _ (List.mem_append_right _ (.head _)),.head _⟩


private theorem paired_text (st : ReadOnly.Static d) (hv : Valid ((a.prog d).env u) s q z) :
    Named (.meet c w μ m) q := by
  simp only [ReadOnly.Static,Bool.and_eq_true,decide_eq_true_eq] at st
  unfold Valid at hv
  split at hv
  · rename_i g i hc
    obtain ⟨told,pick,h⟩ := hv
    have hi : ReadOnly.Kind i := List.all_eq_true.mp st.2 (g,i) (List.mem_of_getElem? hc)
    simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨b,hg,h⟩ := h
    cases b with
    | true =>
      by_cases hp : pairLine i = false
      · exact ordinary (i:=i) hp h
      exact outside hc hg h hp hi
    | false =>
      change some (⟨[],[]⟩,s.adv) = some (q,z) at h
      cases h
      simp [Named]
  cases hv

end

private theorem valid (D : Setup S)
    (hv : Valid (S.prog.env t) s r z) : Named (some κ,.meet c w μ m) r := by
  let e := (Launches.own (job t)).env t.2
  have ren : Pair.Renames (fun l => (some t.1.val,l))
      (Launches.late (job t) e).pair (S.prog.env t).pair := by
    unfold Launches.late
    split <;> exact Launches.pair_own t
  rw [Launches.env_own t] at hv
  obtain ⟨q,hq,rfl⟩ := (Rename.valid ren).mp hv
  apply rename (t:=t)
  intro _
  have mem : (job t).d ∈ programs := (D.adm.2.1 _ (List.getElem_mem t.1.isLt)).1
  have chk := checked _ mem
  simp only [checks,Bool.and_eq_true] at chk
  have nz : (job t).d.body ≠ [] := by simpa using chk.1.1.2
  have ends : e.Ends := Env.ends (e := e) chk.1.1.1 (List.length_pos_iff.mpr nz)
  rcases Launches.late_step ends hq with ⟨z',hz⟩ | ⟨unit,none⟩
  · unfold e at hz
    rw [Launches.own_plain (D.common t).2.2.2.2.1] at hz
    exact paired_text (ReadOnly.verified _ mem) hz
  exact ⟨fun st hs b hb => (none b (List.mem_flatten.mpr ⟨_,hs,hb⟩)).elim,
    by rw [unit]; simp⟩

theorem next (D : Setup S)
    (hn : Next (S.prog.env t) s r z) : Named (some κ,.meet c w μ m) r := by
  rcases hn with h | h
  · exact valid D h
  cases h with
  | error => exact Named.failed (by simp [Named])
  | unset _ _ _ yes => exact (valid D yes).failed

theorem named (D : Setup S) (H : History S) (t : S.Thread) :
    ∀ q ∈ H.runs t, Named (some κ,.meet c w μ m) q := by
  obtain ⟨_,run⟩ := H.issued.1 t
  exact Prog.all_records run (fun _ _ _ h => next D h)

variable {H : History S} {i j k : Nat} {o : Offer} {ins : Offers}

theorem slot_eq (t : S.Thread) (v n : Nat) : (S.prog.env t).meet v n =
    (some t.1.val,.meet (block t) (warp t) v n) := by
  obtain ⟨κ,c,i⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem loc (he : (H.runs t)[i]? = some r) (meet : MeetR r (some κ,.meet c w μ m) o ins) :
    t.1.val = κ ∧ block t = c ∧ warp t = w := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨s,z,step⟩ := Prog.all_records run (fun s r z h => show
    ∃ a b, Next (S.prog.env t) a r b from ⟨s,z,h⟩) _ (List.mem_of_getElem? he)
  obtain ⟨v,_,eq⟩ := (next_meets step).2 _ _ _ meet
  rw [slot_eq] at eq
  simp only [Prod.mk.injEq,Option.some.injEq,Loc.meet.injEq] at eq
  exact ⟨eq.1.symm,eq.2.1.symm,eq.2.2.1.symm⟩

/-- The count strictly separates two records of the same thread, even
on an otherwise unconstrained suffix of a run. -/
theorem order {κ' c' w' μ' m' : Nat} {q : Record} {o' : Offer} {ins' : Offers}
    (hi : (H.runs t)[i]? = some r) (hm : MeetR r (some κ,.meet c w μ m) o ins)
    (hj : (H.runs t)[j]? = some q) (hn : MeetR q (some κ',.meet c' w' μ' m') o' ins')
    (lt : i < j) : m < m' := by
  have num {a b : TState Reg} {r : Record} {κ c w μ m : Nat} {o ins}
      (step : Next (S.prog.env t) a r b) (meet : MeetR r (some κ,.meet c w μ m) o ins) :
      a.meets = m ∧ b.meets = m+1 := by
    obtain ⟨hn,hx⟩ := next_meets step
    obtain ⟨v,_,eq⟩ := hx _ _ _ meet
    rw [slot_eq] at eq
    rw [ite_eq_left ⟨_,_,_,meet⟩] at hn
    simp only [Prod.mk.injEq,Option.some.injEq,Loc.meet.injEq] at eq
    exact ⟨eq.2.2.2.2.symm,by rw [hn,eq.2.2.2.2]⟩
  obtain ⟨z,run⟩ := H.issued.1 t
  generalize hs : (S.prog.env t).start = s at run
  generalize h : H.runs t = rs at run hi hj
  clear hs h
  induction rs generalizing s i j with
  | nil => simp at hi
  | cons r₀ rs ih =>
    obtain ⟨s',step,tail⟩ := run
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | succ i => apply ih (s:=s') (i:=i) (j:=j) <;> first | exact tail | exact hi | exact hj | omega
      | zero =>
        obtain rfl := Option.some.inj hi
        change rs[j]? = some q at hj
        obtain ⟨v,n,le,_,he⟩ := (later_meets tail).2 _ _ _
          (meetIn_of_mem (List.mem_of_getElem? hj) hn)
        rw [slot_eq] at he
        simp only [Prod.mk.injEq,Option.some.injEq,Loc.meet.injEq] at he
        rw [(num step hm).2,← he.2.2.2.2] at le
        exact le

end Slots
end Lachesis.Backward
#print axioms Lachesis.Backward.Slots.order
#print axioms Lachesis.Backward.Slots.named
