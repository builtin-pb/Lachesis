import Kernels.TopkMask.RadixEdges
import Kernels.TopkMask.RadixConflict
import Kernels.TopkMask.RadixTransfer
import Kernels.TopkMask.RadixExact
import Kernels.TopkMask.RadixContribution

/-! # Identity of scan and voting stores

The graph can distinguish two events of one instruction even if
their operations happen to coincide. The shared word determines
the component of the pair, which determines the name of the event. -/

namespace Lachesis.TopkMask.Radix.Row
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
  {i d b j pc o : Nat} {r : Row T i} {z : Record} {e f : H.E}
  {a c : Op Empty .thread}

private def Slots (t : S.Thread) (o : Nat) (z : Record) :=
  ∃ j : Nat, ∀ (k l : Nat) (a : Op Empty .thread),
    (z.own[k]?).bind (·[l]?) = some (Ev.acc ⟨Lane.sharedWord t o,a⟩) → k = 0 ∧ l = j

private theorem Slots.one (fp : List (Option Nat × Loc)) (n : Nat) :
    Slots t o (Action.writes .weak [fp] [n]) := by
  refine ⟨0, fun k l a own => ?_⟩
  obtain ⟨rfl, hl⟩ := VectorPass.one_stage own
  have : l < 1 := hl
  exact ⟨rfl,by omega⟩

private theorem Slots.pair (u m n : Nat) :
    Slots t o (Action.writes .weak (Election.pair t u) [m,n]) := by
  refine ⟨if o = u then 0 else 1, fun k l a own => ?_⟩
  obtain ⟨rfl, hl⟩ := VectorPass.one_stage own
  have : l < 2 := hl
  have slot : ((Action.writes .weak (Election.pair t u) [m,n]).own[0]?).bind (·[l]?) =
      some (.acc ⟨Lane.sharedWord t (u+l*4),.write .weak ((if l=0 then m else n)%2^32)⟩) := by
    interval_cases l <;> rfl
  have same := Access.word_inj (Lachesis.Access.mk.inj (Ev.acc.inj
    (Option.some.inj (own.symm.trans slot)))).1
  exact ⟨rfl,by split <;> omega⟩

private theorem Slots.equal {n k l : Nat} (single : Slots t o z)
    (run : (H.runs t)[n]? = some z)
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨Lane.sharedWord t o,a⟩))
    (hf : H.X.ev f = .own t (t,n) l (.acc ⟨Lane.sharedWord t o,c⟩)) : e = f := by
  obtain ⟨j,only⟩ := single
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {p k x} (ev : H.X.ev p = .own t (t,n) k (.acc ⟨Lane.sharedWord t o,x⟩)) :
      name p = .own t n 0 j := by
    obtain ⟨v,u,eq,label,own⟩ := Prog.own_name hn ev
    obtain rfl : v = n := congrArg Prod.snd eq.symm
    rw [ownAt,run,Option.bind_some] at own
    obtain ⟨rfl,rfl⟩ := only k u x own
    exact label
  exact inj ((one he).trans (one hf).symm)

theorem SetupAt.same_write
    (h : r.SetupAt 348 e (.acc ⟨Lane.sharedWord t o,a⟩))
    (g : r.SetupAt 348 f (.acc ⟨Lane.sharedWord t o,c⟩)) : e = f := by
  have first := h.initial
  have seen := h.seen
  have he := h.event
  have hf := g.event
  rw [first.1] at seen he
  rw [g.initial.1] at hf
  exact (Slots.pair ..).equal (T.get seen (r.setup_get (r.initial_get first.2))) he hf

theorem MaskAt.no_write (h : r.MaskAt 585 e (.acc ⟨Lane.sharedWord t o,a⟩)) :
    a.writes = false := by
  obtain ⟨y,_,_,_,get,eq,_⟩ := r.mask.contents
  have hit := h.hit
  rw [h.pivot,eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1,get] at hit
  have own := h.own
  rw [←(Prod.mk.inj (Option.some.inj hit)).2] at own
  have mem := Lane.mem_flat own
  have same : Ev.acc ⟨Lane.sharedWord t o,a⟩ =
      .acc ⟨Lane.sharedWord t 2048,.read .weak .ret (y.own 0)⟩ := List.mem_singleton.mp mem
  rw [(Lachesis.Access.mk.inj (Ev.acc.inj same)).2]
  rfl

namespace At

private theorem matched (h : r.At d b pc e (.acc ⟨Lane.sharedWord t o,a⟩))
    (hi : b ≠ 1) (hit : (r.segment d b)[j]? = some (pc,z)) :
    h.j = j ∧ h.z = z :=
  (r.data d).writer_unique h.hit hit h.hb hi

private theorem slots (h : r.At d b pc e (.acc ⟨Lane.sharedWord t o,a⟩))
    (write : a.writes) (hi : b ≠ 1) : Slots t o h.z := by
  let x := r.data d
  let phase := (T.seq.atRow i).phase
  by_cases lo : 1024 ≤ o
  case neg =>
    rcases h.access.bin_writer write (by omega) with ⟨rfl,rfl,_,hu⟩|bad
    · rw [(h.matched (by decide) (x.zero_get i phase d hu)).2]
      exact Slots.one ..
    · exact (hi bad.1).elim
  by_cases scan : o < 2048
  · obtain ⟨_,hu,site⟩ := h.access.scan_writer write lo scan
    rcases site with ⟨rfl,rfl⟩|⟨u,hu',rfl,rfl⟩
    · rw [(h.matched (by decide) (x.seed_get i phase d hu).2).2]
      exact Slots.one ..
    · have ne : 7+2*u ≠ 1 := by omega
      rw [(h.matched ne (x.save_get i phase d hu' hu)).2]
      exact Slots.one ..
  rcases h.access.pair_writer write (by omega) with
    ⟨rfl,rfl,_,leader⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_,leader⟩
  · have init : (r.segment d 22)[0]? =
        some (559,Action.writes .weak (Election.pair t 2056) [0,x.rank]) := by
      rw [segment,PassData.segment,Election.defaults,ite_eq_left leader]
      rfl
    rw [(h.matched (by decide) init).2]
    exact Slots.pair ..
  · rw [(x.vote_only (List.mem_of_getElem? h.hit)).2.2]
    exact Slots.pair ..
  · rw [(h.matched (by decide) (x.leader_get i phase d leader).2).2]
    exact Slots.pair ..

theorem same_write (h : r.At d b pc e (.acc ⟨Lane.sharedWord t o,a⟩))
    (g : r.At d b pc f (.acc ⟨Lane.sharedWord t o,c⟩))
    (write : a.writes) (hi : b ≠ 1) : e = f := by
  have single := h.slots write hi
  have eq := (h.matched hi g.hit).1
  have run := T.get h.seen (r.get h.hd h.hb h.hit)
  have ev := g.event
  rw [←eq] at ev
  exact single.equal run h.event ev

end At
end Lachesis.TopkMask.Radix.Row
#print axioms Lachesis.TopkMask.Radix.Row.At.same_write
