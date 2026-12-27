import Kernels.DeepSeekRouter.Producer.Actual

/-! # Reading the event list

A segment certifies all records in either direction: every actual
occurrence has a classified source, and every meeting in the indicated
interval is present. Compose segments by concatenating their events. -/

namespace Lachesis.Router.Producer.Trace
open Front Flow

variable {g : Gate} {k : KLaunch} {S : Launches} {a b : Launched} {t : S.Thread}
  {d : Trace g k t} {i j m n u : Nat} {r : Record} {xs ys : Acts}

private structure Segment (d : Trace g k t) (m n : Nat) (xs : Acts) : Prop where
  classified : ∀ {i r}, (i,r) ∈ xs → d.Actual i r
  meetings : ∀ l, m ≤ l → l < n → (d.meetAt l,d.meetRecord l) ∈ xs

private theorem Segment.append (x : Segment d m n xs) (y : Segment d n u ys) :
    Segment d m u (xs ++ ys) := by
  constructor
  · intro i r h
    exact (List.mem_append.mp h).elim x.classified y.classified
  · intro l hl hu
    apply List.mem_append.mpr
    by_cases h : l < n
    · exact .inl (x.meetings l hl h)
    exact .inr (y.meetings l (by omega) hu)

private theorem single (x : d.Actual i r) : Segment d m m [(i,r)] := by
  refine ⟨fun h => ?_,fun _ _ _ => by omega⟩
  cases List.mem_singleton.mp h
  exact x

private theorem empty : Segment d m m [] :=
  ⟨fun h => (List.not_mem_nil h).elim, fun _ _ _ => by omega⟩

private theorem atMeet (d : Trace g k t) (m : Nat) (hm : m < rounds t) :
    Segment d m (m+1) [(d.meetAt m,d.meetRecord m)] := by
  refine ⟨fun h => ?_,fun l hl hu => ?_⟩
  · cases List.mem_singleton.mp h
    exact .meet m hm
  · rw [show l = m by omega]
    exact List.mem_singleton_self _

private theorem after (d : Trace g k t) (h : group t = 0) (m : Nat) (hm : m < 36) (hl : 7 ≤ m) :
    let p := ((d.detail h).entries (start g k t)).getD (m-7) ⟨0,0,.all⟩
    Segment d m (m+1) [(p.step,Dispatch.ballot (S:=S) t m (site g m) p.x p.told)] := by
  have e : rounds t = 36 := ite_eq_left h
  have hh := atMeet d m (e.symm ▸ hm)
  simp only [meetAt,meetRecord,told,offer,rendezvous,ite_eq_right (show ¬m = 6 by omega),
    ite_eq_right (show ¬m < 7 by omega),dite_eq_left h] at hh
  exact hh

private theorem clear (H : History g S a b) (ht : t.1.val = 0) (d : Trace g a.ℓ t) :
    Segment d 1 1 (stores (S:=S) a.ℓ t) := by
  unfold stores
  split
  next hs =>
    apply Segment.append (single (.clear1 hs))
    split
    next hn =>
      obtain ⟨hr,hi⟩ := limits H ht
      exact single (.clear2 hs hn (by unfold slot; omega))
    exact empty
  exact empty

private theorem inputs (H : History g S a b) (ht : t.1.val = 0) (d : Trace g a.ℓ t) :
    Segment d 0 1 (d.phase.scores.events (S:=S) a.ℓ t) := by
  have p := H.contract.selectArgs
  have h0 := atMeet d 0 (by unfold rounds; split <;> decide)
  have h1 : Segment d 0 1 (head (S:=S) g a.ℓ t d.phase.scores.groupReply
      d.phase.scores.correctionReply) :=
    (((((h0.append (single (.field 10 192 4 32 (by decide) (by decide) (by decide) p.groups.2.1))).append
      (single (.field 12 188 4 8 (by decide) (by decide) (by decide) p.groups.1))).append
      (single (.field 19 100 4 256 (by decide) (by decide) (by decide) p.shape.2))).append
      (single (.field 22 176 8 (Arr.bias.addr a.ℓ) (by decide) (by decide) (by decide) rfl))).append
      (single (.field 27 184 4 1056776 (by decide) (by decide) (by decide) p.biasType))).append
      (single .bias)
  have h2 : Segment d 1 1 (countArgs (S:=S) g a.ℓ t) :=
    ((single (.field 39 8 8 (Arr.scratch.addr a.ℓ) (by decide) (by decide) (by decide) rfl)).append
      (single (.field 46 100 4 256 (by decide) (by decide) (by decide) p.shape.2))).append
      (single (.field 47 124 4 0 (by decide) (by decide) (by decide) p.sharedExperts.1))
  have h3 : Segment d 1 1 (preGate (S:=S) g a.ℓ t (afterClear a.ℓ t)) :=
    ((single (.field (afterClear a.ℓ t) 0 1 1 (by decide) (by decide) (by decide) p.flags.1)).append
      (single .wait)).append
      (single (.field (afterClear a.ℓ t+4) 88 8 (Arr.logits.addr a.ℓ) (by decide) (by decide) (by decide) rfl))
  exact ((((h1.append h2).append (clear H ht d)).append h3).append
    (single .logits)).append ((single .raw).append (single .score))

private theorem before (H : History g S a b) (ht : t.1.val = 0) (d : Trace g a.ℓ t) :
    Segment d 0 7 (d.phase.events a.ℓ) := by
  have a1 := atMeet d 1 (by unfold rounds; split <;> decide)
  have a2 := atMeet d 2 (by unfold rounds; split <;> decide)
  have a3 := atMeet d 3 (by unfold rounds; split <;> decide)
  have a4 := atMeet d 4 (by unfold rounds; split <;> decide)
  have a5 := atMeet d 5 (by unfold rounds; split <;> decide)
  have a6 := atMeet d 6 (by unfold rounds; split <;> decide)
  have hs : Segment d 6 6 (sumStore (S:=S) t (electionAt g a.ℓ t) d.phase.sum) := by
    unfold sumStore
    split
    next h => exact single (.sum h)
    exact empty
  exact (((inputs H ht d).append ((a1.append a2).append (a3.append a4))).append
    (a5.append hs)).append a6


private theorem ranking (H : History g S a b) (d : Trace g a.ℓ t) (h : group t = 0) :
    Segment d 7 15 ((d.detail h).groups.events g (start g a.ℓ t)) := by
  have h1 : Segment d 7 7 (groupRead (S:=S) t (start g a.ℓ t) (d.detail h).groups.reply) := by
    unfold groupRead
    split
    next hl => exact single (.groupRead h hl)
    exact empty
  have hp : Segment d 7 7 [(start g a.ℓ t,param (S:=S) g t 188 4 8)] :=
    single (.field _ 188 4 8 (by decide) (by decide) (by decide) H.contract.selectArgs.groups.1)
  have a7 := after d h 7 (by decide) (by decide)
  have a8 := after d h 8 (by decide) (by decide)
  have a9 := after d h 9 (by decide) (by decide)
  have a10 := after d h 10 (by decide) (by decide)
  have a11 := after d h 11 (by decide) (by decide)
  have a12 := after d h 12 (by decide) (by decide)
  have a13 := after d h 13 (by decide) (by decide)
  have a14 := after d h 14 (by decide) (by decide)
  exact (hp.append h1).append
    ((((a7.append a8).append (a9.append a10)).append (a11.append a12)).append (a13.append a14))

private theorem readMember (h : group t = 0) (p : Pair) (v : Member p)
    (hj : d.meetAt 14 < j) :
    Segment d 15 15 (v.events (S:=S) t j) := by
  unfold Member.events
  split
  next hl =>
    exact single (.member h (j+11) (memberId t p) v.reply (by omega)
      (by unfold memberId lane; omega))
  exact empty

private theorem get_members (H : History g S a b) (d : Trace g a.ℓ t) (h : group t = 0) :
    Segment d 15 15 ((d.detail h).members.events g (gatherAt t (start g a.ℓ t))) := by
  let r := (d.detail h).groups
  let z := (d.detail h).members
  let j := gatherAt t (start g a.ℓ t)
  have h1 : d.meetAt 14 < getA j := by rw [d.last_group h]; unfold j getA gatherAt; omega
  have h2 : d.meetAt 14 < getB r j := by unfold getB nextMember; split <;> omega
  have h3 : d.meetAt 14 < getC r j := by unfold getC nextMember; split <;> omega
  have h4 : d.meetAt 14 < getD r j := by unfold getD nextMember; split <;> omega
  have hp : Segment d 15 15 [(j,pairParam (S:=S) g t 192 4 32 4)] :=
    single (.pair _ 192 32 4 (by decide) (by decide) H.contract.selectArgs.groups.2.1
      H.contract.selectArgs.groups.2.2)
  exact (((hp.append (readMember h _ z.u h1)).append (readMember h _ z.v h2)).append
    (readMember h _ z.w h3)).append (readMember h _ z.x h4)

set_option maxHeartbeats 1000000 in
private theorem passes (d : Trace g k t) (h : group t = 0) :
    let z := d.detail h
    let j := start g k t
    Segment d 15 31
      (z.low.events (S:=S) g t (lowAt z.groups j) 0 15 z.members.sorted z.members.pad z.members.fits ++
       z.high.events (S:=S) g t (highAt z.groups j) 4 23 z.rest z.members.pad z.members.fits) := by
  have a15 := after d h 15 (by decide) (by decide)
  have a16 := after d h 16 (by decide) (by decide)
  have a17 := after d h 17 (by decide) (by decide)
  have a18 := after d h 18 (by decide) (by decide)
  have a19 := after d h 19 (by decide) (by decide)
  have a20 := after d h 20 (by decide) (by decide)
  have a21 := after d h 21 (by decide) (by decide)
  have a22 := after d h 22 (by decide) (by decide)
  have a23 := after d h 23 (by decide) (by decide)
  have a24 := after d h 24 (by decide) (by decide)
  have a25 := after d h 25 (by decide) (by decide)
  have a26 := after d h 26 (by decide) (by decide)
  have a27 := after d h 27 (by decide) (by decide)
  have a28 := after d h 28 (by decide) (by decide)
  have a29 := after d h 29 (by decide) (by decide)
  have a30 := after d h 30 (by decide) (by decide)
  have s0 := single (m:=17) (Actual.save (d:=d) h 0 (by decide))
  have s1 := single (m:=19) (Actual.save (d:=d) h 1 (by decide))
  have s2 := single (m:=21) (Actual.save (d:=d) h 2 (by decide))
  have s3 := single (m:=23) (Actual.save (d:=d) h 3 (by decide))
  have s4 := single (m:=25) (Actual.save (d:=d) h 4 (by decide))
  have s5 := single (m:=27) (Actual.save (d:=d) h 5 (by decide))
  have s6 := single (m:=29) (Actual.save (d:=d) h 6 (by decide))
  have s7 := single (m:=31) (Actual.save (d:=d) h 7 (by decide))
  have x := (((((((a15.append a16).append s0).append (a17.append a18)).append s1).append
    (a19.append a20)).append s2).append (a21.append a22)).append s3
  have y := (((((((a23.append a24).append s4).append (a25.append a26)).append s5).append
    (a27.append a28)).append s6).append (a29.append a30)).append s7
  exact x.append y

private theorem butterfly (d : Trace g k t) (h : group t = 0) :
    Segment d 31 36 ((d.detail h).sum.events g (butterflyAt (d.detail h).groups (start g k t))) := by
  have a31 := after d h 31 (by decide) (by decide)
  have a32 := after d h 32 (by decide) (by decide)
  have a33 := after d h 33 (by decide) (by decide)
  have a34 := after d h 34 (by decide) (by decide)
  have a35 := after d h 35 (by decide) (by decide)
  exact (((a31.append a32).append a33).append a34).append a35

set_option maxHeartbeats 2000000 in
private theorem decision (H : History g S a b) (d : Trace g a.ℓ t) (h : group t = 0) :
    Segment d 7 36 ((d.detail h).events a.ℓ (start g a.ℓ t)) := by
  let z := d.detail h
  let r := z.groups
  let j := start g a.ℓ t
  have p := H.contract.selectArgs
  have read : Segment d 31 31 (probeEvents (S:=S) t (probeStart r j) 8 z.expert) := by
    unfold probeEvents
    split
    next hl => exact single (.restore h hl)
    exact empty
  have sig : Segment d 31 31 (sigEvents (S:=S) t (sigAt r j) z.expert z.reply) := by
    unfold sigEvents
    split
    next hl => exact single (.sigmoid h hl)
    exact empty
  have pack : Segment d 36 36 (packedStore (S:=S) a.ℓ t (packAt r j) z.expert z.weight) := by
    unfold packedStore
    split
    next hl => exact (single (.packedLo h hl)).append (single (.packedHi h hl))
    exact empty
  have weight : Segment d 36 36 (weightStore (S:=S) a.ℓ t (weightsAt r j) z.weight) := by
    unfold weightStore
    split
    next hl => exact single (.weight h hl)
    exact empty
  have s1 : Segment d 15 15 [(sortAt r (gatherAt t j),param (S:=S) g t 200 4 8)] :=
    single (.field _ 200 4 8 (by decide) (by decide) (by decide) p.divide.1)
  have s2 : Segment d 36 36 [(butterflyAt r j+20,pairParam (S:=S) g t 216 4 g.scale 0x1e3ce508)] :=
    single (.pair _ 216 g.scale 0x1e3ce508 (by decide) (by decide) p.normalize.1 p.normalize.2)
  have s3 : Segment d 36 36 (packEvents (S:=S) g a.ℓ t (packAt r j) z.expert z.weight) :=
    (((single (.field _ 136 4 8 (by decide) (by decide) (by decide) p.slots.1)).append
      (single (.field _ 200 4 8 (by decide) (by decide) (by decide) p.divide.1))).append
      (single (.field _ 168 8 (Arr.packed.addr a.ℓ) (by decide) (by decide) (by decide) rfl))).append pack
  have s4 : Segment d 36 36 (weightEvents (S:=S) g a.ℓ t (weightsAt r j) z.weight) :=
    (((single (.field _ 124 4 0 (by decide) (by decide) (by decide) p.sharedExperts.1)).append
      (single (.field _ 72 8 (Arr.weight.addr a.ℓ) (by decide) (by decide) (by decide) rfl))).append
      (single (.field _ 80 8 0 (by decide) (by decide) (by decide) (p.absent _ (by simp))))).append weight
  have s5 : Segment d 36 36 [(flagsAt r j+5,param (S:=S) g t 144 8 0)] :=
    single (.field _ 144 8 0 (by decide) (by decide) (by decide) (p.absent _ (by simp)))
  have hp := (((ranking H d h).append (get_members H d h)).append s1).append (passes d h)
  rw [← List.append_assoc] at hp
  exact ((((((hp.append read).append sig).append (butterfly d h)).append s2).append s3).append s4).append s5

private theorem segment (H : History g S a b) (ht : t.1.val = 0) (d : Trace g a.ℓ t) :
    Segment d 0 (rounds t) d.events := by
  have p := H.contract.selectArgs
  have t1 : Segment d (rounds t) (rounds t) (tailEvents (S:=S) g t d.endAt d.first) :=
    ((single (.field _ 0 1 1 (by decide) (by decide) (by decide) p.flags.1)).append
      (single .signal)).append (single .exit)
  refine Segment.append ?_ t1
  by_cases h : group t = 0
  · rw [dite_eq_left h,show rounds t = 36 by exact ite_eq_left h]
    exact (before H ht d).append (decision H d h)
  · rw [dite_eq_right h,show rounds t = 7 by exact ite_eq_right h,List.append_nil]
    exact before H ht d

theorem classified (H : History g S a b) (ht : t.1.val = 0) (d : Trace g a.ℓ t)
    (he : (i,r) ∈ d.events) : d.Actual i r := (segment H ht d).classified he

theorem has_meet (H : History g S a b) (ht : t.1.val = 0) (d : Trace g a.ℓ t)
    (m : Nat) (hm : m < rounds t) : (d.meetAt m,d.meetRecord m) ∈ d.events :=
  (segment H ht d).meetings m (Nat.zero_le _) hm

end Lachesis.Router.Producer.Trace
