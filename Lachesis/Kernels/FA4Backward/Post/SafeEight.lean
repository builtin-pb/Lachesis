import Kernels.FA4Backward.Post.SafeEvents

/-! # Q's counted barrier at PC 340

The 128 threads about to enter the uncounted barrier also participate
in the counted one. The explicit operand changes the encoded arrival.
The word and the slot of the earlier operation are distinct. -/

namespace Lachesis.Backward.Post.Barrier
open Front Setup Script Exec Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {H : History S} {x : Grad}
    {t u : S.Thread} {e a b : H.E} {i k m : Nat} {y : Ev Place} {r : Record}

abbrev eight (t : S.Thread) : Place := (some t.1.val,.bar (block t) 8)

private theorem on_shared {p} : ∀ l ∈ sharedVec u p, eight t ∉ l := by
  intro l hl hit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨_,_,eq⟩ := shared_mem.mp hit
  cases (Prod.mk.inj eq).2

open private global_off off_read off_write from Kernels.FA4Backward.Post.Joined in
private theorem at_eight (h : Active D .q t) (ok : H.Sound)
    (hi : H.X.In e (eight t)) (ni : ¬H.X.IsInit e) :
    ∃ u : S.Thread, ∃ i k y v, H.X.ev e = .own u (u,i) k y ∧ eight t ∈ y.fp ∧
      (H.runs u)[i]? = some (barRecord u 1 340 8 128 v) ∧
      BarReply (barRecord (S:=S) u 1 340 8 128 v) := by
  have U : Slots.Uniform (plan D .q) (meeting .q) H t.1.val := by
    rw [h.launch]
    exact control D .q ok
  unfold Post.plan at U
  obtain ⟨u,i,k,y,r,ev,_,hr,mem,hit,quiet|⟨act,m,shape⟩⟩ := origin U hi ni
  · rcases quiet with rfl|⟨_,_,head,fetch⟩
    · simp at mem
    rw [head,List.flatten_singleton] at mem
    obtain ⟨_,_,_,_,_,rfl⟩ := fetch _ mem
    simp [Fields.read,Ev.fp,History.paramBytes] at hit
  cases act <;> simp only [Shape] at shape
  case start | exit | fence =>
    subst r
    simp [Entry.start,exitRecord,fence] at mem
    subst y
    cases hit
  case load =>
    obtain ⟨_,_,rfl⟩ := shape
    exact (off_read (global_off (z:=.bar (block t) 8) nofun) mem hit).elim
  case store =>
    obtain ⟨_,_,_,rfl⟩ := shape
    exact (off_write (global_off (z:=.bar (block t) 8) nofun) mem hit).elim
  case spill =>
    obtain ⟨_,_,rfl⟩ := shape
    exact (off_write on_shared mem hit).elim
  case reload =>
    obtain ⟨_,_,rfl⟩ := shape
    exact (off_read on_shared mem hit).elim
  case sync =>
    unfold meeting at shape
    split at shape
    · obtain ⟨v,rfl⟩ := shape
      have off : ∀ z ∈ (shuffleRecord u m (broadcastSite .q) 1024 0 v).own.flatten,
          eight t ∉ z.fp := by
        unfold shuffleRecord
        dsimp only
        split
        · split <;> simp [StepOut.fail,syncEvs,meetEv,Ev.fp,eight,shuffle_slot]
        simp [StepOut.fail,meetEv,Ev.fp,eight,shuffle_slot]
      exact (off _ mem hit).elim
    obtain ⟨valid,v,rfl⟩ := shape
    have test (pc : Nat) (bid : BarId) (k : Nat) :
        ∀ z ∈ (barRecord u m pc bid k v).own.flatten, eight t ∈ z.fp →
          bid = 8 ∧ (barRecord (S:=S) u m pc bid k v).fails = false := by
      unfold barRecord
      dsimp only
      split <;> simp [barEvs,syncEvs,meetEv,Ev.fp,eight,shuffle_slot,bar_slot,StepOut.fails]
      grind
    obtain ⟨eq,yes⟩ := test _ _ _ y mem hit
    rcases valid with rfl|⟨_,rfl⟩
    · exact ⟨u,i,k,y,v,ev,hit,hr,bar_pass.mp yes⟩
    exact absurd eq (by decide)

private def EightSite (H : History S) (t : S.Thread) (i : Nat) :=
  ∃ v, (H.runs t)[i]? = some (barRecord t 1 340 8 128 v) ∧
    BarReply (barRecord (S:=S) t 1 340 8 128 v)

private theorem stages_eight (h : Active D .q t) (ok : H.Sound)
    (hl : H.X.In a (eight t)) (hi : ¬H.X.IsInit a) :
    ∃ u : S.Thread, ∃ i, H.X.cta u = (t.1.val,block t) ∧ EightSite H u i ∧
      ((∃ v, H.X.ev a = .own u (u,i) 2 (.acc ⟨[eight t],
        .rmw (.strong (.relaxed,.release) .cta) (.bar (128,none) 0 128 1) none v⟩)) ∨
       ∃ p v, H.X.ev a = .own u (u,i) 3 (.acc ⟨[eight t],
         .read (.strong .acquire .cta) (.wait (.past p)) v⟩)) := by
  obtain ⟨u,i,k,y,v,he,raw,hr,yes⟩ := at_eight h ok hl hi
  obtain ⟨m,j,eq,hy⟩ := H.own he
  have mi : m = i := congrArg Prod.snd eq.symm
  subst m
  refine ⟨u,i,?_⟩
  rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
    simp [ownAt,hr,bar_events yes,syncEvs,meetEv,barEvs] at hy
  all_goals subst y
  all_goals try (simp [Ev.fp,eight,shuffle_slot] at raw; done)
  all_goals
    have eq : (S.prog.env u).bar 8 = eight t := (List.mem_singleton.mp raw).symm
    have id := (bar_slot u 8).symm.trans eq
    obtain ⟨hlau,hbar⟩ := Prod.mk.inj id
    have sameLaunch := Option.some.inj hlau
    have sameBlock := (Loc.bar.inj hbar).1
    have hc : H.X.cta u = (u.1.val,block u) := by
      obtain ⟨_,_,_,_,_,hc,_⟩ := H.graph
      rw [hc]; rfl
    refine ⟨by rw [hc,sameLaunch,sameBlock],⟨v,hr,yes⟩,?_⟩
    have hu : Active D .q u := ⟨sameLaunch.trans h.launch⟩
    obtain ⟨_,_,wt⟩ := post_counts hu.post_block
    rw [eq] at he
    first
    | exact .inr ⟨_,_,he⟩
    | rw [wt] at he
      exact .inl ⟨_,he⟩


private theorem once (h : Active D .q t) (ok : H.Sound)
    (ha : H.X.Arrives (eight t) 128 128 1 u a) (hb : H.X.Arrives (eight t) 128 128 1 u b) :
    a = b := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have site {e} (arr : H.X.Arrives (eight t) 128 128 1 u e) :
      ∃ i, name e = .own u i 2 0 ∧ EightSite H u i := by
    obtain ⟨_,_,hl,hi⟩ := BarWord.arr_ev arr
    obtain ⟨_,_,_,he⟩ := arr
    obtain ⟨_,i,_,hs,⟨_,hw⟩|⟨_,_,hw⟩⟩ := stages_eight h ok hl hi
    · obtain ⟨rfl,_,_,_⟩ := Event.own.inj (he.symm.trans hw)
      refine ⟨i,?_,hs⟩
      obtain ⟨n,j,eq,hname,ho⟩ := Prog.own_name hn hw
      have hni : n = i := congrArg Prod.snd eq.symm
      subst n
      obtain ⟨v,hv,yes⟩ := hs
      cases j with
      | zero => exact hname
      | succ j => simp [ownAt,hv,bar_events yes,barEvs,syncEvs] at ho
    · have bad := he.symm.trans hw
      simp at bad
  obtain ⟨i,na,v,hi,_⟩ := site ha
  obtain ⟨j,nb,z,hj,_⟩ := site hb
  have head (w : Told) : MeetR (barRecord u 1 340 8 128 w)
      ((S.prog.env u).meet full 1) ⟨340,8⟩ w.ins := ⟨0,0,bar_head⟩
  have hm := head v
  have hn := head z
  rw [shuffle_slot] at hm hn
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (Nat.lt_irrefl _ (Slots.order hi hm hj hn lt)).elim
  · exact inj (na.trans nb.symm)
  exact (Nat.lt_irrefl _ (Slots.order hj hn hi hm gt)).elim


open Classical in
theorem counted_eight (h : Active D .q t) (ok : H.Sound) :
    H.X.BarWord (eight t) (t.1.val,block t) 128 128 (fun _ => 1) (fun _ => 0) := by
  refine ⟨?_,?_,⟨1,fun _ _ _ => Nat.zero_lt_succ _⟩,fun _ _ _ ha hb _ => once h ok ha hb,
    fun _ _ _ hp => (Nat.lt_irrefl 0 hp).elim,fun _ _ => Nat.zero_lt_succ _,
    (counted h (in_history h ok)).sum⟩
  · rintro w ⟨l,v,he⟩ hl
    simp only [In,fp,he,List.mem_singleton] at hl
    subst l
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word t.1 (l := .bar (block t) 8) nofun
  · intro e hl hi
    obtain ⟨u,_,hc,_,⟨_,he⟩|⟨_,_,he⟩⟩ := stages_eight h ok hl hi
    · exact ⟨u,hc,.inl ⟨_,_,_,he⟩⟩
    exact ⟨u,hc,.inr ⟨_,_,_,_,he⟩⟩

end Lachesis.Backward.Post.Barrier
#print axioms Lachesis.Backward.Post.Barrier.counted_eight
