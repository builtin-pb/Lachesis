import Kernels.FA4Backward.Post.Actions
import Proofs.Kit.Round
import Proofs.Kit.Launches
import Proofs.Exist.Launches

/-! # The CTA handoff in the gradient converters

Adapt Router.Sync.BarWord and BarPath to the one uncounted barrier.
Count the 128 threads of the actual block. Barrier eight in Q has a
different word and does not participate in this count. A reload proves
presence of its own wait, hence of the source thread's arrival and
every earlier spill, even in the done part of a stall.
-/

namespace Lachesis.Backward.Post.Barrier
open Front Setup Script Exec Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {S : Launches} {D : Setup S} {x : Grad} {H : History S}
    {t u : S.Thread} {i j k n : Nat} {a b w r : H.E}

abbrev word (t : S.Thread) : Place := (some t.1.val,.bar (block t) 0)

/-- The warp checks passed. Neither CTA stage need yet be present. -/
def Site (x : Grad) (H : History S) (t : S.Thread) (i : Nat) : Prop :=
  ∃ pc v, (H.runs t)[i]? = some (barRecord t (lastSlot x - 1) pc 0 0 v) ∧
    BarReply (barRecord (S:=S) t (lastSlot x - 1) pc 0 0 v)

/-- The sole classification needed from the script. The event kind,
count, weight, phase and uniqueness are all derived below. -/
def Events (x : Grad) (H : History S) (t : S.Thread) : Prop :=
  ∀ e, H.X.In e (word t) → ¬H.X.IsInit e →
    ∃ u : S.Thread, ∃ i k y, H.X.ev e = .own u (u,i) k y ∧ Site x H u i

theorem Site.unique (h : Site x H t i) (h' : Site x H t j) : i = j := by
  obtain ⟨pc,v,hi,_⟩ := h
  obtain ⟨pc',v',hj,_⟩ := h'
  have hm : MeetR (barRecord t (lastSlot x - 1) pc 0 0 v)
      ((S.prog.env t).meet full (lastSlot x - 1)) ⟨pc,0⟩ v.ins := ⟨0,0,bar_head⟩
  have hn : MeetR (barRecord t (lastSlot x - 1) pc' 0 0 v')
      ((S.prog.env t).meet full (lastSlot x - 1)) ⟨pc',0⟩ v'.ins := ⟨0,0,bar_head⟩
  rw [shuffle_slot] at hm hn
  rcases lt_trichotomy i j with h|h|h
  · exact (Nat.lt_irrefl _ (Slots.order hi hm hj hn h)).elim
  · exact h
  exact (Nat.lt_irrefl _ (Slots.order hj hn hi hm h)).elim

private theorem cta (H : History S) (t : S.Thread) :
    H.X.cta t = (t.1.val,block t) := by
  obtain ⟨_,_,_,_,_,hc,_⟩ := H.graph
  rw [hc]
  rfl

private theorem initial (hi : H.X.IsInit w) (hl : H.X.In w (word t)) :
    H.X.wv w = .bar ⟨[],0,(0,none),0⟩ := by
  obtain ⟨l,v,he⟩ := hi
  simp only [In,fp,he,List.mem_singleton] at hl
  subst l
  simp only [wv,he,H.graph.initial_value he]
  exact Launches.init_word t.1 (l := .bar (block t) 0) nofun

private theorem same {y z} (hr : Site x H t i)
    (ha : H.X.ev a = .own t (t,i) 2 y) (hb : H.X.ev b = .own t (t,i) 2 z) :
    a = b := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {e y} (he : H.X.ev e = .own t (t,i) 2 y) : name e = .own t i 2 0 := by
    obtain ⟨n,j,eq,hname,ho⟩ := Prog.own_name hn he
    have hni : n = i := congrArg Prod.snd eq.symm
    subst n
    obtain ⟨pc,v,hv,yes⟩ := hr
    cases j with
    | zero => exact hname
    | succ j => simp [ownAt,hv,bar_events yes,barEvs,syncEvs] at ho
  exact inj ((one ha).trans (one hb).symm)

private theorem stages (h : Active D x t) (ev : Events x H t)
    (hl : H.X.In a (word t)) (hi : ¬H.X.IsInit a) :
    ∃ u : S.Thread, ∃ i, H.X.cta u = (t.1.val,block t) ∧ Site x H u i ∧
      ((∃ v, H.X.ev a = .own u (u,i) 2 (.acc ⟨[word t],
        .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 128 1) none v⟩)) ∨
       ∃ p v, H.X.ev a = .own u (u,i) 3 (.acc ⟨[word t],
         .read (.strong .acquire .cta) (.wait (.past p)) v⟩)) := by
  obtain ⟨u,i,k,y,he,site⟩ := ev a hl hi
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (word t) :=
    inferInstance
  rw [In,fp_own he] at hl
  have raw := lone.mem.mp hl
  obtain ⟨m,j,eq,hy⟩ := H.own he
  have mi : m = i := congrArg Prod.snd eq.symm
  subst m
  obtain ⟨pc,v,hr,yes⟩ := site
  refine ⟨u,i,?_⟩
  rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
    simp [ownAt,hr,bar_events yes,syncEvs,meetEv,barEvs] at hy
  all_goals subst y
  all_goals try (simp [Ev.fp,word,shuffle_slot] at raw; done)
  all_goals
    have eq : (S.prog.env u).bar 0 = word t := (List.mem_singleton.mp raw).symm
    have id := (bar_slot u 0).symm.trans eq
    obtain ⟨hlau,hbar⟩ := Prod.mk.inj id
    have sameLaunch := Option.some.inj hlau
    have sameBlock := (Loc.bar.inj hbar).1
    refine ⟨by rw [cta,sameLaunch,sameBlock],⟨pc,v,hr,yes⟩,?_⟩
    have hu : Active D x u := ⟨sameLaunch.trans h.launch⟩
    obtain ⟨size,_,wt⟩ := post_counts hu.post_block
    rw [eq] at he
    first
    | exact .inr ⟨_,_,he⟩
    | rw [size,wt] at he
      exact .inl ⟨_,he⟩

theorem arrival (h : Active D x t) (ev : Events x H t)
    (ha : H.X.Arrives (word t) 0 128 1 u a) :
    ∃ i, Site x H u i ∧ ∃ v, H.X.ev a = .own u (u,i) 2 (.acc ⟨[word t],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 128 1) none v⟩) := by
  obtain ⟨_,_,hl,hi⟩ := BarWord.arr_ev ha
  obtain ⟨_,_,_,he⟩ := ha
  obtain ⟨_,_,_,hr,⟨_,hw⟩|⟨_,_,hw⟩⟩ := stages h ev hl hi
  · obtain ⟨rfl,_,_,_⟩ := Event.own.inj (he.symm.trans hw)
    exact ⟨_,hr,_,hw⟩
  · have bad := he.symm.trans hw
    simp at bad

open Classical in
theorem counted (h : Active D x t) (ev : Events x H t) :
    H.X.BarWord (word t) (t.1.val,block t) 0 128 (fun _ => 1) (fun _ => 0) := by
  refine ⟨fun _ => initial,?_,⟨1,fun _ _ _ => Nat.zero_lt_succ _⟩,?_,
    fun _ _ _ hp => (Nat.lt_irrefl 0 hp).elim,fun _ _ => Nat.zero_lt_succ _,?_⟩
  · intro e hl hi
    obtain ⟨u,_,hc,_,⟨_,he⟩|⟨_,_,he⟩⟩ := stages h ev hl hi
    · exact ⟨u,hc,.inl ⟨_,_,_,he⟩⟩
    exact ⟨u,hc,.inr ⟨_,_,_,_,he⟩⟩
  · intro u a b ha hb _
    obtain ⟨i,hi,_,he⟩ := arrival h ev ha
    obtain ⟨j,hj,_,hf⟩ := arrival h ev hb
    obtain rfl := hi.unique hj
    exact same hi he hf
  suffices cnt : ∀ U : Finset S.Thread, (∀ u, u ∈ U ↔ H.X.cta u = (t.1.val,block t)) →
      ∑ _u ∈ U, (1 : Nat) = 128 by
    apply cnt
    intro u
    simp
  intro U hU
  let into := fun v : Fin S.launches[t.1].ℓ.nthreads => (⟨t.1,t.2.1,v⟩ : S.Thread)
  have inj : Function.Injective into := fun _ _ he =>
    Fin.ext (congrArg (fun u : S.Thread => u.2.2.val) he)
  have eq : U = Finset.univ.image into := by
    ext u
    simp only [hU,Finset.mem_univ,true_and,Finset.mem_image,cta]
    constructor
    · rcases u with ⟨κ,c,i⟩
      intro he
      obtain ⟨hk,hb⟩ := Prod.mk.inj he
      obtain rfl : κ = t.1 := Fin.ext hk
      obtain rfl : c = t.2.1 := Fin.ext hb
      exact ⟨i,rfl⟩
    · rintro ⟨u,rfl⟩
      rfl
  have nt : (job t).ℓ.nthreads = 128 := by rw [KLaunch.nthreads,h.post_block]; rfl
  rw [eq,Finset.sum_image inj.injOn]
  simpa using nt

/-! ## What a reload forces in the other thread -/

theorem prior (h : Active D x t) (ev : Events x H t)
    {y} (read : H.X.ev r = .own t (t,j) k y)
    (site : Site x H t i) (lt : i < j)
    (launch : u.1.val = t.1.val) (blockEq : block u = block t) :
    ∃ a b p n v, Site x H u n ∧
      H.X.ev a = .own u (u,n) 2 (.acc ⟨[word t],
        .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 128 1) none v⟩) ∧
      H.X.WaitsOn (word t) p t b ∧ H.X.po b r := by
  obtain ⟨pc,v,hr,yes⟩ := site
  have wait : ownAt H.runs t i 3 0 = some (.acc ⟨[word t],
      .read (.strong .acquire .cta) (.wait (.past (v.own 2).phase)) (v.own 3)⟩) := by
    rw [ownAt,hr,bar_events yes,bar_slot]
    rfl
  obtain ⟨b,hb⟩ := H.earlier read (.inl lt) wait
  have waited : H.X.WaitsOn (word t) (v.own 2).phase t b := ⟨_,_,_,hb⟩
  obtain ⟨a,ha,_⟩ := (counted h ev).arrived H.ok waited u (by rw [cta,launch,blockEq])
  obtain ⟨n,hn,_,he⟩ := arrival h ev ha
  exact ⟨a,b,_,n,_,hn,he,waited,H.po hb read (.inl lt)⟩

/-- The arrival recovered from the reload identifies the unique record
where the source thread issued its CTA handoff. In particular the
source thread need not have returned from its own wait. -/
theorem publish (h : Active D x t) (ev : Events x H t)
    {p q d f z v} (spill : H.X.ev w = .own u (u,n) 0
      (.acc ⟨sharedWord u p d,.write .weak z⟩))
    (read : H.X.ev r = .own t (t,j) 0 (.acc ⟨sharedWord t q f,.read .weak .ret v⟩))
    (site : Site x H t i) (lt : i < j)
    (launch : u.1.val = t.1.val) (blockEq : block u = block t)
    (before : ∀ m, Site x H u m → n < m) : H.X.Cause w r := by
  obtain ⟨a,b,p',m,y,hm,ha,wait,po⟩ := prior h ev read site lt launch blockEq
  have left := CausalPo.ordinary (H.po spill ha (.inl (before m hm)))
    (by simp [tcgen05,spill]) (by simp [tcgen05,ha])
  have right : H.X.CausalPo b r := by
    obtain ⟨_,_,_,hb⟩ := wait
    exact CausalPo.ordinary po (by simp [tcgen05,hb]) (by simp [tcgen05,read])
  refine (counted h ev).publish H.ok (a:=a) (t:=u) ⟨_,_,_,ha⟩ wait
    (Nat.zero_le p') left right (proxy_own spill) (proxy_own read) ?_
  rw [Exec.address_own spill, Exec.address_own read]
  rfl

/-- A single competing-store check per byte suffices to use the
handoff for value recovery. Initial bytes cannot supply the reload. -/
theorem visible {p q d f z v l} {a : H.E}
    (spill : H.X.ev w = .own u (u,n) 0 (.acc ⟨sharedWord u p d,.write .weak z⟩))
    (read : H.X.ev r = .own t (t,j) 0 (.acc ⟨sharedWord t q f,.read .weak .ret v⟩))
    (hc : H.X.Cause w r) (mem : l ∈ sharedWord u p d)
    (one : ∀ e, H.X.Writes e → H.X.In e l → ¬H.X.IsInit e → e = w)
    (rf : H.X.rf a l r) : a = w := by
  have wr : H.X.Writes w := by simp [Exec.Writes,acc?,spill,Op.writes]
  have hit : H.X.In w l := by
    rw [In,fp_own spill]
    exact (shared_lone mem).mem.mpr mem
  have ne : w ≠ r := by
    rintro rfl
    have bad := spill.symm.trans read
    simp at bad
  refine rf_last H.ok wr hit (not_init_own spill) hc (not_init_own read) ne ?_ rf
  exact fun e we he diff => .inl (Classical.byContradiction fun h => diff (one e we he h))

end Lachesis.Backward.Post.Barrier

#print axioms Lachesis.Backward.Post.Barrier.publish
#print axioms Lachesis.Backward.Post.Barrier.visible
