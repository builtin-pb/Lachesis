import Kernels.FA4Backward.Indexed
import Kernels.FA4Backward.Post.Sync
import Kernels.FA4Backward.Post.Program
import Kernels.FA4Backward.Private
import Proofs.Kit.Value.Observe

/-! # Identifying every user of barrier zero

Only a converter record can access a word private to that launch. Use
the script up to its first disputed reply. A present record can itself
be disputed, so inspect the actual barrier stages even in that case.
-/

namespace Lachesis.Backward.Post.Barrier
open Front Setup Script Exec Warp
open AllReduce (readVec writeVec)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {S : Launches} {D : Setup S} {x : Grad} {H : History S}
    {t u : S.Thread} {i m κ : Nat} {q : Record} {y : Ev Place}
    {finish : S.Thread → List Record → Prop}

private theorem record
    (U : Slots.Uniform (fun u => script D x u (finish u)) (meeting x) H κ)
    (hu : u.1.val = κ) (hr : (H.runs u)[i]? = some q) (pe : H.Present u i) :
    Quiet u q ∨ ∃ a m, Shape D x u a m q := by
  obtain ⟨_,_,sim⟩ := U.walk u hu
  obtain ⟨_,seen⟩ := U.logged D sim hu
  rcases seen hr pe with quiet | ⟨a,m,h,_⟩
  · exact .inl quiet
  exact .inr ⟨a,m,h⟩

private theorem no_units (h : Quiet u q ∨ ∃ a m, Shape D x u a m q) : q.unit = [] := by
  rcases h with (rfl|⟨eq,_⟩)|⟨a,m,h⟩
  · rfl
  · exact eq
  cases a <;> simp only [Shape] at h
  case sync =>
    unfold meeting at h
    split at h
    · obtain ⟨_,rfl⟩ := h
      unfold shuffleRecord
      dsimp only
      split
      · split <;> rfl
      rfl
    obtain ⟨_,_,rfl⟩ := h
    unfold barRecord
    dsimp only
    split <;> rfl
  case start | exit | fence => subst q; rfl
  case load | spill | reload => obtain ⟨_,_,rfl⟩ := h; rfl
  case store => obtain ⟨_,_,_,rfl⟩ := h; rfl

/-- An event on any private byte, including shared memory or a barrier.
The unit case uses presence of its issuer, without assuming the issued
suffix follows the converter script. -/
theorem origin
    (U : Slots.Uniform (fun u => script D x u (finish u)) (meeting x) H κ)
    {l : Loc} [lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some κ,l)]
    {e : H.E} (hl : H.X.In e (some κ,l)) (hi : ¬H.X.IsInit e) :
    ∃ u : S.Thread, ∃ i k y q, H.X.ev e = .own u (u,i) k y ∧
      u.1.val = κ ∧ (H.runs u)[i]? = some q ∧ y ∈ q.own.flatten ∧ (some κ,l) ∈ y.fp ∧
      (Quiet u q ∨ ∃ a m, Shape D x u a m q) := by
  obtain ⟨u,hu,i,k,j,y,he,hj,hit⟩ := H.private_event
    (fun u hu _ _ hr pe => no_units (record U hu hr pe)) hl hi
  obtain ⟨r,hr,hj⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hj
  exact ⟨u,i,k,y,r,he,hu,hr,List.mem_flatten.mpr
    ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩,hit,record U hu hr ⟨_,_,_,he⟩⟩

/-! ## Eliminating the nonbarrier actions -/

private theorem global_off {a w n} {z : Loc} (privateByte : ∀ i b, z ≠ .heap i b) :
    ∀ l ∈ D.vector u a w n, (some κ,z) ∉ l := by
  intro l hl hit
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨l',hz,eq⟩ := List.mem_map.mp hit
  cases hb : bytesAt D.A.ℓ (a+j*w) w with
  | none => simp [hb] at hz
  | some ls =>
    rw [hb,Option.getD_some] at hz
    obtain ⟨_,_,rfl⟩ := bytesAt.heap hb hz
    exact privateByte _ _ (Prod.mk.inj eq).2.symm

private theorem shared_off {p} :
    ∀ l ∈ sharedVec u p, word t ∉ l := by
  intro l hl hit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨_,_,eq⟩ := shared_mem.mp hit
  cases (Prod.mk.inj eq).2

private theorem off_write {ls : List (List Place)} {vs : List Nat} {z : Place}
    (h : ∀ l ∈ ls, z ∉ l) (hy : y ∈ (writeVec ls .weak 4 vs).own.flatten) :
    z ∉ y.fp := by
  obtain ⟨st,hs,hv⟩ := List.mem_flatten.mp hy
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨l,v⟩,hl,rfl⟩ := List.mem_map.mp hv
  exact h l (List.of_mem_zip hl).1

private theorem off_read {ls : List (List Place)} {v : Told} {z : Place}
    (h : ∀ l ∈ ls, z ∉ l) (hy : y ∈ (readVec ls .weak v).own.flatten) :
    z ∉ y.fp := by
  obtain ⟨st,hs,hv⟩ := List.mem_flatten.mp hy
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨l,v⟩,hl,rfl⟩ := List.mem_map.mp hv
  exact h l (List.fst_mem_of_mem_zipIdx hl)

private theorem hit_meeting (hr : (H.runs u)[i]? = some q) (h : meeting x u m q)
    (hy : y ∈ q.own.flatten) (hit : word t ∈ y.fp) : Site x H u i := by
  unfold meeting at h
  split at h
  · obtain ⟨v,rfl⟩ := h
    have off : ∀ y ∈ (shuffleRecord u m (broadcastSite x) 1024 0 v).own.flatten,
        word t ∉ y.fp := by
      unfold shuffleRecord
      dsimp only
      split
      · split <;> simp [StepOut.fail,syncEvs,meetEv,Ev.fp,word,shuffle_slot]
      simp [StepOut.fail,meetEv,Ev.fp,word,shuffle_slot]
    exact (off y hy hit).elim
  obtain ⟨valid,v,rfl⟩ := h
  have test (pc : Nat) (bid : BarId) (k : Nat) :
      ∀ y ∈ (barRecord u m pc bid k v).own.flatten, word t ∈ y.fp →
        bid = 0 ∧ (barRecord (S:=S) u m pc bid k v).fails = false := by
    unfold barRecord
    dsimp only
    split <;> simp [barEvs,syncEvs,meetEv,Ev.fp,word,shuffle_slot,bar_slot,StepOut.fails] <;>
      grind
  obtain ⟨zero,yes⟩ := test _ _ _ y hy hit
  have spec : m = lastSlot x - 1 ∧ (barSpec x m).2.2 = 0 := by
    rcases valid with rfl|⟨rfl,rfl⟩
    · cases x <;> first | decide | exact (absurd zero (by decide))
    · decide
  rw [zero,spec.2,spec.1] at hr yes
  exact ⟨_,_,hr,bar_pass.mp yes⟩

/-- Discharge the classification in `counted` and `publish` directly
from warp control. No assumption about number or order of arrivals. -/
theorem events (U : Slots.Uniform (fun u => script D x u (finish u)) (meeting x) H t.1.val) :
    Events x H t := by
  intro e hl hi
  obtain ⟨u,i,k,y,q,he,_,hr,hy,hit,form⟩ := origin U (l:=.bar (block t) 0) hl hi
  refine ⟨u,i,k,y,he,?_⟩
  rcases form with (rfl|⟨_,st,hs,hv⟩)|⟨a,m,h⟩
  · cases hy
  · rw [hs,List.flatten_singleton] at hy
    obtain ⟨_,_,_,_,_,rfl⟩ := hv y hy
    simp [Fields.read,History.paramBytes,Ev.fp] at hit
  cases a <;> simp only [Shape] at h
  case sync => exact hit_meeting hr h hy hit
  case start | exit | fence =>
    subst q
    simp [Entry.start,exitRecord,fence] at hy
    subst y
    cases hit
  case load =>
    obtain ⟨_,_,rfl⟩ := h
    exact (off_read (global_off (z:=.bar (block t) 0) nofun) hy hit).elim
  case store =>
    obtain ⟨_,_,_,rfl⟩ := h
    exact (off_write (global_off (z:=.bar (block t) 0) nofun) hy hit).elim
  case spill =>
    obtain ⟨_,_,rfl⟩ := h
    exact (off_write shared_off hy hit).elim
  case reload =>
    obtain ⟨_,_,rfl⟩ := h
    exact (off_read shared_off hy hit).elim

/-- Use the walks of the two actual texts. -/
theorem in_history (h : Active D x t) (ok : H.Sound) : Events x H t := by
  have U : Slots.Uniform (Post.plan D x) (meeting x) H t.1.val := by
    rw [h.launch]
    exact control D x ok
  unfold Post.plan at U
  exact events U

theorem no_race (h : Active D x t) (ok : H.Sound) : ¬H.X.RaceAt (word t) := by
  rintro ⟨a,b,_,_,ia,ib,ha,hb,_,bad,_⟩
  exact bad ((counted h (in_history h ok)).atomic ha hb ia ib)

/-! ## Ordering the two halves of the program

The index of the barrier in the action list differs between the two
texts. The suffix can contain a conditional reload at its very end.
Splitting at the last sync handles both details in one argument.
-/

private theorem cut (D : Setup S) (x : Grad) (u : S.Thread) :
    ∃ hd tl : List Act, program D x u = hd ++ Act.sync :: tl ∧
      (hd.map (Post.plan D x u).meetings).sum = lastSlot x - 1 ∧
      (∀ j, Act.spill j ∉ tl) ∧ ∀ j, Act.reload j ∉ hd := by
  let hd : List Act := Act.start :: .sync :: ((List.range 32).map Act.load ++
    ((List.range 16).map Act.spill ++ (if x = .q then [.fence,.sync] else [])))
  let tl := ((List.range 15).map fun j => Act.reload (j+1)) ++ outputs D x u
  refine ⟨hd,tl,?_,?_,?_,?_⟩
  · cases x <;> rfl
  · cases x <;> simp [hd,Post.plan,script,Function.comp_def,lastSlot]
  · intro j
    have no (k : Nat) : Act.spill j ∉ branch D x u k := by
      unfold branch
      split
      · split <;> simp
      simp
    simp [tl,outputs,List.mem_flatMap,no]
  intro j
  cases x <;> simp [hd]

private theorem clock {a : Act} {k o ins}
    (shape : Shape D x u a m q) (hm : MeetR q ((S.prog.env u).meet full k) o ins) :
    a = .sync ∧ m = k := by
  cases a <;> simp only [Shape] at shape
  case start | exit | fence =>
    subst q
    obtain ⟨st,hs,he⟩ := hm.mem
    cases List.mem_singleton.mp hs
    simp at he
  case load | reload =>
    obtain ⟨_,_,rfl⟩ := shape
    exact (read_no_meet hm).elim
  case spill =>
    obtain ⟨_,_,rfl⟩ := shape
    exact (write_no_meet hm).elim
  case store =>
    obtain ⟨_,_,_,rfl⟩ := shape
    exact (write_no_meet hm).elim
  case sync =>
    have eq := (shape.offer hm).1
    simp only [shuffle_slot,Prod.mk.injEq,Loc.meet.injEq,true_and] at eq
    exact ⟨rfl,eq.symm⟩

private theorem last_sync (hr : (H.runs u)[i]? = some q)
    (hs : (Post.plan D x u).shape .sync (lastSlot x - 1) q)
    (pass : (Post.plan D x u).reply .sync (lastSlot x - 1) q) :
    Site x H u i := by
  cases x <;>
    simp [Post.plan,script,Shape,meeting,lastSlot,barSpec] at hs pass <;>
    obtain ⟨_,rfl⟩ := hs <;> exact ⟨_,_,hr,pass⟩

variable {acts rest : List Act} {pos : Nat → Nat} {rs log more : List Record}

/-- These are exactly the order premises of `publish`. They suffice
also for the positions of a proper prefix returned by `Reads.positions`.
In the first half there is no need to predict a future record. -/
theorem order (path : (Post.plan D x t).Positions t 0 rs acts log pos)
    (trace : H.runs t = rs ++ more) (seq : program D x t = acts ++ rest) :
    (∀ j v, acts[j]? = some (.spill v) → ∀ m, Site x H t m → pos j < m) ∧
    ∀ j v, acts[j]? = some (.reload v) → ∃ m, Site x H t m ∧ m < pos j := by
  obtain ⟨hd,tl,eq,count,spills,loads⟩ := cut D x t
  have splitAt : acts ++ rest = hd ++ Act.sync :: tl := seq.symm.trans eq
  have pre {j} (ja : j ≤ acts.length) (jh : j ≤ hd.length) : acts.take j = hd.take j := by
    have both := congrArg (List.take j) splitAt
    rwa [List.take_append_of_le_length ja,List.take_append_of_le_length jh] at both
  have whole {j : Nat} {a : Act} (ha : acts[j]? = some a) :
      (hd ++ Act.sync :: tl)[j]? = some a := by
    rw [← splitAt,List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1,ha]
  constructor
  · intro j v spill m site
    have jh : j < hd.length := by
      by_contra! le
      have h := whole spill
      rw [List.getElem?_append_right le] at h
      have bad := List.mem_of_getElem? h
      simp [spills] at bad
    obtain ⟨_,_,hj,_⟩ := path.seen _ _ spill
    have jr := (List.getElem?_eq_some_iff.mp hj).1
    by_contra! le
    obtain ⟨pc,v,hr,_⟩ := site
    have hm : MeetR (barRecord t (lastSlot x - 1) pc 0 0 v)
        ((S.prog.env t).meet full (lastSlot x - 1)) ⟨pc,0⟩ v.ins := ⟨0,0,bar_head⟩
    rw [trace,List.getElem?_append_left (lt_of_le_of_lt le jr)] at hr
    rcases path.cover _ _ hr with ⟨quiet,_⟩ | ⟨k,hk,rfl⟩
    · exact quiet.noMeet hm
    have kh : k < hd.length := lt_of_le_of_lt (path.mono.le_iff_le.mp le) jh
    have loc := List.getElem?_eq_getElem hk
    obtain ⟨_,_,hk',hs,_⟩ := path.seen k _ loc
    obtain rfl := Option.some.inj (hk'.symm.trans hr)
    obtain ⟨sync,ordinal⟩ := clock (D:=D) (x:=x) hs hm
    have start := whole loc
    rw [List.getElem?_append_left kh,sync] at start
    rw [Nat.zero_add,pre hk.le kh.le] at ordinal
    have sum := congrArg (fun as => (as.map (Post.plan D x t).meetings).sum)
      (List.take_append_drop (k+1) hd)
    simp only [List.map_append,List.sum_append,List.take_add_one,start,Option.toList_some,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ordinal,count] at sum
    have one : (Post.plan D x t).meetings .sync = 1 := rfl
    omega
  intro j v load
  have hj := (List.getElem?_eq_some_iff.mp load).1
  have jh : hd.length < j := by
    have h := whole load
    rcases lt_trichotomy j hd.length with lt|e|gt
    · rw [List.getElem?_append_left lt] at h
      exact (loads v (List.mem_of_getElem? h)).elim
    · rw [e,List.getElem?_append_right le_rfl,Nat.sub_self] at h
      cases h
    exact gt
  have ha : acts[hd.length]? = some Act.sync := by
    have atSync : (acts ++ rest)[hd.length]? = some Act.sync := by
      rw [splitAt,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
    rwa [List.getElem?_append_left (jh.trans hj)] at atSync
  obtain ⟨_,_,hr,hs,pass⟩ := path.seen _ _ ha
  have clockEq : 0 + ((acts.take hd.length).map (Post.plan D x t).meetings).sum =
      lastSlot x - 1 := by rw [Nat.zero_add,pre (jh.trans hj).le le_rfl,List.take_length,count]
  rw [clockEq] at hs pass
  refine ⟨_,last_sync (D:=D) ?_ hs pass,path.mono jh⟩
  rw [trace,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1,hr]

/-! ## Recovering the handoff from the two data events -/

theorem role {a : Act} {p b : Nat} (hs : Shape D x t a m q)
    (hy : y ∈ q.own.flatten)
    (hit : (some t.1.val,Loc.byte sharedName (some (b,none)) p) ∈ y.fp) :
    (∃ j, a = .spill j ∧ ∃ fp v, y = .acc ⟨fp,.write .weak v⟩) ∨
    (∃ j, a = .reload j ∧ ∃ fp v, y = .acc ⟨fp,.read .weak .ret v⟩) := by
  cases a <;> simp only [Shape] at hs
  case spill =>
    obtain ⟨_,_,rfl⟩ := hs
    obtain ⟨st,hs,he⟩ := List.mem_flatten.mp hy
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp he
    exact .inl ⟨_,rfl,_,_,rfl⟩
  case reload =>
    obtain ⟨_,_,rfl⟩ := hs
    obtain ⟨st,hs,he⟩ := List.mem_flatten.mp hy
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp he
    exact .inr ⟨_,rfl,_,_,rfl⟩
  case sync =>
    have off : ∀ y ∈ q.own.flatten,
        (some t.1.val,Loc.byte sharedName (some (b,none)) p) ∉ y.fp := by
      unfold meeting at hs
      split at hs
      · obtain ⟨_,rfl⟩ := hs
        unfold shuffleRecord
        dsimp only
        split
        · split <;> simp [StepOut.fail,syncEvs,meetEv,Ev.fp,shuffle_slot]
        simp [StepOut.fail,meetEv,Ev.fp,shuffle_slot]
      obtain ⟨_,_,rfl⟩ := hs
      unfold barRecord
      dsimp only
      split <;> simp [barEvs,syncEvs,meetEv,Ev.fp,shuffle_slot,bar_slot]
    exact (off y hy hit).elim
  case start | exit | fence =>
    subst q
    simp [Entry.start,exitRecord,fence] at hy
    subst y
    cases hit
  case load =>
    obtain ⟨_,_,rfl⟩ := hs
    exact (off_read (global_off (z:=.byte sharedName (some (b,none)) p) nofun) hy hit).elim
  case store =>
    obtain ⟨_,_,_,rfl⟩ := hs
    exact (off_write (global_off (z:=.byte sharedName (some (b,none)) p) nofun) hy hit).elim

theorem side (h : Active D x t) (ok : H.Sound) {e : H.E} {p : Nat}
    (he : H.X.ev e = .own t (t,i) 0 y)
    (hit : (some t.1.val,Loc.byte sharedName (some (block t,none)) p) ∈ y.fp) :
    ((∃ fp v, y = .acc ⟨fp,.write .weak v⟩) ∧ ∀ m, Site x H t m → i < m) ∨
    ((∃ fp v, y = .acc ⟨fp,.read .weak .ret v⟩) ∧ ∃ m, Site x H t m ∧ m < i) := by
  obtain ⟨n,j,eq,hj⟩ := H.own he
  have ni : n = i := congrArg Prod.snd eq.symm
  subst n
  obtain ⟨q,hr,hk⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hk
  have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩
  obtain ⟨_,seen⟩ := (control D x ok).logged D (simulate h) h.launch
  rcases seen hr ⟨_,_,_,he⟩ with
    (rfl|⟨_,_,head,fetch⟩)|⟨a,m,shape,pos⟩
  · cases hs
  · rw [head,List.flatten_singleton] at mem
    obtain ⟨_,_,_,_,_,rfl⟩ := fetch y mem
    simp [Fields.read,History.paramBytes,Ev.fp] at hit
  rcases role (D:=D) (x:=x) shape mem hit with ⟨v,rfl,write⟩|⟨v,rfl,read⟩
  · obtain ⟨_,_,_,_,_,k,trace,seq,path,ha,rfl⟩ := pos trivial
    exact .inl ⟨write,(order path trace seq).1 k v ha⟩
  obtain ⟨_,_,_,_,_,k,trace,seq,path,ha,rfl⟩ := pos trivial
  exact .inr ⟨read,(order path trace seq).2 k v ha⟩

/-- Even in a prefix, the event shapes and common CTA suffice. The
spill and reload need not be to the same word. For a collision,
`Active.shared_match` also supplies the common CTA. -/
theorem cause (h : Active D x t) (ok : H.Sound) {w r : H.E} {j p q d f z v}
    (spill : H.X.ev w = .own u (u,i) 0 (.acc ⟨sharedWord u p d,.write .weak z⟩))
    (read : H.X.ev r = .own t (t,j) 0 (.acc ⟨sharedWord t q f,.read .weak .ret v⟩))
    (launch : u.1.val = t.1.val) (blockEq : block u = block t) : H.X.Cause w r := by
  have hu : Active D x u := ⟨launch.trans h.launch⟩
  have head (u : S.Thread) (p d : Nat) :
      (some u.1.val,Loc.byte sharedName (some (block u,none)) (p-1024+d*4+0)) ∈
        sharedWord u p d := shared_mem.mpr ⟨0,by decide,rfl⟩
  rcases side hu ok spill (head u p d) with ⟨_,before⟩|⟨⟨_,_,bad⟩,_⟩
  · rcases side h ok read (head t q f) with ⟨⟨_,_,bad⟩,_⟩|⟨_,m,site,lt⟩
    · cases bad
    exact publish h (in_history h ok) spill read site lt launch blockEq before
  cases bad

end Lachesis.Backward.Post.Barrier

#print axioms Lachesis.Backward.Post.Barrier.origin
#print axioms Lachesis.Backward.Post.Barrier.in_history
#print axioms Lachesis.Backward.Post.Barrier.no_race
#print axioms Lachesis.Backward.Post.Barrier.order
#print axioms Lachesis.Backward.Post.Barrier.cause
