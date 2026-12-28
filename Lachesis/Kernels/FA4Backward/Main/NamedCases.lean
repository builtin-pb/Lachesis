import Kernels.FA4Backward.Main.NamedBarFoot

/-! # Isolating a counted access among warp actions

The argument of a tensor instruction or an allocation can equal a
barrier ID. Check their actual records, including the paired allocator
updates, instead of inferring the kind of action from the argument. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Script Warp Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {m pc c x i j : Nat}
  {a : Act} {l : Place} {o : Offer} {ins : Offers} {b : BarId} {w : Bool}
  {v : Told} {ord test : Bool} {tail : List (List (Ev Place))}
  {z : Lachesis.Access Place Empty .thread}

inductive Site (t : S.Thread) : Act → Prop where
  | plain {body} : Site t (.localStep body)
  | load : Site t .handle
  | elect {pc : Nat} : Site t (Main.elect t pc)
  | broadcast {pc x : Nat} : Site t (.broadcast pc x)
  | send {pc k : Nat} {o : Wr} : Site t (together t pc false (Main.send t k o))
  | recv {pc k : Nat} : Site t (together t pc false (Main.recv t k))
  | first : Site t (firstAction t)
  | take : Site t (.alloc t)
  | stop : Site t (.relinquish t)
  | give : Site t (.dealloc t)
  | tcWait {pc : Nat} {w : Bool} : Site t (.tcWait t pc w)
  | warpBarrier {pc : Nat} : Site t (.warpBarrier t pc)
  | tcLoad {pc a : Nat} : Site t (.tcLoad t pc a)
  | tcStore {pc a : Nat} : Site t (.tcStore t pc a)
  | bar {pc : Nat} {b : BarId} {w : Bool} (seat : Seat t b) (last : w = false → b = 5) :
      Site t (.barrier t pc b (size b) w)

private theorem at_sync
    (atJ : ((sync t m pc x ord v tail test).own[i]?).bind (·[j]?) = some (.acc z))
    (hit : loc c b ∈ z.fp) :
    Ev.acc z ∈ tail.flatten ∧ (MeetOk ({pc:=pc,meets:=m} : TState Reg) v.ins && test) = true := by
  obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp atJ
  have mem := List.mem_of_getElem? hs
  have got := List.mem_of_getElem? hb
  unfold sync at mem
  dsimp only at mem
  split at mem
  · next ok =>
    refine ⟨?_,ok⟩
    rcases List.mem_append.mp mem with mem|mem
    · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> simp [meetEv] at got
      all_goals subst z; simp [loc,shuffle_slot] at hit
    exact List.mem_flatten.mpr ⟨st,mem,got⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> simp [meetEv] at got

private theorem no_issue {op : AsyncOp} {xs : List (Lachesis.Access Place Nat .unit)}
    (atJ : ((Reduce.issue t m pc x v op xs).own[i]?).bind (·[j]?) = some (.acc z))
    (hit : loc c b ∈ z.fp) : False := by
  cases i with
  | zero => cases j <;> simp [Reduce.issue] at atJ
  | succ i =>
    change ((sync t m pc (Reduce.address t x) false v []
      (ArgOk (Reduce.address t x) v.ins)).own[i]?).bind (·[j]?) = some (.acc z) at atJ
    have empty := (at_sync atJ hit).1
    cases empty

private theorem allocator (t : S.Thread) (m : Nat) (u : Told) (p : Pick) (c : Nat) (b : BarId) :
    (∀ s ∈ Alloc.grant t m u p, ∀ y ∈ s, loc c b ∉ y.fp) ∧
    (∀ s ∈ Alloc.giveUp t m u p, ∀ y ∈ s, loc c b ∉ y.fp) ∧
    (∀ s ∈ Alloc.free t m u p, ∀ y ∈ s, loc c b ∉ y.fp) := by
  have slot : loc c b ≠ (S.prog.env t).meet full m := by simp [shuffle_slot,loc]
  have word : loc c b ≠ Alloc.word (block t) := by simp [Alloc.word,loc]
  have hand : loc c b ≠ Alloc.hand (block t) := by simp [Alloc.hand,loc]
  have cells (d : Nat) : loc c b ∉ Alloc.cells d := by simp [Alloc.mem_cells,loc]
  have store : loc c b ∉ sharedBytes (block t) 288 4 := by
    simp [loc,mem_sharedBytes,FA4Causal.sm]
  refine ⟨?_,?_,?_⟩
  · unfold Alloc.grant
    dsimp only
    split_ifs <;> simp [Ev.fp,slot,word,hand,cells,store]
  · unfold Alloc.giveUp
    dsimp only
    split_ifs <;> simp [Ev.fp,word]
  unfold Alloc.free
  dsimp only
  split_ifs <;> simp [Ev.fp,word,cells]

private theorem at_bar {b' : BarId}
    (sh : shape t (.barrier t pc b' (size b') w) m r)
    (atJ : (r.own[i]?).bind (·[j]?) = some (.acc z)) (hit : loc c b ∈ z.fp) :
    b = b' ∧ block t = c ∧ r.fails = false := by
  obtain ⟨⟨u,rfl⟩,_⟩ := sh
  obtain ⟨mem,ok⟩ := at_sync atJ hit
  have eq : loc c b = (S.prog.env t).bar b' := by
    cases w <;> simp [counted,barEvs] at mem
    · subst z; exact List.mem_singleton.mp hit
    rcases mem with rfl | rfl <;> exact List.mem_singleton.mp hit
  rw [bar_slot] at eq
  obtain ⟨hc,hb⟩ := Loc.bar.inj (Prod.mk.inj eq).2
  exact ⟨hb,hc.symm,(sync_pass (simple_counted u)).mpr ok⟩

theorem Site.identify (act : Site t a) (h : Active D t)
    (sh : shape t a m r) (met : MeetR r l o ins)
    (atJ : (r.own[i]?).bind (·[j]?) = some (.acc z)) (hit : loc c b ∈ z.fp) :
    ∃ pc w, a = .barrier t pc b (size b) w ∧ Seat t b ∧ (w = false → b = 5) ∧
      block t = c ∧ r.fails = false := by
  cases act with
  | plain => exact (sh.2 _ _ _ met).elim
  | load =>
    obtain ⟨_,rfl⟩ := sh
    obtain ⟨st,hs,he⟩ := met.mem
    obtain rfl := List.mem_singleton.mp hs
    simp at he
  | broadcast =>
    obtain ⟨_,rfl⟩ := sh
    rcases Slots.access atJ with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp [loc,shuffle_slot] at hit
  | elect | warpBarrier =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    have empty := (at_sync atJ hit).1
    cases empty
  | tcWait =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    have bad := (at_sync atJ hit).1
    simp at bad
  | first | send | recv =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    have mem := (at_sync atJ hit).1
    simp [regJoin,Main.send,Main.recv] at mem
    subst z; simp [loc,Cluster.round_word h,Cluster.word] at hit
  | take | stop | give =>
    obtain ⟨⟨u,p,_,rfl⟩,_⟩ := sh
    obtain ⟨st,hs,hz⟩ := List.mem_flatten.mp (at_sync atJ hit).1
    obtain ⟨take,stop,give⟩ := allocator t m u p c b
    first
    | exact (take _ hs _ hz hit).elim
    | exact (stop _ hs _ hz hit).elim
    | exact (give _ hs _ hz hit).elim
  | tcLoad =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    exact (no_issue atJ hit).elim
  | tcStore =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := sh
    exact (no_issue atJ hit).elim
  | bar seat last =>
    obtain ⟨rfl,eq,ok⟩ := at_bar sh atJ hit
    exact ⟨_,_,rfl,seat,last,eq,ok⟩

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.Site.identify
