import Kernels.FA4Backward.Main.PortCore

/-! # A role's mbarrier accesses are at installed offsets -/

namespace Lachesis.Backward.Main.Port
open Front Setup Script

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record}
  {m j n : Nat} {a : Act}

theorem array (h : Active D t) {g : Nat → Nat → Nat → Nat}
    (base : ∀ r z y, 1024 ≤ g r z y) :
    ∀ l ∈ sharedFp t j n g, clear 1024 l := by
  intro l hl
  obtain ⟨r,_,hz⟩ := List.mem_flatMap.mp hl
  obtain ⟨z,_,hy⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
  rw [h.launch]
  exact shared (c:=block t+j) (n:=1) (base r z y) _
    (mem_sharedBytes.mpr ⟨0,by decide,rfl⟩)

theorem basic {xs : List Nat} (act : Active D t) (b : Basic D t a) (hs : shape t a m r)
    (fresh : Good (· ∉ xs) 0 r) :
    Good (· ∈ Init.offsets) 1024 r := by
  cases b with
  | exit | fence | commit | wait =>
    obtain ⟨rfl,_⟩ := hs
    simp [Good,exitRecord,Reduce.commit,Reduce.wait,Ev.fp,own,check]
  | elect | warpBarrier | tcWait =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact synced (by simp [Ev.fp,own,check])
  | broadcast =>
    obtain ⟨_,rfl⟩ := hs
    exact shuffled
  | bar => exact counted_bar hs
  | poll h =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact poll h
  | signal h =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact signal h
  | report h =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact report h
  | tcLoad =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact read
  | tcStore =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    exact write
  | stats =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact stats (by decide)
  | start =>
    obtain ⟨rfl,_⟩ := hs
    simp [Good,Entry.start,Ev.fp,own,check]
  | seed =>
    obtain ⟨rfl,_⟩ := hs
    exact False.elim (fresh.1 _ (.head _) _ (.head _))
  | send | recv =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    apply synced
    simp [Main.send,Main.recv,Ev.fp,Cluster.round_word act,Cluster.word,own,tag,check,clear]
  | first =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact synced (by simp [regJoin,Ev.fp,own,tag,check,clear])
  | store4 low =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact store4 low
  | peer =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact peer (by decide)
  | score ha hb =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    refine product ?_ ?_
    all_goals
      intro j
      dsimp only [Product.score]
      refine array act ?_
      intro r z y
      try unfold FA4Causal.spot2
      omega
  | dq =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    refine product ?_ ?_
    all_goals
      intro j
      dsimp only [Product.dq]
      refine array act ?_
      intro r z y
      omega
  | kv ho =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    refine product (fun _ => packed_mem) ?_
    intro j
    dsimp only [Product.kv]
    refine array act ?_
    intro r z y
    omega
  | tile v hp hr =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    unfold Tile.record
    refine tile (sources v) ?_ hr ?_
    · intro l hl
      exact shared hp l (Tile.footprint.mp (.inl hl))
    intro l hl
    exact shared hp l (Tile.footprint.mp (.inr hl))
  | bulk _ _ hp hr =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    unfold Load.record
    exact tile localBytes (shared hp) hr (by simp)

theorem action {xs : List Nat} (act : Active D t) (atJ : (actions D t)[j]? = some a)
    (hs : shape t a m r) (noSeed : Off xs t a) : Good (· ∈ Init.offsets) 1024 r := by
  obtain ⟨_,cover⟩ := Reduction.index act
  rcases cover _ _ atJ with other | ⟨_,_,_,sent⟩
  · cases other with
    | basic b => exact basic act b hs (off noSeed hs)
    | gate => exact counted_bar hs
    | load =>
      obtain ⟨_,rfl⟩ := hs
      exact readHandle
    | take => exact take hs
    | stop => exact stop hs
    | give => exact give hs
  cases sent with
  | query =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact reduce (by unfold Reduce.source; omega)
  | key =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact reduce (by unfold Final.src Final.region; split <;> omega)

end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.action
