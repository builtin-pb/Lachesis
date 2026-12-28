import Kernels.FA4Backward.Main.LoadExcludeAct

/-! # Distinguishing handle operations by their records

A failed warp check emits only an offer and failure. It cannot touch
the handle, the hand-over byte or barrier five. For a passing barrier,
the extra wait stage distinguishes a sync from an arrival, even when
only the beginning of the record is present in the execution graph.
-/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {m n pc x c : Nat} {r : Record} {st : List (Ev Place)} {e : Ev Place}
  {l : Place} {w w' : Bool} {v : Val}

/-- Neither the warp handshake nor its failure branch can supply the hit. -/
private theorem sync_hit {u : Told} {after : List (List (Ev Place))} {test : Bool}
    (clean : Simple after)
    (hs : st ∈ (sync t m pc x false u after test).own) (he : e ∈ st)
    (hl : l ∈ e.fp) (hp : Protected l) :
    (sync t m pc x false u after test).fails = false ∧ st ∈ after := by
  have miss : l ≠ (S.prog.env t).meet full m := by
    intro eq
    rw [eq] at hp
    exact meet_outside t m hp
  unfold sync at hs
  dsimp only at hs
  split at hs
  · rename_i success
    rcases List.mem_append.mp hs with hs|hs
    · have no : ∀ a ∈ syncEvs (S.prog.env t) {pc:=pc,meets:=m} full x false u,
          ∀ b ∈ a, l ∉ b.fp := by simp [syncEvs,meetEv,Ev.fp,miss]
      exact (no st hs e he hl).elim
    exact ⟨(sync_pass clean).mpr success,hs⟩
  have no : ∀ a ∈ [[meetEv (S.prog.env t) {pc:=pc,meets:=m} full x u.ins],[.fail]],
      ∀ b ∈ a, l ∉ b.fp := by simp [meetEv,Ev.fp,miss]
  exact (no st hs e he hl).elim

private theorem gate_bytes (c d : Nat) : gate c ∉ sharedBytes d 288 4 := by
  intro hit
  obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp hit
  simp [gate,FA4Causal.sm_eq] at eq

/-! ## Both visits to CTA barrier five -/

theorem bar_unit (b : shape t (.barrier t pc 5 416 w) m r) : r.unit = [] := by
  obtain ⟨⟨u,rfl⟩,_⟩ := b
  unfold sync
  dsimp only
  split <;> rfl

theorem bar_pass (b : shape t (.barrier t pc 5 416 w) m r)
    (hs : st ∈ r.own) (he : e ∈ st) (hl : l ∈ e.fp) (hp : Protected l) :
    r.fails = false := by
  obtain ⟨⟨u,rfl⟩,_⟩ := b
  exact (sync_hit (simple_counted u) hs he hl hp).1

private theorem bar_record (b : shape t (.barrier t pc 5 416 w) m r)
    (pass : r.fails = false) :
    ∃ u, r.own = syncEvs (S.prog.env t) {pc:=pc,meets:=m} full 5 false u ++
      counted t 5 416 w u := by
  obtain ⟨⟨u,rfl⟩,_⟩ := b
  have good := (sync_pass (simple_counted u)).mp pass
  exact ⟨u,by simp only [sync,good,↓reduceIte]; rfl⟩

private theorem bar_length (b : shape t (.barrier t pc 5 416 w) m r)
    (pass : r.fails = false) : r.own.length = if w then 4 else 3 := by
  obtain ⟨u,eq⟩ := bar_record b pass
  rw [eq]
  cases w <;> rfl

theorem bar_wait {pc' : Nat} (b : shape t (.barrier t pc 5 416 w) m r)
    (pass : r.fails = false) (other : shape t (.barrier t pc' 5 416 w') n r) :
    w = w' := by
  have eq := (bar_length b pass).symm.trans (bar_length other pass)
  cases w <;> cases w' <;> simp at eq ⊢

private theorem gate_slot (h : Active D t) : (S.prog.env t).bar 5 = gate (block t) := by
  rw [bar_slot,h.launch]
  rfl

theorem bar_not_avoid (h : Active D t) (b : shape t (.barrier t pc 5 416 w) m r)
    (pass : r.fails = false) : ¬Avoid r := by
  intro av
  obtain ⟨u,eq⟩ := bar_record b pass
  have safe : ∀ s ∈ counted t 5 416 w u, ∀ y ∈ s, ∀ q ∈ y.fp, ¬Protected q := by
    intro s hs
    exact av.1 s (by rw [eq]; exact List.mem_append.mpr (.inr hs))
  have no := safe _ (.head _) _ (.head _) _ (.head _)
  exact no ⟨block t,.inr (.inr (gate_slot h))⟩

theorem bar_protected (h : Active D t) (b : shape t (.barrier t pc 5 416 w) m r)
    (hs : st ∈ r.own) (he : e ∈ st) (hl : l ∈ e.fp) (hp : Protected l) :
    l = gate (block t) := by
  obtain ⟨⟨u,rfl⟩,_⟩ := b
  have hit := (sync_hit (simple_counted u) hs he hl hp).2
  have here : ∀ s ∈ counted t 5 416 w u, ∀ y ∈ s, ∀ q ∈ y.fp, q = gate (block t) := by
    cases w <;> simp [counted,barEvs,Ev.fp,gate_slot h]
  exact here st hit e he l hl

theorem bar_handle (h : Active D t) (b : shape t (.barrier t pc 5 416 w) m r)
    (hs : st ∈ r.own) (he : e ∈ st) (hc : l ∈ sharedBytes c 288 4 ∨ l = Alloc.hand c) :
    l ∉ e.fp := by
  intro hit
  have eq := bar_protected h b hs he hit ⟨c,hc.imp_right Or.inl⟩
  rw [eq] at hc
  exact hc.elim (gate_bytes _ _) (by simp [gate,Alloc.hand])

/-! ## Allocation and the ordinary load -/

theorem alloc_unit (a : shape t (.alloc t) m r) : r.unit = [] := by
  obtain ⟨⟨u,p,_,rfl⟩,_⟩ := a
  unfold sync
  dsimp only
  split <;> rfl

theorem alloc_pass (a : shape t (.alloc t) m r)
    (hs : st ∈ r.own) (he : e ∈ st) (hl : l ∈ e.fp) (hp : Protected l) :
    r.fails = false := by
  obtain ⟨⟨u,p,_,rfl⟩,_⟩ := a
  exact (sync_hit (Alloc.grant_clean t m u p) hs he hl hp).1

theorem grant_gate (t : S.Thread) (m : Nat) (u : Told) (p : Pick) (c : Nat) :
    ∀ s ∈ Alloc.grant t m u p, ∀ y ∈ s, gate c ∉ y.fp := by
  have slot : gate c ≠ (S.prog.env t).meet full m := by simp [shuffle_slot,gate]
  have word : gate c ≠ Alloc.word (block t) := by simp [Alloc.word,gate]
  have hand : gate c ≠ Alloc.hand (block t) := by simp [Alloc.hand,gate]
  have cells (d : Nat) : gate c ∉ Alloc.cells d := by simp [Alloc.mem_cells,gate]
  unfold Alloc.grant
  dsimp only
  split_ifs <;> simp [Ev.fp,slot,word,hand,cells,gate_bytes]

theorem alloc_gate (a : shape t (.alloc t) m r)
    (hs : st ∈ r.own) (he : e ∈ st) (c : Nat) : gate c ∉ e.fp := by
  intro hit
  obtain ⟨⟨u,p,_,rfl⟩,_⟩ := a
  have hp : Protected (gate c) := ⟨c,.inr (.inr rfl)⟩
  have grant := (sync_hit (Alloc.grant_clean t m u p) hs he hit hp).2
  exact grant_gate t m u p c st grant e he hit

theorem handle_not_avoid (t : S.Thread) (v : Val) : ¬Avoid (handleRead t v) := by
  intro av
  have hit : (some 1,FA4Causal.sm (block t) 288) ∈ sharedBytes (block t) 288 4 :=
    mem_sharedBytes.mpr ⟨0,by decide,rfl⟩
  exact av.1 _ (.head _) _ (.head _) _ hit ⟨block t,.inl hit⟩

theorem handle_own (hs : st ∈ (handleRead t v).own) (he : e ∈ st) :
    e = .acc ⟨sharedBytes (block t) 288 4,.read .weak .ret v⟩ := by
  obtain rfl := List.mem_singleton.mp hs
  exact List.mem_singleton.mp he

theorem handle_gate (hs : st ∈ (handleRead t v).own) (he : e ∈ st)
    (c : Nat) : gate c ∉ e.fp := by
  rw [handle_own hs he]
  exact gate_bytes c (block t)

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.bar_pass
#print axioms Lachesis.Backward.Main.Handle.bar_wait
#print axioms Lachesis.Backward.Main.Handle.bar_not_avoid
#print axioms Lachesis.Backward.Main.Handle.bar_handle
#print axioms Lachesis.Backward.Main.Handle.alloc_gate
#print axioms Lachesis.Backward.Main.Handle.handle_not_avoid
