import Kernels.MegaMoeEightGpus.Crew
import Kernels.MegaMoeEightGpus.Truth
import Kernels.MegaMoeEightGpus.Const
import Kernels.MegaMoeEightGpus.Once

/-! # Only a barrier's line touches a barrier's word, only the allocation the byte by which a pair hands its columns over, only the allocator's lines its word

`foot` says that a step touches nothing but what its surroundings name. A line that does not read a part of them has the same step where that part is another. -/

namespace Lachesis.MegaMoeEightGpus
open Front Warp

set_option maxHeartbeats 1000000

variable {k : Job} {C : Calls} {t : Thread k} {s z : TState Reg} {r : StepOut Loc}

/-- A step whose line runs alike in other surroundings is a step in them. -/
theorem valid_in {e e' : Env Reg Loc} (hc : e'.code = e.code) (hg : ∀ g : Guard Reg, g.eval e' s = g.eval e s) (hi : ∀ g i, e.code[s.pc]? = some (g, i) → ∀ told pick, i.step e' s told pick = i.step e s told pick) (hv : Valid e s r z) : Valid e' s r z := by
  unfold Valid at hv ⊢
  rw [hc]
  split at hv
  case h_2 => cases hv
  rename_i g i h
  obtain ⟨told, pick, hv⟩ := hv
  refine ⟨told, pick, ?_⟩
  unfold step at hv ⊢
  rw [hg, hi g i h]; exact hv

theorem closeBody_in {e e' : Env Reg Loc} (hw : TState.val e' s = TState.val e s) (b : LoopBody Reg) : ∀ ws, closeBody e' s ws b = closeBody e s ws b := by
  induction b with
  | nil => intro ws; rfl
  | cons x b ih => intro ws; obtain ⟨o, d, srcs⟩ := x; simp only [closeBody, hw, ih]
/-- The loops that wait read the surroundings by their registers and bytes alone. -/
theorem loops_in {e e' : Env Reg Loc} (hb : e'.bytes = e.bytes) (hw : TState.val (R := Reg) e' = TState.val e) {i : Instr Reg} (hi : (match i with | .waitLoop .. | .spin .. | .casSpin .. => true | _ => false) = true) {told : Told} {pick : Pick} : i.step e' s told pick = i.step e s told pick := by
  cases i <;> first | (cases hi; done) | simp only [Instr.step, Env.mbar, hb, hw, Cond.loop, closeBody_in (s := s) (congrFun hw s), iter, Exits, Guard.eval] <;> rfl

/-- What a window names: a variable's byte, a cell, an allocation's byte. -/
def data : Front.Loc → Bool | .byte .. | .cell .. | .heap .. => true | _ => false

theorem locate_data {w : Win} {al n : Nat} {l : Loc} (h : (env k t).locate w al n = some l) : ∃ p, l = k.own p ∧ data p = true := by
  rw [env_locate] at h
  obtain ⟨p, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨p, rfl, ?_⟩; clear h
  have vl : ∀ {V : Vars} {c' u : Nat} {sp : Space} {al x : Nat}, V.locate c' u sp al x = some p → data p = true := by
    intro V c' u sp al x h
    unfold Vars.locate at h
    obtain ⟨y, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h <;> cases h; rfl
  have hin : (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 w al n = some p → data p = true := by
    intro h
    by_cases hg : w = .generic
    · subst hg
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact vl h
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;> first
      | exact absurd rfl hg
      | exact vl h
      | (cases h; rfl)
  have halloc : k.ℓ.allocLoc al n = some p → data p = true := by
    intro h
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h; rfl
  change k.ℓ.locate k.g.d t.1 t.2 w al n = some p at hq
  simp only [KLaunch.locate] at hq
  split at hq
  all_goals first
    | exact hin hq
    | (split at hq
       · cases hq; exact hin ‹_›
       · exact halloc hq)

theorem peer_cell {p : Pair Loc} (hp : (env k t).pair = some p) {l l' : Loc} (h : p.peer l = some l') : ∃ c j x, l' = k.own (.cell c j x) := by
  rw [env_pair] at hp
  obtain ⟨p, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
  have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hq
  split at this <;> cases this
  dsimp only at h
  split at h
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    cases hl : l.2 <;> rw [hl] at hq <;> simp only [pairOf, reduceCtorEq, Option.map_eq_some_iff] at hq
    obtain ⟨_, -, rfl⟩ := hq; exact ⟨_, _, _, rfl⟩
  · cases h

theorem pair_hand {p : Pair Loc} (hp : (env k t).pair = some p) : p.hand = k.own (.hand (evenCta k.ℓ.clusters t.1)) := by
  rw [env_pair] at hp
  obtain ⟨p, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
  have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hq
  split at this <;> cases this; rfl

theorem alloc_at {l : Loc} (h : (env k t).alloc = some l) : ∃ c n, l = k.own (.alloc c n) := by
  rw [env_alloc] at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have : some (if k.g.d.paired then Front.Loc.alloc (evenCta k.ℓ.clusters t.1) 2 else .alloc t.1 1) = some p := hp
  cases this; split <;> exact ⟨_, _, rfl⟩

/-- The lines at a named barrier. -/
def barI : Instr Reg → Bool | .bar .. => true | _ => false
/-- No barrier's word. -/
def NB (k : Job) (l : Loc) : Prop := ∀ c b, l ≠ k.own (.bar c b)

/-- **A line that is no barrier's touches no barrier's word.** -/
theorem footB (h : Setup k C) (hb : barI (line s.pc).2 = false) (hv : Valid (env k t) s r z) : AllIn (NB k) r := by
  refine foot (ev := { env k t with bar := fun _ => k.own (.wg 0 0) }) ?_ (valid_in (e := env k t) rfl (fun g => by cases g <;> rfl) (fun g i hc told pick => ?_) hv)
  · constructor
    · intro w al n l h; obtain ⟨p, rfl, hd⟩ := locate_data (t := t) h; intro c b e; cases e; cases hd
    · intro f hf al n l h; obtain ⟨_, _, rfl⟩ := (env_multi t).1 f hf h; intro c b e; cases e
    · intro _ c b e; cases e
    · intro m c b e; change (env k t).round m = _ at e; rw [env_round] at e; cases e
    · intro m n c b e; change (env k t).meet m n = _ at e; rw [env_meet] at e; cases e
    · intro l h c b e; obtain ⟨_, _, rfl⟩ := alloc_at (t := t) h; cases e
    · intro l h c b e; change (env k t).wg = _ at h; rw [env_wg] at h; cases h; cases e
    · intro p h c b e; rw [pair_hand (t := t) h] at e; cases e
    · intro p h l l' h' c b e; obtain ⟨_, _, _, rfl⟩ := peer_cell (t := t) h h'; cases e
  · rw [(h.text t).at (List.getElem?_eq_some_iff.1 hc).1] at hc
    rw [Option.some.inj hc] at hb
    cases i
    case waitLoop | spin | casSpin => refine loops_in ?_ ?_ ?_ <;> rfl
    all_goals first | (cases hb; done) | rfl

namespace Hd
/-- The allocation. -/
def barI : Instr Reg → Bool | .alloc .. => true | _ => false
/-- No hand-over byte. -/
def NB (k : Job) (l : Loc) : Prop := ∀ c, l ≠ k.own (.hand c)

/-- **A line that is not the allocation touches no hand-over byte.** -/
theorem footB (h : Setup k C) (hb : barI (line s.pc).2 = false) (hv : Valid (env k t) s r z) : AllIn (NB k) r := by
  refine foot (ev := { env k t with pair := (env k t).pair.map fun p => { p with hand := k.own (.wg 0 0) } }) ?_ (valid_in (e := env k t) rfl (fun g => by cases g <;> rfl) (fun g i hc told pick => ?_) hv)
  · constructor
    · intro w al n l h; obtain ⟨p, rfl, hd⟩ := locate_data (t := t) h; intro c e; cases e; cases hd
    · intro f hf al n l h; obtain ⟨_, _, rfl⟩ := (env_multi t).1 f hf h; intro c e; cases e
    · intro m c e; change (env k t).bar m = _ at e; rw [env_bar] at e; cases e
    · intro m c e; change (env k t).round m = _ at e; rw [env_round] at e; cases e
    · intro m n c e; change (env k t).meet m n = _ at e; rw [env_meet] at e; cases e
    · intro l h c e; obtain ⟨_, _, rfl⟩ := alloc_at (t := t) h; cases e
    · intro l h c e; change (env k t).wg = _ at h; rw [env_wg] at h; cases h; cases e
    · intro p h c e; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; cases e
    · intro p h l l' h' c e; obtain ⟨p, hq, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨_, _, _, rfl⟩ := peer_cell (t := t) hq h'; cases e
  · rw [(h.text t).at (List.getElem?_eq_some_iff.1 hc).1] at hc
    rw [Option.some.inj hc] at hb
    generalize env k t = e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pr⟩ := e
    cases pr <;> cases i
    case none.waitLoop | none.spin | none.casSpin | some.waitLoop | some.spin | some.casSpin => refine loops_in ?_ ?_ ?_ <;> rfl
    all_goals first | (cases hb; done) | rfl
end Hd

namespace Al
/-- The allocation, the free, and what gives up allocating. -/
def barI : Instr Reg → Bool | .alloc .. | .dealloc .. | .relinquish => true | _ => false
/-- No allocator's word. -/
def NB (k : Job) (l : Loc) : Prop := ∀ c n, l ≠ k.own (.alloc c n)

/-- **Only the allocation and the free touch an allocator's word.** -/
theorem footB (h : Setup k C) (hb : barI (line s.pc).2 = false) (hv : Valid (env k t) s r z) : AllIn (NB k) r := by
  refine foot (ev := { env k t with alloc := none }) ?_ (valid_in (e := env k t) rfl (fun g => by cases g <;> rfl) (fun g i hc told pick => ?_) hv)
  · constructor
    · intro w al n l h; obtain ⟨p, rfl, hd⟩ := locate_data (t := t) h; intro c b e; cases e; cases hd
    · intro f hf al n l h; obtain ⟨_, _, rfl⟩ := (env_multi t).1 f hf h; intro c b e; cases e
    · intro m c b e; change (env k t).bar m = _ at e; rw [env_bar] at e; cases e
    · intro m c b e; change (env k t).round m = _ at e; rw [env_round] at e; cases e
    · intro m n c b e; change (env k t).meet m n = _ at e; rw [env_meet] at e; cases e
    · intro l h; cases h
    · intro l h c b e; change (env k t).wg = _ at h; rw [env_wg] at h; cases h; cases e
    · intro p h c b e; rw [pair_hand (t := t) h] at e; cases e
    · intro p h l l' h' c b e; obtain ⟨_, _, _, rfl⟩ := peer_cell (t := t) h h'; cases e
  · rw [(h.text t).at (List.getElem?_eq_some_iff.1 hc).1] at hc
    rw [Option.some.inj hc] at hb
    cases i
    case waitLoop | spin | casSpin => refine loops_in ?_ ?_ ?_ <;> rfl
    all_goals first | (cases hb; done) | rfl
end Al
end Lachesis.MegaMoeEightGpus
