import Kernels.GatedDelta.HostParts
import Kernels.GatedDelta.HostStep
import Kernels.GatedDelta.Sync
import Proofs.Kit.Rename

/-! # The two transfer nodes

The operand gives a workspace address. A node needs the encoded view
only to continue. Its first read and the implication from *any* valid
row count to its footprint hold independently of that check.
-/

namespace Lachesis.GatedDelta.Walk
open Front Flow

def readsView (k : KLaunch) (j : Fin 4) (n : Nat) (x : Told) : Prop :=
  ∃ v, x.unit 0 0 = .num v ∧ k.mapOf v = some (view k j n)

def loaded (k : KLaunch) (c : Nat) (j : Fin 4) (n h t u o : Nat) (w : MbWord) (x : Told) : Rec :=
  transferred (work k c j) (gl k (work k c j) 128) (tileGlobal k j n h t u)
    (tileShared c o (inside n t)) (tileShared c o (outside n t)) (some (mb c w.off)) 8192 x

def stored (k : KLaunch) (c n h t u o : Nat) (x : Told) : Rec :=
  transferred (work k c 3) (gl k (work k c 3) 128) (tileShared c o (inside n t))
    (tileGlobal k 3 n h t u) [] none (inside n t).length x

def loadBox (k : KLaunch) (c : Nat) (j : Fin 4) (n h t u o : Nat) (w : MbWord) (phase : Nat) : Action where
  tick := some (.arrive w phase (u+1))
  check x _ := readsView k j n x
  effect _ x _ r :=
    starts (work k c j) (gl k (work k c j) 128) x .bulkMb r ∧
    ∀ m ≤ T k, readsView k j m x → r = loaded k c j m h t u o w x

def storeBox (k : KLaunch) (c n h t u o : Nat) : Action where
  check x _ := readsView k 3 n x
  effect _ x _ r :=
    starts (work k c 3) (gl k (work k c 3) 128) x .bulkGroup r ∧
    ∀ m ≤ T k, readsView k 3 m x → r = stored k c m h t u o x

private theorem pair_src {α : Type} (I : List α) (A B : α → Nat) :
    ((I.map fun i => ((some (A i) : Option Nat), B i)).filterMap (·.1)) = I.map A := by
  induction I with
  | nil => rfl
  | cons a l ih => simp [ih]

variable {k : KLaunch} {d : KDecoded} {p : Thread k}
  {pc m steps : Nat} {b : Regs} {q : Tree} {w : MbWord} {phase : Nat}
  {j : Fin 4} {n h t u o : Nat} {dst src bar : Src Nat} {cs : List (Src Nat)} {xs : List Nat}

theorem loadTile (s : Setup k d)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some bar) none false))
    (hd : opd 0 b dst = some (adr o)) (hf : opd 0 b src = some (work k p.1 j))
    (hb : opd 0 b bar = some (adr w.off)) (hcs : vals 0 b cs = some xs)
    (hx : xs.map (toInt 32) = coords j h t u)
    (hh : h < 32) (hu : u < 2) (ho : o + 8192 ≤ smBytes) (hs : o % 1024 = 0)
    (hw : w.stage < w.channel.depth)
    (cont : Walk (env k d p) steps (pc+1) m b q) :
    Walk (env k d p) (steps+1) pc m b (.ask (loadBox k p.1 j n h t u o w phase) (fun _ _ => q)) := by
  have htxt := s.ofText p
  have hw' := MbWord.room hw
  have hr : ∀ a ∈ some (adr w.off), (env k d p).rank (adr o) = (env k d p).rank a := by
    intro a ea; cases ea
    rw [s.rank0 p (by omega), s.rank0 p (by omega)]
  have hwk := s.workspace_dynamic p j.isLt
  have hls := s.work_bytes p j.isLt
  apply issue htxt hp hc
  · intro z hz
    refine mapped_can (hz.kn.opd htxt hd) (hz.kn.opd htxt hf) ?_ (hz.kn.opds htxt hcs) (by decide)
      hr rfl hwk hls
    simp [hz.kn.opd htxt hb]
  intro z r z' x y hz hstep
  have hdst := hz.kn.opd htxt hd
  have hsrc := hz.kn.opd htxt hf
  have hcs' := hz.kn.opds htxt hcs
  have hbar : (some bar).mapM (z.val (env k d p)) = some (some (adr w.off)) := by
    simp [hz.kn.opd htxt hb]
  obtain ⟨head, rfl⟩ := mapped_head (sw := .sp .global) hdst hsrc rfl hwk hls hstep
  refine ⟨⟨head, ?_⟩, fun _ _ => ⟨hz.mt, cont _ hz.next⟩⟩
  rintro m hm ⟨v,hv,hv'⟩
  have hco : cs.mapM (fun c => (z.val (env k d p) c).map (toInt 32)) = some (coords j h t u) := by
    rw [Rename.mapM_map, hcs', Option.map_some, hx]
  have hmap : (env k d p).mapOf v = some (view k j m) := hv'
  have hc' := s.copies_in p (n := m) (a := work k p.1 j) hco hh hu ho hs
  have hfull := mapped_full (p := y) (ls := tileGlobal k j m h t u)
    (ld := tileShared p.1 o (inside m t)) (lf := tileShared p.1 o (outside m t))
    (lb := some (mb p.1 w.off)) (dw := .sp .shared) (sw := .sp .global)
    hdst hsrc hbar hcs' (by decide) hr rfl hwk hls hv hmap hc'
    (by rw [tile_real, pair_src, List.mapM_map]; exact s.tile_global p j t hm hh hu)
    (by rw [tile_real, List.mapM_map]; exact s.tile_shared p ho (fun _ hi => (List.mem_filter.1 hi).1))
    (by rw [tile_padding, List.mapM_map]; exact s.tile_shared p ho (fun _ hi => (List.mem_filter.1 hi).1))
    (by simp [s.word p (.inl rfl) hw'])
  rw [tile_length] at hfull
  exact (Prod.mk.inj (Option.some.inj (hstep.symm.trans hfull))).1

theorem storeTile (s : Setup k d)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false))
    (hd : opd 0 b dst = some (work k p.1 3)) (hf : opd 0 b src = some (adr o))
    (hcs : vals 0 b cs = some xs) (hx : xs.map (toInt 32) = coords 3 h t u)
    (hh : h < 32) (hu : u < 2) (ho : o + 8192 ≤ smBytes) (hs : o % 1024 = 0)
    (cont : Walk (env k d p) steps (pc+1) m b q) :
    Walk (env k d p) (steps+1) pc m b (.ask (storeBox k p.1 n h t u o) (fun _ _ => q)) := by
  have htxt := s.ofText p
  have hwk := s.workspace_dynamic p (j := 3) (by decide)
  have hls := s.work_bytes p (j := 3) (by decide)
  apply issue htxt hp hc
  · intro z hz
    exact mapped_can (b := none) (hz.kn.opd htxt hd) (hz.kn.opd htxt hf) rfl (hz.kn.opds htxt hcs)
      (by decide) (fun _ => nofun) rfl hwk hls
  intro z r z' x y hz hstep
  have hdst := hz.kn.opd htxt hd
  have hsrc := hz.kn.opd htxt hf
  have hcs' := hz.kn.opds htxt hcs
  obtain ⟨head, rfl⟩ := mapped_head (sw := .sp .shared) hdst hsrc rfl hwk hls hstep
  refine ⟨⟨head, ?_⟩, fun _ _ => ⟨hz.mt, cont _ hz.next⟩⟩
  rintro m hm ⟨v,hv,hv'⟩
  have hco : cs.mapM (fun c => (z.val (env k d p) c).map (toInt 32)) = some (coords 3 h t u) := by
    rw [Rename.mapM_map, hcs', Option.map_some, hx]
  have hmap : (env k d p).mapOf v = some (view k 3 m) := hv'
  have hc' := s.copies_out p (n := m) (a := work k p.1 3) hco hh hu ho hs
  let pairs := (inside m t).map (fun i => ((some (adr o + spot i.1 i.2.1 i.2.2) : Option Nat), gaddr k 3 h t u i))
  have pos : pairs.filter (·.1.isSome) = pairs := by
    apply List.filter_eq_self.2
    simp [pairs]
  have neg : pairs.filter (·.1.isNone) = [] := by
    apply List.filter_eq_nil_iff.2
    simp [pairs]
  have hfull := mapped_full (p := y) (ls := tileShared p.1 o (inside m t)) (ld := tileGlobal k 3 m h t u)
    (lf := []) (lb := none) (dw := .sp .global) (sw := .sp .shared)
    (bar := none) (b := none) hdst hsrc rfl hcs' (by decide) (fun _ => nofun) rfl hwk hls hv hmap hc'
    (by rw [pos, pair_src, List.mapM_map]; exact s.tile_shared p ho (fun _ hi => (List.mem_filter.1 hi).1))
    (by rw [pos, List.mapM_map]; exact s.tile_global p 3 t hm hh hu)
    (by rw [neg]; rfl) rfl
  rw [List.length_map] at hfull
  exact (Prod.mk.inj (Option.some.inj (hstep.symm.trans hfull))).1

end Lachesis.GatedDelta.Walk

#print axioms Lachesis.GatedDelta.Walk.loadTile
#print axioms Lachesis.GatedDelta.Walk.storeTile
