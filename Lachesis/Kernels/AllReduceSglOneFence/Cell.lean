import Kernels.AllReduceSglOneFence.Order

/-! # Which bytes of the memories each action uses

A round of a sum uses one tile, 16 bytes at the same place in all eight workspaces (memories 0 to 7); an arrival or a wait uses one of the two words of a rank (8 to 15); a copy uses 32 bytes of its own rank's workspace, and of a tensor. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

/-- Bytes of a memory; and word `c` of rank `q`. -/
def bytes (m off k : Nat) : List (Option Nat × Loc) := (List.range k).map fun i => (none, .heap m (off + i))
def cell (q c : Nat) : List (Option Nat × Loc) := bytes (8 + q) (128 * c + 4) 4

theorem mem_bytes {m off k n b : Nat} : ((none, .heap n b) : Option Nat × Loc) ∈ bytes m off k ↔ n = m ∧ off ≤ b ∧ b < off + k := by
  simp only [bytes, List.mem_map, List.mem_range, Prod.mk.injEq, true_and, Loc.heap.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨b - off, by omega, rfl, by omega⟩

namespace Hist
open Host (isSum Sends Looks)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' : h.E} {a b k n m : Nat} {x y : Ev (Option Nat × Loc)}

/-- The memory behind an allocation, or behind one of the multicast address's eight parts. -/
theorem memory_work (H : Host S) (κ : Fin S.launches.length) : ∀ q < 8, S.launches[κ].memory q = q ∧ S.launches[κ].memory (8 + q) = 8 + q ∧ S.launches[κ].memory (18 + q) = q :=
  fun _ hq => ⟨(H.alloc (H.maps_work hq)).2, (H.alloc (H.maps_word hq)).2, H.memory_multi hq⟩
theorem memory_in (H : Host S) (κ : Fin S.launches.length) : S.launches[κ].memory 16 = H.C.input (κ / 24) (κ % 8) := (H.alloc H.maps_in).2
theorem memory_out (H : Host S) (κ : Fin S.launches.length) : S.launches[κ].memory 17 = H.C.output (κ / 24) (κ % 8) := (H.alloc H.maps_out).2

theorem map_mem (t : S.Thread) (i w off : Nat) : (mem t.1 i w off).map (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte = bytes (S.launches[t.1].memory i) off w := by
  rw [mem, List.map_map, bytes]
  exact List.map_congr_left fun j _ => Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)

theorem fp_mem {i w off : Nat} (he : h.At e t a k x) (hx : x.fp = mem t.1 i w off) : h.X.fp e = bytes (S.launches[t.1].memory i) off w := by
  rw [fp_own he.ev, hx, map_mem]

/-- What a copy reads, and what it writes. -/
def from_ (H : Host S) (t : S.Thread) : Nat := if t.1.val % 24 / 8 = 0 then H.C.input (t.1 / 24) (t.1 % 8) else t.1 % 8
def to_ (H : Host S) (t : S.Thread) : Nat := if t.1.val % 24 / 8 = 0 then t.1 % 8 else H.C.output (t.1 / 24) (t.1 % 8)

theorem memory_source (H : Host S) (t : S.Thread) : S.launches[t.1].memory (Host.source t) = from_ H t := by
  unfold Host.source from_
  split
  · exact memory_in _ _
  · exact (memory_work H t.1 _ (by omega)).1
theorem memory_target (H : Host S) (t : S.Thread) : S.launches[t.1].memory (Host.target t) = to_ H t := by
  unfold Host.target to_
  split
  · exact (memory_work H t.1 _ (by omega)).1
  · exact memory_out _ _

/-- An add to word `c` of rank `q`, or a look at it. -/
def IsWord (t : S.Thread) (a k q c : Nat) (x : Ev (Option Nat × Loc)) : Prop :=
  (∃ ord v w, Sends t a q c ord v ∧ k = 0 ∧ x = .acc ⟨word t.1 q c, .rmw (.strong (.relaxed, ord) (reach c)) (.atom (.alu (.add 32)) [v] 4) none w⟩) ∨
  q = t.1.val % 8 ∧ ∃ θ, Looks t a c θ ∧ ((∃ w, k = 0 ∧ x = .acc ⟨word t.1 q c, .read (.strong .acquire (reach c)) (.test (short θ)) w⟩) ∨ ∃ w, k = 1 ∧ x = .acc ⟨word t.1 q c, .read (.strong .acquire (reach c)) (.wait (short θ)) w⟩)

theorem fp_word {q c : Nat} (he : h.At e t a k x) (hx : x.fp = word t.1 q c) (hq : q < 8) : h.X.fp e = cell q c := by
  rw [fp_mem he hx, (memory_work h.toHost t.1 _ hq).2.1]; rfl

/-- The access at byte `b`, of those that split allocation `i` from `off` on into pieces of `w` bytes: a load, or a store. -/
def Loads (t : S.Thread) (i w off b : Nat) (v : Nat → Val) (x : Ev (Option Nat × Loc)) : Prop := x = .acc ⟨mem t.1 i w (off + (b - off) / w * w), .read .weak .ret (v ((b - off) / w))⟩
def Puts (t : S.Thread) (i w off b : Nat) (v : Nat → Nat) (x : Ev (Option Nat × Loc)) : Prop := x = .acc ⟨mem t.1 i w (off + (b - off) / w * w), .write .weak (v ((b - off) / w))⟩

/-- **What an action does at a byte of a memory**, where the thread's answers are `o`. -/
inductive Uses (H : Host S) (t : S.Thread) (o : Nat → Answer) (a k : Nat) (x : Ev (Option Nat × Loc)) (m b : Nat) : Prop
  | tile (i : Nat) : isSum t → i < H.rounds t → m < 8 → H.tile t i ≤ b → b < H.tile t i + 16 → k = 0 →
      (a = H.ld t i ∧ Loads t (18 + m) 2 (H.tile t i) b (fun j => (o (H.ld t i)).1.own (8 * m + j)) x ∨
        a = H.st t i ∧ Puts t (18 + m) 4 (H.tile t i) b (fun j => bits (sums (o (H.ld t i))) (32 * j) 32) x) → Uses H t o a k x m b
  | word {q c : Nat} : IsWord t a k q c x → q < 8 → m = 8 + q → 128 * c + 4 ≤ b → b < 128 * c + 8 → Uses H t o a k x m b
  | copy : ¬isSum t → Host.number t < H.size t.1 / 32 → 32 * Host.number t ≤ b → b < 32 * Host.number t + 32 → k = 0 →
      (a = 12 ∧ m = from_ H t ∧ Loads t (Host.source t) 8 (32 * Host.number t) b (o 12).1.own x ∨
        a = 13 ∧ m = to_ H t ∧ Puts t (Host.target t) 8 (32 * Host.number t) b (fun j => ((o 12).1.own j).loaded 8 ((o 12).2.num j) % 2 ^ 64) x) → Uses H t o a k x m b

theorem gather_eq (κ off : Nat) (w : Answer) : gather κ off w = ⟨[(List.range 64).map fun n => .acc ⟨mem κ (18 + n / 8) 2 (off + n % 8 * 2), .read .weak .ret (w.1.own n)⟩], []⟩ := rfl
theorem scatter_eq (κ off v : Nat) : scatter κ off v = ⟨[(List.range 32).map fun n => .acc ⟨mem κ (18 + n / 4) 4 (off + n % 4 * 4), .write .weak (bits v (32 * (n % 4)) 32)⟩], []⟩ := rfl

theorem piece {off w j b : Nat} (h1 : off + j * w ≤ b) (h2 : b < off + j * w + w) : (b - off) / w = j := by
  rw [Nat.div_eq_iff (by omega)]; omega

theorem not_heap {κ : Nat} {l : Loc} (hl : ∀ i j, l ≠ .heap i j) : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte (some κ, l) ≠ (none, .heap m b) := by
  rw [Launches.byte_own hl]; simp

theorem At.uses (he : h.At e t a k x) (hl : h.X.In e (none, .heap m b)) : Uses h.toHost t (h.o t) a k x m b := by
  obtain ⟨r, m', st, hs, hx⟩ := he.script
  have hs' := List.mem_of_getElem? hs
  have no : x.fp = [] ∨ (∃ l : Loc, (∀ i j, l ≠ .heap i j) ∧ x.fp = [(some t.1.val, l)]) ∨ (∃ n w off, x.fp = par t.1 n w off) → False := by
    rw [In, fp_own he.ev] at hl
    rintro (e0 | ⟨l, hn, e0⟩ | ⟨n, w, off, e0⟩) <;> rw [e0] at hl
    · cases hl
    · exact not_heap hn (List.mem_singleton.1 hl).symm
    · obtain ⟨_, hl, e1⟩ := List.mem_map.1 hl
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl
      exact not_heap (by simp) e1
  have wd : ∀ {q c}, IsWord t a k q c x → x.fp = word t.1 q c → q < 8 → Uses h.toHost t (h.o t) a k x m b := fun {q c} w hf hq => by
    rw [In, fp_word he hf hq, cell, mem_bytes] at hl
    exact .word w hq hl.1 hl.2.1 (by omega)
  have hm : ∀ {i w off}, x.fp = mem t.1 i w off → m = S.launches[t.1].memory i ∧ off ≤ b ∧ b < off + w := fun hf => by
    rwa [In, fp_mem he hf, mem_bytes] at hl
  have mt : (S.prog.env t).meet full = fun n => (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) full n) := funext fun n => TopkMask.History.meet _ _ _
  have br : (S.prog.env t).bar 0 = (some t.1.val, .bar t.2.1.val 0) := TopkMask.History.bar _ _
  cases h.toHost.line t m' with
  | bar0 | bar1 =>
    exfalso; apply no
    unfold bar at hs'; split at hs' <;> simp [met, unmet, syncEvs, meetEv, barEvs] at hs' <;> casesm* _ ∨ _ <;> subst st <;> simp at hx <;> (try casesm* _ ∨ _) <;> subst x <;>
      simp only [Ev.fp, mt, br] <;> first | exact .inl trivial | exact .inr (.inl ⟨_, by simp, rfl⟩)
  | param =>
    simp [arg, one] at hs'; subst st; simp at hx; subst x
    exact (no (.inr (.inr ⟨_, _, _, rfl⟩))).elim
  | add d =>
    rcases k with _ | k <;> simp [add, one] at hs
    subst st; simp at hx; subst x
    exact wd (.inl ⟨_, _, _, d, rfl, rfl⟩) rfl d.isSum.2.1
  | look d =>
    rcases k with _ | _ | k <;> simp [look] at hs <;> subst st <;> simp at hx <;> subst x
    · exact wd (.inr ⟨rfl, _, d, .inl ⟨_, rfl, rfl⟩⟩) rfl (by omega)
    · exact wd (.inr ⟨rfl, _, d, .inr ⟨_, rfl, rfl⟩⟩) rfl (by omega)
  | @gather i s hi =>
    rcases k with _ | k <;> simp only [gather_eq, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hs
    subst st
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    have hn := List.mem_range.1 hn
    obtain ⟨e1, e2, e3⟩ := hm rfl
    rw [(memory_work h.toHost t.1 (n / 8) (by omega)).2.2] at e1
    refine .tile i s hi (by omega) (by omega) (by omega) rfl (.inl ⟨rfl, ?_⟩)
    unfold Loads
    rw [piece e2 e3, e1]; beta_reduce; rw [Nat.div_add_mod]
  | @scatter i s hi =>
    rcases k with _ | k <;> simp only [scatter_eq, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hs
    subst st
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    have hn := List.mem_range.1 hn
    obtain ⟨e1, e2, e3⟩ := hm rfl
    rw [(memory_work h.toHost t.1 (n / 4) (by omega)).2.2] at e1
    refine .tile i s hi (by omega) (by omega) (by omega) rfl (.inr ⟨rfl, ?_⟩)
    unfold Puts
    rw [piece e2 e3, e1]
  | fetch s hn =>
    rcases k with _ | k <;> simp only [fetch, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hs
    subst st
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj := List.mem_range.1 hj
    obtain ⟨e1, e2, e3⟩ := hm rfl
    refine .copy s hn (by omega) (by omega) rfl (.inl ⟨rfl, e1.trans (memory_source _ t), by unfold Loads; rw [piece e2 e3]⟩)
  | put s hn =>
    rcases k with _ | k <;> simp only [put, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hs
    subst st
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj := List.mem_range.1 hj
    obtain ⟨e1, e2, e3⟩ := hm rfl
    refine .copy s hn (by omega) (by omega) rfl (.inr ⟨rfl, e1.trans (memory_target _ t), by unfold Puts; rw [piece e2 e3]⟩)
  | _ =>
    simp [one, letGo] at hs'; subst st; simp at hx; subst x
    exact (no (.inl rfl)).elim

end Hist
end Lachesis.AllReduceSglOneFence
