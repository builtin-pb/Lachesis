import Kernels.AllReduceSglOneFence.Order

/-! # Which bytes of the memories each action uses

A round of a sum uses one tile, 16 bytes at the same place in all eight workspaces (memories 0 to 7); a wait uses the block's word in one rank's words (8 to 15); a copy uses 32 bytes of its own rank's workspace, and of a tensor. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

/-- Bytes of a memory; and the word of rank `q` for block `c`. -/
def bytes (m off k : Nat) : List (Option Nat × Loc) := (List.range k).map fun i => (none, .heap m (off + i))
def cell (q c : Nat) : List (Option Nat × Loc) := bytes (8 + q) (128 * c + 4) 4

theorem mem_bytes {m off k n b : Nat} : ((none, .heap n b) : Option Nat × Loc) ∈ bytes m off k ↔ n = m ∧ off ≤ b ∧ b < off + k := by
  simp only [bytes, List.mem_map, List.mem_range, Prod.mk.injEq, true_and, Loc.heap.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨b - off, by omega, rfl, by omega⟩

namespace Hist
open Host (sender mode post base stop isSum Takes Arrives wordOf)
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

/-- An add to a word, a take from it or a look at it. -/
def IsWord (p t : S.Thread) (a k : Nat) (x : Ev (Option Nat × Loc)) : Prop := ∃ j < 2, Arrives t ∧
  ((∃ v, p = sender t j ∧ a = post t j ∧ k = 0 ∧ x = .acc ⟨wordOf t, .rmw (.strong (.relaxed, mode j) .sys) (.atom (.alu (.add 32)) [1] 4) none v⟩) ∨
  p = t ∧ Takes t ∧ ((∃ v, a = base j + 2 ∧ k = 0 ∧ x = .acc ⟨wordOf t, .rmw (.strong (.acquire, .relaxed) .sys) (.atom (.alu (.add 32)) [4294967288] 4) (some .ret) v⟩) ∨
    a = base j + 3 ∧ ((∃ v, k = 0 ∧ x = .acc ⟨wordOf t, .read (.strong .acquire .sys) (.test owed) v⟩) ∨ ∃ v, k = 1 ∧ x = .acc ⟨wordOf t, .read (.strong .acquire .sys) (.wait owed) v⟩)))

theorem _root_.Lachesis.AllReduceSglOneFence.Host.Takes.arrives (T : Takes t) : Arrives t := ⟨T.1, by rw [T.2]; omega⟩

theorem fp_slot {u : S.Thread} (he : h.At e t a k x) (eq : t.1 = u.1) (hx : x.fp = wordOf u) (A : Arrives u) : h.X.fp e = cell u.2.2 u.2.1 := by
  unfold wordOf word at hx
  rw [← congrArg Fin.val eq] at hx
  rw [fp_mem he hx, (memory_work h.toHost t.1 _ A.2).2.1]; rfl

theorem fp_word (he : h.At e t a k x) (hx : x.fp = wordOf t) (A : Arrives t) : h.X.fp e = cell t.2.2 t.2.1 := by
  rw [fp_mem he hx, (memory_work h.toHost t.1 _ A.2).2.1]; rfl

/-- The access at byte `b`, of those that split allocation `i` from `off` on into pieces of `w` bytes: a load, or a store. -/
def Loads (t : S.Thread) (i w off b : Nat) (v : Nat → Val) (x : Ev (Option Nat × Loc)) : Prop := x = .acc ⟨mem t.1 i w (off + (b - off) / w * w), .read .weak .ret (v ((b - off) / w))⟩
def Puts (t : S.Thread) (i w off b : Nat) (v : Nat → Nat) (x : Ev (Option Nat × Loc)) : Prop := x = .acc ⟨mem t.1 i w (off + (b - off) / w * w), .write .weak (v ((b - off) / w))⟩

/-- **What an action does at a byte of a memory**, where the thread's answers are `o`. -/
inductive Uses (H : Host S) (t : S.Thread) (o : Nat → Answer) (a k : Nat) (x : Ev (Option Nat × Loc)) (m b : Nat) : Prop
  | tile (i : Nat) : isSum t → i < H.rounds t → m < 8 → H.tile t i ≤ b → b < H.tile t i + 16 → k = 0 →
      (a = 400 + 2 * i ∧ Loads t (18 + m) 2 (H.tile t i) b (fun j => (o (400 + 2 * i)).1.own (8 * m + j)) x ∨
        a = 401 + 2 * i ∧ Puts t (18 + m) 4 (H.tile t i) b (fun j => bits (sums (o (400 + 2 * i))) (32 * j) 32) x) → Uses H t o a k x m b
  | word {u : S.Thread} : IsWord t u a k x → m = 8 + u.2.2 → 128 * u.2.1 + 4 ≤ b → b < 128 * u.2.1 + 8 → Uses H t o a k x m b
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
  have wd : x.fp = wordOf t → Arrives t → m = 8 + t.2.2 ∧ 128 * t.2.1 + 4 ≤ b ∧ b < 128 * t.2.1 + 8 := fun hf A => by
    rw [In, fp_word he hf A, cell, mem_bytes] at hl; omega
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
  | @arrive j u hk A eq =>
    rcases k with _ | k <;> simp [arrive, add, one] at hs
    subst st; simp at hx; subst x
    rw [In, fp_slot he ((congrArg Sigma.fst eq).trans (Host.sender_launch u j)) rfl A, cell, mem_bytes] at hl
    exact .word (u := u) ⟨_, hk, A, .inl ⟨_, eq, rfl, rfl, rfl⟩⟩ hl.1 hl.2.1 (by omega)
  | take hk T =>
    rcases k with _ | k <;> simp [take, add, one] at hs
    subst st; simp at hx; subst x
    have := wd rfl T.arrives
    exact .word (u := t) ⟨_, hk, T.arrives, .inr ⟨rfl, T, .inl ⟨_, rfl, rfl, rfl⟩⟩⟩ this.1 this.2.1 this.2.2
  | look hk T =>
    rcases k with _ | _ | k <;> simp [look] at hs <;> subst st <;> simp at hx <;> subst x <;> have := wd rfl T.arrives
    · exact .word (u := t) ⟨_, hk, T.arrives, .inr ⟨rfl, T, .inr ⟨rfl, .inl ⟨_, rfl, rfl⟩⟩⟩⟩ this.1 this.2.1 this.2.2
    · exact .word (u := t) ⟨_, hk, T.arrives, .inr ⟨rfl, T, .inr ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩⟩⟩ this.1 this.2.1 this.2.2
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
