import Kernels.GatedDelta.HeapMap
import Kernels.GatedDelta.WordsRest
import Kernels.GatedDelta.HostSlots

/-! # The host's memory is used well

The inputs are only read. A row of a state is loaded and stored by one
thread. The maps are read between their edits. The lanes of warp 11 all
store the same tiles, so that these are used well if the lanes send the
same numbers (`Alike`): this rests on the block's own buffer. -/

namespace Lachesis.GatedDelta
open Front Flow Warp Exec

variable {k : KLaunch} {d : KDecoded}

/-- Two stores of a byte of the output leave one number. -/
def Alike (H : History k d) : Prop := ∀ {e e' : H.E} {l : Loc}, Belongs k .out l → ¬H.X.IsInit e → ¬H.X.IsInit e' → H.X.Writes e → H.X.Writes e' → H.X.In e l → H.X.In e' l →
  ∃ n, H.X.wv e = .num n ∧ H.X.wv e' = .num n

theorem Setup.written_byte (s : Setup k d) {q n j : Nat} {l : Loc} (hw : k.Written q n) (h4 : 4 ∣ n) (hj : j < n) (hl : k.allocLoc 1 (q + j) = some l) : ∃ v, k.init d l = .num v :=
  ⟨_, KLaunch.Holds.init s.admits (s.wordHolds hw (p := q + 4*(j/4)) (by omega) (by omega)) (j := j%4) (by omega) (by rw [← hl]; congr 1; omega)⟩

theorem heap_init (k : KLaunch) (d : KDecoded) (n o : Nat) : (k.init d (.heap n o)).obj = false := by
  simp only [KLaunch.init, Loc.init]
  split <;> rfl

namespace Paths
variable {P : Paths k d} {H : History k d} {h : ∀ t, P.Halt H t} {bs bt : Nat → Nat → List Beat}

theorem Uses.touches {t : Thread k} {i : Nat} {e : H.E} (u : Uses H t i e) {l : Loc} (hl : H.X.In e l) : ∃ x, Belongs k x l ∧ (x ∈ [Arr.out, .pool, .work] ∨ ¬H.X.Writes e) := by
  cases u with
  | own ev is host =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨x, h1, h2⟩ := host.array H.setup hl
    exact ⟨x, h1, h2.imp_right fun h => by simp [Exec.Writes, Exec.acc?, ev, h]⟩
  | unit ev _ is host =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨x, h1, h2⟩ := host.array H.setup hl
    exact ⟨x, h1, h2.imp_right fun h => by simp [Exec.Writes, Exec.acc?, ev, h]⟩

namespace Ledger
variable (L : Ledger h bs) {l : Loc}

include L in
theorem host (kept : P.Kept bt) (all : ∀ t i, H.Here t i) {e : H.E} {n o : Nat} (hi : ¬H.X.IsInit e) (hl : H.X.In e (.heap n o)) : ∃ t i, Uses H t i e := by
  rcases L.place kept all hl hi with c | ⟨-, u⟩ | ⟨⟨_, _, _, c⟩, -⟩ | ⟨t, ⟨_, c⟩ | ⟨_, c⟩ | c | c | c | ⟨_, -, c⟩⟩
  · exact c.elim
  · exact u
  · cases c
  · cases c
  · cases c
  · cases c
  · cases c
  · obtain ⟨_, -, c⟩ := List.mem_map.1 c; cases c
  · obtain ⟨_, _, c⟩ := mb_mem.1 c; cases c

include L in
/-- A byte of the host is used well if its accesses are in order, each write of it leaves a number, and each read of it
finds one. -/
theorem protect (kept : P.Kept bt) (he : (k.prog d).Executes H.runs H.X) (heap : ∃ n o, l = .heap n o)
    (order : ∀ {a b}, a ≠ b → H.X.Writes a → H.X.IsMemOp b → ¬H.X.IsInit a → ¬H.X.IsInit b → H.X.In a l → H.X.In b l → H.X.Cause a b ∨ H.X.Cause b a ∨ H.X.SameWrite a b)
    (num : ∀ {a}, ¬H.X.IsInit a → H.X.Writes a → H.X.In a l → ∃ n, H.X.wv a = .num n)
    (cover : ∀ {r}, ¬H.X.IsInit r → H.X.Reads r → H.X.In r l → (∃ n, k.init d l = .num n) ∨ ∃ x, H.X.Writes x ∧ ¬H.X.IsInit x ∧ H.X.In x l ∧ x ≠ r ∧ H.X.Cause x r) :
    H.X.Protected l ((k.prog d).Complete H.runs) := by
  have space : H.X.space l = .global := by obtain ⟨_, _, rfl⟩ := heap; rw [H.graph.space]; rfl
  have plain {a} (fed : H.X.Fed) (hi : ¬H.X.IsInit a) (hl : H.X.In a l) : H.X.Data a := by
    obtain ⟨_, _, rfl⟩ := heap
    rcases L.place kept (.all he) hl hi with c | ⟨-, t, i, u⟩ | ⟨⟨_, _, _, c⟩, -⟩ | ⟨t, ⟨_, c⟩ | ⟨_, c⟩ | c | c | c | ⟨_, -, c⟩⟩
    · exact c.elim
    · cases u with
      | own ev is => exact (mild_own fed ev is).1
      | unit ev _ is => exact (L.mild_unit kept (.all he) fed ev is).1
    · cases c
    · cases c
    · cases c
    · cases c
    · cases c
    · obtain ⟨_, -, c⟩ := List.mem_map.1 c; cases c
    · obtain ⟨_, _, c⟩ := mb_mem.1 c; cases c
  have start {w} (hi : H.X.IsInit w) (hl : H.X.In w l) : H.X.wv w = k.init d l := by
    obtain ⟨l', v, hv⟩ := hi
    simp only [Exec.In, Exec.fp, hv, List.mem_singleton] at hl
    subst hl
    rw [Exec.wv, hv]; exact he.initial_value hv
  refine ⟨fun ne hw hm hi hi' hl hl' _ => .inr (order ne hw hm hi hi' hl hl'), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r w hr hi _ hl hw hl'
    by_cases h : H.X.IsInit w
    · rcases cover hi hr hl with ⟨n, hn⟩ | ⟨x, hx, hxi, hxl, hne, hc⟩
      · exact .inl ⟨n, (start h hl').trans hn⟩
      · exact .inr (.inr ⟨x, hx, hxl, H.ok.wf.co_init _ _ h hx ⟨l, hl', hxl⟩ (by rintro rfl; exact hxi h), hne, hc⟩)
    · exact .inl (num h hw hl')
  · intro fed e hi _ hl op hop
    obtain ⟨ho, _, hd⟩ := plain fed hi hl
    exact hd op hop fun hr => fed.value H.ok hr ho
  · intro a b hc _ ho hw hi' hl hl'
    by_cases hi : H.X.IsInit a
    · rw [start hi hl] at ho
      obtain ⟨_, _, rfl⟩ := heap
      rw [heap_init] at ho; cases ho
    · obtain ⟨_, hv⟩ := num hi (H.ok.wf.co_wf _ _ hc).1 hl
      rw [hv] at ho; cases ho
  · intro fed e hi _ hl hs; exact ((plain fed hi hl).2.1 hs).elim
  · intro _ e hr; rw [Exec.Remote, space] at hr; rcases hr.2.2.1 with c | c <;> cases c
  · intro _ _ a hw hi hl _
    obtain ⟨_, hv⟩ := num hi hw hl
    rw [hv]; rfl

end Ledger

section uses
variable {e e' : H.E} {l : Loc} {c : Fin k.nctas} {q : Fin 4}

/-- What a thread does to a byte of the pool: its own row, in a task of its block. -/
theorem Uses.row {t : Thread k} {i : Nat} (u : Uses H t i e) (hl : H.X.In e l) (hx : Belongs k .pool l) :
    ∃ p a j f, H.X.ev e = .own t (t, i) p (.acc a) ∧ mild a.op = true ∧ l ∈ a.fp ∧ (4 ≤ wp t ∧ wp t < 8) ∧ j < tasks k t.1 ∧ f < 64 ∧
      l ∈ gl k (stateAt k (writeSlot k (seqNo k t.1 j)) (headNo k t.1 j) (t.2 - 128) (2*f)) 8 ∧ (a.op.writes = false → readSlot k (seqNo k t.1 j) ≠ 0xffffffff) := by
  have s := H.setup
  have key {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} {fp : List Loc} (h : Host t op fp) (hl : l ∈ fp) : p = .thread ∧ (4 ≤ wp t ∧ wp t < 8) ∧ ∃ j f, j < tasks k t.1 ∧ f < 64 ∧
      l ∈ gl k (stateAt k (writeSlot k (seqNo k t.1 j)) (headNo k t.1 j) (t.2 - 128) (2*f)) 8 ∧ (op.writes = false → readSlot k (seqNo k t.1 j) ≠ 0xffffffff) := by
    cases h with
    | input _ hx' hf => cases s.same_array hx (hf l hl) (by decide); exact (hx' (by decide)).elim
    | state hp hw hi hq hs hf => exact ⟨hp, hw, _, _, hi, hq, by rw [hf, s.row_slot hi hs] at hl; exact hl, fun h => hs.elim (·.2) fun h' => by rw [h] at h'; cases h'.1⟩
    | @edit q _ _ hf => cases s.same_array hx (s.work_byte t.1.isLt q.isLt (hf l hl)) (by decide)
    | @box q _ _ hf => cases s.same_array hx (s.work_byte t.1.isLt q.isLt (hf ▸ hl)) (by decide)
    | tile _ _ hi hu hf _ => rw [hf] at hl; cases s.same_array hx (s.tile_within (j := 3) (s.start_le (s.seq_lt t.1.isLt hi)) (head_lt ..) hu hl) (by decide)
  cases u with
  | own ev is host =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨-, hw, j, f, hj, hf, h1, h2⟩ := key host hl
    exact ⟨_, _, j, f, ev, is, hl, hw, hj, hf, h1, h2⟩
  | unit ev _ is host =>
    rw [Exec.In, Exec.fp, ev] at hl
    cases (key host hl).1

/-- In the workspace a block uses its own maps. -/
theorem Uses.box {t : Thread k} {i : Nat} (u : Uses H t i e) (hl : H.X.In e l) (hx : Belongs k .work l) : ∃ q : Fin 4, l ∈ gl k (work k t.1 q) 128 := by
  have s := H.setup
  have key {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} {fp : List Loc} (h : Host t op fp) (hl : l ∈ fp) : ∃ q : Fin 4, l ∈ gl k (work k t.1 q) 128 := by
    cases h with
    | input _ hx' hf => cases s.same_array hx (hf l hl) (by decide); exact (hx' (by decide)).elim
    | state _ hw hi hq hs hf =>
      rw [hf, s.row_slot hi hs] at hl
      cases s.same_array hx (s.pool_byte (s.seq_lt t.1.isLt hi) (head_lt ..) (by have := t.2.isLt; have := s.nthreads; unfold wp at hw; omega) hq hl) (by decide)
    | edit _ _ hf => exact ⟨_, hf l hl⟩
    | box _ _ hf => exact ⟨_, hf ▸ hl⟩
    | tile _ _ hi hu hf _ => rw [hf] at hl; cases s.same_array hx (s.tile_within (j := 3) (s.start_le (s.seq_lt t.1.isLt hi)) (head_lt ..) hu hl) (by decide)
  cases u with
  | own ev is host | unit ev _ is host => rw [Exec.In, Exec.fp, ev] at hl; exact key host hl

/-- What a block does to a byte of a map: its leader's edits and the copies' reads. -/
theorem Uses.map {t : Thread k} {i : Nat} (u : Uses H t i e) (hi : ¬H.X.IsInit e) (hl : H.X.In e l) (hq : l ∈ gl k (work k c q) 128) :
    (∃ L i, L.1 = c ∧ H.Edited L q i e) ∨ ¬H.X.Writes e ∧ ∃ L : Thread k, L.1 = c ∧ leads k L ∧ (wp L = if q = 3 then 11 else 9) ∧ ∃ n, H.Past L n ∧
      (∀ e < 16, ∃ j < n, H.Seeds L q j ∧ seedOff (H.st L j).pc ≤ e ∧ e < seedOff (H.st L j).pc + 4) ∧
      (∀ j < n, ∀ x, H.Edited L q j x → x ≠ e ∧ H.X.Cause x e) ∧ ∀ j, n ≤ j → ∀ x, H.Edited L q j x → H.X.Cause e x := by
  have s := H.setup
  have hx := s.work_byte c.isLt q.isLt hq
  by_cases hw : H.X.Writes e
  · refine .inl ?_
    rcases History.map_writer hw hl hq with h | ⟨L, hc, i, hs, h⟩ | ⟨t, i, h⟩
    · exact (hi h).elim
    · exact ⟨L, i, hc, hs, h⟩
    · cases s.same_array hx ((History.copies_edits H e).1 t i l h) (by decide)
  · refine .inr ⟨hw, ?_⟩
    have key {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} {fp : List Loc} (h : Host t op fp) (hl : l ∈ fp) (hn : op.writes = false) : t.1 = c ∧ boxed op = some (work k t.1 q) ∧ (wp t = if q = 3 then 11 else 9) ∧ fp = gl k (work k t.1 q) 128 := by
      cases h with
      | input _ hx' hf => cases s.same_array hx (hf l hl) (by decide); exact (hx' (by decide)).elim
      | state _ hw hi hq hs hf =>
        rw [hf, s.row_slot hi hs] at hl
        cases s.same_array hx (s.pool_byte (s.seq_lt t.1.isLt hi) (head_lt ..) (by have := t.2.isLt; have := s.nthreads; unfold wp at hw; omega) hq hl) (by decide)
      | edit h => rw [hn] at h; cases h
      | @box q' h hw hf =>
        obtain ⟨y, hy, h1⟩ := mem_gl hq
        obtain ⟨y', hy', h2⟩ := mem_gl (hf ▸ hl)
        have := KLaunch.allocLoc_inj h1 h2
        obtain ⟨e1, e2, -⟩ := work_inj (k := k) q.isLt q'.isLt hy hy' this
        obtain rfl := Fin.ext e2
        exact ⟨(Fin.ext e1).symm, h, hw, hf⟩
      | tile h => rw [hn] at h; cases h.1
    cases u with
    | own ev is host =>
      rw [Exec.In, Exec.fp, ev] at hl
      obtain ⟨-, h, -⟩ := key host hl (by simpa [Exec.Writes, Exec.acc?, ev] using hw)
      cases (boxed_is h).1
    | unit ev from_ is host =>
      rw [Exec.In, Exec.fp, ev] at hl
      obtain ⟨rfl, h, w, hf⟩ := key host hl (by simpa [Exec.Writes, Exec.acc?, ev] using hw)
      obtain ⟨L, h1, h2, h3, n, -, h4, h5, h6, h7⟩ := History.box_round ev from_ h hf
      exact ⟨L, h1, h3, h2.trans w, n, h4, h5, fun j hj x ⟨a, p, z, b⟩ => h6 j hj a x p z b, fun j hj x ⟨a, p, z, b⟩ => h7 j hj a x p z b⟩

/-- What a warp does to a byte of the output: it stores tiles. -/
theorem Uses.tile {t : Thread k} {i : Nat} (u : Uses H t i e) (hl : H.X.In e l) (hx : Belongs k .out l) :
    H.X.WriteOnly e ∧ wp t = 11 ∧ ∃ b h r u, b < B k ∧ h < 32 ∧ u < 2 ∧ H.X.fp e = tileGlobal k 3 (start k (b + 1)) h (start k b + 64*r) u := by
  have s := H.setup
  have key {R : Type} {p : Perf} {op : _root_.Lachesis.Op R p} {fp : List Loc} (h : Host t op fp) (hl : l ∈ fp) : (op.writes = true ∧ op.reads = false) ∧ wp t = 11 ∧
      ∃ b h r u, b < B k ∧ h < 32 ∧ u < 2 ∧ fp = tileGlobal k 3 (start k (b + 1)) h (start k b + 64*r) u := by
    cases h with
    | input _ hx' hf => cases s.same_array hx (hf l hl) (by decide); exact (hx' (by decide)).elim
    | state _ hw hi hq hs hf =>
      rw [hf, s.row_slot hi hs] at hl
      cases s.same_array hx (s.pool_byte (s.seq_lt t.1.isLt hi) (head_lt ..) (by have := t.2.isLt; have := s.nthreads; unfold wp at hw; omega) hq hl) (by decide)
    | @edit q _ _ hf => cases s.same_array hx (s.work_byte t.1.isLt q.isLt (hf l hl)) (by decide)
    | @box q _ _ hf => cases s.same_array hx (s.work_byte t.1.isLt q.isLt (hf ▸ hl)) (by decide)
    | tile h hw hi hu hf _ => exact ⟨h, hw, _, _, _, _, s.seq_lt t.1.isLt hi, head_lt .., hu, hf⟩
  cases u with
  | own ev is host =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨h, h'⟩ := key host hl
    exact ⟨by simp [Exec.WriteOnly, Exec.Writes, Exec.Reads, Exec.acc?, ev, h], by rw [Exec.fp, ev]; exact h'⟩
  | unit ev _ is host =>
    rw [Exec.In, Exec.fp, ev] at hl
    obtain ⟨h, h'⟩ := key host hl
    exact ⟨by simp [Exec.WriteOnly, Exec.Writes, Exec.Reads, Exec.acc?, ev, h], by rw [Exec.fp, ev]; exact h'⟩

end uses

/-- The seeds and edits of one map are its leader's. -/
theorem edited_lane {L L' : Thread k} {q : Fin 4} {i : Nat} {e : H.E} (h : H.Edited L q i e) (hc : L'.1 = L.1) (hl : leads k L') (hw : wp L' = if q = 3 then 11 else 9) : L' = L :=
  History.leads_eq hc (hw.trans h.leads.2.symm) hl h.leads.1

/-- An edit has a seed before it at each of its bytes. -/
theorem edit_seeded {L : Thread k} {q : Fin 4} {i : Nat} {e : H.E} {l : Loc} (h : H.Edited L q i e) (hr : H.X.Reads e) (hl : l ∈ gl k (work k L.1 q) 128) : ∃ j x, H.Edited L q j x ∧ H.X.In x l ∧ x ≠ e ∧ H.X.Cause x e := by
  have h0 := h
  obtain ⟨g, ⟨a, ev⟩, -⟩ := h.acc
  obtain ⟨lead, w⟩ := h.leads
  obtain ⟨hs, -⟩ := h
  have past := H.past_of ev
  rcases hs with hs | hs
  · obtain ⟨n, hn⟩ := History.store_op (List.mem_append_right _ hs.1) ev
    simp [Exec.Reads, Exec.acc?, ev, hn, _root_.Lachesis.Op.reads] at hr
  · have hlt := (H.st_tape L).lt H.setup (List.getElem?_eq_getElem hs.2.2)
    have all : ∀ e < 16, ∃ j < i, H.Seeds L q j ∧ seedOff (H.st L j).pc ≤ e ∧ e < seedOff (H.st L j).pc + 4 := by
      by_cases hq : q = 3
      · subst hq
        have := (History.lines3 hs.2.1).2 hs.1
        exact History.out_all lead hs.2.2.le past hlt (by rw [inS_iff]; simp; omega)
      · rw [ite_eq_right hq] at w
        have := (History.lines9 hq hs.2.1).2 hs.1
        exact History.load_seeded lead hs.2.2.le past (H.load_well w past) hlt (by rw [inS_iff]; simp; omega) hq
    obtain ⟨j, hj, -, x, hx, hxl⟩ := History.seeded_byte past all hl
    obtain ⟨g', ⟨a', ev'⟩, -⟩ := hx.acc
    refine ⟨j, x, hx, hxl, ?_, History.global_cause ev' ev hj g' g⟩
    rintro rfl
    rw [ev] at ev'; cases ev'; omega

/-- **The host's bytes are used well**, if the lanes that store the output send the same numbers. -/
theorem heap_protected (s : Setup k d) (hc : ∀ H : History k d, (walks s).toPaths.Checked H) (H : History k d) (he : (k.prog d).Executes H.runs H.X) (alike : Alike H)
    {e : H.E} {n o : Nat} (hi : ¬H.X.IsInit e) (hl : H.X.In e (.heap n o)) : H.X.Protected (.heap n o) ((k.prog d).Complete H.runs) := by
  obtain ⟨hh, -⟩ := Paths.Checked.halts (hc H) he
  obtain ⟨L⟩ := Paths.Halt.ledger hh (walks_kept s).root
  have kept := walks_kept s
  have all := fun t i => History.Here.all he t i
  have use {x : H.E} (hi : ¬H.X.IsInit x) (hl : H.X.In x (.heap n o)) : ∃ t i, Uses H t i x := L.host kept all hi hl
  have space : H.X.space (.heap n o) = .global := by rw [H.graph.space]; rfl
  have go := L.protect kept he ⟨n, o, rfl⟩
  obtain ⟨t, i, u⟩ := use hi hl
  obtain ⟨x, hx, -⟩ := u.touches hl
  by_cases hm : x ∈ [Arr.out, .pool, .work]
  swap
  · have no {a : H.E} (hi : ¬H.X.IsInit a) (hw : H.X.Writes a) (hl : H.X.In a (.heap n o)) : False := by
      obtain ⟨j, hj, h⟩ := hx; exact History.inputs H hw hi hl space x hm j hj h
    refine go (fun _ hw _ hi _ hl _ => (no hi hw hl).elim) (fun hi hw hl => (no hi hw hl).elim) fun _ _ _ => .inl ?_
    obtain ⟨j, hj, h⟩ := hx
    exact s.written_byte (s.host.written x hm) (by cases x <;> simp [Arr.size] at hm ⊢ <;> omega) hj h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · refine go (fun {a b} _ _ _ ha hb hla hlb => ?_) (fun ha hw hla => (alike hx ha ha hw hw hla hla).imp fun _ h => h.1) fun {r} hr hrd hlr => ?_
    · obtain ⟨_, _, ua⟩ := use ha hla
      obtain ⟨_, _, ub⟩ := use hb hlb
      obtain ⟨wa, -, b1, h1, r1, u1, p1, p2, p3, fa⟩ := ua.tile hla hx
      obtain ⟨wb, -, b2, h2, r2, u2, q1, q2, q3, fb⟩ := ub.tile hlb hx
      rw [Exec.In, fa] at hla
      rw [Exec.In, fb] at hlb
      obtain ⟨rfl, rfl, rfl, rfl⟩ := s.out_overlap p1 p2 p3 q1 q2 q3 hla hlb
      obtain ⟨m, h1, h2⟩ := alike hx ha hb wa.1 wb.1 (by rw [Exec.In, fa]; exact hla) (by rw [Exec.In, fb]; exact hla)
      exact .inr (.inr ⟨wa, wb, fa.trans fb.symm, h1.trans h2.symm, by rw [h1]⟩)
    · obtain ⟨_, _, ur⟩ := use hr hlr
      exact ((ur.tile hlr hx).1.2 hrd).elim
  · have stores {t : Thread k} {i p : Nat} {a : Access Loc Empty .thread} {x : H.E} (ev : H.X.ev x = .own t (t, i) p (.acc a)) (hw : H.X.Writes x) (hl : H.X.In x (.heap n o)) : (H.st t i).pc ∈ storeLines ++ seedLines :=
      (History.stores_or ev hw hl space).resolve_right fun ⟨q, h⟩ => by cases s.same_array hx (s.work_byte t.1.isLt q.isLt h) (by decide)
    refine go (fun {a b} ne hw _ ha hb hla hlb => ?_) (fun {a} ha hw hla => ?_) fun {r} hr hrd hlr => .inl ?_
    · obtain ⟨t, i, ua⟩ := use ha hla
      obtain ⟨t', i', ub⟩ := use hb hlb
      obtain ⟨p, x, j, f, ev, ma, la, w, hj, hf, m, -⟩ := ua.row hla hx
      obtain ⟨p', x', j', f', ev', mb, lb, w', hj', hf', m', -⟩ := ub.row hlb hx
      have := t.2.isLt; have := t'.2.isLt; have := s.nthreads
      obtain ⟨e1, e2, e3, -⟩ := s.pair_inj (s.seq_lt t.1.isLt hj) (head_lt ..) (by unfold wp at w; omega) hf (s.seq_lt t'.1.isLt hj') (head_lt ..) (by unfold wp at w'; omega) hf' m m'
      obtain ⟨e4, -⟩ := s.task_inj t.1.isLt t'.1.isLt (i := j) (i' := j') (by unfold seqNo at e1; unfold headNo at e2; omega)
      obtain rfl : t = t' := Prod.ext (Fin.ext e4) (Fin.ext (by unfold wp at w w'; omega))
      have gen {x : H.E} {i p : Nat} {a : Access Loc Empty .thread} (ev : H.X.ev x = .own t (t, i) p (.acc a)) (m : mild a.op = true) : H.X.proxy x = .generic := by
        obtain ⟨_, op⟩ := a
        cases op <;> first | cases m | simp [Exec.proxy, ev]
      rcases lt_trichotomy i i' with lt | rfl | lt
      · exact .inl (History.global_cause ev ev' lt (gen ev ma) (gen ev' mb))
      · exact (ne (History.store_same (stores ev hw hla) ev ev' la lb)).elim
      · exact .inr (.inl (History.global_cause ev' ev lt (gen ev' mb) (gen ev ma)))
    · obtain ⟨t, i, ua⟩ := use ha hla
      obtain ⟨p, x, j, f, ev, -⟩ := ua.row hla hx
      obtain ⟨v, hv⟩ := History.store_op (stores ev hw hla) ev
      exact ⟨v, by simp [Exec.wv, Exec.acc?, ev, hv, Op.mapR]⟩
    · obtain ⟨t, i, ur⟩ := use hr hlr
      obtain ⟨p, x, j, f, ev, -, -, w, hj, hf, m, h⟩ := ur.row hlr hx
      have rd := h (by
        by_contra hw
        have hw : H.X.Writes r := by simpa [Exec.Writes, Exec.acc?, ev] using hw
        obtain ⟨v, hv⟩ := History.store_op (stores ev hw hlr) ev
        simp [Exec.Reads, Exec.acc?, ev, hv, _root_.Lachesis.Op.reads] at hrd)
      have hb := s.seq_lt t.1.isLt hj
      obtain ⟨y, hy, m⟩ := mem_gl m
      rw [← (s.host.indices _ hb).2.2.resolve_left rd] at m
      have := t.2.isLt; have := s.nthreads
      have := head_lt k t.1 j
      have := state_offset (k := k) (slot := readSlot k (seqNo k t.1 j)) this (e := t.2 - 128) (by unfold wp at w; omega) (d := 2*f+1) (by omega)
      refine s.written_byte (s.host.resumed _ hb rd) (by decide) (j := stateAt k (readSlot k (seqNo k t.1 j)) (headNo k t.1 j) (t.2 - 128) (2*f) + y - state k (readSlot k (seqNo k t.1 j))) ?_ (by rw [← m]; congr 1; unfold stateAt; omega)
      unfold stateAt at this ⊢; omega
  · obtain ⟨c, q, hq⟩ : ∃ (c : Fin k.nctas) (q : Fin 4), .heap n o ∈ gl k (work k c q) 128 := ⟨t.1, u.box hl hx⟩
    refine go (fun {a b} ne hw _ ha hb hla hlb => ?_) (fun {a} ha hw hla => ?_) fun {r} hr hrd hlr => .inr ?_
    · obtain ⟨_, _, ua⟩ := use ha hla
      obtain ⟨_, _, ub⟩ := use hb hlb
      obtain ⟨M, i, rfl, A⟩ := (ua.map ha hla hq).resolve_right fun h => h.1 hw
      rcases ub.map hb hlb hq with ⟨M', j, e, B⟩ | ⟨-, M', e, l', w, m, -, -, h1, h2⟩
      · obtain rfl := edited_lane A e B.leads.1 B.leads.2
        exact (A.order B hla hlb ne).imp_right .inl
      · obtain rfl := edited_lane A e l' w
        rcases lt_or_ge i m with lt | le
        · exact .inl (h1 i lt a A).2
        · exact .inr (.inl (h2 i le a A))
    · obtain ⟨_, _, ua⟩ := use ha hla
      obtain ⟨M, i, -, A⟩ := (ua.map ha hla hq).resolve_right fun h => h.1 hw
      exact A.num
    · have fin {M : Thread k} {j : Nat} {x : H.E} (A : H.Edited M q j x) : H.X.Writes x ∧ ¬H.X.IsInit x := ⟨A.acc.2.2, fun ⟨_, _, h⟩ => by obtain ⟨-, ⟨_, h'⟩, -⟩ := A.acc; rw [h] at h'; cases h'⟩
      obtain ⟨_, _, ur⟩ := use hr hlr
      rcases ur.map hr hlr hq with ⟨M, j, rfl, A⟩ | ⟨-, M, rfl, -, -, m, past, seeded, h1, -⟩
      · obtain ⟨_, x, X, hx, ne, c⟩ := edit_seeded A hrd hq
        exact ⟨x, (fin X).1, (fin X).2, hx, ne, c⟩
      · obtain ⟨j, hj, -, x, X, hx⟩ := History.seeded_byte past seeded hq
        exact ⟨x, (fin X).1, (fin X).2, hx, h1 j hj x X⟩

end Paths
end Lachesis.GatedDelta

#print axioms Lachesis.GatedDelta.Paths.heap_protected
