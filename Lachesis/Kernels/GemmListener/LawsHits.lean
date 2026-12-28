import Kernels.GemmListener.LawsList
import Proofs.Kit.Cut

/-! # What an access of a barrier is -/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch} {d : KDecoded}

/-- A byte of an `mbarrier`, or a named barrier. -/
def InWord (l : Loc) : Prop := (∃ c p, p < 352 ∧ l = sm c p) ∨ ∃ c i, l = .bar c i

theorem mb_self (c o : Nat) : sm c o ∈ mb c o := mem_by.2 ⟨o, rfl, le_rfl, by omega⟩
theorem mb_inj {c c' o o' : Nat} (h : mb c o = mb c' o') : c = c' ∧ o = o' := by
  have h1 := sm_mem.1 (h ▸ mb_self c o); have h2 := sm_mem.1 (h ▸ mb_self c' o')
  exact ⟨h1.1, by omega⟩
/-- A byte at 352 or behind it is no barrier's. -/
theorem not_word {c o n : Nat} (ho : 352 ≤ o) {l : Loc} (hl : l ∈ by_ c o n) : ¬InWord l := by
  obtain ⟨p, rfl, h1, -⟩ := mem_by.1 hl
  rintro (⟨_, _, h2, h⟩ | ⟨_, _, h⟩)
  · have := (sm_inj h).2; omega
  · rw [sm_eq] at h; cases h
theorem not_word_of {l : Loc} (h1 : ∀ c p, l ≠ sm c p) (h2 : ∀ c i, l ≠ .bar c i) : ¬InWord l := by
  rintro (⟨_, _, -, h⟩ | ⟨_, _, h⟩)
  · exact h1 _ _ h
  · exact h2 _ _ h
theorem heap_word {i o : Nat} : ¬InWord (.heap i o) := not_word_of (fun c p h => by rw [sm_eq] at h; cases h) nofun
theorem given_word {l : Loc} (h : Given k d l) : ¬InWord l := by obtain ⟨⟨_, _, rfl⟩, -⟩ := h; exact heap_word
theorem cells_word {c : Nat} {l : Loc} (h : l ∈ cells c) : ¬InWord l := by
  obtain ⟨_, -, _, -, rfl⟩ := mem_cells.1 h; exact not_word_of (fun c p h => by rw [sm_eq] at h; cases h) nofun
theorem acc_word {c a : Nat} {l : Loc} (h : l ∈ accFp c a) : ¬InWord l := by
  obtain ⟨_, -, _, -, rfl⟩ := mem_acc.1 h; exact not_word_of (fun c p h => by rw [sm_eq] at h; cases h) nofun

/-- What a thread itself does to a barrier for the action `a`, and in which stage of its record: a stage has one event of them. -/
inductive Own (k : KLaunch) (c : Nat) : Act → Nat → Access Loc Empty .thread → Prop
  | init (n : MbCount) : Own k c (.init o n.1) 0 ⟨mb c o, .fresh n⟩
  | test : Own k c (.wait o q rd s) 0 ⟨mb c o, .read (.strong .relaxed s) (.test (.parity q)) v⟩
  | query : Own k c (.query o q s) 0 ⟨mb c o, .read (.strong .relaxed s) (.test (.parity q)) v⟩
  | wait : Own k c (.wait o q rd s) 1 ⟨mb c o, .read (.strong rd s) (.wait (.parity q)) v⟩
  | arrive : Own k c (.arrive r o tx wr s) 0 ⟨mb (bl k c r) o, .rmw (.strong (.relaxed, wr) s) (.mb 1 (tx : Nat)) (some .ret) v⟩
  | barArr : Own k c (.barArr id' n) 2 ⟨[.bar c id'], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n 1) none v⟩
  | barSync : Own k c (.barSync id' n) 2 ⟨[.bar c id'], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n 1) none v⟩
  | barWait : Own k c (.barSync id' n) 3 ⟨[.bar c id'], .read (.strong .acquire .cta) (.wait (.past p)) v⟩

/-- What a unit of the action does to a barrier: the `n`-th access of the `u`-th unit. -/
inductive Sig (k : KLaunch) (c : Nat) : Act → Nat → Nat → Access Loc Nat .unit → Prop
  | ask (hr : r < 4) : Sig k c (.ask s) r 1 (.signal (mb (bl k c r) (ansAt s)) (.mb 0 (-(16 : Nat))) v)
  | load (hr : ds[u]? = some r) : Sig k c (.load ds o o' a x y z) u 2 (.signal (mb (bl k c r) o') (.mb 0 (-(8192 : Nat))) v)
  | commit (hr : ds[u]? = some r) : Sig k c (.commit o ds) u 0 (.signal (mb (bl k c r) o) (.mb 1 0) v)

/-- Where a copy or the results go, if the action has any: behind the barriers. -/
def Act.Far : Act → Prop | .load _ o .. | .put o .. => 352 ≤ o | _ => True

theorem met_word {c w m site arg : Nat} {ord : Bool} {told : Told} {l : Loc} {b : Access Loc Empty .thread} {j n : Nat} (h : ((met c w m site arg ord told)[j]?).bind (·[n]?) = some (.acc b)) (hl : l ∈ b.fp) : ¬InWord l := by
  have : l = .meet c w full m := by
    rcases j with _ | _ | j <;> rcases n with _ | _ | n <;> simp [met] at h <;> subst h <;> exact List.mem_singleton.1 hl
  subst this; exact not_word_of (fun c p h => by rw [sm_eq] at h; cases h) nofun

/-- Behind a meeting's two stages. -/
theorem met_app {c w m site arg : Nat} {ord : Bool} {told : Told} {l : Loc} {b : Access Loc Empty .thread} {j n : Nat} {L : List (List (Ev Loc))} (h : ((met c w m site arg ord told ++ L)[j]?).bind (·[n]?) = some (.acc b)) (hl : l ∈ b.fp) (hw : InWord l) :
    ∃ j', j = j' + 2 ∧ (L[j']?).bind (·[n]?) = some (.acc b) := by
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · rw [List.getElem?_append_left (by simpa [met] using h2)] at h; exact (met_word h hl hw).elim
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' h2
    refine ⟨j', rfl, ?_⟩
    rwa [List.getElem?_append_right (by simp [met]), show j' + 2 - (met c w m site arg ord told).length = j' by simp [met]] at h

/-- One of a pair's allocators, cells or hands, or a meeting. -/
theorem other_word {l l' : Loc} (hl : l ∈ [l']) (h1 : ∀ c p, l' ≠ .byte smem (some (c, none)) p) (h2 : ∀ c i, l' ≠ .bar c i) : ¬InWord l := by
  obtain rfl := List.mem_singleton.1 hl; exact not_word_of (fun c p h => h1 c p (by rw [h, sm_eq])) h2

theorem bind_mem {α : Type} {L : List (List α)} {j n : Nat} {y : α} (h : (L[j]?).bind (·[n]?) = some y) : ∃ st ∈ L, y ∈ st := by
  obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 h; exact ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩

local macro "off" hx:ident hw:ident : tactic => `(tactic| first
  | exact (other_word $hx nofun nofun $hw).elim
  | exact (cells_word $hx $hw).elim
  | exact ((List.mem_append.1 $hx).elim (fun h => cells_word h $hw) fun h => cells_word h $hw).elim
  | exact (not_word (by unfold ptrAt; omega) $hx $hw).elim
  | exact (not_word (by unfold respAt; omega) $hx $hw).elim
  | exact (not_word (by unfold bufAt; omega) $hx $hw).elim
  | exact (not_word (by unfold scaleAt; omega) $hx $hw).elim
  | exact (not_word (by omega) $hx $hw).elim)

theorem Did.own_word {c w l p m m' : Nat} {a : Act} {q q' : St} {r : Rec} (h : Did k d c w l p m a q r m' q') (ho : a.Far) (h0 : q.ptr = 0) {j n : Nat} {b : Access Loc Empty .thread} (hb : (r.own[j]?).bind (·[n]?) = some (.acc b)) {x : Loc} (hx : x ∈ b.fp) (hw : InWord x) :
    n = 0 ∧ Own k c a j b := by
  cases h
  case loose h _ _ _ => exact (h h0).elim
  case shfl | elect | wbar => exact (met_word hb hx hw).elim
  case arr | come | barArr | barSync | tcwait =>
    obtain ⟨j', rfl, h⟩ := met_app hb hx hw
    clear hb
    rcases j' with _ | _ | j' <;> rcases n with _ | n <;> simp at h <;> subst h <;> first | exact ⟨rfl, by constructor⟩ | off hx hw
  case tcld =>
    rcases j with _ | j
    · rcases n with _ | n <;> simp at hb
    · exact (met_word (by simpa using hb) hx hw).elim
  case badLd | bad =>
    rcases j with _ | _ | _ | j <;> rcases n with _ | n <;> simp at hb
  case allocLane | allocEven | allocOdd | relinquish | dealloc =>
    obtain ⟨j', rfl, h⟩ := met_app hb hx hw
    obtain ⟨st, h1, h2⟩ := bind_mem h
    have h3 := List.mem_flatten.2 ⟨st, h1, h2⟩
    clear hb h h1 h2
    simp only [allocLast, allocAgain, handWait, handPut, ptrPut, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, apply_ite List.flatten, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, false_or, List.mem_ite_nil_right, Ev.acc.injEq] at h3
    (try casesm* _ ∨ _, _ ∧ _) <;> subst_eqs <;> off hx hw
  case cols | put =>
    rcases j with _ | j <;> simp at hb
    obtain ⟨_, _, -, rfl⟩ := hb; simp only [Act.Far] at ho; off hx hw
  case load | ask | commit =>
    obtain ⟨st, h1, h2⟩ := bind_mem hb
    obtain rfl := List.mem_singleton.1 h1
    obtain ⟨_, -, h⟩ := List.mem_map.1 h2; cases h
  case answer hu => 
    rcases j with _ | _ | j <;> rcases n with _ | _ | n <;> simp at hb <;> subst hb; off hx hw
  case row hf _ _ | colOne hf _ _ => 
    rcases j with _ | _ | j <;> rcases n with _ | _ | n <;> simp at hb <;> subst hb; exact (given_word (hf.2 _ hx) hw).elim
  case init hn => subst hn; rcases j with _ | _ | j <;> rcases n with _ | _ | n <;> simp at hb <;> subst hb; exact ⟨rfl, .init _⟩
  case fence | wait | query | arrive | commitG | waitRead | ptr | stage | mma | store =>
    rcases j with _ | _ | j <;> rcases n with _ | _ | n <;> simp at hb <;> subst hb <;> first | exact ⟨rfl, by constructor⟩ | off hx hw

theorem Did.unit_word {c w l p m m' : Nat} {a : Act} {q q' : St} {r : Rec} (h : Did k d c w l p m a q r m' q') (ho : a.Far) (h0 : q.ptr = 0) {u n : Nat} {b : Access Loc Nat .unit} (hb : (r.unit[u]?).bind (·[n]?) = some b) {x : Loc} (hx : x ∈ b.fp) (hw : InWord x) :
    Sig k c a u n b := by
  cases h
  case loose h _ _ _ => exact (h h0).elim
  case tcld | badLd =>
    rcases u with _ | u <;> simp at hb
    obtain ⟨_, _, h, rfl⟩ := hb
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.of_mem_zip (List.mem_of_getElem? h)).1
    off hx hw
  case ask =>
    simp only [List.getElem?_map, List.getElem?_range', Option.bind_map] at hb
    rcases Nat.lt_or_ge u 4 with h | h
    · rw [List.getElem?_range h] at hb
      rcases n with _ | _ | n <;> simp at hb <;> subst hb
      · off hx hw
      · exact .ask h
    · rw [List.getElem?_eq_none (by simpa using h)] at hb; cases hb
  case load hl hu =>
    obtain ⟨U, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
    have hr := List.getElem?_eq_getElem (hl ▸ (List.getElem?_eq_some_iff.1 h1).1)
    obtain ⟨U', h3, s, g, f, v, w', rfl, hs, hg, -⟩ := hu u _ hr
    rw [Option.some.inj (h1.symm.trans h3)] at h2
    rcases n with _ | _ | _ | n
    · simp at h2; subst h2; exact (given_word (hs _ hx) hw).elim
    · simp at h2; subst h2; exact (not_word ho ((hg _).1 (.inl hx)) hw).elim
    · simp at h2; subst h2; exact .load hr
    · split at h2
      · simp at h2
      · rcases n with _ | n <;> simp at h2; subst h2; exact (not_word ho ((hg _).1 (.inr hx)) hw).elim
  case store hu =>
    obtain ⟨s, g, v, rfl, -, hs, hg⟩ := hu.bytes
    rcases u with _ | u <;> rcases n with _ | _ | n <;> simp at hb <;> subst hb
    · exact (not_word (by unfold bufAt; omega) (hs _ hx) hw).elim
    · obtain ⟨q1, -, q0, -, e, -, h⟩ := hg _ hx
      unfold Arr.at at h; split at h
      · obtain ⟨_, _, -, -, rfl⟩ := KLaunch.allocLoc_heap h; exact (heap_word hw).elim
      · cases h
  case mma h0' h1' _ =>
    have key {c h p0 p1 s a q : Nat} {acc : Bool} {U : List (Access Loc Nat .unit)} (hU : MmaSum c h p0 p1 s a acc q U) (hb : U[n]? = some b) : False := by
      obtain ⟨A, B0, B1, vs, ws, f, -, rfl, -, -, -, ⟨hA, hB0, hB1⟩, -⟩ := hU
      rcases List.mem_append.1 (List.mem_of_getElem? hb) with h | h
      · obtain ⟨⟨⟨fp, op⟩, v⟩, h', rfl⟩ := List.mem_map.1 h
        have h := (List.of_mem_zip h').1
        simp only [readList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_ite_nil_right] at h
        obtain rfl | rfl | rfl | rfl : fp = A ∨ fp = B0 ∨ fp = B1 ∨ fp = accFp c a := by tauto
        · exact not_word (by unfold rowsAt; omega) (hA _ hx) hw
        · exact not_word (by unfold colsAt; omega) (hB0 _ hx) hw
        · exact not_word (by unfold colsAt; omega) (hB1 _ hx) hw
        · exact acc_word hx hw
      · obtain rfl := List.mem_singleton.1 h; exact acc_word hx hw
    rcases u with _ | _ | u
    · exact (key h0' (by simpa using hb)).elim
    · exact (key h1' (by simpa using hb)).elim
    · simp at hb
  case commit =>
    obtain ⟨U, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
    rw [List.getElem?_map] at h1
    obtain ⟨⟨r, i⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    rcases n with _ | n <;> simp at h2; subst h2
    simp only [List.getElem?_zipIdx, Option.map_eq_some_iff, Prod.mk.injEq] at h3
    obtain ⟨_, h3, rfl, -⟩ := h3
    exact .commit h3
  all_goals simp at hb

end Lachesis.GemmListener
