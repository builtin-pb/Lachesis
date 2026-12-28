import Kernels.GemmListener.GoesBase
import Proofs.Kit.Shape

/-! # Who touches the words by which threads wait for each other, but for barriers in memory -/

namespace Lachesis.GemmListener
open Front Exec

variable {k : KLaunch} {d : KDecoded}

/-- The words of meetings, rounds, a block's barriers, allocators and a pair's hand-over. -/
def _root_.Lachesis.Front.Loc.sync : Loc → Prop
  | .meet .. | .cround .. | .bar .. | .alloc .. | .hand _ => True
  | _ => False

/-- What stage `j` of a record of entry `a` may do at such a word, by lane `l` of warp `w` in block `c`, with `m` meetings behind it. -/
inductive Touch (k : KLaunch) (c w l m : Nat) : Act → Nat → Loc → Ev Loc → Prop
  | inst {a j s ins} (h : a.isMeet = true) : Touch k c w l m a j (.meet c w full m) (.meet (.meet c w full m) s ins)
  | come {a j s v} (h : a.isMeet = true) : Touch k c w l m a j (.meet c w full m) (.acc ⟨[.meet c w full m], .rmw s .rendezvousArrive none v⟩)
  | heard {a j s n v} (h : a.isMeet = true) (hn : n = 32 ∨ n = 33 ∧ a = .alloc) : Touch k c w l m a j (.meet c w full m) (.acc ⟨[.meet c w full m], .read s (.wait (.reached n)) v⟩)
  | cluA {v} : Touch k c w l m (.clu true) 2 (.cround (bl k c 0) 0) (.acc ⟨[.cround (bl k c 0) 0], .rmw (.strong (.relaxed, .relaxed) .cluster) .rendezvousArrive none v⟩)
  | cluW {v} : Touch k c w l m (.clu false) 2 (.cround (bl k c 0) 0) (.acc ⟨[.cround (bl k c 0) 0], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩)
  | barA {a id n v} (h : a = .barArr id n ∨ a = .barSync id n) : Touch k c w l m a 2 (.bar c id) (.acc ⟨[.bar c id], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n 1) none v⟩)
  | barW {id n p v} : Touch k c w l m (.barSync id n) 3 (.bar c id) (.acc ⟨[.bar c id], .read (.strong .acquire .cta) (.wait (.past p)) v⟩)
  | grant {b v} (hl : l = 0) (hr : rk k c % 2 = 0) : Touch k c w l m .alloc 2 (pool k c) (.acc ⟨[pool k c], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩)
  | look {j v} (hl : l = 0) (hr : rk k c % 2 = 0) (hj : j = 4 ∨ j = 7) : Touch k c w l m .alloc j (.hand c) (.acc ⟨[.hand c], .read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) v⟩)
  | putE {b} (hl : l = 0) (hr : rk k c % 2 = 0) (hb : 32 * b % 2 ^ 32 = 0) : Touch k c w l m .alloc 5 (.hand c) (.acc ⟨[.hand c], .write (.strong .relaxed .cluster) (b + 1 : Nat)⟩)
  | take {v} (hl : l = 0) (hr : rk k c % 2 = 1) : Touch k c w l m .alloc 2 (.hand (bl k c (rk k c - 1))) (.acc ⟨[.hand (bl k c (rk k c - 1))], .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) v⟩)
  | putO (hl : l = 0) (hr : rk k c % 2 = 1) : Touch k c w l m .alloc 4 (.hand (bl k c (rk k c - 1))) (.acc ⟨[.hand (bl k c (rk k c - 1))], .write (.strong .relaxed .cluster) (0 : Nat)⟩)
  | give {v} (hl : l = 0) : Touch k c w l m .relinquish 2 (pool k c) (.acc ⟨[pool k c], .rmw .weak (.relinquish (rk k c % 2)) none v⟩)
  | given {j v} (hj : l = 0 → j = 3) : Touch k c w l m .relinquish j (pool k c) (.acc ⟨[pool k c], .read .weak (.wait (.relinquished (1 - rk k c % 2))) v⟩)
  | free {v} (hl : l = 0) : Touch k c w l m .dealloc 2 (pool k c) (.acc ⟨[pool k c], .rmw .weak (.dealloc (rk k c % 2) 0 16) none v⟩)
  | freed {j v} (hj : l = 0 → j = 3) : Touch k c w l m .dealloc j (pool k c) (.acc ⟨[pool k c], .read .weak (.wait (.freed (1 - rk k c % 2) 0 16)) v⟩)

theorem not_sync_by {c o n : Nat} {l : Loc} (h : l ∈ by_ c o n) : ¬l.sync := by
  obtain ⟨p, rfl, -⟩ := mem_by.1 h; rw [sm_eq]; exact id
theorem not_sync_cells {c : Nat} {l : Loc} (h : l ∈ cells c) : ¬l.sync := by
  unfold cells at h; simp only [List.mem_flatMap, List.mem_map] at h; obtain ⟨_, _, _, _, rfl⟩ := h; exact id
theorem not_sync_given {l : Loc} (h : Given k d l) : ¬l.sync := by obtain ⟨⟨_, _, rfl⟩, -⟩ := h; exact id
theorem not_sync_ld {c l a : Nat} {x : Loc} {v : Val} {vs : List Val} (h : (x, v) ∈ (ldCells c l a).zip vs) : ¬x.sync := by
  have := (List.of_mem_zip h).1
  simp only [ldCells, List.mem_map] at this; obtain ⟨_, _, rfl⟩ := this; exact id

/-- **A record's events at such words.** -/
theorem Did.touch {c w l p m j n : Nat} {act : Act} {q : St} {r : Rec} {m' : Nat} {q' : St} {z : Loc} {y : Ev Loc} (h : Did k d c w l p m act q r m' q') (h0 : q.ptr = 0) (ha : (r.own[j]?).bind (·[n]?) = some y) (hz : z.sync) (hl : z ∈ y.fp) :
    Touch k c w l m act j z y := by
  have one {y' : Ev Loc} {us} (h' : (((⟨[[y']], us⟩ : Rec).own)[j]?).bind (·[n]?) = some y) : y = y' := ((StepOut.own_one _ _ _ _).1 h').2.2
  have mem {st : List (Ev Loc)} {us} (h' : (((⟨[st], us⟩ : Rec).own)[j]?).bind (·[n]?) = some y) : y ∈ st := by
    rcases j with _ | j <;> simp at h'; exact List.mem_of_getElem? h'
  cases h
  case loose hp _ _ _ => exact absurd h0 hp
  case tcld hv hs => 
    rcases j with _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met] at ha <;> subst ha <;> simp [Ev.fp] at hl <;> subst hl
    · exact .inst rfl
    · exact .come rfl
    · exact .heard rfl (.inl rfl)
  case badLd => 
    rcases j with _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp at ha <;> subst ha <;> simp [Ev.fp] at hl <;> subst hl
    exact .inst rfl
  case bad hs _ _ _ _ => 
    rcases j with _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp at ha <;> subst ha <;> simp [Ev.fp] at hl <;> subst hl
    exact .inst hs
  case init | fence | answer | ptr | stage => first | (cases one ha; exact absurd hz (not_sync_by hl)) | (cases one ha; simp [Ev.fp] at hl)
  case arrive | query => cases one ha; exact absurd hz (not_sync_by hl)
  case commitG | waitRead => cases one ha; simp [Ev.fp] at hl
  case row hf _ _ | colOne hf _ _ => cases one ha; exact absurd hz (not_sync_given (hf.2 _ hl))
  case wait =>
    rcases (StepOut.own_two _ _ _ _ _).1 ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact absurd hz (not_sync_by hl)
  case ask | load | store | mma | commit => have := mem ha; simp at this; first | (subst this; simp [Ev.fp] at hl; done) | (obtain ⟨_, rfl⟩ := this; simp [Ev.fp] at hl; done) | (rcases this with rfl | rfl <;> simp [Ev.fp] at hl)
  case cols | put => obtain ⟨p, -, rfl⟩ := List.mem_map.1 (mem ha); exact absurd hz (not_sync_by hl)
  case allocLane hl0 =>
    rcases j with _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast] at ha <;> subst ha <;> simp [Ev.fp] at hl <;> subst hl
    all_goals first | exact .inst rfl | exact .come rfl | exact .heard rfl (.inl rfl) | exact .heard rfl (.inr ⟨rfl, rfl⟩)
  case allocEven blk hl0 hc hb hf =>
    cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at ha <;> subst ha <;> simp [Ev.fp] at hl <;>
      first
      | (subst hl; first | exact .inst rfl | exact .come rfl | exact .heard rfl (.inl rfl) | exact .heard rfl (.inr ⟨rfl, rfl⟩) | exact .grant hl0 hc | exact .look hl0 hc (.inl rfl) | exact .look hl0 hc (.inr rfl) | exact .putE hl0 hc hb)
      | exact absurd hz (not_sync_by hl)
      | exact absurd hz (hl.elim not_sync_cells not_sync_cells)
  case allocOdd hl0 hc hb =>
    rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at ha <;> subst ha <;> simp [Ev.fp] at hl <;>
      first
      | (subst hl; first | exact .inst rfl | exact .come rfl | exact .heard rfl (.inl rfl) | exact .heard rfl (.inr ⟨rfl, rfl⟩) | exact .take hl0 hc | exact .putO hl0 hc)
      | exact absurd hz (not_sync_by hl)
  case relinquish blk =>
    cases blk <;> by_cases hl0 : l = 0 <;> rcases j with _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, hl0] at ha <;> subst ha <;> simp [Ev.fp] at hl <;> subst hl
    all_goals first | exact .inst rfl | exact .come rfl | exact .heard rfl (.inl rfl) | exact .heard rfl (.inr ⟨rfl, rfl⟩) | exact .give hl0 | exact .given fun _ => rfl | exact .given fun h => absurd h hl0
  case dealloc blk _ =>
    cases blk <;> by_cases hl0 : l = 0 <;> rcases j with _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, hl0] at ha <;> subst ha <;> simp [Ev.fp] at hl <;>
      first
      | (subst hl; first | exact .inst rfl | exact .come rfl | exact .heard rfl (.inl rfl) | exact .heard rfl (.inr ⟨rfl, rfl⟩) | exact .free hl0 | exact .freed fun _ => rfl | exact .freed fun h => absurd h hl0)
      | exact absurd hz (not_sync_cells hl)
  case arr | come | shfl | elect | wbar | tcwait | barArr | barSync =>
    rcases j with _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met] at ha <;> subst ha <;> simp [Ev.fp] at hl <;> subst hl
    all_goals first | exact .inst rfl | exact .come rfl | exact .heard rfl (.inl rfl) | exact .heard rfl (.inr ⟨rfl, rfl⟩) | exact .cluA | exact .cluW | exact .barA (.inl rfl) | exact .barA (.inr rfl) | exact .barW

/-- A record's waits are at such words, or at a barrier in memory. -/
theorem Did.stops {c w l p m j n : Nat} {act : Act} {q : St} {r : Rec} {m' : Nat} {q' : St} {a : Access Loc Empty .thread} (h : Did k d c w l p m act q r m' q') (h0 : q.ptr = 0) (ha : (r.own[j]?).bind (·[n]?) = some (.acc a)) (hb : a.op.blocks = true) :
    (∃ o odd rd s v, act = .wait o odd rd s ∧ a = ⟨mb c o, .read (.strong rd s) (.wait (.parity odd)) v⟩) ∨ ∃ z, z ∈ a.fp ∧ z.sync := by
  have mem {st : List (Ev Loc)} {us} (h' : (((⟨[st], us⟩ : Rec).own)[j]?).bind (·[n]?) = some (.acc a)) : Ev.acc a ∈ st := by
    rcases j with _ | j <;> simp at h'; exact List.mem_of_getElem? h'
  cases h
  case loose hp _ _ _ => exact absurd h0 hp
  case wait =>
    rcases (StepOut.own_two _ _ _ _ _).1 ha with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> cases h
    · cases hb
    · exact .inl ⟨_, _, _, _, _, rfl, rfl⟩
  case load | ask | commit | mma => have := mem ha; simp at this
  case cols | put => obtain ⟨p, -, h⟩ := List.mem_map.1 (mem ha); cases h; cases hb
  case init | fence | answer | ptr | stage | arrive | query | commitG | waitRead | row | colOne | store => have := mem ha; simp at this <;> (subst this; cases hb)
  case allocEven blk _ _ _ _ =>
    cases blk <;> rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at ha <;> subst ha <;> first | (cases hb; done) | exact .inr ⟨_, .head _, trivial⟩
  case relinquish blk => cases blk <;> by_cases hl0 : l = 0 <;> rcases j with _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, hl0] at ha <;> subst ha <;> first | (cases hb; done) | exact .inr ⟨_, .head _, trivial⟩
  case dealloc blk _ => cases blk <;> by_cases hl0 : l = 0 <;> rcases j with _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, hl0] at ha <;> subst ha <;> first | (cases hb; done) | exact .inr ⟨_, .head _, trivial⟩
  all_goals (rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> rcases n with _ | _ | n <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at ha <;> subst ha <;> first | (cases hb; done) | exact .inr ⟨_, .head _, trivial⟩)

theorem not_sync_alloc {a m : Nat} {l : Loc} (h : k.allocLoc a m = some l) : ¬l.sync := by
  obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h; exact id

/-- No unit's access is at such a word. -/
theorem Did.unit_touch {c w l p m : Nat} {act : Act} {q : St} {r : Rec} {m' : Nat} {q' : St} {z : Loc} {U : List (Access Loc Nat .unit)} {a : Access Loc Nat .unit} (h : Did k d c w l p m act q r m' q') (h0 : q.ptr = 0) (hU : U ∈ r.unit) (ha : a ∈ U) (hl : z ∈ a.fp) : ¬z.sync := by
  have mma {c h p0 p1 s a acc q U} (hm : MmaSum c h p0 p1 s a acc q U) {b : Access Loc Nat .unit} (hb : b ∈ U) (hl : z ∈ b.fp) : ¬z.sync := by
    obtain ⟨A, B0, B1, vs, ws, f, -, rfl, -, -, -, ⟨hA, hB0, hB1⟩, -⟩ := hm
    have acc_ {z} (h : z ∈ accFp c a) : ¬z.sync := by obtain ⟨_, _, _, _, rfl⟩ := mem_acc.1 h; exact id
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨⟨fp, o⟩, v⟩, hp, rfl⟩ := List.mem_map.1 hb
      have hp := (List.of_mem_zip hp).1
      simp only [readList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      rcases hp with (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩) | hp
      · exact not_sync_by (hA _ hl)
      · exact not_sync_by (hB0 _ hl)
      · exact not_sync_by (hB1 _ hl)
      · split at hp
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp; obtain ⟨rfl, -⟩ := hp; exact acc_ hl
        · cases hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact acc_ hl
  cases h
  case loose hp _ _ _ => exact absurd h0 hp
  case tcld | badLd =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU; subst hU
    obtain ⟨⟨x, v⟩, hp, rfl⟩ := List.mem_map.1 ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
    exact not_sync_ld hp
  case ask =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact not_sync_by hl
  case commit =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha; exact not_sync_by hl
  case mma h1 h2 _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact mma h1 ha hl
    · exact mma h2 ha hl
  case store hu =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU; subst hU
    obtain ⟨s, g, v, rfl, -, hs, hg⟩ := hu.bytes
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact not_sync_by (hs _ hl)
    · obtain ⟨_, _, _, _, _, _, h⟩ := hg _ hl
      unfold Arr.at at h; split at h
      · exact not_sync_alloc h
      · cases h
  case load hl' hu =>
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hU
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hn
    rw [hl'] at hlt
    obtain ⟨U', h1, s, g, f, v, u, h2, hs, hg, -⟩ := hu n _ (List.getElem?_eq_getElem hlt)
    rw [hn] at h1; cases h1; subst h2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl | rfl) | ha
    · exact not_sync_given (hs _ hl)
    · exact not_sync_by ((hg _).1 (.inl hl))
    · exact not_sync_by hl
    · split at ha
      · cases ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
        exact not_sync_by ((hg _).1 (.inr hl))
  all_goals cases hU

theorem Quiet.not_sync {r : Rec} (h : Quiet k d r) {j n : Nat} {y : Ev Loc} {z : Loc} (ha : (r.own[j]?).bind (·[n]?) = some y) (hl : z ∈ y.fp) : ¬z.sync := by
  obtain ⟨st, hst, hy⟩ := Option.bind_eq_some_iff.1 ha
  rcases h.2 with h | ⟨st', h, hq⟩
  · simp [h] at hst
  · obtain rfl : st = st' := by have := List.mem_of_getElem? hst; rw [h] at this; exact List.mem_singleton.1 this
    have := hq y (List.mem_of_getElem? hy)
    unfold QuietEv at this
    split at this
    · obtain ⟨-, h | h⟩ := this
      · obtain ⟨_, rfl⟩ := h _ hl; exact id
      · exact not_sync_given (h _ hl)
    · cases hl
    · exact this.elim

variable {E : Type} {W : World k d E} (R : W.Right)
include R

/-- **Who is at such a word**: a thread, by a record of its list, or at a meeting that it has come to. -/
theorem World.Right.at_ {e : E} {z : Loc} (hz : z.sync) (hi : ¬W.H.IsInit e) (hl : W.H.In e z) :
    ∃ (t : Thread k) (i j : Nat) (x : Entry) (y : Ev Loc), W.Do t i x j y e ∧ Touch k t.1 (wp t) (ln t) x.m x.act j z y ∧ ((∃ (r : Rec) (n : Nat), W.Rcd t i x r ∧ (r.own[j]?).bind (·[n]?) = some y) ∨ z = .meet t.1 (wp t) full x.m) := by
  cases he : W.H.ev e with
  | init l v => exact absurd ⟨l, v, he⟩ hi
  | own t r j y =>
    have hl : z ∈ y.fp := by simpa [Exec.In, Exec.fp, he] using hl
    obtain ⟨i, rc, n, rfl, h1, h2, ⟨-, h⟩ | ⟨x, h⟩ | ⟨x, h3, h4, -, h5⟩⟩ := R.own he
    · exact absurd hz (h.not_sync h2 hl)
    · obtain ⟨m, hd⟩ := h.did
      exact ⟨t, i, j, x, y, ⟨h.tag, he⟩, hd.touch h.ptr h2 hz hl, .inl ⟨rc, n, h, h2⟩⟩
    · rcases h5 with ⟨o, ins, rfl⟩ | ⟨s, v, rfl⟩ <;> obtain rfl := List.mem_singleton.1 hl
      · exact ⟨t, i, j, x, _, ⟨h3, he⟩, .inst h4, .inr rfl⟩
      · exact ⟨t, i, j, x, _, ⟨h3, he⟩, .come h4, .inr rfl⟩
  | unit i0 b =>
    exfalso
    obtain ⟨name, -, -, hn, -⟩ := W.he
    obtain ⟨t, i, u, j, r, b0, h1, h2, h3, h4, h5⟩ := Prog.unit_name hn he
    obtain ⟨t', r', j', c, h6⟩ := R.issued he
    have hl : z ∈ b0.fp := by have := congrArg Access.fp h5; rw [← this]; simpa [Exec.In, Exec.fp, he] using hl
    obtain ⟨U, h7, h8⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨n', j2, rfl, h9, h10⟩ := Prog.own_name hn h6
    rw [h4] at h9; cases h9
    obtain ⟨i2, rc, n2, h11, h12, h13, h | ⟨x, h⟩ | ⟨x, -, -, -, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩⟩ := R.own h6
    · cases h11; rw [h2] at h12; cases h12
      rw [h.2.1] at h7; simp at h7
    · cases h11; rw [h2] at h12; cases h12
      obtain ⟨m, hd⟩ := h.did
      exact hd.unit_touch h.ptr (List.mem_of_getElem? h7) (List.mem_of_getElem? h8) hl hz
    · cases h
    · cases h
end Lachesis.GemmListener
