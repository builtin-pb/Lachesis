import Kernels.GatedDelta.Script
import Kernels.GatedDelta.MeetCells
import Kernels.GatedDelta.ProductTask
import Proofs.Kit.Rename

/-! # The actions of the bodies as cues -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i n pc m : Nat} {M : List Label} {S : List Line} {c : Cue}

/-! ## Touches -/

theorem Rec.touches_append {a b : List (List (Ev Loc))} : Rec.touches ⟨a ++ b,[]⟩ = Rec.touches ⟨a,[]⟩ ++ Rec.touches ⟨b,[]⟩ := by
  simp [Rec.touches]

theorem Rec.touches_own {α : Type} (f : α → Access Loc Empty .thread) (xs : List α) :
    Rec.touches ⟨[xs.map fun a => .acc (f a)],[]⟩ = xs.map fun a => ⟨none,(f a).fp,none,(f a).op.writes,usual (f a).op⟩ := by
  simp only [Rec.touches,List.flatten_cons,List.flatten_nil,List.append_nil,List.zipIdx_nil,List.flatMap_nil]
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg _ ih

theorem Rec.touches_unit {α : Type} (op : AsyncOp) (o : List (List (Ev Loc))) (f : α → Access Loc Nat .unit) (xs : List α) :
    Rec.touches ⟨[.issue op] :: o,[xs.map f]⟩ = Rec.touches ⟨o,[]⟩ ++ xs.map fun a => ⟨some op,(f a).fp,(f a).op.operand?,(f a).op.writes,usual (f a).op⟩ := by
  simp [Rec.touches,Rec.starts,Function.comp_def]

/-- A touch of none of the buffers. -/
def Touch.Off (τ : Touch) : Prop := ∀ l ∈ τ.fp, ¬Seen l

theorem Touch.Off.apart {τ τ' : Touch} (h : τ.Off) : τ.Apart τ' := fun l hd hl _ => (h l hl hd.seen).elim
theorem Touch.Off.apart' {τ τ' : Touch} (h : τ'.Off) : τ.Apart τ' := fun l hd _ hl => (h l hl hd.seen).elim

/-- The touches off the buffers do not count. -/
theorem Uses.of {us : List Use} {r : Rec} {A B : List Touch} (e : r.touches = A ++ B) (off : ∀ τ ∈ A, τ.Off) (one : r.unit.length ≤ 1)
    (named : ∀ τ ∈ B, ∃ u ∈ us, u.Names t n τ) (whole : ∀ u ∈ us, u.write = true → ∀ l, u.Cells t n l → ∃ τ ∈ B, τ.write = true ∧ l ∈ τ.fp)
    (apart : B.Pairwise Touch.Apart) : Uses t n us r where
  named τ h := by
    rw [e] at h
    exact (List.mem_append.mp h).imp (off τ) (named τ)
  whole u hu w l hl := by
    obtain ⟨τ,h,x⟩ := whole u hu w l hl
    exact ⟨τ,by rw [e]; exact List.mem_append_right _ h,x⟩
  apart := by
    rw [e]
    exact List.pairwise_append.mpr ⟨List.pairwise_of_forall_mem_list fun a h _ _ => (off a h).apart,apart,fun a h _ _ => (off a h).apart⟩
  one := one

theorem Uses.wide {us : List Use} {r : Rec} {S : Loc → Prop} (h : Uses t n us r) (sub : ∀ l, S l → Seen l) : Uses t n us r S :=
  ⟨fun τ m => (h.named τ m).imp_left fun f l hl s => f l hl (sub l s),h.whole,h.apart,h.one⟩

theorem Sync.sees_seen {s : Sync} : ∀ l, s.sees l → Seen l := by intro l; cases s <;> first | exact id | exact Data.seen

/-- An action of a cue without a use. -/
theorem Uses.bare {r : Rec} {s : Sync} (off : ∀ τ ∈ r.touches, ∀ l ∈ τ.fp, ¬s.sees l) (one : r.unit.length ≤ 1) : Uses t n [] r s.sees where
  named τ m := .inl (off τ m)
  whole := by simp
  apart := List.pairwise_of_forall_mem_list fun a h _ _ l hd hl _ => (off a h l hl (Sync.sees_data hd)).elim
  one := one

theorem Uses.none {r : Rec} (off : ∀ τ ∈ r.touches, τ.Off) (one : r.unit.length ≤ 1) : Uses t n [] r :=
  .of (List.append_nil _).symm off one (by simp) (by simp) .nil

/-! ## Meetings -/

theorem data_meet {c w m n : Nat} : ¬Seen (.meet c w m n) := id

theorem met_off {arg : Nat} {ord : Bool} {u : Told} : ∀ τ ∈ Rec.touches ⟨Tree.met t m pc arg ord u,[]⟩, τ.Off := by
  intro τ h l hl
  simp [Rec.touches,Tree.met] at h
  rcases h with rfl | rfl <;> (obtain rfl := List.mem_singleton.mp hl; exact id)

/-- A meeting that goes well. -/
theorem meetRecord_good {arg : Nat} {ord ok : Bool} {tail : List (List (Ev Loc))} {present : Bool} {u : Told}
    (h : (Tree.meetRecord t m pc arg ord ok tail present u).fails = false) : present = true ∧ Tree.meetRecord t m pc arg ord ok tail present u = ⟨Tree.met t m pc arg ord u ++ tail,[]⟩ := by
  unfold Tree.meetRecord at h ⊢
  split at h
  · rename_i hs
    rw [ite_eq_left hs]
    cases present
    · simp [StepOut.fails,StepOut.fail] at h
    · exact ⟨rfl,rfl⟩
  · simp [StepOut.fails] at h

theorem meetRecord_says {arg : Nat} {ord ok : Bool} {tail : List (List (Ev Loc))} {present : Bool} {u : Told} {l : Loc} {o : Offer} {ins : Offers}
    (no : ∀ l o ins, Ev.meet l o ins ∉ tail.flatten) (h : Ev.meet l o ins ∈ (Tree.meetRecord t m pc arg ord ok tail present u).own.flatten) : o.arg = arg := by
  unfold Tree.meetRecord at h
  split at h
  · have : Ev.meet l o ins ∈ (Tree.met t m pc arg ord u ++ tail).flatten := by
      split at h
      · exact h
      · simp only [StepOut.fail,List.flatten_append,List.mem_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,reduceCtorEq,or_false] at h ⊢
        exact h
    rw [List.flatten_append,List.mem_append] at this
    rcases this with h | h
    · simp [Tree.met] at h; rw [h.2.1]
    · exact (no _ _ _ h).elim
  · simp at h; rw [h.2.1]

theorem meetRecord_sent {arg : Nat} {ord ok : Bool} {tail : List (List (Ev Loc))} {present : Bool} {u : Told} :
    Ev.meet (.meet t.1 (wp t) full m) ⟨pc,arg⟩ u.ins ∈ (Tree.meetRecord t m pc arg ord ok tail present u).own.flatten := by
  obtain ⟨st,h1,h2⟩ := Option.bind_eq_some_iff.mp (Tree.meetRecord_offer t m pc arg ord ok tail present u)
  exact List.mem_flatten.mpr ⟨st,List.mem_of_getElem? h1,List.mem_of_getElem? h2⟩

namespace Tree

variable {s : Option Line}

/-- What is no barrier of the warp, under a label that says so. -/
theorem Marks.plain {a : Action} (no : ∀ x ∈ M.head?, ∀ i n pc, x ≠ some (true,i,n,pc)) (hs : ∀ i n c pc, s = some (i,n,c) → c.sync ≠ .warp pc) : Marks a M s :=
  fun _ => ⟨fun i n pc h => (no _ h i n pc rfl).elim,fun i n c pc h h' => (hs i n c pc h h').elim⟩

theorem no_mark (no : ∀ x ∈ M.head?, x = none) : ∀ x ∈ M.head?, ∀ i n pc, x ≠ some (true,i,n,pc) := fun x hx i n pc e => by rw [no x hx] at e; cases e

/-- A meeting's place among the labels: its own operand is what the label own. -/
theorem Meeting.of {arg : Nat} {ord : Bool} {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))} {present : Told → Pick → Bool} {check : Told → Pick → Prop}
    (mark : Marks (meeting t pc arg ord ok tail present check) M s) (no : ∀ u v l o ins, Ev.meet l o ins ∉ (tail u v).flatten) (own : ∀ x ∈ M.head?, ∀ s, x.Says (wp t) ⟨ln t,Nat.mod_lt _ (by decide)⟩ ⟨s,arg⟩) :
    Meeting t (meeting t pc arg ord ok tail present check) M M.tail s := by
  refine ⟨mark,?_⟩
  clear mark
  cases M with
  | nil => exact .inl ⟨.inr rfl,rfl⟩
  | cons x M =>
    refine .inr ⟨rfl,x,rfl,fun {m u p r} h => ⟨by have h : r = _ := h; subst h; exact ⟨_,_,meetRecord_sent⟩,fun {l o ins} he => ?_⟩⟩
    rw [show r = _ from h] at he
    have e := meetRecord_says (no u p) he
    have := own x rfl o.site
    rw [← e] at this
    exact this

theorem Meeting.transfer {a : Nat} {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)} {check : Told → Pick → Prop}
    (mark : Marks (transfer t pc a op accesses check) M s) (own : ∀ x ∈ M.head?, ∀ s, x.Says (wp t) ⟨ln t,Nat.mod_lt _ (by decide)⟩ ⟨s,a⟩) : Meeting t (transfer t pc a op accesses check) M M.tail s := by
  refine ⟨mark,?_⟩
  clear mark
  cases M with
  | nil => exact .inl ⟨.inr rfl,rfl⟩
  | cons x M =>
    refine .inr ⟨rfl,x,rfl,fun {m u p r} h => ⟨by have h : r = _ := h; subst h; exact ⟨_,_,List.mem_append_right [Ev.issue op] meetRecord_sent⟩,fun {l o ins} he => ?_⟩⟩
    rw [show r = _ from h] at he
    have e := meetRecord_says (by simp) (show Ev.meet l o ins ∈ (meetRecord t m pc a false (ArgOk a u.ins) [] true u).own.flatten by simpa using he)
    have := own x rfl o.site
    rw [← e] at this
    exact this

theorem Meeting.calm {a : Action} (h : a.meets = 0) : Meeting t a M M s := ⟨fun one => absurd (h.symm.trans one) (by decide),.inl ⟨.inl h,rfl⟩⟩

theorem says_none {t : Thread k} {M : List Label} {q : Fin 32} {o : Offer} (h : ∀ x ∈ M.head?, x = none) : ∀ x ∈ M.head?, x.Says (wp t) q o := by
  intro x hx i n pc e; rw [h x hx] at e; cases e

namespace Spells
variable {q : Tree} {next : Told → Pick → Tree}

/-! ## Actions of no account -/

theorem record {g : Told → Rec} (h : ∀ u, ∀ τ ∈ (g u).touches, τ.Off) (sub : Spells t M S q) : Spells t M S (Tree.record none g q) :=
  .idle (.calm rfl) (fun _ _ _ _ e _ _ _ => ⟨rfl,by rw [show _ = _ from e]; exact fun τ hτ => h _ τ hτ⟩) fun _ _ _ => sub

theorem reads {ls : List (List Loc)} {check : Told → Pick → Prop} (h : ∀ l ∈ ls.flatten, ¬Seen l) (sub : ∀ u v, Spells t M S (next u v)) :
    Spells t M S (.ask (Tree.read ls check) next) := by
  refine .idle (.calm rfl) (fun m u p r e _ _ _ => ⟨rfl,?_⟩) fun _ _ _ => sub _ _
  rw [show r = _ from e]
  intro τ hτ l hl
  simp only [Rec.touches,List.flatten_cons,List.flatten_nil,List.append_nil,List.filterMap_map,List.zipIdx_nil,List.flatMap_nil,List.mem_filterMap] at hτ
  obtain ⟨⟨a,j⟩,ha,he⟩ := hτ
  obtain rfl := Option.some.inj he
  exact h l (List.mem_flatten.mpr ⟨a,List.fst_mem_of_mem_zipIdx ha,hl⟩)

theorem fixed {w : Nat} {ls : List (List Loc)} {xs : Nat → Nat} (h : ∀ l ∈ ls.flatten, ¬Seen l) (sub : Spells t M S q) : Spells t M S (Tree.fixed w ls xs q) :=
  reads h fun _ _ => sub

theorem stores {w : Nat} {ls : List (List Loc)} {vs : List Nat} (h : ∀ l ∈ ls.flatten, ¬Seen l) (sub : Spells t M S q) : Spells t M S (Tree.store w ls vs q) := by
  refine record (fun u τ hτ l hl => ?_) sub
  simp only [Rec.touches,List.flatten_cons,List.flatten_nil,List.append_nil,List.filterMap_map,List.zipIdx_nil,List.flatMap_nil,List.mem_filterMap] at hτ
  obtain ⟨⟨a,j⟩,ha,he⟩ := hτ
  obtain rfl := Option.some.inj he
  exact h l (List.mem_flatten.mpr ⟨a,(List.of_mem_zip ha).1,hl⟩)

theorem data_gl {a w : Nat} : ∀ l ∈ [gl k a w].flatten, ¬Seen l := fun l hl => by
  replace hl : l ∈ gl k a w := by simpa using hl
  obtain ⟨_,_,hl⟩ := mem_gl hl
  obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte hl
  exact id

theorem bounds {s : Nat} (sub : Spells t M S q) : Spells t M S (Tree.bounds k s q) :=
  fixed data_gl (fixed data_gl sub)

theorem quit : Spells t M [] Tree.quit := record (fun _ => by simp [Rec.touches]) .done

theorem handle (sub : Spells t M S q) : Spells t M S (Tree.handleRead t.1 q) := fixed (fun l hl => by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show l ∈ Lachesis.GatedDelta.handle t.1 by simpa using hl)
  rw [List.mem_range] at hj
  rintro ⟨-,h⟩
  omega) sub

theorem parameter {j o w n : Nat} (sub : Spells t M S q) : Spells t M S (Tree.parameter k j o w n q) :=
  fixed (fun l hl => by
    obtain ⟨x,hx,hl⟩ := List.mem_flatten.mp hl
    obtain ⟨_,-,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,-,rfl⟩ := List.mem_map.mp hl
    exact id) sub

/-- A meeting that touches none of the buffers. -/
theorem meet {arg : Nat} {ord : Bool} {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))} {present : Told → Pick → Bool} {check : Told → Pick → Prop}
    (no : ∀ x ∈ M.head?, x = none) (h : ∀ u v, ∀ e ∈ (tail u v).flatten, (∀ l o ins, e ≠ .meet l o ins) ∧ ∀ l ∈ e.fp, ¬Seen l)
    (sub : ∀ u v, Spells t M.tail S (next u v)) : Spells t M S (.ask (Tree.meeting t pc arg ord ok tail present check) next) := by
  refine .idle (.of (.plain (no_mark no) nofun) (fun u v l o ins hm => (h u v _ hm).1 _ _ _ rfl) fun x hx s => says_none no x hx) (fun m u p r e g _ _ => ⟨rfl,?_⟩) fun _ _ _ => sub _ _
  rw [show r = _ from e] at g ⊢
  rw [(meetRecord_good g).2,Rec.touches_append]
  intro τ hτ
  rcases List.mem_append.mp hτ with hτ | hτ
  · exact met_off τ hτ
  · simp only [Rec.touches,List.zipIdx_nil,List.flatMap_nil,List.append_nil,List.mem_filterMap] at hτ
    obtain ⟨y,hy,e⟩ := hτ
    cases y with
    | acc a => obtain rfl := Option.some.inj e; exact (h u p _ hy).2
    | _ => cases e

theorem barWarp (no : ∀ x ∈ M.head?, x = none) (sub : Spells t M.tail S q) : Spells t M S (Tree.barWarp t pc q) := meet no (by simp) fun _ _ => sub

/-- The first barrier, before all else. -/
theorem bar (no : ∀ y ∈ M.head?, y = none) (sub : Spells t M.tail S q) : Spells t M S (Tree.bar t pc .start q) := by
  refine meet no (fun u v e he => ?_) fun _ _ => sub
  simp [barEvs] at he
  rcases he with rfl | rfl <;> refine ⟨by simp,fun l hl => ?_⟩ <;> (obtain rfl := List.mem_singleton.mp hl; exact fun h => h rfl)

/-! ## Cues that touch no buffer -/

/-- A cue that is a wait, an arrival, a fence or a completion wait. -/
theorem sync {g : Told → Rec} {op : Option MbOp} (hu : c.uses = []) (h : ∀ u, ∀ τ ∈ (g u).touches, τ.Off) (one : ∀ u, (g u).unit.length ≤ 1)
    (fits : ∀ u p, c.sync.Fits t i n ⟨m,{ tick := op, effect := fun _ u _ r => r = g u },u,p,g u⟩) (sub : Spells t M S q) :
    Spells t M ((i,n,c) :: S) (Tree.record op g q) := by
  refine .cue (.calm rfl) (fun m' u p r e _ _ _ => ?_) fun _ _ _ => sub
  obtain rfl : r = g u := e
  exact ⟨by have := fits u p; unfold Sync.Fits at this ⊢; exact this,by rw [hu]; exact (Uses.none (h _) (one _)).wide Sync.sees_seen⟩

theorem off_mb {x : Channel} {b : Bool} {z : Nat} : ∀ l ∈ mb t.1 (x.word b z).off, ¬Seen l := fun l hl => by
  obtain ⟨j,hj,rfl⟩ : ∃ j < 8, l = sm t.1 ((x.word b z).off+j) := by
    simpa [mb,eq_comm] using hl
  rintro ⟨-,h⟩
  have := Nat.mod_lt z x.depth_pos
  unfold MbWord.off Channel.word at h
  dsimp only at h
  generalize z % x.depth = y at *
  revert this
  cases x <;> cases b <;> simp only [Channel.depth,Channel.base,Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;> omega

theorem wait {pos j u : Nat} {x : Channel} {b : Bool} (sub : Spells t M S q) :
    Spells t M ((i,n,⟨pos,.wait x b j u,[]⟩) :: S) (Tree.wait t.1 (x.word b (n+j)) (x.turn i (n+j) u + if b then 0 else 1) q) :=
  sync (m := 0) rfl (fun _ τ h => by
    simp [Rec.touches] at h
    rcases h with rfl | rfl <;> exact off_mb) (fun _ => Nat.zero_le _) (fun _ _ => ⟨rfl,trivial⟩) sub

theorem arrive {pos j u : Nat} {x : Channel} {b : Bool} {p : Seat} (sub : Spells t M S q) :
    Spells t M ((i,n,⟨pos,.tell x b j u p none,[]⟩) :: S) (Tree.arrive t.1 (x.word b (n+j)) (x.turn i (n+j) u) (p.of t) q) :=
  sync (m := 0) rfl (fun _ τ h => by
    simp [Rec.touches] at h
    subst h; exact off_mb) (fun _ => Nat.zero_le _) (fun _ _ => ⟨rfl,rfl⟩) sub

/-- An arrival by a unit's signal. -/
theorem signals {pos j u : Nat} {x : Channel} {b : Bool} {p : Seat} {op : AsyncOp} (sub : Spells t M S q) :
    Spells t M ((i,n,⟨pos,.tell x b j u p (some op),[]⟩) :: S) (Tree.record (some (.arrive (x.word b (n+j)) (x.turn i (n+j) u) (p.of t))) (fun v =>
      ⟨[[.issue op]],[[.signal (mb t.1 (x.word b (n+j)).off) ((x.word b (n+j)).mode.upd (p.of t)) (v.unit 0 0)]]⟩) q) :=
  sync (m := 0) rfl (fun _ τ h => by
    simp [Rec.touches,Access.signal] at h
    subst h; exact off_mb) (fun _ => le_rfl) (fun _ _ => ⟨rfl,rfl⟩) sub

theorem fence {pos : Nat} {f : Fence} (sub : Spells t M S q) : Spells t M ((i,n,⟨pos,.fence f,[]⟩) :: S) (Tree.fence f q) :=
  sync (m := 0) rfl (fun _ τ h => by simp [Rec.touches] at h) (fun _ => Nat.zero_le _) (fun _ _ => ⟨rfl,0,0,rfl⟩) sub

/-- A fence that no order rests on. -/
theorem fence' {f : Fence} (sub : Spells t M S q) : Spells t M S (Tree.fence f q) := record (fun _ => by simp [Rec.touches]) sub

/-- A meeting that is a cue. -/
theorem meets {arg : Nat} {ord : Bool} {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))} {present : Told → Pick → Bool} {check : Told → Pick → Prop}
    (hu : c.uses = []) (mark : Marks (Tree.meeting t pc arg ord ok tail present check) M (some (i,n,c))) (own : ∀ x ∈ M.head?, ∀ o, x.Says (wp t) ⟨ln t,Nat.mod_lt _ (by decide)⟩ o) (h : ∀ u v, ∀ e ∈ (tail u v).flatten, (∀ l o ins, e ≠ .meet l o ins) ∧ ∀ l ∈ e.fp, ¬c.sync.sees l)
    (fits : ∀ {m u p r}, r = ⟨Tree.met t m pc arg ord u ++ tail u p,[]⟩ → c.sync.Fits t i n ⟨m,Tree.meeting t pc arg ord ok tail present check,u,p,r⟩)
    (sub : ∀ u v, Spells t M.tail S (next u v)) : Spells t M ((i,n,c) :: S) (.ask (Tree.meeting t pc arg ord ok tail present check) next) := by
  refine .cue (.of mark (fun u v l o ins hm => (h u v _ hm).1 _ _ _ rfl) fun x hx s => own x hx _) (fun m u p r e g _ _ => ?_) fun _ _ _ => sub _ _
  have e : r = Tree.meetRecord t m pc arg ord (ok u.ins) (tail u p) (present u p) u := e
  rw [e] at g
  have e := e.trans (meetRecord_good g).2
  refine ⟨fits e,?_⟩
  rw [hu]
  subst e
  refine .bare (fun τ hτ => ?_) (Nat.zero_le _)
  rw [show Rec.touches _ = _ from Rec.touches_append] at hτ
  rcases List.mem_append.mp hτ with hτ | hτ
  · exact fun l hl h => met_off τ hτ l hl (Sync.sees_seen l h)
  · simp only [Rec.touches,List.zipIdx_nil,List.flatMap_nil,List.append_nil,List.mem_filterMap] at hτ
    obtain ⟨y,hy,e⟩ := hτ
    cases y with
    | acc a => obtain rfl := Option.some.inj e; exact (h u p _ hy).2
    | _ => cases e

/-- The warp's barrier that is a cue has its own label. -/
theorem warp (sub : Spells t M S q) : Spells t (some (true,i,n,pc) :: M) ((i,n,⟨pc,.warp pc,[]⟩) :: S) (Tree.barWarp t pc q) :=
  meets rfl (fun _ => ⟨by rintro _ _ _ ⟨⟩; rfl,by rintro _ _ _ _ ⟨⟩ ⟨⟩; rfl⟩) (by rintro _ ⟨⟩ _ _ _ _ ⟨⟩) (by simp) (fun _ => ⟨rfl,q,_,rfl⟩) fun _ _ => sub

theorem bars {pos : Nat} {x : Bar} (no : ∀ x ∈ M.head?, x = none) (sub : Spells t M.tail S q) : Spells t M ((i,n,⟨pos,.bar x,[]⟩) :: S) (Tree.bar t pc x q) := by
  refine meets rfl (.plain (no_mark no) (by rintro _ _ _ _ ⟨⟩ ⟨⟩)) (fun x hx _ => says_none no x hx) (fun u v e he => ?_) (fun _ => ⟨rfl,pc,q,_,rfl⟩) fun _ _ => sub
  simp [barEvs] at he
  rcases he with rfl | rfl <;> refine ⟨by simp,fun l hl => ?_⟩ <;> (obtain rfl := List.mem_singleton.mp hl; exact id)

theorem join {pos : Nat} {f : Bool} (no : ∀ x ∈ M.head?, x = none) (sub : Spells t M.tail S q) : Spells t M ((i,n,⟨pos,.join (.tc f),[]⟩) :: S) (Tree.tcWait t pc f q) := by
  refine meets rfl (.plain (no_mark no) (by rintro _ _ _ _ ⟨⟩ ⟨⟩)) (fun x hx _ => says_none no x hx) (by simp [Ev.fp]) (fun e => ⟨rfl,2,0,?_⟩) fun _ _ => sub
  rw [show _ = _ from e]; rfl

/-! ## Loads and stores -/

/-- A record of the thread's own ordinary loads. -/
theorem loads {pos w : Nat} {us : List Use} {ls : List (List Loc)} {check : Told → Pick → Prop} (hr : ∀ u ∈ us, (u.write || u.alloc) = false)
    (h : ∃ u ∈ us, u.how = none ∧ u.operand = none ∧ ∀ l ∈ ls.flatten, u.Cells t n l) : Always t M (Tree.read ls check) (Line.Fits t (i,n,⟨pos,.none,us⟩)) := by
  intro m v p r e _ _ _
  obtain ⟨u,hu,h1,h2,h3⟩ := h
  have e : r = ⟨[ls.zipIdx.map fun (l, j) => .acc ⟨l, .read .weak .ret (v.own j)⟩],[]⟩ := e
  subst e
  have shape : ∀ τ ∈ Rec.touches ⟨[ls.zipIdx.map fun (l, j) => .acc ⟨l, .read .weak .ret (v.own j)⟩],[]⟩, ∃ l ∈ ls, τ = ⟨none,l,none,false,true⟩ := by
    intro τ hτ
    simp only [Rec.touches,List.flatten_cons,List.flatten_nil,List.append_nil,List.filterMap_map,List.zipIdx_nil,List.flatMap_nil,List.mem_filterMap] at hτ
    obtain ⟨⟨a,j⟩,ha,he⟩ := hτ
    obtain rfl := Option.some.inj he
    exact ⟨a,List.fst_mem_of_mem_zipIdx ha,rfl⟩
  refine ⟨⟨rfl,trivial⟩,.of (A := []) rfl (by simp) (Nat.zero_le _) (fun τ hτ => ?_) (fun u hu w => by have := hr u hu; rw [w] at this; cases this) ?_⟩
  · obtain ⟨l,hl,rfl⟩ := shape τ hτ
    exact ⟨u,hu,by rw [(Bool.or_eq_false_iff.mp (hr u hu)).2]; rfl,h1.symm,h2.symm,by simp,fun x hx => h3 x (List.mem_flatten.mpr ⟨l,hl,hx⟩)⟩
  · refine List.pairwise_of_forall_mem_list fun a ha b hb l _ _ _ => .inl ?_
    obtain ⟨_,_,rfl⟩ := shape a ha
    obtain ⟨_,_,rfl⟩ := shape b hb
    exact ⟨rfl,rfl⟩

/-- Reads by one thread of its own: the cue may go on. -/
theorem read {pos : Nat} {us : List Use} {ls : List (List Loc)} {check : Told → Pick → Prop} (hr : ∀ u ∈ us, (u.write || u.alloc) = false)
    (h : ∃ u ∈ us, u.how = none ∧ u.operand = none ∧ ∀ l ∈ ls.flatten, u.Cells t n l) (sub : ∀ u v, Spells t M S (next u v)) :
    Spells t M ((i,n,⟨pos,.none,us⟩) :: S) (.ask (Tree.read ls check) next) :=
  .cue (.calm rfl) (loads (w := 0) hr h) fun _ _ _ => sub _ _

theorem readOn {pos : Nat} {us : List Use} {ls : List (List Loc)} {check : Told → Pick → Prop} (hr : ∀ u ∈ us, (u.write || u.alloc) = false)
    (h : ∃ u ∈ us, u.how = none ∧ u.operand = none ∧ ∀ l ∈ ls.flatten, u.Cells t n l) (sub : ∀ u v, Spells t M ((i,n,⟨pos,.none,us⟩) :: S) (next u v)) :
    Spells t M ((i,n,⟨pos,.none,us⟩) :: S) (.ask (Tree.read ls check) next) :=
  .stay ⟨rfl,hr⟩ (.calm rfl) (loads (w := 0) hr h) fun _ _ _ => sub _ _

theorem written {α β γ : Type} {ls : List α} {vs : List β} (len : ls.length ≤ vs.length) (f : α → γ) : ((ls.zip vs).map fun x => f x.1) = ls.map f := by
  conv_rhs => rw [← List.map_fst_zip len,List.map_map]
  rfl

/-- What a record that writes the cells of one use is as a cue. -/
theorem writes {u : Use} {r : Rec} {ls : List (List Loc)} {A : List Touch} {o a : _} (hu : u.how = o ∧ u.operand = none ∧ (u.write && !u.alloc) = true) (one : r.unit.length ≤ 1)
    (eq : r.touches = A ++ ls.map fun l => ⟨o,l,a,true,true⟩) (ha : a = none) (off : ∀ τ ∈ A, τ.Off)
    (cells : ∀ l, u.Cells t n l ↔ l ∈ ls.flatten) (apart : ls.Pairwise List.Disjoint) : Uses t n [u] r := by
  subst ha
  refine .of eq off one (fun τ hτ => ?_) (fun u' hu' _ l hl => ?_) ?_
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hτ
    have w := hu.2.2
    rw [Bool.and_eq_true] at w
    exact ⟨u,.head _,w.2.symm,hu.1.symm,hu.2.1.symm,fun _ => w.1,fun x hx => (cells x).mpr (List.mem_flatten.mpr ⟨l,hl,hx⟩)⟩
  · obtain rfl := List.mem_singleton.mp hu'
    obtain ⟨x,hx,hl⟩ := List.mem_flatten.mp ((cells l).mp hl)
    exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,rfl,hl⟩
  · exact List.pairwise_map.mpr (apart.imp fun h l _ h1 h2 => (h h1 h2).elim)

/-- What a record that reads by one use is as a cue. -/
theorem taken {u : Use} {us : List Use} {r : Rec} {α : Type} {ls : List α} {f : α → List Loc} {A : List Touch} {o : Option AsyncOp} {a : Option AsyncOperand}
    (hr : ∀ u ∈ us, (u.write || u.alloc) = false) (hu : u ∈ us) (h : u.how = o ∧ u.operand = a) (one : r.unit.length ≤ 1)
    (eq : r.touches = A ++ ls.map fun l => ⟨o,f l,a,false,true⟩) (off : ∀ τ ∈ A, τ.Off) (cells : ∀ x ∈ ls, ∀ l ∈ f x, u.Cells t n l) : Uses t n us r := by
  refine .of eq off one (fun τ hτ => ?_) (fun u hu w => by have := hr u hu; rw [w] at this; cases this) ?_
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hτ
    exact ⟨u,hu,by rw [(Bool.or_eq_false_iff.mp (hr u hu)).2]; rfl,h.1.symm,h.2.symm,by simp,cells l hl⟩
  · exact List.pairwise_map.mpr (List.pairwise_of_forall_mem_list fun _ _ _ _ _ _ _ _ => .inl ⟨rfl,rfl⟩)

/-- A store. -/
theorem store {pos w : Nat} {u : Use} {ls : List (List Loc)} {vs : List Nat} (hu : u.how = none ∧ u.operand = none ∧ (u.write && !u.alloc) = true) (len : ls.length ≤ vs.length)
    (cells : ∀ l, u.Cells t n l ↔ l ∈ ls.flatten) (apart : ls.Pairwise List.Disjoint) (sub : Spells t M S q) :
    Spells t M ((i,n,⟨pos,.none,[u]⟩) :: S) (Tree.store w ls vs q) := by
  refine .cue (.calm rfl) (fun m v p r e _ _ _ => ?_) fun _ _ _ => sub
  have e : r = ⟨[(ls.zip vs).map fun (l, v) => .acc ⟨l, .write .weak (v % 2 ^ (8 * w))⟩],[]⟩ := e
  subst e
  have eq : Rec.touches ⟨[(ls.zip vs).map fun (l, v) => .acc ⟨l, .write .weak (v % 2 ^ (8 * w))⟩],[]⟩ = ls.map fun l => ⟨none,l,none,true,true⟩ :=
    (Rec.touches_own (fun x : List Loc × Nat => ⟨x.1, .write .weak (x.2 % 2 ^ (8 * w))⟩) _).trans (written len fun l => (⟨none,l,none,true,true⟩ : Touch))
  exact ⟨⟨rfl,trivial⟩,writes (A := []) hu (Nat.zero_le _) eq rfl (by simp) cells apart⟩

/-! ## Tensor Memory -/

private theorem started {a : Nat} {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)} {check : Told → Pick → Prop} {u : Told} {p : Pick} {r : Rec}
    (e : (Tree.transfer t pc a op accesses check).effect m u p r) (g : r.fails = false) : r = ⟨[.issue op] :: Tree.met t m pc a false u,[accesses u]⟩ := by
  have e : r = ⟨[.issue op] :: (Tree.meetRecord t m pc a false (ArgOk a u.ins) [] true u).own,[accesses u]⟩ := e
  subst e
  have g : (Tree.meetRecord t m pc a false (ArgOk a u.ins) [] true u).fails = false := by simpa [StepOut.fails] using g
  rw [(meetRecord_good g).2,List.append_nil]

theorem tcLd {a pos : Nat} {us : List Use} {ls : List Loc} {check : Told → Pick → Prop} (no : ∀ x ∈ M.head?, x = none) (hr : ∀ u ∈ us, (u.write || u.alloc) = false)
    (h : ∃ u ∈ us, u.how = some .tcLd ∧ u.operand = some .tmem ∧ ∀ l ∈ ls, u.Cells t n l) (sub : ∀ u v, Spells t M.tail S (next u v)) :
    Spells t M ((i,n,⟨pos,.none,us⟩) :: S) (.ask (Tree.tcRead t pc a ls check) next) := by
  refine .cue (.transfer (.plain (no_mark no) (by rintro _ _ _ _ ⟨⟩ ⟨⟩)) fun x hx s => says_none no x hx) (fun m v p r e g _ _ => ⟨⟨rfl,trivial⟩,?_⟩) fun _ _ _ => sub _ _
  obtain ⟨u,hu,h1,h2,h3⟩ := h
  have e := started e g
  rw [show Item.recd _ = r from rfl,e]
  exact taken hr hu ⟨h1,h2⟩ le_rfl (Rec.touches_unit _ _ (fun x : Loc × Nat => (⟨[x.1],.read .weak (.feed .tmem) (v.unit 0 x.2)⟩ : Access Loc Nat .unit)) _) met_off
    fun x hx l hl => by obtain rfl := List.mem_singleton.mp hl; exact h3 _ (List.fst_mem_of_mem_zipIdx hx)

theorem tcSt {a pos : Nat} {u : Use} {ls : List Loc} {vs : List Nat} (no : ∀ x ∈ M.head?, x = none) (hu : u.how = some .tcSt ∧ u.operand = none ∧ (u.write && !u.alloc) = true)
    (len : ls.length ≤ vs.length) (cells : ∀ l, u.Cells t n l ↔ l ∈ ls) (apart : ls.Nodup) (sub : Spells t M.tail S q) :
    Spells t M ((i,n,⟨pos,.none,[u]⟩) :: S) (Tree.tcStore t pc a ls vs q) := by
  refine .cue (.transfer (.plain (no_mark no) (by rintro _ _ _ _ ⟨⟩ ⟨⟩)) fun x hx s => says_none no x hx) (fun m v p r e g _ _ => ⟨⟨rfl,trivial⟩,?_⟩) fun _ _ _ => sub
  have e := started e g
  rw [show Item.recd _ = r from rfl,e]
  have len : ls.length ≤ (vs.flatMap (tcUnpack false)).length := by
    have : ∀ vs : List Nat, (vs.flatMap (tcUnpack false)).length = vs.length := fun vs => by
      induction vs with
      | nil => rfl
      | cons x vs ih => rw [List.flatMap_cons,List.length_append,ih]; exact Nat.add_comm _ _
    rwa [this]
  refine writes (A := Rec.touches ⟨Tree.met t m pc a false v,[]⟩) (ls := ls.map fun l => [l]) hu le_rfl ((Rec.touches_unit _ _ (fun x : Loc × Nat => (⟨[x.1],.write .weak x.2⟩ : Access Loc Nat .unit)) _).trans ?_) rfl met_off
    (fun l => by rw [cells]; simp) (List.pairwise_map.mpr (apart.imp fun h => by simpa using Ne.symm h))
  rw [List.map_map]
  exact congrArg _ (written len fun l => (⟨some .tcSt,[l],none,true,true⟩ : Touch))

/-! ## Matrices -/

theorem mapM_eq {α β : Type} {f : α → Option β} {g : α → β} {l : List α} {ys : List β} (h : l.mapM f = some ys) (hf : ∀ a ∈ l, ∀ y, f a = some y → y = g a) : ys = l.map g := by
  induction l generalizing ys with
  | nil => simpa using h.symm
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hz,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [List.map_cons,hf a (.head _) y hy,ih hz fun a ha => hf a (.tail _ ha)]

/-- The cells that a lane reaches, the lanes having named the rows `A`. -/
theorem cells_known (h : Setup k d) {tr : Bool} {z : Nat} {ins : Offers} {A : Nat → Nat} {ls : List (List Loc)} (fit : ∀ q < 32, A q % 16 = 0 ∧ A q + 16 ≤ smBytes)
    (known : ∀ q o, ins q = some o → o.arg = adr (A q)) (hl : (env k d t).matrixCells 2 tr z ins = some ls) :
    ls = (Own.rows ⟨ln t,Nat.mod_lt _ (by decide)⟩ tr z).map fun r => (List.range 2).map fun b => sm t.1 (A r.1 + r.2 + b) := by
  rw [Env.matrixCells,Rename.flatMapM_eq] at hl
  obtain ⟨xs,hx,rfl⟩ := Option.map_eq_some_iff.mp hl
  unfold Own.rows
  rw [List.map_flatMap,List.flatMap_def,mapM_eq hx fun m hm ys hy => mapM_eq hy fun j hj fp hf => ?_]
  · simp only [List.map_map]; rfl
  · have lane : (env k d t).lane = ⟨ln t,Nat.mod_lt _ (by decide)⟩ := rfl
    rw [List.mem_range] at hj
    have low : (matrixCoord (env k d t).lane 2 tr m j).2 < 16 ∧ (matrixCoord (env k d t).lane 2 tr m j).2 % 2 = 0 := by
      have := (env k d t).lane.isLt
      cases tr <;> simp only [matrixCoord,Bool.false_eq_true,ite_true,ite_false] <;> omega
    rw [lane] at hf low
    show fp = (List.range 2).map fun b => sm t.1 (A (matrixCoord _ 2 tr m j).1 + (matrixCoord _ 2 tr m j).2 + b)
    revert low hf
    generalize matrixCoord _ 2 tr m j = z
    obtain ⟨q,off⟩ := z
    intro hf low
    dsimp only at hf low ⊢
    split at hf
    · next lt =>
      obtain ⟨o,ho,hf⟩ := Option.bind_eq_some_iff.mp hf
      have := fit q lt
      rw [known _ _ ho,adr_add,h.bytesOwn t (.inl rfl) (by simp only; omega) (by decide) (by simp only; omega) (by decide)] at hf
      exact (Option.some.inj hf).symm
    · cases hf

/-- The rows that a warp names at the line `pc` lie in shared memory. -/
def Fit (t : Thread k) (n pc : Nat) : Prop := ∀ q < 32, Own.addr (32*(t.2/32)+q) n pc % 16 = 0 ∧ Own.addr (32*(t.2/32)+q) n pc + 16 ≤ smBytes

section
variable {tr : Bool} {pos o : Nat} {rs : List Nat} {access : Told → List (List Loc) → List (Ev Loc)} {check : Told → Pick → Prop}

private theorem label (op : Own.addr t.2 n pc = o) : ∀ x ∈ (some (some (false,i,n,pc)) : Option Label), ∀ s, x.Says (wp t) ⟨ln t,Nat.mod_lt _ (by decide)⟩ ⟨s,adr o⟩ := by
  rintro _ ⟨⟩ s _ _ _ ⟨⟩
  rw [show 32*wp t + ln t = t.2 from Nat.div_add_mod _ _,op]

private theorem moved (h : Setup k d) (fit : Fit t n pc) {u : Told} {p : Pick} {r : Rec} (hM : M.head? = some (some (false,i,n,pc)))
    (e : (Tree.matrix (env k d t) t pc (adr o) tr rs.length access check).effect m u p r) (g : r.fails = false)
    (known : Known t (Tree.matrix (env k d t) t pc (adr o) tr rs.length access check) M u) :
    r = ⟨Tree.met t m pc (adr o) false u ++ [access u ((Own.rows ⟨ln t,Nat.mod_lt _ (by decide)⟩ tr rs.length).map fun r => (List.range 2).map fun b => sm t.1 (Own.addr (32*(t.2/32)+r.1) n pc + r.2 + b))],[]⟩ := by
  have e : r = Tree.meetRecord t m pc (adr o) false ((env k d t).matrixOk rs.length u.ins) (((env k d t).matrixCells 2 tr rs.length u.ins).map (access u)).toList
    ((env k d t).matrixCells 2 tr rs.length u.ins).isSome u := e
  rw [e] at g
  obtain ⟨some_,good⟩ := meetRecord_good g
  obtain ⟨ls,hl⟩ := Option.isSome_iff_exists.mp some_
  have eq := cells_known (A := fun q => Own.addr (32*(t.2/32)+q) n pc) h fit (fun q o ho => known rfl _ (by rw [hM]; rfl) q o ho _ _ _ rfl) hl
  rw [e,good,hl,eq]
  rfl

private theorem own_cells {u : Use} (hu : u.part = .own pc) (op : Own.spans t.2 n pc = (Own.rows ⟨ln t,Nat.mod_lt _ (by decide)⟩ tr rs.length).map fun r => (Own.addr (32*(t.2/32)+r.1) n pc + r.2,2)) (l : Loc) :
    u.Cells t n l ↔ l ∈ ((Own.rows ⟨ln t,Nat.mod_lt _ (by decide)⟩ tr rs.length).map fun r => (List.range 2).map fun b => sm t.1 (Own.addr (32*(t.2/32)+r.1) n pc + r.2 + b)).flatten := by
  unfold Use.Cells
  rw [hu]
  simp only [op,List.mem_map,List.mem_flatten,List.mem_range]
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,b,hb,rfl⟩; exact ⟨_,⟨r,hr,rfl⟩,List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩⟩
  · rintro ⟨_,⟨r,hr,rfl⟩,h⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hb
    exact ⟨_,⟨r,hr,rfl⟩,b,hb,rfl⟩

theorem ldm (h : Setup k d) {us : List Use} {u : Use} (op : Own.op t.2 n pc = some (.ldm tr o rs)) (fit : Fit t n pc) (hr : ∀ u ∈ us, (u.write || u.alloc) = false)
    (hu : u ∈ us) (hp : u.part = .own pc ∧ u.how = none ∧ u.operand = none) (sub : ∀ u v, Spells t M S (next u v)) :
    Spells t (some (false,i,n,pc) :: M) ((i,n,⟨pos,.none,us⟩) :: S) (.ask (Tree.matrixRead (env k d t) t pc (adr o) tr rs.length check) next) := by
  have ha : Own.addr t.2 n pc = o := by simp only [Own.addr,op]
  refine .cue (.of (.plain (by rintro _ ⟨⟩ _ _ _ ⟨⟩) (by rintro _ _ _ _ ⟨⟩ ⟨⟩)) (fun u v l o ins hm => ?_) (label ha)) (fun m v p r e g _ known => ⟨⟨rfl,trivial⟩,?_⟩) fun _ _ _ => sub _ _
  · cases hc : (env k d t).matrixCells 2 tr rs.length u.ins <;> simp [hc] at hm
  · have e := moved h fit rfl e g known
    rw [show Item.recd _ = r from rfl,e]
    refine taken (A := Rec.touches ⟨Tree.met t m pc (adr o) false v,[]⟩) hr hu hp.2 (Nat.zero_le _)
      (Rec.touches_append.trans (congrArg _ (Rec.touches_own (fun x : List Loc × Nat => (⟨x.1,.read .weak .ret (v.own (2+x.2))⟩ : Access Loc Empty .thread)) _))) met_off fun x hx l hl => ?_
    refine (own_cells hp.1 (by simp only [Own.spans,op]; rfl) l).mpr (List.mem_flatten.mpr ⟨_,List.fst_mem_of_mem_zipIdx hx,hl⟩)

theorem stm (h : Setup k d) {u : Use} {ws : List Nat} (op : Own.op t.2 n pc = some (.stm tr o rs)) (fit : Fit t n pc) (len : ws.length = rs.length)
    (apart : (Own.spans t.2 n pc).Pairwise fun a b => a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1)
    (hp : u.part = .own pc ∧ u.how = none ∧ u.operand = none ∧ (u.write && !u.alloc) = true) (sub : Spells t M S q) :
    Spells t (some (false,i,n,pc) :: M) ((i,n,⟨pos,.none,[u]⟩) :: S) (Tree.matrixStore (env k d t) t pc (adr o) tr rs.length ws q) := by
  have ha : Own.addr t.2 n pc = o := by simp only [Own.addr,op]
  refine .cue (.of (.plain (by rintro _ ⟨⟩ _ _ _ ⟨⟩) (by rintro _ _ _ _ ⟨⟩ ⟨⟩)) (fun u v l o ins hm => ?_) (label ha)) (fun m v p r e g _ known => ⟨⟨rfl,trivial⟩,?_⟩) fun _ _ _ => sub
  · cases hc : (env k d t).matrixCells 2 tr rs.length u.ins <;> simp [hc] at hm
  · have e := moved h fit rfl e g known
    rw [show Item.recd _ = r from rfl,e]
    have sp : Own.spans t.2 n pc = (Own.rows ⟨ln t,Nat.mod_lt _ (by decide)⟩ tr rs.length).map fun r => (Own.addr (32*(t.2/32)+r.1) n pc + r.2,2) := by simp only [Own.spans,op]; rfl
    refine writes (A := Rec.touches ⟨Tree.met t m pc (adr o) false v,[]⟩) hp.2 (Nat.zero_le _)
      (Rec.touches_append.trans (congrArg _ ((Rec.touches_own (fun x : List Loc × Nat => (⟨x.1,.write .weak x.2⟩ : Access Loc Empty .thread)) _).trans (written ?_ fun l => (⟨none,l,none,true,true⟩ : Touch))))) rfl met_off
      (own_cells hp.1 sp) ?_
    · have two : ∀ (f : Nat → Nat → Nat) (ws : List Nat), (ws.flatMap fun w => (List.range 2).map (f w)).length = 2*ws.length := fun f ws => by
        induction ws with
        | nil => rfl
        | cons x ws ih => rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_range,List.length_cons]; omega
      have rows : ∀ z, (Own.rows ⟨ln t,Nat.mod_lt _ (by decide)⟩ tr z).length = 2*z := fun z => by
        unfold Own.rows
        induction z with
        | zero => rfl
        | succ z ih => rw [List.range_succ (n := z),List.flatMap_append,List.length_append,ih]; simp; omega
      rw [List.length_map,rows,two,len]
    · rw [sp,List.pairwise_map] at apart
      refine List.pairwise_map.mpr (apart.imp fun {a b} h l h1 h2 => ?_)
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h1
      obtain ⟨y,hy,e⟩ := List.mem_map.mp h2
      rw [List.mem_range] at hx hy
      simp only [sm,Loc.byte.injEq] at e
      dsimp only at h
      omega
end

/-- The bytes of a load or a store of the thread's own. -/
theorem own_run {u : Use} {w : Nat} {z : Nat} (hu : u.part = .own pc) (op : Own.spans t.2 n pc = (List.range z).map fun i => (o+i*w,w)) (l : Loc) : u.Cells t n l ↔ l ∈ (cells t.1 w o z).flatten := by
  unfold Use.Cells cells
  rw [hu]
  simp only [op,List.mem_map,List.mem_flatten,List.mem_range]
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,b,hb,rfl⟩; exact ⟨_,⟨r,hr,rfl⟩,List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩⟩
  · rintro ⟨_,⟨r,hr,rfl⟩,h⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hb
    exact ⟨_,⟨r,hr,rfl⟩,b,hb,rfl⟩

theorem cells_apart {c w o z : Nat} : (cells c w o z).Pairwise List.Disjoint := by
  refine List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} h l h1 h2 => ?_)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h1
  obtain ⟨y,hy,e⟩ := List.mem_map.mp h2
  rw [List.mem_range] at hx hy
  simp only [sm,Loc.byte.injEq] at e
  have : (a+1)*w ≤ b*w := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul] at this
  omega

end Spells
end Tree
end Lachesis.GatedDelta
