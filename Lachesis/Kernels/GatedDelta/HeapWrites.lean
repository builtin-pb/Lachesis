import Kernels.GatedDelta.HeapSaves
import Kernels.GatedDelta.Alike

/-! # The kernel's writes of the host's memory

They are the copies of half tiles by warp 11, the stores of the rows by warps 4 to 7, and the edits of the maps. A complete
run has each copy and each store. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Output Paths
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {e r w w' : H.E} {l : Loc} {s : Half} {i q a v v' : Nat} {x : Tree.Item}

/-- What an item did is its action's effect. -/
theorem Scene.Books.effect (K : σ.Books) (hx : (σ.tags t)[a]? = some (some x)) : x.act.effect x.m x.told x.pick x.recd := by
  have hr := σ.item hx
  have lt := (List.getElem?_eq_some_iff.mp hr).1
  rw [← K.whole] at lt
  rcases K.L.step hr lt.le with ⟨-,h,-⟩ | ⟨y,e,h,-,-,⟨-,h',-⟩ | ⟨h',-⟩⟩
  · rw [K.tags,hx] at h; cases h
  · rw [K.tags,hx] at h'
    obtain rfl := Option.some.inj (Option.some.inj h')
    exact h
  · omega

/-- An event of a thread's own is of one of its items. -/
theorem Scene.event {n p : Nat} {y : Ev Loc} (σ : Scene H) (ev : H.X.ev e = .own t (t',n) p y) : t' = t ∧ ∃ j x, (σ.tags t)[n]? = some (some x) ∧ (x.recd.own[p]?).bind (·[j]?) = some y ∧ Protocol.name H e = .own t n p j := by
  obtain ⟨n',j,e1,nm,h⟩ := Prog.own_name (Protocol.names H) ev
  cases e1
  obtain ⟨rc,hr,hb⟩ := Option.bind_eq_some_iff.mp h
  have lt : n < (σ.tags t).length := by rw [σ.size]; exact (List.getElem?_eq_some_iff.mp hr).1
  have hg := List.getElem?_eq_getElem lt
  cases hx : (σ.tags t)[n] with
  | none =>
    rw [hx] at hg
    cases (σ.still hg).symm.trans hr
    simp at hb
  | some x =>
    rw [hx] at hg
    obtain rfl := Option.some.inj ((σ.item hg).symm.trans hr)
    exact ⟨rfl,j,x,hg,hb,nm⟩

/-! ## The rows -/

/-- The pair `q` of numbers of the thread's row, where the task `i` leaves it. -/
def State.word2 (t : Thread k) (i q : Nat) : List Loc := gl k (stateAt k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (t.2 - 128) (2*q)) 8

/-- The thread `t` saves the pair `q` of its row in the task `i`: `w` stores `v`. -/
structure Scene.Saved (σ : Scene H) (t : Thread k) (i q : Nat) (w : H.E) (v : Nat) : Prop where
  warp : 4 ≤ wp t ∧ wp t < 8
  task : i < tasks k t.1
  pair : q < 64
  ev : ∃ a p, H.X.ev w = .own t (t,a) p (.acc ⟨State.word2 t i q,.write .weak v⟩)

theorem State.Stores.recd {act : Action} {g m : Nat} {u : Told} {p : Pick} {rc : Rec} (h : State.Stores d t i g act) (e : act.effect m u p rc) :
    ∃ v : Nat → Nat, rc = ⟨[(List.range 4).map fun y => .acc ⟨State.word2 t i (4*g+y),.write .weak (v y)⟩],[]⟩ := by
  obtain ⟨-,-,pc,F,rs,hr,rfl⟩ := h
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, rs = [a,b,c,d] := by
    match rs, hr with
    | [a,b,c,d], _ => exact ⟨a,b,c,d,rfl⟩
  refine ⟨fun y => F ([a,b,c,d].getD y 0) % 2^64,?_⟩
  rw [show rc = ⟨[(((State.pairs k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (State.seat t) (g/4) (g%4)).zip ([a,b,c,d].map F)).map fun (l,v) => .acc ⟨l,.write .weak (v % 2^(8*8))⟩)],[]⟩ from e]
  simp only [State.pairs,show List.range 4 = [0,1,2,3] from rfl,List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left,show 4*(g/4)+g%4 = g by omega]
  rfl

theorem State.word2_inj (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1) {i' q' : Nat} (hi' : i' < tasks k t.1) (hq : q < 64) (hq' : q' < 64) (s : Setup k d) (e : State.word2 t i q = State.word2 t i' q') : i = i' ∧ q = q' := by
  have b := (State.seat_warp hw).1
  unfold State.seat at b
  have hb := s.seq_lt t.1.isLt hi
  obtain ⟨m1,m2⟩ := pair_bounds (k := k) (slot := writeSlot k (seqNo k t.1 i)) (head_lt k t.1 i) b hq
  obtain ⟨-,len,-⟩ := s.gl_get (s.state_buffer (s.host.indices _ hb).1) m1 m2
  have hl := List.getElem_mem (l := gl k _ 8) (n := 0) (by rw [len]; decide)
  obtain ⟨e1,e2,-,e4⟩ := s.pair_inj hb (head_lt ..) b hq (s.seq_lt t.1.isLt hi') (head_lt ..) b hq' hl (show _ ∈ State.word2 t i' q' from e ▸ hl)
  exact ⟨(s.task_inj t.1.isLt t.1.isLt (by unfold seqNo at e1; unfold headNo at e2; omega)).2,e4⟩

/-- The items of a thread of warps 4 to 7 that store its row, in a complete run all of them. -/
theorem Scene.Books.labels (K : σ.Books) (hw : 4 ≤ wp t ∧ wp t < 8) : ∃ S lab, State.Labels d t S (σ.tags t) lab ∧ ((k.prog d).Complete H.runs → ∀ {i g}, i < tasks k t.1 → g < 16 → (i,g) ∈ S) := by
  have nd : ((List.range (tasks k t.1)).flatMap fun i => (List.range 16).map fun g => (i,g)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => List.nodup_range.map fun a b h => by simpa using h,List.nodup_range.imp fun {a b} hab => ?_⟩
    intro x h1 h2
    obtain ⟨_,-,rfl⟩ := List.mem_map.1 h1
    obtain ⟨_,-,h⟩ := List.mem_map.1 h2
    exact hab (Prod.mk.inj h).1.symm
  obtain ⟨S₁,S₂,lab,e,rest,h⟩ := State.Saves.along (d := d) (t := t) (K.halt t).path nd (State.Saves.root _ hw (by
    change State.Saves d t _ (bodyOf d t)
    unfold bodyOf
    have : wp t = 4 ∨ wp t = 5 ∨ wp t = 6 ∨ wp t = 7 := by omega
    rw [show role (wp t) = .state by rcases this with h | h | h | h <;> rw [h] <;> rfl]
    exact State.Saves.tree d t))
  rw [K.tags] at h
  refine ⟨S₁,lab,h,fun c i g hi hg => ?_⟩
  rw [K.over c t] at rest
  cases rest
  rw [List.append_nil] at e
  rw [← e]
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨g,List.mem_range.mpr hg,rfl⟩⟩

/-- An item that stores a group of the row has its four pairs. -/
theorem Scene.Books.group (K : σ.Books) (hw : 4 ≤ wp t ∧ wp t < 8) {g : Nat} (hx : (σ.tags t)[a]? = some (some x)) (h : State.Stores d t i g x.act) {y : Nat} (hy : y < 4) : ∃ w v, σ.Saved t i (4*g+y) w v := by
  obtain ⟨v,e⟩ := h.recd (K.effect hx)
  obtain ⟨w,hw'⟩ := σ.here (t := t) (i := a) (p := 0) (j := y) (z := .acc ⟨State.word2 t i (4*g+y),.write .weak (v y)⟩) (by rw [ownAt,σ.item hx,e]; simp [hy])
  exact ⟨w,v y,hw,h.1,by have := h.2.1; omega,_,_,hw'⟩

/-- What a thread of these stores to the host's memory is a pair of its row. -/
theorem Scene.Books.stores (K : σ.Books) {S : List (Nat × Nat)} {lab : Nat → Option (Nat × Nat)} (L : State.Labels d t S (σ.tags t) lab) {n p o m : Nat} {A : Access Loc Empty .thread} (ev : H.X.ev w = .own t (t,n) p (.acc A)) (wr : A.op.writes = true) (hl : .heap o m ∈ A.fp) :
    ∃ i q v, i < tasks k t.1 ∧ q < 64 ∧ A = ⟨State.word2 t i q,.write .weak v⟩ ∧ Protocol.name H w = .own t n 0 (q%4) ∧ lab n = some (i,q/4) := by
  obtain ⟨-,j,x,hx,hb,nm⟩ := σ.event ev
  obtain ⟨ys,h1,h2⟩ := Option.bind_eq_some_iff.mp hb
  have eff := K.effect hx
  cases hs : lab n with
  | none => exact (L.mute hx hs eff A (List.mem_flatten.mpr ⟨ys,List.mem_of_getElem? h1,List.mem_of_getElem? h2⟩) wr _ hl o m rfl).elim
  | some s =>
    obtain ⟨-,x',hx',is⟩ := L.stores hs
    obtain rfl := Option.some.inj (Option.some.inj (hx.symm.trans hx'))
    obtain ⟨v,e⟩ := is.recd eff
    rw [e] at h1
    cases p with
    | succ p => simp at h1
    | zero =>
      cases h1
      rw [List.getElem?_map] at h2
      obtain ⟨y,hy,h2⟩ := Option.map_eq_some_iff.mp h2
      obtain ⟨lt,rfl⟩ : j < 4 ∧ j = y := by simpa [List.getElem?_eq_some_iff] using hy
      have := is.2.1
      exact ⟨s.1,4*s.2+j,v j,is.1,by omega,(Ev.acc.inj h2).symm,by rw [show (4*s.2+j)%4 = j by omega]; exact nm,by rw [show (4*s.2+j)/4 = s.2 by omega]⟩

/-- **Who stores a byte of the pool saves a pair of its row.** -/
theorem Scene.Books.saver (K : σ.Books) (he : (k.prog d).Executes H.runs H.X) (hx : Belongs k .pool l) (hi : ¬H.X.IsInit w) (hw : H.X.Writes w) (hl : H.X.In w l) : ∃ t i q v, σ.Saved t i q w v := by
  obtain ⟨n,o,rfl⟩ : ∃ n o, l = .heap n o := by obtain ⟨_,_,h⟩ := hx; obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte h; exact ⟨_,_,rfl⟩
  obtain ⟨t,a,u⟩ := K.L.host (walks_kept H.setup) (fun _ _ => .all he _ _) hi hl
  obtain ⟨p,A,-,-,ev,-,hl',wp_,-⟩ := u.row hl hx
  obtain ⟨S,lab,L,-⟩ := K.labels wp_
  obtain ⟨i,q,v,h1,h2,rfl,-⟩ := K.stores L ev (by simpa [Exec.Writes,Exec.acc?,ev] using hw) hl'
  exact ⟨t,i,q,v,wp_,h1,h2,_,_,ev⟩

/-- A pair of a row is saved once in a task. -/
theorem Scene.Saved.one (K : σ.Books) (h : σ.Saved t i q w v) (h' : σ.Saved t i q w' v') : w = w' ∧ v = v' := by
  have s := H.setup
  obtain ⟨S,lab,L,-⟩ := K.labels h.warp
  have key {w v} (h : σ.Saved t i q w v) : ∃ n, Protocol.name H w = .own t n 0 (q%4) ∧ lab n = some (i,q/4) := by
    obtain ⟨n,p,ev⟩ := h.ev
    have b := (State.seat_warp h.warp).1
    have hb := s.seq_lt t.1.isLt h.task
    obtain ⟨m1,m2⟩ := pair_bounds (k := k) (slot := writeSlot k (seqNo k t.1 i)) (head_lt k t.1 i) b h.pair
    obtain ⟨-,len,get⟩ := s.gl_get (s.state_buffer (s.host.indices _ hb).1) m1 m2
    have hg := List.getElem?_eq_getElem (l := gl k _ 8) (i := 0) (by rw [len]; decide)
    obtain ⟨_,_,_,_,_,e⟩ := allocLoc_byte ((get _ _).1 hg).2
    obtain ⟨i',q',v',h1,h2,e,nm,is⟩ := K.stores L ev rfl (show Loc.heap _ _ ∈ State.word2 t i q from e ▸ List.mem_of_getElem? hg)
    obtain ⟨rfl,rfl⟩ := State.word2_inj h.warp h.task h1 h.pair h2 s (Access.mk.inj e).1
    exact ⟨n,nm,is⟩
  obtain ⟨n,nm,is⟩ := key h
  obtain ⟨n',nm',is'⟩ := key h'
  obtain rfl := L.one is is'
  obtain rfl := Protocol.name_inj H (nm.trans nm'.symm)
  obtain ⟨_,_,e⟩ := h.ev
  obtain ⟨_,_,e'⟩ := h'.ev
  rw [e] at e'; cases e'
  exact ⟨rfl,rfl⟩

/-! ## The tiles -/

/-- Half tiles of the block that store a byte in common are one. -/
theorem Output.Half.same {s' : Half} (set : Setup k d) (of : s.Of k t.1) (of' : s'.Of k t'.1) (hl : l ∈ s.tile k t.1) (hl' : l ∈ s'.tile k t'.1) : t.1 = t'.1 ∧ s = s' := by
  obtain ⟨e1,e2,e3,e4⟩ := set.out_overlap (set.seq_lt t.1.isLt of.task) (head_lt ..) of.half (set.seq_lt t'.1.isLt of'.task) (head_lt ..) of'.half hl hl'
  obtain ⟨e5,e6⟩ := set.task_inj t.1.isLt t'.1.isLt (i := s.i) (i' := s'.i) (by unfold seqNo at e1; unfold headNo at e2; omega)
  refine ⟨Fin.ext e5,?_⟩
  cases s; cases s'; simp_all

/-- **In a complete run warp 11 sends each half tile that has a row.** -/
theorem Scene.Books.sent (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (c : (k.prog d).Complete H.runs) (hw : wp t = 11) (of : s.Of k t.1) (some_ : 64*s.j < GatedDelta.rows k (seqNo k t.1 s.i)) : ∃ w r, σ.Sent t s w r := by
  have set := H.setup
  obtain ⟨o,S₁,S₂,e,rest,every,item⟩ := (H.sends hw none).along (K.halt t).path
  rw [K.over c t] at rest
  cases rest
  rw [List.append_nil] at e
  have mem : s ∈ S₁ := by
    rw [← e]
    refine List.mem_flatMap.mpr ⟨s.i,List.mem_range.mpr of.task,List.mem_flatMap.mpr ⟨s.j,List.mem_range.mpr of.chunk,?_⟩⟩
    obtain ⟨i,j,u⟩ := s
    have := of.half
    simp only [List.mem_cons,List.not_mem_nil,or_false,Half.mk.injEq,true_and]
    dsimp only at this ⊢; omega
  obtain ⟨a,x,hx,act⟩ := every s mem
  rw [K.tags] at hx
  obtain ⟨kind,eff,good⟩ := K.item hw hx
  have rec_ := box_record of set act eff good
  have hb := set.seq_lt t.1.isLt of.task
  obtain ⟨l,hl⟩ : ∃ l, l ∈ s.tile k t.1 := ⟨_,List.mem_map_of_mem (a := (0,0,0)) (mem_inside.mpr ⟨mem_idx.mpr (by decide),by unfold rowEnd; unfold GatedDelta.rows at some_; dsimp only; omega⟩)⟩
  have bx := set.tile_within (j := 3) (set.start_le hb) (head_lt ..) of.half hl
  obtain ⟨n,m,rfl⟩ : ∃ n m, l = .heap n m := by obtain ⟨_,_,h⟩ := bx; obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte h; exact ⟨_,_,rfl⟩
  have there : ∀ {s' : Half}, x.recd = Walk.stored k t.1 (rowEnd k t.1 s'.i) (headNo k t.1 s'.i) (start k (seqNo k t.1 s'.i) + 64*s'.j) s'.u (s'.base k t.1) x.told → (⟨s'.tile k t.1,.copy 1⟩ : Access Loc Nat .unit) ∈ x.recd.unit.flatten := fun h => by
    rw [h]; exact List.mem_flatten.mpr ⟨_,.head _,.tail _ (.tail _ (.head _))⟩
  obtain ⟨w,i,r,f,h1,-,h2,h3⟩ := Walk.transfer_events he ((σ.item hx).trans (congrArg some rec_))
  rcases kind with still | ⟨s',of',act',last⟩
  · exact (still eff _ (there rec_) rfl _ hl n m rfl).elim
  have tiles : s'.tile k t.1 = s.tile k t.1 := by
    have := rec_.symm.trans (box_record of' set act' eff good)
    simp only [Walk.stored,Walk.transferred,StepOut.mk.injEq,List.cons.injEq,List.cons_append,List.nil_append,Access.mk.injEq] at this
    exact this.2.1.2.2.1.1.symm
  obtain rfl : s = s' := (Half.same set of of' hl (tiles ▸ hl)).2
  exact ⟨w,r,hw,of,⟨i,_,h2,h3⟩,fun l h => K.source_time hσ hw of hx act last h3 h1 h⟩

/-! ## All of them -/

/-- The writes of the host's memory in a complete run. -/
def Scene.Books.writes (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (c : (k.prog d).Complete H.runs) : Writes k H.X where
  send b h j u w i r o z := ∃ (t : Thread k) (s : Half), σ.Sent t s w r ∧ H.X.ev w = .unit i ⟨s.tile k t.1,.copy r⟩ ∧ seqNo k t.1 s.i = b ∧ headNo k t.1 s.i = h ∧ s.j = j ∧ s.u = u ∧ s.base k t.1 = o ∧ t.1.val = z
  save b h e q w v := ∃ (t : Thread k) (i : Nat), σ.Saved t i q w v ∧ seqNo k t.1 i = b ∧ headNo k t.1 i = h ∧ t.2.val - 128 = e
  sent := by
    rintro _ _ _ _ w i r _ _ ⟨t,s,S,ev,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨i',v,h1,h2⟩ := S.unit
    rw [ev] at h1; cases h1
    exact ⟨H.setup.seq_lt t.1.isLt S.of.task,head_lt ..,S.of.half,ev,v,h2⟩
  saved := by
    rintro _ _ _ q w v ⟨t,i,S,rfl,rfl,rfl⟩
    obtain ⟨a,p,ev⟩ := S.ev
    exact ⟨H.setup.seq_lt t.1.isLt S.task,head_lt ..,(State.seat_warp S.warp).1,S.pair,t,a,p,ev⟩
  sends := by
    intro b hb h hh j hj u hu
    obtain ⟨c',hc,i,hi,rfl,rfl⟩ := H.setup.cover hb hh
    let t : Thread k := (⟨c',hc⟩,⟨352,by rw [H.setup.nthreads]; decide⟩)
    have of : (⟨i,j,u⟩ : Half).Of k t.1 := ⟨hi,by change j < 2*((GatedDelta.rows k (seqNo k c' i) + 127)/128); omega,hu⟩
    obtain ⟨w,r,S⟩ := K.sent hσ he c (t := t) (show 352/32 = 11 from rfl) of hj
    obtain ⟨i',v,h1,-⟩ := S.unit
    exact ⟨w,i',r,_,_,t,_,S,h1,rfl,rfl,rfl,rfl,rfl,rfl⟩
  saves := by
    intro b hb h hh e he' q hq
    obtain ⟨c',hc,i,hi,rfl,rfl⟩ := H.setup.cover hb hh
    let t : Thread k := (⟨c',hc⟩,⟨128+e,by rw [H.setup.nthreads]; omega⟩)
    have hw : 4 ≤ wp t ∧ wp t < 8 := by change 4 ≤ (128+e)/32 ∧ (128+e)/32 < 8; omega
    obtain ⟨S,lab,L,all⟩ := K.labels hw
    obtain ⟨a,ha⟩ := L.every _ (all c hi (g := q/4) (by omega))
    obtain ⟨-,x,hx,is⟩ := L.stores ha
    obtain ⟨w,v,S⟩ := K.group hw hx is (y := q%4) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at S
    exact ⟨w,v,t,i,S,rfl,rfl,by change 128+e-128 = e; omega⟩
  all := by
    intro w l hw hi hl hg
    obtain ⟨n,o,rfl⟩ : ∃ n o, l = .heap n o := by
      rw [H.graph.space] at hg
      rcases K.L.place (walks_kept H.setup) (.all he) hl hi with h | ⟨h,-⟩ | ⟨-,-,h⟩ | ⟨t,⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl | rfl | h | ⟨_,-,h⟩⟩
      · unfold Data at h
        split at h
        · cases hg
        · cases hg
        · exact h.elim
      · exact h
      · exact (h hw).elim
      · cases hg
      · cases hg
      · cases hg
      · cases hg
      · obtain ⟨_,-,rfl⟩ := List.mem_map.1 h; cases hg
      · obtain ⟨_,_,rfl⟩ := mb_mem.1 h; cases hg
    obtain ⟨t,a,u⟩ := K.L.host (walks_kept H.setup) (fun _ _ => .all he _ _) hi hl
    obtain ⟨x,hx,hm⟩ := u.touches hl
    have hm := hm.resolve_right (not_not_intro hw)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · obtain ⟨t,s,r,S⟩ := K.sender hσ he hx hi hw hl
      obtain ⟨i,v,h1,-⟩ := S.unit
      exact .inl ⟨_,_,_,_,i,r,_,_,t,s,S,h1,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · obtain ⟨t,i,q,v,S⟩ := K.saver he hx hi hw hl
      exact .inr (.inl ⟨_,_,_,q,v,t,i,S,rfl,rfl,rfl⟩)
    · obtain ⟨q,h⟩ := u.box hl hx
      exact .inr (.inr ⟨t.1,t.1.isLt,q,q.isLt,h⟩)

/-- **A complete run writes only the output, the slots that are written and the workspace.** -/
theorem confined (H : History k d) (he : (k.prog d).Executes H.runs H.X) (c : (k.prog d).Complete H.runs) : Confined k H.X := by
  obtain ⟨σ,hσ,-,-,⟨K⟩⟩ := scene H he
  exact (K.writes hσ he c).confined H.setup

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Books.writes
#print axioms Lachesis.GatedDelta.confined
