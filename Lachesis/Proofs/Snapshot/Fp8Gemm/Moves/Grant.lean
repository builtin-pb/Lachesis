import Proofs.Snapshot.Fp8Gemm.Moves.Hand

/-! # The allocation holds nobody

The leader's grant finds both allocators as the launch left them, so it has room; it finds the hand-over byte 0, sets
it, and the follower's first lane finds it set and clears it, for which the leader may wait. Then both warps' last wait
counts the performing lane's second arrival. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Iterations Inputs CLC Grant

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {r : Fin 4} {l : Fin 32} {i j k n st : Nat}
local notation "T" => place h u
local notation "S(" y "," k ")" => Trace.st (View.run v (place h u y)) k

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem grant_sites : onlyAt 813 814 [813] program.body ∧ onlyAt 810 813 [] program.body ∧ Trace.Score.scan 810 813 [] program.body ∧
    intact 810 813 [] program.body ∧ Trace.meeting program.body 813 :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩

theorem grant_gather : Gathers v 813 := by
  intro t k out row pc blocks
  rcases granted v row (by rintro rfl; simp [Blocks] at blocks) pc with ⟨⟨i,rfl⟩,_⟩|⟨mt,mid,w,_,rfl,_⟩
  · simp [Blocks,meetEv] at blocks
  exact ⟨_,_,_,rfl⟩

include f

/-- Every MMA warp comes to the allocation together. -/
theorem grant_line (r : Fin 4) : ∃ g : Fin 32 → Nat, Level f r 0 g ∧ ∀ l, S(mma r l,g l).pc = 813 := by
  exact lined f (level_entry f (r := r) (w := 0) (mma_role r)) (fun l => (opened f (mma_role (h := h) (u := u) r l)).2)
    grant_sites.2.1 grant_sites.2.2.1 grant_sites.2.2.2.1

/-- An allocation is made at one record. -/
theorem grant_once {t : Thread ℓ} {k k' : Nat} (live : k < (C.runs t).length) (live' : k' < (C.runs t).length)
    (pc : ((v.run t).st k).pc = 813) (pc' : ((v.run t).st k').pc = 813) : k = k' :=
  (v.run t).once (real f t) Grant.single (Cells.onward 813 (by decide)) live live' pc pc'

/-- What the performing lane of rank `r` does at its record of the allocation. -/
theorem grant_row {g : Fin 32 → Nat} (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 813) :
    ∃ mt mid w, Given r (T (mma r 0)).1 (T (mma (across r) 0)).1 (((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets) mid ∧
      (C.runs (T (mma r 0)))[g 0]? = some ⟨syncEvs ((ℓ.prog program).env (T (mma r 0))) S(mma r 0,g 0) (Nat.pair 512 (base (ℓ.clusters.rank (Fin.val (T (mma r 0)).1)) 384)) false mt ++
        (mid ++ [last (((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets) w]),[]⟩ ∧
      (g 0 = f.stop (mma r 0) → C.Waiting (T (mma r 0)) (f.stop (mma r 0))) := by
  obtain ⟨out,row,live,wait,spoken⟩ := first_row f here at_ grant_sites.1
  have lane : (T (mma r 0)).2.val % 32 = 0 := place_lane h u (mma r 0)
  have rank : ℓ.clusters.rank (T (mma r 0)).1 = r := place_rank h u _
  have ne : out ≠ ⟨[],[]⟩ := by
    intro empty
    have valid := real f _ row
    have run := Flow.took (by rw [at_ 0]; exact Iterations.Mma.grant) rfl valid.fault valid
    obtain ⟨hx,hn⟩ := Iterations.Mma.grantArgs v live.le (at_ 0)
    rcases (paired h (t := T (mma r 0))).record hx hn (space h) run with ⟨⟨i,eq⟩,_⟩|⟨mt,mid,w,_,eq,_⟩ <;>
      rw [empty] at eq <;> simp [syncEvs] at eq
  rcases granted v row ne (at_ 0) with ⟨⟨i,eq⟩,bad⟩|⟨mt,mid,w,given,eq,_⟩
  · rcases spoken with ok|ok
    · rw [bad] at ok; cases ok
    rw [eq] at ok; simp [Blocks,meetEv] at ok
  rw [ite_eq_left lane,rank,mate_place r 0 0] at given
  exact ⟨mt,mid,w,given,by rw [row,eq],wait⟩

omit f in
theorem across_across : ∀ r : Fin 4, across (across r) = r := by decide
omit f in
/-- The performing lane of a CTA. -/
theorem performer {t : Thread ℓ} (lane : t.2.val = 0) (cta : t.1.val = (T (mma r 0)).1.val) : t = T (mma r 0) :=
  Prod.ext (Fin.ext cta) (Fin.ext (by rw [lane]; simp [place,mma]))

/-- A change of an allocator past the follower's allocation comes after the leader's 1. -/
theorem follower_after {g : Fin 32 → Nat} (odd : r.val%2 = 1) (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 813)
    {e : {e // C.D e}} {fp : List Loc} {o : Op Empty .thread} (ev : C.H.ev e = .own (T (mma r 0)) (T (mma r 0),j) st (.acc ⟨fp,o⟩))
    (writes : o.writes = true) (held' : o.reads = true ∨ o.scope?.isSome = true) (after : g 0 < j ∨ g 0 = j ∧ 2 < st) :
    ∃ q w y, C.H.ev q = .own (T (mma r 0)) (T (mma r 0),g 0) 2 (.acc ⟨[.hand (T (mma (across r) 0)).1.val],
        .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) y⟩) ∧
      C.H.rf w (.hand (T (mma (across r) 0)).1.val) q ∧ ∃ k, S(mma (across r) 0,k).pc = 813 ∧ k < (C.runs (T (mma (across r) 0))).length ∧
        C.H.ev w = .own (T (mma (across r) 0)) (T (mma (across r) 0),k) 6
          (.acc ⟨[.hand (T (mma (across r) 0)).1.val],.write (.strong .relaxed .cluster) 1⟩) := by
  obtain ⟨mt,mid,w,given,row,_⟩ := grant_row f here at_
  cases given with
  | even lead => omega
  | @odd b w' _ =>
  obtain ⟨q,_,evq⟩ := returned (k := g 0) (m := 2) (n := 0) f.aligned ev after (x := ⟨[.hand (T (mma (across r) 0)).1.val],
    .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) (.num (b+1))⟩) (by rw [ownAt,row]; rfl)
  obtain ⟨w,t,k,rf,cta,_,lane,pc,live,evw⟩ := found_set f.aligned evq
  obtain rfl := performer (h := h) (u := u) lane cta
  exact ⟨q,w,_,evq,rf,k,pc,live,evw⟩

/-- **The leader's grant has room.** -/
theorem has_room {g g' : Fin 32 → Nat} (even : r.val%2 = 0) (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 813)
    (here' : Level f (across r) 0 g') (at' : ∀ l, S(mma (across r) l,g' l).pc = 813) {b : C.E} (pause : C.X.WaitsAt C.D b)
    (pos : C.name b = .own (T (mma r 0)) (g 0) st 0) (stage : st = 2 ∨ st = 3) : False := by
  obtain ⟨mt,mid,w,given,row,_⟩ := grant_row f here at_
  have live := (List.getElem?_eq_some_iff.mp row).1
  cases given with
  | odd lead => omega
  | @even b₀ v' pv x z cs _ fit whole more tail =>
  have two : ownAt C.runs (T (mma r 0)) (g 0) 2 0 = some (.acc ⟨[.alloc (T (mma r 0)).1.val],
      .rmw .weak (.alloc b₀ 16) (some (.wait (.room 16))) v'⟩) := by rw [ownAt,row]; rfl
  have three : ownAt C.runs (T (mma r 0)) (g 0) 3 0 = some (.acc ⟨[.alloc (T (mma (across r) 0)).1.val],
      .rmw .weak (.alloc b₀ 16) (some (.wait (.room 16))) pv⟩) := by rw [ownAt,row]; rfl
  obtain ⟨x₀,atB,blocksB,evb⟩ : ∃ y : Access Loc Empty .thread, ownAt C.runs (T (mma r 0)) (g 0) st 0 = some (.acc y) ∧ y.op.blocks = true ∧
      ∃ m w, y = ⟨[.alloc m],.rmw .weak (.alloc b₀ 16) (some (.wait (.room 16))) w⟩ := by
    rcases stage with rfl|rfl
    · exact ⟨_,two,rfl,_,_,rfl⟩
    exact ⟨_,three,rfl,_,_,rfl⟩
  obtain ⟨m,wb,rfl⟩ := evb
  have evb := Prog.ev_own C.index.atName pos atB
  have key : C.X.grant? b = some ((T (mma r 0),(T (mma r 0),g 0)),16) := by simp [Exec.grant?,evb]
  /- An event kept beyond the grant would have kept the grant. -/
  have never {e : {e // C.D e}} {fp : List Loc} {o : Op Empty .thread} {j s' : Nat}
      (ev : C.H.ev e = .own (T (mma r 0)) (T (mma r 0),j) s' (.acc ⟨fp,o⟩)) (writes : o.writes = true)
      (held' : o.reads = true ∨ o.scope?.isSome = true) (after : g 0 < j ∨ g 0 = j ∧ 3 < s') : False := by
    obtain ⟨q,posq,_⟩ := returned (k := g 0) (m := st) (n := 0) f.aligned ev (after.imp id fun h => ⟨h.1,by omega⟩) atB
    rw [f.aligned] at posq
    exact pause.1 (C.index.inj (posq.trans pos.symm) ▸ q.2)
  have first {j : Nat} {t : Thread ℓ} (pc : ((v.run t).st j).pc = 1026 ∨ ((v.run t).st j).pc = 1080) {r' : Fin 4} (eq : t = T (mma r' 0))
      {g : Fin 32 → Nat} (here : Level f r' 0 g) (at_ : ∀ l, S(mma r' l,g l).pc = 813) : g 0 < j := by
    subst eq
    by_contra! le
    have cut := (here.reached 0).trans (f.cursor (mma r' 0)).bound
    have := (v.run (T (mma r' 0))).past_head Grant.single (by omega) le cut
    rw [at_ 0] at this
    omega
  refine Exec.grant_not_blocked key (base := 0) (by decide) (fun e' same y l inE wr inY _ => ?_) (C.denied b pause)
  have rank (r' : Fin 4) : ℓ.clusters.rank (T (mma r' 0)).1 = r' := place_rank h u _
  have odd : (across r).val % 2 = 1 := by simp only [across]; omega
  have at_l : l = .alloc (T (mma r 0)).1.val ∨ l = .alloc (T (mma (across r) 0)).1.val := by
    obtain ⟨k',fp,s',b',k₁,k₂,y',eve⟩ : ∃ k' fp s' b' k₁ k₂ y', C.X.ev e' = .own (T (mma r 0)) (T (mma r 0),g 0) k'
        (.acc ⟨fp,.rmw s' (.alloc b' k₁) (some (.wait (.room k₂))) y'⟩) := by
      obtain ⟨⟨who,k₂⟩,some',eq⟩ := Option.map_eq_some_iff.mp same
      dsimp only at eq
      subst eq
      unfold Exec.grant? at some'
      split at some'
      · rename_i eve
        simp only [Option.some.injEq,Prod.mk.injEq] at some'
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := some'
        exact ⟨_,_,_,_,_,_,_,eve⟩
      cases some'
    obtain ⟨n,j,eq,_,occ⟩ := Prog.own_name C.index.atName eve
    obtain rfl := (Prod.mk.inj eq).2
    have inFp : l ∈ fp := by rw [Exec.In,Exec.fp,eve] at inE; exact inE
    rw [ownAt,row,Option.bind_some] at occ
    rcases tail with rfl|rfl <;> rcases k' with _|_|_|_|_|_|_|_|_|_|_|k' <;> rcases j with _|_|j <;>
      simp [syncEvs,Grant.room,Grant.take,look,put,save,Grant.done,last,meetEv] at occ <;>
      obtain ⟨rfl,_⟩ := occ <;> simp_all
  have launch : C.H.IsInit y := by
    by_contra real'
    obtain ⟨c',rfl⟩ : ∃ c', l = .alloc c' := by rcases at_l with rfl|rfl <;> exact ⟨_,rfl⟩
    cases change v wr real' inY with
    | @grant t k' s' b' w' lane live' pc even' _ home posy evy =>
      have cta : t.1.val = (T (mma r 0)).1.val := by
        have other (eq : t.1.val = (T (mma (across r) 0)).1.val) : False := by
          rw [show t.1 = (T (mma (across r) 0)).1 from Fin.ext eq,rank] at even'
          omega
        rcases at_l with eq|eq <;> obtain rfl := Loc.alloc.inj eq <;> rcases home with ⟨_,home⟩|⟨_,home⟩
        · exact home
        · refine (other ?_).elim
          rw [← mate_place r 0 0,← home]
          exact (mate_spec h t.1.isLt).2.2.1.symm
        · exact (other home).elim
        rw [← (mate_spec h t.1.isLt).2.2.1,home,mate_place (across r) 0 0,across_across]
      obtain rfl := performer (h := h) (u := u) lane cta
      obtain rfl := grant_once f live' live pc (at_ 0)
      exact pause.1 (C.stuck.2.2.2.2.1 b y.1 y.2 (by simp [Exec.grant?,C.restricted.own_iff.mp evy])
        (by rw [key]; simp [Exec.grant?,C.restricted.own_iff.mp evy]))
    | @yield t k' w' lane live' pc home posy evy =>
      rcases at_l with eq|eq <;> obtain rfl := Loc.alloc.inj eq <;> obtain rfl := performer (h := h) (u := u) lane home
      · exact never evy rfl (.inl rfl) (.inl (first (.inl pc) rfl here at_))
      obtain ⟨_,_,_,_,_,k'',pc'',live'',evw⟩ := follower_after f odd here' at' evy rfl (.inl rfl) (.inl (first (.inl pc) rfl here' at'))
      rw [across_across] at pc'' live'' evw
      obtain rfl := grant_once f live'' live pc'' (at_ 0)
      exact never evw rfl (.inr rfl) (.inr ⟨rfl,by decide⟩)
    | @free t k' a' w' lane live' pc _ home posy evy =>
      rcases at_l with eq|eq <;> obtain rfl := Loc.alloc.inj eq <;> obtain rfl := performer (h := h) (u := u) lane home
      · exact never evy rfl (.inl rfl) (.inl (first (.inr pc) rfl here at_))
      obtain ⟨_,_,_,_,_,k'',pc'',live'',evw⟩ := follower_after f odd here' at' evy rfl (.inl rfl) (.inl (first (.inr pc) rfl here' at'))
      rw [across_across] at pc'' live'' evw
      obtain rfl := grant_once f live'' live pc'' (at_ 0)
      exact never evw rfl (.inr rfl) (.inr ⟨rfl,by decide⟩)
  obtain ⟨c',rfl⟩ : ∃ c', l = .alloc c' := by rcases at_l with rfl|rfl <;> exact ⟨_,rfl⟩
  exact ⟨_,Cells.start_state v launch inY,(by decide : (Cells.state 0).fits 0 16 = true)⟩

omit f in
include v in
/-- Events of the pair on its byte are kept in coherence by their thread's order. -/
theorem hand_order {t t' : Thread ℓ} {k j' s₁ s₂ s₃ c : Nat} {w q e : {e // C.D e}} {n n' : Nat} {y : Val} {z : Use .thread}
    (here : InCluster ℓ u t) (there : InCluster ℓ u t')
    (hw : C.H.ev w = .own t' (t',j') s₁ (.acc ⟨[.hand c],.write (.strong .relaxed .cluster) n⟩))
    (hq : C.H.ev q = .own t (t,k) s₂ (.acc ⟨[.hand c],.read (.strong .relaxed .cluster) z y⟩))
    (he : C.H.ev e = .own t (t,k) s₃ (.acc ⟨[.hand c],.write (.strong .relaxed .cluster) n'⟩))
    (rf : C.H.rf w (.hand c) q) (lt : s₂ < s₃) : ¬C.H.co e w := by
  intro co
  let S : Set {e // C.D e} := {e | ∃ t : Thread ℓ, ∃ rk k, ∃ o : Op Empty .thread, C.H.ev e = .own t rk k (.acc ⟨[.hand c],o⟩) ∧
    o.scope? = some .cluster ∧ InCluster ℓ u t}
  have strong {a b : {e // C.D e}} (ha : a ∈ S) (hb : b ∈ S) : C.H.AtomicWith a b := by
    obtain ⟨t₁,r₁,k₁,o₁,e₁,c₁,i₁⟩ := ha
    obtain ⟨t₂,r₂,k₂,o₂,e₂,c₂,i₂⟩ := hb
    have group : C.H.cluOf a = C.H.cluOf b := by
      have ⟨_,_,_,_,_,_,clu,_⟩ := v.index.part.events
      rw [Exec.cluOf,Exec.cluOf,v.index.part.events.own_cta e₁,v.index.part.events.own_cta e₂,clu]
      exact i₁.trans i₂.symm
    have scope {a : {e // C.D e}} {t r k} {o : Op Empty .thread} (e : C.H.ev a = .own t r k (.acc ⟨[.hand c],o⟩)) (c' : o.scope? = some .cluster) :
        C.H.scope? a = some .cluster := by
      rw [Exec.scope?,Exec.acc?,e]
      cases o with
      | read s _ _ | write s _ | rmw s _ _ _ => cases s <;> exact c'
      | nc | fresh => cases c'
    refine (Exec.MorallyStrong.of_acc e₁ e₂ (.inr ⟨?_,?_⟩)).atomic
    · simp only [Exec.ScopeIncludes,scope e₁ c₁]; exact group
    simp only [Exec.ScopeIncludes,scope e₂ c₂]; exact group.symm
  have sW : w ∈ S := ⟨_,_,_,_,hw,rfl,there⟩
  have sQ : q ∈ S := ⟨_,_,_,_,hq,rfl,here⟩
  have sE : e ∈ S := ⟨_,_,_,_,he,rfl,here⟩
  refine v.admitted.scPerLoc S (fun a b => strong a.2 b.2) ⟨q,sQ⟩ ?_
  have one : C.H.po q e := v.index.part.events.order hq he (.inr ⟨rfl,lt⟩)
  exact Relation.TransGen.trans (Relation.TransGen.trans
    (Relation.TransGen.single (a := (⟨q,sQ⟩ : S)) (b := ⟨e,sE⟩) (.inl one))
    (Relation.TransGen.single (b := ⟨w,sW⟩) (.inr (.inr (.inl co)))))
    (Relation.TransGen.single (.inr (.inl ⟨_,rf⟩)))

/-- The performing lane makes one event at each stage after its meeting. -/
theorem one_event {g : Fin 32 → Nat} (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 813) {x y : {e // C.D e}} {s : Nat}
    {o o' : Ev Loc} (hx : C.H.ev x = .own (T (mma r 0)) (T (mma r 0),g 0) (s+1) o)
    (hy : C.H.ev y = .own (T (mma r 0)) (T (mma r 0),g 0) (s+1) o') : x = y := by
  obtain ⟨mt,mid,w,given,row,_⟩ := grant_row f here at_
  have short : ∀ z : {e // C.D e}, ∀ o, C.H.ev z = .own (T (mma r 0)) (T (mma r 0),g 0) (s+1) o →
      v.name z = .own (T (mma r 0)) (g 0) (s+1) 0 := by
    intro z o hz
    obtain ⟨i,j,eq,pos,occ⟩ := Prog.own_name v.index.atName hz
    obtain rfl := (Prod.mk.inj eq).2
    rw [ownAt,row,Option.bind_some] at occ
    have : j = 0 := by
      cases given with
      | even _ _ _ more tail =>
        rcases tail with rfl|rfl <;> rcases s with _|_|_|_|_|_|_|_|_|_|s <;> rcases j with _|j <;>
          first | rfl | simp [syncEvs,Grant.room,Grant.take,look,put,save,Grant.done,last] at occ
      | odd =>
        rcases s with _|_|_|_|_|_|s <;> rcases j with _|j <;>
          first | rfl | simp [syncEvs,look,put,save,Grant.done,last] at occ
    rw [pos,this]
  exact v.index.inj ((short x _ hx).trans (short y _ hy).symm)

/-- The follower's 0 is kept only after the leader's 1, and is later in coherence. -/
theorem cleared_later {g g' : Fin 32 → Nat} (even : r.val%2 = 0) (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 813)
    (here' : Level f (across r) 0 g') (at' : ∀ l, S(mma (across r) l,g' l).pc = 813) {w e : {e // C.D e}}
    (hw : C.H.ev w = .own (T (mma r 0)) (T (mma r 0),g 0) 6 (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) 1⟩))
    (he : C.H.ev e = .own (T (mma (across r) 0)) (T (mma (across r) 0),g' 0) 4 (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) 0⟩)) :
    ¬C.H.co e w := by
  have odd : (across r).val % 2 = 1 := by simp only [across]; omega
  have live := (List.getElem?_eq_some_iff.mp (grant_row f here at_).choose_spec.choose_spec.choose_spec.2.1).1
  obtain ⟨q,w',y,hq,rf,k,pc,live',hw'⟩ := follower_after f odd here' at' he rfl (.inr rfl) (.inr ⟨rfl,by decide⟩)
  rw [across_across] at hq rf pc live' hw'
  obtain rfl := grant_once f live' live pc (at_ 0)
  obtain rfl := one_event f here at_ hw' hw
  exact hand_order (v := v) (local_to h u _) (local_to h u _) hw' hq he rf (by decide)

/-- Every write of the pair's byte is the leader's one or the follower's one. -/
theorem hand_kinds {g g' : Fin 32 → Nat} (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 813)
    (here' : Level f (across r) 0 g') (at' : ∀ l, S(mma (across r) l,g' l).pc = 813) {e : {e // C.D e}} (wr : C.H.Writes e)
    (real' : ¬C.H.IsInit e) (inH : C.H.In e (.hand (T (mma r 0)).1.val)) :
    C.H.ev e = .own (T (mma r 0)) (T (mma r 0),g 0) 6 (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) 1⟩) ∨
    C.H.ev e = .own (T (mma (across r) 0)) (T (mma (across r) 0),g' 0) 4 (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) 0⟩) := by
  have live := (List.getElem?_eq_some_iff.mp (grant_row f here at_).choose_spec.choose_spec.choose_spec.2.1).1
  have live' := (List.getElem?_eq_some_iff.mp (grant_row f here' at').choose_spec.choose_spec.choose_spec.2.1).1
  cases hand_write f.aligned wr real' inH with
  | gives cta _ lane pc liveT ev =>
    obtain rfl := performer (h := h) (u := u) lane cta
    obtain rfl := grant_once f liveT live pc (at_ 0)
    exact .inl ev
  | @takes t k cta _ lane pc liveT ev =>
    obtain rfl := performer (h := h) (u := u) (r := across r) lane (by
      rw [← (mate_spec h t.1.isLt).2.2.1,cta,mate_place r 0 0])
    obtain rfl := grant_once f liveT live' pc (at' 0)
    exact .inr ev

omit f in
include v in
/-- A write no other follows in coherence, from the two there are. -/
theorem hand_last {c : Nat} {w : {e // C.D e}} (inW : C.H.In w (.hand c)) (wr : C.H.Writes w)
    (rest : ∀ e, C.H.Writes e → ¬C.H.IsInit e → C.H.In e (.hand c) → e = w ∨ ¬C.H.co w e)
    (fresh : C.H.IsInit w → ∀ e, C.H.Writes e → C.H.In e (.hand c) → C.H.IsInit e) :
    ∀ e, C.H.Writes e → C.H.In e (.hand c) → ¬C.H.co w e := by
  intro e we inE co
  have irr := v.admitted.wf.co_irrefl
  by_cases init : C.H.IsInit e
  · have ne : e ≠ w := fun eq => irr _ (eq ▸ co)
    have := v.admitted.wf.co_init e w init wr ⟨_,inE,inW⟩ ne
    exact irr _ (v.admitted.wf.co_trans _ _ _ this co ⟨_,inE,inE⟩)
  rcases rest e we init inE with rfl|no
  · exact irr _ co
  exact no co

omit f in
/-- What follows a stopped wait and needs its return is not kept. -/
theorem withheld (aligned : v.name = C.label) {b : C.E} {t : Thread ℓ} {m : Nat} {x : Access Loc Empty .thread} (pause : C.X.WaitsAt C.D b)
    (pos : C.name b = .own t k m n) (at_ : ownAt C.runs t k m n = some (.acc x)) {e : {e // C.D e}}
    {fp : List Loc} {o : Op Empty .thread} (ev : C.H.ev e = .own t (t,j) st (.acc ⟨fp,o⟩)) (before : k < j ∨ k = j ∧ m < st) : False := by
  obtain ⟨q,posq,_⟩ := returned aligned ev before at_
  rw [aligned] at posq
  exact pause.1 (C.index.inj (posq.trans pos.symm) ▸ q.2)

section pair
variable {g g' : Fin 32 → Nat} {b : C.E} {mt : Meet} {mid : List (List (Ev Loc))} {w y : Val} {m j : Nat} {z : Access Loc Empty .thread}

/-- The leader's performing lane waits nowhere before its last wait; after its 1, given the follower's 0. -/
theorem lead_waits
    (even : r.val%2 = 0) (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 813)
    (here' : Level f (across r) 0 g') (at' : ∀ l, S(mma (across r) l,g' l).pc = 813)
    (given : Given r (T (mma r 0)).1 (T (mma (across r) 0)).1 (((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets) mid)
    {q : Nat} (row : (C.runs (T (mma r 0)))[g 0]? = some ⟨syncEvs ((ℓ.prog program).env (T (mma r 0))) S(mma r 0,g 0) q false mt ++
        (mid ++ [last (((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets) w]),[]⟩)
    (pause : C.X.WaitsAt C.D b) (pos : C.name b = .own (T (mma r 0)) (g 0) (m+2) j)
    (part : ((mid ++ [last (((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets) w])[m]?).bind (·[j]?) = some (.acc z))
    (blocks : z.op.blocks = true)
    (clear : m < 5 ∨ ∃ e : {e // C.D e}, C.H.ev e = .own (T (mma (across r) 0)) (T (mma (across r) 0),g' 0) 4
      (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) 0⟩)) : m = mid.length := by
  have odd : (across r).val % 2 = 1 := by simp only [across]; omega
  have live := (List.getElem?_eq_some_iff.mp row).1
  have at₀ : ownAt C.runs (T (mma r 0)) (g 0) (m+2) j = some (.acc z) := by
    rw [ownAt,row,Option.bind_some]; simpa [syncEvs] using part
  have ev := Prog.ev_own C.index.atName pos at₀
  cases given with
  | odd lead => omega
  | @even b₀ v' pv x z' cs _ fit whole more tail =>
  by_cases start : m < 2
  · refine (has_room f even here at_ here' at' pause (st := m+2) ?_ (by omega)).elim
    rcases m with _|_|m <;> rcases j with _|j <;> first | exact pos | omega | simp [Grant.room] at part
  by_cases first : m = 3
  · subst first
    rcases j with _|j <;> simp [Grant.room,Grant.take,look] at part
    subst z
    have none (e : {e // C.D e}) : C.H.ev e ≠ .own (T (mma r 0)) (T (mma r 0),g 0) 6
        (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) 1⟩) := fun he =>
      withheld f.aligned pause pos at₀ he (.inr ⟨rfl,by decide⟩)
    have fresh (e : {e // C.D e}) (we : C.H.Writes e) (inE : C.H.In e (.hand (T (mma r 0)).1.val)) : C.H.IsInit e := by
      by_contra real'
      rcases hand_kinds f here at_ here' at' we real' inE with he|he
      · exact none e he
      obtain ⟨_,w',_,_,_,k,pc,live',hw'⟩ := follower_after f odd here' at' he rfl (.inr rfl) (.inr ⟨rfl,by decide⟩)
      rw [across_across] at pc live' hw'
      obtain rfl := grant_once f live' live pc (at_ 0)
      exact none w' hw'
    obtain ⟨z₀,hz⟩ := v.index.part.initial (.hand (T (mma r 0)).1.val)
    have in₀ : C.H.In z₀ (.hand (T (mma r 0)).1.val) := by rw [Exec.In,Exec.fp,hz]; exact List.mem_singleton.2 rfl
    obtain ⟨fp,wr,val⟩ := hand_init (v := v) ⟨_,_,hz⟩ in₀
    have := hand_refused (v := v) pause ev wr fp val (by decide)
      (hand_last (v := v) in₀ wr (fun e we no inE => (no (fresh e we inE)).elim) fun _ => fresh)
    exact absurd this (by decide)
  by_cases second : m = 6 ∧ more = [look (T (mma r 0)).1 .eq 0]
  · obtain ⟨rfl,rfl⟩ := second
    rcases j with _|j <;> simp [Grant.room,Grant.take,look,put,save] at part
    subst z
    obtain ⟨e,he⟩ := clear.resolve_left (by decide)
    have inE : C.H.In e (.hand (T (mma r 0)).1.val) := by rw [Exec.In,Exec.fp,he]; exact List.mem_singleton.2 rfl
    have wr : C.H.Writes e := by rw [Exec.Writes,Exec.acc?,he]; rfl
    have := hand_refused (v := v) pause ev wr (by rw [Exec.fp,he]; rfl) (x := 0) (by simp [Exec.wv,Exec.acc?,he,Op.mapR]) (by decide)
      (hand_last (v := v) inE wr (fun e' we no inE' => by
        rcases hand_kinds f here at_ here' at' we no inE' with he'|he'
        · exact .inr (cleared_later f even here at_ here' at' he' he)
        exact .inl (one_event f here' at' he' he)) (fun init => by obtain ⟨_,_,hi⟩ := init; rw [he] at hi; cases hi))
    exact absurd this (by decide)
  rcases tail with rfl|rfl <;> rcases m with _|_|_|_|_|_|_|_|_|m <;> rcases j with _|j <;>
    first | rfl | omega | exact (second ⟨rfl,rfl⟩).elim | (simp [Grant.room,Grant.take,look,put,save,Grant.done,last] at part <;> (subst z; simp [Op.blocks] at blocks))

/-- The follower's performing lane waits nowhere before its last wait once the leader's 1 is there. -/
theorem follow_waits
    (even : r.val%2 = 0) (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 813)
    (here' : Level f (across r) 0 g') (at' : ∀ l, S(mma (across r) l,g' l).pc = 813)
    {e : {e // C.D e}} (set' : C.H.ev e = .own (T (mma r 0)) (T (mma r 0),g 0) 6
      (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) 1⟩))
    (given : Given (across r) (T (mma (across r) 0)).1 (T (mma r 0)).1 (((ℓ.prog program).env (T (mma (across r) 0))).meet (S(mma (across r) 0,g' 0)).meets) mid)
    {q : Nat} (row : (C.runs (T (mma (across r) 0)))[g' 0]? = some ⟨syncEvs ((ℓ.prog program).env (T (mma (across r) 0))) S(mma (across r) 0,g' 0) q false mt ++
        (mid ++ [last (((ℓ.prog program).env (T (mma (across r) 0))).meet (S(mma (across r) 0,g' 0)).meets) w]),[]⟩)
    (pause : C.X.WaitsAt C.D b) (pos : C.name b = .own (T (mma (across r) 0)) (g' 0) (m+2) j)
    (part : ((mid ++ [last (((ℓ.prog program).env (T (mma (across r) 0))).meet (S(mma (across r) 0,g' 0)).meets) w])[m]?).bind (·[j]?) = some (.acc z))
    (blocks : z.op.blocks = true) : m = mid.length := by
  have odd : (across r).val % 2 = 1 := by simp only [across]; omega
  have at₀ : ownAt C.runs (T (mma (across r) 0)) (g' 0) (m+2) j = some (.acc z) := by
    rw [ownAt,row,Option.bind_some]; simpa [syncEvs] using part
  have ev := Prog.ev_own C.index.atName pos at₀
  cases given with
  | even lead => omega
  | @odd b₀ w' _ =>
  by_cases first : m = 0
  · subst first
    rcases j with _|j <;> simp [look] at part
    subst z
    have inE : C.H.In e (.hand (T (mma r 0)).1.val) := by rw [Exec.In,Exec.fp,set']; exact List.mem_singleton.2 rfl
    have wr : C.H.Writes e := by rw [Exec.Writes,Exec.acc?,set']; rfl
    have := hand_refused (v := v) pause ev wr (by rw [Exec.fp,set']; rfl) (x := 1) (by simp [Exec.wv,Exec.acc?,set',Op.mapR]) (by decide)
      (hand_last (v := v) inE wr (fun e' we no inE' => by
        rcases hand_kinds f here at_ here' at' we no inE' with he'|he'
        · exact .inl (one_event f here at_ he' set')
        exact (withheld f.aligned pause pos at₀ he' (.inr ⟨rfl,by decide⟩)).elim)
        (fun init => by obtain ⟨_,_,hi⟩ := init; rw [set'] at hi; cases hi))
    exact absurd this (by decide)
  rcases m with _|_|_|_|_|m <;> rcases j with _|j <;>
    first | rfl | omega | (simp [look,put,save,Grant.done,last] at part <;> (subst z; simp [Op.blocks] at blocks))
end pair

/-- **Both performing lanes of a pair finish their part**: each has made its second arrival. -/
theorem pair_done {g g' : Fin 32 → Nat} (even : r.val%2 = 0) (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 813)
    (here' : Level f (across r) 0 g') (at' : ∀ l, S(mma (across r) l,g' l).pc = 813) :
    (∃ e : {e // C.D e}, C.H.ev e = .own (T (mma r 0)) (T (mma r 0),g 0) 6
      (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) 1⟩)) ∧
    ∃ e : {e // C.D e}, C.H.ev e = .own (T (mma (across r) 0)) (T (mma (across r) 0),g' 0) 4
      (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) 0⟩) := by
  have hand {e : {e // C.D e}} {t : Thread ℓ} {k st n : Nat} {out : StepOut Loc} (pos : v.name e = .own t k st 0) (row : (C.runs t)[k]? = some out)
      (part : (out.own[st]?).bind (·[0]?) = some (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) n⟩)) :
      C.H.ev e = .own t (t,k) st (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) n⟩) ∧
        C.H.Writes e ∧ ¬C.H.IsInit e ∧ C.H.In e (.hand (T (mma r 0)).1.val) := by
    have ev := v.index.own pos row part
    exact ⟨ev,by rw [Exec.Writes,Exec.acc?,ev]; rfl,(by rintro ⟨_,_,hi⟩; rw [ev] at hi; cases hi),by rw [Exec.In,Exec.fp,ev]; exact List.mem_singleton.2 rfl⟩
  have first : ∃ e : {e // C.D e}, C.H.ev e = .own (T (mma r 0)) (T (mma r 0),g 0) 6
      (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) 1⟩) := by
    obtain ⟨mt,mid,w,given,row,wait⟩ := grant_row f here at_
    have long : 4 < mid.length := by cases given <;> first | omega | simp
    obtain ⟨n,part⟩ : ∃ n, ((mid ++ [last (((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets) w])[4]?).bind (·[0]?) =
        some (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) n⟩) := by
      cases given with
      | odd => omega
      | even => exact ⟨_,rfl⟩
    rcases reach_stage f (m := 4) (here.reached 0) row rfl wait
      (fun eq => gathered f grant_sites.2.2.2.2 grant_gather here at_ grant_sites.1 0 eq.symm) part with ⟨e,pos⟩|⟨b,m',j',y,small,pause,pos,part',blocks⟩
    · obtain ⟨ev,wr,real',inE⟩ := hand pos row (by simpa [syncEvs] using part)
      rcases hand_kinds f here at_ here' at' wr real' inE with he|he
      · exact ⟨e,he⟩
      simp [ev] at he
    have := lead_waits f even here at_ here' at' given row pause pos part' blocks (.inl (by omega))
    omega
  obtain ⟨e,he⟩ := first
  refine ⟨⟨e,he⟩,?_⟩
  obtain ⟨mt,mid,w,given,row,wait⟩ := grant_row f here' at'
  rw [across_across] at given
  have odd : (across r).val % 2 = 1 := by simp only [across]; omega
  have long : 2 < mid.length := by cases given <;> first | omega | simp
  have part : ((mid ++ [last (((ℓ.prog program).env (T (mma (across r) 0))).meet (S(mma (across r) 0,g' 0)).meets) w])[2]?).bind (·[0]?) =
      some (.acc ⟨[.hand (T (mma r 0)).1.val],.write (.strong .relaxed .cluster) 0⟩) := by
    cases given with
    | even => omega
    | odd => rfl
  rcases reach_stage f (m := 2) (here'.reached 0) row rfl wait
    (fun eq => gathered f grant_sites.2.2.2.2 grant_gather here' at' grant_sites.1 0 eq.symm) part with ⟨e',pos⟩|⟨b,m',j',y,small,pause,pos,part',blocks⟩
  · exact ⟨e',(hand pos row (by simpa [syncEvs] using part)).1⟩
  have := follow_waits f even here at_ here' at' he given row pause pos part' blocks
  omega

/-- A warp whose performing lane is held by nothing before its last wait is not held at all. -/
theorem counted_out {g : Fin 32 → Nat} (here : Level f r 0 g) (at_ : ∀ l, S(mma r l,g l).pc = 813)
    (free : ∀ {mt mid w b m j z}, Given r (T (mma r 0)).1 (T (mma (across r) 0)).1 (((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets) mid →
      (C.runs (T (mma r 0)))[g 0]? = some ⟨syncEvs ((ℓ.prog program).env (T (mma r 0))) S(mma r 0,g 0) (Nat.pair 512 (base (ℓ.clusters.rank (Fin.val (T (mma r 0)).1)) 384)) false mt ++
        (mid ++ [last (((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets) w]),[]⟩ →
      C.X.WaitsAt C.D b → C.name b = .own (T (mma r 0)) (g 0) (m+2) j →
      ((mid ++ [last (((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets) w])[m]?).bind (·[j]?) = some (.acc z) →
      z.op.blocks = true → m = mid.length)
    (l : Fin 32) (pc : S(mma r l,f.stop (mma r l)).pc = 813) (wait : C.Waiting (T (mma r l)) (f.stop (mma r l))) : False := by
  have cut (l) : g l < (C.runs (T (mma r l))).length := by
    have reach : g l ≤ f.stop (mma r l) := here.reached l
    rcases reach.eq_or_lt with eq|lt
    · rw [eq]; exact C.record (held f (x := mma r l) grant_sites.1 (by rw [← eq,at_]) (by rw [← eq,at_]; decide)).1
    exact f.record lt
  have eq := grant_once f (cut l) (C.record wait) (at_ l) pc
  have apart := gathered f grant_sites.2.2.2.2 grant_gather here at_ grant_sites.1 l eq.symm
  /- The performing lane's second arrival. -/
  have extra : Warp.Extra C.X C.D (.meet (T (mma r l)).1 ((T (mma r l)).2.val/32) (C.clock (T (mma r l)) (f.stop (mma r l)))) := by
    obtain ⟨mt,mid,w,given,row,wait₀⟩ := grant_row f here at_
    have end' : ∃ n s, mid.length = n+1 ∧ ((mid ++ [last (((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets) w])[n]?).bind (·[0]?) =
        some (.acc ⟨[((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets],.rmw .weak .rendezvousArrive none s⟩) := by
      cases given with
      | even _ _ _ more tail => rcases tail with rfl|rfl <;> exact ⟨_,_,rfl,rfl⟩
      | odd => exact ⟨_,_,rfl,rfl⟩
    obtain ⟨n,s,size,part⟩ := end'
    rcases reach_stage f (m := n) (here.reached 0) row rfl wait₀
      (fun eq => gathered f grant_sites.2.2.2.2 grant_gather here at_ grant_sites.1 0 eq.symm) part with ⟨e,pos⟩|⟨b,m',j',y,small,pause,pos,part',blocks⟩
    · rw [f.aligned] at pos
      have at_e : ownAt C.runs (T (mma r 0)) (g 0) (n+2) 0 =
          some (.acc ⟨[((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets],.rmw .weak .rendezvousArrive none s⟩) := by
        rw [ownAt,row,Option.bind_some]; simpa [syncEvs] using part
      have ev := Prog.ev_own C.index.atName pos at_e
      have same : C.clock (T (mma r l)) (f.stop (mma r l)) = C.clock (T (mma r 0)) (g 0) := by rw [← eq]; exact here.same l 0
      have word : ((ℓ.prog program).env (T (mma r 0))).meet (S(mma r 0,g 0)).meets =
          .meet (T (mma r l)).1 ((T (mma r l)).2.val/32) (C.clock (T (mma r l)) (f.stop (mma r l))) := by
        rw [same,Warp.env_meet,f.actual,place_warp,place_warp]; rfl
      rw [word] at ev
      exact ⟨e.1,T (mma r 0),(T (mma r 0),g 0),n+2,.weak,s,e.2,by omega,ev⟩
    have := free given row pause pos part' blocks
    omega
  have row := List.getElem?_eq_getElem (C.record wait)
  have blocks := C.blocks wait row
  rcases granted v row (by intro bad; rw [bad] at blocks; simp [Blocks] at blocks) pc with ⟨⟨i,bad⟩,_⟩|⟨mt,mid,w,given,shape,_⟩
  · rw [bad] at blocks; simp [Blocks,meetEv] at blocks
  have own := congrArg StepOut.own shape
  rw [f.actual] at own
  obtain ⟨_,b,m,j,z,pause,pos,part,test⟩ := (C.met (Halt.whole h) wait row own).resolve_left apart
  have final : m = mid.length := by
    by_cases lane : (T (mma r l)).2.val % 32 = 0
    · obtain rfl : l = 0 := Fin.ext (by have := place_lane h u (mma r l); rw [lane] at this; exact this.symm)
      rw [ite_eq_left lane,mate_place r 0 0] at given
      have rank : ℓ.clusters.rank (T (mma r 0)).1 = r := place_rank h u _
      rw [rank,← eq] at given
      rw [← f.actual,← eq] at part
      rw [shape,← eq] at row
      rw [← eq] at pos
      exact free given row pause pos part test
    rw [ite_eq_right lane] at given
    subst given
    rcases m with _|m
    · rfl
    simp at part
  subst final
  rcases j with _|j <;> simp [last] at part
  subst z
  have ev := Prog.ev_own C.index.atName pos (by rw [ownAt,row,Option.bind_some,own]; simp [syncEvs,last]; rfl)
  rw [Warp.env_meet] at ev
  refine Exec.AnswersLast.not_blocked (Warp.answer (Halt.whole h) C.run C.events C.stuck C.restricted C.admitted ev (fun t cta warp => ?_)
    (.inr ⟨rfl,extra⟩)) (C.denied b pause)
  obtain ⟨l',rfl⟩ := mates (h := h) (u := u) (r := r) (w := 0) (l := l) (t := t) cta warp
  have same : C.clock (T (mma r l)) (f.stop (mma r l)) = C.clock (T (mma r l')) (g l') := by rw [← eq]; exact here.same l l'
  have early := all_early f grant_sites.2.2.2.2 grant_gather here at_ grant_sites.1 l'
  rw [← same] at early
  rw [← cta,← warp]
  exact early

/-- **No lane is held at the allocation.** -/
theorem grants : Meets f 813 := by
  intro r l pc wait
  exfalso
  obtain ⟨g,here,at_⟩ := grant_line f r
  obtain ⟨g',here',at'⟩ := grant_line f (across r)
  by_cases even : r.val%2 = 0
  · obtain ⟨_,clear⟩ := pair_done f even here at_ here' at'
    exact counted_out f here at_ (fun given row pause pos part blocks =>
      lead_waits f even here at_ here' at' given row pause pos part blocks (.inr clear)) l pc wait
  have even' : (across r).val%2 = 0 := by simp only [across]; omega
  have here₂ : Level f (across (across r)) 0 g := by rw [across_across]; exact here
  have at₂ : ∀ l, S(mma (across (across r)) l,g l).pc = 813 := by rw [across_across]; exact at_
  obtain ⟨⟨e,set'⟩,_⟩ := pair_done f even' here' at' here₂ at₂
  have key := @follow_waits _ _ _ _ _ _ _ _ f (across r) g' g
  rw [across_across] at key
  exact counted_out f here at_ (fun given row pause pos part blocks =>
    key even' here' at' here at_ set' given row pause pos part blocks) l pc wait

end Lachesis.Gemm.Moves
