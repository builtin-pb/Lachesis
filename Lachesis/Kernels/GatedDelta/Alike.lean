import Kernels.GatedDelta.Heap
import Kernels.GatedDelta.HeapSends
import Kernels.GatedDelta.HostWrites
import Kernels.GatedDelta.NumEvent
import Kernels.GatedDelta.Stored
import Kernels.GatedDelta.NumAnchor

/-! # The lanes that store a tile of the output store the same

Each lane of warp 11 copies the half tile from the same bytes of shared memory, at the same cue of the same chunk. So each
of these bytes was last written by one store for all of them, and it stored a number. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Output Paths
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {e e' r r' w w' : H.E} {l : Loc} {s s' : Half} {i a : Nat}

/-- The global bytes of a half tile. -/
def Output.Half.tile (s : Half) (k : KLaunch) (c : Nat) : List Loc := tileGlobal k 3 (rowEnd k c s.i) (headNo k c s.i) (start k (seqNo k c s.i) + 64*s.j) s.u

/-- The bytes that it is copied from. -/
def Output.Half.source (s : Half) (k : KLaunch) (c : Nat) : List Loc := tileShared c (s.base k c) (inside (rowEnd k c s.i) (start k (seqNo k c s.i) + 64*s.j))

/-- The time of the copy. -/
def Output.Half.time (s : Half) (k : KLaunch) (c : Nat) : Nat := clock .output (s.chunk k c) (101 + s.u) (leaving s.u)

/-- The lane `t` sends the half tile `s`: `w` stores what `r` has read. -/
structure Scene.Sent (σ : Scene H) (t : Thread k) (s : Half) (w r : H.E) : Prop where
  lane : wp t = 11
  of : s.Of k t.1
  unit : ∃ i v, H.X.ev w = .unit i ⟨s.tile k t.1,.copy r⟩ ∧ H.X.ev r = .unit i ⟨s.source k t.1,.read .weak (.feed .src) v⟩
  timed : ∀ l ∈ s.source k t.1, σ.Timed r l (s.time k t.1)

theorem History.sends (H : History k d) (hw : wp t = 11) (o : Option MbOp) :
    Sends t o ((List.range (tasks k t.1)).flatMap fun i => (List.range (chunks k t.1 i)).flatMap fun j => [⟨i,j,0⟩,⟨i,j,1⟩]) ((walks H.setup).toPaths.root t) := by
  refine Sends.root _ hw (fun o => ?_) o
  have : (walks H.setup).toPaths.body t = Output.tree d t := by
    change bodyOf d t = _
    unfold bodyOf
    rw [show role (wp t) = .output by rw [hw]; rfl]
  rw [this]
  exact Sends.tree d t o

/-- What `Sends.along` tells of a scene's items. -/
theorem Scene.Books.item (K : σ.Books) (hw : wp t = 11) {x : Tree.Item} (hx : (σ.tags t)[a]? = some (some x)) :
    (x.act.Still ∨ ∃ s : Half, s.Of k t.1 ∧ x.act = s.box k t.1 ∧ Last none (σ.tags t) a (s.wait k t.1)) ∧ x.act.effect x.m x.told x.pick x.recd ∧ x.Good := by
  obtain ⟨-,-,-,-,-,-,h⟩ := (H.sends hw none).along (K.halt t).path
  rw [K.tags] at h
  exact h hx

/-- The record of a copy. -/
theorem box_record (hs : s.Of k t.1) {x : Tree.Item} (set : Setup k d) (act : x.act = s.box k t.1) (eff : x.act.effect x.m x.told x.pick x.recd) (good : x.Good) :
    x.recd = Walk.stored k t.1 (rowEnd k t.1 s.i) (headNo k t.1 s.i) (start k (seqNo k t.1 s.i) + 64*s.j) s.u (s.base k t.1) x.told := by
  have c := good.2
  rw [act] at eff c
  exact eff.2 _ (set.start_le (set.seq_lt t.1.isLt hs.task)) c

theorem mem_source (h : l ∈ s.source k t.1) : ∃ o < 8192, l = sm t.1 (s.base k t.1 + o) := by
  obtain ⟨⟨a,e,y⟩,hi,rfl⟩ := mem_shared.1 h
  obtain ⟨h1,h2,h3⟩ := mem_idx.1 (mem_inside.1 hi).1
  exact ⟨_,spot_lt h1 h2 h3,rfl⟩

/-- **The source is read at the chunk's own cue.** -/
theorem Scene.Books.source_time (K : σ.Books) (hσ : σ.lines = scriptOf) (hw : wp t = 11) (hs : s.Of k t.1) {x : Tree.Item} (hx : (σ.tags t)[a]? = some (some x)) (act : x.act = s.box k t.1)
    (last : Last none (σ.tags t) a (s.wait k t.1)) {j : Nat} {v : Val} (ev : H.X.ev r = .unit e ⟨s.source k t.1,.read .weak (.feed .src) v⟩) (from_ : H.X.ev e = .own t (t,a) j (.issue .bulkGroup))
    (hl : l ∈ s.source k t.1) : σ.Timed r l (s.time k t.1) := by
  have role_ : role (wp t) = .output := by rw [hw]; rfl
  have hl' : H.X.In r l := by rw [Exec.In,Exec.fp,ev]; exact hl
  obtain ⟨o,ho,rfl⟩ := mem_source hl
  have base : s.base k t.1 = 189440 + 16384*(s.chunk k t.1 % 2) + 8192*s.u := rfl
  have hu := hs.half
  have dat : Data (sm t.1 (s.base k t.1 + o)) := ⟨rfl,by omega⟩
  obtain ⟨t',a',rc,τ,Q⟩ := touch (e := r) (by rintro ⟨_,_,h⟩; rw [ev] at h; cases h) (.inl (by simp [Exec.Reads,Exec.acc?,ev,_root_.Lachesis.Op.reads]))
  obtain ⟨rfl,rfl⟩ : t = t' ∧ a = a' := by
    obtain ⟨t1,a1,u1,j1,_,_,n1,-,-,n2,-⟩ := Prog.unit_name (Protocol.names H) ev
    obtain ⟨a2,j2,e2,n3,-⟩ := Prog.own_name (Protocol.names H) from_
    rw [n2] at n3
    cases n3; cases e2
    rcases Q.stands with ⟨_,_,_,n,-⟩ | ⟨_,_,_,n,-⟩ <;> rw [n1] at n <;> cases n
    exact ⟨rfl,rfl⟩
  obtain ⟨⟨i',n',c'⟩,x',u',A,hu',name,rfl⟩ := σ.names Q hl' dat
  obtain rfl := Option.some.inj (Option.some.inj (hx.symm.trans A.tag))
  have eff := K.item hw hx
  have rec_ := box_record hs H.setup act eff.2.1 eff.2.2
  have ha : u'.alloc = false := by
    have m := Q.mem
    rw [rec_] at m
    have us : τ.usual = true := by
      simp only [Walk.stored,Walk.transferred,Rec.touches,List.flatten_cons,List.flatten_nil,List.append_nil,List.filterMap_cons,List.filterMap_nil,List.zipIdx_cons,List.zipIdx_nil,List.flatMap_cons,List.flatMap_nil,
        List.map_cons,List.map_nil,Option.map_none,Option.toList_none,List.isEmpty_nil,ite_true,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl <;> rfl
    simpa [us] using name.1
  have U : σ.Uses r (sm t.1 (s.base k t.1 + o)) t i' n' c' u' := ⟨hu',⟨_,_,_,_,A,Q,name⟩,hl'⟩
  obtain ⟨B,p,hc⟩ := U.piece hσ ha
  obtain ⟨o',ho'⟩ := U.holds p hc ha
  have there : Zone.output.Holds t.1 (s.chunk k t.1) (s.base k t.1 + o) (sm t.1 (s.base k t.1 + o)) :=
    ⟨by unfold Zone.Has; change 189440 + 16384*(_%2) ≤ _ ∧ _ < 189440 + 16384*(_%2) + 16384; omega,nofun,fun _ => rfl⟩
  obtain ⟨-,z,stage,-⟩ := ho'.same there
  -- the only uses of the output by these lanes are the two copies'
  have only : B = sendCues ∧ (c' = ⟨101,.none,[leaving 0]⟩ ∧ u' = leaving 0 ∨ c' = ⟨102,.none,[leaving 1]⟩ ∧ u' = leaving 1) := by
    have all : ∀ B ∈ texts .output, ∀ c ∈ B, ∀ u ∈ c.uses, u.zone = .output → B = sendCues ∧ (c = ⟨101,.none,[leaving 0]⟩ ∧ u = leaving 0 ∨ c = ⟨102,.none,[leaving 1]⟩ ∧ u = leaving 1) := by decide +kernel
    exact all B (role_ ▸ p.mem) c' hc u' hu' z
  obtain ⟨rfl,cue⟩ := only
  have wait0 {i n : Nat} (p : Piece t i n sendCues) : (i,n,(⟨100,.wait .output false 0,[]⟩ : Cue)) ∈ σ.lines t := by rw [hσ]; exact p.lines (.head _)
  have j0 : u'.j = 0 := by rcases cue with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> rfl
  have pos : c'.pos = 101 ∨ c'.pos = 102 := by rcases cue with ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> simp
  rw [j0,Nat.add_zero] at stage
  -- the wait before the copy is the chunk's own
  have chunk : n' = s.chunk k t.1 := by
    rcases last with ⟨h,-⟩ | ⟨b,z,lt,hz,tick,no⟩
    · cases h
    obtain ⟨r0,h0⟩ := List.mem_iff_getElem?.mp (wait0 (.send role_ hs.task hs.chunk))
    have at0 : σ.spot t b = r0 := anchor hz tick h0 rfl
    have m := (σ.placed t).mono
    have ge : s.chunk k t.1 ≤ n' := by
      rcases Nat.lt_or_eq_of_le (m lt.le) with h | h
      · have := σ.index h0 A.cue (at0 ▸ h)
        unfold Before at this
        dsimp only at this
        unfold Half.chunk; omega
      · rw [at0] at h
        have := A.cue
        rw [← h] at this
        cases h0.symm.trans this
        exact le_rfl
    refine le_antisymm (Nat.le_of_not_lt fun gt => ?_) ge
    obtain ⟨r1,h1⟩ := List.mem_iff_getElem?.mp (wait0 p)
    have l1 : r1 < σ.spot t a := index_lt h1 A.cue (.inr ⟨rfl,by dsimp only; omega⟩)
    have l0 : r0 < r1 := index_lt h0 h1 (.inl gt)
    obtain ⟨m1,x1,lm,A1⟩ := σ.reached h1 (fun l => by cases l.1) (List.getElem?_eq_some_iff.mp hx).1.le l1
    have := no (j := m1) (y := x1) (by
      by_contra le
      have := m (Nat.le_of_not_lt le)
      rw [A1.spot,at0] at this
      omega) lm A1.tag
    rw [A1.fits.sync.1] at this
    cases this
  subst chunk
  have half : u' = leaving s.u ∧ c'.pos = 101 + s.u := by
    have cells := name.2.2.2.2 _ (by rw [← Q.bytes]; exact hl')
    have off : ∀ q, u' = leaving q → q = s.u := by
      rintro q rfl
      obtain ⟨o1,h1,h2⟩ := cells
      have h2 : s.base k t.1 + o = 189440 + 16384*((s.chunk k t.1+0)%2) + 8192*q + o1 := by
        simp only [sm,Loc.byte.injEq] at h2; exact h2.2.2
      rw [Nat.add_zero] at h2
      omega
    rcases cue with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · have := off _ h; rw [← this]; exact ⟨h,rfl⟩
    · have := off _ h; rw [← this]; exact ⟨h,rfl⟩
  refine ⟨t,i',_,c',u',U,ha,?_⟩
  rw [role_,half.1,half.2]
  rfl

/-- **Who stores a byte of the output sends a half tile.** -/
theorem Scene.Books.sender (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (hx : Belongs k .out l) (hi : ¬H.X.IsInit w) (hw : H.X.Writes w) (hl : H.X.In w l) : ∃ t s r, σ.Sent t s w r := by
  have set := H.setup
  obtain ⟨n,o,rfl⟩ : ∃ n o, l = .heap n o := by obtain ⟨_,_,h⟩ := hx; obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte h; exact ⟨_,_,rfl⟩
  obtain ⟨t,i,u⟩ := K.L.host (walks_kept set) (fun _ _ => .all he _ _) hi hl
  have wp_ := (u.tile hl hx).2.1
  cases u with
  | own ev is host =>
    exfalso
    obtain ⟨_,j,e1,xa⟩ := H.own ev
    cases e1
    obtain ⟨rc,hr,xa⟩ := Option.bind_eq_some_iff.1 xa
    have hl2 := hl
    rw [Exec.In,Exec.fp,ev] at hl2
    change _ ∈ _ at hl2
    replace hl2 : Loc.heap n o ∈ Access.fp _ := hl2
    rcases History.stores_or ev hw hl (by rw [H.graph.space]; rfl) with h | ⟨q,h⟩
    · rcases List.mem_append.1 h with h | h
      · cases set.same_array hx (History.store_in hr (H.past_of ev) h xa _ hl2) (by decide)
      · obtain ⟨q,hq,-,e,he',hf⟩ := History.seed_in hr (H.past_of ev) h xa
        rw [hf] at hl2
        obtain ⟨y,hy,hl2⟩ := mem_gl hl2
        have wb := set.work_bounds t.1.isLt hq
        cases set.same_array hx (y := .work) ⟨work k t.1 q + (8*e+y) - Arr.work.addr k,by omega,by rw [← hl2]; congr 1; omega⟩ (by decide)
    · cases set.same_array hx (set.work_byte t.1.isLt q.isLt h) (by decide)
  | @unit i0 b y ev from_ is host =>
    obtain ⟨t1,n1,u1,j1,rc,b0,nw,hr,hb,ni,eq⟩ := Prog.unit_name (Protocol.names H) ev
    obtain ⟨n2,j2,e2,n3,-⟩ := Prog.own_name (Protocol.names H) from_
    rw [ni] at n3
    cases n3; cases e2
    have lt : i < (σ.tags t).length := by rw [σ.size]; exact (List.getElem?_eq_some_iff.mp hr).1
    obtain ⟨x,hx'⟩ : ∃ x, (σ.tags t)[i]? = some (some x) := by
      cases h : (σ.tags t)[i] with
      | none =>
        cases (σ.still ((List.getElem?_eq_getElem lt).trans (congrArg some h))).symm.trans hr
        simp at hb
      | some x => exact ⟨x,(List.getElem?_eq_getElem lt).trans (congrArg some h)⟩
    obtain rfl := Option.some.inj (hr.symm.trans (σ.item hx'))
    obtain ⟨kind,eff,good⟩ := K.item wp_ hx'
    obtain ⟨efp,eop⟩ := Access.mk.inj eq
    have wr : b0.op.writes = true := by
      have h1 : b.op.writes = true := by simpa [Exec.Writes,Exec.acc?,ev] using hw
      have m {R R' : Type} (f : R → R') (op : _root_.Lachesis.Op R .unit) : (op.mapR f).writes = op.writes := by cases op <;> rfl
      rw [← m,← eop,m]; exact h1
    have hl2 : Loc.heap n o ∈ b0.fp := by rw [← efp]; rw [Exec.In,Exec.fp,ev] at hl; exact hl
    rcases kind with still | ⟨s,of,act,last⟩
    · obtain ⟨us,h1,h2⟩ := Option.bind_eq_some_iff.mp hb
      exact (still eff b0 (List.mem_flatten.mpr ⟨us,List.mem_of_getElem? h1,List.mem_of_getElem? h2⟩) wr _ hl2 n o rfl).elim
    have rec_ := box_record of set act eff good
    have hr' := (σ.item hx').trans (congrArg some rec_)
    obtain ⟨rfl,rfl⟩ : u1 = 0 ∧ j1 = 2 := by
      rw [rec_] at hb
      rcases u1 with _ | u1
      · rcases j1 with _ | _ | _ | j1 <;> simp [Walk.stored,Walk.transferred,Walk.descriptor] at hb <;> subst hb <;> first | exact ⟨rfl,rfl⟩ | cases wr
      · simp [Walk.stored,Walk.transferred] at hb
    obtain ⟨i1,r,hn1,hn2,h1,h2⟩ := Walk.copy_at (Protocol.names H) hr' (Protocol.name_inj H) nw
    have issue : H.X.ev i1 = .own t (t,i) 0 (.issue .bulkGroup) := by
      refine Prog.ev_own (Protocol.names H) hn1 ?_
      rw [ownAt,hr']; rfl
    exact ⟨t,s,r,wp_,of,⟨i1,_,h1,h2⟩,fun l h => K.source_time hσ wp_ of hx' act last h2 issue h⟩

/-- What a feed at the time `T` finds in a byte is one number. -/
theorem Scene.Books.found (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) {T : Nat} (h : σ.Timed r l T) (h' : σ.Timed r' l T) (hr : H.X.Reads r) (hr' : H.X.Reads r') :
    ∃ x n, H.X.rf x l r ∧ H.X.rf x l r' ∧ H.X.wv x = .num n := by
  classical
  let P (S : Nat) : Prop := ∃ x, σ.Timed x l S ∧ H.X.Writes x ∧ S < T
  obtain ⟨S,hS,top⟩ : ∃ S, P S ∧ ∀ S', P S' → S' ≤ S := by
    obtain ⟨t,i,n,c,u,U,ha,rfl⟩ := h.use
    obtain ⟨x,t1,i1,n1,c1,u1,X,hx,wx,lt,-⟩ := U.cover K hσ ha hr
    have p : P (clock (role (wp t1)) n1 c1.pos u1) := ⟨x,⟨⟨_,_,_,_,_,X,hx,rfl⟩⟩,wx,lt⟩
    exact ⟨_,Nat.findGreatest_spec (P := P) lt.le p,fun S' h => Nat.le_findGreatest (by obtain ⟨_,_,_,h⟩ := h; exact h.le) h⟩
  obtain ⟨x,X,wx,lt⟩ := hS
  have last {y : H.E} {R : Nat} (Y : σ.Timed y l R) (wy : H.X.Writes y) (l : R < T) : R ≤ S := top R ⟨y,Y,wy,l⟩
  obtain ⟨n,hn⟩ := K.stored hσ he x (by
    obtain ⟨t,i,n,c,u,U,ha,-⟩ := X.use
    obtain ⟨_,_,_,τ,A,Q,N⟩ := U.spot
    exact Q.usual (by rw [N.1,ha]; rfl)) wx
  exact ⟨x,n,K.flow hσ h hr X wx lt last,K.flow hσ h' hr' X wx lt last,hn⟩

/-- **Two stores of a byte of the output leave one number.** -/
theorem Scene.Books.alike (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) : Alike H := by
  intro w w' l hx hi hi' hw hw' hl hl'
  have set := H.setup
  obtain ⟨t,s,r,S⟩ := K.sender hσ he hx hi hw hl
  obtain ⟨t',s',r',S'⟩ := K.sender hσ he hx hi' hw' hl'
  obtain ⟨i,v,ew,er⟩ := S.unit
  obtain ⟨i',v',ew',er'⟩ := S'.unit
  obtain ⟨hc,rfl⟩ : t.1 = t'.1 ∧ s = s' := by
    rw [Exec.In,Exec.fp,ew] at hl
    rw [Exec.In,Exec.fp,ew'] at hl'
    obtain ⟨e1,e2,e3,e4⟩ := set.out_overlap (set.seq_lt t.1.isLt S.of.task) (head_lt ..) S.of.half (set.seq_lt t'.1.isLt S'.of.task) (head_lt ..) S'.of.half hl hl'
    obtain ⟨e5,e6⟩ := set.task_inj t.1.isLt t'.1.isLt (i := s.i) (i' := s'.i) (by unfold seqNo at e1; unfold headNo at e2; omega)
    refine ⟨Fin.ext e5,?_⟩
    cases s; cases s'; simp_all
  have reads {r i : H.E} {ls : List Loc} {v : Val} (er : H.X.ev r = .unit i ⟨ls,.read .weak (.feed .src) v⟩) : H.X.Reads r ∧ H.X.fp r = ls :=
    ⟨by simp [Exec.Reads,Exec.acc?,er,_root_.Lachesis.Op.reads],by rw [Exec.fp,er]⟩
  obtain ⟨rd,fp⟩ := reads er
  obtain ⟨rd',fp'⟩ := reads er'
  rw [← hc] at fp'
  have one : ∀ l ∈ s.source k t.1, ∃ x n, H.X.rf x l r ∧ H.X.rf x l r' ∧ H.X.wv x = .num n := fun l h => K.found hσ he (S.timed l h) (by rw [hc]; exact S'.timed l (hc ▸ h)) rd rd'
  have bits : ∀ l ∈ s.source k t.1, (H.X.space l).bits = 8 := fun l h => by obtain ⟨_,-,rfl⟩ := mem_source h; rw [(Scene.space_sm H _ _).1]; rfl
  -- what each of the two reads returns
  have number {r : H.E} (rd : H.X.Reads r) (fp : H.X.fp r = s.source k t.1) (num : ∀ l ∈ s.source k t.1, ∃ x n, H.X.rf x l r ∧ H.X.wv x = .num n) :
      ∃ n, H.X.rv r = .num n ∧ n < 256 ^ (s.source k t.1).length ∧ ∀ x l (i j m : Nat), H.X.rf x l r → (s.source k t.1)[i]? = some l → (H.X.fp x)[j]? = some l → H.X.wv x = .num m → n / 256^i % 256 = m / 256^j % 256 := by
    have R := H.ok.wf.rv_wf r rd
    rw [fp] at R
    rcases R with ⟨obj,x,l,hf,e⟩ | ⟨⟨n,e,lt⟩,parts⟩
    · obtain ⟨_,_,_,lr⟩ := H.ok.wf.rf_wf _ _ _ hf
      obtain ⟨y,m,hf',hm⟩ := num l (by rw [← fp]; exact lr)
      obtain rfl := H.ok.wf.rf_unique x y l r hf hf'
      rw [e,hm] at obj; cases obj
    · refine ⟨n,e,by rwa [width_sum bits,pow_mul] at lt,fun x l i j m hf hi hj hm => ?_⟩
      have := (parts x l hf).2 i j (m / 256^j % 256) hi hj (by rw [bits l (List.mem_of_getElem? hi),hm,part_eight])
      rw [bits l (List.mem_of_getElem? hi),e,part_eight] at this
      exact Option.some.inj this
  obtain ⟨n,hn,lt,parts⟩ := number rd fp fun l h => by obtain ⟨x,m,h1,-,h3⟩ := one l h; exact ⟨x,m,h1,h3⟩
  obtain ⟨n',hn',lt',parts'⟩ := number rd' fp' fun l h => by obtain ⟨x,m,-,h2,h3⟩ := one l h; exact ⟨x,m,h2,h3⟩
  have same : n = n' := by
    rw [← Nat.mod_eq_of_lt lt,← Nat.mod_eq_of_lt lt']
    refine mod_of_bytes _ _ _ fun i hi => ?_
    have hl := List.getElem?_eq_getElem hi
    obtain ⟨x,m,h1,h2,h3⟩ := one _ (List.mem_of_getElem? hl)
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (H.ok.wf.rf_wf _ _ _ h1).2.2.1
    rw [parts x _ i j m h1 hl hj h3,parts' x _ i j m h2 hl hj h3]
  exact ⟨n,by simp [Exec.wv,Exec.acc?,ew,hn],by simp [Exec.wv,Exec.acc?,ew',hn',same]⟩

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Books.alike
