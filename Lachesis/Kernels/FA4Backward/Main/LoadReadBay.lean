import Kernels.FA4Backward.Main.LoadReadEffect
import Kernels.FA4Backward.Main.LoadReadTransfer

/-! # The two staging intervals of each output warpgroup -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


variable {d d' : Grad} {s s' : Nat}

structure Bay (t : S.Thread) (d : Grad) (c p : Nat) : Prop where
  cta : block t = c
  grad : d ≠ .q
  lo : Final.src t d ≤ p
  hi : p < Final.src t d + 16384

theorem Bay.equal (a : Bay t d c p) (b : Bay u d' c p) :
    block t = block u ∧ d = d' ∧ Final.group t = Final.group u := by
  obtain ⟨ct,g,lo,hi⟩ := a
  obtain ⟨cu,g',lower,upper⟩ := b
  refine ⟨ct.trans cu.symm,?_⟩
  cases d <;> cases d' <;> try contradiction
  all_goals
    simp only [Final.src,Final.group,Final.region,reduceCtorEq,↓reduceIte] at lo hi lower upper
    unfold Final.group
    first | exact ⟨rfl,by omega⟩ | exfalso; omega

theorem Bay.region (a : Bay t d c p) : TileByte p := by
  obtain ⟨_,_,lo,hi⟩ := a
  unfold Final.src Final.group Final.region at lo hi
  unfold TileByte
  split at lo <;> split at hi <;> omega

theorem source_fp {o : H.E}
    (read : H.X.ev x = .unit o ⟨sharedBytes c p k,.read .weak (.feed .src) v⟩) :
    H.X.fp x = sharedBytes c p k := by
  rw [fp_unit read]
  exact Reduction.shared_map S c p k

theorem Transfer.bay (a : Transfer D H pos t d s x) (hit : H.X.In x (some 1,sm c p)) :
    Bay t d c p := by
  obtain ⟨_,_,_,ev⟩ := a.event
  rw [In,source_fp ev] at hit
  obtain ⟨j,hj,eq⟩ := mem_sharedBytes.mp hit
  simp [sm_eq] at eq
  exact ⟨by omega,a.grad,by omega,by omega⟩

theorem Spill.bay (w : Spill D H pos t d s k x) (hit : H.X.In x (some 1,sm c p)) :
    Bay t d c p ∧ Final.offset t d k ≤ p ∧ p < Final.offset t d k+16 := by
  obtain ⟨r,hr,_,own⟩ := w.event
  rw [In,(fp_own own).trans (Reduction.shared_map S _ _ 4)] at hit
  obtain ⟨b,hb,eq⟩ := mem_sharedBytes.mp hit
  simp [sm_eq,Final.offset] at eq
  unfold Final.offset
  have hk := w.vector
  exact ⟨⟨by omega,w.grad,by omega,by omega⟩,by omega,by omega⟩

theorem Spill.meet_store (left : Spill D H pos t d s j x) (right : Spill D H pos u d' s' k y)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) :
    t = u ∧ d = d' ∧ j = k := by
  obtain ⟨bay,lo,hi⟩ := left.bay hx
  obtain ⟨bay',lo',hi'⟩ := right.bay hy
  obtain ⟨cta,rfl,same⟩ := bay.equal bay'
  unfold Final.offset Final.src at lo hi lo' hi'
  rw [same] at lo hi
  obtain ⟨a,b⟩ := left.role
  obtain ⟨a',b'⟩ := right.role
  unfold Final.group warp at same
  unfold warp at a b a' b'
  exact ⟨Setup.thread_ext (left.active.launch.trans right.active.launch.symm) cta
    (by omega),rfl,by omega⟩

theorem spill_width (w : {ws : List Nat // ws.length = 4}) (t : S.Thread) (p : Nat) :
    ((Reduce.spill t p w.val).own[0]?.getD []).length = 4 := by
  simp [Reduce.spill,AllReduce.writeVec,w.property]

theorem spill_event (w : {ws : List Nat // ws.length = 4}) (t : S.Thread) (p : Nat)
    (hj : j < 4) :
    ∃ v, ((Reduce.spill t p w.val).own[0]?).bind (·[j]?) =
      some (.acc ⟨sharedBytes (block t) (p+j*4) 4,.write .weak v⟩) := by
  obtain ⟨ws,len⟩ := w
  rcases ws with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,tail⟩⟩⟩⟩⟩ <;> simp at len
  interval_cases j <;> exact ⟨_,rfl⟩

theorem Spill.word_index (w : Spill D H pos t d s k x)
    (path : Evidence D H pos) (hit : H.X.In x (some 1,sm c p))
    {name : H.E → Name S.Thread Place}
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) :
    name x = .own t (pos t (spillAt D t d s k)) 0 ((p - Final.offset t d k)/4) := by
  obtain ⟨l,hl,v,own⟩ := w.event
  obtain ⟨n,j,eq,hx,hj⟩ := Prog.own_name hn own
  obtain rfl : n = pos t (spillAt D t d s k) := (Prod.mk.inj eq).2.symm
  obtain ⟨_,_,hr,sh⟩ := path.shaped w.active
    (Final.at_write D w.role w.grad w.strip w.vector) own (by simp [Fields.read])
  obtain ⟨ws,rfl⟩ := sh.1
  rw [ownAt,hr,Option.bind_some] at hj
  have bound : j < 4 := by
    rw [← spill_width ws t (Final.offset t d k)]
    exact List.getElem?_eq_some_iff.mp (show
      ((Reduce.spill t (Final.offset t d k) ws.val).own[0]?.getD [])[j]? =
        some (.acc ⟨sharedBytes (block t) (Final.offset t d k+l*4) 4,.write .weak v⟩) from hj) |>.1
  obtain ⟨_,cell⟩ := spill_event ws t (Final.offset t d k) bound
  have loc := (Lachesis.Access.mk.inj (Ev.acc.inj (Option.some.inj (cell.symm.trans hj)))).1
  rw [In,(fp_own own).trans (Reduction.shared_map S _ _ 4),←loc] at hit
  obtain ⟨b,hb,e⟩ := mem_sharedBytes.mp hit
  simp [sm_eq] at e
  rwa [show (p - Final.offset t d k)/4 = j by omega]

theorem Spill.unique (w : Spill D H pos t d s k x) (z : Spill D H pos t d s k y)
    (path : Evidence D H pos)
    (hx : H.X.In x (some 1,sm c p)) (hy : H.X.In y (some 1,sm c p)) : x = y := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  exact inj ((w.word_index path hx hn).trans (z.word_index path hy hn).symm)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Spill.unique
