import Kernels.GatedDelta.NumLoads
import Kernels.GatedDelta.Heap

/-! # Warp 9 brings each chunk's rows

Each half of a tile is one copy of host bytes that nobody has written, and one of zeros past the prompt's end. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec Walk
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {i a u n : Nat}

/-- The rows of the array `x` that belong to the prompt `b`, in 16 bits; zeros past its end. -/
def given (k : KLaunch) (b : Nat) (x : Arr) (heads head i d : Nat) : Nat :=
  if i < start k (b+1) - start k b then (k.word (x.addr k + 256*(heads*(start k b + i) + head) + 4*(d/2))).field (2*(d%2)) 2 else 0

/-- What is read where nothing was written is what the host put there. -/
theorem init_read (he : (k.prog d).Executes H.runs H.X) {r : H.E} (rd : H.X.Reads r) (heap : ∀ l ∈ H.X.fp r, ∃ a b, l = .heap a b) (from_ : ∀ {w l}, H.X.rf w l r → H.X.IsInit w) :
    ∃ N, H.X.rv r = .num N ∧ N < 2^span H (H.X.fp r) ∧ ∀ z l b, (H.X.fp r)[z]? = some l → k.init d l = .num b → b < 256 → bits N (8*z) 8 = b := by
  have ev {w : H.E} {l : Loc} (rf : H.X.rf w l r) : H.X.ev w = .init l (k.init d l) := by
    obtain ⟨l',v',hv⟩ := from_ rf
    obtain rfl : l = l' := by simpa [Exec.In,Exec.fp,hv] using (H.ok.wf.rf_wf _ _ _ rf).2.2.1
    rw [hv,he.initial_value hv]; rfl
  rcases H.ok.wf.rv_wf r rd with ⟨obj,w,l,rf,e⟩ | ⟨⟨N,hN,lt⟩,sl⟩
  · obtain ⟨a,b,rfl⟩ := heap l (H.ok.wf.rf_wf _ _ _ rf).2.2.2
    rw [e,Exec.wv,ev rf] at obj
    exact absurd ((heap_init k d a b).symm.trans obj) (by decide)
  refine ⟨N,hN,lt,fun z l b hz hb small => ?_⟩
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total r l rd (List.mem_of_getElem? hz)
  have s8 : (H.X.space l).bits = 8 := by obtain ⟨a,b,rfl⟩ := heap l (List.mem_of_getElem? hz); rw [H.graph.space]; rfl
  have := (sl w l rf).2 z 0 b hz (by rw [Exec.fp,ev rf]; rfl) (by rw [Exec.wv,ev rf,hb,s8]; simp [Val.part,bits]; omega)
  rw [hN,s8] at this
  exact Option.some.inj this

/-- What is read from the host's inputs is what the host put there. -/
theorem input_read (he : (k.prog d).Executes H.runs H.X) {r e : H.E} {ls : List Loc} {v : Val} {o : AsyncOperand} (ev : H.X.ev r = .unit e ⟨ls,.read .weak (.feed o) v⟩)
    (src : ∀ l ∈ ls, ∃ x : Arr, x ∉ [Arr.out,.pool,.work] ∧ ∃ j < x.size k, k.allocLoc 1 (x.addr k + j) = some l) :
    ∃ N, H.X.rv r = .num N ∧ N < 2^span H ls ∧ ∀ z l b, ls[z]? = some l → k.init d l = .num b → b < 256 → bits N (8*z) 8 = b := by
  have fp : H.X.fp r = ls := by rw [Exec.fp,ev]
  have heap : ∀ l ∈ H.X.fp r, ∃ a b, l = .heap a b := fun l hl => by
    obtain ⟨x,-,j,-,al⟩ := src l (fp ▸ hl)
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte al
    exact ⟨_,_,rfl⟩
  rw [← fp]
  refine init_read he (by simp [Exec.Reads,Exec.acc?,ev,_root_.Lachesis.Op.reads]) heap fun {w l} rf => ?_
  obtain ⟨wr,-,lw,lr⟩ := H.ok.wf.rf_wf _ _ _ rf
  by_contra hi
  obtain ⟨x,hx,j,hj,al⟩ := src l (fp ▸ lr)
  obtain ⟨a,b,rfl⟩ := heap l lr
  exact H.inputs wr hi lw (by rw [H.graph.space]; rfl) x hx j hj al

namespace Scene

/-- A copy of the unit that an item issues writes what it read. -/
theorem copied {x : Tree.Item} {q : Nat} {op : AsyncOp} {e i s : H.E} {fp : List Loc} (hx : (σ.tags t)[q]? = some (some x)) (one : x.recd.unit.length ≤ 1) (hs : x.recd.own[0]? = some [.issue op])
    (hi : H.X.ev i = .own t (t,q) 0 (.issue op)) (ee : H.X.ev e = .unit i ⟨fp,.copy s⟩) : σ.Did e t q (some op) fp ∧ H.X.Writes e ∧ H.X.wv e = H.X.rv s := by
  have item := σ.item hx
  have ni : ¬H.X.IsInit e := by rintro ⟨_,_,h⟩; rw [ee] at h; cases h
  have wr : H.X.Writes e := by simp [Exec.Writes,Exec.acc?,ee,_root_.Lachesis.Op.writes]
  obtain ⟨t',a',rc,τ,Q⟩ := touch ni (.inr wr)
  obtain ⟨t1,a1,u1,j1,r1,b1,n1,h1,h2,n2,h3⟩ := Prog.unit_name (Protocol.names H) ee
  obtain ⟨a2,j2,e2,n3,-⟩ := Prog.own_name (Protocol.names H) hi
  rw [n2] at n3
  cases n3; cases e2
  refine ⟨⟨rc,τ,?_⟩,wr,by simp [Exec.wv,Exec.acc?,ee]⟩
  rcases Q.stands with ⟨_,_,_,n,-⟩ | ⟨u2,j3,b2,n,h4,rfl⟩ <;> rw [n1] at n <;> cases n
  obtain rfl := Option.some.inj (h1.symm.trans Q.here)
  obtain rfl := Option.some.inj (h2.symm.trans h4)
  obtain rfl := Option.some.inj (item.symm.trans h1)
  obtain ⟨fp,op⟩ := b1
  obtain ⟨e1,e2⟩ := Access.mk.inj h3
  dsimp only at e1 e2
  have h0 : u1 = 0 := by
    obtain ⟨_,h,-⟩ := Option.bind_eq_some_iff.mp h4
    have := (List.getElem?_eq_some_iff.mp h).1
    omega
  subst h0
  refine ⟨Q,?_,e1.symm,?_⟩
  · dsimp only; unfold Rec.starts; rw [hs]; rfl
  cases op <;> simp [Op.mapR] at e2
  rfl

/-- **A copy writes what it read.** -/
theorem copy_wrote (he : (k.prog d).Executes H.runs H.X) {x : Tree.Item} {q : Nat} {b : Fin 4} {m h r o : Nat} {w : MbWord} (hx : (σ.tags t)[q]? = some (some x)) (rec_ : x.recd = loaded k t.1 b m h r u o w x.told) :
    ∃ e s, σ.Did e t q (some .bulkMb) (tileShared t.1 o (inside m r)) ∧ H.X.Writes e ∧ H.X.wv e = H.X.rv s ∧ ∃ i v, H.X.ev s = .unit i ⟨tileGlobal k b m h r u,.read .weak (.feed .src) v⟩ := by
  have item := σ.item hx
  rw [rec_] at item
  obtain ⟨e,i,s,-,hi,-,ee,es⟩ := transfer_events he item
  have C := copied hx (by rw [rec_]; exact le_rfl) (by rw [rec_]; rfl) hi ee
  exact ⟨e,s,C.1,C.2.1,C.2.2,i,_,es⟩

/-- Its other write pads with zeros. -/
theorem pad_wrote {x : Tree.Item} {q : Nat} {b : Fin 4} {m h r o : Nat} {w : MbWord} (hx : (σ.tags t)[q]? = some (some x)) (rec_ : x.recd = loaded k t.1 b m h r u o w x.told) (ne : (tileShared t.1 o (outside m r)).isEmpty = false) :
    ∃ e, σ.Did e t q (some .bulkMb) (tileShared t.1 o (outside m r)) ∧ H.X.Writes e ∧ H.X.wv e = .num 0 := by
  obtain ⟨e,s,c,he,-,hop,-,-,τ,T,h⟩ := σ.unit_access hx (u := 0) (j := 4) (op := .bulkMb) (A := ⟨tileShared t.1 o (outside m r),.write .weak 0⟩) (by
    rw [rec_]; unfold loaded transferred; rw [ne]; rfl) (by rw [rec_]; rfl) (by rw [rec_]; exact le_rfl) (.inl rfl)
  have hop := hop _ rfl
  exact ⟨e,⟨_,τ,T,h.1,h.2.1,h.2.2⟩,by simp [Exec.Writes,Exec.acc?,he,hop,_root_.Lachesis.Op.writes],by simp [Exec.wv,Exec.acc?,he,hop]⟩

end Scene

theorem entry_spot {r e y : Nat} (hr : r < 64) (he : e < 64) (hy : y < 2) : Inverse.cell 0 r e + y = spot r e y := by
  have h : ∀ r < 64, ∀ e < 64, ∀ y < 2, Inverse.cell 0 r e + y = spot r e y := by decide +kernel
  exact h r hr e he y hy

namespace Scene
open Loader

/-- What a tile's array and heads are. -/
def _root_.Lachesis.GatedDelta.Loader.Port.heads (l : Port) (h : Nat) : Nat × Nat := if l.map.val < 2 then (16,h/2) else (32,h)

/-- The checks of the copies of a half. -/
def halfOk (l : Port) (u : Nat) : Bool :=
  let z := Port.zone l
  !z.tensor && Nat.beq z.size 16384 && spots .loader z (some .bulkMb) ((0,32),8192*u,8192*u+8192) (l.pos+2+u) (l.pos+2+u) 0 (l.pos+2+u) (l.pos+2+u) && quiet z ((0,32),8192*u,8192*u+8192) (l.pos+2+u+1) 5000

/-- **The rows of a chunk** are in their stage, once the loader has put them there. -/
theorem Over.rows (over : σ.Over) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (hr : role (wp t) = .loader) (el : elected t) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i) (l : Port) :
    ∀ r < 64, ∀ c < 128, σ.Kept (bytes t.1 2 ((Port.zone l).start (prior k t.1 i + a) + entry r c)) (10000*(prior k t.1 i + a)+5000)
      (given k (seqNo k t.1 i) (_root_.Lachesis.GatedDelta.tensor l.map) (l.heads (headNo k t.1 i)).1 (l.heads (headNo k t.1 i)).2 (64*a+r) c) := by
  intro r hr' c hc
  have s := H.setup
  obtain ⟨u,e,hu,he',rfl⟩ : ∃ u e, u < 2 ∧ e < 64 ∧ c = 64*u+e := ⟨c/64,c%64,by omega,by omega,by omega⟩
  obtain ⟨b,x,hx,act,eff,good,D⟩ := over.loads hσ hr el hi ha l hu
  have hT : rowEnd k t.1 i ≤ T k := s.start_le (s.seq_lt t.1.isLt hi)
  have hh : headNo k t.1 i < 32 := Nat.mod_lt _ (by decide)
  have rec_ : x.recd = loaded k t.1 l.map (rowEnd k t.1 i) (headNo k t.1 i) (start k (seqNo k t.1 i) + 64*a) u (l.dest (prior k t.1 i + a) u) (l.x.word false (prior k t.1 i + a)) x.told := by
    have c := good.2
    rw [act] at eff c
    exact eff.2 _ hT c
  generalize hN : prior k t.1 i + a = N at *
  have dst : l.dest N u = (Port.zone l).start N + 8192*u := by cases l <;> rfl
  have ok : halfOk l u = true := by
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> cases l <;> decide +kernel
  unfold halfOk at ok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at ok
  obtain ⟨⟨⟨tz,sz⟩,k1⟩,k2⟩ := ok
  have lies {I : List (Nat × Nat × Nat)} (hI : ∀ i ∈ I, i ∈ idx) : Lies (Port.zone l) t.1 (N+0) ((0,32),8192*u,8192*u+8192) (tileShared t.1 (l.dest N u) I) := by
    intro l' hl
    obtain ⟨i,hi,rfl⟩ := mem_shared.1 hl
    obtain ⟨h1,h2,h3⟩ := mem_idx.1 (hI i hi)
    have := spot_lt h1 h2 h3
    refine ⟨0,8192*u + _root_.Lachesis.GatedDelta.spot i.1 i.2.1 i.2.2,?_,⟨⟨le_rfl,by show (0:Nat)%32 < 32; decide⟩,by dsimp only; omega,by dsimp only; omega⟩,by decide,by omega⟩
    unfold Zone.loc; rw [tz,dst,Nat.add_zero]; simp only [Bool.false_eq_true,ite_false]; congr 1; omega
  have s8 {I : List (Nat × Nat × Nat)} : ∀ l' ∈ tileShared t.1 (l.dest N u) I, (H.X.space l').bits = 8 := fun l' hl => by
    obtain ⟨i,hi,rfl⟩ := mem_shared.1 hl; rw [(space_sm H _ _).1]; rfl
  -- each byte
  have byte : ∀ y < 2, σ.Kept [sm t.1 ((Port.zone l).start N + entry r (64*u+e) + y)] (10000*N+5000)
      (given k (seqNo k t.1 i) (_root_.Lachesis.GatedDelta.tensor l.map) (l.heads (headNo k t.1 i)).1 (l.heads (headNo k t.1 i)).2 (64*a+r) (64*u+e) / 256^y % 256) := by
    intro y hy
    have loc : sm t.1 ((Port.zone l).start N + entry r (64*u+e) + y) = sm t.1 (l.dest N u + _root_.Lachesis.GatedDelta.spot r e y) := by
      rw [dst,← entry_spot hr' he' hy]
      unfold entry
      rw [show (64*u+e)/64 = u by omega,show (64*u+e)%64 = e by omega]; congr 1; omega
    rw [loc]
    have mem : (r,e,y) ∈ idx := mem_idx.2 ⟨hr',he',hy⟩
    by_cases h : start k (seqNo k t.1 i) + 64*a + r < rowEnd k t.1 i
    · -- a row of the prompt
      have hin := mem_inside.2 ⟨mem,h⟩
      obtain ⟨ev,src,D',w,wv,i0,v0,es⟩ := copy_wrote he hx rec_
      obtain ⟨M,rv,lt,sl⟩ := input_read he es (fun l' hl => by
        obtain ⟨j,hj,al⟩ := s.tile_within hT hh hu hl
        exact ⟨_,by cases l <;> decide,j,hj,al⟩)
      obtain ⟨z,h1,h2⟩ := tile_index (k := k) (j := l.map) (h := headNo k t.1 i) (u := u) hin t.1 (l.dest N u)
      have val := s.tile_input (j := l.map) (by cases l <;> decide) hT hh hu hin
      dsimp only at val
      have len : (tileGlobal k l.map (rowEnd k t.1 i) (headNo k t.1 i) (start k (seqNo k t.1 i) + 64*a) u).length = (tileShared t.1 (l.dest N u) (inside (rowEnd k t.1 i) (start k (seqNo k t.1 i) + 64*a))).length := by simp [tileGlobal,tileShared]
      have g8 : ∀ l' ∈ tileGlobal k l.map (rowEnd k t.1 i) (headNo k t.1 i) (start k (seqNo k t.1 i) + 64*a) u, (H.X.space l').bits = 8 := fun l' hl => by
        obtain ⟨j,-,al⟩ := s.tile_within hT hh hu hl
        obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte al
        rw [H.graph.space]; rfl
      have K := (Kept.write hσ (T := 10000*(N+0)+5000) D' w (wv.trans rv) (by rw [span_eq s8,← len,← span_eq g8]; exact lt) D hr k1 (lies fun i hi => (mem_inside.1 hi).1) k2 (by decide) (by cases l <;> simp only [Port.pos] <;> omega) le_rfl).one h2
      rw [s8 _ (List.mem_of_getElem? h2),sl z _ _ h1 val (Nat.mod_lt _ (by decide))] at K
      convert K using 3
      unfold given Port.heads
      rw [ite_eq_left (show 64*a+r < start k (seqNo k t.1 i+1) - start k (seqNo k t.1 i) by unfold rowEnd at h; omega)]
      split <;> (rw [show start k (seqNo k t.1 i) + 64*a + r = start k (seqNo k t.1 i) + (64*a+r) by omega])
    · -- past its end
      have hout := mem_outside.2 ⟨mem,Nat.le_of_not_lt h⟩
      have hl : sm t.1 (l.dest N u + _root_.Lachesis.GatedDelta.spot r e y) ∈ tileShared t.1 (l.dest N u) (outside (rowEnd k t.1 i) (start k (seqNo k t.1 i) + 64*a)) := mem_shared.2 ⟨_,hout,rfl⟩
      obtain ⟨ev,D',w,wv⟩ := pad_wrote hx rec_ (by rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem hl)
      obtain ⟨z,hz⟩ := List.mem_iff_getElem?.mp hl
      have K := (Kept.write hσ (T := 10000*(N+0)+5000) D' w wv (Nat.two_pow_pos _) D hr k1 (lies fun i hi => (mem_outside.1 hi).1) k2 (by decide) (by cases l <;> simp only [Port.pos] <;> omega) le_rfl).one hz
      rw [s8 _ hl] at K
      convert K using 1
      unfold given
      rw [ite_eq_right (show ¬64*a+r < start k (seqNo k t.1 i+1) - start k (seqNo k t.1 i) by unfold rowEnd at h; omega)]
      simp [bits]
  -- two bytes make an element
  have small : given k (seqNo k t.1 i) (_root_.Lachesis.GatedDelta.tensor l.map) (l.heads (headNo k t.1 i)).1 (l.heads (headNo k t.1 i)).2 (64*a+r) (64*u+e) < 65536 := by
    unfold given; split
    · unfold Nat.field; exact Nat.mod_lt _ (by decide)
    · decide
  have K := (byte 0 (by decide)).append (byte 1 (by decide)) (b := 8) (fun l' hl => by obtain rfl := List.mem_singleton.mp hl; rw [(space_sm H _ _).1]; rfl) (fun l' hl => by obtain rfl := List.mem_singleton.mp hl; rw [(space_sm H _ _).1]; rfl)
  have s1 : span H [sm t.1 ((Port.zone l).start N + entry r (64*u+e) + 0)] = 8 := by unfold span; simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; rw [(space_sm H _ _).1]; rfl
  rw [s1] at K
  convert K using 1
  · rfl
  · simp only [Nat.pow_zero,Nat.pow_one,Nat.div_one]; omega

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Over.rows
