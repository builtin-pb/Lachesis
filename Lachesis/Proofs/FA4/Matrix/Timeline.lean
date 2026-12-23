import Proofs.FA4.Matrix.Cell
import Proofs.Kit.Matrix.Handoff
import Proofs.FA4.Protocol.Points

/-!
# One timeline for tensor memory, from conflict order to last writers

A block has a phase and a half-tile. The phases can be numbered by
a fixed tile count or by the prefix sums of a work stream. In either
case the column determines the operations that can share the cell.
The synchronization edges used to order conflicts are also the edges
that identify the value at each read in the output proof.
-/

namespace Lachesis.FA4

open Front Lachesis.FA4.Matrix Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E B : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {i e q x : E} {p r : Point}
  {c j k row col : Nat} {isO : Bool} {op op' : LaneOp} {b b' : B}

/-- The predicates come from each kernel's classification of accesses.
The block type carries its own bounds on the tile and key number. -/
structure Timeline (ℓ : KLaunch) (B E : Type) where
  phase : B → Nat
  group : B → Nat
  mul : B → Bool → Nat → Point
  lane : B → LaneOp → Nat → Point
  touch : Thread ℓ → Point → E → E → Prop
  acc : Thread ℓ → E → E → B → Bool → Nat → Prop
  move : Thread ℓ → E → E → B → Nat → LaneOp → Nat → Nat → Prop
  feed : Thread ℓ → E → E → B → Nat → Nat → Prop

namespace Timeline

/-- The parts of each kernel's matrix proof needed by both clients. -/
structure Handoffs (D : Timeline ℓ B E) (c : Nat) (d : KDecoded) (f : Profile ℓ runs)
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  events : (ℓ.prog d).Executes runs G
  edge : ∀ {t p i e}, D.touch t p i e → G.IssueEdge i e
  read : ∀ {t p i e}, D.touch t p i e → G.Reads e → G.operand? e ≠ none
  write : ∀ {t p i e}, D.touch t p i e → G.Writes e → ∃ fp n, G.ev e = .unit i ⟨fp,.write .weak n⟩
  product : ∀ {t i e b o j}, D.acc t i e b o j →
    Engine f c t ∧ j < 8 ∧ At f G t (D.mul b o j) 0 i ∧
    G.Issued e i (.mma (baseCol o (D.group b)) (128,128)) ∧
    (G.operand? e = none ∨ G.operand? e = some .acc)
  pack : ∀ {t i e b j col}, D.feed t i e b j col →
    Engine f c t ∧ j < 8 ∧ At f G t (D.mul b true j) 0 i ∧
    G.Issued e i (.mma (baseCol true (D.group b)) (128,128)) ∧
    G.operand? e = some .tmem ∧ 64+128*D.group b+8*j ≤ col ∧ col < 64+128*D.group b+8*j+8
  transfer : ∀ {t i e b j op row col}, D.move t i e b j op row col →
    t.1.val = c ∧ t.2.val = 128 * (if op.output then 2 else D.group b) + row ∧
    At f G t (D.lane b op j) 0 i ∧ G.Issued e i op.issue ∧
    G.operand? e = (if op.write then none else some .tmem) ∧
    (let a : Lane := ⟨op,D.group b,j⟩; a.col ≤ col ∧ col < a.col + a.n)
  pv_qk : ∀ {b b' j k}, j < 8 → D.group b = D.group b' → D.phase b < D.phase b' →
    D.mul b true j < D.mul b' false k
  publish : ∀ {t u i q w x b b' j k o op row col},
    D.acc t i w b o j → D.move u q x b' k op row col → G.obj w = false → G.obj x = false →
    op.output = o → D.group b = D.group b' → D.phase b ≤ D.phase b' → G.BaseCause w x
  release : ∀ {t u i q w x b b' j k o op row col},
    D.move t i w b j op row col → D.acc u q x b' o k → G.obj w = false → G.obj x = false →
    op.output = o → D.group b = D.group b' → D.phase b < D.phase b' → G.BaseCause w x
  supply : ∀ {t u i q w x b b' j k row col},
    D.move t i w b j .pack row col → D.feed u q x b' k col → G.obj w = false → G.obj x = false →
    D.group b = D.group b' → D.phase b ≤ D.phase b' → G.BaseCause w x
  reuse : ∀ {t u i q w x b b' j k op row col},
    D.feed t i w b j col → D.move u q x b' k op row col → G.obj w = false → G.obj x = false →
    op.output = false → D.group b = D.group b' → D.phase b < D.phase b' → G.BaseCause w x
  consume : ∀ {t u i q w x b b' j k col},
    D.acc t i w b false j → D.feed u q x b' k col → G.obj w = false → G.obj x = false →
    D.group b = D.group b' → D.phase b ≤ D.phase b' → G.BaseCause w x
  serial : ∀ {t p r i q w x}, D.touch t p i w → D.touch t r q x → i = q ∨ G.po i q ∨ G.po q i
  classify : ∀ {t p i x row col}, D.touch t p i x → G.In x (.cell c row col) →
    ∃ t p i b, D.touch t p i x ∧ D.group b = half col ∧ ((∃ j, D.acc t i x b (output col) j) ∨
      (output col = false ∧ ∃ j, D.feed t i x b j col) ∨
      ∃ j op, op.output = output col ∧ D.move t i x b j op row col)

/-- A prior store, with any numerical value, suffices for safety. -/
def Cover (D : Timeline ℓ B E) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (e : E) (l : Loc) : Prop :=
  ∃ u p q x, D.touch u p q x ∧ G.Writes x ∧ G.In x l ∧ G.BaseCause x e

namespace Handoffs

open Exec (pipes)
variable {D : Timeline ℓ B E} (H : D.Handoffs c d f G)

include H

theorem writes_none (tw : D.touch t p i e) (hw : G.Writes e) : G.operand? e = none := by
  obtain ⟨_,_,he⟩ := H.write tw hw
  simp [Exec.operand?,Exec.acc?,he,Op.operand?]

/-- A touch of a cell reads no map: its operand is a matrix one (`classify`). -/
theorem not_map (tw : D.touch t p i e) (hl : G.In e (.cell c row col)) :
    ∀ a ok, G.operand? e ≠ some (.map a ok) := by
  obtain ⟨_,_,_,b,-,-,h⟩ := H.classify tw hl
  rcases h with ⟨j,h⟩ | ⟨-,j,h⟩ | ⟨j,op,-,h⟩
  · rcases (H.product h).2.2.2.2 with h | h <;> simp [h]
  · simp [(H.pack h).2.2.2.2.1]
  · rw [(H.transfer h).2.2.2.2.1]; split <;> simp

theorem space_cell (row col : Nat) : G.space (.cell c row col) = .tmem := by
  obtain ⟨_,_,_,_,_,_,_,hs,-⟩ := H.events
  rw [hs]
  rfl

/-- The first MMA of a block gives a prior write for its later
reductions, and also for the next block's accumulating PV. -/
theorem earlier (h : D.acc t i e b isO j)
    (ho : G.operand? e = some .acc) (hy : D.touch t r q x)
    (ha : D.acc t q x b' isO 0) (hw : G.Writes x) (hl : G.In x (.cell c row col))
    (hg : D.group b' = D.group b) (hp : D.mul b' isO 0 < D.mul b isO j) :
    D.Cover G e (.cell c row col) := by
  obtain ⟨_,_,pi,hi,_⟩ := H.product h
  obtain ⟨_,_,pq,hq,_⟩ := H.product ha
  have hpo := pq.po H.events.upTo pi hp
  refine ⟨_,_,_,_,hy,hw,hl,Exec.Pipe.toBase ⟨_,_,_,_,hq,hi,hpo,?_,nofun⟩⟩
  simp [pipes,ho,H.writes_none hy hw,hg]

theorem covered (h : D.touch t p i e) (hl : G.In e (.cell c row col)) (hr : G.Reads e)
    (hc : D.Cover G e (.cell c row col)) :
    ∃ u p q x, D.touch u p q x ∧ G.Writes x ∧ G.In x (.cell c row col) ∧ x ≠ e ∧ G.Cause x e := by
  obtain ⟨u,p',q,x,hw,hwr,hx,hb⟩ := hc
  have hne : x ≠ e := by
    rintro rfl
    exact H.read h hr (H.writes_none hw hwr)
  exact ⟨_,_,_,_,hw,hwr,hx,hne,hb.on_cell hx hl (H.space_cell ..) hne (H.not_map hw hx) (H.not_map h hl)⟩

private theorem serial_pipe {a a' : AsyncOp} (hx : D.touch t p i e) (hy : D.touch t r q x)
    (hne : ¬G.SameUnit e x) (hi : G.Issued e i a) (hq : G.Issued x q a')
    (na : a ≠ .tcCp true) (na' : a' ≠ .tcCp true) (hf : pipes (a,G.operand? e) (a',G.operand? x)) (hb : pipes (a',G.operand? x) (a,G.operand? e)) :
    G.BaseCause e x ∨ G.BaseCause x e := by
  rcases H.serial hx hy with rfl | hp | hp
  · exact (hne ⟨i,(H.edge hx).2,(H.edge hy).2⟩).elim
  · exact .inl (Exec.Pipe.toBase ⟨i,q,a,a',hi,hq,hp,hf,(absurd · na)⟩)
  · exact .inr (Exec.Pipe.toBase ⟨q,i,a',a,hq,hi,hp,hb,(absurd · na')⟩)

private theorem accumulators (hx : D.touch t p i e) (hy : D.touch u r q x)
    (hne : ¬G.SameUnit e x) (hw : G.operand? e = none) (hg : D.group b = D.group b')
    (ha : D.acc t i e b isO j) (hb : D.acc u q x b' isO k) :
    G.BaseCause e x ∨ G.BaseCause x e := by
  obtain ⟨en,_,_,hi,_⟩ := H.product ha
  obtain ⟨en',_,_,hq,hop⟩ := H.product hb
  obtain rfl := en.eq en'
  apply serial_pipe H hx hy hne hi hq nofun nofun
  all_goals rcases hop with ho|ho <;> simp [pipes,hw,ho,hg]

private theorem lanes (hx : D.touch t p i e) (hy : D.touch u r q x)
    (hne : ¬G.SameUnit e x) (hw : G.operand? e = none) (hg : D.group b = D.group b')
    (ha : D.move t i e b j op row col) (hb : D.move u q x b' k op' row col)
    (hs : op.output = op'.output) : G.BaseCause e x ∨ G.BaseCause x e := by
  obtain ⟨ct,ot,_,it,ht,_⟩ := H.transfer ha
  obtain ⟨cu,ou,_,iu,hu,_⟩ := H.transfer hb
  obtain rfl : t = u := Prod.ext (Fin.ext (ct.trans cu.symm)) (Fin.ext (by rw [ot,ou,hg,hs]))
  have hwr : op.write = true := by
    rw [hw] at ht
    split at ht
    · assumption
    · contradiction
  apply serial_pipe H hx hy hne it iu (by cases op <;> nofun) (by cases op' <;> nofun)
  all_goals rw [ht,hu,LaneOp.issue,LaneOp.issue,hwr]; cases op'.write <;> rfl

private theorem acc_lane (hx : D.touch t p i e) (hy : D.touch u r q x) (hg : D.group b = D.group b')
    (ha : D.acc t i e b op.output j) (hb : D.move u q x b' k op row col) :
    G.BaseCause e x ∨ G.BaseCause x e := by
  rcases le_or_gt (D.phase b) (D.phase b') with hn | hn
  · exact .inl (H.publish ha hb (H.edge hx).1 (H.edge hy).1 rfl hg hn)
  · exact .inr (H.release hb ha (H.edge hy).1 (H.edge hx).1 rfl hg.symm hn)

private theorem acc_feed (hx : D.touch t p i e) (hy : D.touch u r q x)
    (hw : G.operand? e = none) (hg : D.group b = D.group b')
    (ha : D.acc t i e b false j) (hb : D.feed u q x b' k col) :
    G.BaseCause e x ∨ G.BaseCause x e := by
  rcases le_or_gt (D.phase b) (D.phase b') with hn | hn
  · exact .inl (H.consume ha hb (H.edge hx).1 (H.edge hy).1 hg hn)
  obtain ⟨en,_,pa,hi,_⟩ := H.product ha
  obtain ⟨en',hj,pb,hu,ht,_⟩ := H.pack hb
  obtain rfl := en.eq en'
  have hp := pb.po H.events.upTo pa (H.pv_qk hj hg.symm hn)
  exact .inr (Exec.Pipe.toBase ⟨_,_,_,_,hu,hi,hp,by rw [ht,hw]; rfl,nofun⟩)

private theorem pack_feed (hx : D.touch t p i e) (hy : D.touch u r q x)
    (hg : D.group b = D.group b') (ha : D.move t i e b j .pack row col) (hb : D.feed u q x b' k col) :
    G.BaseCause e x ∨ G.BaseCause x e := by
  rcases le_or_gt (D.phase b) (D.phase b') with hn | hn
  · exact .inl (H.supply ha hb (H.edge hx).1 (H.edge hy).1 hg hn)
  · exact .inr (H.reuse hb ha (H.edge hy).1 (H.edge hx).1 rfl hg.symm hn)

theorem order (hx : D.touch t p i e) (hy : D.touch u r q x)
    (hl : G.In e (.cell c row col)) (hl' : G.In x (.cell c row col))
    (hwr : G.Writes e) (hne : e ≠ x) (hd : ¬G.SameUnit e x) :
    G.Cause e x ∨ G.Cause x e := by
  have hs := H.space_cell row col
  suffices G.BaseCause e x ∨ G.BaseCause x e from
    this.imp (fun h => h.on_cell hl hl' hs hne (H.not_map hx hl) (H.not_map hy hl'))
      (fun h => h.on_cell hl' hl hs hne.symm (H.not_map hy hl') (H.not_map hx hl))
  obtain ⟨_,_,_,a,hx,hg,ha⟩ := H.classify hx hl
  obtain ⟨_,_,_,b,hy,hg',hb⟩ := H.classify hy hl'
  have hg := hg.trans hg'.symm
  have hw := H.writes_none hx hwr
  rcases ha with ⟨j,ha⟩ | ⟨-,_,ha⟩ | ⟨j,op,h1,ha⟩
  · rcases hb with ⟨k,hb⟩ | ⟨h2,k,hb⟩ | ⟨k,op,h2,hb⟩
    · exact accumulators H hx hy hd hw hg ha hb
    · rw [h2] at ha
      exact acc_feed H hx hy hw hg ha hb
    · rw [← h2] at ha
      exact acc_lane H hx hy hg ha hb
  · exact nomatch hw.symm.trans (H.pack ha).2.2.2.2.1
  · rcases hb with ⟨k,hb⟩ | ⟨h2,k,hb⟩ | ⟨k,op',h2,hb⟩
    · rw [← h1] at hb
      exact (acc_lane H hy hx hg.symm hb ha).symm
    · have hh := h1.trans h2
      have ho := (H.transfer ha).2.2.2.2.1
      have he : op = .pack := by
        cases op <;> simp [LaneOp.output,LaneOp.write,hw] at hh ho ⊢
      subst op
      exact pack_feed H hx hy hg ha hb
    · exact lanes H hx hy hd hw hg ha hb (h1.trans h2.symm)

end Handoffs
end Timeline
end Lachesis.FA4
