import Kernels.GatedDelta.Enclosed

/-! # What a read of a buffer returns

A read finds a write of a cue, never the start of the launch and never what the first lane leaves when it takes Tensor
Memory or gives it back. Among the writes it finds the last by the clock. -/

namespace Lachesis.GatedDelta
open Front Flow Exec Protocol Paths Ledger
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {i i' n n' : Nat} {e e' x y : H.E} {l : Loc} {b b' : Beat} {c c' : Cue} {u u' : Use} {B : List Cue}

/-- What the allocator's cue names are the cells. -/
theorem alloc_region (h : (i,n,c) ∈ scriptOf t) (hu : u ∈ c.uses) (ha : u.alloc = true) : u.part = .region := by
  have piece {B} (p : Piece t i n B) (hc : c ∈ B) : u.part = .region := by
    have := (p.plain hc hu).1
    unfold Scene.fit at this
    rw [ha] at this; simp at this
  have other {E : List Cue} (e : (E.all fun c => c.uses.all fun u => decide (u.part = .region)) = true) (h : c ∈ E) : u.part = .region :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp e _ h) _ hu)
  unfold scriptOf at h
  split at h <;> rename_i r
  · rcases List.mem_cons.mp h with h | h
    · cases h; cases hu
    rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact piece (.inverse r hi ha) hc
    · exact other (by decide) (mem_line.mp h).2.2
  · rcases mem_state.mp h with h | ⟨hi,h⟩ | ⟨-,-,h⟩
    · refine other (E := ((if wp t = 4 then [(0,0,region t 0)] else []) ++ [(0,0,⟨1,.bar .alloc,[]⟩)] : List Line).map (·.2.2)) ?_ (List.mem_map_of_mem h)
      unfold region
      split_ifs <;> rfl
    · rcases h with ⟨rfl,hc⟩ | ⟨a,ha,rfl,hc⟩ | ⟨rfl,hc⟩
      · exact piece (.opening r hi) hc
      · exact piece (.state r hi ha) hc
      · exact piece (.closing r hi) hc
    · refine other ?_ h
      unfold State.ending region
      split_ifs <;> rfl
  · rcases List.mem_cons.mp h with h | h
    · cases h; cases hu
    rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact piece (.first r hi ha) hc
    · have := List.mem_singleton.mp h; cases this; cases hu
  · rcases List.mem_cons.mp h with h | h
    · cases h; cases hu
    rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact piece (.second r hi ha) hc
    · exact other (by decide) (mem_line.mp h).2.2
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨hi,a,ha,rfl,hc⟩ := mem_loop.mp h; exact piece (.loader r hi ha) hc
    · exact other (by decide) (mem_line.mp h).2.2
  · rcases mem_output.mp h with ⟨hi,⟨a,ha,rfl,hc⟩ | ⟨a,ha,rfl,hc⟩⟩ | ⟨-,-,h⟩
    · exact piece (.early r hi ha) hc
    · unfold Output.chunkCues at hc
      rcases List.mem_append.mp hc with hc | hc
      · split at hc
        · exact piece (.fetch r hi ‹_›) hc
        · cases hc
      · exact piece (.send r hi ha) hc
    · exact other (by decide) h

/-- **Who touches a byte of the buffers**: a cue's use, or the first lane when it takes the cells or gives them back. -/
theorem Scene.Books.touch_or (K : σ.Books) (hσ : σ.lines = scriptOf) (hd : Data l) (hi : ¬H.X.IsInit e) (hm : H.X.IsMemOp e) (hl : H.X.In e l) :
    (∃ t i n c u, σ.Uses e l t i n c u ∧ u.alloc = false) ∨ ∃ b t i r o, K.Moves b e t i ∧ l = .cell t.1 r o := by
  cases l with
  | cell c r o =>
    rcases K.at_cell hl hi with h | ⟨b,t,i,M,rfl⟩
    · exact .inl h
    · exact .inr ⟨b,t,i,r,o,M,rfl⟩
  | byte v p o =>
    obtain ⟨t,i,rc,τ,Q⟩ := touch hi hm
    obtain ⟨⟨i',n',c'⟩,x,u,A,hu,name,rfl⟩ := σ.names Q hl hd
    refine .inl ⟨t,i',n',c',u,⟨hu,⟨_,_,_,_,A,Q,name⟩,hl⟩,?_⟩
    by_contra ha
    have re := alloc_region (by rw [← hσ]; exact List.mem_of_getElem? A.cue) hu (by simpa using ha)
    have := name.2.2.2.2 _ (by rw [← Q.bytes]; exact hl)
    unfold Use.Cells at this
    rw [re] at this
    obtain ⟨_,_,_,_,h⟩ := this
    cases h
  | _ => exact hd.elim

/-- A use of a cell is by no other proxy, and it reads no map. -/
theorem Scene.Uses.tame (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (ha : u.alloc = false) : H.X.Writes e ∨ H.X.Reads e → (∀ a, H.X.operand? e ≠ some (.map a)) ∧ H.X.proxy e ≠ .texture ∧ ¬H.X.IsInit e ∧
    (H.X.Writes e → H.X.operand? e = none) := fun _ => by
  obtain ⟨B,p,hc⟩ := U.piece hσ ha
  have hu := (p.plain hc U.use).1
  unfold Scene.fit at hu
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hu
  obtain ⟨r,j,y,τ,A,P,hh⟩ := U.usual hu.1.1.1 hu.1.1.2 (by intro a h; rw [h] at hu; exact absurd hu.1.2 (by simp))
  have ev : ¬H.X.IsInit e := by
    rintro ⟨_,_,h⟩
    cases how : τ.how with
    | none => obtain ⟨_,_,h'⟩ := P.touch.own how; rw [h] at h'; cases h'
    | some op => obtain ⟨_,_,h',-⟩ := P.touch.unit how (fun h => P.issue (h ▸ how)); rw [h] at h'; cases h'
  refine ⟨fun a => by rw [P.touch.operand]; exact P.operand a,?_,ev,fun w => ?_⟩
  · cases hs : slow τ.how with
    | false => rw [P.fast hs]; decide
    | true =>
      cases hh : τ.how with
      | none => rw [hh] at hs; cases hs
      | some op =>
        obtain ⟨b,a,he,hb⟩ := P.touch.unit hh (fun h => P.issue (h ▸ hh))
        simp only [Exec.proxy,he]
        split_ifs <;> decide
  · obtain ⟨op,hop,us⟩ := P.touch.usual P.usual
    have hop := Option.mem_def.mp hop
    rw [Exec.operand?,hop]
    obtain ⟨q,op⟩ := op
    unfold Exec.Writes at w
    cases he : H.X.ev e <;> rw [he] at w <;> (try exact (ev ⟨_,_,he⟩).elim) <;> simp only [hop,Option.any_some] at w <;> cases op <;> first | rfl | cases w

theorem Scene.Books.Moves.tame {K : σ.Books} (M : K.Moves b e t i) : (∀ a, H.X.operand? e ≠ some (.map a)) ∧ H.X.proxy e ≠ .texture ∧ ¬H.X.IsInit e ∧ H.X.Writes e ∧ ∀ r < 128, ∀ o < 512, H.X.In e (.cell t.1 r o) := by
  obtain ⟨n,v,h⟩ := M.ev
  have cells : ∀ r < 128, ∀ o < 512, Loc.cell t.1 r o ∈ rectangle t.1 0 128 512 := fun r hr o ho => mem_rectangle.2 ⟨r,hr,o,ho,by rw [Nat.zero_add]⟩
  generalize rectangle t.1 0 128 512 = fp at h cells
  refine ⟨fun a => by simp only [Exec.operand?,Exec.acc?,h]; exact nofun,by rw [proxy_own h]; exact nofun,not_init_own h,by unfold Exec.Writes; simp only [Exec.acc?,h]; rfl,fun r hr o ho => ?_⟩
  rw [Exec.In,Exec.fp,h]
  exact cells r hr o ho

theorem Scene.Books.Moves.ne {K : σ.Books} (M : K.Moves b e t i) (U : σ.Uses x l t' i' n' c' u') (ha : u'.alloc = false) : e ≠ x := by
  rintro rfl
  obtain ⟨_,_,h⟩ := M.ev
  obtain ⟨_,_,_,τ,A,T,N⟩ := U.spot
  obtain ⟨op,hop,us⟩ := T.usual (by rw [N.1,ha]; rfl)
  simp only [Exec.acc?,h,Option.mem_def,Option.some.injEq] at hop
  subst hop; cases us

/-- **The taking is before each use of a cell, the giving back after it.** -/
theorem Scene.Books.Moves.around {K : σ.Books} (M : K.Moves b e t i) (hσ : σ.lines = scriptOf) {r o : Nat} (hl : H.X.In e (.cell t.1 r o)) (U : σ.Uses x (.cell t.1 r o) t' i' n' c' u') (ha : u'.alloc = false) (hm : H.X.Writes x ∨ H.X.Reads x) :
    b = .take ∧ H.X.Cause e x ∨ b = .free ∧ H.X.Cause x e := by
  have ten : u'.zone.tensor = true := by
    obtain ⟨B,p,hc⟩ := U.piece hσ ha
    rcases U.kind (p.plain hc U.use).1 with h | ⟨own,-⟩
    · exact h.2
    · have := (own _ U.at_).1; rw [H.graph.space] at this; cases this
  have blk : t.1 = t'.1 := by
    obtain ⟨B,p,hc⟩ := U.piece hσ ha
    obtain ⟨_,ho⟩ := U.holds p hc ha
    obtain ⟨_,-,h⟩ := ho.cell ten
    exact Fin.ext (by simpa using congrArg (fun | Loc.cell c _ _ => c | _ => 0) h)
  obtain ⟨a1,a2,a3,-⟩ := U.tame hσ ha hm
  obtain ⟨b1,b2,b3,-⟩ := M.tame
  have sp : H.X.space (.cell t.1 r o) = .tmem := by rw [H.graph.space]; rfl
  have ne : e ≠ x := M.ne U ha
  rcases M.which with rfl | rfl
  · obtain ⟨g,s,j,G,hs,c⟩ := U.granted K hσ ha ten
    obtain rfl : e = g := by
      rcases M.order G (blk.trans hs.symm) with ⟨h,-⟩ | ⟨-,h,-⟩ | ⟨h,-⟩
      · exact h
      · cases h
      · cases h
    exact .inl ⟨rfl,c.on_cell hl U.at_ sp ne b1 a1 b2 a2⟩
  · exact .inr ⟨rfl,(U.returned K hσ ha ten M blk).on_cell U.at_ hl sp ne.symm a1 b1 a2 b2⟩

theorem Scene.Uses.data (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (ha : u.alloc = false) : Data l := by
  obtain ⟨B,p,hc⟩ := U.piece hσ ha
  obtain ⟨o,ho⟩ := U.holds p hc ha
  cases z : u.zone.tensor with
  | true => obtain ⟨r,-,rfl⟩ := ho.cell z; exact trivial
  | false =>
    rw [ho.byte z]
    have h := ho.has
    have : 1024 ≤ u.zone.base := by revert z; cases u.zone <;> decide
    unfold Zone.Has at h
    exact ⟨rfl,by omega⟩

/-- **A read finds a write of a cue.** -/
theorem Scene.Uses.source (K : σ.Books) (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (ha : u.alloc = false) (rf : H.X.rf y l e) :
    ∃ t i n c u, σ.Uses y l t i n c u ∧ u.alloc = false := by
  obtain ⟨wy,re,ly,le⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨x,t₁,i₁,n₁,c₁,u₁,X,hx,wx,-,cause⟩ := U.cover K hσ ha re
  have ne : x ≠ e := by rintro rfl; exact U.silent ha re wx
  have ix := (X.tame hσ hx (.inl wx)).2.2.1
  by_cases hi : H.X.IsInit y
  · exact (H.ok.no_read_init rf hi wx X.at_ ix ne cause).elim
  rcases K.touch_or hσ (U.data hσ ha) hi (.inr wy) ly with h | ⟨b,s,j,r,o,M,rfl⟩
  · exact h
  exfalso
  rcases M.around hσ ly X hx (.inl wx) with ⟨rfl,h⟩ | ⟨rfl,-⟩
  · have ne' : x ≠ y := (M.ne X hx).symm
    exact H.ok.no_read_overwritten rf wx X.at_ ne' ne cause (H.ok.co_of_cause wy wx ⟨_,ly,X.at_⟩ ne'.symm h)
  · rcases M.around hσ ly U ha (.inr re) with ⟨h,-⟩ | ⟨-,h⟩
    · cases h
    · exact H.ok.not_cause_rf rf h

/-- **What a read returns**: the last write before it. -/
theorem Scene.Books.flow (K : σ.Books) (hσ : σ.lines = scriptOf) : σ.Flow := by
  intro e x l T S He re Hx wx lt last
  obtain ⟨t,i,n,c,u,U,ha,rfl⟩ := He.use
  obtain ⟨t₁,i₁,n₁,c₁,u₁,X,hx,rfl⟩ := Hx.use
  obtain ⟨y,rf⟩ := H.ok.wf.rf_total e l re U.at_
  obtain ⟨wy,-,ly,-⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨t₂,i₂,n₂,c₂,u₂,Y,hy⟩ := U.source K hσ ha rf
  have silent := U.silent ha re
  have cause : H.X.Cause x e := by
    rcases X.order K hσ U hx ha (.inl wx) (by rintro rfl; exact silent wx) with h | h | h
    · exact h.2
    · omega
    · omega
  have before := last ⟨⟨_,_,_,_,_,Y,hy,rfl⟩⟩ wy
  by_cases eq : y = x
  · exact eq ▸ rf
  exfalso
  rcases Y.order K hσ U hy ha (.inl wy) (by rintro rfl; exact silent wy) with ⟨h,-⟩ | ⟨-,h⟩ | ⟨-,⟨j,h1,h2⟩,-⟩
  · have le := before h
    rcases Y.order K hσ X hy hx (.inl wy) eq with ⟨-,h⟩ | ⟨h,-⟩ | ⟨-,-,h⟩
    · exact H.ok.no_read_overwritten rf wx X.at_ (Ne.symm eq) (by rintro rfl; exact silent wx) cause (H.ok.co_of_cause wy wx ⟨_,ly,X.at_⟩ eq h)
    · omega
    · rcases h with h | h
      · rw [(Y.tame hσ hy (.inl wy)).2.2.2 wy] at h; cases h
      · rw [(X.tame hσ hx (.inl wx)).2.2.2 wx] at h; cases h
  · exact H.ok.not_cause_rf rf h
  · exact H.ok.noThinAir e (.head (.inr (.inl ⟨⟨j,h2,h1⟩,silent,wy⟩)) (.single (.inr (.inr ⟨l,rf⟩))))
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Books.flow
