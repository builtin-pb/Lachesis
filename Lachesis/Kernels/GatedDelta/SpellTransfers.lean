import Kernels.GatedDelta.Spell
import Kernels.GatedDelta.ScriptProducts
import Kernels.GatedDelta.Loader

/-! # Transfers between the host and shared memory as cues -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i n m : Nat} {S : List Line}

theorem data_global {j : Fin 4} {n h r u : Nat} : ∀ l ∈ tileGlobal k j n h r u, ¬Seen l := fun l hl => by
  obtain ⟨_,-,rfl⟩ := List.mem_map.1 hl
  unfold hostAt
  cases hx : k.allocLoc 1 (gaddr k j h r u _) with
  | none => exact id
  | some l =>
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte hx
    exact id

theorem data_work {a w : Nat} : ∀ l ∈ gl k a w, ¬Seen l := fun l hl => Tree.Spells.data_gl (k := k) (a := a) (w := w) l (by simpa using hl)

theorem data_mb {x : Channel} {b : Bool} {z : Nat} : ∀ l ∈ mb t.1 (x.word b z).off, ¬Seen l := Tree.Spells.off_mb

/-- The half `u` of a stage holds the tile. -/
theorem half_cells {z : Zone} {j u o : Nat} {how : Option AsyncOp} {operand : Option AsyncOperand} {w : Bool} (ho : o = z.base + z.size * ((n+j) % z.depth) + 8192*u) (l : Loc) :
    Use.Cells { zone := z, j := j, part := .half u, how := how, operand := operand, write := w } t n l ↔ ∃ i ∈ idx, l = sm t.1 (o + spot i.1 i.2.1 i.2.2) := by
  subst ho
  constructor
  · rintro ⟨o,ho,rfl⟩
    obtain ⟨i,hi,e⟩ := spot_onto ho
    exact ⟨i,hi,by rw [e]⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨h1,h2,h3⟩ := mem_idx.1 hi
    exact ⟨_,spot_lt h1 h2 h3,rfl⟩

theorem tileShared_apart {c o a b : Nat} : List.Disjoint (tileShared c o (inside a b)) (tileShared c o (outside a b)) := by
  intro l h1 h2
  obtain ⟨i,hi,rfl⟩ := List.mem_map.1 h1
  obtain ⟨j,hj,e⟩ := List.mem_map.1 h2
  obtain ⟨hi,h1⟩ := mem_inside.1 hi
  obtain ⟨hj,h2⟩ := mem_outside.1 hj
  obtain ⟨a1,a2,a3⟩ := mem_idx.1 hi
  obtain ⟨b1,b2,b3⟩ := mem_idx.1 hj
  simp only [sm,Loc.byte.injEq,true_and] at e
  have := (spot_inj b2 b3 a2 a3 (Nat.add_left_cancel e)).1
  omega

namespace Tree.Spells
variable {q : Tree} {c : Cue}

/-- A copy of half a tile into shared memory. -/
theorem loads_box {pos j u p r h o a phase : Nat} {b : Fin 4} {x : Channel} {z : Zone} (hn : a ≤ T k) (ho : o = z.base + z.size * ((n+j) % z.depth) + 8192*u) (hp : phase = x.turn i (n+j) p)
    (sub : Spells t [] S q) : Spells t [] ((i,n,⟨pos,.tell x false j p (.fixed (u+1)) (some .bulkMb),[{ zone := z, j := j, part := .half u, how := some .bulkMb, write := true }]⟩) :: S)
      (.ask (Walk.loadBox k t.1 b a h r u o (x.word false (n+j)) phase) fun _ _ => q) := by
  subst hp
  refine .cue (.calm rfl) (fun m v p r' D good ch _ => ?_) fun _ _ _ => sub
  have e : r' = Walk.loaded k t.1 b a h r u o (x.word false (n+j)) v := D.2 a hn ch
  subst e
  have ls := half_cells (t := t) (n := n) (z := z) (j := j) (u := u) (how := some .bulkMb) (operand := none) (w := true) ho
  have inn : ∀ l ∈ tileShared t.1 o (inside a r), ∃ i ∈ idx, l = sm t.1 (o + spot i.1 i.2.1 i.2.2) := fun l hl => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hl; exact ⟨i,(mem_inside.1 hi).1,rfl⟩
  have out : ∀ l ∈ tileShared t.1 o (outside a r), ∃ i ∈ idx, l = sm t.1 (o + spot i.1 i.2.1 i.2.2) := fun l hl => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hl; exact ⟨i,(mem_outside.1 hi).1,rfl⟩
  have ts : ∃ A : List Touch, (Walk.loaded k t.1 b a h r u o (x.word false (n+j)) v).touches = A ++
      ([⟨some .bulkMb,tileShared t.1 o (inside a r),none,true,true⟩] ++ ([⟨some .bulkMb,mb t.1 (x.word false (n+j)).off,none,true,false⟩] ++
        if (tileShared t.1 o (outside a r)).isEmpty then [] else [⟨some .bulkMb,tileShared t.1 o (outside a r),none,true,true⟩])) ∧ ∀ τ ∈ A, τ.Off := by
    refine ⟨[⟨some .bulkMb,gl k (work k t.1 b) 128,some (.map (work k t.1 b)),false,true⟩,⟨some .bulkMb,tileGlobal k b a h r u,some .src,false,true⟩],?_,?_⟩
    · unfold Walk.loaded Walk.transferred
      simp only [Rec.touches,Rec.starts,Option.isSome_some,ite_true,Option.map_some,Option.toList_some]
      split <;> rfl
    · intro τ h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact data_work
      · exact data_global
  obtain ⟨A,eq,off⟩ := ts
  have sig : Touch.Off ⟨some .bulkMb,mb t.1 (x.word false (n+j)).off,none,true,false⟩ := data_mb
  have tail : ∀ τ ∈ (if (tileShared t.1 o (outside a r)).isEmpty then [] else [(⟨some .bulkMb,tileShared t.1 o (outside a r),none,true,true⟩ : Touch)]), τ = ⟨some .bulkMb,tileShared t.1 o (outside a r),none,true,true⟩ := by
    intro τ h; split at h
    · cases h
    · exact List.mem_singleton.1 h
  refine ⟨⟨rfl,rfl⟩,?_,?_,?_,le_rfl⟩
  · intro τ hτ
    rw [show Item.recd _ = Walk.loaded k t.1 b a h r u o (x.word false (n+j)) v from rfl,eq] at hτ
    rcases List.mem_append.1 hτ with h | h
    · exact .inl (off τ h)
    rcases List.mem_append.1 h with h | h
    · obtain rfl := List.mem_singleton.1 h
      exact .inr ⟨_,.head _,rfl,rfl,rfl,fun _ => rfl,fun l hl => (ls l).mpr (inn l hl)⟩
    rcases List.mem_append.1 h with h | h
    · obtain rfl := List.mem_singleton.1 h; exact .inl sig
    · obtain rfl := tail τ h
      exact .inr ⟨_,.head _,rfl,rfl,rfl,fun _ => rfl,fun l hl => (ls l).mpr (out l hl)⟩
  · intro w hw _ l hl
    obtain rfl := List.mem_singleton.1 hw
    obtain ⟨s,hs,rfl⟩ := (ls l).mp hl
    rw [show Item.recd _ = Walk.loaded k t.1 b a h r u o (x.word false (n+j)) v from rfl,eq]
    by_cases lt : r + s.1 < a
    · exact ⟨_,List.mem_append_right _ (List.mem_append_left _ (.head _)),rfl,List.mem_map.2 ⟨s,mem_inside.2 ⟨hs,lt⟩,rfl⟩⟩
    · have mem : sm t.1 (o + spot s.1 s.2.1 s.2.2) ∈ tileShared t.1 o (outside a r) := List.mem_map.2 ⟨s,mem_outside.2 ⟨hs,by omega⟩,rfl⟩
      refine ⟨⟨some .bulkMb,tileShared t.1 o (outside a r),none,true,true⟩,List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_)),rfl,mem⟩
      rw [ite_eq_right (by rw [List.isEmpty_iff]; exact List.ne_nil_of_mem mem)]
      exact .head _
  · rw [show Item.recd _ = Walk.loaded k t.1 b a h r u o (x.word false (n+j)) v from rfl,eq]
    refine List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun a h _ _ => (off a h).apart,?_,fun a h _ _ => (off a h).apart⟩
    refine List.pairwise_append.2 ⟨List.pairwise_singleton _ _,List.pairwise_append.2 ⟨List.pairwise_singleton _ _,?_,?_⟩,?_⟩
    · split <;> simp
    · intro τ h _ _; obtain rfl := List.mem_singleton.1 h; exact sig.apart
    · intro τ h τ' h'
      obtain rfl := List.mem_singleton.1 h
      rcases List.mem_append.1 h' with h' | h'
      · obtain rfl := List.mem_singleton.1 h'; exact sig.apart'
      · obtain rfl := tail _ h'
        exact fun l _ h1 h2 => (tileShared_apart h1 h2).elim

/-- A copy of half a tile out of shared memory. -/
theorem sends_box {pos j u r h o a : Nat} {z : Zone} (hn : a ≤ T k) (ho : o = z.base + z.size * ((n+j) % z.depth) + 8192*u)
    (sub : Spells t [] S q) : Spells t [] ((i,n,⟨pos,.none,[{ zone := z, j := j, part := .half u, how := some .bulkGroup, operand := some .src }]⟩) :: S)
      (.ask (Walk.storeBox k t.1 a h r u o) fun _ _ => q) := by
  refine .cue (.calm rfl) (fun m v p r' D good ch _ => ?_) fun _ _ _ => sub
  have e : r' = Walk.stored k t.1 a h r u o v := D.2 a hn ch
  subst e
  have ls := half_cells (t := t) (n := n) (z := z) (j := j) (u := u) (how := some .bulkGroup) (operand := some .src) (w := false) ho
  have eq : (Walk.stored k t.1 a h r u o v).touches = [⟨some .bulkGroup,gl k (work k t.1 3) 128,some (.map (work k t.1 3)),false,true⟩,
      ⟨some .bulkGroup,tileShared t.1 o (inside a r),some .src,false,true⟩,⟨some .bulkGroup,tileGlobal k 3 a h r u,none,true,true⟩] := rfl
  have gone : Touch.Off ⟨some .bulkGroup,tileGlobal k 3 a h r u,none,true,true⟩ := data_global
  have map : Touch.Off ⟨some .bulkGroup,gl k (work k t.1 3) 128,some (.map (work k t.1 3)),false,true⟩ := data_work
  refine ⟨⟨rfl,trivial⟩,?_,?_,?_,le_rfl⟩
  · intro τ hτ
    rw [show Item.recd _ = Walk.stored k t.1 a h r u o v from rfl,eq] at hτ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hτ
    rcases hτ with rfl | rfl | rfl
    · exact .inl map
    · refine .inr ⟨_,.head _,rfl,rfl,rfl,by simp,fun l hl => (ls l).mpr ?_⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hl; exact ⟨i,(mem_inside.1 hi).1,rfl⟩
    · exact .inl gone
  · intro w hw h
    obtain rfl := List.mem_singleton.1 hw; cases h
  · rw [show Item.recd _ = Walk.stored k t.1 a h r u o v from rfl,eq]
    refine .cons (fun _ _ => map.apart) (.cons (fun τ h => ?_) (List.pairwise_singleton _ _))
    obtain rfl := List.mem_singleton.1 h
    exact gone.apart'

/-! ## The maps -/

theorem changes {ls : List Loc} (h : ∀ l ∈ ls, ¬Seen l) {fs : List (MapField × Nat)} (sub : Spells t [] S q) : Spells t [] S (Lachesis.GatedDelta.changes (env k d t) ls fs q) := by
  unfold Lachesis.GatedDelta.changes
  induction fs with
  | nil => exact sub
  | cons x fs ih =>
    refine .idle (.calm rfl) (fun _ _ _ _ e _ _ _ => ⟨rfl,?_⟩) fun _ _ _ => ih
    rw [show _ = _ from e.1]
    simp only [Rec.touches,List.flatten_cons,List.flatten_nil,List.append_nil,List.filterMap_cons,List.filterMap_nil,List.zipIdx_nil,List.flatMap_nil,List.mem_singleton]
    rintro _ rfl; exact h

theorem elect {pc : Nat} {yes no : Tree} (h1 : elected t → Spells t [] S yes) (h2 : ¬elected t → Spells t [] S no) : Spells t [] S (Tree.whenElected t pc yes no) := by
  refine .meet (by simp) (by simp) fun _ _ => ?_
  split
  · next e => exact h1 e
  · next e => exact h2 e

theorem seedMap {b : Fin 4} (sub : Spells t [] S q) : Spells t [] S (Tree.seedMap t b q) := by
  have join : Spells t [] S (Tree.barWarp t (Site.seedMap b + 15) q) := .barWarp (by simp) sub
  have piece {o : Nat} {q : Tree} (sub : Spells t [] S q) : Spells t [] S (Tree.seedPiece t b o q) := by
    refine .parameter (.parameter (.stores (fun l hl => ?_) sub))
    obtain ⟨x,hx,hl⟩ := List.mem_flatten.1 hl
    obtain ⟨_,-,rfl⟩ := List.mem_map.1 hx
    exact data_work l hl
  exact elect (fun _ => piece (piece (piece (piece join)))) fun _ => join

theorem calm_record {g : Told → Rec} (h : ∀ u, (g u).touches = []) (sub : Spells t [] S q) : Spells t [] S (Tree.record none g q) := record (fun u => by rw [h u]; simp) sub

theorem renew {i' pc last : Nat} {js : List (Fin 4)} (sub : Spells t [] S q) : Spells t [] S (Tree.renew d t i' js pc last q) := by
  have old : Spells t [] S (Tree.barWarp t (pc+5) <| js.foldr (Tree.change d t i') <| Tree.barWarp t last <| Tree.fence (.tmapRelease none) q) := by
    refine .barWarp (by simp) ?_
    induction js with
    | nil => exact .barWarp (by simp) (.fence' sub)
    | cons j js ih => exact elect (fun _ => changes data_work ih) fun _ => ih
  exact elect (fun _ => calm_record (fun _ => rfl) (calm_record (fun _ => rfl) old)) fun _ => old

end Tree.Spells

/-! ## Warp 9 -/

namespace Loader

def Port.zone : Port → Zone | .key => .key | .query => .query | .value => .value

/-- One tile. The elected lane says what it expects and issues both halves. -/
def fillCues (e : Bool) (pos : Nat) (l : Port) : List Cue :=
  ⟨pos,.wait l.x true 0,[]⟩ :: if e then
    [⟨pos+1,.tell l.x false 0 0 (.fixed 0) none,[]⟩,
     ⟨pos+2,.tell l.x false 0 0 (.fixed 1) (some .bulkMb),[{ zone := Port.zone l, part := .half 0, how := some .bulkMb, write := true }]⟩,
     ⟨pos+3,.tell l.x false 0 0 (.fixed 2) (some .bulkMb),[{ zone := Port.zone l, part := .half 1, how := some .bulkMb, write := true }]⟩] else []

def block (e : Bool) : List Cue := fillCues e 0 .key ++ fillCues e 10 .query ++ fillCues e 20 .value

/-- Every stage has come back. -/
def ending : List Cue := [⟨0,.wait .query true 0,[]⟩,⟨1,.wait .query true 1,[]⟩,⟨2,.wait .key true 0,[]⟩,⟨3,.wait .key true 1,[]⟩,⟨4,.wait .key true 2,[]⟩,⟨5,.wait .key true 3,[]⟩,
  ⟨6,.wait .value true 0,[]⟩,⟨7,.wait .value true 1,[]⟩,⟨8,.wait .value true 2,[]⟩]

def script (t : Thread k) : List Line :=
  ((List.range (tasks k t.1)).flatMap fun i => (List.range (chunks k t.1 i)).flatMap fun j => (block (decide (elected t))).map fun c => (i,prior k t.1 i + j,c)) ++
    ending.map fun c => (tasks k t.1,prior k t.1 (tasks k t.1),c)

theorem fill_spells {p : Piece} {l : Port} {a f v j pos : Nat} {q : Tree} (hf : f ≤ T k) (sub : Tree.Spells t [] S q) :
    Tree.Spells t [] ((fillCues (decide (elected t)) pos l).map (fun c => (i,n,c)) ++ S) (fill t p l a f v j n q) := by
  have acq {S : List Line} {q : Tree} (sub : Tree.Spells t [] S q) : Tree.Spells t [] S (acquire t l j q) := by
    unfold acquire; split
    · exact .fence' sub
    · exact sub
  have b0 {b : Nat} : l.dest n b = (Port.zone l).base + (Port.zone l).size * ((n+0) % (Port.zone l).depth) + 8192*b := by cases l <;> rfl
  have ph : n / l.x.depth = l.x.turn i (n+0) 0 := by cases l <;> rfl
  have w : Tree.wait t.1 (l.x.word true n) (n / l.x.depth) = Tree.wait t.1 (l.x.word true (n+0)) (l.x.turn i (n+0) 0 + 0) := by rw [← ph]; rfl
  have cp {b pos : Nat} {S : List Line} {q : Tree} (e : elected t) (sub : Tree.Spells t [] S q) :
      Tree.Spells t [] ((i,n,⟨pos,.tell l.x false 0 0 (.fixed (b+1)) (some .bulkMb),[{ zone := Port.zone l, part := .half b, how := some .bulkMb, write := true }]⟩) :: S) (copy t p l a f v j n b q) :=
    .elect (fun _ => .loads_box (j := 0) (p := 0) hf b0 ph sub) fun h => (h e).elim
  unfold fill
  rw [w]
  unfold fillCues
  by_cases e : elected t
  · rw [decide_eq_true e]
    refine .wait (.elect (fun _ => ?_) fun h => (h e).elim)
    rw [ph]
    exact .arrive (j := 0) (p := .fixed 0) (acq (cp e (cp e sub)))
  · rw [decide_eq_false e]
    exact .wait (.elect (fun h => (e h).elim) fun _ => acq (.elect (fun h => (e h).elim) fun _ => .elect (fun h => (e h).elim) fun _ => sub))

theorem spells (h : Setup k d) : Tree.Spells t [] (script t) (tree d t) := by
  refine .parameter (.seedMap (.seedMap (.seedMap (.fence' (.parameter (.parameter ?_))))))
  refine .loop' (fun i hi q S sub => .bounds (.renew (.loop' (fun j _ q S sub => ?_) sub))) ?_
  · have hf : rowEnd k t.1 i ≤ T k := h.start_le (h.seq_lt t.1.isLt hi)
    unfold block
    simp only [List.map_append,List.append_assoc]
    exact fill_spells hf (fill_spells hf (fill_spells hf sub))
  · rw [← List.append_nil (ending.map _)]
    exact .wait (.wait (.wait (.wait (.wait (.wait (.wait (.wait (.wait .quit))))))))

end Loader
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Loader.spells
