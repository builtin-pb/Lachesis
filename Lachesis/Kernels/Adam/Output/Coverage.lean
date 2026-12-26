import Kernels.Adam.Output.Records

/-!
# Each assigned element has exactly its own stores

Within a visit the list of verified memory calls accounts for every memory record. Across visits the counter intervals are disjoint. The row layout and ownership proof then exclude a second store to any byte of the same element.
-/

namespace Lachesis.Adam

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {rs : List (StepOut Loc)} {x : Tape (ℓ.env d t.1 t.2) rs} {c base i j pos st k w : Nat} {fp : List Loc}

private theorem tensors_length (n : Nat) : (tensors n).length = 4*n+3*n := by
  simp [tensors,List.length_flatMap,Nat.mul_comm]

private theorem tensors_get {n pos : Nat} {a : Transfer} (h : (tensors n)[pos]? = some a) :
    (∃ i < n, ∃ j < 4, pos = 4*i+j ∧ a = .load (.sp .global) 4 (address i j) none) ∨
    (∃ i < n, ∃ j < 3, pos = 4*n+3*i+j ∧ a = .store (.sp .global) 4 (address i (j+1))) := by
  have hpos := (List.getElem?_eq_some_iff.mp h).1
  rw [tensors_length] at hpos
  by_cases hlt : pos < 4*n
  · have hv : 4*(pos/4)+pos%4 = pos := by omega
    have hi : pos/4 < n := by omega
    have hj : pos%4 < 4 := by omega
    refine .inl ⟨_,hi,_,hj,hv.symm,?_⟩
    have hw := tensors_load_at hi hj
    rw [hv] at hw
    exact Option.some.inj (h.symm.trans hw)
  · let o := pos-4*n
    have hv : 4*n+3*(o/3)+o%3 = pos := by dsimp only [o]; omega
    have hi : o/3 < n := by dsimp only [o]; omega
    have hj : o%3 < 3 := by omega
    refine .inr ⟨_,hi,_,hj,hv.symm,?_⟩
    have hw := tensors_store_at hi hj
    rw [hv] at hw
    exact Option.some.inj (h.symm.trans hw)

private theorem write_at {r : StepOut Loc}
    (hr : r = ⟨[[.acc ⟨fp,.write .weak w⟩]],[]⟩)
    {stage : List (Ev Loc)} {fp' : List Loc} {w' : Nat}
    (hs : r.own[st]? = some stage) (he : stage[k]? = some (.acc ⟨fp',.write .weak w'⟩)) :
    st = 0 ∧ k = 0 ∧ fp' = fp ∧ w' = w := by
  subst r
  cases st <;> simp at hs
  subst stage
  cases k <;> simp_all

theorem Visit.writes (v : Visit ℓ d t x c base) (hc : Setup ℓ d) (hd : Parameters d)
    (hlo : base ≤ pos) (hhi : pos < base+v.path.log.length)
    (h : (pos,st,k,Ev.acc ⟨fp,.write .weak w⟩) ∈ positions rs) :
    ∃ i < active (count ℓ t.1) c t.2, ∃ j < 3,
      st = 0 ∧ k = 0 ∧
      pos = base+storePos v.path (active (count ℓ t.1) c t.2) i j ∧
      bytesAt ℓ (elemAddr ℓ t.1 (c+t.2.val+512*i) (j+1)) 4 = some fp := by
  let q := pos-base
  have heq : base+q = pos := by dsimp only [q]; omega
  have hq : q < v.path.log.length := by omega
  obtain ⟨r,stage,hr,hst,hacc,-⟩ := positions_pair h h
  cases hp : v.path.log[q] with
  | mk pc call =>
    have hlog : v.path.log[q]? = some (pc,call) := by simp [List.getElem?_eq_getElem hq,hp]
    have hs := (v.follows.atPC hlog (v.live_at hq).2).2
    have hv := x.step hr
    rw [heq] at hs
    cases call with
    | none =>
      obtain rfl := hs.2 _ _ hv
      simp at hst
    | some a =>
      have hm := calls_mem.mpr ⟨pc,hlog⟩
      obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp hm
      have ha : ((tensors (active (count ℓ t.1) c t.2)).map Transfer.call)[m]? = some (some a) := by
        rw [← v.transfers,List.getElem?_map,hm]
        rfl
      obtain ⟨u,hu,huc⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using ha)
      rcases tensors_get hu with ⟨i,hi,j,hj,_,rfl⟩ | ⟨i,hi,j,hj,hpos,rfl⟩
      · cases huc
        obtain ⟨ls,hl,-⟩ := v.bytes hc hd hi hj
        obtain ⟨_,rv,_,_,_,rfl,_⟩ := seen_load hs hl hv
        cases st <;> simp at hst
        subst stage
        cases k <;> simp at hacc
      · cases huc
        obtain ⟨ls,hl,hls⟩ := v.bytes hc hd hi (by omega : j+1 < 4)
        obtain ⟨_,_,_,_,hr⟩ := seen_store hs hl hv
        obtain ⟨rfl,rfl,rfl,-⟩ := write_at hr hst hacc
        have hq' : storePos v.path (active (count ℓ t.1) c t.2) i j = q := by
          unfold storePos
          rw [← hpos,hm]
          rfl
        exact ⟨i,hi,j,hj,rfl,rfl,by rw [hq',heq],hls⟩

/-- Two locations of this CTA's tensor views can share a byte only at the same view and element. -/
theorem same_cell (hc : Setup ℓ d) {a b : Nat} {fpa fpb : List Loc} {l : Loc}
    (ha : a < count ℓ t.1) (hb : b < count ℓ t.1) {j j' : Nat} (hj : j < 4) (hj' : j' < 4)
    (hfa : bytesAt ℓ (elemAddr ℓ t.1 a j) 4 = some fpa)
    (hfb : bytesAt ℓ (elemAddr ℓ t.1 b j') 4 = some fpb) (hl : l ∈ fpa) (hl' : l ∈ fpb) :
    a = b ∧ j = j' := by
  obtain ⟨ia,hia,hla⟩ := mapM_mem hfa l hl
  obtain ⟨ib,hib,hlb⟩ := mapM_mem hfb l hl'
  have hia' := List.mem_range.mp hia
  have hib' := List.mem_range.mp hib
  have he := KLaunch.allocLoc_inj hla hlb
  have bounds := hc.bounds t.1
  unfold elemAddr at he
  have hviews : j = j' := by
    by_contra hne
    rcases hc.disjoint _ (hc.used t.1) _ hj _ (hc.used t.1) _ hj'
      (fun h => hne (congrArg Prod.snd h)) with h | h <;> omega
  exact ⟨by rw [hviews] at he; omega,hviews⟩

theorem Visits.write_range (h : Visits x c base) (hlo : base ≤ pos)
    (hw : (pos,st,k,Ev.acc ⟨fp,.write .weak w⟩) ∈ positions rs)
    (hc : Setup ℓ d) (hd : Parameters d) :
    ∃ a, c ≤ a ∧ a < count ℓ t.1 ∧ ∃ j, 0 < j ∧ j < 4 ∧
      bytesAt ℓ (elemAddr ℓ t.1 a j) 4 = some fp := by
  have current {c base : Nat} (v : Visit ℓ d t x c base) (hlo : base ≤ pos)
      (hhi : pos < base+v.path.log.length) :
      ∃ a, c ≤ a ∧ a < count ℓ t.1 ∧ ∃ j, 0 < j ∧ j < 4 ∧
        bytesAt ℓ (elemAddr ℓ t.1 a j) 4 = some fp := by
    obtain ⟨i,hi,j,hj,_,_,_,hf⟩ := v.writes hc hd hlo hhi hw
    exact ⟨_,by omega,(active_iff (hi.trans_le (min_le_left _ _))).mp hi,_,by omega,by omega,hf⟩
  induction h with
  | @last c base v hr hend _ =>
    by_cases hh : pos < base+v.path.log.length
    · exact current v hlo hh
    · obtain ⟨_,_,hg,hs,he,-⟩ := positions_pair hw hw
      have heq : pos = base+v.path.log.length := by
        have := (List.getElem?_eq_some_iff.mp hg).1
        omega
      rw [heq,hr] at hg
      cases hg
      cases st <;> simp at hs
      subst_vars
      cases k <;> simp at he
  | @more c base v rest ih =>
    by_cases hh : pos < base+v.path.log.length
    · exact current v hlo hh
    · obtain ⟨a,ha,hb,j,hj,hj',hf⟩ := ih (by omega)
      exact ⟨a,by omega,hb,j,hj,hj',hf⟩

/-- The visit for one element, and the only possible writes to its four words from this thread after `start`. -/
structure ElementVisit (x : Tape (ℓ.env d t.1 t.2) rs) (start a : Nat) where
  counter : Nat
  base : Nat
  visit : Visit ℓ d t x counter base
  laneIndex : Nat
  active : laneIndex < Lachesis.Adam.active (count ℓ t.1) counter t.2
  offset : counter+t.2.val+512*laneIndex = a
  afterEntry : start ≤ base
  uniqueWrite : ∀ j < 4, ∀ ls, bytesAt ℓ (elemAddr ℓ t.1 a j) 4 = some ls →
    ∀ pos stage index fp w l, l ∈ ls → l ∈ fp → start ≤ pos →
      (pos,stage,index,Ev.acc ⟨fp,.write .weak w⟩) ∈ positions rs →
      0 < j ∧ stage = 0 ∧ index = 0 ∧
        pos = base + storePos visit.path (Lachesis.Adam.active (count ℓ t.1) counter t.2) laneIndex (j-1)

private theorem Visit.contains (v : Visit ℓ d t x c base) (hc : Setup ℓ d)
    {a : Nat} (hlo : c ≤ a) (hhi : a < c+2048) (ha : a < count ℓ t.1) (ht : a%512 = t.2.val) :
    ∃ i < active (count ℓ t.1) c t.2, c+t.2.val+512*i = a := by
  let i := (a-c)/512
  have hal := v.aligned
  have htid := hc.tid t.2
  have eq : c+t.2.val+512*i = a := by dsimp only [i]; omega
  exact ⟨i,(active_iff (by dsimp only [i]; omega)).mpr (eq.symm ▸ ha),eq⟩

private theorem Visit.unique_at (v : Visit ℓ d t x c base) (hc : Setup ℓ d) (hd : Parameters d)
    (hi : i < active (count ℓ t.1) c t.2) {ls : List Loc} {l : Loc} (hj : j < 4)
    (hls : bytesAt ℓ (elemAddr ℓ t.1 (c+t.2.val+512*i) j) 4 = some ls)
    (hl : l ∈ ls) (hl' : l ∈ fp) (hlo : base ≤ pos) (hhi : pos < base+v.path.log.length)
    (hw : (pos,st,k,Ev.acc ⟨fp,.write .weak w⟩) ∈ positions rs) :
    0 < j ∧ st = 0 ∧ k = 0 ∧
      pos = base+storePos v.path (active (count ℓ t.1) c t.2) i (j-1) := by
  obtain ⟨i',hi',j',hj',rfl,rfl,hpos,hfp⟩ := v.writes hc hd hlo hhi hw
  have small (u : Nat) (hu : u < active (count ℓ t.1) c t.2) :
      c+t.2.val+512*u < count ℓ t.1 :=
    (active_iff (hu.trans_le (min_le_left _ _))).mp hu
  obtain ⟨he,hj''⟩ := same_cell hc (small i hi) (small i' hi') hj (by omega) hls hfp hl hl'
  have eq : i' = i := by omega
  rw [eq] at hpos
  exact ⟨by omega,rfl,rfl,by rwa [show j-1 = j' by omega]⟩

theorem Visits.element (h : Visits x c base) (hc : Setup ℓ d) (hd : Parameters d)
    {a : Nat} (hlo : c ≤ a) (ha : a < count ℓ t.1) (ht : a%512 = t.2.val) :
    Nonempty (ElementVisit x base a) := by
  have current {c b : Nat} (v : Visit ℓ d t x c b) (hlo : c ≤ a) (hhi : a < c+2048)
      (later : ∀ p st k fp w, b+v.path.log.length ≤ p →
        (p,st,k,Ev.acc ⟨fp,.write .weak w⟩) ∈ positions rs →
        ∃ a', c+2048 ≤ a' ∧ a' < count ℓ t.1 ∧ ∃ j, 0 < j ∧ j < 4 ∧
          bytesAt ℓ (elemAddr ℓ t.1 a' j) 4 = some fp) :
      Nonempty (ElementVisit x b a) := by
    obtain ⟨i,hi,he⟩ := v.contains hc hlo hhi ha ht
    refine ⟨⟨c,b,v,i,hi,he,le_rfl,?_⟩⟩
    intro j hj ls hls p st k fp w l hl hl' hbp hw
    by_cases hp : p < b+v.path.log.length
    · exact v.unique_at hc hd hi hj (he.symm ▸ hls) hl hl' hbp hp hw
    obtain ⟨a',ha',ha'',j',_,hj',hfp⟩ := later p st k fp w (by omega) hw
    have eq := (same_cell hc ha ha'' hj hj' hls hfp hl hl').1
    omega
  induction h with
  | @last c b v hr hend done =>
    refine current v hlo (by omega) ?_
    intro p st k fp w hp hw
    obtain ⟨r,stage,hs,hst,he,-⟩ := positions_pair hw hw
    have hlt := (List.getElem?_eq_some_iff.mp hs).1
    have eq : p = b+v.path.log.length := by omega
    rw [eq,hr] at hs
    cases hs
    cases st <;> simp at hst
    subst stage
    cases k <;> simp at he
  | @more c b v rest ih =>
    by_cases hhi : a < c+2048
    · exact current v hlo hhi (fun _ _ _ _ _ hp hw => rest.write_range hp hw hc hd)
    obtain ⟨u⟩ := ih (by omega)
    refine ⟨{ u with afterEntry := (Nat.le_add_right _ _).trans u.afterEntry, uniqueWrite := ?_ }⟩
    intro j hj ls hls p st k fp w l hl hl' hbp hw
    by_cases hp : b+v.path.log.length ≤ p
    · exact u.uniqueWrite j hj ls hls p st k fp w l hl hl' hp hw
    obtain ⟨i,hi,j',hj',_,_,_,hf⟩ := v.writes hc hd hbp (by omega) hw
    have hactive := (active_iff (hi.trans_le (min_le_left _ _))).mp hi
    have he := (same_cell hc ha hactive hj (by omega) hls hf hl hl').1
    have htid := hc.tid t.2
    have h4 := hi.trans_le (min_le_left _ _)
    omega

#print axioms Visit.writes
#print axioms Visits.write_range
#print axioms Visits.element

end Lachesis.Adam
