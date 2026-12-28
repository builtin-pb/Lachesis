import Kernels.FA4Backward.Pre.Cleared

/-! # Every global writer in preprocessing

A statistics word is in a 512-byte tile. The packed row selects the
writing thread and, for a dot, one of that thread's eight stores.
Count the actual actions up to a disputed reply, as in Post.Owner.
Even a failed shuffle only writes to its own meeting slot.
-/

namespace Lachesis.Backward.Pre
open Front Setup Exec Script
open AllReduce (readVec writeVec)

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {n k j r i m w : Nat} {x : Buffer} {l : Loc} {z : H.E} {y : Ev Place}
  {q : Record} {a : Act} {name : H.E → Name S.Thread Place}

/-- Each tile of either statistics buffer is dense, in grid order. -/
theorem stat_offset (D : Setup S) (t : S.Thread) (hx : x = .dot ∨ x = .log₂) (r : Nat) :
    stat D t x r = D.c.base x + 512*block t + 4*r := by
  have group : head D t r / 4 = pack D t := by unfold head; omega
  have row : 4*token D t r + head D t r%4 = 128*tile D t + r := by
    unfold head token
    omega
  have height : D.c.padded .q = 128*D.c.tiles := by
    have full := D.inv.sizes.full
    simp only [Call.padded,Call.tiles]
    omega
  have idx : linearIndex (D.c.tiles,D.c.packs,D.c.batch)
      (tile D t,pack D t,batch D t) = block t := linearIndex_pos _ _
  rw [stat,statistic,group,Nat.add_assoc _ (4*token D t r) _,row]
  conv => rhs; rw [← idx]
  rcases hx with rfl|rfl <;> simp only [Call.plane,Call.stride,height,linearIndex] <;> ring

private theorem indices (ht : Active D t) :
    ∃ target : Buffer → Nat → Nat,
      (∀ i j : Nat, (program D t)[i]? = some (Act.dot j) →
        j < 8 ∧ tid t = 16*(part t j%16) ∧ i = target .dot (part t j)) ∧
      (∀ i : Nat, (program D t)[i]? = some Act.stat → tid t < 128 ∧ i = target .log₂ (tid t)) ∧
      ∀ i j : Nat, (program D t)[i]? = some (Act.zero j) → j < 16 := by
  let front := [Act.start] ++ (if tid t < left D t then [Act.saved] else []) ++
    actions Act.input ++ [Act.signal] ++ (List.range 32).map Act.shuffle
  let clears := (List.range 16).map Act.zero
  let tail := if tid t < 128 then [Act.stat,Act.exit] else [Act.exit]
  let lead := front ++ dotActions t Act.dot ++ clears
  have seq : program D t = front ++ (dotActions t Act.dot ++ (clears ++ tail)) := by
    by_cases live : tid t < left D t <;>
      simp only [program,body,front,clears,tail,live,↓reduceIte,List.append_assoc,
        List.cons_append,List.nil_append]
  have end_ : program D t = lead ++ tail := by rw [seq]; simp only [lead,List.append_assoc]
  refine ⟨fun b u => if b = .dot then front.length + u/16 else lead.length,?_,?_,?_⟩
  · intro i j hit
    have no : Act.dot j ∉ clears ++ tail := by
      unfold tail
      split <;> simp [clears]
    rw [seq] at hit
    by_cases lt : i < front.length
    · rw [List.getElem?_append_left lt] at hit
      have bad : Act.dot j ∈ front := List.mem_of_getElem? hit
      unfold front at bad
      split at bad <;> simp [actions] at bad
    rw [List.getElem?_append_right (Nat.le_of_not_gt lt),dotActions] at hit
    by_cases live : tid t%16 = 0
    · rw [ite_eq_left live] at hit
      by_cases small : i-front.length < 8
      · rw [List.getElem?_append_left (by simpa using small),List.getElem?_map,
          List.getElem?_range small,Option.map_some] at hit
        have eq := Act.dot.inj (Option.some.inj hit)
        have tid_lt := ht.bounds.1
        change j < 8 ∧ tid t = 16*(part t j%16) ∧ i = front.length + part t j/16
        unfold part
        omega
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt small)] at hit
      exact (no (List.mem_of_getElem? hit)).elim
    rw [ite_eq_right live,List.nil_append] at hit
    exact (no (List.mem_of_getElem? hit)).elim
  · intro i hit
    rw [end_] at hit
    by_cases lt : i < lead.length
    · rw [List.getElem?_append_left lt] at hit
      have bad : Act.stat ∈ lead := List.mem_of_getElem? hit
      unfold lead front dotActions at bad
      split_ifs at bad <;> simp [actions,clears] at bad
    rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at hit
    unfold tail at hit
    split at hit
    · next small =>
      refine ⟨small,?_⟩
      change i = lead.length
      cases e : i-lead.length with
      | zero => omega
      | succ d => rw [e] at hit; cases d <;> simp at hit
    have bad := List.mem_of_getElem? hit
    simp at bad
  intro i j hit
  have mem := List.mem_of_getElem? hit
  rw [seq] at mem
  unfold front dotActions clears tail at mem
  split_ifs at mem <;> simp [actions] at mem <;> exact mem

private theorem no_unit (h : Quiet t q ∨ ∃ a m, Shape D t a m q) : q.unit = [] := by
  rcases h with (rfl|⟨eq,_⟩)|⟨a,m,h⟩
  · rfl
  · exact eq
  cases a <;> simp only [Shape] at h
  case start | zero | exit => subst q; rfl
  case saved | signal | dot | stat => obtain ⟨_,rfl⟩ := h; rfl
  case input => obtain ⟨_,_,_,rfl⟩ := h; rfl
  case shuffle =>
    obtain ⟨_,_,_,rfl⟩ := h
    unfold shuffleRecord
    dsimp only
    split
    · split <;> rfl
    rfl

/-- The event can lie in a restricted graph. The presence of its
issuer suffices to rule out a unit. -/
theorem Active.isThread (ht : Active D t) (ok : H.Sound) (who : H.X.thOf z = some t) :
    H.X.IsThread z := by
  cases he : H.X.ev z with
  | init => simp [thOf,he] at who
  | own => exact ⟨_,_,_,_,he⟩
  | unit i b =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,n,d,j,q,_,_,hr,hj,issuer,_⟩ := Prog.unit_name hn he
    have valid := hn i
    rw [issuer,Prog.evAt] at valid
    obtain ⟨y,atY,_⟩ := Option.map_eq_some_iff.mp valid
    have hi := Prog.ev_own hn issuer atY
    simp only [thOf,he,hi] at who
    have eq : u = t := Option.some.inj who
    subst u
    obtain ⟨_,classify⟩ := (uniform D ok).logged D (simulate ht) ht.launch
    have empty : q.unit = [] := by
      apply no_unit (D:=D) (t:=t)
      rcases classify hr ⟨_,_,_,hi⟩ with h|⟨a,m,h,_⟩
      · exact .inl h
      exact .inr ⟨a,m,h⟩
    simp [empty] at hj

private theorem read_only {ls u}
    (he : H.X.ev z = .own t (t,n) k y) (wr : H.X.Writes z)
    (hy : y ∈ (readVec ls .weak u).own.flatten) : False := by
  obtain ⟨st,hs,h⟩ := List.mem_flatten.mp hy
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp h
  simp [Writes,acc?,he,Op.writes] at wr

private theorem writer_action (hs : Shape D t a m q)
    (he : H.X.ev z = .own t (t,n) k y) (hy : y ∈ q.own.flatten)
    (wr : H.X.Writes z) (hit : H.X.In z (none,l)) :
    (∃ j, a = .dot j) ∨ (∃ j, a = .zero j) ∨ a = .stat := by
  cases a <;> simp only [Shape] at hs
  case dot => exact .inl ⟨_,rfl⟩
  case zero => exact .inr (.inl ⟨_,rfl⟩)
  case stat => exact .inr (.inr rfl)
  case start | exit =>
    subst q
    simp [grid,exitRecord] at hy
    subst y
    simp [Writes,acc?,he] at wr
  case signal =>
    obtain ⟨_,rfl⟩ := hs
    simp [signal] at hy
    subst y
    simp [Writes,acc?,he] at wr
  case saved =>
    obtain ⟨_,rfl⟩ := hs
    exact (read_only he wr hy).elim
  case input =>
    obtain ⟨_,_,_,rfl⟩ := hs
    exact (read_only he wr hy).elim
  case shuffle i =>
    obtain ⟨_,v,u,rfl⟩ := hs
    have off : ∀ e ∈ (shuffleRecord t i (site i) v (partner t (distance i)) u).own.flatten,
        ∀ p ∈ e.fp, p = (some t.1.val,Loc.meet (block t) (warp t) full i) := by
      unfold shuffleRecord
      dsimp only
      split
      · split <;> simp [StepOut.fail,syncEvs,meetEv,Ev.fp,shuffle_slot]
      simp [StepOut.fail,meetEv,Ev.fp,shuffle_slot]
    rw [In,fp_own he] at hit
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp hit
    rw [off y hy p hp,Launches.byte_own (l:=.meet (block t) (warp t) full i) nofun] at eq
    cases eq

private theorem write_indices {ls vs width}
    (hr : (H.runs t)[n]? = some (writeVec ls .weak width vs))
    (hk : ownAt H.runs t n k j = some y) : k = 0 ∧ j < vs.length := by
  rw [ownAt,hr,Option.bind_some] at hk
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hk
  have lt : k < 1 := (List.getElem?_eq_some_iff.mp hs).1
  obtain rfl : k = 0 := by omega
  simp only [writeVec,List.getElem?_cons_zero,Option.some.injEq] at hs
  subst st
  have len := (List.getElem?_eq_some_iff.mp hj).1
  simp only [List.length_map,List.length_zip] at len
  exact ⟨rfl,lt_of_lt_of_le len (min_le_right _ _)⟩

private theorem scalar (ht : Active D t) (hx : x = .dot ∨ x = .log₂) (small : r < 128)
    (hr : (H.runs t)[n]? = some (writeVec (D.vector t (stat D t x r) 4 1) .weak 4 [w]))
    (he : H.X.ev z = .own t (t,n) k y) (hk : ownAt H.runs t n k j = some y)
    (hit : H.X.In z (none,l)) :
    k = 0 ∧ j = 0 ∧ ∃ o < D.c.bytes x, D.A.ℓ.allocLoc 1 (D.c.base x + o) = some l ∧
      block t = o/512 ∧ r = o%512/4 := by
  obtain ⟨rfl,hj⟩ := write_indices hr hk
  change j < 1 at hj
  obtain rfl : j = 0 := by omega
  have one := History.store (v:=w) hr (show 0 < 1 by decide) rfl
  obtain rfl := Option.some.inj (hk.symm.trans one)
  have ok := ht.stat_access hx small
  obtain ⟨bs,hb,hm,_⟩ := ok.bytes t (win:=.sp .global) (.inl rfl)
  rw [In,fp_own he] at hit
  simp only [Ev.fp,Nat.zero_mul,Nat.add_zero,hm,D.inv.mapped_bytes D.ls hb] at hit
  obtain ⟨b,mem,eq⟩ := List.mem_map.mp hit
  obtain rfl := (Prod.mk.inj eq).2
  obtain ⟨d,hd,loc⟩ := mapM_mem hb _ mem
  rw [List.mem_range] at hd
  have up := ok.hi
  change D.A.ℓ.allocLoc 1 (stat D t x r + d) = some b at loc
  rw [stat_offset D t hx] at up loc
  refine ⟨rfl,rfl,512*block t + 4*r + d,by omega,?_,by omega,by omega⟩
  rwa [← Nat.add_assoc,← Nat.add_assoc]

private theorem cleared_byte (ht : Active D t) (hi : i < 16)
    (hr : (H.runs t)[n]? = some (clearRecord D t i))
    (he : H.X.ev z = .own t (t,n) k y) (hk : ownAt H.runs t n k j = some y)
    (hit : H.X.In z (none,l)) :
    Clearing D H z ∧ ∃ o < D.c.bytes (.accum .q),
      D.A.ℓ.allocLoc 1 (D.c.base (.accum .q) + o) = some l := by
  obtain ⟨rfl,hj⟩ := write_indices (ls:=D.vector t (clear D t i) 8 2)
    (width:=8) (vs:=[0,0]) hr hk
  change j < 2 at hj
  obtain rfl := Option.some.inj (hk.symm.trans (zero_element hr hj))
  obtain ⟨d,hd,loc⟩ := (ht.zero_bytes hi hj he).mp hit
  have lo := (ht.clear_access hi).lo
  have up := (ht.clear_access hi).hi
  refine ⟨⟨t,n,i,_,ht,hi,hr,he⟩,clear D t i + j*8 + d - D.c.base (.accum .q),by omega,?_⟩
  rwa [Nat.add_sub_of_le (show D.c.base (.accum .q) ≤ clear D t i + j*8 + d by omega)]

/-- One position map works for all writes of the thread in the graph.
The byte offset determines CTA, thread, row and the scalar store event's
name. The two-element dQ stores retain their own inverse in `Clearing`. -/
theorem Active.workspace (ht : Active D t) (ok : H.Sound)
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) :
    ∃ pos : Buffer → Nat → Nat, ∀ {z : H.E} {l : Loc}, H.X.thOf z = some t →
      H.X.Writes z → H.X.In z (none,l) →
      ∃ x : Buffer, x.input = false ∧ ∃ o < D.c.bytes x,
        D.A.ℓ.allocLoc 1 (D.c.base x + o) = some l ∧
        ((x = .accum .q ∧ Clearing D H z) ∨
         (x = .dot ∨ x = .log₂) ∧ block t = o/512 ∧
          tid t = (if x = .dot then 16*((o%512/4)%16) else o%512/4) ∧
          name z = .own t (pos x (o%512/4)) 0 0) := by
  obtain ⟨target,dots,logs,zeros⟩ := indices ht
  obtain ⟨pos,classify⟩ := (uniform D ok).logged D (simulate ht) ht.launch
  refine ⟨fun x u => pos (target x u),?_⟩
  intro z l who wr hit
  obtain ⟨u,p,k,y,he⟩ := ht.isThread ok who
  rw [thOf,he] at who
  have eq : u = t := Option.some.inj who
  subst u
  obtain ⟨n,j,rfl,named,atJ⟩ := Prog.own_name hn he
  obtain ⟨q,hr,hk⟩ := Option.bind_eq_some_iff.mp atJ
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hk
  have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩
  rcases classify hr ⟨_,_,_,he⟩ with (rfl|⟨_,_,head,fetch⟩)|⟨a,m,shape,path⟩
  · cases hs
  · rw [head,List.flatten_singleton] at mem
    obtain ⟨_,_,_,_,_,rfl⟩ := fetch y mem
    simp [Writes,acc?,he,Fields.read,Op.writes] at wr
  change Shape D t a m q at shape
  have writer := writer_action shape he mem wr hit
  have pass : (script D t).reply a m q := by
    rcases writer with ⟨_,rfl⟩|⟨_,rfl⟩|rfl <;> trivial
  obtain ⟨_,_,_,_,_,i,_,seq,_,line,atI⟩ := path pass
  have found : (program D t)[i]? = some a := by
    rw [seq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp line).1,line]
  rcases writer with ⟨v,rfl⟩|⟨v,rfl⟩|rfl
  · obtain ⟨hv,lane,idx⟩ := dots i v found
    obtain ⟨w,rfl⟩ := shape
    unfold dotRecord dotPtr at hr
    obtain ⟨rfl,rfl,o,ho,loc,cta,row⟩ :=
      scalar ht (.inl rfl) (ht.part_lt hv) hr he atJ hit
    refine ⟨.dot,rfl,o,ho,loc,.inr ⟨.inl rfl,cta,?_,?_⟩⟩
    · rw [← row]; exact lane
    dsimp only
    rw [← row,← idx,atI,named]
  · have hv := zeros i v found
    change q = clearRecord D t v at shape
    subst q
    obtain ⟨clear,o,ho,loc⟩ := cleared_byte ht hv hr he atJ hit
    exact ⟨.accum .q,rfl,o,ho,loc,.inl ⟨rfl,clear⟩⟩
  obtain ⟨small,idx⟩ := logs i found
  obtain ⟨w,rfl⟩ := shape
  unfold logRecord at hr
  obtain ⟨rfl,rfl,o,ho,loc,cta,row⟩ := scalar ht (.inr rfl) small hr he atJ hit
  refine ⟨.log₂,rfl,o,ho,loc,.inr ⟨.inr rfl,cta,?_,?_⟩⟩
  · exact row
  dsimp only
  rw [← row,← idx,atI,named]

end Lachesis.Backward.Pre

#print axioms Lachesis.Backward.Pre.Active.isThread
#print axioms Lachesis.Backward.Pre.Active.workspace
