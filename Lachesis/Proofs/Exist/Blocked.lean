import Proofs.Exist.WaveEnd
import Proofs.Exist.Stalls

/-!
# The first pending stage

Read the final values of the performed stages. In the case of a grant,
locate every allocator update in the same record. These and only these
events take part in the common room test.
-/

namespace Lachesis.Exist

open Lachesis.Real
open Realizable (byRank)

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

namespace Prefix

variable {p : Prefix P} {t : Th} {q : Th × Nat} {k i : Nat} {e : Node p.rs}

private theorem member (hg : p.full.grant? e = some ((t,q),k)) :
    ∃ i a j fp s b n v, q = (t,i) ∧ e.val = .own t i a j ∧
      ownAt p.rs t i a j = some (.acc ⟨fp,.rmw s (.alloc b n) (some (.wait (.room k))) v⟩) := by
  obtain ⟨_,_,_,_,_,_,he⟩ := Exec.grant_event hg
  obtain ⟨name,h⟩ := e
  cases name with
  | init => cases he
  | unit =>
    obtain ⟨_,hx⟩ := Option.isSome_iff_exists.mp h
    rw [full,Real.ev_unit h hx] at he
    cases he
  | own u i a j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    have hv : p.full.ev ⟨_,h⟩ = .own u (u,i) a x := Real.ev_own h hx
    rw [hv] at he
    cases he
    exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,hx⟩

private theorem before_or_after {r : StepOut L} {xs ys : List (List (Ev L))}
    (hr : (p.rs t)[i]? = some r) (cut : r.own = xs ++ ys)
    (hg : p.full.grant? e = some ((t,(t,i)),k)) :
    ∃ a j, e.val = .own t i a j ∧
      (Clean xs → xs.length ≤ a) ∧ (Clean ys → a < xs.length) := by
  obtain ⟨_,a,j,fp,s,b,n,v,eq,he,hx⟩ := member hg
  cases eq
  simp only [ownAt,hr,Option.bind_some,cut,Option.bind_eq_some_iff] at hx
  obtain ⟨row,hw,hj⟩ := hx
  refine ⟨a,j,he,fun c => ?_,fun c => ?_⟩
  · by_contra! lt
    rw [List.getElem?_append_left lt] at hw
    exact c fp s b n k v (List.mem_flatten.mpr
      ⟨_,List.mem_of_getElem? hw,List.mem_of_getElem? hj⟩)
  · by_contra! le
    rw [List.getElem?_append_right le] at hw
    exact c fp s b n k v (List.mem_flatten.mpr
      ⟨_,List.mem_of_getElem? hw,List.mem_of_getElem? hj⟩)

/-- No grant lies partly in the prefix of a record and partly in its suffix. -/
theorem together {stop : Th → Nat × Nat} {M : Mem L}
    (each : ∀ t r, (p.rs t)[(stop t).1]? = some r → Stalled P.space M r (stop t).2) :
    p.Together stop := by
  intro x e hd he hx
  obtain ⟨⟨⟨t,q⟩,k⟩,hg⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨i,a,j,_,_,_,_,_,rfl,ev,own⟩ := member hg
  rw [hg] at hx
  obtain ⟨_,hx'⟩ := Exec.grant_member hx
  obtain ⟨i',u,v,_,_,_,_,_,eq,ex,_⟩ := member hx'
  obtain rfl := (Prod.mk.inj eq).2
  simp only [done,ev,ex] at hd ⊢
  rcases hd with lt | ⟨rfl,lt⟩
  · exact .inl lt
  obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨xs,ys,hl,cut,wait⟩ := each t r hr
  obtain ⟨_,_,eq,left,_⟩ := before_or_after hr cut hg
  obtain ⟨_,_,eq',_,right⟩ := before_or_after hr cut hx'
  rw [ev] at eq
  rw [ex] at eq'
  cases eq
  cases eq'
  rcases wait.side with c|c
  · exact (not_lt_of_ge ((hl ▸ left c) : (stop t).2 ≤ a) lt).elim
  · exact .inr ⟨rfl,by rw [← hl]; exact right c⟩

private theorem in_middle {r : StepOut L} {xs us ys : List (List (Ev L))}
    (hr : (p.rs t)[i]? = some r) (cut : r.own = xs ++ (us ++ ys))
    (left : Clean xs) (right : Clean ys) (hg : p.full.grant? e = some ((t,(t,i)),k)) :
    ∃ m j row, e.val = .own t i (xs.length + m) j ∧ us[m]? = some row ∧ j < row.length := by
  obtain ⟨_,a,j,_,_,_,_,_,eq,he,own⟩ := member hg
  cases eq
  obtain ⟨u,_,eq,le,_⟩ := before_or_after hr cut hg
  obtain ⟨v,_,eq',_,lt⟩ := before_or_after hr (cut.trans (List.append_assoc ..).symm) hg
  rw [he] at eq eq'
  cases eq
  cases eq'
  have low := le left
  have high := lt right
  rw [List.length_append] at high
  simp only [ownAt,hr,Option.bind_some,cut,Option.bind_eq_some_iff] at own
  obtain ⟨row,hrow,hj⟩ := own
  rw [List.getElem?_append_right low,List.getElem?_append_left (by omega)] at hrow
  exact ⟨a - xs.length,j,row,by rw [Nat.add_sub_cancel' low]; exact he,hrow,
    (List.getElem?_eq_some_iff.mp hj).1⟩

variable {stop : Th → Nat × Nat} {M : Mem L}

/-- The same observed footprint and value as in the scan, at every
coherence-last write to a location of this read. -/
private theorem last
    (snap : Snapshot (p.part stop) (p.rank ∘ Subtype.val) (fun _ => True) M)
    (hr : p.full.Reads e) {v : Val} (read : Mem.Read P.space M (p.full.fp e) v) :
    let H := p.part stop
    let src := fun w l => p.full.In e l ∧ H.Writes w ∧ H.In w l ∧
      ∀ z, H.Writes z → H.In z l → ¬H.co w z
    (∀ l, p.full.In e l → ∃ w, src w l) ∧ H.Returns src (p.full.fp e) v := by
  let H := p.part stop
  let src := fun w l => p.full.In e l ∧ H.Writes w ∧ H.In w l ∧
      ∀ z, H.Writes z → H.In z l → ¬H.co w z
  have last (l) (hl : p.full.In e l) : ∃ w, src w l := by
    obtain ⟨z,_,hz,hzl,_,top⟩ := snap l
    refine ⟨z,hl,hz,hzl,fun y hy hyl hco => ?_⟩
    rcases top y trivial hy hyl with rfl | lt
    · exact (lt_irrefl _ hco.2.2.2)
    · exact lt.asymm hco.2.2.2
  refine ⟨last,read (p.width hr) ?_ _ _ rfl ?_ last⟩
  · intro l _
    obtain ⟨z,_,hz,_,he,_⟩ := snap l
    rw [← he]
    have hs := (same_of_rename (p.performs stop).1 z).writes
    rw [← (same_of_rename (p.performs stop).1 z).fp]
    exact p.proper (hs.mpr hz)
  · rintro y l ⟨hl,hy,hyl,top⟩
    obtain ⟨z,_,hz,hzl,he,above⟩ := snap l
    rcases above y trivial hy hyl with rfl | lt
    · exact ⟨hl,he⟩
    · exact (top z hz hzl ⟨hy,hz,⟨l,hyl,hzl⟩,lt⟩).elim

private theorem thread_map {E : Type} (op : Op Empty .thread) (v : Val) :
    let x := op.mapR (Empty.elim : Empty → E)
    x.blocks = op.blocks ∧ (x.withVal v).answers = (op.withVal v).answers := by
  cases op with
  | read _ u _ => cases u <;> exact ⟨rfl,rfl⟩
  | rmw _ _ b _ =>
    cases b with
    | none => exact ⟨rfl,rfl⟩
    | some u => cases u <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

private theorem block_reads (h : p.full.blocks e) : p.full.Reads e := by
  unfold Exec.Reads
  unfold Exec.blocks at h
  cases hx : p.full.acc? e with
  | none => simp_all
  | some a =>
    obtain ⟨_,op⟩ := a
    cases op <;> simp_all [Op.reads,Op.blocks]

private theorem node {a : Access L Empty .thread} {r : StepOut L} {m : Nat}
    (hr : (p.rs t)[i]? = some r) (hb : r.own[m]? = some [.acc a]) :
    ∃ e : Node p.rs, e.val = .own t i m 0 ∧ p.full.ev e = .own t (t,i) m (.acc a) := by
  have hx : ownAt p.rs t i m 0 = some (.acc a) := by simp [ownAt,hr,hb]
  have hg : Good p.rs (.own t i m 0) := Option.isSome_iff_exists.mpr ⟨_,hx⟩
  exact ⟨⟨_,hg⟩,rfl,Real.ev_own hg hx⟩

private theorem stop_at {a : Access L Empty .thread} {r : StepOut L}
    (hr : (p.rs t)[(stop t).1]? = some r)
    (hb : r.own[(stop t).2]? = some [.acc a])
    (blk : a.op.blocks)
    (fail : ∀ e : Node p.rs, e.val = .own t (stop t).1 (stop t).2 0 →
      p.full.ev e = .own t (t,(stop t).1) (stop t).2 (.acc a) → p.full.Reads e → p.fails stop e) :
    p.Blocked stop t := by
  obtain ⟨e,ev,h⟩ := node (p := p) hr hb
  have b : p.full.blocks e := by
    rw [Exec.blocks,Exec.acc?,h]
    exact (thread_map (E := Node p.rs) a.op .leftover).1.trans blk
  refine ⟨⟨e,ev,b,fail e ev h (block_reads b)⟩,?_⟩
  intro j hj
  change (ownAt p.rs t (stop t).1 (stop t).2 j).isSome at hj
  cases j with
  | zero => rfl
  | succ j => simp [ownAt,hr,hb] at hj

theorem blocked (snap : Snapshot (p.part stop) (p.rank ∘ Subtype.val) (fun _ => True) M)
    {r : StepOut L} (hr : (p.rs t)[(stop t).1]? = some r)
    (h : Stalled P.space M r (stop t).2) : p.Blocked stop t := by
  obtain ⟨xs,ys,len,cut,wait⟩ := h
  cases wait with
  | @test ys a v _ plain blk ne read fail =>
    have hb : r.own[(stop t).2]? = some [.acc a] := by simp [cut,← len]
    apply stop_at hr hb blk
    intro e _ hev he
    have no : p.full.grant? e = none := by
      cases hg : p.full.grant? e with
      | none => rfl
      | some g =>
        obtain ⟨⟨u,q⟩,k⟩ := g
        obtain ⟨_,fp,s,b,n,v,eq⟩ := Exec.grant_event hg
        rw [hev] at eq
        cases eq
        exact (plain fp s b n k v (by simp)).elim
    have hf : p.full.fp e = a.fp := by rw [Exec.fp,hev]; rfl
    simp only [fails,Exec.Blocked,no,Option.elim]
    refine ⟨by rw [hf]; exact ne, v, (last snap he (v := v) (by rw [hf]; exact read)).2, ?_⟩
    rw [Exec.acc?,hev]
    exact congrArg some ((thread_map (E := Node p.rs) a.op v).2.trans fail)
  | @one ys l b k v s left right read no =>
    have hb : r.own[(stop t).2]? = some [grantWord l b k v] := by simp [cut,← len]
    apply stop_at hr hb rfl
    intro e ev hev he
    have hg : p.full.grant? e = some ((t,(t,(stop t).1)),k) := by rw [Exec.grant?,hev]
    simp only [fails,Exec.Blocked,hg,Option.elim]
    refine ⟨[(e,s)],?_,?_,no⟩
    · intro u
      simp only [List.map_cons,List.map_nil,List.mem_singleton]
      refine ⟨?_,fun hu => ?_⟩
      · rintro rfl; rw [hg]; rfl
      obtain ⟨_,key⟩ := Exec.grant_member (G := p.full) hu
      obtain ⟨m,j,row,eq,atRow,lt⟩ :=
        in_middle hr (us := [[grantWord l b k v]]) (by simpa using cut) left right key
      cases m with
      | succ m => simp at atRow
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at atRow
        subst row
        obtain rfl : j = 0 := by simp at lt; omega
        exact Subtype.ext (by rw [eq,ev,len,Nat.add_zero])
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      obtain ⟨src,ret⟩ := last snap he (v := s) (by rw [Exec.fp,hev]; exact read)
      obtain ⟨w,hw⟩ := src l (by rw [Exec.In,Exec.fp,hev]; exact List.mem_singleton_self _)
      exact ⟨⟨w,l,hw⟩,ret⟩
  | @both ys l l' b k v v' s s' left right read peer no =>
    have hb : r.own[(stop t).2]? = some [grantWord l b k v] := by simp [cut,← len]
    have hb' : r.own[(stop t).2+1]? = some [grantWord l' b k v'] := by
      rw [cut,← len,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      rfl
    obtain ⟨f,fv,hf⟩ := node (p := p) hr hb'
    apply stop_at hr hb rfl
    intro e ev hev he
    have hg : p.full.grant? e = some ((t,(t,(stop t).1)),k) := by rw [Exec.grant?,hev]
    have hg' : p.full.grant? f = some ((t,(t,(stop t).1)),k) := by rw [Exec.grant?,hf]
    simp only [fails,Exec.Blocked,hg,Option.elim]
    refine ⟨[(e,s),(f,s')],?_,?_,no⟩
    · intro u
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
      refine ⟨?_,fun hu => ?_⟩
      · rintro (rfl|rfl) <;> simp [hg,hg']
      obtain ⟨_,key⟩ := Exec.grant_member (G := p.full) hu
      obtain ⟨m,j,row,eq,atRow,lt⟩ :=
        in_middle hr (us := [[grantWord l b k v],[grantWord l' b k v']])
          (by simpa using cut) left right key
      match m with
      | 0 =>
        cases atRow
        obtain rfl : j = 0 := by simp at lt; omega
        exact .inl (Subtype.ext (by rw [eq,ev,len,Nat.add_zero]))
      | 1 =>
        cases atRow
        obtain rfl : j = 0 := by simp at lt; omega
        exact .inr (Subtype.ext (by rw [eq,fv,len]))
      | m + 2 => simp at atRow
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · obtain ⟨src,ret⟩ := last snap he (v := s) (by rw [Exec.fp,hev]; exact read)
        obtain ⟨w,hw⟩ := src l (by rw [Exec.In,Exec.fp,hev]; exact List.mem_singleton_self _)
        exact ⟨⟨w,l,hw⟩,ret⟩
      · have fr : p.full.Reads f := by rw [Exec.Reads,Exec.acc?,hf]; rfl
        obtain ⟨src,ret⟩ := last snap fr (v := s') (by rw [Exec.fp,hf]; exact peer)
        obtain ⟨w,hw⟩ := src l' (by rw [Exec.In,Exec.fp,hf]; exact List.mem_singleton_self _)
        exact ⟨⟨w,l',hw⟩,ret⟩

end Prefix

namespace Wave

variable {a : Cut P} (w : Wave a)

theorem stuck (scan : Scan P.space a.memory (Timeline.events w.xs))
    (nonempty : w.group.Nonempty)
    (all : ∀ t ∈ w.group, Stalled P.space w.finalMem (w.recOf t) (w.stop t).2)
    (out : ∀ t ∉ w.group, Exited (P.env t) (a.s t)) : Stuck a := by
  obtain ⟨ok,snap⟩ := w.part_answers scan
  obtain ⟨t,ht⟩ := nonempty
  have block (u) (hu : u ∈ w.group) : w.extended.Blocked w.stop u :=
    Prefix.blocked snap (w.next hu) (all u hu)
  refine ⟨w,w.prefixes,?_,w.longer ⟨t,ht⟩,ok,?_,⟨t,block _ ht⟩,fun u => ?_⟩
  · intro u
    change (w.rs u).length ≤ _
    unfold rs
    split <;> simp
  · apply Prefix.together (M := w.finalMem)
    intro u r hr
    change (w.rs u)[(a.rs u).length]? = some r at hr
    have ⟨_,hu,eq⟩ := w.last hr (lt_irrefl _)
    rw [eq]
    exact all u hu
  · by_cases hu : u ∈ w.group
    · exact .inl (block u hu)
    · right
      change (a.rs u).length = (w.rs u).length ∧ Exited _ (w.state u)
      rw [rs,state,ite_eq_right hu,ite_eq_right hu]
      exact ⟨rfl,out u hu⟩

end Wave

end Lachesis.Exist
