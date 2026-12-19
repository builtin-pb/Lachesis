import Proofs.FA4.Warp.Room

/-! # Progress for every warp rendezvous of FA4

The first wait at a meeting word is answered by one arrival per lane.
Only the allocation also has another wait at the same word. Its leader
reaches the extra arrival, since there is room in the initial allocator.
-/

namespace Lachesis.FA4.ProgressPoints

open Lachesis.Front Lachesis.Warp Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {D : E → Prop} {rank : E → Nat} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {a // D a}}
  {t u : Thread ℓ} {i j k m n : Nat} {b : E}

private theorem later_site (hd : decodeKernelText text = .ok d)
    {pc : Nat} {g : Guard Reg} {z : Instr Reg} (h : d.body[pc]? = some (g,z))
    (hl : laterCount z) : pc = 556 := by
  have he : (decodeKernelText text).toOption.map (fun d => d.body.zipIdx.all fun x =>
      !laterCount x.1.2 || x.2 == 556) = some true := by native_decide
  rw [hd] at he
  replace he := List.all_eq_true.mp (Option.some.inj he) _ (List.mk_mem_zipIdx_iff_getElem?.mpr h)
  simpa [hl] using he

private theorem grant_count (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    {r : StepOut Loc} {s fp sm v} (h : Grant (ℓ.env d t.1 t.2) s t.1 r)
    (he : (r.own[k]?).bind (·[j]?) = some (.acc ⟨fp,.read sm (.wait (.reached n)) v⟩))
    (hn : n ≠ 32) : 1 < k ∧ n = 33 := by
  obtain ⟨mt,v',z,v1,v2,v3,_,rfl⟩ := h
  have hpeers : (ℓ.env d t.1 t.2).peers = 32 := peers (d := d) (full_warps hd hc) t
  rcases k with _ | _ | k
  · rcases j with _ | _ | j <;> simp [syncEvs,meetEv] at he
  · cases j <;> simp [syncEvs,hpeers] at he
    exact (hn he.2.2.1.symm).elim
  obtain ⟨st,hst,hj⟩ := bind_getElem_mem he
  have hel := List.mem_of_getElem? hj
  simp only [syncEvs,List.cons_append,List.nil_append,List.getElem?_cons_succ] at hst
  have hmem := List.mem_of_getElem? hst
  by_cases hlead : (ℓ.env d t.1 t.2).leads = true <;>
    simp [grantStages,hlead,hpeers] at hmem
  · rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp at hel
    exact ⟨by omega,hel.2.2.1⟩
  · subst st; simp at hel
    exact ⟨by omega,hel.2.2.1⟩

private theorem leader_done (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hgr : Grants d f) (hw : AllocatorWrites f G)
    (hk : Ranked f G rank) (hb : At f G t ⟨0,0,556⟩ k b) (hle : 1 < k)
    (hm : ∀ b', G.WaitsAt D b' → rank b ≤ rank b')
    (hu : u.1 = t.1) (hw' : u.2.val/32 = t.2.val/32) (ht : u.2.val = 384)
    (hpos : f.pos u j = ⟨0,0,556⟩)
    {a v} (ha : G.ev a = .own u (u,j) 5
      (.acc ⟨[.meet t.1 (t.2.val/32) m],.rmw .weak .rendezvousArrive none v⟩)) : D a := by
  by_contra hn
  obtain ⟨q,hq,rfl | hpo⟩ := hh.2.2.2.1 a ⟨_,_,_,_,ha⟩ hn
  · have := hq.2.1
    simp [Exec.blocks,Exec.acc?,ha,Op.blocks] at this
  obtain ⟨u',r,l,x,he⟩ := hq.thread
  obtain ⟨j',_,_,rfl,_,_⟩ := hx.upTo.own_at he
  obtain ⟨hu',hlt⟩ := hx.upTo.po_at hpo he ha
  subst u'
  have hq' : At f G _ (f.pos u j') l q := ⟨_,_,hx.upTo.own_lt he,rfl,he⟩
  have hno (h : f.pos u j' < (⟨0,0,556⟩ : Point) ∨ f.pos u j' = ⟨0,0,556⟩ ∧ l < k) : False :=
    Nat.not_lt_of_ge (hm _ hq) (hk.before hq' hb hu hw' h)
  rcases hlt with hlt | ⟨rfl,hlt⟩
  · exact hno (.inl (hpos ▸ f.mono (hx.upTo.own_lt ha) hlt))
  by_cases hl : l < 2
  · exact hno (.inr ⟨hpos,by omega⟩)
  have hri := List.getElem?_eq_getElem (hx.upTo.own_lt he)
  obtain ⟨_,_,s,_,mt,v',z,v1,v2,v3,_,heq⟩ := hgr hri (by rw [hpos])
  have hlead := performs (d := d) (full_warps hd hc) ht
  have hblk := hq.2.1
  have hl2 : 2 ≤ l := by omega
  interval_cases l
  · apply hh.no_answer hq
    intro H hp ha
    exact room hd hc hx hh hgr hw hp ha
      (hb := hq'.single hx.upTo hri rfl (x := .acc ⟨[.alloc u.1],
        .rmw .weak (.alloc z 16) (some (.wait (.room 16))) v'⟩)
        (by rw [heq]; simp [syncEvs,grantStages,hlead])) hpos ht hq
  · have hz := hq'.single hx.upTo hri rfl (x := .acc ⟨rectangle u.1 0 128 512,
        .rmw .weak (.alloc z 16) none v1⟩) (by rw [heq]; simp [syncEvs,grantStages,hlead])
    simp [Exec.blocks,Exec.acc?,hz,Op.blocks] at hblk
  · have hz := hq'.single hx.upTo hri rfl (x := .acc ⟨slot u.1,.write .weak (32*z)⟩)
        (by rw [heq]; simp [syncEvs,grantStages,hlead])
    simp [Exec.blocks,Exec.acc?,hz,Op.blocks] at hblk

theorem answers (h : ProgressPoints d f)
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (ex : ∀ t, (∀ e, G.thOf e = some t → D e) →
      ∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧ Exited ((ℓ.prog d).env t) s)
    (hgr : Grants d f) (hw : AllocatorWrites f G) (hk : Ranked f G rank)
    (hp : G.RestrictsTo D H) (ha : H.Admitted)
    (hb : G.WaitsAt D b) (hm : ∀ b', G.WaitsAt D b' → rank b ≤ rank b')
    {c w : Nat} (hin : G.In b (.meet c w m)) : G.AnswersLast H b := by
  obtain ⟨_,_,_,_,hthread⟩ := hb.thread
  have hblk := hb.2.1
  rcases (meet_counted (single_of hd).2 hr.later hx.upTo c w m).acc b hin (Exec.not_init_own hthread) with
    ⟨_,_,_,_,_,he⟩ | ⟨_,_,_,_,_,he⟩ | ⟨t,r,k,sem,n,v,he⟩
  · simp [Exec.blocks,Exec.acc?,he,Op.blocks] at hblk
  · simp [Exec.blocks,Exec.acc?,he] at hblk
  obtain ⟨i,j,rec,rfl,hri,hstage⟩ := hx.upTo.own_at he
  obtain ⟨x,hx',_⟩ := h.tapes t
  have hv := x.step hri
  obtain ⟨pre,y,ord,mt,post,hshape,⟨rfl,rfl,hmt⟩,_⟩ :=
    meet_word (single_of hd).2 hv hstage (List.mem_singleton_self _)
  have hmrec : MeetR rec (.meet t.1 (t.2.val/32) m) ⟨(x.st i).pc,y⟩ mt.1 :=
    ⟨pre.length,0,by simp [hshape,syncEvs,meetEv,env_meet,hmt]⟩
  have hvisit : Visit (runs t) i (.meet t.1 (t.2.val/32) m) := ⟨rec,hri,_,_,hmrec⟩
  obtain ⟨hpos,hcount⟩ := count_step hv hmrec hstage
  have hi := hx.upTo.own_lt he
  have hat : At f G t (f.pos t i) k b := ⟨i,_,hi,rfl,he⟩
  have hall := fun {u : Thread ℓ} hu hw' =>
    h.peer_arrives hd hc hr hP hx hh ex hk hat hpos hm hvisit (u := u) hu hw'
  apply Warp.answer (single_of hd).2 (full_warps hd hc) hr hx hh hp ha he (fun u hu hw' => (hall (u := u) hu hw').2)
  by_cases hn : n = 32
  · exact .inl hn
  rcases hcount with hcount | ⟨g,z,hz,hlater⟩
  · exact (hn (hcount.trans (peers (d := d) (full_warps hd hc) t))).elim
  rw [env_code,hx' hi] at hz
  have hpc := later_site hd hz hlater
  obtain ⟨hwarp,hp556,s,hs,hgrant⟩ := hgr hri hpc
  obtain ⟨hk2,rfl⟩ := grant_count hd hc hgrant hstage hn
  refine .inr ⟨rfl,?_⟩
  let u : Thread ℓ := (t.1,⟨384,by have := t.2.isLt; omega⟩)
  have hu : u.1 = t.1 := rfl
  have huw : u.2.val/32 = t.2.val/32 := by rw [hwarp]; change 384 / 32 = 12; decide
  obtain ⟨j',hj',hpos'⟩ := (hall (u := u) hu huw).1
  have hru := List.getElem?_eq_getElem hj'
  obtain ⟨_,hu556,s',_,mt',v',z',v1,v2,v3,_,heq⟩ := hgr hru (by rw [hpos',hpc])
  have hvisu : Visit (runs u) j' (.meet t.1 (t.2.val/32) s'.meets) :=
    ⟨_,hru,⟨s'.pc,512⟩,mt'.1,0,0,by rw [heq,← hu,← huw]; rfl⟩
  have hsm := (h.meetings hd hc hr hP).word hd hc hr hP hvisit hvisu
    ((h.mark hd hi).mpr ⟨_,hvisit⟩) hpos'.symm
  have hlead := performs (t := u) (d := d) (full_warps hd hc) rfl
  have ho : ownAt runs u j' 5 0 =
      some (.acc ⟨[.meet t.1 (t.2.val/32) m],.rmw .weak .rendezvousArrive none v2⟩) := by
    rw [ownAt,hru,Option.bind_some,heq,← hu,← huw,hsm]
    simp [syncEvs,grantStages,hlead]
    rfl
  obtain ⟨a,ha⟩ := hx.own_event ho
  exact ⟨_,_,_,_,_,_,leader_done hd hc hx hh hgr hw hk (hp556 ▸ hat) hk2 hm hu huw rfl hu556 ha,
    by decide,ha⟩

end Lachesis.FA4.ProgressPoints
