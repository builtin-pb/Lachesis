import Proofs.Router.Waits

/-!
# Advancing a lane through a proposed stall

A lane is live at a record when all blocking events of earlier records
are done. An arrival needs those earlier waits (`Exec.Enables`). Conversely,
any missing thread event lies at or after a pending wait (`Exec.HangAt`).
Together these facts let a prefix proof stop at a pending wait or advance
through the record using the arrivals it has just issued.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type}

/-- Every blocking event of this lane before record `i` has returned. -/
def Live (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (D : E → Prop) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (i : Nat) : Prop :=
  ∀ e j k x, G.ev e = .own t (t,j) k x → j < i → G.blocks e → D e

namespace Live

variable {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k n : Nat} {r : StepOut Loc} {e : E} {x : Ev Loc}

/-- A rendezvous arrival is a read-modify-write. No earlier blocking read
can be bypassed on the way to this effect. -/
theorem before_arrival (he : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    {a l sm u} (hD : D a)
    (ha : G.ev a = .own t (t,i) k (.acc ⟨[l],.rmw sm .rendezvousArrive none u⟩)) :
    Live G D t i := by
  intro e j k' x he' hj hb
  obtain ⟨_,_,_,_,hro,-⟩ := he
  exact hh.2.1 e a hD (.inl ⟨.inl hb,Prog.po_own hro he' ha (.inl hj),
    .inr ⟨.inl (by simp [Exec.Writes,Exec.acc?,ha,Op.writes]),
      .inr (.inl fun hw => hw.2 (by simp [Exec.Reads,Exec.acc?,ha,Op.reads]))⟩⟩)

/-- A missing event in a live prefix, up through record `i`, can be held up
only by a wait in that last record at the same or an earlier stage. -/
private theorem pending (he : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hl : Live G D t i) (hev : G.ev e = .own t (t,j) k x) (hj : j ≤ i) (hd : ¬D e) :
    j = i ∧ ∃ b k' y, G.WaitsAt D b ∧ G.ev b = .own t (t,i) k' y ∧ (b = e ∨ k' < k) := by
  obtain ⟨b,hb,hpo⟩ := hh.2.2.2.1 e ⟨_,_,_,_,hev⟩ hd
  have hge {l k y} (hy : G.ev b = .own t (t,l) k y) : i ≤ l :=
    Nat.le_of_not_gt fun h => hb.1 (hl b l k y hy h hb.2.1)
  rcases hpo with rfl | hpo
  · obtain rfl := Nat.le_antisymm hj (hge hev)
    exact ⟨rfl,_,_,_,hb,hev,.inl rfl⟩
  obtain ⟨t',r',k',y,hy⟩ := hb.thread
  obtain ⟨l,_,_,rfl,-⟩ := he.upTo.own_at hy
  obtain ⟨rfl,hle⟩ := he.upTo.po_at hpo hy hev
  have := hge hy
  obtain rfl : j = i := by omega
  obtain rfl : l = j := by omega
  exact ⟨rfl,_,_,_,hb,hy,.inr (by omega)⟩

/-- All earlier records' events are done. At a live record, the same holds
for each nonblocking event of the first stage. -/
theorem done (he : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hl : Live G D t i) (hev : G.ev e = .own t (t,j) k x)
    (hj : j < i ∨ j = i ∧ k = 0 ∧ ¬G.blocks e) : D e := by
  by_contra hd
  obtain ⟨h,_,_,_,hb,_,hpos⟩ := pending he hh hl hev (by omega) hd
  obtain ⟨-,hk,hnb⟩ := hj.resolve_left (by omega)
  rcases hpos with rfl | hlt
  · exact hnb hb.2.1
  · omega

theorem all_done (he : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hl : Live G D t (runs t).length) : ∀ e, G.thOf e = some t → D e := by
  apply hh.done_if_no_wait
  intro b hb ht
  obtain ⟨u,r,k,x,hy⟩ := hb.thread
  obtain rfl : u = t := by simpa [Exec.thOf,hy] using ht
  obtain ⟨j,_,_,rfl,hj,-⟩ := he.upTo.own_at hy
  exact hb.1 (hl _ _ _ _ hy (List.getElem?_eq_some_iff.1 hj).choose hb.2.1)

/-- Either the next record is live, or some event of this record is the
lane's pending wait. -/
private theorem advance (he : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hl : Live G D t i) (hi : (runs t)[i]? = some r) :
    Live G D t (i+1) ∨ ∃ b, ∃ k j : Nat, ∃ x, G.WaitsAt D b ∧ G.ev b = .own t (t,i) k x ∧
      (r.own[k]?).bind (·[j]?) = some x := by
  by_cases h : Live G D t (i+1)
  · exact .inl h
  unfold Live at h
  push Not at h
  obtain ⟨e,j,k,x,hev,hj,_,hd⟩ := h
  obtain ⟨-,b,k',y,hb,hy,-⟩ := pending he hh hl hev (by omega) hd
  obtain ⟨l,m,r',hpos,hl',hmem⟩ := he.upTo.own_at hy
  obtain rfl : i = l := (Prod.mk.inj hpos).2
  obtain rfl : r = r' := Option.some.inj (hi.symm.trans hl')
  exact .inr ⟨b,k',m,y,hb,hy,hmem⟩

/-- An ordinary record, including a load, store or exit, cannot hold the lane. -/
theorem next (he : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hl : Live G D t i) (hr : Reached G D t n) (hi : (runs t)[i]? = some r)
    (ho : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → a.op.blocks = false) :
    AtStop G D t ∨ Live G D t (i+1) ∧ Reached G D t n := by
  rcases advance he hh hl hi with hl' | ⟨b,k,j,x,hb,hy,hmem⟩
  · exact .inr ⟨hl',hr⟩
  obtain ⟨st,hst,hj⟩ := Warp.bind_getElem_mem hmem
  have hblock := hb.2.1
  cases x <;> simp only [Exec.blocks,Exec.acc?,hy] at hblock <;> try cases hblock
  case acc a =>
    have := ho st (List.mem_of_getElem? hst) a (List.mem_of_getElem? hj)
    simp [this] at hblock

variable {s : TState Reg} {arg : Nat} {mt : Meet}

/-- At either kind of collective the lane issues its warp arrival before
any wait. If held up, it is either at that warp wait or after it. -/
private theorem sync (he : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hl : Live G D t i) (hr : Reached G D t n) (hi : (runs t)[i]? = some r)
    (hb : ℓ.block = (256,1,1)) (hn : n < rounds t.2.val)
    (hs : s.meets = n) {post : List (List (Ev Loc))}
    (ho : r.own = syncEvs ((ℓ.prog d).env t) s arg false mt ++ post) :
    AtStop G D t ∨
      (∀ m ≤ n, Warp.Early G D t (.meet t.1 (t.2.val/32) m)) ∧
      (Live G D t (i+1) ∨ ∃ b, ∃ k j : Nat, ∃ x, G.WaitsAt D b ∧ G.ev b = .own t (t,i) (k+2) x ∧
        (post[k]?).bind (·[j]?) = some x) := by
  have early (m : Nat) (hm : m ≤ n) : Warp.Early G D t (.meet t.1 (t.2.val/32) m) := by
    rcases hm.eq_or_lt with rfl | hm
    · have h : ownAt runs t i 0 1 = some
          (.acc ⟨[.meet t.1 (t.2.val/32) m],.rmw .weak .rendezvousArrive none mt.2.1⟩) := by
        simp [ownAt,hi,ho,syncEvs,Warp.env_meet,hs]
      obtain ⟨a,ha⟩ := he.own_event h
      exact ⟨a,_,_,_,_,done he hh hl ha (.inr ⟨rfl,rfl,
        by simp [Exec.blocks,Exec.acc?,ha,Op.blocks]⟩),by decide,ha⟩
    · exact hr.1 m hm
  rcases advance he hh hl hi with h | ⟨b,k,j,x,hw,hx,hmem⟩
  · exact .inr ⟨early,.inl h⟩
  rw [ho] at hmem
  have hblk := hw.2.1
  rcases k with _ | _ | k
  · rcases j with _ | _ | j <;> simp [syncEvs] at hmem <;> subst hmem <;>
      simp [Exec.blocks,Exec.acc?,hx,Op.blocks,meetEv] at hblk
  · cases j <;> simp [syncEvs] at hmem
    subst hmem
    rw [Warp.env_meet,hs,Warp.peers (d := d) (by simp [KLaunch.nthreads,hb]) t] at hx
    exact .inl (.inr (.inl ⟨n,b,_,_,_,_,hw,hx,hn,early,hr.2⟩))
  · exact .inr ⟨early,.inr ⟨b,k,j,x,hw,hx,hmem⟩⟩

/-- A successful shuffle, reduction or election adds one warp arrival. -/
theorem warp (he : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hl : Live G D t i) (hr : Reached G D t n) (hi : (runs t)[i]? = some r)
    (hb : ℓ.block = (256,1,1)) (hn : n < rounds t.2.val) (hn6 : n ≠ 6)
    (hs : s.meets = n) (ho : r.own = syncEvs ((ℓ.prog d).env t) s arg false mt) :
    AtStop G D t ∨ Live G D t (i+1) ∧ Reached G D t (n+1) := by
  rcases sync he hh hl hr hi hb hn hs (post := []) (by simpa using ho) with
    h | ⟨early,hl' | ⟨_,_,_,_,-,-,hmem⟩⟩
  · exact .inl h
  · exact .inr ⟨hl',fun m hm => early m (by omega),fun h => hr.2 (by omega)⟩
  · simp at hmem

/-- At the seventh rendezvous, `bar.sync` adds both the warp arrival and
the CTA arrival, unless the lane is waiting for one of them. -/
theorem bar (he : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hl : Live G D t i) (hr : Reached G D t 6) (hi : (runs t)[i]? = some r)
    (hb : ℓ.block = (256,1,1)) (hs : s.meets = 6) {u v : Val}
    (ho : r.own = syncEvs ((ℓ.prog d).env t) s arg false mt ++ barEvs (.bar t.1 0) (0, none) 0 256 1 true u v) :
    AtStop G D t ∨ Live G D t (i+1) ∧ Reached G D t 7 := by
  have hn : 6 < rounds t.2.val := by unfold rounds; split <;> decide
  rcases sync he hh hl hr hi hb hn hs ho with h | ⟨early,h⟩
  · exact .inl h
  have h2 : ownAt runs t i 2 0 = some (.acc ⟨[.bar t.1 0],
      .rmw (.strong (.relaxed,.release) .cta) (.bar (0, none) 0 256 1) none u⟩) := by
    simp [ownAt,hi,ho,syncEvs,barEvs]
  obtain ⟨a,ha⟩ := he.own_event h2
  have harr : G.Arrives (.bar t.1 0) 0 256 1 t a := ⟨_,_,_,ha⟩
  have reached (hd : D a) : Reached G D t 7 :=
    ⟨fun m hm => early m (by omega),fun _ => ⟨a,hd,harr⟩⟩
  rcases h with hl' | ⟨b,k,j,x,hw,hx,hmem⟩
  · exact .inr ⟨hl',reached (done he hh hl' ha (.inl (by omega)))⟩
  have hblk := hw.2.1
  rcases k with _ | _ | k <;> cases j <;> simp [barEvs] at hmem <;> subst hmem
  · simp [Exec.blocks,Exec.acc?,hx,Op.blocks] at hblk
  have hp := (he.access_order ha hx (.inr ⟨rfl,by decide⟩)).1
  have hv : G.rv a = u := by simp [Exec.rv,Exec.acc?,ha,Op.rv?]
  exact .inl (.inr (.inr ⟨a,b,hw,harr,⟨_,_,_,by rw [hv]; exact hx⟩,hp,
    reached (hw.2.2 _ hp)⟩))

end Live

#print axioms Live.before_arrival
#print axioms Live.done
#print axioms Live.all_done
#print axioms Live.next
#print axioms Live.warp
#print axioms Live.bar

end Lachesis.Router
