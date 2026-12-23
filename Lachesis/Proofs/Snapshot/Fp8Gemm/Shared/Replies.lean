import Proofs.Snapshot.Fp8Gemm.Output.Staging
import Proofs.Snapshot.Fp8Gemm.Grant.Joined

/-! # The replies, the allocation's address and the unused bytes are settled

Shared bytes 352 to 383 hold the scheduler's two latest replies, one slot of 16 bytes each. Every write of a slot is
the reply of a numbered request, and every read of it is a worker's load of a numbered turn; the ledger of the
scheduler's barriers orders any two of them and gives each load its own turn's reply. Bytes 384 to 387 hold the address
of the allocation, stored once and loaded after. Nothing touches the bytes from 388 to 511. -/
namespace Lachesis.Gemm.Shared
open Front Project Flow Traffic Output CLC Scheduler

set_option maxRecDepth 64000

section
variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G}
  {home j : Nat} {x y e : E}

/-- An access after the launch below the strips is a write or a thread's read. -/
theorem kinds (w : Whole v) (mem : G.IsMemOp e) (at_ : G.In e (octet home j)) (hi : j < 512) :
    G.Writes e ∨ G.Reads e ∧ G.IsThread e ∧ ¬G.Writes e := by
  by_cases wr : G.Writes e
  · exact .inl wr
  have rd := mem.resolve_right wr
  refine .inr ⟨rd,?_,wr⟩
  by_contra un
  obtain ⟨_,_,_,_,l,_⟩ := shipping v w.real w.team rd un wr at_ (by omega)
  unfold strip at l; omega

theorem not_init (rd : G.Reads e) : ¬G.IsInit e := by
  rintro ⟨_,_,he⟩; simp [Exec.Reads,Exec.acc?,he] at rd

theorem slot_byte (hu : home < ℓ.nctas) (h : Host ℓ program a b c) (lo : 352 ≤ j) (hi : j < 384) :
    ∃ (r : Fin 4) (s : Fin 2), octet home j ∈ dataBytes ℓ ⟨home,hu⟩ r (turn s 0) := by
  refine ⟨⟨ℓ.clusters.rank home,h.rank_lt _⟩,⟨(j-352)/16,by omega⟩,?_⟩
  unfold dataBytes
  rw [Clusters.cta_rank h.admits.tiles hu hu rfl]
  refine List.mem_map.mpr ⟨(j-352)%16,List.mem_range.mpr (by omega),?_⟩
  rw [show payload (turn _ 0) = 352+16*((j-352)/16) by rw [Scheduler.payload,slot_turn]]
  simp only [octet]; congr 1; omega

variable (v)
include v

/-- A written slot belongs to a CTA of the launch. -/
theorem replied (wr : G.Writes e) (real : ¬G.IsInit e) (at_ : G.In e (octet home j)) (lo : 352 ≤ j) (hi : j < 384) :
    home < ℓ.nctas := by
  obtain ⟨t,k,out,pos,_,src⟩ := source_event h v.run v.start v.index.atName wr at_ real
  have pc := src.payload lo hi
  rcases classify_source v wr at_ real (.inr ⟨lo,hi⟩) with early|⟨base,⟨w',edit⟩|⟨r',k',put⟩⟩
  · obtain ⟨t',k',pos',early⟩ := early
    obtain ⟨_,_,_,_,_,_,_,pc,_⟩ := pc
    cases Option.some.inj (pos.symm.trans pos')
    omega
  · rw [Exec.In,edited v base edit] at at_
    obtain ⟨k,eq,_,bound,_⟩ := location_byte base at_
    have := (Loc.byte.inj eq).2.2
    omega
  obtain ⟨_,_,_,_,he⟩ := data_event v base put
  rw [Exec.In,Exec.fp,he] at at_
  rw [(Traffic.within at_).1]
  exact (h.member base.isLt r'.isLt).1

omit v in
theorem seated : ∀ r : Fin 4, task (loader r 0) ≠ .idle := by decide

/-- The replies into one slot are ordered by their turns. -/
theorem replies_ordered {u : Fin ℓ.nctas} {r : Fin 4} {s : Fin 2} {n m : Nat} (dx : deposits v u r (turn s n) x)
    (dy : deposits v u r (turn s m) y) (lt : n < m) : G.Cause x y := by
  obtain ⟨_,z,_,hz,_,old⟩ := before_refill (x := loader r 0) v u (reader_iff.mpr (seated r)) lt dy
  obtain rfl := v.index.inj (hz.2.trans dx.2.symm)
  exact old

/-- A load of the byte is of its slot's turn. -/
theorem same_slot {u : Fin ℓ.nctas} {z : Actor} {s : Fin 2} {n k : Nat} (here : octet home j ∈ dataBytes ℓ u z.1.1 (turn s n))
    (at_ : G.In e (octet home j)) (look : CLC.reading v u z k e) : k = turn s (k/2) := by
  obtain ⟨_,_,ev⟩ := load_event v u look
  rw [Exec.In,Exec.fp,ev] at at_
  have one := (Traffic.within here).2
  have two := (Traffic.within at_).2
  unfold Scheduler.payload at one two
  rw [slot_turn] at one
  have same : CLC.cell k = s := Fin.ext (by simp only [CLC.cell,slot] at two ⊢; omega)
  rw [← same,turn_index]

/-- **The reply slots are settled.** -/
theorem reply_slot (w : Whole v) (lo : 352 ≤ j) (hi : j < 384) : Settled G (octet home j) := by
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,ax,ay,unit,_,xy,yx,_⟩
    obtain ⟨r,s,here⟩ := slot_byte (replied v wx nx ax lo hi) h lo hi
    obtain ⟨n,dx⟩ := by_age v _ wx nx here ax
    rcases kinds w my ay (by omega) with wy|⟨ry,ty,py⟩
    · obtain ⟨m,dy⟩ := by_age v _ wy ny here ay
      rcases Nat.lt_trichotomy n m with lt|rfl|gt
      · exact xy (replies_ordered v dx dy lt)
      · obtain rfl := v.index.inj (dx.2.trans dy.2.symm)
        obtain ⟨f,_,_,_,ex⟩ := data_event v _ dx
        exact unit ⟨f,by simp [Exec.issueOf,ex],by simp [Exec.issueOf,ex]⟩
      exact yx (replies_ordered v dy dx gt)
    obtain ⟨z,k,rfl,look⟩ := reader v _ ry ty here ay
    have slotted := same_slot v here ay look
    exact (pair_order v _ (slotted ▸ look) dx).elim xy yx
  intro x y rf _ left
  obtain ⟨wx,ry,ax,ay⟩ := v.admitted.wf.rf_wf _ _ _ rf
  rcases kinds w (.inl ry) ay (by omega) with wy|⟨_,ty,py⟩
  · obtain ⟨r,s,here⟩ := slot_byte (replied v wy (not_init ry) ay lo hi) h lo hi
    obtain ⟨_,dep⟩ := by_age v _ wy (not_init ry) here ay
    obtain ⟨_,_,_,_,ed⟩ := data_event v _ dep
    simp [Exec.Reads,Exec.acc?,ed,Op.reads] at ry
  obtain ⟨t,i,o,_,row,hit⟩ := Inspects.record v.index.atName ry ty ay py
  obtain ⟨rfl,_⟩ := examines h (v.run t) (v.start t) hit row
  obtain ⟨r,s,here⟩ := slot_byte t.1.isLt h lo hi
  obtain ⟨z,k,rfl,look⟩ := reader v _ ry ty here ay
  obtain ⟨d,dep,feeds⟩ := source v _ (same_slot v here ay look ▸ look)
  obtain rfl := v.admitted.wf.rf_unique _ _ _ _ rf (feeds _ ay)
  obtain ⟨_,_,_,_,ed⟩ := data_event v _ dep
  simp [Exec.wv,Exec.acc?,ed] at left

omit v in
theorem Whole.grant {v : View h runs G} (w : Whole v) : Grant.Whole v ∧ Grant.Opened v :=
  ⟨fun _ _ _ _ _ _ at_ => (w.event at_).imp fun _ p => p.1,Grant.Opened.of_valid v fun t _ _ row => w.real t row⟩

/-- The allocation reads no shared byte. -/
theorem granting (W : Grant.Whole v) {t : Thread ℓ} {i : Nat} {o : StepOut Loc} (pos : (v.name e).record = some (t,i)) (row : (runs t)[i]? = some o)
    (pc : ((v.run t).st i).pc = 813) (at_ : G.In e (octet home j)) (pure : ¬G.Writes e) : False := by
  obtain ⟨st,x,_,_,ev,mem,stage,_⟩ := Grant.allocated v W row pc pos at_ (by simp)
  have cell {u'' : Nat} : octet home j ∉ Grant.cells u'' := fun m => by obtain ⟨_,_,_,_,eq⟩ := mem_rectangle.mp m; cases eq
  cases stage <;> rename_i is <;> obtain rfl := List.mem_singleton.mp is <;>
    first
    | (simp [Ev.fp] at mem; done)
    | exact ((List.mem_append.mp mem).elim cell cell).elim
    | exact pure (by simp [Exec.Writes,Exec.acc?,ev,Op.mapR,Op.writes])

/-- What touches the address and the unused bytes: the store, or a load of the address. -/
theorem address_access (w : Whole v) (mem : G.IsMemOp e) (ni : ¬G.IsInit e) (at_ : G.In e (octet home j)) (lo : 384 ≤ j) (hi : j < 512) :
    j < 388 ∧ ∃ u : Fin ℓ.nctas, u.val = home ∧ ((G.Writes e ∧ Grant.Stored v u e) ∨
      ∃ d, Grant.Stored v u d ∧ G.Cause d e ∧ ¬G.Writes e) := by
  obtain ⟨W,O⟩ := Whole.grant w
  rcases kinds w mem at_ hi with wr|⟨rd,th,pure⟩
  · obtain ⟨t,k,out,_,row,hit⟩ := Touch.write v.index.atName wr at_ ni
    have src := writers h (u := t.1) (t := t.2) (v.run t) (v.start t) hit row
    obtain ⟨_,hi,_,rfl⟩ := ((src.data hit (by omega)).resolve_left (by omega)).resolve_right (by rintro (⟨_,_,_,_,_⟩|_) <;> omega)
    refine ⟨hi,t.1,rfl,.inl ⟨wr,Grant.Stored.cover v W (j := j-384) wr ni (by omega) ?_⟩⟩
    rwa [show 384+(j-384) = j by omega]
  obtain ⟨t,i,o,pos,row,hit⟩ := Inspects.record v.index.atName rd th at_ pure
  obtain ⟨rfl,look⟩ := examines h (v.run t) (v.start t) hit row
  have live := (List.getElem?_eq_some_iff.mp row).1
  cases look with
  | poll => omega
  | load _ at_ =>
    rcases at_ with ⟨_,_,_⟩|⟨pc,_,hi⟩|⟨_,_⟩ <;> try omega
    obtain ⟨t',rec,k,x,he⟩ := id th
    obtain ⟨i',m,_,_,rfl,pos',_⟩ := located_own v.index.atName he
    rw [pos'] at pos
    cases pos
    cases x with
    | acc x =>
      have quiet : G.tcgen05 e = false := by
        obtain ⟨fp,op⟩ := x
        cases op with
        | rmw => exact (pure (by simp [Exec.Writes,Exec.acc?,he,Op.mapR,Op.writes])).elim
        | _ => simp [Exec.tcgen05,he]
      obtain ⟨d,store,path⟩ := Grant.Stored.loaded v W O pc he quiet live
      have ⟨_,_,_,_,_,_,_,_,_,_,_,hd⟩ := store
      exact ⟨hi,t.1,rfl,.inr ⟨d,store,v.admitted.base_cause path (Exec.proxy_own hd) (Exec.proxy_own he),pure⟩⟩
    | _ => simp [Exec.Reads,Exec.acc?,he] at rd
  | pointer pc => exact (granting v W pos row pc at_ pure).elim

/-- **The allocation's address and the unused bytes are settled.** -/
theorem address (w : Whole v) (coh : ∀ {y}, ¬G.IsNc y) (lo : 384 ≤ j) (hi : j < 512) : Settled G (octet home j) := by
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,ax,ay,_,atom,xy,_⟩
    obtain ⟨_,u,rfl,⟨_,sx⟩|⟨_,_,_,no⟩⟩ := address_access v w (.inr wx) nx ax lo hi
    swap; · exact no wx
    obtain ⟨_,u',same,⟨_,sy⟩|⟨d,sd,path,_⟩⟩ := address_access v w my ny ay lo hi
    all_goals obtain rfl : u = u' := Fin.ext same.symm
    · obtain rfl := Grant.Stored.unique v sx sy
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ex⟩ := sx
      exact atom (.inl ⟨.inl ⟨_,_,_,_,_,_,_,ex,ex⟩,rfl,fun _ _ => ⟨fun _ => Iff.rfl,rfl⟩⟩)
    obtain rfl := Grant.Stored.unique v sx sd
    exact xy path
  intro x y rf _ left
  obtain ⟨wx,ry,ax,ay⟩ := v.admitted.wf.rf_wf _ _ _ rf
  obtain ⟨near,u,rfl,⟨_,sy⟩|⟨d,sd,path,py⟩⟩ := address_access v w (.inl ry) (not_init ry) ay lo hi
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ey⟩ := sy
    simp [Exec.Reads,Exec.acc?,ey,Op.reads] at ry
  by_cases nx : G.IsInit x
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ed⟩ := id sd
    refine v.admitted.no_read_init rf coh nx (x := d) (by simp [Exec.Writes,Exec.acc?,ed,Op.mapR,Op.writes]) ?_
      (by rintro ⟨_,_,bad⟩; rw [ed] at bad; cases bad) (by rintro rfl; exact py (by simp [Exec.Writes,Exec.acc?,ed,Op.mapR,Op.writes])) path
    simp only [Exec.In,Exec.fp,ed,Ev.fp]
    exact List.mem_map.mpr ⟨j-384,List.mem_range.mpr (by omega),by simp only [octet]; congr 1; omega⟩
  obtain ⟨_,u',same,⟨_,sx⟩|⟨_,_,_,no⟩⟩ := address_access v w (.inr wx) nx ax lo hi
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ex⟩ := sx
    simp [Exec.wv,Exec.acc?,ex] at left
  exact no wx

end

/-- `Sound.settled` on the scheduler's replies, the allocation's address and the bytes up to the staging strips. -/
theorem settled_replies {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {runs : Thread ℓ → List (StepOut Loc)}
    (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) (home j : Nat) (lo : 352 ≤ j) (hi : j < 512) :
    Settled G (octet home j) := by
  obtain ⟨v,w⟩ := whole h hr hx ad
  rcases Nat.lt_or_ge j 384 with low|high
  · exact reply_slot v w lo low
  exact address v w (plain hr hx) high hi

end Lachesis.Gemm.Shared
