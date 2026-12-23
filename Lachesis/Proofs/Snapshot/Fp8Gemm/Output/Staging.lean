import Proofs.Snapshot.Fp8Gemm.Output.Orders
import Proofs.Snapshot.Fp8Gemm.Claim

/-! # The staging strips and the scale row are settled

Two stores of one byte are one thread's, so program order separates them. A load or a copy reads a byte at another stage
of the visit than the byte's store, so the uses of barrier 1 separate them, and the use just before the read's gives the
store that filled the byte. -/
namespace Lachesis.Gemm.Output
open Front Project Flow Named Traffic

set_option maxRecDepth 64000

section
variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G}
  {t t' : Thread ℓ} {i i' j k q q' off off' n n' s : Nat} {x y : E}

/-- What a store's record is: one write for each element, of its four bytes. -/
theorem Whole.emits (w : Whole v) (lt : i < (runs t).length) (site : ((v.run t).st i).pc ∈
    [1347,1484,1485,1486,1487,1594,1595,1596,1597,1705,1706,1707,1708,1822,1823,1824,1825]) :
    ∃ off n st, StoreAt t.2 ((v.run t).st i).pc off n ∧ (runs t)[i]? = some ⟨[st],[]⟩ ∧ st.length = n ∧
      ∀ m < n, ∃ val, st[m]? = some (.acc ⟨bytes t.1 (off+4*m) 4,.write .weak val⟩) := by
  obtain ⟨g,op,line⟩ := (w.real t).line (v.run t) lt
  have line' : program.body[((v.run t).st i).pc]? = some (g,op) := line
  have form := List.all_eq_true.mp stores_at _ site
  rw [line',Option.any_some] at form
  split at form <;> try contradiction
  rename_i eq
  cases eq
  obtain ⟨_,_,off,val,at_⟩ := store h (v.run t) (v.start t) lt.le line'
  obtain ⟨⟨⟩,step⟩ := w.record lt line'
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,hv,ls,elems,ns,hn,row,_⟩ := step
  cases val.symm.trans hv
  have len := elems_length elems
  have count := (mapM_getElem? hn).1
  refine ⟨off,_,_,at_,by rw [List.getElem?_eq_getElem lt,← row],by simp [len,count],fun m hm => ?_⟩
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at elems
  obtain ⟨_,_,elems⟩ := elems
  have one := (mapM_getElem? elems).2 m
  have bound := (Traffic.StoreAt.bounds at_).2
  rw [List.getElem?_range hm,Option.bind_some,mapM_some (g := fun j => octet t.1 (off+4*m+j)) (fun j hj => by
    have := List.mem_range.mp hj
    rw [base_add,base_add]
    refine (h.located layout (t := t.2) .here (by omega) (by decide) (Nat.mod_one _)).trans ?_
    rw [show off+m*4+j = off+4*m+j by omega])] at one
  obtain ⟨val,hval⟩ : ∃ val, ns[m]? = some val := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have both : (ls.zip ns)[m]? = some (bytes t.1 (off+4*m) 4,val) := List.getElem?_zip_eq_some.mpr ⟨one.symm,hval⟩
  exact ⟨_,by rw [List.getElem?_map,both]; rfl⟩

omit h runs G v E in
/-- Which lane stores a byte, and where. -/
theorem store_of (st : StoreAt t.2 q off n) (lo : off ≤ j) (hi : j < off + n*4) :
    (q = 1347 ∧ 33280 ≤ j ∧ t.2.val%128 = (j-33280)/4) ∨
    ∃ s < 4, ∃ cl < 4, q = storePC s + cl ∧ strip s ≤ j ∧ j < strip s + 8192 ∧ t.2.val%128 = (j-512)%8192/64 := by
  rcases st with ⟨rfl,rfl,rfl⟩|⟨rfl,s,hs,cl,hc,rfl,rfl⟩
  · unfold scalar at lo hi; exact .inl ⟨rfl,by omega,by omega⟩
  have := cell_bound (t := t.2.val) hc
  unfold Traffic.vector at lo hi
  exact .inr ⟨s,hs,cl,hc,rfl,by unfold strip; omega,by unfold strip; omega,by omega⟩

theorem load_stage : ∀ vec : Bool, ∀ p ∈ loads, p ∉ meets ∧ ((visits vec).live p = true → vec = true ∧ 0 < stage vec p ∧ stage vec p < uses vec ∧
    stage vec 1347 = 0) := by decide

/-- A stored byte's writer is an epilogue thread. -/
theorem Whole.stores (w : Whole v) (hx : Stored v x t i q off n) : 4 ≤ t.2.val/32 := by
  obtain ⟨_,_,_,_,row,_⟩ := w.emits hx.live (by rw [hx.pc]; exact store_site hx.site)
  have := (outside hx.site).2
  exact role row (by simp) hx.pc this.1 this.2

theorem Fetched.epilogue (hx : Fetched v x t i) : 4 ≤ t.2.val/32 := by
  obtain ⟨_,_,ex⟩ := hx.ev
  obtain ⟨i',m,r,st,eq,_,row,hs,_⟩ := located_own v.index.atName ex
  cases eq
  have range : ∀ p ∈ loads, 1081 < p ∧ p < 1853 := by decide
  exact role row (by rintro rfl; simp at hs) rfl (range _ hx.pc).1 (range _ hx.pc).2

theorem Shipping.epilogue (hx : Shipping v x t i s) : 4 ≤ t.2.val/32 := by
  obtain ⟨_,_,_,_,ef,_⟩ := hx.ev
  obtain ⟨i',m,r,st,eq,_,row,hs,_⟩ := located_own v.index.atName ef
  cases eq
  have small := hx.small
  have range : 1081 < shipPC s ∧ shipPC s < 1853 := by clear * - small; interval_cases s <;> decide
  exact role row (by rintro rfl; simp at hs) hx.pc range.1 range.2

/-- A store's event is one element of its record. -/
theorem Whole.element (w : Whole v) (lt : i < (runs t).length) (st : StoreAt t.2 ((v.run t).st i).pc off n) :
    ∃ o, ∀ {z : E} {fp : List Loc} {val : Nat}, G.ev z = .own t (t,i) 0 (.acc ⟨fp,.write .weak val⟩) →
      ∃ m, v.name z = .own t i 0 m ∧ fp = bytes t.1 (o+4*m) 4 := by
  obtain ⟨o,_,st,_,row,len,cells⟩ := w.emits lt (store_site st)
  refine ⟨o,fun {z fp val} ez => ?_⟩
  obtain ⟨i',m,r,st',eq,pos,row',hs,hm⟩ := located_own v.index.atName ez
  cases eq
  cases row.symm.trans row'
  cases Option.some.inj hs
  obtain ⟨_,here⟩ := cells m (by rw [← len]; exact (List.getElem?_eq_some_iff.mp hm).1)
  exact ⟨m,pos,(Access.mk.inj (Ev.acc.inj (Option.some.inj (hm.symm.trans here)))).1⟩

/-- One record writes a byte once. -/
theorem Whole.one_write (w : Whole v) (hx : Stored v x t i q off n) (hy : Stored v y t i q' off' n')
    (ax : G.In x (octet t.1 j)) (ay : G.In y (octet t.1 j)) : x = y := by
  obtain ⟨o,cell⟩ := w.element hx.live (hx.pc ▸ hx.site)
  obtain ⟨_,_,ex⟩ := hx.ev
  obtain ⟨_,_,ey⟩ := hy.ev
  obtain ⟨m,nx,rfl⟩ := cell ex
  obtain ⟨m',ny,rfl⟩ := cell ey
  simp only [Exec.In,Exec.fp,ex,ey,Ev.fp] at ax ay
  have := (within ax).2
  have := (within ay).2
  obtain rfl : m = m' := by omega
  exact v.index.inj (nx.trans ny.symm)

theorem Whole.staged_race (w : Whole v) {home : Nat} (lo : 512 ≤ j) (hi : j < 33792) : ¬G.RaceAt (octet home j) := by
  rintro ⟨x,y,wx,my,nx,ny,ax,ay,_,atom,xy,yx,_⟩
  obtain ⟨t,i,q,off,n,rfl,l,r,sx⟩ := stored v wx nx ax lo hi
  have four := w.stores sx
  have upTo := v.index.part.events
  have tid (u : Thread ℓ) : u.2.val < 256 := u.2.isLt.trans_eq (Scheduler.threads h)
  obtain ⟨fx,vx,ex⟩ := sx.ev
  have px : G.proxy x = .generic := by simp [Exec.proxy,ex]
  have tx : G.tcgen05 x = false := by rw [Exec.tcgen05,ex]
  have quiet := not_hit v (t := t) (k := i) (by rw [sx.pc]; exact (outside sx.site).1)
  by_cases wy : G.Writes y
  · obtain ⟨t',i',q',off',n',same,l',r',sy⟩ := stored v wy ny ay lo hi
    have four' := w.stores sy
    obtain rfl : t' = t := by
      have : t'.2.val%128 = t.2.val%128 := by
        rcases store_of sx.site l r with ⟨_,g,e⟩|⟨s,hs,_,_,_,g,g',e⟩ <;>
          rcases store_of sy.site l' r' with ⟨_,g₂,e₂⟩|⟨s₂,hs₂,_,_,_,g₂,g₂',e₂⟩ <;>
          (try unfold strip at *) <;> omega
      have := tid t; have := tid t'
      exact Prod.ext (Fin.ext same) (Fin.ext (by omega))
    obtain ⟨fy,vy,ey⟩ := sy.ev
    have py : G.proxy y = .generic := by simp [Exec.proxy,ey]
    have ty : G.tcgen05 y = false := by rw [Exec.tcgen05,ey]
    rcases Nat.lt_trichotomy i i' with lt|rfl|gt
    · exact xy (v.admitted.base_cause (Exec.CausalPo.ordinary (upTo.order ex ey (.inl lt)) tx ty).base px py)
    · obtain rfl := w.one_write sx sy ax ay
      exact atom (.inl ⟨.inl ⟨_,_,_,_,_,_,_,ex,ex⟩,rfl,fun _ _ => ⟨fun _ => Iff.rfl,rfl⟩⟩)
    exact yx (v.admitted.base_cause (Exec.CausalPo.ordinary (upTo.order ey ex (.inl gt)) ty tx).base py px)
  have ry : G.Reads y := my.resolve_right wy
  by_cases thy : G.IsThread y
  · obtain ⟨t',i',same,big,fy⟩ := fetched v ry thy wy ay lo hi
    obtain ⟨fp,vy,ey⟩ := fy.ev
    have same : t.1 = t'.1 := Fin.ext same.symm
    have four' := fy.epilogue
    have py : G.proxy y = .generic := by simp [Exec.proxy,ey]
    have ty : G.tcgen05 y = false := by rw [Exec.tcgen05,ey]
    obtain ⟨_,pos,small,zero⟩ := (load_stage (vec ℓ) _ fy.pc).2 (w.turned fy.live).1
    obtain rfl : q = 1347 := by
      rcases store_of sx.site l r with ⟨e,_⟩|⟨s,hs,_,_,_,_,g,_⟩
      · exact e
      unfold strip at g; omega
    rcases Nat.lt_trichotomy (used runs t i) (used runs t' i') with lt|eq|gt
    · exact xy (v.admitted.base_cause (direct v four four' same ex ey quiet tx ty lt) px py)
    · have := (w.same_stage sx.live fy.live eq (by rw [sx.pc,zero]; omega) small).2
      rw [sx.pc,zero] at this
      omega
    exact yx (v.admitted.base_cause (direct v four' four same.symm ey ex
      (not_hit v (load_stage (vec ℓ) _ fy.pc).1) ty tx gt) py px)
  obtain ⟨t',i',s,same,l',r',sy⟩ := shipping v w.real w.team ry thy wy ay hi
  have same : t.1 = t'.1 := Fin.ext same.symm
  have four' := sy.epilogue
  obtain ⟨cl,hc,rfl⟩ : ∃ cl < 4, q = storePC s + cl := by
    have small := sy.small
    rcases store_of sx.site l r with ⟨_,g,_⟩|⟨s',hs,cl,hc,eq,g,g',_⟩ <;> unfold strip at *
    · omega
    obtain rfl : s' = s := by omega
    exact ⟨cl,hc,eq⟩
  have facts := sites_of (vec ℓ) s sy.small cl hc
  have below := (stages (vec ℓ) _ facts.1).1
  rcases Nat.lt_trichotomy (used runs t i) (used runs t' i') with lt|eq|gt
  · exact xy (w.before_copy sx sy same four four' hc rfl (fun l hl => by
      obtain ⟨o,cell⟩ := w.element sx.live (sx.pc ▸ sx.site)
      obtain ⟨m,_,rfl⟩ := cell ex
      simp only [Exec.In,Exec.fp,ex,Ev.fp] at hl
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
      exact ⟨_,rfl⟩) lt)
  · have := (w.same_stage sx.live sy.live eq (by rw [sx.pc,facts.2.1]; exact below) (by
      rw [sy.pc,facts.2.2.2.1]; have := sy.small; cases vec ℓ <;> simp [uses] <;> omega)).2
    rw [sx.pc,sy.pc,facts.2.1,facts.2.2.1,facts.2.2.2.1] at this
    omega
  exact yx (w.after_copy sy sx same.symm four' four hc rfl gt)

/-- The epilogue lane of a CTA by its number. -/
def seat (h : Host ℓ program a b c) (u : Fin ℓ.nctas) (l : Nat) (hl : l < 128) : Thread ℓ :=
  (u,⟨128+l,by rw [Scheduler.threads h]; omega⟩)

/-- An execution holds each store of a record. -/
theorem Whole.write (w : Whole v) (lt : i < (runs t).length) (st : StoreAt t.2 ((v.run t).st i).pc off n)
    (alone : ∀ off' n', StoreAt t.2 ((v.run t).st i).pc off' n' → off' = off ∧ n' = n) (lo : off ≤ j) (hi : j < off+n*4) :
    ∃ e, Stored v e t i ((v.run t).st i).pc off n ∧ G.In e (octet t.1 j) := by
  obtain ⟨o,n',st',at_,row,len,cells⟩ := w.emits lt (store_site st)
  obtain ⟨rfl,rfl⟩ := alone _ _ at_
  obtain ⟨val,here⟩ := cells ((j-o)/4) (by omega)
  obtain ⟨e,_,he⟩ := w.event (t := t) (i := i) (k := 0) (m := (j-o)/4) (ev := _) (by rw [ownAt,row]; exact here)
  refine ⟨e,⟨rfl,lt,st,_,_,he⟩,?_⟩
  simp only [Exec.In,Exec.fp,he,Ev.fp]
  exact List.mem_map.mpr ⟨(j-o)%4,List.mem_range.mpr (by omega),by simp only [octet]; congr 1; omega⟩

theorem scalar_only {t off n : Nat} (st : StoreAt t 1347 off n) : off = scalar t ∧ n = 1 := by
  rcases st with ⟨_,rfl,rfl⟩|⟨_,i,hi,j,hj,bad,_⟩
  · exact ⟨rfl,rfl⟩
  exfalso; interval_cases i <;> simp only [storePC] at bad <;> omega

theorem vector_only {t off n s cl : Nat} (hs : s < 4) (hc : cl < 4) (st : StoreAt t (storePC s + cl) off n) :
    off = Traffic.vector t s cl ∧ n = 4 := by
  rcases st with ⟨bad,_⟩|⟨rfl,i,hi,j,hj,eq,rfl⟩
  · exfalso; interval_cases s <;> simp only [storePC] at bad <;> omega
  obtain ⟨rfl,rfl⟩ : i = s ∧ j = cl := by
    interval_cases i <;> interval_cases s <;> simp only [storePC] at eq <;> omega
  exact ⟨rfl,rfl⟩

theorem opening : ∀ vec : Bool, vec = true → ∀ p ∈ meets, stage vec p = 0 → p = 1347+3 := by decide

theorem cell_cell (t c : Nat) : cell t (cell t c) = c := Nat.xor_xor_cancel_right c _

/-- What a thread's load or a copy reads was stored in the same visit. -/
theorem Whole.staged_fed (w : Whole v) {home : Nat} (lo : 512 ≤ j) (hi : j < 33792) (rf : G.rf x (octet home j) y) :
    G.wv x ≠ .leftover := by
  obtain ⟨wx,ry,ax,ay⟩ := v.admitted.wf.rf_wf _ _ _ rf
  by_cases nx : G.IsInit x
  swap
  · obtain ⟨t,i,q,off,n,_,_,_,sx⟩ := stored v wx nx ax lo hi
    obtain ⟨_,_,ex⟩ := sx.ev
    simp [Exec.wv,Exec.acc?,ex,Op.mapR]
  exfalso
  have ny : ¬G.IsInit y := by rintro ⟨_,_,ey⟩; simp [Exec.Reads,Exec.acc?,ey] at ry
  have wy : ¬G.Writes y := by
    intro wy
    obtain ⟨t,i,q,off,n,_,_,_,sy⟩ := stored v wy ny ay lo hi
    obtain ⟨_,_,ey⟩ := sy.ev
    simp [Exec.Reads,Exec.acc?,ey,Op.mapR,Op.reads] at ry
  have wrote {e} {t : Thread ℓ} {i q off n : Nat} (se : Stored v e t i q off n) : G.Writes e ∧ ¬G.IsInit e ∧ e ≠ y := by
    obtain ⟨_,_,ee⟩ := se.ev
    have we : G.Writes e := by simp [Exec.Writes,Exec.acc?,ee,Op.mapR,Op.writes]
    exact ⟨we,(by rintro ⟨_,_,bad⟩; rw [ee] at bad; cases bad),fun eq => wy (eq ▸ we)⟩
  by_cases thy : G.IsThread y
  · obtain ⟨t,i,rfl,big,fy⟩ := fetched v ry thy wy ay lo hi
    obtain ⟨fp,vy,ey⟩ := fy.ev
    obtain ⟨yes,pos,small,zero⟩ := (load_stage (vec ℓ) _ fy.pc).2 (w.turned fy.live).1
    let t' := seat h t.1 ((j-33280)/4) (by omega)
    have four' : 4 ≤ t'.2.val/32 := by change 4 ≤ (128+(j-33280)/4)/32; omega
    have count := (w.turned fy.live).2
    obtain ⟨_,_,k,hit,eq,_⟩ := partner (v := v) (t := t') (m := uses (vec ℓ) * laps v t i) four' fy.epilogue rfl ey (by omega)
    obtain ⟨lk,meet⟩ := meeting v hit
    have pc := opening (vec ℓ) yes _ meet (level (m' := laps v t i) (q := 0) ((w.turned lk).2.symm.trans eq)
      (stages (vec ℓ) _ meet).1 (by omega)).2
    obtain ⟨three,down⟩ := (v.run t').descend (by rw [v.start]; rfl) (w.real t') (List.all_eq_true.mp pieces (1347,3) (by decide)) lk pc (m := 3) le_rfl
    have site : StoreAt t'.2 ((v.run t').st (k-3)).pc (scalar t'.2) 1 := .inl ⟨down,rfl,rfl⟩
    have lane : t'.2.val%128 = (j-33280)/4 := by change (128+(j-33280)/4)%128 = _; omega
    obtain ⟨e,se,ae⟩ := w.write (j := j) (by omega) site (fun off' n' st => scalar_only (by rwa [down] at st))
      (by unfold scalar; omega) (by unfold scalar; omega)
    obtain ⟨_,_,ee⟩ := se.ev
    obtain ⟨we,ne,ney⟩ := wrote se
    have before := used_mono (runs := runs) (t := t') (show k-3 ≤ k by omega)
    refine v.admitted.no_read_init rf (by rintro ⟨_,_,_,_,_,bad⟩; rw [ey] at bad; cases bad) nx we ae ne ney
      (v.admitted.base_cause (direct v four' fy.epilogue rfl ee ey
        (not_hit v (by rw [down]; decide)) (by rw [Exec.tcgen05,ee]) (by rw [Exec.tcgen05,ey]) (by omega))
        (by simp [Exec.proxy,ee]) (by simp [Exec.proxy,ey]))
  obtain ⟨t,i,s,rfl,l,r,sy⟩ := shipping v w.real w.team ry thy wy ay hi
  obtain ⟨f,ls,val,ey,ef,_⟩ := sy.ev
  let t' := seat h t.1 ((j-512)%8192/64) (by omega)
  have lane : t'.2.val%128 = (j-512)%8192/64 := by change (128+(j-512)%8192/64)%128 = _; omega
  have four' : 4 ≤ t'.2.val/32 := by change 4 ≤ (128+(j-512)%8192/64)/32; omega
  have hc : cell t'.2 ((j-512)%64/16) < 4 := cell_bound (by omega)
  have facts := sites_of (vec ℓ) s sy.small _ hc
  have count := (w.turned sy.live).2
  rw [sy.pc,facts.2.2.2.1] at count
  obtain ⟨_,_,k,hit,eq,_⟩ := partner (v := v) (t := t') (m := used runs t i - 1) four' sy.epilogue rfl ef (by omega)
  obtain ⟨lk,meet⟩ := meeting v hit
  have st := (level (m' := laps v t i) (q := 2*s+(vec ℓ).toNat) ((w.turned lk).2.symm.trans (eq.trans (by omega)))
    (stages (vec ℓ) _ meet).1 (facts.2.2.1 ▸ (stages (vec ℓ) _ facts.1).1)).2
  obtain ⟨seven,down⟩ := w.close hit sy.small st (by
    intro no bad
    have := (w.turned lk).1
    rw [bad,no] at this
    revert this; decide)
  generalize hcl : cell t'.2 ((j-512)%64/16) = cl at hc facts
  have at_ := down (7-cl) (by omega)
  rw [show storePC s + 7 - (7-cl) = storePC s + cl by omega] at at_
  have cover : Traffic.vector t'.2 s cl ≤ j ∧ j < Traffic.vector t'.2 s cl + 4*4 := by
    unfold Traffic.vector
    rw [← hcl,cell_cell,lane]
    unfold strip at l r
    omega
  obtain ⟨e,se,ae⟩ := w.write (t := t') (j := j) (i := k-(7-cl)) (by omega)
    (by rw [at_]; exact .inr ⟨rfl,s,sy.small,cl,hc,rfl,rfl⟩) (fun off' n' st => vector_only sy.small hc (by rwa [at_] at st)) cover.1 cover.2
  obtain ⟨_,_,ee⟩ := se.ev
  obtain ⟨we,ne,ney⟩ := wrote se
  have before := used_mono (runs := runs) (t := t') (show k-(7-cl) ≤ k by omega)
  refine v.admitted.no_read_init rf (by rintro ⟨_,_,_,_,_,bad⟩; rw [ey] at bad; cases bad) nx we ae ne ney
    (w.before_copy se sy rfl four' sy.epilogue hc at_ (fun l hl => ?_) (by omega))
  obtain ⟨o,part⟩ := w.element se.live (se.pc ▸ se.site)
  obtain ⟨m,_,rfl⟩ := part ee
  simp only [Exec.In,Exec.fp,ee,Ev.fp] at hl
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
  exact ⟨_,rfl⟩

/-- **The staging strips and the scale row are settled**, in any CTA. -/
theorem Whole.staged (w : Whole v) (home : Nat) (lo : 512 ≤ j) (hi : j < 33792) : Settled G (octet home j) :=
  ⟨w.staged_race lo hi,fun rf _ => w.staged_fed lo hi rf⟩

end

/-- The view of an execution of whole runs. -/
theorem whole {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {runs : Thread ℓ → List (StepOut Loc)}
    (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) : ∃ v : View h runs G, Whole v := by
  obtain ⟨name,index,all⟩ := Index.full hx
  choose tape _ using fun t => Flow.of_run (hr.1 t).choose_spec
  obtain ⟨v,names,states⟩ := View.actual h index all.units ad hr tape
  exact ⟨v,by rw [names]; exact all,fun t i r row => by rw [states]; exact (tape t).step row,hr.2.2⟩

/-- `Sound.settled` on the epilogue's shared bytes. -/
theorem settled_staging {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {runs : Thread ℓ → List (StepOut Loc)}
    (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) (home j : Nat) (lo : 512 ≤ j) (hi : j < 33792) :
    Settled G (octet home j) := by
  obtain ⟨v,w⟩ := whole h hr hx ad
  exact w.staged home lo hi

end Lachesis.Gemm.Output
