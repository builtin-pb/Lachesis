import Proofs.Snapshot.Fp8Cast.Gates
import Proofs.Snapshot.Fp8Cast.Pipeline.Cells
import Proofs.Snapshot.Fp8Cast.Pipeline.Copies

/-! # The turns of the shared bytes

A byte of `in_sh` is written by the copy of stage `q`, read by one thread, then written by the copy of stage `q + 2`;
a byte of `out_sh` is stored by one thread, read by the copy out of stage `q`, then stored for stage `q + 2`. Each turn
is over before the next: a copy's at the wait that reports it, a thread's at the bar behind its proxy fence. -/

namespace Lachesis.Cast
open Front Flow Pipeline Exec Protocol

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}

/-- An execution of all the runs' records, of a launch that casts. -/
structure Play (h : Host ℓ) (inputs : Warp.Inputs ℓ program runs) (tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t))
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc) : Prop extends Scene h inputs tape G name where
  whole : (story h inputs tape).Whole G name
  cov : ∀ n, ((ℓ.prog program).evAt runs n).isSome → ∃ e, name e = n
  nc : ∀ e, ¬G.IsNc e

/-! ## Lines in order -/

theorem stage_lines : ∀ q < 4, 35 < fillLine q ∧ awaitLine q < guardLine q ∧ guardLine q < meetLine q ∧ meetLine q < shipLine q ∧
    fillLine q < awaitLine q ∧ meetLine q ≤ 1043 := by decide
theorem fetch_lines : ∀ q < 4, ∀ i < 32, awaitLine q < fetch q i ∧ fetch q i < guardLine q := by decide
theorem keep_lines : ∀ q < 4, ∀ i < 32, awaitLine q < keep q i ∧ keep q i < guardLine q := by decide
theorem meet_mem (am : Bool) : ∀ q < 4, meetLine q ∈ bars am := by cases am <;> decide
/-- Two stages of one half are two apart, and the bars between them. -/
theorem half_lines : ∀ q < 2, meetLine q < fillLine (q+2) ∧ shipLine q < shipLine (q+1) ∧ shipLine (q+1) + 2 < [556,810].getD q 0 ∧
    [556,810].getD q 0 < awaitLine (q+2) := by decide
theorem half_mem (am : Bool) : ∀ q < 2, [556,810].getD q 0 ∈ bars am := by cases am <;> decide

theorem two_apart {q q' : Nat} (hq : q < 4) (hq' : q' < 4) (half : q % 2 = q' % 2) (lt : q < q') : q < 2 ∧ q' = q + 2 := by omega

/-! ## Where the events are -/

section Places
variable {e f : E} {fp : List Loc}

theorem Scene.space {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)}
    (sc : Scene h inputs tape G name) {u a k : Nat} (hi : 1024 ≤ a ∧ a + k ≤ 25648) : ∀ l ∈ shs u a k, G.space l = .shared ∧ G.home l = u := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  have := List.mem_range.mp hj
  obtain ⟨_,_,h⟩ := sh_form (u := u) (a := a+j) (by omega)
  rw [sc.part.space,sc.part.home,h]
  exact ⟨rfl,rfl⟩

/-- A copy's access of one block's shared memory is performed there. -/
theorem unit_cta {op : Op E .unit} (he : G.ev e = .unit f ⟨fp,op⟩) {t s k x} (hf : G.ev f = .own t s k x) (ne : fp ≠ [])
    {c : Nat} (all : ∀ l ∈ fp, G.space l = .shared ∧ G.home l = c) : G.ctaOf e = c := by
  have ht : G.thOf e = some t := by simp [Exec.thOf,he,hf]
  simp only [Exec.ctaOf,he,ht]
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ ne
  cases hx : fp.find? (G.space · = .shared) with
  | none => exact absurd (List.find?_eq_none.mp hx l hl) (by simp [(all l hl).1])
  | some x => rw [Option.map_some,Option.getD_some]; exact (all x (List.mem_of_find?_eq_some hx)).2

/-- A block's `fence.proxy.async.shared::cta` is a proxy fence of the copies its threads issue on its shared memory. -/
theorem guards {g : E} {c : Nat} {t t' : Thread ℓ} {s s' k k'} {x : Ev Loc} {op : Op E .unit} (hg : G.ev g = .own t s k (.fence (.proxy (.sp .shared))))
    (cg : G.ctaOf g = c) (hf : G.ev f = .own t' s' k' x) (cf : G.ctaOf f = c) (he : G.ev e = .unit f ⟨fp,op⟩) (px : G.proxy e = .async)
    (all : ∀ l ∈ fp, G.space l = .shared ∧ G.home l = c) : G.ProxyFence g g e := by
  refine ⟨?_,?_⟩
  · have : G.originCta e = G.ctaOf f := by simp [Exec.originCta,Exec.ctaOf,Exec.thOf,he,hf]
    simp [cg,this,cf]
  · rw [hg]
    refine ⟨rfl,px,fun l hl => ?_⟩
    have at_ := all l (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl)
    exact ⟨at_.1,fun _ => by rw [cg,at_.2]⟩

end Places

variable {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)}

namespace Play
variable (pl : Play h inputs tape G name) {u : Fin ℓ.nctas} {τ τ' : Fin ℓ.nthreads} {p q k : Nat} {x : Ev Loc} {e f y : E}
include pl

/-- What a thread did below a line, or another of its block below a bar under it. -/
theorem ran {a : Act Term} (o : (story h inputs tape).Own G name (u,τ) p k x e) (mem : (q,a) ∈ (story h inputs tape).w (u,τ'))
    (sep : Story.Sooner (meetsAt ℓ) (u,τ') (u,τ) q p) : ∃ i r, (story h inputs tape).Row (u,τ') i q a r := by
  rcases sep with ⟨eq,lt⟩|⟨β,hβ,lt,gt⟩
  · cases eq
    obtain ⟨_,_,_,_,row,-,-,-⟩ := o
    obtain ⟨j,-,r,row⟩ := row.ran mem lt
    exact ⟨j,r,row⟩
  · obtain ⟨_,_,_,_,bar,-,-,-⟩ := (pl.meets u).reached pl.part (pl.keeps _) pl.ad (t := (u,τ')) o rfl rfl hβ gt
    obtain ⟨j,-,r,row⟩ := bar.ran mem lt
    exact ⟨j,r,row⟩

/-- The event at a place of a line that ran. -/
theorem event {t} {i j : Nat} {r : StepOut Loc} {a : Act Term} (row : (story h inputs tape).Row t i p a r) (hx : (r.own[k]?).bind (·[j]?) = some x) :
    ∃ e, (story h inputs tape).Own G name t p k x e := by
  obtain ⟨e,hn⟩ := pl.cov (.own t i k j) (by simp only [Prog.evAt,ownAt,row.row,Option.bind_some,hx]; rfl)
  exact ⟨e,row.own pl.part hx hn⟩

/-- A thread past stage `q`'s wait did wait. -/
theorem waited (hq : q < 4) (o : (story h inputs tape).Own G name (u,τ) p k x e) (lt : awaitLine q < p) :
    ∃ v y, (story h inputs tape).Own G name (u,τ) (awaitLine q) 1 (.acc ⟨gate u q,.read (.strong .acquire .cta) (.wait (.parity false)) v⟩) y := by
  obtain ⟨i,r,row⟩ := pl.ran o (has_await (pl.go (u,τ)) hq) (.inl ⟨rfl,lt⟩)
  obtain ⟨fp,v,w,hb,rfl⟩ := row.record
  obtain ⟨y,o⟩ := pl.event row (k := 1) (j := 0) rfl
  obtain rfl := h.bytes_shared hb (by change 25600 + 8*q + 8 ≤ _; omega)
  exact ⟨w,y,o⟩

/-- A copy's report reaches every wait that returned. -/
theorem signal_path (hq : q < 4) {s : E} (hs : Pays (story h inputs tape) G name u q none s) (ask : Asks (story h inputs tape) G name u q y) :
    G.BasePath s y := by
  classical
  obtain ⟨τ',v,oy⟩ := ask
  have aw := stage_lines q hq
  obtain ⟨s',hs',path⟩ := (pl.paid hq pl.whole pl.cov oy (by omega)).1 y ⟨τ',v,oy⟩ none
  obtain rfl := pl.pays_eq hq hs hs'
  obtain ⟨τ₀,f,w,-,o,hs⟩ := hs
  obtain ⟨_,hf⟩ := Own.ev o
  obtain ⟨i,hy⟩ := Own.ev oy
  have some_ : gate u q ≠ [] := by simp [gate,shs]
  have cs : G.ctaOf s = u.val := unit_cta hs hf some_ (pl.space (by omega))
  have cy : G.ctaOf y = u.val := oy.cta pl.part
  have ms : G.MorallyStrong s y := .of_strong (by simp [Exec.strong,Exec.scope?,Exec.acc?,hs,Access.signal,Op.scope?])
    (by simp [Exec.strong,Exec.scope?,Exec.acc?,hy,Op.mapR,Op.scope?]) (cs.trans cy.symm)
    ((show G.proxy s = .generic by simp [Exec.proxy,hs,Access.signal,Op.operand?,Op.obj,Upd.obj]).trans (proxy_own hy).symm)
    (by simp [Exec.fp,hs,hy,Ev.fp,Access.signal])
  have wr : G.Writes s := by simp [Exec.Writes,Exec.acc?,hs,Access.signal,Op.writes]
  have sync : G.Sync s y := LemSync.handoff_sync wr (by simp [Exec.rel,Exec.acc?,hs,Access.signal,Op.rel]) hy
    (by simp [Exec.acq,Exec.acc?,hy,Op.mapR,Op.acq]) (path.observes ms) ms
  exact sync.base (LemSync.not_restrictedFence_of_writes wr) (not_restrictedFence_acc hy)

/-- **Stage `q`'s copy is over at every wait for it.** -/
theorem reported (hq : q < 4) (lead : τ.val = 0) (of_ : (story h inputs tape).Own G name (u,τ) (fillLine q) 0 (.issue .bulkMb) f)
    {b : Access Loc E .unit} (he : G.ev e = .unit f b) (data : b.op.obj = false) (ask : Asks (story h inputs tape) G name u q y) :
    G.IsBulk e ∧ ∃ s, G.CompletedBy e s ∧ (∀ t r k n, G.ev s ≠ .own t r k (.asyncWait (.groupRead n))) ∧ G.BasePath s y := by
  classical
  obtain ⟨τ',v,oy⟩ := id ask
  have aw := stage_lines q hq
  obtain ⟨s,hs,-⟩ := (pl.paid hq pl.whole pl.cov oy (by omega)).1 y ask none
  have path := pl.signal_path hq hs ask
  obtain ⟨τ₀,f',w,z,o,hs⟩ := hs
  obtain rfl := Fin.ext (z.trans lead.symm)
  obtain rfl := (o.eq pl.part of_ (by simp [Ev.fp])).1
  obtain ⟨_,hf⟩ := Own.ev o
  obtain ⟨bulk,over⟩ := Copy.unit_completes hf rfl he data hs rfl
  exact ⟨bulk,s,over,fun _ _ _ _ e => (by rw [hs] at e; cases e),path⟩

omit pl in
/-- A copy's accesses are asynchronous. -/
theorem _root_.Lachesis.Cast.async {t s k c} (hf : G.ev f = .own t s k (.issue c)) (hc : c.asyncProxy = true) {fp : List Loc} {op : Op E .unit}
    (he : G.ev e = .unit f ⟨fp,op⟩) (data : op.obj = false) (far : ∀ l ∈ fp, G.space l ≠ .tmem)
    (hm : ∀ b ok, op.operand? ≠ some (.map b ok) := by simp [Op.operand?]) : G.proxy e = .async :=
  proxy_async he data (by simp [Exec.asyncOp,hf]) hc far hm

omit pl in
theorem _root_.Lachesis.Cast.Scene.far (sc : Scene h inputs tape G name) {u a k : Nat} (hi : 1024 ≤ a ∧ a + k ≤ 25648) :
    ∀ l ∈ shs u a k, G.space l ≠ .tmem := fun l hl e => by rw [(sc.space hi l hl).1] at e; cases e

variable {i : Nat}

/-- **The bytes copied in reach every line past a wait for them.** -/
theorem fill_own (hq : q < 4) (lead : τ.val = 0) (of_ : (story h inputs tape).Own G name (u,τ) (fillLine q) 0 (.issue .bulkMb) f)
    {a n : Nat} (hi : 1024 ≤ a ∧ a + n ≤ 25648) {r : E} (he : G.ev e = .unit f ⟨shs u a n,.copy r⟩)
    (oy : (story h inputs tape).Own G name (u,τ') p k x y) (lt : awaitLine q < p) : G.Cause e y := by
  obtain ⟨v,w,ow⟩ := pl.waited hq oy lt
  obtain ⟨bulk,s,over,whole,path⟩ := pl.reported hq lead of_ he rfl ⟨τ',v,ow⟩
  obtain ⟨_,hf⟩ := Own.ev of_
  obtain ⟨_,hy⟩ := Own.ev oy
  exact landed bulk (async hf rfl he rfl (pl.far hi)) over whole (path.trans (pl.path ow oy rfl (.inl ⟨rfl,lt⟩))) (proxy_own hy)

/-- … and every later copy into them. -/
theorem fill_fill {q' : Nat} (hq : q < 4) (lead : τ.val = 0) (of_ : (story h inputs tape).Own G name (u,τ) (fillLine q) 0 (.issue .bulkMb) f)
    {a n a' n' : Nat} (hi : 1024 ≤ a ∧ a + n ≤ 25648) (hi' : 1024 ≤ a' ∧ a' + n' ≤ 25648) (n0 : 0 < n) (n0' : 0 < n')
    {r r' f' : E} (he : G.ev e = .unit f ⟨shs u a n,.copy r⟩)
    (of' : (story h inputs tape).Own G name (u,τ') (fillLine q') 0 (.issue .bulkMb) f') (hy : G.ev y = .unit f' ⟨shs u a' n',.copy r'⟩)
    (lt : awaitLine q < fillLine q') (ne : e ≠ y) : G.Cause e y := by
  obtain ⟨v,w,ow⟩ := pl.waited hq of' lt
  obtain ⟨bulk,s,over,-,path⟩ := pl.reported hq lead of_ he rfl ⟨τ',v,ow⟩
  obtain ⟨_,hf⟩ := Own.ev of_
  obtain ⟨_,hf'⟩ := Own.ev of'
  have some_ {a n : Nat} (h : 0 < n) : shs u a n ≠ [] := by simp [shs]; omega
  exact Exec.follows (async hf rfl he rfl (pl.far hi)) (async hf' rfl hy rfl (pl.far hi')) over
    (path.trans (pl.path ow of' rfl (.inl ⟨rfl,lt⟩))) ⟨(Exec.obj_unit hy).trans rfl,by simp [Exec.issueOf,hy]⟩ ne
    ((unit_cta he hf (some_ n0) (pl.space hi)).trans (unit_cta hy hf' (some_ n0') (pl.space hi')).symm)

/-- **A thread's access of its block's shared memory comes before the copies started past the stage's bar**: the thread's
proxy fence lies between. -/
theorem own_unit (hq : q < 4) {c : AsyncOp} {fp : List Loc} {op : Op Empty .thread} (ox : (story h inputs tape).Own G name (u,τ) p k (.acc ⟨fp,op⟩) e)
    (lt : p < guardLine q)
    (of_ : (story h inputs tape).Own G name (u,τ') i 0 (.issue c) f) (gt : meetLine q < i) (hc : c.asyncProxy = true)
    {fp' : List Loc} {op' : Op E .unit} (hy : G.ev y = .unit f ⟨fp',op'⟩) (data : op'.obj = false)
    (there : ∀ l ∈ fp', G.space l = .shared ∧ G.home l = u.val) (hm : ∀ b ok, op'.operand? ≠ some (.map b ok) := by simp [Op.operand?]) :
    G.Cause e y := by
  have st := stage_lines q hq
  have mem := meet_mem (amax ℓ != 0) q hq
  obtain ⟨j,r,row⟩ := pl.ran of_ (has_guard (pl.go (u,τ)) hq) (.inr ⟨_,mem,st.2.2.1,gt⟩)
  obtain rfl := row.record
  obtain ⟨g,og⟩ := pl.event row (k := 0) (j := 0) rfl
  obtain ⟨_,he⟩ := Own.ev ox
  obtain ⟨_,hg⟩ := Own.ev og
  obtain ⟨_,hf⟩ := Own.ev of_
  exact fenced (proxy_own he) (guards (c := u.val) hg (og.cta pl.part) hf (of_.cta pl.part) hy (async hf hc hy data (fun l hl e => by
    rw [(there l hl).1] at e; cases e) hm) there) (pl.path ox og rfl (.inl ⟨rfl,lt⟩)) (pl.path og of_ rfl (.inr ⟨_,mem,st.2.2.1,gt⟩))
    ⟨(Exec.obj_unit hy).trans data,by simp [Exec.issueOf,hy]⟩

/-- **The bytes copied out are read before their half is stored to again**: the copy is reported once the next one's group
is committed, and the thread's proxy fence follows. -/
theorem ship_own (hq : q < 2) (lead : τ.val = 0) (of_ : (story h inputs tape).Own G name (u,τ) (shipLine q) 0 (.issue .bulkGroup) f)
    {a n : Nat} (hi : 1024 ≤ a ∧ a + n ≤ 25648) {v : Val} (he : G.ev e = .unit f ⟨shs u a n,.read .weak (.feed .src) v⟩)
    (oy : (story h inputs tape).Own G name (u,τ') p k x y) (lt : awaitLine (q+2) < p) : G.Cause e y := by
  have hl := half_lines q hq
  have mem := half_mem (amax ℓ != 0) q hq
  have lk := Scene.lead_kind (tape := tape) (t := (u,τ)) lead
  have sep {z : Nat} (hz : z ≤ shipLine (q+1) + 2) : Story.Sooner (meetsAt ℓ) (u,τ) (u,τ') z p := .inr ⟨_,mem,by omega,by omega⟩
  classical
  obtain ⟨_,_,r1⟩ := pl.ran oy (has_ship (pl.go (u,τ)) (q := q) (by omega) lk).2.1 (sep (by omega))
  obtain ⟨_,_,r2⟩ := pl.ran oy (has_ship (pl.go (u,τ)) (q := q+1) (by omega) lk).2.1 (sep (by omega))
  obtain ⟨_,_,r3⟩ := pl.ran oy (has_ship (pl.go (u,τ)) (q := q+1) (by omega) lk).2.2 (sep (by omega))
  obtain rfl := r1.record; obtain rfl := r2.record; obtain rfl := r3.record
  obtain ⟨c1,o1⟩ := pl.event r1 (k := 0) (j := 0) rfl
  obtain ⟨c2,o2⟩ := pl.event r2 (k := 0) (j := 0) rfl
  obtain ⟨s,o3⟩ := pl.event r3 (k := 0) (j := 0) rfl
  obtain ⟨_,hf⟩ := Own.ev of_
  obtain ⟨_,h1⟩ := Own.ev o1
  obtain ⟨_,h2⟩ := Own.ev o2
  obtain ⟨_,h3⟩ := Own.ev o3
  obtain ⟨_,hy⟩ := Own.ev oy
  have over : G.CompletedBy e s := ⟨Exec.obj_unit he,.inr ⟨f,.bulkGroup,⟨by simp [Exec.issueOf,he],by simp [Exec.asyncOp,hf]⟩,by
    simp only [Exec.TrackedByArm,h3]
    exact ⟨by trivial,⟨c1,of_.po pl.part o1 (.inl (by omega)),⟨_,_,_,h1⟩,c2,o1.po pl.part o2 (.inl (by omega)),⟨_,_,_,h2⟩,
      o2.po pl.part o3 (.inl (by omega))⟩,by simp [Exec.operand?,Exec.acc?,he,Op.operand?]⟩⟩⟩
  -- the storing thread's fence
  have sl := (by decide : ∀ q < 2, [556,810].getD q 0 < [570,811].getD q 0 ∧ [570,811].getD q 0 < awaitLine (q+2)) q hq
  obtain ⟨_,_,r4⟩ := pl.ran oy (has_shield (pl.go (u,τ')) (q := q) hq) (.inl ⟨rfl,by omega⟩)
  obtain rfl := r4.record
  obtain ⟨g,o4⟩ := pl.event r4 (k := 0) (j := 0) rfl
  obtain ⟨_,h4⟩ := Own.ev o4
  exact shielded (proxy_own hy) over (pl.path o3 o4 rfl (.inr ⟨_,mem,by omega,by omega⟩))
    (guards (c := u.val) h4 (o4.cta pl.part) hf (of_.cta pl.part) he (async hf rfl he rfl (pl.far hi)) (pl.space hi)) (pl.path o4 oy rfl (.inl ⟨rfl,by omega⟩))

end Play
end Lachesis.Cast
