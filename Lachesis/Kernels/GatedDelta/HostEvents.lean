import Kernels.GatedDelta.HostWalk
import Proofs.Kit.Events

/-! # Events of a single transfer

At a cut there need be no event for a later access. The descriptor
at position zero does not depend on any of these events. The copy
itself names an event, so when it is present its source read is too.
-/

namespace Lachesis.GatedDelta.Walk
open Front

variable {E : Type} {k : KLaunch} {d : KDecoded}
  {X : Exec (ids (Thread k) Nat Nat Loc) E}
  {runs : Thread k → List Rec} {p : Thread k} {n : Nat}
  {x : Told} {a : Nat} {lm ls ld lf : List Loc} {lb : Option (List Loc)} {len : Nat}
  {issuer e : E} {b : Access Loc E .unit} {op : AsyncOp}
  {name : E → Name (Thread k) Loc}
  (hn : ∀ e, (k.prog d).evAt runs (name e) = some ((X.ev e).mapE name))

theorem read_named {u : Use .unit} {l : List Loc} {v : Val}
    (h : (⟨b.fp,b.op.mapR name⟩ : Access Loc _ .unit) = ⟨l,.read .weak u v⟩) :
    b = ⟨l,.read .weak u v⟩ := by
  obtain ⟨fp,op⟩ := b
  cases op <;> simp [Op.mapR] at h ⊢; exact h

private theorem copy_named {l : List Loc} {nm : Name (Thread k) Loc}
    (h : (⟨b.fp,b.op.mapR name⟩ : Access Loc _ .unit) = ⟨l,.copy nm⟩) :
    ∃ r, b = ⟨l,.copy r⟩ ∧ name r = nm := by
  obtain ⟨fp,op⟩ := b
  cases op <;> simp [Op.mapR] at h ⊢; exact h

theorem write_named {l : List Loc}
    (h : (⟨b.fp,b.op.mapR name⟩ : Access Loc _ .unit) = ⟨l,.write .weak 0⟩) :
    b = ⟨l,.write .weak 0⟩ := by
  obtain ⟨fp,op⟩ := b
  cases op <;> simp [Op.mapR] at h ⊢; exact h

theorem signal_named {l : List Loc} {v : Val} {u : Upd}
    (h : (⟨b.fp,b.op.mapR name⟩ : Access Loc _ .unit) = .signal l u v) :
    b = .signal l u v := by
  obtain ⟨fp,op⟩ := b
  cases op <;> simp [Access.signal,Op.mapR] at h ⊢; exact h

include hn

theorem seen_unit {r : Rec} {us : List (Access Loc Nat .unit)}
    (hr : (runs p)[n]? = some r) (hu : r.unit = [us])
    (hi : X.ev issuer = .own p (p,n) 0 (.issue op)) (he : X.ev e = .unit issuer b) :
    ∃ j v, us[j]? = some v ∧ name e = .unit p n 0 j ∧
      (⟨b.fp,b.op.mapR name⟩ : Access Loc _ .unit) = ⟨v.fp,v.op.mapR (.unit p n 0)⟩ := by
  obtain ⟨t,n',u,j,r',v,he',hr',hv,hi',eq⟩ := Prog.unit_name hn he
  obtain ⟨m,y,hm,hy,-⟩ := Prog.own_name hn hi
  obtain rfl := (Prod.mk.inj hm).2
  rw [hy] at hi'
  cases hi'
  rw [hr] at hr'; cases hr'
  rw [hu] at hv
  cases u with
  | zero => exact ⟨j,v,hv,he',eq⟩
  | succ u => simp at hv

theorem descriptor_at {r : Rec} (hr : (runs p)[n]? = some r)
    (hs : starts a lm x op r) (he : name e = .unit p n 0 0) :
    ∃ i, X.ev i = .own p (p,n) 0 (.issue op) ∧
      X.ev e = .unit i ⟨lm,.read .weak (.feed (.map a)) (x.unit 0 0)⟩ := by
  obtain ⟨⟨tail,hu⟩,rest,ho,-⟩ := hs
  obtain ⟨i,b,hev,hni,eq⟩ := Prog.unit_ev hn he hr
    (b0 := descriptor a lm x) (by rw [hu]; rfl)
  refine ⟨i, Prog.ev_own hn hni (by rw [ownAt,hr,Option.bind_some,ho]; rfl), ?_⟩
  rw [hev, read_named (u := .feed (.map a)) (l := lm) (v := x.unit 0 0) eq]

private theorem source_at (hr : (runs p)[n]? = some (transferred a lm ls ld lf lb len x))
    {r : E} (hnr : name r = .unit p n 0 1) :
    ∃ i, X.ev r = .unit i ⟨ls,.read .weak (.feed .src) (x.unit 0 1)⟩ ∧
      name i = .own p n 0 0 := by
  obtain ⟨i,b,hev,hni,eq⟩ := Prog.unit_ev hn hnr hr
    (b0 := ⟨ls,.read .weak (.feed .src) (x.unit 0 1)⟩) rfl
  exact ⟨i, by rw [hev,read_named (u := .feed .src) (l := ls) (v := x.unit 0 1) eq], hni⟩

private theorem issuer_at (hr : (runs p)[n]? = some (transferred a lm ls ld lf lb len x))
    (hi : X.ev issuer = .own p (p,n) 0 (.issue op)) : name issuer = .own p n 0 0 := by
  obtain ⟨n',j,eq,hni,ho⟩ := Prog.own_name hn hi
  cases eq
  rw [ownAt,hr,Option.bind_some] at ho
  cases j with
  | zero => exact hni
  | succ j => simp [transferred] at ho

theorem copy_at (hr : (runs p)[n]? = some (transferred a lm ls ld lf lb len x))
    (inj : Function.Injective name) (he : name e = .unit p n 0 2) :
    ∃ i r, name i = .own p n 0 0 ∧ name r = .unit p n 0 1 ∧
      X.ev e = .unit i ⟨ld,.copy r⟩ ∧ X.ev r = .unit i ⟨ls,.read .weak (.feed .src) (x.unit 0 1)⟩ := by
  obtain ⟨i,b,hev,hni,eq⟩ := Prog.unit_ev hn he hr (b0 := ⟨ld,.copy 1⟩) rfl
  obtain ⟨r,rfl,hnr⟩ := copy_named (nm := .unit p n 0 1) (l := ld) eq
  obtain ⟨j,hj,hj'⟩ := source_at hn hr hnr
  obtain rfl := inj (hni.trans hj'.symm)
  exact ⟨i,r,hni,hnr,hev,hj⟩

omit hn in
theorem transfer_starts : starts a lm x (if lb.isSome then .bulkMb else .bulkGroup)
    (transferred a lm ls ld lf lb len x) :=
  ⟨⟨_,rfl⟩,[],rfl,by simp⟩

omit hn in
theorem transfer_events (hx : (k.prog d).Executes runs X)
    (hr : (runs p)[n]? = some (transferred a lm ls ld lf lb len x)) :
    ∃ w i r f, X.ev i = .own p (p,n) 0 (.issue (if lb.isSome then .bulkMb else .bulkGroup)) ∧
      X.ev f = .unit i ⟨lm,.read .weak (.feed (.map a)) (x.unit 0 0)⟩ ∧
      X.ev w = .unit i ⟨ld,.copy r⟩ ∧ X.ev r = .unit i ⟨ls,.read .weak (.feed .src) (x.unit 0 1)⟩ := by
  obtain ⟨name,inj,cover,hn,-⟩ := hx
  obtain ⟨w,hw⟩ := cover (.unit p n 0 2) (by rw [Prog.evAt,hr]; rfl)
  obtain ⟨f,hf⟩ := cover (.unit p n 0 0) (by rw [Prog.evAt,hr]; rfl)
  obtain ⟨i,r,hni,-,hew,her⟩ := copy_at hn hr inj hw
  obtain ⟨j,hj,hef⟩ := descriptor_at hn hr transfer_starts hf
  obtain rfl := inj (hni.trans (issuer_at hn hr hj).symm)
  exact ⟨w,i,r,f,hj,hef,hew,her⟩

end Lachesis.GatedDelta.Walk
