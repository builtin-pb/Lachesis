import Kernels.FA4SplitContext.MatrixLifetimeUnit

/-! # Recovery of the issuing lane at a visible cell event -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {b : Access Location H.E .unit}

structure Raw (r : Record) (y : Ev Location) (x row col : Nat) (wr obj : Bool) : Prop where
  mark : ∃ j : Nat, (r.own[0]?).bind (·[j]?) = some y
  use : ∃ us ∈ r.unit, ∃ h ∈ us, (some 1,Loc.cell x row col) ∈ h.fp ∧ h.op.writes=wr ∧ h.op.obj=obj

theorem Raw.noisy {wr obj : Bool} (h : Raw r y x row col wr obj) : ¬Seed.Quiet r := by
  obtain ⟨us,hu,_⟩ := h.use
  intro q
  rw [q.1] at hu
  contradiction

theorem Raw.action {wr obj : Bool} (h : Raw r y x row col wr obj) (H : History c S p f a)
    (ht : t.1.val = 1) (body : Tile.body s.pc) (step : Next (S.prog.env t) s r z) :
    (t.2.1.val=x ∧ row<128 ∧ col<512) ∧ Action s.pc y wr ∧ obj=false := by
  obtain ⟨⟨_,mark⟩,_,hu,_,hb,mem,rfl,rfl⟩ := h
  exact unit_action H ht (Gate.limit body H ht step) step mark hu hb mem

theorem recover (ev : H.X.ev e = .unit d b) (mem : H.X.In e (some 1,.cell x row col)) :
    ∃ t : S.Thread, ∃ i r y, t.1.val=1 ∧ H.X.ev d = .own t (t,i) 0 y ∧
      (H.runs t)[i]? = some r ∧ Raw r y x row col b.op.writes b.op.obj ∧
      (∀ {n pc}, Origin n pc r → b.op.writes → ∃ v, b.op=.write .weak v) := by
  have lone : (Lachesis.ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.cell x row col) := inferInstance
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨u,i,d,j',r,y,_,hr,hy,hi',hb⟩ := Prog.unit_name hn ev
  simp only [Access.mk.injEq] at hb
  rw [In,fp_unit ev,hb.1] at mem
  have raw := lone.mem.mp mem
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
  have atB := List.mem_of_getElem? hj
  have at_ := List.mem_of_getElem? hs
  have ht : u.1.val = 1 := by
    obtain ⟨q,rfl⟩ := H.raw_record hr
    obtain ⟨y,_,rfl⟩ := Launches.mem_unit
      (List.mem_flatten.mpr ⟨st,at_,atB⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
    obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
    exact Option.some.inj (Prod.mk.inj eq).1
  obtain ⟨w,n,_,z,_,_,issue⟩ := H.issuer ev
  obtain ⟨n',m,eq,em,own⟩ := Prog.own_name hn issue
  have idx := (Prod.mk.inj eq).2
  subst n'
  cases em.symm.trans hi'
  rw [ownAt,hr,Option.bind_some] at own
  refine ⟨_,_,_,_,ht,issue,hr,⟨⟨_,own⟩,st,at_,y,atB,raw,?_,?_⟩,?_⟩
  · rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR]
  · have same {R R' : Type} (g : R → R') (op : Op R .unit) : (op.mapR g).obj = op.obj := by
      cases op <;> rfl
    rw [← same name,hb.2,same]
  intro _ _ org wr
  rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR] at wr
  obtain ⟨v,op⟩ := (org.unit _ at_ _ atB _ _ _ raw).1 wr
  have eq := hb.2
  rw [op] at eq
  obtain ⟨_,op⟩ := b
  cases op <;> simp [Op.mapR] at eq
  simp [eq.1]

theorem source (F : Frame H) (ev : H.X.ev e=.unit d b)
    (mem : H.X.In e (some 1,.cell x row col)) :
    row < 128 ∧ col < 512 ∧ b.op.obj=false ∧
    ∃ t : S.Thread, ∃ i, t.1.val=1 ∧ t.2.1.val=x ∧
      ((t.2.2.val<384 ∧ ∃ store : Bool, H.X.ev d=.own t (t,i) 0
        (.issue (if store then .tcSt else .tcLd)) ∧
        (store=false → b.op.writes=false) ∧ (store=true → b.op.writes=true)) ∨
       (t.2.2.val/32=12 ∧ ∃ a p ws, H.X.ev d=.own t (t,i) 0 (.issue (.mma a p ws)))) := by
  obtain ⟨t,i,r,y,ht,issue,hr,raw,_⟩ := recover ev mem
  obtain ⟨s,z,pos,next⟩ := Gate.standing F ht issue hr raw.noisy
  obtain ⟨⟨cta,lo,hi⟩,⟨_,lane|prod⟩,plain⟩ := raw.action H ht pos.body next
  · obtain ⟨rfl,_,open_,other⟩ := lane
    exact ⟨lo,hi,plain,t,i,ht,cta,.inl ⟨lane_role open_ other pos.ok,_,issue,id,id⟩⟩
  obtain ⟨l,p,ws,rfl,reg⟩ := prod
  have ok := pos.ok
  rw [reg] at ok
  exact ⟨lo,hi,plain,t,i,ht,cta,.inr ⟨Nat.beq_eq.mp ok,_,_,_,issue⟩⟩

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.source
