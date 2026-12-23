import Proofs.Snapshot.Shared.Project.Access
import Proofs.Kit.Copy

/-!
# One destination of a bulk tensor load

Keep the unit's index, descriptor read (if any), data pairs including
zero fill, and the complete-tx in one account. A bad map read can
produce a unit, but it cannot produce a write.
-/
namespace Lachesis.Project
open Front Flow

variable {L : Type} {s z : State} {e : Env Nat L} {r : StepOut L}
  {dst src mb : Src Nat} {cs : List (Src Nat)} {cm : Option (Src Nat)} {g : Bool}
  {x y m j : Nat} {dw : Win} {u : List (Access L Nat .unit)}

inductive Descriptor (e : Env Nat L) (y : Nat) : Tmap → List (Access L Nat .unit) → Prop
  | placed {map} : e.tmap y = some map → Descriptor e y map []
  | fetched {bits map fp} : e.tmap y = none → e.bytes (.sp .global) 128 128 y = some fp →
      e.mapOf bits = some map →
      Descriptor e y map [⟨fp,.read .weak (.feed (.map y true)) (.num bits)⟩]

def Packet (e : Env Nat L) (s : State) (cs : List (Src Nat)) (x y m : Nat) (g : Bool)
    (w : Win) (ad : Nat → Option Nat) (map : Tmap) (rm u : List (Access L Nat .unit)) : Prop :=
  Descriptor e y map rm ∧ ∃ ps ls ld lf target lm v z,
    map.bytes (cs.map fun c => toInt 32 (s.num e c)) x = some ps ∧
    (ps.filterMap (·.1)).mapM (e.locate (.sp .global) 1) = some ls ∧
    (ps.filter (·.1.isSome)).mapM (fun p => (ad p.2).bind (e.locate w 1)) = some ld ∧
    (ps.filter (·.1.isNone)).mapM (fun p => (ad p.2).bind (e.locate w 1)) = some lf ∧
    (do let b ← ad m
        if g then e.mapa b (route g (← e.rank b) (← e.rank m)) else pure b) = some target ∧
    e.mbar w target = some lm ∧
    u = rm ++ ([⟨ls,.read .weak (.feed .src) v⟩, ⟨ld,.copy rm.length⟩,
      .signal lm (.mb 0 (-ps.length)) z] ++ if lf.isEmpty then [] else [⟨lf,.write .weak 0⟩])

theorem tensorIssues
    (run : Took e s (.cpBulk dw (.sp .global) dst src (.tile [cs]) (some mb) cm g) r z) :
    r.own = [r.unit.map fun _ => .issue .bulkMb] ∧
    ∀ mask, cm.mapM (s.val e) = some mask → r.unit.length = (e.dests dw mask).length := by
  obtain ⟨⟨vm,vs⟩,step⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,
    Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,sig,atSig,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mu,hmu,_,size,us,units,rfl,_⟩ := step
  simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff] at atSig
  obtain ⟨_,_,rfl⟩ := atSig
  refine ⟨rfl,?_⟩
  intro mask hm
  cases Option.some.inj (hmu.symm.trans hm)
  have len := (Option.guard_eq_some' _).mp size
  change us.length = _
  rw [(mapM_getElem? units).1,List.length_zip,len,min_self]

set_option maxHeartbeats 2400000 in
theorem packet
    (run : Took e s (.cpBulk dw (.sp .global) dst src (.tile [cs]) (some mb) cm g) r z)
    (hd : s.val e dst = some x) (hb : s.val e mb = some m)
    (unit : r.unit[j]? = some u)
    (effect : ∀ y, s.val e src = some y → e.tmap y = none → ∃ a ∈ u, a.op.writes = true) :
    ∃ y mask w ad map rm, s.val e src = some y ∧ cm.mapM (s.val e) = some mask ∧
      (e.dests dw mask)[j]? = some (w,ad) ∧ Packet e s cs x y m g w ad map rm u := by
  obtain ⟨⟨vm,vs⟩,step⟩ := run
  simp only [Instr.step,hd,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    show (some mb).mapM (s.val e) = some (some m) by simp [hb],
    Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨y,hs,_,_,_,_,_,_,lm,mem,_,guard',batch,copy,ls,source,mask,mc,_,_,us,units,rfl,_⟩ := step
  obtain ⟨⟨⟨w,ad⟩,v,b⟩,dest,h⟩ := Option.bind_eq_some_iff.mp
    (((mapM_getElem? units).2 j).trans unit)
  have first : (e.dests dw mask)[j]? = some (w,ad) := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp dest
    rw [List.getElem_zip] at eq
    exact List.getElem?_eq_some_iff.mpr ⟨_,(Prod.mk.inj eq).1⟩
  simp only [Option.bind_eq_some_iff,Option.some.injEq,List.partition_eq_filter_filter] at h
  obtain ⟨ld,data,lf,fill,sg,sig,rfl⟩ := h
  have actual : ∃ map ps, (e.tmap y <|> vm.bind fun | .num n => e.mapOf n | _ => none) = some map ∧
      e.copies s dw (.sp .global) x y (some map) (.tile [cs]) = some ps ∧ ps = batch := by
    generalize hm : (e.tmap y <|> vm.bind fun | .num n => e.mapOf n | _ => none) = opt at *
    cases hc : e.copies s dw (.sp .global) x y opt (.tile [cs]) with
    | none =>
      have missing : e.tmap y = none := by
        cases placed : e.tmap y with
        | none => rfl
        | some d =>
          simp [placed] at mem
          subst lm
          have hv : vm = none := by cases vm <;> simp at guard' ⊢
          subst vm
          simp [hc] at copy
      obtain ⟨a,mem,wr⟩ := effect y hs missing
      simp only [hc,Option.isSome_none,Bool.false_eq_true,ite_false,List.append_nil,Option.mem_toList,
        Option.bind_eq_some_iff,Option.map_eq_some_iff] at mem
      obtain ⟨_,_,_,_,rfl⟩ := mem
      cases wr
    | some ps =>
      cases opt with
      | none => simp [Env.copies] at hc
      | some map =>
        rw [hc] at copy
        exact ⟨map,ps,rfl,hc,by simpa using copy⟩
  obtain ⟨map,ps,hm,hc,rfl⟩ := actual
  erw [hm,hc]
  simp only [Env.copies_tile,ite_true,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at hc
  obtain ⟨coords,coordsEq,_,_,_,_,bytes⟩ := hc
  have coord := mapM_of_imp (g := fun c => some (toInt 32 (s.num e c)))
    (fun c v hv => by obtain ⟨b,h,rfl⟩ := Option.map_eq_some_iff.mp hv; rw [TState.num_of_val h]) coordsEq
  rw [mapM_some (g := fun c => toInt 32 (s.num e c)) fun _ _ => rfl, Option.some.injEq] at coord
  subst coords
  simp only [List.partition_eq_filter_filter,filterMap_filter_isSome] at source
  rw [not_comp_isSome] at fill
  have signal : ∃ target fp,
      (do let a ← ad m
          if g then e.mapa a (route g (← e.rank a) (← e.rank m)) else pure a) = some target ∧
      e.mbar w target = some fp ∧ sg = some (.signal fp (.mb 0 (-ps.length)) b) := by
    cases g <;> simp [Option.bind_eq_some_iff] at sig ⊢
    · obtain ⟨a,h,fp,bar,rfl⟩ := sig
      exact ⟨a,h,fp,bar,rfl⟩
    · obtain ⟨a,h,v,hv,r,hr,t,ht,fp,bar,rfl⟩ := sig
      exact ⟨t,⟨a,h,v,hv,r,hr,ht⟩,fp,bar,rfl⟩
  obtain ⟨target,fp,targetEq,bar,rfl⟩ := signal
  let rm : List (Access L Nat .unit) :=
    (lm.bind fun a => vm.map fun v => ⟨a,.read .weak (.feed (.map y true)) v⟩).toList
  refine ⟨y,mask,w,ad,map,rm,hs,mc,first,?_,ps,ls,ld,lf,target,fp,v,b,bytes,source,data,fill,
    targetEq,bar,rfl⟩
  unfold rm
  cases he : e.tmap y with
  | some p =>
    simp [he] at hm mem
    subst p
    subst lm
    exact .placed he
  | none =>
    simp [he] at mem hm
    obtain ⟨buf,hbuf,rfl⟩ := mem
    obtain ⟨v,hv,found⟩ := Option.bind_eq_some_iff.mp hm
    subst vm
    cases v <;> try contradiction
    exact .fetched he hbuf found

end Lachesis.Project
