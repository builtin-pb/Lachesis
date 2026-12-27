import Kernels.GatedDelta.Rules
import Proofs.Kit.Copy

/-! # One unit with a tensor map in global memory

The read is unconditional. A wrong descriptor can cause the step to
issue only this read and fail. The successful case also identifies
the data read, destinations, padding and optional barrier signal.
-/

namespace Lachesis.GatedDelta.Walk
open Front Flow

def descriptor (a : Nat) (lm : List Loc) (t : Told) : Access Loc Nat .unit :=
  ⟨lm, .read .weak (.feed (.map a)) (t.unit 0 0)⟩

def transferred (a : Nat) (lm ls ld lf : List Loc) (lb : Option (List Loc))
    (len : Nat) (t : Told) : Rec :=
  ⟨[[.issue (if lb.isSome then .bulkMb else .bulkGroup)]],
    [[descriptor a lm t, ⟨ls, .read .weak (.feed .src) (t.unit 0 1)⟩, ⟨ld, .copy 1⟩] ++
      (lb.map fun l => .signal l (.mb 0 (-len)) (t.unit 0 2)).toList ++
      if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]]⟩

def starts (a : Nat) (lm : List Loc) (t : Told) (op : AsyncOp) (r : Rec) : Prop :=
  (∃ tail, r.unit = [descriptor a lm t :: tail]) ∧
  ∃ rest, r.own = [.issue op] :: rest ∧ ∀ st ∈ rest, st = [.fail]

variable {e : Env Nat Loc} {s z : State} {dw sw : Win} {dst src : Src Nat}
  {cs : List (Src Nat)} {bar : Option (Src Nat)} {d f a : Nat} {b : Option Nat}
  {lm : List Loc} {t : Told} {p : Pick} {r : Rec} {ns : List Nat}

theorem mapped_head
    (hd : s.val e dst = some d) (hf : s.val e src = some f)
    (ha : (if sw = .sp .global then f else d) = a)
    (hm : e.tmap a = none) (hl : e.bytes (.sp .global) 128 128 a = some lm)
    (ht : Instr.step e s t p (.cpBulk dw sw dst src (.tile [cs]) bar none false) = some (r,z)) :
    starts a lm t (if bar.isSome then .bulkMb else .bulkGroup) r ∧ z = s.adv := by
  obtain ⟨⟨rest, own, ho⟩, hz⟩ := cpBulk_own ht
  obtain ⟨x,y,b,m,L,hx,hy,-,hcm,hL,hN,-,-,hu⟩ := Front.bulk_units ht
  cases hcm
  obtain rfl := Option.some.inj (hx.symm.trans hd)
  obtain rfl := Option.some.inj (hy.symm.trans hf)
  have hL' : L = some lm := by
    cases L with
    | none => exact False.elim ((hN rfl (fun _ => nofun)) (ha.symm ▸ hm))
    | some l => rw [ha, hl] at hL; exact (hL _ rfl).1.symm
  rw [ha, hL'] at hu
  have head : ∃ tail, r.unit = [descriptor a lm t :: tail] := by
    rcases hu with ⟨_, -, eq⟩ | ⟨ps,ls,-,-,hs,-⟩
    · exact ⟨[], eq⟩
    · simp only [Env.dests_none, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons,
        List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
      obtain ⟨_, ⟨_, -, _, -, _, -, rfl⟩, _, rfl, eq⟩ := hs
      rw [← eq]
      exact ⟨_, rfl⟩
  refine ⟨⟨head, rest, ?_, ho⟩, hz⟩
  obtain ⟨u, hu⟩ := head
  rw [own, hu]; rfl

private theorem routed (hr : ∀ m ∈ b, e.rank d = e.rank m) :
    (∀ m, b = some m → ((e.rank d).bind fun r => (e.rank m).bind fun q => some (route false r q)) = e.rank m) = True := by
  apply eq_true
  intro m h
  rw [hr m h]
  cases e.rank m <;> rfl

theorem mapped_can
    (hd : s.val e dst = some d) (hf : s.val e src = some f)
    (hb : bar.mapM (s.val e) = some b) (hcs : cs.mapM (s.val e) = some ns)
    (hw : dw ≠ .cluster) (hr : ∀ m ∈ b, e.rank d = e.rank m)
    (ha : (if sw = .sp .global then f else d) = a)
    (hm : e.tmap a = none) (hl : e.bytes (.sp .global) 128 128 a = some lm) :
    Can e s (.cpBulk dw sw dst src (.tile [cs]) bar none false) := by
  let t : Told := ⟨fun _ => .arrived 0, fun _ _ => .arrived 0, fun _ => none⟩
  have hc : e.copies s dw sw d f none (.tile [cs]) = none := by
    rw [Env.copies_tile]
    cases cs.mapM (fun c => (s.val e c).map (toInt 32)) <;> rfl
  refine ⟨t, .all 0, (⟨[[.issue (if b.isSome then .bulkMb else .bulkGroup)]],
    [[descriptor a lm t]]⟩ : Rec).fail, s.adv, ?_⟩
  simp [Instr.step, hd, hf, hb, hcs, hw, routed hr, ha, hm, hl, Env.dests_none, t, hc, descriptor]

theorem mapped_full
    (hd : s.val e dst = some d) (hf : s.val e src = some f)
    (hb : bar.mapM (s.val e) = some b) (hcs : cs.mapM (s.val e) = some ns)
    (hw : dw ≠ .cluster) (hr : ∀ m ∈ b, e.rank d = e.rank m)
    (ha : (if sw = .sp .global then f else d) = a)
    (hm : e.tmap a = none) (hl : e.bytes (.sp .global) 128 128 a = some lm)
    {val : Nat} {m : Tmap} (hv : t.unit 0 0 = .num val) (hmap : e.mapOf val = some m)
    {ps : List (Option Nat × Nat)} {ls ld lf : List Loc} {lb : Option (List Loc)}
    (hc : e.copies s dw sw d f (some m) (.tile [cs]) = some ps)
    (hs : ((ps.filter (·.1.isSome)).filterMap (·.1)).mapM (e.locate sw 1) = some ls)
    (ht : (ps.filter (·.1.isSome)).mapM (fun x => e.locate dw 1 x.2) = some ld)
    (hp : (ps.filter (·.1.isNone)).mapM (fun x => e.locate dw 1 x.2) = some lf)
    (hg : b.mapM (e.mbar dw) = some lb) :
    Instr.step e s t p (.cpBulk dw sw dst src (.tile [cs]) bar none false) =
      some (transferred a lm ls ld lf lb ps.length t, s.adv) := by
  have hsg : (b.mapM fun v => (e.mbar dw v).bind fun l => some (Access.signal (R := Nat) l (.mb 0 (-ps.length))
      (t.unit 0 2))) = some (lb.map fun l => Access.signal (R := Nat) l (.mb 0 (-ps.length)) (t.unit 0 2)) := by
    cases b with
    | none => cases hg; rfl
    | some v => obtain ⟨_, hb', rfl⟩ := Option.map_eq_some_iff.1 hg; simp [hb']
  have hsb : lb.isSome = b.isSome := by
    cases b with
    | none => cases hg; rfl
    | some v => obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hg; rfl
  simp [Instr.step, hd, hf, hb, hcs, hw, routed hr, ha, hm, hl, Env.dests_none,
    hv, hmap, hc, List.partition_eq_filter_filter, not_comp_isSome, hs, ht, hp, hsg, hsb,
    transferred, descriptor]

end Lachesis.GatedDelta.Walk
