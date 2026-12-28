import Kernels.FA4SplitContext.MatrixRoomIssued

/-! # Only lane 384 of the same CTA can act on this allocator -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Room
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {u : Told} {v : Pick} {x i j k m n d pc : Nat}
  {r : Record} {op : Instr Reg}
open Exec
variable {a' : Access Location Empty .thread} {e : H.E} {y : Ev Location}

theorem owner (F : Frame H) (ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) m y) (hr : (H.runs t)[i]? = some r)
    (raw : (r.own[k]?).bind (·[j]?) = some (.acc a')) (mem : word x ∈ a'.fp) :
    x = t.2.1.val ∧ t.2.2.val = 384 := by
  have noisy : ¬ Seed.Quiet r := by
    intro q
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp raw
    rcases q.2 st (List.mem_of_getElem? hs) (.acc a') (List.mem_of_getElem? hj) (word x) mem with
      ⟨_,_,h⟩|⟨_,_,_,_,h⟩ <;> cases h
  obtain ⟨s,z,pos,next⟩ := Gate.standing F ht ev hr noisy
  obtain ⟨cta,lead,pc⟩ := (issued H ht next).actor raw mem
  have warp : t.2.2.val/32 = 12 := by
    have reg := pos.ok
    rcases pc with h|h|h <;> rw [h] at reg <;> exact Nat.beq_eq.mp reg
  have := (leads H ht).mp lead
  exact ⟨cta,by omega⟩

theorem no_unit {u b}
    (ev : H.X.ev e = .unit u b) (hl : H.X.In e (word x)) : False := by
  have lone : (Lachesis.ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
    (some 1,.alloc x 1) := inferInstance
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨u,i,d,j,r,y,_,hr,hy,_,hb⟩ := Prog.unit_name hn ev
  simp only [Access.mk.injEq] at hb
  rw [In,fp_unit ev,hb.1] at hl
  have raw := lone.mem.mp hl
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
  have mem := List.mem_of_getElem? hj
  have at_ := List.mem_of_getElem? hs
  have ht : u.1.val = 1 := by
    obtain ⟨q,rfl⟩ := H.raw_record hr
    obtain ⟨y,_,rfl⟩ := Launches.mem_unit
      (List.mem_flatten.mpr ⟨st,at_,mem⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
    obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
    exact Option.some.inj (Prod.mk.inj eq).1
  obtain ⟨_,run⟩ := H.issued.1 u
  obtain ⟨_,_,_,next,_⟩ := Dispatch.issues_at run hr
  exact (issued H ht next (x:=x)).no_unit st at_ _ mem raw

theorem existing (F : Frame H)
    (hi : ¬H.X.IsInit e) (hl : H.X.In e (word x)) (wr : H.X.Writes e) :
    ∃ t i k a', t.1.val = 1 ∧ x = t.2.1.val ∧ t.2.2.val = 384 ∧
      H.X.ev e = .own t (t,i) k (.acc a') ∧ word x ∈ a'.fp := by
  cases ev : H.X.ev e with
  | init => exact (hi ⟨_,_,ev⟩).elim
  | unit => exact (no_unit ev hl).elim
  | own t q k y =>
    obtain ⟨i,j,rfl,hx⟩ := H.own ev
    rw [In,fp_own ev] at hl
    have lone : (Lachesis.ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.alloc x 1) := inferInstance
    have raw : (some 1,.alloc x 1) ∈ y.fp := lone.mem.mp hl
    have ht : t.1.val = 1 := (Option.some.inj (H.raw_owner hx raw)).symm
    obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp hx
    cases y <;> try (simp [Writes,acc?,ev] at wr; done)
    obtain ⟨cta,lead⟩ := owner F ht ev hr hit (x:=x) raw
    exact ⟨t,i,k,_,ht,cta,lead,rfl,raw⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Room
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Room.existing
