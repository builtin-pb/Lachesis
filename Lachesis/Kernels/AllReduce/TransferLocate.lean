import Kernels.AllReduce.TransferPush
import Kernels.AllReduce.Slot.Source

/-! # Recover a transfer instruction from a global or shared byte -/

namespace Lachesis.AllReduce.History
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
    {κ : Fin S.launches.length} {t : S.Thread} {a : ℕ} {l : Location} {x : H.E}

/-- A tensor memory or the norm's dynamic shared array. -/
inductive TransferByte : Location → Prop
  | tensor {m b} : 16 ≤ m → TransferByte (byte m b)
  | shared {p c b} : TransferByte (p,.byte rowName c b)

private theorem outside (H : History S C) (ha : a < 9 ∨ 14 ≤ a) (lt : a < 22) :
    S.launches[κ].memory a < 16 := by
  have h := H.contract.call κ
  have g := H.admits κ
  rcases ha with small|large
  · by_cases low : a < 8
    · rw [(h.buffers_at g low).memory]; omega
    rw [show a=8 by omega,(h.words_at g).memory]; omega
  have mm := h.multicast.2 (a-14) (by omega)
  rw [h.length,show 14+(a-14) = a by omega] at mm
  rw [mm]; omega

/-- A non-transfer instruction's byte, its launch-local name and, for
non-heap bytes, the CTA that issued the access. -/
def Exterior (H : History S C) (x : H.E) (l : Location) : Prop :=
  ∃ (t : S.Thread) (v : Loc), ancillary t v ∧
    (ids S.Thread (ℕ × ℕ) (ℕ × ℕ) Location S.host).byte (some t.1.val,v) = l ∧
    ((∃ n b, v = .heap n b) ∨ H.X.originCta x = (t.1.val,t.2.1.val))

theorem Source.exterior {i rc} (src : H.Source x t i rc)
    (off : apartTensors t rc) (hx : H.X.In x l) : H.Exterior x l := by
  unfold In at hx
  rcases src with ⟨_,_,_,hk,ha,ev⟩ | ⟨_,_,_,_,_,hu,ha,ev,_,fp,-⟩
  · rw [fp_own ev] at hx
    obtain ⟨⟨o,v⟩,hm,eq⟩ := List.mem_map.mp hx
    obtain ⟨rfl,tag⟩ := (off.1 _ (List.mem_of_getElem? hk) _ ha).1 o v hm
    exact ⟨t,v,tag,eq,.inr (by rw [originCta,ev]; exact H.graph.own_cta ev)⟩
  rw [fp_unit ev,fp] at hx
  obtain ⟨y,hm,eq⟩ := List.mem_map.mp hx
  obtain ⟨b,rfl⟩ := (off.2 _ (List.mem_of_getElem? hu) _ ha).2 y hm
  exact ⟨t,.heap 8 b,by simp [ancillary],eq,.inl ⟨8,b,rfl⟩⟩

inductive Routine (H : History S C) (x : H.E) : Prop
  | data : (∀ op ∈ H.X.acc? x, ordinary op.2) → Routine H x
  | bar {κ : Fin S.launches.length} {c b} :
    H.X.In x (some κ.val,.bar c b) → Routine H x
  | meet {κ : Fin S.launches.length} {c w n} :
    H.X.In x (some κ.val,.meet c w full n) → Routine H x

private theorem ordinary_mapR {R R' : Type} {p : Perf} (f : R → R') (o : Op R p) :
    ordinary (o.mapR f) ↔ ordinary o := by
  cases o with
  | read _ u _ => cases u <;> rfl
  | rmw _ u _ _ => cases u <;> rfl
  | _ => rfl

theorem Source.operation {i rc} (src : H.Source x t i rc) (off : apartTensors t rc) :
    H.Routine x := by
  rcases src with ⟨_,_,a,hk,ha,ev⟩ | ⟨_,a,_,b,_,hu,ha,ev,_,_,f,op⟩
  · rcases (off.1 _ (List.mem_of_getElem? hk) _ ha).2 with h|⟨b,h⟩|⟨n,h⟩
    · apply Routine.data
      intro o mem
      simp only [acc?,ev,Option.mem_def,Option.some.injEq] at mem
      subst o
      exact (ordinary_mapR Empty.elim a.op).mpr h
    · refine .bar (κ:=t.1) (c:=t.2.1.val) (b:=b) ?_
      rw [In,fp_own ev]
      simp [Ev.fp,h,Launches.byte_own (show ∀ i j, Loc.bar t.2.1.val b ≠ Loc.heap i j by simp)]
    · refine .meet (κ:=t.1) (c:=t.2.1.val) (w:=t.2.2.val/32) (n:=n) ?_
      rw [In,fp_own ev]
      simp [Ev.fp,h,Launches.byte_own (show ∀ i j, Loc.meet t.2.1.val (t.2.2.val/32) full n ≠ Loc.heap i j by simp)]
  apply Routine.data
  intro o mem
  simp only [acc?,ev,Option.mem_def,Option.some.injEq] at mem
  subst o
  change ordinary b.op
  rw [← ordinary_mapR f b.op,op,ordinary_mapR]
  exact (off.2 _ (List.mem_of_getElem? hu) _ ha).1

private theorem arg_ne (H : History S C) (p : Fin S.launches.length) :
    (argument S.launches[p]).name ≠ rowName := by
  have hd : S.launches[p].d ∈ [text.program, normText.program] :=
    (H.accepts.2.1 _ (List.getElem_mem p.isLt)).1
  unfold argument
  rcases List.mem_cons.mp hd with h|h
  · rw [h]; decide +kernel
  · rw [List.mem_singleton.mp h]; decide +kernel

theorem Exterior.excludes (h : H.Exterior x l) (hl : TransferByte l) : False := by
  obtain ⟨t,v,tag,eq,_⟩ := h
  by_cases other : ∀ a b, v ≠ Loc.heap a b
  · rw [Launches.byte_own other] at eq
    cases hl with
    | tensor => exact other _ _ (Prod.mk.inj eq).2
    | @shared p c b =>
      cases eq
      rcases c with _|⟨c,_|u⟩
      · exact arg_ne H t.1 tag.1.symm
      · exact names_apart tag.1.symm
      · exact tag
  push Not at other
  obtain ⟨a,b,rfl⟩ := other
  rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)] at eq
  have bound := outside (κ:=t.1) H tag.1 tag.2
  cases hl with
  | tensor hm => exact Nat.not_le_of_lt bound (hm.trans_eq (Loc.heap.inj (Prod.mk.inj eq).2).1.symm)
  | shared => cases eq

end Lachesis.AllReduce.History
