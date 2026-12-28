import Kernels.FA4Backward.Main.TrafficPayload

/-! # Separation of query, peer and loader storage -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Act}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}


open AllReduce (writeVec)

def withinSm (R : Nat → Prop) (l : Place) : Prop :=
  match l.2 with
  | .byte _ (some (_,none)) o => R o
  | _ => True

variable {R : Nat → Prop}

theorem part (bound : ∀ i < n, R (p+i)) :
    ∀ l ∈ sharedBytes c p n, withinSm R l := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := mem_sharedBytes.mp hl
  simp only [sm_eq,withinSm]
  exact bound j hj

theorem store4 (hs : shape t (.store4 t p) m r)
    (bound : ∀ i < 16, R (p+i)) : Fits (withinSm R) r := by
  obtain ⟨⟨_,rfl⟩,_⟩ := hs
  refine ⟨?_,by simp [Reduce.spill,writeVec]⟩
  intro st ht
  obtain rfl := List.mem_singleton.mp ht
  intro b he
  obtain ⟨⟨fp,v⟩,hv,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.of_mem_zip hv).1
  have := List.mem_range.mp hj
  apply part
  intro i hi
  rw [Nat.add_assoc]
  exact bound _ (by omega)

def AreaQ (p : Nat) := 215040 ≤ p ∧ p < 231424

def AreaDS (p : Nat) :=
  132096 ≤ p ∧ p < 148480 ∨ 181248 ≤ p ∧ p < 214016 ∨ 344 ≤ p ∧ p < 352

theorem Query.area (hw : warp t < 4) (op : Query D t a) (hs : shape t a m r) :
    Fits (withinSm AreaQ) r := by
  cases op with
  | store hj hz =>
    apply store4 hs
    intro i hi
    unfold warp at hw
    unfold Reduce.offset Reduce.source AreaQ
    omega
  | copy hj =>
    obtain ⟨⟨u,rfl⟩,_⟩ := hs
    refine ⟨by simp [Reduce.bulk,Bulk.record,Ev.fp],?_⟩
    intro st ht b hb
    obtain rfl := List.mem_singleton.mp ht
    rcases List.mem_cons.mp hb with rfl|hb
    · apply part
      intro i hi
      unfold Reduce.source AreaQ
      omega
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    intro l hl
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.mem_of_mem_take hl))
    generalize hx : bytesAt _ _ _ = opt at hz
    cases opt with
    | none => simp at hz
    | some ls =>
      obtain ⟨i,b,rfl⟩ := bytesAt.heap hx hz
      trivial

theorem piece (t : S.Thread) (hj : j < 4) :
    Compute.offset t p j + 16 ≤ p+16384 ∧ p ≤ Compute.offset t p j := by
  have g := Compute.group_bound t
  have last := Compute.piece t p hj (r:=7) (y:=1) (by decide) (by decide)
  have bound := FA4Causal.spot_lt (R:=tid t%128) (c:=32*Final.group t+8*j+7) (y:=1)
    (by omega) (by omega) (by decide)
  exact ⟨by omega,Nat.le_add_right ..⟩

theorem transfer (hs : shape t (Compute.copy t) m r) : Fits (withinSm AreaDS) r := by
  obtain ⟨⟨u,rfl⟩,_⟩ := hs
  refine ⟨by simp [Compute.copyRecord,tileRec,Ev.fp],?_⟩
  intro st ht b hb
  obtain rfl := List.mem_singleton.mp ht
  rcases List.mem_append.mp hb with hb|hb
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · apply part; intro i hi; unfold AreaDS; omega
    · apply part; intro i hi; unfold AreaDS Compute.landing; omega
    apply part; intro i hi; unfold AreaDS; omega
  simp at hb

theorem ds (op : (∃ o k, o ∈ [132096,181248,197632] ∧ k < 4 ∧ a = .store4 t (Compute.offset t o k)) ∨
        a = Compute.copy t) (hs : shape t a m r) : Fits (withinSm AreaDS) r := by
  rcases op with ⟨o,k,part,hk,rfl⟩ | rfl
  · apply store4 hs
    intro i hi
    have := piece (p:=o) t hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at part
    unfold AreaDS
    omega
  exact transfer hs

theorem loader
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    : Load.Traffic D H pos := by
  intro e c p hp ni _ hi
  have one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some 1,sm c p) := by unfold sm; infer_instance
  have low : 1024 ≤ p := by unfold Load.TileByte Load.StatsByte at hp; omega
  obtain ⟨t,j,a,m,r,h,site,hr,hs,atI⟩ := payload emb ni hi low
  cases site with
  | load s => exact ⟨t,j,a,m,r,h,s,hr,hs,atI⟩
  | query hw op =>
    have := visit hi atI hr (op.area hw hs)
    simp only [sm_eq,withinSm,AreaQ] at this
    clear * - hp this
    unfold Load.TileByte Load.StatsByte at hp
    omega
  | turn _ _ _ op =>
    have := visit hi atI hr (ds op hs)
    simp only [sm_eq,withinSm,AreaDS] at this
    clear * - hp this
    unfold Load.TileByte Load.StatsByte at hp
    omega

end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.loader
