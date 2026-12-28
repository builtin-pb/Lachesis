import Kernels.FA4SplitContext.PrepareWrites

/-! # Cumulative input words are the host offsets

A noninitial source would have to be a scheduler write by stream
order. The independent address pass confines those writes to private
words and three arrays disjoint from the two prefix buffers. -/

namespace Lachesis.FA4SplitContext
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n i j : Nat} {x y : Buffer} {l : Loc}

namespace History

theorem overlap (H : History c S p f a)
    (left : i+m ≤ c.bytes x) (right : j+n ≤ c.bytes y)
    (hl : l ∈ arrayBytes c p.ℓ x i m) (hr : l ∈ arrayBytes c p.ℓ y j n) :
    x = y ∧ i < j+n ∧ j < i+m := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp hr
  rw [List.mem_range] at hs hr
  have a := H.array_loc x (i+s) (by omega)
  have b := H.array_loc y (j+r) (by omega)
  rw [eq] at b
  have same := allocLoc_inj a b
  obtain rfl : x = y := by
    by_contra ne
    rcases H.contract.separate x y ne with h|h <;> omega
  exact ⟨rfl,by omega,by omega⟩

end History
namespace Prepare

theorem writer (F : Frame H) {w : H.E} (ht : t.1.val = 0)
    (who : H.X.thOf w = some t) (wr : H.X.Writes w) :
    ∃ i k a, H.X.ev w = .own t (t,i) k (.acc a) ∧
      Destination (S.prog.env t) c p (tid t) a.fp := by
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at who
  | unit j d =>
    obtain ⟨u,n,r,v,hr,hu,issue⟩ := H.issuer ev
    obtain rfl : u = t := by simpa [thOf,ev,issue] using who
    exact (hu (record H ht hr).1).elim
  | own u q k e =>
    obtain rfl : u = t := by simpa [thOf,ev] using who
    obtain ⟨i,j,rfl,_⟩ := H.own ev
    cases e with
    | acc d => exact ⟨_,_,_,rfl,destination F ht ev wr⟩
    | _ => simp [Writes,acc?,ev] at wr

local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host

theorem Destination.external (H : History c S p f a) {fp : List (Option Nat × Loc)}
    (h : Destination (S.prog.env t) c p (tid t) fp)
    (hl : (none,l) ∈ fp.map (I).byte) :
    ∃ x, (x = Buffer.counter ∧ tid t = 0 ∨ (x=.blocks ∨ x=.counts) ∧ tid t < c.batch) ∧
      fp = cells c p (tid t) x ∧ 4*tid t+4 ≤ c.bytes x ∧ l ∈ arrayBytes c p.ℓ x (4*tid t) 4 := by
  have heap {y : Buffer} (he : 4*tid t+4 ≤ c.bytes y)
      (mem : (none,l) ∈ ((arrayBytes c p.ℓ y (4*tid t) 4).map (some 0,·)).map (I).byte) :
      l ∈ arrayBytes c p.ℓ y (4*tid t) 4 := by
    rw [H.heap_names (i:=0) (by simp [H.launches]) (fun _ => bytesAt.heap (H.bytes y he))] at mem
    simpa using mem
  cases h with
  | localWord =>
    simp only [scratch,List.map_map,List.mem_map,Function.comp_apply] at hl
    obtain ⟨_,_,eq⟩ := hl
    simp [Ids.byte,ids,Launches.host] at eq
  | meet n => simp [History.meet,Ids.byte,ids,Launches.host] at hl
  | bar => simp [History.bar,Ids.byte,ids,Launches.host] at hl
  | counter lead =>
    have he : 4*tid t+4 ≤ c.bytes .counter := by rw [lead]; exact le_rfl
    refine ⟨_,.inl ⟨rfl,lead⟩,rfl,he,heap he ?_⟩
    rw [lead] at hl ⊢
    exact hl
  | output live x which =>
    have he : 4*tid t+4 ≤ c.bytes x := by
      rcases which with rfl|rfl <;> change 4*tid t+4 ≤ 4*c.batch <;> omega
    refine ⟨x,.inr ⟨which,live⟩,rfl,he,heap he ?_⟩
    rcases which with rfl|rfl <;> exact hl

theorem prefix_initial (F : Frame H) (ht : t.1.val = 0)
    {e w : H.E} {q k v a} (hx : x ∈ [Buffer.cuQ,.cuK]) (hb : a ≤ c.batch)
    (ev : H.X.ev e = .own t q k
      (.acc ⟨(arrayBytes c p.ℓ x (4*a) 4).map (some t.1.val,·), .read .weak .ret v⟩))
    {z} (rf : H.X.rf w z e) : H.X.IsInit w := by
  by_contra ni
  obtain ⟨u,who,le⟩ := H.source rf (t:=t) (by simp [thOf,ev]) ni
  obtain ⟨wr,_,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨i,j,op,ew,dest⟩ := writer F (show u.1.val = 0 by omega) who wr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  have he : 4*a+4 ≤ c.bytes x := by
    rcases hx with rfl|rfl <;> change 4*a+4 ≤ 4*(c.batch+1) <;> omega
  rw [In,H.array_fp he ev] at hr
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
  rw [In,fp_own ew] at hw
  obtain ⟨y,which,_,hy,mem⟩ := dest.external H hw
  obtain rfl := (H.overlap he hy hl mem).1
  rcases which with ⟨rfl,_⟩|⟨rfl|rfl,_⟩ <;> simp at hx

theorem prefixes (F : Frame H) : Inputs H 10 := by
  constructor
  · rintro _ t ht hb i m r _ ⟨v,rfl⟩ vis
    obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
    have ev' : H.X.ev e = .own t (t,i) 0 (.acc
        ⟨(arrayBytes c p.ℓ .cuQ (4*tid t) 4).map (some t.1.val,·),.read .weak .ret v⟩) := by
      rw [ht]; exact ev
    have hx : Buffer.cuQ ∈ [Buffer.cuQ,.cuK] := by simp
    have value := H.prefix_load hx hb ev' (fun _ _ => prefix_initial F ht hx hb ev')
    rw [value]; rfl
  · rintro _ t ht hb i m r _ ⟨v,rfl⟩ vis
    obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
    have ev' : H.X.ev e = .own t (t,i) 0 (.acc
        ⟨(arrayBytes c p.ℓ .cuK (4*tid t) 4).map (some t.1.val,·),.read .weak .ret v⟩) := by
      rw [ht]; exact ev
    have hx : Buffer.cuK ∈ [Buffer.cuQ,.cuK] := by simp
    have value := H.prefix_load hx hb ev' (fun _ _ => prefix_initial F ht hx hb ev')
    rw [value]; rfl
  · intro h; omega

end Prepare
end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Prepare.prefixes
