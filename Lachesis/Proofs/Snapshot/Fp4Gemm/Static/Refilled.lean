import Proofs.Kit.Facts

/-! # A location that is filled and read in rounds

Number the writes and the reads of a location by rounds. Where each write comes before the reads of its round and of later ones, and
each read before the writes of later rounds, nothing races there (`race`), and every read takes what its own round wrote (`source`). -/
namespace Lachesis.Exec
variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc} {W R : Nat → E → Prop} {n : Nat} {w r : E}

/-- The accesses of `l` are the writes `W n` and the reads `R n` of its rounds, ordered as they are. -/
structure Refilled (G : Exec I E) (l : I.Loc) (W R : Nat → E → Prop) : Prop where
  cover : ∀ {e}, G.In e l → G.IsMemOp e → ¬G.IsInit e → (∃ n, W n e) ∨ ∃ n, R n e
  write : ∀ {n e}, W n e → G.In e l ∧ ¬G.IsInit e ∧ G.Writes e ∧ ¬G.Reads e ∧ G.wv e ≠ .leftover
  read : ∀ {n e}, R n e → ¬G.Writes e ∧ ¬G.IsNc e
  one : ∀ {n x y}, W n x → W n y → x ≠ y → G.SameUnit x y
  again : ∀ {n m x y}, n < m → W n x → W m y → x ≠ y → G.Cause x y
  used : ∀ {n m x y}, n ≤ m → W n x → R m y → G.Cause x y
  freed : ∀ {n m x y}, n < m → R n x → W m y → G.Cause x y
  filled : ∀ {n e}, R n e → ∃ w, W n w

namespace Refilled
variable (F : G.Refilled l W R)
include F

theorem race : ¬G.RaceAt l := by
  rintro ⟨x,y,wr,mem,ix,iy,inX,inY,unit,atom,xy,yx,_⟩
  have ne := ne_of_conflict ix unit atom
  obtain ⟨n,a⟩ := (F.cover inX (.inr wr) ix).resolve_right fun ⟨_,b⟩ => (F.read b).1 wr
  rcases F.cover inY mem iy with ⟨m,b⟩ | ⟨m,b⟩
  · rcases Nat.lt_trichotomy n m with lt | rfl | gt
    · exact xy (F.again lt a b ne)
    · exact unit (F.one a b ne)
    · exact yx (F.again gt b a ne.symm)
  · rcases Nat.lt_or_ge m n with lt | le
    · exact yx (F.freed lt b a)
    · exact xy (F.used le a b)

variable (ad : G.Admitted) (rf : G.rf w l r)
include ad rf

/-- **A read takes what its own round wrote.** -/
theorem source (b : R n r) : W n w := by
  obtain ⟨ww,_,inW,_⟩ := ad.wf.rf_wf _ _ _ rf
  obtain ⟨z,a⟩ := F.filled b
  obtain ⟨inZ,iz,wz,_⟩ := F.write a
  have nc := (F.read b).2
  have go := F.used le_rfl a b
  have ne : z ≠ r := by rintro rfl; exact (F.read b).1 wz
  by_cases same : w = z
  · exact same ▸ a
  by_cases init : G.IsInit w
  · exact (ad.no_read_init rf nc init wz inZ iz ne go).elim
  obtain ⟨m,c⟩ := (F.cover inW (.inr ww) init).resolve_right fun ⟨_,c⟩ => (F.read c).1 ww
  rcases Nat.lt_trichotomy m n with lt | rfl | gt
  · exact (ad.no_read_overwritten rf nc wz inZ (Ne.symm same) ne go (ad.co_of_cause ww wz ⟨_,inW,inZ⟩ same (F.again lt c a same))).elim
  · exact c
  · exact (ad.not_cause_rf rf nc (F.freed gt b c)).elim

theorem fed : G.wv w ≠ .leftover := by
  obtain ⟨_,rd,_,at_⟩ := ad.wf.rf_wf _ _ _ rf
  obtain ⟨n,b⟩ := (F.cover at_ (.inl rd) (Reads.not_init rd)).resolve_left fun ⟨_,a⟩ => (F.write a).2.2.2.1 rd
  exact (F.write (F.source ad rf b)).2.2.2.2

end Refilled
end Lachesis.Exec
