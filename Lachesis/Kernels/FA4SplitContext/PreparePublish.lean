import Kernels.FA4SplitContext.PrepareWord

/-! # Published words from the scheduler

The first byte identifies a whole store. Even an incomplete call in
which the count already has a unique writer must use that count.
Publication for complete lanes additionally rules out foreign stores
using the later launches' address bounds. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {w : H.E} {x : Buffer} {b i : Nat}

theorem cell_fp (ht : t.1.val = 0)
    (dest : x=.counter ∧ b=0 ∨ (x=.blocks ∨ x=.counts) ∧ b<c.batch)
    (ev : H.X.ev w = .own t (t,i) 0 (.acc ⟨cells c p b x,.write .weak (payload c b x % 2^32)⟩)) :
    H.X.fp w = (arrayBytes c p.ℓ x (4*b) 4).map (none,·) := by
  have size : 4*b+4 ≤ c.bytes x := by
    rcases dest with ⟨rfl,rfl⟩|⟨rfl|rfl,live⟩
    · exact le_rfl
    all_goals change 4*b+4 ≤ 4*c.batch; omega
  have addr : cells c p b x = (arrayBytes c p.ℓ x (4*b) 4).map (some t.1.val,·) := by
    rcases dest with ⟨rfl,rfl⟩|⟨rfl|rfl,live⟩ <;> rw [ht] <;> rfl
  rw [addr] at ev
  exact H.array_fp size ev

theorem byte_zero (H : History c S p f a) (x : Buffer) (b : Nat) :
    arrayLoc c p.ℓ x (4*b) ∈ arrayBytes c p.ℓ x (4*b) 4 :=
  List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩

theorem reset (F : Frame H) (ended : Ended H) :
    ∃ (z : H.E) (t : S.Thread), t.1.val = 0 ∧ H.X.thOf z = some t ∧
      H.X.Writes z ∧ ¬H.X.IsInit z ∧ H.X.fp z = (arrayBytes c p.ℓ .counter 0 4).map (none,·) ∧
      H.X.wv z = .num 0 ∧ ∀ w l, H.X.Writes w → ¬H.X.IsInit w → H.X.In w (none,l) →
        l ∈ arrayBytes c p.ℓ .counter 0 4 → (H.X.ctaOf w).1 = 0 → w = z := by
  have dest : Buffer.counter=.counter ∧ (0:Nat)=0 := ⟨rfl,rfl⟩
  obtain ⟨z,t,i,ht,_,ev⟩ := wrote F ended (.inl dest)
  have wr : H.X.Writes z := by rw [Writes,acc?,ev]; rfl
  have fp := cell_fp ht (.inl dest) ev
  refine ⟨z,t,ht,by simp [thOf,ev],wr,not_init_own ev,fp,by rw [wv,acc?,ev]; rfl,?_⟩
  intro w l ww ni hit hl cta
  refine unique F (x:=.counter) (b:=0) le_rfl hl (byte_zero H _ 0) ww ni hit cta wr
    (not_init_own ev) ?_ ?_
  · rw [In,fp]
    exact List.mem_map.mpr ⟨_,byte_zero H _ 0,rfl⟩
  rw [ctaOf_own ev,H.cta_location,ht]

theorem not_written (F : Frame H)
    (hx : x=.cuQ ∨ x=.cuK) (hb : b ≤ c.batch) (only : Private H x b) :
    ∀ w l, H.X.Writes w → H.X.In w (none,l) → l ∈ arrayBytes c p.ℓ x (4*b) 4 →
      H.X.IsInit w := by
  intro w l wr hit hl
  by_contra ni
  obtain ⟨t,who,cta⟩ := H.by_thread ni
  obtain ⟨_,_,_,ev,dest⟩ := writer F (cta.symm.trans (only w l wr ni hit hl)) who wr
  rw [In,fp_own ev] at hit
  obtain ⟨y,cond,_,sz,mem⟩ := dest.external H hit
  have size : 4*b+4 ≤ c.bytes x := by
    rcases hx with rfl|rfl <;> change 4*b+4 ≤ 4*(c.batch+1) <;> omega
  obtain rfl := (H.overlap size sz hl mem).1
  rcases cond with ⟨rfl,_⟩|⟨rfl|rfl,_⟩ <;> simp at hx

theorem bytes (H : History c S p f a) (hx : x=.blocks ∨ x=.counts) (hb : b<c.batch) :
    bytesAt f.ℓ (c.base x+4*b) 4 = some (arrayBytes c p.ℓ x (4*b) 4) := by
  have size : 4*b+4 ≤ c.bytes x := by
    rcases hx with rfl|rfl <;> change 4*b+4 ≤ 4*c.batch <;> omega
  simpa only [bytesAt,KLaunch.allocLoc,H.contract.same.1] using H.bytes x size

theorem deliver (F : Frame H) (ht : t.1.val = 0)
    (hb : b<c.batch) (hx : x=.blocks ∨ x=.counts)
    (ev : H.X.ev w = .own t (t,i) 0 (.acc ⟨cells c p b x,.write .weak (payload c b x % 2^32)⟩))
    (only : Private H x b) :
    Once f.ℓ H.X (0,0) (c.base x+4*b) 4 (payload c b x) ∧
    ∀ l ∈ arrayBytes c p.ℓ x (4*b) 4, ∀ w, H.X.Writes w → ¬H.X.IsInit w →
      H.X.In w (none,l) → H.X.IsThread w := by
  have size : 4*b+4 ≤ c.bytes x := by
    rcases hx with rfl|rfl <;> change 4*b+4 ≤ 4*c.batch <;> omega
  have fit : payload c b x < 2^32 := by
    rcases hx with rfl|rfl
    · have := (H.contract.nq_bounds hb).2
      simp only [payload,Call.m]; omega
    exact ((H.contract.count_bounds b).2.trans H.contract.splits_bounds.2).trans_lt (by decide)
  have fp := cell_fp ht (.inr ⟨hx,hb⟩) ev
  have wr : H.X.Writes w := by rw [Writes,acc?,ev]; rfl
  have zero : t.2.1.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (limits H ht).1)
  have bs := bytes H hx hb
  have distinct : (H.X.fp w).Nodup := by
    rw [fp]
    exact (bytesAt.distinct bs).map (fun _ _ h => (Prod.mk.inj h).2)
  have slice : ∀ j l, (arrayBytes c p.ℓ x (4*b) 4)[j]? = some l →
      (H.X.fp w)[0+j]? = some (none,l) := by
    intro j l hj
    rw [fp,Nat.zero_add,List.getElem?_map,hj]; rfl
  have sole : ∀ l ∈ arrayBytes c p.ℓ x (4*b) 4, ∀ d, H.X.Writes d → ¬H.X.IsInit d →
      H.X.In d (none,l) → d=w := by
    intro l hl d hd ni hit
    refine unique F size hl hl hd ni hit (only d l hd ni hit hl) wr (not_init_own ev) ?_ ?_
    · rw [In,fp]
      exact List.mem_map.mpr ⟨_,hl,rfl⟩
    rw [ctaOf_own ev,H.cta_location,ht]
  have pub := H.publish ev bs distinct slice sole
  rw [ht,zero,Nat.mod_eq_of_lt fit,Nat.field,pow_zero,Nat.div_one,
    Nat.mod_eq_of_lt (show payload c b x < 256^4 from fit)] at pub
  exact pub

theorem publication_of (F : Frame H) (ended : Ended H)
    (hb : b<c.batch) (x : Buffer) (hx : x=.blocks ∨ x=.counts) (only : Private H x b) :
    Once f.ℓ H.X (0,0) (c.base x+4*b) 4 (payload c b x) ∧
    ∀ l ∈ arrayBytes c p.ℓ x (4*b) 4, ∀ w, H.X.Writes w → ¬H.X.IsInit w →
      H.X.In w (none,l) → H.X.IsThread w := by
  obtain ⟨_,_,_,ht,_,ev⟩ := wrote F ended (.inr ⟨hx,hb⟩)
  exact deliver F ht hb hx ev only

theorem published (F : Frame H) (b : Nat) (hb : b<c.batch) (d : Nat)
    (given : Once f.ℓ H.X (0,0) (c.base .counts+4*b) 4 d) : c.count b = d := by
  refine Once.unique (who:=(0,0)) ?_ given
  obtain ⟨ls,bs,_,written⟩ := given
  obtain rfl := Option.some.inj (bs.symm.trans (bytes H (.inr rfl) hb))
  have only : Private H .counts b := by
    intro w l wr ni hit hl
    obtain ⟨u,_,_,_,cta,sole⟩ := written l hl
    rw [sole w wr ni hit,cta]
  have first := byte_zero H .counts b
  obtain ⟨w,wr,ni,hit,cta,_⟩ := written _ first
  obtain ⟨t,who,id⟩ := H.by_thread ni
  have ht : t.1.val=0 := by rw [← id,cta]
  have size : 4*b+4 ≤ c.bytes .counts := by change 4*b+4 ≤ 4*c.batch; omega
  obtain ⟨_,⟨P⟩⟩ := path H ht
  obtain ⟨eq,i,_,ev,_⟩ := on_word F ht who wr hit P size first
  rw [eq] at ev
  exact (deliver F ht hb (.inr rfl) ev only).1

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.published
#print axioms Lachesis.FA4SplitContext.Prepare.publication_of
#print axioms Lachesis.FA4SplitContext.Prepare.reset
