import Kernels.FA4SplitContext.PrepareMemory
import Kernels.FA4SplitContext.PrepareBegin
import Proofs.Kit.Warp.Count

/-! # Launch zero's four-byte addresses in the three-launch program -/

namespace Lachesis.FA4SplitContext.Prepare
open Front

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}

def cells (c : Call) (p : Launched) (b : Nat) (x : Buffer) : List (Option Nat × Loc) :=
  (arrayBytes c p.ℓ x (if x = .counter then 0 else 4*b) 4).map (some 0, ·)

def scratch : List (Option Nat × Loc) :=
  (List.range 4).map fun j => (some 0,.byte "__dynamic_shmem__0" (some (0,none)) j)

theorem threads (H : History c S p f a) (ht : t.1.val = 0) :
    S.launches[t.1].ℓ.nthreads = 32 := by
  rw [KLaunch.nthreads,(shape H ht).2.2]
  rfl

theorem full_size (H : History c S p f a) (ht : t.1.val = 0) :
    (S.prog.env t).ctaSize = 32 ∧ (S.prog.env t).peers full = 32 := by
  have size := threads H ht
  have hw := Warp.peers (d:=S.launches[t.1].d)
    (show S.launches[t.1].ℓ.nthreads % 32 = 0 by rw [size]) t.2
  obtain ⟨κ,x,y⟩ := t
  simp only [Launches.prog]
  split <;> refine ⟨?_,hw⟩ <;>
    change 32 * ((S.launches[κ].ℓ.nthreads + 31) / 32) = 32 <;> rw [size]

theorem local_word (H : History c S p f a) (ht : t.1.val = 0) :
    (S.prog.env t).bytes (.sp .shared) 4 4 1024 = some scratch := by
  have cta : t.2.1.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (limits H ht).1)
  simp only [Env.bytes,History.locate,first H ht,kernel H,H.contract.prepare.2.2.1,
    KLaunch.locate,KLaunch.clusters,H.contract.prepare.1,(H.contract.device p (by simp)).2.2.2.2.2,
    cta,ht]
  rfl

theorem at_word (H : History c S p f a) (ht : t.1.val = 0)
    (x : Buffer) (hx : Call.alignment x = 4)
    (off : Nat) (hal : 4 ∣ off) (he : off + 4 ≤ c.bytes x) :
    (S.prog.env t).bytes (.sp .global) 4 4 (c.base x + off) =
      some ((arrayBytes c p.ℓ x off 4).map (some 0, ·)) := by
  have align : 4 ∣ c.base x := hx ▸ (H.contract.arrays x).1
  have L := (H.array_bytes x t (sp:=.sp .global) (.inr rfl) (n:=4) (off:=off)
    (by decide) (Nat.mod_eq_zero_of_dvd (dvd_add align hal)) he).1
  rwa [ht] at L

theorem layout (H : History c S p f a) (ht : t.1.val = 0) :
    Layout (S.prog.env t) c (tid t) (cells c p (tid t)) scratch := by
  obtain ⟨size,peers⟩ := full_size H ht
  refine ⟨lane H ht,size,peers,local_word H ht,?_,?_,?_⟩
  · exact at_word H ht .counter rfl 0 (dvd_zero _) le_rfl
  · intro h x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;>
      exact at_word H ht _ rfl (4*tid t) (dvd_mul_right _ _) (by change 4*tid t+4 ≤ 4*(c.batch+1); omega)
  · intro h x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;>
      exact at_word H ht _ rfl (4*tid t) (dvd_mul_right _ _) (by change 4*tid t+4 ≤ 4*c.batch; omega)

theorem launched (H : History c S p f a) (ht : t.1.val = 0) :
    Walk (S.prog.env t) 105 13 0 (loaded c p (tid t))
      (afterParams (S.prog.env t) c (tid t) (cells c p (tid t)) scratch) :=
  beginWarp H.contract H.first_admits (text H ht) (layout H ht)

end Lachesis.FA4SplitContext.Prepare
