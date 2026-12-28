import Kernels.FA4SplitContext.InitSites

/-! # Publication of every fresh synchronization word

The second arrival in the elected lane gives a common predecessor for
all uses after setup. Warp zero's elected lane is fixed across sites.
This includes the two mailbox words created after the first barrier. -/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare W15 Exec
open Dispatch (Location Record)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {x w i j pc m k : Nat} {y : Ev Location} {z : State}
  {d : H.E} {fp : List Location} {cap : MbCount}

def secondIndex (H : History c S p f a) : Fin S.launches.length := ⟨1,by simp [H.launches]⟩

def Leader (f : Launched) (t : S.Thread) :=
  t.2.2.val/32 = 0 ∧ Fin.ofNat 32 (f.ℓ.leader t.2.1.val 0 full) = (S.prog.env t).lane

theorem leader (H : History c S p f a) (ht : t.1.val = 1) :
    ∃ u : S.Thread, u.1 = t.1 ∧ u.2.1.val = t.2.1.val ∧ Leader f u := by
  let j := Fin.ofNat 32 (f.ℓ.leader t.2.1.val 0 full)
  let b : Fin S.launches[t.1].ℓ.nthreads := ⟨j.val,by
    rw [KLaunch.nthreads,(geometry H ht).2.1]
    exact lt_trans j.isLt (by decide)⟩
  let u : S.Thread := ⟨t.1,t.2.1,b⟩
  refine ⟨u,rfl,rfl,Nat.div_eq_of_lt j.isLt,Fin.ext ?_⟩
  rw [Tile.lane]
  exact (Nat.mod_eq_of_lt j.isLt).symm

theorem create (F : Frame H) (G : H.Barriers (secondIndex H)) (ht : t.1.val = 1)
    (ev : H.X.ev d = .own t (t,i) k y) (ord : 1 < H.barIndex t i)
    (tb : H.X.tcgen05 d = false) (pb : H.X.proxy d = .generic) (ad : H.X.address d = S.host.address fp)
    (mem : ∀ u : S.Thread, u.1.val = 1 → u.2.1.val = t.2.1.val → Leader f u →
      fresh pc fp cap ∈ startup c f u (u.2.2.val/32)) (early : key pc < key 177) :
    ∃ u : S.Thread, ∃ j b, u.1.val = 1 ∧ u.2.1.val = t.2.1.val ∧ Leader f u ∧
      H.X.ev b = .own u (u,j) 0 (.acc ⟨fp,.fresh cap⟩) ∧ H.X.Cause b d := by
  obtain ⟨u,hk,hc,lead⟩ := leader H ht
  have hu : u.1.val = 1 := (congrArg Fin.val hk).trans ht
  obtain ⟨r,arr,tag,path⟩ := H.prior_arrival G ht ev hk hc ord tb
  obtain ⟨j,_,bar,num,_,hr⟩ := H.bar_arrival t G ht arr
  obtain ⟨_,⟨P⟩⟩ := setupPath H hu
  have mark := second_site F P hu hr bar (num.symm.trans tag)
  obtain ⟨l,lt,_,_,_,hl,rfl,_⟩ := W15.earlier mark (startup_order ..)
    (List.mem_append_left _ (mem u hu hc lead)) early
  obtain ⟨b,hb⟩ := H.earlier hr (.inl lt) (k:=2) (m:=l) (n:=0) (j:=0)
    (z:=.acc ⟨fp,.fresh cap⟩) (by rw [ownAt,hl]; rfl)
  have po := CausalPo.ordinary (H.po hb hr (.inl lt))
    (by simp [tcgen05,hb]) (by simp [tcgen05,hr])
  exact ⟨_,_,_,hu,hc,lead,hb,H.ok.base_cause (po.base.trans path)
    (by simp [proxy,hb]) pb (by rw [ad,address,hb]; rfl)⟩

def mailPC (empty : Bool) := if empty then 175 else 167

theorem creates_mail {empty : Bool} (c : FA4SplitContext.Call) (hu : Leader f u) :
    fresh (mailPC empty) (shared u.2.1.val (offset empty) 8) (capacity empty)
      ∈ startup c f u (u.2.2.val/32) := by
  simp only [startup,hu.1,if_true,initWork,stageMail,hu.2]
  cases empty <;> simp [mailPC,offset,capacity]

end Lachesis.FA4SplitContext.Tile
