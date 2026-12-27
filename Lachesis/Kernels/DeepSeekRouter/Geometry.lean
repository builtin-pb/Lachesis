import Kernels.DeepSeekRouter.Threads
import Kernels.DeepSeekRouter.Words
import Kernels.DeepSeekRouter.Producer.Addresses

/-! # Address identity within one selection CTA -/

namespace Lachesis.Router.Producer
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {t u : S.Thread}
    {i j : Nat} {l : Location} {H : History g S A B} {e : H.E}

theorem leader_eq (h : t.1 = u.1) (hr : row t = row u) (hg : group t = group u)
    (hl : isLeader t) (hr' : isLeader u) : t = u := by
  have eq : leader t = leader u := by unfold leader; rw [congrArg (fun x : Fin S.launches.length => S.launches[x]) h,hr,hg]
  have l : lane t = lane u :=
    (Eq.symm hl).trans ((congrArg Fin.val eq).trans hr')
  unfold lane at l; unfold group at hg
  exact thread_ext (congrArg Fin.val h) hr (by change tid t = tid u; omega)

def tableNo (n : Nat) := if n < 256 then 0 else if n < 512 then 1 else 2
def index (n : Nat) := if n < 256 then n else if n < 512 then n-256 else n-512

theorem shared_mem :
    l ∈ sharedWord (S:=S) t i ↔ ∃ b < 4,
      (some t.1.val,Loc.byte (shared S.launches[t.1].d (tableNo i)).name (some (row t,none))
        (4*index i+b)) = l := by
  unfold sharedWord tableNo index
  split_ifs <;> simp

theorem shared_fp {q k op}
    (ev : H.X.ev e = .own t q k (.acc ⟨sharedWord (S:=S) t i,op⟩)) :
    H.X.fp e = sharedWord (S:=S) t i := by
  rw [fp_own ev]
  unfold sharedWord
  split_ifs <;> simp only [Ev.fp,List.map_map] <;> exact List.map_congr_left fun _ _ => rfl

theorem shared_bits (H : History g S A B) (hl : l ∈ sharedWord (S:=S) t i) :
    (H.X.space l).bits = 8 := by
  obtain ⟨_,_,rfl⟩ := shared_mem.mp hl
  rw [H.own_space t.1 (by intros; simp)]
  rfl

theorem same_word (h : t.1 = u.1) (hr : row t = row u) (i : Nat) :
    sharedWord (S:=S) t i = sharedWord (S:=S) u i := by
  unfold sharedWord; rw [congrArg (fun x : Fin S.launches.length => S.launches[x]) h,congrArg Fin.val h,hr]

theorem shared_inj (H : History g S A B) (ht : t.1.val = 0)
    (hl : l ∈ sharedWord (S:=S) t i) (hm : l ∈ sharedWord (S:=S) u j) :
    t.1 = u.1 ∧ row t = row u ∧ i = j := by
  obtain ⟨b,hb,rfl⟩ := shared_mem.mp hl
  obtain ⟨c,hc,h⟩ := shared_mem.mp hm
  simp only [Prod.mk.injEq,Option.some.injEq,Loc.byte.injEq,and_true] at h
  obtain ⟨h,hn,hr,ho⟩ := h
  have same := Fin.ext h
  refine ⟨same.symm,hr.symm,?_⟩
  rw [congrArg (fun x : Fin S.launches.length => S.launches[x]) same] at hn
  have nodup := (layout H ht).2.2.2
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nodup
  unfold tableNo at hn; unfold index at ho
  split_ifs at hn ho
  all_goals
    first
      | omega
      | exact (nodup.1.1 hn).elim
      | exact (nodup.1.2 hn).elim
      | exact (nodup.2.1 hn).elim
      | exact (nodup.1.1 hn.symm).elim
      | exact (nodup.1.2 hn.symm).elim
      | exact (nodup.2.1 hn.symm).elim

theorem local_eq (hl : l ∈ localWord (S:=S) t i) (hm : l ∈ localWord (S:=S) u j) :
    t = u ∧ i = j := by
  obtain ⟨b,hb,rfl⟩ := local_mem.mp hl
  obtain ⟨c,hc,h⟩ := local_mem.mp hm
  simp only [Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq] at h
  exact ⟨thread_ext h.1.symm h.2.2.1.1.symm h.2.2.1.2.symm,by omega⟩

end Lachesis.Router.Producer
