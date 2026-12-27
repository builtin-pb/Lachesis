import Kernels.AllReduce.Norm.Events
import Kernels.AllReduce.Meet.Accept

/-! # A norm warp has all 32 lanes

A completed warp adds 32 to either block barrier. Each lane contributes one arrival. For a path extended past its observed part, the rendezvous may be given offers from the same line. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread}

theorem cta (H : History S C) (hn : 8 ≤ t.1.val%16) : (S.prog.env t).ctaSize = 896 := by
  obtain ⟨_,_,_,block,_⟩ := H.contract.norming t.1 hn
  have size : S.launches[t.1].ℓ.nthreads = 896 := by rw [KLaunch.nthreads,block]; rfl
  suffices hs : (S.prog.env t).ctaSize = 32*((S.launches[t.1].ℓ.nthreads+31)/32) by rw [hs,size]
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem peers (H : History S C) (hn : 8 ≤ t.1.val%16) : (S.prog.env t).peers full = 32 := by
  obtain ⟨_,_,_,block,_⟩ := H.contract.norming t.1 hn
  have size : S.launches[t.1].ℓ.nthreads = 896 := by rw [KLaunch.nthreads,block]; rfl
  have lt := (H.norm_dims t hn).2
  have eq : (S.prog.env t).lanes = (S.launches[t.1].ℓ.env S.launches[t.1].d t.2.1 t.2.2).lanes := by
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  rw [Env.peers_full,eq,KLaunch.env_lanes,List.filter_eq_self.mpr]
  · rfl
  · intro q _
    rw [List.filter_eq_self.mpr]
    · exact full_names q
    intro k hk
    have := List.mem_range.mp hk
    exact decide_eq_true (by omega)

theorem weight_one (H : History S C) (hn : 8 ≤ t.1.val%16) : weight (S.prog.env t) = 1 := by
  rw [weight,peers H hn]
  split <;> rfl

theorem sync {s : State} {m : Nat} (H : History S C) (hn : 8 ≤ t.1.val%16)
    (hm : s.meets = m) (hs : s.pc = Meet.site (t.2.2.val/32) m) (x : Nat) (u : Told) :
    syncEvs (S.prog.env t) s full x false u = rendezvous (S := S) t m x u := by
  simp only [syncEvs,meetEv,hm,hs,peers H hn]
  rfl

theorem follows (t : S.Thread) (m x : Nat) (u : Told) (rest : List (List (Ev Location))) :
    Follows (S := S) t.1 ⟨rendezvous (S := S) t m x u ++ rest,[]⟩ := by
  constructor
  · intro a b v _ h
    simp [rendezvous,argumentRead] at h
  · intro l y ins h
    simp [rendezvous,refused] at h

def offer (s : State) (x : Nat) : Told :=
  { Told.all with ins := fun _ => some ⟨s.pc,x⟩ }

theorem meet_offer (s : State) (x : Nat) : MeetOk s (offer s x).ins = true :=
  Meet.all_offers (by intro i o h; cases h; simp)

theorem arg_offer (s : State) (x : Nat) : ArgOk x (offer s x).ins = true :=
  Meet.all_offers (by intro i o h; cases h; simp)

variable {T : Track (S.prog.env t) (Follows (S := S) t.1)}
    {i : Nat} {op : Instr Reg} {x : Nat} {r : Record} {z : State}

theorem picked (T : Track (S.prog.env t) (Follows (S := S) t.1))
    (line : (S.prog.env t).code[(T.state i).pc]? = some (none,op))
    (d : Instr.step (S.prog.env t) (T.state i) (offer (T.state i) x) .all op = some (r,z))
    (good : Follows (S := S) t.1 r) :
    ∃ u c, Instr.step (S.prog.env t) (T.state i) u c op = some (T.recd i, T.state (i+1)) ∧
      Follows (S := S) t.1 (T.recd i) := by
  obtain ⟨u,c,h⟩ := T.took line ⟨_,_,_,_,d⟩
  exact ⟨u,c,h,T.prefer i ⟨_,_,valid_of line d,good⟩⟩

end Lachesis.AllReduce.Norm
