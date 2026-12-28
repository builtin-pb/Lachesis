import Kernels.FA4Backward.Pre.SafePath
import Kernels.FA4Backward.Pre.SafeAnswer
import Kernels.FA4Backward.Pre.SafeEvents

/-! # Pending warp counters

Data steps cannot block. A pending counter wait certifies the earlier
arrival even if the shuffle never answered on the selected lane. -/

namespace Lachesis.Backward
open Front Exec Setup Script
open AllReduce (readVec writeVec)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j k m n pc x : Nat}
    {r : Record} {y : Ev Place} {σ : Stall S} {b : σ.E} {u : Told} {q : Fin 32}
    {H : History S}

namespace Script

def Direct (y : Ev Place) : Prop :=
  ∀ a, y = .acc a → (∃ v, a.op = .read .weak .ret v) ∨ ∃ v, a.op = .write .weak v

theorem Direct.quiet (h : Quiet t r) (mem : y ∈ r.own.flatten) : Direct y := by
  rcases h with rfl|⟨_,_,head,fetch⟩
  · simp at mem
  rw [head,List.flatten_singleton] at mem
  obtain ⟨_,_,_,_,_,rfl⟩ := fetch _ mem
  intro a he
  cases he
  exact .inl ⟨_,rfl⟩

theorem Direct.read {ls} (mem : y ∈ (readVec ls .weak u).own.flatten) : Direct y := by
  obtain ⟨st,hs,hy⟩ := List.mem_flatten.mp mem
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hy
  rintro a eq
  cases eq
  exact .inl ⟨_,rfl⟩

theorem Direct.write {ls vs} (mem : y ∈ (writeVec ls .weak n vs).own.flatten) : Direct y := by
  obtain ⟨st,hs,hy⟩ := List.mem_flatten.mp mem
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hy
  rintro a eq
  cases eq
  exact .inr ⟨_,rfl⟩

theorem Direct.unblocked (d : Direct y) (ev : σ.X.ev b = .own t (t,i) k y)
    (wait : σ.Waiting t b) : False := by
  have bad := wait.1.2.1
  cases y <;> simp [blocks,acc?,ev] at bad
  case acc a =>
    rcases d a rfl with ⟨_,op⟩|⟨_,op⟩ <;> simp [op,Op.blocks] at bad

theorem member (h : (r.own[k]?).bind (·[j]?) = some y) : y ∈ r.own.flatten := by
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩

end Script

namespace Pre

theorem Shape.split {a : Act} (shape : Shape D t a m r) (mem : y ∈ r.own.flatten) :
    Direct y ∨ a = .shuffle m ∧ table t m r := by
  cases a <;> simp only [Shape] at shape
  case start | exit =>
    subst r
    simp [grid,exitRecord] at mem
    subst y
    exact .inl (by intro a; nofun)
  case signal =>
    obtain ⟨_,rfl⟩ := shape
    simp [signal] at mem
    subst y
    exact .inl (by intro a; nofun)
  case saved =>
    obtain ⟨_,rfl⟩ := shape
    exact .inl (Direct.read mem)
  case input =>
    obtain ⟨_,_,_,rfl⟩ := shape
    exact .inl (Direct.read mem)
  case shuffle =>
    obtain ⟨rfl,v,w,rfl⟩ := shape
    exact .inr ⟨rfl,v,w,rfl⟩
  case dot | stat =>
    obtain ⟨_,rfl⟩ := shape
    exact .inl (Direct.write mem)
  case zero =>
    subst r
    exact .inl (Direct.write mem)

end Pre

def History.Arrived (H : History S) (t : S.Thread) (m : Nat) :=
  ∃ a q k s v, H.X.ev a = .own t q k
    (.acc ⟨[(S.prog.env t).meet full m],.rmw s .rendezvousArrive none v⟩)

open private same_site from Kernels.FA4Backward.Shuffle in
theorem History.arrived_shuffle (hr : (H.runs t)[i]? = some (shuffleRecord t m pc x q u))
    (cov : H.Covered t i) (pass : ShflReply (shuffleRecord (S:=S) t m pc x q u)) :
    H.Arrived t m := by
  have yes : MeetOk ({pc := pc, meets := m} : Lachesis.Flow.State) u.ins = true :=
    same_site rfl (shuffle_reply.mp pass)
  have pos : ownAt H.runs t i 0 1 = some (.acc ⟨[(S.prog.env t).meet full m],
      .rmw .weak .rendezvousArrive none (u.own 0)⟩) := by
    rw [ownAt,hr,shuffleRecord]
    dsimp only
    rw [ite_eq_left yes]
    split <;> rfl
  obtain ⟨a,ha⟩ := cov pos
  exact ⟨a,_,_,_,_,ha⟩

namespace Stall

def WarpWait (σ : Stall S) (t : S.Thread) (m : Nat) : Prop :=
  σ.H.Arrived t m ∧ ∃ b i v, σ.X.Blocked σ.D σ.G b ∧
    σ.X.ev b = .own t (t,i) 1 (.acc ⟨[(S.prog.env t).meet full m],
      .read .weak (.wait (.reached ((S.prog.env t).peers full))) v⟩)


theorem shuffle_wait (wait : σ.Waiting t b) (blocked : σ.X.Blocked σ.D σ.G b)
    (ev : σ.X.ev b = .own t (t,i) k y)
    (hr : (σ.runs t)[i]? = some (shuffleRecord t m pc x q u))
    (hy : ((shuffleRecord (S:=S) t m pc x q u).own[k]?).bind (·[j]?) = some y) :
    σ.WarpWait t m := by
  have bad := wait.1.2.1
  cases y <;> try (simp [blocks,acc?,ev] at bad; done)
  case acc a =>
    rcases Slots.access hy with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · simp [blocks,acc?,ev,Op.blocks] at bad
    refine ⟨?_,b,i,_,blocked,ev⟩
    have pos : ownAt σ.runs t i 0 1 = some (.acc ⟨[(S.prog.env t).meet full m],
        .rmw .weak .rendezvousArrive none (u.own 0)⟩) := by
      rw [ownAt,hr]
      unfold shuffleRecord at hy ⊢
      dsimp only at hy ⊢
      split
      · split <;> rfl
      · split at hy
        · contradiction
        cases hy
    obtain ⟨e,he⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,by decide⟩) pos
    exact ⟨e,_,_,_,_,he⟩

end Stall
end Lachesis.Backward
#print axioms Lachesis.Backward.Stall.shuffle_wait
