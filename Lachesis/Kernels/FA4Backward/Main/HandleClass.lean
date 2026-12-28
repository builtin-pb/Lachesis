import Kernels.FA4Backward.Main.HandleOther
import Kernels.FA4Backward.Main.HandleTail

/-! # A census of possible handle and barrier actions

This argument uses control even on the prefix ending in a failed
meeting. It needs neither a successful allocation nor a winning
deallocator. A load is identified by the log index of its first
occurrence. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Handle
variable {r : Record} {i j m : Nat} {w : Bool}

theorem quiet (q : Quiet t r) : Avoid r := by
  rcases q with rfl|⟨unit,st,own,fields⟩
  · simp [Avoid]
  constructor
  · intro g hg e he l hl
    rw [own,List.mem_singleton] at hg
    subst g
    obtain ⟨v,_,o,n,z,rfl⟩ := fields e he
    change l ∈ History.paramBytes t.1.val v o n at hl
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
    rintro ⟨c,mem|bad|bad⟩
    · obtain ⟨j,_,ej⟩ := mem_sharedBytes.mp mem
      unfold FA4Causal.sm at ej
      simp at ej
    · cases (Prod.mk.inj bad).2
    · cases (Prod.mk.inj bad).2
  rw [unit]
  simp

def Possible (D : Setup S) (H : History S) (t : S.Thread) (i : Nat) (r : Record) : Prop :=
  Avoid r ∨ (∃ m, shape t (.alloc t) m r) ∨ Cut D H t i ∨
    ∃ pc m w, shape t (.barrier t pc 5 416 w) m r ∧ tid t < 416 ∧
      (warp t = 12 → w = true ∧ ∃ j < i, Grant H t j)

theorem possible (ok : H.Sound) (h : Active D t)
    (hr : (H.runs t)[i]? = some r) (pe : H.Present t i) : Possible D H t i r := by
  by_cases hw : warp t = 12
  · rcases (paths D).issuer_record (fun _ _ => issuer_path D) ok h hw hr pe with
      q | ⟨a,ha,m,b⟩ | g | ⟨⟨p,m,b⟩,prev⟩ | cut | out
    · exact .inl (quiet q)
    · exact .inl ((header_basic h a ha).outside h m r b)
    · exact .inr (.inl g)
    · exact .inr (.inr (.inr ⟨p,m,true,b,by unfold warp at hw; omega,fun _ => ⟨rfl,prev⟩⟩))
    · exact .inr (.inr (.inl cut))
    exact .inl out
  obtain ⟨pos,_,log⟩ := (paths D).logged ok h
  rcases log hr pe with q|⟨j,a,m,atJ,_,b,_⟩|⟨_,_,c,_⟩
  · exact .inl (quiet q)
  · rcases separated h hw atJ with clean|⟨p,w,rfl,ht,_⟩
    · exact .inl (clean m r b)
    exact .inr (.inr (.inr ⟨p,m,w,b,ht,fun e => (hw e).elim⟩))
  exact (hw c.issuer).elim

theorem Visit.present (v : Visit H t i w) (hc : H.Covered t i) : H.Present t i := by
  obtain ⟨pc,m,r,hr,hs,_⟩ := v
  obtain ⟨u,rfl⟩ := hs.1
  have hit := sync_head (t:=t) (m:=m) (pc:=pc) (x:=5) (ord:=false) (u:=u)
    (after:=counted t 5 416 w u) (test:=ArgOk 5 u.ins)
  obtain ⟨a,ha⟩ := hc (k:=0) (j:=0) (by rw [ownAt,hr]; exact hit)
  exact ⟨a,_,_,ha⟩

theorem load_present {v : Val} (hr : (H.runs t)[i]? = some (handleRead t v))
    (hc : H.Covered t i) : H.Present t i := by
  obtain ⟨a,ha⟩ := hc (k:=0) (j:=0)
    (y:=.acc ⟨sharedBytes (block t) 288 4,.read .weak .ret v⟩) (by rw [ownAt,hr]; rfl)
  exact ⟨a,0,_,ha⟩

end Handle
end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Handle.possible
