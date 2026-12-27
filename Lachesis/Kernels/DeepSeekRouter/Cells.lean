import Kernels.DeepSeekRouter.Readback
import Kernels.DeepSeekRouter.Cluster.Layout
import Kernels.DeepSeekRouter.Threads

/-! # Exact shared-word addresses across the eight CTAs -/

namespace Lachesis.Router.Cluster.Region
open Front Exec

variable {r s : Region} {c d i j b p : Nat} {l : Location}

theorem byte_eq :
    r.byte c i = s.byte d j ↔ r = s ∧ c = d ∧ i = j := by
  simp only [byte,Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq,true_and,and_true]
  constructor
  · rintro ⟨h,a,q⟩
    exact ⟨Classical.byContradiction fun ne => distinct ne h,a,q⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

theorem mem : l ∈ r.word c i ↔ ∃ b < 4, r.byte c (4*i+b) = l := by
  simp [word,bytes]

theorem disjoint (h : l ∈ r.word c i) (h' : l ∈ s.word d j) :
    r = s ∧ c = d ∧ i = j := by
  obtain ⟨b,hb,rfl⟩ := mem.mp h
  obtain ⟨p,hp,hp'⟩ := mem.mp h'
  obtain ⟨rfl,rfl,eq⟩ := byte_eq.mp hp'
  exact ⟨rfl,rfl,by omega⟩

theorem word_eq : r.word c i = s.word d j ↔ r = s ∧ c = d ∧ i = j := by
  refine ⟨fun e => ?_,by rintro ⟨rfl,rfl,rfl⟩; rfl⟩
  have h : r.byte c (4*i+0) ∈ r.word c i := mem.mpr ⟨0,by decide,rfl⟩
  exact disjoint h (e ▸ h)

@[simp] theorem length (r : Region) (c i : Nat) : (r.word c i).length = 4 := by
  simp [word,bytes]

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {e : H.E}

theorem fp {t q h op} (ev : H.X.ev e = .own t q h (.acc ⟨r.word c i,op⟩)) :
    H.X.fp e = r.word c i := by
  rw [fp_own ev]
  simp only [Ev.fp,word,bytes,byte,List.map_map]
  exact List.map_congr_left fun _ _ => rfl

theorem space (H : History g S A B) (h : l ∈ r.word c i) : H.X.space l = .shared := by
  obtain ⟨_,_,rfl⟩ := mem.mp h
  let κ : Fin S.launches.length := ⟨1,by rw [H.launches_two]; decide⟩
  exact (H.own_space κ (v:=.byte r.decl.name (some (c,none)) _) (by intros; simp)).trans rfl

theorem bits (H : History g S A B) (h : l ∈ r.word c i) : (H.X.space l).bits = 8 := by
  rw [space H h]; rfl

end Lachesis.Router.Cluster.Region
