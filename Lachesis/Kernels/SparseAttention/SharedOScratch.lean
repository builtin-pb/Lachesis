import Kernels.SparseAttention.SharedOBasic

/-! # Score and scalar turns from their actual accesses -/

namespace Lachesis.SparseAttention.Memory.Panel.Checks
open Front Soft

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {x y w b i n p : Nat} {a : Slot} {q : Tree} {next : Told → Pick → Tree}

theorem scratch (fits : ∀ u < w, a.Fits t (sm t.1 (b+u)))
    (hi : 196608 ≤ b)
    (turn : match a with
      | .score _ => x%2 = 1
      | .scalar h => (x/2 + (if h = 229664 then 4 else 0))%5 = y%5)
    (more : Checks H t (base x y) q) :
    Checks H t (base x y) (Tree.store w [smBytesAt t.1 b w] [n] q) := by
  refine record (by simp) ?_ ?_ (fun _ => trivial) more
  · intro _
    refine ⟨?_,by simp [Bulk],by simp [Quiet,Named.Mark],by simp [Bell]⟩
    rintro ⟨fp,v,h,_,c,z,hz,hit⟩
    cases h
    obtain ⟨u,_,eq⟩ := List.mem_map.mp hit
    have := (Loc.byte.inj eq).2.2
    omega
  · rintro _ a' ⟨xs,h,mem⟩ _ c z _ hit
    cases h
    cases List.mem_singleton.mp mem
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp hit
    exact .store rfl ⟨a,eq ▸ fits u (List.mem_range.mp hu),by cases a <;> exact turn⟩

theorem scalarRead (hb : b = 229664 ∨ b = 230176)
    (turn : (x/2 + (if b = 229664 then 0 else 1))%5 = y%5)
    (more : ∀ u v, Checks H t (base x y) (next u v)) :
    Checks H t (base x y)
      (.ask (Tree.read [smBytesAt t.1 (b+other t) 4] (fun _ _ => True)) next) := by
  refine readAt ?_ more
  intro l h c z _ hit r v
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp hit
  obtain ⟨_,ct,pos⟩ := Loc.byte.inj eq
  exact .load (Prod.mk.inj (Option.some.inj ct)).1
    (.inr ⟨b,hb,u,List.mem_range.mp hu,pos.symm,turn⟩)

theorem halves {g : Nat → Nat → Tree} (hi : i < 8) (turn : x%2 = 0)
    (more : ∀ v l, Checks H t (base x y) (g v l)) :
    Checks H t (base x y) (Tree.softRead t i g) := by
  refine readAt ?_ (fun _ _ => more _ _)
  intro l hl c z _ hit r v
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp hit
  obtain ⟨_,ct,pos⟩ := Loc.byte.inj eq
  have := List.mem_range.mp ha
  have := List.mem_range.mp hu
  exact .load (Prod.mk.inj (Option.some.inj ct)).1
    (.inl ⟨i,hi,a*8+u,by omega,by omega,turn⟩)

end Lachesis.SparseAttention.Memory.Panel.Checks
#print axioms Lachesis.SparseAttention.Memory.Panel.Checks.scratch
