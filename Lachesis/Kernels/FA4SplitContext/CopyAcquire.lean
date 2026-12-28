import Kernels.FA4SplitContext.CopyMap
import Kernels.FA4SplitContext.MapChange

/-! # After replacing the V descriptor the entire warp acquires it -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n : Nat} {r : Regs} {tail : List (Entry (Option Nat × Loc))}

theorem acquire (H : History c S p f a) (ht : t.1.val = 1)
    (reg : r.lookup 659 = some (c.base .maps + 128*t.2.1.val))
    (next : Walk (S.prog.env t) n 1179 m r tail) :
    Walk (S.prog.env t) (n+2) 1177 m r
      (fenceAt 1177 (.tmapAcquire (c.base .maps + 128*t.2.1.val)) :: tail) := by
  have text := Tile.text H ht
  obtain ⟨len,_,slot⟩ := map_slot H ht
  let address := c.base .maps + 128*t.2.1.val
  let e := S.prog.env t
  have room : address < 2^64 := by have := slot.room; unfold address; omega
  have arg : opd 0 r (.disp 659 64 0) = some address := by
    rw [opd,reg]
    change some (ofInt 64 ((address : Int) + 0)) = some address
    rw [add_zero,ofInt_nat room]
  have first := H.array_bytes .maps t (.inr rfl) (off:=128*t.2.1.val)
    (by decide : 0 < 1) (Nat.mod_one _) (by change _ ≤ 128*c.slots; omega)
  have al : (e.locate (.sp .global) 1 address).isSome := (maps_aligned first.1).1
  have got : e.bytes (.sp .global) 1 128 address = some (workspace c p.ℓ t.2.1.val 0 128) := by
    simp only [Env.bytes,al,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
    exact (maps_aligned slot.whole).2
  have start (s : State) (hs : At (fun _ => True) s 1177 m r) (u : Told) (d : Pick) :
      Instr.step e s u d (.tmapAcquire (.disp 659 64 0)) =
        some (⟨[[.fence (.tmapAcquire address)]],[]⟩,s.adv) := by
    simp only [e,Instr.step,hs.kn.opd text arg,show (S.prog.env t).bytes (.sp .global) 1 128 address = _ from got,Option.bind_eq_bind,Option.bind_some,guard,
      Option.isSome_some,↓reduceIte]
    rfl
  have pre (s : State) (hs : At (fun _ => True) s 1178 m r) (u : Told) (d : Pick) :
      Instr.step e s u d (.prefetchMap (.disp 659 64 0)) = some (⟨[],[]⟩,s.adv) := by
    simp only [e,Instr.step,hs.kn.opd text arg,address,slot.whole,Option.bind_eq_bind,Option.bind_some,
      guard,Option.isSome_some,or_true,true_or,↓reduceIte]
    rfl
  refine act text rfl rfl (fun s hs => ⟨.all,.all,_,_,start s hs _ _⟩) ?_
  rintro s out z hs ⟨u,d,h⟩
  rw [start s hs] at h
  cases h
  refine ⟨rfl,fun _ => ⟨_,_,hs.next,?_⟩⟩
  refine Go.silent (pc':=1179) text rfl rfl (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,pre s hs _ _⟩) ?_
  rintro s' out' z' hs' ⟨u',d',h'⟩
  rw [pre s' hs'] at h'
  cases h'
  exact ⟨rfl,_,hs'.next,next⟩

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.acquire
