import Kernels.GemmFp4.Transfer

/-! # No repeated addresses in a clipped output tile -/
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

/-- An output byte or one past the edge of the matrix. -/
def outputAt (b M N : Nat) (x y : Int) (j : Nat) : Option Nat :=
  let i := swizzled 4 j
  let c := x + ((i % 64 / 2 : Nat) : Int)
  let r := y + ((i / 64 : Nat) : Int)
  if (0 ≤ c ∧ c < N) ∧ (0 ≤ r ∧ r < M) then some (b + (2 * (c.toNat + r.toNat * N) + i % 2)) else none

theorem output_at {b M N j : Nat} {x y : Int} (hj : j < 8192) :
    boxByte (output b M N) 2 4 [x,y] j = outputAt b M N x y j := by
  have lt := swizzled_lt (w := 4) (total := 8192) (by decide) (by decide) (by decide) hj
  simp only [boxByte,outputAt,output,taken,digits,List.modifyHead_cons,List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
    List.sum_cons,List.sum_nil,Nat.div_one,Nat.mul_one,Nat.reduceAdd,Nat.reduceSub,Nat.cast_one,Int.ediv_one]
  generalize swizzled 4 j = i at lt ⊢
  refine ite_map (by simp; omega) fun h => ?_
  rw [show i / 2 % 32 = i % 64 / 2 by omega,show i / 2 / 32 % 128 = i / 64 by omega]
  ring

theorem box_once {b M N sh : Nat} {x y : Int} {ps : List (Option Nat × Nat)}
    (h : (output b M N).bytes [x,y] sh = some ps) (al : sh % 512 = 0) :
    (ps.filterMap (·.1)).Nodup := by
  rw [((((output_lays al).congr fun _ => output_at) _ h).filterMap _).nodup_iff,List.filterMap_map]
  refine List.nodup_range.filterMap fun j j' u hj hj' => ?_
  simp only [Function.comp,outputAt,Option.mem_def,Option.ite_none_right_eq_some,Option.some.injEq] at hj hj'
  obtain ⟨⟨a,r⟩,e⟩ := hj
  obtain ⟨⟨a',r'⟩,e'⟩ := hj'
  suffices swizzled 4 j = swizzled 4 j' by
    rw [← swizzled_twice (w := 4) (x := j) (by decide) (by decide),this,swizzled_twice (by decide) (by decide)]
  generalize swizzled 4 j = i at *; generalize swizzled 4 j' = i' at *
  have pos : 0 < N := by omega
  have lo : (x + ↑(i % 64 / 2)).toNat < N := by omega
  have lo' : (x + ↑(i' % 64 / 2)).toNat < N := by omega
  have eq : (x + ↑(i % 64 / 2)).toNat + (y + ↑(i / 64)).toNat * N =
      (x + ↑(i' % 64 / 2)).toNat + (y + ↑(i' / 64)).toNat * N := by omega
  have row := congrArg (· / N) eq
  simp only [Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt lo,Nat.div_eq_of_lt lo'] at row
  rw [show i / 64 = i' / 64 by omega] at eq
  omega

theorem mapM_once {α β : Type} {f : α → Option β} (inj : ∀ {a b c}, f a = some c → f b = some c → a = b) : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.Nodup → ys.Nodup
  | [], ys, h, _ => by cases h; exact List.nodup_nil
  | x :: xs, ys, h, once => by
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hz,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨no,once⟩ := List.nodup_cons.mp once
    refine List.nodup_cons.mpr ⟨fun m => ?_,mapM_once inj hz once⟩
    obtain ⟨x',hx,e⟩ := mapM_mem hz _ m
    exact no (inj hy e ▸ hx)


theorem output_loc {ℓ : KLaunch} {t : Thread ℓ} (n : Nat) :
    ((ℓ.prog text.program).env t).locate (.sp .global) 1 n = ℓ.allocLoc 1 n := by
  have empty : text.program.V.vars.filter (·.space == .global) = [] := by decide +kernel
  change ℓ.locate text.program t.1 t.2 (.sp .global) 1 n = _
  simp only [KLaunch.locate, Vars.locateIn, text.program.vars_locate _ (sp := .global) (by decide)]
  rw [Vars.locate, empty]
  rfl

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.box_once
