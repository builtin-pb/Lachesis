import Kernels.FA4SplitContext.StreamEmptyBasis
import Kernels.FA4SplitContext.FBarClear

/-! # A grant or release of tensor memory always affects at least one cell -/
namespace Lachesis.FA4SplitContext.Verification.Foot
open Front Flow Tile
open Dispatch (Location Record)
open Corr.Fix.Output (atByte)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {x i n k : Nat} {r : Record} {s z : State} {env : Env Reg Location}
  {op : Instr Reg} {u : Told} {v : Pick}

private theorem span {ls : List Location} {addr : Nat}
    (kn : nUnits n = some k) (mem : env.span addr tmemLanes (unitCols * k) = some ls) :
    ls ≠ [] := by
  have pos : 0 < unitCols * k := by
    unfold nUnits at kn
    split at kn
    · rename_i hn
      cases kn
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
    contradiction
  intro h
  have len := Warp.mapM_length mem
  rw [h,List.length_nil] at len
  have ne : tmemAt addr 0 0 ∈ (List.range tmemLanes).flatMap (fun r => (List.range
      (unitCols*k)).map (tmemAt addr r)) := List.mem_flatMap.mpr
    ⟨0,List.mem_range.mpr (by decide),List.mem_map.mpr ⟨0,List.mem_range.mpr pos,rfl⟩⟩
  exact List.ne_nil_of_mem ne (List.length_eq_zero_iff.mp len.symm)

private theorem cells {cs : List (List Location)} {addr : Nat}
    (kn : nUnits n = some k)
    (mem : ([.own] : List (Side Location)).mapM (fun y => do
      (← env.span addr tmemLanes (unitCols*k)).mapM y.tm) = some cs) : cs.flatten ≠ [] := by
  have len := Warp.mapM_length mem
  obtain ⟨ls,hl⟩ := List.exists_mem_of_ne_nil cs (by intro hz; rw [hz] at len; cases len)
  obtain ⟨sd,hside,hq⟩ := mapM_mem mem _ hl
  obtain rfl := List.mem_singleton.mp hside
  obtain ⟨xs,hspan,hls⟩ := Option.bind_eq_some_iff.mp hq
  have sz := Warp.mapM_length hls
  have ne : ls ≠ [] := by
    intro he
    rw [he,List.length_nil] at sz
    exact span kn hspan (List.length_eq_zero_iff.mp sz.symm)
  obtain ⟨l,hin⟩ := List.exists_mem_of_ne_nil ls ne
  exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨ls,hl,hin⟩)

private theorem allocator {d : Nat} {rest : Unit → Option (List (List (Ev Location)))}
    {after : List (List (Ev Location))}
    (h : tcStep env s op d u v rest after = some (r,z))
    (before : ∀ l, rest () = some l → ∀ st ∈ l, ∀ e ∈ st, Own x e)
    (tail : ∀ st ∈ after, ∀ e ∈ st, Own x e) : Shape x r := by
  unfold tcStep at h
  dsimp only at h
  split at h
  · cases hre : rest () with
    | none => simp [hre] at h
    | some l =>
      rw [hre] at h
      refine meeting h ?_
      intro st hs
      rcases List.mem_append.mp hs with hs|hs
      · exact before l hre st hs
      exact tail st hs
  refine meeting h ?_
  intro st hs
  exact tail st (by simpa using hs)

variable {d cols : Src Reg}

set_option maxHeartbeats 900000 in
theorem grant (hp : env.pair=none)
    (h : Instr.step env s u v (.alloc d cols) = some (r,z)) : Shape x r := by
  have side : env.side = 0 := by unfold Env.side; rw [hp]; rfl
  have sides : env.sides = some [.own] := by unfold Env.sides; rw [hp]
  simp only [Instr.step,side,hp,sides,Option.bind_eq_bind,Option.bind_some,
    show ((0 : Nat) == 1) = false from rfl,Bool.false_eq_true,↓reduceIte,Option.toList_none,
    List.map_nil,List.nil_append,List.append_nil] at h
  obtain ⟨n,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,kn,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨la,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨addr,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ls,hls,h⟩ := Option.bind_eq_some_iff.mp h
  refine allocator h ?_ (by simp [Own,Marked])
  intro bs hb
  obtain ⟨_,_,hb⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨cs,hcs,hb⟩ := Option.bind_eq_some_iff.mp hb
  cases hb
  have ne := cells kn hcs
  have nw := width (k:=4) (by decide) hls
  rw [show (if v.num 1 = 0 then [] else [] : List (List (Ev Location))) = [] by split <;> rfl]
  simp [Own,Marked,ne,nw]

theorem release (h : Instr.step env s u v (.dealloc d cols) = some (r,z)) : Shape x r := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,kn,_,_,h⟩ := h
  refine allocator h ?_ ?_
  · intro bs hb
    obtain ⟨ls,hls,hb⟩ := Option.bind_eq_some_iff.mp hb
    cases hb
    simp [Own,Marked,span kn hls]
  intro st hs
  obtain rfl := Env.mem_peerWait hs
  simp [Own,Marked]

theorem relinquish (h : Instr.step env s u v .relinquish = some (r,z)) : Shape x r := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  refine allocator h ?_ ?_
  · intro bs hb
    cases hb
    simp [Own,Marked]
  intro st hs
  obtain rfl := Env.mem_peerWait hs
  simp [Own,Marked]

end Lachesis.FA4SplitContext.Verification.Foot
