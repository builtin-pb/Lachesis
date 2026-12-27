import Kernels.GatedDelta.NumLane
import Kernels.GatedDelta.NumRan
import Kernels.GatedDelta.Inverse

/-! # The diagonal blocks: eight lanes invert one, a row each

The files of the lanes in one: register `r` of lane `i` is `8 r + i`. A shuffle then is an edge as the others, and a
choice by a predicate that the lane's row settles is one too. -/

namespace Lachesis.GatedDelta
open Front Flow
open Lachesis.Float (bf16 f32 Arith)

theorem Calc.mul_comm {f : Float.Fmt} (hf : f = f32 ∨ f = bf16) {a b w : Nat} (h : Calc f .mul [a,b] w) : Calc f .mul [b,a] w := by
  rw [flt_iff hf] at h ⊢
  have (x y : Float.Ex) : x.mul y = y.mul x := by
    cases x <;> cases y <;> simp [Float.Ex.mul,Nat.mul_comm,add_comm,bne_comm]
  simp only [List.map_cons,List.map_nil,Arith.eval] at h ⊢
  rwa [this]

/-- A register file for each of eight lanes, in one. -/
def merged (F : Nat → Nat → Nat) (r : Nat) : Nat := F (r%8) (r/8)

def Num.lane (i : Nat) : Num → Num
  | .reg r j w => .reg (8*r + i) j w
  | .imm n => .imm n
def Edge.lane (i : Nat) : Edge → Edge
  | .flt f o xs y => .flt f o (xs.map (·.lane i)) (y.lane i)
  | .cast f g x y => .cast f g (x.lane i) (y.lane i)
  | .approx g x y => .approx g (x.lane i) (y.lane i)
  | .same x y => .same (x.lane i) (y.lane i)

theorem merged_at {F : Nat → Nat → Nat} {i r : Nat} (hi : i < 8) : merged F (8*r + i) = F i r := by
  unfold merged
  rw [show (8*r+i)/8 = r by omega,show (8*r+i)%8 = i by omega]

theorem Num.lane_val {F : Nat → Nat → Nat} {i : Nat} (hi : i < 8) (x : Num) : (x.lane i).val (merged F) = x.val (F i) := by
  cases x
  · simp only [Num.lane,Num.val,merged_at hi]
  · rfl
theorem Edge.lane_holds {F : Nat → Nat → Nat} {i : Nat} (hi : i < 8) {e : Edge} (h : e.Holds (F i)) : (e.lane i).Holds (merged F) := by
  cases e <;> simpa only [Edge.lane,Edge.Holds,List.map_map,Function.comp_def,Num.lane_val hi] using h

/-- A choice whose predicate is known. -/
def picks (known : Regs) : Instr Nat → List Edge
  | .alu .selp x [a,b,.reg p] => match known.lookup p with
    | some v => if isNum a && isNum b then [.same (lot 0 32 (if v = 0 then b else a)) (.reg x 0 32)] else []
    | none => []
  | _ => []

theorem eqAt.pick {F : Nat → Nat} {q : Nat} {known : Regs} (h : eqAt F q) (hk : ∀ r v, known.lookup r = some v → F r = v) {e : Edge}
    (he : e ∈ picks known (line q).2) : e.Holds F := by
  unfold eqAt at h
  generalize (line q).2 = i at h he
  unfold picks at he
  split at he
  · split at he
    · rename_i a b p _ v hv
      by_cases c : (isNum a && isNum b) = true
      swap
      · rw [ite_eq_right c] at he; cases he
      rw [ite_eq_left c] at he
      rw [Bool.and_eq_true] at c
      rw [List.mem_singleton.mp he]
      have := gives_apply (o := .selp) rfl |>.mp h
      simp only [List.map_cons,List.map_nil,AluOp.apply,show look F (.reg p) = v from hk _ _ hv] at this
      simp only [Edge.Holds,reg_val,this]
      by_cases z : v = 0
      · simp only [z,↓reduceIte,lot_val c.2]
      · simp only [z,↓reduceIte,lot_val c.1]
    · cases he
  · cases he

namespace Inverse

noncomputable def linesOf (as : List Code) : List Nat := (as.map Code.shape).flatMap Stretch.ps

/-- The predicates of the row `i`. -/
noncomputable def known (i : Nat) : Regs := (List.range' 970 13).filterMap fun q => match (line q).2 with
  | .alu o x [.reg 334,.imm c] => if sure o then some (x,o.apply [i,c]) else none
  | _ => none

/-- The shuffles: the lane asked, its register, and the one that takes the number. -/
def crosses : List (Nat × Nat × Nat) := (diagonal 0 0).filterMap fun
  | .op _ (.shfl s a x _) => some (s,a,x)
  | _ => none

noncomputable def rowEdges (i : Nat) : List Edge :=
  (linesOf (diagonal 0 0)).flatMap (fun q => (edges (line q).2 ++ picks (known i) (line q).2).map (Edge.lane i)) ++
    crosses.map fun (s,a,x) => .same (.reg (8*a+s) 0 32) (.reg (8*x+i) 0 32)

/-- Where the lane `i` keeps its held of column `j` when `k` columns are done. -/
def held (k i j : Nat) : Num :=  .reg (i + 8 * if k = 0 then if j = 0 then if i = 0 then 1183 else 1161 else 1174 + j else
  if k ≤ j then 1174 + j else (([[],[1183],[1189,1190],[1196,1201,1202],[1208,1213,1218,1219],[1225,1230,1235,1240,1241],[1247,1252,1257,1262,1267,1268],
    [1274,1279,1284,1289,1294,1299,1300]] : List (List Nat)).getD k []).getD j 1181) 0 32

set_option maxRecDepth 65536 in
theorem rows : ∀ i < 8, let E := rowEdges i
    ∀ j < 8, (term E 3 (held 0 i j) = if i = j then .leaf (.imm 0x3f800000) else .cast bf16 f32 (.leaf (.reg (8*(1155+j/2)+i) (j%2) 16))) ∧
      (term E 1 (.reg (8*(1301+j/2)+i) (j%2) 16) = .cast f32 bf16 (.leaf (held 7 i j))) ∧
      ∀ k < 7, let T := term (E.filter fun e => (List.range 8).all fun j => decide (e.out ≠ held k i j)) 5 (held (k+1) i j)
        if k < i ∧ j ≤ k then
          if j = k then T = .one f32 .neg (.leaf (held k i k))
          else T = .two f32 .sub (.leaf (held k i j)) (.two f32 .mul (.leaf (held k i k)) (.leaf (held k k j))) ∨
            T = .two f32 .sub (.leaf (held k i j)) (.two f32 .mul (.leaf (held k k j)) (.leaf (held k i k)))
        else T = .leaf (held k i j) := by decide +kernel

theorem known_of {F : Nat → Nat} {i : Nat} (hi : F 334 = i) (h : ∀ q ∈ List.range' 970 13, eqAt F q) {r v : Nat} (e : (known i).lookup r = some v) : F r = v := by
  have m : (r,v) ∈ known i := by
    obtain ⟨l,l',e,-⟩ := List.lookup_eq_some_iff.mp e
    rw [e]; simp
  obtain ⟨q,hq,e⟩ := List.mem_filterMap.mp m
  have := h q hq
  unfold eqAt at this
  split at e
  · rename_i e'
    rw [e'] at this
    split_ifs at e with s
    cases e
    have := gives_apply (sure_none s _) |>.mp this
    simpa only [List.map_cons,List.map_nil,look,hi] using this
  · cases e

/-- **Eight lanes invert a diagonal block.** -/
theorem diagonal_of {F : Nat → Nat → Nat} (row : ∀ i < 8, F i 334 = i) (preds : ∀ i < 8, ∀ q ∈ List.range' 970 13, eqAt (F i) q)
    (lines : ∀ i < 8, ∀ q ∈ linesOf (diagonal 0 0), eqAt (F i) q) (told : ∀ i < 8, ∀ c ∈ crosses, F i c.2.2 = F c.1 c.2.1 % 2^32) :
    Diagonal (fun i j => bits (F i (1155+j/2)) (16*(j%2)) 16) (fun i j => bits (F i (1301+j/2)) (16*(j%2)) 16) := by
  have E (i : Nat) (hi : i < 8) : ∀ e ∈ rowEdges i, e.Holds (merged F) := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q,hq,he⟩ := List.mem_flatMap.mp he
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      refine Edge.lane_holds hi ?_
      rcases List.mem_append.mp hf with he | he
      · exact (lines i hi q hq).edge he
      · exact (lines i hi q hq).pick (fun r v => known_of (row i hi) (preds i hi)) he
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
      have s : ∀ c ∈ crosses, c.1 < 8 := by decide +kernel
      change bits (merged F (8*c.2.2+i)) _ _ = bits (merged F (8*c.2.1+c.1)) _ _
      rw [merged_at hi,merged_at (s c hc),told i hi c hc]
      simp [bits]
  have get {i : Nat} (hi : i < 8) {E' : List Edge} (h : ∀ e ∈ E', e ∈ rowEdges i) {n : Nat} {x : Num} {T : Term} (e : term E' n x = T) : T.Has (merged F) (x.val (merged F)) :=
    e ▸ term_has (fun e he => E i hi e (h e he)) n x
  have half {i r j : Nat} (hi : i < 8) : (Num.reg (8*r+i) j 16).val (merged F) = bits (F i r) (16*j) 16 := by simp only [Num.val,merged_at hi]
  refine ⟨fun k i j => (held k i j).val (merged F),fun i hi j hj => ?_,fun k hk i hi j hj => ?_,fun i hi j hj => ?_⟩
  · have := get hi (fun _ => id) ((rows i hi j hj).1)
    split_ifs at this ⊢
    · exact this
    · obtain ⟨u,h,c⟩ := this
      rw [Term.Has,half hi] at h
      cases h; exact c
  · have T := (rows i hi j hj).2.2 k hk
    dsimp only at T ⊢
    split_ifs at T ⊢ with c e
    · obtain ⟨u,h,c⟩ := get hi (fun _ h => (List.mem_filter.mp h).1) T
      cases h; subst e; exact c
    · rcases T with T | T
      · obtain ⟨u,v,h,⟨a,b,ha,hb,m⟩,c⟩ := get hi (fun _ h => (List.mem_filter.mp h).1) T
        cases h; cases ha; cases hb
        exact ⟨v,m,c⟩
      · obtain ⟨u,v,h,⟨a,b,ha,hb,m⟩,c⟩ := get hi (fun _ h => (List.mem_filter.mp h).1) T
        cases h; cases ha; cases hb
        exact ⟨v,Calc.mul_comm (.inl rfl) m,c⟩
    · exact get hi (fun _ h => (List.mem_filter.mp h).1) T
  · obtain ⟨u,h,c⟩ := get hi (fun _ => id) ((rows i hi j hj).2.1)
    cases h
    rw [half hi] at c
    exact c

end Inverse
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Inverse.diagonal_of
