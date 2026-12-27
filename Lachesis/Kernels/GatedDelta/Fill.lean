import Kernels.GatedDelta.Total
import Kernels.GatedDelta.NumFlow

/-! # Who fills a buffer first

Each stage of a buffer is first written by one role, at the lines of `Zone.fillers`. These writes reach every byte of the
stage: so for each byte there is a thread that fills it. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {l : Loc} {i n : Nat} {B : List Cue} {u : Use}

/-- The role that first writes a stage, and its lines. For the state, whose stage is written by turns, those of each chunk. -/
def Zone.fillers : Zone → Role × List Nat
  | .key => (.loader,[2,3]) | .query => (.loader,[12,13]) | .value => (.loader,[22,23])
  | .gate => (.output,[1,2,21,22,41,42,61,62,81,82]) | .prod => (.output,[3,4,23,24,43,44,63,64,83,84]) | .beta => (.output,[7,8,27,28,47,48,67,68,87,88])
  | .inverse => (.inverse,[1095,1100,1145,1150,1231,1236,1281,1286]) | .weights => (.inverse,[1941,1942,1984,1985,2037,2038,2080,2081])
  | .output => (.state,State.rowed') | .state => (.state,[2809,2826,2843,2860])
  | .mixed => (.second,[16]) | .solved => (.second,[6]) | .kk => (.first,[4,16])
  | .rounded => (.state,[2671,2688,2705,2722]) | .rest => (.state,[3149,3158]) | .decayed => (.state,[3521,3579])

/-- A piece writes this part of the stage `j` at one of the fillers' lines. -/
def fills (z : Zone) (j : Nat) (P : Part) (B : List Cue) : Bool := B.any fun c => z.fillers.2.any (Nat.beq c.pos) && c.uses.any fun u =>
  decide (u.zone = z) && Nat.beq u.j j && decide (u.part = P) && u.write && !u.alloc

/-- A filling of the location `l` of the stage for the chunk `N`. -/
def Filled (z : Zone) (c : Fin k.nctas) (N : Nat) (l : Loc) : Prop := ∃ (t : Thread k) (i n : Nat) (B : List Cue) (b : Cue) (u : Use), t.1 = c ∧ role (wp t) = z.fillers.1 ∧ Piece t i n B ∧ b ∈ B ∧
  b.pos ∈ z.fillers.2 ∧ u ∈ b.uses ∧ u.write = true ∧ u.alloc = false ∧ u.zone = z ∧ n+u.j = N ∧ u.Cells t n l

theorem fills.filled {z : Zone} {j : Nat} {P : Part} (ok : fills z j P B = true) (hr : role (wp t) = z.fillers.1) (p : Piece t i n B)
    (h : ∀ b ∈ B, ∀ u ∈ b.uses, u.zone = z → u.j = j → u.part = P → u.Cells t n l) : Filled z t.1 (n+j) l := by
  obtain ⟨b,hb,ok⟩ := List.any_eq_true.mp ok
  obtain ⟨q,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x,hx,e⟩ := List.any_eq_true.mp q
  obtain ⟨u,hu,ok⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq,Bool.not_eq_true'] at ok e
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,w⟩,a⟩ := ok
  exact ⟨t,i,n,B,b,u,rfl,hr,p,hb,e ▸ hx,hu,w,a,rfl,rfl,h b hb u hu rfl rfl rfl⟩

/-! ## Runs of bytes that fill a stage -/

/-- The bytes of the runs, as the bits of a number. -/
def mask (xs : List (Nat × Nat)) : Nat := xs.foldr (fun s m => (2^s.2-1) <<< s.1 ||| m) 0

theorem mem_mask {o : Nat} : ∀ {xs : List (Nat × Nat)}, (mask xs).testBit o = true → ∃ s ∈ xs, ∃ b < s.2, o = s.1+b
  | [],h => by simp [mask] at h
  | s::xs,h => by
    rw [mask,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨s,List.mem_cons_self,o-s.1,h.2,by omega⟩
    · obtain ⟨s,hs,h⟩ := mem_mask (xs := xs) h
      exact ⟨s,List.mem_cons_of_mem _ hs,h⟩

/-- The bytes that `m` threads reach at the lines `pcs`. -/
def reach (L : Layout) (q m : Nat) (pcs : List Nat) : Nat := (List.range m).foldr (fun p a => (pcs.foldr (fun pc a => mask (L.spans (q+p) pc) ||| a) 0) ||| a) 0

private theorem mem_fold {α : Type} {f : α → Nat} {o : Nat} : ∀ {xs : List α}, (xs.foldr (fun x a => f x ||| a) 0).testBit o = true → ∃ x ∈ xs, (f x).testBit o = true
  | [],h => by simp at h
  | x::xs,h => by
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x,List.mem_cons_self,h⟩
    · obtain ⟨y,hy,h⟩ := mem_fold h
      exact ⟨y,List.mem_cons_of_mem _ hy,h⟩

theorem mem_reach {L : Layout} {q m N : Nat} {pcs : List Nat} (h : reach L q m pcs = 2^N-1) {o : Nat} (ho : o < N) : ∃ p < m, ∃ pc ∈ pcs, ∃ s ∈ L.spans (q+p) pc, ∃ b < s.2, o = s.1+b := by
  have : (reach L q m pcs).testBit o = true := by rw [h,Nat.testBit_two_pow_sub_one]; simpa using ho
  obtain ⟨p,hp,h⟩ := mem_fold this
  obtain ⟨pc,hpc,h⟩ := mem_fold h
  exact ⟨p,List.mem_range.mp hp,pc,hpc,mem_mask h⟩

set_option maxRecDepth 100000 in
theorem inverse_full : reach Inverse.layout 0 128 [1095,1100,1145,1150] = 2^8192-1 ∧ reach Inverse.layout 0 128 [1231,1236,1281,1286] = 2^8192-1 ∧
    reach Inverse.layout 0 128 [1941,1942,1984,1985] = 2^8192-1 ∧ reach Inverse.layout 0 128 [2037,2038,2080,2081] = 2^8192-1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem output_full : reach State.layout 128 128 State.rowed' = 2^16384-1 := by decide +kernel


/-! ## Every byte -/

private theorem whole (z : Zone) : 0 < z.depth := by cases z <;> decide

private theorem half_ok : (([.key,.query,.value] : List Zone).all fun z => (List.range 2).all fun h => fills z 0 (.half h) (Loader.block true)) = true := by decide +kernel
private theorem lanes_ok : (([.gate,.prod,.beta] : List Zone).all fun z => (List.range 2).all fun q => ((List.range 4).all fun a => fills z a (.lanes q) (Output.fetchCues (20*a) a)) && fills z 4 (.lanes q) (Output.fetchCues 80 4)) = true := by decide +kernel
private theorem rows_ok : fills .mixed 0 (.rows 32 64 128) (Second.block true) = true ∧ fills .solved 0 (.rows 32 64 384) (Second.block true) = true ∧
    ((List.range 2).all fun j => fills .kk j (.rows 16 64 (256+64*j)) (First.block true)) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem span_ok (b : Bool) : ((List.range 4).all fun q => fills .state 0 (.span .s32x32b 32 0 0 (32*q)) (State.block b) && fills .rounded 0 (.span .s32x32b 16 0 0 (192+16*q)) (State.block b)) = true ∧
    ((List.range 2).all fun q => fills .rest 0 (.span .s16x128b 16 0 (16*q) 448) (State.block b) && fills .decayed 0 (.span .s16x128b 16 0 (16*q) 480) (State.block b)) = true := by cases b <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem owned_ok : ((List.range 2).all fun h => ([1095,1100,1145,1150].all fun pc => fills .inverse 0 (.own pc) (Inverse.block h)) && ([1231,1236,1281,1286].all fun pc => fills .inverse 1 (.own pc) (Inverse.block h)) &&
    ([1941,1942,1984,1985].all fun pc => fills .weights 0 (.own pc) (Inverse.block h)) && ([2037,2038,2080,2081].all fun pc => fills .weights 1 (.own pc) (Inverse.block h))) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem out_ok (b : Bool) : (State.rowed'.all fun pc => fills .output 0 (.own pc) (State.block b)) = true := by cases b <;> decide +kernel

/-- **Every byte of a stage is filled**; of the products of keys the lower half has no use. -/
theorem filled (hs : Setup k d) (z : Zone) (c : Fin k.nctas) {N r o : Nat} (hN : N < total k c) (hr : r < 128) (ho : o < z.size) (hk : z = .kk → r%32 < 16) : Filled z c N (z.loc c N r o) := by
  have loads (hz : z ∈ ([.key,.query,.value] : List Zone)) (size : z.size = 16384) (ten : z.tensor = false) (fl : z.fillers.1 = .loader) : Filled z c N (z.loc c N r o) := by
    obtain ⟨t,rfl,hw,hl⟩ := hs.seated c (w := 9) (l := k.leader c 9 full % 32) (by decide) (Nat.mod_lt _ (by decide))
    have rt : role (wp t) = .loader := by rw [hw]; rfl
    obtain ⟨i,hi,h1,h2⟩ := task_of hN
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
    have p := Piece.loader (a := a) rt hi (by omega)
    rw [decide_eq_true (show elected t by unfold elected; rw [hw,hl])] at p
    have := fills.filled (l := z.loc t.1 (GatedDelta.prior k t.1 i + a) r o) (List.all_eq_true.mp (List.all_eq_true.mp half_ok z hz) (o/8192) (List.mem_range.mpr (by omega))) (rt.trans fl.symm) p fun b _ u _ hz hj hp => ?_
    · exact this
    unfold Use.Cells Zone.loc Zone.start
    rw [hp,hz,hj,ten]
    exact ⟨o%8192,Nat.mod_lt _ (by decide),by simp only [Bool.false_eq_true,ite_false,Nat.add_zero]; congr 1; omega⟩
  have gates (hz : z ∈ ([.gate,.prod,.beta] : List Zone)) (size : z.size = 256) (ten : z.tensor = false) (fl : z.fillers.1 = .output) : Filled z c N (z.loc c N r o) := by
    obtain ⟨t,rfl,hw,hl⟩ := hs.seated c (w := 11) (l := o%128/4) (by decide) (by omega)
    have rt : role (wp t) = .output := by rw [hw]; rfl
    obtain ⟨i,hi,h1,h2⟩ := task_of hN
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
    have ok := List.all_eq_true.mp (List.all_eq_true.mp lanes_ok z hz) (o/128) (List.mem_range.mpr (by omega))
    rw [Bool.and_eq_true] at ok
    have cells {n j : Nat} (e : n+j = GatedDelta.prior k t.1 i + a) : ∀ u : Use, u.zone = z → u.j = j → u.part = .lanes (o/128) → u.Cells t n (z.loc t.1 (GatedDelta.prior k t.1 i + a) r o) := by
      intro u hz hj hp
      unfold Use.Cells Zone.loc Zone.start
      rw [hp,hz,hj,ten,e]
      exact ⟨o%4,Nat.mod_lt _ (by decide),by simp only [Bool.false_eq_true,ite_false,hl]; congr 1; omega⟩
    by_cases h : a < 4
    · exact fills.filled (List.all_eq_true.mp ok.1 a (List.mem_range.mpr h)) (rt.trans fl.symm) (.early rt hi (by omega)) fun b _ u _ => cells rfl u
    · have := fills.filled (l := z.loc t.1 (GatedDelta.prior k t.1 i + a) r o) ok.2 (rt.trans fl.symm) (.fetch (a := a-4) rt hi (by omega)) fun b _ u _ => cells (by omega) u
      rwa [show GatedDelta.prior k t.1 i + (a-4) + 4 = GatedDelta.prior k t.1 i + a by omega] at this
  have products (hz : z ∈ ([.mixed,.solved] : List Zone)) (size : z.size = 64) (one : z.depth = 1) (ten : z.tensor = true) (fl : z.fillers.1 = .second) (ok : fills z 0 (.rows 32 64 z.base) (Second.block true) = true) : Filled z c N (z.loc c N r o) := by
    obtain ⟨t,rfl,hw,hl⟩ := hs.seated c (w := 10) (l := k.leader c 10 full % 32) (by decide) (Nat.mod_lt _ (by decide))
    have rt : role (wp t) = .second := by rw [hw]; rfl
    obtain ⟨i,hi,h1,h2⟩ := task_of hN
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h1
    have p := Piece.second (a := a) rt hi (by omega)
    rw [decide_eq_true (show elected t by unfold elected; rw [hw,hl])] at p
    refine fills.filled (j := 0) ok (rt.trans fl.symm) p fun b _ u _ hz hj hp => ?_
    unfold Use.Cells Zone.loc Zone.start
    rw [hp,ten,one,Nat.mod_one]
    exact ⟨r,hr,Nat.mod_lt _ (by decide),z.base+o,by omega,by omega,by simp⟩
  have gram (hz : z = .kk) : Filled z c N (z.loc c N r o) := by
    subst hz
    obtain ⟨t,rfl,hw,hl⟩ := hs.seated c (w := 8) (l := k.leader c 8 full % 32) (by decide) (Nat.mod_lt _ (by decide))
    have rt : role (wp t) = .first := by rw [hw]; rfl
    obtain ⟨i,p⟩ := pair_at (.inr rt) hN
    rw [ite_eq_right (by rw [rt]; decide),decide_eq_true (show elected t by unfold elected; rw [hw,hl])] at p
    have := fills.filled (l := Zone.kk.loc t.1 N r o) (List.all_eq_true.mp rows_ok.2.2 (N%2) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))) rt p fun b _ u _ hz hj hp => by
      unfold Use.Cells Zone.loc Zone.start
      rw [hp]
      have : o < 64 := ho
      exact ⟨r,hr,hk rfl,256+64*(N%2)+o,by omega,by omega,rfl⟩
    rwa [show 2*(N/2)+N%2 = N by omega] at this
  have spans {sh : TcShape} {m row col lane j : Nat} (fl : z.fillers.1 = .state) (ten : z.tensor = true) (one : z.depth = 1) (ok : ∀ b, fills z 0 (.span sh m 0 row col) (State.block b) = true) (hl : lane < 32) (hj : j < m)
      (e1 : r%32 = row + (sh.off lane j).1) (e2 : z.base + o = col + (sh.off lane j).2) : Filled z c N (z.loc c N r o) := by
    obtain ⟨t,rfl,hw,hl⟩ := hs.seated c (w := 4+r/32) (l := lane) (by omega) hl
    have rt : role (wp t) = .state := by rw [hw]; have : r/32 = 0 ∨ r/32 = 1 ∨ r/32 = 2 ∨ r/32 = 3 := by omega
                                         rcases this with h | h | h | h <;> rw [h] <;> rfl
    obtain ⟨i,p⟩ := block_at rt hN
    refine fills.filled (j := 0) (ok _) (rt.trans fl.symm) p fun b _ u _ _ _ hp => ?_
    unfold Use.Cells Zone.loc Zone.start
    rw [hp,ten,one,Nat.mod_one,ite_eq_left rfl]
    refine List.mem_map.mpr ⟨j,List.mem_range.mpr hj,?_⟩
    unfold tcCell tcColumn
    rw [hl]
    simp only [ite_self,Nat.add_zero,Nat.mul_zero,Loc.cell.injEq,true_and]
    omega
  have inv {pcs : List Nat} (hz : z = .inverse ∨ z = .weights) (full : reach Inverse.layout 0 128 pcs = 2^8192-1) (ok : ∀ h < 2, ∀ pc ∈ pcs, fills z (N%2) (.own pc) (Inverse.block h) = true) : Filled z c N (z.loc c N r o) := by
    have fl : z.fillers.1 = .inverse := by rcases hz with rfl | rfl <;> rfl
    have ten : z.tensor = false := by rcases hz with rfl | rfl <;> rfl
    have size : z.size = 8192 := by rcases hz with rfl | rfl <;> rfl
    obtain ⟨p,hp,pc,hpc,s,hs',b,hb,rfl⟩ := mem_reach full (size ▸ ho)
    obtain ⟨t,rfl,hw,hl⟩ := hs.seated c (w := p/32) (l := p%32) (by omega) (by omega)
    have tp : t.2.val = p := by unfold wp at hw; unfold ln at hl; omega
    have rt : role (wp t) = .inverse := by rw [hw]; unfold role; exact ite_eq_left (by omega)
    obtain ⟨i,q⟩ := pair_at (.inl rt) hN
    rw [ite_eq_left rt] at q
    have := fills.filled (l := z.loc t.1 N r (s.1+b)) (ok (t.2/64) (by omega) pc hpc) (rt.trans fl.symm) q fun x hx u hu hz hj hp => by
      obtain ⟨rfl,-⟩ := Inverse.owns (by omega) x hx u hu pc hp
      have at_ := Inverse.laid (n := 2*(N/2)) (by omega) (by omega) x hx u hu hp
      unfold Use.Cells
      rw [hp]
      refine ⟨(u.start (2*(N/2))+s.1,s.2),by rw [at_.spans]; exact List.mem_map.mpr ⟨s,by rw [tp]; simpa using hs',rfl⟩,b,hb,?_⟩
      unfold Zone.loc Zone.start Use.start
      rw [ten,hz,hj,show 2*(N/2)+N%2 = N by omega]
      simp only [Bool.false_eq_true,ite_false,Nat.add_assoc]
    rwa [show 2*(N/2)+N%2 = N by omega] at this
  have out (hz : z = .output) : Filled z c N (z.loc c N r o) := by
    subst hz
    obtain ⟨p,hp,pc,hpc,s,hs',b,hb,rfl⟩ := mem_reach output_full ho
    obtain ⟨t,rfl,hw,hl⟩ := hs.seated c (w := 4+p/32) (l := p%32) (by omega) (by omega)
    have tp : t.2.val = 128+p := by unfold wp at hw; unfold ln at hl; omega
    have rt : role (wp t) = .state := by rw [hw]; have : p/32 = 0 ∨ p/32 = 1 ∨ p/32 = 2 ∨ p/32 = 3 := by omega
                                         rcases this with h | h | h | h <;> rw [h] <;> rfl
    obtain ⟨i,q⟩ := block_at rt hN
    refine fills.filled (j := 0) (List.all_eq_true.mp (out_ok _) pc hpc) rt q fun x hx u hu hz hj hp => ?_
    have at_ := (State.laid (p := t.2) (n := N) (by omega)).2 pc hpc
    unfold Use.Cells
    rw [hp]
    refine ⟨(Zone.output.base+Zone.output.size*(N%2)+s.1,s.2),by rw [at_.spans]; exact List.mem_map.mpr ⟨s,by rw [tp]; exact hs',rfl⟩,b,hb,?_⟩
    unfold Zone.loc Zone.start
    simp only [Zone.tensor,Bool.false_eq_true,ite_false,Nat.add_assoc]; rfl
  have quarter {n q : Nat} {f : Nat → Bool} (h : (List.range n).all f = true) (hq : q < n) : f q = true := List.all_eq_true.mp h q (List.mem_range.mpr hq)
  have both := List.all_eq_true.mp owned_ok
  simp only [Bool.and_eq_true,List.mem_range] at both
  have two : N%2 = 0 ∨ N%2 = 1 := by omega
  cases z with
  | key | query | value => exact loads (by decide) rfl rfl rfl
  | gate | prod | beta => exact gates (by decide) rfl rfl rfl
  | mixed => exact products (by decide) rfl rfl rfl rfl rows_ok.1
  | solved => exact products (by decide) rfl rfl rfl rfl rows_ok.2.1
  | kk => exact gram rfl
  | output => exact out rfl
  | inverse => rcases two with h | h
               · exact inv (.inl rfl) inverse_full.1 fun a ha pc hpc => by rw [h]; exact List.all_eq_true.mp (both a ha).1.1.1 pc hpc
               · exact inv (.inl rfl) inverse_full.2.1 fun a ha pc hpc => by rw [h]; exact List.all_eq_true.mp (both a ha).1.1.2 pc hpc
  | weights => rcases two with h | h
               · exact inv (.inr rfl) inverse_full.2.2.1 fun a ha pc hpc => by rw [h]; exact List.all_eq_true.mp (both a ha).1.2 pc hpc
               · exact inv (.inr rfl) inverse_full.2.2.2 fun a ha pc hpc => by rw [h]; exact List.all_eq_true.mp (both a ha).2 pc hpc
  | state =>
    have : o < 128 := ho
    exact spans (lane := r%32) (j := o%32) (col := 32*(o/32)) rfl rfl rfl (fun b => (Bool.and_eq_true_iff.mp (quarter (span_ok b).1 (show o/32 < 4 by omega))).1) (by omega) (by omega) (by simp [TcShape.off]) (by simp [TcShape.off,Zone.base,Zone.place]; omega)
  | rounded =>
    have : o < 64 := ho
    exact spans (lane := r%32) (j := o%16) (col := 192+16*(o/16)) rfl rfl rfl (fun b => (Bool.and_eq_true_iff.mp (quarter (span_ok b).1 (show o/16 < 4 by omega))).2) (by omega) (by omega) (by simp [TcShape.off]) (by simp [TcShape.off,Zone.base,Zone.place]; omega)
  | rest =>
    have : o < 32 := ho
    exact spans (lane := 4*(r%8)+o%4) (j := 2*(o/4)+r%16/8) (row := 16*(r%32/16)) rfl rfl rfl (fun b => (Bool.and_eq_true_iff.mp (quarter (span_ok b).2 (show r%32/16 < 2 by omega))).1) (by omega) (by omega) (by simp only [TcShape.off]; omega) (by simp only [TcShape.off,Zone.base,Zone.place]; omega)
  | decayed =>
    have : o < 32 := ho
    exact spans (lane := 4*(r%8)+o%4) (j := 2*(o/4)+r%16/8) (row := 16*(r%32/16)) rfl rfl rfl (fun b => (Bool.and_eq_true_iff.mp (quarter (span_ok b).2 (show r%32/16 < 2 by omega))).2) (by omega) (by omega) (by simp only [TcShape.off]; omega) (by simp only [TcShape.off,Zone.base,Zone.place]; omega)

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.filled
