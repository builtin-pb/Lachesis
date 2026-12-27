import Kernels.GatedDelta.NumPairMats
import Kernels.GatedDelta.NumPairFill
import Kernels.GatedDelta.NumClosing

/-! # The pair's threads compute the block inverse and the weights

Their registers satisfy the equations of their lines, each lane is told what the other lanes of its warp hold, and the MMAs are
products of the tiles that the warp holds. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i n : Nat} {M : Nat → Nat} {F : Nat → Nat → Nat}
namespace Inverse
set_option maxRecDepth 100000

/-- No line that the numbers are read from is one whose register is used again. -/
def clean (q : Nat) : Bool := !([559,563,567,568,579,581,987,991,995,996,1007,1009,1023,1157,1159,1992,589,590].contains q) && (Nat.blt q 599 || Nat.blt 965 q)

theorem clean_ok : ((linesOf (diagonal 0 0)).all clean && (linesOf (joined 0 0)).all clean && (List.range' 970 13).all clean) = true := by decide +kernel
theorem clean_used : ((List.range 2).all fun u => (List.range 16).all fun x => (productLines u x ++ scaledLines u x ++ weightLines u x).all clean) = true := by decide +kernel

theorem clean_not {p q : Nat} (h : clean q = true) : q ∉ tangled p := by
  unfold clean at h
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,Nat.blt_eq,← Bool.not_eq_true,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  unfold tangled
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap,List.mem_range,not_or,not_exists,not_and]
  refine ⟨⟨by omega,?_⟩,fun j hj => ?_⟩
  · split <;> simp <;> omega
  · split <;> simp; omega

theorem lines_part {p : Nat} {as bs : List Code} (e : as.map Code.shape = bs.map Code.shape) (sub : ∀ x ∈ as, x ∈ pair p i n) : ∀ q ∈ linesOf bs, q ∈ linesOf (pair p i n) := by
  intro q hq
  unfold linesOf at *
  rw [← e] at hq
  obtain ⟨s,hs,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
  exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem (sub x hx),hq⟩

theorem of_diagonal {a : Code} {p : Nat} (h : a ∈ diagonal p n) : a ∈ pair p i n := by unfold pair part2; simp only [List.mem_append]; tauto
theorem of_joined {a : Code} {p : Nat} (h : a ∈ joined p n) : a ∈ pair p i n := by unfold pair part2; simp only [List.mem_append]; tauto

/-- **The equations** of the lines that the numbers are read from. -/
theorem Crew.lines (C : Crew σ c i n M F) {p : Nat} (hp : p < 128) :
    (∀ q ∈ List.range' 970 13, eqAt (F p) q) ∧ (∀ q ∈ linesOf (diagonal 0 0), eqAt (F p) q) ∧ (∀ q ∈ linesOf (joined 0 0), eqAt (F p) q) ∧
      ∀ u < 2, ∀ x < 16, ∀ q ∈ productLines u x ++ scaledLines u x ++ weightLines u x, eqAt (F p) q := by
  have ok := clean_ok
  simp only [Bool.and_eq_true] at ok
  refine ⟨fun q hq => ?_,fun q hq => ?_,fun q hq => ?_,fun u hu x hx q hq => ?_⟩
  · refine C.steady hp ?_ (clean_not (List.all_eq_true.mp ok.2 q hq))
    refine lines_part (as := betas p i n) (bs := betas 0 0 0) (by simp only [betas,tell,hold,List.map_cons,List.map_nil,Code.shape,Op.reads,Op.outs]) (fun _ => of_betas) q ?_
    refine List.mem_flatMap.mpr ⟨_,List.mem_cons_self,?_⟩
    change q ∈ List.range' 970 15
    simp only [List.mem_range'_1] at hq ⊢; omega
  · exact C.steady hp (lines_part (as := diagonal p n) (by simp only [diagonal,List.map_cons,List.map_nil,Code.shape,Op.reads,Op.outs]) (fun _ => of_diagonal) q hq) (clean_not (List.all_eq_true.mp ok.1.1 q hq))
  · exact C.steady hp (lines_part (as := joined p n) (by simp only [joined,List.map_cons,List.map_nil,Code.shape,Op.reads,Op.outs]) (fun _ => of_joined) q hq) (clean_not (List.all_eq_true.mp ok.1.2 q hq))
  · have cl := List.all_eq_true.mp (each2 clean_used hu hx) q hq
    have l := lines_in u hu x hx
    refine C.steady hp ?_ (clean_not cl)
    simp only [List.mem_append] at hq
    rcases hq with (h | h) | h
    · exact lines_part (as := scaled p i n) (by simp only [scaled,tell,hold,List.map_cons,List.map_nil,Code.shape,Op.reads,Op.outs]) (fun _ => of_scaled) q (l.1 q h)
    · exact lines_part (as := kept p i n) (by simp only [kept,tell,hold,List.map_cons,List.map_nil,Code.shape,Op.reads,Op.outs]) (fun _ => of_kept) q (l.2.1 q h)
    · exact lines_part (as := weighed p i n) (by simp only [weighed,tell,hold,List.map_cons,List.map_nil,Code.shape,Op.reads,Op.outs]) (fun _ => of_weighed) q (l.2.2 q h)

theorem no_row : ((gates 0 0 0 ++ tail_).all fun a => a.shape.outs.all fun r => !Nat.beq r 334) = true ∧ ((List.range 128).all fun p => (powers p 0).all fun a => a.shape.outs.all fun r => !Nat.beq r 334) = true := by unfold tail_; decide +kernel

/-- The row within the diagonal block. -/
theorem Crew.eighth (C : Crew σ c i n M F) {p : Nat} (hp : p < 128) : F p 334 = p%8 := by
  obtain ⟨t,F₀,at_,-,-,B,-,-,h⟩ := C.2 p hp
  have out (as : List Code) : as.flatMap Code.outs = (as.map Code.shape).flatMap Stretch.outs := by
    rw [List.flatMap_map]; exact List.flatMap_congr fun a _ => by cases a <;> rfl
  rw [B.keeps 334 ?_,h]
  rw [out,pair_shape]
  intro h
  obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp h
  have ok := no_row
  simp only [List.mem_append,List.mem_map] at hs
  have no {a : Code} (g : (a.shape.outs.all fun r => !Nat.beq r 334) = true) : 334 ∉ a.shape.outs := fun h => by have := List.all_eq_true.mp g _ h; simp at this
  rcases hs with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · exact no (List.all_eq_true.mp ok.1 a (List.mem_append_left _ ha)) h
  · exact no (List.all_eq_true.mp (List.all_eq_true.mp ok.2 p (List.mem_range.mpr hp)) a ha) h
  · exact no (List.all_eq_true.mp ok.1 a (List.mem_append_right _ ha)) h

/-- The MMAs of a list with their lines. -/
def dotsAt (as : List Code) : List (Nat × Nat × List Nat × List Nat × List Nat) := as.filterMap fun
  | .op pc (.dot width ds ab cs) => some (pc,width,ds,ab,cs)
  | _ => none

/-- The shuffles of a list with their lines. -/
def asksAt (as : List Code) : List (Nat × Nat × Nat × Nat × Nat) := as.filterMap fun
  | .op pc (.shfl s a x y) => some (pc,s,a,x,y)
  | _ => none

theorem crosses_mem (p i n : Nat) : ∀ c ∈ crosses, c.1 < 8 ∧ ∃ pc y, c.2.2 ≠ y ∧ ∀ p, Code.op pc (.shfl (lane p c.1) c.2.1 c.2.2 y) ∈ pair p i n := by
  have e : crosses = (asksAt (diagonal 0 0)).map fun a => (a.2.1,a.2.2.1,a.2.2.2.1) := by decide +kernel
  have ok : ((asksAt (diagonal 0 0)).all fun a => Nat.blt a.2.1 8 && !Nat.beq a.2.2.2.1 a.2.2.2.2) = true := by decide +kernel
  have same (p n : Nat) : asksAt (diagonal p n) = (asksAt (diagonal 0 0)).map fun a => (a.1,lane p a.2.1,a.2.2) := by
    simp only [asksAt,diagonal,List.filterMap_cons,List.filterMap_nil]; rfl
  intro x hx
  rw [e] at hx
  obtain ⟨⟨pc,s,a,x,y⟩,ha,rfl⟩ := List.mem_map.mp hx
  have o := List.all_eq_true.mp ok _ ha
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq] at o
  refine ⟨o.1,pc,y,o.2,fun p => ?_⟩
  have m : (pc,lane p s,a,x,y) ∈ asksAt (diagonal p n) := by rw [same]; exact List.mem_map.mpr ⟨_,ha,rfl⟩
  obtain ⟨z,hz,e⟩ := List.mem_filterMap.mp m
  cases z with
  | run => cases e
  | op pc y => cases y <;> cases e; exact of_diagonal hz

/-- **The shuffles**: what a lane gets is what the lane asked holds. -/
theorem Crew.shuffled (C : Crew σ c i n M F) : ∀ p < 128, ∀ x ∈ crosses, F p x.2.2 = F (8*(p/8) + x.1) x.2.1 % 2^32 := by
  intro p hp x hx
  obtain ⟨h8,pc,y,ne,mem⟩ := crosses_mem p i n x hx
  obtain ⟨t,a,z,hc,ht,D,m⟩ := C.does hp (mem p)
  have T := C.told hp hc ht (fun p _ => mem p) D m (arg := fun p => F p x.2.1 % 2^32) (fun _ _ => rfl) (Fin.ofNat 32 (lane p x.1))
  have := D.shfl ne T
  rwa [show 32*(p/32) + (Fin.ofNat 32 (lane p x.1)).val = 8*(p/8) + x.1 by change 32*(p/32) + lane p x.1 % 32 = _; unfold lane; omega] at this

/-- **The MMAs** are products of what the warps hold. -/
theorem Crew.dotted (C : Crew σ c i n M F) : Dots (joined 0 0) F := by
  have mem : ∀ o ∈ dotsOf (joined 0 0), ∃ pc, ∀ p, Code.op pc (.dot o.1 o.2.1 o.2.2.1 o.2.2.2) ∈ pair p i n := by
    intro o ho
    obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp ho
    cases x with
    | run => cases e
    | op pc y =>
      cases y with
      | dot width ds ab cs =>
        cases e
        refine ⟨pc,fun p => ?_⟩
        have same : dotsAt (joined p n) = dotsAt (joined 0 0) := by simp only [dotsAt,joined,List.filterMap_cons,List.filterMap_nil]
        have : (pc,width,ds,ab,cs) ∈ dotsAt (joined 0 0) := List.mem_filterMap.mpr ⟨_,hx,rfl⟩
        rw [← same] at this
        obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp this
        cases x with
        | run => cases e
        | op pc y => cases y <;> cases e; exact of_joined hx
      | _ => cases e
  have shape : ((dotsOf (joined 0 0)).all fun o => (Nat.beq o.1 8 || Nat.beq o.1 16) && Nat.beq o.2.2.1.length (o.1/4+o.1/8) && Nat.beq o.2.2.2.length 4 && Nat.beq o.2.1.length 4 && decide o.2.1.Nodup) = true := by decide +kernel
  intro o ho w hw l hl j hj
  obtain ⟨pc,mem⟩ := mem o ho
  have s := List.all_eq_true.mp shape o ho
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,decide_eq_true_eq] at s
  obtain ⟨t,a,z,hc,ht,D,m⟩ := C.does (p := 32*w+l) (by omega) (mem _)
  have T := C.told (p := 32*w+l) (by omega) hc ht (fun p _ => mem p) D m (arg := fun p => syncOffer (o.2.2.1.map (F p))) (fun _ _ => rfl)
  have := D.dot s.2 s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2 (F := fun q => F (32*w+q)) (fun q => ⟨_,by rw [T q,show (32*w+l)/32 = w by omega]⟩) hj
  rwa [show ln t = l by unfold ln; omega] at this

/-- **Warps 0 to 3 compute the block inverse** of the products that they store. -/
theorem Crew.inverted (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {u : Nat} (hu : u < 2) : Inverse (rowed_ F productReg u) (Inverse.undone F u) :=
  inverse_of (fun p hp => (C.lines hp).1) (fun p hp => C.eighth hp) (fun p hp => (C.lines hp).2.1) (fun p hp => (C.lines hp).2.2.1) C.shuffled C.dotted (C.held hσ flow)
    (fun u _ i _ j _ h => by unfold Inverse.undone; rw [ite_eq_left h]) hu

/-- The inverse's entries as the weights' lines load them. -/
theorem Crew.loaded (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {p u x : Nat} (hp : p < 128) (hu : u < 2) (hx : x < 32) : bits (F p (solvedReg u (x/2))) (16*(x%2)) 16 = Inverse.undone F u (row p) (column p x) := by
  have := C.solved hσ flow u hu (x/8) (by omega) p hp (x%8/2) (by change _ < 4; omega) (x%2) (by omega)
  have e : (solvedAcc u (x/8)).at_ p (x%8/2) (x%2) = (row p,column p x) := by
    change (row p,col p + 8*(x/8%2) + 32*(x/8/2) + 2*(x%8/2) + x%2) = _
    congr 1; unfold column; omega
  have r : (solvedAcc u (x/8)).regs.getD (x%8/2) 0 = solvedReg u (x/2) := by
    have : x/2 = 4*(x/8) + x%8/2 := by omega
    rw [this]
    have : x%8/2 = 0 ∨ x%8/2 = 1 ∨ x%8/2 = 2 ∨ x%8/2 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> rfl
  rwa [e,r] at this

/-- **The 128 threads of each pair of chunks.** -/
theorem crew (hσ : σ.lines = scriptOf) (over : σ.Over) {a : Nat} (hi : i < tasks k c) (ha : a < chunks k c i / 2) : ∃ M F, Crew σ c i (prior k c i + 2*a) M F := by
  obtain ⟨m,pass⟩ := Thru.pair (k := k) (d := d)
  have each : ∀ p : Fin 128, ∃ F : Nat → Nat, ∃ (t : Thread k) (F₀ at_ : Nat → Nat), t.1 = c ∧ t.2.val = p.val ∧ σ.Body t (m (Thru.first (p.val/32)) c i a) (pair p.val i (prior k c i + 2*a)) F₀ F at_ ∧
      (∀ x ∈ block (p.val/64), (i,prior k c i + 2*a,x) ∈ σ.lines t) ∧ F₀ 415 = factor k ∧ F₀ 334 = p.val%8 := by
    intro ⟨p,hp⟩
    obtain ⟨t,rfl,ht⟩ : ∃ t : Thread k, t.1 = c ∧ t.2.val = p := ⟨σ.at_ c p (by omega),rfl,rfl⟩
    have hw : wp t = p/32 := by unfold wp; omega
    have hr := role_in ht hp
    obtain ⟨n,xs₁,xs₂,e,q⟩ := over.body t
    unfold bodyOf at q
    rw [hr] at q
    dsimp only at q
    obtain ⟨ys₁,ys₂,r,rfl,q'⟩ := pass q hi ha
    rw [← List.append_assoc] at e
    obtain ⟨G,at_,B⟩ := Scene.body e q' (holds _ _ _)
    rw [ht,hw] at B
    refine ⟨G,t,_,at_,rfl,ht,B,fun x hx => ?_,rfl,?_⟩
    · rw [hσ]; exact Piece.lines (.inverse hr hi ha) (by rw [ht]; exact hx)
    · change t.2.val%8 = p%8; rw [ht]
  choose F h using each
  exact ⟨fun w => m (Thru.first w) c i a,fun p => if h : p < 128 then F ⟨p,h⟩ else fun _ => 0,by have := prior_even k c i; omega,fun p hp => by have := h ⟨p,hp⟩; dsimp only; rw [dite_eq_left hp]; exact this⟩

end Inverse

/-- **A pair of chunks**: from the rows of the keys and queries, the βs and the gates' sums, warps 0 to 3 and 8 leave the claim's weights. -/
theorem Scene.Over.weights (over : σ.Over) (hσ : σ.lines = scriptOf) (flow : σ.Flow) {a : Nat} (hi : i < tasks k c) (ha : a < chunks k c i / 2) {K Q : Nat → Mat} {β L : Nat → Nat → Nat}
    (hK : ∀ u < 2, σ.Rows c .key (prior k c i + 2*a + u) (K u)) (hQ : ∀ u < 2, σ.Rows c .query (prior k c i + 2*a + u) (Q u))
    (hβ : ∀ u < 2, ∀ j < 64, σ.Kept (bytes c 4 (Inverse.beta (prior k c i + 2*a + u) j)) (10000*(prior k c i + 2*a + u)+5000) (β u j))
    (hL : ∀ u < 2, ∀ j < 64, σ.Kept (bytes c 4 (Inverse.gate (prior k c i + 2*a + u) j)) (10000*(prior k c i + 2*a + u)+5000) (L u j)) :
    ∃ A W : Nat → Mat, ∀ u < 2, Weights (scale k % 2^32) (Q u) (K u) (β u) (L u) (A u) (W u) ∧
      (∀ r < 64, ∀ l < 64, σ.Kept (bytes c 2 (Zone.inverse.start (prior k c i + 2*a + u) + entry r l)) (10000*(prior k c i + 2*a + u)+5000) (A u r l)) ∧
      ∀ r < 64, ∀ l < 64, σ.Kept (bytes c 2 (Zone.weights.start (prior k c i + 2*a + u) + entry r l)) (10000*(prior k c i + 2*a + u)+5000) (W u r l) := by
  obtain ⟨M,F,C⟩ := Inverse.crew hσ over hi ha
  have dots := fun u => fun hu : u < 2 => over.dots hσ flow hi ha hu (hK u hu) (hQ u hu)
  choose! P hP using fun u hu => (dots u hu).1
  choose! R hR using fun u hu => (dots u hu).2
  have f : Inverse.Filled F (scale k % 2^32) P R β L (Inverse.rowed_ F Inverse.productReg) (Inverse.undone F) (Inverse.rowed_ F Inverse.scaledReg) (Inverse.rowed_ F Inverse.weightReg) :=
    { kk := fun p hp u hu x hx => C.kk hσ flow hu (fun r hr s hs => (hP u hu r hr s hs).2) hp hx
      qk := fun p hp u hu x hx => C.qk hσ flow hu (fun r hr s hs => (hR u hu r hr s hs).2) hp hx
      beta := fun p hp u hu => (C.beta hσ flow hu (hβ u hu) hp).1
      betas := fun p hp u hu => (C.beta hσ flow hu (hβ u hu) hp).2
      power := fun p hp u hu x hx => C.power hσ flow hu (hL u hu) hp hx
      scale := fun p hp h hh => C.scale hp hh
      made := fun p hp u hu x hx => (Inverse.rowed_at hp hx).symm
      solved := fun p hp u hu x hx => C.loaded hσ flow hp hu hx
      scaled := fun p hp u hu x hx => (Inverse.rowed_at hp hx).symm
      weight := fun p hp u hu x hx => (Inverse.rowed_at hp hx).symm }
  refine ⟨Inverse.rowed_ F Inverse.scaledReg,Inverse.rowed_ F Inverse.weightReg,fun u hu => ⟨?_,fun r hr l hl => ?_,fun r hr l hl => ?_⟩⟩
  · exact Inverse.weights_of f (fun p hp => (C.lines hp).2.2.2) hu (C.inverted hσ flow hu) (fun r hr s hs => (hP u hu r hr s hs).1) fun r hr s hs => (hR u hu r hr s hs).1
  · have e : entry r l = Inverse.cell 0 r l := by unfold entry; rw [Nat.mod_eq_of_lt hl,Nat.div_eq_of_lt hl,Nat.mul_zero,Nat.zero_add]
    rw [e]
    exact C.results hσ u hu r hr l hl (by unfold Inverse.aLine Inverse.quarter; omega) (by omega)
  · have e : entry r l = Inverse.cell 0 r l := by unfold entry; rw [Nat.mod_eq_of_lt hl,Nat.div_eq_of_lt hl,Nat.mul_zero,Nat.zero_add]
    rw [e]
    exact C.weights hσ u hu r hr l hl (by
      have w : ∀ u < 2, ∀ l < 64, Inverse.wLine u l < 5000 := by decide +kernel
      have := w u hu l hl; omega) (by omega)

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Over.weights
