import Kernels.GatedDelta.NumProduct
import Kernels.GatedDelta.NumPath
import Kernels.GatedDelta.Pieces

/-! # What warps 8 and 10 make

The elected lane of each comes to each of its bodies, finds the operands there, and leaves the claim's products. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
open Slice (desc shCells)
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {rl : Role} {a n j p i : Nat}

/-! ## The lane that issues them -/

theorem Step.thru (el : elected t) (s : Step) : ∃ c, Thru (Step.tree t i n s) c := by
  obtain ⟨vote,a⟩ := s
  have act (a : Act) : ∃ c, Thru (a.tree t.1 i n) c := by cases a <;> exact ⟨_,Thru.one rfl⟩
  obtain ⟨c,h⟩ := act a
  cases vote with
  | none => exact ⟨c,h⟩
  | some pc =>
    have : Step.tree t i n ⟨some pc,a⟩ = fun q => Tree.elect t pc (a.tree t.1 i n q) := by
      funext q; unfold Step.tree Tree.whenElected; dsimp only; rw [ite_eq_left el]
    rw [this]; exact ⟨_,Thru.ask rfl h⟩

theorem Step.all_thru (el : elected t) (ss : List Step) : ∃ c, Thru (fun q => ss.foldr (Step.tree t i n) q) c := by
  choose c h using fun s => Step.thru (i := i) (n := n) el s
  exact ⟨_,Thru.foldr fun s _ => h s⟩

namespace Scene

/-- An elected thread does the steps of each of its bodies. -/
theorem Over.first (over : σ.Over) (hσ : σ.lines = scriptOf) (hr : role (wp t) = .first) (el : elected t) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i / 2) :
    ∃ at_, σ.Walked t i (prior k t.1 i + 2*a) First.pair at_ := by
  obtain ⟨n,xs₁,xs₂,e,p⟩ := over.body t
  unfold bodyOf at p; rw [hr] at p; dsimp only at p; unfold First.tree at p
  have pre : ∃ c, Thru (fun q => Tree.tiles k <| Tree.bar t 3895 .alloc <| Tree.handleRead t.1 <| Tree.tiles k q) c := ⟨_,Thru.fixed (Thru.ask rfl (Thru.fixed (Thru.fixed Thru.id)))⟩
  obtain ⟨c,pre⟩ := pre
  obtain ⟨y₁,y₂,rfl,p1⟩ := pre.on p
  choose c1 h1 using fun i a => Step.all_thru (i := i) (n := prior k t.1 i + 2*a) el First.pair
  have loop (i N : Nat) := Thru.foldr (l := List.range N) fun a _ => h1 i a
  obtain ⟨z₁,z₂,q',rfl,p2⟩ := Thru.round (f := fun i q => Tree.bounds k (seqNo k t.1 i) <| (List.range (chunks k t.1 i / 2)).foldr (fun a q => First.pair.foldr (Step.tree t i (prior k t.1 i + 2*a)) q) q)
    (fun i _ => Thru.fixed (Thru.fixed (loop i _))) hi p1
  obtain ⟨w₁,w₂,rfl,p3⟩ := (Thru.fixed (Thru.fixed Thru.id) : Thru (Tree.bounds k (seqNo k t.1 i)) _).on p2
  obtain ⟨v₁,v₂,q,rfl,p4⟩ := Thru.round (fun a _ => h1 i a) ha p3
  exact walked el (xs₁ := xs₁++y₁++z₁++w₁++v₁) (by rw [e]; simp) p4 fun c hc => by
    rw [hσ]; exact Piece.lines (.first hr hi ha) (by rw [decide_eq_true el]; exact hc)

theorem Over.second (over : σ.Over) (hσ : σ.lines = scriptOf) (hr : role (wp t) = .second) (el : elected t) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i) :
    ∃ at_, σ.Walked t i (prior k t.1 i + a) (Second.outputs ++ Second.update) at_ := by
  obtain ⟨n,xs₁,xs₂,e,p⟩ := over.body t
  unfold bodyOf at p; rw [hr] at p; dsimp only at p; unfold Second.tree at p; dsimp only at p
  have pre : ∃ c, Thru (fun q => Tree.tiles k <| Tree.bar t 4607 .alloc <| Tree.handleRead t.1 <| Tree.tiles k q) c := ⟨_,Thru.fixed (Thru.ask rfl (Thru.fixed (Thru.fixed Thru.id)))⟩
  obtain ⟨c,pre⟩ := pre
  obtain ⟨y₁,y₂,rfl,p1⟩ := pre.on p
  choose c1 h1 using fun i a => Step.all_thru (i := i) (n := prior k t.1 i + a) el (Second.outputs ++ Second.update)
  have loop (i N : Nat) := Thru.foldr (l := List.range N) fun a _ => h1 i a
  obtain ⟨z₁,z₂,q',rfl,p2⟩ := Thru.round (f := fun i q => Tree.bounds k (seqNo k t.1 i) <| (List.range (chunks k t.1 i)).foldr (fun a q => (Second.outputs ++ Second.update).foldr (Step.tree t i (prior k t.1 i + a)) q) q)
    (fun i _ => Thru.fixed (Thru.fixed (loop i _))) hi p1
  obtain ⟨w₁,w₂,rfl,p3⟩ := (Thru.fixed (Thru.fixed Thru.id) : Thru (Tree.bounds k (seqNo k t.1 i)) _).on p2
  obtain ⟨v₁,v₂,q,rfl,p4⟩ := Thru.round (fun a _ => h1 i a) ha p3
  exact walked el (xs₁ := xs₁++y₁++z₁++w₁++v₁) (by rw [e]; simp) p4 fun c hc => by
    rw [hσ]; exact Piece.lines (.second hr hi ha) (by rw [decide_eq_true el]; exact hc)

/-! ## Its operands -/

/-- Read in the whole stage, after the stage was filled. -/
def filled_ (rl : Role) (z : Zone) (how : Option AsyncOp) (p j : Nat) : Bool := !z.tensor && Nat.beq (z.base%1024) 0 && Nat.beq (z.size%1024) 0 && spots rl z how ((0,32),0,z.size) p p j 5000 10000 && quiet z ((0,32),0,z.size) 5000 10000

theorem panel_finds (hσ : σ.lines = scriptOf) (flow : σ.Flow) (D : σ.During t a n p p) (hr : role (wp t) = rl) {how : Option AsyncOp} {z : Zone} (ok : filled_ rl z how p j = true) {o V : Nat} {tr : Bool} (even : o%2 = 0)
    (lo : z.start (n+j) ≤ o) (hi : o + (if tr then 10240 else 8096) ≤ z.start (n+j) + z.size) (K : σ.Kept (shCells t.1 o tr) (10000*(n+j)+5000) V) : σ.Finds_ t a how (shCells t.1 o tr) V := by
  unfold filled_ at ok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨tz,b0⟩,s0⟩,k1⟩,k2⟩ := ok
  have m0 : z.size*((n+j)%z.depth) % 128 = 0 := by rw [Nat.mul_mod,show z.size%128 = 0 by omega,Nat.zero_mul]
  have st : z.start (n+j) % 128 = 0 := by unfold Zone.start; omega
  intro e D' r
  refine Kept.read hσ flow D' r D hr k1 (fun l hl => ?_) ?_ k2 le_rfl K
  · obtain ⟨b,⟨h1,h2⟩,rfl⟩ := Slice.panel_in even st (by omega) lo hi l hl
    refine ⟨0,b - z.start (n+j),?_,⟨⟨Nat.zero_le _,by dsimp only; omega⟩,by dsimp only; omega,by dsimp only; omega⟩,by omega,by omega⟩
    unfold Zone.loc; rw [tz]; simp only [Bool.false_eq_true,ite_false]; congr 1; omega
  · intro h
    have : sm t.1 ((desc tr o).address tr 2 0 0 + 0 - 1024) ∈ shCells t.1 o tr := by
      unfold Slice.shCells
      exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by split <;> omega),List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩⟩⟩
    rw [h] at this; cases this

/-- An upright panel: 16 columns of a matrix of 64 rows. -/
theorem upright (hσ : σ.lines = scriptOf) (flow : σ.Flow) (D : σ.During t a n p p) (hr : role (wp t) = rl) {how : Option AsyncOp} {z : Zone} (ok : filled_ rl z how p j = true) {o m : Nat}
    (e : o = z.start (n+j) + Contraction.offset i) (hi : 8192*(i/4) + 8192 ≤ z.size) (him : i < m) {α : Mat} (K : ∀ r < 64, ∀ l < 16*m, σ.Kept (bytes t.1 2 (z.start (n+j) + entry r l)) (10000*(n+j)+5000) (α r l)) :
    ∃ V, σ.Finds_ t a how (shCells t.1 o false) V ∧ ∀ r < 64, ∀ x < 16, bits V (16*(16*r+x)) 16 = α r (16*i+x) := by
  have b0 : z.start (n+j) % 1024 = 0 := by
    have ok := ok; unfold filled_ at ok
    simp only [Bool.and_eq_true,Nat.beq_eq] at ok
    unfold Zone.start; rw [Nat.add_mod,ok.1.1.1.2,Nat.mul_mod,ok.1.1.2]; simp
  have ad : ∀ r < 64, ∀ x < 16, (desc false o).address false 2 r x = 1024 + z.start (n+j) + entry r (16*i+x) := fun r hr x hx => by
    rw [e,show z.start (n+j) + Contraction.offset i = z.start (n+j) + 8192*(i/4) + 32*(i%4) by unfold Contraction.offset; omega,Slice.upright b0 (Nat.mod_lt _ (by decide)) hx hr]
    congr 2; omega
  obtain ⟨V,h1,h2⟩ := shared (σ := σ) (c := t.1) (T := 10000*(n+j)+5000) (o := o) (tr := false) (a := fun r x => α r (16*i+x))
    (fun r hr x hx => by
      have hr : r < 64 := hr
      rw [ad r hr x hx,show 1024 + z.start (n+j) + entry r (16*i+x) - 1024 = z.start (n+j) + entry r (16*i+x) by omega]; exact K r hr _ (by omega))
    fun r hr x hx => by rw [ad r hr x hx]; omega
  exact ⟨V,panel_finds hσ flow D hr ok (by rw [e]; unfold Contraction.offset; omega) (by omega) (by rw [e]; unfold Contraction.offset; simp only [Bool.false_eq_true,ite_false]; omega) h1,h2⟩

/-- A turned panel: 16 rows of a matrix of 128 columns. -/
theorem turned (hσ : σ.lines = scriptOf) (flow : σ.Flow) (D : σ.During t a n p p) (hr : role (wp t) = rl) {how : Option AsyncOp} {z : Zone} (ok : filled_ rl z how p j = true) {o : Nat}
    (e : o = z.start (n+j) + 2048*i) (hi : i < 4) (hs : z.size = 16384) {α : Mat} (K : ∀ r < 64, ∀ l < 128, σ.Kept (bytes t.1 2 (z.start (n+j) + entry r l)) (10000*(n+j)+5000) (α r l)) :
    ∃ V, σ.Finds_ t a how (shCells t.1 o true) V ∧ ∀ s < 128, ∀ x < 16, bits V (16*(16*s+x)) 16 = α (16*i+x) s := by
  have b0 : z.start (n+j) % 1024 = 0 := by
    have ok := ok; unfold filled_ at ok
    simp only [Bool.and_eq_true,Nat.beq_eq] at ok
    unfold Zone.start; rw [Nat.add_mod,ok.1.1.1.2,Nat.mul_mod,ok.1.1.2]; simp
  have ad : ∀ r < 128, ∀ x < 16, (desc true o).address true 2 r x = 1024 + z.start (n+j) + entry (16*i+x) r := fun r hr x hx => by rw [e,Slice.turned b0 hi hx hr]
  obtain ⟨V,h1,h2⟩ := shared (σ := σ) (c := t.1) (T := 10000*(n+j)+5000) (o := o) (tr := true) (a := fun r x => α (16*i+x) r)
    (fun r hr x hx => by
      have hr : r < 128 := hr
      rw [ad r hr x hx,show 1024 + z.start (n+j) + entry (16*i+x) r - 1024 = z.start (n+j) + entry (16*i+x) r by omega]; exact K _ (by omega) _ hr)
    fun r hr x hx => by rw [ad r hr x hx]; omega
  exact ⟨V,panel_finds hσ flow D hr ok (by rw [e]; omega) (by omega) (by rw [e,hs]; simp only [ite_true]; omega) h1,h2⟩

/-- A panel in Tensor Memory: 8 columns of cells. -/
theorem columns (hσ : σ.lines = scriptOf) (flow : σ.Flow) (D : σ.During t a n p p) (hr : role (wp t) = rl) {how : Option AsyncOp} {z : Zone} {ρ ρ' : Nat}
    (ok : (z.tensor && spots rl z how ((0,32),0,z.size) p p j ρ ρ' && quiet z ((0,32),0,z.size) ρ ρ' && Nat.ble ρ' 10000) = true) {o m : Nat} (e : o = z.start (n+j) + 8*i) (him : i < m) (hs : 8*m ≤ z.size) {α : Mat}
    (K : ∀ r < 128, ∀ y < 8*m, σ.Kept [.cell t.1 r (z.start (n+j)+y)] (10000*(n+j)+ρ) (State.two (α r (2*y)) (α r (2*y+1)))) (lt : ∀ r y, α r y < 2^16) :
    ∃ V, σ.Finds_ t a how (rectangle t.1 o 128 8) V ∧ ∀ r < 128, ∀ x < 16, bits V (16*(16*r+x)) 16 = α r (16*i+x) := by
  simp only [Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨⟨tz,k1⟩,k2⟩,le⟩ := ok
  obtain ⟨V,h1,h2⟩ := tensor (σ := σ) (c := t.1) (T := 10000*(n+j)+ρ) (o := o) (a := fun r x => α r (16*i+x)) (fun r hr y hy => by
    have := K r hr (8*i+y) (by omega)
    rwa [← Nat.add_assoc,← e,show 2*(8*i+y) = 16*i+2*y by omega,show 16*i+2*y+1 = 16*i+(2*y+1) by omega] at this) fun r _ y _ => lt _ _
  refine ⟨V,fun e' D' r => Kept.read hσ flow D' r D hr k1 (fun l hl => ?_) (rectangle_nonempty (by omega) (by omega)) k2 le h1,h2⟩
  obtain ⟨r',hr',y,hy,rfl⟩ := mem_rectangle.mp hl
  exact ⟨r',o+y-z.start (n+j),by unfold Zone.loc; rw [tz]; simp only [ite_true]; congr 1; omega,⟨⟨Nat.zero_le _,Nat.mod_lt _ (by decide)⟩,by dsimp only; omega,by dsimp only; omega⟩,hr',by omega⟩

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Over.first
#print axioms Lachesis.GatedDelta.Scene.Over.second
#print axioms Lachesis.GatedDelta.Scene.upright
#print axioms Lachesis.GatedDelta.Scene.turned
#print axioms Lachesis.GatedDelta.Scene.columns
