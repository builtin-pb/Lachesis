import Kernels.GatedDelta.NumPanel

/-! # A run of products leaves the claim's products

Each multiplication stands at a cue of its own and adds to what the one before left. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
open Slice (desc shCells)
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {rl : Role} {a n j p : Nat}

theorem Slice.words_lt {y : Slice} {c : Nat} {u : Told} {v : Pick} : ∀ w ∈ y.words c u v, w < 2^32 := by
  intro w hw
  obtain ⟨_,-,rfl⟩ := List.mem_map.mp hw
  exact Nat.mod_lt _ (by decide)

theorem Slice.words_length {y : Slice} {c : Nat} {u : Told} {v : Pick} : (y.words c u v).length = (y.dCells c).length := by
  have n1 : (y.dCells c).length = (y.op.cells 1 0).length := by rw [allCells]; simp [dCells]
  rw [n1]; simp [words,Mma.outs]

theorem foldr_lt {b : Nat} : ∀ {ws : List Nat}, (∀ w ∈ ws, w < 2^b) → ws.foldr (fun w acc => w + 2^b*acc) 0 < 2^(b*ws.length)
  | [], _ => by simp
  | w :: ws, h => by
    have ih := foldr_lt (fun w hw => h w (.tail _ hw))
    have := h w (.head _)
    rw [List.foldr_cons,List.length_cons,show b*(ws.length+1) = b + b*ws.length by ring,pow_add]
    calc _ < 2^b + 2^b*_ := Nat.add_lt_add_right this _
      _ = 2^b*(_+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih

namespace Scene

/-- What the item reads there by the operation is the number `V`. -/
def Finds_ (σ : Scene H) (t : Thread k) (a : Nat) (how : Option AsyncOp) (fp : List Loc) (V : Nat) : Prop := ∀ e, σ.Did e t a how fp → H.X.Reads e → H.X.rv e = .num V

/-- The box of a product's result in the stage of its buffer. -/
def _root_.Lachesis.GatedDelta.Slice.box (sh : Shape) (o : Nat) : (Nat × Nat) × Nat × Nat := ((0,sh.id.m/4),o,o+sh.id.n)

theorem dCells_lies {y : Slice} {z : Zone} {N o : Nat} (ht : z.tensor = true) (e : z.start N + o = y.dst) (h : o + y.shape.id.n ≤ z.size) : Lies z t.1 N (Slice.box y.shape o) (y.dCells t.1) := by
  intro l hl
  obtain ⟨r,h1,h2,o',h3,h4,rfl⟩ := (Slice.mem_dCells _).mp hl
  refine ⟨r,o'-z.start N,?_,⟨⟨Nat.zero_le _,h2⟩,?_,?_⟩,h1,?_⟩
  · unfold Zone.loc; rw [ht]; simp only [ite_true]; congr 1; omega
  all_goals first | (unfold Slice.box; dsimp only; omega) | omega

/-- **A multiplication**, element by element. -/
theorem mma (hσ : σ.lines = scriptOf) {y : Slice} {u : Told} {v : Pick} {x : Tree.Item} (hx : (σ.tags t)[a]? = some (some x)) (e : x.recd = y.record t.1 u v)
    (D : σ.During t a n p p) (hr : role (wp t) = rl) {A B C : Nat} (hA : σ.Finds_ t a (some y.issued) (y.aCells t.1) A) (hB : σ.Finds_ t a (some y.issued) (y.bCells t.1) B)
    (hC : y.acc = true → σ.Finds_ t a (some y.issued) (y.dCells t.1) C) {z : Zone} {o ρ ρ' : Nat} (ht : z.tensor = true) (hd : z.start (n+j) + o = y.dst) (ho : o + y.shape.id.n ≤ z.size)
    (ok : spots rl z (some y.issued) (Slice.box y.shape o) p p j ρ ρ = true) (q : quiet z (Slice.box y.shape o) (ρ+1) ρ' = true) (le : ρ' ≤ 10000) :
    ∀ r < y.shape.id.m, ∀ s < y.shape.id.n, ∃ w, Product .tc 16 1 (fun x => bits A (16*(16*r+x)) 16) (fun x => bits B (16*(16*s+x)) 16) (if y.acc then bits C (32*(y.shape.id.n*r+s)) 32 else 0) w ∧
      ∀ T, 10000*(n+j)+ρ < T → T ≤ 10000*(n+j)+ρ' → σ.Kept [.cell t.1 (y.op.dRow r) (y.dst+s)] T w := by
  have rA : u.unit 0 0 = .num A := by
    obtain ⟨e',D',r,h⟩ := did_reads hx e (q := 0) rfl
    exact h.symm.trans (hA e' D' r)
  have rB : u.unit 0 1 = .num B := by
    obtain ⟨e',D',r,h⟩ := did_reads hx e (q := 1) rfl
    exact h.symm.trans (hB e' D' r)
  have rC : y.acc = true → u.unit 0 2 = .num C := fun acc => by
    obtain ⟨e',D',r,h⟩ := did_reads hx e (q := 2) (fp := y.dCells t.1) (o := .acc) (by unfold Slice.reads; rw [acc]; rfl)
    exact h.symm.trans (hC acc e' D' r)
  obtain ⟨e',D',w,h⟩ := did_writes hx e
  have cb : ∀ l ∈ y.dCells t.1, (H.X.space l).bits = 32 := fun l hl => by obtain ⟨_,-,-,_,-,-,rfl⟩ := (Slice.mem_dCells _).mp hl; rw [H.graph.space]; rfl
  intro r hr' s hs
  obtain ⟨at_,w',hw,P⟩ := Slice.word y (c := t.1) (v := v) rA rB rC hr' hs
  refine ⟨w',P,fun T h1 h2 => ?_⟩
  have K := (Kept.write hσ D' w h (by rw [span_eq cb,← Slice.words_length (u := u) (v := v)]; exact foldr_lt Slice.words_lt) D hr ok (dCells_lies ht hd ho) q le h1 h2).one at_
  rwa [cb _ (List.mem_of_getElem? at_),words_bits Slice.words_lt hw] at K

/-- **A run of `m` multiplications** that add to one another: the `i`th stands at the cue `p i`, has the numbers `A i` and `B i`, and writes at the rank `ρ i`. -/
theorem run (hσ : σ.lines = scriptOf) (flow : σ.Flow) {sh : Shape} {dst : Nat} {l rr : Nat → Nat} {acc : Nat → Bool} {at_ p ρ A B : Nat → Nat} {m : Nat} (later : ∀ i, acc (i+1) = true)
    (item : ∀ i < m, ∃ x u v, (σ.tags t)[at_ i]? = some (some x) ∧ x.recd = Slice.record ⟨sh,dst,l i,rr i,acc i⟩ t.1 u v) (D : ∀ i < m, σ.During t (at_ i) n (p i) (p i)) (hr : role (wp t) = rl)
    {α β : Mat} (hA : ∀ i < m, σ.Finds_ t (at_ i) (some (.mma dst (sh.id.m,sh.id.n))) (Slice.aCells ⟨sh,dst,l i,rr i,acc i⟩ t.1) (A i) ∧ ∀ r < sh.id.m, ∀ x < 16, bits (A i) (16*(16*r+x)) 16 = α r (16*i+x))
    (hB : ∀ i < m, σ.Finds_ t (at_ i) (some (.mma dst (sh.id.m,sh.id.n))) (Slice.bCells ⟨sh,dst,l i,rr i,acc i⟩ t.1) (B i) ∧ ∀ s < sh.id.n, ∀ x < 16, bits (B i) (16*(16*s+x)) 16 = β s (16*i+x))
    {z : Zone} {o : Nat} (ht : z.tensor = true) (hd : z.start (n+j) + o = dst) (ho : o + sh.id.n ≤ z.size)
    (ok : ∀ i < m, (spots rl z (some (.mma dst (sh.id.m,sh.id.n))) (Slice.box sh o) (p i) (p i) j (ρ i) (ρ i) && quiet z (Slice.box sh o) (ρ i) (ρ i) && quiet z (Slice.box sh o) (ρ i+1) (ρ (i+1)) && Nat.blt (ρ i) (ρ (i+1)) && Nat.ble (ρ (i+1)) 10000) = true)
    {z₀ : Mat} (h₀ : if acc 0 then ∀ r < sh.id.m, ∀ s < sh.id.n, σ.Kept [.cell t.1 (Mma.dRow (Slice.op ⟨sh,dst,0,0,true⟩) r) (dst+s)] (10000*(n+j)+ρ 0) (z₀ r s) else z₀ = fun _ _ => 0) :
    ∀ i ≤ m, ∃ w : Mat, ∀ r < sh.id.m, ∀ s < sh.id.n, Product .tc 16 i (α r) (β s) (z₀ r s) (w r s) ∧
      (0 < i → ∀ T, 10000*(n+j)+ρ (i-1) < T → T ≤ 10000*(n+j)+ρ i → σ.Kept [.cell t.1 (Mma.dRow (Slice.op ⟨sh,dst,0,0,true⟩) r) (dst+s)] T (w r s)) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨z₀,fun r _ s _ => ⟨⟨fun _ => z₀ r s,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩,fun h => absurd h (lt_irrefl _)⟩⟩
  | succ i ih =>
    intro hi
    obtain ⟨w,hw⟩ := ih (by omega)
    obtain ⟨x,u,v,hx,e⟩ := item i hi
    have ok' := ok i hi
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok'
    obtain ⟨⟨⟨⟨k1,k2⟩,k3⟩,k4⟩,k5⟩ := ok'
    -- what it adds to
    have hC : ∃ C, acc i = true → σ.Finds_ t (at_ i) (some (.mma dst (sh.id.m,sh.id.n))) (Slice.dCells ⟨sh,dst,l i,rr i,acc i⟩ t.1) C ∧ ∀ r < sh.id.m, ∀ s < sh.id.n, bits C (32*(sh.id.n*r+s)) 32 = w r s := by
      by_cases ha : acc i = true
      · have K : ∀ r < sh.id.m, ∀ s < sh.id.n, σ.Kept [.cell t.1 (Mma.dRow (Slice.op ⟨sh,dst,0,0,true⟩) r) (dst+s)] (10000*(n+j)+ρ i) (w r s) := by
          intro r hr s hs
          cases i with
          | zero =>
            rw [ite_eq_left ha] at h₀
            obtain ⟨⟨f,f0,f1,-⟩,-⟩ := hw r hr s hs
            rw [← f1,f0]; exact h₀ r hr s hs
          | succ i =>
            have b := ok i (by omega)
            simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at b
            exact (hw r hr s hs).2 (Nat.succ_pos _) _ (by rw [Nat.add_sub_cancel]; omega) le_rfl
        obtain ⟨C,hC,bC⟩ := summand (y := ⟨sh,dst,l i,rr i,acc i⟩) (c := t.1) (a := w) K
        exact ⟨C,fun _ => ⟨fun e' D' r => Kept.read hσ flow D' r (D i hi) hr k1 (dCells_lies ht hd ho) (fun h => by have := Slice.nonempty ⟨sh,dst,l i,rr i,acc i⟩ t.1; rw [h] at this; cases this) k2 (by omega) hC,bC⟩⟩
      · exact ⟨0,fun h => absurd h ha⟩
    obtain ⟨C,hC⟩ := hC
    have M := mma hσ hx e (D i hi) hr (hA i hi).1 (hB i hi).1 (fun h => (hC h).1) ht hd ho k1 k3 k5
    have M' : ∀ r s, ∃ w', r < sh.id.m → s < sh.id.n → _ := fun r s => by
      by_cases h : r < sh.id.m ∧ s < sh.id.n
      · obtain ⟨w',h'⟩ := M r h.1 s h.2; exact ⟨w',fun _ _ => h'⟩
      · exact ⟨0,fun h1 h2 => absurd ⟨h1,h2⟩ h⟩
    choose w' h' using M'
    refine ⟨w',fun r hr s hs => ?_⟩
    obtain ⟨P,K⟩ := h' r s hr hs
    refine ⟨(hw r hr s hs).1.snoc ?_,fun _ T h1 h2 => K T h1 h2⟩
    have s0 : (if acc i then bits C (32*(sh.id.n*r+s)) 32 else 0) = w r s := by
      split
      · next h => exact (hC h).2 r hr s hs
      · next h =>
        cases i with
        | zero =>
          rw [ite_eq_right h] at h₀
          obtain ⟨⟨f,f0,f1,-⟩,-⟩ := hw r hr s hs
          rw [← f1,f0,h₀]
        | succ i => exact absurd (later i) h
    have P : Product .tc 16 1 (fun x => bits (A i) (16*(16*r+x)) 16) (fun x => bits (B i) (16*(16*s+x)) 16) (if acc i then bits C (32*(sh.id.n*r+s)) 32 else 0) (w' r s) := P
    rw [s0] at P
    exact P.congr (fun x hx => (hA i hi).2 r hr x (by omega)) (fun x hx => (hB i hi).2 s hs x (by omega))

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.mma
#print axioms Lachesis.GatedDelta.Scene.run
