import Kernels.GatedDelta.LoaderFill

/-! # What one transfer consumes

The copy reads two map coordinates plus the head index. Values use a
fourth coordinate for the low bit of the head. A frame of earlier
registers survives each elected body, including the nonleader path.
-/

namespace Lachesis.GatedDelta.Loader
open Front Flow

variable {e : Env Nat Loc} {n n' pc pc' m m' : Nat}
  {b focus : Regs} {q q' : Tree}

/-- Present the operands of a block first. Duplicating a register
with the very value already recorded changes no lookup. -/
theorem focused (saved : Keeps b focus)
    (cont : Walk e n' pc' m' b q')
    (body : Walk e n' pc' m' (focus ++ b) q' → Walk e n pc m (focus ++ b) q) :
    Walk e n pc m b q := by
  have look (x : Nat) : (focus ++ b).lookup x = b.lookup x := by
    rw [List.lookup_append]
    cases sel : focus.lookup x with
    | none => rfl
    | some y => exact (saved.lookup sel).symm
  have hf {z : State} : Knows z (focus ++ b) ↔ Knows z b :=
    by unfold Knows; simp only [look]
  intro s hs
  exact body (fun u hu => cont u ⟨hu.pc,hu.mt,hf.mp hu.kn,hu.rest⟩) s
    ⟨hs.pc,hs.mt,hf.mpr hs.kn,hs.rest⟩

theorem dropHigh {base : Regs} (cut bound : Nat)
    (cont : Walk e n pc m base q)
    (low : base.all (fun z => z.1 < bound) = true)
    (high : (b.take cut).all (fun z => bound ≤ z.1) = true)
    (tail : b.drop cut = base) : Walk e n pc m b q :=
  Walk.select (keep := []) (base := base) cut bound cont low high tail trivial

def Piece.index : Piece → Nat → Nat
  | .second,j => j-1
  | .last,j => j+1
  | _,j => j

theorem rowStart {a j : Nat} (hr : a + 64*(j+1) < 2^31) :
    AluOp.apply (.add 32) [AluOp.apply (.shl 32) [j,6],a] = a+64*j := by
  rw [a_shl (P := 64) rfl,a_add]
  omega

theorem rowSecond {a j : Nat} (hr : a + 64*(j+1) < 2^31) (hj : 0 < j) :
    AluOp.apply (.add 32) [AluOp.apply (.add 32) [AluOp.apply (.shl 32) [j-1,6],a],64] =
      a+64*j := by
  rw [rowStart (by omega),a_add]
  omega

theorem rowLast {a j : Nat} (hr : a + 64*(j+1) < 2^31) :
    AluOp.apply (.add 32) [AluOp.apply (.add 32) [AluOp.apply (.shl 32) [j+1,6],a],4294967232] =
      a+64*j := by
  rw [a_shl (P := 64) rfl,a_add,a_add]
  omega

theorem stage {x : Channel} (z : Nat) :
    AluOp.apply (.add 32) [1024, AluOp.apply (.shl 32) [z%x.depth,14]] =
      adr (16384*(z%x.depth)) := by
  have := depth x
  have := Nat.mod_lt z x.depth_pos
  rw [a_shl (P := 16384) rfl, a_add]
  unfold adr
  omega

theorem slot {x : Channel} (z : Nat) :
    AluOp.apply (.add 32) [1024, AluOp.apply (.shl 32) [z%x.depth,3]] =
      adr (8*(z%x.depth)) := by
  have := depth x
  have := Nat.mod_lt z x.depth_pos
  rw [a_shl (P := 8) rfl, a_add]
  unfold adr
  omega

theorem signal (x : Channel) (z : Nat) :
    AluOp.apply (.add 32) [adr (8*(z%x.depth)),x.base] = adr (x.word false z).off := by
  have := depth x
  have := base x
  have := Nat.mod_lt z x.depth_pos
  rw [a_add]
  simp only [Channel.word,MbWord.off,adr,Bool.false_eq_true,↓reduceIte]
  omega

theorem arriveDisp (x : Channel) (z : Nat) :
    ofInt 32 ((adr (8*(z%x.depth)) : Int) + x.base) = adr (x.word false z).off := by
  have := depth x
  have := base x
  have := Nat.mod_lt z x.depth_pos
  apply ofInt_add <;> simp only [Channel.word,MbWord.off,adr,Bool.false_eq_true,↓reduceIte] <;> omega

theorem zeroDisp (x : Channel) (z : Nat) :
    ofInt 32 ((adr (x.word false z).off : Int) + 0) = adr (x.word false z).off := by
  have := depth x
  have := base x
  have := Nat.mod_lt z x.depth_pos
  apply ofInt_add <;> simp only [Channel.word,MbWord.off,adr,Bool.false_eq_true,↓reduceIte] <;> omega

theorem destDisp (l : Port) (z u : Nat) (hu : u < 2) :
    ofInt 32 ((adr (16384*(z%l.x.depth)) : Int) + (↑(l.offset+8192*u) : Int)) =
      adr (l.dest z u) := by
  have := (l.room z u hu).1
  apply ofInt_add
  · unfold Port.dest adr; omega
  · unfold smBytes at this; unfold adr; omega

def coordRegs (l : Port) (h r u : Nat) : List Nat :=
  if l.map.val < 2 then [64*u,r,h/2] else [64*u,r,h%2,h/2]

theorem intCoords (l : Port) {h r u : Nat} (hh : h < 32) (hr : r < 2^31) (hu : u < 2) :
    (coordRegs l h r u).map (toInt 32) = coords l.map h r u := by
  unfold coordRegs coords
  split <;> simp only [List.map_cons,List.map_nil,signed_nat (n := 64*u) (by omega), signed_nat hr,
    signed_nat (n := h/2) (by omega),signed_nat (n := h%2) (by omega)]

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

theorem issue (s : Setup k d) (l : Port) {h r u f z : Nat}
    {dst src bar : Src Nat} {cs : List (Src Nat)}
    (hh : h < 32) (hr : r < 2^31) (hu : u < 2)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some bar) none false))
    (hd : opd 0 b dst = some (adr (l.dest z u))) (hf : opd 0 b src = some (work k t.1 l.map))
    (hb : opd 0 b bar = some (adr (l.x.word false z).off))
    (hcs : vals 0 b cs = some (coordRegs l h r u))
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b
      (.ask (Walk.loadBox k t.1 l.map f h r u (l.dest z u) (l.x.word false z) (z/l.x.depth))
        (fun _ _ => q)) :=
  Walk.loadTile s hp hc hd hf hb hcs (intCoords l hh hr hu) hh hu
    (l.room z u hu).1 (l.room z u hu).2 (Nat.mod_lt z l.x.depth_pos) cont

end Lachesis.GatedDelta.Loader
