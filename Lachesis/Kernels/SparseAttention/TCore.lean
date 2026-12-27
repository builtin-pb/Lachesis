import Kernels.SparseAttention.Tree
import Kernels.SparseAttention.GeometryCp
import Kernels.SparseAttention.GeometryIssue

/-!
# Tensor Core instructions in the issuer's walk

Every instruction advances the PC, preserving the register bank and meeting
count. The copy and product each issue one unit. A commit's unit signals the
specified phase of a single barrier. Only that instruction adds a tick.
-/

namespace Lachesis.SparseAttention
open Front Flow

namespace Tree

def cp (c s i : Nat) (q : Tree) : Tree :=
  .ask { effect := fun _ w _ r => r =
           ⟨[[.issue (.tcCp true)]],
            [[⟨Layout.keys c s i, .read .weak (.feed .src) (w.unit 0 0)⟩,
              ⟨rectangle c (Layout.qCol i) 128 8, .copy 0⟩]]⟩ }
    fun _ _ => q

def qk (c s i : Nat) (q : Tree) : Tree :=
  .ask { effect := fun _ w v r => r =
           Layout.record (Layout.qk s i) (Numerics.dot Layout.wsKey Numerics.blackwell)
             (rectangle c (Layout.qCol i) 128 8) (Layout.keys c s i) (Layout.dst c 400 128) w v }
    fun _ _ => q

def pv (c s u i : Nat) (acc : Bool) (q : Tree) : Tree :=
  .ask { effect := fun _ w v r => r =
           Layout.record (Layout.pv s u i acc) (Numerics.dot Layout.wsKey Numerics.blackwell)
             (Layout.probs c i) (Layout.vals c s u i) (Layout.dst c (128*u) 256) w v }
    fun _ _ => q

def commit (c o phase : Nat) (q : Tree) : Tree :=
  .ask { tick := some (.arrive o phase 0)
         effect := fun _ w _ r =>
           r = ⟨[[.issue .commit]], [[.signal (mb c o) (.mb 1 0) (w.unit 0 0)]]⟩ }
    fun _ _ => q

end Tree

namespace Walk

variable {k : KLaunch} {d : KDecoded} {t : Thread k}
  {n pc m s i u x phase o : Nat} {b : Regs} {q : Tree} {acc : Bool}
  {rd ra rb ri en : Src Nat}

private theorem single {ins : Instr Nat} {tick : Option MbOp} {reply : Told → Pick → Rec}
    (H : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,ins))
    (step : ∀ st, Knows st b → ∀ w v,
      Instr.step (env k d t) st w v ins = some (reply w v,st.adv))
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b
      (.ask { tick := tick, effect := fun _ w v r => r = reply w v } fun _ _ => q) := by
  apply issue (H.ofText t) hp hc
  · intro st hs
    exact ⟨⟨fun _ => .arrived 0, fun _ _ => .arrived 0, fun _ => none⟩,
      ⟨fun _ => 0, fun _ _ _ => none⟩,_,_,step st hs.kn _ _⟩
  intro st r z w v hs h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans (step st hs.kn w v)))
  exact ⟨rfl,fun _ _ => ⟨hs.mt,cont _ hs.next⟩⟩

theorem cp (H : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.tcCp .s128x256b rd 0 rb))
    (hs : s < 3) (hi : i < 18)
    (hd : opd 0 b rd = some (Layout.qCol i))
    (hb : opd 0 b rb = some (Layout.kWord s i))
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.cp t.1 s i q) := by
  refine single H hp hc ?_ cont
  intro st hy
  exact Layout.cp_step H hs hi (hy.opd (H.ofText t) hd) (hy.opd (H.ofText t) hb)

theorem qk (H : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.mma .wsF16 rd 0 ra (some 0) rb ri [] none en))
    (hs : s < 3) (hi : i < 18)
    (hd : opd 0 b rd = some 400)
    (ha : opd 0 b ra = some (Layout.qCol i))
    (hb : opd 0 b rb = some (Layout.kWord s i))
    (hid : opd 0 b ri = some 69207184)
    (hen : opd 0 b en = some x) (he : (x != 0) = (i != 0))
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.qk t.1 s i q) := by
  refine single H hp hc ?_ cont
  intro st hy
  have T := H.ofText t
  exact Layout.qk_step H hs hi (hy.opd T hd) (hy.opd T ha) (hy.opd T hb)
    (hy.opd T hid) (hy.opd T hen) he

theorem pv (H : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.mma .wsF16 rd 0 ra none rb ri [] none en))
    (hs : s < 3) (hu : u < 2) (hi : i < 4)
    (hd : opd 0 b rd = some (128*u))
    (ha : opd 0 b ra = some (Layout.pWord i))
    (hb : opd 0 b rb = some (Layout.vWord s u i))
    (hid : opd 0 b ri = some 71369872)
    (hen : opd 0 b en = some x) (he : (x != 0) = acc)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.pv t.1 s u i acc q) := by
  refine single H hp hc ?_ cont
  intro st hy
  have T := H.ofText t
  exact Layout.pv_step H hs hu hi (hy.opd T hd) (hy.opd T ha) (hy.opd T hb)
    (hy.opd T hid) (hy.opd T hen) he

theorem commit (H : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.commit ra none))
    (ha : opd 0 b ra = some (adr o)) (ho : o + 8 ≤ smBytes ∧ o % 8 = 0)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.commit t.1 o phase q) := by
  refine single H hp hc ?_ cont
  intro st hy w v
  have h : (env k d t).mbar .cluster (adr o) = some (mb t.1 o) :=
    H.bytesOwn t (.inr rfl) ho.1 (by decide) ho.2 (by decide)
  simp [Instr.step, hy.opd (H.ofText t) ha, h]

end Walk
end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Walk.cp
#print axioms Lachesis.SparseAttention.Walk.qk
#print axioms Lachesis.SparseAttention.Walk.pv
#print axioms Lachesis.SparseAttention.Walk.commit
