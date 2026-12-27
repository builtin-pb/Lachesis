import Kernels.SparseAttention.Input
import Kernels.SparseAttention.Arithmetic

/-! # Rotary cache loads

Threads 320 through 383 each copy eight 16-byte pieces. A slot outside
the pool still has an address calculation, but cp.async issues only a
zero fill. An in-pool slot is read even past the logical row length. -/

namespace Lachesis.SparseAttention
open Front Flow

variable {k : KLaunch} {d : KDecoded} {th : Thread k} {s l g : Nat}

namespace Rotary

def index (t l g : Nat) := 64*t + (l/8 + 8*g)
def offset (l g : Nat) := Layout.kv 0 (l/8 + 8*g) (512 + 8*(l%8)) 0
def source (k : KLaunch) (s l : Nat) := Arr.kv.addr k + 1152*s + 1024 + 16*(l%8)

theorem fit (hl : l < 64) (hg : g < 8) :
    offset l g + 16 ≤ smBytes ∧ offset l g % 16 = 0 := by
  unfold offset smBytes
  have := Layout.rotary_range (s := 0) (j := l/8+8*g) (e := 512+8*(l%8)) (y := 0)
    (by omega) (by omega) (by omega) (by decide)
  refine ⟨by omega, ?_⟩
  rw [Layout.kv, ite_eq_right (by omega), Layout.sw_low]
  omega

theorem global (h : Setup k d) (th : Thread k) (hs : s < pool k) (l : Nat) :
    (env k d th).bytes (.sp .global) 16 16 (source k s l) =
      some ((List.range 16).map fun j => Box.hostAt k (source k s l + j)) := by
  have hal : 16 ∣ Arr.kv.addr k := h.host.aligned .kv
  have hw := h.words th (a := source k s l) (w := 16) (n := 1) .kv
    (by unfold source; omega) (by simp only [source,Arr.size]; omega) (by decide)
    (by unfold source; omega)
  rw [Env.elems_one] at hw
  obtain ⟨ls,hls,he⟩ := Option.map_eq_some_iff.mp hw
  change [ls] = [(List.range 16).map fun j => Box.hostAt k (source k s l + j)] at he
  rw [hls, List.singleton_inj.mp he]

theorem size (h : Setup k d) (hs : s < 2^32) :
    AluOp.apply .selp [0,16, AluOp.apply (.xor 1)
      [AluOp.apply (.setp .ge 32 false) [s,pool k],0]] =
        if s < pool k then 16 else 0 := by
  rw [a_geu, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by have := h.pool_lt; omega : pool k < 2^32)]
  by_cases e : s < pool k
  · rw [ind_zero (by omega : ¬pool k ≤ s), ite_eq_left e]; rfl
  · rw [ind_one (by omega : pool k ≤ s), ite_eq_right e]; rfl

/-- The signed slot product is needed only on the in-pool branch. -/
theorem address (h : Setup k d) (l : Nat) (hs : s < pool k) :
    let w := AluOp.apply (.mulWide 32 true) [576,s]
    let a := AluOp.apply (.add 64) [Arr.kv.addr k,AluOp.apply (.shl 64) [w,1]]
    let b := AluOp.apply (.add 64) [a,16*(l%8)]
    let c := AluOp.apply (.add 64) [b,1024]
    ofInt 64 ((c:Int)+0) = source k s l := by
  have ha := h.area .kv
  simp only [Arr.size] at ha
  dsimp only
  rw [wide32 (by decide) (by have := h.pool_lt; omega), a_shl (P := 2) rfl,
    a_add, a_add, a_add, Int.add_zero, ofInt_nat (Nat.mod_lt _ (by decide))]
  unfold source
  omega

end Rotary

namespace Tree

def rotaryCopy (k : KLaunch) (c l g s : Nat) : Tree → Tree :=
  record none fun u =>
    let dst := smBytesAt c (Rotary.offset l g) 16
    let src := (List.range 16).map fun j => Box.hostAt k (Rotary.source k s l + j)
    ⟨[[.issue .cpAsync]], [if s < pool k then
      [⟨src, .read .weak (.feed .src) (u.unit 0 0)⟩, ⟨dst, .copy 0⟩]
      else [⟨dst, .write .weak 0⟩]]⟩

def rotaryArrive (c i l : Nat) : Tree → Tree :=
  record (some (.arrive 229536 i l)) fun u =>
    ⟨[[.issue .cpArrive]], [[.signal (mb c 229536) (.mb 1 0) (u.unit 0 0)]]⟩

end Tree

namespace Walk
variable {pc n m : Nat} {b : Regs} {q : Tree}

theorem rotaryCopy (h : Setup k d) {dst src size : Src Nat} {v : Nat}
    (hl : l < 64) (hg : g < 8)
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.cpAsync dst src 16 size))
    (ha : opd 0 b dst = some (adr (Rotary.offset l g))) (hs : opd 0 b src = some v)
    (hv : s < pool k → v = Rotary.source k s l)
    (hn : opd 0 b size = some (if s < pool k then 16 else 0))
    (cont : Walk (env k d th) n (pc+1) m b q) :
    Walk (env k d th) (n+1) pc m b (Tree.rotaryCopy k th.1 l g s q) := by
  have T := h.ofText th
  obtain ⟨hb,he⟩ := Rotary.fit hl hg
  have hd : (env k d th).bytes (.sp .shared) 16 16 (adr (Rotary.offset l g)) =
      some (smBytesAt th.1 (Rotary.offset l g) 16) :=
    h.bytesOwn th (.inl rfl) hb (by decide) he (by decide)
  refine record h (after := fun _ _ s => s.adv) hp hc ?_
    (fun _ _ _ hz => ⟨_,hz.next,cont⟩)
  intro x hx u w
  by_cases hr : s < pool k
  · simp only [Instr.step, hx.kn.opd T ha, hx.kn.opd T hs, hx.kn.opd T hn, hr, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some, hd]
    simp [guard, hv hr, Rotary.global h th hr l,
      show (smBytesAt th.1 (Rotary.offset l g) 16).take 16 = smBytesAt th.1 (Rotary.offset l g) 16 from rfl]
  · simp only [Instr.step, hx.kn.opd T ha, hx.kn.opd T hs, hx.kn.opd T hn, hr, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some, hd]
    simp [guard]

theorem rotaryArrive (h : Setup k d) {a : Src Nat} {i : Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.cpArrive false a))
    (ha : opd 0 b a = some (adr 229536))
    (cont : Walk (env k d th) n (pc+1) m b q) :
    Walk (env k d th) (n+1) pc m b (Tree.rotaryArrive th.1 i l q) := by
  refine record h (after := fun _ _ s => s.adv) hp hc ?_
    (fun _ _ _ hz => ⟨_,hz.next,cont⟩)
  intro x hx u w
  simp [Instr.step, hx.kn.opd (h.ofText th) ha, h.word th (.inl rfl) (o := 229536) (by decide)]

end Walk
end Lachesis.SparseAttention
