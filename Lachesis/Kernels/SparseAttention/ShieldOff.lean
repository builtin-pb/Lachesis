import Kernels.SparseAttention.ShieldRows
import Kernels.SparseAttention.ShieldClock

/-! # Where ordinary shared addresses can point

The mask, scale and output scratch buffers almost abut the scheduler.
Check over every thread and every buffer stage. Tensor maps are checked
separately against the free region reserved for tiles. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

def addrs (p : Nat) (a : Src Nat) (f : Nat → Bool) : Bool :=
  let row := a.reg?.bind (find p)
  let key := (row.map Row.base).getD 0
  let lane := row.any Row.byLane
  allAt p key lane fun x v => (rowS p key lane x v a).any f

theorem addrs_at {k : KLaunch} {d : KDecoded} {t : Thread k} {s : State} {p : Nat}
    {a : Src Nat} {f : Nat → Bool} (h : Setup k d) (hk : Known p t.2.val s.regs)
    (hz : (zone p).has t.2.val = true) (hc : addrs p a f = true) :
    ∃ y, s.val (env k d t) a = some y ∧ f y = true := by
  simp only [addrs] at hc
  obtain ⟨y,hy,hf⟩ := opt_any (allAt_value hz hc s.regs)
  exact ⟨y,hk.src h hy,hf⟩

def off (n a : Nat) : Bool :=
  Nat.ble 1024 a &&
    (Nat.ble (a+n) 230648 || (Nat.ble 230676 a && Nat.ble (a+n) 231712))

def easy : Instr Reg → Bool
  | .ld .weak (.sp .param) .. | .st .weak (.sp .global) .. | .alu .. | .approx .. | .unpack ..
  | .bra .. | .elect .. | .fence .. | .tcLd .. | .tcSt .. | .clcQuery .. | .shfl .. | .policy ..
  | .tcWait .. | .mapa .. | .barWarp .. | .groupCommit .. | .asyncWait .. | .vote .. | .exit
  | .dealloc .. | .ldNc .. => true
  | _ => false

def tileMap (v : Nat) : Bool :=
  Nat.beq v (place 128) || Nat.beq v (place 512) || Nat.beq v (place 1152)

def clearAt (p : Nat) : Instr Reg → Bool
  | .cpBulk (.sp .global) (.sp .shared) dst _ (.tile [_]) none none false =>
    addrs p dst (Nat.beq (place 896))
  | .cpBulk dw (.sp .global) dst src (.tile bs) (some mb) none false =>
    decide (dw = .sp .shared ∨ dw = .cluster) && Nat.ble bs.length 4 && addrs p src tileMap &&
    addrs p dst (fun y => Nat.ble 1024 y && Nat.ble y 201728) && addrs p mb (off 8)
  | .arrive _ (.sp .shared) _ a _ _ | .waitLoop _ _ _ a _ _ _ _ _ _
  | .commit a none | .cpArrive false a | .mbTx false _ .cluster a _ => addrs p a (off 8)
  | .cpAsync a _ n _ => addrs p a (off n)
  | .ld .weak (.sp .shared) n ds a => addrs p a (off (n*ds.length))
  | .st .weak (.sp .shared) n a xs => addrs p a (off (n*xs.length))
  | .bar b _ .sync => addrs p b fun y => Nat.blt y 16 && !Nat.beq y 0
  | .mma .. | .tcCp .. => true
  | i => easy i

def special : List Nat :=
  [2132,2134,2142,2409,2411,2419,2812,2814,2822,2950,2952,2960,2979,2982,
   2983,2985,2986,2987,2994,3197,3199,3207]

def ordinary (p : Nat) (i : Instr Reg) : Bool :=
  (match i with | .tryCancel .. => false | _ => true) &&
  !note p && Nat.beq (after p) (part p) && clearAt p i

noncomputable def batch (a : Nat) : Bool := (List.range 1000).all fun i =>
  Nat.blt (a+i) 126 || !Nat.blt (a+i) 3212 || special.any (Nat.beq (a+i)) ||
  ordinary (a+i) (line (a+i)).2

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem cl0 : batch 0 = true := by decide +kernel
private theorem cl1 : batch 1000 = true := by decide +kernel
private theorem cl2 : batch 2000 = true := by decide +kernel
private theorem cl3 : batch 3000 = true := by decide +kernel

theorem lines_clear {p : Nat} (hp : 126 ≤ p) (hp' : p < 3212) (hs : p ∉ special) :
    ordinary p (line p).2 = true := by
  have key (a : Nat) (h : batch a = true) (h1 : a ≤ p) (h2 : p < a+1000) :
      ordinary p (line p).2 = true := by
    have := List.all_eq_true.1 h (p-a) (List.mem_range.2 (by omega))
    rw [show a + (p-a) = p by omega] at this
    simp only [Bool.or_eq_true,Nat.blt_eq,Bool.not_eq_true',← Bool.not_eq_true] at this
    apply this.resolve_left
    rintro ((h|h)|h)
    · omega
    · omega
    obtain ⟨a,ha,h⟩ := List.any_eq_true.1 h
    exact hs ((Nat.eq_of_beq_eq_true h).symm ▸ ha)
  rcases show p < 1000 ∨ (1000 ≤ p ∧ p < 2000) ∨ (2000 ≤ p ∧ p < 3000) ∨
      3000 ≤ p by omega with h | h | h | h
  exacts [key _ cl0 (by omega) h,key _ cl1 h.1 h.2,key _ cl2 h.1 h.2,key _ cl3 h (by omega)]

end Lachesis.SparseAttention.Shield
