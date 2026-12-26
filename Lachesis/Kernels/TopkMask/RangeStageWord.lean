import Kernels.TopkMask.RangeTransfer
import Kernels.TopkMask.LanePivot
import Kernels.TopkMask.Radix

/-! # The first radix pass, K261–398

A vector load supplies the four binary32 bit patterns. Each is
converted by the same setp, selp, xor sequence. The optional singleton
stores them together. All other visits perform four scalar stores. -/

namespace Lachesis.TopkMask.Stage
open Front Flow VectorPass

variable {S : Launches} {t : S.Thread} {k r state i phase j e : Nat}
  {m n pc d a x : Nat} {b : Regs} {bad : Record → Prop} {tail : Route}

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

private def sign (x : Nat) := AluOp.apply (.setp .gt 32 true) [x, 4294967295]
private def mask (x : Nat) := AluOp.apply .selp [2147483648, 4294967295, sign x]

/-- Defined even on speculative values from the machine's picks. -/
def make (x : Nat) := AluOp.apply (.xor 32) [mask x, x]

theorem make_eq (hx : x < 2^32) : make x = key x := Radix.make_key hx

def word (t : S.Thread) (j e : Nat) :=
  Lane.sharedWord t (2080 + 4 * cursor 4 t.2.2.val j + e * 4)

/-- The store and a later scalar read name the identical bytes.
The reader is generally a different lane of the same block. -/
theorem read_key {u : S.Thread} (hl : u.1.val = t.1.val) (hc : u.2.1.val = t.2.1.val)
    (he : cursor 1 u.2.2.val i = cursor 4 t.2.2.val j + e) :
    Lane.keyWord u i = word t j e := by
  unfold Lane.keyWord word Lane.sharedWord
  rw [hl, hc, he, show 2080 + 4 * (cursor 4 t.2.2.val j + e) =
    2080 + 4 * cursor 4 t.2.2.val j + e * 4 by omega]

def scalars (t : S.Thread) (j site : Nat) (y : Told) (p : Pick) :=
  (List.range 4).map fun e =>
    (site + 4 * e, Action.writes .weak [word t j e] [make ((y.own e).loaded 4 (p.num e))])

def writes (t : S.Thread) (j : Nat) (y : Told) (p : Pick) :=
  if j < count t % 2 then
    [(220, Action.writes .weak ((List.range 4).map (word t j)) ((loaded y p).map make))]
  else scalars t j (if j % 2 = count t % 2 then 235 else 252) y p

def script (t : S.Thread) (r : Nat) (tail : Route) :=
  suffix t r (tag 207 228 248 (count t)) (writes t) tail 0

theorem records (t : S.Thread) (r : Nat) (tail : Route) (m : Nat) (o : Replies) :
    script t r tail m o = (List.range (count t)).flatMap (fun j =>
      (tag 207 228 248 (count t) j, Action.reads (words t r j 0) (o j).1) ::
        writes t j (o j).1 (o j).2) ++ tail m (fun j => o (j + count t)) :=
  VectorPass.records t r _ (writes t) tail m o

theorem writes_first (hp : j % 2 = count t % 2) {y : Told} {p : Pick} :
    writes t j y p = scalars t j 235 y p := by
  unfold writes
  rw [ite_eq_right (by omega), ite_eq_left hp]

theorem writes_second (hp : j % 2 = count t % 2) {y : Told} {p : Pick} :
    writes t (j+1) y p = scalars t (j+1) 252 y p := by
  unfold writes
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

variable (H : History S)
include H

theorem fits (hj : j < count t) : 2080 + 4 * cursor 4 t.2.2.val j + 16 ≤ S.launches[t.1].ℓ.dyn := by
  obtain ⟨_, hc⟩ := H.call t.1
  have h := (hc.visit_fits (.inr rfl) (Nat.mod_lt t.2.1.val (by decide)) (H.tid t) hj).1
  have := Call.span_le S.launches[t.1].ℓ (t.2.1.val % 3)
  rw [hc.shared]
  omega

theorem scalar_elems (hj : j < count t) (he : e < 4) :
    (S.prog.env t).elems (.sp .shared) 4 1
      (1040 + (2080 + 4 * cursor 4 t.2.2.val j + e * 4)) = some [word t j e] := by
  obtain ⟨_, hc⟩ := H.call t.1
  have := fits H hj
  rw [Env.elems_one, hc.shared_word (H.program _) t.2 (by omega) (by omega)]
  rfl

theorem vector_elems (hj : j < count t) :
    (S.prog.env t).elems (.sp .shared) 4 4 (1040 + (2080 + 4 * cursor 4 t.2.2.val j)) =
      some ((List.range 4).map (word t j)) := by
  obtain ⟨_, hc⟩ := H.call t.1
  exact hc.shared_elems (H.program _) t.2 (by decide) (fits H hj)
    (by unfold cursor; omega) (by decide)

def converted (b : Regs) (d x : Nat) : Regs :=
  (d+2, make x) :: (d+1, mask x) :: (d, sign x) :: b

/-- The three instructions converting any one of the four words. -/
theorem convert (live : pc+2 < Site.length) (src : b.lookup a = some x) (hd : a < d)
    (l0 : text.line pc = (none, .alu (.setp .gt 32 true) d [.reg a, .imm 4294967295]))
    (l1 : text.line (pc+1) = (none, .alu .selp (d+1) [.imm 2147483648, .imm 4294967295, .reg d]))
    (l2 : text.line (pc+2) = (none, .alu (.xor 32) (d+2) [.reg (d+1), .reg a]))
    (cont : Walk n (pc+3) m (converted b d x) tail) :
    Walk (n+3) pc m b tail := by
  have h := H.ofText t
  refine Go.alu (pc := pc) (ns := [x,4294967295]) (w := sign x) h
    (Nat.blt_eq.mpr (by omega)) l0 (by simp only [vals,opd,src]) rfl rfl rfl ?_
  refine Go.alu (pc := pc+1) (ns := [2147483648,4294967295,sign x]) (w := mask x)
    h (Nat.blt_eq.mpr (by omega)) l1 (by simp [vals,opd]) rfl rfl rfl ?_
  refine Go.alu (pc := pc+2) (ns := [mask x,x]) (w := make x) h
    (Nat.blt_eq.mpr live) l2 ?_ rfl rfl rfl cont
  have ne : a ≠ d + 1 := by omega
  simp [vals,opd,List.lookup_cons,src,beq_eq_false_iff_ne.mpr hd.ne,beq_eq_false_iff_ne.mpr ne]

theorem scalar (hj : j < count t) (he : e < 4) {δ : Int} {v : Nat} (u : Nat)
    (off : (4 * (u : Int) + δ) = 2080 + 4 * cursor 4 t.2.2.val j + e * 4)
    (live : Nat.blt pc Site.length = true)
    (line : text.line pc = (none, .st .weak (.sp .shared) 4 (.disp 207 32 δ) [.reg a]))
    (addr : b.lookup 207 = some (1040 + 4 * u)) (src : b.lookup a = some v)
    (cont : Walk n (pc+1) m b tail) :
    Walk (n+1) pc m b (Script.put pc (Action.writes .weak [word t j e] [v]) tail) := by
  refine Action.store (H.ofText t) live line ?_ (by simp only [vals,opd,src])
    (scalar_elems H hj he) (tag := some pc) Script.puts cont
  rw [opd, addr]
  change some (ofInt 32 (((1040 + 4 * u : Nat) : Int) + δ)) = _
  have := cursor_bound H hj
  apply congrArg some
  refine ofInt_add ?_ ?_ <;> omega

/-- Every scalar store after the first has this same four-line shape. -/
theorem one (hj : j < count t) (he : e < 4) {δ : Int} (u : Nat)
    (off : (4 * (u : Int) + δ) = 2080 + 4 * cursor 4 t.2.2.val j + e * 4)
    (live : pc + 3 < Site.length) (src : b.lookup a = some x) (hd : a < d)
    (addr : (converted b d x).lookup 207 = some (1040 + 4 * u))
    (l0 : text.line pc = (none, .alu (.setp .gt 32 true) d [.reg a, .imm 4294967295]))
    (l1 : text.line (pc+1) = (none, .alu .selp (d+1) [.imm 2147483648, .imm 4294967295, .reg d]))
    (l2 : text.line (pc+2) = (none, .alu (.xor 32) (d+2) [.reg (d+1), .reg a]))
    (l3 : text.line (pc+3) = (none, .st .weak (.sp .shared) 4 (.disp 207 32 δ) [.reg (d+2)]))
    (cont : Walk n (pc+4) m (converted b d x) tail) :
    Walk (n+4) pc m b (Script.put (pc+3) (Action.writes .weak [word t j e] [make x]) tail) :=
  convert H (by omega) src hd l0 l1 l2
    (scalar H hj he u off (Nat.blt_eq.mpr live) l3 addr (by simp [converted]) cont)

end Lachesis.TopkMask.Stage
#print axioms Lachesis.TopkMask.Stage.make_eq
#print axioms Lachesis.TopkMask.Stage.one
