import Kernels.TopkMask.RadixPublish
import Kernels.TopkMask.Radix
import Kernels.TopkMask.RangeVector

/-! # A staged key contributes to a shared bin, K487–524

The singleton, first and second visits use the same seven instructions
to select a digit. The singleton materializes 1040 immediately before
the address addition. The pair has the constant already. -/

namespace Lachesis.TopkMask.Radix.Local
open Front Flow Lane
set_option Elab.async false

variable {S : Launches}

def mask (d : Nat) := if d = 0 then 0 else AluOp.apply (.shl 32) [2^32-1,32-8*d]

def digit (d v : Nat) := bits (v%2^32) (24-8*d) 8

theorem digit_lt (d v : Nat) : digit d v < 256 :=
  Nat.mod_lt _ (by decide : 0 < 2^8)

/-- The register can be an arbitrary pick on an undefined load. The
shift still reads only its low word. -/
theorem place (d v : Nat) :
    AluOp.apply (.and 32) [AluOp.apply (.shl 32)
      [AluOp.apply (.shr 32 false) [v,24-8*d], 2], 1020] = 4 * digit d v := by
  have e : AluOp.apply (.shr 32 false) [v,24-8*d] =
      AluOp.apply (.shr 32 false) [v%2^32,24-8*d] := by simp [AluOp.apply]
  rw [e]
  exact bin_offset (Nat.mod_lt _ (by decide)) d

def visit (t : S.Thread) (d p j : Nat) (tail : Route) : Route :=
  let N := countVisits t
  Script.ask (VectorPass.tag 396 412 421 N j) fun m y k =>
    let v := (y.own 0).loaded 4 (k.num 0)
    let test := AluOp.apply (.setp .ne 32 true) [AluOp.apply (.and 32) [v,mask d],p]
    (Action.reads [keyWord t j] y, m,
      if test = 0 then
        Script.ask (VectorPass.tag 405 420 429 N j) fun m v' _ =>
          (Action.add (sharedWord t (4 * digit d v)) 1 (v'.own 0) true, m, tail)
      else tail)

def remaining (t : S.Thread) (d p : Nat) (tail : Route) (j : Nat) :=
  (List.range' j (countVisits t - j)).foldr (visit t d p) tail

variable {t : S.Thread} {d p j n m : Nat} {bad : Record → Prop} {tail : Route}

theorem done : remaining t d p tail (countVisits t) = tail := by simp [remaining]

theorem step (hj : j < countVisits t) :
    remaining t d p tail j = visit t d p j (remaining t d p tail (j+1)) := by
  unfold remaining
  rw [show countVisits t - j = countVisits t - (j+1) + 1 by omega]
  rfl

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

private theorem lineShape {pc x stop : Nat} {a : Src Nat}
    (loc : (pc,x,stop,a) = (396,328,406,.disp 327 32 0) ∨
      (pc,x,stop,a) = (412,342,421,.disp 340 32 2080) ∨
      (pc,x,stop,a) = (421,350,430,.disp 341 32 4096)) :
    x ≥ 328 ∧ pc ≤ 421 ∧
    text.line pc = (none, .ld .weak (.sp .shared) 4 [x] a) ∧
    text.line (pc+1) = (none, .alu (.and 32) (x+1) [.reg x, .reg 325]) ∧
    text.line (pc+2) = (none, .alu (.setp .ne 32 true) (x+2) [.reg (x+1), .reg 311]) ∧
    text.line (pc+3) = (some (x+2,true), .bra stop) ∧
    text.line (pc+4) = (none, .alu (.shr 32 false) (x+3) [.reg x, .reg 310]) ∧
    text.line (pc+5) = (none, .alu (.shl 32) (x+4) [.reg (x+3), .imm 2]) ∧
    text.line (pc+6) = (none, .alu (.and 32) (x+5) [.reg (x+4), .imm 1020]) := by
  simp only [Prod.mk.injEq] at loc
  rcases loc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    exact ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same continuation sees the original live bank whether or
not the optional add was issued. -/
theorem visit_go {pc x stop : Nat} {a : Src Nat} {b : Regs}
    (H : History S) (hj : j < countVisits t)
    (loc : (pc,x,stop,a) = (396,328,406,.disp 327 32 0) ∨
      (pc,x,stop,a) = (412,342,421,.disp 340 32 2080) ∨
      (pc,x,stop,a) = (421,350,430,.disp 341 32 4096))
    (ld : VectorPass.tag 396 412 421 (countVisits t) j = pc)
    (add : VectorPass.tag 405 420 429 (countVisits t) j = stop-1)
    (base : pc = 396 ∨ b.lookup 339 = some 1040)
    (test : b.lookup 325 = some (mask d)) (pivot : b.lookup 311 = some p)
    (shift : b.lookup 310 = some (24-8*d))
    (addr : opd 0 b a = some (1040 + (2080 + 4 * cursor 1 t.2.2.val j)))
    (low : b.all (fun r => Nat.blt r.1 x)) (live : Keeps b b)
    (more : Walk n stop m b tail) :
    Walk (n+10) pc m b (visit t d p j tail) := by
  obtain ⟨hx, hp, read, clip, eq, branch, right, left, take⟩ := lineShape loc
  have h := H.ofText t
  dsimp only [visit]
  rw [ld, add]
  refine Action.load h (Nat.blt_eq.mpr (by unfold Site.length; omega)) read addr (Count.elems H hj) ?_
  intro y k
  refine ⟨some pc, _, Script.asked y k rfl, ?_⟩
  let v := (y.own 0).loaded 4 (k.num 0)
  let u := digit d v
  let w := AluOp.apply (.and 32) [v,mask d]
  let pred := AluOp.apply (.setp .ne 32 true) [w,p]
  let f := AluOp.apply (.shr 32 false) [v,24-8*d]
  let z := AluOp.apply (.shl 32) [f,2]
  have hu : u < 256 := digit_lt d v
  have k1 : Keeps ((x,v)::b) b := Lane.keep (le_refl _) low live
  have k2 : Keeps ((x+1,w)::(x,v)::b) b := Lane.keep (by omega) low k1
  have k3 : Keeps ((x+2,pred)::(x+1,w)::(x,v)::b) b := Lane.keep (by omega) low k2
  refine Go.alu (ns := [v,mask d]) (w := w) h (Nat.blt_eq.mpr (by unfold Site.length; omega)) clip ?_ rfl rfl rfl ?_
  · change vals 0 ((x,v)::b) _ = _
    simp only [vals, opd, List.lookup_cons_self, k1.lookup test]
  refine Go.alu (ns := [w,p]) (w := pred) h (Nat.blt_eq.mpr (by unfold Site.length; omega)) eq ?_ rfl rfl rfl ?_
  · change vals 0 ((x+1,w)::(x,v)::b) _ = _
    simp only [vals, opd, List.lookup_cons_self, k2.lookup pivot]
  split
  · rename_i yes
    refine Go.past h (Nat.blt_eq.mpr (by unfold Site.length; omega)) branch List.lookup_cons_self yes ?_
    refine Go.alu (ns := [v,24-8*d]) (w := f) h (Nat.blt_eq.mpr (by unfold Site.length; omega)) right ?_ rfl rfl rfl ?_
    · change vals 0 ((x+2,pred)::(x+1,w)::(x,v)::b) _ = _
      have orig : ((x+2,pred)::(x+1,w)::(x,v)::b).lookup x = some v := by
        rw [Scan.away (by omega), Scan.away (by omega), List.lookup_cons_self]
      simp only [vals, opd, orig, k3.lookup shift]
    refine Go.alu (ns := [f,2]) (w := z) h (Nat.blt_eq.mpr (by unfold Site.length; omega)) left ?_ rfl rfl rfl ?_
    · simp only [vals, opd, List.lookup_cons_self]
    refine Go.alu (ns := [z,1020]) (w := 4*u) h (Nat.blt_eq.mpr (by unfold Site.length; omega)) take
      (by simp only [vals, opd, List.lookup_cons_self]) rfl rfl (place d v) ?_
    have k4 := Lane.keep (u := f) (by omega) low k3 (x := x + 3)
    have k5 := Lane.keep (u := z) (by omega) low k4 (x := x + 4)
    have k6 := Lane.keep (u := 4*u) (by omega) low k5 (x := x + 5)
    simp only [Prod.mk.injEq] at loc
    rcases loc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · refine Go.alu (pc := 403) (ns := [1040]) (w := 1040) h rfl rfl rfl rfl rfl rfl ?_
      refine Go.alu (pc := 404) (ns := [1040,4*u]) (w := 1040+4*u) h rfl rfl rfl rfl rfl
        ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
      refine Action.atom (pc := 405) (v := 1) h rfl rfl (bin_addr hu rfl) rfl (bin_bytes t H hu) ?_
      intro old pick
      exact ⟨some 405, tail, Script.asked { Told.all with own := fun _ => old } .all rfl,
        Go.sel (Count.restore 9 rfl low live) more⟩
    all_goals
      have reg := base.resolve_left (by decide)
      refine Go.alu (ns := [1040,4*u]) (w := 1040+4*u) h rfl rfl ?_ rfl rfl
        ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
      · apply show ∀ b : Regs, b.lookup 339 = some 1040 → ∀ x, b.lookup x = some (4*u) →
          vals 0 b [.reg 339, .reg x] = some [1040,4*u] from
            fun b h x k => by simp [vals, opd, h, k]
        · exact k6.lookup reg
        · rfl
      refine Action.atom (v := 1) h rfl rfl (bin_addr hu rfl) rfl (bin_bytes t H hu) ?_
      intro old pick
      exact ⟨_, tail, Script.asked { Told.all with own := fun _ => old } .all rfl,
        Go.sel (Count.restore 8 rfl low live) (more.mono (by omega))⟩
  · rename_i no
    exact Go.taken h (Nat.blt_eq.mpr (by unfold Site.length; omega)) branch List.lookup_cons_self no
      (Go.sel k3 (more.mono (by omega)))

end Lachesis.TopkMask.Radix.Local
#print axioms Lachesis.TopkMask.Radix.Local.visit_go
