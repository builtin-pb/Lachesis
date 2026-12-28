import Kernels.FA4Backward.Steps
import Proofs.Kit.Flow.Arith
import Proofs.Kit.Realizable.Front.LayoutDecode

/-! # Tensor map operands of the backward kernel

PCs 17–23 give registers 24–30 the parameter offsets. The prefetch
path converts them to generic addresses in the order 0,1,2,3,4,6,5.
The four-line conversion recurs immediately before tensor copies.
As in FA4Causal.RulesSeg, the map placed by the host suffices for the
prefetch. Neither a global memory read nor a new warp slot is needed.
-/

namespace Lachesis.Backward.Main
open Front Setup Lachesis.Flow

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {t : S.Thread} {j k pc d : Nat}

/-- The parameter in slot 15 is argument 14. -/
def mapAt (j : Nat) : Nat := paramGeneric + slotSize * (15+j)

/-- Both the renaming of locations and the host's dependency wait
preserve the table of maps. -/
theorem map_lookup (D : Setup S) (ht : t.1.val = 1) (a : Nat) :
    (S.prog.env t).tmap a = D.c.maps.lookup a := by
  have key : (S.prog.env t).tmap a = (job t).ℓ.maps.lookup a := by
    rcases t with ⟨κ,c,i⟩
    simp only [Launches.prog]
    split <;> rfl
  rw [key,D.main t ht,D.inv.main.maps]

/-- In argument order the views are Q16, Q32, K128, K256, V128, G32
and G16. At a concrete index the right hand side reduces to the
corresponding `Call.view` in `Call.maps`. Hence a tile copy using this
operand also takes the placed-map branch of `Instr.step`. -/
theorem map_at (D : Setup S) (ht : t.1.val = 1) (hj : j < 7) :
    (S.prog.env t).tmap (mapAt j) = some (D.c.maps[j]'hj).2 := by
  rw [map_lookup D ht]
  interval_cases j <;> rfl

theorem mapAt_lt (hj : j < 7) : mapAt j < 2^64 := by
  unfold mapAt paramGeneric slotSize
  omega

variable {A : Type} {p : Script A} {K : State → Prop} {n m : Nat}
  {b : Regs} {f : List A} {log : List Record}

/-- Convert one of the seven parameter pointers. The final register
`d+3` holds the generic address, including on the paths using it as
the source operand of a later `cpBulk`. -/
theorem map_address (D : Setup S) (ht : t.1.val = 1) (hj : j < 7)
    (ptr : b.lookup (24+j) = some (3932160+j*262144))
    (room : pc+4 ≤ 3164)
    (sub : backward.line pc = (none,.alu (.sub 64) d [.reg (24+j),.imm 0]))
    (test : backward.line (pc+1) =
      (none,.alu (.setp .lt 64 false) (d+1) [.reg d,.imm 16777216]))
    (add : backward.line (pc+2) =
      (none,.alu (.add 64) (d+2) [.reg d,.imm 4398046511104]))
    (sel : backward.line (pc+3) =
      (none,.alu .selp (d+3) [.reg (d+2),.imm 18446744073709551615,.reg (d+1)]))
    (cont : p.Walk t K n (pc+4) m
      ((d+3,mapAt j)::(d+2,mapAt j)::(d+1,1)::(d,3932160+j*262144)::b) f log) :
    p.Walk t K (n+4) pc m b f log := by
  have tx := D.mainText t ht
  let off := 3932160+j*262144
  change b.lookup (24+j) = some off at ptr
  have small : off < 2^64 := by unfold off; omega
  have check : AluOp.apply (.setp .lt 64 false) [off,16777216] = 1 := by
    rw [a_ltu]
    exact ind_one (by unfold off; omega)
  have addr : AluOp.apply (.add 64) [off,4398046511104] = mapAt j := by
    rw [a_add]
    unfold off mapAt paramGeneric slotSize
    omega
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) sub
    (ns:=[off,0]) (w:=off) (by simp [vals,opd,ptr]) rfl rfl
    (by rw [a_sub_nat (Nat.zero_le _) small,Nat.sub_zero]) ?_
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) test
    (ns:=[off,16777216]) (by simp [vals,opd]) rfl rfl check ?_
  have ne₁ : (d == d+1) = false := by simpa using (show d ≠ d+1 by omega)
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) add
    (ns:=[off,4398046511104]) (by simp [vals,opd,List.lookup_cons,ne₁]) rfl rfl addr ?_
  have ne₂ : (d+1 == d+2) = false := by simpa using (show d+1 ≠ d+2 by omega)
  exact Go.alu tx (Nat.blt_eq.mpr (by omega)) sel
    (ns:=[mapAt j,18446744073709551615,1]) (w:=mapAt j)
    (by simp [vals,opd,List.lookup_cons,ne₂]) rfl rfl rfl cont

private theorem hint (D : Setup S) (ht : t.1.val = 1) (hj : j < 7) {a : Src Reg}
    (hp : pc < 3164) (hc : backward.line pc = (none,.prefetchMap a))
    (ha : opd ((block t%2)*PTX.ctaSharedWindow) b a = some (mapAt j))
    (cont : p.Walk t K n (pc+1) m b f log) :
    p.Walk t K (n+1) pc m b f log := by
  have tx := D.mainText t ht
  have hm : ((S.prog.env t).tmap (mapAt j)).isSome = true := by
    rw [map_at D ht hj] <;> rfl
  have step (s : State) (hs : At K s pc m b) (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v (.prefetchMap a) = some (⟨[],[]⟩,s.adv) := by
    simp only [Instr.step,hs.kn.opd tx ha,Option.bind_eq_bind,Option.bind_some,
      guard,hm,true_or,↓reduceIte] <;> rfl
  refine Go.silent (pc':=pc+1) tx (Nat.blt_eq.mpr hp) hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans h))
  exact ⟨rfl,b,hs.next,cont⟩

private theorem one (D : Setup S) (ht : t.1.val = 1)
    (ptr : ∀ j < 7, b.lookup (24+j) = some (3932160+j*262144))
    (free : b.all (fun v => decide (v.1 < 47 ∨ 75 ≤ v.1)) = true)
    (hk : k < 7) (cont : p.Walk t K n (38+5*k+5) m b f log) :
    p.Walk t K (n+5) (38+5*k) m b f log := by
  let j := if k < 5 then k else 11-k
  let d := 47+4*k
  have hj : j < 7 := by unfold j; split <;> omega
  refine map_address (n:=n+1) (pc:=38+5*k) (d:=d) D ht hj (ptr j hj) (by omega)
    (by simp only [d,j]; interval_cases k <;> rfl) (by simp only [d,j]; interval_cases k <;> rfl)
    (by simp only [d,j]; interval_cases k <;> rfl) (by simp only [d,j]; interval_cases k <;> rfl) ?_
  refine hint (pc:=38+5*k+4) (a:=.disp (d+3) 64 0) D ht hj (by omega)
    (by unfold d; interval_cases k <;> rfl) ?_ ?_
  · simp only [opd,List.lookup_cons,beq_self_eq_true,↓reduceIte,Option.map_some]
    exact congrArg some (ofInt_add (by simp) (mapAt_lt hj))
  intro s hs
  refine cont s ⟨hs.pc,hs.mt,?_,hs.rest⟩
  intro r v hit
  have outside : r < 47 ∨ 75 ≤ r :=
    of_decide_eq_true (List.all_eq_true.mp free _ (Lachesis.Realizable.Layout.lookup_mem hit))
  have ne (u : Nat) (hu : 47 ≤ u ∧ u < 75) : (r == u) = false := by
    simpa using (show r ≠ u by omega)
  apply hs.kn
  simp only [List.lookup_cons,ne (d+3) (by unfold d; omega),ne (d+2) (by unfold d; omega),
    ne (d+1) (by unfold d; omega),ne d (by unfold d; omega),hit]

/-- PCs 38–72. The caller may keep all registers outside the 28
temporaries written here. For the register list from PCs 0–37 the
second register premise discharges by `rfl`. -/
theorem prefetch (D : Setup S) (ht : t.1.val = 1)
    (ptr : ∀ j < 7, b.lookup (24+j) = some (3932160+j*262144))
    (free : b.all (fun v => decide (v.1 < 47 ∨ 75 ≤ v.1)) = true)
    (cont : p.Walk t K n 73 m b f log) :
    p.Walk t K (n+35) 38 m b f log := by
  refine one (n:=n+30) (k:=0) D ht ptr free (by decide) ?_
  refine one (n:=n+25) (k:=1) D ht ptr free (by decide) ?_
  refine one (n:=n+20) (k:=2) D ht ptr free (by decide) ?_
  refine one (n:=n+15) (k:=3) D ht ptr free (by decide) ?_
  refine one (n:=n+10) (k:=4) D ht ptr free (by decide) ?_
  refine one (n:=n+5) (k:=5) D ht ptr free (by decide) ?_
  exact one (k:=6) D ht ptr free (by decide) cont

end Lachesis.Backward.Main

#print axioms Lachesis.Backward.Main.map_at
#print axioms Lachesis.Backward.Main.map_address
#print axioms Lachesis.Backward.Main.prefetch
