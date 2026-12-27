import Kernels.MoeDispatch.Combine.Loop

/-! # The entry tests and invariant registers of the vector loops

An input count of at most two selects the small loop. In the other
branch counts of at most eight need no extra lanes for any output.
Register 159, the number of rank bits, and register 164, the rank
within that group, are therefore both zero. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow
open AllReduce (Track Record Location sharedBytes)

def startLoop (n i : Nat) := if n ≤ 2 then i+14 else i+48

def atCount (y u : Nat) : Regs := [(2,256),(4,7168),(11,14336),(15,u),(80,y)]

def atChoice (n y u : Nat) : Regs := (83,n)::atCount y u

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {m i n y u : Nat}

private theorem plain :
    (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).unspec [0] = none := by
  decide +kernel

private theorem convert_zero :
    (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).apply [0] = 0 := by
  decide +kernel

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem small (h : OfText e combineText.line Site.combineEnd 0) (hu : u < 256)
    (p : T.Walk i i 109 m (atChoice n y u) []) :
    T.Walk i (i+8) 117 m (Short.head n y u) [] := by
  have p := p.alu (ns:=[u,4]) (w:=16*u) h rfl rfl rfl rfl rfl (by rw [a_shl (P:=16) rfl]; omega)
  have p := p.alu (ns:=[16*u,14336]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by decide),toInt_small (by omega)]; exact ind_zero (by omega))
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl plain convert_zero
  have p := p.alu (ns:=[0,0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[256]) (w:=256) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[256,4]) (w:=4096) h rfl rfl rfl rfl rfl rfl
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

private theorem large (h : OfText e combineText.line Site.combineEnd 0) (hu : u < 256)
    (hn : n ≤ 8) (p : T.Walk i i 180 m (atChoice n y u) []) :
    T.Walk i (i+42) 222 m (Long.head n y u) [] := by
  have p := p.alu (ns:=[n,8]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_gtu]; exact ind_zero (by omega))
  have p := p.alu (ns:=[1,0,0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[n,16]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_gtu]; exact ind_zero (by omega))
  have p := p.alu (ns:=[1,0,0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[1]) (w:=1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[1,0]) (w:=1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[u,31]) (w:=u%32) h rfl rfl rfl rfl rfl
    (a_low (k:=5) rfl (by decide))
  have p := p.alu (ns:=[1,4294967295]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,u%32]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_and (by simp),Nat.zero_and])
  have p := p.alu (ns:=[u,5]) (w:=u/32) h rfl rfl rfl rfl rfl
    (by rw [a_shr,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]; rfl)
  have p := p.alu (ns:=[5,0]) (w:=5) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[u/32,5]) (w:=32*(u/32)) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=32) rfl]; omega)
  have p := p.alu (ns:=[32*(u/32),4]) (w:=512*(u/32)) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=16) rfl]; omega)
  have p := p.alu (ns:=[512*(u/32),14336]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by decide),toInt_small (by omega)]; exact ind_zero (by omega))
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  have p := p.alu (ns:=[256]) (w:=256) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[256,0]) (w:=256) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[u%32,0]) (w:=u%32) h rfl rfl rfl rfl rfl
    (by rw [a_shr,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]; change _ / 1 = _; omega)
  have p := p.alu (ns:=[u%32,4]) (w:=16*(u%32)) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=16) rfl]; omega)
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0]) (w:=0) h rfl rfl rfl rfl plain convert_zero
  have p := p.alu (ns:=[0,0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,3]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[4294967040]) (w:=4294967040) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[4294967040,0]) (w:=4294967040) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[4294967040,8223]) (w:=7967) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,6]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[1024]) (w:=1024) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[1024,0]) (w:=1024) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,3]) (w:=3) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[u,1]) (w:=u%2) h rfl rfl rfl rfl rfl
    (a_low (k:=1) rfl (by decide))
  have p := p.alu (ns:=[16*(u%32),512*(u/32)]) (w:=16*u) h rfl rfl rfl rfl rfl
    (by rw [a_add]; omega)
  have p := p.alu (ns:=[16*u]) (w:=16*u) h rfl rfl rfl rfl rfl
    (by rw [a_cvt]; omega)
  have p := p.alu (ns:=[256,16]) (w:=4096) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[256,4]) (w:=4096) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,1]) (w:=1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,2]) (w:=2) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,4]) (w:=4) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,5]) (w:=5) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,6]) (w:=6) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,7]) (w:=7) h rfl rfl rfl rfl rfl rfl
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

def countRead (κ x n : Nat) : Record := oneRead (sharedBytes κ x countName 0 4) (.num n)

theorem choose {S : Launches} {C : Calls} {t : S.Thread} {T : Track (S.prog.env t) good}
    (H : History S C) (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hu : u < 256) (hn : n ≤ 8)
    (know : Known good (sharedBytes t.1.val t.2.1.val countName 0 4) n)
    (p : T.Walk i i 103 m (atCount y u) []) :
    T.Walk i (startLoop n i) (firstPC n) m (registers n y u)
      [(i+3,countRead t.1.val t.2.1.val n)] := by
  have p := p.alu (ns:=[7168,7]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[0,0]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  have p := p.readKnown h rfl rfl rfl (H.count_vec t hc) know (by omega)
  have p := p.alu (ns:=[n,2]) (w:=ind (2 < n)) h rfl rfl rfl rfl rfl
    (by rw [a_gts,toInt_small (by decide),toInt_small (by omega)]; simp)
  have p := p.branch (w:=ind (2 < n)) h rfl rfl rfl
  have p := p.keep (atChoice n y u) (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  by_cases lt : n ≤ 2
  · rw [ite_eq_left (ind_zero (Nat.not_lt.mpr lt))] at p
    simp only [startLoop,firstPC,registers,lt,↓reduceIte]
    exact p.join (small h hu p.resume)
  · rw [ite_eq_right (ind_ne.mpr (Nat.lt_of_not_ge lt))] at p
    simp only [startLoop,firstPC,registers,lt,↓reduceIte]
    exact p.join (large h hu hn p.resume)

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.choose
