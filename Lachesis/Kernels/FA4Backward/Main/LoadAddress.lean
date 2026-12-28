import Kernels.FA4Backward.Main.TileSites

/-! # Converting a shared pointer for a cluster copy

The first eleven instructions at every initial tensor copy and at the
loop setup convert a CTA pointer to a generic address and then back
through the cluster window. The second guard uses the two-CTA bound,
so the high rank retains its window bit. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

variable {b : Regs} {K : State → Prop} {pc d : Nat}

theorem policy (h : Active D t) {a : Src Reg}
    (hp : Nat.blt pc 3164 = true) (hc : backward.line pc = (none,.policy a))
    (ha : opd (block t%2*PTX.ctaSharedWindow) b a = some 0)
    (cont : (script t done).Walk t K n (pc+1) m b f log) :
    (script t done).Walk t K (n+1) pc m b f log := by
  have hv : (S.prog.env t).policy (0%2^64) = true := by
    obtain ⟨κ,c,i⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  have step (s : State) (hs : At K s pc m b) (u : Told) (v : Pick) :
      Instr.step (S.prog.env t) s u v (.policy a) = some (⟨[],[]⟩,s.adv) := by
    simp only [Instr.step,hs.kn.opd h.text ha,Option.bind_eq_bind,Option.bind_some,
      guard,hv,↓reduceIte] <;> rfl
  refine Go.silent (pc':=pc+1) h.text hp hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans eq))
  exact ⟨rfl,b,hs.next,cont⟩

theorem convert (h : Active D t) (room : pc+11 ≤ 3164) (hd : 5 < d)
    (ptr : b.lookup 32 = some (base t)) (cnt : b.lookup 5 = some 2)
    (c0 : backward.line pc = (none,.alu (.cvt 64 32 false) d [.reg 32]))
    (c1 : backward.line (pc+1) = (none,.alu (.sub 64) (d+1) [.reg d,.shared 0]))
    (c2 : backward.line (pc+2) = (none,.alu (.setp .lt 64 false) (d+2) [.reg (d+1),.imm 16777216]))
    (c3 : backward.line (pc+3) = (none,.alu (.add 64) (d+3) [.reg (d+1),.shared 1099511627776]))
    (c4 : backward.line (pc+4) = (none,.alu .selp (d+4) [.reg (d+3),.imm 18446744073709551615,.reg (d+2)]))
    (c5 : backward.line (pc+5) = (none,.alu (.mulLo 64) (d+5) [.reg 5,.imm 16777216]))
    (c6 : backward.line (pc+6) = (none,.alu (.sub 64) (d+6) [.reg (d+4),.imm 1099511627776]))
    (c7 : backward.line (pc+7) = (none,.alu (.setp .lt 64 false) (d+7) [.reg (d+6),.reg (d+5)]))
    (c8 : backward.line (pc+8) = (none,.alu (.add 64) (d+8) [.reg (d+6),.imm 0]))
    (c9 : backward.line (pc+9) = (none,.alu (.div 64 false) (d+9) [.reg (d+8),.reg (d+7)]))
    (c10 : backward.line (pc+10) = (none,.alu (.cvt 32 64 false) (d+10) [.reg (d+9)]))
    (cont : (script t done).Walk t K n (pc+11) m
      ((d+10,base t)::(d+9,base t)::(d+8,base t)::(d+7,1)::(d+6,base t)::
       (d+5,33554432)::(d+4,base t+1099511627776)::(d+3,base t+1099511627776)::
       (d+2,1)::(d+1,1024)::(d,base t)::b) f log) :
    (script t done).Walk t K (n+11) pc m b f log := by
  have sm : base t < 33554432 := by unfold base PTX.ctaSharedWindow; omega
  have eq : base t = block t%2*PTX.ctaSharedWindow + 1024 := rfl
  have ne (p q : Nat) (hp : p < q) : (p == q) = false := by
    simpa using (show p ≠ q by omega)
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) c0 (ns:=[base t]) (w:=base t)
    (by simp [vals,opd,ptr]) rfl rfl (by rw [a_cvt]; omega) ?_
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) c1
    (ns:=[base t,block t%2*PTX.ctaSharedWindow]) (w:=1024)
    (by simp [vals,opd]) rfl rfl (by rw [a_sub_nat (by omega) (by omega)]; omega) ?_
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) c2
    (ns:=[1024,16777216]) (w:=1) (by simp [vals,opd]) rfl rfl rfl ?_
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) c3
    (ns:=[1024,block t%2*PTX.ctaSharedWindow+1099511627776]) (w:=base t+1099511627776)
    (by simp [vals,opd,List.lookup_cons,ne (d+1) (d+2) (by omega)]) rfl rfl
    (by rw [a_add]; omega) ?_
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) c4
    (ns:=[base t+1099511627776,18446744073709551615,1]) (w:=base t+1099511627776)
    (by simp [vals,opd,List.lookup_cons,ne (d+2) (d+3) (by omega)]) rfl rfl rfl ?_
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) c5 (ns:=[2,16777216]) (w:=33554432)
    (by simp [vals,opd,List.lookup_cons,ne 5 d hd,ne 5 (d+1) (by omega),
      ne 5 (d+2) (by omega),ne 5 (d+3) (by omega),ne 5 (d+4) (by omega),cnt]) rfl rfl rfl ?_
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) c6
    (ns:=[base t+1099511627776,1099511627776]) (w:=base t)
    (by simp [vals,opd,List.lookup_cons,ne (d+4) (d+5) (by omega)]) rfl rfl
    (by rw [a_sub_nat (by omega) (by omega)]; omega) ?_
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) c7 (ns:=[base t,33554432]) (w:=1)
    (by simp [vals,opd,List.lookup_cons,ne (d+5) (d+6) (by omega)]) rfl rfl
    (by rw [a_ltu]; exact ind_one (by omega)) ?_
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) c8 (ns:=[base t,0]) (w:=base t)
    (by simp [vals,opd,List.lookup_cons,ne (d+6) (d+7) (by omega)]) rfl rfl
    (by rw [a_add]; omega) ?_
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) c9 (ns:=[base t,1]) (w:=base t)
    (by simp [vals,opd,List.lookup_cons,ne (d+7) (d+8) (by omega)]) rfl rfl
    (by rw [a_div_nat (by omega) (by decide),Nat.div_one]) ?_
  exact Go.alu h.text (Nat.blt_eq.mpr (by omega)) c10 (ns:=[base t]) (w:=base t)
    (by simp [vals,opd]) rfl rfl (by rw [a_cvt]; omega) cont

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.convert
