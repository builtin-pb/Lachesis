import Kernels.AllReduce.Norm.LoadHead

/-! # The two committed copies, through the first branch to a barrier -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

private theorem issue {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {i j pc : ℕ} {b : Regs} {rs : Actions} {dst src : Src Reg} {p q : ℕ}
    {κ c o : ℕ} {ls : List Location} (w : T.Walk i j pc 0 b rs)
    (h : OfText e normText.line Site.normEnd 0)
    (live : Nat.blt pc Site.normEnd = true)
    (line : normText.line pc = (none,.cpAsync dst src 16 (.imm 16)))
    (hd : opd 0 b dst = some p) (hs : opd 0 b src = some q)
    (ld : e.bytes (.sp .shared) 16 16 p = some (sharedBytes κ c rowName o 16))
    (lsrc : e.bytes (.sp .global) 16 16 q = some ls) :
    ∃ v, T.Walk i (j+1) (pc+1) 0 b (rs ++ [(j,copied ls (sharedBytes κ c rowName o 16) v)]) := by
  have step (u : Told) (d : Pick) :
      Instr.step e (T.state j) u d (.cpAsync dst src 16 (.imm 16)) =
        some (copied ls (sharedBytes κ c rowName o 16) (u.unit 0 0),(T.state j).adv) := by
    simp only [Instr.step,w.here.kn.opd h hd,w.here.kn.opd h hs,
      show (T.state j).val e (.imm 16) = some 16 from rfl,show 16 % 2^32 = 16 from rfl,
      guard,le_refl,↓reduceIte,Option.bind_eq_bind,Option.bind_some,Option.pure_def,ld,lsrc]
    rfl
  obtain ⟨u,d,r⟩ := T.took (w.here.fetch h live line) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans (step u d)))
  exact ⟨_,w.path.act (w.live h live) hr,by rw [hz]; exact w.here.next⟩

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x u i : ℕ}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1)}

set_option maxRecDepth 8000
set_option maxHeartbeats 1700000

theorem load (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (hn : 8 ≤ t.1.val%16) (hi : n≤2048) (hx : x<n) (hu : u<896) (block : t.2.1.val=x)
    (p : T.Walk i i 0 0 (initial [x,896,u,0,0,n,1,1,1,0,0,1]) []) :
    ∃ v first a b, T.Walk i (i+48) (if u<32 then 48 else 54) 0 (atLoad C r n x u v)
      (loadActs (S:=S) t.1 C j r x u i v first a b) := by
  subst x
  let x := t.2.1.val
  obtain ⟨v,first,p⟩ := read_bases H hl h p
  have small : AluOp.apply (.setp .ge 32 false) [8*u,7168] = 0 := by
    rw [a_geu]; exact ind_zero (by omega)
  have p := p.alu (ns:=[u,3]) (w:=8*u) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=8) rfl,Nat.mod_eq_of_lt (by omega),Nat.mul_comm])
  have p := p.alu (ns:=[8*u,7168]) (w:=0) h rfl rfl rfl rfl rfl small
  have p := p.alu (ns:=[u,4]) (w:=16*u) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=16) rfl,Nat.mod_eq_of_lt (by omega),Nat.mul_comm])
  have p := p.alu (ns:=[15616,16*u]) (w:=1280+(14336+16*u)) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)]; omega)
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  have p := p.field (x:=42) (o:=24) (n:=8) H h rfl rfl rfl (.inr rfl) rfl (by decide) hl.read.2.1
  let base := C.place (C.tensor j r .residual)
  let off := 14336*x+16*u
  have res := hl.tensor_at (H.admits t.1) .residual
  have bound : base + 14336*n < 2^64 := res.bound
  have al : 16 ∣ base := (H.contract.aligned.2.2 _).1
  have he : off+16 ≤ 14336*n := by omega
  have p := p.alu (ns:=[7168,x,8*u]) (w:=7168*x+8*u) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns:=[7168*x+8*u,2]) (w:=off) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide)]; omega)
  have p := p.alu (ns:=[base,off]) (w:=base+off) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  obtain ⟨a,p⟩ := issue p h rfl rfl
    (show some (ofInt 32 (↑(1280+(14336+16*u))+0)) = some (1280+(14336+16*u)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (show some (ofInt 64 (↑(base+off)+0)) = some (base+off) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (H.row_bytes t hn (by omega) (by omega))
    (H.bytes_heap t (.inl rfl) res (by decide) (show (base+off)%16=0 by omega) he)
  have p := p.alu (ns:=[8*u,7168]) (w:=0) h rfl rfl rfl rfl rfl small
  have p := p.one (out:=⟨[[.commitGroup false]],[]⟩) h rfl rfl (fun _ _ => rfl)
  have p := p.alu (ns:=[8*u,1]) (w:=16*u) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=2) rfl,Nat.mod_eq_of_lt (by omega)]; omega)
  have p := p.alu (ns:=[29952,16*u]) (w:=1280+(28672+16*u)) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)]; omega)
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  have p := p.field (x:=49) (o:=32) (n:=8) H h rfl rfl rfl (.inr rfl) rfl (by decide) hl.read.2.2
  let weight := C.place (C.tensor j r .gamma)
  have gamma := hl.tensor_at (H.admits t.1) .gamma
  have hb : weight+14336 < 2^64 := gamma.bound
  have align : 16 ∣ weight := (H.contract.aligned.2.2 _).1
  have p := p.alu (ns:=[8*u,2]) (w:=16*u) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide)]; omega)
  have p := p.alu (ns:=[weight,16*u]) (w:=weight+16*u) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  obtain ⟨b,p⟩ := issue p h rfl rfl
    (show some (ofInt 32 (↑(1280+(28672+16*u))+0)) = some (1280+(28672+16*u)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (show some (ofInt 64 (↑(weight+16*u)+0)) = some (weight+16*u) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (H.row_bytes t hn (by omega) (by omega))
    (H.bytes_heap t (.inl rfl) gamma (by decide) (show (weight+16*u)%16=0 by omega)
      (show 16*u+16≤14336 by omega))
  have p := p.one (out:=⟨[[.commitGroup false]],[]⟩) h rfl rfl (fun _ _ => rfl)
  have p := p.alu (ns:=[896,31]) (w:=927) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[927,4064]) (w:=896) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[u,31]) (w:=ind (31<u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (by decide : 31<2^32),Nat.mod_eq_of_lt (by omega)])
  have p := p.branch (w:=ind (31<u)) h rfl rfl rfl
  rw [show (if ind (31<u)=0 then 47+1 else 54) = (if u<32 then 48 else 54) from
    if_congr (by rw [ind_eq]; omega) rfl rfl] at p
  exact ⟨v,first,a,b,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

end Lachesis.AllReduce.Norm
#print axioms Lachesis.AllReduce.Norm.load
