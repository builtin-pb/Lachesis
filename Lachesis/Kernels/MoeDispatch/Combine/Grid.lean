import Kernels.MoeDispatch.Combine.Announce
import Kernels.MoeDispatch.Sites
import Kernels.MoeDispatch.Launch.Dims

/-! # Combine through its grid wait

When n is zero, the only block is block zero. Its two tests have the
same length as the live-row check, so both reach the wait at step 15. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
  {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {r n x u i j pc d v m : Nat} {b : Regs} {rs : Actions} {s : Src Reg}

def AllowsParams (κ : Fin S.launches.length) (ok : Record → Prop) : Prop :=
  ∀ p o n v, ok (argumentRead (S:=S) κ p o n (.num v))

def afterGrid (r n x u : Nat) : Regs :=
  [(1,u),(2,256),(4,7168),(5,n),(6,r),(7,8),(8,rowBytes),(9,262144),(10,x),(11,14336)]

theorem read_field (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (hc : t.1.val/8%6 = 5)
    (p : T.Walk i j pc m b rs) (lt : Nat.blt pc Site.combineEnd = true)
    (line : combineText.line pc = (none,.ld .weak (.sp .param) 8 [d] s))
    {o : Nat} (addr : opd 0 b s = some (262144+o))
    (hal : o % 8 = 0) (he : o + 8 ≤ 4192)
    (hv : (S.launches[t.1].ℓ.arg 0).field o 8 = v) :
    T.Walk i (j+1) (pc+1) m ((d,v)::b) (rs ++ [(j,field (S:=S) t.1 o v)]) := by
  exact p.loadField (idx:=0) (param:=param 0) (o:=o) H h lt line addr (.inr rfl)
    (by rw [H.contract.call,hc]; rfl) rfl hal he hv (ok _ _ _ _)

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem reach_grid (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (hc : t.1.val/8%6 = 5)
    (hr : t.1.val%8 = r) (hn : C.rows (t.1.val/48) r = n) (hx : x < max n 1)
    (p : T.Walk i i 0 0 (Dispatch.initial [x,u,256]) []) :
    T.Walk i (i+14) 17 0 (afterGrid r n x u) (grid (S:=S) t.1 i) := by
  subst r n
  let n := C.rows (t.1.val/48) (t.1.val%8)
  have hr : t.1.val%8 < 8 := Nat.mod_lt _ (by decide)
  have hs := H.contract.valid.step _ (H.contract.bound t.1)
  have hn : n ≤ 16384 := (hs.2.2.1 _ hr).trans (hs.2.1.trans H.contract.valid.room)
  have p := p.alu (ns:=[262144]) (w:=262144) h rfl rfl rfl rfl rfl rfl
  have hd : S.launches[t.1].d = combineText.program := by rw [H.contract.call,hc]; rfl
  have p := p.loadScalar (idx:=2) (v:=7168) H h rfl rfl hd (.inl rfl) rfl rfl rfl rfl
    (by rw [H.contract.call,hc]; rfl) (ok _ _ _ _)
  have p := p.loadScalar (idx:=3) (v:=n) H h rfl rfl hd (.inl rfl) rfl rfl rfl rfl
    (by rw [H.contract.call,hc]; rfl) (ok _ _ _ _)
  have p := p.loadScalar (idx:=4) (v:=t.1.val%8) H h rfl rfl hd (.inl rfl) rfl rfl rfl rfl
    (by rw [H.contract.call,hc]; rfl) (ok _ _ _ _)
  have p := p.loadScalar (idx:=5) (v:=8) H h rfl rfl hd (.inl rfl) rfl rfl rfl rfl
    (by rw [H.contract.call,hc]; rfl) (ok _ _ _ _)
  have p := p.loadScalar (idx:=6) (v:=rowBytes) H h rfl rfl hd (.inl rfl) rfl rfl rfl rfl
    (by rw [H.contract.call,hc]; rfl) (ok _ _ _ _)
  have p := p.alu (ns:=[262144]) (w:=262144) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[x]) (w:=x) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[7168,1]) (w:=14336) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[n,0]) (w:=ind (n ≠ 0)) h rfl rfl rfl rfl rfl
    (by rw [setp_s32 (by omega) (by decide)]; simp [Cmp.test,ind])
  have p := p.branch (w:=ind (n ≠ 0)) h rfl rfl rfl
  change x < max n 1 at hx
  by_cases he : n = 0
  · rw [ite_eq_left (ind_zero (not_not.mpr he))] at p
    have p := p.alu (ns:=[x,0]) (w:=1) h rfl rfl rfl rfl rfl
      (by rw [show x=0 by omega]; rfl)
    have p := p.branch (w:=1) h rfl rfl rfl
    rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
    have p := p.one (pc:=Site.combineGrid) (out:=⟨[[.asyncWait .grid]],[]⟩) h rfl rfl (fun _ _ => rfl)
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right (ind_ne.mpr he)] at p
    have p := p.alu (ns:=[x,n]) (w:=0) h rfl rfl rfl rfl rfl
      (by rw [a_ges,toInt_small (by omega),toInt_small (by omega)]; exact ind_zero (by omega))
    have p := p.branch (w:=0) h rfl rfl rfl
    rw [ite_eq_left rfl] at p
    have p := p.one (pc:=Site.combineGrid) (out:=⟨[[.asyncWait .grid]],[]⟩) h rfl rfl (fun _ _ => rfl)
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Combine
