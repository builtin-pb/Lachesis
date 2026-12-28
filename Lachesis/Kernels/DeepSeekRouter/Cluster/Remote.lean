import Kernels.DeepSeekRouter.Cluster.PeerMem
import Kernels.DeepSeekRouter.Cluster.ScanEvents

/-! # Mapping one histogram entry into a peer CTA

The front end expands both generic conversions. In the first conversion,
subtracting the local window cancels the rank. In the last conversion the
mapped rank remains in the generic address. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {good : Record → Prop} {T : Track (S.prog.env t) good} {i : Nat}

theorem Segment.word {b : Regs} {rs : Events} {j pc m c W v x : Nat} {a : Src Reg}
    {sp : Win} {ls : List Location}
    (p : Segment T i j pc m c b rs) (h : OfText (S.prog.env t) cluster.line 2254 W)
    (hp : Nat.blt pc 2254 = true)
    (hc : cluster.line pc = (none,.ld .weak sp 4 [x] a)) (ha : opd W b a = some v)
    (mem : (S.prog.env t).bytes sp 4 4 v = some ls) :
    ∃ u : Word, u.preferred good ls ∧
      Segment T i (j+1) (pc+1) m c ((x,u.value)::b)
        (rs ++ [(j,Dispatch.oneRead ls u.read)]) := by
  obtain ⟨u,f,q⟩ := p.read h hp hc ha mem
  refine ⟨⟨u,f⟩,?_,q⟩
  rintro ⟨v,hv⟩
  have l := p.here.fetch h hp hc
  have hgood : good (T.recd j) :=
    T.prefer j ⟨_,_,ld_steps l (p.here.kn.opd h ha) mem v 0,hv⟩
  have step := q.path.record (k := j) (r := Dispatch.oneRead ls u)
    (List.mem_append_right _ (List.mem_singleton_self _))
  rw [step.2.2] at hgood
  exact hgood

def mapped (r : Nat) := r * 16777216 + 1152

theorem localInRange (H : History g S A B) (ht : t.1.val = 1) :
    window t + 1152 < 134217728 := by
  have := (limits H ht).1
  unfold window
  omega

theorem genericAddress (r : Nat) :
    remote .hist r = mapped r + sharedGeneric := by
  change sharedGeneric + r*16777216 + 1152 = r*16777216 + 1152 + sharedGeneric
  omega

theorem withinCluster {x : Nat} (hx : x < 134217728) :
    AluOp.apply (.setp .lt 64 false) [x,134217728] = 1 := by
  rw [a_ltu,ind_one (by omega)]

theorem asGeneric {x : Nat} (hx : x < 134217728) :
    AluOp.apply (.add 64) [x,sharedGeneric] = x + sharedGeneric := by
  rw [a_add]
  unfold sharedGeneric
  omega

theorem localGenericAddress {x : Nat} (hx : x < 134217728) :
    AluOp.apply (.add 64) [1152,x + sharedGeneric] = (x + 1152) + sharedGeneric := by
  rw [a_add]
  unfold sharedGeneric
  omega

theorem convertIn {x : Nat} (hx : x < 134217728) :
    AluOp.apply (.sub 64) [x + sharedGeneric,sharedGeneric] = x := by
  rw [a_sub_nat (by omega) (by unfold sharedGeneric; omega),Nat.add_sub_cancel]

theorem noDisplacement {x : Nat} (hx : x < 2^64) :
    ofInt 64 ((x : Int) + 0) = x := ofInt_add (by omega) hx

/-- Every rank but the first reads the thread index again. -/
def localAt (r : Nat) : Nat := 787 + 24*r - min r 1

def histReg (r : Nat) : Nat := 576 + 22*r - min r 1

theorem rowsTest (H : History g S A B) {r : Nat} (hr : r < 8) :
    AluOp.apply (.setp .lt 32 true) [rows A.ℓ,8*r+1] = ind (rows A.ℓ ≤ 8*r) := by
  have := H.contract.tokens
  rw [a_lts,toInt_small (by omega),toInt_small (by omega)]
  unfold ind
  split_ifs <;> omega

end Lachesis.Router.Cluster
