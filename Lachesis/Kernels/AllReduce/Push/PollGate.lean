import Kernels.AllReduce.Push.PollAddress
import Kernels.AllReduce.Push.Trigger
import Kernels.AllReduce.Poll.Path

/-! # PC 147–412 of the push

Only the owner of the row goes through the poll. Its vector addresses
differ by the width of one row, even before the turn words are known.
-/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {P : H.Prefix t}
  {r n x y u i : Nat} {w : Turn}

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

private theorem gate (hp : t.1.val % 16 < 8) (hr : r < 8) (hy : y < 7) (hu : u < 128)
    (p : P.toTrack.Walk i i 147 0 (fields C r n x y u w) []) :
    P.toTrack.Walk i (i+4) (if x%8=r then 151 else 642) 0 (fields C r n x y u w) [] := by
  have h := H.push_text t hp
  have p := p.alu (ns:=[8*(128*y+u),7168]) (w:=0) h rfl rfl rfl rfl rfl (fitsColumn (by omega))
  have p := p.alu (ns:=[x%8,r]) (w:=ind (x%8≠r)) h rfl rfl rfl rfl rfl (by
    rw [a_ne,Nat.mod_eq_of_lt (show x%8 < 2^32 by omega),Nat.mod_eq_of_lt (show r < 2^32 by omega)])
  have p := p.alu (ns:=[0,ind (x%8≠r)]) (w:=ind (x%8≠r)) h rfl rfl rfl rfl rfl
    (by unfold ind; split <;> rfl)
  have p := p.branch (w:=ind (x%8≠r)) h rfl rfl rfl
  have yes : (if ind (x%8≠r) = 0 then 150+1 else 642) = (if x%8=r then 151 else 642) := by simp
  rw [yes] at p
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem poll_skip (hp : t.1.val % 16 < 8) (hr : r < 8) (hy : y < 7) (hu : u < 128)
    (skip : x%8 ≠ r) (p : P.toTrack.Walk i i 147 0 (fields C r n x y u w) []) :
    P.toTrack.Walk i (i+4) 642 0 (fields C r n x y u w) [] := by
  simpa only [ite_eq_right skip] using gate hp hr hy hu p

private theorem next (w : Turn) (C : Calls) (r x lane q : Nat) :
    AluOp.apply (.add 64) [w.ptr C r x lane q,14336] = w.ptr C r x lane (q+1) := by
  unfold Turn.ptr Turn.shard
  rw [Nat.add_mod_mod, Nat.add_mod_mod, more]
  congr 2
  omega

theorem below (C : Calls) (r n x y u : Nat) (w : Turn) :
    ∀ z ∈ fields C r n x y u w, z.1 < 150 := by
  have small : (fields C r n x y u w).all (fun z => decide (z.1 < 150)) = true := rfl
  exact fun z h => of_decide_eq_true (List.all_eq_true.mp small z h)

theorem vectors (hp : t.1.val % 16 < 8) (hr : r < 8) (hx : x < 2048) (hy : y < 7) (hu : u < 128)
    (owner : x%8 = r) (p : P.toTrack.Walk i i 147 0 (fields C r n x y u w) []) :
    ∃ j rs V, P.toTrack.Walk i j 413 0 (Poll.pushOutRegs V ++ fields C r n x y u w) rs ∧
      Poll.Result (S.prog.env t) 8 (w.ptr C r x (128*y+u)) rs V 8 32 ∧ j ≤ i+266 := by
  have h := H.push_text t hp
  have p := gate hp hr hy hu p
  rw [ite_eq_left owner] at p
  let a := x/8*8
  let l := 128*y+u
  have ha : a < 2048 := by unfold a; omega
  have hl : l < 896 := by unfold l; omega
  let s := a*7168+8*l
  let b := C.buffer r r
  let v := w.ptr C r x l
  have hs : s < 2^31 := by unfold s; omega
  have p := p.alu (ns:=[a,7168,8*l]) (w:=s) h rfl rfl rfl rfl rfl
    (by rw [a_mad]; exact Nat.mod_eq_of_lt (show s < 2^32 by omega))
  have p := p.alu (ns:=[b,w.base]) (w:=(b+w.base)%2^64) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[s,2]) (w:=14336*a+16*l) h rfl rfl rfl rfl rfl
    (by rw [wideSigned hs (by decide)]; unfold s; omega)
  have p := p.alu (ns:=[(b+w.base)%2^64,14336*a+16*l]) (w:=v 0) h rfl rfl rfl rfl rfl
    (by rw [more]; unfold v Turn.ptr Turn.shard; rw [Nat.add_mod_mod,Nat.add_zero,Nat.add_assoc w.base])
  have p := p.alu (ns:=[7168,2]) (w:=14336) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[v 0,14336]) (w:=v 1) h rfl rfl rfl rfl rfl (next _ _ _ _ _ 0)
  have p := p.alu (ns:=[v 1,14336]) (w:=v 2) h rfl rfl rfl rfl rfl (next _ _ _ _ _ 1)
  have p := p.alu (ns:=[v 2,14336]) (w:=v 3) h rfl rfl rfl rfl rfl (next _ _ _ _ _ 2)
  have p := p.alu (ns:=[v 3,14336]) (w:=v 4) h rfl rfl rfl rfl rfl (next _ _ _ _ _ 3)
  have p := p.alu (ns:=[v 4,14336]) (w:=v 5) h rfl rfl rfl rfl rfl (next _ _ _ _ _ 4)
  have p := p.alu (ns:=[v 5,14336]) (w:=v 6) h rfl rfl rfl rfl rfl (next _ _ _ _ _ 5)
  have p := p.alu (ns:=[v 6,14336]) (w:=v 7) h rfl rfl rfl rfl rfl (next _ _ _ _ _ 6)
  obtain ⟨j,rs,V,took,_,res,bound⟩ := Poll.push P hp p (v:=v)
    (by intro q hq; interval_cases q <;> rfl) (fields C r n x y u w)
    (by repeat' first | refine ⟨rfl,?_⟩ | trivial) (fun z h => .inl (below _ _ _ _ _ _ _ z h))
  exact ⟨j,rs,V,took,res,by omega⟩

end Lachesis.AllReduce.Push
