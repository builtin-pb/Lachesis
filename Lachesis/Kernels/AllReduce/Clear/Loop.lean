import Kernels.AllReduce.Clear.Body

/-! # Clearing a whole part

Induct on the slots still above a lane's cursor. An iteration can take either path through the size guard. Both paths advance the cursor by exactly one launch, more than an iteration has instructions. -/

namespace Lachesis.AllReduce.Clear
open Front Lachesis.Flow Push

inductive Sweep (κ : Nat) (L : Lane) (a stop : Nat) : Nat → Actions → Prop
  | done {idx} : stop ≤ idx → Sweep κ L a stop idx []
  | step {idx i rs} (lt : idx < stop) (v : Nat → Val) (tail : Sweep κ L a stop (idx+896*L.n) rs) :
      Sweep κ L a stop idx
        (access κ L.r (L.C.buffer L.r L.r) L.C.size ((a+16*Calls.lead idx)%2^64)
          (Calls.share stop idx) (idx%32) i v ++ rs)

variable {S : Launches} {t : S.Thread} {T : Track (S.prog.env t) (Follows (S := S) t.1)}
    {L : Lane} {second : Bool} {i a idx stop : Nat}

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def test (second : Bool) : Nat := if second then 691 else 145

theorem increment (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hn : L.n ≤ 2048) (lt : idx < stop) (small : stop ≤ 2^28)
    (p : T.Walk i i (next second) 0 (L.live second a stop idx) []) :
    ∃ j, j ≤ i+5 ∧ T.Walk i j (test second) 0 (L.live second a stop (idx+896*L.n)) [] := by
  cases second
  · have p := p.alu (ns := [idx,896*L.n]) (w := idx+896*L.n) h rfl rfl rfl rfl rfl
      (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
    refine ⟨_,?_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
    omega
  · have p := p.alu (ns := [L.n]) (w := L.n) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [7]) (w := 7) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [L.n,7]) (w := L.n*7) h rfl rfl rfl rfl rfl
      (by rw [a_mul,Nat.mod_eq_of_lt (by omega)])
    have p := p.alu (ns := [128]) (w := 128) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [L.n*7,128,idx]) (w := idx+896*L.n) h rfl rfl rfl rfl rfl
      (by rw [a_mad,Nat.mod_eq_of_lt (by omega)]; omega)
    refine ⟨_,?_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
    omega

theorem branch (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (hi : idx < 2^32) (small : stop ≤ 2^28)
    (p : T.Walk i i (test second) 0 (L.live second a stop idx) []) :
    T.Walk i (i+2) (if idx < stop then head second else finish second) 0
      (L.live second a stop idx) [] := by
  cases second
  all_goals
    have p := p.alu (ns := [idx,stop]) (w := ind (idx < stop)) h rfl rfl rfl rfl rfl
      (by rw [a_ltu,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega)])
    have p := p.branch (w := ind (idx < stop)) h rfl rfl rfl
    split
    next lt => rw [ite_eq_right (ind_ne.mpr lt)] at p; exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
    next ge => rw [ite_eq_left (ind_zero ge)] at p; exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem loop {i idx : Nat} (H : History S L.C) (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (g : Region S.launches[t.1] L.r L.r (L.C.buffer L.r L.r) (3*L.C.size))
    (pos : 0 < L.n) (hn : L.n ≤ 2048) (lt : idx < stop) (small : stop ≤ 2^28)
    (p : T.Walk i i (head second) 0 (L.live second a stop idx) []) :
    ∃ j rs, T.Walk i j (finish second) 0 (L.saved second) rs ∧ Sweep t.1.val L a stop idx rs ∧
      j ≤ i+37+(stop-idx) := by
  obtain ⟨v,m,mi,b⟩ := body H h g lt small p
  obtain ⟨k,ki,inc⟩ := increment h hn lt small b.resume
  have test := branch h (by omega : idx + 896*L.n < 2^32) small inc.resume
  have path := (b.join inc).join test
  simp only [List.append_nil] at path
  by_cases go : idx+896*L.n < stop
  · rw [ite_eq_left go] at path
    obtain ⟨j,rs,q,tail,bound⟩ := loop H h g pos hn go small path.resume
    exact ⟨j,_,path.join q,.step lt v tail,by omega⟩
  · rw [ite_eq_right go] at path
    have endp := path.keep (L.saved second)
      (by cases second <;> repeat' first | refine ⟨rfl,?_⟩ | trivial)
    refine ⟨_,_,endp,?_,by omega⟩
    simpa only [List.append_nil] using
      (Sweep.step (κ := t.1.val) (L := L) (a := a) (i := i) lt v (Sweep.done (by omega)))
termination_by stop - idx

end Lachesis.AllReduce.Clear
