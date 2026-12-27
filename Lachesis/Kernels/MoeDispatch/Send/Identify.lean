import Kernels.MoeDispatch.Send.Head
import Kernels.MoeDispatch.Send.Fields

/-! # The first warp identifies the owner of each valid expert

The expert ID is a signed word. Even before interpreting the read, the
two signed tests leave an unsigned number below 256 on the division path.
Every other lane offers the invalid sentinel. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

def invalid := 2^32 - 1
def active (x : Nat) := x % 2^32 < 256
instance (x : Nat) : Decidable (active x) := inferInstanceAs (Decidable (x % 2^32 < 256))

def rank (x : Nat) := if active x then x % 2^32 / 32 else invalid

theorem rank_lt {x : Nat} (ok : active x) : rank x < 8 := by
  rw [rank,ite_eq_left ok]
  unfold active at ok
  omega

theorem rank_bound (x : Nat) : rank x < 2^32 := by
  by_cases ok : active x
  · exact (rank_lt ok).trans (by decide)
  rw [rank,ite_eq_right ok]; decide

private theorem both (x : Nat) :
    AluOp.apply (.and 1) [ind (toInt 32 invalid < toInt 32 x), ind (toInt 32 x < toInt 32 256)] =
      ind (active x) := by
  rw [ind_and, show toInt 32 invalid = -1 from rfl,show toInt 32 256 = 256 from rfl]
  have h : -1 < toInt 32 x ∧ toInt 32 x < 256 ↔ active x := by
    unfold active toInt
    split_ifs <;> omega
  simp only [ind,h]

private theorem quotient {x : Nat} (ok : active x) :
    AluOp.apply (.div 32 true) [x,32] = rank x := by
  rw [rank,ite_eq_left ok]
  unfold active at ok
  change ofInt 32 ((toInt 32 x).tdiv 32) = _
  have pos : toInt 32 x = ↑(x%2^32 : Nat) := by unfold toInt; split <;> omega
  rw [pos]
  exact ofInt_nat (x := (x%2^32/32 : Nat)) (by omega)

def idWord (u : Nat) (a : VectorRead) := if u < 8 then a.get 0 else invalid

def idRead (k i z u : Nat) (a : VectorRead) : Actions :=
  if u < 8 then [(i+11,readVec (heapVec k 10 (32*z+4*u) 4 1) .weak a.told)] else []

def idEnd (i u : Nat) := if u < 8 then i+12 else i+6
def labelEnd (i x : Nat) := if active x then i+10 else i+6

def identified (x m n r u z : Nat) : Regs :=
  (18,32)::(20,0)::(22,x)::(10,256)::routing m n r u z

def labelled (x m n r u z : Nat) : Regs :=
  (30,ind (active x))::(31,rank x)::(32,ind (¬active x))::routing m n r u z

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i x j r n m z u : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

theorem label (h : OfText (S.prog.env t) kernelText.line Site.kernelEnd 0)
    (p : T.Walk i i 34 0 (identified x m n r u z) []) :
    T.Walk i (labelEnd i x) 53 0 (labelled x m n r u z) [] := by
  have p := p.alu (ns := [x,invalid]) (w := ind (toInt 32 invalid < toInt 32 x))
    h rfl rfl rfl rfl rfl (a_gts _ _)
  have p := p.alu (ns := [x,256]) (w := ind (toInt 32 x < toInt 32 256))
    h rfl rfl rfl rfl rfl (a_lts _ _)
  have p := p.alu (ns := [ind (toInt 32 invalid < toInt 32 x),ind (toInt 32 x < toInt 32 256)])
    (w := ind (active x)) h rfl rfl rfl rfl rfl (both x)
  have p := p.alu (ns := [invalid]) (w := invalid) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [ind (active x)]) (w := ind (¬active x)) h rfl rfl rfl rfl rfl ind_not
  have p := p.branch (w := ind (¬active x)) h rfl rfl rfl
  by_cases ok : active x
  · rw [ite_eq_left (ind_zero (not_not.mpr ok))] at p
    have p := p.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
    have p := p.branch (w := 0) h rfl rfl rfl
    have p := p.alu (ns := [x,32]) (w := rank x) h rfl rfl rfl rfl rfl (quotient ok)
    have p := p.jump h rfl rfl
    rw [labelEnd,ite_eq_left ok]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right (ind_ne.mpr ok)] at p
    rw [labelEnd,ite_eq_right ok,labelled,rank,ite_eq_right ok]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem identify (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hn : C.rows j r = n) (hz : z < n) (hu : u < 32)
    (p : T.Walk i i 22 0 (row (C.tensor j r 2) m n r u z) []) :
    ∃ a, T.Walk i (idEnd i u) 34 0 (identified (idWord u a) m n r u z)
      (idRead t.1.val i z u a) := by
  have h := H.kernel_text t hk
  have p := p.alu (ns := [256,8]) (w := 32) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [32,8]) (w := 256) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [256,256]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u,7]) (w := ind (7 < u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (by omega : u < 2^32)]; rfl)
  have p := p.alu (ns := [invalid]) (w := invalid) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := ind (7 < u)) h rfl rfl rfl
  by_cases live : u < 8
  · rw [ite_eq_left (ind_zero (by omega : ¬7 < u))] at p
    have hj' : j < C.count := hj ▸ H.contract.bound t.1
    have hr' : r < 8 := by omega
    have step := H.contract.valid.step j hj'
    have sz := (step.2.2.1 r hr').trans (step.2.1.trans H.contract.valid.room)
    let b := C.tensor j r 2
    let o := 32*z+4*u
    have al : 16 ∣ b := H.contract.valid.aligned j hj' r hr' 2 (by decide)
    have g := input H t.1 hk (p := 2) (by decide)
    rw [hj,hr,hn] at g
    have hb : b + n*32 < 2^64 := g.bound
    have ho : o + 4 ≤ n*32 := by unfold o; omega
    have p := p.alu (ns := [z,3]) (w := 8*z) h rfl rfl rfl rfl rfl
      (by rw [a_shl (P := 8) rfl]; omega)
    have p := p.alu (ns := [8*z,u]) (w := 8*z+u) h rfl rfl rfl rfl rfl
      (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
    have p := p.alu (ns := [b]) (w := b) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [8*z+u,4]) (w := o) h rfl rfl rfl rfl rfl
      (by rw [a_wide (by omega) (by decide)]; unfold o; omega)
    have p := p.alu (ns := [b,o]) (w := b+o) h rfl rfl rfl rfl rfl
      (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
    obtain ⟨a,c,p⟩ := p.read1 h rfl rfl
      (show some (ofInt 64 (↑(b+o)+0)) = some (b+o) from
        congrArg some (ofInt_add (by omega) (by omega)))
      (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := o) (by decide)
        (by change (b+o) % (4*1) = 0; unfold o; omega) ho)
    refine ⟨⟨a,c⟩,?_⟩
    simp only [idEnd,idWord,idRead,live,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right (ind_ne.mpr (show 7 < u by omega))] at p
    refine ⟨⟨.all,.all⟩,?_⟩
    simp only [idEnd,idWord,idRead,live,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.identify
