import Kernels.FA4Backward.Pre.Row

/-! # The preprocessing launches write the statistics in Prepared -/

namespace Lachesis.Backward.Pre
open Front Setup Script
open FA4Causal (G)
variable {S : Launches} {H : History S} {D : Setup S} {t : S.Thread}
  {c : Calculation} {b h i j z : Nat}

def Products (D : Setup S) (H : History S) (b h i : Nat) (t : S.Thread)
    (c : Calculation) (z : Nat) :=
  AtRow D b h i t ∧ tid t = 16*(packedRow h i%16) + z ∧ Computed D H t c

theorem Products.fma (a : Products D H b h i t c z) (hz : z < 16)
    (all : ∀ k, H.Covered t k) (cf : Confined D.c D.A.ℓ H.X) (hj : j < 8) :
    ∃ o g, Widen (input D.c D.A.ℓ .o b h i (8*z+j)) o ∧
      Widen (input D.c D.A.ℓ .g b h i (8*z+j)) g ∧
      G .fma [o,g,c.lane (i%32/4) j] (c.lane (i%32/4) (j+1)) := by
  obtain ⟨r,tid_eq,hc⟩ := a
  have lt : i%32/4 < 8 := by omega
  have ho := hc.half (x:=.o) (v:=c.input.o (i%32/4)) r.toActive all cf lt hj (.inl ⟨rfl,rfl⟩)
  have hg := hc.half (x:=.g) (v:=c.input.g (i%32/4)) r.toActive all cf lt hj (.inr ⟨rfl,rfl⟩)
  have eq : part t (i%32/4) = packedRow h i := by
    unfold packedRow at tid_eq; unfold part packedRow; omega
  have col : column t = 8*z := by unfold column; omega
  rw [eq,r.by_batch,r.by_head,r.by_token,col] at ho hg
  rw [← ho,← hg]
  exact (hc.1.2.1 _ lt).2 j hj

theorem produced (D : Setup S) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (cf : Confined D.c D.A.ℓ H.X)
    (hb : b < D.c.batch) (hh : h < D.c.channels .q) (hi : i < D.c.queries) :
    ∃ dot log, Saved D H b h i .dot dot ∧ Saved D H b h i .log₂ log ∧
    ∀ T : Table, T.dot b h i = dot → T.log₂ b h i = log → Prepared D.c D.A.ℓ T b h i := by
  have done (t : S.Thread) (k : Nat) : H.Covered t k := fun _ _ _ h => all.own_event h
  obtain ⟨v,hv,idv⟩ := pick D hb hh hi (show packedRow h i < 256 by unfold packedRow; omega)
  obtain ⟨d,hd⟩ := complete all hc hv.toActive
  obtain ⟨l,u,q,stored,mul,cmp,sel⟩ := hv.log idv hd (done v) cf
  have each (z : Nat) : ∃ t c, Products D H b h i t c (z%16) := by
    obtain ⟨t,r,idt⟩ := pick D hb hh hi (show 16*(packedRow h i%16)+z%16 < 256 by omega)
    obtain ⟨c,hc⟩ := complete all hc r.toActive
    exact ⟨t,c,r,idt,hc⟩
  choose t c ht using each
  have group (z : Nat) (hz : z < 16) : Products D H b h i (t z) (c z) z := by
    have h := ht z
    rwa [Nat.mod_eq_of_lt hz] at h
  have lead := group 0 (by decide)
  have lt : i%32/4 < 8 := by omega
  refine ⟨_,l,lead.1.dot lead.2.1 lead.2.2,stored,?_⟩
  intro T dot log
  apply Prepared.of_trace (live:=1) (u:=u) (p:=q)
    (fun z => (c z).lane (i%32/4)) (fun s z => stage (c z) (i%32/4) s)
  · intro z hz
    rw [((group z hz).2.2.1.2.1 _ lt).1]
    rfl
  · intro z hz j hj; exact (group z hz).fma hz (done _) cf hj
  · intro z _; rfl
  · intro s hs z hz
    have hp : z ^^^ 2^s < 16 := Nat.xor_lt_two_pow (n:=4) hz
      (show 2^s < 16 by interval_cases s <;> decide)
    obtain ⟨a,x,f⟩ := group z hz
    obtain ⟨a',x',g⟩ := group _ hp
    exact f.add g a.toActive a'.toActive (a'.group.trans a.group.symm) (by omega)
      (by rw [show tid (t z)%16 = z by omega]; omega) lt hs
  · decide
  · rw [dot]; simp [AluOp.gives,AluOp.unspec,AluOp.apply,AluOp.lanes]
  · exact mul
  · exact cmp
  rw [log]; exact sel

end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.produced
