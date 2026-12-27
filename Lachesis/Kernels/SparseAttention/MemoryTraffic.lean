import Kernels.SparseAttention.MemoryRotor

/-! # The issuer's time for each access

For an input write use the acquire of the fill. For a subsequent
read use the acquire preceding the issue. This second time may be
later for V and for a slot retained across skipped cache fills.
-/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec


inductive Traffic (H : History k d) (c z : Nat) : H.E → Nat → Nat → Prop
  | query {e t n r p I rot i} (a : Query H c z e t n r p I rot i) :
      Traffic H c z e (8*I) (time I + if rot then 91 else 94)
  | gather {e t n r p I j g i} (a : Gather H c z e t n r p I j g i) :
      Traffic H c z e (8*(I+j)+2) (time (I+j)+140+2*(i/4))
  | rope {e t n r p I j g} (a : Rope H c z e t n r p I j g) :
      Traffic H c z e (8*(I+j)+2) (time (I+j)+136)
  | sample {e t n r p I b m s op} (a : Sample H c z e t n r p I b m s op) :
      Traffic H c z e b m

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {r p I i j g c z n m o b : Nat} {rot : Bool} {e x : H.E}
    {S : Cursor} {op : AsyncOp}
theorem Kind.committed (kind : Kind k r p I z b m S op) : op.committed = true := by
  cases kind <;> rfl

theorem Kind.seen (kind : Kind k r p I z b m S op) : S.seen = true := by
  cases kind with
  | copy => unfold queryPos;split <;> rfl
  | key => unfold scorePos;split <;> rfl
  | value => rfl

theorem Kind.tc (kind : Kind k r p I z b m S op) : op.tcgen05 = true := by
  cases kind <;> rfl

theorem Sample.shared (a : Sample H c z e t n r p I b m S op) : Shared H c e := by
  obtain ⟨u,ls,v,hx,he,loc⟩ := a.event
  refine ⟨?_,?_⟩
  · refine proxy_async (c := op) he rfl (by rw [asyncOp,hx]) ?_ ?_
    · simp [AsyncOp.asyncProxy,a.site.tc]
    · intro l hl
      obtain ⟨_,rfl⟩ := loc _ hl
      rw [H.graph.space]
      nofun
  · intro l hl; rw [In,Exec.fp,he] at hl; exact loc _ hl

theorem Traffic.shared (a : Traffic H c z e b m) (low : z < 196608) : Shared H c e := by
  cases a with
  | query a | gather a => exact sharedFill a.body
  | rope a => have := a.region.1; omega
  | sample a => exact a.shared

theorem Traffic.hit (a : Traffic H c z e b m) : H.X.In e (sm c z) := by
  cases a with
  | query a | gather a | rope a | sample a => exact a.hit

theorem Traffic.ready (O : Order H) (he : (k.prog d).Executes H.runs H.X) (F : Fences H)
    (a : Traffic H c z e b m) (wr : H.X.Writes e) : Ready H c e m := by
  cases a with
  | query a => exact a.ready O he
  | gather a => exact a.ready O he
  | rope a => exact a.ready O F
  | sample a => exact (a.noWrite wr).elim

theorem Sample.shape (a : Sample H c z e t n r p I b m S op) :
    b%8=1 ∨ b%8=3 := by cases a.site <;> omega

theorem Traffic.main (a : Traffic H c z e b m) (hz : z < 196608) {C : Fin k.nctas} (eq : C.val = c) :
    (b%8 ≤ 1 ∧ z/65536 = (b/8+1)%3 ∧ m = time (b/8)+94) ∨
    (b%8=2 ∧ z/65536=b/8%3 ∧ m = time (b/8)+140+2*(z/32768%2)) ∨
    (b%8=3 ∧ z/65536=b/8%3 ∧
      (m = time (b/8)+140+2*(z/32768%2) ∨
        ∃ y ∈ work k H.runs C, ∃ j < tiles k y.r, b/8=y.I+j ∧ m=y.pv k j)) := by
  cases a with
  | query a =>
    obtain ⟨_,rfl,stage,_⟩ := a.region.resolve_right (by omega)
    have := a.region
    left; simp only [time, Bool.false_eq_true, ↓reduceIte];omega
  | gather a =>
    have := a.region
    right;left;unfold time;omega
  | rope a => have := a.region.1; omega
  | @sample t n r p I _ _ _ _ a =>
    cases a.site with
    | copy _ hr =>
      left;unfold queryTime time;split <;> omega
    | key _ _ hr =>
      right;right;unfold scoreTime time;split
      · omega
      exact ⟨by omega,by omega,.inl (by omega)⟩
    | @value j _ _ hj _ _ hr =>
      right;right
      have same : C = t.1 := Fin.ext (eq.trans a.cta.symm)
      exact ⟨by omega,by omega,.inr ⟨⟨r,p,I⟩,by rw [same];exact on_route a.visit,j,hj,by dsimp;omega,rfl⟩⟩

theorem Traffic.high (a : Traffic H c z e b m) (hz : 196608 ≤ z) :
    m = time (b/8)+(if b%8 ≤ 1 then 91 else 136) := by
  cases a with
  | query a =>
    obtain ⟨_,rfl,_⟩ := a.region.resolve_left (by omega)
    simp only [time,↓reduceIte];split <;> omega
  | gather a => have := a.region.1;omega
  | rope a => unfold time;split <;> omega
  | sample a =>
    cases a.site with
    | copy _ hr => unfold queryTime time;split_ifs <;> omega
    | key _ _ hr => unfold scoreTime time;split_ifs <;> omega
    | value _ _ _ hr => omega

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.main
