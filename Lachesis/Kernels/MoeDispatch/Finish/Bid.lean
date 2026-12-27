import Kernels.MoeDispatch.Finish.Shuffle

/-! # Last arrival at the dispatch counter

An empty rank uses one dummy block. It enters the same election without
touching the counter. Every other block offers the predicate computed
from its release ticket, in lane zero. -/

namespace Lachesis.Dispatch.Finish
open Front Lachesis.Flow
open AllReduce (VectorRead)

private theorem test (x y : Nat) :
    AluOp.apply (.setp .eq 32 true) [x,y] = ind (x%2^32 = y%2^32) := by
  have h : toInt 32 x = toInt 32 y ↔ x%2^32 = y%2^32 := by
    unfold toInt; split_ifs <;> omega
  simp [AluOp.apply,Cmp.on,Cmp.test,h,ind]

private theorem select_vote (n u : Nat) (a : VectorRead) :
    AluOp.apply .selp [1,0,vote n u a] = vote n u a := by
  unfold vote word; split <;> rw [a_sel_ind] <;> rfl

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    {i j m n r u : Nat}

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem arrive (H : History S C) (hk : t.1.val/8%6 = 1) (hr : t.1.val%8 = r)
    (ha : Send.Open (S:=S) t.1 allow) (arg : Send.Table C j r (S.launches[t.1].ℓ.arg 1))
    (hu : u < 32) (hn : n < 2^31)
    (p : T.Walk (i+3) (i+3) 596 m (Send.args n r u) []) :
    ∃ a, T.Walk (i+3) (shuffleAt i n u) Site.lastWarp m ((395,vote n u a)::Send.args n r u)
      (arrival (S:=S) t.1 C i r n u a) := by
  have h := H.kernel_text t hk
  have p := p.alu (ns := [n,0]) (w := ind (n = 0)) h rfl rfl rfl rfl rfl
    (by rw [test,Nat.mod_eq_of_lt (show n < 2^32 by omega)]; rfl)
  have p := p.alu (ns := [u,0]) (w := word u) h rfl rfl rfl rfl rfl
    (by rw [test,Nat.mod_eq_of_lt (show u < 2^32 by omega)]; rfl)
  have p := p.alu (ns := [u,0]) (w := ind (u ≠ 0)) h rfl rfl rfl rfl rfl
    (test_nonzero (by omega))
  have p := p.alu (ns := [ind (u ≠ 0),ind (n = 0)]) (w := ind (u ≠ 0 ∨ n = 0))
    h rfl rfl rfl rfl rfl ind_or
  have p := p.branch (w := ind (u ≠ 0 ∨ n = 0)) h rfl rfl rfl
  suffices ∃ a, T.Walk (i+3) (shuffleAt i n u-1) 605 m ((389,vote n u a)::Send.args n r u)
      (arrival (S:=S) t.1 C i r n u a) by
    obtain ⟨a,p⟩ := this
    have p := p.alu (ns := [1,0,vote n u a]) (w := vote n u a)
      h rfl rfl rfl rfl rfl (select_vote n u a)
    rw [Nat.sub_add_cancel (by unfold shuffleAt; split <;> omega : 1 ≤ shuffleAt i n u)] at p
    exact ⟨a,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  by_cases skip : u ≠ 0 ∨ n = 0
  · rw [ite_eq_right (ind_ne.mpr skip)] at p
    refine ⟨⟨.all,.all⟩,?_⟩
    simp only [shuffleAt,arrival,vote,skip,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero skip)] at p
  have g := H.buffers_at t.1 (show r < 8 by omega)
  rw [hr] at g
  let b := C.buffer r r
  have hb : b+At.size C.capacity < 2^64 := g.bound
  have al : 128 ∣ b := H.contract.valid.buffer_aligned (by omega) r
  have room := control_room C.capacity
  have p := Send.fetch (x := 392) (o := 14400) (k := 8) H hk ha p rfl rfl rfl (.inr rfl) rfl
    (by decide) arg.done
  obtain ⟨a,p⟩ := Send.ticket (off := At.done) (w := .release) H h g
    (by unfold At.done; omega) (by change (b+4)%4 = 0; omega) p rfl rfl
    (show some (ofInt 64 (↑(b+At.done)+0)) = some (b+At.done) from
      congrArg some (ofInt_add (by omega) (by unfold At.done; omega)))
  have p := p.alu (ns := [a.get 0,1]) (w := (a.get 0+1)%2^32) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [(a.get 0+1)%2^32,n]) (w := ind ((a.get 0+1)%2^32 = n))
    h rfl rfl rfl rfl rfl
    (by rw [test,Nat.mod_mod,Nat.mod_eq_of_lt (show n < 2^32 by omega)])
  refine ⟨a,?_⟩
  simp only [shuffleAt,arrival,vote,skip,↓reduceIte]
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem bid (H : History S C) (hk : t.1.val/8%6 = 1) (hr : t.1.val%8 = r)
    (ha : Send.Open (S:=S) t.1 allow) (arg : Send.Table C j r (S.launches[t.1].ℓ.arg 1))
    (hu : u < 32) (hn : n < 2^31)
    (p : T.Walk (i+3) (i+3) 596 m (Send.args n r u) []) :
    ∃ b : Bid, T.Walk (i+3) (shuffleAt i n u+3) (if b.chosen then 609 else Site.sendExit)
      (m+1) (Send.args n r u) (b.records (S:=S) t C i r n u m) := by
  have h := H.kernel_text t hk
  obtain ⟨a,p⟩ := arrive H hk hr ha arg hu hn p
  obtain ⟨f,c,p⟩ := broadcast h ha.meet a p
  let b := Bid.mk a f c
  have p := p.alu (ns := [b.value,0]) (w := ind (b.value%2^32 = 0))
    h rfl rfl rfl rfl rfl (test b.value 0)
  have p := p.branch (w := ind (b.value%2^32 = 0)) h rfl rfl rfl
  simp only [ind_eq] at p
  exact ⟨b,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

theorem hand (h : OfText (S.prog.env t) kernelText.line Site.kernelEnd 0)
    (ha : AllowsMeet allow) (hu : u < 32)
    (p : T.Walk (shuffleAt i n u+3) (shuffleAt i n u+3) 609 (m+1) (Send.args n r u) []) :
    ∃ v, T.Walk (shuffleAt i n u+3) (passAt i n u+1) 613 (m+2) (Send.args n r u)
      (handoff (S:=S) t i n u m v) := by
  have p := p.alu (ns := [u,0]) (w := ind (u ≠ 0)) h rfl rfl rfl rfl rfl
    (test_nonzero (by omega))
  have p := p.branch (w := ind (u ≠ 0)) h rfl rfl rfl
  by_cases zero : u = 0
  · rw [ite_eq_left (ind_zero (not_not.mpr zero))] at p
    have p := p.one (out := ⟨[[.fence (.thread .acquire .gpu)]],[]⟩) h rfl rfl (fun _ _ => rfl)
    obtain ⟨v,p⟩ := warp h ha p
    refine ⟨v,?_⟩
    simp only [handoff,passAt,zero,↓reduceIte] at p ⊢
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right (ind_ne.mpr zero)] at p
    obtain ⟨v,p⟩ := warp h ha p
    refine ⟨v,?_⟩
    simp only [handoff,passAt,zero,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Finish
#print axioms Lachesis.Dispatch.Finish.bid
#print axioms Lachesis.Dispatch.Finish.hand
