import Kernels.FA4SplitContext.W15Mb

/-! # A parity-zero reply covers at least one whole phase

No upper bound on the number of arrivals is needed to obtain the
release-to-acquire edge. In particular, this proof precedes the count
of atomic operations and the proof that CTAs cannot loop. -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec Classical

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j x k n o : Nat} {empty : Bool} {z e w : H.E}
  {v : Val} {u : Use .thread} {s : Rd}

theorem state (G : Setup H) (ht : t.1.val = 1) (tx : t.2.1.val = x)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨Tile.shared x (offset empty) 8,
      .read (.strong s .cta) u v⟩)) :
    ∃ z N, Fresh H x empty z ∧ H.X.SameFp e z ∧
      v = .mbar (MbState.after (capacity empty).1 N) ∧
      (N = 0 ∨ ∃ w ∈ arrivals H x empty, H.X.rank (arrivals H x empty) w + 1 = N) ∧
      (∀ b ∈ arrivals H x empty, H.X.rank (arrivals H x empty) b < N → H.X.Obs b e) ∧
      (∀ b ∈ arrivals H x empty, H.X.Cause b e → b ≠ e → H.X.rank (arrivals H x empty) b < N) := by
  have hx := tx ▸ (Tile.limits H ht).1
  have read : Sampled H x empty e := ⟨_,_,_,_,_,_,ht,tx,ev⟩
  obtain ⟨z,fresh,_⟩ := G.ready x hx empty _ (.inr read)
  have rd : H.X.Reads e := by rw [Reads,acc?,ev]; rfl
  have same : H.X.SameFp e z := fun _ => by rw [In,In,shared_fp ev,fresh.fp]
  obtain ⟨N,rv,src,obs,pre⟩ := mb_read H.ok (mailbox G hx fresh) rd same (not_init_own ev)
  have h : H.X.rv e = v := by rw [Exec.rv,acc?,ev]; rfl
  exact ⟨z,N,fresh,same,h.symm.trans rv,src,obs,pre⟩

theorem passed (G : Setup H) (ht : t.1.val = 1) (tx : t.2.1.val = x)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨Tile.shared x (offset empty) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) v⟩)) :
    ∃ B ⊆ arrivals H x empty, (capacity empty).1 ≤ B.card ∧
      v = .mbar (MbState.after (capacity empty).1 B.card) ∧
      ∀ b ∈ B, H.X.Obs b e ∧ (∀ y, H.X.CausalPo e y → H.X.BasePath b y) := by
  obtain ⟨z,N,fresh,same,val,src,obs,_⟩ := state G ht tx ev
  have hx : x < c.grid := tx ▸ (Tile.limits H ht).1
  have hm := mailbox G hx fresh
  have ans := H.ok.blocks_answers ev (by simp [Op.blocks])
  simp only [Op.answers,beq_iff_eq,val] at ans
  have enough := wait_floor (m:=1) (capacity empty).2.1 rfl ans (by simp)
  rw [Nat.mul_one] at enough
  obtain ⟨B,incl,size,low⟩ := hm.low H.ok src
  refine ⟨B,incl,size.symm ▸ enough,size.symm ▸ val,?_⟩
  intro b hb
  have seen := obs b (incl hb) (low b hb)
  exact ⟨seen,fun _ => hm.handoff releases (incl hb) ev same
    (by rw [acq,acc?,ev]; rfl) seen⟩

theorem full_wait (G : Setup H) (ht : t.1.val = 1) (tx : t.2.1.val = x)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨Tile.shared x 2368 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) v⟩)) :
    ∃ b, Arrived H x false b ∧ H.X.Obs b e ∧
      (∀ y, H.X.CausalPo e y → H.X.BasePath b y) := by
  obtain ⟨B,incl,size,_,edges⟩ := passed G ht tx (empty:=false) ev
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < B.card from size)
  exact ⟨b,mem_arrivals.mp (incl hb),edges b hb⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.full_wait
