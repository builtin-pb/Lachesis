import Kernels.FA4Backward.Main.ExchangeData

/-! # The lifetime and ordering of both dS pages -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 680000

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}
  {t : S.Thread} {e y w rd o a : H.E} {i j c p : Nat}

theorem Timeline.protected (clock : Timeline D H pos) (path : Load.Evidence D H pos)
    (hp : range p) :
    H.X.Protected (some 1,sm c p) (S.prog.Executes H.runs H.X ∧ S.prog.Complete H.runs) := by
  have num {x : H.E} (ni : ¬H.X.IsInit x) (wr : H.X.Writes x)
      (hit : H.X.In x (some 1,sm c p)) : ∃ n, H.X.wv x = .num n := by
    obtain ⟨_,a⟩ := writer_of path hp ni hit wr
    exact a.number path
  have data {x : H.E} (ni : ¬H.X.IsInit x)
      (hit : H.X.In x (some 1,sm c p)) : H.X.Data x := by
    obtain ⟨_,a|b⟩ := classify path hp ni hit
    · exact a.data.1
    exact b.data.1
  constructor
  · intro x y ne wr _ ni nj hx hy _
    obtain ⟨i,a⟩ := writer_of path hp ni hx wr
    obtain ⟨j,b⟩ := classify path hp nj hy
    right
    rcases b with b|b
    · rcases lt_trichotomy i j with lt|eq|lt
      · exact .inl (clock.reuse a b hx hy lt)
      · subst j
        exact (ne (a.unique b hx hy)).elim
      exact .inr (.inl (clock.reuse b a hy hx lt))
    have edge := clock.pair a b hx hy
    rcases (show i ≤ j ∨ j < i by omega) with le|lt
    · exact .inl (edge.1 le)
    exact .inr (.inl (edge.2 lt))
  · intro r w hr hi _ hl hw hl'
    by_cases init : H.X.IsInit w
    · obtain ⟨_,a|b⟩ := classify path hp hi hl
      · exact (a.data.2.2.1 hr).elim
      obtain ⟨x,xw,xl⟩ := clock.supply b hl
      obtain ⟨_,wr,no,xn⟩ := xw.data
      have diff : w ≠ x := by rintro rfl; exact xn init
      exact .inr (.inr ⟨x,wr,xl,H.ok.wf.co_init _ _ init wr ⟨_,hl',xl⟩ diff,
        fun e => no (e.symm ▸ hr),(clock.pair xw b xl hl).1 le_rfl⟩)
    exact .inl (num init hw hl')
  · intro hf e hi _ hl op hop
    obtain ⟨ho,_,hd⟩ := data hi hl
    exact hd op hop (fun hr => hf.value H.ok hr ho)
  · intro a b hc _ ho _ _ hl _
    by_cases ini : H.X.IsInit a
    · have z := Port.unused (c:=c) (p:=p) (mem_sharedBytes.mpr ⟨0,by decide,rfl⟩) ini hl
      exact Bool.false_ne_true (z.symm.trans ho)
    obtain ⟨_,hv⟩ := num ini (H.ok.wf.co_wf _ _ hc).1 hl
    rw [hv] at ho
    cases ho
  · intro _ e hi _ hl hs
    exact ((data hi hl).2.1 hs).elim
  · intro done e remote
    obtain ⟨i,a⟩ := classify path hp remote.not_init remote.2.1
    exact clock.lifetime done.2 remote a
  · intro _ _ a hw hi hl _
    obtain ⟨_,hv⟩ := num hi hw hl
    rw [hv]
    rfl

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Timeline.protected
