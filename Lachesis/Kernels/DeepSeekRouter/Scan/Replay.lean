import Kernels.DeepSeekRouter.Scan.Arrays
import Kernels.DeepSeekRouter.Replay

/-! # The first unsupported reply

An observed first stage supplies all ordinary words. A scan offer can
still be pending. A returned wait would supply the indexed source and
thus satisfy the stronger test at the same step. -/

namespace Lachesis.Router.Cluster
open Front Exec Meet Warp

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {V : Values A.ℓ} {t : S.Thread} {i n : Nat}

theorem exchange_reply (t : S.Thread) (m p x : Nat) (src : Fin 32) (u : Told) :
    Reply (S.prog.env t) (exchange (S:=S) t m p x src u)
      ((S.prog.env t).meet full m) ⟨p,x⟩ u.ins := by
  obtain ⟨a,b⟩ := (exchange_named (S:=S) t m p x src u).stages
  refine ⟨⟨_,_,a⟩,⟨_,_,b⟩,?_⟩
  intro full
  obtain ⟨o,ho⟩ := full src
  simp only [exchange,ho,Option.isSome_some,↓reduceIte]
  rfl

namespace Watch
variable (D : Watch H) (hist : HistogramReads H V)

include hist in
theorem demand_shot (ht : t.1.val = 1) (hn : n < 5) (lt : i < (D.path t).cut)
    (x : Nat) (u : Told)
    (eq : (D.path t).recd i = exchange (S:=S) t (5+n) (1006+4*n) x
      (source .up (tid t) (2^n) 0) u)
    (done : ∀ ⦃z⦄, ownAt H.runs t i 1 0 = some z →
      ∃ a, H.X.ev a = .own t (t,i) 1 z) :
    ∃ z, u.ins (source .up (tid t) (2^n) 0) = some z ∧ z.arg = V.peer t n := by
  have hit : MeetR ((D.path t).recd i) ((S.prog.env t).meet full (5+n))
      ⟨1006+4*n,x⟩ u.ins := ⟨0,0,by rw [eq]; exact (exchange_named _ _ _ _ _ _).first⟩
  obtain ⟨_,loc,_⟩ := AllReduce.Meet.advance
    ((D.path t).next _ ((D.path t).running _ lt)) hit
  have visit := (D.view t ht).shuffle hn
  obtain rfl := same_step visit.valid (same_place loc.symm).2.2 lt.le hit visit.prior
  rw [(visit.shape.only _ _ _ hit).2.2]
  exact D.sent hist ht hn lt done

theorem demand (V : Values A.ℓ) (hist : HistogramReads H V) (supplied : FromStores D)
    (ht : t.1.val = 1) (U : H.Prefix t (Demand V t))
    (keeps : (D.path t).Keeps U n) (lt : U.cut < (D.path t).cut)
    (seen : H.Seen t U.cut 0) : U.Waiting ((D.path t).recd U.cut) := by
  obtain ⟨intake,bad⟩ := keeps.smaller lt
  have shared : ∀ (i : Nat) (a : Region) (c p : Nat) (v : Val),
      (((D.path t).recd U.cut).own[0]?).bind (·[i]?) =
        some (Ev.acc ⟨a.word c p,.read .weak .ret v⟩) → v = .num (V.contents a c p) := by
    intro j a c p v hit
    obtain ⟨e,ev⟩ := seen (j:=j) (z:=.acc ⟨a.word c p,.read .weak .ret v⟩) trivial
      (by rw [ownAt,(D.path t).agree _ lt]; exact hit)
    exact D.shared_read hist supplied ht ev
  have miss : ∃ q < 5, ∃ x u, (D.path t).recd U.cut =
      exchange (S:=S) t (5+q) (1006+4*q) x (source .up (tid t) (2^q) 0) u := by
    by_contra no
    exact bad ⟨intake,shared,fun q hq x u eq => (no ⟨q,hq,x,u,eq⟩).elim⟩
  obtain ⟨q,hq,x,u,eq⟩ := miss
  constructor
  · have hit : MeetR ((D.path t).recd U.cut) ((S.prog.env t).meet full (5+q))
        ⟨1006+4*q,x⟩ u.ins := ⟨0,0,by rw [eq]; exact (exchange_named _ _ _ _ _ _).first⟩
    obtain ⟨_,loc,_⟩ := AllReduce.Meet.advance
      ((D.path t).next _ ((D.path t).running _ lt)) hit
    refine ⟨⟨1006+4*q,x⟩,u.ins,?_⟩
    rw [keeps.boundary,(same_place loc.symm).2.2,eq]
    exact ⟨(exchange_named _ _ _ _ _ _).first,exchange_reply _ _ _ _ _ _⟩
  intro done
  exact bad ⟨intake,shared,fun q hq x u eq => D.demand_shot hist ht hq lt x u eq done⟩


theorem clear_replay (V : Values A.ℓ) (hist : HistogramReads H V) (supplied : FromStores D)
    (ht : t.1.val = 1) (U : H.Prefix t (Demand V t))
    (keeps : (D.path t).Keeps U n) : U.Clear := by
  intro r hr seen
  rcases keeps.upper.eq_or_lt with eq|lt
  · rw [eq] at hr seen
    obtain ⟨⟨x,ins,stand⟩,miss⟩ := D.clear t ht r hr seen
    refine ⟨⟨x,ins,?_⟩,?_⟩
    · rw [keeps.boundary,eq]; exact stand
    · rw [eq]; exact miss
  obtain rfl := Option.some.inj (hr.symm.trans ((D.path t).agree _ lt))
  exact D.demand V hist supplied ht U keeps lt seen

end Watch
end Lachesis.Router.Cluster

#print axioms Lachesis.Router.Cluster.Watch.clear_replay
