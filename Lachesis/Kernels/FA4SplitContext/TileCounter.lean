import Kernels.FA4SplitContext.Tile
import Kernels.MegaMoeEightGpus.FarewellCount
import Proofs.Kit.Phase
import Proofs.Kit.Flow.Arith

/-! # F642 never has to hand out a second live ticket

In coherence order, every increment sees the number of earlier increments.
There is no a priori bound on the number of increments. The induction
remembers that every earlier value was in range, hence each of its CTAs
saw the terminal response. This rules out repeating an earlier CTA when
we add the current event, before assuming anything about its value.
-/

namespace Lachesis.FA4SplitContext
open Front Flow Exec Classical

variable {c : Call} {p f a : Launched} {I : Ids} {E : Type}
  {G : Exec I E} {fp : List I.Loc} {A : Finset E}

set_option maxHeartbeats 900000 in
/-- `stop` is the control-flow obligation at F706. It only applies if
adding the grid size selects a terminal ticket, and the increment fits.
The proof below discharges these conditions for every issued increment. -/
theorem Host.counter_ranks (H : Host c p f a) (h : G.Admitted)
    (count : G.CountedOver fp A) (width : (fp.map fun l => (G.space l).bits).sum = 32)
    (base : ∀ e ∈ A, (∀ l w, G.rf w l e → w ∉ A) → G.rv e = .num 0)
    (inc : ∀ e ∈ A, ∀ n, G.rv e = .num n → G.wv e = .num ((n+1)%2^32))
    (cta : E → Nat) (live : ∀ e ∈ A, cta e < c.tickets c.batch)
    (stop : ∀ e ∈ A, (∀ u ∈ A, G.co u e → ∃ j < c.tickets c.batch, G.rv u = .num j) →
      ∀ j < c.tickets c.batch, G.rv e = .num j →
      c.tickets c.batch ≤ AluOp.apply (.add 32) [j,c.grid] →
      j + c.grid + 1 ≤ 296 → ∀ y ∈ A, G.co e y → cta e ≠ cta y) :
    A.card ≤ c.tickets c.batch ∧ Set.InjOn cta (↑A) ∧
    ∀ e ∈ A, G.rv e = .num (G.rank A e) ∧ G.rank A e < c.tickets c.batch := by
  let T := c.tickets c.batch
  have small : T ≤ 148 := H.tickets_le le_rfl
  have terminate {e : E} (he : e ∈ A)
      (prior : ∀ u ∈ A, G.co u e → ∃ j < T, G.rv u = .num j)
      (ok : ∃ j < T, G.rv e = .num j) :
      ∀ y ∈ A, G.co e y → cta e ≠ cta y := by
    obtain ⟨j,hj,eq⟩ := ok
    obtain ⟨last,size,-⟩ := H.no_next_ticket hj
    exact stop e he prior j hj eq (by rw [a_add,Nat.mod_eq_of_lt (by omega)]; exact last) size
  have bound (S : Finset E) (sub : S ⊆ A)
      (ended : ∀ e ∈ S, ∀ y ∈ S, G.co e y → cta e ≠ cta y) :
      S.card ≤ T ∧ Set.InjOn cta (↑S) := by
    have inj : Set.InjOn cta (↑S) := by
      intro e he y hy eq
      by_contra ne
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil fp count.ne
      rcases h.wf.co_total e y (count.rmw _ (sub he)).2.1 (count.rmw _ (sub hy)).2.1
        ⟨l,(count.mem_fp (sub he)).2 hl,(count.mem_fp (sub hy)).2 hl⟩ ne with co | co
      · exact ended _ he _ hy co eq
      · exact ended _ hy _ he co eq.symm
    have maps : ∀ e ∈ S, cta e ∈ Finset.range T :=
      fun _ he => Finset.mem_range.mpr (live _ (sub he))
    exact ⟨by simpa using Finset.card_le_card_of_injOn cta maps inj,inj⟩
  let P := fun (S : Finset E) (v : Val) =>
    v = .num S.card ∧ S.card ≤ T ∧ ∀ e ∈ S, ∃ j < T, G.rv e = .num j
  have step (e : E) (he : e ∈ A) (old : P (A.filter (G.co · e)) (G.rv e)) :
      P (insert e (A.filter (G.co · e))) (G.wv e) ∧ G.rank A e < T := by
    let S := A.filter (G.co · e)
    have fresh : e ∉ S := fun mem => h.wf.co_irrefl e (Finset.mem_filter.mp mem).2
    have sub : insert e S ⊆ A := Finset.insert_subset he (Finset.filter_subset _ _)
    have size : (insert e S).card ≤ T := by
      refine (bound _ sub ?_).1
      intro x hx y hy xy
      rcases Finset.mem_insert.mp hx with rfl | earlier
      · rcases Finset.mem_insert.mp hy with rfl | old'
        · exact (h.wf.co_irrefl _ xy).elim
        · exact (h.co_cycle xy (Finset.mem_filter.mp old').2).elim
      · obtain ⟨hxA,xe⟩ := Finset.mem_filter.mp earlier
        refine terminate hxA ?_ (old.2.2 _ earlier) y (sub hy) xy
        intro u hu before
        obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil fp count.ne
        exact old.2.2 _ (Finset.mem_filter.mpr ⟨hu,h.wf.co_trans u x e before xe
          ⟨l,(count.mem_fp hu).2 hl,(count.mem_fp he).2 hl⟩⟩)
    rw [Finset.card_insert_of_notMem fresh] at size
    have val : G.rv e = .num S.card := old.1
    refine ⟨⟨?_,?_,?_⟩,size⟩
    · rw [inc e he _ val,Finset.card_insert_of_notMem fresh,Nat.mod_eq_of_lt (by omega)]
    · rw [Finset.card_insert_of_notMem fresh]
      exact size
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | mem
      · exact ⟨S.card,size,val⟩
      · exact old.2.2 x mem
  have all := CountedOver.count h count (P := P)
    (fun S _ hv => ⟨_,hv.1,by have := hv.2.1; rw [width]; omega⟩)
    (fun e he src => ⟨base _ he src,Nat.zero_le _,by simp⟩)
    (fun e he prev => (step e he prev).1)
  have old (e : E) (he : e ∈ A) : G.rv e = .num (G.rank A e) ∧ G.rank A e < T :=
    ⟨(all e he).1,(step e he (all e he)).2⟩
  have total := bound A (by exact fun _ h => h) fun e he =>
    terminate he (fun _ hu _ => ⟨_,(old _ hu).2,(old _ hu).1⟩) ⟨_,(old _ he).2,(old _ he).1⟩
  exact ⟨total.1,total.2,old⟩

set_option maxHeartbeats 800000 in
/-- P69 is the base seen by the first increment. Every subsequent
increment is a GPU atomic on the same four bytes. The event premises
allow an arbitrary initial value of the bytes before prepare. -/
theorem Host.counter {z : E} {raw : List I.Loc} (H : Host c p f a) (h : G.Admitted)
    (len : fp.length = 4) (bits : ∀ l ∈ fp, (G.space l).bits = 8)
    (mapped : raw.map I.byte = fp)
    (prepare : G.Writes z ∧ ¬G.IsInit z ∧ G.fp z = fp ∧ G.wv z = .num 0)
    (stream : ∀ e ∈ A, z ≠ e ∧ G.Cause z e)
    (only : ∀ w l, G.Writes w → l ∈ fp → G.In w l → G.IsInit w ∨ w = z ∨ w ∈ A)
    (events : ∀ e ∈ A, ∃ t r k v, G.ev e = .own t r k (.acc ⟨raw,
      .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩))
    (device : ∀ e ∈ A, ∀ y ∈ A, G.deviceOf e = G.deviceOf y)
    (cta : E → Nat) (live : ∀ e ∈ A, cta e < c.tickets c.batch)
    (stop : ∀ e ∈ A, (∀ u ∈ A, G.co u e → ∃ j < c.tickets c.batch, G.rv u = .num j) →
      ∀ j < c.tickets c.batch, G.rv e = .num j →
      c.tickets c.batch ≤ AluOp.apply (.add 32) [j,c.grid] →
      j + c.grid + 1 ≤ 296 → ∀ y ∈ A, G.co e y → cta e ≠ cta y) :
    A.card ≤ c.tickets c.batch ∧ Set.InjOn cta (↑A) ∧
    ∀ e ∈ A, G.rv e = .num (G.rank A e) ∧ G.rank A e < c.tickets c.batch := by
  obtain ⟨wz,iz,fz,vz⟩ := prepare
  have rmw (e : E) (he : e ∈ A) : G.Reads e ∧ G.Writes e ∧ G.fp e = fp ∧ ¬G.IsInit e := by
    obtain ⟨t,r,k,v,ev⟩ := events _ he
    exact ⟨by simp [Exec.Reads,acc?,ev,Op.reads],by simp [Exec.Writes,acc?,ev,Op.writes],
      (fp_own ev).trans mapped,not_init_own ev⟩
  have count : G.CountedOver fp A := by
    refine ⟨(by intro eq; rw [eq] at len; cases len),?_,rmw,?_,⟨8,bits⟩⟩
    · intro w l hw hl hin
      rcases only w l hw hl hin with early | rfl | mem
      · refine .inl fun e he => ?_
        obtain ⟨_,we,fe,ie⟩ := rmw _ he
        exact h.wf.co_init w e early we ⟨l,hin,by rw [Exec.In,fe]; exact hl⟩
          (fun eq => ie (eq ▸ early))
      · refine .inl fun e he => ?_
        obtain ⟨_,we,fe,_⟩ := rmw _ he
        exact h.co_of_cause wz we ⟨l,hin,by rw [Exec.In,fe]; exact hl⟩ (stream e he).1 (stream e he).2
      · exact .inr (.inl mem)
    · intro e he y hy
      obtain ⟨t,r,k,v,ev⟩ := events _ he
      obtain ⟨t',r',k',v',ev'⟩ := events _ hy
      exact .inl (.of_acc ev ev' (.inr
        ⟨by simp [ScopeIncludes,scope?,acc?,ev,Op.scope?,Op.mapR,device _ he _ hy],
         by simp [ScopeIncludes,scope?,acc?,ev',Op.scope?,Op.mapR,device _ he _ hy]⟩))
  refine H.counter_ranks h count (by rw [width_sum bits,len]) ?_ ?_ cta live stop
  · intro e he src
    obtain ⟨re,_,fe,_⟩ := rmw _ he
    refine Eq.trans (h.rv_eq (w := z) re ?_ (fz.trans fe.symm)
      (.inr ⟨_,8,vz,fe.symm ▸ bits,Nat.two_pow_pos _⟩)) vz
    intro l hl
    obtain ⟨w,rf⟩ := h.wf.rf_total e l re hl
    have part := (count.mem_fp he).1 hl
    have atz : G.In z l := by rw [Exec.In,fz]; exact part
    obtain ⟨ww,_,wl,_⟩ := h.wf.rf_wf w l e rf
    rcases only w l ww part wl with early | rfl | mem
    · exact (h.no_read_init rf early wz atz iz (stream e he).1 (stream e he).2).elim
    · exact rf
    · exact (src l w rf mem).elim
  · intro e he n hn
    obtain ⟨t,r,k,v,ev⟩ := events _ he
    have hv : v = .num n := by simpa [Exec.rv,acc?,ev,Op.rv?] using hn
    subst v
    have add : (Upd.atom (.alu (.add 32)) [1] 4).eval (.num n) = some (.num ((n+1)%2^32)) := by
      simp only [Upd.eval,AtomOp.apply,AluOp.apply,Option.some.injEq,Val.num.injEq]
      omega
    simp [Exec.wv,acc?,ev,add]

end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Host.counter
