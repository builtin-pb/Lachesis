import Kernels.AllReduce.CountSet

/-! # A tally of the count, one round per call

In the one delicate case an increment has to precede the reset of its own call. Since the poll must already have seen all increments for this case of the induction, observation up to that poll and the path from it to the reset suffice. No order from the counter into unrelated addresses is used here. -/

namespace Lachesis.AllReduce.History.Counter
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {r j m n : Nat}
variable (B : H.Counter r) {x y p a z : H.E}

theorem read (h : B.tally.Reader () j x) :
    ((∃ b, B.inc j b x) ∨ B.poll j x) ∧ H.X.Reads x := by
  rcases h with ha | hp | h
  · obtain ⟨b,ha⟩ := B.mem_add.mp ha
    exact ⟨.inl ⟨b,ha⟩,(B.add_mem ha).1⟩
  · exact ⟨.inr hp,(B.poll_mem hp).1⟩
  · exact False.elim h

theorem use (h : B.tally.Use () n x) :
    B.tag (n/2) x ∧ ((n%2 = 0 ∧ B.tally.Reader () (n/2) x) ∨ (n%2 = 1 ∧ B.reset (n/2) x)) := by
  rcases h with ⟨i,eq,ha⟩ | ⟨i,eq,hz⟩ <;> rw [show n/2 = i by omega]
  · exact ⟨(B.read ha).1.imp_right Or.inl,.inl ⟨by omega,ha⟩⟩
  · exact ⟨.inr (.inr hz),.inr ⟨by omega,hz⟩⟩

theorem even (hx : B.tally.Use () n x) : n%2 = 0 ↔ H.X.Reads x := by
  rcases (B.use hx).2 with ⟨e,h⟩ | ⟨e,h⟩
  · exact iff_of_true e (B.read h).2
  · exact iff_of_false (by omega) (B.reset_mem h).2.1

theorem priors (hx : B.tally.Use () n x) :
    B.prior p x ↔ ∃ i, B.poll i p ∧ 2*i < n := by
  obtain ⟨h,hr⟩ := B.use hx
  constructor
  · rintro ⟨i,hp,hz | ⟨k,lt,hk⟩⟩
    · have hi := B.same_call h (.inr (.inr hz))
      have hn := mt (B.even hx).mp (B.reset_mem hz).2.1
      exact ⟨i,hp,by omega⟩
    · have hk := B.same_call h hk
      exact ⟨i,hp,by omega⟩
  · rintro ⟨i,hp,lt⟩
    refine ⟨i,hp,?_⟩
    rcases Nat.lt_or_ge i (n/2) with li | hi
    · exact .inr ⟨_,li,h⟩
    · obtain rfl : i = n/2 := by omega
      exact .inl (hr.resolve_left (by rintro ⟨e,_⟩; omega)).2

private theorem between (hx : B.tally.Use () n x) (hy : B.tally.Use () m y) (lt : n < m)
    (hh : B.tally.Heard B.full y) : H.X.Cause x y := by
  obtain ⟨tx,hr⟩ := B.use hx
  obtain ⟨ty,hz⟩ := B.use hy
  rcases Nat.lt_or_ge (n/2) (m/2) with earlier|ge
  · exact .inl (B.ordered tx ty earlier)
  obtain ⟨_,hr⟩ := hr.resolve_right (by rintro ⟨eq,_⟩; omega)
  obtain ⟨_,hz⟩ := hz.resolve_left (by rintro ⟨eq,_⟩; omega)
  rw [show n/2 = m/2 by omega] at hr
  rcases (B.read hr).1 with ⟨b,ha⟩ | hp
  · obtain ⟨p,hp⟩ := B.heard hz
    have told := hh () (m/2) p hp (show B.prior p y from ⟨_,hp,.inl hz⟩)
    have obs : H.X.Obs x p := .inr ⟨told.2 _ (B.mem_add.mpr ⟨b,ha⟩), B.strong (.inl ⟨b,ha⟩) (.inr hp)⟩
    exact .inr (.inl ⟨p,obs,B.poll_reset hp hz⟩)
  · exact .inl (B.poll_reset hp hz)

theorem good : B.tally.Good B.full where
  trans := fun x y => x.trans y
  irrefl := B.time_irrefl
  reads_from := fun h => .single (.inl ⟨_,h⟩)
  prior_time := fun h => .single (.inr h)
  ne _ := by intro h; exact List.cons_ne_nil _ _ h
  bits _ := ⟨8,globalBytes.eight H.graph⟩
  writes _ _ _ hl hw hin := (B.writes hl hw hin).imp_right (fun h => h.imp_left fun ⟨j,b,ha⟩ => ⟨j,B.mem_add.mpr ⟨b,ha⟩⟩)
  adds _ _ _ ha := by
    obtain ⟨b,h⟩ := B.mem_add.mp ha
    exact ⟨(B.add_mem h).2.1,(B.place (.inl ⟨b,h⟩)).fp,Reads.not_init (B.add_mem h).1,
      fun n hv => by rw [B.wrap]; exact B.add_value h hv⟩
  reads _ _ _ h := ⟨(B.read h).2,(B.place ((B.read h).1.imp_right Or.inl)).fp⟩
  atomic _ _ _ _ _ hx hy := .inl (B.strong (B.read hx).1 (B.read hy).1)
  wipes _ _ _ hz := by
    obtain ⟨hw,hr,hi,hv⟩ := B.reset_mem hz
    exact ⟨hw,hr,(B.place (.inr (.inr hz))).fp,hi,by rw [B.wrap]; exact hv⟩
  first _ _ h init := by
    have fp := (B.place ((B.read h).1.imp_right Or.inl)).fp
    rw [B.wrap]
    exact globalBytes.read_init (y := 0) H.graph H.ok (B.read h).2 fp
      (H.contract.turns.2.2.2 _ B.rank 8 0 rfl) (by decide) init
  waits _ _ _ h := (B.poll_mem (h.resolve_right id)).2.1
  tight _ _ _ hp _ _ sub _ hv := B.tight hp sub hv
  once _ _ _ _ hx hy := by
    have eq := B.same_call (B.use hx).1 (B.use hy).1
    have := (B.even hx).trans (B.even hy).symm
    omega
  order _ _ _ _ _ hx hy lt hh := by
    refine ⟨?_, .inl (B.between hx hy lt hh)⟩
    intro _ i p hp h
    obtain ⟨k,hp',le⟩ := (B.priors hx).mp h
    exact hh _ _ _ hp ((B.priors hy).mpr ⟨k,hp',le.trans lt⟩)
  next _ _ _ hx _ := .inl (B.prior_reset ((B.read hx).1.imp_right Or.inl) (Nat.lt_succ_self _))

end Lachesis.AllReduce.History.Counter
