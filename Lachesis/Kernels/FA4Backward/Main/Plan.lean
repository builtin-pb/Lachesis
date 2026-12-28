import Kernels.FA4Backward.Main.LoadReadReuse
import Kernels.FA4Backward.Main.PulseReuse
import Kernels.FA4Backward.Main.NamedWord

/-! # The combined protocol of the main launch

All events are in the domain. The three families of counters have
disjoint names, even for an update from the other block. -/

namespace Lachesis.Backward.Main
open Front Setup Exec

set_option maxHeartbeats 950000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {w : Word} {a q e : H.E} {i j k r c p : Nat} {b : BarId}

def plan (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) : Ring.Plan Word H.E where
  dom _ := True
  mode w := Word.mode w 0
  arr w i k a := Load.Arr D H pos w i k a ∨ Pulse.Arr D H pos w i k a ∨ Named.Arr D H pos w i k a
  wait w i q := Load.Wait D H pos w i q ∨ Pulse.Wait D H pos w i q ∨ Named.Wait D H pos w i q

namespace plan

theorem named_arr : (plan D H pos).arr (.bar c b) = Named.Arr D H pos (.bar c b) := by
  funext i k a
  apply propext
  refine ⟨?_,fun x => .inr (.inr x)⟩
  rintro (x|x|x)
  · obtain ⟨_,_,e,_⟩ := x.words; cases e
  · obtain ⟨_,_,e,_⟩ := x.words; cases e
  exact x

theorem named_wait : (plan D H pos).wait (.bar c b) = Named.Wait D H pos (.bar c b) := by
  funext i a
  apply propext
  refine ⟨?_,fun x => .inr (.inr x)⟩
  rintro (x|x|x)
  · obtain ⟨_,_,e,_⟩ := x.words; cases e
  · obtain ⟨_,_,e,_⟩ := x.words; cases e
  exact x

theorem distinct (x : p ∈ [0,8,16,24,32,40,48,56,304,312,320])
    (y : p ∈ Pulse.offsets) : False := by
  simp [Pulse.offsets] at x y
  omega

theorem load (hp : p ∈ [0,8,16,24,32,40,48,56,304,312,320])
    (h : (plan D H pos).arr (.mb c p) i k a) : Load.Arr D H pos (.mb c p) i k a := by
  rcases h with x|x|x
  · exact x
  · obtain ⟨_,_,e,g⟩ := x.words
    obtain ⟨rfl,rfl⟩ := Word.mb.inj e
    exact (distinct hp g).elim
  obtain ⟨_,_,e⟩ := x.words; cases e

theorem pulse (hp : p ∈ Pulse.offsets)
    (h : (plan D H pos).arr (.mb c p) i k a) : Pulse.Arr D H pos (.mb c p) i k a := by
  rcases h with x|x|x
  · obtain ⟨_,_,e,g⟩ := x.words
    obtain ⟨rfl,rfl⟩ := Word.mb.inj e
    exact (distinct g hp).elim
  · exact x
  obtain ⟨_,_,e⟩ := x.words; cases e

theorem bounds (h : (plan D H pos).arr w i k a) : k < (Word.mode w i).slots := by
  rcases h with x|x|x <;> exact x.bounds

theorem update (h : (plan D H pos).arr w i k a) :
    Ring.Arrival H.X a ((Word.mode w i).upd k) := by
  rcases h with x|x|x <;> exact x.update

theorem arr_bytes (h : (plan D H pos).arr w i k a) : H.X.fp a = w.bytes := by
  rcases h with x|x|x <;> exact x.bytes

theorem wait_bytes (h : (plan D H pos).wait w i q) : H.X.fp q = w.bytes := by
  rcases h with x|x|x <;> exact x.bytes

theorem unique (h : (plan D H pos).arr w i k a) (g : (plan D H pos).arr w i k e) :
    a = e := by
  rcases h with x|x|x
  · obtain ⟨_,_,rfl,hp⟩ := x.words; exact x.unique (load hp g)
  · obtain ⟨_,_,rfl,hp⟩ := x.words; exact x.unique (pulse hp g)
  obtain ⟨_,_,rfl⟩ := x.words
  rw [named_arr] at g
  exact x.unique g

variable (emb : ∀ ⦃t⦄, Active D t →
    (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))

include emb in
theorem seat (h : (plan D H pos).arr w i k a) (g : (plan D H pos).arr w j r a) :
    i = j ∧ k = r := by
  rcases h with x|x|x
  · obtain ⟨_,_,rfl,hp⟩ := x.words; exact x.seat (load hp g) emb
  · obtain ⟨_,_,rfl,hp⟩ := x.words; exact x.seat (pulse hp g) emb
  obtain ⟨_,_,rfl⟩ := x.words
  rw [named_arr] at g
  exact x.seat g emb

theorem unnamed : ((plan D H pos).mode (.mb c p)).named = false := by
  simp [plan,Bool.eq_false_iff,Word.named]

theorem test (h : (plan D H pos).wait w i q) : (plan D H pos).Check H.X w i q := by
  rcases h with x|x|x
  · obtain ⟨_,_,rfl,_⟩ := x.words; exact .inl ⟨unnamed,x.acquire.blocking⟩
  · obtain ⟨_,_,rfl,_⟩ := x.words; exact .inl ⟨unnamed,x.blocking⟩
  obtain ⟨_,_,rfl⟩ := x.words
  exact x.test (P:=plan D H pos) rfl named_arr

include emb in
theorem floor (h : (plan D H pos).wait w (i+2) q)
    (mn : ((plan D H pos).mode w).named = false) :
    ∃ e, (plan D H pos).wait w (i+1) e ∧ H.X.po e q := by
  rcases h with x|x|x
  · obtain ⟨e,he,o⟩ := x.floor emb
    exact ⟨e,.inl he,o⟩
  · obtain ⟨e,he,o⟩ := x.floor emb
    exact ⟨e,.inr (.inl he),o⟩
  obtain ⟨_,_,rfl⟩ := x.words
  exact Bool.noConfusion (show true = false from mn)

include emb in
theorem reuse (ok : H.Sound) (h : (plan D H pos).arr w (i+1) k a)
    (prev : (plan D H pos).Previous Word.mode H.X a) :
    ∃ q, (plan D H pos).wait w (i+1) q ∧ H.X.Before q a := by
  rcases h with x|x|x
  · exact x.reuse emb (fun ⦃_ _ _ _ _⦄ hp ha => load hp ha) (fun ⦃_ _ _⦄ h => .inl h) prev
  · exact x.reuse (fun ⦃_ _ _ _ _⦄ hp ha => pulse hp ha) (fun ⦃_ _ _⦄ h => .inr (.inl h))
      prev
  obtain ⟨q,hq,o⟩ := x.reuse emb ok
  exact ⟨q,.inr (.inr hq),o⟩

end plan
end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.plan.reuse
#print axioms Lachesis.Backward.Main.plan.seat
