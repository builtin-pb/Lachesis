import Kernels.FA4SplitContext.PrepareBarAnswer
import Kernels.FA4SplitContext.PrepareHealth

/-! # Eleven meeting numbers and two barrier phases

Every lane executes the same sequence of synchronization instructions.
The two barrier numbers in that sequence, 2 and 10, determine the
ordinals at barrier zero, including where a stall cut interrupts one. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {m n i j k : Nat} {x : Entry Location} {es : List (Entry Location)}
  {v : Told} {z : State}

theorem Script.lookup (q : Script H t n i es) (hi : i ≤ m) (hn : m < n) :
    ∃ j x, es[j]? = some x ∧ i + meetings (es.take j) = m ∧ x.meets = 1 := by
  induction q with
  | nil => omega
  | @step i x es role rest ih =>
    have one := role.one
    by_cases enough : i+x.meets ≤ m
    · obtain ⟨j,y,hj,he,one⟩ := ih enough
      refine ⟨j+1,y,hj,?_,one⟩
      simpa [meetings,Nat.add_assoc] using he
    exact ⟨0,x,rfl,by change i+0=m; omega,by omega⟩

theorem site_order : ∀ m < 11, ∀ n < 11, m < n → site m < site n := by decide +kernel

theorem Role.pc (role : Role H t m x) (one : x.meets = 1) : x.pc = site m := by
  cases role with
  | plain zero => omega
  | shfl eq | bar eq => rw [eq]; rfl

theorem named_offer (H : History c S p f a) (ht : t.1.val = 0) (small : m < 11) :
    ∃ j x, (trace t c p)[j]? = some x ∧ meetings ((trace t c p).take j) = m ∧
      Role H t m x ∧ x.meets = 1 ∧ x.pc = site m := by
  obtain ⟨j,x,hx,e,one⟩ := (plan H ht).lookup (Nat.zero_le _) small
  have role := (plan H ht).locate hx
  rw [e] at role
  exact ⟨j,x,hx,(Nat.zero_add _).symm.trans e,role,one,role.pc one⟩

theorem at_sync (hx : x ∈ trace t c p) (pc : x.pc = site m) (bar : m=2 ∨ m=10) :
    x = barrier (S.prog.env t) (site m) := by
  have hb : barrier (S.prog.env t) (site m) ∈ trace t c p := by
    rcases bar with rfl|rfl <;> simp [site,trace,afterParams,throughIndex,fromQ,fromK,results,ending]
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
  rcases lt_trichotomy i j with h|rfl|h
  · have bad : x.pc < site m := (pc_lt (pc_order ..) hi hj).mp h
    omega
  · exact Option.some.inj (hi.symm.trans hj)
  · have bad : site m < x.pc := (pc_lt (pc_order ..) hj hi).mp h
    omega

theorem ordinal (F : Frame H) (ht : t.1.val = 0) (hm : m < 11)
    (rec : (H.runs t)[i]? = some (Dispatch.barrier (S:=S) t m (site m) v))
    (post : H.Posted t i 0) :
    (m = 2 ∧ H.barIndex t i = 0) ∨ (m = 10 ∧ H.barIndex t i = 1) := by
  have sent : ownAt H.runs t i 0 0 =
      some (.meet ((S.prog.env t).meet full m) ⟨site m,0⟩ v.ins) := by
    rw [ownAt,rec]; rfl
  obtain ⟨e,ev⟩ := post sent
  have eq : (H.runs t)[i]? = some (Dispatch.Bar.arrival (S.prog.env t) (site m) m v) := rec
  obtain ⟨_,⟨P⟩⟩ := openPath H ht
  obtain ⟨x,n,mark,hx,shape⟩ := open_mark F ht P ev eq
  rcases (slot hx).arrival shape with rfl|rfl
  · have pc := at_barrier shape
    have id : m=2 := by interval_cases m <;> simp [site] at pc ⊢
    refine .inl ⟨id,?_⟩
    by_contra! ne
    obtain ⟨j,lt,⟨p',n,u,hj⟩,_⟩ := H.barIndex_before t (i:=i) (j:=0) (by omega)
    have offer : ownAt H.runs t j 0 0 =
        some (.meet ((S.prog.env t).meet full n) ⟨p',0⟩ u.ins) := by
      rw [ownAt,hj]; rfl
    obtain ⟨d,ed⟩ := H.earlier ev (.inl lt) offer
    rcases barrier_mark F ht P ed ⟨p',n,u,hj⟩ with h|h
    · have bad : 24 < 24 := (h.pc mark (open_order ..)).mp lt
      omega
    · have bad : 88 < 24 := (h.pc mark (open_order ..)).mp lt
      omega
  · have pc := at_barrier shape
    have id : m=10 := by interval_cases m <;> simp [site] at pc ⊢
    refine .inr ⟨id,?_⟩
    obtain ⟨j,lt,_,r,s,hr,hj,ok⟩ := mark.prior (open_order ..) (first_barrier ..)
      (by change 24 < 88; decide)
    have lower := H.barIndex_lt t (barrier_at H ht hr hj ok) lt
    by_contra! ne
    obtain ⟨q,lt',⟨p',n,u,hq⟩,ord⟩ := H.barIndex_before t (i:=i) (j:=1) (by omega)
    have offer : ownAt H.runs t q 0 0 =
        some (.meet ((S.prog.env t).meet full n) ⟨p',0⟩ u.ins) := by
      rw [ownAt,hq]; rfl
    obtain ⟨d,ed⟩ := H.earlier ev (.inl lt') offer
    have h := second_mark F ht P ed ⟨p',n,u,hq⟩ ord
    have bad : 88 < 88 := (h.pc mark (open_order ..)).mp lt'
    omega

end Lachesis.FA4SplitContext.Prepare
