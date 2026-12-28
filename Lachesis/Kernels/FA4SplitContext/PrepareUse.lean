import Kernels.FA4SplitContext.PrepareGlobal

/-! # Every observable access of a prepare lane

This classification keeps the declared parameter, the array and
index, or the private word, together with the operation. At a
rendezvous cut it includes the offer regardless of its answer. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {w : H.E}
  {m i pc j : Nat} {x : Entry Location} {y : Ev Location} {r : StepOut Location}

inductive Touch (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) : Ev Location → Prop where
  | empty {y : Ev Location} (h : y.fp = []) (non : ∀ a, y ≠ .acc a) : Touch c p t y
  | arg (i o k v) (decl : scheduler.program.params[i]? = some (argVar scheduler.program i)) :
      Touch c p t (.acc ⟨paramBytes (S:=S) t.1 (argVar scheduler.program i) o k,.read .weak .ret v⟩)
  | input (x : Buffer) (v : Val) (which : x=.cuQ ∨ x=.cuK) (live : tid t ≤ c.batch) :
      Touch c p t (.acc ⟨cells c p (tid t) x,.read .weak .ret v⟩)
  | store (x : Buffer) (v : Nat)
      (live : x=.counter ∧ tid t=0 ∨ (x=.blocks ∨ x=.counts) ∧ tid t<c.batch) :
      Touch c p t (.acc ⟨cells c p (tid t) x,.write .weak v⟩)
  | localW : Touch c p t (.acc ⟨scratch,.write .weak 0⟩)
  | localA (v : Val) : Touch c p t (.acc ⟨scratch,increment c.work v⟩)
  | localR (v : Val) : Touch c p t (.acc ⟨scratch,.read .weak .ret v⟩)
  | warp {y : Ev Location} (m : Nat) (hit : y.fp = [(S.prog.env t).meet full m]) : Touch c p t y
  | bar {y : Ev Location} (hit : y.fp = [(S.prog.env t).bar 0]) : Touch c p t y

def Uses (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) (x : Entry Location) : Prop :=
  ∀ m r, x.shape m r → ∀ y ∈ r.own.flatten, Touch c p t y

private theorem Uses.arg {k o}
    (decl : scheduler.program.params[i]? = some (argVar scheduler.program i)) :
    Uses c p t (par t p pc i o k) := by
  rintro _ _ ⟨v,rfl⟩ y hy
  simp at hy
  subst y
  exact .arg _ _ _ _ decl

private theorem Uses.pair (decl : scheduler.program.params[i]? = some (argVar scheduler.program i)) :
    Uses c p t (pair t p pc i) := by
  rintro _ _ ⟨v,w,rfl⟩ y hy
  simp at hy
  rcases hy with rfl|rfl <;> exact .arg _ _ _ _ decl

private theorem Uses.input {b : Buffer} {g : Nat → Nat}
    (which : b=.cuQ ∨ b=.cuK) (mem : x ∈ fetch c (tid t) pc (cells c p (tid t) b) g) :
    Uses c p t x := by
  unfold fetch at mem
  split at mem <;> simp at mem
  next live =>
    subst x
    rintro _ _ ⟨v,rfl⟩ y hy
    simp at hy
    subst y
    exact .input _ _ which live

set_option maxHeartbeats 800000 in
private theorem Uses.shfl {values} : Uses c p t (exchange (S.prog.env t) pc values) := by
  rintro _ _ ⟨s,u,_,_,h⟩ y hy
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv] at hy <;>
    rcases hy with rfl|rfl|rfl|rfl <;> first | exact .empty rfl (by intro a h; cases h) | exact .warp _ rfl

set_option maxHeartbeats 800000 in
private theorem Uses.bar : Uses c p t (barrier (S.prog.env t) pc) := by
  rintro _ _ ⟨s,u,_,_,h⟩ y hy
  rcases h with rfl|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,barEvs] at hy <;>
    rcases hy with rfl|rfl|rfl|rfl|rfl <;>
    first | exact .empty rfl (by intro a h; cases h) | exact .warp _ rfl | exact .bar rfl

private theorem Uses.last : Uses c p t last := by
  rintro _ _ rfl y hy
  simp at hy
  subst y
  exact .empty rfl (by intro a h; cases h)

private theorem Uses.launch : Uses c p t handed := by
  rintro _ _ ⟨_,rfl⟩ y hy
  simp at hy
  subst y
  exact .empty rfl (by intro a h; cases h)

private theorem Uses.load : Uses c p t (read 89 scratch c.work) := by
  rintro _ _ ⟨_,rfl⟩ y hy
  simp at hy
  subst y
  exact .localR _

set_option maxHeartbeats 900000 in
theorem uses (hx : x ∈ trace t c p) : Uses c p t x := by
  rcases List.mem_append.mp hx with par | hx
  · simp only [params,List.mem_cons,List.not_mem_nil,or_false] at par
    rcases par with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact .arg rfl | exact .pair rfl
  simp only [afterParams,throughIndex,fromQ,fromK,results,rounds,ending,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h |
    (h|h|h|h|h) | h | h | h | h <;>
    try (subst x; first | exact .launch | exact .shfl | exact .bar | exact .load)
  · unfold zeros at h
    split at h <;> simp at h
    subst x
    rintro _ _ rfl y hy
    simp at hy
    subst y
    exact .localW
  · unfold zeros at h
    split at h <;> simp at h
    next lead =>
      subst x
      rintro _ _ rfl y hy
      simp at hy
      subst y
      exact .store _ _ (.inl ⟨rfl,lead⟩)
  · exact .input (.inl rfl) h
  · exact .input (.inr rfl) h
  · unfold increments at h
    split at h <;> simp at h
    subst x
    rintro _ _ ⟨_,rfl⟩ y hy
    simp at hy
    subst y
    exact .localA _
  · unfold publication at h
    split at h <;> simp at h
    next live =>
      rcases h with rfl|rfl|rfl
      · rintro _ _ rfl y hy
        simp at hy
        subst y
        exact .store _ _ (.inr ⟨.inl rfl,live⟩)
      · rintro _ _ rfl y hy
        simp at hy
        subst y
        exact .store _ _ (.inr ⟨.inr rfl,live⟩)
      · exact .last
    next => subst x; exact .last

theorem observed (F : Frame H) (ht : t.1.val = 0) {k}
    (ev : H.X.ev w = .own t (t,i) k y) : Touch c p t y := by
  obtain ⟨_,⟨P⟩⟩ := path H ht
  obtain ⟨_,j,eq,hit⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,m,_,hx,shape⟩ := mark P hr (by rintro rfl; simp at hs) (reaches_exact F ht P ev)
  exact uses hx m r shape y (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)

theorem observe (F : Frame H) (ht : t.1.val = 0) (who : H.X.thOf w = some t) :
    ∃ i k y, H.X.ev w = .own t (t,i) k y ∧ Touch c p t y := by
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at who
  | unit j d =>
    obtain ⟨u,n,r,v,hr,hu,issue⟩ := H.issuer ev
    obtain rfl : u = t := by simpa [thOf,ev,issue] using who
    exact (hu (record H ht hr).1).elim
  | own u q k e =>
    obtain rfl : u = t := by simpa [thOf,ev] using who
    obtain ⟨i,j,rfl,_⟩ := H.own ev
    exact ⟨_,_,_,rfl,observed F ht ev⟩

end Lachesis.FA4SplitContext.Prepare
