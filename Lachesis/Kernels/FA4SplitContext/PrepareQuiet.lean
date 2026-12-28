import Kernels.FA4SplitContext.PrepareGlobal

/-! # Where prepare can stop

Only an instruction issuing a warp rendezvous can block or refuse.
All other entries are ordinary nonblocking instructions. The two CTA
waits are stages of their instructions' warp rendezvous. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {pc j m n i : Nat} {x : Entry Location} {r : StepOut Location}
  {env : Env Reg Location} {l : List Location} {u v : Nat}

def Quiet (x : Entry Location) : Prop :=
  x.meets = 0 → ∀ m r, x.shape m r →
    (Ev.fail ∉ r.own.flatten ∧ ∀ a, Ev.acc a ∈ r.own.flatten → a.op.blocks = false)

private theorem Quiet.read : Quiet (read pc l v) := by
  rintro _ _ _ ⟨v,rfl⟩
  simp [Op.blocks]

private theorem Quiet.pair {k} : Quiet (twins pc l k u v) := by
  rintro _ _ _ ⟨v,w,rfl⟩
  refine ⟨by simp,?_⟩
  intro a h
  simp at h
  rcases h with rfl|rfl <;> rfl

private theorem Quiet.store : Quiet (write pc l v) := by
  rintro _ _ _ rfl
  simp [Op.blocks]

private theorem Quiet.total : Quiet (total l v) := by
  rintro _ _ _ ⟨v,rfl⟩
  simp [Op.blocks]

private theorem Quiet.shfl {g} : Quiet (exchange env pc g) := by
  intro h
  cases h

private theorem Quiet.sync : Quiet (barrier env pc) := by
  intro h
  cases h

private theorem Quiet.exit : Quiet last := by
  rintro _ _ _ rfl
  simp

private theorem Quiet.launch : Quiet handed := by
  rintro _ _ _ ⟨_,rfl⟩
  simp

private theorem Quiet.input {g} (mem : x ∈ fetch c i pc l g) : Quiet x := by
  unfold fetch at mem
  split at mem <;> simp at mem
  subst x
  exact .read

theorem quiet (hx : x ∈ trace t c p) : Quiet x := by
  rcases List.mem_append.mp hx with par | hx
  · simp only [params,List.mem_cons,List.not_mem_nil,or_false] at par
    rcases par with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact .read | exact .pair
  simp only [afterParams,throughIndex,fromQ,fromK,results,rounds,ending,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at hx
  rcases hx with h | h | h | h | h | h | h | h | h | h |
    (h|h|h|h|h) | h | h | h | h <;>
    try (subst x; first | exact .launch | exact .shfl | exact .sync | exact .read)
  · unfold zeros at h
    split at h <;> simp at h
    subst x; exact .store
  · unfold zeros at h
    split at h <;> simp at h
    subst x; exact .store
  · exact .input h
  · exact .input h
  · unfold increments at h
    split at h <;> simp at h
    subst x; exact .total
  · unfold publication at h
    split at h <;> simp at h
    · rcases h with rfl|rfl|rfl
      · exact .store
      · exact .store
      · exact .exit
    · subst x; exact .exit

theorem clean (hx : x ∈ trace t c p) (role : Role H t m x)
    (shape : x.shape m r) (reply : x.reply r) :
    Ev.fail ∉ r.own.flatten := by
  cases role with
  | plain zero => exact (quiet hx zero _ _ shape).1
  | shfl eq =>
    subst x
    obtain ⟨_,_,_,_,rfl⟩ := exchange_done shape reply
    simp [syncEvs,meetEv]
  | bar eq =>
    subst x
    obtain ⟨_,_,_,_,rfl⟩ := barrier_done shape reply
    simp [syncEvs,meetEv,barEvs]

end Lachesis.FA4SplitContext.Prepare
