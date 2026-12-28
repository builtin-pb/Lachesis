import Kernels.FA4SplitContext.PrepareReach
import Kernels.FA4SplitContext.StreamSource
import Kernels.FA4SplitContext.PrepareInput

/-! # Destinations regardless of prefix words

This classification includes the writes made by the two rendezvous
protocols. The three global addresses come from the arguments and
lane number alone. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n i j pc v : Nat} {x : Entry (Option Nat × Loc)} {z : State}
  {r : StepOut (Option Nat × Loc)} {fp : List (Option Nat × Loc)}
  {env : Env Reg (Option Nat × Loc)} {b : Nat}

inductive Destination (env : Env Reg (Option Nat × Loc)) (c : FA4SplitContext.Call)
    (p : Launched) (b : Nat) : List (Option Nat × Loc) → Prop where
  | localWord : Destination env c p b scratch
  | meet (m : Nat) : Destination env c p b [env.meet full m]
  | bar : Destination env c p b [env.bar 0]
  | counter (lead : b=0) : Destination env c p b (cells c p b .counter)
  | output (live : b<c.batch) (x : Buffer) (which : x=.blocks ∨ x=.counts) :
      Destination env c p b (cells c p b x)

def Destinations (env : Env Reg (Option Nat × Loc)) (c : FA4SplitContext.Call)
    (p : Launched) (b : Nat) (x : Entry (Option Nat × Loc)) : Prop :=
  ∀ m r, x.shape m r → ∀ a, Ev.acc a ∈ r.own.flatten → a.op.writes → Destination env c p b a.fp

private theorem Destinations.read : Destinations env c p b (Prepare.read pc fp v) := by
  rintro _ _ ⟨_,rfl⟩ a hit wr
  simp at hit
  subst a; contradiction

private theorem Destinations.pair {x y l r} : Destinations env c p b (twins pc l r x y) := by
  rintro _ _ ⟨_,_,rfl⟩ a hit wr
  simp at hit
  rcases hit with rfl|rfl <;> contradiction

private theorem Destinations.store (dest : Destination env c p b fp) :
    Destinations env c p b (write pc fp v) := by
  rintro _ _ rfl a hit wr
  simp at hit
  subst a; exact dest

private theorem Destinations.any (dest : Destination env c p b fp) :
    Destinations env c p b (anyStore pc fp) := by
  rintro m r ⟨v,h⟩
  exact Destinations.store (v:=v) (pc:=pc) dest m r h

private theorem Destinations.unknown :
    Destinations env c p b (Prepare.unknown pc fp) :=
  fun m r h => Destinations.read (env:=env) (c:=c) (p:=p) (b:=b) (v:=0) (pc:=pc) (fp:=fp) m r h

private theorem Destinations.total : Destinations env c p b (anyTotal scratch) := by
  rintro _ _ ⟨_,_,rfl⟩ a hit wr
  simp at hit
  subst a; exact .localWord

private theorem Destinations.offer {values} : Destinations env c p b (offered env pc v values) := by
  rintro _ _ ⟨s,u,_,_,h⟩ a hit wr
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv] at hit <;>
    rcases hit with rfl|rfl <;> exact .meet _

private theorem Destinations.send : Destinations env c p b (sending env pc) := by
  rintro m r ⟨v,h⟩
  exact Destinations.offer (c:=c) (p:=p) (b:=b) (v:=v) (pc:=pc) (values:=fun _ => 0) m r h

private theorem Destinations.sync : Destinations env c p b (barrier env pc) := by
  rintro _ _ ⟨s,u,_,_,h⟩ a hit wr
  rcases h with rfl|⟨rfl,_⟩ <;> simp [StepOut.fail,syncEvs,barEvs,meetEv] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · exact .meet _
  · exact .meet _
  · exact .bar
  · exact .bar

private theorem Destinations.exit : Destinations env c p b last := by
  rintro _ _ rfl a hit; simp at hit

private theorem Destinations.launch : Destinations env c p b handed := by
  rintro _ _ ⟨_,rfl⟩ a hit; simp at hit

private theorem dest_end (hx : x ∈ effects env c b (cells c p b) scratch) :
    Destinations env c p b x := by
  simp only [effects,List.mem_cons] at hx
  rcases hx with rfl|rfl|hx
  · exact .sync
  · exact .unknown
  split at hx
  next live =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact .any (.output live _ (.inl rfl))
    · exact .any (.output live _ (.inr rfl))
    · exact .exit
  next =>
    cases List.mem_singleton.mp hx
    exact .exit

private theorem dest_body (hx : x ∈ freeQ env c b (cells c p b) scratch) :
    Destinations env c p b x := by
  simp only [freeQ,freeK,loose,List.mem_append,List.mem_cons] at hx
  rcases hx with h|rfl|h|rfl|rfl|rfl|rfl|rfl|rfl|h|h
  · unfold request at h
    split at h <;> simp at h
    subst x; exact .unknown
  · exact .send
  · unfold request at h
    split at h <;> simp at h
    subst x; exact .unknown
  · exact .send
  · exact .send
  · exact .send
  · exact .send
  · exact .send
  · exact .send
  · unfold modified at h
    split at h <;> simp at h
    subst x; exact .total
  · exact dest_end h

set_option maxHeartbeats 900000 in
theorem destinations (hx : x ∈ openTrace t c p) :
    Destinations (S.prog.env t) c p (tid t) x := by
  simp only [openTrace,throughIndex,List.mem_append,List.mem_cons] at hx
  rcases hx with h|rfl|rfl|rfl|h|rfl|h|h
  · simp only [params,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact .read | exact .pair
  · exact .offer
  · exact .launch
  · exact .offer
  · unfold zeros at h
    split at h <;> simp at h
    subst x; exact .store .localWord
  · exact .sync
  · unfold zeros at h
    split at h <;> simp at h
    next lead => subst x; exact .store (.counter lead)
  · exact dest_body h

theorem destination (F : Frame H) (ht : t.1.val = 0)
    {e : H.E} {q k a} (ev : H.X.ev e = .own t q k (.acc a)) (wr : H.X.Writes e) :
    Destination (S.prog.env t) c p (tid t) a.fp := by
  obtain ⟨i,j,rfl,hr⟩ := H.own ev
  obtain ⟨r,at_,hit⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨m,x,hx',shape⟩ := reaches F ht ev at_
  refine destinations hx' m r shape _ (List.mem_flatten.mpr
    ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hx⟩) ?_
  simpa [Writes,acc?,ev,Warp.writes_mapR] using wr

end Lachesis.FA4SplitContext.Prepare
