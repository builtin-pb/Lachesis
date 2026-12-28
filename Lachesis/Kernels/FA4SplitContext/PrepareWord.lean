import Kernels.FA4SplitContext.PrepareDelivery
import Kernels.FA4SplitContext.PrepareOwner

/-! # The unique prepare writer of a word

Any one byte locates the issuing lane. The increasing program
counters distinguish occurrences even in incomplete histories. The
converse, existence, needs only an exit from the responsible lane. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w d : H.E} {x : Buffer} {b : Nat}
  {l m : Loc}

def Ended (H : History c S p f a) : Prop :=
  ∀ t : S.Thread, t.1.val = 0 → ∃ q k e, H.X.ev e = .own t q k .exit

def Private (H : History c S p f a) (x : Buffer) (b : Nat) : Prop :=
  ∀ w l, H.X.Writes w → ¬H.X.IsInit w → H.X.In w (none,l) →
    l ∈ arrayBytes c p.ℓ x (4*b) 4 → (H.X.ctaOf w).1 = 0

theorem unique (F : Frame H) (size : 4*b+4 ≤ c.bytes x)
    (hl : l ∈ arrayBytes c p.ℓ x (4*b) 4) (hm : m ∈ arrayBytes c p.ℓ x (4*b) 4)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (none,l))
    (cta : (H.X.ctaOf w).1 = 0)
    (wr' : H.X.Writes d) (ni' : ¬H.X.IsInit d) (hit' : H.X.In d (none,m))
    (cta' : (H.X.ctaOf d).1 = 0) : w = d := by
  obtain ⟨t,who,launch⟩ := H.by_thread ni
  obtain ⟨u,who',launch'⟩ := H.by_thread ni'
  have ht := launch.symm.trans cta
  have hu := launch'.symm.trans cta'
  obtain ⟨z,⟨P⟩⟩ := path H ht
  obtain ⟨_,⟨Q⟩⟩ := path H hu
  obtain ⟨lane,i,mark,ev,hr⟩ := on_word F ht who wr hit P size hl
  have same := (on_word F hu who' wr' hit' Q size hm).1
  obtain rfl := single H ht hu (lane.trans same.symm)
  obtain ⟨_,j,mark',ev',_⟩ := on_word F ht who' wr' hit' P size hm
  have eq : i=j := by
    have a := (mark.pc mark' (pc_order ..)).mp
    have b := (mark'.pc mark (pc_order ..)).mp
    exact Nat.le_antisymm (le_of_not_gt fun h => Nat.lt_irrefl _ (b h))
      (le_of_not_gt fun h => Nat.lt_irrefl _ (a h))
  subst j
  exact H.singleton hr ev ev'

theorem atLane (H : History c S p f a) (hb : b < 32) :
    ∃ t : S.Thread, t.1.val = 0 ∧ tid t = b := by
  let κ := firstIndex H
  have launch : S.launches[κ] = p := Option.some.inj (calc
    some S.launches[κ] = S.launches[κ.val]? := (List.getElem?_eq_getElem κ.isLt).symm
    _ = some p := by change S.launches[0]? = _; rw [H.launches]; rfl)
  have ca : 0 < S.launches[κ].ℓ.nctas := by
    rw [launch,KLaunch.nctas,H.contract.prepare.1]; decide
  have tb : b < S.launches[κ].ℓ.nthreads := by
    rw [launch,KLaunch.nthreads,H.contract.prepare.2.1]; exact hb
  exact ⟨⟨κ,⟨0,ca⟩,⟨b,tb⟩⟩,rfl,rfl⟩

theorem after_exit (F : Frame H) (ht : t.1.val = 0)
    (ex : ∃ q k e, H.X.ev e = .own t q k .exit) :
    H.Present t ∧ Nonempty (Along 0 (trace t c p) (H.runs t)) := by
  obtain ⟨_,_,_,ev⟩ := ex
  obtain ⟨pres,exit⟩ := H.exit_last ev
  obtain ⟨z,⟨P⟩⟩ := path H ht
  obtain ⟨_,run,_⟩ := issued F P ht (inputs F) pres
  exact ⟨pres,complete F ht (inputs F) pres run (exit run.issues)⟩

theorem wrote (F : Frame H) (ended : Ended H)
    (dest : x=.counter ∧ b=0 ∨ (x=.blocks ∨ x=.counts) ∧ b<c.batch) :
    ∃ (w : H.E) (t : S.Thread) (i : Nat), t.1.val = 0 ∧ tid t = b ∧
      H.X.ev w = .own t (t,i) 0 (.acc ⟨cells c p b x,.write .weak (payload c b x % 2^32)⟩) := by
  have bound := H.contract.batch_le
  obtain ⟨t,ht,eq⟩ := atLane H (show b < 32 by rcases dest with ⟨_,h⟩|⟨_,h⟩ <;> omega)
  obtain ⟨pres,⟨A⟩⟩ := after_exit F ht (ended t ht)
  have mem : write (target x) (cells c p b x) (payload c b x) ∈ trace t c p := by
    rcases dest with ⟨rfl,rfl⟩|⟨rfl|rfl,live⟩
    · simp [trace,eq,afterParams,throughIndex,zeros,target,payload]
    all_goals simp [trace,eq,afterParams,throughIndex,fromQ,fromK,results,ending,
      publication,live,target,payload]
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,hr,rfl,_⟩ := A.visit hj
  have act : ownAt H.runs t (A.pos j) 0 0 =
      some (.acc ⟨cells c p b x,.write .weak (payload c b x % 2^32)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨w,ev⟩ := pres act
  exact ⟨w,t,_,ht,eq,ev⟩

end Lachesis.FA4SplitContext.Prepare
