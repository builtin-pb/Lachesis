import Kernels.SparseAttention.GuideTransfer

/-! # The softmax warp's fixed calls up to each vote -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC Soft

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {m p pc i j a w c o : Nat} {q : Tree} {cs : List Call}
    {f g : Nat → Nat}

theorem Ready.remember {P : (Nat → Nat) → Prop} {next : (Nat → Nat) → Tree}
    (more : ∀ f, H.Ready t m p cs (next f)) :
    H.Ready t m p cs (Tree.remember P next) := by
  refine solo rfl ?_ (fun _ _ => trivial) (fun _ v => more v.num)
  intro x hx
  rw [hx.2.2.2.1]
  exact ⟨by simp,rfl,rfl⟩

theorem Ready.store {ls : List (List Loc)} {vs : List Nat}
    (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.store w ls vs q) := by
  refine record (fun u => ⟨?_,?_,?_⟩) more
  · simp
  · generalize ls.zip vs = zs
    rcases zs with _|⟨⟨_,_⟩,_|_⟩ <;> rfl
  · simp [StepOut.fails,List.any_map]

theorem Ready.read4 {next : Told → Pick → Tree}
    (more : ∀ u v, H.Ready t m p cs (next u v)) :
    H.Ready t m p cs (.ask (Tree.read [smBytesAt c o 4] (fun _ _ => True)) next) := by
  refine solo rfl ?_ (fun _ _ => trivial) more
  intro x hx
  rw [hx.2.2.2]
  refine ⟨by simp,?_,rfl⟩
  change (smBytesAt c o 4 == smBytesAt t.1 230688 16) = false
  rw [beq_eq_false_iff_ne]
  intro eq
  have := congrArg List.length eq
  simp [smBytesAt] at this

theorem Ready.softRead {next : Nat → Nat → Tree}
    (more : ∀ x y, H.Ready t m p cs (next x y)) :
    H.Ready t m p cs (Tree.softRead t j next) := by
  refine solo rfl ?_ (fun _ _ => trivial) (fun _ _ => more _ _)
  intro x hx
  rw [hx.2.2.2]
  exact ⟨by simp,rfl,rfl⟩

theorem Ready.softAdd {next : (Nat → Nat) → Tree}
    (more : ∀ score, H.Ready t m p cs (next score)) :
    H.Ready t m p cs (Tree.softAdd t a f next) := by
  unfold Tree.softAdd
  iterate 8 refine softRead fun _ _ => ?_
  exact remember fun score => (more score).arrive

theorem Ready.softStore (more : H.Ready t (m+1) p cs q) :
    H.Ready t m p (.fixed 415 (sync (wp t)).id.val::cs) (Tree.softStore t f q) := by
  unfold Tree.softStore
  generalize List.range 8 = js
  induction js with
  | nil => exact bar more
  | cons j js ih => exact store ih

def scoreCalls (w : Nat) : List Call :=
  let a := if w < 2 then 196 else 201
  [.fixed 179 (sync w).id.val,
   .fixed a (tmemAt (2097152*w+400) 0 0),
   .fixed (a+2) (tmemAt (2097152*w+432) 0 0),
   .fixed 220 0,.fixed 415 (sync w).id.val]

theorem Ready.exchange {next : (Nat → Nat) → Tree}
    (more : ∀ score, H.Ready t (m+5) p cs (next score)) :
    H.Ready t m p (scoreCalls (wp t) ++ cs) (Tree.exchangeScores t i next) := by
  unfold Tree.exchangeScores Tree.softFetch Tree.scoreBlocks scoreCalls
  split
  all_goals
    refine bar (wait (wait (fence ?_)))
    refine transfer fun _ _ => ?_
    refine transfer fun _ _ => ?_
    refine tcWait (fence (arrive (read4 fun _ _ => ?_)))
    exact softStore (softAdd more)

theorem Ready.peak {next : Nat → Tree}
    (more : ∀ y, H.Ready t m p cs (next y)) :
    H.Ready t m p cs (Tree.softPeak t f next) :=
  .param (.remember (fun _ => .store (more _)))

theorem Ready.center {top old peak : Nat} {next : Nat → Nat → Nat → Bool → Tree}
    (more : ∀ x y a, H.Ready t (m+2) p cs (next x y a (H.ballot t.1 (wp t) (m+1)))) :
    H.Ready t m p (.fixed 517 Bar.all.id.val::⟨526,none⟩::cs) (Tree.softCenter t top old peak next) := by
  refine bar (read4 fun _ _ => remember fun _ => vote ?_)
  split
  · rename_i e
    rw [e] at more
    exact remember fun _ => more _ _ _
  · rename_i e
    rw [Bool.eq_false_iff.mpr e] at more
    exact more _ _ _

end Lachesis.SparseAttention.History
