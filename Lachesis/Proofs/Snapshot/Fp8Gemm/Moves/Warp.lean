import Proofs.Snapshot.Fp8Gemm.Moves.Pause
import Proofs.Snapshot.Fp8Gemm.Halt.Send
import Proofs.Snapshot.Shared.Project.Unmasked

/-! # A warp that has reached a line together

In a stalled cluster a warp is level at given records when each of its lanes has passed them after the same number of
warp meetings. A warp moves on from there through any stretch in which its lanes meet at the same number of lines and
are held by nothing but meetings. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {r : Fin 4} {w : Fin 8} {x : Actor}
  {lo hi : Nat} {p q : Fin 32 → Nat} {word : List Nat} {d : Client}
local notation "T" => place h u
local notation:max "X(" y ")" => View.run v (place h u y)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem straight : Stall.plainly program.body := by by_reduction

/-- Each lane of warp `w` of rank `r` has passed its record `q`, all at one count of meetings. -/
structure Level (f : Halt v u) (r : Fin 4) (w : Fin 8) (q : Fin 32 → Nat) : Prop where
  reached : ∀ l, q l ≤ f.stop ((r,w),l)
  same : ∀ l l', C.clock (T ((r,w),l)) (q l) = C.clock (T ((r,w),l')) (q l')

include f in
theorem counted (x : Actor) (i : Nat) : (X(x).st i).meets = C.clock (T x) i := by rw [f.actual]

theorem ticks (x : Actor) (i : Nat) : X(x).Ticks i (f.stop x) :=
  (f.cursor x).ticks (f.actual _) straight i

theorem mates {l : Fin 32} {t : Thread ℓ} (cta : t.1 = (T ((r,w),l)).1) (warp : t.2.val/32 = (T ((r,w),l)).2.val/32) :
    ∃ l', T ((r,w),l') = t := by
  obtain ⟨y,rfl⟩ := place_covers h (u := u) (t := t) (by unfold InCluster; rw [cta]; exact local_to h u _)
  have rank := congrArg (fun c : Fin ℓ.nctas => ℓ.clusters.rank c) cta
  simp only [place_rank] at rank
  rw [place_warp,place_warp] at warp
  obtain ⟨⟨r',w'⟩,l'⟩ := y
  obtain rfl : r' = r := Fin.ext rank
  obtain rfl : w' = w := Fin.ext warp
  exact ⟨l',rfl⟩

variable {f}

theorem Level.advance (here : Level f r w p) (path : ∀ l, X(((r,w),l)).Score (p l) (q l) word)
    (short : ∀ l, p l ≤ f.stop ((r,w),l) → f.stop ((r,w),l) < q l → C.Joining (T ((r,w),l)) (f.stop ((r,w),l))) :
    Level f r w q := by
  have all : ∀ l, q l ≤ f.stop ((r,w),l) := by
    refine Stall.advance (lane := fun l => T ((r,w),l)) (Halt.whole h) straight Halt.plain (fun l t => mates)
      (fun l => f.cursor _) v.run f.actual p q here.reached (fun l l' _ _ => here.same l l') path
      (fun l lt => .inl (short l (here.reached l) lt))
  refine ⟨all,fun l l' => ?_⟩
  have total (l) := (path l).finish ((all l).trans (f.cursor _).bound) (fun k lo hi => ticks f _ _ lo (hi.trans_le (all l)))
  have one := total l
  have two := total l'
  rw [counted f,counted f] at one two
  rw [one,two,here.same l l']

variable (f)

/-- In a region held by nothing but warp meetings and the lines `sites`. -/
theorem held {sites : List Nat} (ok : onlyAt lo hi sites program.body) (low : lo ≤ (X(x).st (f.stop x)).pc)
    (high : (X(x).st (f.stop x)).pc < hi) :
    C.Waiting (T x) (f.stop x) ∧ (C.Joining (T x) (f.stop x) ∨ (X(x).st (f.stop x)).pc ∈ sites) :=
  (f.cursor x).pause (f.actual _) (Halt.whole h) ok low high

theorem unmasked (d : Client) : Trace.unmaskedFor program.body (Job.work d).delay 372 := by
  cases d <;> by_reduction

/-- The warps of a role are level where their work starts. -/
theorem level_entry (role : ∀ l, View.assigned (T ((r,w),l)) d) : Level f r w fun l => v.entry (T ((r,w),l)) := by
  obtain ⟨win,winners⟩ := Warp.issued_winners v.issued v.met
  obtain ⟨_,_,m,z⟩ := Prologue.round v (win := win) winners (T ((r,w),0))
  have start (l) : ∃ p, Frontier X(((r,w),l)) p 372 (m+2) 2 := by
    apply z.allLeave
    · exact Fin.ext_iff.mp (Fin.ext rfl)
    rw [place_warp,place_warp]
  choose p front using start
  have reach (l) : p l ≤ f.stop ((r,w),l) := (f.published _).past (f.actual _) (front l) (f.cursor _)
  have live (l) := (f.cursor ((r,w),l)).live (f.actual _) (front l) Halt.first_part.1 (reach l)
  have base : Level f r w p := ⟨reach,fun l l' => by
    have one := ((front l).active (live l)).2.word
    have two := ((front l').active (live l')).2.word
    rw [counted f] at one two
    rw [one,two]⟩
  have same (l) : v.entry (T ((r,w),l)) = p l + (Job.work d).delay := by
    obtain ⟨q,g⟩ := (v.log (T ((r,w),l))).chose
    have ro := role l
    unfold View.assigned at ro
    rw [ro] at g
    have eq : p l = q := by
      rcases lt_trichotomy (p l) q with lt|eq|gt
      · exact ((g.head.inside (Nat.zero_le _) lt (live l).le).2.ne ((front l).active (live l)).1).elim
      · exact eq
      exact (((front l).before gt (by have := live l; omega)).ne (g.head.endAt (by have := live l; omega))).elim
    rw [eq]; exact g.index
  refine base.advance (word := []) (fun l => ?_) (fun l _ lt => (lt.not_ge (f.entered _)).elim)
  rw [same]
  exact Trace.Score.unmasked (unmasked d) (fun lt => ((front l).active lt).1)

end Lachesis.Gemm.Moves
