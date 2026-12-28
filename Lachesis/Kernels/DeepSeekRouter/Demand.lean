import Kernels.DeepSeekRouter.Cells
import Kernels.DeepSeekRouter.Publication
import Kernels.DeepSeekRouter.Cluster.ScanValue
import Kernels.DeepSeekRouter.Cluster.ScanEvents

/-! # The responses needed to finish the tile walk

Choose the histogram, eight warp totals, and final base from one set
of counts. A scan instruction needs only the operand of the lane it
actually references. There are no conditions on the arithmetic of
the issuing lane or the record's position. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {k : KLaunch} {V : Values k} {r : Record}
    {m i p x c : Nat} {u : Told}

def Values.contents (V : Values k) : Region → Nat → Nat → Nat
  | .hist => V.hist
  | .offsets => V.base
  | .scan => fun _ i => V.scanValue (i*32+31) 5

def Values.peer (V : Values k) (t : S.Thread) (n : Nat) :=
  V.scanValue (warp t*32+(source .up (tid t) (2^n) 0).val) n

/-- Refine only ordinary shared reads and warp scan stages. -/
structure Demand (V : Values k) (t : S.Thread) (r : Record) : Prop extends Intake (S := S) t r where
  shared : ∀ (i : Nat) (a : Region) (c p : Nat) (v : Val), (r.own[0]?).bind (·[i]?) =
    some (Ev.acc ⟨a.word c p,.read .weak .ret v⟩) → v = .num (V.contents a c p)
  shot : ∀ n < 5, ∀ x u, r = exchange (S:=S) t (5+n) (1017+4*n) x
      (source .up (tid t) (2^n) 0) u →
    ∃ z, u.ins (source .up (tid t) (2^n) 0) = some z ∧ z.arg = V.peer t n

namespace Demand

theorem quiet (ok : Intake (S:=S) t r) (h : Named (S:=S) t m p x u r)
    (guard : m < 5 ∨ 10 ≤ m ∨ ∃ a, r.own[2]? = some [.acc a]) :
    Demand V t r := by
  refine ⟨ok,?_,?_⟩
  · intro i a c p v hit
    rw [h.stages.1,Option.bind_some] at hit
    rcases i with _|_|i
    · cases hit
    · cases (Access.mk.inj (Ev.acc.inj (Option.some.inj hit))).2
    · cases hit
  · intro n hn y b eq
    have hit := h.first
    rw [eq] at hit
    obtain ⟨loc,_⟩ := Ev.meet.inj (Option.some.inj (hit.symm.trans
      (exchange_named _ _ _ _ _ _).first))
    have e := (same_place loc).2.2
    rcases guard with less|more|⟨_,tail⟩
    · omega
    · omega
    rw [eq,exchange] at tail
    split at tail <;> cases tail

theorem barrier (t : S.Thread) (m p : Nat) (u : Told) :
    Demand V t (Dispatch.barrier (S := S) t m p u) :=
  quiet (Intake.bar _ _ _ _) (Named.barrier _ _ _ _) (.inr (.inr ⟨_,rfl⟩))

theorem release (t : S.Thread) (m p n : Nat) (u : Told) :
    Demand V t (arrive (S := S) t m p n u) :=
  quiet (Intake.release _ _ _ _ _) (release_named _ _ _ _ _) (.inr (.inr ⟨_,rfl⟩))

theorem acquire (t : S.Thread) (m p n : Nat) (u : Told) :
    Demand V t (wait (S := S) t m p n u) :=
  quiet (Intake.wait _ _ _ _ _) (wait_named _ _ _ _ _) (.inr (.inr ⟨_,rfl⟩))

theorem offer (V : Values k) (t : S.Thread) (n : Nat) (x : Nat) :
    Demand V t (Dispatch.ballot (S:=S) t (5+n) (1017+4*n) x (offers (1017+4*n) (V.peer t n))) := by
  have h := Named.ballot (S:=S) t (5+n) (1017+4*n) x (offers (1017+4*n) (V.peer t n))
  refine ⟨Intake.later h.first (by omega),?_,?_⟩
  · intro i a c p v hit
    rw [h.stages.1,Option.bind_some] at hit
    rcases i with _|_|i
    · cases hit
    · cases (Access.mk.inj (Ev.acc.inj (Option.some.inj hit))).2
    · cases hit
  intro j _ y b eq
  have hit := h.first
  rw [eq] at hit
  obtain ⟨loc,_,ins⟩ := Ev.meet.inj (Option.some.inj (hit.symm.trans
    (exchange_named _ _ _ _ _ _).first))
  obtain rfl := Nat.add_left_cancel (same_place loc).2.2
  rw [← ins]
  exact ⟨_,rfl,rfl⟩

variable {a : Region}

theorem one_value (h : Demand V t (Dispatch.oneRead (a.word c p) (.num x))) :
    x = V.contents a c p := Val.num.inj (h.shared 0 a c p _ rfl)

theorem one_good (V : Values k) (t : S.Thread) (a : Region) (c p : Nat) :
    Follows (S:=S) t.1 (Demand V t)
      (Dispatch.oneRead (a.word c p) (.num (V.contents a c p))) := by
  refine ⟨?_,?_,⟨?_,?_⟩,?_,?_⟩
  · intro j y o n v _ pos eq
    have eq' := (Access.mk.inj (Ev.acc.inj (List.cons.inj
      (List.cons.inj (StepOut.mk.inj eq).1).1).1)).1
    have e := congrArg (fun ls => ls[0]?) eq'
    cases n <;> simp [Region.word,Region.bytes,Region.byte,Dispatch.paramBytes] at e
  · intro _ _ _ eq; cases eq
  · intro _ _ _ _ _ _ _ _ eq
    simp [Dispatch.oneRead,pairRead] at eq
  · intro u eq; unfold exchange at eq; split at eq <;> cases eq
  · rintro (_|j) b d i v eq
    · obtain ⟨fp,val⟩ := Access.mk.inj (Ev.acc.inj (Option.some.inj eq))
      obtain ⟨rfl,rfl,rfl⟩ := Region.word_eq.mp fp
      exact (Op.read.inj val).2.2.symm
    cases eq
  · intro _ _ _ _ eq; unfold exchange at eq; split at eq <;> cases eq

theorem preferred {w : Word} (pr : w.preferred (Follows (S:=S) t.1 (Demand V t)) (a.word c p))
    (bound : V.contents a c p < 2^32) : w.value = V.contents a c p := by
  have ok := pr ⟨_,one_good V t a c p⟩
  have h := ok.2.2.shared 0 a c p w.read rfl
  rw [Word.value,h,Val.loaded,Nat.mod_eq_of_lt bound]

end Demand
end Lachesis.Router.Cluster
