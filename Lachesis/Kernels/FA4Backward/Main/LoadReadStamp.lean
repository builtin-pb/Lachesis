import Kernels.FA4Backward.Main.LoadReadCircuit
import Kernels.FA4Backward.Main.ReductionSource

/-! # Identifying a barrier event within a loader instruction

The three execution shapes have distinct positions in their PTX
records. An arm or local release is a thread RMW, a completed copy
is unit zero's third access, and a multicast uses one unit per rank. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

variable {S : Launches} {H : History S} {t : S.Thread}
  {a o : H.E} {i j n k p c : Nat} {u : Upd} {v : Val} {w : Word}

inductive Stamp
  | localRmw
  | completion
  | commit (rank : Nat)

def Stamp.name (s : Stamp) (t : S.Thread) (n : Nat) : Name S.Thread Place :=
  match s with
  | .localRmw => .own t n 0 0
  | .completion => .unit t n 0 2
  | .commit r => .unit t n r 0

theorem Stamp.thread {s s' : Stamp} {t' : S.Thread}
    (eq : s.name t i = s'.name t' j) : t = t' ∧ i = j := by
  cases s <;> cases s' <;> simp [name] at eq <;> simp_all

def Stamp.here (s : Stamp) (H : History S) (a : H.E) (t : S.Thread) (n : Nat) :=
  ∀ name : H.E → Name S.Thread Place,
    (∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) →
    name a = s.name t n

inductive Effect (H : History S) (a : H.E) (t : S.Thread) (n : Nat)
    (w : Word) (u : Upd) : Prop
  | localRmw (v : Val) (ev : H.X.ev a = .own t (t,n) 0 (.acc ⟨w.bytes,
      .rmw (.strong (.relaxed,.release) .cta) u (some .ret) v⟩))
  | remote (c p : Nat) (ne : c ≠ block t) (place : w = .mb c p) (v : Val)
      (ev : H.X.ev a = .own t (t,n) 0 (.acc ⟨w.bytes,
        .rmw (.strong (.relaxed,.relaxed) .cluster) u (some .ret) v⟩))
  | unit (o : H.E) (x : AsyncOp) (v : Val) (own : H.X.ev o = .own t (t,n) 0 (.issue x))
      (ev : H.X.ev a = .unit o (.signal w.bytes u v))

theorem map_word (S : Launches) (w : Word) :
    w.bytes.map (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).byte = w.bytes := by
  cases w with
  | mb => exact Reduction.shared_map _ _ _ _
  | bar =>
    simp only [Word.bytes,List.map_cons,List.map_nil,List.cons.injEq,and_true]
    exact Launches.byte_own (fun _ _ => by simp)

theorem Effect.bytes (e : Effect H a t n w u) : H.X.fp a = w.bytes := by
  cases e with
  | localRmw _ ev => exact (fp_own ev).trans (map_word S w)
  | remote _ _ _ _ _ ev => exact (fp_own ev).trans (map_word S w)
  | unit _ _ _ _ ev => exact (fp_unit ev).trans (map_word S w)

theorem Effect.update (e : Effect H a t n w u) : Ring.Arrival H.X a u := by
  cases e with
  | localRmw v ev =>
    exact ⟨.thread,.cta,.release,some .ret,v,by rw [acc?,ev]; rfl,trivial⟩
  | remote _ _ _ _ v ev =>
    exact ⟨.thread,.cluster,.relaxed,some .ret,v,by rw [acc?,ev]; rfl,trivial⟩
  | unit _ _ v _ ev =>
    exact ⟨.unit,.cluster,.release,none,v,by rw [acc?,ev]; rfl,trivial⟩

theorem Effect.root (e : Effect H a t n w u) :
    ∃ o x, H.X.ev o = .own t (t,n) 0 x ∧ (a = o ∨ H.X.issueOf a = some o) := by
  cases e with
  | localRmw _ ev => exact ⟨_,_,ev,.inl rfl⟩
  | remote _ _ _ _ _ ev => exact ⟨_,_,ev,.inl rfl⟩
  | unit _ _ _ own ev => exact ⟨_,_,own,.inr (by rw [issueOf,ev])⟩

theorem Stamp.ownRmw {sc : Scope} {wr : Wr} {x : Told} {y}
    (hr : (H.runs t)[n]? = some (signalRecord w.bytes sc wr k x))
    (ev : H.X.ev a = .own t (t,n) 0 y) :
    Stamp.localRmw.here H a t n ∧ H.X.ev a = .own t (t,n) 0 (.acc ⟨w.bytes,
      .rmw (.strong (.relaxed,wr) sc) (.mb 1 k) (some .ret) (x.own 0)⟩) := by
  have raw (name : H.E → Name S.Thread Place)
      (named : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) :
      name a = Stamp.localRmw.name t n ∧
      y = .acc ⟨w.bytes,.rmw (.strong (.relaxed,wr) sc) (.mb 1 k)
        (some .ret) (x.own 0)⟩ := by
    obtain ⟨m,i,eq,no,hi⟩ := Prog.own_name named ev
    obtain rfl : m = n := (Prod.mk.inj eq).2.symm
    cases i with
    | zero =>
      rw [ownAt,hr] at hi
      exact ⟨no,(Option.some.inj hi).symm⟩
    | succ i => simp [ownAt,hr,signalRecord] at hi
  obtain ⟨name,_,_,named,_⟩ := H.graph
  rw [(raw name named).2] at ev
  exact ⟨fun f e => (raw f e).1,ev⟩

theorem Stamp.arm {x : Told} {y}
    (hr : (H.runs t)[n]? = some (signalRecord w.bytes .cta .release k x))
    (ev : H.X.ev a = .own t (t,n) 0 y) :
    Stamp.localRmw.here H a t n ∧ Effect H a t n w (.mb 1 k) := by
  obtain ⟨mark,atA⟩ := Stamp.ownRmw hr ev
  exact ⟨mark,.localRmw _ atA⟩

theorem Stamp.copy {ls ld lf : List Place} {x y : Val}
    (hr : (H.runs t)[n]? = some (tileRec ls ld w.bytes lf k x y))
    (own : H.X.ev o = .own t (t,n) 0 (.issue .bulkMb))
    (ev : H.X.ev a = .unit o (.signal w.bytes (.mb 0 (-k)) v)) :
    Stamp.completion.here H a t n := by
  intro name named
  obtain ⟨m,i,eq,no,hi⟩ := Prog.own_name named own
  obtain rfl : m = n := (Prod.mk.inj eq).2.symm
  obtain rfl : i = 0 := by
    cases i with
    | zero => rfl
    | succ i => simp [ownAt,hr,tileRec] at hi
  obtain ⟨t',n',i,j,r,b,pos,recEq,hit,iss,effect⟩ := Prog.unit_name named ev
  rw [no] at iss
  simp only [Name.own.injEq] at iss
  obtain ⟨rfl,rfl,_,rfl⟩ := iss
  rw [hr] at recEq
  obtain rfl := Option.some.inj recEq
  simp only [tileRec,List.getElem?_cons_zero,Option.bind_some,List.cons_append,List.nil_append] at hit
  rcases j with _|_|_|_|j
  · obtain rfl := Option.some.inj hit
    simp [Access.signal,Op.mapR] at effect
  · obtain rfl := Option.some.inj hit
    simp [Access.signal,Op.mapR] at effect
  · exact pos
  · by_cases e : lf.isEmpty = true
    · simp [e] at hit
    simp [e] at hit
    subst b
    simp [Access.signal,Op.mapR] at effect
  by_cases e : lf.isEmpty = true <;> simp [e] at hit

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Stamp.copy
