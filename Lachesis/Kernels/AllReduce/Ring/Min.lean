import Kernels.AllReduce.Ring.Initial

/-! # The signed minimum always writes the empty marker -/

namespace Lachesis.AllReduce
open Front Exec

/-- An initial byte of global memory cannot supply a synchronization object. -/
theorem globalBytes.initial_plain {S : Launches} {runs} {E : Type} {X : Exec _ E}
    (graph : S.prog.ExecutesUpTo runs X) {m off n : Nat} {e l}
    (hl : l ∈ globalBytes m off n) (ini : X.IsInit e) (hit : X.In e l) :
    (X.wv e).obj = false := by
  obtain ⟨i,-,rfl⟩ := mem.mp hl
  obtain ⟨l,v,ev⟩ := ini
  rw [In, fp, ev] at hit
  obtain rfl : (none, Loc.heap m (off+i)) = l := List.mem_singleton.mp hit
  rw [wv, ev, graph.initial_value ev]
  simp only [Launches.prog]
  cases S.init m (off+i) <;> rfl

namespace Word

theorem signed_min {m : Nat} (marker : m % 2^32 = 2^31) (x : Nat) :
    (Upd.atom (.alu (.min 32 true)) [m] 4).eval (.num x) = some (.num (2^31)) := by
  have least (a : Nat) : (AluOp.min 32 true).apply [a,m] = 2^31 := by
    change (if decide (toInt 32 m < toInt 32 a) then m % 2^32 else a % 2^32) = 2^31
    split
    · exact marker
    rename_i rev
    simp only [decide_eq_true_eq, not_lt, toInt, marker] at rev
    split_ifs at rev <;> omega
  rw [Upd.eval, AtomOp.apply, least]
  rfl

variable {I : Ids} {E : Type} {X : Exec I E} {c : E} {m : Nat}

theorem clear_value (h : X.Admitted) {t q k raw sem ret v}
    (hc : X.ev c = .own t q k (.acc ⟨raw,.rmw sem (.atom (.alu (.min 32 true)) [m] 4) ret v⟩))
    (marker : m % 2^32 = 2^31)
    (plain : ∀ w l, X.rf w l c → (X.wv w).obj = false) :
    X.wv c = .num (2^31) := by
  have rd : X.Reads c := by rw [Exec.Reads,acc?,hc]; rfl
  obtain ⟨x,eq⟩ := (h.wf.rv_wf _ rd).number plain
  rw [rv,acc?,hc] at eq
  change v = .num x at eq
  subst v
  rw [wv,acc?,hc]
  change ((Upd.atom (.alu (.min 32 true)) [m] 4).eval (.num x)).getD (.num x) = _
  rw [signed_min marker]
  rfl

end Word
end Lachesis.AllReduce
