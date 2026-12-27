import Kernels.GatedDelta.OutputFeed
import Kernels.GatedDelta.LoaderChunk

/-! # One chunk's gates and βs, in each of the text's five copies -/

namespace Lachesis.GatedDelta.Output
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {q : Tree}

/-- The first line of each copy, and what it finds besides the rings. -/
def enter : Fin 5 → Nat := fun c => [6551,6712,6904,7081,7283][c.val]
def finds (t : Thread k) (c : Fin 5) (a N hd j y : Nat) : Regs :=
  match c with
  | 0 => [(7412,a+ln t),(7409,AluOp.apply (.add 64) [Arr.gate.addr k,AluOp.apply (.mulWide 32 true) [hd,4]])]
  | 1 => leaves t 0 a N j y | 2 => [] | 3 => leaves t 2 a N j y | 4 => counts t a N (j-4) y

/-- The first row's number times 32, as the βs' address has it. -/
def rowAt (c : Fin 5) (a j : Nat) : Nat :=
  match c with
  | 0 => AluOp.apply (.cvt 64 32 true) [AluOp.apply (.shl 32) [a,5]]
  | 4 => AluOp.apply (.cvt 64 32 true) [AluOp.apply (.add 32) [32*(a+64*(j-4)),8192]]
  | c => AluOp.apply (.mulWide 32 true) [AluOp.apply (.add 32) [a,64*c],32]

def betaAt (k : KLaunch) (t : Thread k) (c : Fin 5) (a hd j : Nat) : Nat :=
  address (Arr.beta.addr k) (AluOp.apply (.add 32) [AluOp.apply (.shl 32) [hd/2,1],hd%2]) (rowAt c a j)
    (AluOp.apply (.and 32) [AluOp.apply .mov [t.2.val],31])

theorem flagged (t : Thread k) (x : Nat) (hx : x < 32) :
    AluOp.apply (.setp .gt 32 false) [AluOp.apply (.and 32) [AluOp.apply .mov [t.2.val],31],x] = ind (x < ln t) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  rw [lane,a_gtu,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem flagged_zero (t : Thread k) :
    AluOp.apply (.setp .eq 32 false) [AluOp.apply (.and 32) [AluOp.apply .mov [t.2.val],31],0] = ind (ln t = 0) := by
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  rw [lane,a_eq,Nat.mod_eq_of_lt (by omega)]; rfl

theorem below {R R' last : Nat} (e : R = R') (lt : R' < 2^31) (hl : last < 2^31) :
    AluOp.apply (.setp .lt 32 true) [R,last] = ind (R' < last) := by
  rw [e,a_lts,signed_nat lt,signed_nat hl]; norm_cast

theorem second {β A : Nat} (h : ofInt 64 ((β : Int)+(128*32 : Nat)) = A) : ofInt 64 ((AluOp.apply (.add 64) [β,4096] : Int)+0) = A := by
  rw [← h,Int.add_zero,a_add,← Nat.cast_add]; unfold ofInt; push_cast; omega

set_option maxHeartbeats 1600000 in
theorem fetched (h : Setup k d) (c : Fin 5) {i j z y : Nat} (hi : i < tasks k t.1) (hj : if c = 4 then 4 ≤ j else j = c.val)
    (hz : c = 1 ∨ c = 3 → 0 < z) (hjv : j ≤ (rows k (seqNo k t.1 i)+63)/64)
    (cont : ∀ m, Walk (env k d t) n (after c) m
      (rings (follow c) (z+1) ++ leaves t c (start k (seqNo k t.1 i)) ((rows k (seqNo k t.1 i)+127)/128) j y ++ during t i y) q) (m : Nat) :
    Walk (env k d t) (n+260) (enter c) m
      (rings c z ++ finds t c (start k (seqNo k t.1 i)) ((rows k (seqNo k t.1 i)+127)/128) (headNo k t.1 i) j y ++ during t i y)
      (fetch t (site c) i z (start k (seqNo k t.1 i)+64*j+ln t) (rowEnd k t.1 i) (headNo k t.1 i) q) := by
  have ht := h.ofText t
  have hs := h.seq_lt t.1.isLt hi
  have hh := head_lt k t.1 i
  have pos := h.rows_pos hs
  have hT : rowEnd k t.1 i ≤ T k := h.start_le hs
  have hT' := h.total_le
  have hv : (rows k (seqNo k t.1 i)+63)/64 = (rowEnd k t.1 i - start k (seqNo k t.1 i) + 63)/64 := rfl
  have ha : start k (seqNo k t.1 i) < rowEnd k t.1 i := by have := h.rows_end hs; unfold rowEnd; omega
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have five {q : Tree} {m : Nat}
      (go : Walk (env k d t) (n+240) (parts c).1 m (rings c z ++ (places t c (start k (seqNo k t.1 i)) j (rowEnd k t.1 i) ((rows k (seqNo k t.1 i)+63)/64) (headNo k t.1 i) ++ finds t c (start k (seqNo k t.1 i)) ((rows k (seqNo k t.1 i)+127)/128) (headNo k t.1 i) j y ++ during t i y)) q) :
      Walk (env k d t) (n+260) (enter c) m
        (rings c z ++ finds t c (start k (seqNo k t.1 i)) ((rows k (seqNo k t.1 i)+127)/128) (headNo k t.1 i) j y ++ during t i y) q := by
    fin_cases c
    all_goals simp only [Fin.reduceFinMk,Fin.isValue,Fin.reduceEq,↓reduceIte] at hj
    · subst hj; exact Go.mono (Go.sel (by keep) go) (by omega)
    · subst hj; exact Go.mono (Go.alu ht rfl rfl rfl rfl rfl (w := start k (seqNo k t.1 i)+64*1+ln t) (by rw [a_add]; omega) (Go.sel (by keep) go)) (by omega)
    · subst hj
      iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
      exact Go.mono (Go.alu ht rfl rfl rfl rfl rfl (w := start k (seqNo k t.1 i)+64*2+ln t) (by simp only [lane,a_add]; omega) (Go.sel (by keep) go)) (by omega)
    · subst hj; exact Go.mono (Go.alu ht rfl rfl rfl rfl rfl (w := start k (seqNo k t.1 i)+64*3+ln t) (by rw [a_add]; omega) (Go.sel (by keep) go)) (by omega)
    · exact Go.mono (Go.alu ht rfl rfl rfl rfl rfl (w := j) (by rw [a_add]; omega) (Go.sel (by keep) go)) (by omega)
  have row : Row (start k (seqNo k t.1 i)+64*j) (rowAt c (start k (seqNo k t.1 i)) j) := by
    fin_cases c
    all_goals simp only [Fin.reduceFinMk,Fin.isValue,Fin.reduceEq,↓reduceIte] at hj
    exacts [.first (by rw [hj]),.early (by rw [hj]),.early (by rw [hj]),.early (by rw [hj]),.late hj]
  have addr {v : Nat} (hr : start k (seqNo k t.1 i)+64*j+ln t+v < rowEnd k t.1 i) :=
    addressed h (x := .beta) (.inr rfl) (.inr rfl) row (lane t) hh (hr.trans_le hT)
  have last {w g g' : Nat} {L : Regs} {m : Nat} (h0 : bits w 0 32 = g) (h1 : bits w 32 32 = g')
      (saved : Keeps L ((gates c,w) :: (tests (seen c) (ln t) ++ (ready t c z (betaAt k t c (start k (seqNo k t.1 i)) (headNo k t.1 i) j) (start k (seqNo k t.1 i)+64*j+ln t) (rowEnd k t.1 i) ++
        leaves t c (start k (seqNo k t.1 i)) ((rows k (seqNo k t.1 i)+127)/128) j y ++ during t i y)))) :=
    Go.sel saved (summed h c (m := m) (n := n+60) h0 h1 (by fin_cases c <;> rfl) (by fin_cases c <;> keep) fun x x' v v' m =>
      Go.sel (by fin_cases c <;> keep) (issued h c (x := x) (x' := x') (g := v) (g' := v') hT (addr (v := 0)) (fun lt => second (addr lt)) cont m))
  refine five (gated h c hj hh hT hv hjv ha ?_ ?_ (fun g g' w m h0 h1 => ?_) _)
  · fin_cases c <;> rfl
  · fin_cases c <;> keep
  fin_cases c
  all_goals simp only [Fin.reduceFinMk,Fin.isValue,Fin.reduceEq,↓reduceIte] at hj
  case «1» | «3» =>
    obtain ⟨z,rfl⟩ : ∃ y, z = y+1 := ⟨z-1,by have := hz (by decide); omega⟩
    repeat refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.mono (n := n+60+60) (last h0 h1 ⟨rfl,congrArg some (flagged_zero t),congrArg some (flagged t 1 (by decide)),congrArg some (flagged t 3 (by decide)),
        congrArg some (flagged t 7 (by decide)),congrArg some (flagged t 15 (by decide)),
        congrArg some (wrapped .gate rfl z).1,congrArg some (wrapped .gate rfl z).2,congrArg some (wrapped .beta rfl z).1,congrArg some (wrapped .beta rfl z).2,rfl,
        congrArg some (below ?_ (by omega) (by omega)),congrArg some (below ?_ (by omega) (by omega)),rfl,?_⟩) (by omega)
    · simp only [lane,a_add]; omega
    · simp only [lane,a_add]; omega
    · keep
  all_goals
    repeat refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.mono (n := n+60+60) (last h0 h1 ⟨rfl,congrArg some (flagged_zero t),congrArg some (flagged t 1 (by decide)),congrArg some (flagged t 3 (by decide)),
        congrArg some (flagged t 7 (by decide)),congrArg some (flagged t 15 (by decide)),rfl,rfl,rfl,rfl,rfl,
        congrArg some (below ?_ (by omega) (by omega)),congrArg some (below ?_ (by omega) (by omega)),rfl,?_⟩) (by omega)
    · simp only [lane,a_add]; omega
    · simp only [lane,a_add]; omega
    · first
      | (repeat' first | exact True.intro | refine And.intro rfl ?_); done
      | refine ⟨congrArg some (show _ = start k (seqNo k t.1 i)+ln t by simp only [lane,a_add]; omega),?_⟩; keep

end Lachesis.GatedDelta.Output
