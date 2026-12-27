import Kernels.GatedDelta.LoaderPeeled
import Kernels.GatedDelta.LoaderDrain
import Kernels.GatedDelta.ProductVote
import Kernels.GatedDelta.ProductTask

/-! # One chunk of the loader, in each of its five copies -/

namespace Lachesis.GatedDelta.Loader
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m j z a f v : Nat} {b : Regs} {q : Tree}

/-- The lines after the wait, up to the arrival of the elected lane. -/
def expectLines : Piece → Port → Nat
  | .single, .key => 7
  | _, _ => 5

def expectIn (p : Piece) (l : Port) (z : Nat) : Regs :=
  match p, l with
  | .single, .key => [(95,1024),(6461,z%4)]
  | _, _ => [((sites p l).expectReg-3,adr (8*(z%l.x.depth)))]

theorem expected (h : Setup k d) (p : Piece) (l : Port) (z : Nat)
    (low : b.all (fun y => y.1 < (sites p l).expectReg) = true) (src : Keeps b (expectIn p l z))
    (cont : ∀ m, Walk (env k d t) n ((sites p l).wait+4+expectLines p l) m b q) (m : Nat) :
    Walk (env k d t) (n+7) ((sites p l).wait+4) m b (expect t p l z q) := by
  have ht := h.ofText t
  have disp := arriveDisp l.x z
  have hm := Nat.mod_lt z l.x.depth_pos
  refine Walk.vote h (r := (sites p l).expectReg) (j := (sites p l).wait+4+expectLines p l)
    (by cases p <;> cases l <;> decide +kernel) low (fun _ => ?_) (fun _ => Go.mono (cont _) (by omega))
  have low' : (expectIn p l z ++ b).all (fun y => y.1 < (sites p l).expectReg) = true := by
    rw [List.all_append,low,Bool.and_true]; cases p <;> cases l <;> rfl
  refine focused (m' := m+1) src (cont _) fun cont => ?_
  by_cases single : p = .single ∧ l = .key
  · obtain ⟨rfl,rfl⟩ := single
    refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (slot (x := .key) z) ?_)
    refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
    exact Walk.arrive h (w := Channel.key.word false z) (tx := 16384) rfl rfl (.inl rfl) (congrArg some disp) rfl rfl hm rfl
      fun _ => dropHigh 4 _ cont low' rfl rfl
  · refine Go.mono (n := n+2) ?_ (by omega)
    cases p <;> cases l
    all_goals first
      | exact (single ⟨rfl,rfl⟩).elim
      | exact Go.alu ht rfl rfl rfl rfl rfl (a_mov _) (Walk.arrive h (w := Channel.word _ false z) (tx := 16384) rfl rfl (.inl rfl)
          (congrArg some disp) rfl rfl hm rfl fun _ => dropHigh 2 _ cont low' rfl rfl)

/-- The test before the first use of a map: its line, its register, a temporary and the next line. -/
def gate : Piece → Port → Nat × Nat × Nat × Nat
  | .first, .key => (5516,6567,6568,5519) | .first, .query => (5555,6567,7300,5557) | .first, .value => (5592,6567,6632,5595)
  | .last, .key => (5873,6859,6860,5876) | .last, .query => (5914,6859,7300,5916) | .last, .value => (5953,6859,6926,5956)
  | .single, .key => (5755,6766,7300,5757) | .single, .query => (5788,6766,7300,5790) | .single, .value => (5821,6766,6821,5824)
  | .pad, .key => (6004,6965,6966,6007) | .pad, .query => (6036,6965,7300,6038) | .pad, .value => (6069,6965,7019,6072)
  | .second, _ => (0,0,0,0)

theorem acquired (h : Setup k d) (p : Piece) (l : Port) (hp : p ≠ .second)
    (low : b.all (fun y => y.1 < (gate p l).2.2.1) = true)
    (src : Keeps b [((gate p l).2.1,ind (j ≠ 0)),(2303,work k t.1 0),(6482,work k t.1 1)])
    (cont : Walk (env k d t) n (gate p l).2.2.2 m b q) :
    Walk (env k d t) (n+3) (gate p l).1 m b (acquire t l j q) := by
  have ht := h.ofText t
  have low' : ([((gate p l).2.1,ind (j ≠ 0)),(2303,work k t.1 0),(6482,work k t.1 1)] ++ b).all (fun y => y.1 < (gate p l).2.2.1) = true := by
    rw [List.all_append,low,Bool.and_true]; cases p <;> first | exact (hp rfl).elim | cases l <;> rfl
  refine focused src cont fun cont => ?_
  unfold acquire
  split
  · rename_i h0
    have z0 := ind_eq.mpr (not_not.mpr h0)
    cases p <;> first | exact (hp rfl).elim | cases l
    all_goals
      refine Go.past ht rfl rfl rfl z0 ?_
      first
        | exact Go.mono (Walk.acquire h (n := n) rfl rfl (congrArg some (h.work_disp t (by decide))) (by decide) cont) (by omega)
        | exact Go.alu ht rfl rfl rfl rfl rfl (h.stepWork t (j := 1) (by decide)) (Walk.acquire h rfl rfl
            (congrArg some (h.work_disp t (by decide))) (by decide) (dropHigh 1 _ cont low' rfl rfl))
        | exact Go.alu ht rfl rfl rfl rfl rfl (h.stepWork t (j := 2) (by decide)) (Walk.acquire h rfl rfl
            (congrArg some (h.work_disp t (by decide))) (by decide) (dropHigh 1 _ cont low' rfl rfl))
  · rename_i h0
    refine Go.mono (n := n+1) ?_ (by omega)
    cases p <;> first | exact (hp rfl).elim | cases l
    all_goals exact Go.taken ht rfl rfl rfl (ind_ne.mpr h0) cont

def kept (t : Thread k) : Regs :=
  [(6482,work k t.1 1),(6483,B k*32),(6399,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]),
   (6467,AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]),(6473,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]),
   (6476,AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1])] ++ held t

theorem copied (h : Setup k d) (p : Piece) (l : Port) (u : Fin 2)
    (hh : v < 32) (hr : a+64*(j+1) < 2^31) (hj : p = .second → 0 < j)
    (low : b.all (fun y => y.1 < (sites p l).reg u) = true) (src : Keeps b (inputs k t.1 p l a v j z))
    (cont : ∀ m, Walk (env k d t) n ((sites p l).pc u + (sites p l).width) m b q) (m : Nat) :
    Walk (env k d t) (n+12) ((sites p l).pc u) m b (copy t p l a f v j z u q) := by
  have op : Operand k d t p l u := by
    cases p
    exacts [operandPair h _ l u (.inl rfl),operandPair h _ l u (.inr (.inl rfl)),operandPeeled h _ l u (.inl rfl),
      operandPair h _ l u (.inr (.inr rfl)),operandPeeled h _ l u (.inr rfl)]
  refine Go.mono (Walk.vote h (r := (sites p l).reg u) (j := (sites p l).pc u + (sites p l).width)
    (n := n+((sites p l).width-3)) ?_ low (fun _ => op hh hr hj low src (cont _)) (fun _ => Go.mono (cont _) (by omega))) ?_
  · cases p <;> cases l <;> fin_cases u <;> decide +kernel
  · cases p <;> cases l <;> simp [sites]

/-- What the warp keeps for the whole task `i`. -/
def within (t : Thread k) (i : Nat) : Regs :=
  let s := seqNo k t.1 i
  let n := rows k s
  [(6486,start k s),(6499,2*((n+127)/128)),(6536,n/64),(6539,ind (n%64 ≠ 0)),(6540,ind (n%64 ≠ 0)),
   (6544,headNo k t.1 i/2),(6546,headNo k t.1 i%2),(103,task k t.1 i)] ++ kept t

/-- The rings' registers and the counters where the copy `p` begins chunk `j` of task `i`, `z` counting
all the block's chunks. -/
def entry (t : Thread k) (i : Nat) (p : Piece) (j z : Nat) : Regs :=
  (match p with
  | .first => [(6551,j),(6552,j)] ++ rings z
  | .second => [(6551,j-1),(6552,j-1),(6598,z%2),(6600,par .query z),(6564,z%4),(6566,par .key z),(6629,z%3),(6631,par .value z)]
  | .single => (6551,j) :: rings z
  | .last => rings z
  | .pad => [(6892,z%2),(6459,par .query z),(6857,z%4),(6462,par .key z),(6924,z%3),(6464,par .value z)]) ++
  (6541,if p = .pad then j else (rows k (seqNo k t.1 i) + 63)/64) :: within t i

/-- The first and the last line of each copy. -/
def lines : Piece → Nat × Nat
  | .first => (5501,5618) | .second => (5618,5732) | .single => (5741,5858) | .last => (5858,5981) | .pad => (5992,6111)

variable {i : Nat}

set_option hygiene false in
macro "keep" : tactic => `(tactic| repeat' first | exact True.intro | refine And.intro rfl ?_)

theorem first (h : Setup k d) (hr : start k (seqNo k t.1 i) + 64*(j+1) < 2^31)
    (cont : ∀ m, Walk (env k d t) n 5618 m (entry t i .second (j+1) (z+1)) q) (m : Nat) :
    Walk (env k d t) (n+150) 5501 m (entry t i .first j z)
      (chunk t .first (start k (seqNo k t.1 i)) f (headNo k t.1 i) j z q) := by
  have ht := h.ofText t
  have hh := head_lt k t.1 i
  refine await h .key z (r := 6553) (s := 6461) (p := 6462) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .first .key z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine advance h .key z (r := 6562) (s := 6461) (p := 6462) (u := 6564) (a := 6565) (v := 6566)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (w := ind (j ≠ 0)) (by rw [a_ne,Nat.mod_eq_of_lt (by omega)]; rfl) ?_
  refine acquired h .first .key (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (stage (x := .key) z) ?_)
  refine copied h .first .key 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine copied h .first .key 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine await h .query z (r := 6587) (s := 6460) (p := 6459) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .first .query z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine advance h .query z (r := 6596) (s := 6460) (p := 6459) (u := 6598) (a := 6599) (v := 6600)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine acquired h .first .query (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (stage (x := .query) z)
    (Go.alu ht rfl rfl rfl rfl rfl (signal .query z) ?_))
  refine copied h .first .query 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine copied h .first .query 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine await h .value z (r := 6618) (s := 6463) (p := 6464) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .first .value z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine advance h .value z (r := 6627) (s := 6463) (p := 6464) (u := 6629) (a := 6630) (v := 6631)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine acquired h .first .value (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (stage (x := .value) z)
    (Go.alu ht rfl rfl rfl rfl rfl (signal .value z) ?_))
  refine copied h .first .value 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine copied h .first .value 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  exact Go.sel (by keep) (Go.mono (cont _) (by omega))

theorem second (h : Setup k d) (hr : start k (seqNo k t.1 i) + 64*(j+1) < 2^31) (hj : 0 < j)
    (cont : ∀ m, Walk (env k d t) n 5732 m ((6552,j-1) :: entry t i .single (j-1) (z+1)) q) (m : Nat) :
    Walk (env k d t) (n+150) 5618 m (entry t i .second j z)
      (chunk t .second (start k (seqNo k t.1 i)) f (headNo k t.1 i) j z q) := by
  have ht := h.ofText t
  have hh := head_lt k t.1 i
  have free (l : Port) (q : Tree) : acquire t l j q = q := ite_eq_right (by omega)
  simp only [chunk,fill,free]
  refine await h .key z (r := 6652) (s := 6564) (p := 6566) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .second .key z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine advance h .key z (r := 6661) (s := 6564) (p := 6566) (u := 6461) (a := 6663) (v := 6462)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (stage (x := .key) z) ?_)
  refine copied h .second .key 0 hh hr (fun _ => hj) rfl (by keep) (fun m => ?_) _
  refine copied h .second .key 1 hh hr (fun _ => hj) rfl (by keep) (fun m => ?_) _
  refine await h .query z (r := 6684) (s := 6598) (p := 6600) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .second .query z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine advance h .query z (r := 6693) (s := 6598) (p := 6600) (u := 6460) (a := 6695) (v := 6459)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (stage (x := .query) z)
    (Go.alu ht rfl rfl rfl rfl rfl (signal .query z) ?_))
  refine copied h .second .query 0 hh hr (fun _ => hj) rfl (by keep) (fun m => ?_) _
  refine copied h .second .query 1 hh hr (fun _ => hj) rfl (by keep) (fun m => ?_) _
  refine await h .value z (r := 6715) (s := 6629) (p := 6631) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .second .value z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine advance h .value z (r := 6724) (s := 6629) (p := 6631) (u := 6463) (a := 6726) (v := 6464)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (stage (x := .value) z)
    (Go.alu ht rfl rfl rfl rfl rfl (signal .value z) ?_))
  refine copied h .second .value 0 hh hr (fun _ => hj) rfl (by keep) (fun m => ?_) _
  refine copied h .second .value 1 hh hr (fun _ => hj) rfl (by keep) (fun m => ?_) _
  exact Go.sel (by keep) (Go.mono (cont _) (by omega))

theorem single (h : Setup k d) (hr : start k (seqNo k t.1 i) + 64*(j+1) < 2^31)
    (cont : ∀ m, Walk (env k d t) n 5858 m (entry t i .last (j+1) (z+1)) q) (m : Nat) :
    Walk (env k d t) (n+150) 5741 m (entry t i .single j z)
      (chunk t .single (start k (seqNo k t.1 i)) f (headNo k t.1 i) j z q) := by
  have ht := h.ofText t
  have hh := head_lt k t.1 i
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (rowStart hr) ?_)
  refine await h .key z (r := 6755) (s := 6461) (p := 6462) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .single .key z rfl ⟨rfl,rfl,trivial⟩ (fun m => ?_) _
  refine Go.alu ht rfl rfl rfl rfl rfl (w := ind (j ≠ 0)) (by rw [a_ne,Nat.mod_eq_of_lt (by omega)]; rfl) ?_
  refine acquired h .single .key (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine copied h .single .key 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine copied h .single .key 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine await h .query z (r := 6785) (s := 6460) (p := 6459) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .single .query z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine acquired h .single .query (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine copied h .single .query 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine copied h .single .query 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine await h .value z (r := 6812) (s := 6463) (p := 6464) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .single .value z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine acquired h .single .value (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (stage (x := .value) z)
    (Go.alu ht rfl rfl rfl rfl rfl (signal .value z) ?_))
  refine copied h .single .value 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine advance h .value z (r := 6831) (s := 6463) (p := 6464) (u := 6463) (a := 6833) (v := 6464)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine advance h .query z (r := 6834) (s := 6460) (p := 6459) (u := 6460) (a := 6836) (v := 6459)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine advance h .key z (r := 6837) (s := 6461) (p := 6462) (u := 6461) (a := 6839) (v := 6462)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine copied h .single .value 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  exact Go.sel (by keep) (Go.mono (cont _) (by omega))

/-- The rings' registers stand where the next copy finds them, or the drain. -/
theorem last (h : Setup k d) (hr : start k (seqNo k t.1 i) + 64*(j+1) < 2^31)
    (hv : (rows k (seqNo k t.1 i) + 63)/64 = j+1)
    (cont : ∀ m, Walk (env k d t) n 5985 m ((6948,AluOp.apply (.setp .ge 32 true)
      [j+1,2*((rows k (seqNo k t.1 i)+127)/128)]) :: (rings (z+1) ++ entry t i .pad (j+1) (z+1))) q) (m : Nat) :
    Walk (env k d t) (n+150) 5858 m (entry t i .last j z)
      (chunk t .last (start k (seqNo k t.1 i)) f (headNo k t.1 i) j z q) := by
  have ht := h.ofText t
  have hh := head_lt k t.1 i
  unfold entry
  rw [hv]
  refine await h .key z (r := 6846) (s := 6461) (p := 6462) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .last .key z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine advance h .key z (r := 6855) (s := 6461) (p := 6462) (u := 6857) (a := 6858) (v := 6462)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (w := ind (j ≠ 0))
    ((a_ne _ _).trans (by
      change ind ((j+1)%4294967296 ≠ 1) = _
      rw [Nat.mod_eq_of_lt (by omega)]; unfold ind; split <;> split <;> omega)) ?_
  refine acquired h .last .key (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (stage (x := .key) z) ?_)
  refine copied h .last .key 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine copied h .last .key 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine await h .query z (r := 6881) (s := 6460) (p := 6459) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .last .query z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine advance h .query z (r := 6890) (s := 6460) (p := 6459) (u := 6892) (a := 6893) (v := 6459)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine acquired h .last .query (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (stage (x := .query) z)
    (Go.alu ht rfl rfl rfl rfl rfl (signal .query z) ?_))
  refine copied h .last .query 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine copied h .last .query 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine await h .value z (r := 6913) (s := 6463) (p := 6464) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .last .value z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine advance h .value z (r := 6922) (s := 6463) (p := 6464) (u := 6924) (a := 6925) (v := 6464)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine acquired h .last .value (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (stage (x := .value) z)
    (Go.alu ht rfl rfl rfl rfl rfl (signal .value z) ?_))
  refine copied h .last .value 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine copied h .last .value 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  exact Go.sel (by keep) (Go.mono (cont _) (by omega))

theorem pad (h : Setup k d) (hr : start k (seqNo k t.1 i) + 64*(j+1) < 2^31)
    (cont : ∀ m, Walk (env k d t) n 6115 m ((6949,AluOp.apply (.not 32) [rows k (seqNo k t.1 i)/64]) ::
      (rings (z+1) ++ within t i)) q) (m : Nat) :
    Walk (env k d t) (n+150) 5992 m ((6949,AluOp.apply (.not 32) [rows k (seqNo k t.1 i)/64]) :: entry t i .pad j z)
      (chunk t .pad (start k (seqNo k t.1 i)) f (headNo k t.1 i) j z q) := by
  have ht := h.ofText t
  have hh := head_lt k t.1 i
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Go.alu ht rfl rfl rfl rfl rfl (rowStart hr) ?_)
  refine await h .key z (r := 6956) (s := 6857) (p := 6462) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .pad .key z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine Go.alu ht rfl rfl rfl rfl rfl (w := ind (j ≠ 0)) ((a_ne _ _).trans (by
      change ind (j%4294967296 ≠ 0) = _
      rw [Nat.mod_eq_of_lt (by omega)])) ?_
  refine acquired h .pad .key (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine copied h .pad .key 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine copied h .pad .key 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine await h .query z (r := 6983) (s := 6892) (p := 6459) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .pad .query z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine acquired h .pad .query (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine copied h .pad .query 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine copied h .pad .query 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine await h .value z (r := 7010) (s := 6924) (p := 6464) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
  refine expected h .pad .value z rfl ⟨rfl,trivial⟩ (fun m => ?_) _
  refine acquired h .pad .value (by decide) rfl ⟨rfl,rfl,rfl,trivial⟩ ?_
  refine copied h .pad .value 0 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine copied h .pad .value 1 hh hr nofun rfl (by keep) (fun m => ?_) _
  refine advance h .value z (r := 7040) (s := 6924) (p := 6464) (u := 6924) (a := 7042) (v := 6464)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine advance h .query z (r := 7043) (s := 6892) (p := 6459) (u := 6892) (a := 7045) (v := 6459)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine advance h .key z (r := 7046) (s := 6857) (p := 6462) (u := 6857) (a := 7048) (v := 6462)
    ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  exact Go.sel (by keep) (Go.mono (cont _) (by omega))

end Lachesis.GatedDelta.Loader
