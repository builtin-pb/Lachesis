import Proofs.Snapshot.Fp4Gemm.BoundKernel
import Proofs.Snapshot.Fp4Gemm.BoundUnit
import Proofs.Snapshot.Fp4Gemm.BoundWithin
import Proofs.Snapshot.Fp4Gemm.Sums

/-! # The last running sum is near the exact one

A multiply's reads are bytes that the launch supplies (`carried`, `row_digits`) and cells that hold four of them (`cell_codes`), so
each written element is the tensor cores' step on the launch's own numbers, and the chain of a turn's multiplies keeps `Running`. -/
namespace Lachesis.Fp4.Numeric
open Front Static Project Warp Protocol Exec
open Lachesis.Float (e2m1 e4m3 f32 bf16)
open Finset (range)
open Cells

section
variable {ℓ : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} (C : Computed ℓ d X)
  {y : E} {n : Nat} {g : Option Loc}

theorem byte_lt (known : ∀ l, g = some l → Known ℓ d l) : byte ℓ d g < 2^8 := by
  cases g with
  | none => exact show (0:Nat) < 2^8 by norm_num
  | some l => obtain ⟨_,m,small,e⟩ := known l rfl; simp only [byte,Option.map_some,e]; exact small

include C in
/-- A supplied byte is the launch's. -/
theorem Computed.carried (num : (X.rv y).obj = false) (wide : ∀ l, X.In y l → (X.space l).bits = 8) (known : ∀ l, g = some l → Known ℓ d l)
    (sup : Supplied X y n g) : (X.rv y).part 8 n = some (byte ℓ d g) := by
  rw [supplied C.admitted C.bytes sup num wide (fun l e => by obtain ⟨⟨_,_,rfl⟩,_⟩ := known l e; rw [C.heap]; rfl)
    (b := fun l => byte ℓ d (some l)) (fun s l e init at_ _ => by
      obtain ⟨fp,wv⟩ := C.start s l init at_
      obtain ⟨_,m,small,val⟩ := known l e
      refine ⟨0,by rw [fp]; rfl,?_⟩
      rw [wv,val,byte,Option.map_some,val]
      simpa [Val.part,bits] using small)]
  cases g <;> rfl

include C in
/-- A cell holds the four bytes that its copy read. -/
theorem Computed.cell_codes {g : Nat → Option Loc} (num : (X.rv y).obj = false) (wide : ∀ l, X.In y l → (X.space l).bits = 32) (known : ∀ t l, g t = some l → Known ℓ d l)
    (fill : Filled X y n g) : ∃ U, (X.rv y).part 32 n = some U ∧ ∀ t < 4, bits U (8 * t) 8 = byte ℓ d (g t) := by
  obtain ⟨w,l,c,j,at_,rf,⟨i,fp,ev⟩,to_,_,sup⟩ := fill
  have here := wide l (List.mem_of_getElem? at_)
  have rd := (C.admitted.wf.rf_wf _ _ _ rf).2.1
  rcases C.admitted.wf.rv_wf y rd with ⟨bad,-⟩|⟨-,parts⟩
  · rw [num] at bad; cases bad
  obtain ⟨data,part⟩ := parts w l rf
  have wv : X.wv w = X.rv c := by simp [Exec.wv,Exec.acc?,ev]
  rw [wv] at data part
  have bytes_ := C.fed w l i fp c (List.mem_of_getElem? to_) here ev
  obtain ⟨m,isNum⟩ : ∃ m, X.rv c = .num m := by
    cases e : X.rv c with
    | num m => exact ⟨m,rfl⟩
    | _ =>
      rw [e] at data
      first
      | (cases data; done)
      | (have := C.carried (y := c) (by rw [e]; rfl) bytes_ (fun l e' => known 0 l e') (sup 0 (by decide))
         rw [e] at this; cases this)
  refine ⟨m / 2^(32*j) % 2^32,?_,fun t ht => ?_⟩
  · have := part n j (m / 2^(32*j) % 2^32) at_ to_ (by rw [here,isNum]; rfl)
    rwa [here] at this
  have := C.carried (y := c) data bytes_ (known t) (sup t ht)
  rw [isNum] at this
  have e : m / 2^(8*(4*j+t)) % 2^8 = byte ℓ d (g t) := by simpa [Val.part,bits] using this
  rw [← e]
  unfold bits
  rw [bits_mod _ _ _ _ (by omega),Nat.div_div_eq_div_mul,← pow_add,show 32*j+8*t = 8*(4*j+t) by ring]

include C in
/-- A row of an operand's 32 bytes, as its 64 numbers. -/
theorem Computed.row_digits {base lines I q a : Nat} (src : X.operand? y = some .src) (known : ∀ i c l, two ℓ base lines i c = some l → Known ℓ d l)
    (sup : ∀ c < 32, Supplied X y (32 * a + c) (two ℓ base lines I (32 * q + c))) : ∀ κ < 64, (X.rv y).part 4 (64 * a + κ) = some (digit ℓ d base lines I (64 * q + κ)) := by
  intro κ hκ
  have h := C.carried (C.shared y src).1 (C.shared y src).2 (known _ _) (sup (κ/2) (by omega))
  have small := byte_lt (known I (32 * q + κ/2))
  have := Val.subpart (a := 2) (w := 4) (r := 32 * a + κ/2) (y := byte ℓ d (two ℓ base lines I (32 * q + κ/2))) (j := κ%2) (Nat.mod_lt _ (by decide))
    (by rw [Nat.mod_eq_of_lt small]; exact h)
  rw [show 2 * (32 * a + κ/2) + κ%2 = 64 * a + κ by omega] at this
  rw [this,digit,show (64 * q + κ)/2 = 32 * q + κ/2 by omega,show (64 * q + κ)%2 = κ%2 by omega]
  rfl
end

/-! ## The launch's numbers in the arithmetic's terms -/

theorem number_val {w : Nat} (hw : w < 16) : Numerics.number w = val e2m1 w := by
  unfold Numerics.number Numerics.real val
  rw [Lachesis.Float.Fmt.signed_decode (Numerics.item_some w hw).1]
theorem scale_val {u : Nat} (hu : u % 128 ≠ 127) : Numerics.scale u = val e4m3 (u % 128) := by
  unfold Numerics.scale Numerics.real val
  rw [Lachesis.Float.Fmt.signed_decode (Numerics.gain_some _ (Nat.mod_lt _ (by decide)) hu).1]
theorem number_top : ∀ w < 16, |Numerics.number w| ≤ 2^3 := by
  intro w hw
  obtain ⟨_,f,_,e,_,s⟩ := Numerics.item_some w hw
  unfold Numerics.number Numerics.real
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ ((Numerics.item w).exp - (Numerics.item w).frac : ℤ)),f]
  have a : |((Numerics.item w).sig : ℝ)| ≤ 2^2 := by rw [← Int.cast_abs,Int.abs_eq_natAbs]; exact_mod_cast s.trans (by decide)
  have b : (2:ℝ) ^ ((Numerics.item w).exp - ((1:Nat):ℤ)) ≤ 2 ^ (1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  calc _ ≤ (2:ℝ)^2 * 2 ^ (1:ℤ) := mul_le_mul a b (by positivity) (by positivity)
    _ = _ := by norm_num
theorem bulk_top {u : Nat} (hu : u % 128 ≠ 127) : Numerics.bulk u ≤ 2^9 := by
  obtain ⟨_,f,_,e,_,s,_⟩ := Numerics.gain_some (u % 128) (Nat.mod_lt _ (by decide)) hu
  have top : Numerics.scale u ≤ 2^9 := by
    unfold Numerics.scale Numerics.real
    rw [f]
    have a : ((Numerics.gain (u % 128)).sig : ℝ) ≤ 2^4 := by exact_mod_cast s.trans (by decide)
    have b : (2:ℝ) ^ ((Numerics.gain (u % 128)).exp - ((3:Nat):ℤ)) ≤ 2 ^ (5:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    calc _ ≤ (2:ℝ)^4 * 2 ^ (5:ℤ) := mul_le_mul a b (by positivity) (by positivity)
      _ = _ := by norm_num
  unfold Numerics.bulk; split_ifs
  · positivity
  · exact max_le top (by norm_num)

variable {ℓ : KLaunch} {d : KDecoded} {I J : Nat}

/-- The four sequences of an element: its rows' numbers and factors. -/
abbrev seqA (ℓ : KLaunch) (d : KDecoded) (I k : Nat) : Nat := digit ℓ d (tensor ℓ d 2) (M ℓ) I k
abbrev seqB (ℓ : KLaunch) (d : KDecoded) (J k : Nat) : Nat := digit ℓ d (tensor ℓ d 4) (N ℓ) J k
abbrev codeA (ℓ : KLaunch) (d : KDecoded) (I b : Nat) : Nat := byte ℓ d (scale ℓ (tensor ℓ d 6) (M ℓ) I b)
abbrev codeB (ℓ : KLaunch) (d : KDecoded) (J b : Nat) : Nat := byte ℓ d (scale ℓ (tensor ℓ d 8) (N ℓ) J b)

theorem digit_lt {base lines i k : Nat} : digit ℓ d base lines i k < 16 := Nat.mod_lt _ (by decide)
theorem digit_past {base lines i k : Nat} (h : K ℓ ≤ k) (even : K ℓ % 32 = 0) : digit ℓ d base lines i k = 0 := by
  unfold digit two; rw [ite_eq_right (by omega)]; simp [byte,bits]
theorem code_past {base lines i b : Nat} (h : 4 * tiles (K ℓ) 64 ≤ b) : byte ℓ d (scale ℓ base lines i b) = 0 := by
  unfold Fp4.scale; rw [ite_eq_right (by omega)]; rfl

section
variable (V : Values ℓ d) (hI : I < M ℓ) (hJ : J < N ℓ) (even : K ℓ % 32 = 0)
include V

theorem codeA_ok (hI : I < M ℓ) (b : Nat) : codeA ℓ d I b % 128 ≠ 127 := by
  by_cases h : b < 4 * tiles (K ℓ) 64
  · exact V.A I hI b h
  · rw [codeA,code_past (by omega)]; decide
theorem codeB_ok (hJ : J < N ℓ) (b : Nat) : codeB ℓ d J b % 128 ≠ 127 := by
  by_cases h : b < 4 * tiles (K ℓ) 64
  · exact V.B J hJ b h
  · rw [codeB,code_past (by omega)]; decide

include hI hJ even in
/-- The terms and their sizes are the statement's, and nothing past `K`. -/
theorem whole_sums {m : Nat} (long : K ℓ ≤ m) : ∑ k ∈ range m, Numerics.term (seqA ℓ d I) (seqB ℓ d J) (codeA ℓ d I) (codeB ℓ d J) k = product ℓ d I J ∧
    ∑ k ∈ range m, Numerics.weight (seqA ℓ d I) (seqB ℓ d J) (codeA ℓ d I) (codeB ℓ d J) k = bulk ℓ d I J := by
  have cut {f : Nat → ℝ} (z : ∀ k, K ℓ ≤ k → f k = 0) : ∑ k ∈ range m, f k = ∑ k ∈ range (K ℓ), f k :=
    (Finset.sum_subset (Finset.range_mono long) fun k _ no => z k (by simpa using no)).symm
  have zero : Numerics.number 0 = 0 := by simp [Numerics.number,Numerics.real,show (Numerics.item 0).sig = 0 by decide +kernel]
  constructor
  · rw [cut fun k h => by simp only [Numerics.term,seqA,digit_past h even,zero,zero_mul]]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Numerics.term,number_val digit_lt,scale_val (codeA_ok V hI _),scale_val (codeB_ok V hJ _)]
    change _ = (a ℓ d I k * sa ℓ d I k) * (b ℓ d J k * sb ℓ d J k)
    unfold a b sa sb factor; ring
  · rw [cut fun k h => by simp only [Numerics.weight,seqA,digit_past h even,zero,zero_mul,abs_zero]]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Numerics.weight,Numerics.bulk,number_val digit_lt,scale_val (codeA_ok V hI _),scale_val (codeB_ok V hJ _)]
    rfl

include hI hJ in
theorem weight_top (k : Nat) : 0 ≤ Numerics.weight (seqA ℓ d I) (seqB ℓ d J) (codeA ℓ d I) (codeB ℓ d J) k ∧
    Numerics.weight (seqA ℓ d I) (seqB ℓ d J) (codeA ℓ d I) (codeB ℓ d J) k ≤ 2^24 := by
  unfold Numerics.weight
  have n1 := Numerics.bulk_nonneg (codeA ℓ d I (k/16)); have n2 := Numerics.bulk_nonneg (codeB ℓ d J (k/16))
  refine ⟨mul_nonneg (abs_nonneg _) (mul_nonneg n1 n2),?_⟩
  rw [abs_mul]
  calc _ ≤ ((2:ℝ)^3 * 2^3) * (2^9 * 2^9) := mul_le_mul (mul_le_mul (number_top _ digit_lt) (number_top _ digit_lt) (abs_nonneg _) (by positivity))
        (mul_le_mul (bulk_top (codeA_ok V hI _)) (bulk_top (codeB_ok V hJ _)) n2 (by positivity)) (mul_nonneg n1 n2) (by positivity)
    _ = _ := by norm_num
end

/-! ## The chain -/

variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t : Thread ℓ}
  {i j k m n q r c : Nat} {o : StepOut Loc} {w : E}

/-- **Every multiply of a turn keeps the running sum near the exact one.** -/
theorem value_chain (W : Whole T) (V : Values ℓ program) (D : Did T t ⟨1,i,1,k,n⟩ m o) (at_ : sums[j]? = some n) (hq : q < 2)
    (name : v.name w = .unit t m q (first j k + 2)) (hr : r < 128) (hc : c < 256) (hI : 128 * (2 * tileRow ℓ (pair t) i + q) + r < M ℓ) (hJ : 256 * tileCol ℓ (pair t) i + c < N ℓ) :
    ∃ z, (G.wv w).part 32 (256 * r + c) = some z ∧
      Numerics.Running (seqA ℓ program (128 * (2 * tileRow ℓ (pair t) i + q) + r)) (seqB ℓ program (256 * tileCol ℓ (pair t) i + c))
        (codeA ℓ program (128 * (2 * tileRow ℓ (pair t) i + q) + r)) (codeB ℓ program (256 * tileCol ℓ (pair t) i + c))
        (bulk ℓ program (128 * (2 * tileRow ℓ (pair t) i + q) + r) (256 * tileCol ℓ (pair t) i + c)) (4 * k + j + 1) z := by
  generalize hN : 4 * k + j = N
  induction N using Nat.strong_induction_on generalizing j k n m o w with
  | _ N ih =>
  subst hN
  have C := computed W
  have even := T.host.sizes.2.2.2.2.2
  set I := 128 * (2 * tileRow ℓ (pair t) i + q) + r with eI
  set J := 256 * tileCol ℓ (pair t) i + c with eJ
  obtain ⟨lead,hi,(hk : k < steps ℓ),_⟩ := made_work (sums_line at_).1 D.made
  obtain ⟨xa,x₀,x₁,ya,yb,z',ys,U'⟩ := D.parts at_ hq
  -- an access of the unit is the event of its index
  have value {p : Nat} {fp : List Loc} {f : AsyncOperand} {y : Val} {e : E} (here : (o.unit[q]?).bind (·[p]?) = some (feed fp f y)) (ne : v.name e = .unit t m q p) : G.rv e = y := by
    obtain ⟨e',g,ne',_,ev⟩ := D.feeds' W here
    obtain rfl := v.index.inj (ne.trans ne'.symm)
    simp [Exec.rv,Exec.acc?,ev,Op.rv?]
  have numA := C.numbers (tensor ℓ program 2,M ℓ) (by simp)
  have numB := C.numbers (tensor ℓ program 4,N ℓ) (by simp)
  have facA := C.factors (tensor ℓ program 6,M ℓ) (by simp)
  have facB := C.factors (tensor ℓ program 8,N ℓ) (by simp)
  obtain ⟨eA,neA,opA,_,supA⟩ := D.readA W at_ hq
  have rowA := C.row_digits (q := 4 * k + j) opA numA (supA r hr)
  rw [value (by rw [U'.row]; rfl) neA] at rowA
  have h2 : c / 128 < 2 := by omega
  obtain ⟨eB,neB,opB,_,_,supB⟩ := D.readB W at_ hq h2
  have rowB := C.row_digits (q := 4 * k + j) opB numB (supB (c % 128) (Nat.mod_lt _ (by decide)))
  rw [value (fp := if c / 128 = 0 then rowsAt (2 * pair t) (bufB ((i * steps ℓ + k) % 5)) j else rowsAt (2 * pair t + 1) (bufB ((i * steps ℓ + k) % 5)) j) (f := .src)
    (y := if c / 128 = 0 then x₀ else x₁) (by rw [U'.row]; rcases (show c / 128 = 0 ∨ c / 128 = 1 by omega) with e | e <;> rw [e] <;> rfl) neB,
    show 256 * tileCol ℓ (pair t) i + 128 * (c / 128) + c % 128 = J by omega] at rowB
  obtain ⟨eU,neU,opU,_,fillU⟩ := D.readFactorsA W at_ hq
  obtain ⟨U,cellU,codesU⟩ := C.cell_codes (C.cells eU (.inl opU)).1 (C.cells eU (.inl opU)).2 (fun t l => facA _ _ l) (fillU r hr)
  have a4 : r / 32 < 4 := by omega
  obtain ⟨eV,neV,opV,_,fillV⟩ := D.readFactorsB W at_ hq
  obtain ⟨V',cellV,codesV⟩ := C.cell_codes (C.cells eV (.inl opV)).1 (C.cells eV (.inl opV)).2 (fun t l => facB _ _ l) (fillV (r / 32) a4 c hc)
  rw [value U'.ends.1 neU] at cellU
  rw [value U'.ends.2.1 neV] at cellV
  -- the sum before it
  obtain ⟨x,before,run⟩ : ∃ x, (if first j k = 3 then x = 0 else ∃ y, ys = [y] ∧ y.part 32 (256 * r + c) = some x) ∧
      Numerics.Running (seqA ℓ program I) (seqB ℓ program J) (codeA ℓ program I) (codeB ℓ program J) (bulk ℓ program I J) (4 * k + j) x := by
    by_cases zero : j = 0 ∧ k = 0
    · obtain ⟨rfl,rfl⟩ := zero
      exact ⟨0,by rw [ite_eq_left (show first 0 0 = 3 from rfl)],Numerics.Running.zero⟩
    have four : first j k = 4 := ite_eq_right zero
    obtain ⟨e,ne,op,fpe,takes⟩ := D.readSum W at_ hq zero
    obtain ⟨j',k',n',at',prev,le,lt⟩ := before_it (i := i) at_ zero
    obtain ⟨m',r',_,D'⟩ := D.before (((made_mma lead.warp lead.first hi).2 k' (by omega)).2 lead.won n' (sums_line at').1) lt
    obtain ⟨w',g',s',nw',_,ev',_⟩ := D'.writeSum W at' hq
    obtain ⟨x,left,run⟩ := ih (4 * k' + j') (by omega) D' at' nw' rfl
    rw [show 4 * k' + j' + 1 = 4 * k + j from prev] at run
    rcases U'.adds with ⟨_,bad⟩ | ⟨_,y,rfl⟩
    · omega
    refine ⟨x,?_,run⟩
    rw [ite_eq_right (by omega)]
    refine ⟨y,rfl,?_⟩
    rw [← value (e := e) (p := 3) (fp := sumCells (2 * pair t + q) (208 * (i % 2))) (f := .acc) (y := y) (by rw [U'.row]; rfl) ne]
    have cell := sumCells_get (u := 2 * pair t + q) (d := 208 * (i % 2)) hr hc
    have inE : (G.fp e)[256 * r + c]? = some (.cell (2 * pair t + q) r (208 * (i % 2) + c)) := by rw [fpe]; exact cell
    have rf := takes prev at' D' nw' _ (List.mem_of_getElem? inE)
    have wide := (C.cells e (.inr op)).2 _ (List.mem_of_getElem? inE)
    rcases C.admitted.wf.rv_wf e (C.admitted.wf.rf_wf _ _ _ rf).2.1 with ⟨bad,-⟩|⟨-,parts⟩
    · rw [(C.cells e (.inr op)).1] at bad; cases bad
    have := (parts w' _ rf).2 (256 * r + c) (256 * r + c) x inE (by rw [Exec.fp,ev']; exact cell) (by rw [wide]; exact left)
    rwa [wide] at this
  -- the step
  have top : bulk ℓ program I J ≤ 2^126 := by
    rw [← (whole_sums V hI hJ even le_rfl).2]
    have h31 : K ℓ < 2^31 := T.host.small.1
    calc _ ≤ ∑ _k ∈ range (K ℓ), (2:ℝ)^24 := Finset.sum_le_sum fun k _ => (weight_top V hI hJ k).2
      _ = K ℓ * 2^24 := by simp
      _ ≤ 2^31 * 2^24 := by gcongr; exact_mod_cast h31.le
      _ ≤ _ := by norm_num
  have all : ∑ κ ∈ range (64 * (4 * k + j + 1)), Numerics.weight (seqA ℓ program I) (seqB ℓ program J) (codeA ℓ program I) (codeB ℓ program J) κ ≤ bulk ℓ program I J := by
    rw [← (whole_sums V hI hJ even (le_max_left (K ℓ) (64 * (4 * k + j + 1)))).2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right ..)) fun κ _ _ => (weight_top V hI hJ κ).1
  obtain ⟨z,step,next⟩ := run.next top all (fun _ => digit_lt) (fun _ => digit_lt) (codeA_ok V hI) (codeB_ok V hJ)
  refine ⟨z,?_,next⟩
  obtain ⟨_,_,⟨_,op⟩,name',_,ev,_,op'⟩ := D.unit_at W U'.ends.2.2
  obtain rfl := v.index.inj (name.trans name'.symm)
  obtain rfl : op = .write .weak z' := op_write op'
  rw [show G.wv w = .num z' by simp [Exec.wv,Exec.acc?,ev]]
  refine element_written U' hr hc rowA rowB cellU cellV before (Eq.trans ?_ step)
  rw [List.map_congr_left fun κ hκ => codesU κ (List.mem_range.mp hκ),List.map_congr_left fun κ hκ => codesV κ (List.mem_range.mp hκ)]

/-- **A tile's last running sum**, of all `K` terms. -/
theorem last_values (W : Whole T) (V : Values ℓ program) : LastValues T := by
  intro t i q w ⟨hq,hi,fp,n,work⟩ r hr c hc I J hI hJ
  obtain ⟨m,o,D,nw⟩ := work.wrote W (j := 3) rfl hq (by rw [work.writes]; rfl)
  obtain ⟨z,left,run⟩ := value_chain W V D (j := 3) rfl hq nw hr hc hI hJ
  have pos := work.step
  have st : steps ℓ = tiles (K ℓ) 256 := rfl
  have count : 4 * (steps ℓ - 1) + 3 + 1 = 4 * steps ℓ := by omega
  rw [count] at run
  have long : K ℓ ≤ 64 * (4 * steps ℓ) := by rw [st]; unfold tiles; omega
  obtain ⟨s,b⟩ := whole_sums V hI hJ T.host.sizes.2.2.2.2.2 long
  refine ⟨z,left,run.fin,run.size.trans b.le,?_⟩
  rw [← s]
  refine run.close.trans (le_of_eq ?_)
  rw [st]; push_cast; rfl

end Lachesis.Fp4.Numeric
