import Proofs.Snapshot.Fp8Gemm.Numeric.Statement

/-! # The bound, from what the output is made of

`Summed` gives each running sum's operands byte by byte, so an element of it is the chain of dot products of the launch's
own numbers. `Element` then gives the one conversion that starts from it, and the bytes that hold it at the end. -/
namespace Lachesis.Gemm.Numeric
open Front Result
open Lachesis.Float (e4m3 f32 bf16)
open Finset (range)

variable {ℓ : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- Location `l` starts as a byte. -/
def Known (ℓ : KLaunch) (d : KDecoded) (l : Loc) : Prop := (∃ i j, l = .heap i j) ∧ ∃ m < 2^8, ℓ.init d l = .num m

/-- What the bound needs of an execution beside its output: the inputs start as bytes, copies pass through bytes, what a
multiply reads and what the output ends as are numbers, and a multiply writes the tensor cores' sums. -/
structure Computed (ℓ : KLaunch) (d : KDecoded) (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) : Prop where
  admitted : X.Admitted
  bytes : ∀ p q m, Copies X p q → X.wv q.1 = .num m → (X.space q.2).bits = 8
  start : ∀ s l, X.IsInit s → X.In s l → X.fp s = [l] ∧ X.wv s = ℓ.init d l
  known : (∀ i k l, entry ℓ (tensor ℓ d 128) (M ℓ) i k = some l → Known ℓ d l) ∧
    (∀ j k l, entry ℓ (tensor ℓ d 384) (N ℓ) j k = some l → Known ℓ d l) ∧
    (∀ i < M ℓ, ∀ t < 4, ∃ l, scale ℓ (word ℓ 1280 8) (word ℓ 1288 1 == 1) i t = some l ∧ Known ℓ d l) ∧
    ∀ j < N ℓ, ∀ t < 4, ∃ l, scale ℓ (word ℓ 1296 8) (word ℓ 1304 1 == 1) j t = some l ∧ Known ℓ d l
  final : ∀ w l, X.Writes w → X.In w l → X.space l = .global → (X.wv w).obj = false ∧ (X.fp w).Nodup
  heap : ∀ i j, X.space (.heap i j) = .global
  operands : ∀ y, X.operand? y = some .src → (X.rv y).obj = false ∧ ∀ l, X.In y l → (X.space l).bits = 8
  adds : ∀ y, X.operand? y = some .acc → (X.rv y).obj = false
  mats : ∀ {w g dst shape}, X.Writes w → X.Issued w g (.mma dst shape) → ∀ l, X.In w l → (X.space l).bits = 32
  stores : ∀ r s l m, X.po r s → X.Writes s → X.In s l → X.wv s = .num m → (X.space l).bits = 8
  multiplied : ∀ {w g dst shape}, X.Writes w → X.Issued w g (.mma dst shape) → ∀ {r c : Nat}, r < 128 → c < 128 →
    ∀ {A B : Nat → Nat} {x z : Nat},
    (∃ y, X.SameUnit y w ∧ X.operand? y = some .src ∧ (X.fp y).length = 128*32 ∧ ∀ κ < 32, (X.rv y).part 8 (32*r+κ) = some (A κ)) →
    (∃ y, X.SameUnit y w ∧ X.operand? y = some .src ∧ (X.fp y).length = 64*32 ∧ X.ctaOf y % 2 = c/64 ∧
      ∀ κ < 32, (X.rv y).part 8 (32*(c%64)+κ) = some (B κ)) →
    ((∀ y, X.SameUnit y w → X.operand? y ≠ some .acc) ∧ x = 0 ∨
      ∃ y, X.SameUnit y w ∧ X.operand? y = some .acc ∧ (X.rv y).part 32 (128*r+c) = some x) →
    link ⟨(List.range 32).map A,Numerics.operand_length⟩ ⟨(List.range 32).map B,Numerics.operand_length⟩ x = some z →
    (X.wv w).part 32 (128*r+c) = some z

/-- **From the sum's error to the output's.** -/
theorem combined {x a b s S n v : ℝ} (hS : 0 ≤ S) (hn : 0 ≤ n) (sum : |x-s| ≤ 36*n/2^25*S)
    (last : |v-a*(b*x)| ≤ (1/2^8+1/2^22)*|a*(b*x)| + |a|/2^149 + 1/2^133) :
    |v-a*(b*s)| ≤ (1/2^8+1/2^22)*|a*(b*s)| + 5*n/2^22*(|a*b| * S) + |a|/2^149 + 1/2^133 := by
  have move : |a*(b*x)-a*(b*s)| ≤ 9*n/2^23*(|a*b| * S) := by
    rw [← mul_sub,← mul_sub,← mul_assoc,abs_mul]
    exact (mul_le_mul_of_nonneg_left sum (abs_nonneg _)).trans_eq (by ring)
  have grow : |a*(b*x)| ≤ |a*(b*s)| + |a*(b*x)-a*(b*s)| := by simpa using abs_add_le (a*(b*s)) (a*(b*x)-a*(b*s))
  have tri : |v-a*(b*s)| ≤ |v-a*(b*x)| + |a*(b*x)-a*(b*s)| := abs_sub_le ..
  have pos : 0 ≤ n*(|a*b| * S) := by positivity
  have move' : |a*(b*x)-a*(b*s)| ≤ 9/2^23*(n*(|a*b| * S)) := move.trans_eq (by ring)
  have : 5*n/2^22*(|a*b| * S) = 5/2^22*(n*(|a*b| * S)) := by ring
  rw [this]
  linarith

variable (P : Computed ℓ d X)
include P

/-- A supplied byte is the launch's. -/
theorem Computed.carried {y : E} {n : Nat} {g : Option Loc} (num : (X.rv y).obj = false) (pad : g = none → ∀ l, X.In y l → (X.space l).bits = 8)
    (known : ∀ l, g = some l → Known ℓ d l) (sup : Supplied X y n g) : (X.rv y).part 8 n = some (byte ℓ d g) := by
  rw [supplied P.admitted P.bytes sup num pad (fun l e => by obtain ⟨⟨_,_,rfl⟩,_⟩ := known l e; rw [P.heap]; rfl)
    (b := fun l => byte ℓ d (some l)) (fun s l e init at_ _ => by
      obtain ⟨fp,wv⟩ := P.start s l init at_
      obtain ⟨_,m,small,val⟩ := known l e
      refine ⟨0,by rw [fp]; rfl,?_⟩
      rw [wv,val,byte,Option.map_some,val]
      simpa [Val.part,bits] using small)]
  cases g <;> rfl

/-- A whole cell passes from a write to the read of it. -/
theorem Computed.cell {w y : E} {l : Loc} {i z : Nat} (num : (X.rv y).obj = false) (wide : (X.space l).bits = 32) (rf : X.rf w l y)
    (from_ : (X.fp w)[i]? = some l) {j : Nat} (to_ : (X.fp y)[j]? = some l) (left : (X.wv w).part 32 i = some z) : (X.rv y).part 32 j = some z := by
  have rd := (P.admitted.wf.rf_wf _ _ _ rf).2.1
  rcases P.admitted.wf.rv_wf y rd with ⟨bad,-⟩|⟨-,parts⟩
  · rw [num] at bad; cases bad
  have := (parts w l rf).2 j i z to_ from_ (by rw [wide]; exact left)
  rwa [wide] at this

/-- **An element of a running sum is the chain of dot products** of the launch's row and column. -/
theorem Computed.sum {m n q : Nat} {w : E} (S : Summed ℓ d X m n q w) {r c : Nat} (hr : r < 128) (hc : c < 128) {z : Nat}
    (ch : Numerics.chain link (itemA ℓ d (128*m+r)) (itemB ℓ d (128*n+c)) 0 q = some z) : (X.wv w).part 32 (128*r+c) = some z := by
  induction q generalizing w z with
  | zero => exact S.elim
  | succ q ih =>
    obtain ⟨wr,len,⟨g,dst,shape,iss,_⟩,⟨a,ua,sa,la,A⟩,colB,rest⟩ := S
    have half : c/64 < 2 := by omega
    obtain ⟨b,ub,sb,lb,side,B⟩ := colB (c/64) half
    rw [Numerics.chain] at ch
    obtain ⟨x,hx,step⟩ := Option.bind_eq_some_iff.mp ch
    refine P.multiplied wr iss hr hc ⟨a,ua,sa,la,fun κ hκ => P.carried (P.operands a sa).1 (fun _ => (P.operands a sa).2) (P.known.1 _ _) (A r hr κ hκ)⟩
      ⟨b,ub,sb,lb,side,fun κ hκ => ?_⟩ ?_ step
    · have := P.carried (P.operands b sb).1 (fun _ => (P.operands b sb).2) (P.known.2.1 _ _) (B (c%64) (Nat.mod_lt _ (by decide)) κ hκ)
      rwa [show 128*n+64*(c/64)+c%64 = 128*n+c by omega] at this
    split at rest
    · rename_i q0
      subst q0
      exact .inl ⟨rest,(Option.some.inj hx).symm⟩
    obtain ⟨y,v,uy,sy,before,fy,fv,src⟩ := rest
    have lt : 128*r+c < (X.fp w).length := by rw [len]; omega
    have at_ := List.getElem?_eq_getElem lt
    have mem : X.In y (X.fp w)[128*r+c] := by rw [Exec.In,fy]; exact List.getElem_mem lt
    exact .inr ⟨y,uy,sy,P.cell (P.adds y sy) (P.mats wr iss _ (List.getElem_mem lt)) (src _ mem) (by rw [fv]; exact at_) (by rw [fy]; exact at_) (ih before hx)⟩

/-- A scale read whole is the launch's float. -/
theorem Computed.float {y : E} {m base : Nat} {per : Bool} {i : Nat} (val : X.rv y = .num m)
    (known : ∀ t < 4, ∃ l, scale ℓ base per i t = some l ∧ Known ℓ d l) (sup : ∀ t < 4, Supplied X y t (scale ℓ base per i t)) : f32.ex false m = f32.ex false (factor ℓ d base per i) := by
  rw [← Lachesis.Float.f32_ex_mod]
  refine congrArg _ (four_bytes (f := fun t => byte ℓ d (scale ℓ base per i t)) fun t ht => ?_)
  rw [← val]
  obtain ⟨l',at_,known⟩ := known t ht
  refine P.carried (by rw [val]; rfl) (fun e => by rw [at_] at e; cases e) (fun l e => ?_) (sup t ht)
  rwa [Option.some.inj (e.symm.trans at_)]

/-- **Every clear element is within the allowed error**, given the kernel's `Output`. -/
theorem Computed.within (small : K ℓ < 2^32) (O : ∀ i < M ℓ, ∀ j < N ℓ, Element ℓ d X i j) : Within ℓ d X := by
  intro i hi j hj V
  obtain ⟨s,v,wv,_,ends,y,ya,yb,x,a,b,ey,_,_,rx,ra,rb,scaled_,⟨q,sum,l,enough,S,at_,fy,rf⟩,sa,sb⟩ := O i hi j hj
  -- the scales
  have ea := P.float ra (P.known.2.2.1 i hi) sa
  have eb := P.float rb (P.known.2.2.2 j hj) sb
  -- the sum
  have past (base lines i : Nat) (k : Nat) (hk : K ℓ ≤ k) : item ℓ d base lines i k = 0 := by
    unfold item entry; rw [ite_eq_right (by omega)]; rfl
  obtain ⟨w,ch,fw,big,err⟩ := chained (A := itemA ℓ d i) (B := itemB ℓ d j) (K := K ℓ) (j := (K ℓ+31)/32) (q := q) (by omega)
    (by have : (2:Nat)^32 ≤ 2^85 := by decide
        omega) (by omega) (fun k hk => ⟨past _ _ _ k hk,past _ _ _ k hk⟩) V.A V.B
  have part := P.sum S (Nat.mod_lt i (by decide : 0 < 128)) (Nat.mod_lt j (by decide : 0 < 128)) (z := w)
    (by rw [Nat.div_add_mod,Nat.div_add_mod]; exact ch)
  have cellw : (X.space l).bits = 32 := by
    obtain ⟨q,rfl⟩ : ∃ q', q = q'+1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact S)
    obtain ⟨wr,_,⟨g,_,_,iss,_⟩,_⟩ := S
    exact P.mats wr iss l (List.mem_of_getElem? at_)
  have read := P.cell (by rw [rx]; rfl) cellw rf at_ (j := 0) (by rw [fy]; rfl) part
  have lt := P.admitted.rv_num_lt (P.admitted.wf.rf_wf _ _ _ rf).2.1 rx
  rw [fy] at lt
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cellw] at lt
  have lt : x < 2^32 := by simpa using lt
  rw [rx] at read
  obtain rfl : x = w := by
    have : x % 2^32 = w := by simpa [Val.part,bits] using read
    rwa [Nat.mod_eq_of_lt lt] at this
  -- the scaled number
  have pos : 0 ≤ bulk ℓ d i j := Finset.sum_nonneg fun _ _ => mul_nonneg (size_nonneg ..) (size_nonneg ..)
  have va : val f32 a = val f32 (factorA ℓ d i) := by unfold val; rw [ea]
  have vb : val f32 b = val f32 (factorB ℓ d j) := by unfold val; rw [eb]
  obtain ⟨fin,close⟩ := scaled scaled_ fw (by rw [ea]; exact V.a) (by rw [eb]; exact V.b) (by
    rw [abs_mul,va,vb]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left big (abs_nonneg _)) (le_max_of_le_left zero_le_one)).trans V.room)
  rw [va,vb] at close
  have total := combined pos (Nat.cast_nonneg ((K ℓ+31)/32)) err close
  -- the two bytes
  have own : ∃ r, X.po r s := by
    rcases ey with h|⟨r,_,h⟩
    · exact ⟨_,h⟩
    exact ⟨r,h⟩
  have final {t : Nat} (ht : t < 2) : ∃ l w, ℓ.allocLoc 1 (tensor ℓ d 1664 + 2*(N ℓ*i+j) + t) = some l ∧ (X.space l).bits = 8 ∧
      (X.Writes w ∧ X.In w l ∧ ∀ e, X.Writes e → X.In e l → ¬X.co w e) ∧ (X.wv w).obj = false ∧ (X.fp w).Nodup ∧
      Leaves X w l (v/2^(8*(2*(j%2)+t))%256) := by
    obtain ⟨l,l',w,loc,from_,chain,wr,last⟩ := ends t ht
    have mem : X.In w l := by
      rcases Relation.ReflTransGen.cases_tail chain with eq|⟨_,_,step⟩
      · cases eq; exact List.mem_of_getElem? from_
      obtain ⟨_,_,_,_,to_,_⟩ := moved step
      exact List.mem_of_getElem? to_
    obtain ⟨κ,A,_,_,rfl⟩ := KLaunch.allocLoc_heap loc
    obtain ⟨data,once⟩ := P.final w _ wr mem (P.heap ..)
    have wrote : X.Writes s := by
      rcases Relation.ReflTransGen.cases_head chain with eq|⟨_,⟨_,_,rf,_⟩,_⟩
      · cases eq; exact wr
      exact (P.admitted.wf.rf_wf _ _ _ rf).1
    obtain ⟨r,before⟩ := own
    have left := copied P.admitted P.bytes chain (P.stores r s l' _ before wrote (List.mem_of_getElem? from_) wv) data
      (v := v/2^(8*(2*(j%2)+t))%256) fun _ => ⟨_,from_,by rw [wv]; simp [Val.part,bits]⟩
    exact ⟨_,w,loc,left.2,⟨wr,mem,fun e _ at_ => last e at_⟩,data,once,left.1⟩
  obtain ⟨l₀,w₀,loc₀,wide₀,last₀,data₀,once₀,left₀⟩ := final (t := 0) (by decide)
  obtain ⟨l₁,w₁,loc₁,wide₁,last₁,data₁,once₁,left₁⟩ := final (t := 1) (by decide)
  have at' : bytesAt ℓ (tensor ℓ d 1664 + 2*(N ℓ*i+j)) 2 = some [l₀,l₁] := by
    simp only [bytesAt,show List.range 2 = [0,1] from rfl,List.mapM_cons,List.mapM_nil,loc₀,loc₁,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  have ne : l₀ ≠ l₁ := by have := bytesAt.distinct at'; simpa using this
  refine ⟨_,bits v (16*(j%2)) 16,at',?_,fin,total⟩
  have both : bits v (16*(j%2)) 16 = v/2^(8*(2*(j%2)+0))%256 + 256*(v/2^(8*(2*(j%2)+1))%256) := by
    unfold bits
    rcases Nat.mod_two_eq_zero_or_one j with e|e <;> rw [e] <;> norm_num <;> omega
  rw [both]
  exact ends_two P.admitted ne ⟨wide₀,wide₁⟩ last₀ last₁ ⟨data₀,data₁⟩ ⟨once₀,once₁⟩ left₀ left₁
    ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

end Lachesis.Gemm.Numeric
