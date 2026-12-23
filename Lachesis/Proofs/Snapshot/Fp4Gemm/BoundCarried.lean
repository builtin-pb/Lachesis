import Proofs.Snapshot.Fp4Gemm.Bound
import Proofs.Kit.Value.Observe

/-! # A copied byte keeps its value

Whoever reads a number reads numbers alone, so the chain of copies behind it moved numbers, byte by byte. A byte that the
launch supplies through copies therefore has the value it had in the launch's memory, and a padded one is zero. -/
namespace Lachesis.Fp4.Numeric

variable {I : Ids} [I.One] {E : Type} {X : Exec I E} {w r s : E} {l g : I.Loc} {n v : Nat}
open Lachesis.Exec

/-- Write `w` leaves byte `v` at `l`. -/
def Leaves (X : Exec I E) (w : E) (l : I.Loc) (v : Nat) : Prop := ∃ p, (X.fp w)[p]? = some l ∧ (X.wv w).part 8 p = some v

/-- A read of numbers has the bytes its writes left, and those left numbers. -/
theorem read_byte (ad : X.Admitted) (num : (X.rv r).obj = false) (at_ : (X.fp r)[n]? = some l) (rf : X.rf w l r) :
    (X.wv w).obj = false ∧ ∀ v, (X.space l).bits = 8 → Leaves X w l v → (X.rv r).part 8 n = some v := by
  have rd := (ad.wf.rf_wf _ _ _ rf).2.1
  rcases ad.wf.rv_wf r rd with ⟨bad,-⟩|⟨-,parts⟩
  · rw [num] at bad; cases bad
  obtain ⟨data,part⟩ := parts w l rf
  refine ⟨data,fun v wide ⟨p,hp,left⟩ => ?_⟩
  have := part n p v at_ hp (by rw [wide]; exact left)
  rwa [wide] at this

/-- The write that a step of copying ends in wrote what the step's read returned. -/
theorem moved {p q : E × I.Loc} (step : Copies X p q) : ∃ (r : E) (n : Nat), X.rf p.1 p.2 r ∧ (X.fp r)[n]? = some p.2 ∧ (X.fp q.1)[n]? = some q.2 ∧
    X.wv q.1 = X.rv r := by
  obtain ⟨r,n,rf,_,from_,to_,⟨i,fp,ev⟩|⟨_,same⟩⟩ := step
  · exact ⟨r,n,rf,from_,to_,by simp [Exec.wv,Exec.acc?,ev]⟩
  exact ⟨r,n,rf,from_,to_,same⟩

/-- **Copies carry a byte's value**, if the last of them left a number in a byte. A copied number lies in a byte, or in a cell of
Tensor Memory, which nothing copies on. -/
theorem copied (ad : X.Admitted) (bytes : ∀ p q m, Copies X p q → X.wv q.1 = .num m → (X.space q.2).bits = 8 ∨ ∀ s, ¬Copies X q s)
    {p q : E × I.Loc} (chain : Relation.ReflTransGen (Copies X) p q) (first : (X.space p.2).bits = 8) (last : (X.space q.2).bits = 8)
    (num : (X.wv q.1).obj = false) (start : (X.wv p.1).obj = false → Leaves X p.1 p.2 v) : Leaves X q.1 q.2 v := by
  induction chain with
  | refl => exact start num
  | @tail b c rest step ih =>
    obtain ⟨r,n,rf,from_,to_,same⟩ := moved step
    rw [same] at num
    obtain ⟨data,part⟩ := read_byte ad num from_ rf
    have wide : (X.space b.2).bits = 8 := by
      rcases Relation.ReflTransGen.cases_tail rest with eq | ⟨a,_,into⟩
      · rw [eq]; exact first
      obtain ⟨r',_,rf',_,_,same'⟩ := moved into
      rcases ad.wf.rv_wf r' (ad.wf.rf_wf _ _ _ rf').2.1 with ⟨bad,-⟩|⟨⟨m,eq,-⟩,-⟩
      · rw [← same',data] at bad; cases bad
      exact (bytes _ _ m into (same'.trans eq)).resolve_right fun no => no _ step
    exact ⟨n,to_,by rw [same]; exact part v wide (ih wide data)⟩

/-- **What a supplied byte of a read is**: the launch's byte, or zero past the tensor's edge. -/
theorem supplied (ad : X.Admitted) (bytes : ∀ p q m, Copies X p q → X.wv q.1 = .num m → (X.space q.2).bits = 8 ∨ ∀ s, ¬Copies X q s)
    {g : Option I.Loc} (sup : Supplied X r n g) (num : (X.rv r).obj = false) (wide : ∀ l, X.In r l → (X.space l).bits = 8)
    (launch : ∀ l, g = some l → (X.space l).bits = 8) {b : I.Loc → Nat} (start : ∀ s l, g = some l → X.IsInit s → X.In s l → (X.wv s).obj = false → Leaves X s l (b l)) :
    (X.rv r).part 8 n = some ((g.map b).getD 0) := by
  obtain ⟨w,l,at_,rf,from_⟩ := sup
  obtain ⟨data,part⟩ := read_byte ad num at_ rf
  have here := wide l (List.mem_of_getElem? at_)
  cases g with
  | some g =>
    obtain ⟨s,init,holds,chain⟩ := from_
    exact part _ here (copied ad bytes chain (launch g rfl) here data (start s g rfl init holds))
  | none =>
    obtain ⟨i,fp,_,ev⟩ := from_
    have mem : l ∈ X.fp w := (ad.wf.rf_wf _ _ _ rf).2.2.1
    obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp mem
    exact part _ here ⟨p,hp,by simp [Exec.wv,Exec.acc?,ev,Val.part,bits]⟩

/-- A number's four low bytes in order make its low word. -/
theorem four_bytes {y : Nat} {f : Nat → Nat} (parts : ∀ t < 4, (Val.num y).part 8 t = some (f t)) :
    y % 2^32 = f 0 + 2^8*f 1 + 2^16*f 2 + 2^24*f 3 := by
  have h (t) (ht : t < 4) : y / 2^(8*t) % 2^8 = f t := by simpa [Val.part,bits] using parts t ht
  have h₀ := h 0 (by decide); have h₁ := h 1 (by decide); have h₂ := h 2 (by decide); have h₃ := h 3 (by decide)
  norm_num at h₀ h₁ h₂ h₃ ⊢
  omega

theorem same_word {n v k : Nat} (hn : n < 256 ^ k) (hv : v < 256 ^ k) (e : ∀ i < k, v / 256 ^ i % 256 = n / 256 ^ i % 256) : v = n := by
  induction k generalizing n v with
  | zero => rw [pow_zero] at hn hv; omega
  | succ k ih =>
    rw [pow_succ] at hn hv
    have low := e 0 (Nat.succ_pos _)
    have := ih (n := n / 256) (v := v / 256) (by omega) (by omega) fun i hi => by
      have := e (i+1) (by omega); rwa [pow_succ',← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at this
    rw [pow_zero] at low; omega

/-- **Bytes end holding the word whose bytes their last writes left.** -/
theorem ends_word {ls : List I.Loc} {n : Nat} (ad : X.Admitted) (small : n < 256 ^ ls.length) (last : ∀ i l, ls[i]? = some l → (X.space l).bits = 8 ∧
    ∃ w, (X.Writes w ∧ X.In w l ∧ ∀ e, X.Writes e → X.In e l → ¬X.co w e) ∧ (X.wv w).obj = false ∧ (X.fp w).Nodup ∧ Leaves X w l (n / 256 ^ i % 256)) :
    ∀ v, Ends X ls v ↔ v = n := by
  have size : 2 ^ (ls.map fun l => (X.space l).bits).sum = 256 ^ ls.length := by
    have all : ls.map (fun l => (X.space l).bits) = List.replicate ls.length 8 := by
      refine List.eq_replicate_iff.mpr ⟨List.length_map _,fun b hb => ?_⟩
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
      exact (last i l hi).1
    rw [all,List.sum_replicate,smul_eq_mul,Nat.mul_comm,pow_mul]; norm_num
  refine fun v => ⟨?_,?_⟩
  · rintro (⟨bad,-⟩ | ⟨⟨_,eq,lt⟩,parts⟩)
    · cases bad
    cases eq
    refine same_word small (size ▸ lt) fun i hi => ?_
    have at_ := List.getElem?_eq_getElem hi
    obtain ⟨wide,w,src,_,_,p,hp,val⟩ := last i _ at_
    have := (parts w _ ⟨List.getElem_mem hi,src⟩).2 i p _ at_ hp (by rw [wide]; exact val)
    rw [wide,part_eight] at this; exact Option.some.inj this
  rintro rfl
  refine .inr ⟨⟨_,rfl,size ▸ small⟩,fun w' l ⟨mem,wr,at_,end'⟩ => ?_⟩
  -- the last write of a byte is one
  have only {i : Nat} (hi : ls[i]? = some l) : (X.wv w').obj = false ∧ (X.fp w').Nodup ∧ Leaves X w' l (v / 256 ^ i % 256) := by
    obtain ⟨_,w,src,facts⟩ := last i l hi
    obtain rfl : w = w' := by
      by_contra no
      rcases ad.wf.co_total _ _ src.1 wr ⟨l,src.2.1,at_⟩ no with c | c
      · exact src.2.2 _ wr at_ c
      · exact end' _ src.1 src.2.1 c
    exact facts
  obtain ⟨_,hi⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨(only hi).1,fun i j x hi hj hx => ?_⟩
  obtain ⟨_,once,p,hp,val⟩ := only hi
  rw [(last i l hi).1] at hx ⊢
  obtain ⟨a,ha⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨c,hc⟩ := List.getElem?_eq_some_iff.mp hj
  obtain rfl := (List.Nodup.getElem_inj_iff once).mp (ha.trans hc.symm)
  rw [part_eight,← val,hx]

end Lachesis.Fp4.Numeric
