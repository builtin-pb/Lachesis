import Proofs.Snapshot.Fp8Gemm.Result.Target
import Proofs.Kit.Value.Observe

/-! # A copied byte keeps its value

Whoever reads a number reads numbers alone, so the chain of copies behind it moved numbers, byte by byte. A byte that the
launch supplies through copies therefore has the value it had in the launch's memory, and a padded one is zero. -/
namespace Lachesis.Gemm.Numeric
open Result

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

/-- **Copies carry a byte's value**, if the last of them left a number. -/
theorem copied (ad : X.Admitted) (bytes : ∀ p q m, Copies X p q → X.wv q.1 = .num m → (X.space q.2).bits = 8)
    {p q : E × I.Loc} (chain : Relation.ReflTransGen (Copies X) p q) (first : (X.space p.2).bits = 8)
    (num : (X.wv q.1).obj = false) (start : (X.wv p.1).obj = false → Leaves X p.1 p.2 v) :
    Leaves X q.1 q.2 v ∧ (X.space q.2).bits = 8 := by
  induction chain with
  | refl => exact ⟨start num,first⟩
  | @tail b c rest step ih =>
    obtain ⟨r,n,rf,from_,to_,same⟩ := moved step
    rw [same] at num
    obtain ⟨m,isNum⟩ : ∃ m, X.rv r = .num m := by
      rcases ad.wf.rv_wf r (ad.wf.rf_wf _ _ _ rf).2.1 with ⟨bad,-⟩|⟨⟨m,eq,-⟩,-⟩
      · rw [num] at bad; cases bad
      exact ⟨m,eq⟩
    refine ⟨?_,bytes _ _ m step (same.trans isNum)⟩
    obtain ⟨data,part⟩ := read_byte ad num from_ rf
    exact ⟨n,to_,by rw [same]; exact part v (ih data).2 (ih data).1⟩

/-- **What a supplied byte of a read is**: the launch's byte, or zero past the tensor's edge. -/
theorem supplied (ad : X.Admitted) (bytes : ∀ p q m, Copies X p q → X.wv q.1 = .num m → (X.space q.2).bits = 8)
    {g : Option I.Loc} (sup : Supplied X r n g) (num : (X.rv r).obj = false) (pad : g = none → ∀ l, X.In r l → (X.space l).bits = 8)
    (launch : ∀ l, g = some l → (X.space l).bits = 8) {b : I.Loc → Nat} (start : ∀ s l, g = some l → X.IsInit s → X.In s l → (X.wv s).obj = false → Leaves X s l (b l)) :
    (X.rv r).part 8 n = some ((g.map b).getD 0) := by
  obtain ⟨w,l,at_,rf,from_⟩ := sup
  obtain ⟨data,part⟩ := read_byte ad num at_ rf
  cases g with
  | some g =>
    obtain ⟨s,init,holds,chain⟩ := from_
    have := copied ad bytes chain (launch g rfl) data (start s g rfl init holds)
    exact part _ this.2 this.1
  | none =>
    obtain ⟨i,fp,_,ev⟩ := from_
    have mem : l ∈ X.fp w := (ad.wf.rf_wf _ _ _ rf).2.2.1
    obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp mem
    exact part _ (pad rfl l (List.mem_of_getElem? at_)) ⟨p,hp,by simp [Exec.wv,Exec.acc?,ev,Val.part,bits]⟩

/-- A number's four low bytes in order make its low word. -/
theorem four_bytes {y : Nat} {f : Nat → Nat} (parts : ∀ t < 4, (Val.num y).part 8 t = some (f t)) :
    y % 2^32 = f 0 + 2^8*f 1 + 2^16*f 2 + 2^24*f 3 := by
  have h (t) (ht : t < 4) : y / 2^(8*t) % 2^8 = f t := by simpa [Val.part,bits] using parts t ht
  have h₀ := h 0 (by decide); have h₁ := h 1 (by decide); have h₂ := h 2 (by decide); have h₃ := h 3 (by decide)
  norm_num at h₀ h₁ h₂ h₃ ⊢
  omega

/-- **Two bytes end holding one word**: the one their last writes left. -/
theorem ends_two {l₀ l₁ : I.Loc} {w₀ w₁ : E} {b₀ b₁ : Nat} (ad : X.Admitted) (ne : l₀ ≠ l₁) (wide : (X.space l₀).bits = 8 ∧ (X.space l₁).bits = 8)
    (last₀ : X.Writes w₀ ∧ X.In w₀ l₀ ∧ ∀ e, X.Writes e → X.In e l₀ → ¬X.co w₀ e) (last₁ : X.Writes w₁ ∧ X.In w₁ l₁ ∧ ∀ e, X.Writes e → X.In e l₁ → ¬X.co w₁ e)
    (data : (X.wv w₀).obj = false ∧ (X.wv w₁).obj = false) (once : (X.fp w₀).Nodup ∧ (X.fp w₁).Nodup)
    (left₀ : Leaves X w₀ l₀ b₀) (left₁ : Leaves X w₁ l₁ b₁) (small : b₀ < 256 ∧ b₁ < 256) : ∀ v, Ends X [l₀,l₁] v ↔ v = b₀+256*b₁ := by
  have only {l : I.Loc} {w e : E} (a : X.Writes w ∧ X.In w l ∧ ∀ e, X.Writes e → X.In e l → ¬X.co w e)
      (b : X.Writes e ∧ X.In e l ∧ ∀ e', X.Writes e' → X.In e' l → ¬X.co e e') : e = w := by
    by_contra no
    rcases ad.wf.co_total _ _ a.1 b.1 ⟨l,a.2.1,b.2.1⟩ (Ne.symm no) with c|c
    · exact a.2.2 _ b.1 b.2.1 c
    exact b.2.2 _ a.1 a.2.1 c
  have place {w : E} {l : I.Loc} {b j : Nat} {x : Nat} (once : (X.fp w).Nodup) (left : Leaves X w l b) (at_ : (X.fp w)[j]? = some l)
      (part : (X.wv w).part 8 j = some x) : x = b := by
    obtain ⟨p,hp,val⟩ := left
    obtain ⟨a,ha⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨c,hc⟩ := List.getElem?_eq_some_iff.mp at_
    obtain rfl := (List.Nodup.getElem_inj_iff once).mp (ha.trans hc.symm)
    exact Option.some.inj (part.symm.trans val)
  have bit (v i : Nat) : (Val.num v).part 8 i = some (v/256^i%256) := part_eight v i
  intro v
  constructor
  · rintro (⟨bad,-⟩|⟨⟨_,eq,lt⟩,parts⟩)
    · cases bad
    cases eq
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,wide.1,wide.2] at lt
    obtain ⟨p,hp,val⟩ := id left₀
    obtain ⟨p',hp',val'⟩ := id left₁
    have h₀ := (parts w₀ l₀ ⟨List.mem_cons_self,last₀⟩).2 0 p b₀ rfl hp (by rw [wide.1]; exact val)
    have h₁ := (parts w₁ l₁ ⟨by simp,last₁⟩).2 1 p' b₁ rfl hp' (by rw [wide.2]; exact val')
    rw [wide.1,bit] at h₀
    rw [wide.2,bit] at h₁
    have h₀ := Option.some.inj h₀
    have h₁ := Option.some.inj h₁
    norm_num at h₀ h₁ lt
    omega
  rintro rfl
  refine .inr ⟨⟨_,rfl,by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,wide.1,wide.2]; norm_num; omega⟩,fun w l src => ?_⟩
  obtain ⟨mem,last⟩ := src
  rcases (by simpa using mem : l = l₀ ∨ l = l₁) with rfl|rfl
  · obtain rfl := only last₀ last
    refine ⟨data.1,fun i j x hi hj hx => ?_⟩
    rw [wide.1] at hx ⊢
    rw [place once.1 left₀ hj hx,bit]
    rcases i with _|_|i
    · congr 1; norm_num; omega
    · exact absurd (Option.some.inj hi).symm ne
    · cases hi
  obtain rfl := only last₁ last
  refine ⟨data.2,fun i j x hi hj hx => ?_⟩
  rw [wide.2] at hx ⊢
  rw [place once.2 left₁ hj hx,bit]
  rcases i with _|_|i
  · exact absurd (Option.some.inj hi) ne
  · congr 1; norm_num; omega
  cases hi

end Lachesis.Gemm.Numeric
