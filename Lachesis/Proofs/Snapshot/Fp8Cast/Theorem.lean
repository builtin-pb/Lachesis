import Proofs.Snapshot.Fp8Cast.Output
import Proofs.Snapshot.Fp8Cast.Rounding
import Proofs.Kit.Value.Observe

/-! # How far the FP8 tensor is from the input

Multiply a stored FP8 number by the stored `scaleInv` and the input element comes back to within 6 %, or to within
0.001/scale where that is more; an element beyond ±448/scale comes back as ±448/scale; and `amax` ends as exactly the
largest magnitude seen, so a scale of 448/`amax` or less clips nothing. -/

namespace Lachesis.Cast
open Front Flow Pipeline Exec
open Lachesis.Float (bf16 f32 e4m3 Ex val level level_fin level_nonneg)

/-- The number in the `k` bytes at address `a` when the kernel starts, and that they end holding `w`. -/
def word (ℓ : KLaunch) (d : KDecoded) (a k : Nat) : Nat :=
  bytesNum ((List.range k).map fun j => ((ℓ.allocLoc 1 (a+j)).map (ℓ.init d)).getD .leftover)
def EndsWith (ℓ : KLaunch) {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (a k w : Nat) : Prop :=
  ∃ ls, bytesAt ℓ a k = some ls ∧ ∀ v, Ends X ls v ↔ v = w

/-- The scale: the launch's float, or 1 where the host passes none. -/
def scaleWord (ℓ : KLaunch) (d : KDecoded) : Nat := if scale ℓ = 0 then one else word ℓ d (scale ℓ) 4

/-- `x`, cut to what FP8 can hold at scale `S`: ±448/S. -/
noncomputable def clipped (S x : ℝ) : ℝ := max (-(448/S)) (min (448/S) x)

/-- A scale of 448/A or less clips no element of magnitude up to A. -/
theorem clipped_eq {S x : ℝ} (h : |x| ≤ 448/S) : clipped S x = x := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  rw [clipped,min_eq_right hi,max_eq_right lo]

/-- **What the output is worth.** With `S` the scale, `w` what `scaleInv` ends as and `v` what an element of `output`
ends as: `v · w` is the element, clipped, to within 6 % or 0.001/S; an infinity becomes ±448 and a NaN a NaN. `amax`
ends as the largest of its old value, a magnitude, and the elements' magnitudes, a NaN counting for nothing. -/
def Accurate (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) : Prop :=
  let S := val f32 (scaleWord ℓ d)
  let x := fun i => bf16.ex false (word ℓ d (input ℓ + 2*i) 2)
  ∃ w, EndsWith ℓ X (scaleInv ℓ) 4 w ∧ (f32.ex false w).fin = true ∧
    (∀ i < N ℓ, ∃ v, EndsWith ℓ X (output ℓ + i) 1 v ∧ match x i with
      | .num .. => (e4m3.ex false v).fin = true ∧
          |val e4m3 v * val f32 w - clipped S (x i).toRat| ≤ max (6/100 * |clipped S (x i).toRat|) (1/1000 / S)
      | .inf neg => val e4m3 v = if neg then -448 else 448
      | .nan _ => e4m3.ex false v = .nan false) ∧
    (amax ℓ ≠ 0 → 0 ≤ level (f32.ex false (word ℓ d (amax ℓ) 4)) → ∃ A, EndsWith ℓ X (amax ℓ) 4 A ∧
      IsGreatest ({level (f32.ex false (word ℓ d (amax ℓ) 4))} ∪ {m | ∃ i < N ℓ, m = level ((x i).withSign false)}) (level (f32.ex false A)))

/-! ## Bytes that copies carry -/

section Bytes
variable {I : Ids} [I.One] {E : Type} {X : Exec I E}

/-- A read's byte is its source's, where bytes hold numbers. -/
theorem byte_of {r w : E} {l : I.Loc} (ad : X.Admitted) {n m : Nat} (rv : X.rv r = .num n) (wv : X.wv w = .num m) (hf : X.rf w l r)
    (wide : (X.space l).bits = 8) {i j : Nat} (hi : (X.fp r)[i]? = some l) (hj : (X.fp w)[j]? = some l) : n / 256^i % 256 = m / 256^j % 256 := by
  rcases ad.wf.rv_wf r (ad.wf.rf_wf _ _ _ hf).2.1 with ⟨o,-⟩|⟨-,parts⟩
  · rw [rv] at o; cases o
  have := (parts w l hf).2 i j _ hi hj (by rw [wv,wide,part_eight])
  rw [rv,wide,part_eight] at this
  exact Option.some.inj this

/-- A write that is the last at its bytes, and holds a number that fits, is what they end holding. -/
theorem ends_whole {w : E} {ls : List I.Loc} {n : Nat} (ad : X.Admitted) (last : ∀ l ∈ ls, X.Writes w ∧ X.In w l ∧ ∀ w', X.In w' l → ¬X.co w w')
    (hf : X.fp w = ls) (wv : X.wv w = .num n) (lt : n < 2^(8*ls.length)) (wide : ∀ l ∈ ls, (X.space l).bits = 8) (nd : ls.Nodup) :
    ∀ v, Ends X ls v ↔ v = n := by
  refine returns_whole (w := w) (fun x l => ?_) hf wv lt wide nd
  constructor
  · rintro ⟨mem,wr,hin,top⟩
    refine ⟨?_,mem⟩
    obtain ⟨wr',hin',top'⟩ := last l mem
    by_contra ne
    rcases ad.wf.co_total _ _ wr wr' ⟨l,hin,hin'⟩ ne with c|c
    · exact top _ wr' hin' c
    · exact top' _ hin c
  · rintro ⟨rfl,mem⟩
    obtain ⟨wr,hin,top⟩ := last l mem
    exact ⟨mem,wr,hin,fun e _ he => top e he⟩

end Bytes

theorem _root_.Lachesis.Float.e4m3_ex_mod (v : Nat) : e4m3.ex false (v % 256) = e4m3.ex false v := by
  have h : e4m3.model (v % 256) = e4m3.model v := by
    simp only [Float.Fmt.model,show e4m3.low = 0 from rfl,pow_zero,Nat.div_one]
    exact FloatLib.Floats.Formats.BinaryInterchange.Model.ofNatBits_toNatBits (.ofNatBits (fmt := e4m3.toFloatFormat) v)
  simp only [Float.Fmt.ex,Float.Fmt.decode,h]

/-! ## The launch's numbers -/

section Launch
variable {ℓ : KLaunch}

theorem bytes_at {a k : Nat} (all : ∀ j < k, (ℓ.allocLoc 1 (a+j)).isSome) : bytesAt ℓ a k = some (gls ℓ a k) :=
  Front.mapM_some fun j hj => gl_loc (all j (List.mem_range.mp hj))

theorem gls_nodup {a k : Nat} (all : ∀ j < k, (ℓ.allocLoc 1 (a+j)).isSome) : (gls ℓ a k).Nodup :=
  List.Nodup.map_on (fun i hi j hj eq => by have := gl_inj (all i (List.mem_range.mp hi)) (all j (List.mem_range.mp hj)) eq; omega) List.nodup_range

/-- A buffer that holds values holds bytes, and the number there is theirs. -/
theorem word_byte {p : Nat × Nat} (held : Held ℓ program p) {a k : Nat} (inside : p.1 ≤ a ∧ a + k ≤ p.1 + p.2) : word ℓ program a k < 256^k ∧
    ∀ j < k, ℓ.init program (gl ℓ (a+j)) = .num (word ℓ program a k / 256^j % 256) := by
  have byte : ∀ j < k, ∃ x < 256, ((ℓ.allocLoc 1 (a+j)).map (ℓ.init program)).getD .leftover = .num x ∧ ℓ.init program (gl ℓ (a+j)) = .num x := by
    intro j lt
    obtain ⟨l,hl,ne⟩ := Option.any_eq_true .. |>.mp (held (a + j - p.1) (by omega))
    rw [show p.1 + (a + j - p.1) = a + j by omega] at hl
    obtain ⟨i,A,hA,-,-,rfl⟩ := allocLoc_byte hl
    rw [gl,hl]
    simp only [KLaunch.init,Loc.init,hA,Option.bind_some,Option.map_some,Option.getD_some] at ne ⊢
    cases hx : A.init (a + j - A.base) with
    | none => simp [hx] at ne
    | some x => exact ⟨x.val,x.isLt,by simp,by simp⟩
  have nums : ∀ v ∈ (List.range k).map (fun j => ((ℓ.allocLoc 1 (a+j)).map (ℓ.init program)).getD .leftover), ∃ x < 256, v = .num x := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    obtain ⟨x,hx,eq,-⟩ := byte j (List.mem_range.mp hj)
    exact ⟨x,hx,eq⟩
  refine ⟨(bytesNum_lt nums).trans_eq (by simp),fun j lt => ?_⟩
  obtain ⟨x,-,eq,eq'⟩ := byte j lt
  rw [eq',← eq]
  exact bytesNum_byte nums j _ (by simp [lt])

/-- A number below `256^k` is known by its bytes. -/
theorem num_eq {n m k : Nat} (hn : n < 256^k) (hm : m < 256^k) (h : ∀ j < k, n / 256^j % 256 = m / 256^j % 256) : n = m := by
  have := mod_of_bytes n m k h
  rwa [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm] at this

variable {runs : Thread ℓ → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
  {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)}

namespace Play
variable (pl : Play h inputs tape G name)
include pl

theorem gl_bits (a : Nat) : (G.space (gl ℓ a)).bits = 8 := by
  obtain ⟨_,_,f⟩ := gl_form (ℓ := ℓ) a; rw [pl.part.space,f]; rfl

/-- A byte read from the launch's memory. -/
theorem init_byte {s r : E} {l : Loc} {x n t : Nat} (init : G.IsInit s) (hs : G.rf s l r) (byte : ℓ.init program l = .num (x / 256^t % 256))
    (wide : (G.space l).bits = 8) (rv : G.rv r = .num n) {j : Nat} (at_ : (G.fp r)[j]? = some l) : n / 256^j % 256 = x / 256^t % 256 := by
  have hin := (pl.ad.wf.rf_wf _ _ _ hs).2.2.1
  have fs : (G.fp s)[0]? = some l := by
    obtain ⟨_,_,he⟩ := init
    simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hin
    simp [Exec.fp,he,hin]
  rw [byte_of pl.ad rv ((pl.part.init init hin).trans byte) hs wide at_ fs]; simp

/-- **A thread's element is the launch's.** -/
theorem fetched_word {i : Nat} (hi : i < N ℓ) {r : E} {x : Nat} (f : Fetched ℓ G i r) (rv : G.rv r = .num x) (lt : x < 256^2)
    (wide : ∀ l ∈ G.fp r, (G.space l).bits = 8) : x = word ℓ program (input ℓ + 2*i) 2 := by
  obtain ⟨small,byte⟩ := word_byte (h.held pl.casts (input ℓ,2 * N ℓ) (.head _)) (a := input ℓ + 2*i) (k := 2) (by dsimp only; omega)
  refine num_eq lt small fun t ht => ?_
  obtain ⟨s,g,w,l,init,loc,⟨r₀,n,f',fp,hw,src,dst,hs⟩,at_,hf⟩ := f.2 t ht
  obtain rfl : g = gl ℓ (input ℓ + 2*i + t) := by rw [gl,loc]; rfl
  have copy : G.wv w = G.rv r₀ := by simp [Exec.wv,Exec.acc?,hw]
  have mem := List.mem_of_getElem? at_
  -- the copy's read returned numbers, since the thread's did
  obtain ⟨m,hm⟩ : ∃ m, G.rv r₀ = .num m := by
    rcases pl.ad.wf.rv_wf r (pl.ad.wf.rf_wf _ _ _ hf).2.1 with ⟨o,-⟩|⟨-,parts⟩
    · rw [rv] at o; cases o
    have no := (parts w l hf).1
    rw [copy] at no
    rcases pl.ad.wf.rv_wf r₀ (pl.ad.wf.rf_wf _ _ _ hs).2.1 with ⟨o,-⟩|⟨⟨m,hm,-⟩,-⟩
    · rw [no] at o; cases o
    · exact ⟨m,hm⟩
  rw [byte_of pl.ad rv (copy.trans hm) hf (wide l mem) at_ (by simpa [Exec.fp,hw] using dst),
    pl.init_byte init hs (byte t ht) (pl.gl_bits _) hm src]

/-- The word a read of the launch's float returns. -/
theorem launched_word {a : Nat} {p : Nat × Nat} (held : Held ℓ program p) (inside : p.1 ≤ a ∧ a + 4 ≤ p.1 + p.2) {r : E} {y : Nat} (f : Launched ℓ G a r) (rv : G.rv r = .num y)
    (lt : y < 256^4) : y = word ℓ program a 4 := by
  obtain ⟨small,byte⟩ := word_byte held inside
  refine num_eq lt small fun t ht => ?_
  obtain ⟨s,g,init,loc,at_,hs⟩ := f.2 t ht
  obtain rfl : g = gl ℓ (a + t) := by rw [gl,loc]; rfl
  exact pl.init_byte init hs (byte t ht) (pl.gl_bits _) rv at_

/-- A copy moves bytes. -/
theorem unit_wide {w f : E} {b : Access Loc E .unit} (he : G.ev w = .unit f b) {l : Loc} (hl : G.In w l) : (G.space l).bits = 8 := by
  have real : ¬G.IsInit w := by rintro ⟨_,_,h⟩; rw [he] at h; cases h
  have fw : G.fp w = b.fp := by rw [Exec.fp,he]
  have hl : l ∈ G.fp w := hl
  cases pl.place real hl with
  | word hf obj =>
    obtain ⟨_,_,_,_,_,_,_,b0,row,-,-,hb,eq⟩ := (story h inputs tape).unit_cases pl.part he
    obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp hb
    have mem : l ∈ b0.fp := by rw [← congrArg Access.fp eq,← fw]; exact hl
    obtain ⟨_,_,loc⟩ := Act.unit_places row.record _ (List.mem_of_getElem? hu) _ (List.mem_of_getElem? hb) _ mem
    obtain rfl := List.mem_singleton.mp (hf ▸ hl)
    rcases obj with ⟨_,_,_,rfl⟩|⟨_,rfl⟩
    · exact ((locate_object loc).2 _ _ _ rfl).elim
    · exact ((locate_object loc).1 _ _ rfl).elim
  | param _ o => obtain ⟨_,h'⟩ := Own.ev o; rw [he] at h'; cases h'
  | shared hi fe _ => exact pl.shared_bits hi _ (fe ▸ hl)
  | input _ _ fe | output fe => obtain ⟨_,_,rfl⟩ := gls_at (fe ▸ hl); exact pl.gl_bits _

omit pl in
/-- A number read of bytes fits them. -/
theorem _root_.Lachesis.Cast.read_lt (ad : G.Admitted) {r : E} {n : Nat} (rd : G.Reads r) (rv : G.rv r = .num n) (wide : ∀ l ∈ G.fp r, (G.space l).bits = 8) :
    n < 256^(G.fp r).length := by
  rcases ad.wf.rv_wf r rd with ⟨o,-⟩|⟨⟨m,hm,lt⟩,-⟩
  · rw [rv] at o; cases o
  · rw [rv] at hm; cases hm
    rwa [width_sum wide,pow_mul] at lt

theorem fetched_num {i : Nat} (hi : i < N ℓ) {r : E} {x : Nat} (f : Fetched ℓ G i r) (rv : G.rv r = .num x) :
    x = word ℓ program (input ℓ + 2*i) 2 := by
  have wide : ∀ l ∈ G.fp r, (G.space l).bits = 8 := by
    intro l hl
    obtain ⟨t,lt,eq⟩ := List.mem_iff_getElem.mp hl
    obtain ⟨_,_,w,l',_,_,⟨_,_,_,_,hw,_⟩,at_,hf⟩ := f.2 t (f.1 ▸ lt)
    obtain rfl : l' = l := by rw [List.getElem?_eq_getElem lt,eq] at at_; exact (Option.some.inj at_).symm
    exact pl.unit_wide hw (pl.ad.wf.rf_wf _ _ _ hf).2.2.1
  have rd : G.Reads r := by
    obtain ⟨_,_,_,_,_,_,_,_,hf⟩ := f.2 0 (by decide)
    exact (pl.ad.wf.rf_wf _ _ _ hf).2.1
  exact pl.fetched_word hi f rv (f.1 ▸ read_lt pl.ad rd rv wide) wide

/-- The magnitude of element `i`, a NaN's below all. -/
noncomputable def _root_.Lachesis.Cast.absAt (ℓ : KLaunch) (i : Nat) : EReal := level ((bf16.ex false (word ℓ program (input ℓ + 2*i) 2)).withSign false)

/-- **What `Largest` finds is the largest**, or 0 where nothing is more. -/
theorem largest_level {A : Set Nat} {v : Nat} (g : Largest ℓ G A v) : (∀ i ∈ A, i < N ℓ) → v ≤ 0x7f800000 ∧
    (∀ i ∈ A, absAt ℓ i ≤ level (f32.ex false v)) ∧ (level (f32.ex false v) = 0 ∨ ∃ i ∈ A, level (f32.ex false v) = absAt ℓ i) := by
  refine g (fun A v => (∀ i ∈ A, i < N ℓ) → v ≤ 0x7f800000 ∧ (∀ i ∈ A, absAt ℓ i ≤ level (f32.ex false v)) ∧
    (level (f32.ex false v) = 0 ∨ ∃ i ∈ A, level (f32.ex false v) = absAt ℓ i)) ?_ ?_ ?_
  · exact fun _ => ⟨by decide,nofun,.inl (by rw [level_fin (by decide)]; exact_mod_cast Float.f32_zero)⟩
  · intro B a i r x m v ih f rv mag lar inside
    obtain ⟨ha,all,top⟩ := ih fun j hj => inside j (.inr hj)
    obtain rfl := pl.fetched_num (inside i (.inl rfl)) f rv
    obtain ⟨lm,nn⟩ := magnitude_level mag
    have hm : m < 2^32 := by obtain ⟨_,_,g⟩ := mag; exact AluOp.gives_f32_lt g
    obtain ⟨eq,-⟩ := larger_level (by omega) hm lar
    refine ⟨larger_le ha hm lar (nn.imp_right (·.2)),?_,?_⟩
    · rintro j (rfl|hj)
      · rw [eq,lm]; exact le_sup_right
      · rw [eq]; exact (all j hj).trans le_sup_left
    · rcases le_total (level (f32.ex false m)) (level (f32.ex false a)) with le|le
      · rw [eq,sup_eq_left.mpr le]
        exact top.imp_right fun ⟨j,hj,e⟩ => ⟨j,.inr hj,e⟩
      · rw [eq,sup_eq_right.mpr le]
        exact .inr ⟨i,.inl rfl,lm⟩
  · intro B C a b v ih ih' lar inside
    obtain ⟨ha,all,top⟩ := ih fun j hj => inside j (.inl hj)
    obtain ⟨hb,all',top'⟩ := ih' fun j hj => inside j (.inr hj)
    obtain ⟨eq,-⟩ := larger_level (by omega) (by omega) lar
    refine ⟨larger_le ha (by omega) lar (.inl hb),?_,?_⟩
    · rintro j (hj|hj)
      · rw [eq]; exact (all j hj).trans le_sup_left
      · rw [eq]; exact (all' j hj).trans le_sup_right
    · rcases le_total (level (f32.ex false b)) (level (f32.ex false a)) with le|le
      · rw [eq,sup_eq_left.mpr le]; exact top.imp_right fun ⟨j,hj,e⟩ => ⟨j,.inl hj,e⟩
      · rw [eq,sup_eq_right.mpr le]; exact top'.imp_right fun ⟨j,hj,e⟩ => ⟨j,.inr hj,e⟩

/-- **Along the updates of `amax`** each leaves the larger of what it found and its block's maximum. -/
theorem climb {A : Finset E} (mem : ∀ e, e ∈ A ↔ ∃ u, Raises (story h inputs tape) G name u e) (U : G.Updates (gls ℓ (amax ℓ) 4) A)
    (peak : ∀ e ∈ A, ∀ v, G.upd? e = some (.atom (.alu (.max 32 true)) [v] 4) → Largest ℓ G {i | i / 16384 = G.ctaOf e} v) :
    ∀ (us : List E) (o : Nat), us ≠ [] → (∀ e ∈ us, e ∈ A) → us.IsChain (fun w r => ∀ l, G.In r l → G.rf w l r) → o < 2^32 →
      (∀ c, f32.ex false o ≠ .nan c) → 0 ≤ level (f32.ex false o) → (∀ e ∈ us.head?, G.rv e = .num o) →
      ∃ v, (∀ e ∈ us.getLast?, G.wv e = .num v) ∧ v ≤ 0x7f800000 ∧
        IsGreatest ({level (f32.ex false o)} ∪ {m | ∃ e ∈ us, ∃ i : Nat, i / 16384 = G.ctaOf e ∧ m = absAt ℓ i}) (level (f32.ex false v)) := by
  intro us
  induction us with
  | nil => intro _ ne; exact (ne rfl).elim
  | cons e us ih =>
    intro o _ all chain ho no pos first
    have eA := all e (.head _)
    have rv := first e (by simp)
    obtain ⟨u,τ,_,lead,oe⟩ := (mem e).mp eA
    obtain ⟨_,he⟩ := Own.ev oe
    have cta : G.ctaOf e = u.val := oe.cta pl.part
    have g := peak e eA _ (by simp [Exec.upd?,Exec.acc?,he,Op.mapR]; rfl)
    obtain ⟨hb,above,top⟩ := pl.largest_level g fun i hi => by
      have : i / 16384 = u.val := hi.trans cta
      have := h.cta (u,τ); dsimp only at this; omega
    obtain ⟨small,lev⟩ := atom_level ho no hb
    have wv : G.wv e = .num (AtomOp.apply (.alu (.max 32 true)) o [(story h inputs tape).ρ (u,τ) 1088 % 2^32]) := by
      simp only [Exec.rv,Exec.acc?,he,Op.mapR,Option.bind_some,Op.rv?,Option.getD_some] at rv
      subst rv
      simp only [Exec.wv,Exec.acc?,he,Op.mapR,Upd.eval,Option.getD_some,Nat.mod_eq_of_lt (show o < 2^(8*4) from ho)]
      congr 1
      exact Nat.mod_eq_of_lt (small.trans_lt (by decide))
    generalize AtomOp.apply (.alu (.max 32 true)) o [(story h inputs tape).ρ (u,τ) 1088 % 2^32] = o' at small lev wv
    generalize (story h inputs tape).ρ (u,τ) 1088 % 2^32 = b at lev above top
    -- what this update leaves is the largest so far
    have here : IsGreatest ({level (f32.ex false o)} ∪ {m | ∃ i : Nat, i / 16384 = G.ctaOf e ∧ m = absAt ℓ i}) (level (f32.ex false o')) := by
      rw [lev]
      refine ⟨?_,?_⟩
      · rcases le_total (level (f32.ex false b)) (level (f32.ex false o)) with le|le
        · rw [sup_eq_left.mpr le]; exact .inl rfl
        · rw [sup_eq_right.mpr le]
          rcases top with z|⟨i,hi,e⟩
          · exact .inl (le_antisymm (z ▸ pos) le)
          · exact .inr ⟨i,hi,e⟩
      · rintro m (rfl|⟨i,hi,rfl⟩)
        · exact le_sup_left
        · exact (above i hi).trans le_sup_right
    cases us with
    | nil =>
      refine ⟨o',by simpa using wv,small,here.1.imp_right fun ⟨i,hi,e'⟩ => ⟨e,.head _,i,hi,e'⟩,?_⟩
      rintro m (rfl|⟨e',he',i,hi,rfl⟩)
      · exact here.2 (.inl rfl)
      · obtain rfl : e' = e := by simpa using he'
        exact here.2 (.inr ⟨i,hi,rfl⟩)
    | cons e₂ us =>
      have fA := all e₂ (.tail _ (.head _))
      obtain ⟨from_,chain⟩ := List.isChain_cons_cons.mp chain
      have rv₂ : G.rv e₂ = .num o' := by
        rw [← wv]
        refine pl.ad.rv_eq (U.act _ fA).2.1 from_ ((U.act _ eA).1.trans (U.act _ fA).1.symm) (.inr ⟨_,8,wv,fun l hl => ?_,?_⟩)
        · rw [(U.act _ fA).1] at hl; obtain ⟨_,_,rfl⟩ := gls_at hl; exact pl.gl_bits _
        · rw [(U.act _ fA).1]; exact (small.trans_lt (show 0x7f800000 < 2^32 by decide)).trans_le (by simp [gls])
      obtain ⟨v,last,hv,great⟩ := ih o' (by simp) (fun e he => all e (.tail _ he)) chain (small.trans_lt (by decide))
        (fun c hc => by have := level_nonneg small; rw [hc] at this; exact absurd this (by simp [level])) (level_nonneg small) (by simpa using rv₂)
      refine ⟨v,by simpa using last,hv,?_,?_⟩
      · rcases great.1 with eq|⟨e',he',i,hi,eq⟩
        · rw [Set.mem_singleton_iff.mp eq]
          exact here.1.imp_right fun ⟨i,hi,e'⟩ => ⟨e,.head _,i,hi,e'⟩
        · exact .inr ⟨e',.tail _ he',i,hi,eq⟩
      · rintro m (rfl|⟨e',he',i,hi,rfl⟩)
        · exact (here.2 (.inl rfl)).trans (great.2 (.inl rfl))
        · rcases List.mem_cons.mp he' with rfl|he'
          · exact (here.2 (.inr ⟨i,hi,rfl⟩)).trans (great.2 (.inl rfl))
          · exact great.2 (.inr ⟨e',he',i,hi,rfl⟩)

/-- **`amax` ends as the largest magnitude.** -/
theorem amax_num (done : ∀ (t : Thread ℓ) p a, (p,a) ∈ (story h inputs tape).w t → ∃ i r, (story h inputs tape).Row t i p a r)
    (T : Told ℓ runs) (met : (ℓ.prog program).Met runs) (some_ : amax ℓ ≠ 0) (pos : 0 ≤ level (f32.ex false (word ℓ program (amax ℓ) 4))) :
    ∃ v, EndsWith ℓ G (amax ℓ) 4 v ∧
      IsGreatest ({level (f32.ex false (word ℓ program (amax ℓ) 4))} ∪ {m | ∃ i < N ℓ, m = absAt ℓ i}) (level (f32.ex false v)) := by
  obtain ⟨A,mem,U⟩ := pl.updates some_
  obtain ⟨us,-,all,chain,first,last⟩ := U.chain pl.ad
  have held := h.held pl.casts (amax ℓ,4) (by simp [Cast.read,float?,some_])
  obtain ⟨small,byte⟩ := word_byte held (a := amax ℓ) (k := 4) (by dsimp only; omega)
  have bits {e} (he : e ∈ A) : ∀ l ∈ G.fp e, (G.space l).bits = 8 := fun l hl => by
    rw [(U.act e he).1] at hl; obtain ⟨_,_,rfl⟩ := gls_at hl; exact pl.gl_bits _
  have peak : ∀ e ∈ A, ∀ v, G.upd? e = some (.atom (.alu (.max 32 true)) [v] 4) → Largest ℓ G {i | i / 16384 = G.ctaOf e} v := by
    intro e he v up
    obtain ⟨u,τ,_,lead,o⟩ := (mem e).mp he
    obtain ⟨_,ev⟩ := Own.ev o
    have : (story h inputs tape).ρ (u,τ) 1088 % 2^32 = v := by simpa [Exec.upd?,Exec.acc?,ev,Op.mapR] using up
    rw [← this,show G.ctaOf e = u.val from o.cta pl.part]
    exact (pl.block_max done T met some_ lead).1
  have pos' : 0 < ℓ.nctas := by have := h.blocks; have := h.some_; have := h.whole; omega
  have block (u : Fin ℓ.nctas) : ∃ e ∈ us, G.ctaOf e = u.val := by
    obtain ⟨e,r⟩ := pl.raised done some_ u
    refine ⟨e,(all e).mpr ((mem e).mpr ⟨u,r⟩),?_⟩
    obtain ⟨_,_,_,o⟩ := r; exact o.cta pl.part
  obtain ⟨v,lastv,small',great⟩ := pl.climb mem U peak us (word ℓ program (amax ℓ) 4) (by rintro rfl; obtain ⟨_,he,_⟩ := block ⟨0,pos'⟩; cases he)
    (fun e he => (all e).mp he) chain small (fun c hc => by rw [hc] at pos; exact absurd pos (by simp [level])) pos fun e he => by
      have eA := (all e).mp (List.mem_of_mem_head? he)
      obtain ⟨n,rv⟩ := U.read_num pl.ad e eA
      have len := (U.act e eA).1
      have lt := read_lt pl.ad (U.act e eA).2.1 rv (bits eA)
      rw [len] at lt
      rw [rv]
      congr 1
      refine num_eq (k := 4) (by simpa [gls] using lt) small fun t ht => ?_
      have at_ : (G.fp e)[t]? = some (gl ℓ (amax ℓ + t)) := by rw [len]; simp [gls,ht]
      obtain ⟨s,init,hs⟩ := first e he (gl ℓ (amax ℓ + t)) (List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩)
      exact pl.init_byte init hs (byte t ht) (pl.gl_bits _) rv at_
  have ne : us ≠ [] := by rintro rfl; obtain ⟨_,he,_⟩ := block ⟨0,pos'⟩; cases he
  have lm := List.getLast?_eq_getLast_of_ne_nil ne
  have uA := (all _).mp (List.getLast_mem ne)
  have alloc : ∀ j < 4, (ℓ.allocLoc 1 (amax ℓ + j)).isSome := fun j hj => h.amax_some some_ hj
  refine ⟨v,⟨_,bytes_at alloc,ends_whole pl.ad (w := us.getLast ne) (fun l hl => ⟨(U.act _ uA).2.2.1,by rw [Exec.In,(U.act _ uA).1]; exact hl,
      last _ lm l hl⟩) (U.act _ uA).1 (lastv _ lm) ((small'.trans_lt (show 0x7f800000 < 2^32 by decide)).trans_le (by simp [gls]))
      (fun l hl => by obtain ⟨_,_,rfl⟩ := gls_at hl; exact pl.gl_bits _) (gls_nodup alloc)⟩,?_⟩
  have same : {m | ∃ e ∈ us, ∃ i : Nat, i / 16384 = G.ctaOf e ∧ m = absAt ℓ i} = {m | ∃ i < N ℓ, m = absAt ℓ i} := by
    ext m
    constructor
    · rintro ⟨e,he,i,hi,rfl⟩
      obtain ⟨u,_,_,_,o⟩ := (mem e).mp ((all e).mp he)
      have : G.ctaOf e = u.val := o.cta pl.part
      have at_ : i / 16384 = u.val := hi.trans this
      have := h.cta (u,⟨0,by rw [h.threads]; decide⟩); dsimp only at this
      exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      have := h.blocks; have := h.whole
      obtain ⟨e,he,c⟩ := block ⟨i/16384,by omega⟩
      exact ⟨e,he,i,c.symm,rfl⟩
  rwa [same] at great

/-- The scale a thread multiplies by is the launch's. -/
theorem scale_word {s : E} {y : Nat} (sc : Scale ℓ G s y) : y = scaleWord ℓ program := by
  unfold Scale at sc; unfold scaleWord
  split at sc
  · rw [ite_eq_left ‹_›]; exact sc
  rename_i pass
  rw [ite_eq_right pass]
  obtain ⟨r,-,L,rv⟩ := sc
  have rd : G.Reads r := by obtain ⟨_,_,_,_,_,hf⟩ := L.2 0 (by decide); exact (pl.ad.wf.rf_wf _ _ _ hf).2.1
  refine pl.launched_word (h.held pl.casts (scale ℓ,4) (by simp [Cast.read,float?,pass])) (by dsimp only; omega) L rv
    (L.1 ▸ read_lt pl.ad rd rv fun l hl => ?_)
  obtain ⟨t,lt,eq⟩ := List.mem_iff_getElem.mp hl
  obtain ⟨_,_,_,loc,at_,_⟩ := L.2 t (L.1 ▸ lt)
  rw [List.getElem?_eq_getElem lt,eq] at at_
  cases at_
  rw [show l = gl ℓ (scale ℓ + t) by rw [gl,loc]; rfl]
  exact pl.gl_bits _

/-- **The byte an element of `output` ends holding.** -/
theorem element_byte {i : Nat} (hi : i < N ℓ) (el : Element ℓ G i) :
    ∃ v, EndsWith ℓ G (output ℓ + i) 1 (v % 256) ∧ Cast (word ℓ program (input ℓ + 2*i) 2) (scaleWord ℓ program) v := by
  obtain ⟨s,v,l,w,m,fs,ws,⟨r,n,f,fp,hw,src,dst,rf⟩,loc,⟨ww,hin,top⟩,r',x,y,-,fe,rv,sc,cast⟩ := el
  rw [pl.fetched_num hi fe rv,pl.scale_word sc] at cast
  have some_ : (ℓ.allocLoc 1 (output ℓ + i)).isSome := by rw [loc]; rfl
  obtain rfl : m = gl ℓ (output ℓ + i) := by rw [gl,loc]; rfl
  have real : ¬G.IsInit w := by rintro ⟨_,_,h⟩; rw [hw] at h; cases h
  -- the copy's read returned numbers, since its block stored them
  obtain ⟨⟨k,hk⟩,wide,nd⟩ : (∃ k, G.rv r = .num k) ∧ (G.space l).bits = 8 ∧ (G.fp w).Nodup := by
    have own {t p j fp op} (o : (story h inputs tape).Own G name t p j (.acc ⟨fp,op⟩) w) : False := by
      obtain ⟨_,h'⟩ := Own.ev o; rw [hw] at h'; cases h'
    cases pl.global_write real ww some_ hin with
    | raise _ _ _ o => exact (own o).elim
    | publish _ _ _ o => exact (own o).elim
    | @out t q f' r₁ v' _ hq _ _ h1 h2 =>
      obtain ⟨-,eq⟩ := Event.unit.inj (hw.symm.trans h1)
      obtain rfl : r = r₁ := Op.copy.inj (congrArg Access.op eq)
      have rd : G.Reads r := (unit_reads h2).mpr rfl
      exact ⟨pl.shared_num (u := t.1) (.inl (by omega)) (unit_fp h2) rd,pl.shared_bits (u := t.1) (by omega) _ ((in_unit h2).mp (List.mem_of_getElem? src)),by
        rw [unit_fp h1]; exact gls_nodup fun j hj => h.out_some t hq hj⟩
  have wv : G.wv w = .num k := by rw [← hk]; simp [Exec.wv,Exec.acc?,hw]
  have byte := byte_of pl.ad hk ws rf wide src (j := 0) (by rw [fs]; rfl)
  refine ⟨v,⟨[gl ℓ (output ℓ + i)],bytes_at (k := 1) (by simpa using some_),fun x => ?_⟩,cast⟩
  have key := returns_slice (G := G) (src := fun e l => l ∈ [gl ℓ (output ℓ + i)] ∧ G.Writes e ∧ G.In e l ∧ ∀ e', G.Writes e' → G.In e' l → ¬G.co e e')
    (w := w) (n := k) (y := v % 256) (ls := [gl ℓ (output ℓ + i)]) (fun e l => ?_) wv (by simpa using Nat.mod_lt _ (by decide)) (by simpa using pl.gl_bits _) ?_
  · exact ⟨key.2 x,fun e => e ▸ key.1⟩
  · constructor
    · rintro ⟨mem,wr,hl,top'⟩
      obtain rfl := List.mem_singleton.mp mem
      refine ⟨?_,mem⟩
      by_contra ne
      rcases pl.ad.wf.co_total _ _ wr ww ⟨_,hl,hin⟩ ne with c|c
      · exact top' _ ww hin c
      · exact top _ hl c
    · rintro ⟨rfl,mem⟩
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨mem,ww,hin,fun e _ he => top e he⟩
  · rintro j a ha
    obtain ⟨rfl,rfl⟩ : j = 0 ∧ a = gl ℓ (output ℓ + i) := by cases j <;> simp at ha; exact ⟨rfl,ha.symm⟩
    have dst : (G.fp w)[n]? = some (gl ℓ (output ℓ + i)) := by simpa [Exec.fp,hw] using dst
    refine ⟨⟨n,dst⟩,fun p hp => ?_⟩
    obtain rfl := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hp).1 nd).mp (hp.trans dst.symm)
    rw [part_eight,part_eight,byte]; simp

end Play
end Launch

/-- **What every complete execution leaves is accurate**, for every launch the contract admits that casts, at a finite
scale of at least 2^-120 (448 over any finite `amax` is more). -/
theorem kernel_accurate : ∀ ℓ d, decodeKernelText text = .ok d → Contract ℓ d → ¬Skipped ℓ d →
    (f32.ex false (scaleWord ℓ d)).fin = true → 1/2^120 ≤ val f32 (scaleWord ℓ d) →
    ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs →
      ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted → Accurate ℓ d X := by
  intro ℓ d hd hc casts fin big runs hr full E G he ad
  obtain rfl : d = program := by rw [decoded_program] at hd; exact (Except.ok.inj hd).symm
  have h := host hc
  have T := h.told (issued := runs) (fun _ => List.prefix_rfl) hr.later he ad
  obtain ⟨tape,done⟩ := ended h T.inputs full
  obtain ⟨name,P,cov⟩ := Part.full he
  have W := Story.whole (S := story h T.inputs tape) P (.full he)
  have pl : Play h T.inputs tape G name := ⟨⟨P,ad,W.kept,casts,fun t e => casts ((skips h t).mp (by rw [← T.kind t (tape t)]; exact e)),
    T.meets h tape casts⟩,W,cov,he.coherent hr (no_nc ℓ)⟩
  obtain ⟨s,w,y,fp,ws,sc,rec,last⟩ := pl.published done
  obtain rfl := pl.scale_word sc
  have elem (i) (hi : i < N ℓ) := pl.element_byte hi (pl.element done hi)
  have pos : 0 < val f32 (scaleWord ℓ program) := lt_of_lt_of_le (by positivity) big
  have mod (v : Nat) : e4m3.ex false (v % 256) = e4m3.ex false v := Float.e4m3_ex_mod v
  refine ⟨w,?_,(reciprocal_near rec fin big).1,fun i hi => ?_,fun some_ => pl.amax_num done T hr.2.1 some_⟩
  · refine ⟨_,bytes_at fun j hj => h.inv_some hj,ends_whole ad (w := s) (fun l hl => ?_) fp ws ((AluOp.gives_f32_lt rec).trans_le (by simp [gls]))
      (fun l hl => by obtain ⟨_,_,rfl⟩ := gls_at hl; exact pl.gl_bits _) (gls_nodup fun j hj => h.inv_some hj)⟩
    obtain ⟨j,hj,rfl⟩ := gls_at hl
    exact last j hj
  · obtain ⟨v,ends,cast⟩ := elem i hi
    refine ⟨_,ends,?_⟩
    rw [val,mod]
    dsimp only
    split
    · rename_i eq
      have := cast_close cast rec (by rw [eq]; rfl) fin big
      exact ⟨this.1,this.2.2⟩
    · rename_i eq; exact (cast_inf cast eq fin pos).2
    · rename_i eq; exact cast_nan cast eq

#print axioms kernel_claim
#print axioms kernel_output
#print axioms kernel_accurate
end Lachesis.Cast
