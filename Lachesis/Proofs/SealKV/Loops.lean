import Proofs.SealKV.Indices
import Proofs.SealKV.Mask
import Proofs.SealKV.Pack
import Proofs.Kit.Sym

/-! Bounds for the unrolled loop and its scalar tail. -/

namespace Lachesis.SealKV

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {sh : Shape}

abbrev env (ℓ : KLaunch) (d : KDecoded) (t : Thread ℓ) : Env Nat Loc := (ℓ.prog d).env t

abbrev Walk (ℓ : KLaunch) (d : KDecoded) (t : Thread ℓ) (n : Nat) (s : State) : Prop :=
  BoundedFrom (env ℓ d t) (Reads ℓ d) (Footprint ℓ d t) n s

theorem segment (hd : Decoded d) (single : ℓ.cluster = (1, 1, 1)) {t : Thread ℓ} {s : State} {ρ : Valuation} {bs : Bindings}
    {rules : Rules} {xs : List Access} {pc stop fuel n : Nat} {cut : Nat → Bank → Bool}
    (hc : Path.check d.body (simplify rules) stop cut fuel pc (bank bs) xs)
    (hp : s.pc = pc) (hf : s.fault = false) (hb : Holds ρ (bank bs) s)
    (hr : rules.Correct ρ) (ht : ∀ a ∈ xs, a.Ok (env ℓ d t) ρ (Reads ℓ d) (Footprint ℓ d t))
    (post : ∀ z b, cut z.pc b → z.fault = false → Holds ρ b z → Walk ℓ d t n z) :
    Walk ℓ d t (fuel+n) s := by
  have hwin : (env ℓ d t).window = 0 := by
    simp [env,KLaunch.prog,KLaunch.env,threadEnv,KLaunch.clusters,single]
  exact Path.sound (by rwa [hp]) hwin hd.lineOK hr.sound hb hf footprint_empty ht post

theorem segment_trace (hd : Decoded d) (single : ℓ.cluster = (1, 1, 1)) {t : Thread ℓ} {rs : List (StepOut Loc)}
    (x : Tape (env ℓ d t) rs) {i : Nat} {ρ : Valuation} {bs : Bindings}
    {rules : Rules} {xs : List Access} {pc stop fuel : Nat} {cut : Nat → Bank → Bool}
    (hc : Path.check d.body (simplify rules) stop cut fuel pc (bank bs) xs)
    (hp : (x.st i).pc = pc) (hf : (x.st i).fault = false) (hb : Holds ρ (bank bs) (x.st i))
    (hr : rules.Correct ρ) (ht : ∀ a ∈ xs, a.Ok (env ℓ d t) ρ (Reads ℓ d) (Footprint ℓ d t))
    (hread : ∀ r ∈ rs, Reads ℓ d r) (hi : i ≤ rs.length) (hexit : Exited (env ℓ d t) (x.st rs.length)) :
    ∃ pcs b, Path.counters d.body (simplify rules) stop fuel pc (bank bs) xs = some pcs ∧
      x.Live (i+pcs.length) ∧ cut (x.st (i+pcs.length)).pc b ∧ Holds ρ b (x.st (i+pcs.length)) ∧
      ∀ j pc, pcs[j]? = some pc → (x.st (i+j)).pc = pc := by
  obtain ⟨pcs,hpcs⟩ := Path.counters_exist hc
  have hwin : (env ℓ d t).window = 0 := by
    simp [env,KLaunch.prog,KLaunch.env,threadEnv,KLaunch.clusters,single]
  obtain ⟨hlen,hsteps,b,hcut,hfault,hbank⟩ := Path.follow x
    (by rwa [hp]) (by rwa [hp]) hwin hd.lineOK hr.sound hb hf footprint_empty ht hread hi hexit
    (cut := cut) (pcs := pcs) (fuel := fuel) (stop := stop)
  exact ⟨pcs,b,hpcs,⟨hlen,hfault⟩,hcut,hbank,fun j pc hh => (hsteps j pc hh).1⟩

theorem exit_at (hd : Decoded d) {t : Thread ℓ} {s : State} (hp : s.pc = 232) (hf : s.fault = false) :
    Walk ℓ d t 1 s := BoundedFrom.exit (by rw [hp]; exact hd.exit) hf footprint_exit

theorem noRules (ρ : Valuation) : Rules.Correct ρ [] := by intro z hz; contradiction
theorem noAccess {t : Thread ℓ} {ρ : Valuation} :
    ∀ a ∈ ([] : List Access), a.Ok (env ℓ d t) ρ (Reads ℓ d) (Footprint ℓ d t) :=
  fun _ h => (List.not_mem_nil h).elim

private theorem pack {t : Thread ℓ} {s : State} {ρ : Valuation} {bs : Bindings}
    {a b dst n : Nat} (hpc : (env ℓ d t).code[s.pc]? = some (none,.alu outCvt dst [.reg a,.reg b]))
    (hf : s.fault = false) (hb : Holds ρ (bank bs) s)
    (ha : (bank bs)[a]? = some none) (hb' : (bank bs)[b]? = some none)
    (post : ∀ z, z.pc = s.pc+1 → z.fault = false →
      Holds ρ (bank ((dst,none)::bs)) z → Walk ℓ d t n z) :
    Walk ℓ d t (1+n) s := by
  obtain ⟨x,hx,_⟩ := hb ha
  obtain ⟨y,hy,_⟩ := hb hb'
  have hargs : ([Src.reg a,Src.reg b] : List (Src Nat)).mapM (s.val (env ℓ d t)) = some [x,y] := by
    simp [TState.val,hx,hy]
  obtain ⟨v,hv⟩ := pack_total x y
  have hcan : Can (env ℓ d t) s (.alu outCvt dst [.reg a,.reg b]) := by
    refine ⟨v,⟨[],[]⟩,(s.set dst v).adv,?_⟩
    simp [Instr.step, outCvt, AluOp.arity, hargs, guard, show (AluOp.fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false).gives [x,y] v = true from hv]
  rw [Nat.add_comm 1 n]
  apply BoundedFrom.step (Can.valid hpc rfl hf hcan)
  intro r z hstep _
  obtain ⟨v,hstep⟩ := took hpc rfl hf hstep
  change Nat at v
  simp [Instr.step,outCvt,AluOp.arity,hargs,guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at hstep
  obtain ⟨_,rfl,rfl⟩ := hstep
  exact ⟨footprint_empty,post _ rfl hf (hb.set (fits_unknown _ _) dst).adv⟩

private theorem finish (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {s : State}
    (hs : splitRow ℓ (row t)) {p j : Nat} {tail : Bool} (hp : s.pc = 215)
    (hf : s.fault = false) (hb : Holds (vals t p tail j) (bank finishRegs) s) :
    Walk ℓ d t 18 s := by
  apply segment hd hc.cluster (n := 7) hd.outBefore hp hf hb (noRules _) noAccess
  intro s b hit hf hbank
  obtain ⟨hpc,hb⟩ := arrival_same (j' := j) hit hbank
  have hline : (env ℓ d t).code[s.pc]? = some (none,.alu outCvt 192 [.reg 191,.reg 190]) := by
    rw [hpc]; exact hd.cvt0
  apply pack (n := 6) hline hf hb (by rw [getElem?_bank]; decide +kernel) (by rw [getElem?_bank]; decide +kernel)
  intro u hup hu hbu
  have hup' : u.pc = 227 := by omega
  apply segment hd hc.cluster (n := 3) (xs := [outStore false]) (hd.outAfter false) hup' hu hbu (noRules _)
  · intro a hm
    simp only [List.mem_singleton] at hm
    subst a
    exact store_ok hd hc hs (.inl rfl) (out_eval hc t (p := p) (tail := tail) (j := j) hs.1 0 (by decide))
  · intro z b hit hz hbz
    obtain ⟨hpc',hstore⟩ := arrival_same (j' := j) hit hbz
    have hline' : (env ℓ d t).code[z.pc]? = some (none,.alu outCvt 195 [.reg 194,.reg 193]) := by
      rw [hpc']; exact hd.cvt1
    apply pack (n := 2) hline' hz hstore (by rw [getElem?_bank]; decide +kernel) (by rw [getElem?_bank]; decide +kernel)
    intro v hvp hv hbv
    have hvp' : v.pc = 231 := by omega
    apply segment hd hc.cluster (n := 1) (stop := 232) (cut := fun pc _ => pc == 232)
      (xs := [outStore true]) (hd.outAfter true) hvp' hv hbv (noRules _)
    · intro a hm
      simp only [List.mem_singleton] at hm
      subst a
      exact store_ok hd hc hs (.inr rfl) (out_eval hc t (p := p) (tail := tail) (j := j) hs.1 4 (by decide))
    · intro u b hit hu _
      exact exit_at hd (beq_iff_eq.mp hit) hu

/-- The LSE word selects the mask path. The other four words, when
loaded, use the lane's 16-byte slice of the selected partial vector. -/
theorem piece_conditions (hd : Decoded d) (hc : Contract ℓ d sh) (t : Thread ℓ)
    (hs : splitRow ℓ (row t)) (site : Fin 5) (p : Nat) (hpiece : p+pieceOffset site < countFor t) :
    let ρ := vals t p (site == 4) (pieceOffset site)
    let masked := decide (ℓ.word (lseAddr ℓ (row t) (p+pieceOffset site)) = maskedWord)
    (pieceTests masked).Correct ρ ∧
      ∀ a ∈ pieceAccesses site masked, a.Ok (env ℓ d t) ρ (Reads ℓ d) (Footprint ℓ d t) := by
  let r := row t
  let j := p + pieceOffset site
  let ρ := vals t p (site == 4) (pieceOffset site)
  let masked := decide (ℓ.word (lseAddr ℓ r j) = maskedWord)
  have hal : (logLoad site).eval ρ = lseAddr ℓ r j := (piece_addrs hc t p site hs hpiece).1
  have hav : (valueLoad site).eval ρ = opAddr ℓ r j + 16 * lane t := (piece_addrs hc t p site hs hpiece).2
  have ⟨hl,hv⟩ := hc.piecesWritten r hs j hpiece
  constructor
  · change (pieceTests masked).Correct ρ
    rintro z hz
    have hz' : z = (.binary maskTest logT (.lit maskedWord), .lit masked.toNat) :=
      List.mem_singleton.mp hz
    subst z
    exact mask_apply hl.width
  · have hap := hc.outputApart
    have hrow := pieceRow_lt hc hs hpiece
    have hboundL := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hrow)
    have hboundO := Nat.mul_le_mul_left 512 (Nat.succ_le_of_lt hrow)
    have hlan : lane t < 32 := Nat.mod_lt _ (by decide)
    change ∀ a ∈ pieceAccesses site masked, a.Ok (env ℓ d t) ρ (Reads ℓ d) (Footprint ℓ d t)
    intro a hm
    simp only [pieceAccesses,List.singleton_append,List.mem_cons] at hm
    rcases hm with he | hm
    · subst a
      have ha : Apart (output ℓ) (256 * rows ℓ) (lseAddr ℓ r j) 4 :=
        subApart hap.2.1 (by simp [lseAddr]) (by dsimp [lseAddr,r,j]; omega)
      refine input_ok hd hc (by decide) (by simpa [hal] using (KLaunch.Written.buffer hl.written)) ?_ ?_
        (by simpa [hal] using ha) ?_
      · intro i hi
        have hi0 : i = 0 := by simpa using hi
        subst i
        simpa [hal] using hl.written
      · rw [hal]; have := hc.lseAlignment; change (lse ℓ + 4 * pieceRow ℓ r j) % 4 = 0; omega
      · intro i hi term hterm
        have hi0 : i = 0 := by simpa using hi
        subst i
        simp only [List.getElem_cons_zero,Option.some.injEq] at hterm
        subst term
        simpa [hal,logT,ρ,vals,Term.eval,r,j] using And.intro hl.holds hl.width
    · have hnm : ℓ.word (lseAddr ℓ r j) ≠ maskedWord := by
        intro he
        simp [masked,he] at hm
      have he : a = .input (valueLoad site) [none,none,none,none] := by
        simpa [masked,hnm] using hm
      subst a
      have hvr := hv hnm
      have hsub : ℓ.Written ((valueLoad site).eval ρ) 16 :=
        written_sub hvr (by rw [hav]; omega) (by rw [hav]; omega)
      have ha' : Apart (output ℓ) (256 * rows ℓ) ((valueLoad site).eval ρ) 16 :=
        subApart hap.1 (by rw [hav]; unfold opAddr; omega) (by rw [hav]; dsimp [opAddr,r,j]; omega)
      refine input_ok hd hc (by decide) (KLaunch.Written.buffer hsub) ?_ ?_ ha' ?_
      · intro i hi
        have hi' : i < 4 := hi
        exact written_sub hsub (by omega) (by omega)
      · rw [hav]; have := hc.opAlignment; change (op ℓ + 512 * pieceRow ℓ r j + 16 * lane t) % 16 = 0; omega
      · intro i hi term ht
        have hi' : i < 4 := hi
        interval_cases i <;> cases ht

private theorem piece (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {s : State}
    (hs : splitRow ℓ (row t)) (site : Fin 5) (p : Nat)
    (hpiece : p + pieceOffset site < countFor t) (hpc : s.pc = (piecePC site).1)
    (hf : s.fault = false)
    (hb : Holds (vals t p (site == 4) (pieceOffset site)) (bank (headerRegs (site == 4))) s)
    {n : Nat} (post : ∀ z, z.pc = (piecePC site).2 → z.fault = false →
      Holds (vals t p (site == 4) (pieceOffset site)) (bank (headerRegs (site == 4))) z → Walk ℓ d t n z) :
    Walk ℓ d t (29+n) s := by
  let ρ := vals t p (site == 4) (pieceOffset site)
  let masked := decide (ℓ.word (lseAddr ℓ (row t) (p+pieceOffset site)) = maskedWord)
  obtain ⟨hfit,ht⟩ := piece_conditions hd hc t hs site p hpiece
  apply segment hd hc.cluster (n := n) (ρ := ρ) (xs := pieceAccesses site masked) (hd.piece site masked) hpc hf hb hfit ht
  intro z b hcut hz hbank
  obtain ⟨hp,hb'⟩ := arrival_same (j' := pieceOffset site) hcut hbank
  exact post z hp hz hb'

def stride (tail : Bool) : Nat := if tail then 1 else 4

private theorem remain_add {p L k : Nat} :
    AluOp.apply (.add 32) [ofInt 32 ((p : Int)-L),k] = ofInt 32 (((p+k : Nat) : Int)-L) := by
  rw [AluOp.apply, Nat.add_comm]
  rw [← Sym.ofInt_add,Int.natCast_add]
  congr 1
  omega

private theorem remain_nonzero {p L : Nat} (hp : p ≤ L) (hL : L < 2^31) :
    ofInt 32 ((p : Int)-L) ≠ 0 ↔ p < L := by
  unfold ofInt
  omega

private theorem remain_width (p L : Nat) : ofInt 32 ((p : Int)-L) < 2^32 := by
  unfold ofInt
  omega

theorem latch_correct (hc : Contract ℓ d sh) {t : Thread ℓ} (hs : splitRow ℓ (row t))
    {p : Nat} {tail : Bool} (hle : p + stride tail ≤ limit t tail) :
    (latchTests tail (decide (p+stride tail < limit t tail)) (decide (countFor t % 4 ≠ 0))).Correct
      (vals t p tail 0) := by
  have ⟨_,_,hn⟩ := count_bounds hc hs
  have hm : mainCount t ≤ countFor t := Nat.div_mul_le_self _ _
  have hlim : limit t tail < 2^31 := by unfold limit; split <;> omega
  intro z hz
  simp only [latchTests,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · simp only [Term.eval,add32,remainT,vals]
    change AluOp.apply (.setp .ne 32 false)
      [AluOp.apply (.add 32) [ofInt 32 ((p : Int)-limit t tail),stride tail],0] = _
    rw [remain_add]
    have he := remain_nonzero hle hlim
    simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.zero_mod,Int.natCast_zero,
      Nat.mod_eq_of_lt (remain_width (p+stride tail) (limit t tail))]
    by_cases h : p+stride tail < limit t tail
    · have hh := he.mpr h
      rw [Int.natCast_add] at hh
      simp [h,hh]
    · have hh : p+stride tail = limit t tail := by omega
      simp [hh,ofInt]
  · change AluOp.apply (.setp .eq 32 false) [countFor t % 4,0] = _
    simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.zero_mod,Int.natCast_zero,
      Nat.mod_eq_of_lt (by omega : countFor t % 4 < 2^32)]
    by_cases h : countFor t % 4 = 0
    · simp [h,Term.eval]
    · have hn' : ¬(4 : Int) ∣ (countFor t : Int) := by omega
      simp [h,hn',Term.eval]

theorem advance_arrival (hc : Contract ℓ d sh) {t : Thread ℓ} (hs : splitRow ℓ (row t))
    {p pc : Nat} {tail : Bool} {s : State} {b : Bank} {regs : Bindings}
    (hle : p + stride tail ≤ countFor t) (ha : arrives pc regs (advance tail) s.pc b)
    (hb : Holds (vals t p tail 0) b s) :
    s.pc = pc ∧ Holds (vals t (p + stride tail) tail 0) (bank regs) s := by
  have ⟨_,hw,hn⟩ := count_bounds hc hs
  have hw' := hc.warpRange.2
  apply holds_arrival ha hb
  intro i hi
  by_cases hp : i = 23
  · subst i
    change AluOp.apply (.add 32) [p,stride tail] = p+stride tail
    exact add32_eq (by omega)
  by_cases hslot : i = 24
  · subst i
    change AluOp.apply (.add 32) [slotBase t p tail, 2*stride tail] =
      slotBase t (p+stride tail) tail
    rw [add32_eq (by unfold slotBase; split <;> omega)]
    unfold slotBase
    omega
  by_cases hrem : i = 25
  · subst i
    exact remain_add
  · have hbind : bindTo (advance tail) i = .var i := by
      simp [bindTo,advance,List.lookup,beq_eq_false_iff_ne.mpr hp,beq_eq_false_iff_ne.mpr hslot,beq_eq_false_iff_ne.mpr hrem]
    rw [hbind,Term.eval]
    unfold vals
    split <;> simp_all

theorem change_log {t : Thread ℓ} {p : Nat} {tail : Bool} {j j' : Nat} {s : State}
    (h : Holds (vals t p tail j) (bank (headerRegs tail)) s) :
    Holds (vals t p tail j') (bank (headerRegs tail)) s := by
  have hself : realizes (bank (headerRegs tail)) (bindTo []) (fun i => i != 26) (headerRegs tail) = true := by
    cases tail <;> (simp only [realizes, getElem?_bank]; decide +kernel)
  exact h.realizes (ρ' := vals t p tail j') (fun i hi => by
    change vals t p tail j i = vals t p tail j' i
    unfold vals
    split <;> simp_all) hself

private theorem runTail (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {s : State}
    (hs : splitRow ℓ (row t)) (p : Nat) (hp : p < countFor t) (hpc : s.pc = 182)
    (hf : s.fault = false) (hb : Holds (vals t p true 0) (bank (headerRegs true)) s) :
    Walk ℓ d t (40*(countFor t-p)+18) s := by
  let n := countFor t
  let more := decide (p+1<n)
  let left := decide (n%4 ≠ 0)
  let B := 40*(n-(p+1))+18
  have hcorrect : (latchTests true more left).Correct (vals t p true 0) :=
    latch_correct hc hs (p := p) (tail := true) (by simpa [stride,limit,n] using Nat.succ_le_of_lt hp)
  have hstep : Walk ℓ d t (29+(5+B)) s := by
    apply piece hd hc hs 4 p (by simpa [pieceOffset] using hp) hpc hf hb
    intro z hz hzok hzbank
    apply segment hd hc.cluster (hd.latch true more left) hz hzok hzbank hcorrect noAccess
    intro u b hit hu hub
    by_cases hmore : p+1<n
    · have hcut : arrives 182 (headerRegs true) (advance true) u.pc b := by
        simpa [more,hmore] using hit
      obtain ⟨hup,hub'⟩ := advance_arrival hc hs (p := p) (tail := true) (by simpa [stride,n] using Nat.le_of_lt hmore)
        hcut hub
      exact runTail hd hc hs (p+1) hmore hup hu hub'
    · have hcut : arrives 215 finishRegs [] u.pc b := by simpa [more,hmore] using hit
      obtain ⟨hup,hub'⟩ := arrival_same (j' := 0) hcut hub
      exact (finish hd hc hs hup hu hub').mono (by dsimp [B]; omega)
  exact hstep.mono (by dsimp [B,n]; omega)
termination_by countFor t-p
decreasing_by omega

theorem tail_arrival (hc : Contract ℓ d sh) {t : Thread ℓ} (hs : splitRow ℓ (row t))
    {p : Nat} (hp : p = mainCount t) {s : State} {b : Bank}
    (hit : arrives 182 (headerRegs true) [(24,tailSlot),(25,neg32 tailT)] s.pc b)
    (hbank : Holds (vals t p false 0) b s) :
    s.pc = 182 ∧ Holds (vals t p true 0) (bank (headerRegs true)) s := by
  have ⟨_,hw,hn⟩ := count_bounds hc hs
  have hnr := hc.warpRange.2
  have hp' : p ≤ countFor t := by rw [hp]; exact Nat.div_mul_le_self _ _
  have hdiv := Nat.div_add_mod (countFor t) 4
  have hrem : countFor t-p = countFor t%4 := by unfold mainCount at hp; omega
  exact holds_arrival (ρ' := vals t p true 0) hit hbank (by
    intro i hi
    by_cases hslot : i = 24
    · subst i
      change AluOp.apply (.shl 32) [AluOp.apply (.add 32) [warpFor t,p],1] = slotBase t p true
      rw [add32_eq (by omega),shift_eq (by decide) (by decide) (by omega)]
      simp [slotBase]
      omega
    by_cases hrem' : i = 25
    · subst i
      change ofInt 32 (-(countFor t % 4 : Nat)) = ofInt 32 ((p : Int)-countFor t)
      congr 1
      omega
    · have hbind : bindTo [(24,tailSlot),(25,neg32 tailT)] i = .var i := by
        simp [bindTo,List.lookup,beq_eq_false_iff_ne.mpr hslot,beq_eq_false_iff_ne.mpr hrem']
      rw [hbind,Term.eval]
      unfold vals
      split <;> simp_all)

private theorem setupTail (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {s : State}
    (hs : splitRow ℓ (row t)) (p : Nat) (hp : p = mainCount t) (hleft : p < countFor t)
    (hpc : s.pc = 179) (hf : s.fault = false) (hb : Holds (vals t p false 0) (bank pieceRegs) s) :
    Walk ℓ d t (40*(countFor t-p)+21) s := by
  have hpath : Walk ℓ d t (3+(40*(countFor t-p)+18)) s := by
    apply segment hd hc.cluster hd.tailSetup hpc hf hb (noRules _) noAccess
    intro z b hit hz hbank
    obtain ⟨hpc',hbank'⟩ := tail_arrival hc hs hp hit hbank
    exact runTail hd hc hs p hleft hpc' hz hbank'
  exact hpath.mono (by omega)

private theorem runMain (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {s : State}
    (hs : splitRow ℓ (row t)) (p : Nat) (hp : p+4 ≤ mainCount t) (hm : p%4 = 0)
    (hpc : s.pc = 66) (hf : s.fault = false) (hb : Holds (vals t p false 0) (bank (headerRegs false)) s) :
    Walk ℓ d t (40*(countFor t-p)+21) s := by
  let n := countFor t
  let more := decide (p+4<mainCount t)
  let left := decide (n%4 ≠ 0)
  let B := 40*(n-(p+4))+21
  have hmle : mainCount t ≤ n := Nat.div_mul_le_self _ _
  have hcorrect : (latchTests false more left).Correct (vals t p false 0) :=
    latch_correct hc hs hp
  have hlatch {z : State} (hz : z.pc = 172) (hzok : z.fault = false)
      (hzbank : Holds (vals t p false 0) (bank (headerRegs false)) z) :
      Walk ℓ d t (7+B) z := by
    apply segment hd hc.cluster (hd.latch false more left) hz hzok hzbank hcorrect noAccess
    intro u b hit hu hub
    by_cases hmore : p+4<mainCount t
    · have hcut : arrives 66 (headerRegs false) (advance false) u.pc b := by
        simpa [more,hmore] using hit
      obtain ⟨hup,hub'⟩ := advance_arrival hc hs (p := p) (tail := false) (by dsimp [stride]; omega)
        hcut hub
      have hmain' : p+4+4 ≤ mainCount t := by unfold mainCount at hp hmore ⊢; omega
      exact runMain hd hc hs (p+4) hmain' (by omega) hup hu hub'
    · have hstop : p+4 = mainCount t := by omega
      by_cases hleft : n%4 ≠ 0
      · have hcut : arrives 179 pieceRegs (advance false) u.pc b := by simpa [more,left,hmore,hleft] using hit
        obtain ⟨hup,hub'⟩ := advance_arrival hc hs (p := p) (tail := false) (by dsimp [stride]; omega)
          hcut hub
        have hdiv := Nat.div_add_mod n 4
        exact setupTail hd hc hs (p+4) hstop (by unfold mainCount at hstop; omega) hup hu hub'
      · have hcut : arrives 215 finishRegs [] u.pc b := by simpa [more,left,hmore,hleft] using hit
        obtain ⟨hup,hub'⟩ := arrival_same (j' := 0) hcut hub
        exact (finish hd hc hs hup hu hub').mono (by dsimp [B]; omega)
  have hpath : Walk ℓ d t (29+(29+(29+(29+(7+B))))) s := by
    apply piece hd hc hs 0 p (by dsimp [pieceOffset]; omega) hpc hf hb
    intro z hz hzf hzb
    apply piece hd hc hs 1 p (by dsimp [pieceOffset]; omega) hz hzf (change_log hzb)
    intro z hz hzf hzb
    apply piece hd hc hs 2 p (by dsimp [pieceOffset]; omega) hz hzf (change_log hzb)
    intro z hz hzf hzb
    apply piece hd hc hs 3 p (by dsimp [pieceOffset]; omega) hz hzf (change_log hzb)
    intro z hz hzf hzb
    exact hlatch hz hzf (change_log hzb)
  exact hpath.mono (by dsimp [B,n]; omega)
termination_by countFor t-p
decreasing_by omega

theorem setup_correct (hc : Contract ℓ d sh) {t : Thread ℓ} (hs : splitRow ℓ (row t)) :
    (setupTests (decide (countFor t < 4))).Correct (vals t) := by
  have ⟨_,_,hn⟩ := count_bounds hc hs
  intro z hz
  simp only [setupTests,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · have hr : remRow ℓ (row t) < 2^31 :=
      (Nat.mod_le (row t) (heads ℓ*group ℓ)).trans_lt (hs.1.trans (rows_lt hc))
    have hdiv := Nat.div_add_mod (remRow ℓ (row t)) (group ℓ)
    rw [Nat.mul_comm (group ℓ)] at hdiv
    have he : kvHead ℓ (row t) * group ℓ ≤ remRow ℓ (row t) := by unfold kvHead; omega
    change AluOp.apply (.sub 32) [remRow ℓ (row t),
      AluOp.apply (.mulLo 32) [kvHead ℓ (row t),group ℓ]] = query ℓ (row t)
    have hm : kvHead ℓ (row t) * group ℓ < 2^32 := he.trans_lt (hr.trans (by decide))
    have hsub : remRow ℓ (row t) - kvHead ℓ (row t) * group ℓ < 2^32 :=
      (Nat.sub_le ..).trans_lt (hr.trans (by decide))
    simp only [AluOp.apply]
    rw [Nat.mod_eq_of_lt hm,← Int.natCast_sub he,ofInt_natCast,Nat.mod_eq_of_lt hsub,
      query_eq ℓ]
  · change (countFor t &&& 3) % 2^32 = countFor t%4
    rw [show 3 = 2^2-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    omega
  · change AluOp.apply (.setp .lt 32 false) [countFor t,4] = _
    simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,
      Nat.mod_eq_of_lt (show countFor t < 2^32 by omega),show (4 : Nat) % 2^32 = 4 by decide,
      Int.ofNat_lt]
    by_cases h : countFor t < 4 <;> simp [h,Term.eval]

theorem initial_tail_arrival {t : Thread ℓ} {s : State} {b : Bank}
    (hcut : arrives 179 pieceRegs [(23,.lit 0)] s.pc b) (hbank : Holds (vals t) b s) :
    s.pc = 179 ∧ Holds (vals t) (bank pieceRegs) s := by
  exact holds_arrival (ρ' := vals t) hcut hbank (by
    intro i hi
    by_cases h : i = 23
    · subst i; rfl
    · simp [bindTo,List.lookup,beq_eq_false_iff_ne.mpr h,Term.eval])

theorem initial_main_arrival (hc : Contract ℓ d sh) {t : Thread ℓ} (hs : splitRow ℓ (row t))
    {s : State} {b : Bank}
    (hcut : arrives 66 (headerRegs false) [(23,.lit 0),(24,mainSlot),(25,mainRemain)] s.pc b)
    (hbank : Holds (vals t) b s) :
    s.pc = 66 ∧ Holds (vals t) (bank (headerRegs false)) s := by
  have ⟨_,hw,hn⟩ := count_bounds hc hs
  have hwarp := hc.warpRange.2
  exact holds_arrival (ρ' := vals t) hcut hbank (by
    intro i hi
    by_cases h : i = 23
    · subst i; rfl
    by_cases hslot : i = 24
    · subst i
      change AluOp.apply (.add 32) [AluOp.apply (.shl 32) [warpFor t,1],4] = slotBase t 0 false
      rw [shift_eq (by decide) (by decide) (by omega),add32_eq (by omega)]
      simp [slotBase]
      omega
    by_cases hrem : i = 25
    · subst i
      change ofInt 32 (-(AluOp.apply (.and 32) [countFor t,2147483644] : Int)) =
        ofInt 32 ((0 : Int)-mainCount t)
      simp only [AluOp.apply,mainCount,roundFour hn]
      have hle := Nat.div_mul_le_self (countFor t) 4
      rw [Nat.mod_eq_of_lt (by omega),zero_sub]
    · have hbind : bindTo [(23,.lit 0),(24,mainSlot),(25,mainRemain)] i = .var i := by
        simp [bindTo,List.lookup,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr hslot,beq_eq_false_iff_ne.mpr hrem]
      rw [hbind,Term.eval])

/-- Every piece comes from the split decoder's selected workspace slots.
The thread's own computation can take any modeled approximate result. -/
theorem runMerge (hd : Decoded d) (hc : Contract ℓ d sh) {t : Thread ℓ} {s : State}
    (hs : splitRow ℓ (row t)) (hpc : s.pc = 44)
    (hf : s.fault = false) (hb : Holds (vals t) (bank setupRegs) s) :
    Walk ℓ d t (40*sh.warps+43) s := by
  have ⟨hpos,hw,hn⟩ := count_bounds hc hs
  have hwarp := hc.warpRange.2
  have wbound : 40*countFor t+21 ≤ 40*sh.warps+21 := by omega
  let tail := decide (countFor t < 4)
  rw [show 40*sh.warps+43 = 22+(40*sh.warps+21) by omega]
  apply segment hd hc.cluster (hd.setup tail) hpc hf hb (setup_correct hc hs) noAccess
  intro z b hit hz hbank
  by_cases htail : countFor t < 4
  · have hcut : arrives 179 pieceRegs [(23,.lit 0)] z.pc b := by simpa [tail,htail] using hit
    obtain ⟨hp,hb'⟩ := initial_tail_arrival hcut hbank
    exact (setupTail hd hc hs 0 (by unfold mainCount; omega) (by omega) hp hz hb').mono (by omega)
  · have hcut : arrives 66 (headerRegs false) [(23,.lit 0),(24,mainSlot),(25,mainRemain)] z.pc b := by
      simpa [tail,htail] using hit
    obtain ⟨hp,hb'⟩ := initial_main_arrival hc hs hcut hbank
    exact (runMain hd hc hs 0 (by unfold mainCount; omega) rfl hp hz hb').mono (by omega)

end Lachesis.SealKV
