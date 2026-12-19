import Proofs.AdamW.Output.Coverage
import Proofs.Kit.Value.Observe

/-!
# The incoming words and the final words of an element

Ownership puts any modifying store in the reader's own thread. The complete tape has that store after the loads, so admission makes the loads read their initial bytes. The same store is the unique noninitial writer of each destination byte and therefore coherence-last.
-/

namespace Lachesis.Adam

open Front Flow

/-- The initial numeric value of the four global bytes at this address. -/
def initialWord (ℓ : KLaunch) (d : KDecoded) (p : Nat) : Nat :=
  ((bytesAt ℓ p 4).map fun fp => (ℓ.inits d fp).toNat).getD 0

/-- The launch's four initial FP32 words at this element. -/
def initialElement (ℓ : KLaunch) (d : KDecoded) (b : Fin ℓ.nctas) (k : Nat) : Element Nat :=
  let word j := initialWord ℓ d (elemAddr ℓ b k j)
  ⟨⟨word 1,word 2,word 3⟩,word 0⟩

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {runs : (Fin ℓ.nctas × Fin ℓ.nthreads) → List (StepOut Loc)} {E : Type}
  {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

theorem complete_tape (hd : Decoded d) (hr : (ℓ.prog d).Runs runs)
    (hc : (ℓ.prog d).Complete runs) :
    ∃ x : Tape (ℓ.env d t.1 t.2) (runs t), Exited (ℓ.env d t.1 t.2) (x.st (runs t).length) := by
  have nc (u : Fin ℓ.nctas × Fin ℓ.nthreads) : (ℓ.env d u.1 u.2).NoCancel := by
    intro g a mb cm hm
    rw [(ℓ.kenv d u.1 u.2).code] at hm
    exact Bool.false_ne_true (hd.2.2.2.2.1 _ hm)
  obtain ⟨s,hs,h⟩ := hc t
  obtain ⟨x,hx⟩ := Flow.of_run hs
  refine ⟨x,hx.symm ▸ h.resolve_right ?_⟩
  rintro ⟨u,i,r,j,ha,-⟩
  obtain ⟨step,stage,hstep,hstage,hissue,-⟩ := positions_pair (ownAt_mem ha) (ownAt_mem ha)
  obtain ⟨_,hu⟩ := hr.1 u
  exact hu.noCancel (nc u) step (List.mem_of_getElem? hstep)
    stage (List.mem_of_getElem? hstage) r (List.mem_of_getElem? hissue)

private theorem word_bytes {p : Nat} {fp : List Loc} (hfp : bytesAt ℓ p 4 = some fp) :
    fp.length = 4 ∧ ∀ j l, fp[j]? = some l → ℓ.allocLoc 1 (p+j) = some l := by
  have ⟨hl,hg⟩ := mapM_getElem? hfp
  have hlen : fp.length = 4 := by simpa using hl
  refine ⟨hlen,?_⟩
  intro j l hj
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  simpa only [hj,List.getElem?_range (by omega : j < 4),Option.bind_some] using hg j

/-- Initialized bytes that hold a 32-bit word determine the launch's initial value at the address. -/
theorem initialWord_of_holds (ha : ℓ.Admits d) {p w : Nat} (hw : ℓ.Holds p 4 w) (hwidth : w < 2^32) :
    initialWord ℓ d p = w := by
  have hbuffer : ℓ.Buffer p 4 := by
    obtain ⟨A,hA,hlo,hhi,_⟩ := hw
    exact ⟨A,hA,hlo,hhi⟩
  obtain ⟨A,hA,hlo,hhi⟩ := hbuffer
  obtain ⟨a,ha'⟩ := List.mem_iff_getElem?.mp hA
  have hsurvive (j : Nat) (hj : j ∈ List.range 4) : (ℓ.allocLoc 1 (p+j)).isSome := by
    have hlt := List.mem_range.mp hj
    rw [allocLoc_eq ℓ ha' (by omega) (by omega) (Nat.mod_one _) Nat.one_pos
      (fun k A' hk hne => ha.2.2.2.2.2.1 k a A' A hk ha' hne)]
    rfl
  obtain ⟨fp,hfp⟩ : ∃ fp, bytesAt ℓ p 4 = some fp := Option.isSome_iff_exists.mp (mapM_isSome hsurvive)
  obtain ⟨hlen,hbytes⟩ := word_bytes hfp
  have hi : ℓ.inits d fp = .num w := KLaunch.inits_eq
    (fun j l hj => KLaunch.Holds.init ha hw
      (by have := (List.getElem?_eq_some_iff.mp hj).1; omega) (hbytes j l hj))
    (by simpa only [hlen,show (256:Nat)^4 = 2^32 by rfl] using hwidth)
  simp [initialWord,hfp,hi,Val.toNat]

section

variable {x : Tape (ℓ.env d t.1 t.2) (runs t)} {start a : Nat}
  (v : ElementVisit x start a) (hc : Contract ℓ d)
  (hx : (ℓ.prog d).Executes runs X) (ha : X.Admitted)
  (sep : Sep runs (Own ℓ) d.ParamByte (fun t o l => d.ParamByte l ∨ Own ℓ t l ∧ o.readOp))
  (noEntryWrite : ∀ {pos stage index fp w}, pos < start →
    (pos,stage,index,Ev.acc ⟨fp,.write .weak w⟩) ∉ positions (runs t))

include v

private theorem ElementVisit.in_range : a < count ℓ t.1 := by
  rw [← v.offset]
  exact (active_iff (v.active.trans_le (min_le_left _ _))).mp v.active

private theorem ElementVisit.own_byte (hm : a%512 = t.2.val) {j : Nat} (hj : j < 4)
    {ls : List Loc} (hbytes : bytesAt ℓ (elemAddr ℓ t.1 a j) 4 = some ls) {l : Loc} (hl : l ∈ ls) :
    Own ℓ t l := by
  obtain ⟨q,hq,hq'⟩ := mapM_mem hbytes l hl
  exact ⟨j,hj,a,v.in_range,hm,q,List.mem_range.mp hq,hq'⟩

include hc hx sep noEntryWrite

private theorem ElementVisit.write_event (hm : a%512 = t.2.val) {j : Nat} (hj : j < 4)
    {ls : List Loc} (hbytes : bytesAt ℓ (elemAddr ℓ t.1 a j) 4 = some ls) {l : Loc} (hl : l ∈ ls)
    {e : E} (hw : X.Writes e) (hi : ¬X.IsInit e) (he : X.In e l) :
    ∃ fp w, 0 < j ∧
      X.ev e = .own t
        (t,v.base + storePos v.visit.path (Lachesis.Adam.active (count ℓ t.1) v.counter t.2) v.laneIndex (j-1))
        0 (.acc ⟨fp,.write .weak w⟩) := by
  obtain ⟨u,pos,st,k,fp,w,hh,he',hown⟩ := sep.write hx hw hi
  have hp : l ∈ fp := by simpa [Exec.In,Exec.fp,Ev.fp,he'] using he
  have heq := (Own.unique hc (v.own_byte hm hj hbytes hl) (hown _ hp)).symm
  subst u
  have hb : start ≤ pos := le_of_not_gt fun hb => noEntryWrite hb hh
  obtain ⟨hj',rfl,rfl,rfl⟩ := v.uniqueWrite j hj ls hbytes pos st k fp w l hl hp hb hh
  exact ⟨fp,w,hj',he'⟩


include ha

theorem ElementVisit.initial_word (hp : Parameters d) (hm : a%512 = t.2.val)
    (b : Operand) (hb : b.index < 4) {y : Nat}
    (h : Origin.Gives x v.base (leaf (ℓ.arg 10) (pathCode d.body v.visit.path) v.visit.path v.laneIndex b) y) :
    y = initialWord ℓ d (elemAddr ℓ t.1 a b.index) := by
  obtain ⟨fp,rv,n,hfp,hr,hload,hg⟩ := v.visit.load_word hc hp v.active hb
  rw [v.offset] at hfp
  obtain rfl := hg y h
  obtain ⟨r,he⟩ := hx.own_event (by simp [ownAt,hr] :
    ownAt runs t (v.base+loadPos v.visit.path v.laneIndex b.index) 0 0 = some (.acc ⟨fp,.read .weak .ret rv⟩))
  have honly (u : E) (l : Loc) (hf : X.rf u l r) : X.IsInit u := by
    by_contra hi
    obtain ⟨hw,_,hwl,hrl⟩ := ha.wf.rf_wf u l r hf
    have hl : l ∈ fp := by simpa [Exec.In,Exec.fp,Ev.fp,he] using hrl
    obtain ⟨fp',w,hj,hw'⟩ := v.write_event hc hx sep noEntryWrite hm hb hfp hl hw hi hwl
    have hb' : b.index-1 < 3 := by omega
    have hp' := v.visit.load_before_store v.active hb hb'
    obtain ⟨-, -, -, -, hro, -⟩ := hx
    have cause := cause_of_po hro he hw' (.inl (by omega))
    exact ha.cohCause u r (by simp [Exec.IsNc,hw']) (by simp [Exec.IsNc,he]) (.inl ⟨l,hf⟩) cause
  obtain ⟨hlen,hbytes⟩ := word_bytes hfp
  have hplain (l) (hl : l ∈ fp) : l.ByteAt none := by
    obtain ⟨_,_,rfl⟩ := bytesAt.heap hfp hl
    rfl
  obtain ⟨word,hword,hwidth,hinit⟩ := KLaunch.inits_byte (ℓ := ℓ) (d := d) hplain
  obtain ⟨_,hwritten⟩ := hc.tensors _ (hc.used t.1) _ hb
  have hcount := (hc.bounds t.1).2.2.2.2
  have hrange := v.in_range
  have hnum j l (hj : fp[j]? = some l) : ℓ.init d l = .num (word / 256^j % 256) := by
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    refine (hinit j l hj).resolve_right (KLaunch.Written.init hc.admits hwritten ?_ (hbytes j l hj))
    unfold elemAddr
    omega
  obtain ⟨z,rfl,hz⟩ := load_of_inits hx.upTo ha he hnum honly
  rw [Loaded] at hload
  rw [Nat.mod_eq_of_lt hwidth] at hz
  simp only [hlen,show (256:Nat)^4 = 2^32 by rfl] at hz
  exact hload.trans (hz.trans (by simp [initialWord,hfp,hword,Val.toNat]))

theorem ElementVisit.final_word (hp : Parameters d) (hm : a%512 = t.2.val) {j : Nat} (hj : j < 3) :
    let code := pathCode d.body v.visit.path
    ∃ fp w, bytesAt ℓ (elemAddr ℓ t.1 a (j+1)) 4 = some fp ∧
      (∀ y, Ends X fp y ↔ y = w % 2^32) ∧
      Origin.Gives x v.base ((outputExpr (ℓ.arg 10) j).origin (leaf (ℓ.arg 10) code v.visit.path v.laneIndex)) w := by
  obtain ⟨fp,w,hfp,hr,hg⟩ := v.visit.store_word hc hp v.active hj
  rw [v.offset] at hfp
  let pos := v.base+storePos v.visit.path (Lachesis.Adam.active (count ℓ t.1) v.counter t.2) v.laneIndex j
  obtain ⟨u,hu⟩ := hx.own_event (by simp [ownAt,pos,hr] :
    ownAt runs t pos 0 0 = some (.acc ⟨fp,.write .weak (w % 2^32)⟩))
  have hw : X.Writes u := by simp [Exec.Writes,Exec.acc?,hu,Op.writes]
  have hmem (l) (hl : l ∈ fp) : X.In u l := by simpa [Exec.In,Exec.fp,Ev.fp,hu] using hl
  have unique (e : E) (l : Loc) (hl : l ∈ fp) (he : X.Writes e) (hin : X.In e l) (hi : ¬X.IsInit e) :
      e = u := by
    obtain ⟨fp',w',_,he'⟩ := v.write_event hc hx sep noEntryWrite hm (by omega : j+1 < 4) hfp hl he hi hin
    rw [show j+1-1 = j by omega] at he'
    refine sep.eq_of_pos hx he' hu ?_
    intro k k' hk hk'
    have h1 := ownAt_of_mem hk
    have h2 := ownAt_of_mem hk'
    cases k <;> cases k' <;> simp [ownAt,pos,hr] at h1 h2 ⊢
  let terminal := fun e l => l ∈ fp ∧ X.Writes e ∧ X.In e l ∧
    ∀ e', X.Writes e' → X.In e' l → ¬X.co e e'
  have hterm (e : E) (l : Loc) : terminal e l ↔ e = u ∧ l ∈ fp := by
    constructor
    · intro ⟨hl,hew,hin,hco⟩
      by_cases hi : X.IsInit e
      · exact False.elim (hco u hw (hmem l hl)
          (ha.wf.co_init e u hi hw ⟨l,hin,hmem _ hl⟩ (fun h => Exec.not_init_own hu (h ▸ hi))))
      · exact ⟨unique e l hl hew hin hi,hl⟩
    · rintro ⟨heq,hl⟩
      subst e
      refine ⟨hl,hw,hmem l hl,?_⟩
      intro e he hin hco
      by_cases hi : X.IsInit e
      · have hc' := ha.wf.co_init e u hi hw ⟨l,hin,hmem _ hl⟩
          (fun h => Exec.not_init_own hu (h ▸ hi))
        exact ha.co_cycle hco hc'
      · exact ha.wf.co_irrefl u (unique e l hl he hin hi ▸ hco)
  have hv : X.wv u = .num (w % 2^32) := by simp [Exec.wv,hu,Exec.acc?,Op.mapR]
  obtain ⟨hlen,_⟩ := word_bytes hfp
  have hbits (l : Loc) (hl : l ∈ fp) : (X.space l).bits = 8 := by
    obtain ⟨_,_,rfl⟩ := bytesAt.heap hfp hl
    rw [hx.space]
    rfl
  have hfoot : X.fp u = fp := by simp [Exec.fp,Ev.fp,hu]
  have hnd := bytesAt.distinct hfp
  have hwidth : w % 2^32 < 2^(8*fp.length) := by rw [hlen]; exact Nat.mod_lt _ (by decide)
  exact ⟨fp,w,hfp,Exec.returns_whole hterm hfoot hv hwidth hbits hnd,hg⟩

end

#print axioms complete_tape
#print axioms ElementVisit.initial_word
#print axioms ElementVisit.final_word

end Lachesis.Adam
