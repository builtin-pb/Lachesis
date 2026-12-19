import Proofs.Kit.Staging.Copy
import Proofs.FA4.Output.Statement
import Proofs.FA4.Staging.Data
import Proofs.Kit.Value.Transfer
import Proofs.Kit.Value.Access
import Proofs.Kit.Value.Tile

/-! # Supplying a word from a pair of staged bytes

The profile determines the last shared writers. The tile record
determines whether each writer is a copy or a zero fill. -/

namespace Lachesis.FA4.Out

open Front Staging

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {e i : E} {pos q sh n : Nat} {s : Thread ℓ}
  {src dst fill lm : List Loc} {x v y : Val} {addr : Option Nat}

def Stable (d : KDecoded) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop :=
  ∀ {r l i}, Input d G r → G.In r l → G.Writes i → G.In i l → G.IsInit i ∧ ∃ v, G.wv i = .num v

/-- Every global byte of a load comes from the launch. -/
private theorem initial_byte {r : E} {l : Loc} {p a : Nat} (hevents : (ℓ.prog d).Executes runs G)
    (ha : G.Admitted) (stable : Stable d G)
    (h : Input d G r) (hr : (G.fp r)[p]? = some l)
    (hl : ℓ.allocLoc 1 a = some l) :
    ∃ i, G.ev i = .init l (ℓ.init d l) ∧ G.Delivers i r p 8 (initByte ℓ d a) := by
  have hin : G.In r l := List.mem_of_getElem? hr
  obtain ⟨k,n,rfl⟩ := h.heap hin
  obtain ⟨_,_,_,he⟩ := h.ev
  obtain ⟨i,hi⟩ := ha.wf.rf_total _ _ h.read hin
  obtain ⟨hw,-,hi',-⟩ := ha.wf.rf_wf _ _ _ hi
  obtain ⟨init,v,hv⟩ := stable h hin hw hi'
  obtain ⟨l,y,hy⟩ := init
  simp only [Exec.In,Exec.fp,hy,List.mem_singleton] at hi'
  subst l
  have hy' : y = ℓ.init d (.heap k n) := hevents.initial_value hy
  simp only [Exec.wv,hy,hy'] at hv
  have bound : v < 256 := by
    simp only [KLaunch.init,Loc.init] at hv
    split at hv
    next w _ => cases hv; exact w.isLt
    contradiction
  refine ⟨i,hy.trans (by rw [hy']),.heap k n,0,hi,by rw [Exec.fp,hy]; rfl,hr,
    by rw [hevents.space]; rfl,?_⟩
  simp only [Exec.wv,hy,hy',hv,initByte,hl,Option.map_some,part_eight,pow_zero,Nat.div_one,
    Nat.mod_eq_of_lt bound]

theorem supply (hevents : (ℓ.prog d).Executes runs G) (ha : G.Admitted) (valid : ¬G.Invalid)
    (stable : Stable d G)
    (hg : (runs s)[n]? = some (tileRec src dst lm fill 16384 x y))
    (fp : (G.fp e)[pos]? = some (shared s.1 sh))
    (hs : match (generalizing := false) addr with
      | some a => ∃ p : Nat, dst[p]? = some (shared s.1 sh) ∧ ∃ l, src[p]? = some l ∧ ℓ.allocLoc 1 (a+q) = some l
      | none => shared s.1 sh ∈ fill)
    (input : ∀ {rd j}, G.ev rd = .unit j ⟨src,.read .weak (.feed .src) x⟩ → Input d G rd)
    (copy : ∀ {w j rd}, G.ev j = .own s (s,n) 0 (.issue .bulkMb) →
      G.ev w = .unit j ⟨dst,.copy rd⟩ → Input d G rd → G.In w (shared s.1 sh) → G.rf w (shared s.1 sh) e)
    (zero : ∀ {w j}, G.ev j = .own s (s,n) 0 (.issue .bulkMb) →
      G.ev w = .unit j ⟨fill,.write .weak 0⟩ → G.In w (shared s.1 sh) → G.rf w (shared s.1 sh) e) :
    ∃ w, G.Delivers w e pos 8 (match (generalizing := false) addr with
      | some a => initByte ℓ d (a+q)
      | none => 0) := by
  have hi : ownAt runs s n 0 0 = some (.issue .bulkMb) := by rw [ownAt,hg]; rfl
  have width : (G.space (shared s.1 sh)).bits = 8 := by rw [hevents.space]; rfl
  cases addr with
  | some a =>
    obtain ⟨p,hdst,l,hsrc',hl⟩ := hs
    obtain ⟨w,j₀,rd,hw₀,hj₀,hrd⟩ := hevents.unit_copy (j := 1) (k := 0) (dst := dst)
      (src := src) (s := .weak) (o := .feed .src) (v := x) hg rfl rfl hi
    have initial := input hrd
    obtain ⟨_,_,del⟩ := initial_byte hevents ha stable initial (p := p) (by simpa only [Exec.fp,hrd] using hsrc') hl
    have dest : (G.fp w)[p]? = some (shared s.1 sh) := by simpa only [Exec.fp,hw₀] using hdst
    exact ⟨w,_,p,copy hj₀ hw₀ initial (List.mem_of_getElem? dest),
      dest,fp,width,del.copy ha valid hrd hw₀⟩
  | none =>
    change shared s.1 sh ∈ fill at hs
    have hf : fill.isEmpty = false := by cases fill <;> simp_all only [List.not_mem_nil,List.isEmpty_cons]
    obtain ⟨w,j₀,hw₀,hj₀⟩ := hevents.unit_write (j := 3) (fp := fill) (s := .weak) (n := 0)
      hg (by simp [tileRec,hf]) hi
    obtain ⟨p,hp'⟩ := List.mem_iff_getElem?.mp hs
    have dest : (G.fp w)[p]? = some (shared s.1 sh) := by simpa only [Exec.fp,hw₀] using hp'
    exact ⟨w,_,p,zero hj₀ hw₀ (List.mem_of_getElem? dest),
      dest,fp,width,by simp [Exec.wv,Exec.acc?,hw₀,Val.part,bits]⟩

theorem assemble {ls : List Loc} {o : AsyncOperand} (ha : G.Admitted) (valid : ¬G.Invalid)
    (he : G.ev e = .unit i ⟨ls,.read .weak (.feed o) v⟩)
    (get : ∀ q < 2, ∃ w, G.Delivers w e (2*pos+q) 8
      (match (generalizing := false) addr with | some a => initByte ℓ d (a+q) | none => 0))
    (hm : ∀ a, o ≠ .map a true := by simp) :
    v.part 16 pos = some (match (generalizing := false) addr with
      | some a => initByte ℓ d a + 256 * initByte ℓ d (a+1)
      | none => 0) := by
  obtain ⟨_,lo⟩ := get 0 (by decide)
  obtain ⟨_,hi⟩ := get 1 (by decide)
  have h₀ := lo.operand ha valid he hm
  have h₁ := hi.operand ha valid he hm
  cases v <;> try contradiction
  rename_i n
  simp only [part_eight,Nat.add_zero] at h₀ h₁
  rw [Val.part,bits,show 16*pos = 8*(2*pos) by omega,half_bytes,
    Option.some.inj h₀,Option.some.inj h₁]
  cases addr <;> rfl

#print axioms supply
#print axioms assemble
end Lachesis.FA4.Out
