import Kernels.FA4Backward.Main.ComputeValueAcrossBytes
import Kernels.FA4Backward.Main.ExchangeLatest

/-! # The A operand of each dQ product, including its peer copy -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Script Exec Issuer
open FA4Causal (sm spot)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {C : Logged D H}
  {pos : S.Thread → Nat → Nat} {t u : S.Thread} {b : Nat → Nat}
  {i j k q n r c y a : Nat} {w o e f z : H.E} {p : Producer D}

theorem at_spill (path : Load.Evidence D H pos)
    (clock : Exchange.Timeline D H pos) (ready : Exchange.Transfers D H pos)
    (placed : C.pos = Load.statPos pos) (src : Load.DerivativeRead D H pos t i q n j e)
    (reader : Exchange.Reader D H pos i o) {rows : Nat → Prop}
    (loc : ∀ p : Producer D, block p.t = block t+q → rows (tid p.t%128) →
      ∀ w k a, Exchange.Put D H pos p.t i j k w → H.X.In w (some 1,sm (block p.t) a) →
        H.X.In o (some 1,sm (block p.t) a)) :
    C.AtSpill o (block t+q) i j rows := by
  intro p cta step half row w a v own l hl
  obtain ⟨_,paid⟩ := ready.publish src p.t p.active ⟨p.lo,p.hi⟩ cta
  have put := spill_write (p:=p) path placed (step.symm ▸ paid) own
  rw [step,half] at put
  have hit := spill_byte own hl
  obtain ⟨d,_,rfl⟩ := mem_sharedBytes.mp hl
  exact clock.rf path (.put put) reader hit (loc p cta row _ _ _ put hit)

theorem via_peer (path : Load.Evidence D H pos)
    (clock : Exchange.Timeline D H pos) (ready : Exchange.Transfers D H pos)
    (placed : C.pos = Load.statPos pos) (src : Load.DerivativeRead D H pos t i q n j e)
    (remote : j ≠ q) :
    ∃ o r w v,
      H.X.ev r = .unit o ⟨sharedBytes (block t+q) 132096 16384,.read .weak (.feed .src) v⟩ ∧
      H.X.ev w = .unit o ⟨sharedBytes (block t+j) (181248+16384*q) 16384,.copy r⟩ ∧
      C.AtSpill r (block t+q) i j (fun _ => True) ∧
      ∀ m < 128, m/16 = n → ∀ l < 64, ∀ b < 2,
        H.X.rf w (some 1,sm (block t+j) (181248+16384*q+spot m l b)) e := by
  obtain ⟨a,u,o,r,w,copy,home,dest⟩ := ready.move src remote
  obtain ⟨v,ev⟩ := copy.rd
  rw [home] at ev
  have even := src.who.even
  have axis := src.half
  have land : Compute.landing u = 181248+16384*q := by unfold Compute.landing; omega
  have cp := copy.cp
  rw [dest,land] at cp
  refine ⟨o,r,w,v,ev,cp,at_spill path clock ready placed src (.copy copy) ?_,?_⟩
  · intro p cta _ x k a put hit
    exact reads_copy (p:=p) src copy put home cta remote hit
  intro m hm row l hl b hb
  exact clock.rf path (.peer copy) (.mma src) (arrives cp hm hl hb) (reads_byte src row hl hb)

theorem across (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (clock : Exchange.Timeline D H pos) (ready : Exchange.Transfers D H pos)
    (placed : C.pos = Load.statPos pos) (t : S.Thread) (b : Nat → Nat)
    (h : Elected D H t b) (j : Nat) (hj : j < 2)
    (i : Nat) (hi : i < work D t) (q : Nat) (hq : q < 2) (n : Nat) (hn : n < 8) :
    C.Across (h.query path.runs hj hi hq hn) i q n := by
  intro e read
  have src := derivative_read path hc h hj hi hq hn read
  by_cases same : j=q
  · rw [ite_eq_left same]
    subst j
    apply at_spill path clock ready placed src (.mma src)
    intro p cta row w k a put hit
    exact reads_local src put cta row hit
  rw [ite_eq_right same]
  exact via_peer path clock ready placed src same

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.across
