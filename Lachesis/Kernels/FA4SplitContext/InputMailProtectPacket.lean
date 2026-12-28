import Kernels.FA4SplitContext.InputMailProtectTraffic
import Kernels.FA4SplitContext.W15Overwrite

/-! # Four data words in the scheduler mailbox

Every reader has heard the release. The actual source of a read is a
numeric store. That store also separates the read from the initial
value when checking all potential sources of the byte. -/
namespace Lachesis.FA4SplitContext.Verification.Mail
open Front Exec Tile W15
open Corr.Fix.Output (atByte)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j : Nat} {w r : H.E}
  (V : Verification H) (hx : x<c.grid)
  (place : atByte x j ∈ shared x 2384 16)
include V hx place

private theorem fed (R : Readers H) : H.X.FedAt (atByte x j) := by
  intro r w rd nr _ atR wr hit
  by_cases init : H.X.IsInit w
  · have read := R x hx _ place r rd nr atR
    obtain ⟨z,rf⟩ := H.ok.wf.rf_total _ _ rd atR
    obtain ⟨wz,_,hz,_⟩ := H.ok.wf.rf_wf _ _ _ rf
    have nz : ¬H.X.IsInit z := by
      rintro ⟨l,v,ev⟩
      obtain ⟨t,_,_,s,_,_,_,_,ht,rfl,hs,_,act,_⟩ := id read
      apply known_mail V.F V.D V.G ht (b:=s) act hs read rf
      rw [In,fp,ev,List.mem_singleton] at hz
      subst l
      rw [wv,ev,H.graph.initial_value ev]
      simp only [atByte,Launches.prog,Option.bind_some,H.launches]
      rfl
    refine .inr (.inr ⟨z,wz,hz,H.ok.wf.co_init w z init wz ⟨_,hit,hz⟩
      (by rintro rfl; contradiction),?_,to_reader V.F V.D V.G hx place wz nz hz read⟩)
    rintro rfl
    exact (write_only V.F V.D V.G hx place wz nz hz).2 rd
  obtain ⟨s,hs,slot⟩ := component place
  exact .inl ⟨_,(packet_word V.F V.D V.G hx hs slot wr init hit).2⟩

theorem packet :
    H.X.Protected (atByte x j) (S.prog.Complete H.runs) ∧
      ∀ w, H.X.In w (atByte x j) → H.X.mbUpdate w → (H.X.rv w).phase=0 := by
  have R := W15.readers V.F V.D V.G (Input.payload V.F V.D V.G V.R V.U)
  have writer {e} (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (atByte x j)) :=
    V.D.mail x hx _ place e wr ni hit
  have bounds : 2384≤j ∧ j<2400 := by
    obtain ⟨_,_,eq⟩ := shared_byte place
    simp [atByte] at eq
    omega
  refine ⟨⟨order (no_mail_race V.F V.D V.G R hx place),fed V hx place R,?_,?_,?_,?_,?_⟩,?_⟩
  · intro _ e ni mem hit
    rcases mem with rd|wr
    · exact (R x hx _ place e rd ni hit).safe V.F V.D V.G
    obtain ⟨_,_,_,_,_,_,_,_,_,ev,_⟩ := writer wr ni hit
    simp [acc?,ev,Op.mapR,Op.defined]
  · intro e d co _ obj _ _ hit _
    cases (no_owed_mail V.D.mail hx place (H.ok.wf.co_wf _ _ co).1 hit).symm.trans obj
  · exact fun _ {_} _ _ _ _ => space H x j
  · intro _ e far
    exact (far.2.2.2 (resident V (by omega) bounds.2 far.not_init far.1 far.2.1).2).elim
  · intro _ _ e wr ni hit _
    obtain ⟨_,_,_,_,_,_,_,_,_,ev,_⟩ := writer wr ni hit
    rw [wv,acc?,ev]
    rfl
  intro e hit upd
  obtain ⟨ni,rd|wr⟩ := update upd
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ev,_⟩ := R x hx _ place e rd ni hit
    simp [mbUpdate,upd?,acc?,ev,Op.mapR] at upd
  obtain ⟨_,_,_,_,_,_,_,_,_,ev,_⟩ := writer wr ni hit
  simp [mbUpdate,upd?,acc?,ev,Op.mapR] at upd

end Lachesis.FA4SplitContext.Verification.Mail
#print axioms Lachesis.FA4SplitContext.Verification.Mail.packet
