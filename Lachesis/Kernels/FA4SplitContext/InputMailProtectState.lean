import Kernels.FA4SplitContext.InputMailProtectTraffic

/-! # The full and empty words in the work mailbox
An arrival advances one of the two initialized barriers. Even the
512th return reads phase zero. -/
namespace Lachesis.FA4SplitContext.Verification.Mail
open Front Exec Tile W15
open Corr.Fix.Output (atByte)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j : Nat} {w : H.E}
  (V : Verification H) (lo : 2368≤j) (hi : j<2384)
include V lo hi

private theorem control (ni : ¬H.X.IsInit w) (mem : H.X.IsMemOp w)
    (hit : H.X.In w (atByte x j)) :
    (H.X.Reads w → H.X.obj w) ∧ (∀ op ∈ H.X.acc? w, op.2.defined) ∧
    (H.X.mbUpdate w → (H.X.rv w).phase=0) ∧
    (S.prog.Complete H.runs → H.X.Writes w →
      (∀ d, ¬H.X.co w d) → (H.X.wv w).owed=false) := by
  obtain ⟨t,i,k,pc,b,ht,ev,kind,raw⟩ := Input.mailbox V.F V.D V.G V.R V.U
    lo (by omega) ni hit mem
  cases kind with
  | safe away => exact (away _ raw _ _ lo (by omega) rfl).elim
  | init =>
    refine ⟨by simp [Exec.Reads,acc?,ev,Op.reads,Op.mapR],?_,
      by simp [mbUpdate,upd?,acc?,ev,Op.mapR],?_⟩
    · simp [acc?,ev,Op.mapR,Op.defined]
    intro _ _ _
    rw [wv,acc?,ev]
    rfl
  | @sample odd k s q v _ query =>
    have ok := Proper.waiting V.G (Tile.queries V.F) ht ev
    refine ⟨?_,ok.defined,ok.phase,ok.free⟩
    intro _
    rw [obj,acc?,ev]
    cases q with
    | ret => contradiction
    | test d | wait d => cases d <;> first | contradiction | rfl
  | @publish odd v =>
    have ok := Proper.arrives V.F V.D V.G
      (Matrix.Progress.returns V.F V.D V.G V.R V.E V.C V.K) ht (odd:=odd) (v:=v) ev
    exact ⟨fun _ => by rw [obj,acc?,ev];rfl,ok.defined,ok.phase,ok.free⟩
  | payload low =>
    obtain ⟨_,_,eq⟩ := shared_byte raw
    simp [atByte] at eq
    omega

theorem state (hx : x<c.grid) :
    H.X.Protected (atByte x j) (S.prog.Complete H.runs) ∧
      ∀ w, H.X.In w (atByte x j) → H.X.mbUpdate w → (H.X.rv w).phase=0 := by
  have high : j<2400 := by omega
  obtain ⟨b,place⟩ : ∃ b, atByte x j ∈ shared x (offset b) 8 := by
    by_cases start : j<2376
    · exact ⟨false,inside (o:=2368) lo start⟩
    exact ⟨true,inside (o:=2376) (by omega) hi⟩
  have read := Input.states V.F V.D V.G V.R V.U x hx b _ place
  refine ⟨⟨order (W15.no_race V.G hx place read),?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro r _ rd ni plain hit
    cases plain.symm.trans ((control V lo hi ni (.inl rd) hit).1 rd)
  · exact fun _ {_} ni mem hit => (control V lo hi ni mem hit).2.1
  · intro w d co _ obj wd nd hit atD
    by_cases ni : H.X.IsInit w
    · cases (Input.Bottom.initial ni hit).symm.trans obj
    exact wd.2 (no_reinit V.G hx place (H.ok.wf.co_wf _ _ co).1 ni hit wd.1 nd atD co)
  · exact fun _ {_} _ _ _ _ => space H x j
  · intro _ e far
    exact (far.2.2.2 (resident V lo high far.not_init far.1 far.2.1).2).elim
  · exact fun _ done {_} wr ni hit => (control V lo hi ni (.inr wr) hit).2.2.2 done wr
  intro w hit upd
  obtain ⟨ni,mem⟩ := update upd
  exact (control V lo hi ni mem hit).2.2.1 upd

end Lachesis.FA4SplitContext.Verification.Mail
#print axioms Lachesis.FA4SplitContext.Verification.Mail.state
