import Kernels.FA4SplitContext.StreamGlobal
import Kernels.FA4SplitContext.InputTagged
import Kernels.FA4SplitContext.InputData
import Kernels.FA4SplitContext.InputBottom
import Kernels.FA4SplitContext.InputWgProtect
import Kernels.FA4SplitContext.InputMailProtect
import Kernels.FA4SplitContext.InputBarrier
import Kernels.FA4SplitContext.InputMeet
import Kernels.FA4SplitContext.MatrixClose
import Kernels.FA4SplitContext.MatrixSafeTensor

/-! # Local storage in the second launch -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}
variable (V : Verification H)
include V
open Tile
variable {b : Loc}

theorem shared (x j : Nat) :
    H.X.Protected (Corr.Fix.Output.atByte x j) (S.prog.Complete H.runs) := by
  by_cases small : j<316
  · exact Input.bottom V.F V.D V.G V.R V.U V.C V.K small
  by_cases used : Corr.Fix.Output.used j
  · exact Input.data V.F V.D V.G V.R V.U V.C V.K V.all used
  unfold Corr.Fix.Output.used at used
  exact V.mail (by omega) (by omega)

omit V in
theorem owner (ni : ¬H.X.IsInit e) (hit : H.X.In e (some 1,b)) :
    ∃ t : S.Thread, t.1.val=1 ∧ H.X.thOf e=some t := by
  obtain ⟨t,who,_⟩ := H.by_thread ni
  have tag := H.address_tag who hit
  exact ⟨t,(Option.some.inj (tag.resolve_left (by simp))).symm,who⟩

theorem place (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e) (hit : H.X.In e (some 1,b)) :
    H.X.Protected (some 1,b) (S.prog.Complete H.runs) ∨
    H.X.space (some 1,b)=.param ∧ ∃ n, S.prog.init (some 1,b)=.num n := by
  obtain ⟨t,ht,who⟩ := owner ni hit
  obtain ⟨site,not_heap⟩ := Input.tagged ht who mem hit
  cases site with
  | localByte x j => exact .inl (V.shared x j)
  | argument hv j =>
    have prog : S.launches[secondIndex H].d=forward.program := by
      simp only [secondIndex,H.launches];exact kernel H
    rw [←prog] at hv
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hv
    exact .inr ⟨H.param_space _ hv j,_,H.param_init _ hi j⟩
  | heap m i => exact (not_heap m i rfl).elim
  | cell x i j => exact .inl (Matrix.Tensor.protect V.F V.E V.U V.C V.K x i j)
  | bar x id => exact .inl (Input.bar V.F V.C V.K x id)
  | meet x warp mask n => exact .inl (Input.meet H x warp mask n)
  | group x g => exact .inl (V.group x g)
  | alloc x =>
    exact .inl (Matrix.protect_allocator V.F V.E (fun done t ht _ =>
      History.forward_exits V.U V.all V.supply done t ht) x)

theorem written (ni : ¬H.X.IsInit w) (wr : H.X.Writes w) (hit : H.X.In w (some 1,b)) :
    H.X.Protected (some 1,b) (S.prog.Complete H.runs) :=
  (V.place ni (.inr wr) hit).resolve_right (fun h => ni (H.param_only h.1 wr hit))

theorem no_race : ¬H.X.Race := by
  apply V.race_free
  rintro t w b _ _ _ _ _ ⟨r,d,wr,mem,ni,nd,hit,there,same,na,nb,nc,ns⟩
  rcases (V.written ni wr hit).order (ne_of_conflict wr ni same na) wr mem ni nd hit there same with
    h|h|h|h
  exacts [na h,nb h,nc h,ns h]

theorem local_feed (b : Loc) : H.X.FedAt (some 1,b) := by
  intro r w rd ni plain hit wr hw
  rcases V.place ni (.inl rd) hit with safe|⟨sp,n,init⟩
  · exact safe.feed rd ni plain hit wr hw
  obtain ⟨l,v,ev⟩ := H.param_only sp wr hw
  rw [In,fp,ev,List.mem_singleton] at hw
  subst l
  exact .inl ⟨n,by rw [wv,ev,H.graph.initial_value ev,init]⟩

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.no_race
#print axioms Lachesis.FA4SplitContext.Verification.local_feed
