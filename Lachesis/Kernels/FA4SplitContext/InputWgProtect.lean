import Kernels.FA4SplitContext.StreamWarp
import Proofs.Kit.ByLocation

/-! # The four register rounds
Every access to a group is an update from one of its own lanes. A
complete execution supplies each of the 128 different lane bits. -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec Tile
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {x g : Nat} (V : Verification H)
include V

theorem group (x g : Nat) :
    H.X.Protected (some 1,.wg x g) (S.prog.Complete H.runs) := by
  have A := Input.registerLanes V.F V.D V.G V.R V.C V.K V.U V.all
  have at_ {e : H.E} (mem : H.X.IsMemOp e) (hit : H.X.In e (some 1,.wg x g))
      (ni : ¬H.X.IsInit e) := W15.describe A mem hit ni
  have good {e : H.E} (mem : H.X.IsMemOp e) (hit : H.X.In e (some 1,.wg x g))
      (ni : ¬H.X.IsInit e) :
      (∀ op ∈ H.X.acc? e, op.2.defined) ∧
      (S.prog.Complete H.runs → (∀ d, ¬H.X.co e d) → (H.X.wv e).owed=false) := by
    obtain ⟨t,ht,hx,hg,_,_,_,ev⟩ := at_ mem hit ni
    obtain ⟨bound,lanes⟩ := Tile.limits H ht
    exact (V.registers (x:=x) (g:=g) (by omega) (by omega)).valid
      (by rw [Writes,acc?,ev]; rfl) hit ni
  have space : H.X.space (some 1,.wg x g)=.res := by
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
    rfl
  constructor
  · exact fun _ wr mem ni nd hit next _ => .inl (W15.group_atomic A wr mem ni nd hit next)
  · intro r _ rd ni plain hit
    obtain ⟨_,_,_,_,_,_,_,ev⟩ := at_ (.inl rd) hit ni
    rw [obj,acc?,ev] at plain
    cases plain
  · exact fun _ {_} ni mem hit => (good mem hit ni).1
  · intro _ _ _ _ _ only ni _ hit
    obtain ⟨_,_,_,_,_,_,_,ev⟩ := at_ (.inr only.1) hit ni
    exact only.2 (by rw [Exec.Reads,acc?,ev]; rfl)
  · intro _ _ _ _ _ _
    rw [space]
    decide
  · rintro _ _ ⟨_,_,loc,_⟩
    simp [space] at loc
  exact fun _ done {_} wr ni hit => (good (.inr wr) hit ni).2 done

theorem group_phase (hit : H.X.In w (some 1,.wg x g)) (upd : H.X.mbUpdate w) : False := by
  cases eq : H.X.acc? w with
  | none => simp [mbUpdate,upd?,eq] at upd
  | some op =>
    obtain ⟨ni,mem⟩ := acc_mem (Option.mem_def.mpr eq)
    obtain ⟨_,_,_,_,_,_,_,ev⟩ := W15.describe
      (Input.registerLanes V.F V.D V.G V.R V.C V.K V.U V.all) mem hit ni
    simp [mbUpdate,upd?,acc?,ev,Op.mapR] at upd

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.group
#print axioms Lachesis.FA4SplitContext.Verification.group_phase
