import Kernels.FA4SplitContext.StreamWarp
import Kernels.FA4SplitContext.InputBottomData

/-! # Mailbox events and their owner
Each full word, empty word and payload access has a thread in the same
CTA. This also rules out accesses where the putative index is outside
the launch. -/
namespace Lachesis.FA4SplitContext.Verification.Mail
open Front Exec Tile W15
open Corr.Fix.Output (atByte)
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {x j : Nat} {l : Location}

theorem order (free : ¬H.X.RaceAt l) :
    ∀ {a b}, a ≠ b → H.X.Writes a → H.X.IsMemOp b → ¬H.X.IsInit a → ¬H.X.IsInit b →
      H.X.In a l → H.X.In b l → (H.X.SameUnit a b → (H.X.operand? b).any (· != .acc)) →
      H.X.AtomicWith a b ∨ H.X.Cause a b ∨ H.X.Cause b a ∨ H.X.SameWrite a b := by
  intro a b _ wr mem ni nd hit atD pair
  by_contra! bad
  exact free ⟨a,b,wr,mem,ni,nd,hit,atD,pair,bad⟩

theorem update (upd : H.X.mbUpdate w) : ¬H.X.IsInit w ∧ H.X.IsMemOp w := by
  cases eq : H.X.acc? w with
  | none => simp [mbUpdate,upd?,eq] at upd
  | some op => exact acc_mem (Option.mem_def.mpr eq)

theorem vacant (never : ∀ e, ¬H.X.IsInit e → H.X.IsMemOp e → H.X.In e l → False) :
    H.X.Protected l (S.prog.Complete H.runs) := by
  constructor
  · exact fun _ wr _ ni _ hit => (never _ ni (.inr wr) hit).elim
  · exact fun rd ni _ hit => (never _ ni (.inl rd) hit).elim
  · exact fun _ {_} ni mem hit => (never _ ni mem hit).elim
  · exact fun _ _ _ wr ni _ hit => never _ ni (.inr wr.1) hit
  · exact fun _ {_} ni mem hit => (never _ ni mem hit).elim
  · exact fun _ {_} remote => (never _ remote.not_init remote.1 remote.2.1).elim
  exact fun _ _ {_} wr ni hit => (never _ ni (.inr wr) hit).elim

theorem resident (V : Verification H) (lo : 2368≤j) (hi : j<2400)
    (ni : ¬H.X.IsInit w) (mem : H.X.IsMemOp w) (hit : H.X.In w (atByte x j)) :
    x<c.grid ∧ H.X.originCta w=H.X.home (atByte x j) := by
  obtain ⟨t,i,k,pc,b,ht,ev,kind,raw⟩ := Input.mailbox V.F V.D V.G V.R V.U lo hi ni hit mem
  have same : t.2.1.val=x := by
    cases kind with
    | safe away => exact (away _ raw _ _ lo hi rfl).elim
    | _ =>
      obtain ⟨_,_,eq⟩ := shared_byte raw
      simp [atByte] at eq
      exact eq.1.symm
  exact ⟨same ▸ (Tile.limits H ht).1,Input.Bottom.origin ht same ev⟩

theorem space (H : History c S p f a) (x j : Nat) : H.X.space (atByte x j)≠.local := by
  have sp : H.X.space (atByte x j)=.shared := by
    simp only [atByte,H.graph.space,Launches.prog,Option.bind_some,H.launches]
    rfl
  rw [sp]
  decide

theorem inside {o n} (lo : o ≤ j) (hi : j < o+n) : atByte x j ∈ shared x o n := by
  exact List.mem_map.mpr ⟨j-o,List.mem_range.mpr (by omega),by rw [Nat.add_sub_of_le lo];rfl⟩

end Lachesis.FA4SplitContext.Verification.Mail
#print axioms Lachesis.FA4SplitContext.Verification.Mail.resident
