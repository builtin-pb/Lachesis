import Kernels.MoeDispatch.Send.Stride
import Kernels.MoeDispatch.Send.Arguments

/-! # A payload starts at its host pointer plus the row offset

Every width is divisible by sixteen. The scalar fallback is unreachable.
A short row can leave some lanes with no vectors to send. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j r n z u m p : Nat}

def start (i p u : Nat) := if byteAt u 0 < width p then i+19 else i+18

noncomputable def columns (κ : Fin S.launches.length) (C : Calls) (i j r p : Nat) :=
  [(i+2,field (S := S) κ (8*p) 8 (C.tensor j r p)),
    (i+6,field (S := S) κ (8224+4*p) 4 (width p))]

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem source (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hz : z < C.rows j r)
    (ha : Open (S := S) t.1 allow) (arg : Table C j r (S.launches[t.1].ℓ.arg 1))
    (hu : u < 256) (hp : p < 4)
    (w : T.Walk i i 314 m (header n r u z p) []) :
    T.Walk i (start i p u) (vecPC p u 0) m (working p n r u z (rowBase C j r z p) 0)
      (columns (S := S) t.1 C i j r p) := by
  have h := H.kernel_text t hk
  obtain ⟨large,small⟩ := sourceBound H hk hj hr hz hp
  have w := w.alu (ns := [p,8]) (w := 8*p) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide),Nat.mul_comm])
  have w := w.alu (ns := [524288,8*p]) (w := 524288+8*p) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have w := fetch (x := 212) (o := 8*p) (k := 8) H hk ha w rfl rfl
    (show some (ofInt 64 (↑(524288+8*p)+0)) = some (524288+8*p) from
      congrArg some (ofInt_add (by omega) (by omega))) (.inr rfl)
    (by omega) (by omega) (arg.tensor p hp)
  let b := C.tensor j r p
  have w := w.alu (ns := [b]) (w := b) h rfl rfl rfl rfl rfl rfl
  have w := w.alu (ns := [p,4]) (w := 4*p) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide),Nat.mul_comm])
  have w := w.alu (ns := [524288+8*p,4*p]) (w := 524288+4*p) h rfl rfl rfl rfl rfl
    (by rw [a_sub_nat (by omega) (by omega)]; omega)
  have w := fetch (x := 216) (o := 8224+4*p) (k := 4) H hk ha w rfl rfl
    (show some (ofInt 64 (↑(524288+4*p)+8224)) = some (524288+(8224+4*p)) from
      congrArg some (ofInt_add (by omega) (by omega))) (.inl rfl)
    (by omega) (by omega) (arg.stride p hp)
  have w := w.alu (ns := [width p,z]) (w := z*width p) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mul_comm,Nat.mod_eq_of_lt (by omega)])
  have w := w.alu (ns := [z*width p]) (w := z*width p) h rfl rfl rfl rfl rfl
    (show ofInt 64 (toInt 32 (z*width p)) = z*width p by rw [positive32 small,ofInt_nat (by omega)])
  have w := w.alu (ns := [b,z*width p]) (w := rowBase C j r z p) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt (show rowBase C j r z p < _ by omega))
  have w := w.alu (ns := [p,6]) (w := 64*p) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 64) rfl]; omega)
  have w := w.alu (ns := [1024]) (w := 1024) h rfl rfl rfl rfl rfl rfl
  have w := w.alu (ns := [1024,64*p]) (w := 1024+64*p) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have w := w.alu (ns := [width p,15]) (w := 0) h rfl rfl rfl rfl rfl
    (by rcases width_cases hp with eq|eq|eq <;> rw [eq] <;> rfl)
  have w := w.alu (ns := [0,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have w := w.branch (w := 0) h rfl rfl rfl
  have mw : width p < 2^31 := by rcases width_cases hp with eq|eq|eq <;> omega
  have w := w.alu (ns := [16*u,width p]) (w := ind (width p ≤ byteAt u 0)) h rfl rfl rfl rfl rfl
    (by rw [a_ges,positive32 mw,positive32 (by omega)]; simp [ind,byteAt]; split_ifs <;> omega)
  have w := w.branch (w := ind (width p ≤ byteAt u 0)) h rfl rfl rfl
  by_cases live : byteAt u 0 < width p
  · rw [ite_eq_left (ind_zero (Nat.not_le.mpr live))] at w
    have w := w.alu (ns := [16*u]) (w := byteAt u 0) h rfl rfl rfl rfl rfl rfl
    rw [start,vecPC,working,ite_eq_left live,ite_eq_left live,ite_eq_left live]
    exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_right (ind_ne.mpr (Nat.le_of_not_lt live))] at w
  rw [start,vecPC,working,ite_eq_right live,ite_eq_right live,ite_eq_right live]
  exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.source
