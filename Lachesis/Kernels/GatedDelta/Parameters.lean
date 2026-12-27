import Kernels.GatedDelta.Load
import Kernels.GatedDelta.History
import Proofs.Kit.Warp.Sites

/-! # The arguments in every admitted prefix

Parameter loads can precede a stall or a failed instruction.
Warp.param_reads applies also in those cases. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded}

def parFp (i o w : Nat) : List Loc :=
  (List.range w).map fun j => .byte (parName i) none (o+j)

def parVec (i o w n : Nat) : List (List Loc) :=
  (List.range n).map fun j => parFp i (o+j*w) w

theorem Setup.parElems (h : Setup k d) (t : Thread k) {i o w n : Nat} {v : Var}
    (hv : pars[i]? = some v)
    (hm : o + w*n ≤ v.size ∧ 0 < w*n ∧ o % (w*n) = 0 ∧
      v.align % (w*n) = 0 ∧ 2 ^ 18 * (i+1) % (w*n) = 0) :
    (env k d t).elems (.sp .param) w n (2^18 * (i+1) + o) = some (parVec i o w n) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hm
  simp only [Env.elems, h.par t v hv (show o < v.size by omega) h3 h4 h5,
    Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def,
    Option.bind_some, parVec]
  refine mapM_all fun j hj => mapM_all fun r hr => ?_
  have hj' := Nat.mul_le_mul_right w (List.mem_range.mp hj : j+1 ≤ n)
  rw [Nat.succ_mul, Nat.mul_comm n w] at hj'
  rw [List.mem_range] at hr
  rw [Nat.add_assoc _ o, Nat.add_assoc _ (o + j*w)]
  exact h.par t v hv (by omega) (Nat.mod_one _) (Nat.mod_one _) (Nat.mod_one _)

def Tree.parameter (k : KLaunch) (i o w n : Nat) : Tree → Tree :=
  fixed w (parVec i o w n) fun j => (k.arg i).field (o+j*w) w

theorem Walk.parameter (h : Setup k d) {t : Thread k} {pc m n i o w a : Nat}
    {ds : List Nat} {b : Regs} {q : Tree} {v : Var}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .ld .weak (.sp .param) w ds (.imm a)))
    (hi : a / 2^18 = i) (ho : a % 2^18 = o) (hv : pars[i-1]? = some v)
    (hm : 0 < i ∧ o + w*ds.length ≤ v.size ∧ 0 < w*ds.length ∧ o % (w*ds.length) = 0 ∧
      v.align % (w*ds.length) = 0 ∧ 2 ^ 18 * i % (w*ds.length) = 0)
    (cont : Walk (env k d t) n (pc+1) m
      (put b ds fun j => (k.arg (i-1)).field (o+j*w) w) q) :
    Walk (env k d t) (n+1) pc m b (Tree.parameter k (i-1) o w ds.length q) := by
  refine fixed h hp hc (a := a) rfl ?_ cont
  have e : 2^18 * (i-1+1) + o = a := by omega
  rw [← e]
  exact h.parElems t hv (by rw [Nat.sub_add_cancel hm.1]; exact hm.2)

set_option maxHeartbeats 1600000 in
theorem Setup.noParamWrites (h : Setup k d) :
    d.body.all (fun gi => !Warp.writesParam gi.2) = true := by
  rw [h.body, List.all_map]
  decide +kernel

theorem Setup.unpaired (h : Setup k d) : d.paired = false := by
  rw [h.program]
  decide +kernel

theorem History.param (H : History k d) {i o w : Nat} {v : Var} {t : Thread k}
    {r : H.E} {u : Val} {j p : Nat} (hv : pars[i]? = some v)
    (hr : H.X.ev r = .own t (t,j) p (.acc ⟨parFp i o w, .read .weak .ret u⟩)) (n : Nat) :
    u.loaded w n = (k.arg i).field o w := by
  have hn : (d.V.vars.map (·.name)).Nodup := by rw [H.setup.vars]; decide +kernel
  have hq : d.params[i]? = some v := by rw [H.setup.params]; exact hv
  have hb : i < 31 := by
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hv
    have : pars.length = 31 := rfl
    omega
  have hname := (par_shape i hb v (by simp [hv])).2.1
  have nd : (d.params.map (·.name)).Nodup := hn.sublist (List.filter_sublist.map _)
  have honly : ∀ e l, H.X.rf e l r → H.X.IsInit e := by
    intro e l hrf
    have hin := (H.ok.wf.rf_wf e l r hrf).2.2.2
    simp only [Exec.In, Exec.fp, hr, Ev.fp, parFp, List.mem_map] at hin
    obtain ⟨b, _, rfl⟩ := hin
    apply Warp.param_reads H.setup.unpaired hn H.setup.noParamWrites H.issued.1 H.graph H.ok _ hrf
    rw [H.graph.space, ← hname]
    exact Warp.param_space (List.mem_of_getElem? hq) (o+b)
  obtain ⟨y, rfl, hy⟩ := load_of_inits H.graph H.ok hr (a := k.arg i / 256 ^ o)
    (fun b z hb => by
      simp only [parFp, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff,
        List.getElem_range] at hb
      obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := hb
      rw [← hname, KLaunch.init_arg H.setup.admits nd hq, Nat.div_div_eq_div_mul, ← pow_add]) honly
  rw [show (parFp i o w).length = w by simp [parFp]] at hy
  rw [Val.loaded, Nat.field, ← hy, show 2 ^ (8 * w) = 256 ^ w by rw [pow_mul]; rfl]

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.parameter
#print axioms Lachesis.GatedDelta.History.param
