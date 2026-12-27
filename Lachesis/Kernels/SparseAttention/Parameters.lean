import Kernels.SparseAttention.Performed
import Kernels.SparseAttention.Input
import Proofs.Kit.Warp.Sites

/-! # Parameter values in any prefix, as in GatedDelta.Parameters -/

namespace Lachesis.SparseAttention
open Front
variable {k : KLaunch} {d : KDecoded}

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000 in
theorem Setup.noParamWrites (h : Setup k d) :
    d.body.all (fun gi => !Warp.writesParam gi.2) = true := by
  rw [h.body, List.all_map]
  decide +kernel

theorem Setup.unpaired (h : Setup k d) : d.paired = false := by
  rw [h.program]
  decide +kernel

theorem History.param (H : History k d) {o w : Nat} {t : Thread k}
    {r : H.E} {u : Val} {j p : Nat}
    (hr : H.X.ev r = .own t (t,j) p (.acc ⟨parFp o w,.read .weak .ret u⟩)) (n : Nat) :
    u.loaded w n = field k o w := by
  have hn : (d.V.vars.map (·.name)).Nodup := by rw [H.setup.vars]; decide +kernel
  let v := pars[0]'(by decide)
  have hq : d.params[0]? = some v := by rw [H.setup.params]; rfl
  have hname : v.name = parName 0 := rfl
  have nd : (d.params.map (·.name)).Nodup := hn.sublist (List.filter_sublist.map _)
  have honly : ∀ e l, H.X.rf e l r → H.X.IsInit e := by
    intro e l hrf
    have hin := (H.ok.wf.rf_wf e l r hrf).2.2.2
    simp only [Exec.In, Exec.fp, hr, Ev.fp, parFp, List.mem_map] at hin
    obtain ⟨b, _, rfl⟩ := hin
    apply Warp.param_reads H.setup.unpaired hn H.setup.noParamWrites H.issued.1 H.graph H.ok _ hrf
    rw [H.graph.space, ← hname]
    exact Warp.param_space (List.mem_of_getElem? hq) (o+b)
  obtain ⟨y, rfl, hy⟩ := load_of_inits H.graph H.ok hr (a := k.arg 0 / 256 ^ o)
    (fun b z hb => by
      simp only [parFp, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff,
        List.getElem_range] at hb
      obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := hb
      rw [← hname, KLaunch.init_arg H.setup.admits nd hq, Nat.div_div_eq_div_mul, ← pow_add]) honly
  rw [show (parFp o w).length = w by simp [parFp]] at hy
  rw [Val.loaded, field, Nat.field, ← hy, show 2 ^ (8 * w) = 256 ^ w by rw [pow_mul]; rfl]

theorem History.params (H : History k d) {t : Thread k} {i o w : Nat} {v : Val}
    (here : H.Here t i)
    (hr : (H.runs t)[i]? = some ⟨[[.acc ⟨parFp o w,.read .weak .ret v⟩]],[]⟩)
    (x : Nat) : v.loaded w x = field k o w := by
  obtain ⟨e,he⟩ := here i le_rfl (p := 0) (q := 0)
    (z := .acc ⟨parFp o w,.read .weak .ret v⟩) (by rw [own_at hr]; rfl)
  exact H.param he x

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.params
