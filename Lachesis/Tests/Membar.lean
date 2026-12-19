import Tools.Runner

/-!
# `membar` read as the fence it is, decided on programs

On `sm_70` and later "membar is a synonym for fence.sc", its levels `.cta`, `.gl` and `.sys` the scopes `.cta`, `.gpu`
and `.sys` (S:27074–27076), and "membar.proxy is a synonym for fence.proxy" (S:27108): the front end's `membar` and `fence.proxy`
forms. The programs are the litmus files' (`litmus/fences/sb-membar-gl-cross-cta`,
`litmus/memory/mp-release-gpu-flag-membar-cta-weak-read-races`), their fence, launch or placement changed for a twin.

* **The spelling** (`membar_reads_as_fence`): each `membar` form the front end takes reads as the very code its fence
  spelling reads as, so any other level, order or window fails it (`membar.proxy.alias` as `fence.proxy.alias`), and a
  level PTX does not list (`membar.gpu`, `membar.cluster`), a qualifier more (`membar.gl.sc`)
  or a window PTX does not spell (`membar.proxy.async.shared`: `.proxykind` lists `.async.shared::{cta, cluster}`,
  S:27009) is not read (`membar_refusals`).
* **`.sc`, not `.acq_rel`** (S:7261–7262, S:7270–7271): store buffering across two CTAs is forbidden, the program clean,
  with `membar.gl` or `membar.sys` on both sides, and between two warps of one CTA with `membar.cta`
  (`sb_membar_forbidden`); with `fence.acq_rel` of the same scope it is admitted (`sb_acq_rel_admitted`), as it would
  be with `membar` read as `fence.acq_rel`.
* **The level's scope** (S:7097–7108, S:7278–7280): with `membar.cta` on both sides, store buffering across two CTAs is
  admitted, in two clusters and in one (`sb_membar_cta_cross_admitted`), where `.gpu` and `.cluster` forbid it; and a
  relaxed `.gpu` poll of another CTA's release flag, then `membar.cta`, acquires nothing, so the weak read of the data
  races with its store, where `membar.gl` acquires and the stale read is forbidden, the program clean
  (`mp_membar_level`). `.cta` read as `.gpu` or `.cluster` fails the first; `.gl` read as `.cta` fails
  `sb_membar_forbidden` and the clean `membar.gl` reader.
-/

namespace Lachesis.Tests.Membar

open Lachesis Lachesis.PTX Lachesis.Runner

/-! ## The spelling -/

/-- One thread's store and fence `f`. -/
def lone (f : String) : String :=
  "name A fence's spelling\nexpect allowed\ndecl .global .u32 x;\n" ++
  s!"thread 0 0\n  st.global.u32 [x], 1;\n  {f};\nfinal x = 1\n"

/-- A litmus text's code as the front end reads it, each thread's, printed. -/
def code (text : String) : Option String :=
  (Front.readLitmus text).toOption.map fun R => reprStr (R.d.threads.map (·.env.code))

theorem membar_reads_as_fence :
    [("membar.cta", "fence.sc.cta"), ("membar.gl", "fence.sc.gpu"), ("membar.sys", "fence.sc.sys"),
     ("membar.proxy.async", "fence.proxy.async"), ("membar.proxy.async.global", "fence.proxy.async.global"),
     ("membar.proxy.async.shared::cta", "fence.proxy.async.shared::cta"),
     ("membar.proxy.async.shared::cluster", "fence.proxy.async.shared::cluster"),
     ("membar.proxy.alias", "fence.proxy.alias")].all
      (fun (m, f) => (code (lone m)).isSome && code (lone m) == code (lone f)) = true := by native_decide

theorem membar_refusals :
    ["membar.gpu", "membar.cluster", "membar.gl.sc", "membar", "membar.proxy", "membar.proxy.async.shared"].all
      (fun f => (Front.readLitmus (lone f)).toOption.isNone) = true := by native_decide

/-! ## `.sc`, not `.acq_rel` -/

/-- `litmus/fences/sb-membar-gl-cross-cta`: store buffering between thread 0 of CTA 0 and thread 0 of CTA 1, `membar.gl`
between each store and load. -/
def sbFile : String := include_str "../../litmus/fences/sb-membar-gl-cross-cta.litmus"

/-- Its program with fence `f`. -/
def sbCross (f : String) : String := sbFile.replace "  membar.gl;\n" s!"  {f};\n"

/-- With fence `f`, between warps 0 and 1 of one CTA. -/
def sbWarps (f : String) : String := ((sbCross f).replace "grid 2\n" "block 64\n").replace "thread 1 0\n" "thread 0 32\n"

/-- With fence `f`, its two CTAs one cluster. -/
def sbCluster (f : String) : String := (sbCross f).replace "grid 2\n" "grid 2\ncluster 2\n"

theorem sb_membar_forbidden :
    summary sbFile = some ([], false) ∧ summary (sbCross "membar.sys") = some ([], false) ∧
    summary (sbWarps "membar.cta") = some ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

theorem sb_acq_rel_admitted :
    (verdictOf (sbCross "fence.acq_rel.gpu")).toOption.map (·.1.admits) = some true ∧
    (verdictOf (sbWarps "fence.acq_rel.cta")).toOption.map (·.1.admits) = some true := by
  constructor <;> native_decide

/-! ## The level's scope -/

theorem sb_membar_cta_cross_admitted :
    (verdictOf (sbCross "membar.cta")).toOption.map (·.1.admits) = some true ∧
    (verdictOf (sbCluster "membar.cta")).toOption.map (·.1.admits) = some true ∧
    summary (sbCluster "fence.sc.cluster") = some ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- `litmus/memory/mp-release-gpu-flag-membar-cta-weak-read-races`: message passing from CTA 0 to CTA 1, the data stored
weakly, the flag by `st.release.gpu`; the reader polls the flag by `ld.relaxed.gpu` until 1, then `membar.cta`, then
reads the data weakly. -/
def mpFile : String := include_str "../../litmus/memory/mp-release-gpu-flag-membar-cta-weak-read-races.litmus"

theorem mp_membar_level :
    (verdictOf mpFile).toOption.map (·.1.faults.contains "race") = some true ∧
    summary ((mpFile.replace "  membar.cta;\n" "  membar.gl;\n").replace "reads 1 1 _" "reads 1 1 0") =
      some ([], false) := by
  constructor <;> native_decide

#print axioms membar_reads_as_fence
#print axioms membar_refusals
#print axioms sb_membar_forbidden
#print axioms sb_acq_rel_admitted
#print axioms sb_membar_cta_cross_admitted
#print axioms mp_membar_level

end Lachesis.Tests.Membar
