import Proofs.Exist.Decoded
import Proofs.Kit.Realizable.Units

/-!
# A complete run on a one-dimensional launch

The decoded body supplies the cluster shape and the barrier counts.
The launch has no tensor maps.
-/

namespace Lachesis.Realizable

open Front

variable {d : KDecoded}

/-- A program none of whose lines copies through a map in memory (`tensormap.cp_fenceproxy`) or copies a tile (whose
map could lie in memory) reads no map in memory (`unit_no_map`). -/
theorem placed_of_code {ℓ : KLaunch}
    (h : ∀ p ∈ d.body, match p.2 with | .cpBulk _ _ _ _ (.tile _) .. | .cpFenceProxy .. => False | _ => True) :
    Exist.PlacedMaps (ℓ.prog d) :=
  ⟨fun _ _ _ _ hm => h _ hm, fun _ _ _ _ _ _ hv _ hu => unit_no_map hv (fun _ _ _ _ _ _ _ _ _ he => h _
    (List.mem_of_getElem? he)) hu⟩

/-- A safe one-dimensional launch (`KLaunch.line`) of a checked kernel
whose CTA barriers name literal counts and reduce nothing, and which copies no tile and no map, has a complete
execution. -/
theorem of_safe {text : String} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat}
    {allocs : List Alloc} (hs : ((KLaunch.line G B D args allocs).prog d).Safe)
    {code sr ps} (hb : checkText text code sr ps = true)
    (hi : code.all fun p => match p.2 with | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true)
    (hm : code.all (fun p => match p.2 with | .cpBulk _ _ _ _ (.tile _) .. | .cpFenceProxy .. => false | _ => true) :=
      by rfl) :
    Realizable ((KLaunch.line G B D args allocs).prog d) := by
  have hI := KDecoded.is_of hb hd
  have hm : d.body.all (fun p => match p.2 with | .cpBulk _ _ _ _ (.tile _) .. | .cpFenceProxy .. => false | _ => true) :=
    by rwa [hI.body]
  refine Exist.realizable_of_safe (Exist.fit_of_decoded hd rfl hI.peers
    (Exist.counts_of_immediate ?_) (Exist.syncs_of_immediate ?_) (by simp [Elements,KLaunch.line])
    (placed_of_code fun p hp => ?_)) hs
  · rwa [hI.body]
  · rwa [hI.body]
  · have := List.all_eq_true.mp hm p hp
    split at this <;> simp_all

#print axioms of_safe

end Lachesis.Realizable
