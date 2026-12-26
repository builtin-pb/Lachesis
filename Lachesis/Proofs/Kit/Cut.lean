import Proofs.Kit.Events

/-! # Events present in a prefix, with asynchronous units -/

namespace Lachesis.Prog.ExecutesUpTo

variable {Th L R Cta Clu E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {host : HostProgram Clu L} {P : Prog Th Cta Clu L R host} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L host) E} (hx : P.ExecutesUpTo runs G)

include hx

theorem finite_noninitial [Finite Th] : {e | ¬G.IsInit e}.Finite := by
  have hf := hx.finite_own (Q := G.IsThread) (fun _ h => h)
  obtain ⟨name, hinj, -, hn, -⟩ := hx
  let units (t : Th) : List (Name Th L) :=
    (runs t).zipIdx.flatMap fun (r, i) =>
      r.unit.zipIdx.flatMap fun (xs, u) => xs.zipIdx.map fun (_, j) => .unit t i u j
  have hu : (⋃ t, {n | n ∈ units t}).Finite := Set.finite_iUnion fun _ => List.finite_toSet _
  refine (hf.union (hu.preimage hinj.injOn)).subset fun e he => ?_
  cases hs : G.ev e with
  | init l v => exact False.elim (he ⟨l,v,hs⟩)
  | own t r k x => exact .inl ⟨t,r,k,x,hs⟩
  | unit i a =>
    obtain ⟨t,n,u,j,r,b,hname,hr,hb,-⟩ := Prog.unit_name hn hs
    obtain ⟨xs,hxs,hj⟩ := Option.bind_eq_some_iff.mp hb
    right
    refine Set.mem_iUnion.mpr ⟨t, ?_⟩
    change name e ∈ units t
    rw [hname]
    exact List.mem_flatMap.mpr ⟨(r,n), mem_zipIdx_of_getElem? hr,
      List.mem_flatMap.mpr ⟨(xs,u), mem_zipIdx_of_getElem? hxs,
        List.mem_map.mpr ⟨(b,j), mem_zipIdx_of_getElem? hj, rfl⟩⟩⟩

/-- Earlier blocking acquires are present also for runs which issue operations. -/
theorem acquire_before {e : E} {t : Th} {i k : Nat} {x : Ev L} (he : G.ev e = .own t (t, i) k x)
    {i' k' j' : Nat} {fp : List L} {a : Op Empty .thread}
    (hpos : i' < i ∨ (i' = i ∧ k' < k)) (hm : ownAt runs t i' k' j' = some (.acc ⟨fp, a⟩))
    (hb : a.blocks = true) (ha : a.acq = true) : ∃ e', G.ev e' = .own t (t, i') k' (.acc ⟨fp,a⟩) := by
  obtain ⟨name, -, hcov, hn, -⟩ := hx
  obtain ⟨n,j,heq,hnm,-⟩ := Prog.own_name hn he
  have hni : i = n := (Prod.mk.inj heq).2
  subst n
  obtain ⟨e', he'⟩ := hcov e t i k j hnm i' k' j' fp a hpos hm hb ha
  exact ⟨e', Prog.ev_own hn he' hm⟩

end Lachesis.Prog.ExecutesUpTo
