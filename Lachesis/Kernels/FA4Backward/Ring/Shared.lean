import Kernels.FA4Backward.Ring.Window
import Proofs.Kit.Launches

/-!
# Shared words and phase windows across launches

Use the actual mapped bytes. Shared, Tensor Memory and resource accesses
are all outside host allocations. In particular the eight bytes of an
mbarrier retain their launch identity and have one address even when a
remote copy and a local wait access them in different orders.
-/

namespace Lachesis.Front.Launches
open Exec

variable {S : Launches} {Th Cta E : Type} [Inhabited Cta]
variable {G : Exec (ids Th Cta (Nat × Nat) (Option Nat × Loc) S.host) E} {a : E}

private theorem space_heap (S : Launches) (o : Option Nat) (i b : Nat) :
    S.prog.space (o,.heap i b) = .global := by
  change (o.bind (S.launches[·]?)).elim .global (fun g => g.d.V.spaceOf (.heap i b)) = .global
  cases o.bind (S.launches[·]?) <;> rfl

/-- Supplies the lone-byte premise for either side of an asynchronous handoff. -/
theorem lone_non_global (hsp : G.space = S.prog.space) :
    ∀ l : Option Nat × Loc, G.space l ≠ .global → (ids Th Cta (Nat × Nat) (Option Nat × Loc) S.host).Lone l := by
  intro x hx
  obtain ⟨o,l⟩ := x
  refine lone (S := S) (Th := Th) (Cta := Cta) ?_
  intro i b he
  apply hx
  rw [hsp, he]
  exact space_heap S o i b

/-- A nonempty access off the global state space names address zero.
No order of bytes, or equality between the lists of names, is required. -/
theorem address_non_global (hsp : G.space = S.prog.space) (hi : ¬G.IsInit a)
    (hin : ∃ l, G.In a l) (mem : ∀ l, G.In a l → G.space l ≠ .global) :
    G.address a = some 0 := by
  obtain ⟨xs,hfp,had⟩ := fp_raw hi
  have eq := Ids.Lone.map (I := ids Th Cta (Nat × Nat) (Option Nat × Loc) S.host)
    (fp := xs) fun l hl => lone_non_global (G := G) hsp l
      (mem l (show G.In a l by rwa [Exec.In,hfp]))
  rw [eq] at hfp
  obtain ⟨x,hx⟩ := hin
  have ne : xs ≠ [] := List.ne_nil_of_mem (show x ∈ xs by rwa [Exec.In,hfp] at hx)
  obtain ⟨⟨o,l⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil ne
  rw [had]
  apply Launches.address_own
  rintro i b rfl
  exact mem (o,.heap i b) (by rw [Exec.In,hfp]; exact .head _) (by rw [hsp]; exact space_heap S o i b)

end Lachesis.Front.Launches

namespace Lachesis.Exec.Ring

/-- The Q and dO words can shed K and V transactions after phase zero.
Use this on both sides of Protocol.empty. -/
theorem Mode.empty_ring (c : Nat) (ps : List Nat) (m : Nat) :
    (Mode.ring c ps).state m ∅ = .mbar ⟨c,m,c,0⟩ := by
  simp [Mode.state, Mode.came, Mode.debt, Mode.brought]

namespace Plan.Protocol
open Front

variable {E W : Type}

/-- D58 from a cover by plans, one per cluster if desired. This generalizes
the argument in Kernels.FA4Causal.Right to include remote relaxed arrivals. -/
theorem no_window {I : Ids} {G : Exec I E} (h : G.Admitted)
    (cover : ∀ a, G.mbUpdate a →
      ∃ (P : Plan W E) (shape : W → Nat → Mode) (w : W), P.Protocol shape G ∧ (∀ e, P.dom e) ∧ P.Arr w a) :
    ¬G.UnwaitedPhase := by
  rintro ⟨a,hmb,hpos,hn⟩
  obtain ⟨P,shape,w,H,hd,m,p,ha⟩ := cover a hmb
  have hp := ((H.good h a).arr ha).phase
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨q,hq,hbef,heq⟩ := H.return_path h ha
    have ha' : P.Arr w a := ⟨_,_,ha⟩
    obtain ⟨z,hw⟩ := H.word w ⟨a,.inl ha'⟩
    have hr := H.waiting h hw (show P.Wait w q from ⟨_,hq⟩)
    have hfp : G.SameFp q a := fun l => (hr.fp l).trans (hw.arr a ha' l).symm
    rcases H.test hq with ⟨_,hc⟩ | ⟨hnamed,_⟩
    · exact hn ⟨q,(hc.facts h).query _ rfl,hfp,heq.trans hp.symm,.inr hbef,H.no_reset hd hw h ha' hr⟩
    have hu := ((H.update ha).modifies (Mode.upd_obj ..)).update
    rw [← H.named w (m+1)] at hnamed
    cases he : shape w (m+1) <;> simp [he, Mode.named] at hnamed
    simp [Exec.mbUpdate, hu, he, Mode.upd] at hmb

/-- A unit's signal uses the generic proxy even when its data used the
asynchronous proxy. -/
theorem object_proxy {I : Ids} {G : Exec I E} {a : E} (h : G.obj a) : G.proxy a = .generic := by
  cases he : G.ev a with
  | init => simp [Exec.proxy, he]
  | own => exact proxy_thread he (.inl h)
  | unit i x =>
    have ho : x.op.obj := (obj_unit he).symm.trans h
    have hn : x.op.operand? = none := by
      generalize x.op = o at ho ⊢
      cases o with
      | read _ u _ => cases u; cases ho
      | _ => rfl
    simp [Exec.proxy, he, hn, ho]

variable {S : Launches} {Th Cta : Type} [Inhabited Cta]
variable {G : Exec (ids Th Cta (Nat × Nat) (Option Nat × Loc) S.host) E} {P : Plan W E} {shape : W → Nat → Mode} {w : W} {a q : E} {j m p : Nat}

/-- A particular update of a completed phase. The word may be a named
barrier or a shared mbarrier. An arrival beyond the scope of a waiter
contributes to execution precedence alone. -/
theorem heard (H : P.Protocol shape G) (h : G.Admitted) (hsp : G.space = S.prog.space)
    (ha : P.arr w j p a) (hq : P.wait w m q) (hj : j < m)
    (mem : ∀ l, G.In q l → G.space l ≠ .global) :
    G.Before a q ∧ (G.ScopeIncludes a q → G.ScopeIncludes q a →
      G.Obs a q ∧ (G.rel a → G.acq q → G.Sync a q)) := by
  obtain ⟨b,hb,hbefore,hheard⟩ := ((H.good h q).wait hq).reached j hj p (H.bounds ha)
  have eq := H.unique hb ha
  subst b
  refine ⟨hbefore, fun sa sq => hheard ?_⟩
  have ha' : P.Arr w a := ⟨_,_,ha⟩
  obtain ⟨z,hw⟩ := H.word w ⟨a,.inl ha'⟩
  obtain ⟨l,hl⟩ := hw.byte
  have ra := H.reading hw ha'
  have rq := H.waiting h hw (show P.Wait w q from ⟨_,hq⟩)
  have same : G.SameFp a q := fun l => (ra.fp l).trans (rq.fp l).symm
  have ad := Launches.address_non_global hsp ra.ni ⟨l,(ra.fp l).mpr hl⟩
    (fun k hk => mem k ((same k).mp hk))
  have aq := Launches.address_non_global hsp rq.ni ⟨l,(rq.fp l).mpr hl⟩ mem
  have oa := ((H.update ha).modifies (Mode.upd_obj ..)).obj
  have oq : G.obj q := by
    rcases H.test hq with ⟨_,hc⟩ | ⟨_,_,_,_,_,_,_,hc⟩
    · exact hc.object rfl
    exact hc.blocking.object rfl
  exact ⟨.inr ⟨sa,sq⟩,(object_proxy oa).trans (object_proxy oq).symm,
    fun _ _ => ⟨same,.inl (ad.trans aq.symm)⟩⟩

end Plan.Protocol
end Lachesis.Exec.Ring
