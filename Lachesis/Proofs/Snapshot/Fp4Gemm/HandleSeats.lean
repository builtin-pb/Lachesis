import Proofs.Snapshot.Fp4Gemm.HandlePast
import Proofs.Snapshot.Fp4Gemm.HandleRound
import Proofs.Snapshot.Fp4Gemm.Bars
import Proofs.Snapshot.Fp8Gemm.Named.Order

/-! # Barrier 2 of a CTA

Its seats are the epilogue's and the MMA warp's 160 threads. A loader never comes to it, whatever it reads. -/
namespace Lachesis.Fp4
open Front Static Project Warp Named
open Flow (Term Valuation State Took)

/-- The lines of a tape up to its gate, and of all of a loader's, that make calls. -/
noncomputable def Role.low (r : Role) : Bool := if r.w = 5
  then r.legs.logs.all fun l => l.log.all fun a => decide (a.pc < 378) || a.op.isNone || a.pc == 883
  else r.legs.head.log.all fun a => decide (r.gate < a.pc) || decide (a.pc < 378) || a.op.isNone || a.pc == r.gate || a.pc == 643 && r.w == 0

theorem Role.Ok.low {r : Role} (ok : r.Ok) : r.low = true := by by_roles ok

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {t s : Thread ℓ} {i k m n g : Nat} {c : Slot} {r : StepOut Loc}

/-- A calling slot up to the gate, or any of a loader's, is before line 378, at the gate or at the end, or the allocation. -/
theorem slot_low {win : Bool} (hc : c ∈ tape t win) (some' : c.op.isSome) (near : kind t = 5 ∨ ¬gate t < c.spot) :
    c.spot.pc < 378 ∨ c.spot.pc = 883 ∨ c.spot = gate t ∨ c.spot = ⟨0,0,0,0,643⟩ ∧ kind t = 0 := by
  have low := (Host.kind_role t win).low
  unfold Role.low at low
  obtain ⟨l,place,S,a,ha,_,_,_,rfl⟩ := tape_slot hc
  have pc : (place a.pc).pc = a.pc := (S.one a.pc).1
  simp only [Entry.slot] at some' near ⊢
  by_cases five : kind t = 5
  · rw [ite_eq_left (show (role t win).w = 5 from five)] at low
    have := List.all_eq_true.mp (List.all_eq_true.mp low l (S.one 0).2.2.2.2.2) a ha
    simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,Option.isNone_iff_eq_none] at this
    rcases this with (h | h) | h
    · exact .inl (by rw [pc]; exact h)
    · rw [h] at some'; cases some'
    · exact .inr (.inl (by rw [pc]; exact h))
  rw [ite_eq_right (show (role t win).w ≠ 5 from five)] at low
  have near := near.resolve_left five
  cases S with
  | head =>
    have := List.all_eq_true.mp low a ha
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Option.isNone_iff_eq_none] at this
    rcases this with (((h | h) | h) | h) | ⟨h,w⟩
    · exact (near (by rw [gate,Spot.lt_def]; exact .inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,h⟩⟩⟩⟩)).elim
    · exact .inl h
    · rw [h] at some'; cases some'
    · exact .inr (.inr (.inl (by rw [h]; rfl)))
    · exact .inr (.inr (.inr ⟨by rw [h],w⟩))
  | _ => exact (near (by rw [gate,Spot.lt_def]; exact .inl (by dsimp only; decide))).elim

/-- What a record touching barrier 2 of CTA `u` is. -/
theorem touched (h : Host ℓ) {u : Nat} {w : Bool} (row : (runs t)[k]? = some r) (hit : Touch r (.bar u 2) w) :
    t.1.val = u ∧ (((v.run t).st k).pc = 378 ∨ ((v.run t).st k).pc = 644) ∧ ∃ mt a b,
      r = ⟨syncEvs ((ℓ.prog program).env t) ((v.run t).st k) 2 false mt ++ barEvs (.bar u 2) (160,none) 0 160 1 true a b,[]⟩ := by
  have valid : Valid ((ℓ.prog program).env t) ((v.run t).st k) r ((v.run t).st (k+1)) := by
    rcases (v.run t).step row with ok | ⟨_,rfl,_⟩
    · exact ok
    cases hit <;> contradiction
  obtain ⟨here,g,x,n,f,mt,m,c,a,b,site,which,number,count,rfl,_⟩ := Named.record (fun _ _ _ _ _ site => .inl (bar_forms site).1) valid hit
  obtain ⟨rfl,one,rfl,rfl,pc⟩ := bar_forms site
  cases one with
  | true => exact absurd (Option.some.inj which) (by decide)
  | false =>
    cases number
    have cnt : c = 160 := by simpa [Env.barCount,quota,eq_comm] using count
    subst cnt
    exact ⟨here,by simpa using pc,mt,a,b,by rw [weight_one h]; rfl⟩

/-- **The barrier's crew**, where no loader of the CTA comes to it. -/
theorem crew (h : Host ℓ) (v : View ℓ runs G) {u : Nat} (hu : u < ℓ.nctas) (out : ∀ (t : Thread ℓ) k, t.1.val = u → kind t = 5 → k < (runs t).length →
    ((v.run t).st k).pc ≠ 378 ∧ ((v.run t).st k).pc ≠ 644) : Crew runs u 2 (sitting ℓ false u) 160 := by
  have both {t : Thread ℓ} {k : Nat} {w : Bool} {r : StepOut Loc} (row : (runs t)[k]? = some r) (hit : Touch r (.bar u 2) w) (w' : Bool) :
      Touch r (.bar u 2) w' := by
    obtain ⟨_,_,mt,a,b,rfl⟩ := touched h (v := v) row hit
    cases w' with
    | true => exact .own (a := ⟨_,.rmw (.strong (.relaxed,.release) .cta) (.bar (160,none) 0 160 1) none a⟩) (List.mem_append_right _ (.head _)) (.head _) (.head _) rfl
    | false => exact .own (a := ⟨_,.read (.strong .acquire .cta) (.wait (.past a.phase)) b⟩) (List.mem_append_right _ (.tail _ (.head _))) (.head _) (.head _) rfl
  refine ⟨⟨by decide,sitting_card h hu⟩,?_,?_,?_,fun ⟨r,row,hit⟩ => ⟨r,row,both row hit _⟩,fun ⟨r,row,hit⟩ _ _ => ⟨r,row,both row hit _⟩⟩
  · rintro t i ⟨r,row,hit⟩
    obtain ⟨here,pc,_⟩ := touched h (v := v) row hit
    refine mem_sitting.mpr ⟨here,fun five => ?_⟩
    have := out t i here five (List.getElem?_eq_some_iff.mp row).1
    omega
  · rintro t i ⟨r,row,hit⟩
    obtain ⟨_,_,mt,x,y,rfl⟩ := touched h (v := v) row hit
    refine ⟨_,x,row,rfl,rfl,?_⟩
    intro k j a ha mem wr
    simp only [syncEvs,barEvs,List.cons_append,List.nil_append,ite_true] at ha
    rcases k with _|_|_|_|k <;> rcases j with _|_|j <;> simp [meetEv] at ha <;> first
      | exact ⟨rfl,rfl⟩
      | (subst ha; simp [Warp.env_meet] at mem; done)
      | (subst ha; simp [Op.writes] at wr; done)
  · intro t i r a ⟨r',row',hit⟩ row shape
    cases row.symm.trans row'
    obtain ⟨_,_,mt,x,y,rfl⟩ := touched h (v := v) row hit
    have same : x = a := by
      have := shape.own
      simp only [syncEvs,barEvs,List.cons_append,List.nil_append,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Option.some.injEq,arrival,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq,Op.rmw.injEq,and_true,true_and] at this
      exact this
    subst same
    exact ⟨y,rfl⟩

end Lachesis.Fp4
