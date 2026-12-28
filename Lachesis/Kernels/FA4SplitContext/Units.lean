import Kernels.FA4SplitContext.Frame

/-! # All events of an issued unit

The model requires every unit access when the issue is present,
including at a deadlock cut. The same index function renames all
references within a unit, including each copy's source.
-/
namespace Lachesis.FA4SplitContext
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched} {H : History c S p f a}

def History.Units (H : History c S p f a) : Prop :=
  ∀ ⦃j : H.E⦄ ⦃t : S.Thread⦄ ⦃i : Nat⦄ ⦃x : Ev (Option Nat × Loc)⦄
    ⦃post : List (List (Ev (Option Nat × Loc)))⦄
    ⦃u : List (Access (Option Nat × Loc) Nat .unit)⦄,
    (H.runs t)[i]? = some ⟨[x]::post, [u]⟩ → H.X.ev j = .own t (t,i) 0 x →
    ∃ ix : Nat → H.E,
      (∀ m b, u[m]? = some b → H.X.ev (ix m) = .unit j ⟨b.fp,b.op.mapR ix⟩) ∧
      ∀ e b, H.X.ev e = .unit j b → ∃ m < u.length, e = ix m

private theorem units_of_name (H : History c S p f a)
    (name : H.E → Name S.Thread (Option Nat × Loc)) (hinj : Function.Injective name)
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (cov : ∀ j t i u m, name j = .own t i 0 u →
      (S.prog.evAt H.runs (.unit t i u m)).isSome → ∃ e, name e = .unit t i u m) :
    H.Units := by
  classical
  intro j t i x post u hr hj
  have own : name j = .own t i 0 0 := by
    obtain ⟨n,v,eq,h,hv⟩ := Prog.own_name hn hj
    obtain rfl : n = i := (Prod.mk.inj eq).2.symm
    cases v
    · exact h
    · simp [ownAt,hr] at hv
  let ix : Nat → H.E := fun m => if h : ∃ e, name e = .unit t i 0 m then h.choose else j
  have hix : ∀ m e, name e = .unit t i 0 m → ix m = e := fun m e he => by
    have h : ∃ e, name e = .unit t i 0 m := ⟨e, he⟩
    simp only [ix, h, ↓reduceDIte]
    exact hinj (h.choose_spec.trans he.symm)
  refine ⟨ix,fun m b hb => ?_,fun e b he => ?_⟩
  · obtain ⟨e, he⟩ := cov j t i 0 m own (by simp [Prog.evAt,hr,hb])
    obtain ⟨d, b', hev, hi, hb'⟩ := Prog.unit_ev hn he hr (b0 := b) (by simp [hb])
    rw [hix m e he, hev, hinj (hi.trans own.symm)]
    obtain ⟨fp, op⟩ := b'
    obtain ⟨fp0, op0⟩ := b
    cases op0 <;> cases op <;> simp_all [Op.mapR]
    exact (hix _ _ hb'.2).symm
  · obtain ⟨t', n', u', jj, r, b', hnm, hr', hb', hi', -⟩ := Prog.unit_name hn he
    rw [own] at hi'
    simp only [Name.own.injEq] at hi'
    obtain ⟨rfl, rfl, -, rfl⟩ := hi'
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    simp only [List.getElem?_cons_zero, Option.bind_some] at hb'
    exact ⟨jj, (List.getElem?_eq_some_iff.1 hb').1, (hix jj e hnm).symm⟩

theorem History.units (H : History c S p f a) (hx : S.prog.Executes H.runs H.X) :
    H.Units := by
  obtain ⟨name,inj,cov,hn,_⟩ := hx
  exact units_of_name H name inj hn (fun _ _ _ _ _ _ h => cov _ h)

theorem Stall.units (σ : Stall c S p f a) : σ.H.Units := by
  obtain ⟨name,inj,cov,hn,_⟩ := σ.hx
  refine units_of_name σ.H (fun x => name x.val)
    (fun _ _ eq => Subtype.ext (inj eq)) (fun e => ?_) ?_
  · change S.prog.evAt σ.runs (name e.val) = some ((σ.G.ev e).mapE _)
    rw [hn,← σ.hp.1 e,Event.mapE_mapE]; rfl
  intro j t i u m hj hm
  obtain ⟨e,he⟩ := cov _ hm
  have done : σ.D e := by
    apply σ.hang.2.2.1 e j.val j.property
    have record := hn e
    rw [he] at record
    simp only [Prog.evAt, Option.bind_eq_some_iff,Option.map_eq_some_iff] at record
    obtain ⟨_,_,_,_,eq⟩ := record
    cases hv : σ.X.ev e <;> simp [hv,Event.mapE] at eq
    simp [issueOf,hv]
    apply inj
    exact eq.1.symm.trans hj.symm
  exact ⟨⟨e,done⟩,he⟩

#print axioms Stall.units
end Lachesis.FA4SplitContext
