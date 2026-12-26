import Kernels.GemmFp4.Allocator

/-! # Where a thread handles a strip -/
namespace Lachesis.GemmFp4
open Front Static Flow

/-- The lines that need the turn's step: the load of a strip and its store. No leg but the epilogue's strips has them. -/
def Legs.strips (r : Role) (g : Legs) : Bool :=
  ([g.head,g.before,g.after,g.last,g.tail] ++ if r.w < 4 then [] else [g.more,g.early,g.final]).all fun l =>
    l.log.all fun a => a.pc != 734 && a.pc != 830

set_option maxRecDepth 100000 in
theorem Role.Ok.strips {r : Role} (ok : r.Ok) : r.legs.strips r = true := by
  by_roles ok

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool}

theorem strip_at (h : Contract ℓ text.program) {c : Slot} (hc : c ∈ tape t win) (line : c.spot.pc = 734 ∨ c.spot.pc = 830) :
    t.2.val < 128 ∧ stepAt (role t true) ℓ c.spot < 8 := by
  have none' := (Contract.kind_role t win).strips
  simp only [Legs.strips,List.all_eq_true,Bool.and_eq_true,bne_iff_ne] at none'
  obtain ⟨l,_,S,a,ha,_,_,_,rfl⟩ := tape_slot hc
  simp only [Entry.slot,(S.one a.pc).1] at line
  have out (mem : l ∈ [(role t win).legs.head,(role t win).legs.before,(role t win).legs.after,(role t win).legs.last,(role t win).legs.tail] ++
      if (role t win).w < 4 then [] else [(role t win).legs.more,(role t win).legs.early,(role t win).legs.final]) : False := by
    have := none' l mem a ha; omega
  have low : (role t win).w < 4 := by
    by_contra no
    refine out ?_
    cases S <;> simp [no]
  refine ⟨?_,?_⟩
  · have : kind t < 4 := low
    have := h.threads; have := t.2.isLt
    unfold kind at *; split_ifs at * <;> omega
  have eight : (role t win).bodies ℓ = 8 := ite_eq_left low
  cases S with
  | early _ hk | more _ hk | final _ hk => exact eight ▸ hk
  | _ => exact (out (by simp)).elim

set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
variable {d : KDecoded} {s z : State} {r : StepOut Loc}
  {issued : Thread ℓ → List (StepOut Loc)} {n bound : Nat}

theorem strip_line {p i k : Nat} {f : Nat → Nat} {sh : TcShape} {pk : Bool}
    {ds : List Reg} {u : Src Reg} {o g : Nat}
    (e : call ℓ (rank t) t.2.val (pair t) i k f p = .tcLd sh pk ds u o g) :
    p = 734 ∧ sh = .s32x32b ∧ pk = false ∧ ds.length = 32 ∧
    u = .imm (2097152 * (t.2.val / 32) + (208 * (i % 2) + 32 * strip i k)) ∧
    o = 0 ∧ g = 0 := by
  revert e
  by_lines intro e; cases e
  exact ⟨rfl,rfl,rfl,rfl,by rw [Nat.add_assoc],rfl,rfl⟩

/-- Each loaded word gives a register. Its value is irrelevant to control flow. -/
private theorem received (ρ : Valuation) (s : State) (ds ns : List Nat) (size : ds.length = ns.length) :
    Static.Results ρ s ((ds.zip ns).foldl (fun t (d,v) => t.set d v) s) ds (replies ds []) := by
  have nils (xs : List Nat) : replies xs [] = List.replicate xs.length none := by
    simp [replies,List.map_const']
  rw [nils]
  induction ds generalizing ns s with
  | nil => cases ns <;> simp at size; exact fun _ h => h
  | cons a ds ih =>
    cases ns with
    | nil => simp at size
    | cons v ns =>
      simp only [List.length_cons,Nat.succ.injEq] at size
      intro b h
      simp only [Static.write,List.zip_cons_cons,List.foldl_cons,List.length_cons,List.replicate_succ]
      exact ih (s.set a v) ns size _ (h.set (fits_unknown _ _) a)

theorem strip_load {c : Slot} {sh : TcShape} {pk : Bool} {ds : List Reg} {u : Src Reg} {o g : Nat}
    (h : Contract ℓ text.program)
    {rs : List (StepOut Loc)} {x : Flow.Tape ((ℓ.prog text.program).env t) rs}
    (same : Agreed issued t rs.length) (sub : rs <+: issued t)
    (mem : c ∈ tape t win)
    (table : callAt t c.spot (data (x.st n)) = .tcLd sh pk ds u o g)
    (took : ∀ r, rs[n]? = some r → Took ((ℓ.prog text.program).env t) (x.st n)
      (.tcLd sh pk ds u o g) r (x.st (n+1))) :
    (∃ r z, Took ((ℓ.prog text.program).env t) (x.st n) (.tcLd sh pk ds u o g) r z) ∧
    ∀ r, rs[n]? = some r → r.fails = false ∧ Static.Results c.ρ (x.st n) (x.st (n+1)) ds (replies ds []) := by
  obtain ⟨site,rfl,rfl,len,rfl,rfl,rfl⟩ := strip_line table
  obtain ⟨tid,hk⟩ := strip_at h mem (.inl site)
  let b := 208 * (c.spot.i % 2) + 32 * strip c.spot.i (stepAt (role t true) ℓ c.spot)
  let a := 2097152 * (t.2.val / 32) + b
  have end' : b + ds.length ≤ 512 := by unfold b strip; split_ifs <;> omega
  have address : (a+0) % 2^32 = 2^16 * (32 * (t.2.val / 32 % 4)) + b := by
    rw [Nat.mod_eq_of_lt (show t.2.val / 32 < 4 by omega)]
    rw [Nat.mod_eq_of_lt (show a+0 < 2^32 by unfold a; omega)]
    unfold a; omega
  let ls := (List.range ds.length).map fun j => Loc.cell t.1 (t.2.val % 128) (b+j)
  have placed : ((ℓ.prog text.program).env t).tcCells .s32x32b false ds.length ((a+0) % 2^32) 0 = some ls := by
    rw [address]
    exact locate_lane ℓ text.program _ _ _ end'
  constructor
  · obtain ⟨z,step⟩ := tcLdStep_some (t := .imm a) (s := x.st n) (o := 0) (ds := ds)
      (told := .all) rfl placed rfl .all
    exact ⟨_,z,.all,.all,step⟩
  intro r read
  obtain ⟨told,pick,hv⟩ := took _ read
  obtain ⟨v,v_eq,cs,hcs,issue⟩ := tcLdStep_cases hv
  have ev : a = v := Option.some.inj v_eq
  rw [← ev,placed] at hcs
  obtain rfl := Option.some.inj hcs
  rcases tcIssue_cases issue with ⟨_,rfl,ez⟩|⟨fail,er,_⟩
  · refine ⟨rfl,?_⟩
    rw [ez]
    apply received
    simp [tcPack,ls]
  · obtain ⟨_,eq⟩ := sub
    have lt := (List.getElem?_eq_some_iff.mp read).choose
    have here : (issued t)[n]? = some r := by rwa [← eq,List.getElem?_append_left lt]
    subst r
    have agree := checked_offer (s := x.st n) (k := 1) (j := 0) same lt here rfl rfl
    exact (Bool.noConfusion (fail.symm.trans agree))

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.strip_load
