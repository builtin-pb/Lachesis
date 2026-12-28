import Kernels.FA4SplitContext.W15Locations
import Kernels.FA4SplitContext.InitCause

/-! # Non-barrier instructions cannot touch a CTA barrier

Run the footprint lemma with the barrier names changed. This preserves
the whole instruction step, including any units it may issue.
-/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Exec Warp
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {s z : State} {r : Record} {op : Instr Reg} {u : Told} {v : Pick}

def Free (r : Record) :=
  Dispatch.Bar.Away ⟨r.own,[]⟩ ∧
  ∀ us ∈ r.unit, ∀ b ∈ us, ∀ κ x, (some κ,Loc.bar x 0) ∉ b.fp

theorem Free.failed (h : Free r) : Free r.fail :=
  ⟨Dispatch.Bar.Away.failed h.1,h.2⟩

theorem Free.nil : Free ⟨[],[]⟩ := by simp [Free,Dispatch.Bar.Away]

theorem plain (H : History c S p f a) (ht : t.1.val = 1) :
    (S.prog.env t).pair = none ∧ (S.prog.env t).multi = [] := by
  have none : S.launches[t.1].multi = [] := by
    rw [Tile.second H ht]
    exact (H.contract.device f (by simp)).2.2.2.1
  constructor
  · have hp : S.launches[t.1].d.paired = false := by
      rw [Tile.second H ht,Tile.kernel H]
      exact W15.unpaired
    have ren := Launches.pair_own t
    rw [Launches.own_plain none,Warp.env_pair hp] at ren
    cases eq : (S.prog.env t).pair
    · rfl
    rw [eq] at ren
    contradiction
  · rw [Launches.env_own,Launches.own_plain none,Launches.late]
    split <;> rfl

private def rebar (e : Env Reg Location) :=
  { e with bar := fun _ => (none,Loc.alloc 0 1) }

def other : Instr Reg → Bool
  | .bar .. | .spin .. | .casSpin .. => false
  | _ => true

set_option maxHeartbeats 950000 in
private theorem ignore_bar (e : Env Reg Location) (h : other op) :
    Instr.step (rebar e) s u v op = Instr.step e s u v op := by
  cases op
  case bar | spin | casSpin => contradiction
  all_goals rfl

/-- Both issued units and ordinary events avoid the given CTA slot. -/
def FreeAt (id : BarId) (r : Record) : Prop :=
  (∀ st ∈ r.own, ∀ y ∈ st, ∀ κ c, (some κ,Loc.bar c id) ∉ y.fp) ∧
  ∀ us ∈ r.unit, ∀ b ∈ us, ∀ κ x, (some κ,Loc.bar x id) ∉ b.fp

theorem FreeAt.zero (h : FreeAt 0 r) : Free r := ⟨⟨rfl,h.1⟩,h.2⟩

variable {id : BarId}

theorem FreeAt.failed (h : FreeAt id r) : FreeAt id r.fail := by
  refine ⟨?_,h.2⟩
  intro st hs x hx
  rcases List.mem_append.mp hs with hs|hs
  · exact h.1 st hs x hx
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp hx
  simp [Ev.fp]

private def otherThan (id : BarId) (l : Location) := ∀ x, l.2 ≠ .bar x id

private theorem clear {l : Location} {wr : Bool}
    (h : Placed (rebar (S.prog.env t)) op wr l) : otherThan id l := by
  intro x
  rcases h with ⟨_,_,_,loc,_⟩|⟨_,rfl⟩|⟨_,rfl⟩|alloc|wg
  · simp only [rebar,History.locate] at loc
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp loc
    intro eq
    obtain rfl : l = .bar x id := eq
    exact (Realizable.Layout.locate hl).not_bar
  · nofun
  · change ((S.prog.env t).round _).2 ≠ _
    rw [Launches.env_own,Launches.late]
    split <;> intro h <;> cases h
  · have eq : (S.prog.env t).alloc = (S.launches[t.1].ℓ.env S.launches[t.1].d
        t.2.1.val t.2.2.val).alloc.map (some t.1.val,·) := by
      rw [Launches.env_own,Launches.late]
      split <;> rfl
    simp only [rebar,eq] at alloc
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp alloc
    obtain ⟨_,_,rfl⟩ := KLaunch.env_alloc hl
    simp
  · change (S.prog.env t).wg = _ at wg
    rw [Launches.env_own,Launches.late] at wg
    split at wg <;> cases wg <;> simp

private theorem outside {μ : Nat} {d b : Bool} {x : Ev Location}
    (meet : ∀ l o ins, x = .meet l o ins → otherThan id l)
    (h : Beside (Placed (rebar (S.prog.env t)) op) (rebar (S.prog.env t)) s μ d b x) :
    ∀ κ c, (some κ,Loc.bar c id) ∉ x.fp := by
  cases x <;> simp only [Ev.fp] <;> try simp
  intro κ c mem
  rcases h with h|⟨_,_,he,_⟩
  · exact clear (id:=id) (h _ mem) c rfl
  · simp [he,rebar,History.meet] at mem

  · intros κ c eq
    have h := meet _ _ _ rfl
    subst_vars
    exact h c rfl

theorem freeStep (id : BarId) (H : History c S p f a) (ht : t.1.val = 1)
    (hv : Valid (S.prog.env t) s r z) (hi : other op) (h : Instr.step (S.prog.env t) s u v op = some (r,z)) : FreeAt id r := by
  rw [← ignore_bar _ hi] at h
  obtain ⟨hp,hm⟩ := plain H ht
  obtain ⟨hu,pre,sync,post,he,hs,hl,hr⟩ := instr_fp
    (env:=rebar (S.prog.env t)) hp h hm
  refine ⟨?_,fun us h1 a h2 _ c mem => clear (id:=id) (hu us h1 a h2 _ mem) c rfl⟩
  intro st hst x hx
  have meet : ∀ l o ins, x = .meet l o ins → otherThan id l := by
    rintro l o ins rfl
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hst
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨_,_,_,facts⟩ := Warp.stepFacts hv
    have eq := (facts.meet l o ins ⟨k,j,by rw [hk]; exact hj⟩).2.2.1
    rw [eq,History.meet]
    intro c
    nofun
  rw [he] at hst
  rcases List.mem_append.mp hst with before|late
  · rcases List.mem_append.mp before with early|mid
    · exact outside (id:=id) meet (hl _ early _ hx)
    rcases hs with rfl|⟨_,_,_,rfl⟩
    · contradiction
    simp [syncEvs] at mid
    rcases mid with rfl|rfl <;> simp at hx <;>
      rcases hx with rfl|rfl <;> simp [Ev.fp,meetEv,rebar,History.meet]
  · exact outside (id:=id) meet (hr _ late _ hx)

end Lachesis.FA4SplitContext.Tile
