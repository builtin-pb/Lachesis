import Kernels.FA4SplitContext.FBarId
import Kernels.FA4SplitContext.StreamSource

/-! # The actual barrier zero participants at any cut -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {r : Record} {i k : Nat} {y : Ev Location}

theorem atBar (F : Frame H) (ht : t.1.val = 1) {d : H.E}
    (ev : H.X.ev d = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r) :
    Free r ∨ IsZero (S:=S) t r := by
  by_cases use : Seed.Quiet r
  · refine .inl ⟨⟨rfl,?_⟩,by simp [use.1]⟩
    intro st hst x hx κ b mem
    rcases use.2 st hst x hx _ mem with ⟨_,_,he⟩|⟨_,_,_,_,he⟩ <;> cases he
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr use
  have ⟨known,reg⟩ := syncAlong ht (syncSeed pc kn) (by rw [pc]; rfl) run
  rcases next with hv | fails
  · exact (validId H ht reg known hv).imp_right And.left
  cases fails with
  | error => exact .inl Free.nil.failed
  | @unset _ _ _ _ full _ _ stuck fill hv _ =>
    rcases validId H ht (s:={s with regs:=full}) reg (fun d hd on_ => fill _ _ (known d hd on_)) hv with ok | ⟨_,can⟩
    · exact .inl ok.failed
    obtain ⟨w,a,h⟩ := can s rfl
    exact (stuck w a h).elim

theorem barriers (F : Frame H) : H.Barriers (secondIndex H) where
  shape {_ _ _} ht hr {_ _ _} ev := (atBar F ht ev hr).imp_left And.left
  units {e a b x} he hl := by
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
        (some 1,.bar x 0) := inferInstance
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,i,d,j,r,y,_,hr,hy,hi,hb⟩ := Prog.unit_name hn he
    simp only [Access.mk.injEq] at hb
    rw [In,fp_unit he,hb.1] at hl
    have raw := lone.mem.mp hl
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
    have mem := List.mem_of_getElem? hj
    have at_ := List.mem_of_getElem? hs
    have ht : u.1.val = 1 := by
      obtain ⟨q,rfl⟩ := H.raw_record hr
      obtain ⟨y,_,rfl⟩ := Launches.mem_unit
        (List.mem_flatten.mpr ⟨st,at_,mem⟩ : y ∈ (q.map (fun l => (some u.1.val,l))).unit.flatten)
      obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
      exact Option.some.inj (Prod.mk.inj eq).1
    obtain ⟨w,n,_,z,_,_,issue⟩ := H.issuer he
    obtain ⟨n',m,eq,em,_⟩ := Prog.own_name hn issue
    have idx := (Prod.mk.inj eq).2
    subst n'
    cases em.symm.trans hi
    rcases atBar F ht issue hr with clear | ⟨pc,me,v,rfl⟩
    · exact clear.2 st at_ _ mem _ _ raw
    contradiction

#print axioms barriers
end Lachesis.FA4SplitContext.Tile
