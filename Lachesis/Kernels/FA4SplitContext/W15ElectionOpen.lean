import Kernels.FA4SplitContext.W15Rounds
import Kernels.FA4SplitContext.FBranch

/-! # Reaching the warp's branch and meeting instructions

The first six meetings are independent of all ordinary data reads. Once
a later meeting is reached, the first CTA barrier has run. Its occurrence
lets us recover the dispatch state from the compulsory argument prefix.
-/
namespace Lachesis.FA4SplitContext.W15.Uniform
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m i k j : Nat} {o : Offer} {ins : Offers}

def book : Table where
  site m := (opening 15 m).1
  value m := (opening 15 m).2

theorem opening_paths (H : History c S p f a) (x : Nat) : Paths H x 15 book 6 := by
  intro t ht _ hw
  have A : Script H t book 6 0 (Tile.opening c t) := by
    unfold Tile.opening
    rw [←List.cons_append]
    exact (W15.start H ht).append (prologue H (fun _ _ => rfl) (fun _ _ => rfl))
  obtain ⟨z,idle|⟨b,⟨hb,_,hi,work⟩,_⟩⟩ := Tile.path H ht hw
  · exact ⟨_,Tile.resting c p t,z,164,⟨_,rfl⟩,trivial,A,idle.2⟩
  have live := hi.trans_le (c.tickets_mono hb)
  exact ⟨_,Tile.working c p f t b t.2.1.val,z,295,⟨_,rfl⟩,trivial,A,work _ live⟩

theorem early (all : ∀ u, H.Present u) (ht : t.1.val = 1) (hw : t.2.2.val/32 = 15)
    (low : m < 6)
    (hit : ownAt H.runs t i k j = some (.meet ((S.prog.env t).meet full m) o ins)) :
    o.site = book.site m := by
  obtain ⟨e,ev⟩ := all t hit
  have ans := selected (Frame.whole all) (opening_paths H t.2.1.val) low t ht rfl hw
    rfl rfl rfl hit ⟨e,_,_,ev⟩
  exact congrArg Offer.site ans

private theorem later {z : State} (P : Tile.SetupPath H t z) (ht : t.1.val = 1) (hw : t.2.2.val/32 = 15)
    (high : 6 ≤ m)
    (hit : ownAt H.runs t i k j = some (.meet ((S.prog.env t).meet full m) o ins)) :
    P.pre.length < i := by
  let w := t.2.2.val/32
  let es := Tile.startup c f t w
  have A := Tile.setup_script H ht w
  have pref : es <+: (es ++ [Tile.cutoff]) := ⟨_,rfl⟩
  obtain ⟨r,hr,mem⟩ := Option.bind_eq_some_iff.mp (id hit)
  have use : Ev.meet ((S.prog.env t).meet full m) o ins ∈ r.own.flatten := by
    obtain ⟨st,hst,hy⟩ := Option.bind_eq_some_iff.mp mem
    exact List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hst,List.mem_of_getElem? hy⟩
  by_contra! le
  obtain ⟨x,d,⟨b,hx,hb⟩,_,shape⟩ := mark P hr (by rintro rfl; simp at use) le
  have small : b < es.length := by
    by_contra! ge
    rw [List.getElem?_append_right ge] at hx
    have h := (List.getElem?_eq_some_iff.mp hx).1
    change b - es.length < 1 at h
    rw [show b - es.length = 0 by omega] at hx
    cases hx
    change r = ⟨[],[]⟩ at shape
    subst r; simp at use
  have stop : Tile.setupCount w = 5 := by unfold w; rw [hw]; rfl
  rcases hb with ⟨done,rfl⟩|⟨rfl,rfl⟩
  · have atd : P.done[b]? = some x := by
      rwa [P.script_eq,List.getElem?_append_left done] at hx
    obtain ⟨r',hr',_,sh,_⟩ := action P atd
    cases Option.some.inj (hr'.symm.trans hr)
    have eq := ((completed P pref A small atd).predict sh use).1
    have lim := (prefix_point P pref A small hx).2
    rw [P.script_eq,List.take_append_of_le_length done.le] at lim
    omega
  have post : P.post ≠ [] := by
    intro emp
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    have eq := congrArg List.length P.steps_eq
    rw [emp,List.append_nil] at eq; omega
  obtain ⟨_,_,_,role,lim,hr',sh,_⟩ := cut P pref A small post
  cases Option.some.inj (hr'.symm.trans hr)
  have eq := (role.predict sh use).1
  omega

theorem boot (all : ∀ u, H.Present u) (ht : t.1.val = 1) (hw : t.2.2.val/32 = 15)
    (high : 6 ≤ m)
    (hit : ownAt H.runs t i k j = some (.meet ((S.prog.env t).meet full m) o ins)) :
    Tile.Seed.AtStep H t i 33 31 3 (Tile.baseRegs c t.2.2.val t.2.1.val 15) := by
  obtain ⟨z,⟨P⟩⟩ := Tile.setupPath H ht
  obtain ⟨_,ev⟩ := all t hit
  have F := Frame.whole all
  have hi := later P ht hw high hit
  have done := Tile.setupDone F P ht ev hi
  have mem : barrier (S.prog.env t) 161 ∈ P.done := by
    rw [done]
    simp only [Tile.startup,hw,show ¬(15:Nat) = 0 by decide,if_false]
    exact List.mem_append_right _ (.tail _ (.head _))
  obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨r,hr,lt,shape,ok⟩ := action P hb
  obtain ⟨s,u,_,_,rfl⟩ := barrier_done shape ok
  let l := (S.prog.env t).bar 0
  let y : Ev Location := .acc ⟨[l], .rmw (.strong (.relaxed,.release) .cta)
    (.bar (0,none) 0 (S.prog.env t).ctaSize 1) none (u.own 2)⟩
  have entry : ownAt H.runs t (P.along.pos b) 2 0 = some y := by
    rw [ownAt,hr]; rfl
  obtain ⟨_,hv⟩ := all t entry
  have go := Tile.Seed.boot F ht hv (by
    intro q hq quiet
    cases Option.some.inj (hq.symm.trans hr)
    have bad := quiet.2 [y] (.tail _ (.tail _ (.head _))) y (.head _) l (.head _)
    simp [l,History.bar] at bad)
  obtain ⟨s,z,st,le,run⟩ := go
  rw [hw] at st
  exact ⟨s,z,st,le.trans (lt.trans hi).le,run⟩

end Lachesis.FA4SplitContext.W15.Uniform
#print axioms Lachesis.FA4SplitContext.W15.Uniform.boot
