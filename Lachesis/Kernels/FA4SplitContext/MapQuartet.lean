import Kernels.FA4SplitContext.MapLane

/-! # Four stores in the order 8–11, 12–15, 0–3, 4–7 -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {b x i j k n h q m : Nat}
  {z : State} {w r e : H.E} {l : Location}
  {P : Combine.Path H t (active c p f t b) z 89547}

def placeOf (m : Nat) := if m < 2 then 10+m else m+2

def put (c : FA4SplitContext.Call) (p f : Launched) (x j : Nat) : Ev Location :=
  .acc ⟨workspace c p.ℓ x (8*j) 8,.write .weak (Tile.word (f.ℓ.arg 11) j)⟩

def quartet (c : FA4SplitContext.Call) (p f : Launched) (x m : Nat) : Record :=
  ⟨[[(put c p f x (4*m)),put c p f x (4*m+1),put c p f x (4*m+2),put c p f x (4*m+3)]],[]⟩

theorem seeds_get (small : m < 4) :
    ∃ pc, (seeds c p f t)[placeOf m]? = some (seed pc
      (fun j => workspace c p.ℓ t.2.1.val (8*j) 8) (f.ℓ.arg 11) (4*m)) := by
  interval_cases m
  · exact ⟨771,rfl⟩
  · exact ⟨772,rfl⟩
  · exact ⟨765,rfl⟩
  exact ⟨766,rfl⟩

set_option maxHeartbeats 700000 in
theorem seeds_seen {y : Entry Location} {v : Record}
    (hy : (seeds c p f t)[q]? = some y) (no : ¬Blank y) (shape : y.shape k v) :
    ∃ m < 4, q = placeOf m ∧ v = quartet c p f t.2.1.val m := by
  have lt : q < 12 := (List.getElem?_eq_some_iff.mp hy).1
  interval_cases q <;> cases hy <;> first
    | exact (no Blank.twin).elim
    | exact ⟨2,by decide,rfl,shape⟩
    | exact ⟨3,by decide,rfl,shape⟩
    | exact ⟨0,by decide,rfl,shape⟩
    | exact ⟨1,by decide,rfl,shape⟩

theorem quartet_get (lt : k < 4) :
    ((quartet c p f x m).own[0]?).bind (·[k]?) = some (put c p f x (4*m+k)) := by
  interval_cases k <;> rfl

theorem quartet_member {y : Ev Location}
    (mem : ((quartet c p f x m).own[h]?).bind (·[k]?) = some y) :
    h=0 ∧ k<4 ∧ y = put c p f x (4*m+k) := by
  obtain ⟨s,hs,hk⟩ := Option.bind_eq_some_iff.mp mem
  have lt : h < 1 := (List.getElem?_eq_some_iff.mp hs).1
  obtain rfl : h = 0 := by omega
  cases hs
  have bound : k < 4 := (List.getElem?_eq_some_iff.mp hk).1
  exact ⟨rfl,bound,Option.some.inj (mem.symm.trans (quartet_get bound))⟩

theorem word_overlap {x u v : Nat}
    (hx : x < c.slots) (hu : u < 16) (hv : v < 16)
    (a₁ : l ∈ slot c p.ℓ x (8*u) 8) (a₂ : l ∈ slot c p.ℓ x (8*v) 8)
    (H : History c S p f a) : u=v := by
  obtain ⟨j,hj,_,_,hit⟩ := slot_byte H hx (by omega) a₁
  obtain ⟨i,hi,_,_,other⟩ := slot_byte H hx (by omega) a₂
  have := hit.address other
  omega

def SeedAt (P : Combine.Path H t (active c p f t b) z 89547) (i : Nat) (w : H.E) :=
  ∃ m < 4, ∃ j, Combine.Point P j (i+placeOf m) ∧
    (H.runs t)[j]? = some (quartet c p f t.2.1.val m) ∧
    ∃ k < 4, H.X.ev w = .own t (t,j) 0 (put c p f t.2.1.val (4*m+k))

theorem SeedAt.unique (hx : t.2.1.val < c.slots)
    (a₁ : SeedAt P i w) (a₂ : SeedAt P i e) (hit : H.X.In w l) (hit' : H.X.In e l) : w=e := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have index {d : H.E} (h : SeedAt P i d) (hl : H.X.In d l) :
      ∃ m < 4, ∃ j, Combine.Point P j (i+placeOf m) ∧
        ∃ k < 4, name d = .own t j 0 k ∧ l ∈ slot c p.ℓ t.2.1.val (8*(4*m+k)) 8 := by
    obtain ⟨m,hm,j,pos,hr,k,hk,ev⟩ := h
    obtain ⟨q,u,eq,tag,raw⟩ := Prog.own_name hn ev
    cases eq
    rw [ownAt,hr,Option.bind_some] at raw
    obtain ⟨_,hu,eq⟩ := quartet_member raw
    rw [eq] at ev
    rw [In,fp_own ev] at hl
    simp only [put,Ev.fp,on_slot H hx (show 8*(4*m+u)+8 ≤ 128 by omega)] at hl
    exact ⟨m,hm,_,pos,_,hu,tag,hl⟩
  obtain ⟨m,hm,j,pj,k,hk,a,ha⟩ := index a₁ hit
  obtain ⟨n,hn,q,pq,v,hv,g,hg⟩ := index a₂ hit'
  have same := word_overlap hx (by omega) (by omega) ha hg H
  obtain rfl : m = n := by omega
  obtain rfl : k = v := by omega
  obtain rfl : j = q := by
    have := pj.order pq
    have := pq.order pj
    omega
  exact inj (a.trans g.symm)

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.SeedAt.unique
