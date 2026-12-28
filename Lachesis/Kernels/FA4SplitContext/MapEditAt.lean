import Kernels.FA4SplitContext.MapQuartet

/-! # Identifying a descriptor edit by its ordinal, including the last visible record -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {b x i j k n h q m : Nat}
  {z : State} {w r e : H.E} {l : Location}
  {P : Combine.Path H t (active c p f t b) z 89547}

theorem update_at (hn : n < 10) :
    ∃ pc field value, (edits c b)[n]? = some (field,value) ∧
      (updates c p f x b)[n]? =
        some (edit pc (workspace c p.ℓ x 0 128) c f.ℓ b field) := by
  interval_cases n
  · exact ⟨999,_,_,rfl,rfl⟩
  · exact ⟨1000,_,_,rfl,rfl⟩
  · exact ⟨1002,_,_,rfl,rfl⟩
  · exact ⟨1003,_,_,rfl,rfl⟩
  · exact ⟨1004,_,_,rfl,rfl⟩
  · exact ⟨1005,_,_,rfl,rfl⟩
  · exact ⟨1007,_,_,rfl,rfl⟩
  · exact ⟨1009,_,_,rfl,rfl⟩
  · exact ⟨1010,_,_,rfl,rfl⟩
  · exact ⟨1011,_,_,rfl,rfl⟩

def replaceWord (c : FA4SplitContext.Call) (p : Launched) (x y : Nat) (v : Val) : Ev Location :=
  .acc ⟨workspace c p.ℓ x 0 128,.rmw .weak (.atom .exch [y] 128) none v⟩

def EditAt (P : Combine.Path H t (active c p f t b) z 89547) (j n : Nat) (e : H.E) :=
  ∃ i y v, Combine.Point P i (j+n) ∧
    H.X.ev e = .own t (t,i) 0 (replaceWord c p t.2.1.val y v) ∧
    (H.runs t)[i]? = some ⟨[[replaceWord c p t.2.1.val y v]],[]⟩

theorem EditAt.unique (h : EditAt P j n w) (g : EditAt P j n e) : w=e := by
  obtain ⟨i,_,_,a,ev,hr⟩ := h
  obtain ⟨k,_,_,d,he,_⟩ := g
  obtain rfl : i=k := by have := a.order d; have := d.order a; omega
  exact H.singleton hr ev he

theorem Lane.writes (L : Lane H t b)
    (ok : Combine.Checked P (active c p f t b).length)
    (bands : Bands c p f t b i j) (fit : h+n ≤ 128)
    (mem : l ∈ slot c p.ℓ t.2.1.val h n) (wr : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (hit : H.X.In w l) : SeedAt P i w ∨ ∃ a < 10, EditAt P j a w := by
  obtain ⟨u,k,d,ev,raw⟩ := L.writer fit mem wr ni hit
  obtain ⟨q,y,v,m,pt,hy,hr,sh,no⟩ := locate_write ok ev raw
  obtain ⟨_,idx,eq,record⟩ := H.own ev
  cases eq
  rw [ownAt,hr,Option.bind_some] at record
  rcases bands.only hy no with ⟨a,get,rfl⟩|⟨a,get,rfl⟩
  · obtain ⟨s,hs,rfl,rfl⟩ := seeds_seen get no sh
    obtain ⟨rfl,lt,eq⟩ := quartet_member record
    rw [eq] at ev
    exact .inl ⟨_,hs,u,pt,hr,_,lt,ev⟩
  have lt : a < 10 := (List.getElem?_eq_some_iff.mp get).1
  obtain ⟨pc,field,value,_,step⟩ := update_at (c:=c) (p:=p) (f:=f) (x:=t.2.1.val) (b:=b) lt
  cases Option.some.inj (step.symm.trans get)
  obtain ⟨v,y,rfl,_⟩ := sh
  have stage : k < 1 := (List.getElem?_eq_some_iff.mp (Option.bind_eq_some_iff.mp record).choose_spec.1).1
  obtain rfl : k=0 := by omega
  cases idx with
  | succ => simp at record
  | zero =>
    have eq : .acc d = replaceWord c p t.2.1.val y v := (Option.some.inj record).symm
    rw [eq] at ev
    exact .inr ⟨a,lt,_,_,_,pt,ev,hr⟩

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Lane.writes
