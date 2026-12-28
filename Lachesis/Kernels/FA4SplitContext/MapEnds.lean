import Kernels.FA4SplitContext.MapPrior
import Proofs.Kit.Value.Final

/-! # The descriptor left in memory at a cut past the ten edits -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {b x i j k n h q m : Nat}
  {z : State} {w r e : H.E} {l : Location}
  {P : Combine.Path H t (active c p f t b) z 89547}

theorem EditAt.final (L : Lane H t b) (ok : Combine.Checked P (active c p f t b).length)
    (bands : Bands c p f t b i j) (here : EditAt P j 9 e)
    (hit : H.X.In e l) (wr : H.X.Writes w) (mem : H.X.In w l) : ¬H.X.co e w := by
  intro co
  by_cases init : H.X.IsInit w
  · obtain ⟨_,_,_,_,ev,_⟩ := here
    have we : H.X.Writes e := by rw [Writes,acc?,ev]; rfl
    exact H.ok.co_cycle co (H.ok.wf.co_init _ _ init we ⟨l,mem,hit⟩
      (by rintro rfl; exact H.ok.wf.co_irrefl _ co))
  rw [In,here.slot L.small] at hit
  rcases L.writes ok bands (by decide) hit wr init mem with seed|⟨m,lt,edit⟩
  · exact H.ok.cohCause _ _ (.inr (.inl co)) (seed.before L.small bands here).2
  rcases (show m ≤ 9 by omega).eq_or_lt with rfl|lt
  · obtain rfl := edit.unique here
    exact H.ok.wf.co_irrefl _ co
  exact H.ok.cohCause _ _ (.inr (.inl co)) (edit.before here lt).2

theorem EditAt.ends (L : Lane H t b) (ok : Combine.Checked P (active c p f t b).length)
    (bands : Bands c p f t b i j) (here : EditAt P j 9 e) {bits' : Nat}
    (ends : Ends H.X (Loader.slot c p.ℓ t.2.1.val 0 128) bits') :
    f.ℓ.mapOf bits' = some (c.view .v (c.k (b+1))) := by
  have fp := here.slot L.small
  obtain ⟨pos,y,v,pt,ev,hr⟩ := id here
  have we : H.X.Writes e := by rw [Writes,acc?,ev]; rfl
  obtain ⟨pc,field,value,op,get⟩ := update_at (c:=c) (p:=p) (f:=f) (x:=t.2.1.val)
    (b:=b) (n:=9) (by decide)
  have old := chain_read L.small (EditAt.chain L ok bands (by decide) here)
    (by rw [Exec.Reads,acc?,ev]; rfl) fp
  obtain ⟨fit,wv',decoded⟩ := write_view op (pt.shape (bands.adjust get) hr) ev old
  suffices bits' = y by rw [this]; exact decoded
  obtain ⟨⟨_,eq,lt⟩,parts⟩ := ends.resolve_left (fun h => by cases h.1)
  cases eq
  have len : (Loader.slot c p.ℓ t.2.1.val 0 128).length = 128 := by
    simp [Loader.slot,arrayBytes]
  rw [width_sum (fp:=Loader.slot c p.ℓ t.2.1.val 0 128) (k:=8) (fun _ h => H.array_bits h), len] at lt
  refine num_eq_of_parts (k:=8) (len:=128) lt fit ?_
  intro u hu
  have get' := slot_get (c:=c) (p:=p) (x:=t.2.1.val) (i:=0) hu
  have mem := List.mem_of_getElem? get'
  have hit : H.X.In e (none,arrayLoc c p.ℓ .maps (128*t.2.1.val+0+u)) := by
    rw [In,fp]
    exact mem
  have ge := get'
  rw [← fp] at ge
  have y8 := H.array_bits mem
  have val := (parts e _ ⟨mem,we,hit,fun _ => EditAt.final L ok bands here hit⟩).2
    u u (Lachesis.bits y (8*u) 8) get' ge (by rw [y8,wv',Val.part])
  rw [y8] at val
  exact Option.some.inj val

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.EditAt.ends
