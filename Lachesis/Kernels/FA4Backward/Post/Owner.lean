import Kernels.FA4Backward.Post.Records
import Kernels.FA4Backward.Post.Joined

/-! # The unique store at each shared byte

Distinguish instruction occurrence, element and stage. The graph
names events by all three. Even if a wait is incomplete, every
observed store is at the position of its own vector in the log. -/

namespace Lachesis.Backward.Post
open Front Setup Exec Script

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread} {x : Grad}
    {i j b p : Nat} {w r : H.E} {name : H.E → Name S.Thread Place}

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

private theorem spill_index (found : (program D x t)[i]? = some (.spill j)) :
    i = 34+j := by
  let pre := Act.start :: .sync :: (List.range 32).map Act.load
  let post := barriers x ++ (((List.range 15).map fun j => Act.reload (j+1)) ++ outputs D x t)
  have eq : program D x t = pre ++ ((List.range 16).map Act.spill ++ post) := by
    simp only [program,pre,post,List.cons_append]
  rw [eq] at found
  by_cases lt : i < pre.length
  · rw [List.getElem?_append_left lt] at found
    have bad : Act.spill j ∈ pre := List.mem_of_getElem? found
    simp [pre] at bad
  rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at found
  by_cases small : i-pre.length < 16
  · rw [List.getElem?_append_left (by simpa using small),List.getElem?_map,
      List.getElem?_range small,Option.map_some] at found
    have := Act.spill.inj (Option.some.inj found)
    have size : pre.length = 34 := by simp [pre]
    omega
  rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt small)] at found
  have bad : Act.spill j ∈ post := List.mem_of_getElem? found
  have no (k : Nat) : Act.spill j ∉ branch D x t k := by
    unfold branch
    split_ifs <;> simp
  cases x <;> simp [post,barriers,outputs,List.mem_flatMap,no] at bad

def sharedByte (x : Grad) (b p : Nat) : Place :=
  (some (launchId x),.byte sharedName (some (b,none)) p)

private theorem spill_name (h : Active D x t) (ok : H.Sound)
    (hn : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name)) :
    ∃ pos : Nat → Nat, ∀ (e : H.E) (i k : Nat) (y : Ev Place) (b p : Nat),
      H.X.ev e = .own t (t,i) k y → sharedByte x b p ∈ y.fp → H.X.Writes e →
      ∃ j d, j < 16 ∧ d < 4 ∧ sharedByte x b p ∈ sharedWord t (scatter x t j) d ∧
        name e = .own t (pos (34+j)) 0 d := by
  obtain ⟨pos,seen⟩ := (control D x ok).logged D (simulate h) h.launch
  refine ⟨pos,?_⟩
  intro e i k y b p he hit wr
  obtain ⟨n,d,eq,named,atD⟩ := Prog.own_name hn he
  obtain rfl : i = n := congrArg Prod.snd eq
  obtain ⟨q,hr,hk⟩ := Option.bind_eq_some_iff.mp atD
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hk
  have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩
  rcases seen hr ⟨_,_,_,he⟩ with (rfl|⟨_,_,head,fetch⟩)|⟨a,m,shape,path⟩
  · cases hs
  · rw [head,List.flatten_singleton] at mem
    obtain ⟨_,_,_,_,_,rfl⟩ := fetch y mem
    simp [Writes,acc?,he,Fields.read,Op.writes] at wr
  have localHit := hit
  rw [sharedByte,← h.launch] at localHit
  rcases Barrier.role (D:=D) (x:=x) shape mem localHit with ⟨j,rfl,_⟩|⟨_,_,_,_,rfl⟩
  · obtain ⟨_,_,_,_,_,a,_,seq,_,line,atI⟩ := path trivial
    have idx := spill_index (D:=D) (x:=x) (t:=t) (i:=a) (j:=j)
      (by rw [seq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp line).1,line])
    obtain ⟨hj,z,rfl⟩ := shape
    cases k with
    | succ k => cases hs
    | zero =>
      have hd : d < 4 := by
        have small := (List.getElem?_eq_some_iff.mp hy).1
        obtain rfl := Option.some.inj hs
        exact small
      have atD : ownAt H.runs t i 0 d = some y := by
        rw [ownAt,hr,Option.bind_some,hs,Option.bind_some,hy]
      obtain rfl := Option.some.inj (atD.symm.trans (spill_at hr hd))
      exact ⟨_,_,hj,hd,hit,by rw [← idx,atI,named]⟩
  simp [Writes,acc?,he,Op.writes] at wr

theorem shared_unique (D : Setup S) (ok : H.Sound)
    (hw : H.X.Writes w) (hr : H.X.Writes r) (nw : ¬H.X.IsInit w) (nr : ¬H.X.IsInit r)
    (wh : H.X.In w (sharedByte x b p)) (rh : H.X.In r (sharedByte x b p)) : w = r := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have U := control D x ok
  unfold Post.plan at U
  obtain ⟨t,i,k,y,_,he,ht,_,_,hit,_⟩ := Barrier.origin U wh nw
  obtain ⟨u,n,k',z,_,he',hu,_,_,hit',_⟩ := Barrier.origin U rh nr
  have ht' : Active D x t := ⟨ht⟩
  have hu' : Active D x u := ⟨hu⟩
  obtain ⟨pos,atT⟩ := spill_name ht' ok hn
  obtain ⟨j,d,hj,hd,base,named⟩ := atT _ _ _ _ b p he hit hw
  obtain ⟨_,atU⟩ := spill_name hu' ok hn
  obtain ⟨j',d',hj',hd',base',_⟩ := atU _ _ _ _ b p he' hit' hr
  obtain ⟨rfl,_,_⟩ := ht'.scatter_overlap hu' hj hj' hd hd' base base'
  obtain ⟨_,_,hj'',hd'',base'',named'⟩ := atT _ _ _ _ b p he' hit' hr
  obtain ⟨_,rfl,rfl⟩ := ht'.scatter_overlap ht' hj hj'' hd hd'' base base''
  exact inj (named.trans named'.symm)

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.shared_unique
