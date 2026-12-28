import Kernels.FA4SplitContext.InputUnitRead
import Kernels.FA4SplitContext.MapQuartet

/-! # Descriptor stores of blocks with no ticket
The election and the sixteen stores occur before the test for an
empty block. The idle path has neither field updates nor a map read. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Maps
open Front Flow Prepare Exec Loader
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {z : State} {e : H.E}
  {i j k x : Nat}

noncomputable def before (c : FA4SplitContext.Call) (t : S.Thread) :=
  Tile.start :: (arguments c t ++
    prologue (S.prog.env t) (some 1,.wg t.2.1.val (t.2.2.val/128)) 14 ++
    [exchange (S.prog.env t) 758 (fun _ => 0)])

private theorem middle {xs ys zs : List (Entry Location)} {y : Entry Location}
    (left : Unchanged xs) (right : Unchanged zs)
    (get : (xs ++ ys ++ zs)[i]?=some y) (used : ¬Blank y) :
    ∃ k, ys[k]?=some y ∧ i=xs.length+k := by
  by_cases h : i<(xs++ys).length
  · rw [List.getElem?_append_left h] at get
    by_cases lo : i<xs.length
    · rw [List.getElem?_append_left lo] at get
      exact (used (left _ (List.mem_of_getElem? get))).elim
    rw [List.getElem?_append_right (by omega)] at get
    exact ⟨_,get,by omega⟩
  rw [List.getElem?_append_right (by omega)] at get
  exact (used (right _ (List.mem_of_getElem? get))).elim

set_option maxHeartbeats 720000 in
private theorem idle_position {y : Entry Location} (ht : t.1.val=1) (hw : t.2.2.val/32=14)
    (get : (Loader.resting c p f t)[i]?=some y) (used : ¬Blank y) :
    Editor S f t.2.1.val t ∧ ∃ k, (seeds c p f t)[k]?=some y ∧ i=(before c t).length+k := by
  let win := Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)
  let tail := loader_scan (S.prog.env t) c (words c p.ℓ) (params t) ++
    read 835 (params t 17) c.batch :: read 898 (params t 17) c.batch ::
      Loader.drain (S.prog.env t) (shared t.2.1.val) win 0 1
  have eq : Loader.resting c p f t = before c t ++
      (if win=(S.prog.env t).lane then seeds c p f t else []) ++ tail := by
    simp only [Loader.resting,Loader.opening,loaderStart,prepareSlot,tail,before,seeds,win,
      List.append_assoc,List.cons_append,List.nil_append]
  have right : Unchanged tail := by
    unfold tail Loader.drain Loader.rearm
    split <;> simp only [Unchanged.append,Unchanged.cons,Unchanged.scan,Unchanged.nil,
      Blank.load,Blank.wait,Blank.arrive,Blank.meeting,Blank.endStep,and_self]
  rw [eq] at get
  obtain ⟨k,h,eq'⟩ := middle (xs:=before c t) Unchanged.head right get used
  split at h
  · rename_i won
    exact ⟨⟨ht,rfl,hw,by unfold win at won; rwa [hw] at won⟩,k,h,eq'⟩
  simp at h

theorem idle_path (F : Frame H) (D : W15.Domains H) (ht : t.1.val=1)
    (hw : t.2.2.val/32=14) (idle : c.tickets c.batch ≤ t.2.1.val) :
    ∃ z, ∃ P : Combine.Path H t (Loader.resting c p f t) z 239,
      Combine.Checked P (Loader.resting c p f t).length := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := Prepare.segment (idle_loader H ht hw idle) run
  refine ⟨_,P,?_⟩
  intro r hr vis
  have eq := W15.Loader.resting F D ht hw idle P
    (fun _ hr' => Option.some.inj (hr.symm.trans hr') ▸ vis)
  simp [P.steps_eq,eq] at hr

theorem idle_point {P : Combine.Path H t (Loader.resting c p f t) z 239}
    {d : Access Location Empty .thread}
    (ok : Combine.Checked P (Loader.resting c p f t).length)
    (ht : t.1.val=1) (hw : t.2.2.val/32=14)
    (ev : H.X.ev e=.own t (t,j) k (.acc d)) (raw : MapProtect.Raw (workspace c p.ℓ x) d) :
    Editor S f t.2.1.val t ∧ ∃ m<4,
      Combine.Point P j ((before c t).length+placeOf m) ∧
      (H.runs t)[j]?=some (quartet c p f t.2.1.val m) := by
  obtain ⟨v,hv,mem⟩ := W15.Check.occurs ev
  obtain ⟨q,y,pt,get,sh⟩ := Combine.at_point P (ok.seen ev) hv (by rintro rfl; simp at mem)
  have used : ¬Blank y := fun quiet => quiet sh raw mem
  obtain ⟨win,_,at_,rfl⟩ := idle_position ht hw get used
  obtain ⟨m,lt,rfl,rfl⟩ := seeds_seen at_ used sh
  exact ⟨win,m,lt,pt,hv⟩

end Lachesis.FA4SplitContext.Tile.Input.Maps
#print axioms Lachesis.FA4SplitContext.Tile.Input.Maps.idle_point
