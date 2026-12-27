import Kernels.GatedDelta.OutputTree
import Kernels.GatedDelta.ProductFair

/-! # What warp 11 assumes, and what it gives the mbarriers -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i pc : Nat} {q : Tree} {ops : List MbOp}

theorem Tree.Fair.calc {op : AluOp} {xs : List Nat} {next : Nat → Tree} (sub : ∀ v, Tree.Fair t i (next v)) : Tree.Fair t i (Tree.calc op xs next) :=
  .step rfl (fun _ _ _ r hr => by rw [hr.1]; exact ⟨rfl,trivial,.shared (c := 0) (by simp)⟩) fun _ _ => sub _

theorem Tree.Fair.approx {g : Float.Fn} {xs : List Nat} {next : Nat → Tree} (sub : ∀ v, Tree.Fair t i (next v)) : Tree.Fair t i (Tree.approx g xs next) :=
  .step rfl (fun _ _ _ r hr => by rw [hr.1]; exact ⟨rfl,trivial,.shared (c := 0) (by simp)⟩) fun _ _ => sub _

theorem Tree.Fair.exchange {arg : Nat} {j : Fin 32} {next : Told → Pick → Tree} (hp : plainMeet pc = true) (sub : ∀ u v, Tree.Fair t i (next u v)) :
    Tree.Fair t i (.ask (Tree.exchange t pc arg j) next) := by
  simp only [plainMeet,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hp
  exact .meet (fun h => by omega) (fun _ _ => rfl) (fun u _ h => ⟨by obtain ⟨o,ho,-⟩ := h j; rw [ho]; rfl,trivial⟩) (fun _ _ => rfl)
    fun _ _ => by rw [hp.2]; exact sub _ _

namespace Output

/-- What each part of a scan keeps, the scan keeps. -/
theorem scan_keeps {P : Tree → Prop} {x y : Nat} {next : Nat → Nat → Tree}
    (hop : ∀ a < 10, ∀ p x next, (∀ x, P (next x)) → P (hop t (pc+5*a) p x next)) (sub : ∀ x y, P (next x y)) : P (scan t pc x y next) := by
  simp only [scan,show List.range 5 = [0,1,2,3,4] from rfl,List.foldr]
  refine hop 0 (by decide) _ _ _ fun _ => hop 1 (by decide) _ _ _ fun _ => hop 2 (by decide) _ _ _ fun _ => hop 3 (by decide) _ _ _ fun _ => ?_
  refine hop 4 (by decide) _ _ _ fun _ => hop 5 (by decide) _ _ _ fun _ => hop 6 (by decide) _ _ _ fun _ => hop 7 (by decide) _ _ _ fun _ => ?_
  exact hop 8 (by decide) _ _ _ fun _ => hop 9 (by decide) _ _ _ fun _ => sub _ _

theorem word_shared {c o : Nat} : ∀ l ∈ word c o, ∃ o, l = sm c o := by simp [word]

theorem fetch_fair {z r last h : Nat} (hl : last ≤ T k) (hh : h < 32) (hp : ∀ p < 11, plainMeet (pc+5*p) = true)
    (sub : Tree.Fair t i q) : Tree.Fair t i (fetch t pc i z r last h q) := by
  have scalar {r : Nat} {next : Nat → Tree} (sub : ∀ x, Tree.Fair t i (next x)) : Tree.Fair t i (scalar k .gate 0x3f800000 r last h next) := by
    unfold Output.scalar
    dsimp only
    split
    · exact .given ⟨.gate,by decide,by omega,by simp only [Arr.size]; omega⟩ rfl (sub _)
    · exact sub _
  have store {o x : Nat} {q : Tree} (sub : Tree.Fair t i q) : Tree.Fair t i (Tree.store 4 [word t.1 o] [x] q) :=
    .record (fun _ => ⟨rfl,.shared (c := t.1) (by simpa using fun _ => word_shared (c := t.1) (o := o))⟩) sub
  have feed {o r : Nat} {q : Tree} (sub : Tree.Fair t i q) : Tree.Fair t i (feed t o r last h q) :=
    .record (fun _ => ⟨by split <;> rfl,.shared (c := t.1) (by simp)⟩) sub
  refine scalar fun g => scalar fun g' => ?_
  unfold sums log
  refine .calc fun _ => .approx fun _ => .calc fun _ => .approx fun _ => ?_
  refine scan_keeps (fun a ha _ _ _ sub => .exchange (hp a (by omega)) fun _ _ => .calc fun _ => sub _) fun _ _ => .exchange (hp 10 (by decide)) fun _ _ => .calc fun _ => .approx fun _ => .approx fun _ => ?_
  exact .wait (store (store (store (store (.arrive (.wait (feed (feed (.record (fun _ => ⟨rfl,.shared (c := t.1) (by simp [mb])⟩) sub)))))))))

theorem fetches_fair (h : Setup k d) {j u : Nat} (hi : i < tasks k t.1) (sub : Tree.Fair t u q) : Tree.Fair t u (fetches t i j q) := by
  have hp : ∀ j < 5, ∀ p < 11, plainMeet (site j+5*p) = true := by decide +kernel
  refine fetch_fair (h.start_le (h.seq_lt t.1.isLt hi)) (head_lt k t.1 i) ?_ sub
  rcases Nat.lt_or_ge j 5 with lt | le
  · exact hp j lt
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' le; exact hp 4 (by decide)

theorem fair (h : Setup k d) : (tree d t).Fair t 0 := by
  have hc := t.1.isLt
  refine .tiles (.seedMap (.fence (.tiles (.tiles ?_))))
  refine Tree.Fair.loop (I := fun i => i) (fun i hi q sub => .bounds (h.seq_lt hc hi) (.shfl rfl rfl (.shfl rfl rfl ?_))) ?_
  · refine .renew h hi (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (.fence ?_)
    refine Tree.Fair.loop (I := fun _ => i+1) (fun j _ q sub => fetches_fair h hi sub) ?_
    refine Tree.Fair.loop (I := fun _ => i+1) (fun j _ q sub => ?_) sub
    have quiet {f : Told → Rec} {q : Tree} (hf : ∀ u, (f u).fails = false ∧ ∀ a, Ev.acc a ∉ (f u).own.flatten) (sub : Tree.Fair t (i+1) q) :
        Tree.Fair t (i+1) (Tree.record none f q) := .record (fun u => ⟨(hf u).1,fun a ha => ((hf u).2 a ha).elim⟩) sub
    have sub : Tree.Fair t (i+1) (send t i (prior k t.1 i + j) (start k (seqNo k t.1 i) + 64*j) (rowEnd k t.1 i) (headNo k t.1 i) q) :=
      .wait (.send hi (.send hi (quiet (fun _ => ⟨rfl,by simp⟩) (quiet (fun _ => ⟨rfl,by simp⟩) (.arrive sub)))))
    split
    · exact fetches_fair h hi sub
    · exact sub
  · iterate 10 refine .wait ?_
    exact .quit

theorem fetch_project {j z r last h : Nat} (sub : Tree.Projects q ops) :
    Tree.Projects (fetch t pc i (z+j) r last h q) ((Protocol.fetch (ln t) j).map (·.op i z) ++ ops) := by
  have silent {a : Action} {next : Told → Pick → Tree} {ops : List MbOp} (ha : a.tick = none) (sub : ∀ u v, Tree.Projects (next u v) ops) :
      Tree.Projects (.ask a next) ops := by
    have := Tree.Projects.ask (a := a) fun u v _ => sub u v
    rwa [ha] at this
  have scalar {r : Nat} {next : Nat → Tree} {ops : List MbOp} (sub : ∀ x, Tree.Projects (next x) ops) : Tree.Projects (scalar k .gate 0x3f800000 r last h next) ops := by
    unfold Output.scalar
    dsimp only
    split
    · exact silent rfl fun _ _ => sub _
    · exact sub _
  refine scalar fun g => scalar fun g' => silent rfl fun _ _ => silent rfl fun _ _ => silent rfl fun _ _ => silent rfl fun _ _ => ?_
  refine scan_keeps (P := fun q => Tree.Projects q _) (fun _ _ _ _ _ sub => silent rfl fun _ _ => silent rfl fun _ _ => sub _) fun _ _ => ?_
  refine silent rfl fun _ _ => silent rfl fun _ _ => silent rfl fun _ _ => silent rfl fun _ _ => .ask fun _ _ _ => ?_
  refine silent rfl fun _ _ => silent rfl fun _ _ => silent rfl fun _ _ => silent rfl fun _ _ => .ask fun _ _ _ => .ask fun _ _ _ => ?_
  exact silent rfl fun _ _ => silent rfl fun _ _ => .ask fun _ _ _ => sub

theorem project (hw : wp t = 11) :
    Tree.Projects (tree d t) (Protocol.trace k t.1 (wp t) (ln t) (decide (elected t))) := by
  have next {c : Nat} {x : Channel} {b : Bool} {i n u : Nat} {q : Tree} {ops : List MbOp} (sub : Tree.Projects q ops) :
      Tree.Projects (Tree.await c x b i n u q) (x.take b i n u :: ops) := .ask fun _ _ _ => sub
  rw [hw]
  refine .silent rfl (.seedMap _ _ (.silent rfl (.silent rfl (.silent rfl ?_))))
  refine Tree.Projects.loop (fun i q ops sub => .bounds (.silent rfl (.silent rfl (.renew (.silent rfl ?_))))) ?_
  · change Tree.Projects _ (List.map _ (List.flatMap _ _ ++ List.flatMap _ _) ++ ops)
    rw [List.map_append,List.map_flatMap,List.map_flatMap,List.append_assoc]
    refine Tree.Projects.loop (fun j q ops sub => fetch_project sub) (Tree.Projects.loop (fun j q ops sub => ?_) sub)
    have sub : Tree.Projects (send t i (prior k t.1 i + j) (start k (seqNo k t.1 i) + 64*j) (rowEnd k t.1 i) (headNo k t.1 i) q)
        (Channel.output.take false i (prior k t.1 i + j) 0 :: Channel.output.give true i (prior k t.1 i + j) 0 (ln t) :: ops) :=
      next (.silent rfl (.silent rfl (.silent rfl (.silent rfl (.ask fun _ _ _ => sub)))))
    unfold Protocol.store
    rw [List.map_append,List.append_assoc]
    split
    · exact fetch_project sub
    · exact sub
  · exact next (next (next (next (next (next (next (next (next (next (.silent rfl .done))))))))))

end Output
end Lachesis.GatedDelta
