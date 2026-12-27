import Kernels.GatedDelta.SpellTransfers
import Kernels.GatedDelta.Output

/-! # Warp 11 spells its script

It prepares the chunks up to four ahead of the one that it sends. Its
cues therefore count from the chunk that is sent: the first four of a
task's from the task's first chunk, a later one's from the chunk four
before it. -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i n m : Nat} {S : List Line}

namespace Output

/-- A lane's number of the chunk `j` ahead, in the half `u` of the ring `z`. -/
def entry (z : Zone) (j u : Nat) (how : Option AsyncOp := none) : Use := { zone := z, j := j, part := .lanes u, how := how, write := true }

/-- What prepares the chunk `j` ahead. -/
def fetchCues (pos j : Nat) : List Cue :=
  [⟨pos,.wait .gate true j,[]⟩, ⟨pos+1,.none,[entry .gate j 0]⟩, ⟨pos+2,.none,[entry .gate j 1]⟩, ⟨pos+3,.none,[entry .prod j 0]⟩, ⟨pos+4,.none,[entry .prod j 1]⟩,
   ⟨pos+5,.tell .gate false j 0 .lane none,[]⟩, ⟨pos+6,.wait .beta true j,[]⟩, ⟨pos+7,.none,[entry .beta j 0 (some .cpAsync)]⟩, ⟨pos+8,.none,[entry .beta j 1 (some .cpAsync)]⟩,
   ⟨pos+9,.tell .beta false j 0 .lane (some .cpArrive),[]⟩]

def leaving (u : Nat) : Use := { zone := .output, part := .half u, how := some .bulkGroup, operand := some .src }

/-- What sends a chunk. -/
def sendCues : List Cue :=
  [⟨100,.wait .output false 0,[]⟩, ⟨101,.none,[leaving 0]⟩, ⟨102,.none,[leaving 1]⟩, ⟨103,.group,[]⟩, ⟨104,.join (.group true 0),[]⟩, ⟨105,.tell .output true 0 0 .lane none,[]⟩]

/-- The cues that count from chunk `j` of a task with `N`. -/
def chunkCues (N j : Nat) : List Cue := (if j+4 < N then fetchCues 80 4 else []) ++ sendCues

def ending : List Cue := (List.range 5).map (fun a => ⟨a,.wait .gate true a,[]⟩) ++ (List.range 5).map fun a => ⟨5+a,.wait .beta true a,[]⟩

def script (t : Thread k) : List Line :=
  ((List.range (tasks k t.1)).flatMap fun i =>
    ((List.range (min (chunks k t.1 i) 4)).flatMap fun a => (fetchCues (20*a) a).map fun c => (i,prior k t.1 i,c)) ++
      (List.range (chunks k t.1 i)).flatMap fun j => (chunkCues (chunks k t.1 i) j).map fun c => (i,prior k t.1 i + j,c)) ++
    ending.map fun c => (tasks k t.1,prior k t.1 (tasks k t.1),c)

/-- The four bytes of the lane's number. -/
theorem entry_cells {z : Zone} {j u o : Nat} {how : Option AsyncOp} (ho : o = z.base + z.size * ((n+j) % z.depth) + 128*u + 4*ln t) (l : Loc) :
    (entry z j u how).Cells t n l ↔ l ∈ word t.1 o := by
  subst ho
  unfold word
  constructor
  · rintro ⟨b,hb,rfl⟩; exact List.mem_map.2 ⟨b,List.mem_range.2 hb,rfl⟩
  · intro h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.1 h
    exact ⟨b,List.mem_range.1 hb,rfl⟩

theorem stored_spells {pos j u o x : Nat} {z : Zone} {q : Tree} (ho : o = z.base + z.size * ((n+j) % z.depth) + 128*u + 4*ln t) (sub : Tree.Spells t [] S q) :
    Tree.Spells t [] ((i,n,⟨pos,.none,[entry z j u]⟩) :: S) (Tree.store 4 [word t.1 o] [x] q) :=
  .store ⟨rfl,rfl,rfl⟩ le_rfl (fun l => (entry_cells ho l).trans (by simp)) (List.pairwise_singleton _ _) sub

theorem feed_spells {pos j u o r last h : Nat} {z : Zone} {q : Tree} (ho : o = z.base + z.size * ((n+j) % z.depth) + 128*u + 4*ln t) (sub : Tree.Spells t [] S q) :
    Tree.Spells t [] ((i,n,⟨pos,.none,[entry z j u (some .cpAsync)]⟩) :: S) (feed t o r last h q) := by
  refine .cue (.calm rfl) (fun m v p r' e _ _ _ => ⟨⟨rfl,trivial⟩,?_⟩) fun _ _ _ => sub
  rw [show Tree.Item.recd _ = _ from e]
  have c := fun l => entry_cells (t := t) (n := n) (how := some .cpAsync) ho l
  split
  · exact Tree.Spells.writes (A := [⟨some .cpAsync,gl k (Arr.beta.addr k + 4*(32*r + h)) 4,some .src,false,true⟩]) (ls := [word t.1 o]) (o := some .cpAsync) (a := none) ⟨rfl,rfl,rfl⟩ le_rfl rfl rfl
      (fun τ hτ => by obtain rfl := List.mem_singleton.1 hτ; exact data_work) (fun l => (c l).trans (by simp)) (List.pairwise_singleton _ _)
  · exact Tree.Spells.writes (A := []) (ls := [word t.1 o]) (o := some .cpAsync) (a := none) ⟨rfl,rfl,rfl⟩ le_rfl rfl rfl (by simp) (fun l => (c l).trans (by simp)) (List.pairwise_singleton _ _)

theorem calc_spells {op : AluOp} {xs : List Nat} {next : Nat → Tree} (sub : ∀ x, Tree.Spells t [] S (next x)) : Tree.Spells t [] S (Tree.calc op xs next) :=
  .idle (.calm rfl) (fun _ _ _ _ e _ _ _ => ⟨rfl,by rw [show _ = _ from e.1]; simp [Rec.touches]⟩) fun _ _ _ => sub _

theorem approx_spells {g : Float.Fn} {xs : List Nat} {next : Nat → Tree} (sub : ∀ x, Tree.Spells t [] S (next x)) : Tree.Spells t [] S (Tree.approx g xs next) :=
  .idle (.calm rfl) (fun _ _ _ _ e _ _ _ => ⟨rfl,by rw [show _ = _ from e.1]; simp [Rec.touches]⟩) fun _ _ _ => sub _

theorem fetch_spells {pc r last h pos j : Nat} {q : Tree} (sub : Tree.Spells t [] S q) :
    Tree.Spells t [] ((fetchCues pos j).map (fun c => (i,n,c)) ++ S) (fetch t pc i (n+j) r last h q) := by
  have scalar {S : List Line} {r : Nat} {next : Nat → Tree} (sub : ∀ x, Tree.Spells t [] S (next x)) : Tree.Spells t [] S (scalar k .gate 0x3f800000 r last h next) := by
    unfold Output.scalar
    dsimp only
    split
    · exact .fixed (by simpa using data_work) (sub _)
    · exact sub _
  have hop {S : List Line} {pc p x : Nat} {next : Nat → Tree} (sub : ∀ x, Tree.Spells t [] S (next x)) : Tree.Spells t [] S (hop t pc p x next) :=
    .meet (by simp) (by simp) fun _ _ => calc_spells fun _ => sub _
  unfold fetch sums log
  refine scalar fun g => scalar fun g' => calc_spells fun _ => approx_spells fun _ => calc_spells fun _ => approx_spells fun _ => ?_
  simp only [scan,show List.range 5 = [0,1,2,3,4] from rfl,List.foldr]
  iterate 10 refine hop fun _ => ?_
  refine .meet (by simp) (by simp) fun _ _ => calc_spells fun _ => approx_spells fun _ => approx_spells fun _ => ?_
  refine .wait (stored_spells ?_ (stored_spells ?_ (stored_spells ?_ (stored_spells ?_ (.arrive (.wait (feed_spells ?_ (feed_spells ?_ (.signals sub)))))))))
  all_goals rfl

theorem send_spells {r last h : Nat} {q : Tree} (hl : last ≤ T k) (sub : Tree.Spells t [] S q) :
    Tree.Spells t [] (sendCues.map (fun c => (i,n,c)) ++ S) (send t i n r last h q) := by
  refine .wait (j := 0) (.sends_box (j := 0) (u := 0) hl rfl (.sends_box (j := 0) (u := 1) hl rfl ?_))
  refine .sync (m := 0) rfl (fun _ τ h => by simp [Rec.touches] at h) (fun _ => Nat.zero_le _) (fun _ _ => ⟨rfl,0,0,rfl⟩) ?_
  refine .sync (m := 0) rfl (fun _ τ h => by simp [Rec.touches] at h) (fun _ => Nat.zero_le _) (fun _ _ => ⟨rfl,0,0,rfl⟩) ?_
  exact .arrive (j := 0) (p := .lane) sub

theorem spells (h : Setup k d) : Tree.Spells t [] (script t) (tree d t) := by
  refine .parameter (.seedMap (.fence' (.parameter (.parameter ?_))))
  refine .loop' (fun i hi q S sub => ?_) ?_
  · refine .bounds (.meet (by simp) (by simp) fun _ _ => .meet (by simp) (by simp) fun _ _ => .renew (.fence' ?_))
    rw [List.append_assoc]
    have hl : rowEnd k t.1 i ≤ T k := h.start_le (h.seq_lt t.1.isLt hi)
    refine .loop' (fun a _ q S sub => fetch_spells sub) (.loop' (fun j _ q S sub => ?_) sub)
    unfold chunkCues
    rw [List.map_append,List.append_assoc]
    have s := send_spells (i := i) (n := prior k t.1 i + j) (r := start k (seqNo k t.1 i) + 64*j) (h := headNo k t.1 i) hl sub
    split
    · exact fetch_spells s
    · exact s
  · rw [← List.append_nil (ending.map _)]
    exact .wait (.wait (.wait (.wait (.wait (.wait (.wait (.wait (.wait (.wait .quit)))))))))

end Output
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Output.spells
