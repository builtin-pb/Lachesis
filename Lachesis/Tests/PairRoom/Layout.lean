import Tests.PairRoom.Source
import Proofs.Exist.Cluster.Cells

/-!
# The two shared words and the cells of a grant

The address store uses one of the two declared words. A successful
allocation names every cell separately, including the peer's. Neither
access touches the allocator words or a cluster counter.
-/

namespace Lachesis.PairRoom.Sample

variable {test : Sample}

open Front Exist Exist.Cluster

variable {t : Fin 4} {ls : List Loc}

def Regular (test : Sample) (ls : List Loc) : Prop := ls.Nodup ∧ Uniform test.core ls

def Data (test : Sample) (ls : List Loc) : Prop := Regular test ls ∧ ∀ x ∈ ls, test.core.space x ≠ .res

theorem single (x : Loc) : Regular test [x] := by
  refine ⟨by simp,(test.core.space x).bits,fun y hy => ?_⟩
  rw [List.mem_singleton.mp hy]

theorem empty : Regular test [] := ⟨by simp,0,by simp⟩

private def address (test : Sample) (t : Fin 4) (a : Nat) : Bool :=
  ((test.core.env t).bytes (.sp .shared) 4 4 ((test.core.env t).window + a)).any fun xs =>
    decide xs.Nodup && xs.all (fun x => test.core.space x == .shared)

private def line (test : Sample) (t : Fin 4) : Guard Reg × Instr Reg → Bool
  | (none,.cluArrive .release) | (none,.cluWait) | (none,.dealloc (.imm _) (.imm 256))
  | (none,.exit) => true
  | (none,.alloc (.shared a) (.imm 256)) => address test t a
  | _ => false

def Checked (test : Sample) (t : Fin 4) (l : Line) : Prop :=
  ∀ a, l = .alloc a → ∀ xs, (test.core.env t).bytes (.sp .shared) 4 4 ((test.core.env t).window + a) = some xs →
    Data test xs

theorem checked {g a} (h : (g,a) ∈ (test.core.env t).code) :
    ∃ l, (g,a) = (none,l.instr) ∧ Checked test t l := by
  have all : ∀ u : Fin 4, (test.core.env u).code.all (line test u) := by cases test <;> native_decide
  have ok := List.all_eq_true.mp (all t) _ h
  unfold line at ok
  split at ok <;> rename_i he
  · exact ⟨.arrive,he,by simp [Checked]⟩
  · exact ⟨.wait,he,by simp [Checked]⟩
  · exact ⟨.free _,he,by simp [Checked]⟩
  · exact ⟨.exit,he,by simp [Checked]⟩
  · rename_i x
    refine ⟨.alloc x,he,?_⟩
    intro y he xs hb
    cases he
    simp [address,hb,List.all_eq_true] at ok
    obtain ⟨nd,space⟩ := ok
    exact ⟨⟨nd,Space.shared.bits,fun y hy => by rw [space _ hy]⟩,
      fun y hy => by rw [space _ hy]; decide⟩
  · contradiction

theorem no_cancellation (test : Sample) (u : Fin 4) : (test.core.env u).NoCancel := by
  intro _ _ _ _ hint
  obtain ⟨l,h,_⟩ := checked hint
  cases l <;> cases h

theorem mapped_loc {w n x} (h : (test.core.env t).locate w 1 n = some x) :
    (test.core.space x ≠ .res ∧ (w = .sp .tmem → test.core.space x = .tmem)) ∧ ∀ c, x ≠ .hand c := by
  have byte {c j s a} (h : test.input.V.locate c j s 1 a = some x) :
      test.core.space x ≠ .res ∧ ∀ d, x ≠ .hand d := by
    obtain ⟨v,_,hv⟩ := List.exists_of_findSome?_eq_some h
    split at hv
    · cases hv
      refine ⟨?_,by intro d he; cases he⟩
      change test.input.V.spaceOf _ ≠ _
      cases v.space <;> simp [Vars.spaceOf] <;> split <;> simp
    · cases hv
  by_cases hw : w = .sp .tmem
  · subst w
    obtain ⟨r,k,rfl⟩ := tmem_cell test _ h
    exact ⟨⟨by change Space.tmem ≠ _; decide,fun _ => rfl⟩,by intro d he; cases he⟩
  suffices test.core.space x ≠ .res ∧ ∀ d, x ≠ .hand d from
    ⟨⟨this.1,fun he => (hw he).elim⟩,this.2⟩
  rw [(layout test t).1] at h
  cases w with
  | generic =>
    rw [Vars.locateIn_generic] at h
    split at h
    · exact byte h
    · split at h <;> exact byte h
  | cluster =>
    simp only [Vars.locateIn] at h
    split at h
    · exact byte h
    · cases h
  | sp s =>
    cases s <;> try first | exact (hw rfl).elim | exact byte h
    simp only [Vars.locateIn] at h
    split at h
    · exact byte h
    · cases h

theorem peer (t : Fin 4) : ∃ c, peerCta K (t.val / 2) = some c ∧ c ≠ t.val / 2 := by
  rcases (show t.val / 2 = 0 ∨ t.val / 2 = 1 by omega) with h | h
  · rw [h]; exact ⟨1,by decide,by decide⟩
  · rw [h]; exact ⟨0,by decide,by decide⟩

theorem room_cells (test : Sample) {b k : Nat} (hb : b + k ≤ allocUnits) (u : Fin 4) :
    ∃ cs, (test.core.env u).span (unitCols * b) tmemLanes (unitCols * k) = some cs ∧
      ∀ p, (test.core.env u).pair = some p → (cs.mapM p.peer).isSome := by
  change b+k ≤ 16 at hb
  have good : ((test.core.env u).span (32*b) 128 (32*k)).isSome := by
    apply mapM_isSome
    intro x hx
    simp only [List.mem_flatMap,List.mem_range,List.mem_map] at hx
    obtain ⟨r,hr,n,hn,rfl⟩ := hx
    have h1 : tmemAt (32*b) r n / 65536 < 128 := by simp only [tmemAt,Nat.reducePow]; omega
    have h2 : tmemAt (32*b) r n % 65536 < 512 := by simp only [tmemAt,Nat.reducePow]; omega
    simp [(layout test u).1,Vars.locateIn,tmemLane,tmemCol,tmemCols,h1,h2]
  obtain ⟨cs,h⟩ := Option.isSome_iff_exists.mp good
  refine ⟨cs,h,fun p hp => ?_⟩
  rw [(layout test u).2.2.2.2] at hp
  cases hp
  apply mapM_isSome
  intro x hx
  obtain ⟨_,_,at_⟩ := mapM_mem h _ hx
  obtain ⟨r,n,rfl⟩ := tmem_cell test _ at_
  obtain ⟨_,he,_⟩ := peer u
  simp only [pairOf,he,Option.map_some,Option.isSome_some]

private theorem at_cell {n l} (h : (test.core.env t).locate (.sp .tmem) 1 n = some l) :
    l = .cell (t.val/2) (tmemLane n) (tmemCol n) := by
  rw [(layout test t).1] at h
  simp only [Vars.locateIn] at h
  split at h
  · cases h; rfl
  · cases h

theorem span {a} (h : (test.core.env t).span a tmemLanes 256 = some ls) :
    ls.Nodup ∧ ∀ l ∈ ls, CellAt (t.val/2) l := by
  have nd : ((List.range tmemLanes).flatMap fun r => (List.range 256).map (tmemAt a r)).Nodup := by
    apply Realizable.Layout.grid List.nodup_range List.nodup_range
    intro r hr i hi s hs j hj he
    simp only [List.mem_range,tmemLanes] at hr hi hs hj
    have e := not_not.mp he
    simp only [tmemAt,Nat.add_assoc] at e
    have hm := Nat.ModEq.add_left_cancel' a (n := 2 ^ 32)
      (a := 2 ^ 16 * r + i) (b := 2 ^ 16 * s + j) e
    simp only [Nat.ModEq,Nat.reducePow] at hm
    exact ⟨by omega,by omega⟩
  have mapped_ := mapped (p := id) (P := CellAt (t.val/2)) h (by simpa using nd)
    (by
      intro x _ y _ _ hx hy
      obtain ⟨_,e₁,e₂⟩ := Loc.cell.inj ((at_cell hx).symm.trans (at_cell hy))
      simp only [tmemLane,tmemCol,Nat.reducePow] at e₁ e₂
      change x = y
      omega) (fun _ _ _ hl => tmem_cell test _ hl)
  exact ⟨mapped_.1,mapped_.2.2⟩

theorem cell_data (nd : ls.Nodup) (cells : ∀ x ∈ ls, ∃ c, CellAt c x) : Data test ls := by
  have hs (x) (hx : x ∈ ls) : test.core.space x = .tmem := by
    obtain ⟨_,_,_,rfl⟩ := cells _ hx
    rfl
  exact ⟨⟨nd,Space.tmem.bits,fun l hl => by rw [hs _ hl]⟩,fun l hl => by rw [hs _ hl]; decide⟩

theorem unpaired_span {a} (h : (test.core.env t).span a tmemLanes 256 = some ls) : Data test ls :=
  cell_data (span h).1 (fun _ hx => ⟨_,(span h).2 _ hx⟩)

theorem paired_span (even : t.val / 2 = 0) {a ys} (h : (test.core.env t).span a tmemLanes 256 = some ls)
    (hm : ls.mapM (pairOf K 0).peer = some ys) : Data test (ls ++ ys) := by
  have side : SideAt 0 1 ⟨fun _ => none,(pairOf K 0).peer⟩ :=
    ⟨fun _ _ => rfl,by intro a w n he; cases he⟩
  have local_ := span h
  rw [even] at local_
  obtain ⟨ny,my⟩ := side.unique hm local_
  apply cell_data
  · refine List.nodup_append.mpr ⟨local_.1,ny,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨_,_,rfl⟩ := local_.2 _ hx
    obtain ⟨_,_,bad⟩ := my _ hy
    cases bad
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun q => ⟨_,local_.2 _ q⟩) (fun q => ⟨_,my _ q⟩)

end Lachesis.PairRoom.Sample
