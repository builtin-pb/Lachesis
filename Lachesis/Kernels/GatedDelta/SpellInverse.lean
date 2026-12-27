import Kernels.GatedDelta.ApartInverse
import Kernels.GatedDelta.InversePath

/-! # Warps 0 to 3 spell their script -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i n : Nat} {M : List Label} {S : List Line}

/-- Loads that all belong to one cue, which may go on. -/
theorem Tree.Spells.stays {as : List Code} {pos : Nat} {us : List Use} (hr : ∀ u ∈ us, (u.write || u.alloc) = false)
    (hs : ∀ a ∈ as, match a with | .run .. => True | .op _ (.ld w o ds) => ∃ u ∈ us, u.how = none ∧ u.operand = none ∧ ∀ l ∈ (cells t.1 w o ds.length).flatten, u.Cells t n l | _ => False)
    {K : (Nat → Nat) → Tree} (sub : ∀ F, Spells t M ((i,n,⟨pos,.none,us⟩) :: S) (K F)) : ∀ F, Spells t M ((i,n,⟨pos,.none,us⟩) :: S) (Tree.acts (env k d t) t as F K) := by
  induction as with
  | nil => exact sub
  | cons a as ih =>
    intro F
    replace ih := ih fun a ha => hs a (.tail _ ha)
    have f := hs a (.head _)
    cases a with
    | run => exact .idle (.calm rfl) (fun _ _ _ _ e _ _ _ => ⟨rfl,by rw [show _ = _ from e.1]; simp [Rec.touches]⟩) fun _ _ _ => ih _
    | op pc o =>
      cases o <;> try exact f.elim
      case ld => exact .readOn hr f fun _ _ => ih _

/-- The same with the labels and the cues named. -/
theorem Tree.Spells.list (h : Setup k d) {as : List Code} {note : Nat → Option Cue} {L : List Label} {B : List Cue} (fine : Cueds t i n note as)
    (eL : labels i n as = L) (eB : cues note as = B) {K : (Nat → Nat) → Tree} (sub : ∀ F, Spells t M S (K F)) :
    ∀ F, Spells t (L ++ M) (B.map (fun c => (i,n,c)) ++ S) (Tree.acts (env k d t) t as F K) := by
  subst eL eB; exact .acts h fine.fine sub

namespace Inverse

theorem gate_in {j a : Nat} (ha : a < 64) : ∀ l ∈ (Lachesis.GatedDelta.cells t.1 4 (gate (n+j) a) 1).flatten, Use.Cells { zone := .gate, j := j } t n l := fun l hl => by
  obtain ⟨b,hb,rfl⟩ := Cued.cells_mem hl
  refine ⟨_,⟨?_,?_⟩,rfl⟩ <;> simp only [gate,Zone.base,Zone.size,Zone.depth,Zone.place] <;> omega

theorem spell1 (h : Setup k d) (hp : t.2.val < 128) {K : (Nat → Nat) → Tree} (sub : ∀ F, Tree.Spells t M S (K F)) :
    ∀ F, Tree.Spells t M (blockA.map (fun c => (i,n,c)) ++ S) (Tree.acts (env k d t) t (part1 t.2 i n) F K) := by
  intro F
  have r := row_lt hp
  have c := @col_le t.2
  have e : part1 t.2 i n = (gates t.2 i n).take 7 ++ (((gates t.2 i n).drop 7 ++ powers t.2 n) ++ betas t.2 i n) := rfl
  rw [e,Tree.acts_append]
  refine Tree.Spells.list h (note := noted (blockA.take 3)) (L := []) (B := blockA.take 3) ?_ rfl rfl (S := (blockA.drop 3).map (fun c => (i,n,c)) ++ S) (fun F => ?_) F
  · exact ⟨Cued.take (j := 0) rfl,Cued.any (j := 0) rfl (by simp) (.head _) rfl (by simp only [gate,Zone.base,Zone.size,Zone.depth,Zone.place]; omega)
      (by simp only [gate,Zone.base,Zone.size,Zone.depth,Zone.place,List.length_cons,List.length_nil]; omega),Cued.take (j := 1) rfl,trivial⟩
  rw [Tree.acts_append]
  refine Tree.Spells.stays (us := [{ zone := .gate, j := 1 },{ zone := .gate }]) (pos := 585) (by simp) (fun a ha => ?_) (fun F => ?_) F
  · have g0 {a : Nat} (ha : a < 64) : ∃ u ∈ ([{ zone := .gate, j := 1 },{ zone := .gate }] : List Use), u.how = none ∧ u.operand = none ∧ ∀ l ∈ (Lachesis.GatedDelta.cells t.1 4 (gate n a) 1).flatten, u.Cells t n l :=
      ⟨_,.tail _ (.head _),rfl,rfl,gate_in (j := 0) ha⟩
    have g1 {a : Nat} (ha : a < 64) : ∃ u ∈ ([{ zone := .gate, j := 1 },{ zone := .gate }] : List Use), u.how = none ∧ u.operand = none ∧ ∀ l ∈ (Lachesis.GatedDelta.cells t.1 4 (gate (n+1) a) 1).flatten, u.Cells t n l :=
      ⟨_,.head _,rfl,rfl,gate_in (j := 1) ha⟩
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact g1 r
      · obtain rfl := List.mem_singleton.mp ha; trivial
    rcases List.mem_append.mp ha with ha | ha
    · split at ha
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact g0 (by omega)
        · trivial
        · exact g1 (by omega)
        · trivial
      · cases ha
    · obtain ⟨x,_,ha⟩ := List.mem_flatMap.mp ha
      dsimp only at ha
      generalize col t.2 + (1 + x/2) + (if 16 ≤ 1 + x/2 then 16 else 0) = c' at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · trivial
      split at ha
      · next le =>
        rcases List.mem_cons.mp ha with rfl | ha
        · rcases Nat.mod_two_eq_zero_or_one x with e | e
          · rw [e]; exact g0 (Nat.lt_of_le_of_lt le r)
          · rw [e]; exact g1 (Nat.lt_of_le_of_lt le r)
        · obtain rfl := List.mem_singleton.mp ha; trivial
      · cases ha
  refine .skip ⟨rfl,by simp⟩ (Tree.Spells.list h (note := noted (blockA.drop 4)) (L := []) (B := blockA.drop 4) ?_ rfl rfl sub F)
  exact ⟨Cued.give (j := 0) rfl Cued.seat,Cued.give (j := 1) rfl Cued.seat,Cued.take (j := 0) rfl,
    Cued.any (j := 0) rfl (by simp) (.head _) rfl (by simp only [beta,Zone.base,Zone.size,Zone.depth,Zone.place]; omega) (by simp only [beta,Zone.base,Zone.size,Zone.depth,Zone.place,List.length_cons,List.length_nil]; omega),
    Cued.take (j := 1) rfl,
    Cued.any (j := 1) rfl (by simp) (.head _) rfl (by simp only [beta,Zone.base,Zone.size,Zone.depth,Zone.place]; omega) (by simp only [beta,Zone.base,Zone.size,Zone.depth,Zone.place,List.length_cons,List.length_nil]; omega),trivial⟩

set_option maxRecDepth 100000 in
theorem rowed_use {h : Nat} : ∀ pc ∈ rowed ++ rowed', ∃ c ∈ block h, ∃ u ∈ c.uses, u.part = .own c.pos ∧ u.zone = .inverse ∧ c.pos = pc := by
  have e : ((rowed ++ rowed').all fun pc => (block h).any fun c => Nat.beq c.pos pc && c.uses.any fun u => (match u.part with | .own q => Nat.beq q c.pos | _ => false) && match u.zone with | .inverse => true | _ => false) = true := rfl
  intro pc hpc
  obtain ⟨c,hc,h1⟩ := List.any_eq_true.mp (List.all_eq_true.mp e pc hpc)
  rw [Bool.and_eq_true] at h1
  obtain ⟨u,hu,h2⟩ := List.any_eq_true.mp h1.2
  rw [Bool.and_eq_true] at h2
  refine ⟨c,hc,u,hu,?_,?_,Nat.eq_of_beq_eq_true h1.1⟩
  · revert h2; cases u.part <;> simp; exact fun h _ => h
  · revert h2; cases u.zone <;> simp

theorem fits (hp : t.2.val < 128) (even : n%2 = 0) : ∀ pc ∈ rowed ++ rowed', Tree.Spells.Fit t n pc := by
  intro pc hpc q hq
  obtain ⟨c,hc,u,hu,own,z,rfl⟩ := rowed_use (h := t.2.val/64) pc hpc
  rw [(laid hp even c hc u hu own).addr q hq]
  have := checked (p := 32*(t.2.val/32)+q) (by omega)
  simp only [checks,Bool.and_eq_true] at this
  have := List.all_eq_true.mp this.1.2 _ hpc
  simp only [fitOk,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at this
  have st := Use.start_fit (u := u) (n := n) (by rw [z]; rfl)
  rw [show u.zone.size = 8192 by rw [z]; rfl] at st
  change (_ + off _ _) % 16 = 0 ∧ _ + off _ _ + 16 ≤ _
  omega

theorem clears (hp : t.2.val < 128) (even : n%2 = 0) : ∀ pc ∈ rowed', Own.Clear t.2 n pc := by
  intro pc hpc
  obtain ⟨c,hc,u,hu,own,-,rfl⟩ := rowed_use (h := t.2.val/64) pc (List.mem_append_right _ hpc)
  have := checked hp
  simp only [checks,Bool.and_eq_true] at this
  exact (laid hp even c hc u hu own).clear (List.all_eq_true.mp this.2 _ hpc)

/-- The labels of a pair's meetings: rows named at `rowed` and `rowed'`. -/
def lab (i n : Nat) : List Label := labels i n (part2 0 0 0) ++ labels i n (kept 0 0 0 ++ weighed 0 0 0)

set_option maxRecDepth 100000 in
/-- **A pair of chunks.** -/
theorem spell (h : Setup k d) (hp : t.2.val < 128) (even : n%2 = 0) {K : (Nat → Nat) → Tree} (sub : ∀ F, Tree.Spells t M S (K F)) :
    ∀ F, Tree.Spells t (lab i n ++ M) ((block (t.2/64)).map (fun c => (i,n,c)) ++ S) (Tree.acts (env k d t) t (pair t.2 i n) F K) := by
  intro F
  rw [show pair t.2 i n = part1 t.2 i n ++ (part2 t.2 i n ++ (kept t.2 i n ++ weighed t.2 i n)) by simp only [pair,List.append_assoc],Tree.acts_append,
    block,List.map_append,List.map_append,List.append_assoc,List.append_assoc,lab,List.append_assoc]
  refine spell1 h hp (fun F => ?_) F
  rw [Tree.acts_append]
  exact Tree.Spells.list h (finesB hp (fits hp even) (clears hp even)) (by rfl) cuesB (Tree.Spells.list h (finesC hp) (by rfl) cuesC sub) F

/-- The marks of a pair are what is due. -/
theorem ticks {start a h : Nat} : ((block h).map fun c => (i,start+2*a,c)).filterMap (Line.tick t) = (Protocol.inverse (32*wp t + ln t) (2*a)).map fun x => x.op i start := by
  rfl

end Inverse

theorem Tree.Spells.loop {f : Nat → Tree → Tree} {q : Tree} {lab : Nat → List Label} {ln : Nat → List Line} {N : Nat}
    (step : ∀ i < N, ∀ q M S, Spells t M S q → Spells t (lab i ++ M) (ln i ++ S) (f i q)) (last : Spells t M S q) :
    Spells t ((List.range N).flatMap lab ++ M) ((List.range N).flatMap ln ++ S) ((List.range N).foldr f q) := by
  induction N generalizing q M S with
  | zero => exact last
  | succ N ih =>
    rw [List.range_succ,List.foldr_append,List.flatMap_append,List.flatMap_append,List.append_assoc,List.append_assoc]
    refine ih (fun i hi => step i (Nat.lt_succ_of_lt hi)) ?_
    simpa using step N (Nat.lt_succ_self N) _ _ _ last

namespace Inverse
open Cue

/-- The stages that must have come back. -/
def ending : List Cue := [w 2109 .inverse true 0 0, w 2118 .inverse true 1 0, w 2127 .inverse true 2 0, w 2128 .weights true 0 0, w 2129 .weights true 1 0, ⟨2130,.bar .finish,[]⟩]

def script (t : Thread k) : List Line :=
  (0,0,⟨0,.bar .alloc,[]⟩) :: (((List.range (tasks k t.1)).flatMap fun i => (List.range (chunks k t.1 i / 2)).flatMap fun a => (block (t.2/64)).map fun c => (i,prior k t.1 i + 2*a,c)) ++
    ending.map fun c => (tasks k t.1,prior k t.1 (tasks k t.1),c))

/-- What is named at the meetings of the warps, from the first on. -/
def said (k : KLaunch) (c : Nat) : List Label :=
  none :: none :: (((List.range (tasks k c)).flatMap fun i => (List.range (chunks k c i / 2)).flatMap fun a => lab i (prior k c i + 2*a)) ++ [none])

theorem spells (h : Setup k d) (hw : wp t < 4) : Tree.Spells t (said k t.1) (script t) (tree d t) := by
  have hp : t.2.val < 128 := by unfold wp at hw; omega
  unfold tree setup finish said script
  have no {M : List Label} : ∀ x ∈ (none :: M : List Label).head?, x = none := by rintro _ ⟨⟩; rfl
  refine .parameter (Tree.Spells.meet no ?_ fun _ _ => .bars no (.handle ?_))
  · intro u v e he
    obtain rfl : e = _ := by simpa using he
    exact ⟨by simp,fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact id⟩
  have silent {as : List Code} {M : List Label} {S : List Line} {F : Nat → Nat} {K : (Nat → Nat) → Tree} (e : Cueds t 0 0 (fun _ => none) as) (e1 : labels 0 0 as = []) (e2 : cues (fun _ => none) as = [])
      (sub : ∀ F, Tree.Spells t M S (K F)) : Tree.Spells t M S (Tree.acts (env k d t) t as F K) := Tree.Spells.list h (L := []) (B := []) e e1 e2 sub F
  refine silent trivial rfl rfl fun _ => .parameter (silent trivial rfl rfl fun _ => silent trivial rfl rfl fun _ => .parameter ?_)
  refine .loop (fun i _ q M S sub => .bounds ?_) ?_
  · exact .loop (fun a _ q M S sub => spell h hp (by have := prior_even k t.1 i; omega) (fun _ => sub) _) sub
  · rw [← List.append_nil (ending.map _),← List.append_nil [none]]
    exact Tree.Spells.list h (i := tasks k t.1) (n := prior k t.1 (tasks k t.1)) (as := drain (tasks k t.1) (prior k t.1 (tasks k t.1))) (note := noted ending) (L := [none]) (B := ending)
      ⟨Cued.take (j := 0) rfl,Cued.take (j := 1) rfl,Cued.take (j := 2) rfl,Cued.take (j := 0) rfl,Cued.take (j := 1) rfl,Cued.bar rfl,trivial⟩ rfl rfl (fun _ => .quit) _

end Inverse
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Inverse.spells
