import Kernels.GatedDelta.JournalOfActs
import Kernels.GatedDelta.Loader
import Kernels.GatedDelta.HostFootprint

/-! # Warp 9 keeps to what is due -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

theorem calm_shared {w : Bool} {c o : Nat} {I : List (Nat × Nat × Nat)} (h : 1024 ≤ o) : ∀ l ∈ tileShared c o I, Calm w l := fun l hl => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl
  exact calm_sm (Nat.le_add_right_of_le h)

namespace Tree.Keeps
variable {s : Due} {q : Tree} {bs : List Beat} {b f : Bool} {pc : Nat} {j : Fin 4}

theorem changes (hw : wp t = if j = 3 then 11 else 9) {fs : List (MapField × Nat)} (sub : Keeps t s q) : Keeps t s (Lachesis.GatedDelta.changes (env k d t) (gl k (work k t.1 j) 128) fs q) := by
  unfold Lachesis.GatedDelta.changes
  induction fs with
  | nil => exact sub
  | cons x fs ih => exact .quiet (Action.quiet_own fun _ _ _ r hr => by rw [hr.1]; exact ⟨rfl, fun e he => by simp at he; subst he; exact ⟨rfl, .inr (.edit rfl hw fun _ h => h)⟩⟩) fun _ _ => ih

theorem seedMap (s' : Setup k d) (hw : wp t = if j = 3 then 11 else 9) (sub : Keeps t ⟨none, bs, true, f⟩ q) : Keeps t ⟨none, .meet :: .meet :: bs, b, f⟩ (Tree.seedMap t j q) := by
  have join {b : Bool} : Keeps t ⟨none, .meet :: bs, b, f⟩ (Tree.barWarp t (Site.seedMap j + 15) q) := .barWarp (by fin_cases j <;> decide +kernel) sub
  have low : mapParam j < 31 := by fin_cases j <;> decide
  have piece {s : Due} {o : Nat} {q : Tree} (ho : o + 32 ≤ 128) (sub : Keeps t s q) : Keeps t s (Tree.seedPiece t j o q) := by
    refine .parameter (.parameter (.stores (fun fp m _ => .inr (.edit rfl hw fun l hl => ?_)) sub) low) low
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    rw [List.mem_range] at hy
    obtain ⟨x, hx, hl⟩ := mem_gl hl
    have b := s'.work_bounds t.1.isLt j.isLt
    exact List.mem_of_getElem? (((s'.gl_get (s'.buffer .work) b.1 b.2.1).2.2 (o + 8*y + x) l).2 ⟨by omega, by rw [← hl]; congr 1; omega⟩)
  exact .whenElected (by fin_cases j <;> decide +kernel) (piece (by decide) (piece (by decide) (piece (by decide) (piece (by decide) join)))) join

/-- The meetings that publish the edited maps. -/
theorem renew {i last : Nat} {js : List (Fin 4)} (hw : ∀ j ∈ js, wp t = if j = 3 then 11 else 9) (h1 : Site.matrices pc = 0) (h2 : Site.matrices (pc+5) = 0) (h3 : Site.matrices last = 0)
    (sub : ∀ {b}, Keeps t ⟨none, bs, b, f⟩ q) : Keeps t ⟨none, List.replicate (3 + js.length) .meet ++ bs, b, f⟩ (Tree.renew d t i js pc last q) := by
  have old {b : Bool} : Keeps t ⟨none, List.replicate (2 + js.length) .meet ++ bs, b, f⟩
      (Tree.barWarp t (pc+5) <| js.foldr (Tree.change d t i) <| Tree.barWarp t last <| Tree.fence (.tmapRelease none) q) := by
    rw [show 2 + js.length = js.length + 1 + 1 by omega, List.replicate_succ]
    refine .barWarp h2 ?_
    generalize true = b'
    revert b'
    induction js with
    | nil => exact fun _ => .barWarp h3 (.fenced sub)
    | cons j js ih =>
      rw [List.length_cons, List.replicate_succ]
      exact fun _ => .whenElected (by fin_cases j <;> decide +kernel) (.changes (hw _ (.head _)) (ih (fun j m => hw j (.tail _ m)) _)) (ih (fun j m => hw j (.tail _ m)) _)
  rw [show 3 + js.length = 2 + js.length + 1 by omega, List.replicate_succ]
  exact .whenElected h1 (.records (fun _ => by simp [Mild]) (.records (fun _ => by simp [Mild]) old)) old

/-- A copy of half a tile, whose signal arrives at the full word. -/
theorem loads (s' : Setup k d) {n h r u o m : Nat} {w : MbWord} (hh : h < 32) (low : u < 2) (hj : j ≠ 3) (hw : wp t = 9) (hx : w.channel ≠ .beta) (hb : w.back = false) (hu : w.mode.upd (u+1) = .mb 0 (-(8192 : Nat))) (hn : n ≤ T k) (ho : 1024 ≤ o)
    (sub : Keeps t ⟨none, bs, b, f⟩ q) : Keeps t ⟨none, bs, b, f⟩ (.ask (Walk.loadBox k t.1 j n h r u o w m) fun _ _ => q) := by
  refine .ask (.arrive ⟨rfl, rfl, fun {x v r'} D => ?_⟩ (fun ac => ?_) (fun lt => absurd hw (by omega)) (.inl rfl)) fun _ _ _ => sub
  · obtain ⟨p, ⟨⟨-, rest, own, fails⟩, eff⟩, good⟩ := D
    have e := eff n hn (good.elim (·.2) fun ⟨y, hy, _⟩ => by
      rw [own] at hy
      obtain ⟨st, hs, hy⟩ := List.mem_flatten.1 hy
      rcases List.mem_cons.1 hs with rfl | hs
      · simp at hy
      · rw [fails _ hs] at hy; simp at hy)
    rw [show Protocol.signal (wp t) w (u+1) = some 3 by
      unfold Protocol.signal; rw [ite_eq_right (by simp [hw, hx]), ite_eq_left ⟨hw, Nat.succ_pos _⟩]]
    refine ⟨_, v.unit 0 2, by rw [e]; rfl, fun c => absurd (show AsyncOp.bulkMb.tcgen05 = true from c) (by decide), ?_, fun i n' b hb => ?_⟩
    · rw [e, hu]; rfl
    · rw [e] at hb
      rcases i with _ | i
      · simp only [Walk.loaded, Walk.transferred, List.getElem?_cons_zero, Option.bind_some, Option.map_some, Option.toList_some, List.cons_append, List.nil_append] at hb
        rcases n' with _ | _ | _ | _ | n'
        · cases hb; exact .inr ⟨rfl, .inr (.box (q := j) rfl (by rw [hw, ite_eq_right hj]) rfl)⟩
        · cases hb; exact .inr ⟨rfl, .inr (.input (x := tensor j) rfl (by revert hj; fin_cases j <;> decide) fun _ => s'.tile_within hn hh low)⟩
        · cases hb; exact .inr ⟨rfl, .inl ⟨rfl, calm_shared ho⟩⟩
        · exact .inl ⟨rfl, rfl⟩
        · refine .inr ?_
          split at hb
          · simp at hb
          · rcases n' with _ | n' <;> simp at hb
            subst hb
            exact ⟨rfl, .inl ⟨rfl, calm_shared ho⟩⟩
      · simp [Walk.loaded, Walk.transferred] at hb
  · rcases ac with c | c | c | c
    · omega
    · omega
    · omega
    · rw [hb] at c; cases c.2

end Tree.Keeps

namespace Loader

/-- What is due for one tile. -/
def fillDue (x : Channel) (z : Nat) : List Beat := [.op (.wait (x.word true z) (z/x.depth)), .meet, .meet, .meet]
def drainDue (z : Nat) : List Beat :=
  [.op (.wait (Channel.query.word true z) (z/2)), .op (.wait (Channel.query.word true (z+1)) ((z+1)/2)),
   .op (.wait (Channel.key.word true z) (z/4)), .op (.wait (Channel.key.word true (z+1)) ((z+1)/4)), .op (.wait (Channel.key.word true (z+2)) ((z+2)/4)),
   .op (.wait (Channel.key.word true (z+3)) ((z+3)/4)),
   .op (.wait (Channel.value.word true z) (z/3)), .op (.wait (Channel.value.word true (z+1)) ((z+1)/3)), .op (.wait (Channel.value.word true (z+2)) ((z+2)/3))]

/-- What is due to warp 9. -/
def due (k : KLaunch) (c : Nat) : List Beat :=
  List.replicate 6 .meet ++ ((List.range (tasks k c)).flatMap (fun i => List.replicate 6 .meet ++ (List.range (chunks k c i)).flatMap fun j =>
    fillDue .key (prior k c i + j) ++ fillDue .query (prior k c i + j) ++ fillDue .value (prior k c i + j)) ++ drainDue (prior k c (tasks k c)))

theorem due_inner (k : KLaunch) (c : Nat) : Beat.inners none (due k c) :=
  (Beat.inners.all rfl).append ((Beat.inners.loop fun _ _ => (Beat.inners.all rfl).append (.loop fun _ _ => .all rfl)).append (.all rfl))

theorem keeps (h : Setup k d) (hw : wp t = 9) : (tree d t).Keeps t ⟨none, due k t.1, false, false⟩ := by
  refine .parameter (.seedMap h hw (.seedMap h hw (.seedMap h hw (.fenced (.parameter (.parameter (.loop (fun i hi q bs _ sub => .bounds (h.seq_lt t.1.isLt hi) ?_) ?_)))))))
  · rw [List.append_assoc]
    refine .renew (js := [0,1,2]) (by rw [hw]; decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (.loop (fun j _ q bs _ sub => ?_) sub)
    have fill {p : Piece} {l : Port} {a v z : Nat} {q : Tree} {bs : List Beat} (hv : v < 32) (sub : ∀ b, Tree.Keeps t ⟨none, bs, b, false⟩ q) :
        ∀ b, Tree.Keeps t ⟨none, fillDue l.x z ++ bs, b, false⟩ (fill t p l a (rowEnd k t.1 i) v j z q) := by
      intro b
      have copy {u : Nat} {q : Tree} {bs : List Beat} {b : Bool} (hu : u < 2) (sub : ∀ b, Tree.Keeps t ⟨none, bs, b, false⟩ q) :
          Tree.Keeps t ⟨none, .meet :: bs, b, false⟩ (Loader.copy t p l a (rowEnd k t.1 i) v j z u q) :=
        .whenElected (by interval_cases u <;> cases p <;> cases l <;> decide +kernel)
          (.loads h hv hu (by cases l <;> decide) hw (by cases l <;> simp [Port.x, Channel.word]) rfl (by interval_cases u <;> cases l <;> rfl) (h.start_le (h.seq_lt t.1.isLt hi)) (by unfold Port.dest Port.offset; cases l <;> simp only <;> omega) (sub _)) (sub _)
      have rest : ∀ {b}, Tree.Keeps t ⟨none, .meet :: .meet :: bs, b, false⟩ (acquire t l j (Loader.copy t p l a (rowEnd k t.1 i) v j z 0 (Loader.copy t p l a (rowEnd k t.1 i) v j z 1 q))) := by
        intro b
        have := copy (b := b) (u := 0) (by decide) fun _ => copy (u := 1) (by decide) sub
        unfold acquire
        split
        · exact .fenced this
        · exact this
      refine .waits (.whenElected (by cases p <;> cases l <;> decide +kernel) (.arrives ?_ (fun _ => rfl) (fun lt => absurd hw (by omega)) rest) rest)
      unfold Protocol.signal
      rw [ite_eq_right (by cases l <;> simp [hw, Port.x, Channel.word]), ite_eq_right (by omega)]
    rw [List.append_assoc, List.append_assoc]
    exact fill (l := .key) (head_lt ..) (fill (l := .query) (head_lt ..) (fill (l := .value) (head_lt ..) fun _ => sub.more (by simp) id)) _
  · exact .waits (.waits (.waits (.waits (.waits (.waits (.waits (.waits (.waits (.quit rfl)))))))))

end Loader
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Loader.keeps
