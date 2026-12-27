import Kernels.GatedDelta.JournalOfLoader
import Kernels.GatedDelta.Output

/-! # Warp 11 keeps to what is due -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Tree.Keeps
variable {s : Due} {q : Tree} {bs : List Beat} {b f : Bool} {pc : Nat}

theorem silent {effect : Nat → Told → Pick → Rec → Prop} {next : Told → Pick → Tree} (h : ∀ {m u p r}, effect m u p r → r = ⟨[], []⟩)
    (sub : ∀ u p, Keeps t s (next u p)) : Keeps t s (.ask { effect := effect } next) :=
  .quiet (Action.quiet_own fun _ _ _ r hr => by rw [h hr]; simp) sub

/-- A copy of half a tile of the output, from shared memory. -/
theorem sends (s' : Setup k d) (hw : wp t = 11) {i r u o : Nat} (hi : i < tasks k t.1) (hu : u < 2) (ho : 1024 ≤ o) (sub : Keeps t s q) :
    Keeps t s (.ask (Walk.storeBox k t.1 (rowEnd k t.1 i) (headNo k t.1 i) (start k (seqNo k t.1 i) + 64*r) u o) fun _ _ => q) := by
  have hn : rowEnd k t.1 i ≤ T k := s'.start_le (s'.seq_lt t.1.isLt hi)
  refine .quiet ⟨rfl, rfl, fun {_ x r'} D => ?_⟩ fun _ _ => sub
  obtain ⟨p, ⟨⟨-, rest, own, fails⟩, eff⟩, good⟩ := D
  have e := eff _ hn (good.elim (·.2) fun ⟨y, hy, _⟩ => by
    rw [own] at hy
    obtain ⟨st, hs, hy⟩ := List.mem_flatten.1 hy
    rcases List.mem_cons.1 hs with rfl | hs
    · simp at hy
    · rw [fails _ hs] at hy; simp at hy)
  rw [e]
  refine ⟨by simp [Walk.stored, Walk.transferred, Mild], fun b hb => ?_⟩
  simp only [Walk.stored, Walk.transferred, List.flatten_cons, List.flatten_nil, List.append_nil, Option.map_none, Option.toList_none, List.isEmpty_nil, ite_true,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨rfl, .inr (.box (q := 3) rfl (by simp [hw]) rfl)⟩
  · exact ⟨rfl, .inl ⟨rfl, calm_shared ho⟩⟩
  · refine ⟨rfl, .inr (.tile ⟨rfl, rfl⟩ hw hi hu rfl fun l hl => ?_)⟩
    obtain ⟨_, _, h⟩ := s'.tile_within (j := 3) hn (head_lt ..) hu hl
    exact ⟨_, h⟩

theorem exchange {arg : Nat} {j : Fin 32} {next : Told → Pick → Tree} (hm : Site.matrices pc = 0) (sub : ∀ u v, Keeps t ⟨none, bs, true, f⟩ (next u v)) :
    Keeps t ⟨none, .meet :: bs, b, f⟩ (.ask (Tree.exchange t pc arg j) next) := meet hm (by simp) sub

end Tree.Keeps

namespace Output

/-- What is due for a chunk that the warp prepares, and for one that it sends. -/
def fetchDue (i z : Nat) : List Beat :=
  List.replicate 11 .meet ++ [.op (Channel.take .gate true i z 0), .op (Channel.take .beta true i z 0)]

variable {q : Tree} {bs : List Beat} {pc i z : Nat}

theorem calm_word {w : Bool} {c o : Nat} (h : 1024 ≤ o) : ∀ l ∈ word c o, Calm w l := fun l hl => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl
  exact calm_sm (Nat.le_add_right_of_le h)

theorem fetch_keeps (hw : wp t = 11) {r last h : Nat} (hl : last ≤ T k) (hh : h < 32) (hp : ∀ p < 11, Site.matrices (pc+5*p) = 0) (sub : q.Keeps t ⟨none, bs, false, false⟩) {b : Bool} :
    (fetch t pc i z r last h q).Keeps t ⟨none, fetchDue i z ++ bs, b, false⟩ := by
  have scalar {s : Due} {r : Nat} {next : Nat → Tree} (sub : ∀ x, (next x).Keeps t s) : (scalar k .gate 0x3f800000 r last h next).Keeps t s := by
    unfold Output.scalar
    dsimp only
    split
    · exact .global .gate (by decide) (by omega) (by simp only [Arr.size]; omega) (sub _)
    · exact sub _
  have number {s : Due} {op : AluOp} {xs : List Nat} {next : Nat → Tree} (sub : ∀ v, (next v).Keeps t s) : (Tree.calc op xs next).Keeps t s := .silent (·.1) fun _ _ => sub _
  have approx {s : Due} {g : Float.Fn} {xs : List Nat} {next : Nat → Tree} (sub : ∀ v, (next v).Keeps t s) : (Tree.approx g xs next).Keeps t s := .silent (·.1) fun _ _ => sub _
  have store {s : Due} {o x : Nat} {q : Tree} (ho : 1024 ≤ o) (sub : q.Keeps t s) : (Tree.store 4 [word t.1 o] [x] q).Keeps t s :=
    .stores (fun fp m _ => by obtain rfl := List.mem_singleton.1 m; exact .inl ⟨rfl, calm_word ho⟩) sub
  have feed {s : Due} {o r : Nat} {q : Tree} (ho : 1024 ≤ o) (sub : q.Keeps t s) : (feed t o r last h q).Keeps t s := by
    refine .quiet ⟨rfl, rfl, fun {_ u r'} ⟨_, e, _⟩ => ?_⟩ fun _ _ => sub
    rw [show r' = _ from e]
    refine ⟨by simp [Mild], fun b hb => ?_⟩
    dsimp only at hb
    split at hb <;> simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    · rcases hb with rfl | rfl
      · exact ⟨rfl, .inr (.given .beta rfl (by decide) (by omega) (by simp only [Arr.size]; omega))⟩
      · exact ⟨rfl, .inl ⟨rfl, calm_word ho⟩⟩
    · subst hb; exact ⟨rfl, .inl ⟨rfl, calm_word ho⟩⟩
  have hop {b : Bool} {a p x : Nat} {bs : List Beat} {next : Nat → Tree} (ha : a < 11) (sub : ∀ x, (next x).Keeps t ⟨none, bs, true, false⟩) :
      (hop t (pc+5*a) p x next).Keeps t ⟨none, .meet :: bs, b, false⟩ := .exchange (hp a ha) fun _ _ => number fun _ => sub _
  have low {u l : Nat} : 1024 ≤ place 222208 z u l ∧ 1024 ≤ place 223488 z u l ∧ 1024 ≤ place 224768 z u l := by unfold place; omega
  have big {p : Prop} : wp t < 8 → p := fun lt => absurd hw (by omega)
  unfold fetch sums log
  refine scalar fun g => scalar fun g' => number fun _ => approx fun _ => number fun _ => approx fun _ => ?_
  simp only [scan, show List.range 5 = [0,1,2,3,4] from rfl, List.foldr]
  refine hop (a := 0) (by decide) fun _ => hop (a := 1) (by decide) fun _ => hop (a := 2) (by decide) fun _ => hop (a := 3) (by decide) fun _ => ?_
  refine hop (a := 4) (by decide) fun _ => hop (a := 5) (by decide) fun _ => hop (a := 6) (by decide) fun _ => hop (a := 7) (by decide) fun _ => ?_
  refine hop (a := 8) (by decide) fun _ => hop (a := 9) (by decide) fun _ => .exchange (hp 10 (by decide)) fun _ _ => number fun _ => approx fun _ => approx fun _ => ?_
  refine .waits (store low.1 (store low.1 (store low.2.1 (store low.2.1 (.arrives ?_ ?_ big (.waits (feed low.2.2 (feed low.2.2 (.ask (.arrive ⟨rfl, rfl, fun ⟨_, e, _⟩ => ?_⟩ ?_ big (.inl rfl)) fun _ _ _ => sub)))))))))
  · simp [Protocol.signal, hw, Channel.word]
  · simp [Protocol.across, hw, Channel.word]
  · rw [show Protocol.signal (wp t) (Channel.beta.word false z) (ln t) = some 0 by simp [Protocol.signal, Channel.word]]
    refine ⟨_, _, by rw [show _ = _ from e], fun c => absurd (show AsyncOp.cpArrive.tcgen05 = true from c) (by decide), by rw [show _ = _ from e]; rfl, fun i n b hb => ?_⟩
    rw [show _ = _ from e] at hb
    rcases i with _ | i <;> rcases n with _ | n <;> simp at hb
    exact .inl ⟨rfl, rfl⟩
  · simp [Protocol.across, hw, Channel.word]

theorem fetches_keeps (h : Setup k d) (hw : wp t = 11) {j : Nat} (hi : i < tasks k t.1) (sub : q.Keeps t ⟨none, bs, false, false⟩) {b : Bool} :
    (fetches t i j q).Keeps t ⟨none, fetchDue i (prior k t.1 i + j) ++ bs, b, false⟩ := by
  have hp : ∀ j < 5, ∀ p < 11, Site.matrices (site j+5*p) = 0 := by decide +kernel
  refine fetch_keeps hw (h.start_le (h.seq_lt t.1.isLt hi)) (head_lt ..) ?_ sub
  rcases Nat.lt_or_ge j 5 with lt | le
  · exact hp j lt
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' le; exact hp 4 (by decide)

/-- What is due to warp 11. -/
def due (k : KLaunch) (c : Nat) : List Beat :=
  let last := prior k c (tasks k c)
  .meet :: .meet :: ((List.range (tasks k c)).flatMap (fun i => .meet :: .meet :: (List.replicate 4 .meet ++
      ((List.range (min (chunks k c i) 4)).flatMap (fun j => fetchDue i (prior k c i + j)) ++
        (List.range (chunks k c i)).flatMap fun j => (if j+4 < chunks k c i then fetchDue i (prior k c i + (j+4)) else []) ++
          [.op (Channel.take .output false i (prior k c i + j) 0)]))) ++
    ((List.range 5).map (fun a => .op (Channel.take .gate true (tasks k c) (last+a) 0)) ++
      (List.range 5).map fun a => .op (Channel.take .beta true (tasks k c) (last+a) 0)))

theorem due_inner (k : KLaunch) (c : Nat) : Beat.inners none (due k c) := by
  have f {i z : Nat} : Beat.inners none (fetchDue i z) := .all rfl
  refine .cons rfl (.cons rfl ((Beat.inners.loop fun _ _ => .cons rfl (.cons rfl ((Beat.inners.all rfl).append
    ((Beat.inners.loop fun _ _ => f).append (.loop fun _ _ => .append ?_ (.all rfl)))))).append (.all rfl)))
  split
  · exact f
  · exact .all rfl

theorem keeps (h : Setup k d) (hw : wp t = 11) : (tree d t).Keeps t ⟨none, due k t.1, false, false⟩ := by
  refine .parameter (.seedMap h (by simp [hw]) (.fenced (.parameter (.parameter (.loop (fun i hi q bs _ sub => ?_) ?_)))))
  · simp only [List.cons_append, List.append_assoc]
    refine .bounds (h.seq_lt t.1.isLt hi) (.shfl (by decide +kernel) (.shfl (by decide +kernel) (.renew (js := [3]) (by simp [hw]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (.fenced ?_))))
    refine .loop (fun j _ q bs _ sub => fetches_keeps h hw hi sub) (.loop (fun j _ q bs _ sub => ?_) sub)
    have sub : Tree.Keeps t ⟨none, .op (Channel.take .output false i (prior k t.1 i + j) 0) :: bs, false, false⟩
        (send t i (prior k t.1 i + j) (start k (seqNo k t.1 i) + 64*j) (rowEnd k t.1 i) (headNo k t.1 i) q) :=
      .waits (.sends h hw hi (by decide) (by omega) (.sends h hw hi (by decide) (by omega) (.records (fun _ => by simp [Mild]) (.records (fun _ => by simp [Mild])
        (.arrives (by simp [Protocol.signal, hw, Channel.word]) (by simp [Protocol.across, hw, Channel.word]) (fun lt => absurd hw (by omega)) sub)))))
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    split
    · exact fetches_keeps h hw hi sub
    · exact sub
  · iterate 10 refine .waits ?_
    exact .quit rfl

end Output
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Output.keeps
