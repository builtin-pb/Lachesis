import Kernels.GatedDelta.JournalOfActs
import Kernels.GatedDelta.First
import Kernels.GatedDelta.Second

/-! # Warps 8 and 10 keep to what is due -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- The product's matrices in shared memory lie above the synchronization words, where the swizzle leaves them. -/
def Slice.high (x : Slice) : Bool := (x.fromTensor || Nat.ble 1024 x.left) && Nat.ble 1024 x.right

namespace Slice

theorem swizzle_high {L i : Nat} (lo : 2048 ≤ L) : 2048 ≤ (L ^^^ (16 * ((L / 128 + 8 - 0) % (128 / 16)))) + i := by
  have a : (L ^^^ (16 * ((L / 128 + 8 - 0) % (128 / 16)))) / 2^7 = L / 2^7 := by
    rw [Nat.xor_div_two_pow, show (16 * ((L / 128 + 8 - 0) % (128 / 16))) / 2^7 = 0 by omega, Nat.xor_zero]
  omega

theorem calm_panel {c o : Nat} {tr : Bool} (h : 1024 ≤ o) : ∀ l ∈ shCells c o tr, Calm false l := by
  intro l hl
  obtain ⟨r, -, hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨j, -, hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
  have : 2048 ≤ (desc tr o).address tr 2 r j + i := by
    cases tr <;> simp only [desc, Desc.address, adr, Bool.false_eq_true, ↓reduceIte, show ¬128 = 0 by decide] <;>
      apply swizzle_high <;> omega
  exact calm_sm (by omega)

theorem calm_record {x : Slice} (h : x.high = true) (c : Nat) (u : Told) (v : Pick) :
    (∀ e ∈ (x.record c u v).own.flatten, Mild t e) ∧ ∀ b ∈ (x.record c u v).unit.flatten, Quiet t b := by
  simp only [high, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  have dc : ∀ b, ∀ l ∈ x.dCells c, Calm b l := fun b l hl => by
    obtain ⟨_, -, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl
    trivial
  refine ⟨by simp [record, Mild], fun b hb => ?_⟩
  simp only [record, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, List.mem_singleton] at hb
  rcases hb with hb | rfl
  · obtain ⟨⟨⟨fp, op⟩, j⟩, hm, rfl⟩ := List.mem_map.1 hb
    have hm := List.fst_mem_of_mem_zipIdx hm
    simp only [reads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    refine ⟨rfl, .inl ⟨rfl, fun l hl => ?_⟩⟩
    rcases hm with (⟨rfl, -⟩ | ⟨rfl, -⟩) | hm
    · unfold aCells at hl
      split at hl
      · obtain ⟨_, _, _, _, rfl⟩ := mem_rectangle.1 hl; trivial
      · next e => exact calm_panel (h.1.resolve_left e) l hl
    · exact calm_panel h.2 l hl
    · split at hm
      · obtain ⟨rfl, -⟩ := by simpa using hm
        exact dc _ l hl
      · cases hm
  · exact ⟨rfl, .inl ⟨rfl, dc _⟩⟩

end Slice

def Act.waits : Act → Bool | .await .. => true | _ => false
/-- After it a `tcgen05` operation may start. -/
def Act.opens : Act → Bool | .fence .tcAfter => true | _ => false

/-- The waits of an act. -/
def Act.beats (i n : Nat) : Act → List Beat
  | .await x back j u => [.op (x.take back i (n+j) u)]
  | _ => []

def Step.beats (i n : Nat) (s : Step) : List Beat := (if s.vote.isSome then [.meet] else []) ++ s.act.beats i n

/-- Whether an act keeps off the mbarriers but for its own wait or update. A commit follows a meeting and a fence. -/
def Act.clear (b f : Bool) : Act → Bool
  | .commit .. => b && f
  | .product depth _ x => Nat.blt 0 depth && (List.range depth).all fun r => (x r).high
  | _ => true

/-- An elected lane does not wait: the waits are those of all lanes. -/
noncomputable def Step.clears : Bool → Bool → List Step → Bool
  | _, _, [] => true
  | b, f, ⟨none, a⟩ :: ss => a.clear b f && clears (b && !a.waits) (f || a.opens) ss
  | _, f, ⟨some pc, a⟩ :: ss => Site.matrices pc == 0 && !a.waits && a.clear true f && clears true f ss

namespace Tree.Keeps
variable {s : Due} {q : Tree} {bs : List Beat} {b f : Bool} {pc : Nat}

theorem product {c : Nat} {x : Slice} (h : x.high = true) (sub : Keeps t s q) : Keeps t s (Tree.product c x q) :=
  .quiet ⟨rfl, rfl, fun ⟨p, e, _⟩ => by rw [show _ = _ from e]; exact Slice.calm_record h c _ p⟩ fun _ _ => sub

/-- The update that a commit makes. -/
theorem commits {x : MbWord} {m p : Nat} (sig : Protocol.signal (wp t) x p = some 0) (hb : b = true) (big : 8 ≤ wp t) (sub : Keeps t ⟨none, bs, b, true⟩ q) :
    Keeps t ⟨none, bs, b, true⟩ (Tree.commit t.1 x m p q) :=
  .ask (.arrive ⟨rfl, rfl, fun ⟨_, e, _⟩ => by
    rw [sig]
    refine ⟨_, _, by rw [show _ = _ from e], fun _ => rfl, by rw [show _ = _ from e]; rfl, fun i n b hb => ?_⟩
    rw [show _ = _ from e] at hb
    rcases i with _ | i <;> rcases n with _ | n <;> simp at hb
    exact .inl ⟨rfl, rfl⟩⟩ (fun _ => hb) (fun lt => absurd big (by omega)) (.inl rfl)) fun _ _ _ => sub

theorem steps (hw : wp t = 8 ∨ wp t = 10) {i n : Nat} (sub : Keeps t ⟨none, bs, false, false⟩ q) : ∀ {ss : List Step} {b f : Bool}, Step.clears b f ss = true →
    Keeps t ⟨none, ss.flatMap (Step.beats i n) ++ bs, b, f⟩ (ss.foldr (Step.tree t i n) q)
  | [], _, _, _ => sub.more (by simp) (by simp)
  | ⟨v, a⟩ :: ss, b, f, h => by
    have act {b f : Bool} {bs : List Beat} {q : Tree} (h : a.clear b f = true) (nw : a.waits = false) (sub : Keeps t ⟨none, bs, b, f⟩ q) :
        Keeps t ⟨none, bs, b, f⟩ (a.tree t.1 i n q) := by
      cases a with
      | await => cases nw
      | commit =>
        simp only [Act.clear, Bool.and_eq_true] at h
        obtain ⟨rfl, rfl⟩ := h
        exact commits (by unfold Protocol.signal; rw [ite_eq_left (by omega)]) rfl (by omega) sub
      | fence => exact fenced sub
      | product depth j x =>
        simp only [Act.clear, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq] at h
        exact product (h.2 _ (Nat.mod_lt _ h.1)) sub
    rw [List.flatMap_cons, List.append_assoc, List.foldr_cons]
    cases v with
    | none =>
      simp only [Step.clears, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have ih := steps hw (i := i) (n := n) sub h2
      by_cases w : a.waits = true
      · cases a with
        | await => exact waits (ih.more (by simp [Act.waits]) (by simp [Act.opens]))
        | _ => cases w
      · have w := Bool.eq_false_iff.2 w
        by_cases g : a = .fence .tcAfter
        · subst g
          exact .ask .fence fun _ _ _ => ih.more (by simp +contextual) (by simp)
        · have e : a.opens = false := by
            cases a with
            | fence x => cases x <;> first | rfl | exact absurd rfl g
            | _ => rfl
          rw [w, e] at ih
          have : Step.beats i n ⟨none, a⟩ = [] := by cases a <;> first | rfl | cases w
          rw [this]
          exact act h1 w (by simpa using ih)
    | some pc =>
      simp only [Step.clears, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hm, w⟩, h1⟩, h2⟩ := h
      have ih := steps hw (i := i) (n := n) sub h2
      have : Step.beats i n ⟨some pc, a⟩ = [.meet] := by cases a <;> first | rfl | cases w
      rw [this]
      refine meet hm (by simp) fun _ _ => ?_
      split
      · exact act h1 w ih
      · exact ih

theorem await {c i n u : Nat} {x : Channel} {back : Bool} (e : c = t.1) (sub : Keeps t ⟨none, bs, false, f⟩ q) :
    Keeps t ⟨none, .op (x.take back i n u) :: bs, b, f⟩ (Tree.await c x back i n u q) := by subst e; exact waits sub

end Tree.Keeps

namespace First

/-- What is due to warp 8. -/
def due (k : KLaunch) (c : Nat) : List Beat :=
  .bar .alloc :: ((List.range (tasks k c)).flatMap (fun i => (List.range (chunks k c i / 2)).flatMap fun a => pair.flatMap (Step.beats i (prior k c i + 2*a))) ++
    [.meet, .op (Channel.take .kk true (tasks k c) (prior k c (tasks k c) + 1) 0)])

theorem pair_clear : Step.clears false false pair = true := by decide +kernel

theorem due_inner (k : KLaunch) (c : Nat) : ∃ bs, Beat.inners none bs ∧ due k c = .bar .alloc :: bs := by
  exact ⟨_, (Beat.inners.loop fun _ _ => .loop fun _ _ => .all rfl).append (.all rfl), rfl⟩

theorem keeps (h : Setup k d) (hw : wp t = 8) : (tree t).Keeps t ⟨none, due k t.1, false, false⟩ := by
  refine .parameter (.bar (by decide) (by decide +kernel) (.handle (by omega) ?_ (.parameter (.loop
    (fun _ hi _ _ _ sub => .bounds (h.seq_lt t.1.isLt hi) (.loop (fun _ _ _ _ _ sub => .steps (.inl hw) sub pair_clear) sub))
    (.shfl (by decide +kernel) (.await rfl (.quit rfl)))))))
  obtain ⟨bs, h1, h2⟩ := due_inner k t.1
  unfold due at h2
  rw [(List.cons.inj h2).2]
  exact fun hy => nomatch h1 _ hy

end First
namespace Second

/-- What is due to warp 10. -/
def due (k : KLaunch) (c : Nat) : List Beat :=
  let last := prior k c (tasks k c)
  .bar .alloc :: ((List.range (tasks k c)).flatMap (fun i => (List.range (chunks k c i)).flatMap fun a => (outputs ++ update).flatMap (Step.beats i (prior k c i + a))) ++
    [.meet, .op (Channel.take .ks true (tasks k c) last 0), .op (Channel.take .qs true (tasks k c) last 0), .op (Channel.take .state true (tasks k c) last 0)])

theorem steps_clear : Step.clears false false (outputs ++ update) = true := by decide +kernel

theorem due_inner (k : KLaunch) (c : Nat) : ∃ bs, Beat.inners none bs ∧ due k c = .bar .alloc :: bs := by
  exact ⟨_, (Beat.inners.loop fun _ _ => .loop fun _ _ => .all rfl).append (.all rfl), rfl⟩

theorem keeps (h : Setup k d) (hw : wp t = 10) : (tree t).Keeps t ⟨none, due k t.1, false, false⟩ := by
  refine .parameter (.bar (by decide) (by decide +kernel) (.handle (by omega) ?_ (.parameter (.loop
    (fun _ hi _ _ _ sub => .bounds (h.seq_lt t.1.isLt hi) (.loop (fun _ _ _ _ _ sub => .steps (.inr hw) sub steps_clear) sub))
    (.shfl (by decide +kernel) (.await rfl (.await rfl (.await rfl (.quit rfl)))))))))
  obtain ⟨bs, h1, h2⟩ := due_inner k t.1
  unfold due at h2
  rw [(List.cons.inj h2).2]
  exact fun hy => nomatch h1 _ hy

end Second
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.First.keeps
#print axioms Lachesis.GatedDelta.Second.keeps
