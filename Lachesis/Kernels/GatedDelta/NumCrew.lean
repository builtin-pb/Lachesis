import Kernels.GatedDelta.NumBody
import Kernels.GatedDelta.NumTraceState
import Kernels.GatedDelta.NumWarp
import Kernels.GatedDelta.NumState

/-! # The state's 128 threads in a chunk -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H}
namespace State

/-- The lines that a thread's chunk has, with their meetings, `lead` being whether it is its warp's first. -/
def marks (lead : Bool) : List (Nat × Nat) := (chunk (if lead then 0 else 1) 0 0).map Code.mark

theorem marks_eq (p i n : Nat) : (chunk p i n).map Code.mark = marks (p%32 == 0) := by
  unfold marks
  by_cases e : p%32 = 0
  · rw [show (p%32 == 0) = true by simp [e]]
    simp only [chunk,returned,e,ite_true,Nat.zero_mod,List.map_append,List.map_cons,List.map_nil,Code.mark,Op.meets,enter,rounded,decays,values,residual,corrected,room,stored,Inverse.hold,Inverse.tell]
  · rw [show (p%32 == 0) = false by simp [e]]
    simp only [chunk,returned,e,ite_false,Bool.false_eq_true,show ¬(1%32 = 0) by decide,List.map_append,List.map_cons,List.map_nil,Code.mark,Op.meets,enter,rounded,decays,values,residual,corrected,room,stored,Inverse.hold,Inverse.tell]

theorem up (b : Bool) : rising (marks b) = true := by cases b <;> decide +kernel

/-- Pairs of lines at which a chunk waits or tells. -/
def windows : List (Nat × Nat) := [(2447,2936),(2456,2727),(2727,2862),(2940,2959),(2959,3028),(3028,3161),(3162,3297),(3298,3421),(3421,3582),(3593,3737)]

theorem of_part {p i n : Nat} {x : Code} (h : x ∈ enter p i n ∨ x ∈ rounded p i n ∨ x ∈ decays p i n ∨ x ∈ values p i n ∨ x ∈ residual p i n ∨ x ∈ corrected p i n ∨ x ∈ room p i n ∨ x ∈ stored p i n) : x ∈ chunk p i n := by
  unfold chunk
  simp only [List.mem_append]
  tauto

private theorem edge {t : Thread k} {i n p pc : Nat} (hs : seat t = p) (hw : 4 ≤ wp t ∧ wp t < 8) (x : Channel) (b : Bool) (u : Nat) :
    (∀ r F, ((Inverse.hold x b i n u r).action (env k d t) t pc F).tick = (Sync.wait x b 0 u).tick t i n) ∧ (∀ r F, ((Inverse.tell x b i n u p r).action (env k d t) t pc F).tick = (Sync.tell x b 0 u .row).tick t i n) ∧ ∀ r F, ((Inverse.tell x b i n u (128+p) r).action (env k d t) t pc F).tick = (Sync.tell x b 0 u .gate).tick t i n := by
  refine ⟨fun r F => rfl,fun r F => ?_,fun r F => ?_⟩
  change some (MbOp.arrive _ _ p) = some (MbOp.arrive _ _ (32*wp t + ln t - 128))
  rw [show 32*wp t + ln t - 128 = p by rw [← hs]; unfold seat wp ln; omega]
  · rfl
  change some (MbOp.arrive _ _ (128+p)) = some (MbOp.arrive _ _ (32*wp t + ln t))
  rw [show 32*wp t + ln t = 128+p by rw [← hs]; unfold seat wp ln at *; omega]
  rfl

/-- At a line of the windows the chunk waits or tells, and the script says so. -/
theorem edges (t : Thread k) (i n : Nat) (hw : 4 ≤ wp t ∧ wp t < 8) (lead : Bool) : ∀ pc ∈ windows.flatMap fun w => [w.1,w.2], ∃ o c, Code.op pc o ∈ chunk (seat t) i n ∧ c ∈ block lead ∧ c.pos = pc ∧ (∃ b, c.sync.tick t i n = some b) ∧
    ∀ F, (o.action (env k d t) t pc F).tick = c.sync.tick t i n := by
  have go {pc : Nat} {o : Op} {c : Cue} {x : Channel} {b : Bool} {u r : Nat} (h : Code.op pc o ∈ chunk (seat t) i n) (hc : c ∈ block lead) (hp : c.pos = pc)
      (e : o = Inverse.hold x b i n u r ∧ c.sync = .wait x b 0 u ∨ o = Inverse.tell x b i n u (seat t) r ∧ c.sync = .tell x b 0 u .row ∨ o = Inverse.tell x b i n u (128+seat t) r ∧ c.sync = .tell x b 0 u .gate) :
      ∃ o c, Code.op pc o ∈ chunk (seat t) i n ∧ c ∈ block lead ∧ c.pos = pc ∧ (∃ b, c.sync.tick t i n = some b) ∧ ∀ F, (o.action (env k d t) t pc F).tick = c.sync.tick t i n := by
    refine ⟨o,c,h,hc,hp,?_,?_⟩
    · rcases e with ⟨-,e⟩ | ⟨-,e⟩ | ⟨-,e⟩ <;> rw [e] <;> exact ⟨_,rfl⟩
    · rcases e with ⟨e,e'⟩ | ⟨e,e'⟩ | ⟨e,e'⟩ <;> rw [e,e']
      · exact (edge (pc := pc) rfl hw x b u).1 r
      · exact (edge (pc := pc) rfl hw x b u).2.1 r
      · exact (edge (pc := pc) rfl hw x b u).2.2 r
  simp only [windows,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨
    go (o := Inverse.hold .gate false i n 0 2640) (c := Cue.w 2447 .gate false 0 0) (x := .gate) (b := false) (u := 0) (r := 2640) (of_part (.inl (Code.at_mem rfl))) (by cases lead <;> decide) rfl (.inl ⟨rfl,rfl⟩),
    go (o := Inverse.tell .gate true i n 0 (128+seat t) 3413) (c := Cue.g 2936 .gate true 0 0 .gate) (x := .gate) (b := true) (u := 0) (r := 3413) (of_part (.inr (.inr (.inl (Code.at_mem rfl))))) (by cases lead <;> decide) rfl (.inr (.inr ⟨rfl,rfl⟩)),
    go (o := Inverse.hold .state false i n 0 2647) (c := Cue.w 2456 .state false 0 0) (x := .state) (b := false) (u := 0) (r := 2647) (of_part (.inr (.inl (Code.at_mem rfl)))) (by cases lead <;> decide) rfl (.inl ⟨rfl,rfl⟩),
    go (o := Inverse.tell .rounded false i n 0 (seat t) 3129) (c := Cue.g 2727 .rounded false 0 0 .row) (x := .rounded) (b := false) (u := 0) (r := 3129) (of_part (.inr (.inl (Code.at_mem rfl)))) (by cases lead <;> decide) rfl (.inr (.inl ⟨rfl,rfl⟩)),
    go (o := Inverse.tell .rounded false i n 0 (seat t) 3129) (c := Cue.g 2727 .rounded false 0 0 .row) (x := .rounded) (b := false) (u := 0) (r := 3129) (of_part (.inr (.inl (Code.at_mem rfl)))) (by cases lead <;> decide) rfl (.inr (.inl ⟨rfl,rfl⟩)),
    go (o := Inverse.tell .state true i n 0 (seat t) 3323) (c := Cue.g 2862 .state true 0 0 .row) (x := .state) (b := true) (u := 0) (r := 3323) (of_part (.inr (.inl (Code.at_mem rfl)))) (by cases lead <;> decide) rfl (.inr (.inl ⟨rfl,rfl⟩)),
    go (o := Inverse.hold .value false i n 0 3417) (c := Cue.w 2940 .value false 0 0) (x := .value) (b := false) (u := 0) (r := 3417) (of_part (.inr (.inr (.inr (.inl (Code.at_mem rfl)))))) (by cases lead <;> decide) rfl (.inl ⟨rfl,rfl⟩),
    go (o := Inverse.hold .ks false i n 0 3458) (c := Cue.w 2959 .ks false 0 0) (x := .ks) (b := false) (u := 0) (r := 3458) (of_part (.inr (.inr (.inr (.inr (.inl (Code.at_mem rfl))))))) (by cases lead <;> decide) rfl (.inl ⟨rfl,rfl⟩),
    go (o := Inverse.hold .ks false i n 0 3458) (c := Cue.w 2959 .ks false 0 0) (x := .ks) (b := false) (u := 0) (r := 3458) (of_part (.inr (.inr (.inr (.inr (.inl (Code.at_mem rfl))))))) (by cases lead <;> decide) rfl (.inl ⟨rfl,rfl⟩),
    go (o := Inverse.tell .ks true i n 0 (seat t) 3587) (c := Cue.g 3028 .ks true 0 0 .row) (x := .ks) (b := true) (u := 0) (r := 3587) (of_part (.inr (.inr (.inr (.inr (.inl (Code.at_mem rfl))))))) (by cases lead <;> decide) rfl (.inr (.inl ⟨rfl,rfl⟩)),
    go (o := Inverse.tell .ks true i n 0 (seat t) 3587) (c := Cue.g 3028 .ks true 0 0 .row) (x := .ks) (b := true) (u := 0) (r := 3587) (of_part (.inr (.inr (.inr (.inr (.inl (Code.at_mem rfl))))))) (by cases lead <;> decide) rfl (.inr (.inl ⟨rfl,rfl⟩)),
    go (o := Inverse.tell .residual false i n 0 (seat t) 3764) (c := Cue.g 3161 .residual false 0 0 .row) (x := .residual) (b := false) (u := 0) (r := 3764) (of_part (.inr (.inr (.inr (.inr (.inl (Code.at_mem rfl))))))) (by cases lead <;> decide) rfl (.inr (.inl ⟨rfl,rfl⟩)),
    go (o := Inverse.hold .qs false i n 0 3765) (c := Cue.w 3162 .qs false 0 0) (x := .qs) (b := false) (u := 0) (r := 3765) (of_part (.inr (.inr (.inr (.inr (.inl (Code.at_mem rfl))))))) (by cases lead <;> decide) rfl (.inl ⟨rfl,rfl⟩),
    go (o := Inverse.tell .qs true i n 0 (seat t) 3990) (c := Cue.g 3297 .qs true 0 0 .row) (x := .qs) (b := true) (u := 0) (r := 3990) (of_part (.inr (.inr (.inr (.inr (.inl (Code.at_mem rfl))))))) (by cases lead <;> decide) rfl (.inr (.inl ⟨rfl,rfl⟩)),
    go (o := Inverse.hold .ks false i n 1 3991) (c := Cue.w 3298 .ks false 0 1) (x := .ks) (b := false) (u := 1) (r := 3991) (of_part (.inr (.inr (.inr (.inr (.inl (Code.at_mem rfl))))))) (by cases lead <;> decide) rfl (.inl ⟨rfl,rfl⟩),
    go (o := Inverse.tell .ks true i n 1 (seat t) 4203) (c := Cue.g 3421 .ks true 0 1 .row) (x := .ks) (b := true) (u := 1) (r := 4203) (of_part (.inr (.inr (.inr (.inr (.inr (.inl (Code.at_mem rfl)))))))) (by cases lead <;> decide) rfl (.inr (.inl ⟨rfl,rfl⟩)),
    go (o := Inverse.tell .ks true i n 1 (seat t) 4203) (c := Cue.g 3421 .ks true 0 1 .row) (x := .ks) (b := true) (u := 1) (r := 4203) (of_part (.inr (.inr (.inr (.inr (.inr (.inl (Code.at_mem rfl)))))))) (by cases lead <;> decide) rfl (.inr (.inl ⟨rfl,rfl⟩)),
    go (o := Inverse.tell .correction false i n 0 (seat t) 4422) (c := Cue.g 3582 .correction false 0 0 .row) (x := .correction) (b := false) (u := 0) (r := 4422) (of_part (.inr (.inr (.inr (.inr (.inr (.inl (Code.at_mem rfl)))))))) (by cases lead <;> decide) rfl (.inr (.inl ⟨rfl,rfl⟩)),
    go (o := Inverse.hold .qs false i n 1 4431) (c := Cue.w 3593 .qs false 0 1) (x := .qs) (b := false) (u := 1) (r := 4431) (of_part (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((Code.at_mem rfl)))))))))) (by cases lead <;> decide) rfl (.inl ⟨rfl,rfl⟩),
    go (o := Inverse.tell .qs true i n 1 (seat t) 4675) (c := Cue.g 3737 .qs true 0 1 .row) (x := .qs) (b := true) (u := 1) (r := 4675) (of_part (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((Code.at_mem rfl)))))))))) (by cases lead <;> decide) rfl (.inr (.inl ⟨rfl,rfl⟩))⟩

/-- The 128 threads of the state in the chunk `n` of the block `c`, with what their registers held in the end. -/
def Crew (σ : Scene H) (c : Fin k.nctas) (i n : Nat) (M : Nat → Nat) (F : Nat → Nat → Nat) : Prop :=
  ∀ p < 128, ∃ (t : Thread k) (lead : Bool) (F₀ at_ : Nat → Nat), t.1 = c ∧ t.2.val = 128+p ∧ σ.Body t (M (p/32)) (chunk p i n) F₀ (F p) at_ ∧ (∀ c ∈ block lead, (i,n,c) ∈ σ.lines t) ∧ F₀ 2354 = factor k

theorem Crew.act {c : Fin k.nctas} {i n : Nat} {M : Nat → Nat} {F : Nat → Nat → Nat} (C : Crew σ c i n M F) {p pc : Nat} (hp : p < 128) {o : Op} (h : Code.op pc o ∈ chunk p i n) (w : Nat × Nat) (hw : w ∈ windows)
    (l₀ : w.1 ≤ pc) (l₁ : pc ≤ w.2) : ∃ (t : Thread k) (a : Nat) (x : Tree.Item), t.1 = c ∧ t.2.val = 128+p ∧ σ.Does t a pc o (F p) x ∧ σ.During t a n w.1 w.2 ∧ x.m = M (p/32) + ahead_ pc (marks (p%32 == 0)) := by
  obtain ⟨t,lead,F₀,at_,hc,ht,B,L,-⟩ := C p hp
  have w4 : 4 ≤ wp t ∧ wp t < 8 := by unfold wp; omega
  have e : seat t = p := by unfold seat; omega
  obtain ⟨o₀,c₀,m₀,k₀,rfl',⟨b₀,s₀⟩,t₀⟩ := edges (d := d) t i n w4 lead w.1 (List.mem_flatMap.mpr ⟨w,hw,by simp⟩)
  obtain ⟨o₁,c₁,m₁,k₁,rfl'',⟨b₁,s₁⟩,t₁⟩ := edges (d := d) t i n w4 lead w.2 (List.mem_flatMap.mpr ⟨w,hw,by simp⟩)
  rw [e] at m₀ m₁
  obtain ⟨a,x,D,W,m⟩ := B.stands (by rw [marks_eq]; exact up _) h m₀ m₁ (L _ k₀) (L _ k₁) (fun F => (t₀ F).trans s₀) (fun F => (t₁ F).trans s₁) s₀ s₁ l₀ l₁
  rw [rfl',rfl''] at W
  rw [marks_eq] at m
  exact ⟨t,a,x,hc,ht,D,W,m⟩

end State
end Lachesis.GatedDelta
