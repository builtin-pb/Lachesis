import Proofs.Kit.Flow.Return

/-! # Recovering the operands from a matrix or staging port -/

namespace Lachesis.Flow

variable {L : Type} {e : Env Nat L} {v : State} {i : Instr Nat} {c : Effect} {ds : List Nat}

set_option maxHeartbeats 1000000 in
/-- Each claim below follows by inversion of the port, before executing the instruction. -/
theorem Matches.matrix (h : Matches e v i c ds) :
    match c.tag with
    | .mma o aT => ∃ d a b q en, i = .mma .f16 d o a aT b q [] none en ∧
        [d,a,b,q,en].mapM (v.val e) = some c.args
    | .tcLd n => ∃ a, i = .tcLd .s32x32b false ds a 0 0 ∧ ds.length = n ∧ [a].mapM (v.val e) = some c.args
    | .tcSt n => ∃ a xs, i = .tcSt .s32x32b false a 0 0 xs ∧ xs.length = n ∧
        [a].mapM (v.val e) = some c.args ∧ (xs.mapM (v.val e)).isSome
    | .loadBox => ∃ d s b xs, i = .cpBulk (.sp .shared) (.sp .global) d s (.tile [xs]) (some b) none false ∧
        (d::s::b::xs).mapM (v.val e) = some c.args
    | .storeBox => ∃ d s xs, i = .cpBulk (.sp .global) (.sp .shared) d s (.tile [xs]) none none false ∧
        (d::s::xs).mapM (v.val e) = some c.args
    | .store sp k n => ∃ a xs, i = .st .weak (.sp sp) k a xs ∧ xs.length = n ∧
        [a].mapM (v.val e) = some c.args ∧ (xs.mapM (v.val e)).isSome
    | .barWarp => i = .barWarp (.imm full)
    | .fence f => i = .fence f
    | .tcWait b => i = .tcWait b
    | .groupCommit b => i = .groupCommit b
    | .asyncWait a => i = .asyncWait a
    | _ => True := by
  obtain ⟨tag,args⟩ := c
  obtain ⟨xs,ys,h,ha,hd⟩ := h
  fun_cases port i <;> simp_all only [port,↓reduceIte,Option.some.injEq,Port.mk.injEq,reduceCtorEq]
  all_goals obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  all_goals first
    | exact True.intro
    | rfl
    | exact ⟨_,_,_,_,_,rfl,ha⟩
    | exact ⟨_,rfl,rfl,ha⟩
    | exact ⟨_,_,rfl,rfl,ha,hd⟩
    | exact ⟨_,_,_,_,rfl,ha⟩
    | exact ⟨_,_,_,rfl,ha⟩

def Yields (e : Env Nat L) (v : State) (P : StepOut L → Prop) : Prop :=
  (∃ r v', Valid e v r v') ∧ ∀ r v', Valid e v r v' → v'.fault = false → P r

theorem Seen.yields {P : StepOut L → Prop} (hf : v.fault = false) (hs : Seen e v (some c))
    (h : ∀ {i ds}, Matches e v i c ds →
      Can e v i ∧ ∀ {r v'}, Took e v i r v' → v'.fault = false → P r) :
    Yields e v P := by
  obtain ⟨i,ds,⟨g,hg,hon⟩,hm⟩ := hs
  have hr := h hm
  exact ⟨Can.valid hg hon hf hr.1,fun _ _ hv => hr.2 (took hg hon hf hv)⟩

theorem mapM_head {α β : Type} {x : α} {xs : List α} {y : β} {ys : List β} {f : α → Option β} :
    (x::xs).mapM f = some (y::ys) ↔ f x = some y ∧ xs.mapM f = some ys := by
  simp [List.mapM_cons,Option.bind_eq_some_iff]

theorem mapM_post {α β γ : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) (g : β → γ) :
    xs.mapM (fun x => (f x).map g) = some (ys.map g) := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    | cons y ys =>
      obtain ⟨hx,hy⟩ := mapM_head.mp h
      exact mapM_head.mpr ⟨by simp [hx],ih hy⟩

end Lachesis.Flow
