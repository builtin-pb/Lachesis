import Kernels.GatedDelta.NumWarp
import Kernels.GatedDelta.NumBody

/-! # Every store stands at its own line

Between two cues that a thread meets, its stores are as many as the script's, and in their order. So the item of a store
stands at the cue of its line, and what is done between two stores stands between their cues. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k}

/-- Two increasing lists, one in the other and as long, are one. -/
theorem same_list {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) (sub : A ⊆ B) (len : A.length = B.length) : A = B :=
  ((List.Nodup.subperm (hA.imp fun h => Nat.ne_of_lt h) sub) |>.perm_of_length_le len.ge).eq_of_pairwise (fun _ _ _ _ h h' => absurd h (Nat.lt_asymm h')) hA hB

/-- The operations that may write a buffer. -/
def Op.stores : Op → Bool
  | .st .. | .stm .. | .tcSt .. | .gst .. | .regs | .alloc | .relinquish | .dealloc => true
  | _ => false

def Code.store : Code → Option Nat
  | .op pc o => if o.stores then some pc else none
  | _ => none

/-- A cue that says what is written. -/
def Cue.puts (c : Cue) : Bool := decide (c.sync = .none) && c.uses.any (·.write)

namespace Scene

theorem Does.light {a pc : Nat} {o : Op} {G : Nat → Nat} {x : Tree.Item} (S : σ.Does t a pc o G x) (ho : o.stores = false) (tick : x.act.tick = none) :
    ∀ τ ∈ x.recd.touches, τ.write = true → ∀ l ∈ τ.fp, ¬Data l := by
  have e := S.eff
  have g := S.good.1
  have tk := S.act ▸ tick
  have own {α : Type} {f : α → Access Loc Empty .thread} {xs : List α} (h : ∀ x ∈ xs, (f x).op.writes = false) : ∀ τ ∈ Rec.touches ⟨[xs.map fun a => .acc (f a)],[]⟩, τ.write = true → ∀ l ∈ τ.fp, ¬Data l := by
    intro τ hτ w
    rw [Rec.touches_own] at hτ
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hτ
    rw [h y hy] at w; cases w
  have off {r : Rec} (h : ∀ τ ∈ r.touches, τ.Off) : ∀ τ ∈ r.touches, τ.write = true → ∀ l ∈ τ.fp, ¬Data l := fun τ hτ _ l hl hd => h τ hτ l hl hd.seen
  cases o <;> first | cases ho | skip
  case wait => cases tk
  case arrive => cases tk
  case ld => rw [show x.recd = _ from e]; exact own fun _ _ => rfl
  case gld => rw [show x.recd = _ from e]; exact own fun _ _ => rfl
  case fixed => rw [show x.recd = _ from e]; exact own fun _ _ => rfl
  case fence => rw [show x.recd = _ from e]; simp [Rec.touches]
  case bar => 
    rw [show x.recd = _ from e] at g ⊢
    rw [(meetRecord_good g).2,Rec.touches_append]
    intro τ hτ
    rcases List.mem_append.mp hτ with h | h
    · exact off met_off τ h
    · simp [Rec.touches,barEvs] at h
      rcases h with rfl | rfl <;> (intro _ l hl hd; obtain rfl := List.mem_singleton.mp hl; exact hd)
  case barWarp => rw [show x.recd = _ from e] at g ⊢; rw [(meetRecord_good g).2,List.append_nil]; exact off met_off
  case tcWait =>
    rw [show x.recd = _ from e] at g ⊢
    rw [(meetRecord_good g).2,Rec.touches_append]
    intro τ hτ
    rcases List.mem_append.mp hτ with h | h
    · exact off met_off τ h
    · simp [Rec.touches] at h
  case tcLd =>
    rw [started e g,Rec.touches_unit]
    intro τ hτ
    rcases List.mem_append.mp hτ with h | h
    · exact off met_off τ h
    · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h
      intro w; cases w
  case ldm =>
    rw [show x.recd = _ from e] at g ⊢
    rw [(meetRecord_good g).2,Rec.touches_append]
    intro τ hτ
    rcases List.mem_append.mp hτ with h | h
    · exact off met_off τ h
    · simp [Rec.touches] at h
      obtain ⟨_,_,_,_,_,rfl⟩ := h
      intro w; cases w
  case dot => rw [show x.recd = _ from e] at g ⊢; rw [(meetRecord_good g).2,List.append_nil]; exact off met_off
  case shfl => rw [show x.recd = _ from e] at g ⊢; rw [(meetRecord_good g).2,List.append_nil]; exact off met_off

/-- The item stands at the cue `c` of the chunk, which is its own. -/
structure Stands (σ : Scene H) (t : Thread k) (a i n : Nat) (c : Cue) : Prop where
  cue : (σ.lines t)[σ.spot t a]? = some (i,n,c)
  tight : ¬Line.Loose (i,n,c)
  busy : ∃ x, (σ.tags t)[a]? = some (some x) ∧ ¬Idle x

theorem Stands.next {a i n : Nat} {c : Cue} (h : σ.Stands t a i n c) : σ.spot t a < σ.spot t (a+1) := by
  obtain ⟨x,hx,no⟩ := h.busy
  exact ((σ.placed t).moves hx h.cue h.tight).resolve_left no

/-- What is done between two such stands between their cues. -/
theorem Stands.between {a a₀ a₁ i₀ i₁ n : Nat} {c₀ c₁ : Cue} (h₀ : σ.Stands t a₀ i₀ n c₀) (h₁ : σ.Stands t a₁ i₁ n c₁) (l₀ : a₀ < a) (l₁ : a < a₁) : σ.During t a n (c₀.pos+1) (c₁.pos-1) := by
  intro s hs busy
  have m := (σ.placed t).mono
  have A := σ.index h₀.cue hs (h₀.next.trans_le (m l₀))
  have B := σ.index hs h₁.cue (by
    rcases Nat.lt_or_eq_of_le (m l₁.le) with h | h
    · exact h
    · rw [h] at hs
      cases h₁.cue.symm.trans hs
      obtain ⟨x,hx,no⟩ := busy
      have := ((σ.placed t).moves hx (by rw [h]; exact h₁.cue) h₁.tight).resolve_left no
      have := m (show a+1 ≤ a₁ by omega)
      omega)
  unfold Before at A B
  dsimp only at A B
  omega

/-- The stores between two cues that a list of actions meets stand at the cues of their lines. -/
theorem Body.places {m i n : Nat} {as : List Code} {F G : Nat → Nat} {at_ : Nat → Nat} (B : σ.Body t m as F G at_) (up : rising (as.map Code.mark) = true) {q₀ q₁ pc₀ pc₁ : Nat} {o₀ o₁ : Op} {c₀ c₁ : Cue}
    (h₀ : as[q₀]? = some (.op pc₀ o₀)) (h₁ : as[q₁]? = some (.op pc₁ o₁)) (S₀ : σ.Stands t (at_ q₀) i n c₀) (S₁ : σ.Stands t (at_ q₁) i n c₁)
    {E : List Cue} (hE : ∀ c ∈ E, (i,n,c) ∈ σ.lines t) (sE : (E.map Cue.pos).Pairwise (· < ·)) (rE : ∀ c ∈ E, c.puts = true ∧ c₀.pos < c.pos ∧ c.pos < c₁.pos)
    (full : ∀ c ∈ E, ∀ u ∈ c.uses, u.write = true → ∃ l, u.Cells t n l ∧ Data l)
    (same : (as.filterMap Code.store).filter (fun p => Nat.blt pc₀ p && Nat.blt p pc₁) = E.map Cue.pos) : ∀ c ∈ E, ∃ q o, as[q]? = some (.op c.pos o) ∧ σ.Stands t (at_ q) i n c := by
  have P := rising_get up
  have order {q q' pc pc' : Nat} {o o' : Op} (h : as[q]? = some (.op pc o)) (h' : as[q']? = some (.op pc' o')) : q < q' ↔ pc < pc' := ⟨line_up up h h',line_lt up h h'⟩
  -- the action at each of the script's stores
  have one : ∀ c ∈ E, ∃ q pc o, as[q]? = some (.op pc o) ∧ o.stores = true ∧ pc₀ < pc ∧ pc < pc₁ ∧ σ.Stands t (at_ q) i n c := by
    intro c hc
    obtain ⟨put,g₀,g₁⟩ := rE c hc
    simp only [Cue.puts,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at put
    obtain ⟨none_,u,hu,w⟩ := put
    obtain ⟨r,hr⟩ := List.mem_iff_getElem?.mp (hE c hc)
    have r₀ := σ.index_lt S₀.cue hr (.inr ⟨rfl,g₀⟩)
    have r₁ := σ.index_lt hr S₁.cue (.inr ⟨rfl,g₁⟩)
    have tight : ¬Line.Loose (i,n,c) := fun h => by have := h.2 u hu; rw [w] at this; cases this
    obtain ⟨x₁,hx₁,-⟩ := S₁.busy
    have len := (List.getElem?_eq_some_iff.mp hx₁).1
    obtain ⟨a,x,_,hx,rfl,fit,-⟩ := (σ.placed t).full hr tight (r₁.trans_le ((σ.placed t).mono len.le))
    have a₀ : at_ q₀ < a := by by_contra g; have := (σ.placed t).mono (Nat.le_of_not_lt g); omega
    have a₁ : a < at_ q₁ := by by_contra g; have := (σ.placed t).mono (Nat.le_of_not_lt g); omega
    obtain ⟨l,hl,data⟩ := full c hc u hu w
    obtain ⟨τ,hτ,tw,tl⟩ := fit.uses.whole u hu w l hl
    have le : q₀ ≤ q₁ := by by_contra g; have := B.mono (Nat.le_of_not_le g); omega
    obtain ⟨q,-,qle,rfl⟩ := B.whole le (List.getElem?_eq_some_iff.mp h₁).1 a₀.le a₁.le hx
    have in_ : q < as.length := by have := (List.getElem?_eq_some_iff.mp h₁).1; omega
    have item := List.getElem?_eq_getElem in_
    generalize as[q] = a at item
    cases a with
    | run ps drop =>
      obtain ⟨x',hx',e⟩ := B.runs item
      obtain rfl := Option.some.inj (Option.some.inj (hx.symm.trans hx'))
      rw [e] at hτ; simp [Rec.touches] at hτ
    | op pc o =>
      obtain ⟨x',D,-⟩ := B.does item
      obtain rfl := Option.some.inj (Option.some.inj (hx.symm.trans D.tag))
      have tk : x.act.tick = none := by rw [fit.sync.1]; dsimp only; rw [none_]; rfl
      refine ⟨q,pc,o,item,?_,(order h₀ item).mp ?_,(order item h₁).mp ?_,hr,tight,x,hx,fun idle => idle.2 τ hτ l tl data.seen⟩
      · by_contra no
        exact D.light (by simpa using no) tk τ hτ tw l tl data
      · by_contra g; have := B.mono (Nat.le_of_not_lt g); omega
      · by_contra g; have := B.mono (Nat.le_of_not_lt g); omega
  choose! q pc o h1 h2 h3 h4 h5 using one
  have e : E.map pc = E.map Cue.pos := by
    rw [← same]
    refine same_list ?_ ?_ (fun p hp => ?_) (by rw [same]; simp)
    · rw [List.pairwise_map] at sE ⊢
      refine sE.imp_of_mem fun {a b} ha hb lt => (order (h1 a ha) (h1 b hb)).mp ?_
      have := σ.index_lt (h5 a ha).cue (h5 b hb).cue (.inr ⟨rfl,lt⟩)
      by_contra g
      have := (σ.placed t).mono (B.mono (Nat.le_of_not_lt g)); omega
    · refine List.Pairwise.filter _ ?_
      rw [List.pairwise_map] at P
      refine List.Pairwise.filterMap _ (fun a a' lt b hb b' hb' => ?_) P
      cases a <;> cases a' <;> simp [Code.store] at hb hb'
      rw [← hb.2,← hb'.2]; exact lt
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
      refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? (h1 c hc),by simp [Code.store,h2 c hc]⟩,by simp [h3 c hc,h4 c hc]⟩
  intro c hc
  have : pc c = c.pos := (List.map_inj_left.mp e) c hc
  exact ⟨q c,o c hc,this ▸ h1 c hc,h5 c hc⟩

end Scene
end Lachesis.GatedDelta
