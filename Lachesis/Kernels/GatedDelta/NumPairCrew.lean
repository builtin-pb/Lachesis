import Kernels.GatedDelta.NumPair
import Kernels.GatedDelta.ApartInverse

/-! # The crew of a pair of chunks, and where its accesses stand

Between the first wait of a pair and its last arrival every store stands at its own line. So each stands there at one time, and
each load between two of them. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i n : Nat} {M : Nat → Nat} {F : Nat → Nat → Nat}
namespace Inverse

/-- The 128 threads of warps 0 to 3 in the pair of chunks from `n`, with what their registers held in the end. -/
def Crew (σ : Scene H) (c : Fin k.nctas) (i n : Nat) (M : Nat → Nat) (F : Nat → Nat → Nat) : Prop := n%2 = 0 ∧
  ∀ p < 128, ∃ (t : Thread k) (F₀ at_ : Nat → Nat), t.1 = c ∧ t.2.val = p ∧ σ.Body t (M (p/32)) (pair p i n) F₀ (F p) at_ ∧ (∀ x ∈ block (p/64), (i,n,x) ∈ σ.lines t) ∧ F₀ 415 = factor k ∧ F₀ 334 = p%8

def stored : List Nat := [1095,1100,1145,1150,1231,1236,1281,1286,1413,1446,1475,1517,1604,1610,1744,1746,1748,1750,1886,1888,1890,1892,1941,1942,1984,1985,2037,2038,2080,2081]
def posts : List Nat := 562 :: 2086 :: stored
def writes (h : Nat) : List Cue := (block h).filter Cue.puts

set_option maxRecDepth 100000
theorem writes_ok : ((List.range 2).all fun h => (writes h).map Cue.pos == stored && (writes h).all fun c => c.uses.all fun u => decide (u.part = .own c.pos)) = true := by decide +kernel
theorem spans_ok : ((List.range 128).all fun p => stored.all fun pc => (layout.spans p pc).any fun r => Nat.blt 0 r.2) = true := by decide +kernel

theorem stores_mem (p i n : Nat) : ((pair p i n).filterMap Code.store).filter (fun x => Nat.blt 562 x && Nat.blt x 2086) = stored := by
  have e (l : List Code) : l.filterMap Code.store = (l.map Code.store).filterMap id := by rw [List.filterMap_map]; rfl
  have no : ((powers p 0).map Code.store).filterMap id = [] := by
    rw [← e,List.filterMap_eq_nil_iff]
    intro x hx
    unfold powers at hx
    rcases List.mem_append.mp hx with h | h
    · split at h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl
      · cases h
    · obtain ⟨_,-,h⟩ := List.mem_flatMap.mp h
      dsimp only at h
      generalize col p + _ + _ = z at h
      by_cases g : z ≤ row p
      · rw [ite_eq_left g] at h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl <;> rfl
      · rw [ite_eq_right g] at h
        obtain rfl := List.mem_singleton.mp h; rfl
  rw [e,pair_store,List.filterMap_append,List.filterMap_append,no,List.nil_append]
  decide +kernel

/-- At each of the posts the body stands at the cue of that line. -/
theorem Crew.post {t : Thread k} {p m : Nat} {F₀ G at_ : Nat → Nat} (even : n%2 = 0) (hp : p < 128) (ht : t.2.val = p) (B : σ.Body t m (pair p i n) F₀ G at_) (L : ∀ x ∈ block (p/64), (i,n,x) ∈ σ.lines t) :
    ∀ pc ∈ posts, ∃ q o c, (pair p i n)[q]? = some (.op pc o) ∧ c.pos = pc ∧ σ.Stands t (at_ q) i n c := by
  have up : rising ((pair p i n).map Code.mark) = true := by rw [marks_eq]; exact List.all_eq_true.mp up_ok p (List.mem_range.mpr hp)
  have h0 : Code.op 562 (hold .gate false i n 0 483) ∈ pair p i n := by unfold pair part1 gates; simp
  have h1 : Code.op 2086 (tell .weights false i (n+1) 0 p 2260) ∈ pair p i n := by unfold pair weighed; simp
  obtain ⟨q₀,e₀⟩ := List.mem_iff_getElem?.mp h0
  obtain ⟨q₁,e₁⟩ := List.mem_iff_getElem?.mp h1
  obtain ⟨x₀,D₀,-⟩ := B.does e₀
  obtain ⟨x₁,D₁,-⟩ := B.does e₁
  have hh : p/64 < 2 := by omega
  have in0 : ∀ h < 2, Cue.w 562 .gate false 0 0 ∈ block h ∧ Cue.g 2086 .weights false 1 0 .thread ∈ block h := by decide
  have S₀ := D₀.stands (L _ (in0 _ hh).1) rfl rfl
  have S₁ := D₁.stands (c := Cue.g 2086 .weights false 1 0 .thread) (b := _) (L _ (in0 _ hh).2) rfl (by
    change some (MbOp.arrive _ _ (32*wp t + ln t)) = some (MbOp.arrive _ _ p)
    rw [show 32*wp t + ln t = p by unfold wp ln; omega])
  have ok := List.all_eq_true.mp writes_ok (p/64) (List.mem_range.mpr hh)
  rw [Bool.and_eq_true] at ok
  have e := beq_iff_eq.mp ok.1
  have pl := B.places up e₀ e₁ S₀ S₁ (E := writes (p/64)) (fun c hc => L c (List.mem_filter.mp hc).1) (by rw [e]; decide) (fun c hc => ⟨(List.mem_filter.mp hc).2,by
      have : c.pos ∈ stored := e ▸ List.mem_map_of_mem hc
      revert this; generalize c.pos = z; revert z; decide⟩) (fun c hc u hu _ => by
      have own := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok.2 c hc) u hu)
      have A := laid (n := n) hp even c (List.mem_filter.mp hc).1 u hu own
      have s := List.all_eq_true.mp (List.all_eq_true.mp spans_ok p (List.mem_range.mpr hp)) c.pos (e ▸ List.mem_map_of_mem hc)
      obtain ⟨r,hr,pos⟩ := List.any_eq_true.mp s
      rw [Nat.blt_eq] at pos
      refine ⟨sm t.1 (u.start n + r.1 + 0),?_,rfl,?_⟩
      · unfold Use.Cells
        rw [own]
        exact ⟨(u.start n + r.1,r.2),by rw [ht,A.spans]; exact List.mem_map.mpr ⟨r,hr,rfl⟩,0,pos,rfl⟩
      · have : 1024 ≤ u.zone.base := by
          have := owns hh c (List.mem_filter.mp hc).1 u hu _ own
          rcases this.2.2 with h | h <;> rw [h.1] <;> decide
        unfold Use.start; omega) (by rw [stores_mem,e])
  intro pc hpc
  rcases List.mem_cons.mp hpc with rfl | hpc
  · exact ⟨_,_,_,e₀,rfl,S₀⟩
  rcases List.mem_cons.mp hpc with rfl | hpc
  · exact ⟨_,_,_,e₁,rfl,S₁⟩
  obtain ⟨c',hc,rfl⟩ := List.mem_map.mp (e ▸ hpc)
  obtain ⟨q,o,h,S⟩ := pl c' hc
  exact ⟨q,o,c',h,rfl,S⟩

/-- **What a thread does at a line** between two posts. -/
theorem Crew.act (C : Crew σ c i n M F) {p pc lo hi : Nat} (hp : p < 128) {o : Op} (h : Code.op pc o ∈ pair p i n) (h0 : lo ∈ posts) (h1 : hi ∈ posts) (l₀ : lo < pc) (l₁ : pc < hi) :
    ∃ (t : Thread k) (a : Nat) (x : Tree.Item), t.1 = c ∧ t.2.val = p ∧ σ.Does t a pc o (F p) x ∧ σ.During t a n (lo+1) (hi-1) ∧ x.m = M (p/32) + ahead_ pc (marks 0) := by
  obtain ⟨t,F₀,at_,hc,ht,B,L,-⟩ := C.2 p hp
  have up : rising ((pair p i n).map Code.mark) = true := by rw [marks_eq]; exact List.all_eq_true.mp up_ok p (List.mem_range.mpr hp)
  obtain ⟨q₀,o₀,c₀,e₀,rfl,S₀⟩ := Crew.post C.1 hp ht B L lo h0
  obtain ⟨q₁,o₁,c₁,e₁,rfl,S₁⟩ := Crew.post C.1 hp ht B L hi h1
  obtain ⟨q,e⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨x,D,m⟩ := B.does e
  rw [Scene.ahead_meets up e,marks_eq,ahead_eq] at m
  exact ⟨t,_,x,hc,ht,D,S₀.between S₁ (B.strict (Scene.line_lt up e₀ e l₀) (List.getElem?_eq_some_iff.mp e).1) (B.strict (Scene.line_lt up e e₁ l₁) (List.getElem?_eq_some_iff.mp e₁).1),m⟩

/-- A store stands at its line. -/
theorem Crew.put (C : Crew σ c i n M F) {p pc : Nat} (hp : p < 128) {o : Op} (h : Code.op pc o ∈ pair p i n) (h0 : pc ∈ posts) :
    ∃ (t : Thread k) (a : Nat) (x : Tree.Item), t.1 = c ∧ t.2.val = p ∧ σ.Does t a pc o (F p) x ∧ σ.During t a n pc pc ∧ x.m = M (p/32) + ahead_ pc (marks 0) := by
  obtain ⟨t,F₀,at_,hc,ht,B,L,-⟩ := C.2 p hp
  have up : rising ((pair p i n).map Code.mark) = true := by rw [marks_eq]; exact List.all_eq_true.mp up_ok p (List.mem_range.mpr hp)
  obtain ⟨q₀,o₀,c₀,e₀,rfl,S₀⟩ := Crew.post C.1 hp ht B L pc h0
  obtain ⟨q,e⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨x,D,m⟩ := B.does e
  rw [Scene.ahead_meets up e,marks_eq,ahead_eq] at m
  have : q = q₀ := by
    rcases lt_trichotomy q q₀ with g | g | g
    · have := Scene.line_up up e e₀ g; omega
    · exact g
    · have := Scene.line_up up e₀ e g; omega
  subst this
  exact ⟨t,_,x,hc,ht,D,S₀.at_,m⟩

end Inverse
end Lachesis.GatedDelta
