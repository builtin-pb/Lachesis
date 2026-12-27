import Kernels.GatedDelta.HeapWrites
import Kernels.GatedDelta.NumPath
import Kernels.GatedDelta.NumCrewTensor

/-! # The state that is saved is the state that the block has computed

A thread's row is read from Tensor Memory after the task's last chunk, and goes to its slot a pair of numbers at a time. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {i j m : Nat} {F G : Nat → Nat}

/-- In a complete run every thread comes to the end of its text. -/
theorem Scene.Books.all_over (K : σ.Books) (c : (k.prog d).Complete H.runs) : σ.Over := fun t => by
  have p := Tree.trace (K.halt t).path
  rw [K.over c t,K.tags t] at p
  exact ⟨_,p⟩

/-- An operation of a path, among the items of its thread. -/
theorem Ran.does {f : Nat → Nat} (hf : ∀ {q : Nat} {x : Tree.Item}, ((σ.tags t).filterMap id)[q]? = some x → (σ.tags t)[f q]? = some (some x)) {xs ys zs : List Tree.Item} {m m' : Nat} {as : List Code}
    (e : (σ.tags t).filterMap id = xs ++ (ys ++ zs)) (R : Ran (env k d t) t m F as ys m' G) {bad : List Nat} (ok : (settle bad (as.map Code.shape)).1 = true) {q pc : Nat} {o : Op} (hq : as[q]? = some (.op pc o)) :
    ∃ x, σ.Does t (f (xs.length+q)) pc o G x := by
  obtain ⟨x,F₁,h1,-,h3,h4,h5,h6,h7⟩ := R.acted ok hq
  refine ⟨x,hf ?_,h3,h4,h5,F₁,h6,h7⟩
  rw [e,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1

namespace State

theorem pack_lines : ∀ j < 4, ∀ m < 16, (line (takes j+1+(15-m))).2 = .alu (.pack 32) (paired j+15-m) [.reg (loaded j+2*m),.reg (loaded j+2*m+1)] := by
  intro j hj m hm; interval_cases j <;> interval_cases m <;> rfl

theorem empty_ok : ∀ j < 4, (settle [] ((empty j).map Code.shape)).1 = true := by intro j hj; interval_cases j <;> decide +kernel
theorem writes_ok {slot h p : Nat} : ∀ j < 4, (settle [] ((writes k slot h p j).map Code.shape)).1 = true := by
  intro j hj
  have : (writes k slot h p j).map Code.shape = (List.range 4).map fun i => { reads := [paired j+15-4*i,paired j+14-4*i,paired j+13-4*i,paired j+12-4*i], outs := [] } := by simp [writes,Code.shape,Op.reads,Op.outs]
  rw [this]; interval_cases j <;> decide +kernel
theorem emptied_ok {p i n : Nat} : (settle [3853,3854] ((emptied p i n).map Code.shape)).1 = true := by
  rw [show (emptied p i n).map Code.shape = (emptied 0 0 0).map Code.shape from rfl]; decide +kernel

theorem closing_ok : (spots .state .state (some .tcLd) ((0,32),0,128) 50 152 0 50 152 && quiet .state ((0,32),0,128) 50 152) = true := by decide +kernel

/-- **A quarter of the row** goes from Tensor Memory to its slot. -/
theorem quarter_saved (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hw : 4 ≤ wp t ∧ wp t < 8) (hj : j < 4) {n a₀ : Nat} {G₂ : Nat → Nat} {x₀ : Tree.Item} {pc : Nat}
    (W : σ.During t a₀ n 50 152) (load : σ.Does t a₀ pc (.tcLd .s32x32b 0 0 (32*j) (List.range' (loaded j) 32)) G x₀)
    (eqs : ∀ m < 16, eqAt G (takes j+1+(15-m))) (same : ∀ m < 16, G₂ (paired j+15-m) = G (paired j+15-m))
    (store : ∀ g < 4, ∃ a x, a₀ ≤ a ∧ σ.Does t a (3779+22*j+g) (.gst 8 (pairs k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) j g) [paired j+15-4*g,paired j+14-4*g,paired j+13-4*g,paired j+12-4*g]) G₂ x) (hm : m < 16) :
    ∃ a w v, a₀ ≤ a ∧ H.X.ev w = .own t (t,a) 0 (.acc ⟨word2 t i (16*j+m),.write .weak v⟩) ∧ ∀ S : Nat → Nat, (∀ m < 128, σ.Kept [.cell t.1 (seat t) m] (10000*n+50) (S m)) → ∀ a < 2, v/256^(4*a) % 256^4 = S (2*(16*j+m)+a) := by
  obtain ⟨hp,-,-,ht⟩ := seat_warp hw
  have ok := closing_ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨a,x,le,D⟩ := store (m/4) (by omega)
  have e : x.recd = _ := D.eff
  have my : m%4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨w,hw',-⟩ := σ.own_access D.tag (p := 0) (j := m%4) (A := ⟨word2 t i (16*j+m),.write .weak (G₂ (paired j+15-m) % 2^64)⟩) (by
    rw [e]
    have : paired j+15-m = [paired j+15-4*(m/4),paired j+14-4*(m/4),paired j+13-4*(m/4),paired j+12-4*(m/4)].getD (m%4) 0 := by
      generalize e : m%4 = y at my ⊢
      interval_cases y <;> simp only [List.getD_cons_zero,List.getD_cons_succ] <;> omega
    rw [this]
    have : word2 t i (16*j+m) = gl k (stateAt k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) (2*(4*(4*j+m/4)+m%4))) 8 := by unfold word2 seat; congr 3; omega
    rw [this]
    generalize m%4 = y at my ⊢
    interval_cases y <;> rfl) (.inl rfl)
  refine ⟨a,w,_,le,hw',fun S K => ?_⟩
  have number {u : Nat} (hu : u < 32) : G (loaded j+u) = S (32*j+u) ∧ S (32*j+u) < 2^32 := by
    have cell : tcCell t .s32x32b 0 0 (32*j) u = .cell t.1 (seat t) (32*j+u) := by rw [cell_of rfl ht hp (by decide),cell32]
    have T := load.tcLd List.nodup_range' (i := u) (by simpa using hu)
    have kept := K (32*j+u) (by omega)
    have lt := kept.1
    rw [Scene.span_cell] at lt
    rw [cell] at T
    have := T.kept hσ flow W (role_of ht hp) (j := 0) ok.1 (lies_at ⟨rfl,rfl⟩ hp (q := 32*j+u) (by change _ = 0 + _; omega) (by change _ < 128; omega) (by unfold Within; dsimp only; omega)) ok.2 (by decide) kept
    exact ⟨by simpa [List.getD_eq_getElem?_getD,hu] using this,lt⟩
  have eq := eqs m hm
  unfold eqAt at eq
  rw [pack_lines j hj m hm] at eq
  have eq := gives_apply (o := .pack _) rfl |>.mp eq
  have n₀ := number (u := 2*m) (by omega)
  have n₁ := number (u := 2*m+1) (by omega)
  obtain ⟨u₀,u₁⟩ := unpacked (G (loaded j+2*m)) (G (loaded j+2*m+1))
  rw [same m hm]
  have eq : G (paired j+15-m) = AluOp.apply (.pack 32) [G (loaded j+2*m),G (loaded j+2*m+1)] := eq
  rw [← eq] at u₀ u₁
  rw [show loaded j+2*m+1 = loaded j+(2*m+1) by omega,n₁.1,Nat.mod_eq_of_lt n₁.2] at u₁
  rw [n₀.1,Nat.mod_eq_of_lt n₀.2] at u₀
  generalize G (paired j+15-m) = v at u₀ u₁ ⊢
  intro a ha
  rw [show (2^64 : Nat) = 256^8 by decide]
  unfold Lachesis.bits at u₀ u₁
  interval_cases a
  · rw [show 2*(16*j+m)+0 = 32*j+2*m by omega,← u₀]; omega
  · rw [show 2*(16*j+m)+1 = 32*j+(2*m+1) by omega,← u₁]; omega

theorem quarter_ran {f : Nat → Nat} (mf : Monotone f) (hf : ∀ {q : Nat} {x : Tree.Item}, ((σ.tags t).filterMap id)[q]? = some x → (σ.tags t)[f q]? = some (some x)) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hw : 4 ≤ wp t ∧ wp t < 8) (hj : j < 4)
    {n M M₁ M₂ : Nat} {F₂ G₂ : Nat → Nat} {xs ys zs rest : List Tree.Item} (e : (σ.tags t).filterMap id = xs ++ (ys ++ (zs ++ rest)))
    (R : Ran (env k d t) t M F (empty j) ys M₁ G) (R' : Ran (env k d t) t M₁ F₂ (writes k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) j) zs M₂ G₂) (same : ∀ m < 16, F₂ (paired j+15-m) = G (paired j+15-m))
    (W : σ.During t (f xs.length) n 50 152) (hm : m < 16) :
    ∃ a w v, f xs.length ≤ a ∧ H.X.ev w = .own t (t,a) 0 (.acc ⟨word2 t i (16*j+m),.write .weak v⟩) ∧ ∀ S : Nat → Nat, (∀ m < 128, σ.Kept [.cell t.1 (seat t) m] (10000*n+50) (S m)) → ∀ a < 2, v/256^(4*a) % 256^4 = S (2*(16*j+m)+a) := by
  obtain ⟨x,D⟩ := R.does hf e (empty_ok j hj) (q := 0) rfl
  refine quarter_saved hσ flow hw hj W D (fun m hm => R.steady (empty_ok j hj) _ ?_ (by simp)) (fun m hm => (R'.keeps (by simp [writes,Code.outs,Op.outs])).trans (same m hm)) (fun g hg => ?_) hm
  · simp only [empty,List.map_cons,List.map_nil,Code.shape,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_nil,List.mem_range'_1]; omega
  · obtain ⟨x,D⟩ := R'.does hf (xs := xs ++ ys) (e.trans (List.append_assoc ..).symm) (writes_ok j hj) (q := g) (pc := 3779+22*j+g) (by unfold writes; rw [List.getElem?_map,List.getElem?_range hg]; rfl)
    exact ⟨_,x,mf (by rw [List.length_append]; omega),D⟩

/-- **The row of the task goes to its slot as it is kept** after the last chunk, once the task has begun to close. -/
theorem row_saved (hσ : σ.lines = scriptOf) (flow : σ.Flow) (over : σ.Over) (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1) {q : Nat} (hq : q < 64) :
    ∃ a w v, (∃ r c, (σ.lines t)[r]? = some (i,prior k t.1 i + chunks k t.1 i,c) ∧ r ≤ σ.spot t a) ∧ H.X.ev w = .own t (t,a) 0 (.acc ⟨word2 t i q,.write .weak v⟩) ∧
      ∀ S : Nat → Nat, (∀ m < 128, σ.Kept [.cell t.1 (seat t) m] (10000*(prior k t.1 i + chunks k t.1 i)+50) (S m)) → ∀ a < 2, v/256^(4*a) % 256^4 = S (2*q+a) := by
  have hr : GatedDelta.role (wp t) = .state := role_of (seat_warp hw).2.2.2 (seat_warp hw).1
  obtain ⟨n',xs₁,xs₂,e,p⟩ := over.body t
  unfold bodyOf at p
  rw [hr] at p
  dsimp only at p
  obtain ⟨ys₁,ys₂,r,rfl,p'⟩ := (passes p hi).2.2
  clear p
  obtain ⟨f,mf,hf,-,-⟩ := places (σ.tags t)
  generalize hn : prior k t.1 i + chunks k t.1 i = n at p' ⊢
  have cue {c : Cue} (hc : c ∈ closing) : (i,n,c) ∈ σ.lines t := by rw [hσ,← hn]; exact (Piece.closing hr hi).lines hc
  obtain ⟨M,p⟩ : ∃ M, Tree.Trace M _ _ _ _ := ⟨_,p'⟩
  cases p with | @cons _ _ x₀ _ _ _ h₀ _ _ p =>
  obtain ⟨M',p₂⟩ : ∃ M, Tree.Trace M _ _ _ _ := ⟨_,p⟩
  clear p
  cases p₂ with | @cons _ _ x₁ _ _ _ _ _ _ p =>
  unfold Tree.saveRow at p
  dsimp only at p
  obtain ⟨z₁,_,_,_,rfl,R₁,p⟩ := p.ran
  obtain ⟨z₂,_,_,_,rfl,R₂,p⟩ := p.ran
  obtain ⟨z₃,_,_,_,rfl,R₃,p⟩ := p.ran
  obtain ⟨z₄,_,_,_,rfl,R₄,p⟩ := p.ran
  obtain ⟨z₅,_,_,_,rfl,R₅,p⟩ := p.ran
  obtain ⟨z₆,_,_,_,rfl,R₆,p⟩ := p.ran
  obtain ⟨z₇,_,_,_,rfl,R₇,p⟩ := p.ran
  obtain ⟨z₈,_,_,_,rfl,R₈,p⟩ := p.ran
  obtain ⟨z₉,_,_,_,rfl,R₉,-⟩ := p.ran
  -- the row is read between the wait for the state and its return
  obtain ⟨y,D⟩ := R₉.does hf (xs := xs₁++ys₁++[x₀,x₁]++z₁++z₂++z₃++z₄++z₅++z₆++z₇++z₈) (by rw [e]; simp; rfl) emptied_ok (q := 3) rfl
  obtain ⟨r₀,g₀⟩ := List.mem_iff_getElem?.mp (cue (c := .w 50 .state false 0 0) (by decide))
  have a₀ := σ.anchor (hf (q := (xs₁++ys₁).length) (x := x₀) (by rw [e,← List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl)) (by rw [h₀]; rfl) g₀ rfl
  have W {a : Nat} (l₀ : (xs₁++ys₁).length ≤ a) (l₁ : a ≤ (xs₁++ys₁++[x₀,x₁]++z₁++z₂++z₃++z₄++z₅++z₆++z₇++z₈).length) : σ.During t (f a) n 50 152 := by
    obtain ⟨r₁,g₁⟩ := List.mem_iff_getElem?.mp (cue (c := .g 152 .state true 0 0 .row) (by decide))
    have a₁ := σ.anchor D.tag (by rw [D.act]; rfl) g₁ (by
      change some (MbOp.arrive _ _ (32*wp t + ln t - 128)) = some (MbOp.arrive _ _ (seat t))
      rw [show 32*wp t + ln t - 128 = seat t by unfold seat wp ln; omega]; rfl)
    exact Scene.during (by rw [a₀]; exact g₀) (by rw [a₁]; exact g₁) (mf l₀) (mf (by omega))
  have done {j b : Nat} (h : ∀ m < 16, ∃ a w v, f b ≤ a ∧ H.X.ev w = .own t (t,a) 0 (.acc ⟨word2 t i (16*j+m),.write .weak v⟩) ∧
      ∀ S : Nat → Nat, (∀ m < 128, σ.Kept [.cell t.1 (seat t) m] (10000*n+50) (S m)) → ∀ a < 2, v/256^(4*a) % 256^4 = S (2*(16*j+m)+a)) (hj : q/16 = j) (hb : (xs₁++ys₁).length ≤ b) :
      ∃ a w v, (∃ r c, (σ.lines t)[r]? = some (i,n,c) ∧ r ≤ σ.spot t a) ∧ H.X.ev w = .own t (t,a) 0 (.acc ⟨word2 t i q,.write .weak v⟩) ∧
      ∀ S : Nat → Nat, (∀ m < 128, σ.Kept [.cell t.1 (seat t) m] (10000*n+50) (S m)) → ∀ a < 2, v/256^(4*a) % 256^4 = S (2*q+a) := by
    have := h (q%16) (Nat.mod_lt _ (by decide))
    rw [← hj,Nat.div_add_mod] at this
    obtain ⟨a,w,v,le,h⟩ := this
    exact ⟨a,w,v,⟨r₀,_,g₀,a₀ ▸ (σ.placed t).mono ((mf hb).trans le)⟩,h⟩
  have : q/16 = 0 ∨ q/16 = 1 ∨ q/16 = 2 ∨ q/16 = 3 := by omega
  rcases this with hj | hj | hj | hj
  · exact done (fun m hm => quarter_ran mf hf hσ flow hw (by decide) (xs := xs₁++ys₁++[x₀,x₁]) (by rw [e]; simp; rfl) R₁ R₂ (fun m hm => over_not (by unfold paired; simp; omega)) (W (by simp) (by simp)) hm) hj (by simp)
  · exact done (fun m hm => quarter_ran mf hf hσ flow hw (by decide) (xs := xs₁++ys₁++[x₀,x₁]++z₁++z₂) (by rw [e]; simp; rfl) R₃ R₄ (fun _ _ => rfl) (W (by simp) (by simp)) hm) hj (by simp)
  · exact done (fun m hm => quarter_ran mf hf hσ flow hw (by decide) (xs := xs₁++ys₁++[x₀,x₁]++z₁++z₂++z₃++z₄) (by rw [e]; simp; rfl) R₅ R₆ (fun _ _ => rfl) (W (by simp) (by simp)) hm) hj (by simp)
  · exact done (fun m hm => quarter_ran mf hf hσ flow hw (by decide) (xs := xs₁++ys₁++[x₀,x₁]++z₁++z₂++z₃++z₄++z₅++z₆) (by rw [e]; simp; rfl) R₇ R₈ (fun _ _ => rfl) (W (by simp) (by simp)) hm) hj (by simp)

end State
/-- **What is saved is the state that is kept** in Tensor Memory after the last chunk of the task. -/
theorem Scene.Books.saved_value (K : σ.Books) (hσ : σ.lines = scriptOf) (he : (k.prog d).Executes H.runs H.X) (c : (k.prog d).Complete H.runs) {b h : Nat} {S : Mat}
    (hS : ∀ (c : Fin k.nctas) (i : Nat), i < tasks k c → seqNo k c i = b → headNo k c i = h → ∀ e < 128, ∀ j < 128, σ.Kept [.cell c e j] (10000*(prior k c i + chunks k c i) + 50) (S e j)) : (K.writes hσ he c).SavedValue b h S := by
  rintro _ q w v ⟨t,i,D,hb,hh,rfl⟩ a ha
  obtain ⟨n,w',v',-,ev,h'⟩ := State.row_saved hσ (K.flow hσ) (K.all_over c) D.warp D.task D.pair
  obtain ⟨-,rfl⟩ := D.one K ⟨D.warp,D.task,D.pair,n,0,ev⟩
  exact h' _ (hS t.1 i D.task hb hh _ (State.seat_warp D.warp).1) a ha

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Books.saved_value
