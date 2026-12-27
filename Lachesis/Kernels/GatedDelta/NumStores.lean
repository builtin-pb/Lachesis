import Kernels.GatedDelta.NumScan

/-! # Warp 11's lanes store the sums, their powers and the βs

A chunk is prepared at one place of its task: the first four of a task before the loop, the later ones each in the round
four before. What a lane puts in a stage therefore stays until the stage is read. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {m n i a : Nat}

theorem prior_once {c i i' a a' : Nat} (e : prior k c i + a = prior k c i' + a') (h : a < chunks k c i) (h' : a' < chunks k c i') : i = i' ∧ a = a' := by
  have up : Monotone (prior k c) := monotone_nat_of_le_succ fun i => Nat.le_add_right _ _
  have step (i : Nat) : prior k c (i+1) = prior k c i + chunks k c i := rfl
  rcases Nat.lt_trichotomy i i' with g | rfl | g
  · have := up (show i+1 ≤ i' from g); rw [step] at this; omega
  · omega
  · have := up (show i'+1 ≤ i from g); rw [step] at this; omega

namespace Output

/-- The preparation that takes the chunk `a` of a task: where its cues start, and how far ahead it is. -/
def turnOf (a : Nat) : Nat := min a 4

/-- As `quiet`, for a chunk that the preparation `b` takes. -/
def quietOf (b : Nat) (z : Zone) (R : (Nat × Nat) × Nat × Nat) (ρ ρ' : Nat) : Bool := roles.all fun r => (usesOf r z).all fun x =>
  !x.2.2.write || Nat.blt (rank z r x.2.1.pos) ρ || Nat.ble ρ' (rank z r x.2.1.pos) || apartB z x.2.2.room R || decide (r = .output) && !Nat.beq (x.2.1.pos/20) b

end Output

namespace Scene
open Output

theorem Kept.stillFor (hσ : σ.lines = scriptOf) {fp : List Loc} {v : Nat} {z : Zone} (hz : z ≠ .output) {c : Fin k.nctas} (hi : i < tasks k c) (ha : a < chunks k c i) {ρ ρ' : Nat} {R : (Nat × Nat) × Nat × Nat}
    (K : σ.Kept fp (10000*(prior k c i + a)+ρ) v) (lies : Lies z c (prior k c i + a) R fp) (q : Output.quietOf (turnOf a) z R ρ ρ' = true) (le : ρ' ≤ 10000) {T : Nat} (h1 : 10000*(prior k c i + a)+ρ ≤ T) (h2 : T ≤ 10000*(prior k c i + a)+ρ') : σ.Kept fp T v := by
  refine ⟨K.1,fun j l hj => (K.2 j l hj).stay h1 fun {y S} hy hw g1 g2 => ?_⟩
  obtain ⟨r,o,hl,hq,hr,ho⟩ := lies l (List.mem_of_getElem? hj)
  obtain ⟨t,i',n,B,b,u,r',o',U,p,hc,hal,rfl,lt,W,e',ho',hr'⟩ := hy.stands hσ
  obtain ⟨rfl,rfl,-,rfl,row⟩ := Zone.loc_same hr ho hr' ho' (hl.symm.trans e')
  have N' : n+u.j = prior k t.1 i + a := by omega
  have wr : u.write = true := by
    obtain ⟨_,_,_,_,-,T,N⟩ := U.spot
    exact N.2.2.2.1 (T.writes.mp hw)
  have := List.all_eq_true.mp (List.all_eq_true.mp q _ (mem_roles (role (wp t)))) _ (mem_usesOf p.mem hc U.use)
  unfold Within at W hq
  simp only [apartB,wr,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,decide_eq_true_eq] at this
  rcases this with ((h | h) | (⟨h3,h | h⟩ | h) | h) | ⟨h,h'⟩
  · omega
  · omega
  · have := row h3; omega
  · have := row h3; omega
  · omega
  · omega
  · rw [Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq] at h'
    refine h' ?_
    have cue {pos j : Nat} (hc : b ∈ fetchCues pos j) : u.j = j ∧ pos ≤ b.pos ∧ b.pos < pos+10 := by
      have hu := U.use
      simp only [fetchCues,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [entry] at hu <;> subst hu <;> exact ⟨rfl,by dsimp only; omega,by dsimp only; omega⟩
    unfold turnOf
    cases p with
    | early _ hi' ha' =>
      obtain ⟨e1,e2,e3⟩ := cue hc
      rw [e1] at N'
      obtain ⟨-,rfl⟩ := prior_once N' (by omega) ha
      omega
    | fetch _ hi' ha' =>
      obtain ⟨e1,e2,e3⟩ := cue hc
      rw [e1,Nat.add_assoc] at N'
      obtain ⟨-,rfl⟩ := prior_once N' ha' ha
      omega
    | send _ hi' ha' =>
      have hu := U.use
      simp only [sendCues,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [leaving] at hu <;> subst hu <;> exact absurd rfl hz
    | _ => first | (rename_i r0 _ _; exact absurd (r0.symm.trans h) (by decide)) | (rename_i r0 _; exact absurd (r0.symm.trans h) (by decide))

end Scene

namespace Output

/-- A row's number of the array `x`, or `pad` past the last row. -/
def numberAt (k : KLaunch) (x : Arr) (pad r last h : Nat) : Nat := if r < last then k.word (x.addr k + 4*(32*r + h)) else pad

theorem scalar_does {xs : List Tree.Item} (of_ : Of σ t xs) {x : Arr} {pad r last h : Nat} {f : Nat → Tree} (tr : Tree.Trace m (scalar k x pad r last h f) xs n .done) :
    ∃ ys, Of σ t ys ∧ Tree.Trace m (f (numberAt k x pad r last h)) ys n .done := by
  unfold scalar at tr
  unfold numberAt
  dsimp only at tr
  split at tr
  · next h =>
    obtain ⟨x,ys,rfl,-,-,-,-,p⟩ := Tree.Trace.head tr
    rw [ite_eq_left h]
    exact ⟨ys,of_.tail,p⟩
  · next h => rw [ite_eq_right h]; exact ⟨xs,of_,tr⟩

/-- What a copy of a β records. -/
def fed_ (k : KLaunch) (c o r last h : Nat) (u : Told) : Rec := ⟨[[.issue .cpAsync]],
    [if r < last then [⟨gl k (Arr.beta.addr k + 4*(32*r + h)) 4, .read .weak (.feed .src) (u.unit 0 0)⟩,
      ⟨word c o, .copy 0⟩] else [⟨word c o, .write .weak 0⟩]]⟩

/-- The items with which a lane fills a chunk's stages. -/
structure Fills (σ : Scene H) (t : Thread k) (i z r last h : Nat) (v : Nat → Nat) (at_ : Nat → Nat) : Prop where
  mono : Monotone at_
  gate : ∃ x, (σ.tags t)[at_ 0]? = some (some x) ∧ x.act.tick = some (Channel.gate.take true i z 0)
  store : ∀ s < 4, ∃ x, (σ.tags t)[at_ (s+1)]? = some (some x) ∧ x.recd = ⟨[[.acc ⟨word t.1 (place (222208+1280*(s/2)) z (s%2) (ln t)),.write .weak (v s % 2^32)⟩]],[]⟩
  gated : ∃ x, (σ.tags t)[at_ 5]? = some (some x) ∧ x.act.tick = some (Channel.gate.give false i z 0 (ln t))
  beta : ∃ x, (σ.tags t)[at_ 6]? = some (some x) ∧ x.act.tick = some (Channel.beta.take true i z 0)
  feed : ∀ s < 2, ∃ x, (σ.tags t)[at_ (s+7)]? = some (some x) ∧ x.recd = fed_ k t.1 (place 224768 z s (ln t)) (r+32*s) last h x.told
  fed : ∃ x, (σ.tags t)[at_ 9]? = some (some x) ∧ x.act.tick = some (Channel.beta.give false i z 0 (ln t))

/-- **A lane's preparation of a chunk**: its sums, and what it stores. -/
theorem fetch_does {xs : List Tree.Item} (of_ : Of σ t xs) {pc i z r last h : Nat} {q : Tree} (tr : Tree.Trace m (fetch t pc i z r last h q) xs n .done) :
    ∃ X Y y G G' at_, Summed H t m pc (numberAt k .gate 0x3f800000 r last h) (numberAt k .gate 0x3f800000 (r+32) last h) X Y y ∧ X 5 < 2^32 ∧ y < 2^32 ∧
      Float.Holds .ex2 true [X 5] G ∧ Float.Holds .ex2 true [y] G' ∧ Fills σ t i z r last h ([X 5,y,G,G'].getD · 0) at_ := by
  unfold fetch at tr
  obtain ⟨_,of_,tr⟩ := scalar_does of_ tr
  obtain ⟨_,of_,tr⟩ := scalar_does of_ tr
  obtain ⟨X,Y,y,_,of_,S,l1,l2,tr⟩ := sums_does of_ tr
  obtain ⟨G,_,of_,g1,tr⟩ := approx_does of_ tr
  obtain ⟨G',_,of_,g2,tr⟩ := approx_does of_ tr
  obtain ⟨at_,mono,get⟩ := of_.items
  obtain ⟨x0,_,rfl,-,a0,-,-,tr⟩ := Tree.Trace.head tr
  obtain ⟨x1,_,rfl,-,-,a1,-,tr⟩ := Tree.Trace.head tr
  obtain ⟨x2,_,rfl,-,-,a2,-,tr⟩ := Tree.Trace.head tr
  obtain ⟨x3,_,rfl,-,-,a3,-,tr⟩ := Tree.Trace.head tr
  obtain ⟨x4,_,rfl,-,-,a4,-,tr⟩ := Tree.Trace.head tr
  obtain ⟨x5,_,rfl,-,a5,-,-,tr⟩ := Tree.Trace.head tr
  obtain ⟨x6,_,rfl,-,a6,-,-,tr⟩ := Tree.Trace.head tr
  obtain ⟨x7,_,rfl,-,-,a7,-,tr⟩ := Tree.Trace.head tr
  obtain ⟨x8,_,rfl,-,-,a8,-,tr⟩ := Tree.Trace.head tr
  obtain ⟨x9,_,rfl,-,a9,-,-,tr⟩ := Tree.Trace.head tr
  refine ⟨X,Y,y,G,G',at_,S,l1,l2,g1,g2,mono,⟨x0,get rfl,by rw [a0]; rfl⟩,fun s hs => ?_,⟨x5,get rfl,by rw [a5]; rfl⟩,⟨x6,get rfl,by rw [a6]; rfl⟩,fun s hs => ?_,⟨x9,get rfl,by rw [a9]; rfl⟩⟩
  · interval_cases s
    exacts [⟨x1,get rfl,a1⟩,⟨x2,get rfl,a2⟩,⟨x3,get rfl,a3⟩,⟨x4,get rfl,a4⟩]
  · interval_cases s
    exacts [⟨x7,get rfl,a7⟩,⟨x8,get rfl,a8⟩]

/-- The cues of the preparation of the chunk `a` of a task. -/
theorem cues_mem (hσ : σ.lines = scriptOf) (hr : role (wp t) = .output) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i) :
    ∃ n₀, n₀ + turnOf a = prior k t.1 i + a ∧ ∀ c ∈ fetchCues (20*turnOf a) (turnOf a), (i,n₀,c) ∈ σ.lines t := by
  unfold turnOf
  rw [hσ]
  by_cases h : a < 4
  · rw [Nat.min_eq_left h.le]
    exact ⟨_,rfl,fun c hc => Piece.lines (.early hr hi (by omega)) hc⟩
  · rw [Nat.min_eq_right (by omega)]
    exact ⟨prior k t.1 i + (a-4),by omega,fun c hc => Piece.lines (.fetch hr hi (by omega)) hc⟩

/-- A write of a lane's word, at a cue of the preparation, reaches the stage's readers. -/
def wordOk (z : Zone) (how : Option AsyncOp) (b u p₀ p₁ p : Nat) : Bool :=
  spots .output z how ((0,32),128*u,128*u+128) (20*b+p₀) (20*b+p₁) b (20*b+p) (20*b+p) && quietOf b z ((0,32),128*u,128*u+128) (20*b+p+1) 5000

theorem word_kept (hσ : σ.lines = scriptOf) (hr : role (wp t) = .output) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i) {z : Zone} (hz : z = .gate ∨ z = .prod ∨ z = .beta) {how : Option AsyncOp} {u p₀ p₁ p n₀ q v : Nat} (hu : u < 2)
    (hn : n₀ + turnOf a = prior k t.1 i + a) (ok : ∀ b < 5, wordOk z how b u p₀ p₁ p = true) (hp : p < 100) (D : σ.During t q n₀ (20*turnOf a+p₀) (20*turnOf a+p₁)) {e : H.E} (w : H.X.Writes e) (hv : H.X.wv e = .num v) (lt : v < 2^32)
    (E : σ.Did e t q how (word t.1 (place z.base (prior k t.1 i + a) u (ln t)))) :
    σ.Kept (bytes t.1 4 (place z.base (prior k t.1 i + a) u (ln t))) (10000*(prior k t.1 i + a)+5000) v := by
  have hb : turnOf a < 5 := by unfold turnOf; omega
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  have := ok _ hb
  unfold wordOk at this
  rw [Bool.and_eq_true] at this
  have lies : Lies z t.1 (n₀ + turnOf a) ((0,32),128*u,128*u+128) (bytes t.1 4 (place z.base (prior k t.1 i + a) u (ln t))) := by
    intro l hl'
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl'
    have hy := List.mem_range.mp hy
    refine ⟨0,128*u+4*ln t+y,?_,⟨⟨le_rfl,by show (0:Nat)%32 < 32; decide⟩,by dsimp only; omega,by dsimp only; omega⟩,by decide,by rcases hz with rfl | rfl | rfl <;> (change _ < 256; omega)⟩
    rw [hn]
    unfold place Zone.loc Zone.start
    rcases hz with rfl | rfl | rfl <;> (simp only [Zone.tensor,Bool.false_eq_true,ite_false]; congr 1; change _ = _ + 256*((prior k t.1 i + a)%5) + _; omega)
  have K := Scene.Kept.write hσ (T := 10000*(n₀+turnOf a)+(20*turnOf a+p+1)) (ρ' := 20*turnOf a+p+1) E w hv (lt.trans_le (Nat.pow_le_pow_right (by decide) (show 32 ≤ span H (bytes t.1 4 _) by rw [bytes_span]))) D hr this.1 lies (by unfold quiet; rw [List.all_eq_true]; intro r _; rw [List.all_eq_true]; intro x _; have := Nat.lt_or_ge (rank z r x.2.1.pos) (20*turnOf a+p+1); simp only [Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq]; omega) (by omega) (by omega) le_rfl
  rw [hn] at K lies
  exact K.stillFor hσ (by rcases hz with rfl | rfl | rfl <;> decide) hi ha lies this.2 (by decide) (by omega) le_rfl

/-- **What a lane leaves** of a chunk in the stages: its two sums and their powers. -/
theorem Fills.stored {r last h : Nat} {v : Nat → Nat} {at_ : Nat → Nat} (F : Fills σ t i (prior k t.1 i + a) r last h v at_) (hσ : σ.lines = scriptOf) (hr : role (wp t) = .output) (hi : i < tasks k t.1) (ha : a < chunks k t.1 i) {s : Nat} (hs : s < 4) (lt : v s < 2^32) :
    σ.Kept (bytes t.1 4 (place (222208+1280*(s/2)) (prior k t.1 i + a) (s%2) (ln t))) (10000*(prior k t.1 i + a)+5000) (v s) := by
  obtain ⟨n₀,hn,cues⟩ := cues_mem hσ hr hi ha
  obtain ⟨x0,h0,t0⟩ := F.gate
  obtain ⟨x5,h5,t5⟩ := F.gated
  obtain ⟨x,hx,ex⟩ := F.store s hs
  obtain ⟨g0,c0⟩ := List.mem_iff_getElem?.mp (cues ⟨20*turnOf a,.wait .gate true (turnOf a),[]⟩ (by simp [fetchCues]))
  obtain ⟨g5,c5⟩ := List.mem_iff_getElem?.mp (cues ⟨20*turnOf a+5,.tell .gate false (turnOf a) 0 .lane none,[]⟩ (by simp [fetchCues]))
  have a0 := Scene.anchor h0 t0 c0 (by rw [← hn]; rfl)
  have a5 := Scene.anchor h5 t5 c5 (by rw [← hn]; rfl)
  have D := Scene.during (by rw [a0]; exact c0) (by rw [a5]; exact c5) (F.mono (show 0 ≤ s+1 by omega)) (F.mono (show s+1 ≤ 5 by omega))
  dsimp only at D
  obtain ⟨e,ev,τ,Q,q1,q2,q3⟩ := σ.own_access hx (p := 0) (j := 0) (A := ⟨word t.1 (place (222208+1280*(s/2)) (prior k t.1 i + a) (s%2) (ln t)),.write .weak (v s % 2^32)⟩) (by rw [ex]; rfl) (.inl rfl)
  rw [Nat.mod_eq_of_lt lt] at ev
  have w : H.X.Writes e := by simp [Exec.Writes,Exec.acc?,ev,_root_.Lachesis.Op.writes]
  have hv : H.X.wv e = .num (v s) := by simp [Exec.wv,Exec.acc?,ev]
  have E : σ.Did e t (at_ (s+1)) none (word t.1 (place (222208+1280*(s/2)) (prior k t.1 i + a) (s%2) (ln t))) := ⟨_,τ,Q,q1,q2,q3⟩
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl
  · exact word_kept (z := .gate) (u := 0) (p₀ := 0) (p₁ := 5) (p := 1) hσ hr hi ha (.inl rfl) (by decide) hn (by decide +kernel) (by decide) D w hv lt E
  · exact word_kept (z := .gate) (u := 1) (p₀ := 0) (p₁ := 5) (p := 2) hσ hr hi ha (.inl rfl) (by decide) hn (by decide +kernel) (by decide) D w hv lt E
  · exact word_kept (z := .prod) (u := 0) (p₀ := 0) (p₁ := 5) (p := 3) hσ hr hi ha (.inr (.inl rfl)) (by decide) hn (by decide +kernel) (by decide) D w hv lt E
  · exact word_kept (z := .prod) (u := 1) (p₀ := 0) (p₁ := 5) (p := 4) hσ hr hi ha (.inr (.inl rfl)) (by decide) hn (by decide +kernel) (by decide) D w hv lt E

end Output
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Output.fetch_does
#print axioms Lachesis.GatedDelta.Output.Fills.stored
