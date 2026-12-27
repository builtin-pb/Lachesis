import Kernels.GatedDelta.NumStores

/-! # A chunk's logarithms, their powers and its βs are in their stages

All lanes of warp 11 come to a chunk at one count of meetings. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {m n i a c c' : Nat}

/-! ## The βs -/

namespace Output

theorem number_read (he : (k.prog d).Executes H.runs H.X) {x : Arr} (hx : x = .gate ∨ x = .beta) {r h : Nat} (hr : r < T k) (hh : h < 32) {e s : H.E} {v : Val}
    (ev : H.X.ev s = .unit e ⟨gl k (x.addr k + 4*(32*r+h)) 4,.read .weak (.feed .src) v⟩) : H.X.rv s = .num (k.word (x.addr k + 4*(32*r+h))) := by
  have S := H.setup
  have sz : x.size k = T k * 128 := by rcases hx with rfl | rfl <;> rfl
  have G := S.gl_get (S.buffer x) (a := x.addr k + 4*(32*r+h)) (w := 4) (by omega) (by omega)
  have W := S.wordHolds (S.host.written x (by rcases hx with rfl | rfl <;> decide)) (p := x.addr k + 4*(32*r+h)) (by omega) (by omega)
  obtain ⟨N,rv,lt,sl⟩ := input_read he ev fun l hl => by
    obtain ⟨j,hj,al⟩ := mem_gl hl
    exact ⟨x,by rcases hx with rfl | rfl <;> decide,4*(32*r+h)+j,by omega,by rwa [← Nat.add_assoc]⟩
  have b8 : ∀ l ∈ gl k (x.addr k + 4*(32*r+h)) 4, (H.X.space l).bits = 8 := fun l hl => by
    obtain ⟨j,hj,al⟩ := mem_gl hl
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte al
    rw [H.graph.space]; rfl
  rw [span_eq b8,G.2.1] at lt
  rw [rv,bits_ext (b := 8) (m := 4) (by decide) lt (word_lt _) fun j hj => ?_]
  have hl := List.getElem?_eq_getElem (show j < (gl k (x.addr k + 4*(32*r+h)) 4).length by rw [G.2.1]; exact hj)
  rw [sl j _ _ hl (KLaunch.Holds.init S.admits W hj ((G.2.2 _ _).mp hl).2) (Nat.mod_lt _ (by decide))]
  unfold bits
  rw [Nat.pow_mul]; rfl

/-- **The βs** that a lane brings. -/
theorem Fills.brought {r last h : Nat} {v : Nat → Nat} {at_ : Nat → Nat} (F : Fills σ t i (prior k t.1 i + a) r last h v at_) (he : (k.prog d).Executes H.runs H.X) (hσ : σ.lines = scriptOf) (hr : role (wp t) = .output)
    (hi : i < tasks k t.1) (ha : a < chunks k t.1 i) (hl : last ≤ T k) (hh : h < 32) {s : Nat} (hs : s < 2) :
    σ.Kept (bytes t.1 4 (place 224768 (prior k t.1 i + a) s (ln t))) (10000*(prior k t.1 i + a)+5000) (numberAt k .beta 0 (r+32*s) last h) := by
  obtain ⟨n₀,hn,cues⟩ := cues_mem hσ hr hi ha
  obtain ⟨x0,h0,t0⟩ := F.beta
  obtain ⟨x5,h5,t5⟩ := F.fed
  obtain ⟨x,hx,ex⟩ := F.feed s hs
  obtain ⟨g0,c0⟩ := List.mem_iff_getElem?.mp (cues ⟨20*turnOf a+6,.wait .beta true (turnOf a),[]⟩ (by simp [fetchCues]))
  obtain ⟨g5,c5⟩ := List.mem_iff_getElem?.mp (cues ⟨20*turnOf a+9,.tell .beta false (turnOf a) 0 .lane (some .cpArrive),[]⟩ (by simp [fetchCues]))
  have a0 := Scene.anchor h0 t0 c0 (by rw [← hn]; rfl)
  have a5 := Scene.anchor h5 t5 c5 (by rw [← hn]; rfl)
  have D := Scene.during (by rw [a0]; exact c0) (by rw [a5]; exact c5) (F.mono (show 6 ≤ s+7 by omega)) (F.mono (show s+7 ≤ 9 by omega))
  dsimp only at D
  have E : ∃ e, σ.Did e t (at_ (s+7)) (some .cpAsync) (word t.1 (place 224768 (prior k t.1 i + a) s (ln t))) ∧ H.X.Writes e ∧ H.X.wv e = .num (numberAt k .beta 0 (r+32*s) last h) := by
    unfold fed_ at ex
    unfold numberAt
    split at ex
    · next g =>
      rw [ite_eq_left g]
      have item := σ.item hx
      rw [ex] at item
      obtain ⟨name,inj,cover,hn',-⟩ := id he
      obtain ⟨e,hw⟩ := cover (.unit t (at_ (s+7)) 0 1) (by rw [Prog.evAt,item]; rfl)
      obtain ⟨w,b,hev,hni,eq⟩ := Prog.unit_ev hn' hw item (b0 := ⟨word t.1 (place 224768 (prior k t.1 i + a) s (ln t)),.copy 0⟩) rfl
      obtain ⟨r',rfl,hnr⟩ : ∃ r', b = ⟨word t.1 (place 224768 (prior k t.1 i + a) s (ln t)),.copy r'⟩ ∧ name r' = .unit t (at_ (s+7)) 0 0 := by
        obtain ⟨fp,op⟩ := b
        cases op <;> simp [Op.mapR] at eq ⊢; exact eq
      obtain ⟨w',b',hev',hni',eq'⟩ := Prog.unit_ev hn' hnr item (b0 := ⟨gl k (Arr.beta.addr k + 4*(32*(r+32*s) + h)) 4,.read .weak (.feed .src) (x.told.unit 0 0)⟩) rfl
      obtain rfl := inj (hni.trans hni'.symm)
      rw [Walk.read_named eq'] at hev'
      have C := Scene.copied hx (by rw [ex]; exact le_rfl) (by rw [ex]; rfl) (Prog.ev_own hn' hni (by rw [ownAt,item]; rfl)) hev
      exact ⟨e,C.1,C.2.1,C.2.2.trans (number_read he (.inr rfl) (g.trans_le hl) hh hev')⟩
    · next g =>
      rw [ite_eq_right g]
      obtain ⟨e,s',c,ev,-,hop,-,-,τ,T,q⟩ := σ.unit_access hx (u := 0) (j := 0) (op := .cpAsync) (A := ⟨word t.1 (place 224768 (prior k t.1 i + a) s (ln t)),.write .weak 0⟩) (by rw [ex]; rfl) (by rw [ex]; rfl) (by rw [ex]; exact le_rfl) (.inl rfl)
      have hop := hop _ rfl
      exact ⟨e,⟨_,τ,T,q.1,q.2.1,q.2.2⟩,by simp [Exec.Writes,Exec.acc?,ev,hop,_root_.Lachesis.Op.writes],by simp [Exec.wv,Exec.acc?,ev,hop]⟩
  obtain ⟨e,E,w,hv⟩ := E
  have lt : numberAt k .beta 0 (r+32*s) last h < 2^32 := by unfold numberAt; split; exacts [word_lt _,by decide]
  rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
  · exact word_kept (z := .beta) (u := 0) (p₀ := 6) (p₁ := 9) (p := 7) hσ hr hi ha (.inr (.inr rfl)) (by decide) hn (by decide +kernel) (by decide) D w hv lt E
  · exact word_kept (z := .beta) (u := 1) (p₀ := 6) (p₁ := 9) (p := 8) hσ hr hi ha (.inr (.inr rfl)) (by decide) hn (by decide +kernel) (by decide) D w hv lt E

end Output

/-! ## The way to a chunk -/

namespace Thru

theorem vote {A B : Tree → Tree} {pc : Nat} (h : Thru A c) (h' : Thru B c) : Thru (fun q => Tree.whenElected t pc (A q) (B q)) (1+c) := by
  unfold Tree.whenElected
  by_cases el : elected t
  · simp only [el,↓reduceIte]; exact ask rfl h
  · simp only [el,↓reduceIte]; exact ask rfl h'

theorem barWarp {pc : Nat} : Thru (Tree.barWarp t pc) 1 := one rfl

theorem seedMap {j : Fin 4} : Thru (Tree.seedMap t j) 2 := by
  have piece (o : Nat) : Thru (Tree.seedPiece t j o) 0 := skip rfl (skip rfl (one rfl))
  exact vote (comp (piece 0) (comp (piece 32) (comp (piece 64) (comp (piece 96) barWarp)))) barWarp

theorem renew {i pc last : Nat} : Thru (Tree.renew d t i [3] pc last) 4 := by
  have edits : Thru (Tree.change d t i 3) 1 := by
    have := foldr (f := fun (fv : MapField × Nat) q => .ask (Walk.edit (env k d t) (gl k (work k t.1 3) 128) fv.1 fv.2) fun _ _ => q) (c := fun _ => 0) (l := GatedDelta.fields k 3 (Walk.height k 3 (rowEnd k t.1 i))) fun a _ => one rfl
    rw [List.map_const',List.sum_replicate_nat,Nat.mul_zero] at this
    exact vote this id
  have old : Thru (fun q => Tree.barWarp t (pc+5) <| Tree.change d t i 3 <| Tree.barWarp t last <| Tree.fence (.tmapRelease none) q) 3 := comp barWarp (comp edits (comp barWarp (one rfl)))
  exact vote (skip rfl (skip rfl old)) old

theorem fetch {pc i z r last h : Nat} : Thru (Output.fetch t pc i z r last h) 11 := by
  have scalar {pad r last h : Nat} {x : Arr} {A : Nat → Tree → Tree} {c : Nat} (sub : ∀ v, Thru (A v) c) : Thru (fun q => Output.scalar k x pad r last h fun v => A v q) c := by
    unfold Output.scalar
    dsimp only
    split
    · exact skip rfl (sub _)
    · exact sub _
  have calc_ {op : AluOp} {xs : List Nat} {A : Nat → Tree → Tree} {c : Nat} (sub : ∀ v, Thru (A v) c) : Thru (fun q => Tree.calc op xs fun v => A v q) c := by
    have := asks (a := { effect := fun _ _ p r => r = ⟨[],[]⟩ ∧ op.gives xs (p.num 0) = true }) (A := fun _ p => A (p.num 0)) (c := 0) rfl fun _ _ => sub _
    rwa [Nat.zero_add] at this
  have approx {g : Float.Fn} {xs : List Nat} {A : Nat → Tree → Tree} {c : Nat} (sub : ∀ v, Thru (A v) c) : Thru (fun q => Tree.approx g xs fun v => A v q) c := by
    have := asks (a := { effect := fun _ _ p r => r = ⟨[],[]⟩ ∧ Float.Holds g true xs (p.num 0) }) (A := fun _ p => A (p.num 0)) (c := 0) rfl fun _ _ => sub _
    rwa [Nat.zero_add] at this
  have hop {pc p x : Nat} {A : Nat → Tree → Tree} {c : Nat} (sub : ∀ v, Thru (A v) c) : Thru (fun q => Output.hop t pc p x fun v => A v q) (1+c) := asks rfl fun _ _ => calc_ fun _ => sub _
  unfold Output.fetch Output.sums Output.log
  simp only [Output.scan,show List.range 5 = [0,1,2,3,4] from rfl,List.foldr]
  refine scalar fun g => scalar fun g' => calc_ fun _ => approx fun _ => calc_ fun _ => approx fun _ => ?_
  refine hop (c := 10) fun _ => hop (c := 9) fun _ => hop (c := 8) fun _ => hop (c := 7) fun _ => hop (c := 6) fun _ => hop (c := 5) fun _ => hop (c := 4) fun _ => hop (c := 3) fun _ => hop (c := 2) fun _ => hop (c := 1) fun _ => ?_
  refine asks (c := 1) (c' := 0) rfl fun _ _ => calc_ fun _ => approx fun _ => approx fun _ => ?_
  exact skip rfl <| skip rfl <| skip rfl <| skip rfl <| skip rfl <| skip rfl <| skip rfl <| skip rfl <| skip rfl <| one rfl

theorem send {i z r last h : Nat} : Thru (Output.send t i z r last h) 0 := skip rfl <| skip rfl <| skip rfl <| skip rfl <| skip rfl <| one rfl

/-- **Warp 11's lanes** come to the preparation of each chunk, all at one count of meetings. -/
theorem fetches : ∃ C : Nat → Nat → Nat → Nat → Nat, ∀ {t : Thread k} {m n i a : Nat} {xs : List Tree.Item}, Tree.Trace m (Output.tree d t) xs n .done →
    i < tasks k t.1 → a < chunks k t.1 i → ∃ xs₁ xs₂ q, xs = xs₁ ++ xs₂ ∧ Tree.Trace (C m t.1 i a) (Output.fetches t i a q) xs₂ n .done := by
  let L (c i j : Nat) : Nat := (if j+4 < chunks k c i then 11 else 0) + 0
  let E (c i : Nat) : Nat := ((List.range (min (chunks k c i) 4)).map fun _ => 11).sum
  let R (c i : Nat) : Nat := 2 + (4 + (0 + (E c i + ((List.range (chunks k c i)).map (L c i)).sum)))
  refine ⟨fun m c i a => m + 2 + ((List.range i).map (R c)).sum + 6 + if a < 4 then ((List.range a).map fun _ => 11).sum else E c i + ((List.range (a-4)).map (L c i)).sum,?_⟩
  intro t m n i a xs p hi ha
  have early (i a : Nat) : Thru (Output.fetches t i a) 11 := fetch
  have each (i j : Nat) : Thru (fun q => (if j+4 < chunks k t.1 i then Output.fetches t i (j+4) else fun q => q) <| Output.send t i (prior k t.1 i + j) (start k (seqNo k t.1 i) + 64*j) (rowEnd k t.1 i) (headNo k t.1 i) q) (L t.1 i j) := by
    refine comp ?_ send
    split
    · exact early _ _
    · exact id
  have outs (s : Nat) : Thru (Tree.outBounds t s) 2 := skip rfl (skip rfl (ask (c := 1) (c' := 1) rfl (one rfl)))
  have head (i : Nat) : Thru (fun q => Tree.outBounds t (seqNo k t.1 i) <| Tree.renew d t i [3] 6499 6532 <| Tree.fence (.tmapAcquire (work k t.1 3)) q) 6 :=
    comp (c := 2) (c' := 4) (outs _) (comp (c := 4) (c' := 0) renew (one rfl))
  have round_ (i : Nat) : Thru (Output.round d t i) (R t.1 i) := by
    unfold Output.round; dsimp only
    refine comp (outs _) (comp renew (comp (one rfl) (comp (foldr fun a _ => early i a) (foldr fun j _ => each i j))))
  unfold Output.tree at p
  dsimp only at p
  obtain ⟨x₁,_,rfl,p₁⟩ := (skip rfl (comp (c := 2) (c' := 0) seedMap (skip rfl (skip rfl (one rfl)))) : Thru (fun q => Tree.tiles k <| Tree.seedMap t 3 <| Tree.fence (.thread .acqRel .cta) <| Tree.tiles k <| Tree.tiles k q) 2).on p
  obtain ⟨x₂,_,r,rfl,p₂⟩ := round (fun i _ => round_ i) hi p₁
  unfold Output.round at p₂
  dsimp only at p₂
  obtain ⟨x₃,_,rfl,p₃⟩ := (head i).on p₂
  by_cases h : a < 4
  · obtain ⟨x₄,x₅,q,rfl,p₄⟩ := round (fun a _ => early i a) (show a < min (chunks k t.1 i) 4 by omega) p₃
    refine ⟨x₁++x₂++x₃++x₄,x₅,q,by simp,?_⟩
    dsimp only; rw [ite_eq_left h]; exact p₄
  · obtain ⟨x₄,_,rfl,p₄⟩ := (foldr fun a _ => early i a).on p₃
    obtain ⟨x₅,x₆,q,rfl,p₅⟩ := round (fun j _ => each i j) (show a-4 < chunks k t.1 i by omega) p₄
    rw [ite_eq_left (show a-4+4 < chunks k t.1 i by omega),show a-4+4 = a by omega] at p₅
    obtain ⟨Q,p₆⟩ : ∃ Q, Tree.Trace _ (Output.fetches t i a Q) x₆ n .done := ⟨_,p₅⟩
    refine ⟨x₁++x₂++x₃++x₄++x₅,x₆,Q,by simp,?_⟩
    dsimp only; rw [ite_eq_right h,← Nat.add_assoc]; exact p₆

end Thru

/-! ## The chunk's numbers -/

/-- The number of the array `x` for the head `h` in row `i` of the prompt `b`, or `pad` past its end. -/
def scalarOf (k : KLaunch) (b : Nat) (x : Arr) (h pad i : Nat) : Nat := if i < start k (b+1) - start k b then k.word (x.addr k + 4*(32*(start k b + i) + h)) else pad

/-- **The scan of a chunk's gates and its βs** are in the stages. -/
theorem Scene.Over.scan (over : σ.Over) (he : (k.prog d).Executes H.runs H.X) (hσ : σ.lines = scriptOf) {c : Fin k.nctas} (hi : i < tasks k c) (ha : a < chunks k c i) :
    ∃ L G, Scan (fun j => scalarOf k (seqNo k c i) .gate (headNo k c i) 0x3f800000 (64*a+j)) L G ∧ ∀ j < 64,
      σ.Kept (bytes c 4 (Inverse.gate (prior k c i + a) j)) (10000*(prior k c i + a)+5000) (L j) ∧ σ.Kept (bytes c 4 (State.prod (prior k c i + a) j)) (10000*(prior k c i + a)+5000) (G j) ∧
      σ.Kept (bytes c 4 (Inverse.beta (prior k c i + a) j)) (10000*(prior k c i + a)+5000) (scalarOf k (seqNo k c i) .beta (headNo k c i) 0 (64*a+j)) := by
  have s := H.setup
  obtain ⟨C,way⟩ := Thru.fetches (k := k) (d := d)
  have num {x : Arr} {pad j l : Nat} (hj : j = l) : Output.numberAt k x pad (start k (seqNo k c i) + 64*a + l) (rowEnd k c i) (headNo k c i) = scalarOf k (seqNo k c i) x (headNo k c i) pad (64*a+j) := by
    subst hj
    unfold Output.numberAt scalarOf rowEnd
    rw [show start k (seqNo k c i) + 64*a + j = start k (seqNo k c i) + (64*a + j) by omega]
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  have each : ∀ l : Fin 32, ∃ (t : Thread k) (X Y : Nat → Nat) (y G G' : Nat) (at_ : Nat → Nat), t.1 = c ∧ t.2.val = 352+l.val ∧
      Output.Summed H t (C 5 c i a) (Output.site a) (scalarOf k (seqNo k c i) .gate (headNo k c i) 0x3f800000 (64*a+l)) (scalarOf k (seqNo k c i) .gate (headNo k c i) 0x3f800000 (64*a+(l+32))) X Y y ∧ X 5 < 2^32 ∧ y < 2^32 ∧
      Float.Holds .ex2 true [X 5] G ∧ Float.Holds .ex2 true [y] G' ∧ Output.Fills σ t i (prior k c i + a) (start k (seqNo k c i) + 64*a + l) (rowEnd k c i) (headNo k c i) ([X 5,y,G,G'].getD · 0) at_ := by
    intro ⟨l,hl⟩
    obtain ⟨t,rfl,ht⟩ : ∃ t : Thread k, t.1 = c ∧ t.2.val = 352+l := ⟨σ.at_ c (352+l) (by omega),rfl,rfl⟩
    have hw : wp t = 11 := by unfold wp; omega
    have ln_ : ln t = l := by unfold ln; omega
    obtain ⟨n,xs₁,xs₂,e,p⟩ := over.body t
    rw [hw] at p
    unfold bodyOf at p
    rw [show role (wp t) = .output by rw [hw]; rfl] at p
    dsimp only at p
    obtain ⟨ys₁,ys₂,q,rfl,p'⟩ := way p hi ha
    unfold Output.fetches at p'
    obtain ⟨X,Y,y,G,G',at_,S,l1,l2,g1,g2,F⟩ := Output.fetch_does (σ := σ) ⟨xs₁++ys₁,by rw [e,List.append_assoc]⟩ p'
    rw [ln_] at S F
    rw [num rfl,Nat.add_assoc _ l 32,num rfl] at S
    exact ⟨t,X,Y,y,G,G',at_,rfl,ht,S,l1,l2,g1,g2,F⟩
  choose T' X Y y G G' at_ hc ht S l1 l2 g1 g2 F using each
  let f (l : Nat) : Fin 32 := ⟨l%32,Nat.mod_lt _ (by decide)⟩
  have ff {l : Nat} (h : l < 32) : (f l).val = l := Nat.mod_eq_of_lt h
  have tn (l : Fin 32) : wp (T' l) = 11 ∧ ln (T' l) = l := by have := ht l; unfold wp ln; omega
  have hr (l : Fin 32) : role (wp (T' l)) = .output := by rw [(tn l).1]; rfl
  have hT : rowEnd k c i ≤ T k := s.start_le (s.seq_lt c.isLt hi)
  have hh : headNo k c i < 32 := Nat.mod_lt _ (by decide)
  refine ⟨fun j => if j < 32 then X (f j) 5 else y (f (j-32)),fun j => if j < 32 then G (f j) else G' (f (j-32)),
    Output.scanned (T := fun l => T' (f l)) (X := fun l => X (f l)) (Y := fun l => Y (f l)) (y := fun l => y (f l)) (m := C 5 c i a) (pc := Output.site a)
      (fun l hl => ⟨by rw [(tn _).2,ff hl],(hc _).trans (hc _).symm,by rw [(tn _).1,(tn _).1]⟩) (fun l hl => by have := S (f l); rwa [ff hl] at this) (fun j hj => ?_),fun j hj => ?_⟩
  · split
    · exact g1 _
    · exact g2 _
  · have key {l u : Nat} (hl : l < 32) (hu : u < 2) (e : j = 32*u+l) {base : Nat} : Output.place base (prior k c i + a) u (ln (T' (f l))) = base + 256*((prior k c i + a)%5) + 4*j := by
      unfold Output.place; rw [(tn _).2,ff hl]; omega
    have fills (l : Fin 32) := F l
    have st (l : Fin 32) {s : Nat} (hs : s < 4) (lt : [X l 5,y l,G l,G' l].getD s 0 < 2^32) := Output.Fills.stored (t := T' l) (a := a) (i := i) (by rw [hc]; exact F l) hσ (hr l) (by rw [hc]; exact hi) (by rw [hc]; exact ha) hs lt
    have bs (l : Fin 32) {s : Nat} (hs : s < 2) := Output.Fills.brought (t := T' l) (a := a) (i := i) (by rw [hc]; exact F l) he hσ (hr l) (by rw [hc]; exact hi) (by rw [hc]; exact ha) hT hh hs
    simp only [hc] at st bs
    dsimp only
    by_cases h : j < 32
    · have k0 := st (f j) (s := 0) (by decide) (l1 _)
      have k1 := st (f j) (s := 2) (by decide) (g1 _).1
      have k2 := bs (f j) (s := 0) (by decide)
      rw [key h (by decide) (by omega)] at k0 k1 k2
      rw [← num (x := .beta) (pad := 0) (j := j) (l := (f j).val) (ff h).symm]
      simp only [h,↓reduceIte]
      exact ⟨k0,k1,k2⟩
    · have h' : j-32 < 32 := by omega
      have k0 := st (f (j-32)) (s := 1) (by decide) (l2 _)
      have k1 := st (f (j-32)) (s := 3) (by decide) (g2 _).1
      have k2 := bs (f (j-32)) (s := 1) (by decide)
      rw [key h' (by decide) (by omega)] at k0 k1 k2
      rw [← num (x := .beta) (pad := 0) (j := j) (l := (f (j-32)).val+32) (by rw [ff h']; omega)]
      simp only [h,↓reduceIte]
      exact ⟨k0,k1,k2⟩

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Over.scan
