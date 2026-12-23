import Proofs.Snapshot.Fp4Gemm.ElementsLoad
import Proofs.Snapshot.Fp4Gemm.ElementsBytes
import Proofs.Snapshot.Fp4Gemm.Sums

/-! # Every element of the output

Element `(i,j)` is computed by its seat (`origin`): the lane loads the last running sum's row (`strip_loaded`), scales it by `alpha`
(`alpha_loaded`, `half_word`) and stores it, and the strip's copies ship it (`shipped`). `LastSums` is what the multiplies give:
that each turn's last one is the whole sum of its block. -/
namespace Lachesis.Fp4.Elements
open Front Static Project Warp Stage
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool} {T : Tale v (fun t => (runs t).length) wins} {t : Thread ℓ} {p : Spot} {V m c i j q : Nat}
  {r : StepOut Loc}

/-- **The last multiply writes its half of the accumulator row by row.** -/
theorem Last.cells {i q : Nat} {w : E} (W : Whole T) (L : Last T t i q w) {a b : Nat} (ha : a < 128) (hb : b < 256) :
    (G.fp w)[256 * a + b]? = some (.cell (2 * pair t + q) a (208 * (i % 2) + b)) :=
  have ⟨hq,_,_,_,work⟩ := L
  (last_sums W hq work).2 a ha b hb

/-- **What the multiplies give**: the last one of turn `i` writes the whole sum of its CTA's half of the turn's tile, row by row. -/
def LastSums (T : Tale v (fun t => (runs t).length) wins) : Prop := ∀ {t : Thread ℓ} {i q : Nat} {w : E}, Last T t i q w →
  Summed ℓ program G (2 * (tileOf ℓ (pair t) i % high ℓ) + q) (tileOf ℓ (pair t) i / high ℓ % wide ℓ) (4 * steps ℓ) w ∧
    ∀ r < 128, ∀ n < 256, (G.fp w)[256 * r + n]? = some (.cell (2 * pair t + q) r (208 * (i % 2) + n))

section
set_option maxRecDepth 100000
/-- The loads of `alpha` and of a strip are calls. -/
theorem _root_.Lachesis.Fp4.Role.Ok.loading {r : Role} (ok : r.Ok) :
    (r.legs.logs.all fun l => l.log.all fun a => !([157,734].contains a.pc) || a.op.isSome) = true := by
  by_roles ok
end

theorem Passed.did (a : Passed T t p m) (line : p.pc ∈ [157,734]) : ∃ r, Did T t p m r := by
  obtain ⟨c,hc,rfl⟩ := a.slot
  obtain ⟨l,hl,b,hb,op,pc⟩ := tape_leg (List.mem_of_getElem? hc)
  have := List.all_eq_true.mp (List.all_eq_true.mp (Host.kind_role t (wins t)).loading l hl) b hb
  rw [← pc,List.contains_iff_mem.mpr line,← op] at this
  have row := List.getElem?_eq_getElem a.low
  exact ⟨_,row,⟨c,hc,this,rfl⟩,T.took a.low.le row hc this,T.clean a.low⟩

/-- **The word a store puts** is its register's. -/
theorem stored_word (W : Whole T) (D : Did T t (strips V q) m r) (hq : rows[c]? = some q) (hi : i < 4) :
    ∃ w, Stage.Kept T t V c i m w ∧ (∃ x, G.ev w = .own t (t,m) 0 x) ∧ G.wv w = .num (data ((v.run t).st m) (halved (4*c+i) + 2) % 2^32) := by
  have h := T.host
  obtain ⟨V',hV,e,low,_⟩ := (made_out (p := strips V q) (List.mem_append_left _ (List.mem_of_getElem? hq))).mp D.made
  obtain rfl := (strips_inj e).1
  have lane := low_warp h low
  have hc : c < 4 := (List.getElem?_eq_some_iff.mp hq).1
  have call : ∀ x, callAt t (strips V q) x = keep (rank t) t.2.val (V % 8 % 4) c ((List.range 4).map fun i => halved (4*c+i) + 2) x := by
    interval_cases c <;> cases Option.some.inj hq <;> exact fun _ => rfl
  have run := D.took
  rw [call,show V % 8 % 4 = V % 4 by omega] at run
  have small := chunk (tid := t.2.val) hc
  have at_ := h.elems (t := t) (w := 4) (m := ((List.range 4).map fun i => halved (4*c+i) + 2).length) (o := rowAt V t.2.val c) .own (by simp)
    (by simp only [List.length_map,List.length_range]; unfold rowAt stagedAt; omega) (by simp) (by simp only [List.length_map,List.length_range]; unfold rowAt stagedAt; omega)
  obtain ⟨rfl,_⟩ := Shape.store at_ run
  obtain ⟨w,name,ev⟩ := D.own W (k := 0) (j := i) (x := .acc ⟨bytes t.1 (rowAt V t.2.val c + 4*i) 4,.write .weak (data ((v.run t).st m) (halved (4*c+i) + 2) % 2^32)⟩)
    (by simp [hi,Nat.mul_comm])
  exact ⟨w,⟨hV,low,hi,⟨_,_,hq,D⟩,name,_,ev⟩,⟨_,ev⟩,by simp [Exec.wv,Exec.acc?,ev,Op.mapR]⟩

/-- **What element `(i,j)` is made of**: store `s` puts the word `u`, whose half is `Scaled` of what the reads `f` and `a` returned, and
that half's two bytes are copied to the element's and stay there. `f` read its cell from `w`, the last multiply of turn `n` in the half
tile of row `i` and column `j`; `a` read `alpha` as the launch put it. -/
structure Origin (T : Tale v (fun t => (runs t).length) wins) (i j : Nat) (s f a w : E) (u x y : Nat) (t : Thread ℓ) (n q : Nat) : Prop where
  word : G.wv s = .num u
  bytes : ∀ b < 2, ∃ l l' w', ℓ.allocLoc 1 ((written ℓ program).1 + 2 * (N ℓ * i + j) + b) = some l ∧ (G.fp s)[2 * (j % 2) + b]? = some l' ∧
    Copies G (s,l') (w',l) ∧ G.Writes w' ∧ ∀ e, G.In e l → ¬G.co w' e
  scaled : Scaled x y (bits u (16 * (j % 2)) 16)
  loaded : Earlier G f s ∧ G.rv f = .num x ∧ G.fp f = [.cell (2 * pair t + q) (i % 128) (208 * (n % 2) + j % 256)] ∧
    G.rf w (.cell (2 * pair t + q) (i % 128) (208 * (n % 2) + j % 256)) f
  factor : G.po a s ∧ G.rv a = .num y ∧ ∀ b < 4, ∃ l z, ℓ.allocLoc 1 (alpha ℓ + b) = some l ∧ (G.fp a)[b]? = some l ∧ G.IsInit z ∧ G.In z l ∧ G.rf z l a
  last : Last T t n q w
  row : 2 * (tileOf ℓ (pair t) n % high ℓ) + q = i / 128
  col : tileOf ℓ (pair t) n / high ℓ % wide ℓ = j / 256

/-- **Every element has its origin**, in a run that ends. -/
theorem origin (W : Whole T) (done : ∀ t, (runs t).length = (tape t (wins t)).length) (hi : i < M ℓ) (hj : j < N ℓ) :
    ∃ s f a w u x y t n q, Origin T i j s f a w u x y t n q := by
  have h := T.host
  obtain ⟨t,V,S⟩ := seat h hi hj
  have lane : t.2.val < 128 := by rw [S.lane]; exact Nat.mod_lt _ (by decide)
  have low : kind t < 4 := by unfold kind; split_ifs <;> omega
  -- the store's line `c`, its word `d`, the half and the number of the strip
  obtain ⟨e,he⟩ : ∃ e, e = j % 32 := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = e / 8 := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = e % 8 / 2 := ⟨_,rfl⟩
  have number : 2 * (4*c+d) + j % 2 = e := by omega
  obtain ⟨q,hq⟩ : ∃ q, rows[c]? = some q := ⟨_,List.getElem?_eq_getElem (show c < 4 by omega)⟩
  have mem := List.mem_of_getElem? hq
  obtain ⟨a,ha,op,at_⟩ := (made_out (t := t) (win := wins t) (p := strips V q) (List.mem_append_left _ mem)).mpr
    ⟨V,S.inside,rfl,low,fun no => absurd no ((by decide : ∀ q ∈ rows, q ∉ shipping) q mem)⟩
  obtain ⟨m,r,D⟩ := all_done T (done t) ha op
  rw [at_] at D
  obtain ⟨s,K,⟨_,evs⟩,value⟩ := stored_word (i := d) W D hq (by omega)
  -- what it computed
  have here : Passed T t (strips V q) m := ⟨(List.getElem?_eq_some_iff.mp D.row).1,D.slot.imp fun _ x => ⟨x.1,x.2.2⟩⟩
  have turn : V / 8 < turns ℓ (pair t) := by have := S.inside; omega
  obtain ⟨m₀,m₁,x,y,w,A₀,A₁,hx,hy,hw,scaled⟩ := half_word (i := V/8) (k := V%8) low turn (Nat.mod_lt _ (by decide)) ((by decide : ∀ q ∈ rows, 808 ≤ q) q mem) rfl here
    (P := 4*c+d) (h := j%2) (by omega) (Nat.mod_lt _ (by decide))
  obtain ⟨r₀,D₀⟩ := A₀.did (show 734 ∈ [157,734] by decide)
  obtain ⟨r₁,D₁⟩ := A₁.did (show 157 ∈ [157,734] by decide)
  obtain ⟨f,g,x',t',sum,hg,iss,fpf,rvf,hx',rf,same,last⟩ := strip_loaded W low D₀ (Nat.mod_lt _ (by decide)) (e := e) (by omega)
  obtain ⟨b,y',⟨_,evb⟩,rvb,hy',bytes⟩ := alpha_loaded W D₁
  rw [show 684 + 2*(4*c+d) + j%2 = 684 + e by omega,hx'] at hx
  obtain rfl := Option.some.inj hx
  obtain rfl := Option.some.inj (hy'.symm.trans hy)
  have corner : Stage.corner ℓ t V = (j - e,i - i % 128) := by
    have := S.rows; have := S.cols; have := S.strip
    unfold Stage.corner; rw [Prod.mk.injEq]; omega
  have mine : 2 * pair t' + rank t = t.1.val := by rw [same]; exact own_eq t
  have col : 208 * (V/8 % 2) + 32 * strip (V/8) (V%8) + e = 208 * (V/8 % 2) + j % 256 := by have := S.strip; omega
  rw [col,S.lane,← mine] at fpf rf
  refine ⟨s,f,b,sum,_,x',y',t',V/8,rank t,value,fun b hb => ?_,?_,⟨.inr ⟨g,iss,?_⟩,rvf,fpf,rf⟩,⟨?_,rvb,bytes⟩,last,by rw [same]; exact S.rows,by rw [same]; exact S.cols⟩
  · obtain ⟨l,l',w',at₁,at₂,copy,wr,final⟩ := shipped W done K (j := 2*(j%2)+b) (by omega) (by rw [corner]; dsimp only; omega) (by rw [corner,S.lane]; dsimp only; omega)
    refine ⟨l,l',w',?_,at₂,copy,wr,final⟩
    rw [← at₁,corner,S.lane]
    congr 1
    unfold Stage.element written
    dsimp only
    rw [show j - e + 8*c + (4*d + (2*(j%2)+b))/2 = j by omega,show i - i%128 + i%128 = i by omega,show (2*(j%2)+b)%2 = b by omega,Nat.mul_comm i]
    omega
  · have : bits (data ((v.run t).st m) (halved (4*c+d) + 2) % 2^32) (16*(j%2)) 16 = bits w (16*(j%2)) 16 := by
      rw [show data ((v.run t).st m) (halved (4*c+d) + 2) = w by simp only [data,hw,Option.getD_some]]
      unfold bits
      rcases Nat.mod_two_eq_zero_or_one j with e | e <;> rw [e] <;> omega
    rw [this]; exact scaled
  · exact D₀.after D (by rw [Spot.lt_def]; have := (by decide : ∀ q ∈ rows, 734 < q) q mem; unfold strips; dsimp only; omega) hg evs
  · exact D₁.after D (by rw [Spot.lt_def]; exact .inl Nat.one_pos) evb evs

/-- **Every element of the output is its scaled sum**, in a run that ends. -/
theorem element (W : Whole T) (done : ∀ t, (runs t).length = (tape t (wins t)).length) (sums : LastSums T)
    (hi : i < M ℓ) (hj : j < N ℓ) : Element ℓ program G i j := by
  obtain ⟨s,f,a,w,u,x,y,t,n,q,O⟩ := origin W done hi hj
  obtain ⟨summed,cells⟩ := sums O.last
  obtain ⟨before,rvf,fpf,rf⟩ := O.loaded
  obtain ⟨before',rva,bytes⟩ := O.factor
  rw [O.row,O.col] at summed
  refine ⟨s,u,O.word,fun b hb => ?_,f,a,x,y,before,.inl before',rvf,rva,O.scaled,
    ⟨4 * steps ℓ,w,_,by unfold steps tiles; omega,summed,cells _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)),fpf,rf⟩,fun b hb => ?_⟩
  · obtain ⟨l,l',w',h₁,h₂,copy,h₃,h₄⟩ := O.bytes b hb
    exact ⟨l,l',w',h₁,h₂,.single copy,h₃,h₄⟩
  · obtain ⟨l,z,at_,here,init,inz,rf⟩ := bytes b hb
    rw [at_]; exact ⟨z,l,here,rf,z,init,inz,.refl⟩

end Lachesis.Fp4.Elements
