import Proofs.Snapshot.Fp8Gemm.Result.Given
import Proofs.Snapshot.Fp8Gemm.Result.Loaded

/-! # An element of the output, assembled

Element `(i,j)` is computed by one thread in one visit: lane `i % 128` of the CTA whose tile holds it, at the strip and
word of its column. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Output

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem stores_form : (List.range 4).all (fun s => (List.range 4).all fun q =>
    (match program.body[(sheet s).store+q]? with
      | some (none,.st .weak (.sp .shared) 4 _ xs) => xs == (List.range 4).map fun j => .reg ((sheet s).pair+(4*q+j))
      | _ => false)) = true := by by_reduction
theorem stores_end : (List.range 4).all (fun s => (List.range 4).all fun q =>
    Cells.under Cells.anywhere ((sheet s).store+q) 1852) = true := by by_reduction
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Cells.Full v win) {t : Thread ℓ} {i k s q j : Nat}
include F

/-- A finished thread has made each store of each visit. -/
theorem store_at (four : 4 ≤ t.2.val/32) (hs : s < 4) (hq : q < 4) (close : Cells.Event v t 1852 i k) :
    ∃ k', Cells.Event v t ((sheet s).store+q) i k' := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp stores_end s (List.mem_range.mpr hs)) q (List.mem_range.mpr hq)
  have small : 1130 ≤ (sheet s).store+q ∧ (sheet s).store+q < 1852 := by
    have : ∀ s < 4, 1130 ≤ (sheet s).store ∧ (sheet s).store+3 < 1852 := by decide
    have := this s hs; omega
  obtain ⟨k',_,e⟩ := close.back F.real (Cells.follows t) (Cells.epilogue h four) ok small.2 le_rfl small.1
  exact ⟨k',e⟩

/-- The word a store puts is its register's. -/
theorem put (hs : s < 4) (hq : q < 4) (hj : j < 4) (at_ : Cells.Event v t ((sheet s).store+q) i k) :
    ∃ st fp w, v.name st = .own t k 0 j ∧ G.ev st = .own t (t,k) 0 (.acc ⟨fp,.write .weak (w%2^32)⟩) ∧
      ((v.run t).st k).regs ((sheet s).pair+(4*q+j)) = some w := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp stores_form s (List.mem_range.mpr hs)) q (List.mem_range.mpr hq)
  split at ok <;> try contradiction
  rename_i x xs site
  have regs := by simpa using ok
  have row := List.getElem?_eq_getElem at_.live
  have good := F.real t row
  obtain ⟨⟨⟩,step⟩ := Flow.took (by rw [at_.line]; exact site) rfl good.fault good
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,ls,hls,ws,hws,eq,_⟩ := step
  have wide : xs.length = 4 := by rw [regs]; rfl
  have n₁ : ls.length = 4 := by
    unfold Env.elems at hls
    obtain ⟨_,_,hls⟩ := Option.bind_eq_some_iff.mp hls
    rw [(mapM_getElem? hls).1,List.length_range,wide]
  obtain ⟨n₂,each⟩ := mapM_getElem? hws
  have hx : xs[j]? = some (.reg ((sheet s).pair+(4*q+j))) := by rw [regs]; simp [hj]
  have hw := each j
  rw [hx] at hw
  obtain ⟨w,at_w⟩ : ∃ w, ws[j]? = some w := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have hl := List.getElem?_eq_getElem (show j < ls.length by omega)
  have at' : (((runs t)[k]'at_.live).own[0]?).bind (·[j]?) = some (.acc ⟨ls[j]'(by omega),.write .weak (w%2^32)⟩) := by
    rw [← eq]
    simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map]
    have z : (ls.zip ws)[j]? = some (ls[j]'(by omega),w) := List.getElem?_zip_eq_some.mpr ⟨hl,at_w⟩
    rw [z]
    rfl
  obtain ⟨st,pos,ev⟩ := Cells.emitted F.total row at'
  exact ⟨st,_,w,pos,ev,by rw [at_w] at hw; exact hw⟩

omit F in
/-- The half tile of a CTA in a visit. -/
def Tiled (v : View h runs G) (u : Fin ℓ.nctas) (i r n : Nat) : Prop :=
  ∀ t : Thread ℓ, t.1 = u → 4 ≤ t.2.val/32 → Defined.Tile.mine ℓ u (Defined.Tile.site v t i).1 (Defined.Tile.site v t i).2 = (r,n)

/-- What is asked of the scales: a thread's two scale registers at a store hold what it read of the launch's floats. -/
def ScalesOf (v : View h runs G) : Prop := ∀ {t : Thread ℓ} {i k s q e r n : Nat} {st : E} {x : Ev Loc}, 4 ≤ t.2.val/32 → s < 4 → q < 4 → e < 32 →
  Cells.Event v t ((sheet s).store+q) i k → G.ev st = .own t (t,k) 0 x → Tiled v t.1 i r n →
  128*r+t.2.val%128 < M ℓ → 128*n+32*s+e < N ℓ → ∃ a b y z, Earlier G a st ∧ Earlier G b st ∧ G.rv a = .num y ∧ G.rv b = .num z ∧
    ((v.run t).st k).regs rowScale = some y ∧ ((v.run t).st k).regs (colScale e) = some z ∧
    (∀ x < 4, Supplied G a x (scale ℓ (word ℓ 1280 8) (word ℓ 1288 1 == 1) (128*r+t.2.val%128) x)) ∧
    ∀ x < 4, Supplied G b x (scale ℓ (word ℓ 1296 8) (word ℓ 1304 1 == 1) (128*n+32*s+e) x)

/-- What is asked of the bytes: each stored half-word is copied to its element of the output and stays there. -/
def BytesOf (v : View h runs G) : Prop := ∀ {t : Thread ℓ} {i k s q j e r n x : Nat} {st : E}, 4 ≤ t.2.val/32 → s < 4 → q < 4 → j < 4 → e < 2 → x < 2 →
  (∀ t' : Thread ℓ, t'.1 = t.1 → 4 ≤ t'.2.val/32 → ∃ k', Cells.Event v t' 1852 i k') → Cells.Event v t ((sheet s).store+q) i k → v.name st = .own t k 0 j →
  Tiled v t.1 i r n → 128*r+t.2.val%128 < M ℓ → 128*n+32*s+(2*(4*q+j)+e) < N ℓ →
  ∃ l l' w', ℓ.allocLoc 1 (tensor ℓ program 1664 + 2*(N ℓ*(128*r+t.2.val%128)+(128*n+32*s+(2*(4*q+j)+e))) + x) = some l ∧
    (G.fp st)[2*e+x]? = some l' ∧ Relation.ReflTransGen (Copies G) (st,l') (w',l) ∧ G.Writes w' ∧ ∀ w'', G.In w'' l → ¬G.co w' w''

/-- What is asked of the multiplies: the last one of a visit that the epilogue finishes has summed all `K` terms of the
visit's block. -/
def SumsOf (v : View h runs G) (win : Nat → Nat → Fin 32) : Prop := ∀ {u : Fin ℓ.nctas} {m : Thread ℓ} {i k q r n : Nat} {w f : E},
  (∀ t' : Thread ℓ, t'.1 = u → 4 ≤ t'.2.val/32 → ∃ k', Cells.Event v t' 1852 i k') → Cells.Final v win u m i k → q < 2 → Cells.half ℓ m.1 q = u → Cells.Issue v m k q (.mma (128*(i%4)) (256,128)) f → G.issueOf w = some f → G.Writes w →
  Tiled v u i r n → ∃ p, K ℓ ≤ 32*p ∧ Summed ℓ program G r n p w

omit F in
/-- The cells of an accumulator, row by row. -/
theorem slot_get {u m r c c' : Nat} (hr : r < 128) (hc : c < 128) (eq : c' = 128*m+c) : (Cells.slot u m)[128*r+c]? = some (.cell u r c') := by
  subst eq
  have all : ∀ k, ((List.range k).flatMap fun r => (List.range 128).map fun j => Loc.cell u r (128*m+j)).length = 128*k := by
    intro k
    simp [List.length_flatMap,Nat.mul_comm]
  have go : ∀ k, r < k → ((List.range k).flatMap fun r => (List.range 128).map fun j => Loc.cell u r (128*m+j))[128*r+c]? = some (.cell u r (128*m+c)) := by
    intro k lt
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ (n := k),List.flatMap_append]
      rcases Nat.lt_or_ge r k with a|a
      · rw [List.getElem?_append_left (by rw [all]; omega)]
        exact ih a
      obtain rfl : r = k := by omega
      rw [List.getElem?_append_right (by rw [all]; omega),all]
      simp [hc]
  exact go 128 hr

variable {S : Thread ℓ → State}

/-- **Every element of the output**, from those three. -/
theorem element (last : ∀ t, (v.run t).st (runs t).length = S t)
    (fate : ∀ t, Exited (Prog.env (ℓ.prog program) t) (S t) ∨ ∃ t' i, (ℓ.prog program).Cancels runs t' i (ℓ.clusters.clu t.1))
    (scales : ScalesOf v) (bytes : BytesOf v) (sums : SumsOf v win) {i j : Nat} (hi : i < M ℓ) (hj : j < N ℓ) : Element ℓ program G i j := by
  obtain ⟨u,vis,C,index,all⟩ := worked F last fate (r := i/128) (n := j/128) (by unfold tilesM; omega) (by unfold tilesN; omega)
  have size := Scheduler.threads h
  let t : Thread ℓ := (u,⟨128+i%128,by rw [size]; omega⟩)
  have four : 4 ≤ t.2.val/32 := by change 4 ≤ (128+i%128)/32; omega
  have lane : t.2.val%128 = i%128 := by change (128+i%128)%128 = _; omega
  have tiled : Tiled v u vis (i/128) (j/128) := fun t' cta four' => (all t' cta four').2.2.1
  have ends (t' : Thread ℓ) (cta : t'.1 = u) (four' : 4 ≤ t'.2.val/32) : ∃ k', Cells.Event v t' 1852 vis k' :=
    closed four' (all t' cta four').1 (all t' cta four').2.1
  -- the strip, the store, the word and the half
  let s := j%128/32
  let e := j%32
  let q := e/2/4
  let p := e/2%4
  have hs : s < 4 := by omega
  have he : e < 32 := by omega
  have hq : q < 4 := by omega
  have hp : p < 4 := by omega
  have split_ : 2*(4*q+p)+j%2 = e := by omega
  obtain ⟨k₀,close⟩ := ends t rfl four
  obtain ⟨k,at_⟩ := store_at F four hs hq close
  obtain ⟨st,fp,w,name,ev,reg⟩ := put F hs hq hp at_
  obtain ⟨xv,y,z,w',m,n,rx,ry,rz,rw',gm,gn,gr⟩ := word_half (Full.out F) hs hq hp (Nat.mod_lt j (by decide : 0 < 2)) at_.live at_.line
  rw [split_] at rx rz
  obtain rfl := Option.some.inj (reg.symm.trans rw')
  obtain ⟨g₁,g₂,num,k₁,before,_,issue,evc,rx',mm,k₂,sum,q',f,fin,rf,ww,half,two,isw,iw,fpw⟩ := sum_read F four hs hq at_ he
  obtain rfl := Option.some.inj (rx.symm.trans rx')
  have row_ : 128*(i/128)+t.2.val%128 = i := by rw [lane]; omega
  have col_ : 128*(j/128)+32*s+e = j := by omega
  obtain ⟨a',b',y',z',ea,eb,va,vb,ry',rz',sa,sb⟩ := scales four hs hq he at_ ev tiled (by rw [row_]; exact hi) (by rw [col_]; exact hj)
  obtain rfl := Option.some.inj (ry.symm.trans ry')
  obtain rfl := Option.some.inj (rz.symm.trans rz')
  rw [row_] at sa
  rw [col_] at sb
  obtain ⟨q₂,enough,summed⟩ := sums ends fin two half isw iw ww tiled
  have cl : C = clusterOf ℓ i j := by
    rw [index]; unfold clusterOf
    simp only [show i/128/2 = i/256 by omega,show j/128/2 = j/256 by omega]
  refine ⟨st,w%2^32,by simp [Exec.wv,Exec.acc?,ev,Op.mapR],?_,fun x hx => ?_,g₁,a',b',xv,y,z,?_,ea,eb,?_,va,vb,?_,?_,sa,sb⟩
  · rw [← cl]; exact given F (Cells.epilogue h four) at_ (all t rfl four).2.2.2 ev
  · obtain ⟨l,l',w',at_l,at_l',chain,wr,lasts⟩ := bytes four hs hq hp (Nat.mod_lt j (by decide : 0 < 2)) hx ends at_ name tiled
      (by rw [row_]; exact hi) (by rw [split_,col_]; exact hj)
    rw [split_,row_,col_] at at_l
    exact ⟨l,l',w',at_l,at_l',chain,wr,lasts⟩
  · exact .inr ⟨g₂,by rw [Exec.issueOf,evc],v.index.part.events.order issue.2 ev (.inl before)⟩
  · simp [Exec.rv,Exec.acc?,evc,Op.rv?]
  · refine ⟨m,n,gm,gn,?_⟩
    have same : bits (w%2^32) (16*(j%2)) 16 = bits w (16*(j%2)) 16 := by
      rcases Nat.mod_two_eq_zero_or_one j with e|e <;> rw [e] <;> simp only [bits] <;> omega
    rw [same]
    exact gr
  refine ⟨q₂,sum,.cell u (i%128) (128*(vis%4)+32*s+e),enough,summed,?_,?_,?_⟩
  · rw [fpw]
    exact slot_get (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega)
  · rw [Exec.fp,evc]; change [Loc.cell u (t.2.val%128) _] = _; rw [lane]
  change G.rf sum (.cell u (t.2.val%128) _) g₁ at rf
  rwa [lane] at rf

end Lachesis.Gemm.Result
