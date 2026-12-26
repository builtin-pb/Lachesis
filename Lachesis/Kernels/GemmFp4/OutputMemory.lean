import Kernels.GemmFp4.StageSafe

/-! # Overlapping strip copies agree on every bit -/
namespace Lachesis.GemmFp4.Stage
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c i' V V' c' o : Nat} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name)

  {p p' : Spot} {j k q q' : Nat} {r r' : StepOut Loc}
  {s t' : Thread ℓ} {x y z : E} {l : Loc} {ls ld : List Loc}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)
  {g' x' y' : E} {ls' ld' : List Loc}

/-! ## Two lanes write one number -/

/-- A number is its bytes. -/
theorem bytes_eq {n n' k : Nat} (hn : n < 2^(8*k)) (hn' : n' < 2^(8*k)) (all : ∀ i < k, bits n (8*i) 8 = bits n' (8*i) 8) : n = n' := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 8*k
  · have := congrArg (Nat.testBit · (b%8)) (all (b/8) (by omega))
    simp only [bits,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.mod_lt b (show 8 > 0 by decide),decide_true,Bool.true_and] at this
    rwa [show b%8 + 8*(b/8) = b by omega] at this
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn' (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- **Reads of the same data bytes from the same stores return one number.** -/
theorem reads_agree {r r' : E} (ad : X.Admitted) (rd : X.Reads r) (rd' : X.Reads r') (fp : X.fp r = X.fp r') (byte : ∀ l, X.In r l → (X.space l).bits = 8)
    (num : ∀ w l, X.rf w l r → X.rf w l r' ∧ ∃ n, X.wv w = .num n) : X.rv r = X.rv r' ∧ ∃ n, X.rv r = .num n := by
  have one {w l} (h : X.rf w l r') : X.rf w l r := by
    obtain ⟨w',h'⟩ := ad.wf.rf_total r l rd (by have := (ad.wf.rf_wf _ _ _ h).2.2.2; rwa [Exec.In,fp])
    rwa [ad.wf.rf_unique _ _ _ _ h (num _ _ h').1]
  have data {w l} (h : X.rf w l r) : (X.wv w).obj = false := by obtain ⟨_,n,e⟩ := num w l h; rw [e]; rfl
  have width {fp : List Loc} (all : ∀ l ∈ fp, (X.space l).bits = 8) : (fp.map fun l => (X.space l).bits).sum = 8 * fp.length := by
    induction fp with
    | nil => rfl
    | cons a fp ih => rw [List.map_cons,List.sum_cons,all a (.head _),ih fun l m => all l (.tail _ m),List.length_cons]; omega
  have byte' : ∀ l ∈ X.fp r, (X.space l).bits = 8 := byte
  rcases ad.wf.rv_wf r rd with ⟨o,w,l,h,e⟩ | ⟨⟨n,hn,lt⟩,parts⟩
  · rw [e,data h] at o; cases o
  rcases ad.wf.rv_wf r' rd' with ⟨o,w,l,h,e⟩ | ⟨⟨n',hn',lt'⟩,parts'⟩
  · rw [e,data (one h)] at o; cases o
  rw [width byte'] at lt
  rw [← fp,width byte'] at lt'
  refine ⟨?_,n,hn⟩
  rw [hn,hn']
  congr 1
  refine bytes_eq lt lt' fun i hi => ?_
  have hl := List.getElem?_eq_getElem hi
  have mem := List.getElem_mem hi
  generalize (X.fp r)[i] = l at hl mem
  obtain ⟨w,h⟩ := ad.wf.rf_total r l rd mem
  obtain ⟨h',k,hk⟩ := num w l h
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (ad.wf.rf_wf _ _ _ h).2.2.1
  have a := (parts w l h).2 i j (bits k (8*j) 8) hl hj (by rw [hk,byte' l mem]; rfl)
  have b := (parts' w l h').2 i j (bits k (8*j) 8) (fp ▸ hl) hj (by rw [hk,byte' l mem]; rfl)
  rw [hn,byte' l mem] at a
  rw [hn',byte' l mem] at b
  exact (Option.some.inj a).trans (Option.some.inj b).symm

include a h hr hx ad named inj cover in
/-- **The copies of one strip write one number over the same bytes.** -/
theorem same_write (A : Taken X runs name t V m g x y ls ld) (B : Taken X runs name t' V n g' x' y' ls' ld') (cta : t.1.val = t'.1.val) : X.SameWrite y y' := by
  obtain ⟨z,ex⟩ := A.read
  obtain ⟨z',ex'⟩ := B.read
  have ey := A.write
  have ey' := B.write
  have p := pair_of cta
  have rk : rank t = rank t' := by unfold rank; rw [cta]
  have co : corner ℓ t V = corner ℓ t' V := by unfold corner; rw [p,rk]
  obtain ⟨ps,hps,hls,hld⟩ := A.from'
  obtain ⟨ps',hps',hls',hld'⟩ := B.from'
  rw [← co,← rk] at hps'
  obtain rfl := Option.some.inj (hps.symm.trans hps')
  obtain rfl : ls = ls' := by rw [hls,hls',cta,rk]
  obtain rfl := Option.some.inj (hld.symm.trans hld')
  have rd : X.Reads x := by rw [Exec.Reads,Exec.acc?,ex]; rfl
  have rd' : X.Reads x' := by rw [Exec.Reads,Exec.acc?,ex']; rfl
  have fx : X.fp x = ls := by rw [Exec.fp,ex]
  have fx' : X.fp x' = ls := by rw [Exec.fp,ex']
  have where' {l} (hl : X.In x l) : ∃ o, l = octet t.1 o := by obtain ⟨j,_,e⟩ := A.stage l (by rwa [Exec.In,fx] at hl); exact ⟨_,e⟩
  obtain ⟨same,k,hk⟩ := reads_agree ad rd rd' (fx.trans fx'.symm) (fun l hl => by obtain ⟨o,rfl⟩ := where' hl; rw [(octet_home hx _ _).1]; rfl) fun w l rf => by
    obtain ⟨_,_,aw,at_⟩ := ad.wf.rf_wf _ _ _ rf
    obtain ⟨o,rfl⟩ := where' at_
    obtain ⟨s,c,i,q,K,_⟩ := A.source a h hr hx ad named inj cover rf
    obtain ⟨w',rf'⟩ := ad.wf.rf_total x' _ rd' (by rw [Exec.In,fx',← fx]; exact at_)
    obtain ⟨s',c',i',q',K',_⟩ := B.source a h hr hx ad named inj cover rf'
    obtain rfl := K.one inj h K' aw (ad.wf.rf_wf _ _ _ rf').2.2.1
    obtain ⟨_,ew⟩ := K.ev
    exact ⟨rf',_,by simp [Exec.wv,Exec.acc?,ew,Op.mapR]; rfl⟩
  have wy : X.wv y = X.rv x := by simp [Exec.wv,Exec.acc?,ey]
  have wy' : X.wv y' = X.rv x' := by simp [Exec.wv,Exec.acc?,ey']
  refine ⟨⟨by rw [Exec.Writes,Exec.acc?,ey]; rfl,by rw [Exec.Reads,Exec.acc?,ey]; simp [Op.reads]⟩,⟨by rw [Exec.Writes,Exec.acc?,ey']; rfl,by rw [Exec.Reads,Exec.acc?,ey']; simp [Op.reads]⟩,
    by rw [Exec.fp,Exec.fp,ey,ey'],by rw [wy,wy',same],by rw [wy,hk]⟩

/-! ## The tensors are settled -/

/-- The output is apart from the inputs. -/
theorem not_input (h : Contract ℓ text.program) (a : Within t V n) (b : Input ℓ n) : False := by
  obtain ⟨x,y,w,hw,hx,hy,_,_,_,_,rfl⟩ := a.made
  obtain ⟨z,mem,lo,hi⟩ := b
  have apart := h.apart z mem
  unfold Front.Apart written at apart
  unfold element at lo hi
  dsimp only at apart
  have := Nat.mul_le_mul_right (N ℓ) (show y + 1 ≤ M ℓ from hy)
  rw [Nat.succ_mul] at this
  rw [Nat.mul_assoc] at apart
  omega


end Lachesis.GemmFp4.Stage
#print axioms Lachesis.GemmFp4.Stage.same_write
