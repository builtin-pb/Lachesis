import Kernels.GemmFp4.ElementsStore
import Kernels.GemmFp4.ElementsLoad
import Kernels.GemmFp4.ElementsBytes
import Kernels.GemmFp4.Origin

/-! # From one output element to the input and accumulator events that produced it -/
namespace Lachesis.GemmFp4.Elements
open Front Static Warp Exec Stage
open Flow (Took State)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {nm : E → Name (Thread ℓ) Loc}
  (adm : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs G) (ad : G.Admitted)
  (key : ∀ e, (ℓ.prog text.program).evAt runs (nm e) = some ((G.ev e).mapE nm))
  (inj : Function.Injective nm)
  (total : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, nm e = v)
  {y : Val}
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g g' x c w : E} {o o' : AsyncOp} {r r' : StepOut Loc}


include adm h hr hx ad
theorem origin (complete : (ℓ.prog text.program).Complete runs) (hi : i < M ℓ) (hj : j < N ℓ) :
    ∃ s f a w u x y, GemmFp4.Origin ℓ text.program G i j s f a w u x y := by
  obtain ⟨nm,inj,total,key,_⟩ := id hx
  have done : Finishes ℓ runs := fun t => (complete_path adm h hr complete hx ad t).choose_spec.1
  obtain ⟨t,V,S⟩ := seat h hi hj
  obtain ⟨T,_,trace⟩ := complete_path adm h hr complete hx ad t
  have lane : t.2.val < 128 := by rw [S.lane]; exact Nat.mod_lt _ (by decide)
  have low : kind t < 4 := by unfold kind; split_ifs <;> omega
  -- the store's line `c`, its word `d`, the half and the number of the strip
  obtain ⟨e,he⟩ : ∃ e, e = j % 32 := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = e / 8 := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = e % 8 / 2 := ⟨_,rfl⟩
  have number : 2 * (4*c+d) + j % 2 = e := by omega
  obtain ⟨q,hq⟩ : ∃ q, rows[c]? = some q := ⟨_,List.getElem?_eq_getElem (show c < 4 by omega)⟩
  have mem := List.mem_of_getElem? hq
  obtain ⟨a,ha,op,at_⟩ := (made_out (t := t) (win := wins ℓ t) (p := strips V q) (List.mem_append_left _ mem)).mpr
    ⟨V,S.inside,rfl,low,fun no => absurd no ((by decide : ∀ q ∈ rows, q ∉ shipping) q mem)⟩
  obtain ⟨m,r,D⟩ := did adm h hr hx ad done (p := a.spot) ⟨a,ha,op,rfl⟩
  rw [at_] at D
  obtain ⟨s,K,⟨_,evs⟩,value⟩ := stored_word (i := d) adm h key total trace D hq (by omega)
  -- what it computed
  have here : Passed t (strips V q) m := D.slot.imp fun _ x => ⟨x.1,x.2.2⟩
  have turn : V / 8 < turns ℓ (pair t) := by have := S.inside; omega
  obtain ⟨m₀,m₁,x,y,w,A₀,A₁,xreg,hy,hw,scaled⟩ := half_word trace (i := V/8) (k := V%8) low turn (Nat.mod_lt _ (by decide)) ((by decide : ∀ q ∈ rows, 812 ≤ q) q mem) rfl here
    (P := 4*c+d) (h := j%2) (by omega) (Nat.mod_lt _ (by decide))
  obtain ⟨r₀,D₀,run₀⟩ := A₀.did adm h trace (show 738 ∈ [147,738] by decide)
  obtain ⟨r₁,D₁,run₁⟩ := A₁.did adm h trace (show 147 ∈ [147,738] by decide)
  obtain ⟨f,g,x',t',sum,hg,iss,fpf,rvf,hx',rf,same,last⟩ := strip_loaded adm h hr hx ad key inj total low D₀ (Nat.mod_lt _ (by decide)) run₀ (e := e) (by omega)
  obtain ⟨b,y',⟨_,evb⟩,rvb,hy',len,bytes⟩ := alpha_loaded adm h hr hx ad key inj total D₁ run₁
  rw [show 685 + 2*(4*c+d) + j%2 = 685 + e by omega,hx'] at xreg
  obtain rfl := Option.some.inj xreg
  obtain rfl := Option.some.inj (hy'.symm.trans hy)
  have corner : Stage.corner ℓ t V = (j - e,i - i % 128) := by
    have := S.rows; have := S.cols; have := S.strip
    unfold Stage.corner; rw [Prod.mk.injEq]; omega
  have mine : 2 * pair t' + rank t = t.1.val := by rw [same]; exact own_eq t
  have col : 208 * (V/8 % 2) + 32 * strip (V/8) (V%8) + e = 208 * (V/8 % 2) + j % 256 := by have := S.strip; omega
  rw [col,S.lane,← mine] at fpf rf
  obtain ⟨two,_,_,_,work⟩ := last
  obtain ⟨chain,where_⟩ := last_sums adm h hr hx ad key inj total two work
  rw [show 2 * tileRow ℓ (pair t') (V/8) + rank t = i/128 by rw [same];exact S.rows,
      show tileCol ℓ (pair t') (V/8) = j/256 by rw [same];exact S.cols] at chain
  refine ⟨s,f,b,sum,_,x',y',value,fun b hb => ?_,?_,
    ⟨.inr ⟨g,iss,?_⟩,rvf,_,where_ _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)),fpf,rf,by rw [hx.space];rfl⟩,
    ⟨?_,rvb,len,bytes⟩,chain⟩
  · obtain ⟨l,l',w',at₁,at₂,copy,wr,final⟩ := shipped adm h hr hx ad key inj total done K (j := 2*(j%2)+b) (by omega) (by rw [corner]; dsimp only; omega) (by rw [corner,S.lane]; dsimp only; omega)
    refine ⟨l,l',w',?_,at₂,copy,wr,final⟩
    rw [← at₁,corner,S.lane]
    congr 1
    unfold Stage.element written
    dsimp only
    rw [show j - e + 8*c + (4*d + (2*(j%2)+b))/2 = j by omega,show i - i%128 + i%128 = i by omega,show (2*(j%2)+b)%2 = b by omega,Nat.mul_comm i]
    omega
  · have : bits (data (T.st m) (halved (4*c+d) + 2) % 2^32) (16*(j%2)) 16 = bits w (16*(j%2)) 16 := by
      rw [show data (T.st m) (halved (4*c+d) + 2) = w by simp only [data,hw,Option.getD_some]]
      unfold bits
      rcases Nat.mod_two_eq_zero_or_one j with e | e <;> rw [e] <;> omega
    rw [this]; exact scaled
  · exact D₀.after hx D (by rw [Spot.lt_def]; have := (by decide : ∀ q ∈ rows, 738 < q) q mem; unfold strips; dsimp only; omega) hg evs
  · exact D₁.after hx D (by rw [Spot.lt_def]; exact .inl Nat.one_pos) evb evs


end Lachesis.GemmFp4.Elements
#print axioms Lachesis.GemmFp4.Elements.origin
