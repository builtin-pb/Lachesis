import Kernels.GemmFp4.SumsUnits

/-! # Coherence of each scale copy and the bytes packed into it -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Cells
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
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b p : Nat} {p' : Spot}
  {e f g g' x y w : E} {o : Nat} {X Y : Access Loc E .unit} {r r' : StepOut Loc}


include key in
theorem Did.writer (d : Did runs t p' m r) (nx : nm x = .unit t m q p) (wr : G.Writes x) :
    ∃ us b, r.unit[q]? = some us ∧ us[p]? = some b ∧ b.op.writes := by
  obtain ⟨b,g,X,hb,_,ev,_,op⟩ := d.unit key nx
  obtain ⟨us,hu,hb⟩ := Option.bind_eq_some_iff.mp hb
  refine ⟨us,b,hu,hb,?_⟩
  rw [← writes_mapR (Name.unit (L := Loc) t m q),← op,writes_mapR]
  exact (unit_writes ev).mp wr

include adm h hr hx ad key inj total in
/-- **A cell's read takes the write `x` of its own turn or the last before it**, where every other write of the turns from `x`'s to the
read's comes before `x`, after the read, or is not what the read took. -/
theorem turn_source {a b : Nat} (ax : Of G runs nm u a b n x) (ay : Of G runs nm u a b m y) (wx : G.Writes x) (ne : x ≠ y)
    (go : G.BaseCause x y) (rf : G.rf w (.cell u a b) y)
    (rest : ∀ k, Of G runs nm u a b k w → G.Writes w → n ≤ k → k ≤ m → w = x ∨ G.BaseCause w x ∨ G.BaseCause y w) : w = x := by
  obtain ⟨ww,rd,aw,_⟩ := ad.wf.rf_wf _ _ _ rf
  have c := go.cause ne (ax.generic hx) (ay.generic hx)
  have tn := tenure adm h hr hx ad key inj total
  obtain ⟨k,aw'⟩ := Cells.used adm h hr hx ad key aw (use_source adm h hr hx ad key inj tn ay.moves_data rf)
  by_contra no
  have wy : w ≠ y := fun e => ad.rf_self (e ▸ rf) (Reads.not_init rd)
  have early (p : G.BaseCause w x) : False :=
    ad.no_read_overwritten rf wx ax.here (Ne.symm no) ne c
      (ad.co_of_cause ww wx ⟨_,aw,ax.here⟩ no (p.cause no (aw'.generic hx) (ax.generic hx)))
  have late (p : G.BaseCause y w) : False := ad.not_cause_rf rf (p.cause wy.symm (ay.generic hx) (aw'.generic hx))
  rcases lt_or_ge k n with lt | ge
  · exact early (order adm h hr hx ad key inj total lt aw' ax (.inl ww))
  rcases lt_or_ge m k with lt | le
  · exact late (order adm h hr hx ad key inj total lt ay aw' (.inr ww))
  rcases rest k aw' ww ge le with e | c | c
  · exact no e
  · exact early c
  · exact late c

/-! ## The factors -/

theorem chunkAt_get {b c : Nat} (hp : p < 32) (hc : c < 16) : (chunkAt u b)[16 * p + c]? = some (octet u (b + 16 * p + c)) :=
  grid_get (f := fun r c => octet u (b + 16 * r + c)) hp hc
theorem chunkCells_get {a col c : Nat} (hp : p < 32) (hc : c < 4) : (chunkCells u a col)[4 * p + c]? = some (.cell u (32 * a + p) (col + c)) :=
  grid_get (f := fun r j => Loc.cell u (32 * a + r) (col + j)) hp hc

/-- Byte `b` of the factor of row `32a + p` of a chunk is where vLLM's layout puts it. -/
theorem scale_at {base lines y c a b : Nat} (hp : p < 32) (ha : a < 4) (hb : b < 4) :
    (factorAt base lines (K ℓ) (4 * k) y (512 * c + (16 * p + (4 * a + b)))).bind (ℓ.allocLoc 1) = scale ℓ base lines (128 * y + (32 * a + p)) (4 * (4 * k + c) + b) := by
  unfold factorAt scale
  rw [show (512 * c + (16 * p + (4 * a + b))) / 512 = c by omega,show (512 * c + (16 * p + (4 * a + b))) % 512 = 16 * p + 4 * a + b by omega,
    show (128 * y + (32 * a + p)) / 128 = y by omega,show (4 * (4 * k + c) + b) / 4 = 4 * k + c by omega,show (128 * y + (32 * a + p)) % 32 = p by omega,
    show (128 * y + (32 * a + p)) % 128 / 32 = a by omega,show (4 * (4 * k + c) + b) % 4 = b by omega]
  by_cases ok : 4 * k + c < tiles (K ℓ) 64 ∧ y < tiles lines 128
  · rw [ite_eq_left ok,ite_eq_left ok.symm,Option.bind_some]; congr 1; omega
  · rw [ite_eq_right ok,ite_eq_right (fun h => ok h.symm)]; rfl

include h key inj total
/-- **What a copy leaves for its step**: the event that fills the cells of warp `a` in CTA `q`, and the read of the ring it copies. -/
theorem copy_events (D : Did runs t ⟨1,i,1,k,n⟩ m r) {f a : Nat} (at_ : fills[f]? = some n) (hq : q < 2) (ha : a < 4) :
    ∃ w c g z, nm w = .unit t m (4 * q + a) 1 ∧ nm g = .own t m 0 (4 * q + a) ∧ G.ev w = .unit g ⟨chunkCells (2 * pair t + q) a (464 + 4 * f),.copy c⟩ ∧
      G.ev c = .unit g ⟨chunkAt (2 * pair t + q) (chunkOf ((i * steps ℓ + k) % 5) f),.read .weak (.feed .src) z⟩ ∧
      Work G runs nm t i k n (4 * q + a) (.tcCp true) w ⟨chunkCells (2 * pair t + q) a (464 + 4 * f),.copy c⟩ ∧
      Covers (chunkCells (2 * pair t + q) a (464 + 4 * f)) (2 * pair t + q) (fun a' b => a' / 32 = a ∧ 464 + 4 * f ≤ b ∧ b < 464 + 4 * f + 4) ∧
      ∀ x p, nm x = .unit t m (4 * q + a) p → G.Writes x → p = 1 := by
  obtain ⟨on,_,_,few⟩ := fills_line at_
  obtain ⟨lead,_,hk,_⟩ := (feeds_iff (p := ⟨1,i,1,k,n⟩) on).mp D.made
  obtain ⟨s,z,run⟩ := D.took
  rw [fill_call at_] at run
  obtain ⟨own,eight,each⟩ := h.copy_list few run
  have hu := List.getElem?_eq_getElem (l := r.unit) (i := 4 * q + a) (by omega)
  obtain ⟨_,z,list⟩ := each hu
  rw [show 2 * pair t + (4 * q + a) / 4 = 2 * pair t + q by omega,show (4 * q + a) % 4 = a by omega] at list
  obtain ⟨w,g,X,nw,iss,evw,fpw,opw⟩ := D.unit_at key total (j := 1) (by rw [hu,list]; rfl)
  obtain ⟨c,g',nc,iss',evc⟩ := D.feeds' key total (p := 0) (by rw [hu,list]; rfl)
  obtain rfl := inj (iss.trans iss'.symm)
  obtain ⟨fp,op⟩ := X
  obtain ⟨c',op'⟩ := op_copy opw
  dsimp only at op' fpw
  subst op' fpw
  obtain rfl : c' = c := inj ((show nm c' = _ by simpa [Op.mapR] using opw).trans nc.symm)
  refine ⟨w,c',g,z,nw,iss,evw,evc,⟨lead,hk,m,r,g,D,iss,Prog.ev_own key iss (by rw [ownAt,D.row,Option.bind_some,own]; exact replicate_at (by omega)),evw⟩,covers_chunk ha,fun x p name wr => ?_⟩
  obtain ⟨us,b,hu',hb,wr⟩ := D.writer key name wr
  obtain rfl := Option.some.inj (hu.symm.trans hu')
  rw [list] at hb
  rcases p with _ | _ | p <;> simp at hb
  · subst hb; cases wr
  · rfl

include adm hr hx ad
/-- **A cell of factors that a multiply reads holds the four bytes that its step's copy took from the ring**, and those are the launch's. -/
theorem cell_filled (D : Did runs t ⟨1,i,1,k,n⟩ m r) (at_ : sums[j]? = some n) (hq : q < 2) (iss : nm g = .own t m 0 q)
    {c f a b line base lines y' o₀ : Nat} {fp : List Loc} {y : Val} (hf : f < 12) (reads : reader f = j) (ha : a < 128) (hb : b < 4) (hc : c < 4) (ship : line ∈ ships)
    (buf : chunkOf ((i * steps ℓ + k) % 5) f = (slab ((i * steps ℓ + k) % 5) line).1 + 512 * c ∧ (slab ((i * steps ℓ + k) % 5) line).2 = 2048)
    (brings : brought ℓ (pair t) q (i * steps ℓ + k) line = factorAt base lines (K ℓ) (4 * k) y')
    (ev : G.ev x = .unit g ⟨fp,.read .weak (.feed .tmem) y⟩) (here : fp[o₀]? = some (.cell (2 * pair t + q) a (464 + 4 * f + b))) :
    Filled G x o₀ fun d => scale ℓ base lines (128 * y' + (32 * b + a % 32)) (4 * (4 * k + c) + d) := by
  obtain ⟨on,above,_,few⟩ := sums_line at_
  obtain ⟨lead,(hi : i < turns ℓ (pair t)),(hk : k < steps ℓ),_⟩ := (feeds_iff (p := ⟨1,i,1,k,n⟩) on).mp D.made
  obtain ⟨n₁,hn₁⟩ : ∃ n₁, fills[f]? = some n₁ := ⟨_,List.getElem?_eq_getElem (l := fills) hf⟩
  obtain ⟨on₁,late,below,_⟩ := fills_line hn₁
  have before : (⟨1,i,1,k,n₁⟩ : Spot) < ⟨1,i,1,k,n⟩ := by earlier
  obtain ⟨m₁,r₁,_,D₁⟩ := D.prior adm h hr hx ad (((made_mma lead.warp lead.first hi).2 k hk).2 lead.won n₁ on₁) before
  obtain ⟨w,c₀,g₁,z,nw,iss₁,evw,evc,work,cells,only⟩ := copy_events h key inj total D₁ hn₁ hq (a := a / 32) (by omega)
  have workX := D.work h key at_ hq iss ev
  have home : (2 * pair t + q) / 2 = pair t := by omega
  have cell : (chunkCells (2 * pair t + q) (a / 32) (464 + 4 * f))[4 * (a % 32) + b]? = some (.cell (2 * pair t + q) a (464 + 4 * f + b)) := by
    rw [chunkCells_get (Nat.mod_lt _ (by decide)) hb]; congr 2; omega
  have col : 464 + 4 * j ≤ 464 + 4 * f + b ∧ 464 + 4 * f + b < 464 + 4 * j + 4 ∨ 480 + 8 * j ≤ 464 + 4 * f + b ∧ 464 + 4 * f + b < 480 + 8 * j + 8 := by
    unfold reader at reads; split at reads <;> omega
  have inX : G.In x (.cell (2 * pair t + q) a (464 + 4 * f + b)) := by rw [Exec.In,Exec.fp,ev]; exact List.mem_of_getElem? here
  have inW : G.In w (.cell (2 * pair t + q) a (464 + 4 * f + b)) := by rw [Exec.In,Exec.fp,evw]; exact List.mem_of_getElem? cell
  have rdc : G.Reads c₀ := by rw [Exec.Reads,Exec.acc?,evc]; rfl
  have ax : Of G runs nm (2 * pair t + q) a (464 + 4 * f + b) (2 * (i * steps ℓ + k) + 2) x := ⟨inX,ha,.use at_ workX home col ⟨_,rfl⟩⟩
  have aw : Of G runs nm (2 * pair t + q) a (464 + 4 * f + b) (2 * (i * steps ℓ + k) + 1) w :=
    ⟨inW,ha,.fill hn₁ work home (by omega) (by omega) (by rw [Exec.fp,evw]; exact cells) ⟨_,rfl,rdc⟩⟩
  have ww : G.Writes w := by rw [Exec.Writes,Exec.acc?,evw]; rfl
  have rx : G.Reads x := by rw [Exec.Reads,Exec.acc?,ev]; rfl
  have nx : ¬G.Writes x := by rw [Exec.Writes,Exec.acc?,ev]; simp [Op.writes]
  have pipe : G.BaseCause w x := Exec.BasePath.reach (fill_use hx work (reads ▸ workX) before rfl rfl ⟨_,inW,inX⟩)
  obtain ⟨w',rf⟩ := ad.wf.rf_total x _ rx inX
  have source : w' = w := by
    refine turn_source adm h hr hx ad key inj total aw ax ww (fun e => nx (e ▸ ww)) pipe rf fun k' use wr lo hi' => .inl ?_
    obtain ⟨_,_,use⟩ := use
    cases use with
    | sum _ _ _ _ col' => omega
    | load _ _ _ _ _ _ col' => unfold strip at col'; split at col' <;> omega
    | use _ work' _ _ op => obtain ⟨_,op⟩ := op; rw [work'.writes,op] at wr; cases wr
    | @fill t' i' k₂ f' n' z' _ X' at' work' home' unit' col' _ op' =>
      obtain rfl := lead_one lead work'.lead (by omega)
      have same : i' * steps ℓ + k₂ = i * steps ℓ + k := by
        omega
      obtain ⟨rfl,rfl⟩ := step_same work'.step hk same
      obtain rfl : f' = f := by omega
      cases hn₁.symm.trans at'
      obtain ⟨m₂,r₂,g₂,D₂,iss₂,_,ev₂⟩ := work'.made
      obtain ⟨rfl,rfl⟩ := D₂.same D₁
      obtain rfl : z' = 4 * q + a / 32 := by omega
      obtain ⟨_,_,_,name,_⟩ := D₂.hits key iss₂ ev₂
      obtain rfl := only _ _ name wr
      exact inj (name.trans nw.symm)
  subst source
  refine ⟨w',_,c₀,4 * (a % 32) + b,by rw [Exec.fp,ev]; exact here,rf,⟨g₁,_,evw⟩,by rw [Exec.fp,evw]; exact cell,?_,fun d hd => ?_⟩
  · rw [Exec.fp,Exec.fp,evw,evc]
    simp only [chunkAt,chunkCells]
    rw [grid_length (f := fun r c => octet (2 * pair t + q) (chunkOf ((i * steps ℓ + k) % 5) f + 16 * r + c)),
      grid_length (f := fun r j => Loc.cell (2 * pair t + q) (32 * (a / 32) + r) (464 + 4 * f + j))]
  · obtain ⟨start,len⟩ := buf
    have idx : 4 * (4 * (a % 32) + b) + d = 16 * (a % 32) + (4 * b + d) := by omega
    rw [idx]
    have at₀ : (G.fp c₀)[16 * (a % 32) + (4 * b + d)]? = some (octet (2 * pair t + q) ((slab ((i * steps ℓ + k) % 5) line).1 + (512 * c + (16 * (a % 32) + (4 * b + d))))) := by
      rw [Exec.fp,evc]; dsimp only
      rw [chunkAt_get (Nat.mod_lt _ (by decide)) (by omega),start]; congr 2; omega
    have ring : 33792 ≤ (slab ((i * steps ℓ + k) % 5) line).1 := by unfold slab; split <;> dsimp only [bufA,bufB,bufSA,bufSB] <;> omega
    obtain ⟨U,lt,leader⟩ := used_here adm h hr hx ad key inj total D₁ hk iss₁ evc (by omega) (List.mem_of_getElem? at₀) rdc (by rw [Exec.Writes,Exec.acc?,evc]; simp [Op.writes])
    have := U.supplied adm h hr hx ad key inj total leader lt ship (by rw [len]; omega) at₀ rdc
    rwa [show (2 * pair t + q) % 2 = q by omega,brings,scale_at (Nat.mod_lt _ (by decide)) hb hd] at this

end Lachesis.GemmFp4
