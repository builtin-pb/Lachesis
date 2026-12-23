import Proofs.Snapshot.Fp8Gemm.Defined.Descriptors

/-! # Every multiply an MMA warp issues has a step -/
namespace Lachesis.Gemm.Defined.Mma
open Front Project Project.Defined Flow

variable {ℓ : KLaunch} {a b c : Nat} {t : Thread ℓ} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) {k : Nat}

local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

theorem cursor (live : k ≤ (runs t).length) {b : Nat × Nat × Nat × Nat} (hb : b ∈ cursors) (lo : b.1 < ((v.run t).st k).pc)
    (hi : ((v.run t).st k).pc ≤ b.2.1) : ∃ n < b.2.2.2, ((v.run t).st k).regs b.2.2.1 = some n := by
  have ok := List.all_eq_true.mp held b hb
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨used,form⟩,size⟩,cert⟩,free⟩ := ok
  obtain ⟨j,lt,pc,_,keep⟩ := Interval.source (v.run t) cert (by rw [v.start]; rfl) live lo hi
  obtain ⟨ρ,fix,_,holds⟩ := Traffic.atState h (v.run t) (v.start t) (by omega : j ≤ (runs t).length)
  obtain ⟨g,i,site,_,same⟩ := ((v.run t).step (List.getElem?_eq_getElem (by omega : j < (runs t).length))).frame
  refine ⟨ρ (b.2.2.1+1),size ▸ fix.bounded _,?_⟩
  change program.body[_]? = _ at site
  rw [pc] at site
  rw [site] at free
  rw [keep _ List.mem_cons_self,same _ (by simpa using free),holds _ (by rw [pc]; exact used),form]
  rfl

/-- What each multiply issues, once every step before it had one: its accumulator is the ring's cursor. -/
theorem operation (zero : ((v.run t).st k).regs 683 = some 0) (live : k ≤ (runs t).length)
    (good : ∀ j < k, Ready (Eₜ) ((v.run t).st j)) {p a' b' i z e : Nat} (hf : (p,a',b',i,z,e) ∈ factors)
    (pc : ((v.run t).st k).pc = p) (flag : (((v.run t).st k).regs e).isSome) :
    program.body[p]? = some (none,.mma .f8f6f4 (.reg 742) 0 (.reg a') none (.reg b') (.reg i) (List.replicate 8 (.reg z)) none (.reg e)) ∧
    ∃ m < 4, ∃ x y w, ((v.run t).st k).regs 715 = some m ∧ roomy 128 x ∧ roomy 64 y ∧ ((v.run t).st k).regs e = some w ∧
      Env.mmaOf Eₜ ((v.run t).st k) .f8f6f4 (.reg 742) 0 (.reg a') none (.reg b') (.reg i) (List.replicate 8 (.reg z)) none (.reg e) =
        some (product (128*m) x y (w != 0)) := by
  have ok := List.all_eq_true.mp sitesFormed _ hf
  simp only [formed,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨site,ta,ha,oka⟩,tb,hb,okb⟩,hd⟩,hi⟩,hz⟩ := ok
  have range : 916 ≤ p ∧ p ≤ 985 := (by decide : ∀ x ∈ factors, 916 ≤ x.1 ∧ x.1 ≤ 985) _ hf
  obtain ⟨n,hn,at717⟩ := cursor v live (t := t) (hb := (by decide : ((895,985,752,8) : Nat × Nat × Nat × Nat) ∈ cursors)) (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨m,hm,at680⟩ := cursor v live (t := t) (hb := (by decide : ((880,1002,715,4) : Nat × Nat × Nat × Nat) ∈ cursors)) (by dsimp only; omega) (by dsimp only; omega)
  replace hn : n < 8 := hn
  replace hm : m < 4 := hm
  have hr := h.rank_lt t.1
  have small : (Eₜ).window < 2^56 := (Traffic.config h (u := t.1) (t := t.2)).small
  have value {ρ : Valuation} {leaf : List Nat} {d : Nat} {tm : Term} (win : ρ windowVar = (Eₜ).window)
      (leaves : ∀ r ∈ leaf, ((v.run t).st k).regs r = some (ρ r)) (hd : resolve program.body [1002,1024] p leaf 20 d = some tm) :
      ((v.run t).st k).regs d = some (tm.eval ρ) :=
    resolve.sound (by rw [v.start]; rfl) live good small win pc leaves d tm hd
  have va := value (ρ := inputs R n) rfl (by intro r hr; cases List.mem_singleton.mp hr; exact at717) ha
  have vb := value (ρ := inputs R n) rfl (by intro r hr; cases List.mem_singleton.mp hr; exact at717) hb
  have vd := value (ρ := fun v => if v = windowVar then (Eₜ).window else if v = 715 then m else 0) (by simp) (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact at680
    exact zero) hd
  have vi := value (ρ := fun _ => (Eₜ).window) rfl (by simp) hi
  have vz := value (ρ := fun _ => (Eₜ).window) rfl (by simp) hz
  have ra := List.all_eq_true.mp (List.all_eq_true.mp oka R (List.mem_range.mpr hr)) n (List.mem_range.mpr hn)
  have rb := List.all_eq_true.mp (List.all_eq_true.mp okb R (List.mem_range.mpr hr)) n (List.mem_range.mpr hn)
  replace vd : ((v.run t).st k).regs 742 = some (128*m) := by
    rw [vd]
    change some ((((m <<< Nat.min (7 % 2^32) 32) % 2^32) + 0) % 2^32) = _
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp flag
  refine ⟨site,m,hm,_,_,u,at680,ra,rb,hu,?_⟩
  have form : IDesc.of 270532624 = some ⟨1,0,0,false,false,128,256,false⟩ := by rfl
  simp only [Term.eval] at vi vz
  have masks : (List.replicate 8 (Src.reg z)).mapM (((v.run t).st k).val Eₜ) = some (List.replicate 8 0) := by
    simp [List.replicate,TState.val,vz]
  simp only [Env.mmaOf,TState.val,va,vb,vd,vi,hu,form,masks,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rw [show tmemAt (128*m) 0 0 = 128*m by unfold tmemAt; omega]
  rfl

/-- Each multiply has a step, once every step before it had. -/
theorem multiply (zero : ((v.run t).st k).regs 683 = some 0) (live : k ≤ (runs t).length)
    (good : ∀ j < k, Ready (Eₜ) ((v.run t).st j)) {p a' b' i z e : Nat} (hf : (p,a',b',i,z,e) ∈ factors)
    (pc : ((v.run t).st k).pc = p) (flag : (((v.run t).st k).regs e).isSome) :
    ∃ op, program.body[p]? = some (none,op) ∧ Can Eₜ ((v.run t).st k) op := by
  obtain ⟨site,m,hm,_,_,_,_,ra,rb,_,op⟩ := operation v zero live good hf pc flag
  exact ⟨_,site,can h (by omega) (by omega) ra rb op⟩

end Lachesis.Gemm.Defined.Mma
