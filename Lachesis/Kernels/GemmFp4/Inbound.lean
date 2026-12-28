import Kernels.GemmFp4.Miss

/-! # Neither the buffer filled by a tensor load nor its completion signal can write the base -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (State Took)
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u j : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem Contract.inbound (h : Contract ℓ text.program) {cast : Bool} {i dst a total : Nat} {tile : List Nat} {m : Tmap} {f : Nat → Option Nat}
    (hi : i < 5) (into : 1024 ≤ dst ∧ dst + total ≤ 228352) (placed : (Eₜ).tmap a = some m)
    (box : Lays m (tile.map (toInt 32)) (place (rank t) dst) total f) (hj : j < 4)
    (run : Took Eₜ s (load cast (rank t) i dst a tile) r z) (hit : Touch r (word' u j) true) : False := by
  obtain ⟨told,pick,step⟩ := run
  obtain ⟨win,ad,here,only,names,lands⟩ := h.lands t cast
  have mask : (if cast then some (Src.imm (rank t + 1)) else none).mapM (s.val Eₜ) = some (if cast then some (rank t + 1) else none) := by cases cast <;> rfl
  rw [load,← here] at step
  rcases hit with ⟨st,hs,b,hb,_,_⟩ | ⟨us,hu,b,hb,mem,wr⟩
  · obtain ⟨⟨rest,ho,hr⟩,_⟩ := cpBulk_own step
    rw [ho] at hs
    rcases List.mem_cons.mp hs with rfl|hs
    · obtain ⟨_,_,e⟩ := List.mem_map.mp hb; cases e
    rw [hr st hs] at hb; simp at hb
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨d,a',b',cm,lm,dst',src,mb,msk,unknown,_,all⟩ := bulk_unit step hk
  cases dst'; cases src; cases mb; cases mask.symm.trans msk
  obtain rfl : lm = none := by
    cases lm with
    | none => rfl
    | some l =>
      have no := (unknown l rfl).2.2
      cases placed.symm.trans no
  obtain ⟨_,bad,_⟩ | ⟨sp,ad',bar,ps,ls,ld,lf,at_,copies,_,hd,hz,has,signal,rfl⟩ := all
  · cases bad
  have at_ : (sp,ad') = (win,ad) := List.mem_singleton.mp (only ▸ List.mem_of_getElem? at_)
  cases at_
  have f : full' i < 228352 ∧ full' i + 8 ≤ 228352 ∧ full' i % 8 = 0 := by unfold full'; omega
  have got : m.bytes (tile.map (toInt 32)) (place (rank t) dst) = some ps := by
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false,ite_true,placed,Env.copies_tile,
      coordinates (imms tile),Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at copies
    obtain ⟨_,_,_,_,done⟩ := copies
    exact done
  have each {g : (Option Nat × Nat) → Bool} {ls : List Loc}
      (made : (ps.filter g).mapM (fun p => (ad p.2).bind ((Eₜ).locate win 1)) = some ls)
      (in_ : word' u j ∈ ls) : False := by
    obtain ⟨p,hp,e⟩ := mapM_mem made _ in_
    obtain ⟨n,hn,rfl⟩ := (box.mem got).mp (List.mem_filter.mp hp).1
    dsimp only at e
    rw [place_add,lands _ (by omega),Option.bind_some,h.located names (by omega) (Nat.mod_one _) (Nat.mod_one _)] at e
    have := (Loc.byte.inj (Option.some.inj e)).2.2
    have : hand = 104 := rfl
    omega
  rw [List.partition_eq_filter_filter] at hd hz
  obtain ⟨l,rfl⟩ := Option.isSome_iff_exists.mp (show bar.isSome = true from has)
  simp only [Option.toList_none,List.map_nil,List.nil_append,Option.map_some,Option.toList_some,
    List.mem_append,List.mem_cons,List.mem_ite_nil_left,List.not_mem_nil,or_false] at hb
  rcases hb with ((rfl|rfl)|rfl)|⟨_,rfl⟩
  · cases wr
  · exact each hd mem
  · obtain ⟨_,n,eq,found,sg⟩ := signal _ rfl
    cases eq
    rw [lands _ f.1,Option.bind_some,ite_eq_right (by decide)] at sg
    cases sg
    rw [h.mbar names f.2.1 f.2.2] at found
    cases found
    have := (octet_mem.mp mem).2
    have : hand = 104 := rfl
    unfold full' at *
    omega
  exact each hz mem

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Contract.inbound
