import Kernels.GemmFp4.LedgerCalls
import Kernels.GemmFp4.SumsBoxes
import Kernels.GemmFp4.OutputOnce
import Proofs.Kit.Sym

/-! # The copy and signal in a cross-block tensor load -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (State Took)
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u j : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem Contract.box_record (h : Contract ℓ text.program) {i dst a total : Nat} {tile : List Nat} {m : Tmap} {f : Nat → Option Nat}
    (hi : i < 5) (into : 1024 ≤ dst ∧ dst + total ≤ 228352) (placed : (Eₜ).tmap a = some m)
    (box : Lays m (tile.map (toInt 32)) (place (rank t) dst) total f)
    (run : Took Eₜ s (load (rank t) i dst a tile) r z) :
    ∃ (ls ld lf : List Loc) (x y : Val), r = ⟨[[.issue .bulkMb]],
      [[⟨ls,.read .weak (.feed .src) x⟩,⟨ld,.copy 0⟩,
        .signal (bytes (2 * pair t) (full' i) 8) (.mb 0 (-(total : Int))) y] ++
          if lf.isEmpty then [] else [⟨lf,.write .weak 0⟩]]⟩ ∧
      (∀ l ∈ ls, ∃ j g, f j = some g ∧ ℓ.allocLoc 1 g = some l) ∧ (∀ l, l ∈ ld ++ lf ↔ ∃ j < total, l = octet (other t) (dst + j)) ∧
      (∀ (p : Nat) l, ld[p]? = some l → ∃ j < total, ∃ g l', l = octet (other t) (dst + j) ∧ f j = some g ∧ ℓ.allocLoc 1 g = some l' ∧ ls[p]? = some l') ∧
      ∀ l ∈ lf, ∃ j < total, l = octet (other t) (dst + j) ∧ f j = none := by
  obtain ⟨told,pick,step⟩ := run
  obtain ⟨d,a',b',mask,lm,dst',src,mb,msk,unknown,_,_,_,all⟩ := bulk_units step
  cases dst'; cases src; cases mb; cases msk
  obtain rfl : lm = none := by
    cases lm with
    | none => rfl
    | some l => cases placed.symm.trans (unknown l rfl).2.2
  obtain ⟨_,bad,_⟩ | ⟨ps,ls,copies,hs,units,own⟩ := all
  · cases bad
  have rt := rank_lt t
  have len : ((Eₜ).dests .cluster (some (2 - rank t))).length = 1 := by
    simpa using congrArg List.length (h.across (t := t) (r := 0) (o := 0) (by decide) (by decide))
  have single : r.unit.length = 1 := by rw [(mapM_getElem? units).1,List.length_zipIdx,len]
  obtain ⟨us,hu⟩ := (show ∃ us, r.unit = [us] by
    cases e : r.unit with
    | nil => simp [e] at single
    | cons x xs => simp [e] at single; exact ⟨x,by rw [single]⟩)
  have hk : r.unit[0]? = some us := by rw [hu]; rfl
  obtain ⟨d,a',b',mask,lm,dst',src,mb,msk,unknown,_,all⟩ := bulk_unit step hk
  cases dst'; cases src; cases mb; cases msk
  obtain rfl : lm = none := by
    cases lm with
    | none => rfl
    | some l => cases placed.symm.trans (unknown l rfl).2.2
  obtain ⟨_,bad,_⟩ | ⟨sp,ad,bar,ps',ls',ld,lf,at_,copies',src',hd,hz,has,signal,rfl⟩ := all
  · cases bad
  obtain rfl := Option.some.inj (copies.symm.trans copies')
  obtain rfl := Option.some.inj (hs.symm.trans src')
  have lands {q o : Nat} (hq : q < 2) (ho : o < 228352) :
      sp = .cluster ∧ ad (place q o) = some (place (1 - rank t) o) := by
    have here := List.mem_map_of_mem (f := fun d : Win × (Nat → Option Nat) => (d.1,d.2 (place q o))) (List.mem_of_getElem? at_)
    rw [h.across hq ho] at here
    simpa using here
  have bounds : full' i < 228352 ∧ full' i + 8 ≤ 228352 ∧ full' i % 8 = 0 := by unfold full'; omega
  obtain ⟨rfl,where_⟩ := lands (q := 0) (by decide) bounds.1
  have got : m.bytes (tile.map (toInt 32)) (place (rank t) dst) = some ps := by
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false,ite_true,placed,Env.copies_tile,
      coordinates (imms tile),Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at copies
    obtain ⟨_,_,_,_,done⟩ := copies
    exact done
  obtain ⟨l,rfl⟩ := Option.isSome_iff_exists.mp (show bar.isSome = true from has)
  obtain ⟨_,n,eq,found,sg⟩ := signal _ rfl
  cases eq
  have back : Lachesis.route true (1 - rank t) 0 = 0 := by simp only [Lachesis.route,ite_true]; omega
  rw [where_,Option.bind_some,ite_eq_left rfl,h.ranked (by omega) bounds.1,h.ranked (by decide) bounds.1,
    Option.bind_some,Option.bind_some,back,h.mapa (by omega) (by decide) bounds.1] at sg
  cases sg
  rw [h.mbar (.pair 0 (by decide)) bounds.2.1 bounds.2.2] at found
  cases found
  rw [box.length got] at hu
  have kept (ps : List (Option Nat × Nat)) :
      ((ps.filter (·.1.isSome)).filterMap (·.1)) = ps.filterMap (·.1) := by
    induction ps with
    | nil => rfl
    | cons a ps ih => obtain ⟨_ | u,v⟩ := a <;> simpa using ih
  simp only [List.partition_eq_filter_filter,kept] at hd hz hs
  have to_ {j : Nat} (hj : j < total) : (ad (place (rank t) dst + j)).bind ((Eₜ).locate .cluster 1) = some (octet (other t) (dst + j)) := by
    rw [place_add,(lands rt (by omega)).2,Option.bind_some,h.located (.pair _ (by omega)) (by omega) (Nat.mod_one _) (Nat.mod_one _)]; rfl
  have at_ {p : Option Nat × Nat} (hp : p ∈ ps) {l : Loc} (e : (ad p.2).bind ((Eₜ).locate .cluster 1) = some l) : ∃ j < total, l = octet (other t) (dst + j) ∧ p.1 = f j := by
    obtain ⟨j,hj,rfl⟩ := (box.mem got).mp hp
    exact ⟨j,hj,(Option.some.inj ((to_ hj).symm.trans e)).symm,rfl⟩
  have copies (p : Nat) (l) (hl : ld[p]? = some l) : ∃ j < total, ∃ g l', l = octet (other t) (dst + j) ∧ f j = some g ∧ ℓ.allocLoc 1 g = some l' ∧ ls[p]? = some l' := by
    have e := (Front.mapM_getElem? hd).2 p
    rw [hl] at e
    obtain ⟨q,hq,e⟩ := Option.bind_eq_some_iff.mp e
    have mem := List.mem_filter.mp (List.mem_of_getElem? hq)
    obtain ⟨j,hj,rfl,g⟩ := at_ mem.1 e
    obtain ⟨a',ha⟩ := Option.isSome_iff_exists.mp mem.2
    have e' := (Front.mapM_getElem? hs).2 p
    rw [kept_at,hq,Option.bind_some,ha,Option.bind_some] at e'
    have lt := (List.getElem?_eq_some_iff.mp hl).1
    rw [(Front.mapM_getElem? hd).1,← kept_length,← (Front.mapM_getElem? hs).1] at lt
    have hl' := List.getElem?_eq_getElem lt
    exact ⟨j,hj,a',_,rfl,by rw [← g,ha],by rw [output_loc] at e'; exact e'.trans hl',hl'⟩
  have zeros (l) (hl : l ∈ lf) : ∃ j < total, l = octet (other t) (dst + j) ∧ f j = none := by
    obtain ⟨q,hq,e⟩ := mapM_mem hz _ hl
    have mem := List.mem_filter.mp hq
    obtain ⟨j,hj,rfl,g⟩ := at_ mem.1 e
    exact ⟨j,hj,rfl,by rw [← g]; simpa using mem.2⟩
  refine ⟨ls,ld,lf,told.unit 0 1,told.unit 0 2,?_,fun l m => ?_,fun l => ⟨fun hl => ?_,?_⟩,copies,zeros⟩
  · cases r
    simp only [StepOut.mk.injEq]
    dsimp only at own hu
    rw [own,hu]
    exact ⟨rfl,rfl⟩
  · obtain ⟨n,hn,e⟩ := mapM_mem hs _ m
    obtain ⟨p,hp,g⟩ := List.mem_filterMap.mp hn
    obtain ⟨j,_,rfl⟩ := (box.mem got).mp hp
    exact ⟨j,n,g,by rw [output_loc] at e; exact e⟩
  · rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp hl; obtain ⟨j,hj,_,_,e,_⟩ := copies p l hp; exact ⟨j,hj,e⟩
    · obtain ⟨j,hj,e,_⟩ := zeros l hl; exact ⟨j,hj,e⟩
  · rintro ⟨j,hj,rfl⟩
    have hp := (box.mem got).mpr ⟨j,hj,rfl⟩
    rw [List.mem_append]
    cases some' : (f j).isSome with
    | true =>
      obtain ⟨l,hl,e⟩ := Sym.mapM_some_mem hd _ (List.mem_filter.mpr ⟨hp,some'⟩)
      rw [to_ hj] at e; exact .inl (Option.some.inj e ▸ hl)
    | false =>
      obtain ⟨l,hl,e⟩ := Sym.mapM_some_mem hz _ (List.mem_filter.mpr ⟨hp,by simpa using some'⟩)
      rw [to_ hj] at e; exact .inr (Option.some.inj e ▸ hl)

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Contract.box_record
