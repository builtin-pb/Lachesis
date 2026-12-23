import Proofs.Snapshot.Fp4Gemm.HandleMiss
import Proofs.Snapshot.Fp4Gemm.Ready.Boxes
import Proofs.Snapshot.Fp4Gemm.Static.Shape

/-! # A load of a box misses the word

It writes the bytes of its box in the other CTA of the pair, which lie in the ring's buffers, and signals a stage (`Host.laid`). -/
namespace Lachesis.Fp4
open Front Static Project Project.Defined Warp
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u j : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- The mask of a load has one CTA, the other. -/
theorem Host.single : ∃ ad, (Eₜ).dests .cluster (some (2 - rank t)) = [(.cluster,ad)] := by
  have : rank t = 0 ∨ rank t = 1 := by have := rank_lt t; omega
  rcases this with e | e <;> rw [e] <;> exact ⟨_,rfl⟩

/-- Where the mask of a load sends an address. -/
theorem Host.load_to (h : Host ℓ) {ad : Nat → Option Nat} (there : (Eₜ).dests .cluster (some (2 - rank t)) = [(.cluster,ad)]) {q : Nat} (hq : q < 2)
    (ho : o < 228352) : ad (place q o) = some (place (1 - rank t) o) := by
  have := h.across (t := t) hq ho
  rw [there] at this
  exact (Prod.mk.inj (List.cons.inj this).1).2

/-- **What a load does**: it reads its tensor, its bytes and the zeros past the tensor's end land in the other CTA's buffers, and it tells the
first CTA's `FULL` of them all. -/
theorem Host.laid (h : Host ℓ) {i dst a total : Nat} {tile : List Nat} {m : Tmap} {f : Nat → Option Nat} (hi : i < 5) (into : 1024 ≤ dst ∧ dst + total ≤ 228352)
    (placed : (Eₜ).tmap a = some m) (box : Lays m (tile.map (toInt 32)) (place (rank t) dst) total f) (run : Took Eₜ s (load (rank t) i dst a tile) r z) :
    ∃ ls ld lf v w, r = tileRec ls ld (bytes (2 * pair t) (full' i) 8) lf total v w ∧ (∃ ps : List Nat, ps.mapM ((Eₜ).locate (.sp .global) 1) = some ls) ∧
      ∀ l ∈ ld ++ lf, ∃ k < total, l = octet (2 * pair t + (1 - rank t)) (dst + k) := by
  obtain ⟨ad,there⟩ := Host.single (t := t)
  have f : full' i < 228352 ∧ full' i + 8 ≤ 228352 ∧ full' i % 8 = 0 := by unfold full'; omega
  have rt := rank_lt t
  obtain ⟨ps,ls,ld,lm,lf,v,w,got,hs,hd,hz,sg,rfl,_⟩ := Shape.copied there placed run
  obtain rfl := box.length got
  have back : Lachesis.route true (1 - rank t) 0 = 0 := by simp only [Lachesis.route,ite_true]; omega
  dsimp only at sg hd hz
  rw [h.load_to there (by decide) f.1,Option.bind_some,ite_eq_left rfl,h.ranked (by omega) f.1,h.ranked (by decide) f.1,Option.bind_some,Option.bind_some,back,
    h.mapa (by omega) (by decide) f.1,Option.bind_some,h.mbar (.pair 0 (by decide)) f.2.1 f.2.2] at sg
  obtain rfl := Option.some.inj sg
  have each {g : (Option Nat × Nat) → Bool} {ls : List Loc} (made : (ps.filter g).mapM (fun p => (ad p.2).bind ((Eₜ).locate .cluster 1)) = some ls) :
      ∀ l ∈ ls, ∃ k < ps.length, l = octet (2 * pair t + (1 - rank t)) (dst + k) := by
    intro l m
    obtain ⟨p,hp,e⟩ := mapM_mem made _ m
    obtain ⟨k,hk,rfl⟩ := (box.mem got).mp (List.mem_filter.mp hp).1
    rw [place_add,h.load_to there rt (by omega),Option.bind_some,h.located (.pair _ (by omega)) (by omega) (Nat.mod_one _) (Nat.mod_one _)] at e
    exact ⟨k,hk,(Option.some.inj e).symm⟩
  exact ⟨ls,ld,lf,v,w,rfl,⟨_,hs⟩,fun l m => (List.mem_append.mp m).elim (each hd l) (each hz l)⟩

/-- A load of a box misses the word: its bytes lie past it, and the signalled stage before it. -/
theorem Host.inbound (h : Host ℓ) {i dst a total : Nat} {tile : List Nat} {m : Tmap} {f : Nat → Option Nat} (hi : i < 5) (into : 1024 ≤ dst ∧ dst + total ≤ 228352)
    (placed : (Eₜ).tmap a = some m) (box : Lays m (tile.map (toInt 32)) (place (rank t) dst) total f) (hj : j < 4)
    (run : Took Eₜ s (load (rank t) i dst a tile) r z) : ¬Touch r (word' u j) true := by
  obtain ⟨ls,ld,lf,v,w,rfl,_,laid⟩ := h.laid hi into placed box run
  have e : hand = 104 := rfl
  have past {l : Loc} (m : l ∈ ld ++ lf) (eq : word' u j = l) : False := by
    obtain ⟨k,_,rfl⟩ := laid l m; have := (octet_inj.mp eq).2; omega
  rintro (⟨hs,ha,_,_⟩ | ⟨hu,ha,mem,wr⟩)
  · cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp ha
  cases List.mem_singleton.mp hu
  simp only [List.mem_append,List.mem_cons,List.mem_ite_nil_left,List.not_mem_nil,or_false] at ha
  rcases ha with (rfl | rfl | rfl) | ⟨_,rfl⟩
  · cases wr
  · exact past (List.mem_append_left _ mem) rfl
  · have := (octet_mem.mp mem).2; unfold full' at this; omega
  · exact past (List.mem_append_right _ mem) rfl

end Lachesis.Fp4
