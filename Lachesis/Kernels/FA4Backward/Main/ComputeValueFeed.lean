import Kernels.FA4Backward.Main.ComputeValueStats
import Kernels.FA4Backward.Main.ReductionSource

/-! # Reconstructing a statistic from a 512-byte shared copy

For a dot pair the entire eight-byte read comes from that copy.
This excludes an object response even in the half that is unused
by the selected column. Four byte identities then recover either
the selected log word or the selected half of the dot pair. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Exec
open FA4Causal (sm)
open Reduction (shared_map)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {e w o u : H.E} {v : Val} {a n b c k j z m i : Nat} {q : S.Thread × Nat}

theorem Stats.feed (D : Setup S)
    (read : H.X.ev e = .own t q i (.acc ⟨sharedBytes c a n,.read .weak .ret v⟩))
    (copy : H.X.ev w = .unit o ⟨sharedBytes c b 512,.copy u⟩)
    (rf : ∀ l ∈ sharedBytes c a n, H.X.rf w l e)
    (inside : 4*k+4 ≤ n) (hj : j < 128) (atWord : a+4*k = b+4*j)
    (value : (H.X.wv w).part 32 j = some z) (fallback : Nat) :
    v.loaded n fallback < 2^(8*n) ∧ bits (v.loaded n fallback) (32*k) 32 = z := by
  obtain ⟨x,hx,part⟩ : ∃ x, H.X.wv w = .num x ∧ bits x (32*j) 32 = z := by
    cases hw : H.X.wv w <;> simp [hw,Val.part] at value ⊢
    exact value
  have hr : H.X.Reads e := by rw [Exec.Reads,acc?,read]; rfl
  have rv : H.X.rv e = v := by rw [Exec.rv,acc?,read]; rfl
  have fr : H.X.fp e = sharedBytes c a n := by rw [fp_own read]; exact shared_map S _ _ _
  have fw : H.X.fp w = sharedBytes c b 512 := by rw [fp_unit copy]; exact shared_map S _ _ _
  have width (l : Place) (hl : l ∈ sharedBytes c a n) : (H.X.space l).bits = 8 := by
    obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp hl
    rw [H.graph.space]
    simp [Launches.prog,D.ls,FA4Causal.sm_eq,Vars.spaceOf,Space.bits]
  have ret := H.ok.wf.rv_wf _ hr
  rw [rv,fr] at ret
  rcases ret with ⟨obj,s,l,src,eq⟩ | ⟨⟨y,rfl,lt⟩,agree⟩
  · have hit := (H.ok.wf.rf_wf _ _ _ src).2.2.2
    rw [In,fr] at hit
    rw [eq,H.ok.wf.rf_unique _ _ _ _ src (rf l hit),hx] at obj
    cases obj
  rw [width_sum width,sharedBytes,List.length_map,List.length_range] at lt
  rw [Val.loaded,Nat.mod_eq_of_lt lt,← part]
  refine ⟨lt,?_⟩
  have eq := mod_of_bytes (y / 256^(4*k)) (x / 256^(4*j)) 4 fun r hr => by
    let l : Place := (some 1,sm c (a+(4*k+r)))
    have hs : (sharedBytes c a n)[4*k+r]? = some l := sharedBytes_get (by omega)
    have hd : (H.X.fp w)[4*j+r]? = some l := by
      rw [fw]
      unfold l
      rw [show a+(4*k+r) = b+(4*j+r) by omega]
      exact sharedBytes_get (by omega)
    have mem := List.mem_of_getElem? hs
    have paid := (agree w l (rf l mem)).2 (4*k+r) (4*j+r)
      (x / 256^(4*j+r) % 256) hs hd (by rw [width _ mem,hx,part_eight])
    rw [width _ mem,part_eight] at paid
    simp only [Nat.div_div_eq_div_mul,← pow_add]
    exact Option.some.inj paid
  have radix (r : Nat) : 2^(32*r) = (256 : Nat)^(4*r) := by rw [pow_mul,pow_mul]; rfl
  rw [bits,bits,radix,radix]
  exact eq

variable {p : Producer D} {r : Transfer} {pos : Nat → Nat}

theorem Transfer.event (all : S.prog.Executes H.runs H.X)
    (present : ∀ j z, (r.records t i m []).reverse[j]? = some z →
      (H.runs t)[pos j]? = some z)
    {x : Ev Place}
    (hit : (((r.records t i m []).reverse[n]?).bind (fun z => z.own[0]?)).bind (·[k]?) = some x) :
    ∃ e, H.X.ev e = .own t (t,pos n) 0 x := by
  apply all.own_event (j:=k)
  obtain ⟨row,first,last⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨z,hz,own⟩ := Option.bind_eq_some_iff.mp first
  rw [ownAt,present n z hz,Option.bind_some,own,Option.bind_some,last]

theorem Producer.lse_event (p : Producer D) (h : r.Valid D p.t p.i)
    (all : S.prog.Executes H.runs H.X)
    (present : ∀ j z, (r.records p.t p.i m []).reverse[j]? = some z →
      (H.runs p.t)[pos j]? = some z) :
    let n := 5+(a1769 D p.t p.i).length+(13*p.g+p.j/4)
    let ls := sharedBytes (block p.t) (214016+4*p.column) 4
    ∃ e v, H.X.ev e = .own p.t (p.t,pos n) 0 (.acc ⟨ls,.read .weak .ret v⟩) ∧
      ∀ w o u z, H.X.ev w = .unit o ⟨sharedBytes (block p.t) 214016 512,.copy u⟩ →
        (∀ l ∈ ls, H.X.rf w l e) → (H.X.wv w).part 32 p.column = some z → r.lse p.g p.j = z := by
  obtain ⟨v,choice,hit,eq⟩ := p.lse_record h m
  obtain ⟨e,ev⟩ := Transfer.event all present hit
  refine ⟨e,v,ev,?_⟩
  intro w o u z copy rf value
  have key := Stats.feed D ev copy rf (k:=0) (by decide) p.column_lt (by omega) value choice
  rw [eq]
  have small := key.1
  rw [← key.2]
  unfold bits
  omega

theorem Producer.dot_event (p : Producer D) (h : r.Valid D p.t p.i)
    (all : S.prog.Executes H.runs H.X)
    (present : ∀ j z, (r.records p.t p.i m []).reverse[j]? = some z →
      (H.runs p.t)[pos j]? = some z) :
    let n := Transfer.dStart D p.t p.i p.g+((if p.g=0 then 5 else 3)+p.j/4)
    let ls := sharedBytes (block p.t) (214528+8*(p.column/2)) 8
    ∃ e v, H.X.ev e = .own p.t (p.t,pos n) 0 (.acc ⟨ls,.read .weak .ret v⟩) ∧
      ∀ w o u z, H.X.ev w = .unit o ⟨sharedBytes (block p.t) 214528 512,.copy u⟩ →
        (∀ l ∈ ls, H.X.rf w l e) → (H.X.wv w).part 32 p.column = some z → r.dot p.g p.j = z := by
  obtain ⟨v,choice,hit,eq⟩ := p.dot_record h m
  obtain ⟨e,ev⟩ := Transfer.event all present hit
  refine ⟨e,v,ev,?_⟩
  intro w o u z copy rf value
  exact eq.trans (Stats.feed D ev copy rf (k:=p.column%2) (by omega)
    p.column_lt (by omega) value choice).2

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.Producer.lse_event
#print axioms Lachesis.Backward.Main.Compute.Producer.dot_event
