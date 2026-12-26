import Kernels.GemmFp4.Attendance
import Proofs.Kit.Separate

/-! # Recovering the operand responsible for a written byte -/

namespace Lachesis.GemmFp4.Touch

open Flow Front

variable {s z : State} {e : Env Nat Loc} {r : StepOut Loc} {l : Loc}
  {sp : Win} {a n : Src Nat} {v k : Nat} {fp : List Loc} {w : Bool}

theorem store {o xs} (hit : Touch r l w) (run : Took e s (.st o sp k a xs) r z)
    (ha : s.val e a = some v) :
    ∃ i < xs.length, ∃ j < k, e.locate sp 1 (v + i*k + j) = some l := by
  obtain ⟨_,_,step⟩ := run
  simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,found,_,_,rfl,_⟩ := step
  rcases hit with ⟨_,hs,_,hb,m,_⟩ | ⟨_,hu,_⟩
  · cases List.mem_singleton.mp hs
    obtain ⟨⟨fp,val⟩,part,eq⟩ := List.mem_map.mp hb
    cases eq
    exact Env.elems_loc found (List.of_mem_zip part).1 m
  contradiction

theorem init (hit : Touch r l w) (run : Took e s (.mbInit a n) r z)
    (ha : s.val e a = some v) (region : e.mbar (.sp .shared) v = some fp) : l ∈ fp := by
  obtain ⟨_,_,step⟩ := run
  simp only [Instr.step,ha,region,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,rfl,_⟩ := step
  rcases hit with ⟨_,hs,_,hb,m,_⟩ | ⟨_,hu,_⟩
  · cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact m
  contradiction

theorem arrive {o d tx} (hit : Touch r l w) (run : Took e s (.arrive o sp d a n tx) r z)
    (ha : s.val e a = some v) (region : e.mbar sp v = some fp) : l ∈ fp := by
  obtain ⟨_,_,step⟩ := run
  simp only [Instr.step,ha,region,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
  rcases hit with ⟨_,hs,_,hb,m,_⟩ | ⟨_,hu,_⟩
  · cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact m
  contradiction

theorem commit {cm} (hit : Touch r l w) (run : Took e s (.commit a cm) r z)
    (ha : s.val e a = some v) :
    ∃ mask sp ad u ls, cm.mapM (s.val e) = some mask ∧ (sp,ad) ∈ e.dests .cluster mask ∧
      ad v = some u ∧ e.mbar sp u = some ls ∧ l ∈ ls := by
  obtain ⟨_,_,step⟩ := run
  simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨mask,hm,_,_,_,units,rfl,_⟩ := step
  rcases hit with ⟨_,hs,_,hb,_,_⟩ | ⟨_,hu,_,hb,m,_⟩
  · cases List.mem_singleton.mp hs
    simp at hb
  obtain ⟨⟨⟨sp,ad⟩,_⟩,mem,eq⟩ := mapM_mem units _ hu
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨u,had,ls,found,rfl⟩ := eq
  cases List.mem_singleton.mp hb
  exact ⟨mask,sp,ad,u,ls,hm,(List.fst_mem_of_mem_zipIdx mem),had,found,m⟩

end Lachesis.GemmFp4.Touch

namespace Lachesis.GemmFp4
open Front Static
open Flow (State Took)
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

theorem mem_bytes {l : Loc} {u o k : Nat} : l ∈ bytes u o k ↔ ∃ j < k, l = octet u (o+j) := by
  simp [bytes,Dynamic.bytes,octet,eq_comm]

theorem octet_mem {u u' o j k : Nat} : octet u j ∈ bytes u' o k ↔ u = u' ∧ o ≤ j ∧ j < o + k := by
  rw [mem_bytes]
  constructor
  · rintro ⟨i,hi,e⟩; cases e; omega
  · rintro ⟨rfl,lo,hi⟩; exact ⟨j-o,by omega,by rw [Nat.add_sub_cancel' lo]⟩

/-- A byte of the word in CTA `u`. -/
abbrev word' (u j : Nat) : Loc := octet u (hand + j)

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {u j o : Nat} {i : Instr Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem beside {v o len : Nat} (c : clear o len) (hj : j < 4) (m : word' u j ∈ bytes v o len) : False := by
  simp only [clear,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at c
  obtain ⟨_,_,_⟩ := octet_mem.mp m
  have : hand = 104 := rfl
  omega

theorem Contract.moved (h : Contract ℓ text.program) {q o p b : Nat} (hq : q < 2) (ho : o < 228352) (m : (Eₜ).mapa (place q o) p = some b) : p < 2 ∧ b = place p o := by
  have hp : p < 2 := by
    obtain ⟨div,_⟩ := place_window (r := q) ho
    change mapaOf (PTX.vol ℓ.cluster) (place q o) p = _ at m
    rw [mapaOf,h.volume,div] at m
    split at m
    · rename_i c; exact c.2
    · cases m
  rw [h.mapa hq hp ho] at m
  exact ⟨hp,(Option.some.inj m).symm⟩

theorem Contract.delivered (h : Contract ℓ text.program) {q o b : Nat} (hq : q < 2) (ho : o < 228352) {mask : Option Nat} {sp : Win} {ad : Nat → Option Nat}
    (mem : (sp,ad) ∈ (Eₜ).dests .cluster mask) (go : ad (place q o) = some b) : sp = .cluster ∧ ∃ p < 2, b = place p o := by
  cases mask with
  | none =>
    cases List.mem_singleton.mp mem
    cases go; exact ⟨rfl,q,hq,rfl⟩
  | some m =>
    obtain ⟨p,_,e⟩ := List.mem_map.mp mem
    cases e
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at go
    obtain ⟨_,_,go⟩ := go
    obtain ⟨hp,rfl⟩ := h.moved hq ho go
    exact ⟨rfl,p,hp,rfl⟩

/-- **An instruction whose address is known writes the bytes there**, through its CTA's own window in its own array. -/
theorem Contract.struck (h : Contract ℓ text.program) {l : Loc} {w : Win} {a : Src Nat} {len q o v : Nat} {b : Bool} (ai : aims i = some (w,a,len)) (ha : s.val Eₜ a = some (place q o))
    (n : Names t w q v) (fits : o + len ≤ 228352 ∧ o % 8 = 0) (run : Took Eₜ s i r z) (hit : Touch r l b) : ∃ v', l ∈ bytes v' o len ∧ (w = .sp .shared → v' = v) := by
  unfold aims at ai
  split at ai <;> cases ai
  · obtain ⟨i,hi,k,hk,loc⟩ := hit.store run ha
    rw [Nat.add_assoc,place_add,h.located n (by omega) (Nat.mod_one _) (Nat.mod_one _)] at loc
    exact ⟨v,by rw [← Option.some.inj loc]; exact octet_mem.mpr ⟨rfl,by omega,by omega⟩,fun _ => rfl⟩
  · exact ⟨v,hit.init run ha (h.mbar n fits.1 fits.2),fun _ => rfl⟩
  · exact ⟨v,hit.arrive run ha (h.mbar n fits.1 fits.2),fun _ => rfl⟩
  · obtain ⟨mask,sp,ad,b,ls,_,mem,go,mb,m⟩ := hit.commit run ha
    cases n with
    | pair q hq =>
      obtain ⟨rfl,p,hp,rfl⟩ := h.delivered hq (by omega) mem go
      rw [h.mbar (.pair p hp) fits.1 fits.2] at mb
      cases mb
      exact ⟨_,m,nofun⟩

theorem clear_fits {o len : Nat} (c : clear o len) : o + len ≤ 228352 ∧ o % 8 = 0 := by
  simp only [clear,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c; exact ⟨c.1.1,c.2⟩

/-- **An instruction whose address is known, beside the word, misses it.** -/
theorem Contract.aside (h : Contract ℓ text.program) {w : Win} {a : Src Nat} {len q o v : Nat} (ai : aims i = some (w,a,len)) (ha : s.val Eₜ a = some (place q o))
    (n : Names t w q v) (c : clear o len) (hj : j < 4) (run : Took Eₜ s i r z) : ¬Touch r (word' u j) true := fun hit =>
  have ⟨_,m,_⟩ := h.struck ai ha n (clear_fits c) run hit
  beside c hj m


theorem Past.misses (h : Contract ℓ text.program) (past : Past t s) (step : Valid Eₜ s r z)
    (hj : j < 4) (hit : Touch r (word' u j) true) : False := by
  obtain ⟨g,i,site,open'⟩ := hit.source step rfl
  obtain ⟨_,_,_,quiet|⟨_,_,_,_,_,_,aim,val,n,ok,_⟩⟩ := past.address h site
  · cases open'.symm.trans quiet
  change (Eₜ).code[s.pc]? = _ at site
  rw [Valid,site] at step
  rcases post_of_step step with ⟨_,run⟩|⟨_,rfl,_⟩
  · exact h.aside aim val n ok hj run hit
  simp [Touch] at hit

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Past.misses
