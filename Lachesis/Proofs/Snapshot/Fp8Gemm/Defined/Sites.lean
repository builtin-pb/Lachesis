import Proofs.Snapshot.Fp8Gemm.Defined.Outbound
import Proofs.Snapshot.Fp8Gemm.Defined.Plain

/-! # Every access to the cluster's shared memory has a step

The operand of each is one of the addresses of its profile: a barrier's word, a slot of a ring, a lane's part of an
output stage. Each lies in the shared memory of a CTA of the cluster, at its alignment. -/
namespace Lachesis.Project.Defined
open Flow Barriers

variable {L : Type} {e : Env Nat L} {s : State} {a n tx q : Src Nat} {x y : Nat}

theorem waits {o sc d hint} (ha : s.val e a = some x) (room : (e.mbar (.sp .shared) x).isSome) (hq : (s.val e q).isSome)
    (hh : (hint.mapM (s.val e)).isSome) : Can e s (.waitLoop o sc d a .parity q [] d false hint) := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp room
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp hh
  refine Barriers.Operands.existsStep (c := (.num 0,.num 0)) ?_
  have out (n : Nat) : Guard.eval e (s.set d n) (some (d,false)) = some (n == 0) := by
    cases n <;> simp [Guard.eval,TState.val,TState.set]
  simp [Instr.step,ha,hl,hp,hm,iter,runBody,Exits,out,guard]

theorem posts {o sp d} (ha : s.val e a = some x) (room : (e.mbar sp x).isSome) (hn : s.val e n = some y)
    (count : (mbCount (y % 2^32)).isSome) (ht : (s.val e tx).isSome) : Can e s (.arrive o sp d a n tx) := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp room
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp count
  refine Barriers.Operands.existsStep (c := (.num 0,0)) ?_
  simp only [Instr.step,ha,hl,hn,hp,hm,Option.bind_eq_bind,Option.bind_some]; rfl

theorem starts (ha : s.val e a = some x) (room : (e.mbar (.sp .shared) x).isSome) (hn : s.val e n = some y)
    (count : (mbCount (y % 2^32)).isSome) : Can e s (.mbInit a n) := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp room
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp count
  refine Barriers.Operands.existsStep (c := ()) ?_
  simp only [Instr.step,ha,hl,hn,hm,Option.bind_eq_bind,Option.bind_some]; rfl

theorem puts {o sp k} {xs : List (Src Nat)} (ha : s.val e a = some x) (room : (e.elems sp k xs.length x).isSome)
    (vals : (xs.mapM (s.val e)).isSome) : Can e s (.st o sp k a xs) := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp room
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp vals
  refine Barriers.Operands.existsStep (c := ()) ?_
  simp [Instr.step,ha,hl,hm]

theorem maps {d} (ha : s.val e a = some x) (hn : s.val e n = some y) (room : (e.mapa x y).isSome) : Can e s (.mapa d a n) := by
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp room
  exact ⟨(),_,_,by simp only [Instr.step,ha,hn,hl,Option.bind_eq_bind,Option.bind_some]; rfl⟩

theorem commits {cm : Src Nat} {m : Nat} (ha : s.val e a = some x) (hm : s.val e cm = some m)
    (room : ∀ z ∈ e.dests .cluster (some m), ((z.2 x).bind (e.mbar z.1)).isSome) : Can e s (.commit a (some cm)) := by
  let zs : List Val := (e.dests .cluster (some m)).map fun _ => .num 0
  refine Barriers.Operands.existsStep (c := zs) ?_
  have size : zs.length = (e.dests .cluster (some m)).length := List.length_map _
  have mask : (some cm).mapM (s.val e) = some (some m) := by simp [hm]
  simp only [Instr.step,ha,mask,Option.bind_eq_bind,Option.bind_some,guard,size,ite_true,Option.pure_def]
  refine Option.isSome_iff_exists.mpr ?_
  obtain ⟨us,hu⟩ := Option.isSome_iff_exists.mp (Front.mapM_isSome (l := (e.dests .cluster (some m)).zip zs)
    (f := fun x_1 => (x_1.1.2 x).bind fun b => (e.mbar x_1.1.1 b).bind fun l =>
      some [(Access.signal l (Upd.mb 1 0) x_1.2 : Access L Nat .unit)]) fun z hz => by
      obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (room z.1 (List.of_mem_zip hz).1)
      obtain ⟨v,hv,hl⟩ := Option.bind_eq_some_iff.mp hl
      simp [hv,hl])
  exact ⟨_,by rw [hu]; rfl⟩

end Lachesis.Project.Defined

namespace Lachesis.Gemm.Defined.Access
open Traffic Front Project Project.Defined Flow Barriers Warp

variable {ℓ : KLaunch} {a b c u k : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}

theorem cells (h : Host ℓ program a b c) {w m off : Nat} (pos : 0 < w*m) (al : 1024 % (w*m) = 0) (ho : off % (w*m) = 0)
    (hi : off + m*w ≤ 230400) : ((ℓ.env program u t).elems (.sp .shared) w m (base (ℓ.clusters.rank u) off)).isSome := by
  have some' : ((ℓ.env program u t).locate (.sp .shared) (w*m) (base (ℓ.clusters.rank u) off)).isSome := by
    rw [h.located layout .here (by rw [Nat.mul_comm] at pos; omega) al ho]; rfl
  simp only [Env.elems,guard,some',ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine Front.mapM_isSome fun i hi' => Front.mapM_isSome fun j hj => ?_
  have lt := List.mem_range.mp hi'
  have lt' := List.mem_range.mp hj
  have : i*w+j < m*w := by
    calc i*w+j < i*w+w := by omega
      _ = (i+1)*w := by ring
      _ ≤ m*w := Nat.mul_le_mul_right _ lt
  rw [Nat.add_assoc,base_add,h.located layout .here (by omega) (by decide) (Nat.mod_one _)]
  rfl

theorem counted (r off : Nat) : (mbCount (count r off % 2^32)).isSome := by
  have : count r off < 2^20 ∧ 0 < count r off := by unfold count; split_ifs <;> omega
  unfold mbCount
  rw [dite_eq_left (by omega)]; rfl

noncomputable def pointed (p x y : Nat) : Bool := (Traffic.table.live p).contains x && (Traffic.table.live p).contains y &&
  Slice.test cap [.var 0,Traffic.table.form x,Traffic.table.form y] fun
    | [r,v,q] => decide (r*PTX.ctaSharedWindow + 1024 ≤ v ∧ v < r*PTX.ctaSharedWindow + 1024 + 230400 ∧ q < 4)
    | _ => false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
theorem maps' : program.body.zipIdx.all (fun (l,p) => match l with
    | (none,.mapa _ (.reg x) (.reg y)) => pointed p x y
    | (none,.mapa ..) => false
    | (some _,.mapa ..) => decide (718 ≤ p ∧ p ≤ 807)
    | _ => true) = true := by by_reduction

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
/-- The shapes the shared accesses have. -/
theorem shaped : program.body.zipIdx.all (fun (l,p) => match l with
    | (_,.waitLoop _ _ d _ ph _ body d' pos _) => d == d' && ph matches .parity && body.isEmpty && !pos
    | (none,.arrive _ sp ..) => (sp == .cluster) || (sp == .sp .shared) && [419,447,503].contains p
    | (some _,.arrive ..) => p == 747
    | (_,.ld _ (.sp sp) ..) => sp == .shared || sp == .global || sp == .param
    | (_,.st _ (.sp sp) ..) => sp == .shared
    | (_,.ld _ .cluster ..) | (_,.st _ .cluster ..) => false
    | _ => true) = true := by by_reduction

variable (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start) (le : k ≤ rs.length)
local notation "E" => ℓ.env program u t
local notation "S" => x.st k

def shares : Instr Nat → Bool
  | .mbInit .. | .arrive .. | .waitLoop .. | .ld _ (.sp .shared) .. | .st .. | .mapa .. => true
  | _ => false

include h start le in
theorem shared {g : Guard Nat} {i : Instr Nat} (site : program.body[(S).pc]? = some (g,i)) (kind : shares i)
    (away : (S).pc < 718 ∨ 807 < (S).pc) {xs : List (Src Nat)} (known : Project.Defined.uses i = some xs) (args : (xs.mapM ((S).val E)).isSome) :
    Can E S i := by
  have hr := h.rank_lt u
  have shape := List.all_eq_true.mp shaped _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  have pos := Traffic.placed h x start le site
  have all {y} (hy : y ∈ xs) : ((S).val E y).isSome := by
    obtain ⟨vs,hv⟩ := Option.isSome_iff_exists.mp args
    clear shape pos site known args
    induction xs generalizing vs with
    | nil => cases hy
    | cons z zs ih =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hv
      obtain ⟨v,hv,_,hw,_⟩ := hv
      rcases List.mem_cons.mp hy with rfl|mem
      · rw [hv]; rfl
      exact ih mem _ hw
  cases i <;> try cases kind
  case mbInit a n =>
    obtain ⟨ns,vals,ok⟩ := pos (by cases g <;> simp [inspect])
    obtain ⟨v,w,ha,hn,rfl⟩ := mapM_two (by cases g <;> exact vals)
    simp only [profile,initAt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨-,small⟩,rfl⟩,rfl⟩ := ok
    exact starts ha (by rw [h.barrier layout .here (by omega) (by omega)]; rfl) hn (counted ..)
  case waitLoop o sc d a ph q body p pos' hint =>
    simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Bool.not_eq_true'] at shape
    obtain ⟨⟨⟨rfl,par⟩,rfl⟩,rfl⟩ := shape
    cases ph <;> cases par
    cases known
    obtain ⟨ns,vals,ok⟩ := pos (by cases g <;> simp [inspect])
    obtain ⟨v,ha,rfl⟩ := mapM_one (by cases g <;> exact vals)
    have spot : ∃ off, off + 8 ≤ 230400 ∧ off % 8 = 0 ∧ v = base (ℓ.clusters.rank u) off := by
      simp only [profile,queryAt] at ok
      split_ifs at ok
      all_goals first
        | obtain ⟨i,hi,rfl⟩ := in_slots.mp ok; exact ⟨_,by omega,by omega,rfl⟩
        | exact ⟨336,by omega,by omega,beq_iff_eq.mp ok⟩
    obtain ⟨off,room,al,rfl⟩ := spot
    refine waits ha (by rw [h.barrier layout .here room al]; rfl) (all (by simp)) ?_
    cases hint with
    | none => rfl
    | some y =>
      obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (all (y := y) (by simp))
      simp [hm]
  case mapa d a n =>
    have line := List.all_eq_true.mp maps' _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
    dsimp only at line
    split at line <;> rename_i eq
    · cases eq
      simp only [pointed,Bool.and_eq_true,List.contains_iff_mem] at line
      obtain ⟨ρ,fix,_,holds⟩ := Traffic.atState h x start le
      have rank : ρ 0 = ℓ.clusters.rank u := by
        have w : ρ 0 * PTX.ctaSharedWindow = ℓ.clusters.rank u * PTX.ctaSharedWindow := fix.localBase
        exact Nat.eq_of_mul_eq_mul_right (by decide) w
      have test := Slice.test.holds line.2 fix.bounded
      simp only [List.map_cons,List.map_nil,decide_eq_true_eq,Term.eval,rank] at test
      obtain ⟨lo,hi,lt⟩ := test
      obtain ⟨off,eq⟩ := Nat.exists_eq_add_of_le lo
      refine Project.Defined.maps (holds _ line.1.1) (holds _ line.1.2) ?_
      rw [eq,show ℓ.clusters.rank u*PTX.ctaSharedWindow+1024+off = base (ℓ.clusters.rank u) off from rfl,h.mapa hr lt (by omega)]
      rfl
    · cases eq; cases line
    · have := of_decide_eq_true line
      omega
    rename_i no
    cases g with
    | none => exact (no _ _ _ rfl).elim
    | some y => exact (eq _ _ _ _ rfl).elim
  case ld o w m ds a =>
    obtain rfl : w = .sp .shared := by
      cases w with
      | cluster | generic => cases kind
      | sp sp => cases sp <;> first | rfl | cases kind
    obtain ⟨ns,vals,ok⟩ := pos (by cases g <;> simp [inspect])
    obtain ⟨v,ha,rfl⟩ := mapM_one (by cases g <;> exact vals)
    refine Barriers.Operands.load ha ?_
    simp only [profile] at ok
    split_ifs at ok <;> simp only [Bool.and_eq_true,beq_iff_eq] at ok
    · obtain ⟨⟨rfl,one⟩,slot⟩ := ok
      obtain ⟨i,hi,rfl⟩ := in_slots.mp slot
      rw [one]; exact cells h (by decide) (by decide) (by omega) (by omega)
    · obtain ⟨⟨rfl,one⟩,rfl⟩ := ok
      rw [one]; exact cells h (by decide) (by decide) (by omega) (by omega)
    obtain ⟨⟨rfl,four⟩,slot⟩ := ok
    obtain ⟨i,hi,rfl⟩ := in_slots.mp slot
    rw [four]; exact cells h (by decide) (by decide) (by omega) (by omega)
  case st o w m a ys =>
    obtain ⟨rfl,rfl,off,ha,spec⟩ := Traffic.store h x start le site
    cases known
    obtain ⟨lo,hi⟩ := spec.bounds
    refine puts ha ?_ ?_
    · rcases spec with ⟨-,one,rfl⟩|⟨four,i,hi,j,hj,-,rfl⟩
      · rw [one]; unfold Traffic.scalar at *; exact cells h (by decide) (by decide) (by omega) (by omega)
      rw [four]; unfold Traffic.vector at *; exact cells h (by decide) (by decide) (by omega) (by omega)
    exact Front.mapM_isSome fun y hy => all (List.mem_cons_of_mem _ hy)
  case arrive o sp d a n tx =>
    cases g with
    | some _ =>
      have := beq_iff_eq.mp shape
      omega
    | none =>
    obtain ⟨ns,vals,ok⟩ := pos (by simp [inspect])
    obtain ⟨v,w,z,ha,hn,ht,rfl⟩ := mapM_three vals
    simp only [profile,postAt,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,ok⟩ := ok
    have spot : ∃ r < 4, ∃ off, off + 8 ≤ 230400 ∧ off % 8 = 0 ∧ v = base r off ∧
        ([419,447,503].contains (S).pc → r = ℓ.clusters.rank u) := by
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,credit,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,
        or_false,in_slots] at ok ⊢
      rcases ok with ((((⟨⟨p,i,hi,rfl⟩,-⟩|⟨⟨p,i,hi,rfl⟩,-⟩)|⟨⟨p,i,hi,rfl⟩,-⟩)|⟨⟨p,i,hi,rfl⟩,-⟩)|⟨⟨p,rfl⟩,-⟩)|⟨⟨p,i,hi,rfl⟩,-⟩
      · exact ⟨0,by decide,_,by omega,by omega,rfl,by omega⟩
      · exact ⟨_,hr,_,by omega,by omega,rfl,fun _ => rfl⟩
      · exact ⟨_,hr,_,by omega,by omega,rfl,fun _ => rfl⟩
      · exact ⟨0,by decide,_,by omega,by omega,rfl,by omega⟩
      · exact ⟨_,Nat.xor_lt_two_pow (n := 2) hr (by decide),_,by omega,by omega,rfl,by omega⟩
      exact ⟨_,by omega,_,by omega,by omega,rfl,by omega⟩
    obtain ⟨r,hr,off,room,al,rfl,own⟩ := spot
    refine posts ha ?_ hn rfl (by rw [ht]; rfl)
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at shape
    rcases shape with rfl|⟨rfl,mine⟩
    · rw [h.barrier layout (.there _ hr) room al]; rfl
    rw [own mine,h.barrier layout .here room al]; rfl

end Lachesis.Gemm.Defined.Access
