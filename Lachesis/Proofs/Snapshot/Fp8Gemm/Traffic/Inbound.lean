import Proofs.Snapshot.Shared.Project.Stretch
import Proofs.Snapshot.Fp8Gemm.Traffic.Writer
import Proofs.Snapshot.Fp8Gemm.Traffic.Landing
import Proofs.Snapshot.Fp8Gemm.Traffic.Placement

/-! # Multicast and unicast inbound transfers -/

namespace Lachesis.Gemm.Traffic

open Front Project Flow Warp

variable {ℓ : KLaunch} {a b c u k home j : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start) (le : k ≤ rs.length)
  {out : StepOut Loc} {z : State} (hit : Touch out (octet home j) true)
include h start le hit
local notation "E" => ℓ.env program u t
local notation "S" => x.st k
local notation "R" => ℓ.clusters.rank u

omit h start le hit in
theorem block_eq : block program = paramGeneric + 262144 := by by_reduction

set_option maxRecDepth 65000 in
set_option maxHeartbeats 2500000 in
omit h start le hit in
theorem in_sites : program.body.zipIdx.all (fun ((_,op),p) =>
    !(op matches .cpBulk .cluster (.sp .global) ..) || [470,475,483,527,532,538].contains p) := by
  by_reduction

set_option maxRecDepth 65000 in
omit h start le hit in
private theorem gate : ∀ p, p = 471 ∨ p = 528 →
    program.body[p]? = some (some (if p = 471 then 389 else 427,true),.bra (p+5)) ∧
    Interval.check ⟨p+1,p+4,[]⟩ program.body = true := by
  rintro p (rfl|rfl) <;> exact ⟨by by_reduction,by by_reduction⟩

omit hit in
/-- The second half of `A` is a leader's to send. -/
theorem leads (at_ : second (S).pc) : R%2 = 0 := by
  obtain ⟨p,hp,whole,lo,hi⟩ : ∃ p, (p = 471 ∨ p = 528) ∧ (S).pc = p+4 ∧ p < (S).pc ∧ (S).pc ≤ p+4 := by
    simp only [second,Bool.or_eq_true,beq_iff_eq] at at_
    rcases at_ with e|e
    · exact ⟨471,.inl rfl,by omega,by omega,by omega⟩
    exact ⟨528,.inr rfl,by omega,by omega,by omega⟩
  obtain ⟨line,cut⟩ := gate p hp
  obtain ⟨j,lt,pc,next,_⟩ := Interval.source x cut (by rw [start]; rfl) le lo hi
  have at' : program.body[(x.st j).pc]? = some (some (if p = 471 then 389 else 427,true),.bra (p+5)) := by rw [pc]; exact line
  obtain ⟨ns,vals,ok⟩ := placed h x start (lt.le.trans le) at' (by rcases hp with rfl|rfl <;> simp [inspect,pc])
  have val : (x.st j).regs (if p = 471 then 389 else 427) = some (R%2) := by
    rcases hp with rfl|rfl <;>
    · simp only [inspect,pc,List.mapM_cons,List.mapM_nil,TState.val,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Option.bind_some] at vals
      obtain ⟨n,hn,rfl⟩ := vals
      simp only [profile,beq_iff_eq] at ok
      exact ok ▸ hn
  have go := (x.jump start line pc val (lt.trans_le le)).1
  by_contra odd
  rw [ite_eq_right odd] at go
  have : (x.st (j+1)).pc ≤ p+4 := next.2
  omega

omit hit in
theorem intent {g dst src cs mb cm}
    (site : program.body[(S).pc]? = some (g,
      .cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true)) :
    inboundPC (S).pc ∧ ∃ (d : Input) (i : Nat), i < 8 ∧
      d.At (S).pc R ∧ (S).val E dst = some (base (mate R) (d.offset i)) ∧
      (S).val E src = some d.address ∧
      (S).val E mb = some (base (R/2*2) (8*i)) ∧
      cm.mapM ((S).val E) = some (d.mask R) ∧
      (E).tmap d.address = some (d.tensor ℓ a b) := by
  have pos : inboundPC (S).pc := by
    have cut := List.all_eq_true.mp in_sites (_, (S).pc)
      (List.mk_mem_zipIdx_iff_getElem?.mpr site)
    simpa [inboundPC] using cut
  refine ⟨pos,?_⟩
  obtain ⟨ns,vals,ok⟩ := placed h x start le site (by simp [inspect])
  simp only [inspect] at vals
  simp only [profile] at ok
  cases cm with
  | none =>
    change [dst,src,mb].mapM ((S).val E) = some ns at vals
    obtain ⟨v,y,w,hd,hs,hb,rfl⟩ := mapM_three vals
    obtain ⟨at_,ok⟩ := Bool.and_eq_true_iff.mp (show (rightPC (S).pc && copyAt (S).pc R [v,y,w]) = true from ok)
    simp only [copyAt,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨i,hi,⟨rfl,rfl⟩,rfl⟩ := ok
    have hm : (E).tmap (descriptor 384) = some (operand b (N ℓ) (K ℓ) 64) := by
      have hh := h.maps.2.2.2.1
      rw [block_eq] at hh
      exact hh
    exact ⟨.B,i,hi,at_,hd,hs,hb,rfl,hm⟩
  | some m =>
    change [dst,src,mb,m].mapM ((S).val E) = some ns at vals
    simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Option.bind_some] at vals
    obtain ⟨v,hd,_,⟨y,hs,_,⟨w,hb,_,⟨mask,hmask,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := vals
    obtain ⟨at_,ok⟩ := Bool.and_eq_true_iff.mp
      (show (leftPC (S).pc && (second (S).pc && R%2 == 1 || copyAt (S).pc R [v,y,w,mask])) = true from ok)
    have lead := leads h x start le
    replace ok : copyAt (S).pc R [v,y,w,mask] = true := (Bool.or_eq_true_iff.mp ok).resolve_left fun no => by
      obtain ⟨s,odd⟩ := Bool.and_eq_true_iff.mp no
      have := lead s
      simp only [beq_iff_eq] at odd
      omega
    simp only [copyAt,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨i,hi,⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := ok
    have small : half (S).pc R < 2 := by have := h.rank_lt u; unfold half; split_ifs <;> omega
    have hm : (E).tmap (descriptor 128) = some (operand a (M ℓ) (K ℓ) 64) := by
      have hh := h.maps.2.1
      rw [block_eq] at hh
      exact hh
    exact ⟨.A ⟨_,small⟩,i,hi,⟨at_,rfl,lead⟩,hd,hs,hb,by simp [hmask,Input.mask],hm⟩

omit hit in
theorem boxAt {g dst src cs mb cm}
    (site : program.body[(S).pc]? = some (g,
      .cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true))
    (run : Took E S (.cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true) out z) :
    inboundPC (S).pc ∧ ∃ (d : Input) (i : Nat), i < 8 ∧
      d.At (S).pc R ∧ (S).val E dst = some (base (mate R) (d.offset i)) ∧
      (S).val E src = some d.address ∧
      (S).val E mb = some (base (R/2*2) (8*i)) ∧
      cm.isSome = (d.mask R).isSome ∧ out.own = [out.unit.map fun _ => .issue .bulkMb] ∧
      out.unit.length = (d.peers R).length ∧
      ∀ k : Nat, ∀ unit, out.unit[k]? = some unit →
        ∃ q, (d.peers R)[k]? = some q ∧
          Delivery E S cs (base (mate R) (d.offset i)) 8192 (d.tensor ℓ a b) [] unit
            (bytes (ℓ.clusters.cta u (q/2*2)) (8*i) 8) (Input.payload ℓ u q (d.offset i)) := by
  obtain ⟨pos,d,i,hi,sends,hd,hs,hb,hc,hm⟩ := intent h x start le site
  obtain ⟨issued,units⟩ := tensorIssues run
  refine ⟨pos,d,i,hi,sends,hd,hs,hb,?_,issued,?_,?_⟩
  · cases cm <;> cases d <;> simp [Input.mask] at hc ⊢
  · rw [units _ hc,Input.destinations _ _ (h.rank_lt u),List.length_map]
  · intro j unit atUnit
    obtain ⟨w,ad,atD,p⟩ := placedPacket run hd hs hb hc hm atUnit
    exact Input.landed h (h.rank_lt u) hi atD p

theorem inbound {g dst src cs mb cm}
    (site : program.body[(S).pc]? = some (g,
      .cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true))
    (run : Took E S (.cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true) out z) :
    Writer ℓ u t.val home j (S).pc out := by
  obtain ⟨pos,d,i,hi,sends,_,_,_,_,_,_,contents⟩ := boxAt h x start le site run
  obtain ⟨k,_,_,unit,atJ,wr,mem⟩ := hit.payload run
  obtain ⟨q,kth,box⟩ := contents _ _ unit
  rcases box.writes atJ wr mem with ⟨b,lt,eq⟩|word
  · obtain ⟨_,where_,rfl⟩ := Loc.byte.inj eq
    exact .tile pos hi sends.sent (List.mem_of_getElem? kth) (Prod.mk.inj (Option.some.inj where_)).1.symm (by omega) (by omega)
  · exact .signal pos hi (within word).2.1 (within word).2.2

end Lachesis.Gemm.Traffic
