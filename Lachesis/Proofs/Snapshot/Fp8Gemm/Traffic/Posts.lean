import Proofs.Snapshot.Fp8Gemm.Traffic.Arming
import Proofs.Snapshot.Fp8Gemm.Traffic.Writer

/-! # Initial barrier counts, posts and credit returns -/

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
theorem init_spec {p r v n : Nat} (ok : initAt p r v n) :
    ∃ off, v = base r off ∧ n = count r off ∧ off ≤ 336 ∧ off%8 = 0 ∧
      p = startPC off := by
  simp only [initAt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact ⟨_,ok.1.2,ok.2,ok.1.1.2,by omega,ok.1.1.1⟩

theorem beginAt {g addr n}
    (site : program.body[(S).pc]? = some (g,.mbInit addr n))
    (run : Took E S (.mbInit addr n) out z) : Writer ℓ u t.val home j (S).pc out := by
  obtain ⟨ns,vals,ok⟩ := placed h x start le site (by simp [inspect])
  simp only [inspect] at vals
  obtain ⟨v,m,ha,hn,rfl⟩ := mapM_two vals
  change initAt (S).pc R v m = true at ok
  obtain ⟨off,rfl,rfl,hi,al,hp⟩ := init_spec ok
  have gate := h.barrier (u := u) (t := t.val) (off := off) layout .here (by omega) al
  obtain ⟨d,hd,eq⟩ := fresh run ha hn gate
  rw [Nat.mod_eq_of_lt (show count R off < 2^32 by unfold count; split_ifs <;> omega)] at hd
  exact .init hi al hp hd (hit.init run ha gate) eq

theorem arm (site : program.body[(S).pc]? = some (some (630,true),
      .arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 632 (.disp 631 32 0) (.imm 1) (.reg 629)))
    (active : Guard.eval E S (some (630,true)) = some true)
    (run : Took E S (.arrive (.strong (.relaxed,.relaxed) .cluster)
      .cluster 632 (.disp 631 32 0) (.imm 1) (.reg 629)) out z) :
    Writer ℓ u t.val home j (S).pc out := by
  obtain ⟨ns,vals,ok⟩ := placed h x start le site (by simp [inspect])
  simp only [inspect] at vals
  obtain ⟨v,m,n,_,hn,ht,rfl⟩ := mapM_three vals
  simp only [profile,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨pc,rfl⟩,rfl⟩ := ok
  obtain ⟨lane,i,hi,reg⟩ := armed h x start le pc active
  have ha : (S).val E (.disp 631 32 0) = some (base (t.val%32) (208+8*i)) := by
    rw [TState.val,reg]
    change some (ofInt 32 ((base (t.val%32) (208+8*i) : Int) + 0)) = _
    rw [Int.add_zero,represent lane (by omega)]
  have gate := h.barrier (u := u) (t := t.val) (off := 208+8*i) layout
    (.there _ lane) (by omega) (by omega)
  obtain ⟨val,eq⟩ := receipt run ha hn ht gate
  exact .arm pc lane hi (hit.arrive run ha gate) eq

def localPost (p : Nat) : Bool := p == 419 || p == 447 || p == 503

theorem arriveLocal {o d addr n tx}
    (site : program.body[(S).pc]? = some (none,.arrive o (.sp .shared) d addr n tx))
    (pc : localPost (S).pc)
    (run : Took E S (.arrive o (.sp .shared) d addr n tx) out z) :
    Writer ℓ u t.val home j (S).pc out := by
  obtain ⟨ns,vals,ok⟩ := placed h x start le site (by simp [inspect])
  simp only [inspect] at vals
  obtain ⟨v,m,l,ha,_,_,rfl⟩ := mapM_three vals
  change postAt (S).pc R v m l = true at ok
  simp only [localPost,Bool.or_eq_true,beq_iff_eq] at pc
  simp only [postAt,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,in_slots] at ok
  obtain ⟨_,spec⟩ := ok
  rcases spec with ((((⟨⟨bad,_⟩,_⟩ | ⟨⟨hp,⟨i,hi,rfl⟩⟩,_⟩) | ⟨⟨hp,⟨i,hi,rfl⟩⟩,_⟩) |
    ⟨⟨bad,_⟩,_⟩) | ⟨⟨bad,_⟩,_⟩) | ⟨⟨bad,_⟩,_⟩
  · rcases pc with (w | w) | w <;> rw [w] at bad <;> contradiction
  · have gate := h.barrier (u := u) (t := t.val) (off := 304+8*i) layout .here (by omega) (by omega)
    exact .arrive (by omega) (by omega) (hit.arrive run ha gate)
  · have gate := h.barrier (u := u) (t := t.val) (off := 0+8*i) layout .here (by omega) (by omega)
    exact .arrive (.inr (.inl ⟨hp,by omega⟩)) (by omega) (hit.arrive run ha gate)
  all_goals omega

theorem arriveRemote {o d addr n tx}
    (site : program.body[(S).pc]? = some (none,
      .arrive o .cluster d addr n tx))
    (pc : localPost (S).pc = false)
    (ord : credit (S).pc → o = .strong (.relaxed,.relaxed) .cluster)
    (run : Took E S (.arrive o .cluster d addr n tx) out z) :
    Writer ℓ u t.val home j (S).pc out := by
  obtain ⟨ns,vals,ok⟩ := placed h x start le site (by simp [inspect])
  simp only [inspect] at vals
  obtain ⟨v,m,l,ha,hn,ht,rfl⟩ := mapM_three vals
  change postAt (S).pc R v m l = true at ok
  simp only [localPost,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at pc
  simp only [postAt,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,in_slots] at ok
  have hr := h.rank_lt u
  rcases ok with ⟨rfl,spec⟩
  rcases spec with ((((⟨⟨hp,⟨i,hi,rfl⟩⟩,rfl⟩ | ⟨⟨bad,_⟩,_⟩) | ⟨⟨bad,_⟩,_⟩) |
    ⟨⟨hp,⟨i,hi,rfl⟩⟩,_⟩) | ⟨⟨hp,rfl⟩,_⟩) | ⟨⟨hp,⟨i,hi,rfl⟩⟩,_⟩
  · have gate := h.barrier (u := u) (t := t.val) (off := 224+8*i) layout
      (.there 0 (by decide)) (by omega) (by omega)
    cases ord hp
    obtain ⟨_,eq⟩ := receipt run ha hn ht gate
    exact .ack hp hi (hit.arrive run ha gate) eq
  · omega
  · omega
  · have gate := h.barrier (u := u) (t := t.val) (off := 320+8*i) layout
      (.there 0 (by decide)) (by omega) (by omega)
    exact .arrive (by omega) (by omega) (hit.arrive run ha gate)
  · have peer : R ^^^ 1 < 4 := Nat.xor_lt_two_pow (show R < 2^2 from hr) (by decide)
    have gate := h.barrier (u := u) (t := t.val) (off := 336) layout
      (.there _ peer) (by decide) (by decide)
    exact .arrive (by omega) (by decide) (hit.arrive run ha gate)
  · have gate := h.barrier (u := u) (t := t.val) (off := 272+8*i) layout
      (.there (R/2*2) (by omega)) (by omega) (by omega)
    exact .arrive (by omega) (by omega) (hit.arrive run ha gate)

end Lachesis.Gemm.Traffic
