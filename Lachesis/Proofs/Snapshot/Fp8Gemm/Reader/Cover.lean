import Proofs.Snapshot.Fp8Gemm.Reader.Turns

/-!
# Covering even partial visits

No issued record with PC in the shared response segment can be
missed. An exit cannot come from a padded failed visit.
-/
namespace Lachesis.Gemm.Reader

open Project Flow Front Scheduler

variable {ℓ : KLaunch} {u t a b c n : Nat} {rs : List (StepOut Loc)}
  (d : Client) (h : Host ℓ program a b c)
  (x : Trace (ℓ.env program u t) rs) (start : x.st 0 = (ℓ.env program u t).start)

local notation "S" => sites d

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4500000 in
theorem separated :
    Interval.check ⟨0,(S).first,[]⟩ program.body = true ∧
    Interval.check ⟨0,(S).branch,[]⟩ program.body = true ∧
    (S).first ≤ (S).header ∧ (S).header ≤ (S).probe ∧
    (S).probe+23 ≤ (S).branch ∧ (S).branch < program.body.length := by
  cases d <;> exact ⟨by by_reduction,by by_reduction,by decide +kernel⟩

namespace Session

variable {d x} {p : Nat} {head site : Nat → Nat} (s : Session (u := u) (t := t)
    (ℓ := ℓ) (rs := rs) d x p n head site)
include s

theorem span {m : Nat} (hm : m ≤ n) :
    head m ≤ site m ∧ site m+23 < head (m+1) := by
  obtain ⟨q,eq,post⟩ := (s.visits.run _ hm).later
  exact ⟨(s.visits.order m).1,eq.symm ▸ Nat.lt_succ_of_le post.le⟩

theorem body {k m : Nat} (hm : m ≤ n)
    (lo : head m ≤ k) (hi : k < head (m+1)) (live : k ≤ rs.length) :
    ((x.st k).pc < (sites d).probe ∧ (x.st k).pc ≤ (sites d).branch) ∨
    (site m ≤ k ∧ k < site m+23 ∧ (x.st k).pc = (sites d).probe+(k-site m)) ∨
    ((sites d).probe+23 ≤ (x.st k).pc ∧ (x.st k).pc ≤ (sites d).branch) := by
  have r := s.visits.run m hm
  have h := (separated d).2.2.2.2.1
  by_cases earlier : k < site m
  · have lt := (r.prior.inside lo earlier live).2
    exact .inl ⟨lt,by omega⟩
  by_cases inside : k < site m+23
  · exact .inr (.inl ⟨by omega,inside,r.whereAt k (by omega) inside live⟩)
  obtain ⟨q,eq,post⟩ := r.later
  refine .inr (.inr ?_)
  rcases (show k ≤ q by omega).eq_or_lt with rfl | lt
  · rw [post.endAt live]
    exact ⟨h,le_rfl⟩
  obtain ⟨l,r'⟩ := post.inside (by omega) lt live
  exact ⟨l,r'.le⟩

theorem covers {k : Nat} (live : k ≤ rs.length)
    (lo : (sites d).probe ≤ (x.st k).pc) (hi : (x.st k).pc < (sites d).probe+23) :
    ∃ m ≤ n, k = site m + ((x.st k).pc - (sites d).probe) := by
  obtain ⟨initial,after,a',b',c',_⟩ := separated d
  have first : p ≤ k := by
    by_contra! lt
    have high : (sites d).first < (x.st k).pc := by
      have : (sites d).first < (sites d).probe := by cases d <;> decide
      omega
    have := x.past_head initial high lt.le s.reached
    rw [s.entry] at this
    omega
  have base : head 0 ≤ k := by
    by_contra! lt
    have := (s.setup.inside first lt live).2
    omega
  have end' : k < head (n+1) := by
    by_contra! more
    have high : (sites d).branch < (x.st (head (n+1))).pc := by
      rw [s.visits.exit (more.trans live)]
      omega
    have := x.past_head after high more live
    omega
  obtain ⟨m,hm,l,r⟩ := s.visits.locate base end'
  refine ⟨m,hm,?_⟩
  rcases s.body hm l r live with _ | _ | _ <;> omega

theorem past {k : Nat} (live : k ≤ rs.length) (large : (sites d).branch < (x.st k).pc) :
    head (n+1) ≤ k := by
  obtain ⟨initial,_,a',b',c',_⟩ := separated d
  by_contra! short
  have first : p ≤ k := by
    by_contra! earlier
    have high : (sites d).first < (x.st k).pc := by omega
    have := x.past_head initial high earlier.le s.reached
    rw [s.entry] at this
    omega
  have base : head 0 ≤ k := by
    by_contra! lt
    have := (s.setup.inside first lt live).2
    omega
  obtain ⟨m,hm,l,r⟩ := s.visits.locate base short
  rcases s.body hm l r live with _ | _ | _ <;> omega

theorem terminal (ex : Exited (ℓ.env program u t) (x.st rs.length)) :
    site n+23 < rs.length := by
  have large : program.body.length ≤ (x.st rs.length).pc := List.getElem?_eq_none_iff.mp ex
  exact (s.span le_rfl).2.trans_le
    (s.past le_rfl ((separated d).2.2.2.2.2.trans_le large))

end Session
end Lachesis.Gemm.Reader
