import Kernels.MoeDispatch.Exchange.Announce
import Kernels.MoeDispatch.Exchange.Side

/-! # The combine half of the alternating flag protocol -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}

/-- Lanes 0 through 7 perform the exchange. The rest of the first warp can also read phase. -/
def Combines (H : History S C) : Prop :=
  ∀ {t : S.Thread} {j r}, r < 8 → t.1.val = launch j 5 r →
    ∃ (allow : Record → Prop) (P : H.Prefix t allow), ∃ n,
      P.Aligned ∧ Nonempty (Combine.Prelude P r n t.2.1.val t.2.2.val)

def Announced (H : History S C) (j s r : Nat) (w : H.E) : Prop :=
  s < 8 ∧ r < 8 ∧ ∃ t : S.Thread, t.1.val = launch j 5 s ∧
    t.2.1.val = 0 ∧ t.2.2.val = r ∧ AtStep H t (entry t.1.val+14+18) 0 w

def Awaited (H : History S C) (j s r : Nat) (e : H.E) : Prop :=
  s < 8 ∧ r < 8 ∧ ∃ t : S.Thread, t.1.val = launch j 5 r ∧
    t.2.2.val = s ∧ AtStep H t (Combine.pollStart t.2.1.val s (entry t.1.val+14)+8) 1 e

namespace Combines
variable (A : Combines H)
    {j s r : Nat} {w e : H.E} {t : S.Thread}

include A

theorem past_grid {i k y} (code : t.1.val/8%6 = 5)
    (ev : H.X.ev e = .own t (t,i) k y) (lt : entry t.1.val+13 < i) :
    H.PastGrid e := by
  have a : t.1.val/8/6 = t.1.val/48 := Nat.div_div_eq_div_mul _ 8 6
  have idx : t.1.val = launch (t.1.val/48) 5 (t.1.val%8) := by unfold launch; omega
  obtain ⟨_,P,_,pa,⟨p⟩⟩ := A (Nat.mod_lt _ (by decide)) idx
  exact past pa ev lt p.waited

theorem aliased (hw : Announced H j s r w) :
    ∃ f t q k, H.X.ev f = .own t q k (.fence .aliased) ∧ H.PastGrid f ∧ H.X.po f w := by
  obtain ⟨hs,hr,t,idx,x,rfl,y,ev⟩ := hw
  obtain ⟨_,P,_,pa,⟨p⟩⟩ := A hs idx
  have hf := p.alias_fence hr x
  obtain ⟨f,evf,po⟩ := previous pa ev (i := entry t.1.val+14+17) (k:=0)
    (x:=.fence .aliased) (by omega) (by rw [hf]; rfl)
  exact ⟨f,t,_,_,evf,past pa evf (by omega) p.waited,po⟩

theorem posts (K : Clock H) (hw : Announced H j s r w) :
    ∃ t : S.Thread, ∃ q k, t.1.val = grid (2*j+1) s ∧
      H.X.ev w = .own t q k (.acc ⟨heapBytes t.1.val r (offset C.capacity (2*j+1) s) 4,
        .write (.strong (mode (2*j+1)) .sys) (tag C.before (2*j+1))⟩) := by
  obtain ⟨hs,hr,t,idx,x,rfl,hw⟩ := hw
  obtain ⟨_,P,_,pa,⟨p⟩⟩ := A hs idx
  have ev := hw.action pa (p.store hr x)
  rw [p.phase_value hr K pa hs idx ev (by omega),Nat.mod_eq_of_lt (tag_lt _ _)] at ev
  rw [combine,combine_offset,mode,ite_eq_right (by omega)]
  exact ⟨t,_,_,idx,ev⟩

theorem polls (K : Clock H) (he : Awaited H j s r e) :
    ∃ t : S.Thread, ∃ q k v, t.1.val = grid (2*j+1) r ∧
      H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r (offset C.capacity (2*j+1) s) 4,
        .read (.strong .relaxed .sys) (.wait (.cmp .ne 32 true (tag C.before (2*j+1)) true)) v⟩) := by
  obtain ⟨hs,hr,t,idx,rfl,he⟩ := he
  obtain ⟨_,P,_,pa,⟨p⟩⟩ := A hr idx
  have word : (P.recd (Combine.pollStart t.2.1.val t.2.2.val (entry t.1.val+14)+8)).own[1]? =
      some [.acc ⟨heapBytes t.1.val r (At.combine C.capacity t.2.2.val) 4,
        .read (.strong .relaxed .sys) (.wait (.cmp .ne 32 true (reply p.f p.c 0) true)) (p.s.own 1)⟩] := by
    rw [p.spin_at hs]
    rfl
  have ev := he.action pa word
  rw [p.phase_value hs K pa hr idx ev (by unfold Combine.pollStart; split <;> omega)] at ev
  rw [combine,combine_offset]
  exact ⟨t,_,_,_,idx,ev⟩

theorem once (hw : Announced H j s r w) (he : Announced H j s r e) : w = e := by
  obtain ⟨hs,hr,t,idx,x,u,a⟩ := hw
  obtain ⟨_,_,v,idx',x',u',b⟩ := he
  obtain rfl := AllReduce.thread_ext (t:=t) (u:=v) (idx.trans idx'.symm)
    (x.trans x'.symm) (u.trans u'.symm)
  obtain ⟨_,P,_,pa,⟨p⟩⟩ := A hs idx
  exact a.once b pa (p.store (u.trans_lt hr) x)

theorem receive (he : Awaited H j s r e)
    (finish : ∀ t : S.Thread, t.1.val = grid (2*j+1) r → ∃ q k e, H.X.ev e = .own t q k .exit) :
    ∃ g, Acquired H e g := by
  obtain ⟨hs,hr,t,idx,rfl,y,ev⟩ := he
  obtain ⟨_,P,_,pa,⟨p⟩⟩ := A hr idx
  obtain ⟨q,k,b,hb⟩ := finish t (by rwa [combine])
  obtain ⟨i,rfl,_⟩ := H.exit_pos hb
  have last := History.Prefix.exit_lower pa hb p.front
  rw [Combine.barAt,ite_eq_left (by omega)] at last
  obtain ⟨g,eg,_⟩ := previous pa hb (i:=Combine.acquireAt t.2.1.val t.2.2.val (entry t.1.val+14))
    (k:=0) (x:=.fence (.thread .acquire .sys)) (by omega) (by rw [p.acquire hs]; rfl)
  exact ⟨g,t,_,_,eg,H.po ev eg (.inl (by rw [Combine.acquireAt,ite_eq_left hs]; omega))⟩

omit A in
theorem threads (H : History S C) (κ : Fin S.launches.length) (code : κ.val/8%6 = 5) :
    S.launches[κ].ℓ.nthreads = 256 := by
  rw [H.contract.call,code]
  simp only [Calls.run,KLaunch.nthreads,PTX.vol,Nat.mul_one]
  rfl

omit A in
theorem lane (H : History S C) (hj : j < C.count) (hs : s < 8) (hr : r < 8) :
    ∃ t : S.Thread, t.1.val = launch j 5 r ∧ t.2.1.val = 0 ∧ t.2.2.val = s := by
  let κ : Fin S.launches.length := ⟨launch j 5 r,by rw [H.contract.length]; unfold launch; omega⟩
  have pos := (H.admits κ).launchable
  have n := threads H κ (by dsimp [κ,launch]; omega)
  exact ⟨⟨κ,⟨0,pos.1⟩,⟨s,by rw [n]; omega⟩⟩,rfl,rfl,rfl⟩

theorem finished (hj : j < C.count) (hs : s < 8) (hr : r < 8)
    (finish : ∀ t : S.Thread, t.1.val = grid (2*j+1) r → ∃ q k e, H.X.ev e = .own t q k .exit) :
    ∃ e, Awaited H j s r e := by
  obtain ⟨t,idx,_,rfl⟩ := lane H hj hs hr
  obtain ⟨_,P,_,pa,⟨p⟩⟩ := A hr idx
  obtain ⟨q,k,b,hb⟩ := finish t (by rwa [combine])
  obtain ⟨i,rfl,_⟩ := H.exit_pos hb
  have last := History.Prefix.exit_lower pa hb p.front
  rw [Combine.barAt,ite_eq_left (by omega),Combine.acquireAt,ite_eq_left hs] at last
  obtain ⟨e,he,_⟩ := previous pa hb (i:=Combine.pollStart t.2.1.val t.2.2.val (entry t.1.val+14)+8)
    (k:=1) (x:=.acc ⟨heapBytes t.1.val r (At.combine C.capacity t.2.2.val) 4,
      .read (.strong .relaxed .sys) (.wait (.cmp .ne 32 true (reply p.f p.c 0) true)) (p.s.own 1)⟩)
    (by omega) (by rw [p.spin_at hs]; rfl)
  exact ⟨e,hs,hr,t,idx,rfl,_,he⟩

def side (K : Clock H) (cov : Covered H 1 (Announced H)) : Side H 1 where
  sent := Announced H
  poll := Awaited H
  posts := A.posts K
  polls := A.polls K
  writes := cov
  once := A.once
  finished := A.finished
  receive := A.receive

end Combines
end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.Combines.side
