import Kernels.SparseAttention.BankPassed

/-! # Following an earlier wait back to any required contribution -/

namespace Lachesis.SparseAttention.Bank
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k} {z : Job}
  {i j p n m s o : Nat} {c : Fin k.nctas} {w : Address} {e : H.E}

def Cross (H : History k d) (c : Fin k.nctas) (e : H.E) :=
  ∀ ⦃t u : Thread k⦄ ⦃o p z n s⦄, t.1 = c → u.1 = c → Returned H e t o (p+1) →
    z ∈ work k H.runs c → Pulse u z (give n o p s) → o < 229624 → Passed H e u n

theorem Clock.cross (C : Clock H) (early : (plan H c).Earlier H.X e) : Cross H c e := by
  rintro t u o p z n s ht hu ⟨i,q,v,site,hq,lt⟩ hz pulse hi
  obtain ⟨_,_,tag,_⟩ := C.tag site
  let w : Address := ⟨o,⟨tag.word.1,hi⟩,tag.word.2.2⟩
  have wait : (plan H c).wait w (p+1) q := ⟨t,i,v,ht,site,hq⟩
  have hz' : z ∈ work k H.runs u.1 := hu.symm ▸ hz
  have owed := Pulse.owes hz' pulse
  rw [hu] at owed
  obtain ⟨b,hb⟩ := required_index owed
  obtain ⟨a,⟨l,j,s',hl,h⟩,bef,_⟩ :=
    early _ _ _ wait lt p (by omega) b hb.bound
  have eq := h.index
  rw [hl] at eq
  obtain rfl : s = s' := hb.raw eq
  obtain ⟨r,g⟩ := C.ranked h.site w.2.1
  obtain ⟨_,_,ac⟩ := g.when_
  obtain rfl : l = u :=
    author.unique (Pulse.author_of ac w.2.1) (pulse.author_of w.2.1) (hl.trans hu.symm)
  exact h.passed C (C.at_rank h.site w.2.1 hz' pulse) (.inr (bef.trans lt))

/-- All lanes which wait on a given bank address. On the PV-complete
ring both gatherers and softmax lanes wait, at different tile indices. -/
def reads (o : Nat) (t : Thread k) :=
  if o = 229416 then Issuer t ∨ Gatherer t
  else if o = 229424 ∨ o = 229456 then 10 ≤ wp t
  else if 229432 ≤ o ∧ o < 229456 then wp t < 4
  else if 229464 ≤ o ∧ o < 229488 then wp t < 4 ∨ Gatherer t
  else if o = 229560 then Gatherer t
  else if 229568 ≤ o ∧ o < 229600 then wp t < 4
  else if 229600 ≤ o then wp t = 9 ∧ ln t < 8
  else Issuer t

theorem reader (w : Pulse t z (Progress.wait n o p)) (hi : o < 229624) : reads o t := by
  cases w <;> unfold reads <;> split_ifs <;>
    first | omega | assumption | exact .inl (by assumption) | exact .inr (by assumption) |
      exact ⟨by assumption,by assumption⟩

def Reused (H : History k d) (c : Fin k.nctas) (e : H.E) (o p : Nat) :=
  ∀ u : Thread k, u.1 = c → reads o u → Returned H e u o p

theorem Reused.some (h : Reused H c e w.val p) :
    ∃ q, (plan H c).wait w p q ∧ H.X.Before q e := by
  have use : ∃ t : Thread k, t.1 = c ∧ reads w.val t := by
    obtain ⟨l,hl,il⟩ := issuing H c
    obtain ⟨g,hg,ig,_⟩ := Progress.group H c (by decide : 0 < 4)
    obtain ⟨r,hr,er⟩ := at_lane H c (by decide : 320 < 384)
    obtain ⟨s,hs,es⟩ := at_lane H c (by decide : 0 < 384)
    obtain ⟨m,hm,em⟩ := at_lane H c (by decide : 288 < 384)
    have soft : wp s < 4 := by unfold wp; omega
    have rot : 10 ≤ wp r := by unfold wp; omega
    have mask : wp m = 9 ∧ ln m < 8 := by unfold wp ln; omega
    unfold reads
    split_ifs <;> first
      | exact ⟨l,hl,.inl il⟩
      | exact ⟨r,hr,rot⟩
      | exact ⟨s,hs,soft⟩
      | exact ⟨s,hs,.inl soft⟩
      | exact ⟨g,hg,ig⟩
      | exact ⟨m,hm,mask⟩
      | exact ⟨l,hl,il⟩
  obtain ⟨t,ht,read⟩ := use
  obtain ⟨i,q,v,s,ev,b⟩ := h t ht read
  exact ⟨_,⟨t,i,v,ht,s,ev⟩,b⟩

theorem one_issuer (h : Issuer t) (g : Issuer u) (hc : t.1 = u.1) : t = u :=
  History.same_elected hc (h.1.trans g.1.symm) h.2 g.2

theorem firstBox (k : KLaunch) (r j w : Nat) : 0 < (if skipped k r j w then 1 else 16) := by
  split <;> decide

end Lachesis.SparseAttention.Bank
