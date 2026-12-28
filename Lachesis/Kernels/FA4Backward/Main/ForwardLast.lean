import Kernels.FA4Backward.Main.ForwardMessage

/-! # The byte's final value in any admitted prefix

If a reset occurred, it follows a nonzero test. That test observed
the only send. Together the three actions are pairwise atomic. A
reset coherence-before that same send would therefore close a
program-order and communication cycle on a single location. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Alloc

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S} {σ : Stall S} {t : S.Thread}
  {c i k n : Nat} {a b r : H.E} {w : σ.E} {v : Val}

private theorem triangle (D : Setup S) (ok : H.Sound) (p : Post H c 0 a)
    (q : Post H c 1 b) (rf : H.X.rf a (hand c) r) (po : H.X.po r b) :
    H.X.co a b := by
  obtain ⟨na,wa,la,m,va,lowa⟩ := p.facts
  obtain ⟨nb,wb,lb,n,vb,lowb⟩ := q.facts
  have ne : a ≠ b := by
    rintro rfl
    obtain rfl := Val.num.inj (va.symm.trans vb)
    omega
  refine (H.ok.wf.co_total _ _ wa wb ⟨_,la,lb⟩ ne).resolve_right ?_
  intro bad
  let U : Set H.E := {e | ¬H.X.IsInit e ∧ H.X.In e (hand c)}
  have atomic : ∀ u v : U, H.X.AtomicWith u v :=
    fun u v => ((Handle.handEvents D ok c).strong D u.property.1 v.property.1
      u.property.2 v.property.2).atomic
  have nr : ¬H.X.IsInit r := by
    obtain ⟨_,_,_,_,_,_,_,ev,_⟩ := po
    simp [IsInit,ev]
  have lr := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
  let x : U := ⟨a,na,la⟩
  let y : U := ⟨b,nb,lb⟩
  let z : U := ⟨r,nr,lr⟩
  apply H.ok.scPerLoc U atomic x
  exact .tail (b:=y) (.tail (b:=z) (.single (.inr (.inl ⟨_,rf⟩)))
    (.inl po)) (.inr (.inr (.inl bad)))

theorem send_before_reset (D : Setup S) (ok : H.Sound) (p : Post H c 0 a)
    (q : Post H c 1 b) : H.X.co a b := by
  obtain ⟨t,i,n,_,lead,eq,odd,g,_,ev⟩ := id q
  obtain ⟨m,r,hr,sh,pass⟩ := g
  obtain ⟨v,hv,_⟩ := odd_stores lead odd sh pass
  obtain ⟨u,hu⟩ := H.earlier ev (m:=i) (j:=0) (n:=2)
    (z:=.acc ⟨[hand (block t)],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) v⟩)
    (.inr ⟨rfl,by decide⟩) (by rw [ownAt,hr]; simp [hv])
  have edge := H.po hu ev (.inr ⟨rfl,by decide⟩)
  rw [← eq] at hu
  obtain ⟨w,x,rf,wv,low⟩ := received ok D hu

  obtain ⟨hw,_,hl,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  have pw := ((written D ok hw hl wv).resolve_left (by rintro ⟨_,_⟩; omega)).2
  rw [Post.unique D ok pw p] at rf
  exact triangle D ok p q rf edge

theorem zero_start (D : Setup S)
    (no : ¬∃ e, Post σ.H c 0 e)
    (ev : σ.X.ev w = .own t (t,i) k (.acc ⟨[hand c],.read (.strong .relaxed .cluster)
      (.wait (.cmp .eq 8 false 0 false)) v⟩)) :
    ¬σ.X.Blocked σ.D σ.G w := by
  intro blocked
  obtain ⟨a,n,last,wv,h⟩ := blocked_value D blocked ev
  have low : n%2^8 = 1 := by simpa using h
  have pw := ((written D σ.sound last.1 last.2.1 wv).resolve_left (by rintro ⟨_,_⟩; omega)).2
  exact no ⟨_,pw⟩

theorem one_after (D : Setup S)
    (yes : ∃ e, Post σ.H c 0 e) (no : ¬∃ e, Post σ.H c 1 e)
    (ev : σ.X.ev w = .own t (t,i) k (.acc ⟨[hand c],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) v⟩)) :
    ¬σ.X.Blocked σ.D σ.G w := by
  intro blocked
  obtain ⟨a,n,last,wv,h⟩ := blocked_value D blocked ev
  have low : n%2^8 = 0 := by simpa using h
  have pw := ((written D σ.sound last.1 last.2.1 wv).resolve_right (by rintro ⟨_,_⟩; omega)).2
  have init := pw.resolve_right (fun pa => no ⟨_,pa⟩)
  obtain ⟨b,pb⟩ := yes
  obtain ⟨nb,wb,lb,_⟩ := pb.facts
  have ne : a ≠ b := by rintro rfl; exact nb init
  exact last.2.2 b wb lb (σ.H.ok.wf.co_init a b init wb ⟨_,last.2.1,lb⟩ ne)

theorem zero_after (D : Setup S)
    (yes : ∃ e, Post σ.H c 1 e)
    (ev : σ.X.ev w = .own t (t,i) k (.acc ⟨[hand c],.read (.strong .relaxed .cluster)
      (.wait (.cmp .eq 8 false 0 false)) v⟩)) :
    ¬σ.X.Blocked σ.D σ.G w := by
  intro blocked
  obtain ⟨a,n,last,wv,h⟩ := blocked_value D blocked ev
  have low : n%2^8 = 1 := by simpa using h

  have pa := ((written D σ.sound last.1 last.2.1 wv).resolve_left (by rintro ⟨_,_⟩; omega)).2
  obtain ⟨b,pb⟩ := yes
  obtain ⟨_,wb,lb,_⟩ := pb.facts
  exact last.2.2 b wb lb (send_before_reset D σ.sound pa pb)

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.one_after
#print axioms Lachesis.Backward.Main.Forward.zero_after
