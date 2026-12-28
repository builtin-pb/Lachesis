import Kernels.FA4Backward.Main.ForwardHand
import Kernels.FA4Backward.Main.ForwardSites

/-! # There is one sender and one resetter at the hand-over byte

Distinguish the two by CTA rank. Both are the warp leader at the
single visit to instruction 761. Each write occupies its own stage.
Thus equality is equality of events under the graph's naming. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Alloc

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {c i j k q n m : Nat} {w a b : H.E} {r : Record} {y : Ev Place}

def Post (H : History S) (c q : Nat) (w : H.E) : Prop :=
  ∃ t : S.Thread, ∃ i n, t.1.val = 1 ∧ lane t = 0 ∧ hand c = hand (block t) ∧
    block t%2 = q ∧ Handle.Grant H t i ∧ n%2^8 = 1-q ∧
    H.X.ev w = .own t (t,i) (5-q) (.acc ⟨[hand (block t)],.write (.strong .relaxed .cluster) n⟩)

private theorem stage
    (g : Handle.Grant H t i) (lead : lane t = 0)
    (he : H.X.ev w = .own t (t,i) k (.acc ⟨[hand (block t)],.write (.strong .relaxed .cluster) n⟩)) :
    n%2^8 = 1-block t%2 ∧ k = 5-block t%2 := by
  obtain ⟨m,r,hr,h,ok⟩ := g
  obtain ⟨v,p,legal,rr⟩ := passed (grant_clean t m) h ok
  obtain ⟨d,j,eq,hy⟩ := H.own he
  have ni : d = i := congrArg Prod.snd eq.symm
  subst d
  rcases Nat.mod_two_eq_zero_or_one (block t) with even|odd
  · have low := (permit_bytes legal lead even).2
    by_cases tail : p.num 1 = 0
    all_goals
      rcases k with _|_|_|_|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
        simp [ownAt,hr,rr,grant,syncEvs,meetEv,lead,even,tail] at hy
    all_goals rw [even,← hy]; exact ⟨low,rfl⟩
  rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
    simp [ownAt,hr,rr,grant,syncEvs,meetEv,lead,odd] at hy
  all_goals omega

theorem written (D : Setup S) (ok : H.Sound)
    (hw : H.X.Writes w) (hl : H.X.In w (hand c)) (wv : H.X.wv w = .num n) :
    (n%2^8 = 0 ∧ (H.X.IsInit w ∨ Post H c 1 w)) ∨ (n%2^8 = 1 ∧ Post H c 0 w) := by
  by_cases hi : H.X.IsInit w
  · refine .inl ⟨?_,.inl hi⟩
    obtain ⟨l,v,ev⟩ := hi
    obtain rfl : hand c = l := by simpa [In,fp,ev] using hl
    have one : 1 < S.launches.length := by simp [D.ls]
    have z : H.X.wv w = .num 0 := by
      simp only [Exec.wv,ev,H.graph.initial_value ev]
      exact Launches.init_word (S:=S) ⟨1,one⟩ (l:=.hand (c-c%2)) nofun
    cases (wv.symm.trans z)
    rfl

  obtain ⟨t,i,k,y,ht,ev,g⟩ := Handle.handEvents D ok c w hi hl
  obtain ⟨lead,eq,⟨_,_,rfl,_⟩|⟨m,rfl,_⟩⟩ := hand_event g ev hl
  · simp [Writes,acc?,ev,Op.writes] at hw
  obtain rfl : m = n := by simpa [Exec.wv,acc?,ev] using wv
  obtain ⟨low,rfl⟩ := stage g lead ev
  have post : Post H c (block t%2) w := ⟨t,i,_,ht,lead,eq,rfl,g,low,ev⟩
  rcases Nat.mod_two_eq_zero_or_one (block t) with even|odd
  · rw [even] at post
    exact .inr ⟨by omega,post⟩
  rw [odd] at post
  exact .inl ⟨by omega,.inr post⟩

theorem Post.facts (post : Post H c q w) : ¬H.X.IsInit w ∧ H.X.Writes w ∧
    H.X.In w (hand c) ∧ ∃ n, H.X.wv w = .num n ∧ n%2^8 = 1-q := by
  obtain ⟨t,i,n,_,_,eq,_,_,lo,ev⟩ := post
  refine ⟨?_,by simp [Writes,acc?,ev,Op.writes],?_,n,by simp [Exec.wv,acc?,ev],lo⟩
  · simp [IsInit,ev]
  rw [In,fp_own ev,eq]
  exact List.mem_singleton.mpr rfl

theorem leader_eq (a : Active D t) (b : Active D u)
    (wa : warp t = 12) (wb : warp u = 12) (la : lane t = 0) (lb : lane u = 0)

    (same : hand (block t) = hand (block u)) (side : block t%2 = block u%2) :
    t = u := by
  have := Loc.hand.inj (Prod.mk.inj same).2
  apply Setup.thread_ext (a.launch.trans b.launch.symm) (by omega)
  unfold lane at la lb
  unfold warp at wa wb
  omega

theorem one_stage {S : Launches} {runs : S.Thread → List Record} {E}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host) E} {a b : E}
    {t : S.Thread} {x y z : Ev Place} {i k : Nat} {r : Record}
    (graph : S.prog.ExecutesUpTo runs X)
    (hr : (runs t)[i]? = some r) (atK : r.own[k]? = some [x])
    (ha : X.ev a = .own t (t,i) k y) (hb : X.ev b = .own t (t,i) k z) : a = b := by
  obtain ⟨name,inj,_,valid,_⟩ := graph
  have named {e : E} {w : Ev Place} (he : X.ev e = .own t (t,i) k w) :
      name e = .own t i k 0 := by
    obtain ⟨d,j,eq,nm,hy⟩ := Prog.own_name valid he
    have ni : d = i := congrArg Prod.snd eq.symm
    subst d
    cases j
    · exact nm
    simp [ownAt,hr,atK] at hy
  exact inj ((named ha).trans (named hb).symm)


theorem Post.unique (D : Setup S) (ok : H.Sound) (pa : Post H c q a) (pb : Post H c q b) :
    a = b := by
  obtain ⟨pos,emb,_⟩ := Cluster.rounds D ok
  obtain ⟨t,i,v,ht,la,ca,sa,ga,_,ea⟩ := pa
  obtain ⟨u,j,w,hu,lb,cb,sb,gb,_,eb⟩ := pb
  have atT : Active D t := ⟨ht⟩
  have atU : Active D u := ⟨hu⟩
  obtain ⟨wa,ia⟩ := grant_position (pos:=pos) (emb t atT) ⟨_,_,_,ea⟩ ga
  obtain ⟨wb,ib⟩ := grant_position (pos:=pos) (emb u atU) ⟨_,_,_,eb⟩ gb
  obtain rfl := leader_eq atT atU wa wb la lb (ca.symm.trans cb) (sa.trans sb.symm)
  obtain rfl := ia.trans ib.symm
  obtain ⟨m,r,hr,sh,ok⟩ := ga
  rcases Nat.mod_two_eq_zero_or_one (block t) with even|odd
  · obtain ⟨_,_,_,store,_⟩ := even_stores la even sh ok
    rw [← sa,even] at ea eb
    exact one_stage H.graph hr store ea eb
  obtain ⟨_,_,_,store⟩ := odd_stores la odd sh ok
  rw [← sa,odd] at ea eb
  exact one_stage H.graph hr store ea eb

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Post.unique
