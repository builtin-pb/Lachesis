import Kernels.FA4Backward.Main.AllocProtectState
import Kernels.FA4Backward.Main.HandleSafeBytes

/-! # How the two allocating lanes pass the grant

Rank zero's blocking update holds its strong message write. Rank
one's blocking test can only have read that write. Both blocking
operations hold their own later read-modify-writes. These are
execution precedence edges. No release semantics are ascribed to
the relaxed hand-over byte.
-/

namespace Lachesis.Backward.Main.Alloc
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {H : History S} {t : S.Thread} {i j k c : Nat}
  {x : Tag} {a b w : H.E} {v : Val} {y : Ev Place}

private theorem holds (wait : H.X.blocks a) (po : H.X.po a b)
    (hw : H.X.Writes b) (after : H.X.Reads b ∨ H.X.strong b) : H.X.Before a b :=
  .single (.inl (.inl ⟨.inl wait,po,.inr ⟨.inl hw,.inr (after.imp
    (fun r h => h.2 r) (fun h => .inl h))⟩⟩))

private theorem rank_zero (grant : Handle.Grant H t j) (lead : lane t = 0)
    (even : block t%2 = 0) (he : H.X.ev b = .own t (t,i) k y)
    (lt : j < i ∨ j = i ∧ 2 < k) (hw : H.X.Writes b)
    (after : H.X.Reads b ∨ H.X.strong b) :
    ∃ z, Changed H (block t) z .take ∧ H.X.Before z b := by
  obtain ⟨m,r,hr,h,ok⟩ := grant
  obtain ⟨u,p,legal,rr⟩ := passed (grant_clean t m) h ok
  obtain ⟨z,hz⟩ := H.earlier he (j:=0)
    (z:=.acc ⟨[word (block t)],.rmw .weak (.alloc (p.num 0) 16)
      (some (.wait (.room 16))) (u.own 2)⟩) lt
    (by rw [ownAt,hr,rr]; simp only [Alloc.grant,lead,even,↓reduceIte]; rfl)
  rw [permit,ite_eq_left ⟨lead,even⟩,decide_eq_true_eq] at legal
  exact ⟨z,⟨t,j,p.num 0,u.own 2,hz,fun _ => legal.1⟩,
    holds (by simp [blocks,acc?,hz,Op.blocks]) (H.po hz he lt) hw after⟩

theorem hand_event (g : Handle.Grant H t i) (he : H.X.ev w = .own t (t,i) k y)
    (hl : H.X.In w (hand c)) :
    lane t = 0 ∧ hand c = hand (block t) ∧
      ((∃ cmp v, y = .acc ⟨[hand (block t)],.read (.strong .relaxed .cluster)
        (.wait (.cmp cmp 8 false 0 false)) v⟩ ∧ (block t%2 = 1 → cmp = .ne)) ∨
       (∃ n, y = .acc ⟨[hand (block t)],.write (.strong .relaxed .cluster) n⟩ ∧
         2 < k ∧ (block t%2 = 1 → n = 0))) := by
  obtain ⟨m,r,hr,h,ok⟩ := g
  obtain ⟨u,p,_,rr⟩ := passed (grant_clean t m) h ok
  obtain ⟨n,j,eq,hy⟩ := H.own he
  have ni : n = i := congrArg Prod.snd eq.symm
  subst n
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (hand c) := by
    unfold hand; infer_instance
  rw [In,fp_own he] at hl
  have raw := lone.mem.mp hl
  have noStore : hand c ∉ sharedBytes (block t) 288 4 := by
    simp [mem_sharedBytes,hand,FA4Causal.sm]
  by_cases lead : lane t = 0
  · rcases Nat.mod_two_eq_zero_or_one (block t) with even|odd
    · by_cases tail : p.num 1 = 0
      all_goals
        rcases k with _|_|_|_|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
          simp [ownAt,hr,rr,Alloc.grant,syncEvs,meetEv,lead,even,tail] at hy
      all_goals subst y
      all_goals try (simp [Ev.fp,hand,word,Alloc.mem_cells,Script.shuffle_slot] at raw; done)
      all_goals try exact (noStore raw).elim
      all_goals
        refine ⟨lead,List.mem_singleton.mp raw,?_⟩
        first
        | exact .inl ⟨.eq,_,rfl,by omega⟩
        | exact .inr ⟨_,rfl,by decide,by omega⟩
    rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
      simp [ownAt,hr,rr,Alloc.grant,syncEvs,meetEv,lead,odd] at hy
    all_goals subst y
    all_goals try (simp [Ev.fp,hand,Script.shuffle_slot] at raw; done)
    all_goals try exact (noStore raw).elim
    all_goals
      refine ⟨lead,List.mem_singleton.mp raw,?_⟩
      first
      | exact .inl ⟨.ne,_,rfl,fun _ => rfl⟩
      | exact .inr ⟨_,rfl,by decide,fun _ => rfl⟩
  rcases k with _|_|_|k <;> rcases j with _|_|j <;>
    simp [ownAt,hr,rr,Alloc.grant,syncEvs,meetEv,lead] at hy
  all_goals subst y
  all_goals simp [Ev.fp,hand,Script.shuffle_slot] at raw

private theorem sent (ev : Handle.Census H) (hw : H.X.Writes w) (hl : H.X.In w (hand c))
    (nw : ¬H.X.IsInit w) (nz : H.X.wv w ≠ .num 0) :
    ∃ z, Changed H c z .take ∧ H.X.Before z w := by
  obtain ⟨t,i,k,y,he,g⟩ := ev.writes c (hand c) w (.inr rfl) hl nw hw
  obtain ⟨lead,eq,⟨_,_,rfl,_⟩|⟨n,rfl,lt,reset⟩⟩ := hand_event g he hl
  · simp [Writes,acc?,he,Op.writes] at hw
  rcases Nat.mod_two_eq_zero_or_one (block t) with even|odd
  · have ct : c-c%2 = block t-block t%2 := Loc.hand.inj (Prod.mk.inj eq).2
    obtain ⟨z,hz,prior⟩ := rank_zero g lead even he (.inr ⟨rfl,lt⟩) hw
      (.inr (by simp [strong,scope?,acc?,he,Op.scope?]))
    exact ⟨z,by simpa only [Changed,word,ct] using hz,prior⟩
  exact (nz (by simp [wv,acc?,he,reset odd])).elim

theorem nonzero (ev : Handle.Census H) (D : Setup S)
    (ha : H.X.ev a = .own t (t,i) k (.acc ⟨[hand c],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) v⟩)) :
    ∃ w, H.X.Writes w ∧ H.X.In w (hand c) ∧ ¬H.X.IsInit w ∧ H.X.wv w ≠ .num 0 ∧
      H.X.rf w (hand c) a := by
  have read : H.X.Reads a := by simp [Reads,acc?,ha,Op.reads]
  have fa : H.X.fp a = [hand c] := by rw [fp_own ha]; rfl
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total a (hand c) read (by simp [In,fa])
  obtain ⟨hw,_,hl,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨_,fw,_⟩ := ev.message D hw hl
  have nz : H.X.wv w ≠ .num 0 := by
    intro hz
    have first : H.X.rv a = .num 1 := by simp [rv,acc?,ha,Op.rv?,ev.received D ha]
    have eq : H.X.rv a = H.X.wv w := by
      refine H.ok.rv_eq read ?_ (fw.trans fa.symm) (.inr ⟨0,8,hz,?_,by simp [fa]⟩)
      · intro l h
        obtain rfl : l = hand c := by simpa [In,fa] using h
        exact rf
      intro l h
      obtain rfl : l = hand c := by simpa [fa] using h
      rw [H.graph.space]
      simp [Launches.prog,D.ls,hand,Vars.spaceOf,Space.bits]
    rw [eq,hz] at first
    cases first
  have nw : ¬H.X.IsInit w := by
    rintro ⟨l,d,he⟩
    obtain rfl : hand c = l := by simpa [In,fp,he] using hl
    have one : 1 < S.launches.length := by simp [D.ls]
    apply nz
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word (S:=S) ⟨1,one⟩ (l:=.hand (c-c%2)) nofun
  exact ⟨w,hw,hl,nw,nz,rf⟩

/-- A nonzero test depends on the allocating lane's actual grant,
even if the waiter's own instruction has yet to finish. -/
theorem delivered (ev : Handle.Census H) (D : Setup S)
    (ha : H.X.ev a = .own t (t,i) k (.acc ⟨[hand c],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) v⟩)) :
    ∃ z, Changed H c z .take ∧ H.X.Before z a := by
  obtain ⟨w,hw,hl,nw,nz,rf⟩ := nonzero ev D ha
  obtain ⟨z,hz,prior⟩ := sent ev hw hl nw nz
  exact ⟨z,hz,prior.trans (.single (.inr (.inr ⟨_,rf⟩)))⟩

theorem grant_before (ev : Handle.Census H) (D : Setup S) (g : Handle.Grant H t j)
    (lead : lane t = 0) (lt : j < i) (he : H.X.ev b = .own t (t,i) k y)
    (hw : H.X.Writes b) (hr : H.X.Reads b) :
    ∃ z, Changed H (block t) z .take ∧ H.X.Before z b := by
  rcases Nat.mod_two_eq_zero_or_one (block t) with even|odd
  · exact rank_zero g lead even he (.inl lt) hw (.inl hr)
  obtain ⟨m,r,hr',h,ok⟩ := g
  obtain ⟨v,hv,_⟩ := odd_stores lead odd h ok
  obtain ⟨a,ha⟩ := H.earlier he (n:=2) (j:=0)
    (z:=.acc ⟨[hand (block t)],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) v⟩) (.inl lt) (by rw [ownAt,hr']; simp [hv])
  obtain ⟨z,hz,prior⟩ := delivered ev D ha
  exact ⟨z,hz,prior.trans (holds (by simp [blocks,acc?,ha,Op.blocks])
    (H.po ha he (.inl lt)) hw (.inl hr))⟩

end Lachesis.Backward.Main.Alloc

#print axioms Lachesis.Backward.Main.Alloc.grant_before
