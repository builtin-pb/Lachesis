import Proofs.Snapshot.Fp4Gemm.StallGrant

/-! # The allocation holds nobody first

The even CTA's lane 0 finds both allocators as the launch left them (`has_room`) and the byte empty (`byte_empty`). The byte is emptied
only after it was set (`emptied_later`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  {t s : Thread ℓ} {a i j k st m n : Nat} {r : StepOut Loc} {c : Slot} {p : Spot} {e : {e // C.D e}}

/-- Lane 0 of a CTA. -/
theorem lane_eq (cta : s.1.val = t.1.val) (a : s.2.val = 0) (b : t.2.val = 0) : s = t := Prod.ext (Fin.ext cta) (Fin.ext (a.trans b.symm))

theorem pair_eq (p : pair s = pair t) (q : rank s = rank t) (a : s.2.val = 0) (b : t.2.val = 0) : s = t :=
  lane_eq (by have := own_eq s; have := own_eq t; omega) a b

theorem Host.lane0 (h : Host ℓ) (t : Thread ℓ) (q : Nat) (hq : q < 2) : ∃ s : Thread ℓ, pair s = pair t ∧ rank s = q ∧ s.2.val = 0 ∧ kind s = 0 := by
  have := h.pair_lt t; have := h.ctas; have := h.threads
  refine ⟨(⟨2 * pair t + q,by omega⟩,⟨0,by omega⟩),?_,?_,rfl,by simp [kind]⟩
  · simp only [pair]; omega
  · simp only [rank]; omega

namespace Halt
variable (H : Halt C v live wins) (T : Tale v live wins)

omit H T in
theorem grant_made (zero : kind s = 0) : Made s (wins s) grantAt := (steps_iff (by decide)).mpr ⟨zero,.inl rfl⟩

include H T

/-- An event past the first stage is of a record that did not fail. -/
theorem fine_at (more : ∀ x, waitsMore (callAt s p x)) (R : Row T s p m r) (name : v.name e = .own s m (k+1) 0) :
    ((v.run s).st (m+1)).fault = false := by
  rcases heads_or (more _) R.run (H.clean R.le) with ⟨ok,_⟩ | ⟨_,_,_,bad⟩
  · exact ok
  have read := v.index.atName e
  rw [name] at read
  simp [Prog.evAt,ownAt,R.row,bad] at read

/-- The byte was set once the odd CTA's lane passed its wait for it, or only waits further on. -/
theorem set_before (lane : s.2.val = 0) (odd : rank s = 1) (R : Row T s grantAt m r) (good : ((v.run s).st (m+1)).fault = false)
    (held : m < live s ∨ ∃ e k fp, ∃ o : Op Empty .thread, C.H.ev e = .own s (s,m) k (.acc ⟨fp,o⟩) ∧ o.writes = true ∧ (o.reads = true ∨ o.scope?.isSome = true) ∧ 2 < k) :
    ∃ q w x t₀ m₀ b₀ r₀, v.name q = .own s m 2 0 ∧ C.H.ev q = .own s (s,m) 2 (.acc ⟨[.hand (2 * pair s)],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) x⟩) ∧
      C.H.rf w (.hand (2 * pair s)) q ∧ t₀.2.val = 0 ∧ pair t₀ = pair s ∧ rank t₀ = 0 ∧ Row T t₀ grantAt m₀ r₀ ∧ v.name w = .own t₀ m₀ 6 0 ∧
      C.H.ev w = .own t₀ (t₀,m₀) 6 (.acc ⟨[.hand (2 * pair s)],.write (.strong .relaxed .cluster) (b₀+1)⟩) := by
  obtain ⟨mt,b,w,w',rfl⟩ := H.host.grant1 good (by omega) odd R.run
  have occ : ownAt C.runs s m 2 0 = some (.acc ⟨[.hand (2 * pair s)],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) (.num (b+1))⟩) := by
    rw [ownAt,R.row]; rfl
  obtain ⟨q,hq⟩ : ∃ q : {e // C.D e}, v.name q = .own s m 2 0 := by
    rcases held with lt | ⟨e,k,fp,o,ev,wr,strong,late⟩
    · exact H.event lt occ
    · exact (returned H ev (.inr ⟨rfl,late⟩) occ).imp fun _ h => h.1
  have ev := Prog.ev_own v.index.atName hq occ
  obtain ⟨w₀,t₀,m₀,b₀,r₀,rf,l0,home,even,R₀,name,evw⟩ := found_set H T ev
  exact ⟨q,w₀,_,t₀,m₀,b₀,r₀,hq,ev,rf,l0,home,even,R₀,name,evw⟩

/-- The value the byte was set to. -/
theorem set_value (lane : t.2.val = 0) (even : rank t = 0) (R : Row T t grantAt m r) (good : ((v.run t).st (m+1)).fault = false) {b x : Nat} {l : Loc}
    (ev : C.H.ev e = .own t (t,m) 6 (.acc ⟨[l],.write (.strong .relaxed .cluster) (b+1)⟩)) (name : v.name e = .own t m 6 0) (hx : C.H.wv e = .num x) : x = 1 := by
  obtain ⟨mt,b',y,x₂,x₃,w,w',cells,more,_,_,fit,rfl⟩ := H.host.grant0 good (by omega) even R.run
  have occ : ownAt C.runs t m 2 0 = some (.acc ⟨[.alloc t.1.val],.rmw .weak (.alloc b' 16) (some (.wait (.room 16))) y⟩) := by rw [ownAt,R.row]; rfl
  obtain ⟨q,_,evq⟩ := returned H ev (.inr ⟨rfl,by decide⟩) occ
  have ans := C.admitted.waitsSatisfied q _ (by rw [Exec.acc?,evq]; rfl) rfl
  have zero := fits_first fit (by simpa [Op.answers,Op.mapR] using ans)
  have ev' := v.index.own name R.row (v := .acc ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) (b'+1)⟩) (by rfl)
  rw [Exec.wv,Exec.acc?,ev'] at hx
  simp [Op.mapR] at hx
  omega

/-- **The even lane's grant has room.** -/
theorem has_room (lane : t.2.val = 0) (even : rank t = 0) (R : Row T t grantAt (live t) r) (good : ((v.run t).st (live t+1)).fault = false) {b : C.E}
    (pause : C.X.WaitsAt C.D b) (stage : st = 2 ∨ st = 3) (pos : C.name b = .own t (live t) st 0) : False := by
  obtain ⟨mt,b₀,y,y',u,w,w',cells,more,tail,cell,_,rfl⟩ := H.host.grant0 good (by omega) even R.run
  obtain ⟨m,wb,at_⟩ : ∃ m wb, ownAt C.runs t (live t) st 0 = some (.acc ⟨[.alloc m],.rmw .weak (.alloc b₀ 16) (some (.wait (.room 16))) wb⟩) := by
    rcases stage with rfl | rfl
    · exact ⟨_,_,by rw [ownAt,R.row]; rfl⟩
    · exact ⟨_,_,by rw [ownAt,R.row]; rfl⟩
  have evb := Prog.ev_own C.index.atName pos at_
  have key : C.X.grant? b = some ((t,(t,live t)),16) := by simp [Exec.grant?,evb]
  refine Exec.grant_not_blocked key (base := 0) (by decide) (fun e' same y₀ l inE wr inY _ => ?_) (C.denied b pause)
  have at_l : l = .alloc t.1.val ∨ l = .alloc (other t) := by
    obtain ⟨_,same⟩ := Exec.grant_member same
    obtain ⟨k',fp,s',b',k₁,y',eve⟩ := Exec.grant_event same
    obtain ⟨n,j,eq,_,occ⟩ := Prog.own_name C.index.atName eve
    obtain rfl := (Prod.mk.inj eq).2
    have inFp : l ∈ fp := by rw [Exec.In,Exec.fp,eve] at inE; exact inE
    rw [ownAt,R.row,Option.bind_some] at occ
    rcases tail with rfl|rfl <;> rcases k' with _|_|_|_|_|_|_|_|_|_|_|k' <;> rcases j with _|_|j <;>
      simp [syncEvs,ask,glance,Fp4.pass,save,again,both',meetEv] at occ <;> obtain ⟨rfl,_⟩ := occ <;> simp_all
  have launch : C.H.IsInit y₀ := by
    by_contra real
    /- What follows the grant in its own thread is not done. -/
    have never {f : {e // C.D e}} {fp : List Loc} {o : Op Empty .thread} {j s' : Nat} (ev : C.H.ev f = .own t (t,j) s' (.acc ⟨fp,o⟩)) (writes : o.writes = true)
        (held' : o.reads = true ∨ o.scope?.isSome = true) (after : live t < j ∨ live t = j ∧ 3 < s') : False :=
      withheld H pause pos at_ ev (after.imp id fun h => ⟨h.1,by omega⟩)
    have later {q : Spot} {m₂ r₂} (R₂ : Row T t q m₂ r₂) (lt : grantAt < q) : False := by have := R.lt R₂ lt; have := R₂.le; omega
    have crossed {q : Spot} {s₂ : Thread ℓ} {m₂ r₂} (cta : s₂.1.val = other t) (l₂ : s₂.2.val = 0) (R₂ : Row T s₂ q m₂ r₂) (lt : grantAt < q) : False := by
      have r2 := rank_lt t
      have id₂ : pair s₂ = pair t ∧ rank s₂ = 1 := by
        have z := even; unfold other pair at cta; unfold pair; unfold rank at cta z ⊢; constructor <;> omega
      obtain ⟨m₁,r₁,less,R₁⟩ := R₂.before (grant_made (by unfold kind; simp [l₂])) lt
      have less := less.trans_le R₂.le
      obtain ⟨_,w₀,_,t₀,m₀,_,r₀,_,_,_,l0,p0,q0,R₀,_,evw⟩ := H.set_before T l₂ id₂.2 R₁ (T.clean less) (.inl less)
      obtain rfl := pair_eq (p0.trans id₂.1) (q0.trans even.symm) l0 lane
      obtain ⟨rfl,_⟩ := R₀.same R
      exact never evw rfl (.inr rfl) (.inr ⟨rfl,by decide⟩)
    obtain ⟨c',rfl⟩ : ∃ c', l = .alloc c' := by rcases at_l with rfl|rfl <;> exact ⟨_,rfl⟩
    have where' : c' = t.1.val ∨ c' = other t := by rcases at_l with e | e <;> cases e <;> simp
    have less (t' : Thread ℓ) (q : Nat) : grantAt < farewell t' q := by rw [Spot.lt_def]; exact .inl (show 0 < 2 by decide)
    cases H.change T (.inl ⟨_,rfl⟩) wr real inY with
    | @grant _ t₂ m₂ s' b' w' r₂ l₂ even₂ R₂ home name evy =>
      have cta : pair t₂ = pair t := by
        have := own_eq t; have := own_eq t₂
        unfold other at home where'
        rcases home with ⟨_,e⟩ | ⟨_,e⟩ <;> rcases where' with e' | e' <;> omega
      obtain rfl := pair_eq cta (even₂.trans even.symm) l₂ lane
      obtain ⟨rfl,_⟩ := R₂.same R
      exact pause.1 (C.stuck.2.2.2.2.1 b y₀.1 y₀.2 (by simp [Exec.grant?,C.restricted.own_iff.mp evy])
        (by rw [key]; simp [Exec.grant?,C.restricted.own_iff.mp evy]))
    | yield l₂ R₂ home name evy =>
      rcases where' with rfl | rfl
      · obtain rfl := lane_eq home l₂ lane; exact later R₂ (less _ _)
      · exact crossed home l₂ R₂ (less _ _)
    | free l₂ R₂ home name evy =>
      rcases where' with rfl | rfl
      · obtain rfl := lane_eq home l₂ lane; exact later R₂ (less _ _)
      · exact crossed home l₂ R₂ (less _ _)
  obtain ⟨c',rfl⟩ : ∃ c', l = .alloc c' := by rcases at_l with rfl|rfl <;> exact ⟨_,rfl⟩
  obtain ⟨l',x,hy⟩ := launch
  obtain rfl : Loc.alloc c' = l' := by simpa [Exec.In,Exec.fp,hy] using inY
  obtain ⟨z₀,hz⟩ := v.index.part.initial (.alloc c')
  obtain rfl := v.index.part.events.init_unique hy hz
  exact ⟨TmemState.init,by rw [Exec.wv,hz]; rfl,(by decide : TmemState.init.fits 0 16 = true)⟩

/-- The byte is empty when the even lane first looks. -/
theorem byte_empty (lane : t.2.val = 0) (even : rank t = 0) (R : Row T t grantAt (live t) r) {b : C.E}
    (pause : C.X.WaitsAt C.D b) (pos : C.name b = .own t (live t) 5 0) {x : Val}
    (at_ : ownAt C.runs t (live t) 5 0 = some (.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) x⟩)) : False := by
  have none (e : {e // C.D e}) (we : C.H.Writes e) (inE : C.H.In e (.hand (2 * pair t))) : C.H.IsInit e := by
    by_contra real
    /- It would have been set by this lane, after this wait. -/
    have set' {t₀ : Thread ℓ} {m₀ b₀ r₀} {w : {e // C.D e}} (l0 : t₀.2.val = 0) (p0 : pair t₀ = pair t) (q0 : rank t₀ = 0) (R₀ : Row T t₀ grantAt m₀ r₀)
        (ev : C.H.ev w = .own t₀ (t₀,m₀) 6 (.acc ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) (b₀+1)⟩)) : False := by
      obtain rfl := pair_eq p0 (q0.trans even.symm) l0 lane
      obtain ⟨rfl,_⟩ := R₀.same R
      exact withheld H pause pos at_ ev (.inr ⟨rfl,by decide⟩)
    cases H.change T (.inr ⟨_,rfl⟩) we real inE with
    | gives l0 p0 q0 R₀ _ ev => exact set' l0 (by omega) q0 R₀ ev
    | @takes _ t₁ m₁ r₁ l1 p1 q1 R₁ name ev =>
      have p1 : pair t₁ = pair t := by omega
      obtain ⟨_,w,_,_,_,_,_,_,_,_,l0,p0,q0,R₀,_,evw⟩ := H.set_before T l1 q1 R₁ (H.fine_at T (fun _ => rfl) R₁ name) (.inr ⟨e,4,_,_,ev,rfl,.inr rfl,by decide⟩)
      rw [p1] at evw
      exact set' l0 (p0.trans p1) q0 R₀ evw
  have evb := Prog.ev_own C.index.atName pos at_
  obtain ⟨z₀,hz⟩ := v.index.part.initial (.hand (2 * pair t))
  have in₀ : C.H.In z₀ (.hand (2 * pair t)) := by rw [Exec.In,Exec.fp,hz]; exact List.mem_singleton.2 rfl
  obtain ⟨fp,wr,val⟩ := hand_init v ⟨_,_,hz⟩ in₀
  have := hand_refused (v := v) pause evb wr fp val (by decide) (hand_last in₀ wr (fun e we no inE => (no (none e we inE)).elim) fun _ => none)
  exact absurd this (by decide)

/-- Past its wait the odd lane's emptying of the byte is later than the setting. -/
theorem emptied_later {m₀ r₀} {w : {e // C.D e}} (l0 : t.2.val = 0) (q0 : rank t = 0) (R₀ : Row T t grantAt m₀ r₀) (name₀ : v.name w = .own t m₀ 6 0)
    (l1 : s.2.val = 0) (q1 : rank s = 1) (ps : pair s = pair t) (R₁ : Row T s grantAt m r) (good : ((v.run s).st (m+1)).fault = false)
    (ev : C.H.ev e = .own s (s,m) 4 (.acc ⟨[.hand (2 * pair s)],.write (.strong .relaxed .cluster) 0⟩)) : ¬C.H.co e w := by
  obtain ⟨q,w',x,t₀,m',b',r',_,evq,rf,l0',p0',q0',R',name',evw⟩ := H.set_before T l1 q1 R₁ good (.inr ⟨e,4,_,_,ev,rfl,.inr rfl,by decide⟩)
  obtain rfl := pair_eq (p0'.trans ps) (q0'.trans q0.symm) l0' l0
  obtain ⟨rfl,_⟩ := R'.same R₀
  obtain rfl := v.index.inj (name'.trans name₀.symm)
  exact hand_order H ps evw evq ev rf (by decide)

end Halt
end Lachesis.Fp4
