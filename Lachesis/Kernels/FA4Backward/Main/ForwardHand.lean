import Kernels.FA4Backward.Main.NamedReady
import Kernels.FA4Backward.Main.AllocProtectHand

/-! # The hand-over byte in a stall

Read the actual coherence-last byte. The hand-over stores need
only have the specified low eight bits. This is a numeric wait,
so the object wait rule alone does not apply. -/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open private source from Kernels.FA4Backward.Main.HandleAccess in
theorem handEvents {S : Launches} {H : History S} (D : Setup S) (ok : H.Sound)
    (c : Nat) : Alloc.HandEvents H c := by
  intro a ni hl
  have p : Protected (Alloc.hand c) := ⟨c,.inr (.inl rfl)⟩
  obtain ⟨t,h,i,k,y,r,st,ev,hr,hs,he,hit⟩ := source D ok p hl ni
  rcases possible ok h hr ⟨_,_,_,ev⟩ with clean|⟨m,g⟩|cut|⟨pc,m,w,b,_⟩
  · exact (clean.1 _ hs _ he _ hit p).elim
  · exact ⟨t,i,k,y,h.launch,ev,m,r,hr,g,alloc_pass g hs he hit p⟩
  · obtain ⟨v,hv⟩ := cut.read
    rw [Option.some.inj (hr.symm.trans hv)] at hs
    rw [handle_own hs he] at hit
    simp [Ev.fp,mem_sharedBytes,Alloc.hand,FA4Causal.sm] at hit
  exact (bar_handle h b hs he (c:=c) (.inr rfl) hit).elim

end Lachesis.Backward.Main.Handle

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Alloc

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {H : History S} {t : S.Thread}
  {c i k n : Nat} {w : H.E} {b : σ.E} {v : Val} {cmd : Cmp}

def Last (H : History S) (c : Nat) (w : H.E) :=
    H.X.Writes w ∧ H.X.In w (hand c) ∧
      ∀ u, H.X.Writes u → H.X.In u (hand c) → ¬H.X.co w u

private theorem latest (σ : Stall S) (c : Nat) : ∃ w, Last σ.H c w := by
  classical
  have finite : {u | ¬σ.H.X.IsInit u ∧ σ.H.X.Writes u ∧ σ.H.X.In u (hand c)}.Finite :=
    σ.H.graph.finite_noninitial.subset (fun _ h => h.1)
  refine σ.last_done (l:=hand c) (A:=finite.toFinset) ?_ ?_
  · intro u hw inside
    by_cases hi : σ.H.X.IsInit u
    · exact .inl hi
    exact .inr (finite.mem_toFinset.mpr ⟨hi,hw,inside⟩)
  intro u hu
  exact (finite.mem_toFinset.mp hu).2

private theorem hand_width (H : History S) (D : Setup S) (c : Nat) :
    (H.X.space (hand c)).bits = 8 := by
  rw [H.graph.space]
  simp [Launches.prog,D.ls,hand,Vars.spaceOf,Space.bits]

private theorem number {src : H.E → Place → Prop}
    (D : Setup S) (got : H.X.Returns src [hand c] v) (here : src w (hand c))
    (one : ∀ u l, src u l → H.X.Writes u ∧ H.X.In u (hand c))
    (all : Handle.Census H) (fp : H.X.fp w = [hand c]) (wv : H.X.wv w = .num n) :
    v = .num (n%2^8) := by
  rcases got with ⟨obj,u,l,h,eq⟩|⟨⟨a,rfl,bound⟩,parts⟩
  · obtain ⟨_,_,value,_⟩ := all.message D (one u l h).1 (one u l h).2
    rw [eq,value] at obj
    cases obj
  simp [hand_width H D c] at bound

  have eq := (parts w _ here).2 0 0 (bits n 0 8) rfl (by rw [fp]; rfl)
    (by rw [wv,hand_width H D c,Val.part])
  rw [hand_width H D c,Val.part,Option.some.injEq] at eq
  simp [bits] at eq
  exact congrArg Val.num (by omega)

theorem blocked_value (D : Setup S) (blocked : σ.X.Blocked σ.D σ.G b)
    (ev : σ.X.ev b = .own t (t,i) k (.acc ⟨[hand c],.read (.strong .relaxed .cluster)
      (.wait (.cmp cmd 8 false 0 false)) v⟩)) :
    ∃ w n, Last σ.H c w ∧ σ.H.X.wv w = .num n ∧
      ((cmd = .eq ∧ n%2^8 = 1) ∨ (cmd = .ne ∧ n%2^8 = 0) ∨ (cmd ≠ .eq ∧ cmd ≠ .ne)) := by
  obtain ⟨w,last⟩ := latest σ c
  have all := Handle.census D σ.sound
  obtain ⟨n,fp,wv,low⟩ := all.message D last.1 last.2.1
  obtain ⟨_,z,got,fail⟩ := blocked
  have bytes : σ.X.fp b = [hand c] := by rw [fp_own ev]; rfl
  rw [bytes] at got
  have eq := number (H:=σ.H) (w:=w) D got ⟨by simp [In,bytes],last⟩
    (fun u l h => by
      have loc : l = hand c := by simpa [In,bytes] using h.1
      exact ⟨h.2.1,loc ▸ h.2.2.1⟩) all fp wv

  refine ⟨w,n,last,wv,?_⟩
  by_cases same : cmd = .eq
  · subst cmd
    rcases low with z0|z1
    · rw [eq,z0,acc?,ev] at fail
      cases fail
    exact .inl ⟨rfl,z1⟩
  by_cases diff : cmd = .ne
  · subst cmd
    rcases low with z0|z1
    · exact .inr (.inl ⟨rfl,z0⟩)
    rw [eq,z1,acc?,ev] at fail
    cases fail
  exact .inr (.inr ⟨same,diff⟩)

theorem received (ok : H.Sound) (D : Setup S) {r : H.E}
    (ev : H.X.ev r = .own t (t,i) k (.acc ⟨[hand c],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) v⟩)) :
    ∃ w n, H.X.rf w (hand c) r ∧ H.X.wv w = .num n ∧ n%2^8 = 1 := by
  have rd : H.X.Reads r := by simp [Reads,acc?,ev,Op.reads]
  have bytes : H.X.fp r = [hand c] := by rw [fp_own ev]; rfl
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total r (hand c) rd (by simp [In,bytes])
  obtain ⟨hw,_,hl,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  have all := Handle.census D ok
  obtain ⟨n,fw,wv,_⟩ := all.message D hw hl
  have got := H.ok.wf.rv_wf r rd
  rw [bytes] at got

  have eq := number (H:=H) D got rf (fun u l h => by
    obtain ⟨wr,_,iu,ir⟩ := H.ok.wf.rf_wf _ _ _ h
    have loc : l = hand c := by simpa [In,bytes] using ir
    exact ⟨wr,loc ▸ iu⟩) all fw wv
  have rv : H.X.rv r = .num 1 := by simp [Exec.rv,acc?,ev,Op.rv?,all.received D ev]
  exact ⟨w,n,rf,wv,Val.num.inj (eq.symm.trans rv)⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.blocked_value
#print axioms Lachesis.Backward.Main.Forward.received
