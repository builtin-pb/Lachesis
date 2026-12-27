import Kernels.GatedDelta.NumCrewShared
import Kernels.GatedDelta.OneThread

/-! # Bytes that one line writes

In the output, the weights and their inverse each role's threads write their own bytes: the byte tells the line, so the time. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {e : H.E} {a n p₀ p₁ j ρ ρ' v T : Nat} {fp : List Loc} {how : Option AsyncOp}
  {z : Zone} {R : (Nat × Nat) × Nat × Nat} {rl : Role}

/-- The writes of `z` from the rank `ρ` on and before `ρ'` are of the role `rl`, each to its own bytes, at its line's rank. -/
def ownB (z : Zone) (rl : Role) (ρ ρ' : Nat) : Bool := !z.tensor && roles.all fun r => (usesOf r z).all fun x => !x.2.2.write || Nat.blt (rank z r x.2.1.pos) ρ || Nat.ble ρ' (rank z r x.2.1.pos) ||
  decide (r = rl) && decide (x.2.2.part = .own x.2.1.pos) && Nat.beq (rank z r x.2.1.pos) x.2.1.pos

namespace Scene

/-- **Whose a write is**: of a thread of the role, at a line that names the byte as its own. -/
theorem Timed.owned (hσ : σ.lines = scriptOf) {c : Fin k.nctas} {N o S : Nat} (ok : ownB z rl ρ ρ' = true) (le : ρ' ≤ 10000) (ho : o < z.size) (h : σ.Timed e (z.loc c N 0 o) S) (w : H.X.Writes e)
    (h1 : 10000*N + ρ ≤ S) (h2 : S < 10000*N + ρ') : ∃ (t : Thread k) (i n : Nat) (B : List Cue) (b : Cue) (u : Use), Piece t i n B ∧ b ∈ B ∧ u ∈ b.uses ∧ role (wp t) = rl ∧ t.1 = c ∧ u.zone = z ∧ n+u.j = N ∧
      u.part = .own b.pos ∧ S = 10000*N + b.pos ∧ ρ ≤ b.pos ∧ b.pos < ρ' ∧ u.Cells t n (sm c (z.start N + o)) ∧ u.write = true := by
  simp only [ownB,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨t,i,n,B,b,u,r',o',U,p,hc,ha,rfl,lt,W,e',ho',hr'⟩ := h.stands hσ
  obtain ⟨rfl,rfl,m,rfl,-⟩ := Zone.loc_same (show 0 < 128 by decide) ho hr' ho' e'
  have N' : n+u.j = N := by omega
  obtain ⟨_,_,_,_,-,T,M⟩ := U.spot
  have wr : u.write = true := M.2.2.2.1 (T.writes.mp w)
  have := List.all_eq_true.mp (List.all_eq_true.mp ok.2 _ (mem_roles (role (wp t)))) _ (mem_usesOf p.mem hc U.use)
  simp only [wr,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq,decide_eq_true_eq] at this
  rcases this with (h | h) | ⟨⟨h,h3⟩,h4⟩
  · omega
  · omega
  · refine ⟨t,i,n,B,b,u,p,hc,U.use,h,rfl,rfl,N',h3,by omega,by omega,by omega,?_,wr⟩
    have := M.2.2.2.2 _ (by rw [← T.bytes]; exact U.at_)
    unfold Zone.loc at this
    rwa [ok.1] at this

/-- **A write keeps what it writes** where each byte has one time. -/
theorem Wrote.only (S : σ.Wrote t a how fp v) (hσ : σ.lines = scriptOf) (W : σ.During t a n p₀ p₁) (hr : role (wp t) = rl) (ok : spots rl z how R p₀ p₁ j ρ ρ' = true) (lies : Lies z t.1 (n+j) R fp)
    (hT : 10000*(n+j)+ρ' < T) (one : ∀ l ∈ fp, ∃ S₀, ∀ {y : H.E} {S : Nat}, σ.Timed y l S → H.X.Writes y → 10000*(n+j)+ρ ≤ S → S < T → S = S₀) : σ.Kept fp T v := by
  obtain ⟨lt,e,D,w,hv⟩ := S
  refine ⟨lt,fun i l hi => ?_⟩
  have hm := List.mem_of_getElem? hi
  obtain ⟨S,hs,g1,g2⟩ := D.time hσ W hr ok lies hm
  obtain ⟨S₀,one⟩ := one l hm
  have := one hs w g1 (by omega)
  exact hs.left w (by omega) (fun hy hw g3 g4 => by have := one hy hw (by omega) g4; omega) (by rw [D.bytes]; exact hi) hv

end Scene

namespace State

/-- The line that writes a pair of bytes of the output. -/
def lineAt (x : Nat) : Nat := let a := 2*x; let b := a ^^^ ((a/8) &&& 112); let i := b/128; let j := b%128/2; 3699 + 5*(i%64/16) + 21*(j%32/16)

set_option maxRecDepth 100000 in
theorem line_ok : ((List.range 128).all fun p => rowed'.all fun pc => (layout.spans (128+p) pc).all fun r => Nat.beq (lineAt (r.1/2)) pc && Nat.beq (r.1%2) 0 && Nat.beq r.2 2) = true := by decide +kernel

/-- All writes of a byte of the output's stage are at one time. -/
theorem output_time (hσ : σ.lines = scriptOf) {c : Fin k.nctas} {N o S : Nat} (ho : o < 16384) (h : σ.Timed e (Zone.output.loc c N 0 o) S) (w : H.X.Writes e) (h1 : 10000*N ≤ S) (h2 : S < 10000*N + 10000) :
    S = 10000*N + lineAt (o/2) := by
  obtain ⟨t,i,n,B,b,u,p,hb,hu,hr,rfl,hz,hn,hp,rfl,-,-,C,-⟩ := h.owned (rl := .state) (ρ := 0) (ρ' := 10000) hσ (by decide +kernel) le_rfl ho w (by omega) (by omega)
  have m := p.mem
  rw [hr] at m
  obtain ⟨j0,-,no | ⟨-,mw,-⟩⟩ := owns m b hb u hu _ hp
  · rw [hz] at no; cases no.1
  have lt : 128 ≤ t.2.val ∧ t.2.val < 256 := by
    unfold GatedDelta.role at hr
    split_ifs at hr <;> first | (unfold wp at *; omega) | cases hr
  obtain ⟨r,hr1,y,hy,q⟩ := ((laid (n := n) lt).2 _ mw).byte hp C
  have := (sm_inj q).2
  have ck := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp line_ok (t.2.val-128) (List.mem_range.mpr (by omega))) _ mw) r (by rwa [show 128+(t.2.val-128) = t.2.val by omega])
  simp only [Bool.and_eq_true,Nat.beq_eq] at ck
  unfold Use.start Zone.start at this
  rw [j0] at hn
  simp only [Nat.add_zero] at hn this
  subst hn
  rw [← ck.1.1]
  congr 2
  omega

/-- **The output's rows**, as the chunk's threads store them. -/
theorem Crew.outputs (C : Crew σ c i n M F) (hσ : σ.lines = scriptOf) {p s x m h T : Nat} (hp : p < 128) (hs : s < 2) (hx : x < 4) (hm : m < 4) (hh : h < 2) (h0 : 10000*n + 3737 < T) (h1 : T ≤ 10000*n + 10000) :
    σ.Kept (bytes c 2 (output n + entry (token p (2*(4*x+m)+h)) (coord p s (2*(4*x+m)+h)))) T (bits (F p (outputReg s (4*x+m))) (16*h) 16) := by
  have mem : ∀ p < 128, Code.op (3699+5*x+21*s) (.stm true (Inverse.cell (output n) (row p + 16*x) (col p + 16*s)) ((List.range 4).map fun m => outputReg s (4*x+m))) ∈ chunk p i n := fun p _ =>
    of_part (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by interval_cases s <;> interval_cases x <;> exact Code.at_mem rfl))))))))
  obtain ⟨z1,z2,z3⟩ := output_start (n := n)
  have ok : spots .state .output none ((0,32),0,Zone.output.size) 3593 3737 0 0 3737 = true := by decide +kernel
  obtain ⟨t,a,y,hc,ht,D,W,hear⟩ := C.meets hp mem (3593,3737) (by decide) (by dsimp only; omega) (by dsimp only; omega) (fun _ _ => rfl) (by interval_cases s <;> interval_cases x <;> decide +kernel)
  subst hc
  have fit := fun q (hq : q < 32) => spot_fit z2 z3 (32*(p/32)+q) (by omega) hx hs
  have at_ := half_at (c := t.1) (l := ⟨ln t,Nat.mod_lt _ (by decide)⟩) z2 hp (by change ln t = _; unfold ln; omega) hs hx hm hh
  have S := D.stm fit (fun q o hq => hear q o hq) (i := m) (h := h) (by simpa using hm) hh
  rw [at_] at S
  have lt := entry_lt (i := token p (2*(4*x+m)+h)) (e := coord p s (2*(4*x+m)+h)) (token_lt (by omega)) (coord_lt hp hs)
  have := S.only hσ W (role_of ht hp) (j := 0) (T := T) ok (lies_bytes rfl (by change output n ≤ _; omega) (by change _ ≤ output n + 16384; omega)) (by omega) (fun l hl => by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
    rw [List.mem_range] at hy
    refine ⟨_,fun {e S} g w g1 g2 => output_time (c := t.1) (N := n) (o := entry (token p (2*(4*x+m)+h)) (coord p s (2*(4*x+m)+h)) + y) hσ (by omega) (by
      have : Zone.output.loc t.1 n 0 (entry (token p (2*(4*x+m)+h)) (coord p s (2*(4*x+m)+h)) + y) = sm t.1 (output n + entry (token p (2*(4*x+m)+h)) (coord p s (2*(4*x+m)+h)) + y) := by rw [Nat.add_assoc]; rfl
      rw [this]; exact g) w (by omega) (by omega)⟩)
  rwa [show ((List.range 4).map fun m => outputReg s (4*x+m)).getD m 0 = outputReg s (4*x+m) by simp [List.getD_eq_getElem?_getD,hm]] at this

end State
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.State.Crew.outputs
