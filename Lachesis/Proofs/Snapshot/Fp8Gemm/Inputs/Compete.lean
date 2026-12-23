import Proofs.Snapshot.Fp8Gemm.Inputs.Account

/-! # Every competing write has an ordinal at this same byte -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {n j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key}

variable {D D' : Box} {o : Nat}

theorem byAge (team : Workers v u win) (lo : o < 8192) (wr : G.Writes e)
    (real : ¬G.IsInit e) (atL : G.In e (D.atByte ℓ u o)) : ∃ n, Fill v u win D n o e := by
  obtain ⟨t,k,out,pos,hr,hit⟩ := Touch.write v.index.atName wr atL real
  have whereAt := hit.locality (d:=program) h.admits.tiles t.1.isLt ((v.run t).step hr)
  have here : InCluster ℓ u t := whereAt.symm.trans (h.member u.isLt D.receiver.isLt).2.2
  have info := writers h (u:=t.1) (t:=t.2) (v.run t) (v.start t) hit hr
  have high : 33792 ≤ D.start + o := D.bounds.1.trans (Nat.le_add_right ..)
  have pc := info.inbound hit high
  have ne : out ≠ ⟨[],[]⟩ := by rintro rfl; cases hit <;> contradiction
  have range : 410 ≤ ((v.run t).st k).pc ∧ ((v.run t).st k).pc ≤ 643 := by
    unfold inboundPC at pc
    omega
  obtain ⟨_,role⟩ := Iterations.route v (d:=.loader) range.1 range.2 hr ne
  rcases incoming (team.load t here role) here wr pos hr hit atL pc with ⟨small,_⟩|⟨D',n,j,actual,eq⟩
  · omega
  obtain ⟨rfl,rfl⟩ := Box.distinct h actual.inside lo (D':=D) eq
  exact ⟨n,actual⟩

end Lachesis.Gemm.Inputs
