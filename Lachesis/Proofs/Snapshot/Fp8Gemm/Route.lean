import Proofs.Snapshot.Fp8Gemm.Shared
import Proofs.Snapshot.Shared.Project.Respond

/-! # Delivery of a cluster-launch-control response

A single instruction issues four units. Every unit writes the same
sixteen-byte payload and returns exactly sixteen bytes of credit
to the response barrier in the same destination.
-/

namespace Lachesis.Gemm

open Front Project Flow

variable {ℓ : KLaunch} {d : KDecoded} {a b c u t off mb r : Nat}

def copy (v off mb raw : Nat) (w : Val) : List (Access Loc Nat .unit) :=
  [⟨bytes v off 16, .write .weak raw⟩,.signal (bytes v mb 8) (.mb 0 (-16)) w]

def sent (ℓ : KLaunch) (u off mb raw : Nat) (w x y z : Val) : StepOut Loc :=
  let dst := ℓ.clusters.cta u
  let msg := Ev.issue (.tryCancel raw)
  ⟨[[msg,msg,msg,msg]], [copy (dst 0) off mb raw w, copy (dst 1) off mb raw x,
    copy (dst 2) off mb raw y, copy (dst 3) off mb raw z]⟩

theorem Host.every (h : Host ℓ d a b c) :
    (ℓ.env d u t).everyCta = 15 := by
  have m : (ℓ.env d u t).mapa = mapaOf 4 := by
    change mapaOf (PTX.vol ℓ.cluster) = _
    rw [h.cluster]
    rfl
  rw [Env.everyCta,m]
  have win : (ℓ.env d u t).window = ℓ.clusters.rank u * PTX.ctaSharedWindow := rfl
  rw [win]
  have lt := h.rank_lt u
  interval_cases (ℓ.clusters.rank u) <;> decide

private def toRank (e : Env Nat Loc) (r n : Nat) : Option Nat := do
  guard (e.locate (.sp .shared) 1 n).isSome
  e.mapa n r

private def send (e : Env Nat Loc) (dst bar raw : Nat)
    (z : (Win × (Nat → Option Nat)) × Val) : Option (List (Access Loc Nat .unit)) := do
  let ((dw,ad), w) := z
  let la ← e.bytes dw 16 16 (← ad dst)
  let lm ← e.mbar dw (← ad bar)
  pure [⟨la, .write .weak raw⟩, .signal lm (.mb 0 (-16)) w]

private theorem target (h : Host ℓ d a b c) (hd : Layout d) (src : ℓ.clusters.rank u = r)
    {j : Nat} (hj : j < 4) (hi : off < 230400) :
    toRank (ℓ.env d u t) j (base r off) = some (base j off) := by
  have loc := h.located (t := t) (u := u) hd .here hi (k := 1) (by decide) (Nat.mod_one _)
  rw [src] at loc
  have small := h.rank_lt u
  rw [src] at small
  simp [toRank,loc,h.mapa (t := t) (u := u) small hj hi,guard]

private theorem send_of {e : Env Nat Loc} {ad : Nat → Option Nat} {x y u v : Nat}
    {data gate : List Loc} (hx : ad x = some u) (hy : ad y = some v)
    (hd : e.bytes .cluster 16 16 u = some data) (hm : e.mbar .cluster v = some gate)
    (raw : Nat) (w : Val) :
    send e x y raw ((.cluster,ad),w) =
      some [⟨data,.write .weak raw⟩,.signal gate (.mb 0 (-16)) w] := by
  simp only [send,hx,hy,hd,hm,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

private theorem delivered (h : Host ℓ d a b c) (hd : Layout d) (src : ℓ.clusters.rank u = r)
    (hi : off + 16 ≤ 230400) (ho : off % 16 = 0)
    (hm : mb + 8 ≤ 230400) (ha : mb % 8 = 0) {j : Nat} (hj : j < 4) (raw : Nat) (w : Val) :
    send (ℓ.env d u t) (base r off) (base r mb) raw ((.cluster,toRank (ℓ.env d u t) j),w) =
      some (copy (ℓ.clusters.cta u j) off mb raw w) := by
  have data := target (t := t) h hd src hj (by omega : off < 230400)
  have gate := target (t := t) h hd src hj (by omega : mb < 230400)
  exact send_of data gate (h.region (u := u) (t := t) hd (.there j hj) hi (by decide) ho)
    (h.barrier (u := u) (t := t) hd (.there j hj) hm ha) raw w

private theorem multicast {e : Env Nat Loc} {dst bar : Nat}
    (every : e.everyCta = 15) (raw : Nat) (w x y z : Val)
    (row : Nat → Val → List (Access Loc Nat .unit))
    (h : ∀ j, j < 4 → ∀ v, send e dst bar raw ((.cluster,toRank e j),v) = some (row j v)) :
    Instr.step e e.start (.tryCancel (.imm dst) (.imm bar) true) (raw,[w,x,y,z]) =
      some (⟨[[.issue (.tryCancel raw),.issue (.tryCancel raw),.issue (.tryCancel raw),
        .issue (.tryCancel raw)]],[row 0 w,row 1 x,row 2 y,row 3 z]⟩,e.start.adv) := by
  let ds := e.dests (.sp .shared) (some e.everyCta)
  let us := [row 0 w,row 1 x,row 2 y,row 3 z]
  have four : ds = [(.cluster,toRank e 0),(.cluster,toRank e 1),
      (.cluster,toRank e 2),(.cluster,toRank e 3)] := by
    dsimp [ds]
    rw [every]
    rfl
  have jobs : (ds.zip [w,x,y,z]).mapM (send e dst bar raw) = some us := by
    rw [four]
    simp only [List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,h 0 (by decide),h 1 (by decide),
      h 2 (by decide),h 3 (by decide),
      List.mapM_nil,Option.bind_eq_bind,Option.bind_some,Option.pure_def,us]
  have cnt : [w,x,y,z].length = ds.length := by rw [four]; rfl
  simp only [Instr.step,TState.val,ite_true,Option.bind_eq_bind,Option.bind_some]
  change (do
    guard ([w,x,y,z].length = ds.length)
    let a ← (ds.zip [w,x,y,z]).mapM (send e dst bar raw)
    pure ((⟨[a.map fun _ => .issue (.tryCancel raw)],a⟩ : StepOut Loc),e.start.adv)) = _
  rw [jobs]
  simp only [guard,ite_eq_left cnt]
  rfl

theorem Host.cancel (h : Host ℓ d a b c) (hd : Layout d) (src : ℓ.clusters.rank u = r)
    (hi : off + 16 ≤ 230400) (ho : off % 16 = 0)
    (hm : mb + 8 ≤ 230400) (ha : mb % 8 = 0) :
    let e := ℓ.env d u t
    let q := Request.cancel (base r off) (base r mb) true
    q.Legal e ∧ ∀ r s, q.Record e r s → ∃ raw w x y z, r = sent ℓ u off mb raw w x y z := by
  let e := ℓ.env d u t
  have every : e.everyCta = 15 := h.every
  have step (raw : Nat) (w x y z : Val) :
      Instr.step e e.start (.tryCancel (.imm (base r off)) (.imm (base r mb)) true) (raw,[w,x,y,z]) =
        some (sent ℓ u off mb raw w x y z,e.start.adv) :=
    multicast every raw w x y z (fun j => copy (ℓ.clusters.cta u j) off mb raw)
      (fun j hj => delivered h hd src hi ho hm ha hj raw)
  refine ⟨⟨(0,[.num 0,.num 0,.num 0,.num 0]),_,_,step 0 _ _ _ _⟩,?_⟩
  rintro r s ⟨⟨raw,ws⟩,work⟩
  have cnt : ws.length = 4 := by
    have size : (e.dests (.sp .shared) (some e.everyCta)).length = 4 := by rw [every]; rfl
    simp only [Instr.step,TState.val,ite_true,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.guard_eq_some'] at work
    exact work.choose_spec.1.trans size
  rcases ws with _|⟨w,_|⟨x,_|⟨y,_|⟨z,_|ws⟩⟩⟩⟩ <;> simp at cnt
  rw [step] at work
  exact ⟨_,_,_,_,_,(Prod.mk.inj (Option.some.inj work)).1.symm⟩

end Lachesis.Gemm
