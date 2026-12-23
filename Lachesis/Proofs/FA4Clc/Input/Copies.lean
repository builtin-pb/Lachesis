import Proofs.FA4Clc.Input.Events
import Proofs.FA4Clc.Input.Records
import Proofs.FA4.Staging.Classify

/-!
# Bytes written by the two tensor boxes

A unit access selects a read, a copy, a signal or a fill from
the record. Conversely, each destination byte belongs to one
of the two writes, even when the source box is clipped.
-/

namespace Lachesis.FA4Clc.Proof.Input

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile mapAt Reaches mbFp)
open FA4.Protocol (At)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {t : Thread ℓ}
  {b : Batch w} {j e : E} {u n k idx : Nat} {r₀ : StepOut Loc}
  {src dst fill : List Loc} {v : Val} {g : Schedule Cut LocalWord Nat}

theorem fill_copy {rd : E} (hi : t.1 = w.home) (hw : t.2.val/32 = 14) (hw' : f.wins t)
    (hu : u < 2) (hp : At f G t (b.load u) 0 j) (hop : G.asyncOp j = some .bulkMb)
    (he : G.ev e = .unit j ⟨dst,.copy rd⟩) (hr : FA4.Staging.Input d G rd)
    (hperm : (dst ++ fill).Perm ((List.range 16384).map fun k => FA4.shared t.1 (b.base+16384*u+k))) :
    Fill d f G t b u j e := by
  refine ⟨hi,hw,hw',hu,⟨hp,⟨by simp [Exec.issueOf,he],hop⟩,.copy he⟩,?_,
    by simp [Exec.Writes,Exec.acc?,he,Lachesis.Op.writes], by simp [Exec.Reads,Exec.acc?,he,Lachesis.Op.reads],
    .inr ⟨rd,hr,by simp [Exec.wv,Exec.acc?,he]⟩⟩
  intro l hl
  simp only [Exec.In,Exec.fp,he] at hl
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp (List.mem_append_left _ hl))
  rw [List.mem_range] at hn
  exact ⟨b.base+16384*u+n,by omega,by omega,rfl⟩

theorem fill_zero (hi : t.1 = w.home) (hw : t.2.val/32 = 14) (hw' : f.wins t)
    (hu : u < 2) (hp : At f G t (b.load u) 0 j) (hop : G.asyncOp j = some .bulkMb)
    (he : G.ev e = .unit j ⟨fill,.write .weak 0⟩)
    (hperm : (dst ++ fill).Perm ((List.range 16384).map fun k => FA4.shared t.1 (b.base+16384*u+k))) :
    Fill d f G t b u j e := by
  refine ⟨hi,hw,hw',hu,⟨hp,⟨by simp [Exec.issueOf,he],hop⟩,.unit_write he⟩,?_,
    by simp [Exec.Writes,Exec.acc?,he,Lachesis.Op.writes], by simp [Exec.Reads,Exec.acc?,he,Lachesis.Op.reads],
    .inl ⟨0,by simp [Exec.wv,Exec.acc?,he]⟩⟩
  intro l hl
  simp only [Exec.In,Exec.fp,he] at hl
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp (List.mem_append_right _ hl))
  rw [List.mem_range] at hn
  exact ⟨b.base+16384*u+n,by omega,by omega,rfl⟩

variable (H : Execution w f tape G)
  (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
  (checked : Checked d g) (hruns : (ℓ.prog d).Runs runs)

include H hd hc checked hruns

theorem Execution.copy {name : E → Name (Thread ℓ) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    {a₀ : Access Loc E .unit} {b₀ : Access Loc Nat .unit}
    (he : G.ev e = .unit j a₀) (hr : (runs t)[n]? = some r₀)
    (hb : (r₀.unit[u]?).bind (·[k]?) = some b₀) (hi : name j = .own t n 0 u)
    (ha : (⟨a₀.fp,a₀.op.mapR name⟩ : Access Loc _ .unit) = ⟨b₀.fp,b₀.op.mapR (.unit t n u)⟩)
    {mask : Guard Nat} {dst src mb : Src Nat} {cs : List (Src Nat)}
    (home : t.1 = w.home)
    (line : d.body[((tape t).st n).pc]? =
      some (mask,.cpBulk (.sp .shared) (.sp .global) dst src (.tile [cs]) (some mb) none false))
    (on : mask.eval ((ℓ.prog d).env t) ((tape t).st n) = some true) :
    Touch d f G w e ∨ FA4.Staging.Input d G e ∨ G.mbUpdate e := by
  have hlt := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨b,q,hq,hw,hw',hp,idx,hidx,off,hrec⟩ := H.record hd hc checked hruns home hr line on
  obtain ⟨src,dst,fill,v,value,rfl,hperm,hsrc⟩ := hrec
  cases u with
  | succ _ => simp at hb
  | zero =>
    have hqj := Prog.ev_own hn hi (x := .issue .bulkMb) (by rw [ownAt,hr]; rfl)
    have hat : At f G t (b.load q) 0 j := ⟨_,_,hlt,hp,hqj⟩
    have hop : G.asyncOp j = some .bulkMb := by simp [Exec.asyncOp,hqj]
    rcases k with _|_|_|k
    · obtain rfl : (⟨src,.read .weak (.feed .src) v⟩ : Access Loc Nat .unit) = b₀ := Option.some.inj hb
      rw [Access.mapR_read ha] at he
      exact .inr (.inl (FA4.Staging.input_read hidx he hsrc))
    · obtain rfl : (⟨dst,.copy 0⟩ : Access Loc Nat .unit) = b₀ := Option.some.inj hb
      obtain ⟨rd,rfl,hname⟩ := Access.mapR_copy ha
      obtain ⟨_,_,hrd,_,ha'⟩ := Prog.unit_ev hn hname hr
        (b0 := ⟨src,.read .weak (.feed .src) v⟩) rfl
      rw [Access.mapR_read ha'] at hrd
      exact .inl (.fill (fill_copy home hw hw' hq hat hop he (FA4.Staging.input_read hidx hrd hsrc) hperm))
    · obtain rfl : (Access.signal (mbFp t.1 off) (.mb 0 (-16384)) value : Access Loc Nat .unit) = b₀ :=
        Option.some.inj hb
      rw [Access.mapR_signal ha] at he
      exact .inr (.inr (.inl ⟨0,-16384,by rw [Exec.upd?,Exec.acc?,he]; rfl⟩))
    · change ((if fill.isEmpty then [] else [⟨fill,.write .weak 0⟩] : List (Access Loc Nat .unit))[k]?) = some b₀ at hb
      split at hb
      · simp at hb
      · cases k with
        | succ _ => simp at hb
        | zero =>
          obtain rfl : (⟨fill,.write .weak 0⟩ : Access Loc Nat .unit) = b₀ := Option.some.inj hb
          rw [Access.mapR_write ha] at he
          exact .inl (.fill (fill_zero home hw hw' hq hat hop he hperm))

theorem Execution.writes (home : t.1 = w.home) (hw : t.2.val/32 = 14) (hw' : f.wins t)
    (hu : u < 2) (hr : f.reached t (b.load u)) (hlo : b.base+16384*u ≤ n)
    (hhi : n < b.base+16384*u+16384) :
    ∃ j x, Fill d f G t b u j x ∧ G.In x (FA4.shared t.1 n) := by
  obtain ⟨m,r₀,hg,hp,idx,hidx,off,hrec⟩ := H.at_load hd hc checked hruns home hw hw' hu hr
  obtain ⟨src,dst,fill,v,w,rfl,hperm,hs⟩ := hrec
  have hlt := (List.getElem?_eq_some_iff.mp hg).1
  have hi : ownAt runs t m 0 0 = some (.issue .bulkMb) := by rw [ownAt,hg]; rfl
  have hmem : FA4.shared t.1 n ∈ dst ++ fill := by
    rw [hperm.mem_iff]
    exact List.mem_map.mpr ⟨n-(b.base+16384*u),List.mem_range.mpr (by omega),by simp [Nat.add_sub_of_le hlo]⟩
  rcases List.mem_append.mp hmem with hd | hf
  · obtain ⟨x,j,rd,he,hj,hrd⟩ := H.matrix.events.unit_copy (j := 1) (k := 0) (dst := dst)
      (src := src) (s := .weak) (o := .feed .src) (v := v) hg rfl rfl hi
    exact ⟨j,x,fill_copy home hw hw' hu ⟨m,_,hlt,hp,hj⟩ (by simp [Exec.asyncOp,hj]) he
      (FA4.Staging.input_read hidx hrd hs) hperm, by simpa [Exec.In,Exec.fp,he] using hd⟩
  · have hfill : fill.isEmpty = false := by cases fill <;> simp_all only [List.not_mem_nil, List.isEmpty_cons]
    obtain ⟨x,j,he,hj⟩ := H.matrix.events.unit_write (j := 3) (fp := fill) (s := .weak) (n := 0)
      hg (by simp [hfill]) hi
    exact ⟨j,x,fill_zero home hw hw' hu ⟨m,_,hlt,hp,hj⟩ (by simp [Exec.asyncOp,hj]) he hperm,
      by simpa [Exec.In,Exec.fp,he] using hf⟩

end Lachesis.FA4Clc.Proof.Input
