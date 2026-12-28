import Kernels.FA4SplitContext.CopyIndirect
import Kernels.FA4SplitContext.CopyMap
import Kernels.FA4SplitContext.CopyReady

/-! # Loading a strip by a parameter map or a per-CTA map -/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front Flow Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {x : Buffer} {n row col h off sig addr pc count m : Nat}
  {d u mb x0 x1 x2 : Src Reg} {r : Regs} {tail : List (Entry (Option Nat × Loc))}

def direct (pc : Nat) (c : FA4SplitContext.Call) (k : KLaunch) (cta : Nat) (x : Buffer)
    (n col row h off sig : Nat) : Entry (Option Nat × Loc) where
  pc := pc
  shape _ r := ∃ v w, r = tileRec (sources c k x n col row h)
    (written cta x n row off) (shared cta sig 8) (zeroed cta x n row off)
    (128 * rows x) v w


def indirect (pc : Nat) (c : FA4SplitContext.Call) (k fk : KLaunch) (cta : Nat)
    (n col row h off sig : Nat) : Entry (Option Nat × Loc) where
  pc := pc
  shape _ r := ∃ v rest,
    r.unit = [⟨workspace c k cta 0 128,.read .weak (.feed (.map (c.base .maps + 128*cta))) v⟩ :: rest] ∧
    (∃ tail, r.own = [.issue .bulkMb] :: tail ∧ ∀ st ∈ tail, st = [.fail]) ∧
    ∀ bits, v = .num bits → fk.mapOf bits = some (c.view .v n) → ∃ y w,
      r = indirectRec (c.base .maps + 128*cta) (workspace c k cta 0 128) (sources c k .v n col row h)
        (written cta .v n row off) (shared cta sig 8) (zeroed cta .v n row off) (128 * rows .v) v y w

set_option maxHeartbeats 2200000 in
theorem load {entry : Entry (Option Nat × Loc)} (H : History c S p f a) (ht : t.1.val = 1)
    (R : Region c x n col row h off)
    (hp : Nat.blt pc 5309 = true)
    (code : forward.line pc = (none,.cpBulk (.sp .shared) (.sp .global) d u
      (.tile [[x0,x1,x2]]) (some mb) none false))
    (dest : opd 0 r d = some (1024+off)) (map : opd 0 r u = some addr)
    (bar : opd 0 r mb = some (1024+sig)) (a0 : opd 0 r x0 = some col)
    (a1 : opd 0 r x1 = some row) (a2 : opd 0 r x2 = some h)

    (route : (entry = direct pc c p.ℓ t.2.1.val x n col row h off sig ∧
          (S.prog.env t).tmap addr = some (c.view x n)) ∨
      (entry = indirect pc c p.ℓ f.ℓ t.2.1.val n col row h off sig ∧ x = .v ∧
        addr = c.base .maps + 128*t.2.1.val))
    (mem : (S.prog.env t).mbar (.sp .shared) (1024+sig) = some (shared t.2.1.val sig 8))
    (small : sig < 232448) (hr : row < 2^31)
    (next : Walk (S.prog.env t) count (pc+1) m r tail) :
    Walk (S.prog.env t) (count+1) pc m r (entry :: tail) := by
  let e := S.prog.env t
  have real (s : State) (hs : At (fun _ => True) s pc m r) :
      let op : Instr Reg := .cpBulk (.sp .shared) (.sp .global) d u
        (.tile [[x0,x1,x2]]) (some mb) none false
      Can e s op ∧ ∀ out z, Took e s op out z → entry.shape m out ∧ z = s.adv ∧ entry.meets = 0 := by
    have text := Tile.text H ht
    have vd := hs.kn.opd text dest
    have vu := hs.kn.opd text map
    have vb := hs.kn.opd text bar
    have vx := hs.kn.opd text a0
    have vy := hs.kn.opd text a1
    have vz := hs.kn.opd text a2
    let ps := (indices x).map (pair c x n col row h (1024+off))
    have sz : ps.length = 128*rows x := by unfold ps; rw [List.length_map,length]
    have width := R.column
    have col32 : col < 2^31 := by split at width <;> omega
    have head32 : h < 2^31 := R.head.trans (by decide)
    have low : off < 232448 := by
      have fit := R.fit
      have len : 64 ≤ rows x := by unfold rows; split <;> decide
      omega
    have ranks : e.rank (s.num e d) = e.rank (s.num e mb) := by
      rw [TState.num_of_val vd,TState.num_of_val vb]
      exact (rank H ht low).trans (rank H ht small).symm
    have live : ∀ z ∈ [d,u,mb,x0,x1,x2], (s.val e z).isSome := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [e,vd,vu,vb,vx,vy,vz,Option.isSome_some]
    have pspec : (c.view x n).bytes ([x0,x1,x2].map fun z => toInt 32 (s.num e z))
        (s.num e d) = some ps := by
      simp only [e,List.map_cons,List.map_nil,TState.num_of_val vx,TState.num_of_val vy,
          TState.num_of_val vz,TState.num_of_val vd,toInt_small col32,toInt_small hr,toInt_small head32]
      exact bytes (n:=n) (row:=row) (sh:=1024+off) c R.column R.head (aligned H.contract R.kind) R.aligned (by have := R.block; omega)
    have sh := atShared H ht R
    rw [← TState.num_of_val vd] at sh
    rw [← TState.num_of_val vb] at mem
    rcases route with ⟨rfl,mapOK⟩|⟨rfl,rfl,rfl⟩
    · rw [← TState.num_of_val vu] at mapOK
      have step (v : Told) (y : Pick) := step_cpTile_some (cs:=[x0,x1,x2])
        (dst:=d) (src:=u) (mb:=mb) v y mapOK (atBase H ht R) rfl sh pspec
        (R.source H ht) (R.destination H ht) (R.fill H ht) mem ranks live
      refine ⟨⟨.all,.all,_,_,step _ _⟩,?_⟩
      rintro out z ⟨v,y,h⟩
      rw [step v y] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨⟨v.unit 0 1,v.unit 0 2,by rw [sz]⟩,rfl,rfl⟩
    · have base := TState.num_of_val vu
      have no := heap H ht
      have slot := (map_slot H ht).2.2.whole
      refine ⟨indirect_can base no slot ranks live,?_⟩
      rintro out z ⟨v,y,h⟩
      obtain ⟨⟨_,first⟩,hz⟩ := indirect_read base no slot h
      refine ⟨⟨_,_,first,?_,?_⟩,hz,rfl⟩
      · obtain ⟨xs,ho,clean⟩ := (cpBulk_own h).1
        rw [first] at ho
        exact ⟨xs,ho,clean⟩
      intro bits read good
      rw [← decode H ht] at good
      have step := indirect_some (cs:=[x0,x1,x2]) (d:=d) (u:=u) (b:=mb)
        (v:=v) y base no slot read good (atBase H ht R) rfl sh pspec
        (R.source H ht) (R.destination H ht) (R.fill H ht) mem ranks live
      rw [step] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨v.unit 0 1,v.unit 0 2,by rw [sz,read]⟩
  refine act (Tile.text H ht) hp code (fun s hs => (real s hs).1) ?_
  intro s out z hs took
  obtain ⟨shape,rfl,noMeet⟩ := (real s hs).2 _ _ took
  refine ⟨shape,fun _ => ?_⟩
  rw [noMeet]
  exact ⟨_,_,hs.next,next⟩

end Lachesis.FA4SplitContext.Tile.Strip
#print axioms Lachesis.FA4SplitContext.Tile.Strip.load
