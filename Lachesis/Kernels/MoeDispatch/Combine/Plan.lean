import Kernels.MoeDispatch.Combine.Compact
import Kernels.MoeDispatch.Combine.Fold

/-! # The combine thread under a proposed map

The input conditions are for the preferred continuation of a prefix.
They describe the map entries and shared words used at this point
in the call, with no hypotheses on the contributor data. -/

namespace Lachesis.Dispatch.Combine
open Front Flow
open AllReduce (sharedBytes)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {allow : Record → Prop}

def barStep (t : S.Thread) := barAt t.2.1.val t.2.2.val (entry t.1.val+14)

def rowsStep (t : S.Thread) (a : Routes) :=
  mergeAt (barStep (S:=S) t+5) t.2.2.val a + 3

structure Input (t : S.Thread) (C : Calls) (allow : Record → Prop) (a : Routes) : Prop where
  params : AllowsParams (S:=S) t.1 allow
  meet : AllowsMeet allow
  valid : a.Valid (C.slots (t.1.val/48))
  maps : C.rows (t.1.val/48) (t.1.val%8) ≠ 0 → Maps (Follows (S:=S) t.1 allow) t.1.val C.capacity (t.1.val%8) t.2.1.val t.2.2.val a
  count : Known (Follows (S:=S) t.1 allow)
    (sharedBytes t.1.val t.2.1.val countName 0 4) a.compact.count
  sources : Sources (Follows (S:=S) t.1 allow) t.1.val t.2.1.val C
    (t.1.val/48) (t.1.val%8) a.compact

structure Data where
  initial : Told
  vote : Told
  rows : Told
  vectors : Nat → Vector
  first : Bool

def active (t : S.Thread) (C : Calls) := C.rows (t.1.val/48) (t.1.val%8) ≠ 0

instance (t : S.Thread) (C : Calls) : Decidable (active (S:=S) t C) :=
  inferInstanceAs (Decidable (C.rows (t.1.val/48) (t.1.val%8) ≠ 0))

noncomputable def records (t : S.Thread) (C : Calls) (a : Routes) (d : Data) : Actions :=
  let b := barStep (S:=S) t
  let x := t.2.1.val
  let u := t.2.2.val
  let j := t.1.val/48
  let r := t.1.val%8
  if active (S:=S) t C then
    [(b,barrier (S:=S) t 0 Site.combineBar d.initial),
     (b+3,field (S:=S) t.1 0 (C.tensor j r 6))] ++
    compaction (S:=S) t C j r u (b+5) a d.vote d.rows ++
    activity t.1.val x C j r a.compact u (rowsStep (S:=S) t a+1) d.vectors d.first
  else [(b,barrier (S:=S) t 0 Site.combineBar d.initial),(b+2,⟨[[.exit]],[]⟩)]

def endStep (t : S.Thread) (C : Calls) (a : Routes) :=
  if active (S:=S) t C then finish t.2.2.val a.compact.count (rowsStep (S:=S) t a+1)+3
  else barStep (S:=S) t+3

def meetings (t : S.Thread) (C : Calls) :=
  if active (S:=S) t C then rowMeet t.2.2.val+1 else 1

structure Plan (P : H.Prefix t allow) (a : Routes) extends
    Prelude P (t.1.val%8) (C.rows (t.1.val/48) (t.1.val%8)) t.2.1.val t.2.2.val where
  data : Data
  back : P.toTrack.Walk (barStep (S:=S) t) (endStep (S:=S) t C a)
    (S.prog.env t).code.length (meetings (S:=S) t C) [] (records (S:=S) t C a data)
  valid : a.Valid (C.slots (t.1.val/48))
  middle : active (S:=S) t C →
    let κ := t.1
    let b := barStep (S:=S) t
    P.toTrack.Walk b (rowsStep (S:=S) t a+1) 103 (rowMeet t.2.2.val+1)
      (atCount (output C (κ.val/48) (κ.val%8) t.2.1.val) t.2.2.val)
      ([(b,barrier (S:=S) t 0 Site.combineBar data.initial),
        (b+3,field (S:=S) κ 0 (C.tensor (κ.val/48) (κ.val%8) 6))] ++
       compaction (S:=S) t C (κ.val/48) (κ.val%8) t.2.2.val (b+5) a data.vote data.rows)
  correct : active (S:=S) t C → ∀ k < trips t.2.2.val, (data.vectors k).correct a.compact.count

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1700000 in
theorem plan {a : Routes} (P : H.Prefix t allow) (hi : Input (S:=S) t C allow a)
    (hc : t.1.val/8%6 = 5) : Nonempty (Plan P a) := by
  obtain ⟨p⟩ := prelude P hi.params hc
  have h := H.combine_text t hc
  obtain ⟨hx,hu⟩ := H.combine_dims t hc
  by_cases nonempty : active (S:=S) t C
  · have hn := nonempty
    unfold active at hn
    have bound : t.2.1.val < C.rows (t.1.val/48) (t.1.val%8) := by omega
    obtain ⟨initial,q⟩ := select H h hi.params hi.meet hc rfl rfl hn hu p.front.resume
    obtain ⟨vote,rows,g⟩ := compact H h hi.params hi.meet hc rfl rfl bound hi.valid (hi.maps hn) q.resume
    obtain ⟨vs,f,correct,path⟩ := fold H h hc rfl rfl (Routes.compact_valid hi.valid)
      hi.count hi.sources bound hu g.resume
    refine ⟨p,⟨initial,vote,rows,vs,f⟩,?_,hi.valid,fun _ => q.join g,fun _ => correct⟩
    simp only [records,meetings,endStep,nonempty,↓reduceIte]
    exact (q.join g).join path
  · have hn : C.rows (t.1.val/48) (t.1.val%8) = 0 := not_not.mp nonempty
    have q := p.front.resume
    rw [hn] at q
    obtain ⟨initial,g⟩ := empty h hi.meet q
    refine ⟨p,⟨initial,.all,.all,fun _ => ⟨fun _ => .zero,fun _ => 0⟩,false⟩,
      ?_,hi.valid,fun h => (nonempty h).elim,fun h => (nonempty h).elim⟩
    simp only [records,meetings,endStep,nonempty,↓reduceIte]
    exact g

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.plan
