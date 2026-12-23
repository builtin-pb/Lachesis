import Proofs.Snapshot.Shared.Project.Payload

/-! # A unique write for each landed byte, with its source read or zero fill -/
namespace Lachesis.Project
open Flow

variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k : Nat} {w z f : E} {r : StepOut L} {l : L}
  {e : Env Nat L} {s : State} {x n : Nat} {cs : List (Src Nat)} {map : Tmap}
  {rm u : List (Access L Nat .unit)} {lm : List L} {loc : Nat → L}

/-- A source byte in the global read and an output byte have the
same position in the clipped copy. Padded bytes are written by the
separate zero-fill event of that unit. -/
def FromTile (G : Exec (ids Th Cta Clu L) E) (e : Env Nat L)
    (map : Tmap) (coords : List Int) (x offset : Nat) (l : L) (w : E) : Prop :=
  ∃ ps a, map.bytes coords x = some ps ∧ (a,x+offset) ∈ ps ∧
    match a with
    | some addr => ∃ f read ls ld v, ∃ j : Nat, ∃ g, G.ev w = .unit f ⟨ld,.copy read⟩ ∧
        G.ev read = .unit f ⟨ls,.read .weak (.feed .src) v⟩ ∧
        ld[j]? = some l ∧ ls[j]? = some g ∧ e.locate (.sp .global) 1 addr = some g
    | none => ∃ f lf, G.ev w = .unit f ⟨lf,.write .weak 0⟩ ∧ l ∈ lf

omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Clu] [Inhabited L] in
theorem Flight.landed (flight : Flight G name t i k .bulkMb u)
    (pos : name z = .unit t i k (rm.length+2))
    (d : Delivery e s cs x n map rm u lm loc) (lt : j < n) :
    ∃ w, Payload name z w ∧ G.In w (loc j) ∧
      FromTile G e map (cs.map fun c => toInt 32 (s.num e c)) x j (loc j) w := by
  obtain ⟨f,ix,_,_,events⟩ := flight
  obtain ⟨ps,ls,ld,lf,v,b,atM,rfl,_,source⟩ := d
  obtain ⟨a,mem,part⟩ := source j lt
  cases a with
  | some addr =>
    obtain ⟨m,atD,g,atS,atG⟩ := part
    obtain ⟨atW,ev⟩ := events (rm.length+1) ⟨ld,.copy rm.length⟩
      (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; rfl)
    obtain ⟨_,rd⟩ := events rm.length ⟨ls,.read .weak (.feed .src) v⟩
      (by rw [List.getElem?_append_right le_rfl,Nat.sub_self]; rfl)
    refine ⟨_,⟨t,i,k,rm.length,pos,.inl atW⟩,?_,ps,some addr,atM,mem,?_⟩
    · rw [Exec.In,Exec.fp,ev]; exact List.mem_of_getElem? atD
    exact ⟨f,ix rm.length,ls,ld,v,m,g,ev,rd,atD,atS,atG⟩
  | none =>
    have inside : loc j ∈ lf := part
    have nonempty : lf.isEmpty = false := by cases lf <;> first | rfl | contradiction
    obtain ⟨atW,ev⟩ := events (rm.length+3) ⟨lf,.write .weak 0⟩
      (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,nonempty]; rfl)
    refine ⟨_,⟨t,i,k,rm.length,pos,.inr atW⟩,?_,ps,none,atM,mem,?_⟩
    · rw [Exec.In,Exec.fp,ev]; exact inside
    exact ⟨f,lf,ev,inside⟩

theorem Index.uniquePayload {w' : E} (idx : Index P rs G name)
    (row : (rs t)[i]? = some r) (unit : r.unit[k]? = some u)
    (pos : name z = .unit t i k (rm.length+2))
    (d : Delivery e s cs x n map rm u lm loc) (inj : Function.Injective loc)
    (a : Payload name z w) (b : Payload name z w') (ha : G.In w l) (hb : G.In w' l) :
    w = w' := by
  obtain ⟨_,ls,ld,lf,v,y,_,rfl,perm,_⟩ := d
  have disj := (List.nodup_append.mp (perm.nodup_iff.mpr
    (List.Nodup.map inj List.nodup_range))).2.2
  have impossible (a b : E) (p : name a = .unit t i k (rm.length+1))
      (q : name b = .unit t i k (rm.length+3)) (left : G.In a l) (right : G.In b l) : False := by
    obtain ⟨u',acp,atCP,cp,fp,_⟩ := idx.unitAt p row
    obtain ⟨u'',az,atZ,zero,fz,_⟩ := idx.unitAt q row
    cases Option.some.inj (atCP.symm.trans unit)
    cases Option.some.inj (atZ.symm.trans unit)
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at cp zero
    cases Option.some.inj cp
    split at zero
    · contradiction
    cases Option.some.inj zero
    rw [Exec.In,fp] at left
    rw [Exec.In,fz] at right
    exact disj _ left _ right rfl
  rcases a.atUnit pos with p|p <;> rcases b.atUnit pos with q|q
  · exact idx.inj (p.trans q.symm)
  · exact (impossible _ _ p q ha hb).elim
  · exact (impossible _ _ q p hb ha).elim
  exact idx.inj (p.trans q.symm)

end Lachesis.Project
