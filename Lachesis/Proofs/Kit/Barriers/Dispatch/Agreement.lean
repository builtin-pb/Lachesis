import Proofs.Kit.Barriers.Dispatch.Streams

/-!
# One answer per cluster and request number

Each actual reader can identify the issuing record using only its
own count of earlier waits. The response value includes all the
coordinate bits. In a stall only a completed read can direct a branch.
-/

namespace Lachesis.Flow.Barriers.Mailbox

open Exec.Protocol Prog Front

section

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {u : Channel ℓ d runs G}
  {index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat}
  {j : Fin ℓ.nctas} {m i r : Nat}

structure Responses (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs) (w : LocalWord)
    (index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat) : Prop where
  serial : ∀ j : Fin ℓ.nctas, ∃ p : Plan LocalWord E, G.Serial index j.val p w 1
  limit : ∀ (j : Fin ℓ.nctas) m i, G.Request index j.val m i → m ≤ ℓ.nctas
  issue : ∀ {j : Fin ℓ.nctas} {m i}, G.Request index j.val m i →
    ∃ t n r, G.ev i = .own t (t,n) 0 (.issue (.tryCancel r)) ∧ t.1 = j
  read : ∀ {t n l h src}, n < (runs t).length →
    d.body[((tape t).st n).pc]? = some (none,.ld .weak (.sp .shared) 8 [l,h] src) →
    Present runs G t n →
    ∃ lo hi i, (tape t).st (n+1) = ((((tape t).st n).set l lo).set h hi).adv ∧
      G.Request index t.1.val (turn (tape t) (input t) w n) i ∧
      ℓ.Vector d runs G i lo hi

theorem Responses.unique {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
    {input w} (R : Responses G tape input w index)
    {a b : E} {x y} (ha : G.Request index j.val m a) (hb : G.Request index j.val m b)
    (da : ℓ.Delivery d runs G a x) (db : ℓ.Delivery d runs G b y) : a = b ∧ x = y := by
  obtain ⟨_,s⟩ := R.serial j
  cases s.unique ha hb
  obtain ⟨_,_,left,_⟩ := da
  obtain ⟨_,_,right,_⟩ := db
  cases left.symm.trans right
  exact ⟨rfl,rfl⟩

theorem Channel.Actual.responses (H : u.Actual) (only : Separate G u.tape u.region u.box.offset)
    (nc : ∀ y, ¬G.IsNc y) (hs : (ℓ.prog d).Scheduled runs) :
    Responses G u.tape (fun t => (u.kernel.crew.memberAt (ℓ := ℓ) u.win t).inp) u.ready u.index := by
  refine ⟨fun j => ⟨u.plan j,(H.replies only j).serial H.admitted nc hs H.part.events⟩,
    fun _ _ _ req => H.bound only nc hs req,?_,?_⟩
  · intro j m i req
    obtain ⟨A⟩ := H.request req
    exact ⟨_,_,_,A.event,A.cta⟩
  intro t n l h src lt line done
  obtain ⟨a,b,lo,hi,step,sp,read,low,high⟩ := Channel.pair (u := u) (m := u.count t n)
    rfl lt line done (fun ev => H.ordinal ev line)
  obtain ⟨ty,rd,_,_,num⟩ := read a List.mem_cons_self
  have ret : ∃ q, (u.plan t.1).wait u.ready (u.age a+1) q := by
    cases ty with
    | response _ _ _ wo => exact (wo.2 rd).elim
    | @vector s k j op x y z eq ev hit =>
      rw [← eq]
      obtain ⟨q,wait,_⟩ := (H.consume ev hit).1
      exact ⟨q,wait⟩
  obtain ⟨q,wait⟩ := ret
  rw [num] at wait
  have F := H.replies only t.1
  obtain ⟨_,arr,_⟩ := ((F.rules.good H.admitted q).wait wait).reached _
    (Nat.lt_succ_self _) _ F.slot
  obtain ⟨i,_,req⟩ := F.signal arr
  exact ⟨lo,hi,i,step,req,F.delivery H.admitted nc hs H.part.events req sp read low high⟩

end

/-!
## A virtual suffix for a stopped serial stream

Index a completed read by the number of prior turns on the reader,
without consulting future records. Take the issue's value where an
issue exists and zero elsewhere. The first failure can therefore
describe a future exit without implying that it will happen.
-/

section

structure Stream where
  payload : Nat → Nat
  extra : Nat
  more : ∀ i, (payload i).testBit clcSuccess = true ↔ i < extra

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat}
  {input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs} {w : LocalWord}
  {j : Fin ℓ.nctas} {m r : Nat}

def History (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat)
    (j : Fin ℓ.nctas) (v : Stream) : Prop :=
  v.extra ≤ ℓ.nctas + 1 ∧
  (∀ {m}, m < v.extra → ∃ i, G.Request index j.val m i) ∧
  ∀ {m i t q k r}, G.Request index j.val m i →
    G.ev i = .own t q k (.issue (.tryCancel r)) → v.payload m = r

variable (R : Responses G tape input w index)

include R in
theorem Responses.history (hx : (ℓ.prog d).ExecutesUpTo runs G) (ha : G.Admitted)
    (j : Fin ℓ.nctas) : ∃ v, History G index j v := by
  classical
  obtain ⟨_,s⟩ := R.serial j
  have select (m : Nat) : ∃ v : Nat, (v.testBit clcSuccess → ∃ i, G.Request index j.val m i) ∧
      ∀ i t q k r, G.Request index j.val m i →
        G.ev i = .own t q k (.issue (.tryCancel r)) → v = r := by
    by_cases h : ∃ i, G.Request index j.val m i
    · obtain ⟨i,hi⟩ := h
      obtain ⟨t,q,k,r,ev,_⟩ := id hi
      refine ⟨r,fun _ => ⟨i,hi⟩,?_⟩
      intro a u p l v req hit
      rw [s.unique req hi,ev] at hit
      cases hit
      rfl
    exact ⟨0,by simp [clcSuccess],fun a _ _ _ _ req => (h ⟨a,req⟩).elim⟩
  choose pay existsAt correct using select
  let stop (m : Nat) := ¬(pay m).testBit clcSuccess = true
  have upper : stop (ℓ.nctas+1) := by
    intro ok
    obtain ⟨i,req⟩ := existsAt _ ok
    exact Nat.not_succ_le_self _ (R.limit _ _ _ req)
  have ex : ∃ m, stop m := ⟨_,upper⟩
  have threshold (i : Nat) : (pay i).testBit clcSuccess = true ↔ i < Nat.find ex := by
    refine ⟨fun success => lt_of_not_ge fun le => ?_,fun h => by simpa [stop] using Nat.find_min ex h⟩
    have fail := Nat.find_spec ex
    unfold stop at fail
    rcases le.eq_or_lt with eq | lt
    · exact fail (eq.symm ▸ success)
    obtain ⟨a,req⟩ := existsAt i success
    obtain ⟨b,hb,⟨t,q,z,c,ev,yes⟩,_⟩ := s.previous ha req lt
    rw [correct _ _ _ _ _ _ hb ev] at fail
    obtain ⟨_,_,_,_,_,_,_,_,_,ans⟩ := hx
    rw [ans] at yes
    change clcAnswer (ℓ.clusters d) z = some (some c) at yes
    simp [clcAnswer,fail] at yes
  exact ⟨⟨pay,Nat.find ex,threshold⟩,Nat.find_min' ex upper,fun h => existsAt _ ((threshold _).mpr h),
    fun req ev => correct _ _ _ _ _ _ req ev⟩

end

/-!
## Read the inputs used in a stall

Ordinary parameter and response loads can occur after waits. Look
only as far as the first pending record, including it. A load cannot
be that blocking record. The restriction contains the earlier events.
A post can be covered past another unrelated wait only by the model's
own execution-precedence rule, as in Includes.stall.
-/

section

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {D : E → Prop} {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {n : Nat}

def LoadedPrefix (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (endAt : Fin ℓ.nctas × Fin ℓ.nthreads → Nat) :=
  ∀ {t n}, n < endAt t → ∀ {g sem sp k ds src},
    d.body[((tape t).st n).pc]? = some (g,.ld sem sp k ds src) → Present runs G t n

theorem LoadedPrefix.full (he : (ℓ.prog d).Executes runs G) :
    LoadedPrefix G tape (fun t => (runs t).length) :=
  by intro t n lt g sem sp k ds src line l o hit; exact he.own_event hit

/-- A recorded history determines every vector load through the loaded prefix. -/
theorem Responses.vector {v : Stream} {input w index} {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
    (R : Responses G tape input w index) (actual : History G index t.1 v)
    (loads : LoadedPrefix G tape stop) (le : stop t ≤ (runs t).length) (lt : n < stop t) :
    ReplyAt (tape t) (input t) w v.payload n := by
  intro l h src line
  obtain ⟨lo,hi,i,step,req,⟨_,_,ev,_⟩,low,high⟩ := R.read (lt.trans_le le) line (loads lt line)
  dsimp only
  rw [actual.2.2 req ev]
  exact step.trans (by rw [← low,← high])

private theorem passive {g sem sp k ds src y j b}
    (line : d.body[((tape t).st n).pc]? = some (g,.ld sem sp k ds src))
    (he : (ℓ.prog d).Executes runs G)
    (ev : G.ev b = .own t (t,n) j y) : ¬G.blocks b := by
  obtain ⟨i,_,r,eq,hit,stage⟩ := he.upTo.own_at ev
  obtain rfl := (Prod.mk.inj eq).2
  obtain ⟨xs,st,atY⟩ := Option.bind_eq_some_iff.mp stage
  have valid := (tape t).step hit
  simp only [Valid,Warp.env_code,line] at valid
  rcases post_of_step valid with ⟨_,cs,step⟩ | ⟨_,rfl,_⟩
  swap
  · simp at st
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
  have mem := List.mem_of_getElem? st
  simp only [List.mem_singleton] at mem
  subst xs
  obtain ⟨⟨_,_,_⟩,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? atY)
  simp [Exec.blocks,Exec.acc?,ev,Op.blocks]

theorem stopped (he : (ℓ.prog d).Executes runs G) (hang : G.HangAt D)
    (hp : G.RestrictsTo D H) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) :
    ∃ cut : Fin ℓ.nctas × Fin ℓ.nthreads → Nat, LoadedPrefix H tape cut ∧
      (∀ t, cut t ≤ (runs t).length) ∧
      (∀ t, cut t = (runs t).length ∨
        ∃ b m k y, G.ev b = .own t (t,m) k y ∧ G.WaitsAt D b ∧ cut t = m+1) ∧
      ∀ t, (∀ e, G.thOf e = some t → D e) → cut t = (runs t).length := by
  classical
  have stop (t : Fin ℓ.nctas × Fin ℓ.nthreads) : ∃ n,
      ((∀ e, G.thOf e = some t → D e) ∧ n = (runs t).length) ∨
      ∃ b m k y, G.ev b = .own t (t,m) k y ∧ G.WaitsAt D b ∧ n = m+1 := by
    by_cases h : ∃ b, G.WaitsAt D b ∧ G.thOf b = some t
    · obtain ⟨b,hb,ht⟩ := h
      obtain ⟨u,q,k,y,ev⟩ := hb.thread
      simp [Exec.thOf,ev] at ht
      subst u
      obtain ⟨m,_,_,rfl,_⟩ := he.upTo.own_at ev
      exact ⟨_,.inr ⟨_,_,_,_,ev,hb,rfl⟩⟩
    exact ⟨_,.inl ⟨hang.done_if_no_wait (fun _ hb ht => h ⟨_,hb,ht⟩),rfl⟩⟩
  choose cut which using stop
  refine ⟨cut,?_,?_,fun t => (which t).imp And.right id,?_⟩
  · intro t n lt g sem sp k ds src line l o record
    obtain ⟨a,ev⟩ := he.own_event record
    suffices D a from ⟨⟨a,this⟩,hp.own ev⟩
    rcases which t with ⟨done,_⟩|⟨b,m,j,y,atB,wait,eq⟩
    · exact done _ (by simp [Exec.thOf,ev])
    have ne : n ≠ m := by
      rintro rfl
      exact passive line he atB wait.2.1
    exact wait.2.2 _ (he.upTo.order ev atB (.inl (by omega)))
  · intro t
    rcases which t with ⟨_,eq⟩ | ⟨_,_,_,_,ev,_,eq⟩
    · exact eq.le
    rw [eq]
    exact he.upTo.own_lt ev
  intro t done
  rcases which t with ⟨_,eq⟩ | ⟨b,_,_,_,ev,wait,_⟩
  · exact eq
  exact (wait.1 (done b (by simp [Exec.thOf,ev]))).elim

end

/-!
## Distinct work for a single-CTA launch

Map a position in a stream to a cluster coordinate. The first is the
running CTA. Each later one has an actual request as owner. For home
positions require a started cluster. A canceled cluster is absent.
-/

section

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat}
  {input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs} {w : LocalWord}
  {j b : Fin ℓ.nctas} {m n : Nat} {v : Fin ℓ.nctas → Stream}

def position (r : Nat) :=
  let get := fun a => bits r (clcField a).1 (clcField a).2
  (get .x,get .y,get .z)

def Stream.tile (s : Stream) {ℓ : KLaunch} (j : Fin ℓ.nctas) : Nat → Nat × Nat × Nat
  | 0 => pos ℓ.grid j.val
  | m+1 => position (s.payload m)

variable (R : Responses G tape input w index)
  (hx : (ℓ.prog d).ExecutesUpTo runs G) (hs : (ℓ.prog d).Scheduled runs)
  (hv : ∀ j, History G index j (v j))

include R hx hs hv

theorem Responses.assigned (live : (ℓ.prog d).Started runs j.val) (h : m ≤ (v j).extra) :
    let xy := (v j).tile (ℓ := ℓ) j m
    Inside ℓ.grid xy ∧ ∃ key, (ℓ.prog d).Assigned runs (linearIndex ℓ.grid xy) key ∧
      (match key with
        | .inl c => (c,0)
        | .inr (t,p) => (t.1.val,index t (t,p) + 1)) = (j.val,m) := by
  intro xy
  cases m with
  | zero =>
    obtain ⟨good,eq⟩ := inside_pos (g := ℓ.grid) j.isLt
    exact ⟨good,.inl j.val,⟨eq.symm,eq.symm ▸ live⟩,rfl⟩
  | succ m =>
    obtain ⟨i,req⟩ := (hv j).2.1 h
    obtain ⟨t,n,r,ev,cta⟩ := R.issue req
    have val := (hv j).2.2 req ev
    have success : r.testBit clcSuccess := val ▸ ((v j).more m).mpr h
    obtain ⟨_,_,_,hn,_,ct,cl,_⟩ := hx
    obtain ⟨p,k,eq,_,recAt⟩ := Prog.own_name hn ev
    obtain rfl := (Prod.mk.inj eq).2
    have ok : (clcAnswer (ℓ.clusters d) r).isSome := hs.1 t _ k r recAt
    obtain ⟨answer,yes⟩ := Option.isSome_iff_exists.mp ok
    cases answer with
    | none => exact (no_cancel success yes).elim
    | some c =>
      obtain ⟨bound,whereAt⟩ := answer_inside yes
      obtain ⟨a,y,z,b,atI,sender,ix⟩ := req
      rw [ev] at atI
      cases atI
      have same : t.1.val = j.val := congrArg Fin.val cta
      change Inside _ (position _) ∧ ∃ key, (ℓ.prog d).Assigned runs (linearIndex _ (position _)) key ∧ _
      rw [val]
      refine ⟨bound,.inr (t,n),?_,Prod.ext same (congrArg Nat.succ ix)⟩
      change (ℓ.prog d).Cancels runs t n (linearIndex _ (position _))
      rw [show linearIndex ℓ.grid (position r) = c from whereAt]
      exact ⟨r,k,recAt,yes⟩

theorem Responses.exclusive {a c : Nat} (ha : ℓ.grid.1 ≤ a) (hc : ℓ.grid.2.1 ≤ c)
    (run : (ℓ.prog d).Started runs j.val) (other : (ℓ.prog d).Started runs b.val)
    (hj : m ≤ (v j).extra) (hb : n ≤ (v b).extra)
    (same : let f p := linearIndex (a,c,ℓ.grid.2.2) p
            f ((v j).tile (ℓ := ℓ) j m) = f ((v b).tile (ℓ := ℓ) b n)) :
    j = b ∧ m = n := by
  obtain ⟨hp,k,first,atK⟩ := R.assigned hx hs hv run hj
  obtain ⟨hq,l,last,atL⟩ := R.assigned hx hs hv other hb
  have eq := (KLaunch.owner hs hp hq first last ha hc same).2
  subst l
  obtain ⟨place,no⟩ := Prod.mk.inj (atK.symm.trans atL)
  exact ⟨Fin.ext place,no⟩

end

end Lachesis.Flow.Barriers.Mailbox
