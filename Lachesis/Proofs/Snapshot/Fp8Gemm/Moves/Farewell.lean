import Proofs.Snapshot.Fp8Gemm.Moves.Ending

/-! # The MMA warps end

After its last visit each MMA warp gives up its permit. A warp that leads its pair waits for the last returns of all
four accumulators and for the other CTA's warp, then releases it; a warp that follows releases the leader, then waits
for it. Both free at last. What the permit and the free wait for beyond the warp's own meeting is taken here as a
hypothesis, proved in `Moves/Permit.lean`. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Iterations Inputs CLC

namespace Leave
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

def inspect (_ : Nat) (l : Flow.Line) : List (Src Nat) :=
  match l with
  | (some (d,_),.bra _) => [.reg d]
  | _ => []

noncomputable def body : Slice.Fragment := by_elab Slice.extract text 1025 1080 [24] inspect limits

theorem checked : body.check limits program.body := by by_reduction
theorem lo : body.first = 1025 := by by_reduction
theorem hi : body.last = 1080 := by by_reduction
theorem fields : body.supplied = [] := by by_reduction

def args (r t : Nat) (odd : Bool) := bindInputs r t false fun | 24 => odd.toNat | _ => 0

theorem init (r t : Nat) (odd : Bool) : body.regs body.first (args r t odd) = [(24,some odd.toNat)] := by by_reduction

/-- Only a follower takes the first arrival; only a leader the four waits and the second arrival. -/
theorem first (r t : Nat) (odd : Bool) :
    body.guardAt program.body (args r t odd) 1062 1066 1065 odd (fun q => decide (q < 1028 ∨ 1062 ≤ q)) := by
  cases odd <;> by_reduction
theorem second (r t : Nat) (odd : Bool) : body.guardAt program.body (args r t odd) 1075 1079 1078 (!odd) := by
  cases odd <;> by_reduction
theorem drains (r t : Nat) (odd : Bool) : ∀ n < 4, body.guardAt program.body (args r t odd) 1028 1062 (Cells.tail n) (!odd) := by
  intro n hn
  interval_cases n <;> cases odd <;> by_reduction
theorem single : Slice.Fragment.once program.body 1065 ∧ Slice.Fragment.once program.body 1078 ∧
    ∀ n < 4, Slice.Fragment.once program.body (Cells.tail n) :=
  ⟨by by_reduction,by by_reduction,fun n hn => by interval_cases n <;> by_reduction⟩
theorem way : intact 1025 1080 [] program.body ∧ intact 1025 1027 [] program.body ∧ intact 1027 1080 [] program.body ∧
    intact 1080 1081 [] program.body ∧ Interval.check ⟨0,1080,[]⟩ program.body ∧ Interval.check ⟨0,1024,[]⟩ program.body :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem words : Trace.Score.scan 1025 1027 [1026] program.body ∧ Trace.Score.scan 1027 1080 [] program.body ∧
    Trace.Score.scan 1080 1081 [1080] program.body := ⟨by by_reduction,by by_reduction,by by_reduction⟩
theorem sites : onlyAt 1025 1027 [1026] program.body ∧ onlyAt 1027 1080 [1033,1042,1051,1060,1071] program.body ∧
    onlyAt 1080 1081 [1080] program.body ∧ onlyAt 1081 1082 [] program.body ∧
    Trace.meeting program.body 1081 = false :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem calm : (List.range' 1027 53).all (fun p => !Trace.meeting program.body p) := by by_reduction
theorem lines : program.body[1065]? = some (none,
      .arrive (.strong (.relaxed,.release) .cluster) .cluster 893 (.disp 892 32 0) (.imm 1) (.imm 0)) ∧
    program.body[1078]? = some (none,
      .arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 903 (.disp 902 32 0) (.imm 1) (.imm 0)) :=
  ⟨by by_reduction,by by_reduction⟩
end Leave

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {C : Stall (ℓ.prog program)} {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {win : Nat → Nat → Fin 32}
  {r : Fin 4} {p : Fin 2} {x : Actor} {l : Fin 32} {i j k n : Nat} {d : Client} (acc : Accum.Team v u win)
local notation "T" => place h u
local notation "S(" y "," k ")" => Trace.st (View.run v (place h u y)) k

/-- The leader's rank is even. -/
def follows (r : Fin 4) : Bool := decide (r.val%2 = 1)

include f

/-- An MMA lane's way from its loop to the free, as a slice whose one input is the CTA's side of its pair. -/
theorem tail_image (s : Start f (f.stream.extra+1)) (r : Fin 4) (l : Fin 32) :
    let q := v.head (T (mma r l)) (f.stream.extra+1)
    q ≤ f.stop (mma r l) ∧ S(mma r l,q).pc = 1025 ∧
      ∃ m z, (v.run (T (mma r l))).Passage q m 1025 1027 ∧ (v.run (T (mma r l))).Passage m z 1027 1080 ∧
        Leave.body.Image (v.run (T (mma r l))) q z (Leave.args (ℓ.clusters.rank (T (mma r l)).1) (T (mma r l)).2 (follows r)) := by
  intro q
  have role := mma_role (h := h) (u := u) r l
  have reach := s.reach role
  have cut := (f.cursor (mma r l)).bound
  obtain ⟨_,sess,_⟩ := v.turns (T (mma r l)) role (alive f _)
  have start : S(mma r l,q).pc = 1025 := by
    have := sess.visits.exit (last_visit f s role.reader ▸ reach.trans cut)
    rw [last_visit f s role.reader] at this
    exact this
  refine ⟨reach,start,?_⟩
  obtain ⟨m,one,_⟩ := (v.run (T (mma r l))).cross (i := q) Leave.way.2.1 (fun _ => by rw [start]; decide)
  obtain ⟨z,two,_⟩ := (v.run (T (mma r l))).cross (i := m) Leave.way.2.2.1 (fun le => by rw [one.endAt le]; decide)
  refine ⟨m,z,one,two,?_⟩
  have fix : Slice.Fixed ((ℓ.prog program).env (T (mma r l))) limits
      (Leave.args (ℓ.clusters.rank (T (mma r l)).1) (T (mma r l)).2 (follows r)) := by
    apply bounded h
    intro d
    split <;> cases follows r <;> simp
  refine Slice.Fragment.project (v.start _) fix (config h) Leave.checked ?_ (by rw [Leave.lo,Leave.hi]; exact one.join two) ?_
  · refine Slice.Fragment.beginAt ?_ (Leave.init _ _ _)
    rw [Leave.lo]
    intro le
    have side := Iterations.Mma.side v (t := T (mma r l)) le (by rw [start]; decide) (by rw [start]; decide)
    rw [place_rank] at side
    refine ⟨start,side.trans (congrArg some ?_),trivial⟩
    change r.val%2 = _
    unfold follows
    have : r.val%2 = 0 ∨ r.val%2 = 1 := by omega
    rcases this with e|e <;> simp [e]
  intro k _ _ _ _ d z mem
  rw [Leave.fields] at mem
  cases mem

omit f in
theorem farewell_across : ∀ r : Fin 4, Accum.payAt (across r) = if follows r then 1078 else 1065 := by decide
omit f in
theorem follows_across : ∀ r : Fin 4, follows (across r) = !follows r := by decide
omit f in
theorem leads_pair : ∀ r : Fin 4, follows r = false → r = lead (Inputs.group r) := by decide

include acc in
/-- Every MMA warp reaches the free, together. -/
theorem to_free (s : Start f (f.stream.extra+1)) (permits : Meets f 1026) (r : Fin 4) :
    ∃ z : Fin 32 → Nat, Level f r 0 z ∧ ∀ l, S(mma r l,z l).pc = 1080 := by
  choose m z one two im using fun r l => (tail_image f s r l).2.2
  have reach (r l) := (tail_image f s r l).1
  have start (r l) := (tail_image f s r l).2.1
  have cut (r l) := (f.cursor (mma r l)).bound
  have past (r) : Level f r 0 (m r) := by
    refine (s.mmas r).advance (word := [1026]) (fun l => Trace.Score.of_passage (one r l) (fun _ => start r l) Leave.words.1)
      (fun l lo up => ?_)
    have region := (one r l).inside lo up (cut r l)
    obtain ⟨wait,join|site⟩ := held f (x := mma r l) Leave.sites.1 region.1 region.2
    · exact join
    exact permits r l (List.mem_singleton.mp site) wait
  have whole (r l) := (one r l).le.trans (two r l).le
  /- A lane short of the free waits at one of the four returns or for the other CTA. -/
  have near (r l) (short : f.stop (mma r l) < z r l) : S(mma r l,f.stop (mma r l)).pc = 1071 := by
    have region : 1027 ≤ S(mma r l,f.stop (mma r l)).pc ∧ S(mma r l,f.stop (mma r l)).pc < 1080 :=
      (two r l).inside ((past r).reached l) short (cut r l)
    obtain ⟨wait,join|site⟩ := held f (x := mma r l) Leave.sites.2.1 region.1 region.2
    · have := join.meets
      rw [← f.actual] at this
      have no := List.all_eq_true.mp Leave.calm S(mma r l,f.stop (mma r l)).pc
        (List.mem_range'.mpr ⟨S(mma r l,f.stop (mma r l)).pc-1027,by omega,by omega⟩)
      simp [this] at no
    by_contra other
    obtain ⟨n,hn,pc⟩ : ∃ n < 4, S(mma r l,f.stop (mma r l)).pc = Cells.tail n := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,other] at site
      unfold Cells.tail
      exact ⟨(S(mma r l,f.stop (mma r l)).pc-1033)/9,by omega,by omega⟩
    have even := Slice.Fragment.Image.ran (im r l) (v.start _) (Leave.drains _ _ _ n hn) (reach r l) short.le (cut r l) pc
    have same := leads_pair r (by simpa using even)
    generalize Inputs.group r = p at same
    subst same
    have last (x) (hx : x ∈ readers) := last_visit f s hx
    have mine := last _ (leader_role (h := h) (u := u) p l).reader
    obtain ⟨i',lt,eq,x,wx,_,no⟩ := drain_owed acc (p := p) (l := l) ⟨n,hn⟩ (f.entered _) (C.record wait).le pc wait (fun x wx => by
      rw [last x (writer_role (h := h) (u := u) wx).reader,mine]; dsimp only; omega)
    rw [mine] at lt eq
    dsimp only at lt eq
    have role := writer_role (h := h) (u := u) wx
    obtain ⟨k,e,ev,pos⟩ := emptied f wx (by rw [last x role.reader]; omega)
      (((v.grows (T x)).monotone (show i'+1 ≤ f.stream.extra+1 by omega)).trans (s.reach role))
    exact no k e ev pos
  have waits (r l) (short : f.stop (mma r l) < z r l) : C.Waiting (T (mma r l)) (f.stop (mma r l)) := by
    have region := (two r l).inside ((past r).reached l) short (cut r l)
    exact (held f (x := mma r l) Leave.sites.2.1 region.1 region.2).1
  have sent (r l p) {on : Bool} (site : (v.run (T (mma r l))).Site ⟨v.head (T (mma r l)) (f.stream.extra+1),z r l⟩ p on)
      (yes : on) (low : p < 1071) : ∃ j < f.stop (mma r l), S(mma r l,j).pc = p := by
    by_cases short : f.stop (mma r l) < z r l
    · obtain ⟨j,lt,occ⟩ := site.earlier yes ⟨reach r l,short.le⟩ (cut r l) (by rw [near r l short]; exact low)
      exact ⟨j,lt,occ.pc⟩
    obtain ⟨j,lt,occ⟩ := site.complete yes ((not_lt.mp short).trans (cut r l))
    exact ⟨j,lt.trans_le (not_lt.mp short),occ.pc⟩
  have leads (r l) (even : follows r = false) : z r l ≤ f.stop (mma r l) := by
    by_contra! short
    obtain ⟨l',no⟩ := close_owed acc (r := r) (l := l) (C.record (waits r l short)).le (near r l short) (waits r l short)
    have odd : follows (across r) = true := by rw [follows_across,even]; rfl
    obtain ⟨j,lt,pc⟩ := sent (across r) l' 1065 (Slice.Fragment.Image.site (im (across r) l') (v.start _)
      (Leave.first _ _ _) Leave.single.1 (by rw [Leave.hi]; decide)) odd (by decide)
    obtain ⟨e,pos⟩ := arrives f (x := mma (across r) l') lt (by rw [pc]; exact Leave.lines.1)
    exact no j e (lt.trans_le (cut _ _)) (by rw [farewell_across,even]; exact pc) pos
  have all (r l) : z r l ≤ f.stop (mma r l) := by
    cases side : follows r with
    | false => exact leads r l side
    | true =>
      by_contra! short
      obtain ⟨l',no⟩ := close_owed acc (r := r) (l := l) (C.record (waits r l short)).le (near r l short) (waits r l short)
      have even : follows (across r) = false := by rw [follows_across,side]; rfl
      have done := leads (across r) l' even
      obtain ⟨j,lt,occ⟩ := (Slice.Fragment.Image.site (s := ⟨_,z (across r) l'⟩) (im (across r) l') (v.start _) (Leave.second _ _ _) Leave.single.2.1
        (by rw [Leave.hi]; decide)).complete (by rw [even]; rfl) (done.trans (cut _ _))
      have lt : j < z (across r) l' := lt
      have pc := occ.pc
      obtain ⟨e,pos⟩ := arrives f (x := mma (across r) l') (lt.trans_le done) (by rw [pc]; exact Leave.lines.2)
      exact no j e ((lt.trans_le done).trans_le (cut _ _)) (by rw [farewell_across,side]; exact pc) pos
  refine ⟨z r,(past r).advance (word := [])
    (fun l => Trace.Score.of_passage (two r l) (one r l).endAt Leave.words.2.1)
    (fun l _ up => ((all r l).not_gt up).elim),fun l => (two r l).endAt ((all r l).trans (cut r l))⟩

include acc in
/-- **The MMA warps end.** -/
theorem mma_ends (s : Start f (f.stream.extra+1)) (permits : Meets f 1026) (frees : Meets f 1080) (r : Fin 4) (l : Fin 32) :
    ¬C.Waiting (T (mma r l)) (f.stop (mma r l)) := by
  obtain ⟨z,gate,at_⟩ := to_free f acc s permits r
  have cut (r l) := (f.cursor (mma r l)).bound
  choose q three _ using fun l => (v.run (T (mma r l))).cross (i := z l) Leave.way.2.2.2.1
    (fun _ => by rw [at_]; decide)
  have freed : Level f r 0 q := by
    refine gate.advance (word := [1080]) (fun l => Trace.Score.of_passage (three l) (fun _ => at_ l) Leave.words.2.2)
      (fun l lo up => ?_)
    have region := (three l).inside lo up (cut r l)
    obtain ⟨wait,join|site⟩ := held f (x := mma r l) Leave.sites.2.2.1 region.1 region.2
    · exact join
    exact frees r l (List.mem_singleton.mp site) wait
  intro wait
  have far := freed.reached l
  have at' := (three l).endAt (far.trans (cut r l))
  have low : 1080 < S(mma r l,f.stop (mma r l)).pc := (v.run (T (mma r l))).past_head Leave.way.2.2.2.2.1 (Nat.lt_of_lt_of_eq (by decide : 1080 < 1081) at'.symm) far (cut r l)
  have high : S(mma r l,f.stop (mma r l)).pc ≤ 1081 := (role_lines f (mma_role r l) wait (lt_trans (by decide) low)).1
  obtain ⟨_,join|site⟩ := held f (x := mma r l) Leave.sites.2.2.2.1 low (Nat.lt_succ_of_le high)
  · have := join.meets
    rw [← f.actual,show S(mma r l,f.stop (mma r l)).pc = 1081 by omega,Leave.sites.2.2.2.2] at this
    cases this
  cases site

end Lachesis.Gemm.Moves
