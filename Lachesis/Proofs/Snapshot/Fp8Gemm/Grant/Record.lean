import Proofs.Snapshot.Fp8Gemm.Iterations.MmaOpening

/-! # The paired allocation's record

One lane of each CTA of a pair performs the allocation. The even CTA's takes all 512 columns in both CTAs, hands the
base over through a byte of its own shared memory and stores it; the odd CTA's reads the byte, stores what it read and
empties it. With all the columns taken the base can only be 0. -/
namespace Lachesis.Gemm.Grant
open Front Project Flow Prog

variable {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {t : Thread ℓ} {s z : State} {out : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog program) t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "U" => Fin.val (Prod.fst t)

def room (u b : Nat) (v : Val) : List (Ev Loc) :=
  [.acc ⟨[.alloc u],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩]
def cells (u : Nat) := rectangle u 0 128 512
def take (cs : List Loc) (b : Nat) (v : Val) : List (Ev Loc) := [.acc ⟨cs,.rmw .weak (.alloc b 16) none v⟩]
def look (u : Nat) (c : Cmp) (v : Nat) : List (Ev Loc) :=
  [.acc ⟨[.hand u],.read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) (.num v)⟩]
def put (u v : Nat) : List (Ev Loc) := [.acc ⟨[.hand u],.write (.strong .relaxed .cluster) v⟩]
def save (u b : Nat) : List (Ev Loc) := [.acc ⟨bytes u 384 4,.write .weak (32*b)⟩]
def done (l : Loc) (v : Val) : List (Ev Loc) := [.acc ⟨[l],.rmw .weak .rendezvousArrive none v⟩]
def last (l : Loc) (v : Val) : List (Ev Loc) := [.acc ⟨[l],.read .weak (.wait (.reached 33)) v⟩]

/-- The other CTA of the pair. -/
def mate (ℓ : KLaunch) (u : Nat) := ℓ.clusters.cta u (ℓ.clusters.rank u ^^^ 1)

/-- What the performing lane of a CTA `u` of rank `r` does between the rendezvous and its last wait, `m` the other CTA
of its pair. The base `b` is the lane's choice; its wait for room, once answered, leaves only 0. -/
inductive Given (r u m : Nat) (l : Loc) : List (List (Ev Loc)) → Prop
  | even {b : Nat} {v pv x w : Val} {cs : List Loc} (lead : r % 2 = 0)
      (fit : v.fits b 16 = true) (whole : b = 0 → cs = cells u ++ cells m) (more : List (List (Ev Loc)))
      (tail : more = [] ∨ more = [look u .eq 0]) :
      Given r u m l ([room u b v,room m b pv,take cs b x,look u .eq 0,put u (b+1),save u b] ++ more ++ [done l w])
  | odd {b : Nat} {w : Val} (lead : r % 2 = 1) :
      Given r u m l [look m .ne (b+1),save u b,put m 0,done l w]

@[simp] theorem alloc_cells {u v : Nat} : Loc.alloc u ∉ cells v := fun m => by obtain ⟨_,_,_,_,eq⟩ := mem_rectangle.mp m; cases eq
@[simp] theorem hand_cells {u v : Nat} : Loc.hand u ∉ cells v := fun m => by obtain ⟨_,_,_,_,eq⟩ := mem_rectangle.mp m; cases eq

/-- What stage `st` of a performing lane's record holds, but for the rendezvous' words, when the lane chose base `b`. -/
inductive Stage (r u m b : Nat) (cs : List Loc) : Nat → Ev Loc → Prop
  | own {v x} (lead : r % 2 = 0) (is : x ∈ room u b v) : Stage r u m b cs 2 x
  | peer {v x} (lead : r % 2 = 0) (is : x ∈ room m b v) : Stage r u m b cs 3 x
  | take {v x} (lead : r % 2 = 0) (is : x ∈ take cs b v) : Stage r u m b cs 4 x
  | look {st x} (lead : r % 2 = 0) (is : x ∈ look u .eq 0) : Stage r u m b cs st x
  | give {x} (lead : r % 2 = 0) (is : x ∈ put u (b+1)) : Stage r u m b cs 6 x
  | save {x} (lead : r % 2 = 0) (is : x ∈ save u b) : Stage r u m b cs 7 x
  | ask {x} (lead : r % 2 = 1) (is : x ∈ look m .ne (b+1)) : Stage r u m b cs 2 x
  | keep {x} (lead : r % 2 = 1) (is : x ∈ save u b) : Stage r u m b cs 3 x
  | free {x} (lead : r % 2 = 1) (is : x ∈ put m 0) : Stage r u m b cs 4 x

theorem Given.stage {r u m : Nat} {l l' : Loc} {mid : List (List (Ev Loc))} (given : Given r u m l mid) :
    ∃ b cs, (r % 2 = 0 → ∃ v, mid[0]? = some (room u b v) ∧ v.fits b 16 ∧ (b = 0 → cs = cells u ++ cells m)) ∧
      (r % 2 = 1 → mid[0]? = some (look m .ne (b+1)) ∧ cs = cells u ++ cells m) ∧
      ∀ {q st n : Nat} {mt : Meet} {w : Val} {s : State} {e : Env Nat Loc} {x : Ev Loc}, (∀ n, l' ≠ e.meet n) → l' ≠ l →
        ((syncEvs e s q false mt ++ (mid ++ [last l w]))[st]?).bind (·[n]?) = some x → l' ∈ x.fp →
        n = 0 ∧ Stage r u m b cs st x := by
  cases given with
  | @even b v _ _ _ cs lead fit whole more tail =>
    refine ⟨b,cs,fun _ => ⟨v,rfl,fit,whole⟩,fun odd => by omega,fun flat hl hx mem => ?_⟩
    rcases tail with rfl|rfl <;> rename_i st n _ _ _ _ _ <;> rcases st with _|_|_|_|_|_|_|_|_|_|_|st <;> rcases n with _|_|n <;>
      simp [syncEvs,room,Grant.take,Grant.look,put,Grant.save,done,last,meetEv] at hx <;> subst hx <;> first
        | exact ⟨rfl,.own lead (List.mem_singleton_self _)⟩
        | exact ⟨rfl,.peer lead (List.mem_singleton_self _)⟩
        | exact ⟨rfl,.take lead (List.mem_singleton_self _)⟩
        | exact ⟨rfl,.give lead (List.mem_singleton_self _)⟩
        | exact ⟨rfl,.save lead (List.mem_singleton_self _)⟩
        | exact ⟨rfl,.look lead (List.mem_singleton_self _)⟩
        | simp_all [Ev.fp]
  | @odd b _ lead =>
    refine ⟨b,cells u ++ cells m,fun even => by omega,fun _ => ⟨rfl,rfl⟩,fun flat hl hx mem => ?_⟩
    rename_i st n _ _ _ _ _
    rcases st with _|_|_|_|_|_|_|st <;> rcases n with _|_|n <;>
      simp [syncEvs,Grant.look,put,Grant.save,done,last,meetEv] at hx <;> subst hx <;> first
        | exact ⟨rfl,.ask lead (List.mem_singleton_self _)⟩
        | exact ⟨rfl,.keep lead (List.mem_singleton_self _)⟩
        | exact ⟨rfl,.free lead (List.mem_singleton_self _)⟩
        | simp_all [Ev.fp]

/-- What the step reads of a paired launch, at one thread of CTA `u`. -/
structure Paired (e : Env Nat Loc) (r u m : Nat) (p : Pair Loc) : Prop where
  word : e.alloc = some (.alloc u)
  peers : e.peers = 32
  pair : e.pair = some p
  rank : e.rank e.window = some r
  sides : ∃ f g, e.sides = some [⟨f,if r%2 = 0 then some else p.peer⟩,⟨g,if r%2 = 1 then some else p.peer⟩]
  hand : p.hand = .hand (if r%2 = 0 then u else m)
  span : e.span 0 128 512 = some (cells u)
  other : p.peer (.alloc u) = some (.alloc m)
  mirror : (cells u).mapM p.peer = some (cells m)

/-- Every record of the allocation: its offer alone, a lane's meeting, or the performing lane's grant. -/
theorem Paired.record {e : Env Nat Loc} {r u m addr : Nat} {p : Pair Loc} (h : Paired e r u m p) {s z : State}
    {out : StepOut Loc} {x n : Src Nat} (hx : s.val e x = some addr) (hn : s.val e n = some 512)
    (space : e.bytes (.sp .shared) 4 4 addr = some (bytes u 384 4)) (run : Took e s (.alloc x n) out z) :
    ((∃ i, out = ⟨[[meetEv e s (Nat.pair 512 addr) i]],[]⟩) ∧ z = {s with fault := true}) ∨
    ∃ mt mid w, (if e.leads then Given r u m (e.meet s.meets) mid else mid = []) ∧
      out = ⟨syncEvs e s (Nat.pair 512 addr) false mt ++ (mid ++ [last (e.meet s.meets) w]),[]⟩ ∧
      z = {s with meets := s.meets+1}.adv := by
  obtain ⟨⟨mt,v,b,q,w,w',pv,blk⟩,step⟩ := run
  obtain ⟨f,g,ss⟩ := h.sides
  have units : nUnits 512 = some 16 := rfl
  simp only [Instr.step,hn,units,h.word,hx,space,ss,h.pair,h.rank,h.peers,
    Option.bind_eq_bind,Option.bind_some,Option.any_some,Option.isSome_some,Bool.true_and,
    Option.toList_some,List.map_cons,List.map_nil] at step
  obtain ⟨mid,hmid,fin⟩ := tcStep_cases step
  refine (Or.symm fin).imp (fun ⟨_,eq,post⟩ => ⟨⟨_,eq⟩,by rw [post]⟩) fun ⟨_,eq,post⟩ => ⟨mt,mid,w',?_,eq,by rw [post]⟩
  cases lead : e.leads with
  | false =>
    rw [lead] at hmid
    simpa using hmid.symm
  | true =>
  rw [lead] at hmid
  simp only [ite_true] at hmid ⊢
  have hand := h.hand
  rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with even|odd
  · simp only [even,Nat.zero_ne_one,ite_true,ite_false,show (0 == 1) = false from rfl,Bool.false_eq_true,
      Option.guard_eq_some',Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,List.length_cons,
      List.length_nil,List.take_succ_cons,List.take_zero,List.all_cons,List.all_nil,Bool.and_true,
      Bool.and_eq_true] at hmid hand
    obtain ⟨_,⟨fit,_⟩,ls,hls,cs,hcs,rfl⟩ := hmid
    have second : ls = [.alloc u,.alloc m] := by simpa [h.other,eq_comm] using hls
    subst second
    rw [hand]
    refine .even even fit (fun zero => ?_) (if blk then _ else _) (by cases blk; exact .inl rfl; exact .inr rfl)
    subst zero
    have span : e.span (unitCols*0) tmemLanes (unitCols*16) = some (cells u) := h.span
    have self : (cells u).mapM (some : Loc → Option Loc) = some (cells u) := mapM_some_self _
    simp only [span,Option.bind_some,List.mapM_cons,List.mapM_nil,self,h.mirror,Option.bind_eq_bind,
      Option.pure_def,Option.some.injEq] at hcs
    rw [← hcs]
    simp
  simp only [odd,show (1 == 1) = true from rfl,ite_true,Nat.one_ne_zero,ite_false,Option.pure_def,Option.some.injEq] at hmid hand
  rw [← hmid,hand]
  exact .odd odd

include h

omit h in
theorem pair : (Eₜ).pair = some (pairOf ℓ.clusters U) :=
  Exist.Cluster.paired_env layout.paired

theorem peer : peerCta ℓ.clusters U = some (mate ℓ U) := by
  have hr := h.rank_lt U
  have lt : R ^^^ 1 < 4 := Nat.xor_lt_two_pow (show R < 2^2 from hr) (by decide)
  exact ite_eq_left (show R ^^^ 1 < PTX.vol ℓ.cluster by rw [h.cluster]; exact lt)

theorem handAt : (pairOf ℓ.clusters U).hand = .hand (if R%2 = 0 then U else mate ℓ U) := by
  have hr := h.rank_lt U
  change Loc.hand (ℓ.clusters.cta U (R - R%2)) = _
  congr 1
  split
  · rename_i e
    rw [e,Nat.sub_zero]
    exact Clusters.cta_rank h.admits.tiles t.1.isLt t.1.isLt rfl
  rename_i e
  unfold mate
  congr 1
  have : R = 1 ∨ R = 3 := by omega
  rcases this with e|e <;> rw [e] <;> rfl

theorem sides : ∃ f g, (Eₜ).sides = some [⟨f,if R%2 = 0 then some else (pairOf ℓ.clusters U).peer⟩,
    ⟨g,if R%2 = 1 then some else (pairOf ℓ.clusters U).peer⟩] := by
  have rank : (Eₜ).rank (Eₜ).window = some R :=
    windowRank h.admits.tiles (by rw [h.cluster]; decide) _ _
  refine ⟨fun a => ((Eₜ).mapa a (route true R 0)).map (.cluster,·),
    fun a => ((Eₜ).mapa a (route true R 1)).map (.cluster,·),?_⟩
  simp only [Env.sides,pair,rank,Option.bind_eq_bind,Option.bind_some,List.map_cons,List.map_nil,Option.pure_def]
  rcases (show R%2 = 0 ∨ R%2 = 1 by omega) with e|e <;> rw [e] <;> rfl

omit h in
theorem mapped {A B : Type} {f : A → Option B} {g : A → B} : ∀ xs : List A, (∀ x ∈ xs, f x = some (g x)) →
    xs.mapM f = some (xs.map g)
  | [], _ => rfl
  | x::xs, hx => by
    simp [List.mapM_cons,hx x List.mem_cons_self,mapped xs fun y hy => hx y (List.mem_cons_of_mem _ hy)]

theorem mirrored : (cells U).mapM (pairOf ℓ.clusters U).peer = some (cells (mate ℓ U)) := by
  have p := peer h (t := t)
  rw [show cells (mate ℓ U) = (cells U).map fun | .cell _ r k => .cell (mate ℓ U) r k | l => l by
    simp [cells,rectangle,List.map_flatMap,Function.comp_def]]
  refine mapped _ fun l hl => ?_
  obtain ⟨r,_,k,_,rfl⟩ := mem_rectangle.mp hl
  simp [pairOf,p]

theorem paired : Paired Eₜ R U (mate ℓ U) (pairOf ℓ.clusters U) where
  word := rfl
  peers := Warp.peers (by rw [Scheduler.threads h]) t
  pair := pair
  rank := windowRank h.admits.tiles (by rw [h.cluster]; decide) _ _
  sides := sides h
  hand := handAt h
  span := locate_span ℓ program t.1 t.2 le_rfl le_rfl
  other := by simp [pairOf,peer h (t := t)]
  mirror := mirrored h

include h in
/-- The two CTAs of a pair name each other. -/
theorem mate_spec {u : Nat} (hu : u < ℓ.nctas) : mate ℓ u < ℓ.nctas ∧ ℓ.clusters.rank (mate ℓ u) = ℓ.clusters.rank u ^^^ 1 ∧
    mate ℓ (mate ℓ u) = u ∧ ℓ.clusters.rank (mate ℓ u) % 2 = 1 - ℓ.clusters.rank u % 2 := by
  have hr := h.rank_lt u
  have lt : ℓ.clusters.rank u ^^^ 1 < 4 := Nat.xor_lt_two_pow (show _ < 2^2 from hr) (by decide)
  obtain ⟨small,rank,same⟩ := h.member hu lt
  have back : ℓ.clusters.rank u ^^^ 1 ^^^ 1 = ℓ.clusters.rank u := by rw [Nat.xor_assoc]; simp
  refine ⟨small,rank,?_,?_⟩
  · unfold mate at *
    rw [rank,back]
    exact Clusters.cta_rank h.admits.tiles small hu same.symm
  rw [mate,rank]
  have : ∀ r < 4, (r ^^^ 1) % 2 = 1 - r % 2 := by decide
  exact this _ hr

theorem space : (Eₜ).bytes (.sp .shared) 4 4 (base R 384) = some (bytes U 384 4) :=
  h.region layout .here (by decide) (by decide) (by decide)

end Lachesis.Gemm.Grant
