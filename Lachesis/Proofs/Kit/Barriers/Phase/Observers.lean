import Proofs.Kit.Barriers.Phase.Opening

/-! # The unique lane of each initialized offset -/

namespace Lachesis.Flow.Barriers.Prepared

open Exec.Protocol

private theorem inside {n b x y : Nat} {f : Nat → List Nat} (h : ((List.range n).flatMap f).Nodup)
    (hx : x < n) (hy : y < n) (bx : b ∈ f x) (by' : b ∈ f y) : x = y := by
  have apart {i j} (hi : i < n) (hj : j < n) (lt : i < j) : List.Disjoint (f i) (f j) := by
    have apart := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp h).2 i j (by simpa) (by simpa) lt
    rw [List.getElem_range,List.getElem_range] at apart
    exact apart
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (List.disjoint_left.mp (apart hx hy lt) bx by').elim
  · exact eq
  exact (List.disjoint_left.mp (apart hy hx gt) by' bx).elim

variable {Q R : Type} {c : Crew Q} {q : Q} {a : Schedule R LocalWord Nat} {w : LocalWord} {m b n : Nat}
  (h : Prepared c q a w m) {win : Nat → Nat} (hw : ∀ r, r < c.roles → win r < c.size r)

include h hw

theorem owner (mem : b ∈ (c.roots q (opening a).1).map Prod.fst) :
    ∃ r i n, r < c.roles ∧ i < c.size r ∧
      .init b n ∈ ((c.lane r i (i == win r)).first a q).2.2 ∧
      b % 8 = 0 ∧ (a.mode (.mb b)).state 0 ∅ = .mbar (.fresh n) := by
  obtain ⟨⟨o,n⟩,inRoots,rfl⟩ := List.mem_map.mp mem
  obtain ⟨r,hr,here⟩ := List.mem_flatMap.mp inRoots
  have hr' := List.mem_range.mp hr
  rw [← h.same r hr' _ (hw _ hr')] at here
  obtain ⟨i,hi,owns⟩ := List.mem_flatMap.mp here
  exact ⟨r,i,n,hr',List.mem_range.mp hi,mem_seeds.mp owns,h.mode o n inRoots⟩

private theorem all :
    ((List.range c.roles).flatMap (fun r => (c.inits q (opening a).1 r (win r)).map Prod.fst)).Nodup := by
  have u := h.unique
  rw [Crew.roots,List.map_flatMap] at u
  rw [show (List.range c.roles).flatMap (fun r => (c.inits q (opening a).1 r (win r)).map Prod.fst) =
      (List.range c.roles).flatMap (fun r => (c.inits q (opening a).1 r 0).map Prod.fst) from ?_]
  · exact u
  apply List.flatMap_congr
  intro r hr
  rw [h.same _ (List.mem_range.mp hr) _ (hw _ (List.mem_range.mp hr))]

theorem lane {r i s j n' : Nat} (hr : r < c.roles) (hi : i < c.size r)
    (hs : s < c.roles) (hj : j < c.size s)
    (first : .init b n ∈ ((c.lane r i (i == win r)).first a q).2.2)
    (second : .init b n' ∈ ((c.lane s j (j == win s)).first a q).2.2) :
    r = s ∧ i = j := by
  have atRole {t k v} (hk : k < c.size t)
      (init : .init b v ∈ ((c.lane t k (k == win t)).first a q).2.2) :
      b ∈ (c.inits q (opening a).1 t (win t)).map Prod.fst :=
    List.mem_map.mpr ⟨(b,v),List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,mem_seeds.mpr init⟩,rfl⟩
  obtain rfl := inside (h.all hw) hr hs (atRole hi first) (atRole hj second)
  have unique := (List.nodup_flatMap.mp (h.all hw)).1 r (List.mem_range.mpr hr)
  rw [Crew.inits,Crew.members,List.map_flatMap] at unique
  exact ⟨rfl,inside unique (b := b) hi hj (List.mem_map.mpr ⟨(b,n),mem_seeds.mpr first,rfl⟩)
    (List.mem_map.mpr ⟨(b,n'),mem_seeds.mpr second,rfl⟩)⟩

theorem once {r i} (hr : r < c.roles) (hi : i < c.size r) :
    ((seeds ((c.lane r i (i == win r)).first a q).2.2).map Prod.fst).Nodup := by
  have unique := (List.nodup_flatMap.mp (h.all hw)).1 r (List.mem_range.mpr hr)
  rw [Crew.inits,Crew.members,List.map_flatMap] at unique
  exact (List.nodup_flatMap.mp unique).1 i (List.mem_range.mpr hi)

end Lachesis.Flow.Barriers.Prepared

/-!
## From an opening edge to the earlier record of an initializer

The execution can have any prefix of the predicted observations.
Before a given post it has executed all preceding initializations.
The suffix of the stream may be arbitrarily long, but it cannot add
an initialization.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Prog

variable {keep : LocalWord → Bool} {header tail : List Pulse}

private theorem kept (ps : List Pulse) : seeds (ps.filter (selected keep)) = seeds ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.filter_cons]
    split
    · unfold seeds at ih ⊢
      rw [List.filterMap_cons,List.filterMap_cons,ih]
    rename_i drop
    cases p <;> simp [selected,seeds] at drop ih ⊢ <;> exact ih

private theorem later (ps : List Pulse) : seeds (signals ps) = [] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp [signals,seeds] at ih ⊢ <;> exact ih

private theorem earlier {xs pre : List Pulse} {y : Pulse}
    (h : pre <+: xs ++ y :: tail) (lt : (signals xs).length < (signals pre).length) :
    y ∈ pre := by
  induction xs generalizing pre with
  | nil =>
    cases pre with
    | nil => simp [signals] at lt
    | cons z zs => obtain ⟨_,eq⟩ := h; cases eq; simp
  | cons x xs ih =>
    cases pre with
    | nil => simp [signals] at lt
    | cons z zs =>
      obtain ⟨u,eq⟩ := h
      obtain ⟨rfl,rest⟩ := List.cons.inj eq
      apply List.mem_cons_of_mem
      refine ih ⟨u,rest⟩ ?_
      unfold signals at *
      rw [List.filter_cons,List.filter_cons] at lt
      split at lt <;> simpa using lt

namespace Report

variable {Th L : Type} {f : Report Th L} {t : Th} {b v m n : Nat}

/-- The observation property on this thread's real report. -/
def Starts (f : Report Th L) (t : Th) (keep : LocalWord → Bool) (header : List Pulse) :=
  ∃ tail, signals tail = tail ∧ (f.raw t).filter (selected keep) <+: header ++ tail

theorem Starts.seed_prefix (start : f.Starts t keep header) :
    seeds (f.raw t) <+: seeds header := by
  obtain ⟨ps,h,more,eq⟩ := start
  have empty : seeds ps = [] := h ▸ later ps
  have he := congrArg seeds eq
  have append (x y) : seeds (x ++ y) = seeds x ++ seeds y := List.filterMap_append
  rw [append,kept,append,empty,List.append_nil] at he
  exact ⟨_,he⟩

theorem Starts.has (start : f.Starts t keep header)
    (lt : n < f.limit t) (init : .init b v ∈ f.pulses t n) : .init b v ∈ header := by
  apply mem_seeds.mp
  apply start.seed_prefix.subset
  exact mem_seeds.mpr (List.mem_flatMap.mpr ⟨n,by simpa [List.mem_range'] using lt,init⟩)

private theorem split_rows {n k : Nat} (lt : n < k) :
    List.range' 0 k = List.range' 0 (n+1) ++ List.range' (n+1) (k-(n+1)) := by
  conv => lhs; rw [← Nat.add_sub_of_le (show n+1 ≤ k from lt),← List.range'_append]
  simp

private theorem rows (lt : n < f.limit t) :
    f.raw t = (List.range' 0 (n+1)).flatMap (f.pulses t) ++
      (List.range' (n+1) (f.limit t-(n+1))).flatMap (f.pulses t) := by
  rw [raw,split_rows lt,List.flatMap_append]

theorem Starts.once (start : f.Starts t keep header)
    (unique : ((seeds header).map Prod.fst).Nodup) {u}
    (hn : n < f.limit t) (hm : m < f.limit t)
    (first : .init b v ∈ f.pulses t n) (next : .init b u ∈ f.pulses t m) :
    n = m := by
  have sub := start.seed_prefix
  obtain ⟨rest,he⟩ := sub
  rw [← he,List.map_append,List.nodup_append] at unique
  have nd := unique.1
  suffices no : ∀ {n m v u}, n < m → m < f.limit t →
      .init b v ∈ f.pulses t n → .init b u ∈ f.pulses t m → False by
    rcases Nat.lt_trichotomy n m with lt|eq|gt
    · exact (no lt hm first next).elim
    · exact eq
    exact (no gt hn next first).elim
  intro x y r s lt bound one two
  rw [rows (lt.trans bound),seeds,List.filterMap_append,List.map_append,List.nodup_append] at nd
  refine nd.2.2 b ?_ b ?_ rfl
  · exact List.mem_map.mpr ⟨(b,r),mem_seeds.mpr (List.mem_flatMap.mpr ⟨x,by simp [List.mem_range'],one⟩),rfl⟩
  exact List.mem_map.mpr ⟨(b,s),mem_seeds.mpr (List.mem_flatMap.mpr
    ⟨y,List.mem_range'.mpr ⟨y-(x+1),by omega,by omega⟩,two⟩),rfl⟩

private theorem observed (xs : List Nat) (g : Nat → List Pulse) (keep : LocalWord → Bool) :
    (((xs.flatMap fun i => (signals (g i)).map (i,·)).filter
       (selected keep ∘ Prod.snd)).map Prod.snd) =
      signals ((xs.flatMap g).filter (selected keep)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filter_append,List.map_append,ih,List.flatMap_cons,List.filter_append]
    simp [signals,List.filter_map,List.map_map,List.filter_filter,Bool.and_comm,Function.comp_def]

private theorem prefix_mark {k : Nat} {p}
    (mark : ((f.marks t).filter (selected keep ∘ Prod.snd))[k]? = some (n,p)) :
    k < (signals (((List.range' 0 (n+1)).flatMap (f.pulses t)).filter (selected keep))).length := by
  have lt := (mem.mp (List.mem_filter.mp (List.mem_of_getElem? mark)).1).1
  rw [← observed,List.length_map]
  rw [marks,split_rows lt,List.flatMap_append,List.filter_append] at mark
  by_contra! hn
  rw [List.getElem?_append_right hn] at mark
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_of_getElem? mark)).1
  obtain ⟨_,_,eq⟩ := List.mem_map.mp h
  obtain ⟨eq,_⟩ := Prod.mk.inj eq
  subst j
  obtain ⟨_,_,eq⟩ := List.mem_range'.mp hj
  omega

theorem Starts.present (start : f.Starts t keep header)
    {xs ys p k} (mark : ((f.marks t).filter (selected keep ∘ Prod.snd))[k]? = some (n,p))
    (eq : header = xs ++ .init b v :: ys) (before : (signals xs).length ≤ k) :
    ∃ j, j ≤ n ∧ .init b v ∈ f.pulses t j := by
  obtain ⟨tail,_,rest,cover⟩ := start
  have lt := (mem.mp (List.mem_filter.mp (List.mem_of_getElem? mark)).1).1
  rw [rows lt,List.filter_append,List.append_assoc,eq,List.append_assoc,List.cons_append] at cover
  have present := earlier ⟨_,cover⟩ (before.trans_lt (prefix_mark mark))
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp (List.mem_filter.mp present).1
  exact ⟨j,by simpa [List.mem_range'] using hj,h⟩

end Report

end Lachesis.Flow.Barriers

/-!
## Actual initialization records, including on a restriction

A present arrival of the publishing meeting requires the earlier
initialization on the issuing lane. Its position supplies an actual
event and hence program order, even if the lane has not returned
from its own barrier.
-/

namespace Lachesis.Flow.Barriers.Report

open Exec.Protocol Prog

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {G : Exec (ids Th Cta Clu L) E} {runs : Th → List (StepOut L)}
  {f : Report Th L} {t : Th} {n b v : Nat} {name : E → Name Th L} {z a y : E}
  {keep : LocalWord → Bool} {header : List Pulse}

def Root (f : Report Th L) (G : Exec (ids Th Cta Clu L) E) (t : Th) (b : Nat) (z : E) :=
  ∃ n, n < f.limit t ∧ ∃ c : MbCount, .init b c.val ∈ f.pulses t n ∧
    G.ev z = .own t (t,n) 0 (.acc ⟨f.atWord t (.mb b),.fresh c⟩)

variable (hf : f.Valid runs name G)

include hf

theorem at_init (lt : n < f.limit t) (present : .init b v ∈ f.pulses t n) :
    ∃ c : MbCount, c.val = v ∧
      (runs t)[n]? = some ⟨[[.acc ⟨f.atWord t (.mb b),.fresh c⟩]],[]⟩ := by
  have hr := List.getElem?_eq_getElem (lt.trans_le (hf.bound t))
  obtain ⟨c,he,eq⟩ := (hf.emits _ _ _ hr lt).initializes _ _ present
  exact ⟨c,he,hr.trans (congrArg some eq)⟩

theorem Starts.publish (start : f.Starts t keep header)
    (B : Exec.Protocol.Prefix P runs G)
    {k w u xs ys} (mark : ((f.marks t).filter (selected keep ∘ Prod.snd))[k]? =
      some (n,.post w u))
    (eq : header = xs ++ .init b v :: ys) (before : (signals xs).length ≤ k)
    (src : Chart.Source G t n a) (th : G.IsThread a)
    (obj : G.obj a) (read : G.Reads a) (plain : G.tcgen05 a = false) (sync : G.Sync a y)
    (hy : ¬G.IsRestrictedFence y) :
    ∃ z, f.Root G t b z ∧ G.wv z = .mbar (.fresh v) ∧ G.BasePath z y := by
  obtain ⟨i,le,init⟩ := start.present mark eq before
  have mem := (List.mem_filter.mp (List.mem_of_getElem? mark)).1
  have lt := le.trans_lt (Report.mem.mp mem).1
  obtain ⟨c,rfl,hr⟩ := at_init hf lt init
  have prior : i < n := le.lt_of_ne (by
    rintro rfl
    have sent := (hf.emits _ _ _ hr lt).sends _ _ (List.mem_filter.mp (Report.mem.mp mem).2).1
    generalize f.entry t i = e at sent
    cases sent with
    | @own k j _ _ _ h _ => cases k <;> cases j <;> simp at h
    | signal _ h => simp at h)
  obtain ⟨d,r,p,hd,path⟩ := src
  have same : a = d := by
    rcases path with h | h
    · exact h
    obtain ⟨_,_,_,_,he⟩ := th
    simp [Exec.issueOf,he] at h
  subst d
  cases p with
  | acc ac =>
    have fresh : ownAt runs t i 0 0 = some (.acc ⟨f.atWord t (.mb b),.fresh c⟩) := by
      rw [ownAt,hr]; rfl
    obtain ⟨z,hz⟩ := B.earlier hd obj read (.inl prior) fresh
    exact ⟨z,⟨_,lt,c,init,hz⟩,by simp [Exec.wv,Exec.acc?,hz],
      (B.events.access_order hz hd (.inl prior) ((by simp [Exec.tcgen05,hz] : G.tcgen05 z = false).trans plain.symm)).base.trans (sync.base (by simp [Exec.IsRestrictedFence,hd]) hy)⟩
  | _ => simp [Exec.Reads,Exec.acc?,hd] at read

variable (inj : Function.Injective name)
  (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name))

include hn

theorem Valid.root (full : f.limit t = (runs t).length) {r k fp c}
    (he : G.ev z = .own t r k (.acc ⟨fp,.fresh c⟩)) :
    ∃ b, fp = f.atWord t (.mb b) ∧ f.Root G t b z := by
  obtain ⟨i,j,rfl,_,ho⟩ := own_name hn he
  obtain ⟨u,hr,h⟩ := Option.bind_eq_some_iff.mp ho
  have lt : i < f.limit t := by rw [full]; exact (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨b,p⟩ := (hf.emits _ _ _ hr lt).fresh h
  obtain ⟨c',eq,hit⟩ := at_init hf lt p
  obtain rfl := Subtype.ext eq
  rw [hit] at hr
  cases hr
  cases k <;> cases j <;> simp at h
  subst fp
  exact ⟨b,rfl,i,lt,c',p,he⟩

include inj in
theorem Root.unique (start : f.Starts t keep header) (unique : ((seeds header).map Prod.fst).Nodup)
    (one : f.Root G t b z) (two : f.Root G t b a) : z = a := by
  have tag {e n} {c : MbCount} (lt : n < f.limit t) (p : .init b c.val ∈ f.pulses t n)
      (he : G.ev e = .own t (t,n) 0 (.acc ⟨f.atWord t (.mb b),.fresh c⟩)) :
      name e = .own t n 0 0 := by
    obtain ⟨i,j,eq,ha,ho⟩ := own_name hn he
    cases eq
    obtain ⟨_,_,hr⟩ := at_init hf lt p
    cases j <;> simp [ownAt,hr] at ho
    exact ha
  obtain ⟨i,hi,c,pi,ei⟩ := one
  obtain ⟨j,hj,d,pj,ej⟩ := two
  obtain rfl := start.once unique hi hj pi pj
  exact inj ((tag hi pi ei).trans (tag hj pj ej).symm)

end Lachesis.Flow.Barriers.Report
