import Proofs.Kit.Realizable.Front.LayoutFacts
import Proofs.Kit.Realizable.Front.PollCode
import Proofs.Exist.Fit

/-!
# Addresses in a cluster

A shared byte carries its CTA. Its rank tells us the part of the
shared window to restore when recovering the address. This works
both in the CTA that owns the byte and in one accessing it remotely.
The generic spelling adds the base of the shared window as well.
-/

namespace Lachesis.Exist.Cluster

open Front Realizable
open Realizable.Layout (Placed varInfo skip_if pure_ok bind_ok)

variable {ℓ : KLaunch} {d : KDecoded} {c t n al : Nat} {w : Win} {l : Loc}

private theorem peers {ss : List Stmt} (h : kernelGroup ss = .ok true) : needsPeers ss := by
  unfold kernelGroup at h
  have h := skip_if h (fun e => by cases e)
  have he := beq_iff_eq.mp (pure_ok.mp h)
  have m := he.symm ▸ List.mem_singleton_self "cta_group::2"
  obtain ⟨s,hs,hg⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp m)
  split at hg
  · exact List.any_eq_true.mpr ⟨s,hs,beq_iff_eq.mpr hg⟩
  · cases hg

/-- **What a decode gives of a kernel**: its variables are laid out, a paired one needs peers (its `tcgen05` statements name
`.cta_group::2`), and each line is one that the reader makes. -/
structure Read (d : KDecoded) : Prop where
  source : Layout.Source d.V
  needs : d.paired → d.peers = true
  body : ∀ p ∈ d.body, Reader.Checked p.2

open private code_ok from Proofs.Kit.Realizable.Front.PollCode in
set_option maxHeartbeats 500000 in
/-- A decode gives it, in a program of several launches (`dependent`) or of one (as `Layout.inputs` and
`Reader.decoded_body`, which are of one). -/
theorem Read.of_text {text : String} {several : Bool} (hd : decodeKernelText text (dependent := several) = .ok d) : Read d := by
  unfold decodeKernelText at hd
  split at hd
  swap
  · cases hd
  rename_i ts hts
  split at hd
  swap
  · cases hd
  obtain ⟨rest,htargets,hd⟩ := bind_ok.mp hd
  obtain ⟨tops,htops,hd⟩ := bind_ok.mp hd
  have hd := skip_if hd (fun e => by cases e)
  generalize he : (tops.filterMap fun
      | .entry nm ps dirs body => if (none : Option String).all (· == nm) then some (nm,ps,dirs,body) else none
      | _ => none) = es at hd
  rcases es with _ | ⟨⟨nm,ps,dirs,body⟩,_|⟨_,_⟩⟩
  · cases hd
  swap
  · cases hd
  obtain ⟨_,heq,hd⟩ := bind_ok.mp hd
  obtain rfl := pure_ok.mp heq
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  obtain ⟨_,hg,hd⟩ := bind_ok.mp hd
  extract_lets _ _ at hd
  repeat have hd := skip_if hd (fun e => by cases e)
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  obtain ⟨named,-,hd⟩ := bind_ok.mp hd
  obtain ⟨V,hV,hd⟩ := bind_ok.mp hd
  obtain ⟨⟨⟨b,n,k,f⟩,s⟩,hb,hd⟩ := bind_ok.mp hd
  obtain ⟨⟨code,ys⟩,hc,hd⟩ := bind_ok.mp hd
  obtain rfl := pure_ok.mp hd
  exact ⟨⟨_,_,hV⟩,fun hp => by dsimp only at hp; subst hp; exact peers hg,code_ok (Reader.body_ok hb) hc⟩

/-- A satisfying launch supplies tiling. The decoder lays out the
variables. The bound on tensor map elements is used only for copies. -/
structure Frame (ℓ : KLaunch) (d : KDecoded) : Prop extends Placed (d.vars ℓ.dyn) where
  tiles : (ℓ.clusters).Tiles
  pairs : d.paired → Even (PTX.vol ℓ.cluster)
  elements : Elements ℓ
  start : ∀ v ∈ (d.vars ℓ.dyn).vars, v.space = .shared → sharedBase ≤ v.base

private theorem original {v : Var} (hv : v ∈ (d.vars n).vars) :
    ∃ q ∈ d.V.vars, v.name = q.name ∧ v.space = q.space ∧ v.base = q.base ∧ v.align = q.align := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  refine ⟨q,hq,?_⟩
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem dynamic {d : KDecoded} (h : Placed d.V) (n : Nat) : Placed (d.vars n) := by
  constructor
  · intro v hv u hu he hs
    obtain ⟨q,hq,h1,h2,h3,_⟩ := original hv
    obtain ⟨r,hr,g1,g2,g3,_⟩ := original hu
    rw [h3,g3]
    exact h.base _ hq _ hr (h1.symm.trans (he.trans g1)) (h2.symm.trans (hs.trans g2))
  · intro v hv k hk ha
    obtain ⟨q,hq,_,_,he,ha'⟩ := original hv
    rw [he]
    exact h.aligned _ hq _ hk (ha' ▸ ha)

theorem frame (read : Read d) (tiles : (ℓ.clusters).Tiles)
    (pairs : d.peers = true → Even (PTX.vol ℓ.cluster)) (hm : Elements ℓ) : Frame ℓ d := by
  have source := read.source
  refine ⟨dynamic (Layout.source_placed source) _,tiles,fun hp => pairs (read.needs hp),hm,?_⟩
  intro v hv hs
  obtain ⟨q,hq,_,space,base,_⟩ := original hv
  rw [base]
  exact ((Layout.fine source.choose_spec.choose_spec).shared _ hq (space.symm.trans hs)).1

/-- A cluster address names no byte in the reserved beginning of any CTA's window. -/
theorem Frame.lower (geo : Frame ℓ d) (h : (ℓ.env d c t).locate .cluster 1 n = some l) :
    sharedBase ≤ n % PTX.ctaSharedWindow := by
  change ℓ.locate d c t .cluster 1 n = some l at h
  simp only [KLaunch.locate,Vars.locateIn] at h
  split at h
  · obtain ⟨v,hv,hs,_,_,_,he,_⟩ := varInfo h
    rw [he]
    exact (geo.start _ hv hs).trans (Nat.le_add_right _ _)
  · cases h

/-- A generic address of a named byte distinguishes the three cases
by its instance. Parameters have no generic address. -/
private def source (w : Win) (p : Option (Nat × Option Nat)) : Space :=
  match w, p with
  | .sp s, _ => s
  | .cluster, _ => .shared
  | .generic, none => .global
  | .generic, some (_,none) => .shared
  | .generic, some (_,some _) => .local

private def offset (K : Clusters) (w : Win) : Option (Nat × Option Nat) → Nat
  | none => 0
  | some (u,none) => K.rank u * PTX.ctaSharedWindow + if w = .generic then sharedGeneric else 0
  | some (_,some _) => if w = .generic then localGeneric else 0

/-- Which CTA a shared address selects. -/
private def selects (K : Clusters) (c : Nat) (w : Win) (u : Nat) : Prop :=
  (w = .sp .shared ∧ c = u) ∨
    ((w = .cluster ∨ w = .generic) ∧ K.cta c (K.rank u) = u)

private def Named (ℓ : KLaunch) (d : KDecoded) (c : Nat) (w : Win) (al n : Nat) (l : Loc) : Prop :=
  ∃ v ∈ (d.vars ℓ.dyn).vars, ∃ p i, l = .byte v.name p i ∧ v.space = source w p ∧
    v.align % al = 0 ∧ i % al = 0 ∧ n = v.base + i + offset (ℓ.clusters) w p ∧
    ∀ u, p = some (u,none) → selects (ℓ.clusters) c w u

private theorem shared {m u : Nat} (sel : selects (ℓ.clusters) c w u)
    (hn : n = m + offset (ℓ.clusters) w (some (u,none)))
    (h : (d.vars ℓ.dyn).locate u t .shared al m = some l) : Named ℓ d c w al n l := by
  obtain ⟨v,hv,hs,ha,i,hi,he,hl⟩ := varInfo h
  refine ⟨v,hv,some (u,none),i,by simpa [hs] using hl,?_,ha,hi,by rw [hn,he],?_⟩
  · rcases sel with ⟨rfl,_⟩ | ⟨rfl|rfl,_⟩ <;> exact hs
  · rintro _ h
    cases h
    exact sel

private theorem remote (tiles : (ℓ.clusters).Tiles) (valid : c < ℓ.nctas) {q : Nat}
    (hw : w = .cluster ∨ w = .generic)
    (hq : q / PTX.ctaSharedWindow < PTX.vol ℓ.cluster)
    (he : n = q + if w = .generic then sharedGeneric else 0)
    (h : (d.vars ℓ.dyn).locate ((ℓ.clusters).cta c (q / PTX.ctaSharedWindow)) t
      .shared al (q % PTX.ctaSharedWindow) = some l) : Named ℓ d c w al n l := by
  have hr := (Clusters.cta_spec tiles valid hq).2.1
  refine shared (.inr ⟨hw,by rw [hr]⟩) ?_ h
  rw [offset,hr,he,← Nat.add_assoc,Nat.mul_comm (q / _),Nat.mod_add_div]

private theorem localVar {s : Space} {m : Nat}
    (win : (w = .sp s ∧ s ≠ .shared) ∨ w = .generic ∧ (s = .global ∨ s = .local))
    (hn : n = m + if w = .generic ∧ s = .local then localGeneric else 0)
    (h : (d.vars ℓ.dyn).locate c t s al m = some l) :
    Named ℓ d c w al n l := by
  obtain ⟨v,hv,hs,ha,i,hi,he,hl⟩ := varInfo h
  rw [hs] at hl
  rcases win with ⟨rfl,no⟩|⟨rfl,h|h⟩
  · cases s <;> try contradiction
    all_goals
      refine ⟨v,hv,_,i,hl,hs,ha,hi,?_,by intro u h; cases h⟩
      simpa [offset,he] using hn
  · rw [h] at hs hl hn
    exact ⟨v,hv,_,i,hl,hs,ha,hi,by simpa [offset,he] using hn,by intro u h; cases h⟩
  · rw [h] at hs hl hn
    exact ⟨v,hv,_,i,hl,hs,ha,hi,by simpa [offset,he] using hn,by intro u h; cases h⟩

private theorem lookup (tiles : (ℓ.clusters).Tiles) (valid : c < ℓ.nctas)
    (h : (ℓ.env d c t).locate w al n = some l) :
    (w = .sp .tmem ∧ l = .cell c (n / 65536) (n % 65536)) ∨
    ℓ.allocLoc al n = some l ∨ Named ℓ d c w al n l := by
  change ℓ.locate d c t w al n = some l at h
  cases w with
  | generic =>
    right
    simp only [KLaunch.locate] at h
    split at h
    · rename_i z hz
      obtain rfl := Option.some.inj h
      right
      rw [Vars.locateIn_generic] at hz
      split at hz
      · rename_i hn
        have bound := (Nat.div_lt_iff_lt_mul (show 0 < PTX.ctaSharedWindow by decide)).mpr hn.2
        exact remote tiles valid (.inr rfl) bound (by simp; omega) hz
      split at hz
      · rename_i hn
        exact localVar (.inr ⟨rfl,.inr rfl⟩) (by simp; omega) hz
      · exact localVar (.inr ⟨rfl,.inl rfl⟩) (by simp) hz
    · exact .inl h
  | cluster =>
    simp only [KLaunch.locate,Vars.locateIn] at h
    split at h
    · exact .inr (.inr (remote tiles valid (.inl rfl) (by assumption) (by simp) h))
    · cases h
  | sp sp =>
    cases sp with
    | tmem =>
      simp only [KLaunch.locate,Vars.locateIn] at h
      split at h
      · exact .inl ⟨rfl,(Option.some.inj h).symm⟩
      · cases h
    | shared =>
      simp only [KLaunch.locate,Vars.locateIn] at h
      split at h
      · rename_i hr
        apply Or.inr
        apply Or.inr
        apply shared (.inl ⟨rfl,rfl⟩) _ h
        rw [offset,← hr]
        simp [Nat.mul_comm (n / _),Nat.mod_add_div]
      · cases h
    | global =>
      simp only [KLaunch.locate,Vars.locateIn] at h
      split at h
      · rename_i z hz
        obtain rfl := Option.some.inj h
        exact .inr (.inr (localVar (.inl ⟨rfl,by decide⟩) (by simp) hz))
      · exact .inr (.inl h)
    | param | «local» | res =>
      simp only [KLaunch.locate,Vars.locateIn] at h
      exact .inr (.inr (localVar (.inl ⟨rfl,by decide⟩) (by simp) h))

variable (geo : Frame ℓ d) (valid : c < ℓ.nctas)

include geo valid in
theorem Frame.injective {m : Nat} (h : (ℓ.env d c t).locate w 1 n = some l)
    (h' : (ℓ.env d c t).locate w 1 m = some l) : n = m := by
  rcases lookup geo.tiles valid h with ⟨_,rfl⟩|hn|⟨v,hv,p,i,rfl,sp,_,_,hn,_⟩ <;>
    rcases lookup geo.tiles valid h' with ⟨_,he⟩|hm|⟨u,hu,q,j,he,sq,_,_,hm,_⟩
  · have := Loc.cell.inj he
    omega
  · obtain ⟨_,_,_,_,_,he⟩ := allocLoc_byte hm
    cases he
  · cases he
  · obtain ⟨_,_,_,_,_,h⟩ := allocLoc_byte hn
    cases h.symm.trans he
  · exact allocLoc_inj hn hm
  · obtain ⟨_,_,_,_,_,h⟩ := allocLoc_byte hn
    cases h.symm.trans he
  · cases he
  · obtain ⟨_,_,_,_,_,he⟩ := allocLoc_byte hm
    cases he
  · obtain ⟨name,rfl,rfl⟩ := Loc.byte.inj he
    rw [geo.base _ hv _ hu name (sp.trans sq.symm)] at hn
    exact hn.trans hm.symm

include geo valid in
private theorem aligned {k : Nat} (hk : k = 4 ∨ k = 8) (hw : w ≠ .sp .tmem)
    (h : (ℓ.env d c t).locate w k n = some l) : n % k = 0 := by
  rcases lookup geo.tiles valid h with ⟨he,_⟩|ha|⟨v,hv,p,i,_,_,ha,hi,he,_⟩
  · exact (hw he).elim
  · unfold KLaunch.allocLoc at ha
    split at ha
    · assumption
    · cases ha
  · have hb := geo.aligned _ hv _ hk ha
    rw [he]
    rcases p with _|⟨u,_|v⟩ <;> rw [offset] <;>
      (try split_ifs) <;> rcases hk with rfl|rfl <;>
      (try simp only [localGeneric,sharedGeneric,PTX.ctaSharedWindow,Nat.reducePow] at *) <;> omega

private theorem atHome (h : (ℓ.env d c t).locate (.sp .shared) 1 n = some l) :
    n / PTX.ctaSharedWindow = (ℓ.clusters).rank c ∧
    (d.vars ℓ.dyn).locate c t .shared 1 (n % PTX.ctaSharedWindow) = some l := by
  simp only [KLaunch.env,threadEnv,KLaunch.locate,Vars.locateIn] at h
  split at h
  · exact ⟨by assumption,h⟩
  · cases h

variable {k m c' t' : Nat} {ls us : List Loc}

include geo in
private theorem sameByte (hs : (ℓ.env d c t).locate (.sp .shared) 1 n = some l)
    (sel : selects (ℓ.clusters) c' w c) :
    (ℓ.env d c' t').locate w 1 ((if w = .generic then sharedGeneric else 0) + n) = some l := by
  obtain ⟨hr,hv⟩ := atHome hs
  rw [Vars.locate_shared_tid _ c t t'] at hv
  have size := Clusters.rank_lt geo.tiles c
  have hn : n < PTX.vol (ℓ.clusters).shape * PTX.ctaSharedWindow :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < PTX.ctaSharedWindow)).mp (by rw [hr]; exact size)
  simp only [KLaunch.clusters,PTX.vol] at size hn
  rcases sel with ⟨rfl,rfl⟩|⟨rfl|rfl,hs⟩
  · exact (by simpa [KLaunch.env,threadEnv,KLaunch.locate,Vars.locateIn,hr] using hv)
  · simp [KLaunch.env,threadEnv,KLaunch.locate,Vars.locateIn,hr,size,hs,hv]
  · simp [KLaunch.env,threadEnv,KLaunch.locate,Vars.locateIn_generic,hr,hn,hs,hv]

include geo in
private theorem overlap (hc : c' < ℓ.nctas)
    (hs : (ℓ.env d c t).locate (.sp .shared) 1 n = some l)
    (hw : (ℓ.env d c' t').locate w 1 m = some l) :
    selects (ℓ.clusters) c' w c ∧ m = (if w = .generic then sharedGeneric else 0) + n := by
  obtain ⟨hr,hv⟩ := atHome hs
  obtain ⟨v,mem,space,_,i,_,hn,rfl⟩ := varInfo hv
  rw [space] at hw
  rcases lookup geo.tiles hc hw with ⟨_,e⟩|h|⟨u,hu,p,j,e,sp,_,_,hm,sel⟩
  · cases e
  · obtain ⟨_,_,_,_,_,he⟩ := allocLoc_byte h
    cases he
  · obtain ⟨name,rfl,rfl⟩ := Loc.byte.inj e
    have route := sel c rfl
    have eq : v.space = u.space := by
      rcases route with ⟨rfl,_⟩|⟨rfl|rfl,_⟩ <;> exact space.trans sp.symm
    rw [geo.base _ mem _ hu name eq] at hn
    rw [offset,← hr,← hn,← Nat.add_assoc,Nat.mul_comm (n / _),Nat.mod_add_div,Nat.add_comm] at hm
    exact ⟨route,hm⟩

private theorem bytesInfo (h : (ℓ.env d c t).bytes w k k n = some ls) :
    (∃ z, (ℓ.env d c t).locate w k n = some z) ∧
    ∀ l, l ∈ ls ↔ ∃ i < k, (ℓ.env d c t).locate w 1 (n + i) = some l := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨u,hg,hs⟩ := h
  refine ⟨Option.isSome_iff_exists.mp ((Option.guard_eq_some' u).mp hg),fun l => ⟨?_,?_⟩⟩
  · intro hl
    obtain ⟨i,hi,hs⟩ := mapM_mem hs l hl
    exact ⟨i,List.mem_range.mp hi,hs⟩
  · rintro ⟨i,hi,hl⟩
    apply List.mem_of_getElem? (i := i)
    rw [← (mapM_getElem? hs).2 i,List.getElem?_range hi]
    exact hl

include geo valid in
/-- Once the CAS touches a shared mbarrier byte, the aligned 4- or
8-byte access lies wholly inside the same eight-byte query. -/
theorem Frame.inside (valid' : c' < ℓ.nctas) (hs : (ℓ.env d c t).bytes (.sp .shared) 8 8 n = some ls)
    (hc : (ℓ.env d c' t').bytes w k k m = some us) (hk : k = 4 ∨ k = 8) :
    ∀ l ∈ ls, l ∈ us → ∀ z ∈ us, z ∈ ls := by
  intro l hl hl' z hz
  obtain ⟨⟨_,ha⟩,hls⟩ := bytesInfo hs
  obtain ⟨⟨_,hb⟩,hus⟩ := bytesInfo hc
  obtain ⟨i,hi,hsi⟩ := (hls _).mp hl
  obtain ⟨j,hj,hcj⟩ := (hus _).mp hl'
  obtain ⟨j',hj',hcj'⟩ := (hus _).mp hz
  obtain ⟨sel,he⟩ := overlap geo valid' hsi hcj
  have hw : w ≠ .sp .tmem := by
    rcases sel with ⟨rfl,_⟩|⟨rfl|rfl,_⟩ <;> decide
  have hn := aligned geo valid (.inr rfl) (by decide) ha
  have hm := aligned geo valid' hk hw hb
  let off := if w = .generic then sharedGeneric else 0
  obtain ⟨r,hr,he'⟩ : ∃ r < 8, m + j' = off + (n + r) := by
    refine ⟨m + j' - (n + off),?_⟩
    unfold off
    rcases hk with rfl|rfl <;> split_ifs at * <;> (try simp only [sharedGeneric,Nat.reducePow] at *) <;> omega
  have len : ls.length = 8 := by
    simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_,_,hl⟩ := hs
    exact (mapM_getElem? hl).1.trans List.length_range
  let b := ls[r]'(len ▸ hr)
  have hbr : (ℓ.env d c t).locate (.sp .shared) 1 (n + r) = some b := by
    simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at hs
    obtain ⟨_,_,hl⟩ := hs
    have heq := (mapM_getElem? hl).2 r
    rw [List.getElem?_range hr,List.getElem?_eq_getElem (show r < ls.length by omega)] at heq
    exact heq
  rw [he',sameByte geo (t' := t') hbr sel] at hcj'
  exact Option.some.inj hcj' ▸ List.getElem_mem _

theorem Frame.polls (read : Read d) (fr : Frame ℓ d) :
    PollLayout (ℓ.prog d) := by
  intro t g sem w k x a xs body p pos line m fp h u n ls hl l hll hit z hz
  have ok := read.body (g,.casSpin sem w k x a xs body p pos) line
  exact fr.inside u.1.isLt t.1.isLt (t := u.2) (n := n) hl h ok.2 l hll hit z hz

end Lachesis.Exist.Cluster
