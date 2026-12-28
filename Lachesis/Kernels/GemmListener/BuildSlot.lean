import Kernels.GemmListener.BuildRecs
import Kernels.GemmListener.Ring.Chain

/-! # The barriers of an answers' slot, whatever the threads were told

Who touches the two barriers of a slot, and that they were set up before: so they are `Ring.Loose`.
-/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {a : Thread k → Nat → Nat} {N : Thread k → Nat}

section
variable {T : Track k d runs st a N} (V : View k d runs st H) (hh : Heeded runs st H a) {t u : Thread k} {i i' j n c o : Nat} {x y : Entry} {r : Rec} {e e' f : E}

theorem View.thread (V : View k d runs st H) (c w l : Nat) (hc : c < k.nctas) (hw : w < 8) (hl : l < 32) : ∃ u : Thread k, u.1.val = c ∧ wp u = w ∧ ln u = l :=
  ⟨(⟨c, hc⟩, ⟨32 * w + l, by have := V.set.nthreads; omega⟩), rfl, by change (32 * w + l) / 32 = w; omega, by change (32 * w + l) % 32 = l; omega⟩

/-- What is done to a barrier of a slot, at `o` in block `c`: it is set up; waited at; arrived at; or a request signals there. -/
inductive Upon (T : Track k d runs st a N) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c o : Nat) (e : E) : Prop
  | init {u i x cnt} (n : MbCount) (hn : n.1 = cnt) (hc : u.1.val = c) (ht : T.tag u i = some x) (hx : x.act = .init o cnt) (he : H.ev e = .own u (u, i) 0 (.acc ⟨mb c o, .fresh n⟩))
  | wait {u i x j b rd sc op} (hc : u.1.val = c) (ht : T.tag u i = some x) (hx : x.act = .wait o b rd sc) (he : H.ev e = .own u (u, i) j (.acc ⟨mb c o, op⟩)) (ho : ∃ v, op = .read (.strong .relaxed sc) (.test (.parity b)) v ∨ op = .read (.strong rd sc) (.wait (.parity b)) v)
  | arrive {u i x r tx wr sc v} (hc : bl k u.1 r = c) (ht : T.tag u i = some x) (hx : x.act = .arrive r o tx wr sc) (he : H.ev e = .own u (u, i) 0 (.acc ⟨mb c o, .rmw (.strong (.relaxed, wr) sc) (.mb 1 (tx : Nat)) (some .ret) v⟩))
  | signal {u i x r s i0 o' v} (hc : bl k u.1 r = c) (hr : r < 4) (ht : T.tag u i = some x) (hx : x.act = .ask s) (hs : o = ansAt s) (hi : H.ev i0 = .own u (u, i) 0 (.issue o')) (he : H.ev e = .unit i0 (.signal (mb c o) (.mb 0 (-16)) v))

include V hh

/-- Barriers are 8 bytes each, at multiples of 8. -/
theorem mb_same {l : Loc} {c c' o o' : Nat} (h : l ∈ mb c o) (h' : l ∈ mb c' o') (ho : o % 8 = 0) (ho' : o' % 8 = 0) : c = c' ∧ o = o' := by
  obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 h
  obtain ⟨p', h3, h4, h5⟩ := mem_by.1 h'
  obtain ⟨rfl, rfl⟩ := sm_inj h3
  exact ⟨rfl, by omega⟩

/-- **Who touches a barrier of a slot.** -/
theorem upon_at (T : Track k d runs st a N) {l : Loc} (ho : 208 ≤ o ∧ o < 240 ∧ o % 8 = 0) (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e l) (hlo : l ∈ mb c o) : Upon T H c o e := by
  obtain ⟨p, hp, hp1, hp2⟩ := mem_by.1 hlo
  have nel (h : Else l) : False := by
    subst hp; rw [sm_eq] at h; rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> first | cases h | (injection h with _ h; cases h)
  have nsm {c' o' n : Nat} (h : l ∈ by_ c' o' n) (hr : o' + n ≤ o ∨ o + 8 ≤ o') : False := by
    obtain ⟨p', h, h1, h2⟩ := mem_by.1 h
    rw [hp] at h; obtain ⟨rfl, rfl⟩ := sm_inj h; omega
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own u r j y =>
    obtain ⟨i, n, r, rfl, hr, hz⟩ := V.he.own_at hev
    cases y with
    | acc b =>
      have hl2 : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
      rcases touch (T := T) V hh hev with ⟨x, m, ht, -, hA⟩ | h
      swap; · exact (nel (h _ hl2)).elim
      have hF := (stands (Track.mem ht)).2
      have hO := off (Track.mem ht)
      generalize hx : x.act = y at hA hF hO
      cases hA
      case init n hn =>
        obtain ⟨rfl, rfl⟩ := mb_same V hh hl2 hlo hF.2.2.2.1 ho.2.2
        obtain ⟨n', hn', rfl⟩ := Track.init_rec ht hr hx
        obtain rfl : j = 0 := by rcases j with _ | j <;> simp at hz ⊢
        exact .init n hn rfl ht hx hev
      case test | wait => 
        obtain ⟨rfl, rfl⟩ := mb_same V hh hl2 hlo hF.2.1 ho.2.2
        exact .wait rfl ht hx hev ⟨_, by first | exact .inl rfl | exact .inr rfl⟩
      case query => exact (nsm hl2 (by omega)).elim
      case arrive =>
        obtain ⟨rfl, rfl⟩ := mb_same V hh hl2 hlo hF.2.1 ho.2.2
        obtain ⟨v, rfl⟩ := Track.arrive_rec ht hr hx
        obtain rfl : j = 0 := by rcases j with _ | j <;> simp at hz ⊢
        exact .arrive rfl ht hx hev
      case answer => unfold Off at hO; exact (nsm hl2 (by unfold respAt; omega)).elim
      case ptr | ptrPut => exact (nsm hl2 (by unfold ptrAt; omega)).elim
      case stage | cols => exact (nsm hl2 (by unfold scaleAt; omega)).elim
      case put => unfold Off at hO; exact (nsm hl2 (by omega)).elim
      case cells => obtain ⟨_, _, _, -, h⟩ := (‹∀ l ∈ _, ∃ c' r q, Pair k _ c' ∧ l = .cell c' r q›) _ hl2; exact (nel (.inr (.inl ⟨_, _, _, h⟩))).elim
      case scale => have := ((‹_ ∧ ∀ l ∈ _, Given k d l›).2 _ hl2).1; exact (nel (.inr (.inr (.inr (.inl this))))).elim
      all_goals (have h := List.mem_singleton.1 hl2; rw [hp, sm_eq] at h; cases h)
    | _ => rcases hm with hm | hm <;> simp [Exec.Reads, Exec.Writes, acc?, hev] at hm
  | unit i0 b =>
    have hl2 : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    obtain ⟨u, i, x, o', r, u', n, b0, name, hi0, ht, -, -, -, h5, -, -, -, -, hU⟩ := unit_at V hh T hev
    have hF := (stands (Track.mem ht)).2
    have hO := off (Track.mem ht)
    obtain ⟨fp, op⟩ := b
    simp only [Access.mk.injEq] at h5
    obtain ⟨h6, h7⟩ := h5
    simp only at hl2 h6; rw [h6] at hl2
    have cell (h : ∃ c r q, l = .cell c r q) : False := nel (.inr (.inl h))
    have given (h : Given k d l) : False := nel (.inr (.inr (.inr (.inl h.1))))
    generalize hx : x.act = y at hU hF hO
    cases hU
    case askE s r v hr =>
      have hs : s < 2 := hO
      obtain ⟨h8, h9⟩ := mb_same V hh hl2 hlo (by unfold ansAt; omega) ho.2.2
      subst h6
      simp only [Access.signal] at h7
      cases op <;> simp [Op.mapR] at h7
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h7
      subst h9
      subst h8
      exact .signal rfl hr ht hx rfl hi0 hev
    case askW => exact (nsm hl2 (by unfold respAt; omega)).elim
    case loadS h => exact (given (h _ hl2)).elim
    case loadW _ h => unfold Off at hO; exact (nsm (h _ hl2) (by omega)).elim
    case loadZ _ h => unfold Off at hO; exact (nsm (h _ hl2) (by omega)).elim
    case loadE => exact (nsm hl2 (by omega)).elim
    case commit => exact (nsm hl2 (by omega)).elim
    case storeS h => exact (nsm (h _ hl2) (by unfold bufAt; omega)).elim
    case storeW h =>
      obtain ⟨_, -, _, -, _, -, h⟩ := h _ hl2
      unfold Arr.at at h; split at h <;> [skip; cases h]
      obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h
      exact (nel (.inr (.inr (.inr (.inl ⟨_, _, h⟩))))).elim
    case mmaS h => rcases h _ hl2 with h | h <;> exact (nsm h (by first | (unfold rowsAt; omega) | (unfold colsAt; omega))).elim
    case mmaA | mmaW => obtain ⟨_, -, _, -, h⟩ := mem_acc.1 hl2; exact (cell ⟨_, _, _, h⟩).elim
    case tcld h => rw [List.mem_singleton.1 hl2] at cell; unfold ldCells at h; obtain ⟨_, -, h⟩ := List.mem_map.1 h; exact (cell ⟨_, _, _, h.symm⟩).elim

/-- **What sets a barrier up comes before all that is done behind the opening**, in every thread of the cluster. -/
theorem opened (T : Track k d runs st a N) {z : Ev Loc} {cnt : Nat} (hf : H.ev f = .own t (t, i) j z) (hy : T.tag t i = some y) (hv : 0 < y.v) (hz : tcEv z = false) (hu : World.clu u = World.clu t) (hx : x ∈ plan a N u) (hxa : x.act = .init o cnt) (hd : x.lead = true → ln u = el u) :
    ∃ i0 e, ∃ n : MbCount, T.tag u i0 = some x ∧ n.1 = cnt ∧ H.ev e = .own u (u, i0) 0 (.acc ⟨mb u.1 o, .fresh n⟩) ∧ H.BaseCause e f := by
  have hsN := same_none (H := H) T
  -- the thread's wait at the cluster's barrier
  have hm1 : op 362 (u6 (wp t) + 1) (.clu false) ∈ plan a N t := by unfold plan acts opening; simp
  obtain ⟨i1, hi1, ht1⟩ := Track.Came.all V (.inl hy) hm1 (.inl hv) rfl
  obtain ⟨r1, hr1⟩ := Track.tag_rec ht1
  have hfl := fine_at V hh hsN ht1 rfl (.inl rfl) hr1 ((Nears.of hf).le hi1)
  obtain ⟨v1, h1⟩ : ∃ v, r1.own[2]? = some [.acc ⟨[.cround (World.clu t) 0], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩] := by
    obtain ⟨-, -, hm⟩ := Track.made ht1 hr1
    cases hm with
    | stray h _ _ => exact absurd h.1 (by simp [op])
    | did hmm hd _ _ =>
      have hd : Did k d t.1 (wp t) (ln t) 362 _ (.clu false) _ r1 _ _ := hd
      generalize T.told t i1 = q at hd; generalize T.told t (i1 + 1) = q' at hd
      cases hd with
      | come => exact ⟨_, rfl⟩
      | bad => simp [StepOut.fails] at hfl
      | loose _ h => rcases h with h | ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  obtain ⟨b1, hb1⟩ := V.there (Nears.of hf) hi1 hr1 (j := 2) (n := 0) (by rw [h1]; rfl)
  -- the other thread's arrival there
  obtain ⟨a1, i2, j2, v2, x2, ha1, ht2, hx2, -, hobs⟩ := round_all V hh (T := T) hb1 hu
  have hF := (stands (Track.mem ht2)).2
  rw [hx2] at hF; simp only at hF; subst hF
  have hx0 := (stands hx).2
  rw [hxa] at hx0; simp only at hx0
  obtain ⟨hxv, hxj, hxi, -⟩ := hx0
  obtain ⟨i0, hi0, ht0⟩ := done_at V hh hsN (.inl ht2) (.of ha1) (.inl rfl) hx (.inr ⟨hxv, .inr ⟨hxj, by change x.i < 252; omega⟩⟩) hd
  have hm3 : initFence 251 (u6 (wp u)) ∈ plan a N u := by unfold plan acts opening; simp
  obtain ⟨i3, hi3, ht3⟩ := Track.Came.all V (.inl ht2) hm3 (.inr ⟨rfl, .inr ⟨rfl, show 251 < 252 by decide⟩⟩) rfl
  have hi03 : i0 < i3 := (Track.lt_iff V ht0 ht3).2 (.inr ⟨hxv, .inr ⟨hxj, hxi⟩⟩)
  obtain ⟨r0, hr0⟩ := Track.tag_rec ht0
  obtain ⟨n, hn, rfl⟩ := Track.init_rec ht0 hr0 hxa
  obtain ⟨r3, hr3⟩ := Track.tag_rec ht3
  obtain rfl := Track.fence_rec ht3 hr3 rfl
  obtain ⟨e, he⟩ := V.there (Nears.of ha1) hi0 hr0 (j := 0) (n := 0) rfl
  obtain ⟨F, hF⟩ := V.there (Nears.of ha1) hi3 hr3 (j := 0) (n := 0) rfl
  refine ⟨i0, e, n, ht0, hn, he, e, .refl, ?_⟩
  have h4 : H.Along e e F := (V.path he hF (.inl hi03)).along e
  have h5 : H.Along e b1 f := (V.path hb1 hf (.inl hi1) rfl hz).along e
  refine (h4.trans (.single (.inr (.inl ⟨⟨.inr ⟨a1, b1, ⟨by simp [Exec.rel, hF], .inr ⟨by simp [Exec.strong, scope?, acc?, ha1, Op.scope?], .inl ⟨V.po hF ha1 (.inl hi3), .inl (by simp [Exec.Writes, acc?, hF])⟩⟩⟩, hobs,
    ⟨heads_own hb1 rfl (by simp [Op.query]), by simp [Exec.acq, acc?, hb1, Op.acq], .inl rfl⟩⟩, ⟨.inr ⟨?_, ?_⟩, by rw [proxy_own hF, proxy_own hb1], fun h => ?_⟩, ?_⟩, ?_, ?_⟩)))).trans h5
  · simp [ScopeIncludes, scope?, hF, V.clu_own hF, V.clu_own hb1, hu]
  · simp [ScopeIncludes, scope?, acc?, hb1, Op.scope?, V.clu_own hF, V.clu_own hb1, hu]
  · simp [IsMemOp, Exec.Reads, Exec.Writes, acc?, hF] at h
  · rintro rfl; rw [hF] at hb1; cases hb1
  · simp only [Restricts, hF]
    exact ⟨⟨_, _, _, _, _, he⟩, V.po he hF (.inl hi03)⟩
  · simp only [Restricts, hb1]

/-- A barrier of a slot is set up once. -/
theorem init_one {i i' cnt cnt' : Nat} {n n' : MbCount} (ho : 208 ≤ o ∧ o < 240) (hc : t.1.val = u.1.val) (h : T.tag t i = some x) (hx : x.act = .init o cnt) (he : H.ev e = .own t (t, i) 0 (.acc ⟨mb t.1 o, .fresh n⟩))
    (h' : T.tag u i' = some y) (hy : y.act = .init o cnt') (he' : H.ev e' = .own u (u, i') 0 (.acc ⟨mb u.1 o, .fresh n'⟩)) : e = e' := by
  have hF := (stands (Track.mem h)).2; have hF' := (stands (Track.mem h')).2
  rw [hx] at hF; rw [hy] at hF'
  obtain ⟨hv, -, -, -, h1⟩ := hF
  obtain ⟨hv', -, -, -, h1'⟩ := hF'
  obtain ⟨h2, h3⟩ := h1 ho.1 ho.2
  obtain ⟨h2', h3'⟩ := h1' ho.1 ho.2
  have hsN := same_none (H := H) T
  have hl : x.lead = true := by simp only [slotInits, List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with rfl | rfl | rfl | rfl <;> rfl
  have hl' : y.lead = true := by simp only [slotInits, List.mem_cons, List.not_mem_nil, or_false] at h3'; rcases h3' with rfl | rfl | rfl | rfl <;> rfl
  have e1 := lead_at V hh hsN h (.of he) (.inl hv) hl
  have e2 := lead_at V hh hsN h' (.of he') (.inl hv') hl'
  obtain rfl : t = u := thread_ext hc (h2.trans h2'.symm) (by rw [e1, e2, el, el, hc, h2, h2'])
  have hxy : x = y := by
    simp only [slotInits, List.mem_cons, List.not_mem_nil, or_false] at h3 h3'
    rcases h3 with rfl | rfl | rfl | rfl <;> rcases h3' with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; simp only [Act.init.injEq, ansAt, backAt] at hx hy; omega)
  subst hxy
  obtain rfl := Track.tag_eq V h h'
  obtain ⟨r, hr⟩ := Track.tag_rec h
  obtain ⟨m, -, rfl⟩ := Track.init_rec h hr hx
  exact V.only hr rfl he he'

/-- **The barriers of the slots are `Ring.Loose`.** -/
theorem loose_at {cnt : Nat} {n : MbCount} {z : E} (ho : 208 ≤ o ∧ o < 240 ∧ o % 8 = 0) (hn : n.1 = cnt) (ht : T.tag u i = some x) (hx : x.act = .init o cnt) (hz : H.ev z = .own u (u, i) 0 (.acc ⟨mb u.1 o, .fresh n⟩)) : Ring.Loose H z cnt := by
  have hzf : H.fp z = mb u.1 o := by simp [Exec.fp, hz, Ev.fp]
  have hzw : H.Writes z := by simp [Exec.Writes, acc?, hz, Op.writes]
  have hzr : ¬H.Reads z := by simp [Exec.Reads, acc?, hz, Op.reads]
  have hzi : ¬H.IsInit z := not_init_own hz
  have h0 : sm u.1 o ∈ mb u.1 o := mem_by.2 ⟨o, rfl, le_rfl, by omega⟩
  -- an update of the word
  have upd {a : E} {fp : Fp} {p : Perf} {s : Strength (Rd × Wr)} {m : Nat} {tx : Int} {b : Option (Use p)} {v : Val} (hfp : H.fp a = mb u.1 o) (hacc : H.acc? a = some ⟨p, .rmw s (.mb m tx) b v⟩) (hi : ¬H.IsInit a) : Ring.MbUpdate H z a := by
    refine ⟨hi, by simp [Exec.Reads, hacc, Op.reads], fun l => by rw [Exec.In, Exec.In, hfp, hzf], by simp [Exec.obj, hacc, Op.obj, Upd.obj], m, tx, by simp [Exec.upd?, hacc], ?_⟩
    unfold Exec.wv
    rw [hacc]
    cases hev : H.ev a with
    | init l v => exact (hi ⟨l, v, hev⟩).elim
    | _ => simp [Exec.rv, hacc, Op.rv?]
  refine ⟨⟨_, by rw [Exec.In, hzf]; exact h0⟩, hzw, hzr, by simp [Exec.wv, acc?, hz, MbState.fresh, hn], hn ▸ n.2.1, fun a haw hov => ?_, fun b hbr hbf hbi => .inr ?_⟩
  · by_cases hi : H.IsInit a
    · exact .inl ⟨hi, hzi⟩
    obtain ⟨l, hla, hlz⟩ := hov
    rw [Exec.In, hzf] at hlz
    cases upon_at V hh T ho hi (.inr haw) hla hlz with
    | init n' hn' hc ht' hx' he => exact .inr (.inl (init_one V hh ⟨ho.1, ho.2.1⟩ hc ht' hx' (by rw [he, hc]) ht hx hz))
    | wait _ _ _ he ho => obtain ⟨v, rfl | rfl⟩ := ho <;> simp [Exec.Writes, acc?, he, Op.writes] at haw
    | arrive hc _ _ he => exact .inr (.inr (upd (fp := mb u.1 o) (by simp [Exec.fp, he, Ev.fp]) (by simp only [acc?, he]; rfl) hi))
    | signal hc _ _ _ _ _ he => exact .inr (.inr (upd (fp := mb u.1 o) (by simp [Exec.fp, he, Access.signal]) (by simp only [acc?, he]; rfl) hi))
  · have hlb : H.In b (sm u.1 o) := (hbf _).2 (by rw [Exec.In, hzf]; exact h0)
    have hd (hl : x.lead = true) : ln u = el u := lead_at V hh (same_none T) ht (.of hz) (.inl (by have := (stands (Track.mem ht)).2; rw [hx] at this; exact this.1)) hl
    have before {t : Thread k} {i j : Nat} {y : Entry} {w : Ev Loc} {f : E} (hf : H.ev f = .own t (t, i) j w) (hy : T.tag t i = some y) (hv : 0 < y.v) (hw : tcEv w = false) (hu : World.clu u = World.clu t) : H.BaseCause z f := by
      obtain ⟨i0, e, n', h1, h2, h3, h4⟩ := opened V hh T hf hy hv hw hu (Track.mem ht) hx hd
      rwa [init_one V hh ⟨ho.1, ho.2.1⟩ rfl h1 hx h3 ht hx hz] at h4
    have own {t : Thread k} {r : Thread k × Nat} {j : Nat} {w : Access Loc Empty .thread} (he : H.ev b = .own t r j (.acc w)) (hc : H.BaseCause z b) (hw : ∀ fp v, Ev.acc w ≠ .acc ⟨fp, .nc v⟩) : H.Cause z b :=
      hc.cause (fun e => hzr (e ▸ hbr)) (proxy_own hz) (proxy_own he hw)
    cases upon_at V hh T ho hbi (.inl hbr) hlb h0 with
    | init n' hn' hc ht' hx' he => simp [Exec.Reads, acc?, he, Op.reads] at hbr
    | wait hc ht' hx' he ho' =>
      have hv := (stands (Track.mem ht')).2; rw [hx'] at hv
      obtain ⟨v, rfl | rfl⟩ := ho' <;> exact own he (before he ht' hv.1 rfl (by unfold World.clu; rw [hc])) (by simp)
    | @arrive t _ y r' _ _ _ _ hc ht' hx' he =>
      have hv := (stands (Track.mem ht')).2; rw [hx'] at hv
      have hr4 : r' < 4 := by
        by_cases h : 224 ≤ o
        · have := hv.2.2.1 h ho.2.1; omega
        · obtain ⟨-, -, h1, v, -, h2⟩ := hv.2.2.2 ho.1 (by omega)
          rw [h2] at hx'; cases hx'; exact h1
      refine own he (before he ht' hv.1 rfl ?_) (by simp)
      unfold World.clu; rw [← hc, V.set.bl_bl t.1.isLt hr4 (by decide)]
    | @signal t _ _ r' _ i0 _ _ hc hr4 ht' hx' hs hi0 he =>
      have hv := (stands (Track.mem ht')).2; rw [hx'] at hv
      have hc' : H.BaseCause z i0 := by
        obtain ⟨r, hr⟩ := Track.tag_rec ht'
        obtain ⟨n, w, rfl⟩ := Track.ask_rec ht' hr hx'
        obtain ⟨_, j, r1, h1, h2, h3⟩ := V.he.own_at hi0
        cases h1; rw [hr] at h2; cases h2
        simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at h3
        obtain ⟨_, -, h3⟩ := h3; cases h3
        exact before hi0 ht' hv rfl (by unfold World.clu; rw [← hc, V.set.bl_bl t.1.isLt hr4 (by decide)])
      exact .inr (.inr (.inr ⟨⟨_, _, _, _, _, hz⟩, by simp [Exec.obj, acc?, he, Access.signal, Op.obj, Upd.obj], i0, by simp [issueOf, he], hc'⟩))
end
end Lachesis.GemmListener
