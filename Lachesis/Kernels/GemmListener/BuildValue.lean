import Kernels.GemmListener.BuildAsk
import Proofs.Kit.Allocator.History
import Proofs.Kit.Commit

/-! # What is loaded of an answer is what was asked for it -/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {a : Thread k → Nat → Nat} {N : Thread k → Nat}

/-- The write that request `v`, issued at `i0`, makes in block `c`. -/
def Wrote (H : Exec (ids (Thread k) Nat Nat Loc) E) (T : Track k d runs st a N) (L v r n : Nat) (w : E) : Prop := ∃ (u : Thread k) (i : Nat) (i0 : E), u.1.val = L ∧ wp u = 1 ∧ T.tag u i = some (askE v) ∧ H.ev i0 = .own u (u, i) 0 (.issue (.tryCancel n)) ∧
  H.ev w = .unit i0 ⟨by_ (bl k L r) (respAt (v % 2)) 16, .write .weak n⟩

section
variable {T : Track k d runs st a N} (V : View k d runs st H) (hh : Heeded runs st H a) {t u : Thread k} {i i' j n n' c o L s m v v' r : Nat} {x y : Entry} {e e' f i0 w w' : E} {p : Reader}

theorem Wrote.shared (V : View k d runs st H) (h : Wrote H T L v r n w) : H.proxy w = .async ∧ H.ctaOf w = bl k L r ∧ ∀ l, H.In w l → H.space l = .shared ∧ H.home l = bl k L r := by
  obtain ⟨u, i, i0, -, -, -, hi, hw⟩ := h
  have h1 : ∀ l ∈ by_ (bl k L r) (respAt (v % 2)) 16, H.space l = .shared ∧ H.home l = bl k L r := fun l hl => by obtain ⟨p, rfl, -⟩ := mem_by.1 hl; exact V.sp_sm _ p
  have h2 : H.proxy w = .async := proxy_async (c := .tryCancel n) hw rfl (by simp [asyncOp, hi]) rfl fun l hl => by rw [(h1 l hl).1]; decide
  have h3 : ∀ l, H.In w l → H.space l = .shared ∧ H.home l = bl k L r := fun l hl => h1 l (by simpa [Exec.In, Exec.fp, hw] using hl)
  refine ⟨h2, ctaOf_shared h2 h3 fun h => ?_, h3⟩
  have h : by_ (bl k L r) (respAt (v % 2)) 16 = [] := by simpa [Exec.fp, hw] using h
  have h4 : sm (bl k L r) (respAt (v % 2)) ∈ by_ (bl k L r) (respAt (v % 2)) 16 := mem_by.2 ⟨_, rfl, le_rfl, by omega⟩
  rw [h] at h4; cases h4

include V hh
theorem wrote_one (hL : L < k.nctas) (hr : r < 4) (h : Wrote H T L v r n w) (h' : Wrote H T L v r n' w') : w = w' := by
  obtain ⟨u, i, i0, hu, -, ht, hi, he⟩ := h
  obtain ⟨u', i', i0', hu', -, ht', hi', he'⟩ := h'
  obtain ⟨rfl, rfl⟩ := ask_same V hh (hu.trans hu'.symm) ht (.of hi) ht' (.of hi')
  obtain ⟨name, inj, -, hn, -⟩ := id V.he
  obtain ⟨r1, h1, _, _, -, -, h2, h3⟩ := ask_unit V hn ht hi he
  obtain ⟨r2, h1', _, _, -, -, h2', h3'⟩ := ask_unit V hn ht' hi' he'
  have key {r1 n n1 : Nat} (h1 : r1 < 4) (h : (⟨by_ (bl k L r) (respAt (v % 2)) 16, .write .weak n⟩ : Access Loc E .unit) = ⟨by_ (bl k u.1 r1) (respAt (v % 2)) 16, .write .weak n1⟩) : r1 = r := by
    have := by_inj (by decide) (congrArg Access.fp h :)
    rw [hu] at this
    rw [← V.set.rk_bl hL h1, ← this, V.set.rk_bl hL hr]
  rcases h3 with ⟨rfl, h3⟩ | ⟨-, _, h3⟩; swap; · simp [Access.signal] at h3
  rcases h3' with ⟨rfl, h3'⟩ | ⟨-, _, h3'⟩; swap; · simp [Access.signal] at h3'
  obtain rfl := key h1 h3
  obtain rfl := key h1' h3'
  exact inj (h2.trans h2'.symm)

omit hh in
/-- A request's write in a block is done before its signal there. -/
theorem sig_wrote (hL : L < k.nctas) (hr : r < 4) (hs : s < 2) (h : SigP H T L s r m e) : ∃ n w, Wrote H T L (2 * m + s) r n w ∧ H.BaseCause w e ∧ H.Surfaces w e := by
  obtain ⟨u, i, n, i0, v, hu, hw, ht, hi, he⟩ := h
  obtain ⟨name, inj, -, hn, -⟩ := id V.he
  have key {r1 : Nat} {b b' : List Loc} (h1 : r1 < 4) (h : bl k L r = bl k u.1 r1) : r1 = r := by
    rw [hu] at h; rw [← V.set.rk_bl hL h1, ← h, V.set.rk_bl hL hr]
  obtain ⟨r1, h1, n1, _, hy, h2, -, h3⟩ := ask_unit V hn ht hi he
  cases hy
  rcases h3 with ⟨-, h3⟩ | ⟨-, _, h3⟩; · simp [Access.signal] at h3
  obtain rfl := key (b := []) (b' := []) h1 (mb_block (congrArg Access.fp h3 :))
  obtain ⟨rc, hrc⟩ := Track.tag_rec ht
  obtain ⟨n2, z, rfl⟩ := Track.ask_rec ht hrc rfl
  obtain ⟨w, i1, b, hw', hi1, name', hb⟩ := V.units hi hrc (u := r1) (n := 0) (by
    obtain ⟨_, _, h4, h5, h6⟩ := Prog.own_name hn hi
    rw [h2] at h5; cases h5; cases h4
    simpa only [ownAt, hrc, Option.bind_some] using h6) (b := ⟨by_ (bl k u.1 r1) (respAt ((2 * m + s) % 2)) 16, .write .weak n2⟩) (by simp [List.getElem?_range hr])
  obtain ⟨r2, h1', n3, _, hy', h2', -, h3'⟩ := ask_unit V hn ht hi1 hw'
  cases hy'
  rcases h3' with ⟨-, h3'⟩ | ⟨-, _, h3'⟩
  swap; · subst h3'; simp [Access.signal, Op.mapR] at hb
  subst h3'
  obtain rfl : r2 = r1 := by
    simp only [Access.mk.injEq] at hb
    rw [← V.set.rk_bl u.1.isLt h1', by_inj (by decide) hb.1, V.set.rk_bl u.1.isLt h1]
  obtain rfl := inj (h2.trans h2'.symm)
  have h4 : H.CompletedBy w e := ⟨(obj_unit hw').trans rfl, .inl ⟨⟨i0, by simp [issueOf, hw'], by simp [issueOf, he]⟩, (obj_unit he).trans rfl⟩⟩
  exact ⟨n, w, ⟨u, i, i0, hu, hw, ht, hi, by rw [hw', hu]⟩, h4.reach, .inr (.inr (.inr ⟨⟨i0, by simp [issueOf, hw'], by simp [asyncOp, hi, AsyncOp.bulk]⟩, h4, .inr fun _ _ _ _ h => by rw [he] at h; cases h⟩))⟩

/-- Who writes a slot of answers. -/
theorem wrote_at (T : Track k d runs st a N) (hL0 : bl k L 0 = L) (hL : L < k.nctas) (hr : r < 4) (hs : s < 2) {l : Loc} (hi : ¬H.IsInit e) (hw : H.Writes e) (hl : H.In e l) (hlo : l ∈ by_ (bl k L r) (respAt s) 16) : ∃ m n, Wrote H T L (2 * m + s) r n e := by
  obtain ⟨p, hp, hp1, hp2⟩ := mem_by.1 hlo
  have hR : respAt s = 352 + 16 * s := rfl
  have nel (h : Else l) : False := by
    subst hp; rw [sm_eq] at h; rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> first | cases h | (injection h with _ h; cases h)
  have nsm {c' o' n : Nat} (h : l ∈ by_ c' o' n) (hr : o' + n ≤ 352 ∨ 384 ≤ o') : False := by
    obtain ⟨p', h, h1, h2⟩ := mem_by.1 h
    rw [hp] at h; obtain ⟨rfl, rfl⟩ := sm_inj h; omega
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own u r j y =>
    cases y with
    | acc b =>
      exfalso
      obtain ⟨i, _, _, rfl, -, -⟩ := V.he.own_at hev
      have hl2 : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
      rcases touch (T := T) V hh hev with ⟨x, m, ht, -, hA⟩ | h
      swap; · exact nel (h _ hl2)
      have hO := off (Track.mem ht)
      generalize hx : x.act = y at hA hO
      cases hA
      case init | test | query | wait | arrive => unfold Off at hO; exact nsm hl2 (by omega)
      case answer => simp [Exec.Writes, acc?, hev, Op.mapR, Op.writes] at hw
      case ptr | ptrPut => exact nsm hl2 (by unfold ptrAt; omega)
      case stage | cols => exact nsm hl2 (by unfold scaleAt; omega)
      case put => unfold Off at hO; exact nsm hl2 (by omega)
      case cells => obtain ⟨_, _, _, -, h⟩ := (‹∀ l ∈ _, ∃ c' r q, Pair k _ c' ∧ l = .cell c' r q›) _ hl2; exact nel (.inr (.inl ⟨_, _, _, h⟩))
      case scale => have := ((‹_ ∧ ∀ l ∈ _, Given k d l›).2 _ hl2).1; exact nel (.inr (.inr (.inr (.inl this))))
      all_goals (have h := List.mem_singleton.1 hl2; rw [hp, sm_eq] at h; cases h)
    | _ => simp [Exec.Writes, acc?, hev] at hw
  | unit i0 b =>
    have hl2 : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    obtain ⟨u, i, x, o', r1, u', n, b0, name, hi0, ht, hr1, -, h4, h5, -, -, -, hn, hU⟩ := unit_at V hh T hev
    have hO := off (Track.mem ht)
    simp only [Access.mk.injEq] at h5
    have h6 := h5.1
    rw [h6] at hl2
    have cell (h : ∃ c r q, l = .cell c r q) : False := nel (.inr (.inl h))
    have given (h : Given k d l) : False := nel (.inr (.inr (.inr (.inl h.1))))
    generalize hx : x.act = y at hU hO
    have fin (h : ∃ s, x.act = .ask s) : ∃ m n, Wrote H T L (2 * m + s) r n e := by
      obtain ⟨s', hx⟩ := h
      have h2 := only (Track.mem ht); unfold Only at h2; rw [hx] at h2
      obtain ⟨hw1, h0, v, -, rfl⟩ := h2
      obtain ⟨r2, hr2, n, _, hy, -, -, h3⟩ := ask_unit V hn ht hi0 hev
      cases hy
      rcases h3 with ⟨-, rfl⟩ | ⟨-, _, rfl⟩
      swap; · rw [← h6] at hl2; exact (nsm hl2 (by unfold ansAt; omega)).elim
      rw [← h6] at hl2
      obtain ⟨p', h, h7, h8⟩ := mem_by.1 hl2
      rw [hp] at h; obtain ⟨h9, rfl⟩ := sm_inj h
      have hvs : v % 2 = s := by unfold respAt at h7 h8 hp1 hp2; omega
      have e1 : u.1.val = L := by
        have : u.1.val = bl k u.1 0 := by conv_lhs => rw [← V.set.bl_rk u.1.isLt, h0]
        rw [this, ← V.set.bl_bl u.1.isLt hr2 (by decide), ← h9, V.set.bl_bl hL hr (by decide), hL0]
      refine ⟨v / 2, n, u, i, i0, e1, hw1, by rw [ht, show 2 * (v / 2) + s = v by omega], hi0, ?_⟩
      rw [hev, ← h9, show (2 * (v / 2) + s) % 2 = v % 2 by omega]
    cases hU
    case askE | askW => exact fin ⟨_, hx⟩
    all_goals exfalso
    case loadS h => exact given (h _ hl2)
    case loadW _ h => unfold Off at hO; exact nsm (h _ hl2) (by omega)
    case loadZ _ h => unfold Off at hO; exact nsm (h _ hl2) (by omega)
    case loadE => unfold Off at hO; exact nsm hl2 (by omega)
    case commit => unfold Off at hO; exact nsm hl2 (by omega)
    case storeS h => exact nsm (h _ hl2) (by unfold bufAt; omega)
    case storeW h =>
      obtain ⟨_, -, _, -, _, -, h⟩ := h _ hl2
      unfold Arr.at at h; split at h <;> [skip; cases h]
      obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h
      exact nel (.inr (.inr (.inr (.inl ⟨_, _, h⟩))))
    case mmaS h => rcases h _ hl2 with h | h <;> exact nsm h (by first | (unfold rowsAt; omega) | (unfold colsAt; omega))
    case mmaA | mmaW => obtain ⟨_, -, _, -, h⟩ := mem_acc.1 hl2; exact cell ⟨_, _, _, h⟩
    case tcld h => rw [List.mem_singleton.1 hl2] at cell; unfold ldCells at h; obtain ⟨_, -, h⟩ := List.mem_map.1 h; exact cell ⟨_, _, _, h.symm⟩

variable (T) (hL : L < k.nctas) (hL0 : bl k L 0 = L) (hs : s < 2) {zb : E} (hb : Zeroed T H L (backAt s) 802 zb) {zr : Reader → E} (hr : ∀ p : Reader, Zeroed T H (bl k L p.1.1) (ansAt s) 1 (zr p))
include hL hL0 hs hb hr

/-- **A slot is written again only when all have given it back**: whatever touches only the shared memory of a reader's block, and has come to that reader's proxy fence behind its load, goes on to the request for a later answer in the same slot. -/
theorem given_back {m' : Nat} (ht : T.tag t i = some (askE (2 * m + s))) (htL : t.1.val = L) (hi : H.ev i0 = .own t (t, i) 0 (.issue (.tryCancel n))) (hu : Is L p u) (hm : m' < m) :
    ∃ i' g, T.tag u i' = some (readE k u.1 (wp u) (2 * m' + s) 2 (.fence (.proxy (.sp .shared)))) ∧ H.ev g = .own u (u, i') 0 (.fence (.proxy (.sp .shared))) ∧
      ∀ z, H.IsMemOp z → (∀ l, H.In z l → H.space l = .shared ∧ H.home l = u.1.val) → H.Along z g i0 := by
  obtain ⟨hw, hrk, hv, hl⟩ := ask_lane V hh ht (.of hi)
  have on := asks_on (a := a) V hw hrk hv
  obtain ⟨iq, hiq, tq⟩ := Track.Came.all V (.inl ht) on.1 (.inr ⟨rfl, .inr ⟨rfl, show 740 < 757 by decide⟩⟩) rfl
  obtain ⟨iA, hiA, tA⟩ := Track.Came.all V (.inl ht) on.2.1 (.inr ⟨rfl, .inr ⟨rfl, show 741 < 757 by decide⟩⟩) rfl
  obtain ⟨zq, q, hq⟩ := wait_ev V tq (ask_act hs) (.of hi) hiq
  obtain ⟨A, hA⟩ := fence_ev V tA rfl (.of hi) hiA
  have hqA := (Track.lt_iff V tq tA).2 (.inr ⟨rfl, .inr ⟨rfl, show 740 < 741 by decide⟩⟩)
  obtain ⟨b, ⟨u', ib, zb', hu', tb, heb⟩, hch⟩ := ask_ret T V hh hL hL0 hs hb hr (l := ⟨ln t, Nat.mod_lt _ (by decide)⟩) ⟨t, iq, zq, htL, hw, rfl, hv, tq, htL ▸ hq⟩ (htL ▸ hl) hm p
  obtain rfl := hu.eq hu'
  obtain ⟨hrd, hv'⟩ := lt_of_ret V (Track.mem tb)
  have on' := reads_on (a := a) V hrd hv'
  have hln : line5 (wp u) 2 < line5 (wp u) 3 ∧ line5 (wp u) 3 < line5 (wp u) 4 := by unfold line5; split <;> [skip; split <;> [skip; split <;> [skip; split]]] <;> decide
  obtain ⟨iF, hiF, tF⟩ := Track.Came.all V (.inl tb) on'.2.2.2.1 (.inr ⟨rfl, .inr ⟨rfl, hln.2⟩⟩) rfl
  obtain ⟨ig, hig, tg⟩ := Track.Came.all V (.inl tb) on'.2.2.1 (.inr ⟨rfl, .inr ⟨rfl, hln.1.trans hln.2⟩⟩) rfl
  obtain ⟨F, hF⟩ := fence_ev V tF rfl (.of heb) hiF
  obtain ⟨g, hg⟩ := fence_ev V tg rfl (.of heb) hig
  have hgF := (Track.lt_iff V tg tF).2 (.inr ⟨rfl, .inr ⟨rfl, hln.1⟩⟩)
  have hc : World.clu u = World.clu t := by unfold World.clu; rw [hu.1, htL, V.set.bl_bl hL p.1.1.isLt (by decide)]
  have ms : H.MorallyStrong b q := .of_acc heb (htL ▸ hq) (.inr ⟨by simp [ScopeIncludes, scope?, acc?, heb, Op.mapR, Op.scope?, V.clu_own heb, V.clu_own hq, hc], by simp [ScopeIncludes, scope?, acc?, hq, Op.mapR, Op.scope?, V.clu_own heb, V.clu_own hq, hc]⟩)
  refine ⟨ig, g, tg, hg, fun z hz hl => ((V.path hg hF (.inl hgF)).along z).trans ((fences V.set V.he hF hA (released V.he hF heb hiF ?_) hq hqA ?_ (heads_own hq rfl fun _ => rfl) (hch.obs ms) hc hz hl).trans ((V.path hA hi (.inl hiA)).along z))⟩
  · simp [strong, scope?, acc?, heb, Op.mapR, Op.scope?]
  · simp [strong, scope?, acc?, hq, Op.mapR, Op.scope?]

/-- A reader that has waited for a request has the request's write behind it. -/
theorem wrote_seen {q : E} (hu : Is L p u) (ht : T.tag u i = some (gotE k u.1 (wp u) (2 * m + s))) {z : Val} (hq : H.ev q = .own u (u, i) 1 (.acc ⟨mb u.1 (ansAt s), .read (.strong .acquire .cta) (.wait (.parity (odd (m + 1)))) z⟩)) :
    ∃ n w sg, Wrote H T L (2 * m + s) p.1.1 n w ∧ H.BaseCause w sg ∧ H.Surfaces w sg ∧ H.BasePath sg q := by
  obtain ⟨sg, hsg, -, hch⟩ := got_sig T V hh hL hL0 hs hb hr (p := p) ⟨u, i, z, hu, ht, hq⟩
  obtain ⟨n, w, h1, h2, h3⟩ := sig_wrote V hL p.1.1.isLt hs hsg
  obtain ⟨u0, i', n', i0, v, -, -, -, hi, he⟩ := hsg
  refine ⟨n, w, sg, h1, h2, h3, ?_⟩
  have hct : H.ctaOf sg = u.1 := by
    have h5 : mb (bl k L p.1.1) (ansAt s) = sm (bl k L p.1.1) (ansAt s) :: (mb (bl k L p.1.1) (ansAt s)).tail := by simp [by_, List.range_succ_eq_map]
    simp only [ctaOf, thOf, he, hi, Access.signal]
    rw [h5, List.find?_cons_of_pos (by simp [V.sp_sm])]
    simp [V.sp_sm, hu.1]
  have ms : H.MorallyStrong sg q := ⟨.inr ⟨by simp [ScopeIncludes, scope?, acc?, he, Access.signal, Op.scope?, cluOf, hct, V.cta_own hq], by simp [ScopeIncludes, scope?, acc?, hq, Op.mapR, Op.scope?, hct, V.cta_own hq]⟩, by
    rw [proxy_own hq]; simp [Exec.proxy, he, Access.signal, Op.obj, Op.operand?, Upd.obj], fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, he, hq, Access.signal, Ev.fp, hu.1], .inl (by simp [Exec.address, he, hq])⟩⟩
  refine (Sync.of_obs (hch.obs ms) (by simp [rel, acc?, he, Access.signal, Op.rel]) (heads_own hq rfl fun _ => rfl) (by simp [acq, acc?, hq, Op.mapR, Op.acq]) ms ?_).base ?_ (not_restrictedFence_acc hq)
  · rintro rfl; rw [hq] at he; cases he
  · rintro ⟨_, _, _, _, h⟩; rw [he] at h; cases h

/-- **What is loaded of an answer is what was asked for it.** -/
theorem loaded {z : Val} (hu : Is L p u) (ht : T.tag u i = some (readE k u.1 (wp u) (2 * m + s) 1 (.answer s (2 * m + s)))) (he : H.ev e = .own u (u, i) 0 (.acc ⟨by_ u.1 (respAt s) 16, .read .weak .ret z⟩)) :
    ∃ n w, Wrote H T L (2 * m + s) p.1.1 n w ∧ z = .num n := by
  have hsN : (2 * m + s) % 2 = s := (slot_eq hs).1
  have hrd : Ans.Reads k u.1 (wp u) (ln u) (el u) := hu.reads V hL
  have hv : 2 * m + s < N u := by
    have := (only (Track.mem ht)); simp only [Only, readE] at this
    obtain ⟨-, v', hv', h⟩ := this
    have := congrArg Entry.v h; simp only at this; omega
  have on {v' : Nat} (hv : v' < N u) := reads_on (a := a) V hrd hv
  have lin : line5 (wp u) 0 < line5 (wp u) 1 ∧ line5 (wp u) 1 < line5 (wp u) 2 := by unfold line5; split <;> [skip; split <;> [skip; split <;> [skip; split]]] <;> decide
  obtain ⟨iq, hiq, tq⟩ := Track.Came.all V (.inl ht) (on hv).1 (.inr ⟨rfl, .inr ⟨rfl, lin.1⟩⟩) rfl
  obtain ⟨z', q, hq⟩ := wait_ev V tq (got_act hs) (.of he) hiq
  obtain ⟨n, w, sg, hw, h1, h2, h3⟩ := wrote_seen T V hh hL hL0 hs hb hr hu tq hq
  refine ⟨n, w, hw, ?_⟩
  obtain ⟨ht1, htc, hsh⟩ := hw.shared V
  have hr4 := p.1.1.isLt
  obtain ⟨u0, i1, i0, hu0, hw0, t0, hi0, hev⟩ := id hw
  rw [hsN, ← hu.1] at hev
  have hne : w ≠ e := by rintro rfl; rw [he] at hev; cases hev
  have hww : H.Writes w := by simp [Exec.Writes, acc?, hev, Op.writes]
  have hwi : ¬H.IsInit w := fun ⟨_, _, h⟩ => by rw [h] at hev; cases hev
  have hfe : H.fp e = by_ u.1 (respAt s) 16 := by simp [Exec.fp, he, Ev.fp]
  have hfw : H.fp w = by_ u.1 (respAt s) 16 := by simp [Exec.fp, hev]
  have hwv : H.wv w = .num n := by simp [Exec.wv, acc?, hev]
  have hc : H.Cause w e := .inl (.cross hne h1 h2 (.inl (proxy_own he)) (h3.trans (V.path hq he (.inl hiq))))
  have hn : n < 2 ^ 128 := by
    obtain ⟨_, j, r, h4, h5, h6⟩ := V.he.own_at hi0
    cases h4
    have := V.sched.1 u0 i1 j n (by simpa only [ownAt, h5, Option.bind_some] using h6)
    by_contra hn
    have h7 : (k.prog d).answer n = none := by change clcAnswer k.clusters n = none; unfold clcAnswer; simp only; rw [ite_eq_left (by omega)]
    rw [h7] at this; cases this
  -- a write for a later request comes after whatever has come to the reader's fence
  have onto {m' m1 n' : Nat} {w' : E} (hw' : Wrote H T L (2 * m1 + s) p.1.1 n' w') (hm : m' < m1) : ∃ i' g, T.tag u i' = some (readE k u.1 (wp u) (2 * m' + s) 2 (.fence (.proxy (.sp .shared)))) ∧ H.ev g = .own u (u, i') 0 (.fence (.proxy (.sp .shared))) ∧ H.ProxyFence g g w' ∧
      ∀ z, H.IsMemOp z → (∀ l, H.In z l → H.space l = .shared ∧ H.home l = u.1.val) → H.Along z g w' := by
    obtain ⟨h1, h2, h3⟩ := hw'.shared V
    obtain ⟨u1, i2, i3, h4, h5, h6, h7, h8⟩ := hw'
    obtain ⟨i', g, h9, h10, h11⟩ := given_back T V hh hL hL0 hs hb hr h6 h4 h7 hu hm
    rw [← hu.1] at h2 h3
    exact ⟨i', g, h9, h10, .shared h10 h1 (h2.trans (V.cta_own h10).symm) fun l hl => by rw [V.cta_own h10]; exact h3 l hl, fun z hz hl => (h11 z hz hl).trans ((IssueEdge.base ⟨(obj_unit h8).trans rfl, by simp [issueOf, h8]⟩).along _)⟩
  have hrv := V.ha.read_last (r := e) (x := w) (by simp [Exec.Reads, acc?, he, Op.mapR, Op.reads]) (not_init_own he) hww hwi (hfw.trans hfe.symm)
    (.inr ⟨n, 8, hwv, fun l hl => by rw [hfe] at hl; obtain ⟨p, rfl, -⟩ := mem_by.1 hl; rw [(V.sp_sm _ p).1]; rfl, by rw [hfe]; simpa [by_] using hn⟩) hne hc
    fun {w' l} hww' hwi' hl hle hne1 hne2 => by
      rw [Exec.In, hfe, hu.1] at hle
      obtain ⟨m1, n1, hw'⟩ := wrote_at V hh T hL0 hL hr4 hs hwi' hww' hl hle
      rcases Nat.lt_trichotomy m1 m with hm | rfl | hm
      · left
        obtain ⟨ig, g, tg, hg, h4, h5⟩ := onto hw hm
        have hv1 : 2 * m1 + s < N u := by omega
        obtain ⟨iq1, hiq1, tq1⟩ := Track.Came.all V (.inl tg) (on hv1).1 (.inr ⟨rfl, .inr ⟨rfl, lin.1.trans lin.2⟩⟩) rfl
        obtain ⟨z1, q1, hq1⟩ := wait_ev V tq1 (got_act hs) (.of hg) hiq1
        obtain ⟨n2, w2, sg1, hw2, h6, h7, h8⟩ := wrote_seen T V hh hL hL0 hs hb hr hu tq1 hq1
        obtain rfl := wrote_one V hh hL hr4 hw' hw2
        obtain ⟨-, -, h9⟩ := hw'.shared V
        exact .into (f := sg1) (g := g) hne2 h6 h7 h4 (BasePath.along (h8.trans (V.path hq1 hg (.inl hiq1))) _) (h5 w' (.inr hww') fun l hl => hu.1 ▸ h9 l hl)
      · exact (hne2 (wrote_one V hh hL hr4 hw' hw)).elim
      · right
        obtain ⟨ig, g, tg, hg, h4, h5⟩ := onto hw' hm
        have hlt := (Track.lt_iff V ht tg).2 (.inr ⟨rfl, .inr ⟨rfl, lin.2⟩⟩)
        exact .into (f := e) (g := g) hne1.symm ⟨e, .refl, .refl⟩ (.inl (proxy_own he)) h4 ((V.path he hg (.inl hlt)).along _) (h5 e (.inl (by simp [Exec.Reads, acc?, he, Op.mapR, Op.reads])) fun l hl => by
          rw [Exec.In, hfe] at hl; obtain ⟨p, rfl, -⟩ := mem_by.1 hl; exact V.sp_sm _ _)
  rw [hwv] at hrv
  simpa [Exec.rv, acc?, he, Op.mapR, Op.rv?] using hrv
end
end Lachesis.GemmListener
