import Kernels.GatedDelta.CrossUses
import Kernels.GatedDelta.Relay

/-! # One role's uses of a byte are one thread's

But for the inverses, whose rows pass between threads at barriers, the byte names the thread that a role uses it by. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t t' : Thread k} {e e' : H.E} {l : Loc} {i i' n n' : Nat} {c c' : Cue} {u u' : Use} {B B' : List Cue}

/-- The rows of a warp and the columns that a use of Tensor Memory may touch, each by its first and their number. -/
def Use.box (u : Use) : Nat × Nat × Nat × Nat := match u.part with
  | .span sh m half row col => (row,if sh = .s32x32b then 32 else 16,col,sh.width m half)
  | .rows m w col => (0,m,col,w)
  | _ => (0,32,u.zone.base,u.zone.size*u.zone.depth)

/-- Two uses in one stage, by one lane or in Tensor Memory, that share no byte. -/
def Use.clear (u u' : Use) : Bool := match u.part,u'.part with
  | .half a,.half b | .lanes a,.lanes b => !Nat.beq a b
  | _,_ => u.zone.tensor && (let a := u.box; let b := u'.box
    Nat.ble (a.1+a.2.1) b.1 || Nat.ble (b.1+b.2.1) a.1 || Nat.ble (a.2.2.1+a.2.2.2) b.2.2.1 || Nat.ble (b.2.2.1+b.2.2.2) a.2.2.1)

/-- The buffers that a thread fills again behind another thread's word. -/
def relayed (z : Zone) : Bool := match z with | .key | .query | .value | .beta => true | _ => false

/-- The shape by which the state's warps move a buffer. -/
def Zone.shape : Zone → TcShape
  | .state | .rounded => .s32x32b | .rest | .decayed => .s16x128b | _ => .s16x256b

/-- What a role's uses of a buffer that it writes are like. -/
def ownT (z : Zone) (r : Role) : Test := fun B c u B' c' u' =>
  (Nat.blt (rank z r c.pos) (rank z r c'.pos) == Nat.blt c.pos c'.pos) && Nat.blt u.j z.depth &&
  (u.clear u' || Scene.fit u && Link.self u u' || relayed z && (Nat.beq c.pos c'.pos || !Nat.beq u.j u'.j) || !Nat.beq u.j u'.j && decide (z = .kk)) &&
  match r with
  | .first => !decide (B = First.block false)
  | .second => !decide (B = Second.block false)
  | .loader => !decide (B = Loader.block false) && Nat.beq u.j 0
  | .output => (u.part matches .lanes _)
  | .inverse => (u.part matches .own _)
  | .state => Nat.beq u.j 0 && match u.part with
    | .own _ => decide (z = .output)
    | .span sh _ half row col => decide (sh = z.shape) && Nat.beq (row%8) 0 && Nat.beq (col%8) 0 && (!decide (sh = .s32x32b) || Nat.beq row 0)
    | _ => false

set_option maxRecDepth 100000 in
theorem own_ok : (roles.all fun r => ([.key,.query,.value,.gate,.prod,.beta,.inverse,.weights,.output,.state,.mixed,.rounded,.kk,.solved,.rest,.decayed] : List Zone).all fun z => pairsOf z r r (ownT z r)) = true := by decide +kernel

theorem ownT.get {r : Role} (m : (B,c,u) ∈ usesOf r u.zone) (m' : (B',c',u') ∈ usesOf r u.zone) (w : u.write = true ∨ u'.write = true) : ownT u.zone r B c u B' c' u' = true :=
  pairsOf.get (List.all_eq_true.mp (List.all_eq_true.mp own_ok _ (mem_roles r)) u.zone (by cases u.zone <;> decide)) m m' w


/-! ## From the byte to the thread -/

theorem Use.box.holds {ev : Bool} (hi : u.inside ev = true) (z : u.zone.tensor = true) (ha : u.alloc = false) (h : u.Cells t n l) :
    ∃ r o, r < 128 ∧ l = .cell t.1 r o ∧ u.box.1 ≤ r%32 ∧ r%32 < u.box.1 + u.box.2.1 ∧ u.box.2.2.1 ≤ o ∧ o < u.box.2.2.1 + u.box.2.2.2 := by
  unfold Use.Cells at h
  unfold Use.inside at hi
  unfold Use.box
  dsimp only at h
  split at h <;> rename_i e <;> rw [e] at hi <;> simp only [z,Bool.not_true,Bool.false_and,Bool.false_eq_true,Bool.true_and,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hi
  · rw [ite_eq_left z] at h
    obtain ⟨r,hr,o,ho,rfl⟩ := h
    have m := Nat.mod_lt (n+u.j) (show 0 < u.zone.depth by cases u.zone <;> decide)
    have := Nat.mul_le_mul_left u.zone.size (show (n+u.j)%u.zone.depth + 1 ≤ u.zone.depth from m)
    rw [Nat.mul_add,Nat.mul_one] at this
    unfold Zone.Has at ho
    rw [e]; dsimp only
    exact ⟨r,o,hr,rfl,by omega,by omega,by omega,by omega⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hj
    rename_i sh m half row col
    obtain ⟨⟨⟨⟨-,m4⟩,rw_⟩,-⟩,-⟩ := hi
    have := column_lt (sh := sh) (half := half) (lane := ln t) hj m4
    have low : (sh.off (ln t) j).1 < if sh = .s32x32b then 32 else 16 := by
      have : ln t < 32 := Nat.mod_lt _ (by decide)
      cases sh <;> simp [TcShape.off] <;> omega
    rw [e]; dsimp only
    exact ⟨_,_,by omega,rfl,by omega,by omega,by omega,by omega⟩
  · obtain ⟨r,hr,h0,o,h1,h2,rfl⟩ := h
    rw [e]; dsimp only
    exact ⟨r,o,hr,rfl,by omega,by omega,h1,h2⟩
  · rw [ha] at hi; cases hi

theorem Use.start_eq (z : u.zone = u'.zone) (h : (n+u.j)%u.zone.depth = (n'+u'.j)%u.zone.depth) : u.start n = u'.start n' := by
  unfold Use.start; rw [← z,h]

theorem sm_inj {a b o o' : Nat} (h : sm a o = sm b o') : a = b ∧ o = o' := by simpa [sm,smem] using h

/-- **Clear uses share no byte.** -/
theorem Use.clear.no {ev ev' : Bool} (ok : u.clear u' = true) (hi : u.inside ev = true) (hi' : u'.inside ev' = true) (z : u.zone = u'.zone) (ha : u.alloc = false) (ha' : u'.alloc = false)
    (lane : u.zone.tensor = false → ln t = ln t') (st : (n+u.j)%u.zone.depth = (n'+u'.j)%u.zone.depth) (h : u.Cells t n l) (h' : u'.Cells t' n' l) : False := by
  have go (ok : (u.zone.tensor && (let a := u.box; let b := u'.box
    Nat.ble (a.1+a.2.1) b.1 || Nat.ble (b.1+b.2.1) a.1 || Nat.ble (a.2.2.1+a.2.2.2) b.2.2.1 || Nat.ble (b.2.2.1+b.2.2.2) a.2.2.1)) = true) : False := by
    simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at ok
    obtain ⟨r,o,-,rfl,h⟩ := Use.box.holds hi ok.1 ha h
    obtain ⟨r',o',-,e,h'⟩ := Use.box.holds hi' (z ▸ ok.1) ha' h'
    simp only [Loc.cell.injEq] at e
    obtain ⟨-,rfl,rfl⟩ := e
    omega
  have tens (e : (match u.part with | .half _ | .lanes _ => true | _ => false) = true) : u.zone.tensor = false := by
    unfold Use.inside at hi
    split at hi <;> simp_all
  have sts := Use.start_eq z st
  unfold Use.start at sts
  unfold Use.clear at ok
  split at ok
  · next a b e e' =>
    unfold Use.Cells at h h'
    rw [e] at h; rw [e'] at h'
    dsimp only at h h'
    obtain ⟨o,ho,rfl⟩ := h
    obtain ⟨o',ho',q⟩ := h'
    have := (sm_inj q).2
    have ne : a ≠ b := by rintro rfl; simp at ok
    omega
  · next a b e e' =>
    have := lane (tens (by rw [e]))
    unfold Use.Cells at h h'
    rw [e] at h; rw [e'] at h'
    dsimp only at h h'
    obtain ⟨o,ho,rfl⟩ := h
    obtain ⟨o',ho',q⟩ := h'
    have := (sm_inj q).2
    have ne : a ≠ b := by rintro rfl; simp at ok
    have : ln t < 32 := Nat.mod_lt _ (by decide)
    omega
  · exact go ok

/-- A byte of a thread's own line. -/
theorem Layout.At.byte {L : Layout} {pc : Nat} {v : Use} (h : L.At t.2 n pc v) (hp : u.part = .own pc) (hu : u.Cells t n l) : ∃ r ∈ L.spans t.2 pc, ∃ b < r.2, l = sm t.1 (v.start n + r.1 + b) := by
  unfold Use.Cells at hu
  rw [hp] at hu
  obtain ⟨s,hs,b,hb,rfl⟩ := hu
  rw [h.spans] at hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact ⟨r,hr,b,hb,rfl⟩

theorem thread_eq (hc : t.1 = t'.1) (hw : wp t = wp t') (hl : ln t = ln t') : t = t' := Prod.ext hc (Fin.ext (by unfold wp at hw; unfold ln at hl; omega))

/-- The lane that has a cell. -/
def _root_.Lachesis.TcShape.lane (sh : TcShape) (r c : Nat) : Nat := match sh with
  | .s32x32b => r%32 | .s16x128b => 4*(r%8) + c%4 | _ => 4*(r%8) + c%8/2

theorem cell_lane {z : Zone} {sh : TcShape} {half row col j : Nat} (hs : sh = z.shape) (hr : row%8 = 0) (hc : col%8 = 0) (h0 : (!decide (sh = .s32x32b) || Nat.beq row 0) = true) (hi : row + (if sh = .s32x32b then 32 else 16) ≤ 32) :
    ∀ c r o, Loc.cell c r o = tcCell t sh half row col j → r/32 = wp t%4 ∧ z.shape.lane r o = ln t := by
  intro c r o h
  have : ln t < 32 := Nat.mod_lt _ (by decide)
  unfold tcCell at h
  simp only [Loc.cell.injEq] at h
  obtain ⟨-,rfl,rfl⟩ := h
  rw [← hs]
  have hs' : sh = .s32x32b ∨ sh = .s16x128b ∨ sh = .s16x256b := by rw [hs]; cases z <;> decide
  clear hs
  generalize ln t = L at *
  generalize wp t = W at *
  rcases hs' with rfl | rfl | rfl <;> simp [TcShape.lane,tcColumn,TcShape.off] at h0 hi ⊢ <;> constructor <;> omega

/-- The warps of a role. -/
def _root_.Lachesis.GatedDelta.Role.first' : Role → Nat | .inverse => 0 | .state => 4 | .first => 8 | .loader => 9 | .second => 10 | .output => 11
def _root_.Lachesis.GatedDelta.Role.count : Role → Nat | .inverse | .state => 4 | _ => 1
theorem role_warps {w : Nat} (h : w < 12) : (role w).first' ≤ w ∧ w < (role w).first' + (role w).count := by revert w; decide

/-- **The byte names the thread.** -/
theorem Piece.one (hs : Setup k d) (p : Piece t i n B) (hc : c ∈ B) (hu : u ∈ c.uses) (p' : Piece t' i' n' B') (hc' : c' ∈ B') (hu' : u' ∈ c'.uses) (hz : u.zone = u'.zone) (hr : role (wp t) = role (wp t'))
    (ht : t.1 = t'.1) (w : u.write = true ∨ u'.write = true) (st : (n+u.j)%u.zone.depth = (n'+u'.j)%u.zone.depth) (ex : ¬(role (wp t) = .inverse ∧ u.zone = .inverse)) (h : u.Cells t n l) (h' : u'.Cells t' n' l) : t = t' := by
  have m := mem_usesOf p.mem hc hu
  have m' := mem_usesOf p'.mem hc' hu'
  rw [← hz,← hr] at m'
  have ok := ownT.get m m' w
  have ok' := ownT.get (u := u') (u' := u) (hz ▸ m') (hz ▸ m) w.symm
  unfold ownT at ok ok'
  simp only [Bool.and_eq_true] at ok ok'
  replace ok := ok.2
  replace ok' := ok'.2
  have lone {w0 : Nat} (e : wp t = w0) (e' : wp t' = w0) (h : elected t) (h' : elected t') : t = t' := by
    refine thread_eq ht (e.trans e'.symm) ?_
    unfold elected at h h'
    rw [← h,← h',ht,e,e']
  have sel {b : Prop} [Decidable b] {f : Bool → List Cue} {B : List Cue} (hB : B = f (decide b)) (h : (!decide (B = f false)) = true) : b := by
    by_contra no
    rw [hB,decide_eq_false no] at h; simp at h
  have hw := role_warps (hs.wp_lt t)
  have hw' := role_warps (hs.wp_lt t')
  obtain ⟨ev,even,ins⟩ := p.inside
  obtain ⟨ev',even',ins'⟩ := p'.inside
  have hi := ins c hc u hu
  have hi' := ins' c' hc' u' hu'
  have ha : u.alloc = false := by have := (p.plain hc hu).1; unfold Scene.fit at this; simp at this; exact this.1.1.1
  have ha' : u'.alloc = false := by have := (p'.plain hc' hu').1; unfold Scene.fit at this; simp at this; exact this.1.1.1
  have sts := Use.start_eq hz st
  rw [← hr] at hw'
  generalize e : role (wp t) = r at ok ok' hr hw hw' ex m m'
  cases r with
  | first =>
    simp only [Role.first',Role.count] at hw hw'
    have b : B = First.block (decide (elected t)) := by cases p <;> first | rfl | exact absurd (e.symm.trans ‹role (wp t) = _›) (by decide)
    have b' : B' = First.block (decide (elected t')) := by cases p' <;> first | rfl | exact absurd (hr.trans ‹role (wp t') = _›) (by decide)
    exact lone (w0 := 8) (by omega) (by omega) (sel b ok) (sel b' ok')
  | second =>
    simp only [Role.first',Role.count] at hw hw'
    exact lone (w0 := 10) (by omega) (by omega) (sel (p.of_second e) ok) (sel (p'.of_second hr.symm) ok')
  | loader =>
    simp only [Role.first',Role.count] at hw hw'
    simp only [Bool.and_eq_true] at ok ok'
    have b : B = Loader.block (decide (elected t)) := by cases p <;> first | rfl | exact absurd (e.symm.trans ‹role (wp t) = _›) (by decide)
    have b' : B' = Loader.block (decide (elected t')) := by cases p' <;> first | rfl | exact absurd (hr.trans ‹role (wp t') = _›) (by decide)
    exact lone (w0 := 9) (by omega) (by omega) (sel b ok.1) (sel b' ok'.1)
  | output =>
    simp only [Role.first',Role.count] at hw hw'
    refine thread_eq ht (by omega) ?_
    have get {u : Use} (h : (u.part matches .lanes _) = true) : ∃ q, u.part = .lanes q := by split at h; exacts [⟨_,‹_›⟩,by cases h]
    obtain ⟨q,q1⟩ := get ok
    obtain ⟨q',q1'⟩ := get ok'
    unfold Use.Cells at h h'
    rw [q1] at h; rw [q1'] at h'
    dsimp only at h h'
    unfold Use.start at sts
    obtain ⟨o,ho,rfl⟩ := h
    obtain ⟨o',ho',q⟩ := h'
    have := (sm_inj q).2
    have : ln t < 32 := Nat.mod_lt _ (by decide)
    have : ln t' < 32 := Nat.mod_lt _ (by decide)
    omega
  | inverse =>
    simp only [Role.first',Role.count] at hw hw'
    have get {u : Use} (h : (u.part matches .own _) = true) : ∃ q, u.part = .own q := by split at h; exacts [⟨_,‹_›⟩,by cases h]
    obtain ⟨q,q1⟩ := get ok
    obtain ⟨q',q1'⟩ := get ok'
    obtain ⟨eB,two,-⟩ := p.of_inverse e
    obtain ⟨eB',two',-⟩ := p'.of_inverse hr.symm
    subst eB eB'
    have lt : t.2.val < 128 := by unfold wp at hw; omega
    have lt' : t'.2.val < 128 := by unfold wp at hw'; omega
    obtain ⟨rfl,-,z | ⟨-,mw⟩⟩ := Inverse.owns (by omega) c hc u hu q q1
    · exact (ex ⟨rfl,z.1⟩).elim
    obtain ⟨rfl,-,z | ⟨-,mw'⟩⟩ := Inverse.owns (by omega) c' hc' u' hu' q' q1'
    · exact (ex ⟨rfl,hz.trans z.1⟩).elim
    have thread {t : Thread k} {pc : Nat} (lt : t.2.val < 128) (mw : pc ∈ Inverse.weighs) {r : Nat × Nat} (hr : r ∈ Inverse.layout.spans t.2 pc) {b : Nat} (hb : b < r.2) :
        Inverse.threadAt 0 1941 ((r.1+b)/2) = t.2 := by
      have ck := List.all_eq_true.mp (List.all_eq_true.mp Inverse.weighed_ok t.2.val (List.mem_range.mpr lt)) pc mw
      simp only [Bool.and_eq_true] at ck
      have w := List.all_eq_true.mp ck.1 r hr
      have one : ∀ pc ∈ Inverse.weighs, Inverse.single pc = true ∧ Inverse.phase pc = 6 := by decide +kernel
      have f := ck.2
      unfold Inverse.threadOk at f
      rw [(one pc mw).1] at f
      have f := List.all_eq_true.mp (List.all_eq_true.mp f r hr) (b/2) (List.mem_range.mpr (by simp at w; omega))
      simp only [Bool.and_eq_true,Nat.beq_eq] at w f
      rw [← f]
      unfold Inverse.threadAt
      rw [(one pc mw).2,show Inverse.phase 1941 = 6 by decide +kernel,show (r.1+b)/2 = r.1/2+b/2 by omega]
      rfl
    obtain ⟨r,hr1,b,hb,rfl⟩ := (Inverse.laid lt two c hc u hu q1).byte q1 h
    obtain ⟨r',hr1',b',hb',q⟩ := (Inverse.laid lt' two' c' hc' u' hu' q1').byte q1' h'
    have := (sm_inj q).2
    refine Prod.ext ht (Fin.ext ?_)
    rw [← thread lt mw hr1 hb,← thread lt' mw' hr1' hb',show r.1+b = r'.1+b' by omega]
  | state =>
    simp only [Role.first',Role.count] at hw hw'
    simp only [Bool.and_eq_true,Nat.beq_eq] at ok ok'
    obtain ⟨j0,ok⟩ := ok
    obtain ⟨j0',ok'⟩ := ok'
    have lt : 128 ≤ t.2.val ∧ t.2.val < 256 := by unfold wp at hw; omega
    have lt' : 128 ≤ t'.2.val ∧ t'.2.val < 256 := by unfold wp at hw'; omega
    split at ok
    · next pc q1 =>
      have z := of_decide_eq_true ok
      split at ok'
      · next pc' q1' =>
        obtain ⟨-,-,no | ⟨-,mw,-⟩⟩ := State.owns (e ▸ p.mem) c hc u hu pc q1
        · rw [z] at no; cases no.1
        obtain ⟨-,-,no | ⟨-,mw',-⟩⟩ := State.owns (hr.symm ▸ p'.mem) c' hc' u' hu' pc' q1'
        · rw [← hz,z] at no; cases no.1
        have thread {t : Thread k} {pc : Nat} (lt : 128 ≤ t.2.val ∧ t.2.val < 256) (mw : pc ∈ State.rowed') {r : Nat × Nat} (hr : r ∈ State.layout.spans t.2 pc) {b : Nat} (hb : b < r.2) :
            128 + State.threadAt ((r.1+b)/2) = t.2 := by
          have ck := State.checked (p := t.2.val-128) (by omega)
          unfold State.checks at ck
          simp only [Bool.and_eq_true] at ck
          have ck := List.all_eq_true.mp ck.2 pc mw
          unfold State.writeOk at ck
          rw [show 128 + (t.2.val-128) = t.2.val by omega] at ck
          have w := List.all_eq_true.mp ck r hr
          simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at w
          rw [show (r.1+b)/2 = r.1/2 by omega,w.2]; omega
        have L := ((State.laid (n := n) lt).2 pc mw).byte q1 h
        have L' := ((State.laid (n := n') lt').2 pc' mw').byte q1' h'
        obtain ⟨r,hr1,b,hb,rfl⟩ := L
        obtain ⟨r',hr1',b',hb',q⟩ := L'
        have := (sm_inj q).2
        unfold Use.start at sts this
        rw [← hz,z,j0,j0'] at sts
        simp only at this
        refine Prod.ext ht (Fin.ext ?_)
        rw [← thread lt mw hr1 hb,← thread lt' mw' hr1' hb',show r.1+b = r'.1+b' by omega]
      · next q1' =>
        unfold Use.inside at hi'
        rw [q1',← hz,z] at hi'
        cases hi'
      · cases ok'
    · next sh _ half row col q1 =>
      split at ok'
      · next pc' q1' =>
        unfold Use.inside at hi
        rw [q1,hz,of_decide_eq_true ok'] at hi
        cases hi
      · next sh' _ half' row' col' q1' =>
        simp only [Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at ok ok'
        unfold Use.Cells at h h'
        rw [q1] at h; rw [q1'] at h'
        have low {e : Bool} {u : Use} {sh m half row col} (h : u.inside e = true) (q : u.part = .span sh m half row col) : row + (if sh = .s32x32b then 32 else 16) ≤ 32 := by
          unfold Use.inside at h
          rw [q] at h
          simp only [Bool.and_eq_true,Nat.ble_eq] at h
          exact h.1.1.2
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        obtain ⟨j',hj',q⟩ := List.mem_map.mp h'
        have a := cell_lane (z := u.zone) (t := t) (half := half) (j := j) ok.1.1.1 ok.1.1.2 ok.1.2 ok.2 (low hi q1)
        have a' := cell_lane (z := u'.zone) (t := t') (half := half') (j := j') ok'.1.1.1 ok'.1.1.2 ok'.1.2 ok'.2 (low hi' q1')
        have a := a _ _ _ rfl
        have a' := a' _ _ _ q.symm
        rw [← hz] at a'
        exact thread_eq ht (by have := a.1.symm.trans a'.1; omega) (a.2.symm.trans a'.2)
      · cases ok'
    · cases ok

/-! ## In a thread's own order -/

theorem usesOf.role {r : Role} {z : Zone} (h : (B,c,u) ∈ usesOf r z) : u.zone = z ∧ B ∈ texts r ∧ c ∈ B ∧ u ∈ c.uses := by
  obtain ⟨B,hB,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp h
  obtain ⟨u,hu,h⟩ := List.mem_map.mp h
  cases h
  have := List.mem_filter.mp hu
  exact ⟨by simpa using this.2,hB,hc,this.1⟩

/-- The inverse's and the first products' warps count by two. -/
theorem Piece.even (p : Piece t i n B) (r : role (wp t) = .inverse ∨ role (wp t) = .first) : n%2 = 0 := by
  have := prior_even k t.1 i
  cases p with
  | first | inverse => omega
  | opening r' _ | closing r' _ | state r' _ _ | second r' _ _ | loader r' _ _ | early r' _ _ | fetch r' _ _ | send r' _ _ => rw [r'] at r; exact absurd r (by decide)

/-- At one chunk of a stage a role's uses count from one chunk. -/
theorem Piece.chunk (p : Piece t i n B) (hc : c ∈ B) (hu : u ∈ c.uses) (p' : Piece t' i' n' B') (hc' : c' ∈ B') (hu' : u' ∈ c'.uses) (hr : role (wp t) = role (wp t')) (ht : t.1 = t'.1) (hz : u.zone = u'.zone) (hn : n+u.j = n'+u'.j) :
    n = n' ∧ u.j = u'.j := by
  have e : (roles.all fun r => (texts r).all fun B => B.all fun c => c.uses.all fun u => match r with | .inverse | .first => Nat.ble u.j 1 | .output => true | _ => Nat.beq u.j 0) = true := by decide +kernel
  have get {t : Thread k} {i n B c} {u : Use} (p : Piece t i n B) (hc : c ∈ B) (hu : u ∈ c.uses) := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ (mem_roles (role (wp t)))) B p.mem) c hc) u hu
  have h := get p hc hu
  have h' := get p' hc' hu'
  rw [← hr] at h'
  have out {t : Thread k} {i n B c} {u : Use} (p : Piece t i n B) (hc : c ∈ B) (hu : u ∈ c.uses) (r : role (wp t) = .output) :
      u.zone = .output ∧ u.j = 0 ∨ u.zone ≠ .output ∧ prior k t.1 i ≤ n + u.j ∧ n + u.j < prior k t.1 i + chunks k t.1 i ∧ (n = prior k t.1 i ∧ u.j < 4 ∨ prior k t.1 i ≤ n ∧ u.j = 4) := by
    have js (a b : Nat) : ∀ c ∈ Output.fetchCues a b, ∀ u ∈ c.uses, u.j = b ∧ u.zone ≠ .output := by simp [Output.fetchCues,Output.entry]
    have js' : ∀ c ∈ Output.sendCues, ∀ u ∈ c.uses, u.zone = .output ∧ u.j = 0 := by simp [Output.sendCues,Output.leaving]
    cases p with
    | early _ hi ha => have := js _ _ c hc u hu; exact .inr ⟨this.2,by omega,by omega,by omega⟩
    | fetch _ hi ha => have := js _ _ c hc u hu; exact .inr ⟨this.2,by omega,by omega,by omega⟩
    | send _ hi ha => exact .inl (js' c hc u hu)
    | opening r' _ | closing r' _ | inverse r' _ _ | state r' _ _ | first r' _ _ | second r' _ _ | loader r' _ _ => exact absurd (r.symm.trans r') (by decide)
  generalize e' : role (wp t) = r at h h' hr
  cases r with
  | inverse => have := (p.of_inverse e').2.1; have := (p'.of_inverse hr.symm).2.1; simp at h h'; omega
  | first =>
    have := p.even (.inr e'); have := p'.even (.inr hr.symm); simp at h h'; omega
  | output =>
    have a := out p hc hu e'
    have a' := out p' hc' hu' hr.symm
    rw [← hz,← ht] at a'
    rcases a with ⟨z,_⟩ | ⟨z,h1,h2,h3⟩ <;> rcases a' with ⟨z',_⟩ | ⟨z',h1',h2',h3'⟩
    · omega
    · exact (z' z).elim
    · exact (z z').elim
    · obtain rfl : i = i' := Nat.le_antisymm (task_mono h1 h2' (by omega)) (task_mono h1' h2 (by omega))
      omega
  | state | second | loader => simp at h h'; omega

theorem Zone.Holds.data {z : Zone} {c : Fin k.nctas} {o : Nat} (h : z.Holds c n o l) : Data l := by
  cases e : z.tensor with
  | true => obtain ⟨r,-,rfl⟩ := h.cell e; trivial
  | false =>
    rw [h.byte e]
    refine ⟨rfl,?_⟩
    have := h.has.1
    have b : 1024 ≤ z.base := by revert e; cases z <;> decide
    omega

namespace Scene.Uses

theorem writes (U : σ.Uses e l t i n c u) (w : H.X.Writes e) : u.write = true := by
  obtain ⟨_,_,_,_,-,T,N⟩ := U.spot
  exact N.2.2.2.1 (T.writes.mp w)

theorem cells (U : σ.Uses e l t i n c u) : u.Cells t n l := by
  obtain ⟨_,_,_,_,-,T,N⟩ := U.spot
  exact N.2.2.2.2 l (by rw [← T.bytes]; exact U.at_)

/-- **At one chunk** one thread's uses stand in the order of its lines, or are one operation's of which one adds to what it reads. -/
theorem alone_same (hσ : σ.lines = scriptOf) (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t i' n' c' u') (p : Piece t i n B) (hc : c ∈ B) (p' : Piece t i' n' B') (hc' : c' ∈ B')
    (hz : u.zone = u'.zone) (w : H.X.Writes e ∨ H.X.Writes e') (ne : e ≠ e') (hn : n+u.j = n'+u'.j) :
    rank u.zone (role (wp t)) c.pos < rank u.zone (role (wp t)) c'.pos ∧ H.X.Cause e e' ∨ rank u.zone (role (wp t)) c'.pos < rank u.zone (role (wp t)) c.pos ∧ H.X.Cause e' e ∨
      c.pos = c'.pos ∧ H.X.SameUnit e e' ∧ (H.X.operand? e = some .acc ∨ H.X.operand? e' = some .acc) := by
  obtain ⟨rfl,jj⟩ := p.chunk hc U.use p' hc' U'.use rfl rfl hz hn
  have m := mem_usesOf p.mem hc U.use
  have m' := mem_usesOf p'.mem hc' U'.use
  have wu : u.write = true ∨ u'.write = true := w.imp (U.writes ·) (U'.writes ·)
  have go {e e' : H.E} {i i' : Nat} {c c' : Cue} {u u' : Use} {B B' : List Cue} (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t i' n c' u') (p : Piece t i n B) (hc : c ∈ B) (p' : Piece t i' n B') (hc' : c' ∈ B')
      (hz : u.zone = u'.zone) (jj : u.j = u'.j) (w : u.write = true ∨ u'.write = true) (lt : c.pos < c'.pos) :
      rank u.zone (role (wp t)) c.pos < rank u.zone (role (wp t)) c'.pos ∧ H.X.Cause e e' := by
    have ok := ownT.get (mem_usesOf p.mem hc U.use) (hz ▸ mem_usesOf p'.mem hc' U'.use) w
    unfold ownT at ok
    simp only [Bool.and_eq_true,Bool.or_eq_true] at ok
    obtain ⟨⟨⟨rk,-⟩,ok⟩,-⟩ := ok
    refine ⟨by have := beq_iff_eq.mp rk; rw [Nat.blt_eq.mpr lt] at this; exact Nat.blt_eq.mp this,?_⟩
    have f := (p.plain hc U.use).1
    have f' := (p'.plain hc' U'.use).1
    rcases ok with ((ok | ok) | ok) | ok
    · obtain ⟨_,_,ins⟩ := p.inside
      obtain ⟨_,_,ins'⟩ := p'.inside
      have al {u : Use} (f : Scene.fit u = true) : u.alloc = false := by unfold Scene.fit at f; simp at f; exact f.1.1.1
      exact (Use.clear.no ok (ins c hc u U.use) (ins' c' hc' u' U'.use) hz (al f) (al f') (fun _ => rfl) (by rw [jj]) U.cells U'.cells).elim
    · exact U.self U' f f' (by rw [hz]) (.inr ⟨rfl,lt⟩) ok.2
    · simp only [Bool.not_eq_true',Nat.beq_eq] at ok
      rcases ok.2 with h | h
      · omega
      · rw [jj] at h; simp at h
    · rw [jj] at ok; simp at ok
  rcases Nat.lt_trichotomy c.pos c'.pos with lt | eq | gt
  · exact .inl (go U U' p hc p' hc' hz jj wu lt)
  · refine .inr (.inr ⟨eq,?_⟩)
    obtain ⟨r,b,x,τ,A,T,N⟩ := id U.spot
    obtain ⟨r',b',x',τ',A',T',N'⟩ := id U'.spot
    -- one line of the script, and one record
    obtain rfl : r = r' := by
      rcases Nat.lt_trichotomy r r' with h | h | h
      · have := index A.cue A'.cue h; unfold Before at this; dsimp only at this; omega
      · exact h
      · have := index A'.cue A.cue h; unfold Before at this; dsimp only at this; omega
    have cues := Option.some.inj (A.cue.symm.trans A'.cue)
    cases cues
    have data : Data l := by
      obtain ⟨o,ho⟩ := U.holds p hc (by have := (p.plain hc U.use).1; unfold Scene.fit at this; simp at this; exact this.1.1.1)
      exact ho.data
    have tight : ¬Line.Loose (i,n,c) := fun h => by
      rcases wu with w | w
      · have := h.2 u U.use; rw [w] at this; cases this
      · have := h.2 u' U'.use; rw [w] at this; cases this
    have single {b b' : Nat} {x : Tree.Item} {τ : Touch} {e : H.E} (A : σ.At t r b (i,n,c) x) (T : Touches H e t b x.recd τ) (he : H.X.In e l) (s' : σ.spot t b' = r) : ¬b < b' := fun lt => by
      rcases (σ.placed t).moves A.tag (by rw [A.spot]; exact A.cue) tight with idle | mv
      · exact idle.2 _ T.mem l (by rw [← T.bytes]; exact he) data.seen
      · have := (σ.placed t).mono (show b+1 ≤ b' from lt)
        rw [A.spot] at mv; omega
    obtain rfl : b = b' := Nat.le_antisymm (Nat.le_of_not_lt (single A' T' U'.at_ A.spot)) (Nat.le_of_not_lt (single A T U.at_ A'.spot))
    cases Option.some.inj (Option.some.inj (A.tag.symm.trans A'.tag))
    have acc : τ.operand = some .acc ∨ τ'.operand = some .acc := by
      refine (Lachesis.GatedDelta.apart T T' ne A.fits.uses.apart A.fits.uses.one l data (by rw [← T.bytes]; exact U.at_) (by rw [← T'.bytes]; exact U'.at_)).resolve_left fun ⟨h,h'⟩ => ?_
      rcases w with w | w
      · rw [T.writes.mp w] at h; cases h
      · rw [T'.writes.mp w] at h'; cases h'
    refine ⟨?_,by rw [T.operand,T'.operand]; exact acc⟩
    have units : ∀ v ∈ c.uses, v.how ≠ none := by
      have e : (roles.all fun r => (texts r).all fun B => B.all fun c => !(c.uses.any fun u => decide (u.operand = some .acc)) || c.uses.all fun u => u.how.isSome) = true := by decide +kernel
      have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ (mem_roles (role (wp t)))) B p.mem) c hc
      have any : (c.uses.any fun u => decide (u.operand = some .acc)) = true := by
        rcases acc with a | a
        · exact List.any_eq_true.mpr ⟨u,U.use,decide_eq_true (N.2.2.1.symm.trans a)⟩
        · exact List.any_eq_true.mpr ⟨u',U'.use,decide_eq_true (N'.2.2.1.symm.trans a)⟩
      rw [any] at h
      intro v hv no
      have := List.all_eq_true.mp h v hv
      rw [no] at this; cases this
    have issue {e : H.E} {τ : Touch} {u : Use} (T : Touches H e t b x.recd τ) (hu : u ∈ c.uses) (hh : τ.how = u.how) (f : Scene.fit u = true) : ∃ s y, H.X.ev e = .unit s y ∧ name H s = .own t b 0 0 := by
      rcases T.stands with ⟨_,_,_,-,-,rfl⟩ | ⟨v,j,a,hn,ha,rfl⟩
      · exact (units u hu hh.symm).elim
      obtain ⟨s,y,he,-⟩ := T.unit rfl (fun h => by unfold Scene.fit at f; simp only [Bool.and_eq_true,decide_eq_true_eq] at f; exact f.1.1.2 (hh.symm.trans (congrArg some h)))
      have z : v = 0 := by
        obtain ⟨st,hst,-⟩ := Option.bind_eq_some_iff.mp ha
        have := (List.getElem?_eq_some_iff.mp hst).1; have := A.fits.uses.one; omega
      subst z
      obtain ⟨_,_,_,_,_,_,hn',-,-,hs,-⟩ := Prog.unit_name (Protocol.names H) he
      have hn' := hn.symm.trans hn'
      cases hn'
      exact ⟨s,y,he,hs⟩
    obtain ⟨s,y,he,hs⟩ := issue T U.use N.2.1 (p.plain hc U.use).1
    obtain ⟨s',y',he',hs'⟩ := issue T' U'.use N'.2.1 (p'.plain hc' U'.use).1
    obtain rfl := name_inj H (hs.trans hs'.symm)
    exact ⟨s,by simp [issueOf,he],by simp [issueOf,he']⟩
  · exact .inr (.inl (by rw [hz]; exact go U' U p' hc' p hc hz.symm jj.symm wu.symm gt))

/-- **At a later chunk** one thread's use is later, but for the buffers that it fills behind another thread's word. -/
theorem alone_next (U : σ.Uses e l t i n c u) (U' : σ.Uses e' l t i' n' c' u') (p : Piece t i n B) (hc : c ∈ B) (p' : Piece t i' n' B') (hc' : c' ∈ B')
    (hz : u.zone = u'.zone) (w : H.X.Writes e ∨ H.X.Writes e') (hn : n+u.j < n'+u'.j) (st : (n+u.j)%u.zone.depth = (n'+u'.j)%u.zone.depth) (nr : relayed u.zone = false) : n < n' ∧ H.X.Cause e e' := by
  have wu : u.write = true ∨ u'.write = true := w.imp (U.writes ·) (U'.writes ·)
  have m := mem_usesOf p.mem hc U.use
  have m' := mem_usesOf p'.mem hc' U'.use
  have ok := ownT.get m (hz ▸ m') wu
  have ok' := ownT.get (u := u') (u' := u) m' (hz ▸ m) wu.symm
  unfold ownT at ok ok'
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,nr,Bool.false_eq_true,false_and,or_false] at ok ok'
  obtain ⟨⟨⟨-,dq⟩,ok⟩,-⟩ := ok
  have dp := ok'.1.1.2
  rw [← hz] at dp
  have less : n < n' := by
    have h1 := Nat.div_add_mod (n+u.j) u.zone.depth
    have h2 := Nat.div_add_mod (n'+u'.j) u.zone.depth
    rw [← st] at h2
    have : (n+u.j)/u.zone.depth < (n'+u'.j)/u.zone.depth := by
      by_contra ge
      have := Nat.mul_le_mul_left u.zone.depth (Nat.le_of_not_lt ge)
      omega
    have := Nat.mul_le_mul_left u.zone.depth (show (n+u.j)/u.zone.depth + 1 ≤ (n'+u'.j)/u.zone.depth from this)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  refine ⟨less,?_⟩
  have f := (p.plain hc U.use).1
  have f' := (p'.plain hc' U'.use).1
  rcases ok with (ok | ok) | ok
  · obtain ⟨_,_,ins⟩ := p.inside
    obtain ⟨_,_,ins'⟩ := p'.inside
    have al {u : Use} (f : Scene.fit u = true) : u.alloc = false := by unfold Scene.fit at f; simp at f; exact f.1.1.1
    exact (Use.clear.no ok (ins c hc u U.use) (ins' c' hc' u' U'.use) hz (al f) (al f') (fun _ => rfl) st U.cells U'.cells).elim
  · exact U.self U' f f' (by rw [hz]) (.inl less) ok.2
  · simp only [Bool.not_eq_true',decide_eq_true_eq] at ok
    have dp' : u.j < u.zone.depth := dq
    have ne := Nat.ne_of_beq_eq_false ok.1
    have ev : ∀ {i n B}, Piece t i n B → n%2 = 0 := fun q => q.even (by
      have e : (roles.all fun r => decide (r = .inverse ∨ r = .first) || (usesOf r .kk).isEmpty) = true := by decide +kernel
      have := List.all_eq_true.mp e _ (mem_roles (role (wp t)))
      rw [Bool.or_eq_true,decide_eq_true_eq] at this
      refine this.resolve_right fun h => ?_
      rw [ok.2] at m
      rw [List.isEmpty_iff.mp h] at m; cases m)
    have := ev p; have := ev p'
    rw [ok.2] at st dp dp'
    simp only [Zone.depth,Zone.place] at st dp dp'
    omega

end Scene.Uses
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Piece.one
#print axioms Lachesis.GatedDelta.Scene.Uses.alone_same
#print axioms Lachesis.GatedDelta.Scene.Uses.alone_next
