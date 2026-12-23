import Proofs.Exist.TailTimeline
import Proofs.Kit.Loops

/-!
# The leader's allocation

The even leader has to find one base in both free sets. If it can,
it takes the units before testing the hand-over byte. A full byte can
stop it there. A later grant may consume more room, but cannot give
back room to a grant already blocked.
-/

namespace Lachesis.Exist.Lane

variable {Th Cta Clu L R : Type}
  {P : Prog Th Cta Clu L R} {t : Th} {M N : Mem L} {b k : Nat} {l : L}

def Available (M : Mem L) (l : L) (b k : Nat) : Prop :=
  ∃ s, (M l).2 = .tmem s ∧ s.fits b k

theorem Available.before (typed : Typed P M) (less : Consumes P M N) (word : Allocator P l)
    (h : Available N l b k) : Available M l b k := by
  obtain ⟨s,hs⟩ := typed l word
  obtain ⟨s',hs',le⟩ := less l word s hs
  obtain ⟨v,hv,he⟩ := h
  obtain rfl := Val.tmem.inj (hv.symm.trans hs')
  exact ⟨s,hs,le _ _ he⟩

variable [DecidableEq L] [DecidableEq R]

def CanGrant (P : Prog Th Cta Clu L R) (t : Th) (M : Mem L) (k : Nat) : Prop :=
  match (P.env t).pair with
  | none => ∃ l, (P.env t).alloc = some l ∧ ∃ b, Available M l b k
  | some p =>
    if ((P.env t).rank (P.env t).window).any (· % 2 == 1) then
      ∃ b, Mem.Read P.space M [p.hand] (.num (b+1)) ∧
        (Cond.cmp .ne 8 false 0 false).eval (.num (b+1)) = some true
    else
      Mem.Read P.space M [p.hand] (.num 0) ∧
      ∃ l r, (P.env t).alloc = some l ∧ p.peer l = some r ∧
        ∃ b, Available M l b k ∧ Available M r b k

omit [DecidableEq L] [DecidableEq R] in
theorem CanGrant.before {zone : Set L} (typed : Typed P M) (ret : Retains P zone M N)
    (h : CanGrant P t N k) : CanGrant P t M k := by
  unfold CanGrant at *
  cases hp : (P.env t).pair with
  | none =>
    rw [hp] at h
    obtain ⟨l,ha,b,hb⟩ := h
    exact ⟨l,ha,b,hb.before typed ret.less ⟨t,l,ha,.inl rfl⟩⟩
  | some p =>
    rw [hp] at h
    have eq : ∀ l ∈ [p.hand], N l = M l := by
      intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact ret.keep _ (.inr (.inr ⟨t,p,hp,rfl⟩))
    dsimp only at h ⊢
    split at h
    · rename_i ho
      rw [ite_eq_left ho]
      obtain ⟨b,hb,ne⟩ := h
      exact ⟨b,hb.congr eq,ne⟩
    · rename_i ho
      rw [ite_eq_right ho]
      obtain ⟨read,l,r,ha,hr,b,hb,hb'⟩ := h
      exact ⟨read.congr eq,l,r,ha,hr,b,hb.before typed ret.less ⟨t,l,ha,.inl rfl⟩,
        hb'.before typed ret.less ⟨t,l,ha,.inr ⟨p,hp,hr⟩⟩⟩

omit [DecidableEq L] in
theorem allocator_read {s : TmemState} {d : L → Space} (h : (M l).2 = .tmem s) :
    Mem.Read d M [l] (.tmem s) := by
  rw [← h]
  exact Mem.read_obj (List.mem_singleton_self _) (by rw [h]; rfl)

/-- On either side of a hand-over, a successful numeric read supplies
the value the step actually needs. An object cannot pass the test. -/
private theorem hand_read [Fintype Th] [DecidableEq Cta] [DecidableEq Clu]
    (fit : Fit P) (word : Hand P l) (M : Mem L) :
    (Mem.Read P.space M [l] (.num 0) ∨
      ∃ v, Mem.Read P.space M [l] v ∧
        ((Cond.cmp .eq 8 false 0 false).eval v == some true) = false) ∧
    ((∃ b, Mem.Read P.space M [l] (.num (b+1)) ∧
      (Cond.cmp .ne 8 false 0 false).eval (.num (b+1)) = some true) ∨
      ∃ v, Mem.Read P.space M [l] v ∧
        ((Cond.cmp .ne 8 false 0 false).eval v == some true) = false) := by
  by_cases ho : (M l).2.obj
  · have read : Mem.Read P.space M [l] (M l).2 := Mem.read_obj (List.mem_singleton_self _) ho
    refine ⟨.inr ⟨_,read,?_⟩,.inr ⟨_,read,?_⟩⟩ <;>
      cases he : (M l).2 <;> simp_all only [Val.obj,Cond.eval] <;> first | rfl | contradiction
  have width : ∀ x ∈ [l], (P.space x).bits = 8 := by simp [fit.hand word]; rfl
  obtain ⟨n,hn,hr,_⟩ := Mem.pick_small (M := M) width (by simpa using ho)
  have small : n < 2^8 := by simpa [fit.hand word,Space.bits] using hn
  cases n with
  | zero => exact ⟨.inl hr,.inr ⟨_,hr,rfl⟩⟩
  | succ n =>
    refine ⟨.inr ⟨_,hr,?_⟩,.inl ⟨n,hr,?_⟩⟩ <;>
      simp only [Cond.eval_cmp,Cmp.on,Cmp.test,Nat.mod_eq_of_lt small, Bool.false_eq_true,ite_false] <;> simp <;> omega

private theorem in_range {s : TmemState} (h : s.fits b k) : b+k ≤ allocUnits := by
  simp only [TmemState.fits,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2

private theorem can_take {s : TmemState} (hk : 0 < k) (h : s.fits b k) : Val.commonRoom [.tmem s] k := by
  have := in_range h
  exact List.any_eq_true.mpr ⟨b,List.mem_range.mpr (by omega),by simp [h]⟩

private def take (M : Mem L) (l : L) (s : TmemState) (b k : Nat) : Mem L :=
  M.put [l] (((Upd.alloc b k).eval (.tmem s)).getD (.tmem s))

omit [DecidableEq R] in
private theorem update_word {s : TmemState} (hk : 0 < k) (hs : (M l).2 = .tmem s)
    (h : s.fits b k) :
    Effect.Ok P.space M (effect Empty.elim (⟨[l],.rmw .weak (.alloc b k) (some (.wait (.room k)))
      (.tmem s)⟩ : Access L Empty .thread)) ∧ Consumes P M (take M l s b k) := by
  refine ⟨⟨?_,fun _ => beq_iff_eq.mpr (show (Cond.room k).eval (.tmem s) = some true by
    simp [Cond.eval,can_take hk h])⟩,?_⟩
  · intro v hv
    obtain rfl : Val.tmem s = v := Option.some.inj hv
    exact allocator_read hs
  · intro m _ u hu
    by_cases eq : m = l
    · subst m
      obtain rfl := Val.tmem.inj (hu.symm.trans hs)
      simpa only [take,Mem.put,List.mem_singleton,ite_true] using Occupancy.take hk h
    exact ⟨u,by simp [take,Mem.put,eq,hu],fun _ _ x => x⟩

/-- A grant can write the allocator and data, never a meeting word. -/
def Filled (P : Prog Th Cta Clu L R) (M : Mem L) (use : List (List (Ev L)) → Prop) : Prop :=
  ∃ ys, use ys ∧ Scan P.space M (rows ys).flatten ∧
    let N := (rows ys).flatten.foldl Effect.advance M
    ∀ l, P.space l = .res → ¬Allocator P l → N l = M l

/-- Only a wait for the hand-over byte can have work before it. -/
def Held (P : Prog Th Cta Clu L R) (M : Mem L) (use : List (List (Ev L)) → Prop) : Prop :=
  ∃ ys i, use ys ∧ i < ys.length ∧
    let es := ((rows ys).take i).flatten
    let N := es.foldl Effect.advance M
    Scan P.space M es ∧ Consumes P M N ∧ (∀ l, ¬Mutable P l → N l = M l) ∧
      ∀ Z, Retains P ∅ N Z → ∀ zs, Clean zs → Stalled P.space Z ⟨ys ++ zs,[]⟩ i

variable {use : List (List (Ev L)) → Prop}

omit [DecidableEq R] in
private theorem Held.now {ys : List (List (Ev L))} (hy : use ys) (ne : ys ≠ [])
    (wait : ∀ Z, Retains P ∅ M Z → ∀ zs, Clean zs → Stalled P.space Z ⟨ys ++ zs,[]⟩ 0) :
    Held P M use := by
  exact ⟨ys,0,hy,List.length_pos_iff.mpr ne,trivial,Consumes.same (fun _ _ => rfl),
    fun _ _ => rfl,wait⟩

omit [DecidableEq R] in
private theorem one (typed : Typed P M) {ld : List L}
    (word : Allocator P l) (size : 0 < k ∧ k ≤ allocUnits)
    (data : ∀ x ∈ ld, P.space x ≠ .res)
    (choose : ∀ b, b + k ≤ allocUnits → ∃ cs, (∀ x ∈ cs, Cell P x) ∧
      ∀ v u : Val, v.fits b k → use [[grantWord l b k v], mark cs b k u, publish ld b]) :
    ((∃ b, Available M l b k) → Filled P M use) ∧
    (¬(∃ b, Available M l b k) → Held P M use) := by
  constructor
  · rintro ⟨b,s,hs,hb⟩
    obtain ⟨cs,cell,make⟩ := choose b (in_range hb)
    let A := take M l s b k
    obtain ⟨v,read⟩ := Mem.read_exists P.space A cs
    refine ⟨_,make (.tmem s) v hb,?_,?_⟩
    · exact ⟨(update_word (P := P) size.1 hs hb).1,Single.okRead read rfl rfl,
        Single.okWrite rfl rfl,trivial⟩
    · intro _ x res no
      have ne : x ≠ l := by rintro rfl; exact no word
      have nc : x ∉ cs := by
        intro hx
        exact Space.noConfusion (res.symm.trans (cell x hx))
      have nd : x ∉ ld := fun hx => data x hx res
      change ((A.put cs _).put ld _ x) = M x
      simp [A,take,Mem.put,ne,nc,nd]
  · intro no
    obtain ⟨cs,_,make⟩ := choose 0 (by simpa using size.2)
    refine Held.now (make .leftover .leftover rfl) (by simp) ?_
    intro Z ret zs clean
    obtain ⟨s,hs⟩ := ret.less.typed typed l word
    have deny : Val.commonRoom [.tmem s] k = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨b,_,hb⟩ := List.any_eq_true.mp yes
      exact no ⟨b,Available.before typed ret.less word ⟨s,hs,by simpa using hb⟩⟩
    refine ⟨[],_,rfl,rfl,.one clean_nil ?_ (allocator_read hs) deny⟩
    exact Clean.append (xs := [mark cs 0 k .leftover,publish ld 0])
      (by simp [Clean,mark,publish]) clean

variable [Fintype Th] [DecidableEq Cta] [DecidableEq Clu]

private theorem serve_odd (fit : Fit P) (word : Hand P l) {ld : List L}
    (dest : ∀ x ∈ ld, P.space x ≠ .res)
    (choose : ∀ b, use [test l .ne (b+1), publish ld b, put l 0]) :
    let ready := ∃ b, Mem.Read P.space M [l] (.num (b+1)) ∧
      (Cond.cmp .ne 8 false 0 false).eval (.num (b+1)) = some true
    (ready → Filled P M use) ∧ (¬ready → Held P M use) := by
  constructor
  · rintro ⟨b,hb,ne⟩
    refine ⟨_,choose b,⟨⟨?_,fun _ => beq_iff_eq.mpr ne⟩,Single.okWrite rfl rfl,
      Single.okWrite rfl rfl,trivial⟩,?_⟩
    · intro v hv
      obtain rfl : Val.num (b+1) = v := Option.some.inj hv
      exact hb
    · intro _ x res _
      have nx : x ≠ l := by rintro rfl; exact Space.noConfusion (res.symm.trans (fit.hand word))
      have nd : x ∉ ld := fun hx => dest x hx res
      change ((M.put ld _).put [l] _ x) = M x
      simp [Mem.put,nx,nd]
  · intro no
    obtain ⟨v,read,fail⟩ := (hand_read fit word M).2.resolve_left no
    refine Held.now (choose 0) (by simp) ?_
    intro Z ret zs _
    have h : Mem.Read P.space Z [l] v :=
      read.congr (by simpa using (ret.keep _ (.inr (.inr word))).symm)
    exact ⟨[],_,rfl,rfl,.test (.inl clean_nil) (by simp [Clean]) rfl (by simp) h fail⟩

private def issued (l r : L) (cs : List L) (b k : Nat) (s q : TmemState) (v : Val) :=
  [[grantWord l b k (.tmem s)],[grantWord r b k (.tmem q)], mark cs b k v]

/-- The two updates use the same base. Their order in the serial
schedule is harmless because they update distinct words. -/
private theorem issue (fit : Fit P) {r : L} {cs : List L} {s q : TmemState}
    (left : Allocator P l) (right : Allocator P r) (ne : r ≠ l) (pos : 0 < k)
    (cell : ∀ x ∈ cs, Cell P x)
    (hs : (M l).2 = .tmem s) (hq : (M r).2 = .tmem q) (f : s.fits b k) (g : q.fits b k) :
    ∃ v, let es := (rows (issued l r cs b k s q v)).flatten
         let N := es.foldl Effect.advance M
         Scan P.space M es ∧ Consumes P M N ∧ (∀ x, ¬Mutable P x → N x = M x) := by
  let A := take M l s b k
  let B := take A r q b k
  have hr : (A r).2 = .tmem q := by simp [A,take,Mem.put,ne,hq]
  obtain ⟨hu,less⟩ := update_word (P := P) pos hs f
  obtain ⟨hu',less'⟩ := update_word (P := P) pos hr g
  obtain ⟨v,read⟩ := Mem.read_exists P.space B cs
  let D := B.put cs (((Upd.alloc b k).eval v).getD v)
  have keep (x) (nc : x ∉ cs) : D x = B x := by
    simp [D,Mem.put,nc]
  refine ⟨v,⟨hu,hu',Single.okRead read rfl rfl,trivial⟩,
    (less.trans less').trans (Consumes.same ?_),?_⟩
  · intro x hx
    exact keep x (fun i => Space.noConfusion ((fit.alloc hx).symm.trans (cell x i)))
  · intro x hn
    have nl : x ≠ l := by rintro rfl; exact hn (.inr left)
    have nr : x ≠ r := by rintro rfl; exact hn (.inr right)
    change D x = M x
    rw [keep _ (fun i => hn (.inl (cell _ i)))]
    simp [B,A,take,Mem.put,nl,nr]

private theorem serve_even (fit : Fit P) (typed : Typed P M) {r h : L} {ld : List L}
    (word : Hand P h) (left : Allocator P l) (right : Allocator P r)
    (ne : r ≠ l) (size : 0 < k ∧ k ≤ allocUnits)
    (data : ∀ x ∈ ld, P.space x ≠ .res)
    (choose : ∀ b, b + k ≤ allocUnits → ∃ cs, (∀ x ∈ cs, Cell P x) ∧
      ∀ v v' u : Val, v.fits b k → v'.fits b k →
        use [[grantWord l b k v],[grantWord r b k v'],mark cs b k u,
          test h .eq 0,put h (b+1),publish ld b]) :
    let ready := Mem.Read P.space M [h] (.num 0) ∧
      ∃ b, Available M l b k ∧ Available M r b k
    (ready → Filled P M use) ∧ (¬ready → Held P M use) := by
  have steady : ¬Mutable P h := fit.separate (.inr word)
  by_cases room : ∃ b, Available M l b k ∧ Available M r b k
  · obtain ⟨b,⟨s,hs,f⟩,q,hq,g⟩ := room
    obtain ⟨cs,cell,make⟩ := choose b (in_range f)
    obtain ⟨v,scan,less,keep⟩ := issue fit left right ne size.1 cell hs hq f g
    let ys := issued l r cs b k s q v
    let N := (rows ys).flatten.foldl Effect.advance M
    have body : use (ys ++ [test h .eq 0,put h (b+1),publish ld b]) :=
      make (.tmem s) (.tmem q) v f g
    constructor
    · rintro ⟨read,_⟩
      have read' : Mem.Read P.space N [h] (.num 0) :=
        read.congr (by simpa using (keep h steady).symm)
      refine ⟨_,body,?_,?_⟩
      · rw [rows,List.map_append,List.flatten_append]
        exact scan.append ⟨⟨by
          intro z hz
          obtain rfl : Val.num 0 = z := Option.some.inj hz
          exact read',fun _ => rfl⟩,Single.okWrite rfl rfl,Single.okWrite rfl rfl,trivial⟩
      · intro _ x res no
        have nh : x ≠ h := by rintro rfl; exact Space.noConfusion (res.symm.trans (fit.hand word))
        have nd : x ∉ ld := fun hx => data x hx res
        change ((N.put [h] _).put ld _ x) = M x
        rw [Mem.put,ite_eq_right nd,Mem.put,ite_eq_right (by simpa using nh)]
        apply keep
        rintro (hc|ha)
        · exact Space.noConfusion (res.symm.trans hc)
        · exact no ha
    · intro no
      have deny : ¬Mem.Read P.space M [h] (.num 0) :=
        fun read => no ⟨read,b,⟨s,hs,f⟩,q,hq,g⟩
      obtain ⟨w,read,fail⟩ := (hand_read fit word M).1.resolve_left deny
      refine ⟨_,3,body,by simp [ys,issued],scan,less,keep,?_⟩
      intro Z ret zs clean
      have eq : Z h = M h := (ret.keep _ (.inr (.inr word))).trans (keep _ steady)
      have read' : Mem.Read P.space Z [h] w := read.congr (by simpa using eq.symm)
      refine ⟨ys,_,rfl,rfl,.test (.inr ?_) (by simp [Clean]) rfl (by simp) read' fail⟩
      exact Clean.append (xs := [test h .eq 0,put h (b+1),publish ld b])
        (by simp [test,put,publish,Clean]) clean
  · refine ⟨fun h => (room h.2).elim,fun _ => ?_⟩
    obtain ⟨cs,_,make⟩ := choose 0 (by simpa using size.2)
    refine Held.now (make .leftover .leftover .leftover rfl rfl) (by simp) ?_
    intro Z ret zs clean
    have hz := ret.less.typed typed
    obtain ⟨s,hs⟩ := hz l left
    obtain ⟨q,hq⟩ := hz r right
    have deny : Val.commonRoom [.tmem s,.tmem q] k = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨b,_,hb⟩ := List.any_eq_true.mp yes
      simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at hb
      exact room ⟨b,Available.before typed ret.less left ⟨s,hs,hb.1⟩,
        Available.before typed ret.less right ⟨q,hq,hb.2⟩⟩
    refine ⟨[],_,rfl,rfl,.both clean_nil ?_ (allocator_read hs) (allocator_read hq) deny⟩
    exact Clean.append (xs := [mark cs 0 k .leftover,test h .eq 0,put h (0+1),publish ld 0])
      (by simp [Clean,mark,publish,test,put]) clean

/-- The lead lane returns exactly when the current states permit it.
If it cannot return, keep just the prefix before its failed test. -/
theorem Lead.decideGrant (fit : Fit P) (typed : Typed P M) (size : 0 < k ∧ k ≤ allocUnits)
    (lead : Lead P (P.env t) k use) :
    (CanGrant P t M k → Filled P M use) ∧ (¬CanGrant P t M k → Held P M use) := by
  cases lead with
  | @single l ld alloc pair data choose =>
    simpa [CanGrant,pair,alloc] using
      one typed (l := l) ⟨t,l,alloc,.inl rfl⟩ size data choose
  | @even l r ld p alloc pair he peer data choose =>
    have ne : r ≠ l := by intro eq; exact fit.peer_ne pair alloc (eq ▸ peer)
    simpa [CanGrant,pair,he,alloc,peer] using
      serve_even fit typed (h := p.hand) ⟨t,p,pair,rfl⟩ ⟨t,l,alloc,.inl rfl⟩
        ⟨t,l,alloc,.inr ⟨p,pair,peer⟩⟩ ne size data choose
  | @odd p ld pair ho dest choose =>
    simpa [CanGrant,pair,ho] using
      serve_odd (M := M) fit (l := p.hand) ⟨t,p,pair,rfl⟩ dest choose

end Lachesis.Exist.Lane
