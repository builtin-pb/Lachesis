import Kernels.AllReduce.CountValues

/-! # Every access on the rank's nine words

The spin's first test matters for the race check too. It has the same address and scope as the blocking read, but need not have found the target. -/

namespace Lachesis.AllReduce.History.Counter.Turns
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {r : Nat} {B : H.Counter r} (T : B.Turns)

/-- The remaining trace facts needed for the race check. -/
structure Coverage : Prop where
  reads : ∀ {i l x}, i < 8 → l ∈ globalBytes (8+r) (4*i) 4 → H.X.Reads x → H.X.In x l →
    ∃ j, T.read j i x
  spins : ∀ {l x}, l ∈ globalBytes (8+r) 32 4 → H.X.Reads x → ¬H.X.Writes x → H.X.In x l →
    ∃ j, ∃ t : S.Thread, ∃ q k u v, t.1.val = norm j r ∧
      H.X.ev x = .own t q k (.acc ⟨heapBytes t.1.val 8 32 4,.read (.strong .relaxed .sys) u v⟩) ∧
      ∀ z, B.reset j z → H.X.po x z

variable {T : B.Turns} (A : T.Coverage) {i j m : Nat} {x y : H.E} {l : Option Nat × Loc}

private theorem init (B : H.Counter r) (hi : i < 9) (hl : l ∈ globalBytes (8+r) (4*i) 4)
    (h : H.X.IsInit x) (hx : H.X.In x l) : ∃ n, H.X.wv x = .num n := by
  obtain ⟨l',v,he⟩ := h
  have eq : l = l' := by simpa [In,fp,he] using hx
  subst l'
  obtain ⟨b,hb,rfl⟩ := globalBytes.mem.mp hl
  have len : i < (words C).length := by simpa [words] using hi
  have start := H.contract.turns.2.2.2 _ B.rank i _ (List.getElem?_eq_getElem len)
  exact ⟨_,(show H.X.wv x = v by rw [wv,he]).trans
    ((H.graph.initial_value he).trans (globalBytes.start_byte start hb))⟩

include A in
private theorem turn_safe (hi : i < 8) (hl : l ∈ globalBytes (8+r) (4*i) 4) :
    ¬H.X.RaceAt l ∧ H.X.FedAt l := by
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,xl,yl,_,na,ab,ba,_⟩
    obtain ⟨j,hw⟩ := (T.writes hi hl wx xl).resolve_left nx
    rcases my with hy|wy
    · obtain ⟨m,h⟩ := A.reads hi hl hy yl
      rcases Nat.lt_or_ge j m with lt|le
      exacts [ab (T.written hw h lt),ba (T.reading h hw le)]
    · obtain ⟨m,h⟩ := (T.writes hi hl wy yl).resolve_left ny
      rcases lt_trichotomy j m with lt|rfl|lt
      · exact ab (T.ordered hw h lt).2
      · obtain rfl := T.once hw h
        obtain ⟨_,_,_,_,_,_,he,_⟩ := T.stores hw
        exact na (.inl ⟨.inl ⟨_,_,_,_,_,_,_,he,he⟩,rfl,fun _ _ => ⟨fun _ => Iff.rfl,.inl rfl⟩⟩)
      · exact ba (T.ordered h hw lt).2
  · intro a w _ _ _ _ hw wl
    left
    rcases T.writes hi hl hw wl with h|⟨_,h⟩
    · exact init B (by omega) hl h wl
    · exact ⟨_,T.stored h⟩

private theorem writes_safe (B : H.Counter r)
    (hx : (∃ b, B.inc i b x) ∨ B.reset i x) (hy : (∃ b, B.inc j b y) ∨ B.reset j y) :
    H.X.AtomicWith x y ∨ H.X.Cause x y ∨ H.X.Cause y x ∨ H.X.SameWrite x y := by
  have tx : B.tag i x := hx.imp_right Or.inr
  have ty : B.tag j y := hy.imp_right Or.inr
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact .inr (.inl (.inl (B.ordered tx ty lt)))
  · rcases hx with ⟨b,ha⟩|hz <;> rcases hy with ⟨c,hb⟩|hw
    · exact .inl (.inl (B.strong (.inl ⟨b,ha⟩) (.inl ⟨c,hb⟩)))
    · exact .inr (.inl (B.add_reset ha hw))
    · exact .inr (.inr (.inl (B.add_reset hb hz)))
    · obtain ⟨wx,rx,_,vx⟩ := B.reset_mem hz
      obtain ⟨wy,ry,_,vy⟩ := B.reset_mem hw
      exact .inr (.inr (.inr ⟨⟨wx,rx⟩,⟨wy,ry⟩,(B.place tx).fp.trans (B.place ty).fp.symm,
        vx.trans vy.symm,by rw [vx]⟩))
  · exact .inr (.inr (.inl (.inl (B.ordered ty tx lt))))

private theorem other_call (B : H.Counter r) (hx : Where H r i x) (hy : Where H r j y) (lt : i < j) :
    H.X.Cause x y := by
  obtain ⟨t,ht,eq⟩ := hx.thread
  obtain ⟨u,hu,eq'⟩ := hy.thread
  have := B.rank
  unfold norm at eq eq'
  exact .inl (H.norm_proxy B.released ht hu (by omega) (by omega) (by omega)
    hy.plain hx.generic hy.generic)

include A in
private theorem spin_safe (hx : (∃ b, B.inc i b x) ∨ B.reset i x)
    (hl : l ∈ globalBytes (8+r) 32 4) (hy : H.X.Reads y) (nw : ¬H.X.Writes y) (yl : H.X.In y l) :
    H.X.AtomicWith x y ∨ H.X.Cause x y ∨ H.X.Cause y x := by
  obtain ⟨j,t,q,k,u,v,eq,he,po⟩ := A.spins hl hy nw yl
  have rank := B.rank
  have hr : t.1.val % 8 = r := by unfold norm at eq; omega
  have hw := H.words_region hr
  have wy : Where H r j y := by
    refine ⟨⟨t,by simp [thOf,he],eq⟩,H.heap_own he hw.memory,?_,?_,?_,(H.own_device he).trans hr⟩
    · rw [address_own he]; exact heapBytes.address hw (by decide)
    · rw [proxy,he]
    · simp [Plain,tcgen05,issueOf,he]
  have wx := B.place (hx.imp_right Or.inr)
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact .inr (.inl (other_call B wx wy lt))
  · rcases hx with ⟨_,h⟩|h
    · have sy : H.X.scope? y = some .sys := by rw [scope?,acc?,he]; rfl
      refine .inl (.inl ⟨.inr ⟨?_,?_⟩,wx.generic.trans wy.generic.symm,
        fun _ _ => ⟨fun l => by rw [In,In,wx.fp,wy.fp],.inl (wx.address.trans wy.address.symm)⟩⟩)
      · simp [ScopeIncludes,(B.add_mem h).2.2.1,wx.device,wy.device]
      · simp [ScopeIncludes,sy]
    · have path := (CausalPo.ordinary (po x h) wy.plain.1 wx.plain.1).base
      exact .inr (.inr (H.ok.base_cause path wy.generic wx.generic (wy.address.trans wx.address.symm)))
  · exact .inr (.inr (other_call B wy wx lt))

include A in
private theorem count_safe (hl : l ∈ globalBytes (8+r) 32 4) : ¬H.X.RaceAt l ∧ H.X.FedAt l := by
  have classify {x} (wx : H.X.Writes x) (nx : ¬H.X.IsInit x) (xl : H.X.In x l) :
      ∃ j, (∃ b, B.inc j b x) ∨ B.reset j x := by
    rcases (B.writes hl wx xl).resolve_left nx with ⟨j,b,h⟩|⟨j,h⟩
    exacts [⟨j,.inl ⟨b,h⟩⟩,⟨j,.inr h⟩]
  constructor
  · rintro ⟨x,y,wx,my,nx,ny,xl,yl,_,na,ab,ba,ns⟩
    obtain ⟨_,hx⟩ := classify wx nx xl
    by_cases wy : H.X.Writes y
    · obtain ⟨_,hy⟩ := classify wy ny yl
      rcases writes_safe B hx hy with h|h|h|h
      exacts [na h,ab h,ba h,ns h]
    · rcases spin_safe A hx hl (my.resolve_right wy) wy yl with h|h|h
      exacts [na h,ab h,ba h]
  · intro a w _ _ _ _ hw wl
    left
    rcases B.writes hl hw wl with h|⟨j,b,h⟩|⟨_,h⟩
    · exact init B (i := 8) (by decide) hl h wl
    · obtain ⟨_,_,hv,_⟩ := B.good.numbered H.ok H.graph.finite_noninitial (B.mem_add.mpr ⟨b,h⟩)
      exact ⟨_,B.add_value h hv⟩
    · exact ⟨0,(B.reset_mem h).2.2.2⟩

theorem safe (T : B.Turns) (A : T.Coverage) {b : Nat} (hb : b < 36) :
    ¬H.X.RaceAt (none,.heap (8+r) b) ∧ H.X.FedAt (none,.heap (8+r) b) := by
  by_cases small : b < 32
  · exact turn_safe A (i := b/4) (by omega)
      (globalBytes.mem.mpr ⟨b%4,by omega,by congr 2; omega⟩)
  · exact count_safe A (globalBytes.mem.mpr ⟨b-32,by omega,by congr 2; omega⟩)

end Lachesis.AllReduce.History.Counter.Turns

#print axioms Lachesis.AllReduce.History.Counter.Turns.safe
