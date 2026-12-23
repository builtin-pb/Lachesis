import Proofs.Snapshot.Fp8Gemm.Ends.Final

/-! # Shared memory written or read for another CTA is used while that CTA lives -/
namespace Lachesis.Gemm.Ends
open Front Project Flow Traffic

set_option maxRecDepth 64000

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} (D : Done v)
  {u : Fin ℓ.nctas} {home j i k : Nat} {t : Thread ℓ} {f y : E} {win : Nat → Nat → Fin 32} {ev : Ev Loc}
local notation "T" => place h u

/-- `y` is a thread's own access of its CTA. -/
def Own (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (c : Nat) (y : E) : Prop := G.IsThread y ∧ G.ctaOf y = c

theorem Own.of (hy : G.ev y = .own t (t,k) i ev) (v : View h runs G) : Own G t.1.val y := ⟨⟨_,_,_,_,hy⟩,v.cta_own hy⟩

/-- A CTA of rank `r` whose byte is reached lies in a cluster that ran. -/
theorem Done.live (D : Done v) (wr : G.Writes y) (real : ¬G.IsInit y) (at_ : G.In y (octet home j)) {r : Nat} (hr : r < 4) (eq : home = ℓ.clusters.cta u r) :
    ∀ x, runs (T x) ≠ [] := by
  obtain ⟨t,k,out,pos,row,hit⟩ := Touch.write v.index.atName wr at_ real
  have whereAt := hit.locality (d := program) h.admits.tiles t.1.isLt ((v.run t).step row)
  refine D.peers (t := t) ?_ (by rintro no; rw [no] at row; simp at row)
  rw [eq] at whereAt
  exact whereAt.symm.trans (h.member u.isLt hr).2.2

theorem init_only {out : StepOut Loc} {t : Nat} (src : Writer ℓ u t home j i out) (low : i < 372) : home = u.val ∧ out.unit = [] := by
  cases src with
  | store s => have := Output.store_site s; simp at this; omega
  | alloc | arm | reply => omega
  | tile p | signal p => unfold inboundPC at p; omega
  | commit p | arrive p => omega
  | init _ _ _ _ m eq => exact ⟨(within m).1,by rw [eq]⟩
  | ack p => simp only [credit,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at p; omega

theorem writer_home (d : Permit.Side) (l : Fin 32) : (T (Permit.writer d l)).1.val = ℓ.clusters.cta u 0 := by cases d <;> rfl

include D

/-- A reply comes before a wait of its CTA. -/
theorem Done.replied {r : Fin 4} {s : Fin 2} {n : Nat} (put : CLC.deposits v u r (CLC.turn s n) y) (wr : G.Writes y) (real : ¬G.IsInit y)
    (at_ : G.In y (octet home j)) : Seen G home y := by
  obtain ⟨q,packet⟩ := CLC.packet_of_deposit v u put
  obtain ⟨f,raw,b,_,_,_,hy,hq⟩ := packet.issued
  have eq : home = ℓ.clusters.cta u r := by rw [Exec.In,Exec.fp,hy] at at_; exact (within at_).1
  have some := D.live wr real at_ r.isLt eq
  refine eq ▸ (D.answered (CLC.signal v u packet.ready) (some ((0,0),0))).of (.single (.inl (.inr (.inr (.inl ⟨⟨?_,.inl ⟨⟨f,?_,?_⟩,?_⟩⟩,?_⟩)))))
  · rw [Exec.obj,Exec.acc?,hy]; rfl
  · rw [Exec.issueOf,hy]
  · rw [Exec.issueOf,hq]
  · rw [Exec.obj,Exec.acc?,hq]; rfl
  simp [Exec.Reads,Exec.acc?,hy,Op.reads]

/-- **What writes a shared byte is its CTA's own thread, or comes before a wait of its CTA.** -/
theorem Done.written (teams : ∀ u, Accum.Team v u win) (wr : G.Writes y) (real : ¬G.IsInit y) (at_ : G.In y (octet home j)) :
    Own G home y ∨ Seen G home y := by
  rcases Nat.lt_or_ge j 344 with low|high
  · by_cases first : early v y
    · obtain ⟨t,k,pos,pc⟩ := first
      obtain ⟨t',k',out,pos',row,hit⟩ := Touch.write v.index.atName wr at_ real
      cases pos.symm.trans pos'
      obtain ⟨rfl,alone⟩ := init_only (writers h (u := t.1) (t := t.2) (v.run t) (v.start t) hit row) pc
      obtain ⟨_,_,_,_,_,hy⟩ := Grant.staged v row alone pos
      exact .inl (.of hy v)
    obtain ⟨u,edit⟩ := Accum.paid teams wr real at_ low first
    have at_home {l : List Loc} {r off : Nat} (fp : G.fp y = l) (eq : l = bytes (ℓ.clusters.cta u r) off 8) : home = ℓ.clusters.cta u r := by
      rw [Exec.In,fp,eq] at at_; exact (within at_).1
    rcases edit with edit|edit|edit|edit <;> obtain ⟨w,n,z,post⟩ := edit
    · have eq := at_home ((Inputs.account (teams u).toWorkers).pay post).2.1 rfl
      have some := D.live wr real at_ (Inputs.rank w.1).isLt eq
      exact .inr (eq ▸ D.tile (teams u).toWorkers post (some ((0,0),0)) (local_to h u _))
    · have eq := at_home ((CLC.account v u).pay post).2.1 rfl
      have some := D.live wr real at_ (CLC.atRank w.1).isLt eq
      obtain ⟨ch,s⟩ := w
      cases ch with
      | full r => exact .inr (eq ▸ D.answered post (some ((0,0),0)))
      | returns => exact .inr (eq ▸ D.credited post (some ((0,0),0)))
    · have fp := ((Permit.account v u).pay post).2.1
      have eq : home = ℓ.clusters.cta u 0 := at_home (r := 0) fp rfl
      have rank : (place h u (Permit.writer w.1 z)).1.val = ℓ.clusters.cta u 0 := writer_home w.1 z
      have hy := v.index.atName y
      rw [post.2.2] at hy
      obtain ⟨_,_,eq'⟩ := Option.map_eq_some_iff.mp hy
      cases he : G.ev y with
      | own t rec k ev =>
        obtain ⟨i,_,_,_,rfl,name,_⟩ := Output.located_own v.index.atName he
        obtain ⟨rfl,_⟩ := Name.own.inj (name.symm.trans post.2.2)
        exact .inl (eq ▸ rank ▸ .of he v)
      | _ => rw [he] at eq'; cases eq'
    have eq := at_home ((Accum.account (teams u)).pay post).2.1 rfl
    have some := D.live wr real at_ w.rank.isLt eq
    exact .inr (eq ▸ D.ring (teams u) post (some ((0,0),0)) (local_to h u _))
  rcases Nat.lt_or_ge j 352 with a'|a'
  · exact (Accum.untouched D.toWhole (.inr wr) real at_ high a').elim
  rcases Nat.lt_or_ge j 384 with b'|b'
  · rcases CLC.classify_source v wr at_ real (.inr ⟨a',b'⟩) with ⟨t,k,pos,pc⟩|⟨u,⟨w,edit⟩|⟨r,i,put⟩⟩
    · obtain ⟨t',k',out,pos',row,hit⟩ := Touch.write v.index.atName wr at_ real
      cases pos.symm.trans pos'
      obtain ⟨_,_,_,_,_,_,_,pc',_⟩ := (writers h (u := t.1) (t := t.2) (v.run t) (v.start t) hit row).payload a' b'
      omega
    · rw [Exec.In,CLC.edited v u edit] at at_
      obtain ⟨k,eq,_,bound,_⟩ := CLC.location_byte u at_
      have := (Loc.byte.inj eq).2.2
      omega
    rw [← CLC.turn_index i] at put
    exact .inr (D.replied put wr real at_)
  rcases Nat.lt_or_ge j 512 with c'|c'
  · obtain ⟨_,u,rfl,⟨_,st⟩|⟨_,_,_,no⟩⟩ := Shared.address_access v D.toWhole (.inr wr) real at_ b' c'
    · obtain ⟨t,_,_,_,same,_,_,_,_,_,_,hy⟩ := st
      exact .inl (same ▸ .of hy v)
    exact (no wr).elim
  rcases Nat.lt_or_ge j 33792 with d'|d'
  · obtain ⟨t,i,_,_,_,rfl,_,_,st⟩ := Output.stored v wr real at_ c' d'
    obtain ⟨_,_,hy⟩ := st.ev
    exact .inl (.of hy v)
  obtain ⟨u,B,n,o,fill,eq⟩ := Shared.filled v (fun u => (teams u).toWorkers) wr real at_ d'
  have eq : home = ℓ.clusters.cta u B.receiver := ((Prod.mk.inj (Option.some.inj (Loc.byte.inj eq).2.1)).1).symm
  exact .inr (eq ▸ D.landed (teams u) (D.live wr real at_ B.receiver.isLt eq) fill)

end Lachesis.Gemm.Ends
