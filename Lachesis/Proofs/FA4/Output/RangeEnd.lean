import Proofs.FA4.Output.Domain
import Proofs.FA4.Output.Elements
import Proofs.FA4.Output.SampleRow

/-!
# The overflow example at the final LSE bytes

Q is 1/64, K and V are one. The only score is two, and the positive
finite scale is 2^127. This launch meets the repaired claim, but its
first row has no qualifying size. Every admitted complete execution
stores negative infinity there. The same calculation applies to the original
tile example and to a host launch whose maps exactly fit its single row.
-/

namespace Lachesis.FA4.Out.Sample

open Lachesis.Front
open Lachesis.Float (f16 f32)
open Lachesis.FA4.Matrix (Block)

private def halves (i : Nat) := if i < 2^21 then 0x2400 else 0x3c00

def overflowing := launch 1 1 0x7f000000 halves

variable {d : KDecoded}

private theorem inputs (hd : decodeKernelText text = .ok d) (k : Nat) (hk : k < 128) :
    word16 overflowing d 5 [k,0,0,0] = 0x2400 ∧ word16 overflowing d 6 [k,0,0,0] = 0x3c00 := by
  obtain ⟨h₁,h₂⟩ := row_zero hd 1 0x7f000000 (data := halves)
    (fun _ => by unfold halves; split <;> decide) 0 k hk
  unfold overflowing
  rw [h₁,h₂]
  simp [halves]
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem score_two {ℓ : KLaunch} (hkeys : keys ℓ = 1)
    (hin : ∀ k < 128, word16 ℓ d 5 [k,0,0,0] = 0x2400 ∧ word16 ℓ d 6 [k,0,0,0] = 0x3c00)
    {c : Nat} {b : Block ℓ c} (ht : work ℓ c b.tile = 0)
    (hg : b.g = 0) : scoreBits d b 0 0 8 = some 0x40000000 := by
  unfold scoreBits
  refine Eq.trans (Numerics.chain_congr (a' := fun _ => 0x2400) (b' := fun _ => 0x3c00) ?_ ?_)
    range_witness.2.2.2.2.1
  · intro k hk
    simpa [inputWord,Staging.Source.idx,inputRow,ht,hg,query,head,batch] using (hin k hk).1
  · intro k hk
    simpa [inputWord,Staging.Source.idx,inputRow,ht,hkeys,head,batch] using (hin k hk).2

/-- The first tile suffices. Everything outside its first Q and K rows is immaterial. -/
private theorem overflow_end {ℓ : KLaunch} (hd : decodeKernelText text = .ok d)
    (hc : Contract ℓ d) (hv : TileInputs ℓ d) (hq : seqQ ℓ < 2^31) (hi : 0 < seqQ ℓ)
    (htile : 0 < tiles ℓ) (hk : seqK ℓ = 1) (hscale : arg ℓ 9 0 4 = 0x7f000000)
    (hin : ∀ k < 128, word16 ℓ d 5 [k,0,0,0] = 0x2400 ∧ word16 ℓ d 6 [k,0,0,0] = 0x3c00)
    {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} (hx : CompleteExecution ℓ d G) (ha : G.Admitted) :
    ∃ ls, bytesAt ℓ (lseAt ℓ 0 0 0) 4 = some ls ∧ Ends G ls 0xff800000 := by
  obtain ⟨runs,hr,hcomp,he⟩ := hx
  have hkeys : keys ℓ = 1 := by unfold seqK at hk; rw [keys,keyBlocks,hk]; rfl
  obtain ⟨f,H,rows⟩ := invariants hd hc hv hr hcomp he ha
  obtain ⟨t,x,_,i,ht,hrw,page,hpass,hg,s,inv⟩ := rows 0 htile 0 (by decide)
  let z : Fin (keys ℓ) := ⟨0,hv.counts.1⟩
  let b : Block ℓ t.1 := ⟨i,z,0/128,hpass,z.isLt,hg⟩
  have last : Invariant b f G x (s z) := inv z
  have hz : b.z+1 = keys ℓ := hkeys.symm
  have hw : work ℓ t.1 b.tile = 0 := ht
  have hscore := (last.scores.dot 0 (by decide)).1
  rw [hrw,show 0%128 = 0 from rfl,score_two hkeys hin (b := b) hw rfl] at hscore
  obtain ⟨_,_,-,soft⟩ := last.softmax
  have hzero := (soft.overflow hk hscale (Option.some.inj hscore.symm)).2.2.2
  obtain ⟨u,y,_,hu,hru,page',_,_,_,_,_,_,hi₁,hp₁,hl₁,hs,hi₂,hp₂,hl₂,hm⟩ :=
    last.statistics H hv page hz
  have hb : 0 < batches ℓ := by simpa [batch] using hc.batch_lt htile
  have alloc : (bytesAt ℓ (lseAt ℓ 0 0 0) 4).isSome :=
    mapM_isSome fun j hj => (hc.lse 0 hi 0 hc.dividers.2.1 0 hb).2.1 j (List.mem_range.mp hj)
  obtain ⟨ls,hbytes⟩ := Option.isSome_iff_exists.mp alloc
  obtain ⟨v,_,ends,_,_,_,-,-,-,select⟩ :=
    H.log_store hu hz page' hi₁ hp₁ hl₁ hs hi₂ hp₂ hl₂ hm hq
      (by rw [hw,hru,hrw]; simpa [query,b] using hi)
      (ls := ls) (by rw [hw,hru,hrw]; simpa [query,head,batch,b] using hbytes)
  rw [hzero] at select
  exact ⟨ls,hbytes,(ends _).mpr select.symm⟩

theorem range_end (hd : decodeKernelText text = .ok d) :
    let ℓ := overflowing
    ∃ hc : Contract ℓ d, ∃ hv : TileInputs ℓ d, seqQ ℓ < 2^31 ∧
      realizable hd hc ∧ output hd hc hv ∧
      (¬∃ κ : ℝ, κ ≤ 2^10 ∧ ∀ j < seqK ℓ, scale ℓ * size f16 0 ℓ d 0 j 0 0 ≤ κ) ∧
      (f32.ex false 0xff800000).fin = false ∧
      ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs →
        ∀ (E : Type) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E),
        (ℓ.prog d).Executes runs G → G.Admitted →
        ∃ ls, bytesAt ℓ (lseAt ℓ 0 0 0) 4 = some ls ∧ Ends G ls 0xff800000 := by
  intro ℓ
  have hc : Contract ℓ d := contract hd (by decide) (by decide) (by decide)
  have hv : TileInputs ℓ d := by
    apply values hd (by decide) (by decide) rfl
    intro i
    obtain ⟨hq,hk,_,⟨hq',hk',_⟩,-⟩ := range_witness
    unfold halves
    split
    · exact ⟨by decide,hq,by rw [hq']; norm_num⟩
    · exact ⟨by decide,hk,by rw [hk']; norm_num⟩
  have hq : seqQ ℓ < 2^31 := by decide
  refine ⟨hc,hv,hq,Proof.realizable hd hc,Proof.output hd hc hv hq,?_,rfl,?_⟩
  · obtain ⟨hq',hk'⟩ := inputs hd 0 (by decide)
    rintro ⟨κ,hκ,h⟩
    exact range_outside rfl hq' hk' ⟨κ,hκ,h 0 hv.keys.1⟩
  intro runs hr hcomp E G he ha
  exact overflow_end hd hc hv hq (by decide) (by decide) (by decide) (by decide)
    (inputs hd) ⟨runs,hr,hcomp,he⟩ ha

/-! ## Within the host domain -/

private def exampleHost : Host :=
  let x : Host :=
    { g := 1, sq := 1, sk := 1, nh := 1, nb := 1, scaleBits := 0x7f000000,
      q := 2^24, k := 2^24+256, v := 2^24+512, o := 2^24+768, lse := 2^24+1024,
      allocs := [⟨2^24,1028,fun j => some (if j%2 = 0 then 0 else if j < 256 then 0x24 else 0x3c)⟩],
      mapOf := mapOfBits }
  { x with unused := fun i => if i ∈ [5,6,7,8] then mapBits (x.view i) else 0 }

private theorem in_range : exampleHost.Range := by
  constructor
  case descriptors => decide +kernel
  all_goals first | decide | simp [KLaunch.Written, KLaunch.Buffer, Front.Apart,
    FA4.launch,exampleHost,Host.view,Host.Row,elemAddr,mapRows,Host.lseVector,tensor,sharedGeneric,localGeneric]

private theorem host_words (hd : decodeKernelText text = .ok d) (k : Nat) (hk : k < 128) :
    let ℓ := FA4.launch exampleHost
    word16 ℓ d 5 [k,0,0,0] = 0x2400 ∧ word16 ℓ d 6 [k,0,0,0] = 0x3c00 ∧
    word16 ℓ d 7 [k,0,0,0] = 0x3c00 := by
  intro ℓ
  have read (j) (hj : j < 1028) :
      initByte ℓ d (2^24+j) = if j%2 = 0 then 0 else if j < 256 then 0x24 else 0x3c := by
    have loc : ℓ.allocLoc 1 (2^24+j) = some (.heap 0 j) := by
      simp [KLaunch.allocLoc,ℓ,FA4.launch,exampleHost,Nat.mod_one]; omega
    rw [initByte,loc,Option.map_some,KLaunch.init,Loc.init]
    change (match (some (if j%2 = 0 then 0 else if j < 256 then 0x24 else 0x3c) : Option (Fin 256)) with
      | some n => n.val | none => 0) = _
    split_ifs <;> rfl
  have access (i o : Nat) (hi : i ∈ [5,6,7,8]) (ho : (exampleHost.view i).base = 2^24+o)
      (hu : o ≤ 512) (heven : o%2 = 0) :
      word16 ℓ d i [k,0,0,0] = if o+k*2 < 256 then 0x2400 else 0x3c00 := by
    have addr : elemAddr (exampleHost.view i) [k,0,0,0] = some (2^24+(o+k*2)) := by
      rw [elemAddr,ho]
      simp [Host.view,exampleHost,tensor,mapRows,hk,Nat.add_assoc,List.zip]
    rw [word16,Host.mapAt_launch hd exampleHost hi,Option.bind_some,addr]
    simp only [read _ (show o+k*2 < 1028 by omega),Nat.add_assoc,
      read _ (show o+(k*2+1) < 1028 by omega)]
    split_ifs <;> omega
  rw [access 5 0 (by decide) rfl (by decide) rfl,access 6 256 (by decide) rfl (by decide) rfl,
    access 7 512 (by decide) rfl (by decide) rfl]
  split_ifs <;> omega

/-- Even at a valid host shape with finite positive scale and finite inputs, the
row budget cannot be dropped from the finiteness conclusion. -/
theorem host_overflow (hd : decodeKernelText text = .ok d) :
    ∃ x : Host, x.Range ∧
      let ℓ := FA4.launch x
      Shape ℓ d ∧ Values f16 ℓ d ∧ 2^10 < κ f16 0 ℓ d (seqK ℓ) 0 0 0 ∧
      (Exist.PlacedMaps (ℓ.prog d) → ∃ (E : Type) (G : Exec _ E), CompleteExecution ℓ d G ∧ G.Admitted) ∧
      ∀ (E : Type) (G : Exec _ E), CompleteExecution ℓ d G → G.Admitted →
        LSE ℓ G 0 0 0 = .inf true := by
  let ℓ := FA4.launch exampleHost
  have hc := in_range.contract hd
  have hs := in_range.shape hd
  have hin k hk := (host_words hd k hk)
  have hv : Values f16 ℓ d := by
    obtain ⟨hq,hk,hscale,⟨_,hV,_⟩,_⟩ := range_witness
    refine (exampleHost.values_iff hd).mpr ⟨hscale,?_,?_⟩
    · intro p hp r hr e he h hh b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      have : r = 0 := by simp [exampleHost,mapRows] at hr; omega
      have : h = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh)
      have : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)
      subst r h b
      rcases hp with rfl|rfl|rfl
      · rw [(hin e he).1]; exact hq
      · rw [(hin e he).2.1]; exact hk
      · rw [(hin e he).2.2]; exact hk
    · intro j hj e he h hh b hb
      change j < 1 at hj
      change h < 1 at hh
      change b < 1 at hb
      rw [input,show j = 0 by omega,show h = 0 by omega,show b = 0 by omega,(hin e he).2.2,hV]
      norm_num
  refine ⟨exampleHost,in_range,hs,hv,?_,fun maps => ?_,?_⟩
  · apply lt_of_not_ge
    intro h
    have a := hin 0 (by decide)
    exact range_outside (ℓ := ℓ) (by decide) a.1 a.2.1
      ⟨_,h,(maxOver_spec hs.keys.1 (fun j => scale ℓ * size f16 0 ℓ d 0 j 0 0)).2 0 hs.keys.1⟩
  · obtain ⟨rs,complete,runs,E,G,he,ha⟩ := Proof.realizable hd hc maps
    exact ⟨E,G,⟨rs,runs,complete,he⟩,ha⟩
  intro E G hx had
  obtain ⟨ls,hls,hend⟩ := overflow_end hd hc ⟨hv,hs.toTileShape⟩ hs.signed (by decide) (by decide)
    (by decide) (by decide) (fun k hk => ⟨(hin k hk).1,(hin k hk).2.1⟩) hx had
  obtain ⟨os,_,hos,_,o,ow,_,_,eo,_⟩ := Proof.final_words hd hc hs hv hx had
    (by decide : 0 < seqQ ℓ) (by decide : 0 < 128) (by decide : 0 < heads ℓ) (by decide : 0 < batches ℓ)
  exact (Proof.read_iff hd hc hs hv hx had (by decide : 0 < seqQ ℓ) (by decide : 0 < 128)
    (by decide : 0 < heads ℓ) (by decide : 0 < batches ℓ) (fun _ l => l = .inf true)).mpr
    ⟨os,ls,hos,hls,o,ow,0xff800000,by decide,(eo o).mpr rfl,hend,rfl⟩

#print axioms range_end
#print axioms host_overflow

end Lachesis.FA4.Out.Sample
