import Kernels.GatedDelta.NumPath
import Kernels.GatedDelta.NumSecond
import Kernels.GatedDelta.NumGates
import Kernels.GatedDelta.NumRows

/-! # A chunk of the text is a chunk of the claim

The state's warps and the tensor cores of warp 10 meet in the buffers: what each finds there the other has left. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {c : Fin k.nctas} {i a n : Nat}

/-- Some thread of each warp is elected. -/
theorem Scene.lane (σ : Scene H) (c : Fin k.nctas) {w : Nat} (hw : w < 12) : ∃ t : Thread k, t.1 = c ∧ wp t = w ∧ elected t := by
  refine ⟨σ.at_ c (32*w + k.leader c w full % 32) (by omega),rfl,?_,?_⟩
  · change (32*w + _)/32 = w; omega
  · unfold elected
    have e : wp (σ.at_ c (32*w + k.leader c w full % 32) (by omega)) = w := by change (32*w + _)/32 = w; omega
    rw [e]; change k.leader c w full % 32 = (32*w + k.leader c w full % 32)%32; omega

namespace Scene
open State (two)

/-- **A chunk**: of its rows, its gates and βs, the inverse's two matrices and the state, warps 4 to 7 and 10 leave the outputs and the next state. -/
theorem Over.chunk (over : σ.Over) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hi : i < tasks k c) (ha : a < chunks k c i) (hn : n = prior k c i + a) {Q K V S A W : Mat} {L G g β : Nat → Nat}
    (scan : Scan g L G) (weights : Weights (scale k % 2^32) Q K β L A W) (hL : ∀ j < 64, σ.Kept (bytes c 4 (Inverse.gate n j)) (10000*n+5000) (L j)) (hG : ∀ j < 64, σ.Kept (bytes c 4 (State.prod n j)) (10000*n+5000) (G j))
    (hK : σ.Rows c .key n K) (hQ : σ.Rows c .query n Q) (hV : σ.Rows c .value n V)
    (hA : ∀ r < 64, ∀ l < 64, σ.Kept (bytes c 2 (Zone.inverse.start n + entry r l)) (10000*n+5000) (A r l)) (hW : ∀ r < 64, ∀ l < 64, σ.Kept (bytes c 2 (Zone.weights.start n + entry r l)) (10000*n+5000) (W r l))
    (hS : ∀ e < 128, ∀ j < 128, σ.Kept [.cell c e j] (10000*n+2440) (S e j)) :
    ∃ O S', Chunk (scale k) Q K V g β S O S' ∧ (∀ r < 64, ∀ e < 128, ∀ {T}, 10000*n+3737 < T → T ≤ 10000*n+10000 → σ.Kept (bytes c 2 (State.output n + entry r e)) T (O r e)) ∧
      ∀ e < 128, ∀ j < 128, σ.Kept [.cell c e j] (10000*n+10000) (S' e j) := by
  subst hn
  obtain ⟨M,F,C⟩ := State.crew hσ over hi ha
  have l := C.leaves hσ
  obtain ⟨t,rfl,hw,el⟩ := σ.lane c (w := 10) (by decide)
  have hr : role (wp t) = .second := by rw [hw]; rfl
  obtain ⟨at_,D⟩ := over.second hσ hr el hi ha
  have lt {x o : Nat} : bits x o 16 < 2^16 := by unfold bits; exact Nat.mod_lt _ (by decide)
  obtain ⟨⟨P,hP⟩,Y,hY⟩ := D.predicted hσ flow hr (I := State.row2 F State.imageReg) (fun _ _ => lt) (fun e he y hy => l.image e he y hy (by omega) (by omega)) hK hQ
  obtain ⟨x,hx⟩ := D.corrected hσ flow hr (R := State.one2 F State.residualReg) (fun _ _ => lt) (fun i hi e he => l.residual i hi e he (by omega) (by omega)) hA
  obtain ⟨o,ho⟩ := D.answered hσ flow hr (X := State.one2 F State.correctionReg) (fun _ _ => lt) (fun i hi e he => l.correction i hi e he (by omega) (by omega)) hW (fun i hi e he => l.start i hi e he (by omega) (by omega))
  obtain ⟨S',hS'⟩ := D.updated hσ flow hr (D := State.one2 F State.decayedReg) (fun _ _ => lt) (fun i hi e he => l.decayed i hi e he (by omega) (by omega)) hK (fun e he s hs => l.aged e he s hs (by omega) (by omega))
  have f := C.filled hσ flow (L := L) (G := G) (V := V) (S := S) (P := fun i e => P e i) (Y := fun i e => Y e i) (x := fun i e => x e i) (o := fun i e => o e i)
    ⟨hL,hG,hV,hS,fun i hi e he => (hP e he i hi).2,fun i hi e he => (hY e he i hi).2,fun i hi e he => (hx e he i hi).2,fun i hi e he => (ho e he i hi).2⟩
  exact ⟨_,S',(State.chunk_of f C.eqs scan weights (fun i hi e he => (hP e he i hi).1) (fun i hi e he => (hY e he i hi).1) (fun i hi e he => (hx e he i hi).1) (fun i hi e he => (ho e he i hi).1) fun e he j hj => (hS' e he j hj).1).low,
    l.output,fun e he j hj => (hS' e he j hj).2⟩

/-- **The products of a chunk of a pair**: of its keys with themselves, and of its queries with them, one after the other in warp 8's columns. -/
theorem Over.dots (over : σ.Over) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (hi : i < tasks k c) (ha : a < chunks k c i / 2) {u : Nat} (hu : u < 2) {K Q : Mat} (hK : σ.Rows c .key (prior k c i + 2*a + u) K) (hQ : σ.Rows c .query (prior k c i + 2*a + u) Q) :
    (∃ P : Mat, ∀ r < 64, ∀ s < 64, Product .tc 16 8 (K r) (K s) 0 (P r s) ∧ σ.Kept [.cell c (32*(r/16)+r%16) (256+64*u+s)] (10000*(prior k c i + 2*a + u)+100) (P r s)) ∧
    ∃ P : Mat, ∀ r < 64, ∀ s < 64, Product .tc 16 8 (Q r) (K s) 0 (P r s) ∧ σ.Kept [.cell c (32*(r/16)+r%16) (256+64*u+s)] (10000*(prior k c i + 2*a + u)+300) (P r s) := by
  obtain ⟨t,rfl,hw,el⟩ := σ.lane c (w := 8) (by decide)
  have hr : role (wp t) = .first := by rw [hw]; rfl
  obtain ⟨at_,D⟩ := over.first hσ hr el hi ha
  exact D.pairs hσ flow hr (by have := prior_even k t.1 i; omega) hu hK hQ

/-- What the state's columns keep from the end of a chunk on: a task's opening alone writes them there. -/
theorem state_ok : (roles.all fun r => (usesOf r .state).all fun x => !x.2.2.write || Nat.ble 2440 (rank .state r x.2.1.pos) || decide (r = .state)) = true ∧ ((roles.all fun r => (usesOf r .state).all fun x => Nat.beq x.2.2.j 0) = true) ∧
    ((State.block true ++ State.block false ++ State.closing).all fun c => c.uses.all fun u => !u.write || decide (u.zone ≠ .state) || Nat.ble 2440 (rank .state .state c.pos)) = true := by decide +kernel

/-- **The state goes on** to the next chunk of its task. -/
theorem Kept.carried (hσ : σ.lines = scriptOf) (hi : i < tasks k c) (ha : a+1 < chunks k c i) {e j v : Nat} (he : e < 128) (hj : j < 128) (K : σ.Kept [.cell c e j] (10000*(prior k c i + a)+10000) v) :
    σ.Kept [.cell c e j] (10000*(prior k c i + (a+1))+2440) v := by
  refine ⟨K.1,fun q l hl => (K.2 q l hl).stay (by omega) fun {y S} hy hw g1 g2 => ?_⟩
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hl)
  obtain ⟨t,i',n,B,b,u,r',o',U,p,hc,hal,rfl,lt,-,e',ho',hr'⟩ := hy.stands hσ
  have e0 : Loc.cell c e j = Zone.state.loc c (prior k c i + (a+1)) e j := by change _ = Loc.cell c e (0+128*(_%1)+j); rw [Nat.mod_one]; simp
  obtain ⟨rfl,z,-⟩ := Zone.loc_same he hj hr' ho' (e0.symm.trans e')
  have wr : u.write = true := by
    obtain ⟨_,_,_,_,-,T,N⟩ := U.spot
    exact N.2.2.2.1 (T.writes.mp hw)
  have m := mem_usesOf p.mem hc U.use
  rw [← z] at m g1 g2 lt
  have all := List.all_eq_true.mp (List.all_eq_true.mp state_ok.1 _ (mem_roles (role (wp t)))) _ m
  have one := List.all_eq_true.mp (List.all_eq_true.mp state_ok.2.1 _ (mem_roles (role (wp t)))) _ m
  simp only [wr,Bool.not_true,Bool.false_or,Bool.or_eq_true,Nat.ble_eq,decide_eq_true_eq] at all
  have j0 : u.j = 0 := by simpa using one
  rcases all with h | h
  · omega
  · rw [h] at g1 g2 lt
    have late {E : List Cue} (sub : ∀ c ∈ E, c ∈ State.block true ++ State.block false ++ State.closing) (hc : b ∈ E) : False := by
      have := List.all_eq_true.mp (List.all_eq_true.mp state_ok.2.2 b (sub b hc)) u U.use
      simp only [wr,← z,Bool.not_true,Bool.false_or,Bool.or_eq_true,Nat.ble_eq,decide_eq_true_eq,ne_eq,not_true_eq_false,false_or] at this
      omega
    cases p with
    | opening r hi' =>
      have := (prior_once (k := k) (c := t.1) (i := i) (i' := i') (a := a+1) (a' := 0) (by omega) ha (H.setup.chunks_pos t.1.isLt hi')).2
      omega
    | state r hi' ha' => exact late (by cases (ln t == 0) <;> simp +contextual) hc
    | closing r hi' => exact late (by simp +contextual) hc
    | _ => simp_all

/-- **A task**: its inverses and its first state given, its chunks are the claim's recurrence, and leave its outputs and its last state. -/
theorem Over.task (over : σ.Over) (hσ : σ.lines = scriptOf) (flow : σ.Flow) (he : (k.prog d).Executes H.runs H.X) (hi : i < tasks k c)
    (pair : ∀ {a : Nat}, a < chunks k c i / 2 → ∀ {Q K : Nat → Mat} {β L : Nat → Nat → Nat}, (∀ u < 2, σ.Rows c .key (prior k c i + 2*a + u) (K u)) → (∀ u < 2, σ.Rows c .query (prior k c i + 2*a + u) (Q u)) →
      (∀ u < 2, ∀ j < 64, σ.Kept (bytes c 4 (Inverse.beta (prior k c i + 2*a + u) j)) (10000*(prior k c i + 2*a + u)+5000) (β u j)) → (∀ u < 2, ∀ j < 64, σ.Kept (bytes c 4 (Inverse.gate (prior k c i + 2*a + u) j)) (10000*(prior k c i + 2*a + u)+5000) (L u j)) →
      ∃ A W : Nat → Mat, ∀ u < 2, Weights (scale k % 2^32) (Q u) (K u) (β u) (L u) (A u) (W u) ∧ (∀ r < 64, ∀ l < 64, σ.Kept (bytes c 2 (Zone.inverse.start (prior k c i + 2*a + u) + entry r l)) (10000*(prior k c i + 2*a + u)+5000) (A u r l)) ∧
        ∀ r < 64, ∀ l < 64, σ.Kept (bytes c 2 (Zone.weights.start (prior k c i + 2*a + u) + entry r l)) (10000*(prior k c i + 2*a + u)+5000) (W u r l))
    (first : ∀ e < 128, ∀ j < 128, σ.Kept [.cell c e j] (10000*prior k c i+2440) (incoming k (seqNo k c i) (headNo k c i) e j)) :
    ∃ O S, Recurrence k (seqNo k c i) (headNo k c i) O S ∧ (∀ a < chunks k c i, ∀ r < 64, ∀ e < 128, ∀ {T}, 10000*(prior k c i + a)+3737 < T → T ≤ 10000*(prior k c i + a)+10000 →
        σ.Kept (bytes c 2 (State.output (prior k c i + a) + entry r e)) T (O (64*a+r) e)) ∧
      ∀ e < 128, ∀ j < 128, σ.Kept [.cell c e j] (10000*(prior k c i + chunks k c i)+50) (S e j) := by
  let row (x : Arr) (heads head a : Nat) : Mat := fun r => given k (seqNo k c i) x heads head (64*a+r)
  let num (x : Arr) (pad a : Nat) : Nat → Nat := fun j => scalarOf k (seqNo k c i) x (headNo k c i) pad (64*a+j)
  have rows (l : Loader.Port) {a : Nat} (ha : a < chunks k c i) : σ.Rows c (Loader.Port.zone l) (prior k c i + a) (row (_root_.Lachesis.GatedDelta.tensor l.map) (l.heads (headNo k c i)).1 (l.heads (headNo k c i)).2 a) := by
    obtain ⟨t,rfl,hw,el⟩ := σ.lane c (w := 9) (by decide)
    exact over.rows hσ he (by rw [hw]; rfl) el hi ha l
  have scan (a : Nat) : ∃ L G : Nat → Nat, a < chunks k c i → Scan (num .gate 0x3f800000 a) L G ∧ ∀ j < 64, σ.Kept (bytes c 4 (Inverse.gate (prior k c i + a) j)) (10000*(prior k c i + a)+5000) (L j) ∧
      σ.Kept (bytes c 4 (State.prod (prior k c i + a) j)) (10000*(prior k c i + a)+5000) (G j) ∧ σ.Kept (bytes c 4 (Inverse.beta (prior k c i + a) j)) (10000*(prior k c i + a)+5000) (num .beta 0 a j) := by
    by_cases ha : a < chunks k c i
    · obtain ⟨L,G,h⟩ := over.scan he hσ hi ha; exact ⟨L,G,fun _ => h⟩
    · exact ⟨fun _ => 0,fun _ => 0,fun h => absurd h ha⟩
  choose L G scan using scan
  have even : chunks k c i % 2 = 0 := by unfold chunks; omega
  have one (a : Nat) (S : Mat) : ∃ O S' : Mat, a < chunks k c i → (∀ e < 128, ∀ j < 128, σ.Kept [.cell c e j] (10000*(prior k c i + a)+2440) (S e j)) →
      Chunk (scale k) (row .q 16 (headNo k c i/2) a) (row .key 16 (headNo k c i/2) a) (row .v 32 (headNo k c i) a) (num .gate 0x3f800000 a) (num .beta 0 a) S O S' ∧
      (∀ r < 64, ∀ e < 128, ∀ {T}, 10000*(prior k c i + a)+3737 < T → T ≤ 10000*(prior k c i + a)+10000 → σ.Kept (bytes c 2 (State.output (prior k c i + a) + entry r e)) T (O r e)) ∧
      ∀ e < 128, ∀ j < 128, σ.Kept [.cell c e j] (10000*(prior k c i + a)+10000) (S' e j) := by
    by_cases h : a < chunks k c i ∧ ∀ e < 128, ∀ j < 128, σ.Kept [.cell c e j] (10000*(prior k c i + a)+2440) (S e j)
    · obtain ⟨ha,hS⟩ := h
      obtain ⟨b,u,hu,rfl⟩ : ∃ b u, u < 2 ∧ a = 2*b+u := ⟨a/2,a%2,by omega,by omega⟩
      have in_ {v : Nat} (hv : v < 2) : 2*b+v < chunks k c i := by omega
      obtain ⟨A,W,h⟩ := pair (a := b) (by omega) (K := fun v => row .key 16 (headNo k c i/2) (2*b+v)) (Q := fun v => row .q 16 (headNo k c i/2) (2*b+v)) (β := fun v => num .beta 0 (2*b+v)) (L := fun v => L (2*b+v))
        (fun v hv => by rw [Nat.add_assoc]; exact rows .key (in_ hv)) (fun v hv => by rw [Nat.add_assoc]; exact rows .query (in_ hv)) (fun v hv j hj => by rw [Nat.add_assoc]; exact ((scan _ (in_ hv)).2 j hj).2.2) (fun v hv j hj => by rw [Nat.add_assoc]; exact ((scan _ (in_ hv)).2 j hj).1)
      obtain ⟨w,hA,hW⟩ := h u hu
      rw [Nat.add_assoc] at hA hW
      have all := (scan _ ha).2
      obtain ⟨O,S',h1,h2,h3⟩ := over.chunk hσ flow hi ha rfl (scan _ ha).1 w (fun j hj => (all j hj).1) (fun j hj => (all j hj).2.1) (rows .key ha) (rows .query ha) (rows .value ha) hA hW hS
      exact ⟨O,S',fun _ _ => ⟨h1,h2,h3⟩⟩
    · exact ⟨fun _ _ => 0,fun _ _ => 0,fun h1 h2 => absurd ⟨h1,h2⟩ h⟩
  choose o s h using one
  let st : Nat → Mat := fun n => n.rec (fun e j => incoming k (seqNo k c i) (headNo k c i) e j) s
  have kept : ∀ a < chunks k c i, ∀ e < 128, ∀ j < 128, σ.Kept [.cell c e j] (10000*(prior k c i + a)+2440) (st a e j) := by
    intro a
    induction a with
    | zero => exact fun _ => first
    | succ a ih => exact fun ha e he j hj => ((h a (st a) (by omega) (ih (by omega))).2.2 e he j hj).carried hσ hi ha he hj
  have at_ {a r : Nat} (hr : r < 64) : (64*a+r)/64 = a ∧ (64*a+r)%64 = r := by omega
  refine ⟨fun r => o (r/64) (st (r/64)) (r%64),st (chunks k c i),⟨st,fun _ _ _ _ => rfl,fun a ha => ?_,fun _ _ _ _ => rfl⟩,fun a ha r hr e he T h1 h2 => ?_,fun e he j hj => ?_⟩
  · obtain ⟨L,G,A,W,H',R,X,D,y,c1,c2,c3,c4,c5,c6,c7,c8⟩ := (h a (st a) ha (kept a ha)).1
    exact ⟨L,G,A,W,H',R,X,D,y,c1,c2,c3,c4,c5,c6,fun r hr => by dsimp only; rw [(at_ hr).1,(at_ hr).2]; exact c7 r hr,c8⟩
  · dsimp only; rw [(at_ hr).1,(at_ hr).2]; exact (h a (st a) ha (kept a ha)).2.1 r hr e he h1 h2
  · obtain ⟨m,hm⟩ : ∃ m, chunks k c i = m+1 := ⟨chunks k c i-1,by have := H.setup.chunks_pos c.isLt hi; omega⟩
    have K := (h m (st m) (by omega) (kept m (by omega))).2.2 e he j hj
    have e1 : 10000*(prior k c i + m) + 10000 = 10000*(prior k c i + chunks k c i) + 0 := by omega
    rw [hm]
    rw [e1,hm] at K
    refine K.still hσ (c := c) (z := .state) (R := ((0,32),0,128)) (ρ' := 50) (fun l hl => ?_) (by decide +kernel) (by decide) (by omega) le_rfl
    obtain rfl := List.mem_singleton.mp hl
    exact ⟨e,j,by change Loc.cell c e j = Loc.cell c e (0+128*(_%1)+j); rw [Nat.mod_one]; simp,by unfold Within; dsimp only; omega,he,hj⟩

end Scene
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Scene.Over.chunk
#print axioms Lachesis.GatedDelta.Scene.Kept.carried
#print axioms Lachesis.GatedDelta.Scene.Over.task
#print axioms Lachesis.GatedDelta.Scene.Over.dots
