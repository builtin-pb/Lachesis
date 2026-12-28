import Kernels.FA4SplitContext.MapPrior

/-! # A descriptor replacement reads an initialized, ordered slot
Any byte of the replacement has a predecessor in the sixteen stores.
The established chain of exchanges also fixes its numeric write. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Maps
open Front Flow Exec Loader
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {z : State} {w d : H.E}
  {l : Location} {b x i j k n : Nat}
  {P : Combine.Path H t (Loader.active c p f t b) z 89547}

def Fed (H : History c S p f a) (d : H.E) (l : Location) :=
  ∃ w, H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.In w l ∧ w≠d ∧ H.X.Cause w d

structure Store (H : History c S p f a) (w : H.E) (l : Location) : Prop where
  num : ∃ v, H.X.wv w=.num v
  prior : H.X.Reads w → Fed H w l
  peers : ∀ d, H.X.Writes d → ¬H.X.IsInit d → H.X.In d l →
    w=d ∨ H.X.Cause w d ∨ H.X.Cause d w

private theorem first (band : Bands c p f t b i j) (edit : EditAt P j n d) :
    ∃ r, EditAt P j 0 r := by
  by_cases eq : n=0
  · exact ⟨d,eq ▸ edit⟩
  obtain ⟨_,_,_,pt,ev,_⟩ := edit
  exact edit_prior band pt ev (by decide) (by omega)

theorem fed (L : Lane H t b) (band : Bands c p f t b i j)
    (mem : l ∈ slot c p.ℓ t.2.1.val 0 128) (edit : EditAt P j n d) : Fed H d l := by
  obtain ⟨_,head⟩ := first band edit
  obtain ⟨q,get⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp get).1
  simp only [Loader.slot,arrayBytes,List.length_map,List.length_range] at lt
  cases Option.some.inj ((slot_get lt).symm.trans get)
  obtain ⟨w,seed,k,ev⟩ := seeds_prior (n:=q/8) band head (by omega)
  refine ⟨w,by rw [Writes,acc?,ev];rfl,not_init_own ev,?_,seed.before L.small band edit⟩
  rw [In,fp_own ev]
  simp only [Loader.put,Ev.fp,on_slot H L.small (show 8*(q/8)+8≤128 by omega)]
  have got := slot_get (c:=c) (p:=p) (x:=t.2.1.val) (i:=8*(q/8)) (n:=8) (j:=q%8) (by omega)
  rw [show 128*t.2.1.val+8*(q/8)+q%8=128*t.2.1.val+0+q by omega] at got
  exact List.mem_of_getElem? got

theorem number (L : Lane H t b) (ok : Combine.Checked P (Loader.active c p f t b).length)
    (band : Bands c p f t b i j) (lt : n<10) (here : EditAt P j n w) :
    ∃ v, H.X.wv w=.num v := by
  obtain ⟨pos,y,v,pt,ev,hr⟩ := id here
  obtain ⟨pc,field,value,op,get⟩ := update_at (c:=c) (p:=p) (f:=f) (x:=t.2.1.val)
    (b:=b) lt
  have old := chain_read L.small (EditAt.chain L ok band lt here)
    (by rw [Exec.Reads,acc?,ev]; rfl) (here.slot L.small)
  exact ⟨y,(write_view op (pt.shape (band.adjust get) hr) ev old).2.1⟩

theorem live (L : Lane H t b) (ok : Combine.Checked P (Loader.active c p f t b).length)
    (band : Bands c p f t b i j) (mem : l ∈ slot c p.ℓ t.2.1.val 0 128)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w l) : Store H w l := by
  rcases L.writes ok band le_rfl mem wr ni hit with seed|⟨n,lt,edit⟩
  · obtain ⟨_,_,_,_,_,_,_,ev⟩ := id seed
    refine ⟨⟨_,by rw [wv,acc?,ev];rfl⟩,by simp [Exec.Reads,acc?,ev,Loader.put,Op.reads],?_⟩
    intro d wd nd hd
    rcases L.writes ok band le_rfl mem wd nd hd with seed'|⟨_,_,next⟩
    · exact .inl (SeedAt.unique L.small seed seed' hit hd)
    exact .inr (.inl (seed.before L.small band next).2)
  refine ⟨number L ok band lt edit,fun _ => fed L band mem edit,?_⟩
  intro d wd nd hd
  rcases L.writes ok band le_rfl mem wd nd hd with seed|⟨m,_,other⟩
  · exact .inr (.inr (seed.before L.small band edit).2)
  rcases lt_trichotomy n m with less|rfl|more
  · exact .inr (.inl (edit.before other less).2)
  · exact .inl (edit.unique other)
  exact .inr (.inr (other.before edit more).2)

end Lachesis.FA4SplitContext.Tile.Input.Maps
#print axioms Lachesis.FA4SplitContext.Tile.Input.Maps.live
