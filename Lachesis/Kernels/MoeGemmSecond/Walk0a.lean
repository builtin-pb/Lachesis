import Kernels.MoeGemmSecond.Walk

/-! # The copies of one half round of stages

Written by `scripts/walk0.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

set_option maxHeartbeats 1000000 in
theorem w0_loop0_0 (h : Setup k d) {i G μ ρ ω X Y it a P : Nat} (hr : t.1.val % 2 = 0) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hi : i = t.1.val + 148 * it)
    (cont : Go k d t n 377 6 4 [(147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896)), (114, P), (113, 4), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X))] F) :
    Go k d t (n + 154) 208 6 4 [(0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))] (step0 k t.1 (16 * it + 8 * a + 0) ++ (step0 k t.1 (16 * it + 8 * a + 1) ++ (step0 k t.1 (16 * it + 8 * a + 2) ++ (step0 k t.1 (16 * it + 8 * a + 3) ++ F)))) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room
  have e0 : (16 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (16 * it + 8 * a + 0) / 8 = 2 * it + a := by omega
  have e2 : (((16 * it + 8 * a + 0) % 4 = 0) = True) := eq_true (by omega)
  have e3 : (16 * it + 8 * a + 1) % 8 = 1 := by omega
  have e4 : (16 * it + 8 * a + 1) / 8 = 2 * it + a := by omega
  have e5 : (((16 * it + 8 * a + 1) % 4 = 0) = False) := eq_false (by omega)
  have e6 : (16 * it + 8 * a + 2) % 8 = 2 := by omega
  have e7 : (16 * it + 8 * a + 2) / 8 = 2 * it + a := by omega
  have e8 : (((16 * it + 8 * a + 2) % 4 = 0) = False) := eq_false (by omega)
  have e9 : (16 * it + 8 * a + 3) % 8 = 3 := by omega
  have e10 : (16 * it + 8 * a + 3) / 8 = 2 * it + a := by omega
  have e11 : (((16 * it + 8 * a + 3) % 4 = 0) = False) := eq_false (by omega)
  simp only [step0, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hr, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 208) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 209) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 210) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 211) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 212) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 213) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 214) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 215) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 216) (ns := [(1024 * a + 384), 4294966912]) (w := (1024 * a)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 217) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 218) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 219) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.fence (pc := 220) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 221) (ns := [(adr t.1 0), 213056]) (w := (adr t.1 213056)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 222) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 223) (ns := [(adr t.1 0), 204800]) (w := (adr t.1 204800)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 224) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 225) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 226) (a := .tokenScales) (o := 204800) (o' := 213056) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfa h hG hT (j := (2 * a)) (by omega)) (by omega) (by omega)) rfl (src_sfa hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_sfa h hG hT (j := (2 * a)) (by omega)) (by omega) (by omega)) ?_
  refine Go.alu (pc := 227) (ns := [(adr t.1 0), 208896]) (w := (adr t.1 208896)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 228) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 229) (a := .weightScales) (o := 208896) (o' := 213056) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfb hG hT (j := (2 * a)) (by omega)) (by omega) (by omega)) rfl (src_sfb hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_sfb hG hT (j := (2 * a)) (by omega))) (by omega) (by omega)) ?_
  refine Go.alu (pc := 230) (ns := [1024]) (w := 1024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 231) (c := t.1) (o := 213056) (tx := 1024) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v167 => ?_
  refine Go.sel (b' := [(164, 1152921504606846976), (160, Y), (157, (1024 * a)), (153, (adr t.1 0)), (149, 0), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 232) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 233) (ns := [(adr t.1 212992), 4278190072]) (w := (adr (ld t.1) 212992)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 234) (ns := [0, 8184, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 235) (ns := [(adr t.1 0), 8192]) (w := (adr t.1 8192)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 236) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 237) (a := .tokens) (o := 8192) (o' := 212992) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a)) (c := 0) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 238) (ns := [0, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 239) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 240) (ns := [(adr t.1 0), 73728]) (w := (adr t.1 73728)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 241) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 242) (a := .weights) (o := 73728) (o' := 212992) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a)) (by omega))) (by omega) (by omega)) ?_
  refine Go.past (pc := 243) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 244) (ns := [49152]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 245) (c := t.1) (o := 212992) (tx := 49152) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (ld_even hr) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v176 => ?_
  refine Go.jump (pc := 246) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 250) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 257) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 258) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(188, 8), (187, (1 - P)), (186, P), (183, 1), (180, 1), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 259) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 260) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 261) (ns := [(adr t.1 8), 213120]) (w := (adr t.1 213128)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 263) (o := 213128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 264) (ns := [(1024 * a + 384), 4294967040]) (w := (1024 * a + 128)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 265) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 268) (ns := [(adr t.1 8), 213056]) (w := (adr t.1 213064)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 269) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 270) (c := t.1) (o := 213064) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v200 => ?_
  refine Go.alu (pc := 271) (ns := [(adr t.1 8), 212992]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 272) (ns := [(adr t.1 213000), 4278190072]) (w := (adr (ld t.1) 213000)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 273) (ns := [1, 8184, (adr t.1 8)]) (w := (adr t.1 8192)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 274) (ns := [(adr t.1 8192), 8192]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 275) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 276) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 277) (a := .tokens) (o := 16384) (o' := 213000) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 1)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 1)) (c := 0) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 278) (ns := [1, 13]) (w := 8192) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 279) (ns := [(adr t.1 8192), 8192]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 280) (ns := [(adr t.1 16384), 73728]) (w := (adr t.1 90112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 281) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 282) (a := .weights) (o := 90112) (o' := 213000) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 1)) (by omega))) (by omega) (by omega)) ?_
  refine Go.sel (b' := [(201, (adr t.1 213000)), (186, P), (183, 1), (180, 1), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 283) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 288) (ns := [49152]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 289) (c := t.1) (o := 213000) (tx := 49152) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (ld_even hr) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v213 => ?_
  refine Go.alu (pc := 290) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 291) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 292) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 293) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 294) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 295) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 296) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 297) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 298) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 299) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 300) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 301) (ns := [(adr t.1 16), 213120]) (w := (adr t.1 213136)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 302) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 303) (o := 213136) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 304) (ns := [(1024 * a + 384), 4294967168]) (w := (1024 * a + 256)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 305) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 306) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 307) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 308) (ns := [(adr t.1 16), 213056]) (w := (adr t.1 213072)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 309) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 310) (c := t.1) (o := 213072) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v234 => ?_
  refine Go.sel (b' := [(231, Y), (228, (1024 * a + 256)), (224, (adr t.1 16)), (220, P), (217, 2), (214, 1), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 311) (ns := [(adr t.1 16), 212992]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 312) (ns := [(adr t.1 213008), 4278190072]) (w := (adr (ld t.1) 213008)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 313) (ns := [2, 8184, (adr t.1 16)]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 314) (ns := [(adr t.1 16384), 8192]) (w := (adr t.1 24576)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 315) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 316) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 317) (a := .tokens) (o := 24576) (o' := 213008) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 2)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 2)) (c := 0) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 318) (ns := [2, 13]) (w := 16384) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 319) (ns := [(adr t.1 16384), 16384]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 320) (ns := [(adr t.1 32768), 73728]) (w := (adr t.1 106496)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 321) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 322) (a := .weights) (o := 106496) (o' := 213008) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 2)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 2)) (by omega))) (by omega) (by omega)) ?_
  refine Go.taken (pc := 323) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 328) (ns := [49152]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 329) (c := t.1) (o := 213008) (tx := 49152) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (ld_even hr) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v247 => ?_
  refine Go.alu (pc := 330) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 331) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 332) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 333) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 334) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 335) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 336) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 337) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 338) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(256, 24), (255, (1 - P)), (254, P), (251, 3), (248, 1), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 339) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 340) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 341) (ns := [(adr t.1 24), 213120]) (w := (adr t.1 213144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 342) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 343) (o := 213144) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 344) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 345) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 346) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 347) (ns := [(adr t.1 24), 213056]) (w := (adr t.1 213080)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 348) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 349) (c := t.1) (o := 213080) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v267 => ?_
  refine Go.alu (pc := 350) (ns := [(adr t.1 24), 212992]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 351) (ns := [(adr t.1 213016), 4278190072]) (w := (adr (ld t.1) 213016)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 352) (ns := [3, 8184, (adr t.1 24)]) (w := (adr t.1 24576)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 353) (ns := [(adr t.1 24576), 8192]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 354) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 355) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 356) (a := .tokens) (o := 32768) (o' := 213016) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 3)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 3)) (c := 0) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 357) (ns := [3, 13]) (w := 24576) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 358) (ns := [(adr t.1 24576), 24576]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 359) (ns := [(adr t.1 49152), 73728]) (w := (adr t.1 122880)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 361) (a := .weights) (o := 122880) (o' := 213016) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 3)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 3)) (by omega))) (by omega) (by omega)) ?_
  refine Go.taken (pc := 362) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(268, (adr t.1 213016)), (254, P), (251, 3), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 367) (ns := [49152]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 368) (c := t.1) (o := 213016) (tx := 49152) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (ld_even hr) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v280 => ?_
  refine Go.alu (pc := 369) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 370) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 371) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 372) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 373) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 374) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 375) (ns := [(1024 * a + 384), 512]) (w := (1024 * a + 896)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 376) (ns := [(4 * G + 2 * a), 1]) (w := (4 * G + 2 * a + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896)), (114, P), (113, 4), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w0_loop0_1 (h : Setup k d) {i G μ ρ ω X Y it a P : Nat} (hr : t.1.val % 2 = 1) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hi : i = t.1.val + 148 * it)
    (cont : Go k d t n 377 6 4 [(147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896)), (114, P), (113, 4), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X))] F) :
    Go k d t (n + 160) 208 6 4 [(0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))] (step0 k t.1 (16 * it + 8 * a + 0) ++ (step0 k t.1 (16 * it + 8 * a + 1) ++ (step0 k t.1 (16 * it + 8 * a + 2) ++ (step0 k t.1 (16 * it + 8 * a + 3) ++ F)))) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room
  have e0 : (16 * it + 8 * a + 0) % 8 = 0 := by omega
  have e1 : (16 * it + 8 * a + 0) / 8 = 2 * it + a := by omega
  have e2 : (((16 * it + 8 * a + 0) % 4 = 0) = True) := eq_true (by omega)
  have e3 : (16 * it + 8 * a + 1) % 8 = 1 := by omega
  have e4 : (16 * it + 8 * a + 1) / 8 = 2 * it + a := by omega
  have e5 : (((16 * it + 8 * a + 1) % 4 = 0) = False) := eq_false (by omega)
  have e6 : (16 * it + 8 * a + 2) % 8 = 2 := by omega
  have e7 : (16 * it + 8 * a + 2) / 8 = 2 * it + a := by omega
  have e8 : (((16 * it + 8 * a + 2) % 4 = 0) = False) := eq_false (by omega)
  have e9 : (16 * it + 8 * a + 3) % 8 = 3 := by omega
  have e10 : (16 * it + 8 * a + 3) / 8 = 2 * it + a := by omega
  have e11 : (((16 * it + 8 * a + 3) % 4 = 0) = False) := eq_false (by omega)
  simp only [step0, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hr, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte, Nat.one_ne_zero]
  refine Go.alu (pc := 208) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 209) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 210) (ns := [0, 3]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 211) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 212) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 213) (ns := [(adr t.1 0), 213120]) (w := (adr t.1 213120)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 214) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 215) (o := 213120) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 216) (ns := [(1024 * a + 384), 4294966912]) (w := (1024 * a)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 217) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 218) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 219) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.fence (pc := 220) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 221) (ns := [(adr t.1 0), 213056]) (w := (adr t.1 213056)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 222) (ns := [0, 504, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 223) (ns := [(adr t.1 0), 204800]) (w := (adr t.1 204800)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 224) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 225) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 226) (a := .tokenScales) (o := 204800) (o' := 213056) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfa h hG hT (j := (2 * a)) (by omega)) (by omega) (by omega)) rfl (src_sfa hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_sfa h hG hT (j := (2 * a)) (by omega)) (by omega) (by omega)) ?_
  refine Go.alu (pc := 227) (ns := [(adr t.1 0), 208896]) (w := (adr t.1 208896)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 228) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 229) (a := .weightScales) (o := 208896) (o' := 213056) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfb hG hT (j := (2 * a)) (by omega)) (by omega) (by omega)) rfl (src_sfb hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_sfb hG hT (j := (2 * a)) (by omega))) (by omega) (by omega)) ?_
  refine Go.alu (pc := 230) (ns := [1024]) (w := 1024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 231) (c := t.1) (o := 213056) (tx := 1024) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v167 => ?_
  refine Go.sel (b' := [(164, 1152921504606846976), (160, (Y + 64)), (157, (1024 * a)), (153, (adr t.1 0)), (149, 1), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 0), (114, P), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 232) (ns := [(adr t.1 0), 212992]) (w := (adr t.1 212992)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 233) (ns := [(adr t.1 212992), 4278190072]) (w := (adr (ld t.1) 212992)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 234) (ns := [0, 8184, (adr t.1 0)]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 235) (ns := [(adr t.1 0), 8192]) (w := (adr t.1 8192)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 236) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 237) (a := .tokens) (o := 8192) (o' := 212992) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a)) (c := 1) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 238) (ns := [0, 13]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 239) (ns := [(adr t.1 0), 0]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 240) (ns := [(adr t.1 0), 73728]) (w := (adr t.1 73728)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 241) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 242) (a := .weights) (o := 73728) (o' := 212992) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a)) (by omega))) (by omega) (by omega)) ?_
  refine Go.taken (pc := 243) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 247) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 248) (v := (adr t.1 212992)) (v' := (adr (ld t.1) 212992)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 249) (c := (ld t.1)) (o := 212992) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v179 => ?_
  refine Go.alu (pc := 250) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [0, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0, 1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 257) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 258) (ns := [1, 3]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(188, 8), (187, (1 - P)), (186, P), (183, 1), (180, 0), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 259) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 260) (ns := [(adr t.1 0), 8]) (w := (adr t.1 8)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 261) (ns := [(adr t.1 8), 213120]) (w := (adr t.1 213128)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 263) (o := 213128) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 264) (ns := [(1024 * a + 384), 4294967040]) (w := (1024 * a + 128)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 265) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 268) (ns := [(adr t.1 8), 213056]) (w := (adr t.1 213064)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 269) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 270) (c := t.1) (o := 213064) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v200 => ?_
  refine Go.alu (pc := 271) (ns := [(adr t.1 8), 212992]) (w := (adr t.1 213000)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 272) (ns := [(adr t.1 213000), 4278190072]) (w := (adr (ld t.1) 213000)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 273) (ns := [1, 8184, (adr t.1 8)]) (w := (adr t.1 8192)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 274) (ns := [(adr t.1 8192), 8192]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 275) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 276) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 277) (a := .tokens) (o := 16384) (o' := 213000) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 1)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 1)) (c := 1) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 278) (ns := [1, 13]) (w := 8192) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 279) (ns := [(adr t.1 8192), 8192]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 280) (ns := [(adr t.1 16384), 73728]) (w := (adr t.1 90112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 281) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 282) (a := .weights) (o := 90112) (o' := 213000) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 1)) (by omega))) (by omega) (by omega)) ?_
  refine Go.sel (b' := [(201, (adr t.1 213000)), (186, P), (183, 1), (180, 0), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 283) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 284) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 285) (v := (adr t.1 213000)) (v' := (adr (ld t.1) 213000)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 286) (c := (ld t.1)) (o := 213000) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v211 => ?_
  refine Go.jump (pc := 287) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 290) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 291) (ns := [1, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 292) (ns := [1, 1]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 293) (ns := [0, 2, 0]) (w := 2) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 294) (ns := [2, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 295) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 296) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 297) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 298) (ns := [2, 3]) (w := 16) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 299) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 300) (ns := [(adr t.1 0), 16]) (w := (adr t.1 16)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 301) (ns := [(adr t.1 16), 213120]) (w := (adr t.1 213136)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 302) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 303) (o := 213136) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 304) (ns := [(1024 * a + 384), 4294967168]) (w := (1024 * a + 256)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 305) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 306) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 307) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 308) (ns := [(adr t.1 16), 213056]) (w := (adr t.1 213072)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(232, (adr t.1 213072)), (231, (Y + 64)), (228, (1024 * a + 256)), (224, (adr t.1 16)), (220, P), (217, 2), (214, 0), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 309) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 310) (c := t.1) (o := 213072) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v234 => ?_
  refine Go.alu (pc := 311) (ns := [(adr t.1 16), 212992]) (w := (adr t.1 213008)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 312) (ns := [(adr t.1 213008), 4278190072]) (w := (adr (ld t.1) 213008)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 313) (ns := [2, 8184, (adr t.1 16)]) (w := (adr t.1 16384)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 314) (ns := [(adr t.1 16384), 8192]) (w := (adr t.1 24576)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 315) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 316) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 317) (a := .tokens) (o := 24576) (o' := 213008) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 2)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 2)) (c := 1) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 318) (ns := [2, 13]) (w := 16384) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 319) (ns := [(adr t.1 16384), 16384]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 320) (ns := [(adr t.1 32768), 73728]) (w := (adr t.1 106496)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 321) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 322) (a := .weights) (o := 106496) (o' := 213008) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 2)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 2)) (by omega))) (by omega) (by omega)) ?_
  refine Go.past (pc := 323) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 324) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 325) (v := (adr t.1 213008)) (v' := (adr (ld t.1) 213008)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 326) (c := (ld t.1)) (o := 213008) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v245 => ?_
  refine Go.jump (pc := 327) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 330) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 331) (ns := [2, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 332) (ns := [2, 1]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 333) (ns := [0, 3, 0]) (w := 3) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 334) (ns := [3, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(252, 0), (251, 3), (248, 0), (220, P), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 335) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 336) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 337) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 338) (ns := [3, 3]) (w := 24) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 339) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 340) (ns := [(adr t.1 0), 24]) (w := (adr t.1 24)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 341) (ns := [(adr t.1 24), 213120]) (w := (adr t.1 213144)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 342) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 343) (o := 213144) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 344) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 345) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 346) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 347) (ns := [(adr t.1 24), 213056]) (w := (adr t.1 213080)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 348) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 349) (c := t.1) (o := 213080) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v267 => ?_
  refine Go.alu (pc := 350) (ns := [(adr t.1 24), 212992]) (w := (adr t.1 213016)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 351) (ns := [(adr t.1 213016), 4278190072]) (w := (adr (ld t.1) 213016)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 352) (ns := [3, 8184, (adr t.1 24)]) (w := (adr t.1 24576)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 353) (ns := [(adr t.1 24576), 8192]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 354) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 355) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 356) (a := .tokens) (o := 32768) (o' := 213016) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 3)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 3)) (c := 1) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 357) (ns := [3, 13]) (w := 24576) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 358) (ns := [(adr t.1 24576), 24576]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(274, (adr t.1 49152)), (272, 1152921504606846976), (269, (adr (ld t.1) 213016)), (268, (adr t.1 213016)), (254, P), (251, 3), (248, 0), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a)), (148, (1024 * a + 384))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 359) (ns := [(adr t.1 49152), 73728]) (w := (adr t.1 122880)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 361) (a := .weights) (o := 122880) (o' := 213016) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 3)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 3)) (by omega))) (by omega) (by omega)) ?_
  refine Go.past (pc := 362) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 363) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 364) (v := (adr t.1 213016)) (v' := (adr (ld t.1) 213016)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 365) (c := (ld t.1)) (o := 213016) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v278 => ?_
  refine Go.jump (pc := 366) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 369) (ns := [3, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 370) (ns := [3, 1]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 371) (ns := [0, 4, 0]) (w := 4) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 372) (ns := [4, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 373) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 374) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 375) (ns := [(1024 * a + 384), 512]) (w := (1024 * a + 896)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 376) (ns := [(4 * G + 2 * a), 1]) (w := (4 * G + 2 * a + 1)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896)), (114, P), (113, 4), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w0_loop4_0 (h : Setup k d) {i G μ ρ ω X Y it a P : Nat} (hr : t.1.val % 2 = 0) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hi : i = t.1.val + 148 * it)
    (cont : Go k d t n 377 6 4 [(147, (4 * G + 2 * a + 2)), (148, (1024 * a + 1408)), (114, (1 - P)), (113, 0), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X))] F) :
    Go k d t (n + 154) 208 6 4 [(0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 4), (114, P), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))] (step0 k t.1 (16 * it + 8 * a + 4) ++ (step0 k t.1 (16 * it + 8 * a + 5) ++ (step0 k t.1 (16 * it + 8 * a + 6) ++ (step0 k t.1 (16 * it + 8 * a + 7) ++ F)))) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room
  have e0 : (16 * it + 8 * a + 4) % 8 = 4 := by omega
  have e1 : (16 * it + 8 * a + 4) / 8 = 2 * it + a := by omega
  have e2 : (((16 * it + 8 * a + 4) % 4 = 0) = True) := eq_true (by omega)
  have e3 : (16 * it + 8 * a + 5) % 8 = 5 := by omega
  have e4 : (16 * it + 8 * a + 5) / 8 = 2 * it + a := by omega
  have e5 : (((16 * it + 8 * a + 5) % 4 = 0) = False) := eq_false (by omega)
  have e6 : (16 * it + 8 * a + 6) % 8 = 6 := by omega
  have e7 : (16 * it + 8 * a + 6) / 8 = 2 * it + a := by omega
  have e8 : (((16 * it + 8 * a + 6) % 4 = 0) = False) := eq_false (by omega)
  have e9 : (16 * it + 8 * a + 7) % 8 = 7 := by omega
  have e10 : (16 * it + 8 * a + 7) / 8 = 2 * it + a := by omega
  have e11 : (((16 * it + 8 * a + 7) % 4 = 0) = False) := eq_false (by omega)
  simp only [step0, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hr, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]
  refine Go.alu (pc := 208) (ns := [0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 209) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 210) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 211) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 212) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 213) (ns := [(adr t.1 32), 213120]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 214) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 215) (o := 213152) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 216) (ns := [(1024 * a + 896), 4294966912]) (w := (1024 * a + 512)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 217) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 218) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 219) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.fence (pc := 220) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 221) (ns := [(adr t.1 32), 213056]) (w := (adr t.1 213088)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 222) (ns := [4, 504, (adr t.1 32)]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 223) (ns := [(adr t.1 2048), 204800]) (w := (adr t.1 206848)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 224) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 225) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 226) (a := .tokenScales) (o := 206848) (o' := 213088) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfa h hG hT (j := (2 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_sfa hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_sfa h hG hT (j := (2 * a + 1)) (by omega)) (by omega) (by omega)) ?_
  refine Go.alu (pc := 227) (ns := [(adr t.1 2048), 208896]) (w := (adr t.1 210944)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 228) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 229) (a := .weightScales) (o := 210944) (o' := 213088) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfb hG hT (j := (2 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_sfb hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_sfb hG hT (j := (2 * a + 1)) (by omega))) (by omega) (by omega)) ?_
  refine Go.alu (pc := 230) (ns := [1024]) (w := 1024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 231) (c := t.1) (o := 213088) (tx := 1024) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v167 => ?_
  refine Go.sel (b' := [(164, 1152921504606846976), (160, Y), (157, (1024 * a + 512)), (153, (adr t.1 32)), (149, 0), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 4), (114, P), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 232) (ns := [(adr t.1 32), 212992]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 233) (ns := [(adr t.1 213024), 4278190072]) (w := (adr (ld t.1) 213024)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 234) (ns := [4, 8184, (adr t.1 32)]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 235) (ns := [(adr t.1 32768), 8192]) (w := (adr t.1 40960)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 236) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 237) (a := .tokens) (o := 40960) (o' := 213024) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 4)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 4)) (c := 0) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 238) (ns := [4, 13]) (w := 32768) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 239) (ns := [(adr t.1 32768), 32768]) (w := (adr t.1 65536)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 240) (ns := [(adr t.1 65536), 73728]) (w := (adr t.1 139264)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 241) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 242) (a := .weights) (o := 139264) (o' := 213024) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 4)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 4)) (by omega))) (by omega) (by omega)) ?_
  refine Go.past (pc := 243) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 244) (ns := [49152]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 245) (c := t.1) (o := 213024) (tx := 49152) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (ld_even hr) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v176 => ?_
  refine Go.jump (pc := 246) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 250) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 257) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 258) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(188, 40), (187, (1 - P)), (186, P), (183, 5), (180, 1), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 259) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 260) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 261) (ns := [(adr t.1 40), 213120]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 263) (o := 213160) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 264) (ns := [(1024 * a + 896), 4294967040]) (w := (1024 * a + 640)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 265) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 268) (ns := [(adr t.1 40), 213056]) (w := (adr t.1 213096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 269) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 270) (c := t.1) (o := 213096) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v200 => ?_
  refine Go.alu (pc := 271) (ns := [(adr t.1 40), 212992]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 272) (ns := [(adr t.1 213032), 4278190072]) (w := (adr (ld t.1) 213032)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 273) (ns := [5, 8184, (adr t.1 40)]) (w := (adr t.1 40960)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 274) (ns := [(adr t.1 40960), 8192]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 275) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 276) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 277) (a := .tokens) (o := 49152) (o' := 213032) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 5)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 5)) (c := 0) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 278) (ns := [5, 13]) (w := 40960) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 279) (ns := [(adr t.1 40960), 40960]) (w := (adr t.1 81920)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 280) (ns := [(adr t.1 81920), 73728]) (w := (adr t.1 155648)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 281) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 282) (a := .weights) (o := 155648) (o' := 213032) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 5)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 5)) (by omega))) (by omega) (by omega)) ?_
  refine Go.sel (b' := [(201, (adr t.1 213032)), (186, P), (183, 5), (180, 1), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.taken (pc := 283) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 288) (ns := [49152]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 289) (c := t.1) (o := 213032) (tx := 49152) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (ld_even hr) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v213 => ?_
  refine Go.alu (pc := 290) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 291) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 292) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 293) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 294) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 295) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 296) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 297) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 298) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 299) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 300) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 301) (ns := [(adr t.1 48), 213120]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 302) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 303) (o := 213168) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 304) (ns := [(1024 * a + 896), 4294967168]) (w := (1024 * a + 768)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 305) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 306) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 307) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 308) (ns := [(adr t.1 48), 213056]) (w := (adr t.1 213104)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 309) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 310) (c := t.1) (o := 213104) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v234 => ?_
  refine Go.sel (b' := [(231, Y), (228, (1024 * a + 768)), (224, (adr t.1 48)), (220, P), (217, 6), (214, 1), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 311) (ns := [(adr t.1 48), 212992]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 312) (ns := [(adr t.1 213040), 4278190072]) (w := (adr (ld t.1) 213040)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 313) (ns := [6, 8184, (adr t.1 48)]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 314) (ns := [(adr t.1 49152), 8192]) (w := (adr t.1 57344)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 315) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 316) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 317) (a := .tokens) (o := 57344) (o' := 213040) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 6)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 6)) (c := 0) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 318) (ns := [6, 13]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 319) (ns := [(adr t.1 49152), 49152]) (w := (adr t.1 98304)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 320) (ns := [(adr t.1 98304), 73728]) (w := (adr t.1 172032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 321) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 322) (a := .weights) (o := 172032) (o' := 213040) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 6)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 6)) (by omega))) (by omega) (by omega)) ?_
  refine Go.taken (pc := 323) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 328) (ns := [49152]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 329) (c := t.1) (o := 213040) (tx := 49152) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (ld_even hr) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v247 => ?_
  refine Go.alu (pc := 330) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 331) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 332) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 333) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 334) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 335) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 336) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 337) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 338) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(256, 56), (255, (1 - P)), (254, P), (251, 7), (248, 1), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 339) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 340) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 341) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 342) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 343) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 344) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 345) (ns := [0, 6]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 346) (ns := [Y, 0]) (w := Y) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 347) (ns := [(adr t.1 56), 213056]) (w := (adr t.1 213112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 348) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 349) (c := t.1) (o := 213112) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v267 => ?_
  refine Go.alu (pc := 350) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 351) (ns := [(adr t.1 213048), 4278190072]) (w := (adr (ld t.1) 213048)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 352) (ns := [7, 8184, (adr t.1 56)]) (w := (adr t.1 57344)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 353) (ns := [(adr t.1 57344), 8192]) (w := (adr t.1 65536)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 354) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 355) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 356) (a := .tokens) (o := 65536) (o' := 213048) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 7)) (c := 0) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 7)) (c := 0) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 357) (ns := [7, 13]) (w := 57344) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 358) (ns := [(adr t.1 57344), 57344]) (w := (adr t.1 114688)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 359) (ns := [(adr t.1 114688), 73728]) (w := (adr t.1 188416)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 361) (a := .weights) (o := 188416) (o' := 213048) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 7)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 7)) (by omega))) (by omega) (by omega)) ?_
  refine Go.taken (pc := 362) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.sel (b' := [(268, (adr t.1 213048)), (254, P), (251, 7), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 367) (ns := [49152]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 368) (c := t.1) (o := 213048) (tx := 49152) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) (ld_even hr) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v280 => ?_
  refine Go.alu (pc := 369) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 370) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 371) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 372) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 373) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 374) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 375) (ns := [(1024 * a + 896), 512]) (w := (1024 * a + 1408)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 376) (ns := [(4 * G + 2 * a + 1), 1]) (w := (4 * G + 2 * a + 2)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(147, (4 * G + 2 * a + 2)), (148, (1024 * a + 1408)), (114, (1 - P)), (113, 0), (0, 0), (5, (k.arg 1)), (11, (k.arg 0)), (12, 0), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

set_option maxHeartbeats 1000000 in
theorem w0_loop4_1 (h : Setup k d) {i G μ ρ ω X Y it a P : Nat} (hr : t.1.val % 2 = 1) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hi : i = t.1.val + 148 * it)
    (cont : Go k d t n 377 6 4 [(147, (4 * G + 2 * a + 2)), (148, (1024 * a + 1408)), (114, (1 - P)), (113, 0), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X))] F) :
    Go k d t (n + 160) 208 6 4 [(0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 4), (114, P), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))] (step0 k t.1 (16 * it + 8 * a + 4) ++ (step0 k t.1 (16 * it + 8 * a + 5) ++ (step0 k t.1 (16 * it + 8 * a + 6) ++ (step0 k t.1 (16 * it + 8 * a + 7) ++ F)))) := by
  have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room
  have e0 : (16 * it + 8 * a + 4) % 8 = 4 := by omega
  have e1 : (16 * it + 8 * a + 4) / 8 = 2 * it + a := by omega
  have e2 : (((16 * it + 8 * a + 4) % 4 = 0) = True) := eq_true (by omega)
  have e3 : (16 * it + 8 * a + 5) % 8 = 5 := by omega
  have e4 : (16 * it + 8 * a + 5) / 8 = 2 * it + a := by omega
  have e5 : (((16 * it + 8 * a + 5) % 4 = 0) = False) := eq_false (by omega)
  have e6 : (16 * it + 8 * a + 6) % 8 = 6 := by omega
  have e7 : (16 * it + 8 * a + 6) / 8 = 2 * it + a := by omega
  have e8 : (((16 * it + 8 * a + 6) % 4 = 0) = False) := eq_false (by omega)
  have e9 : (16 * it + 8 * a + 7) % 8 = 7 := by omega
  have e10 : (16 * it + 8 * a + 7) / 8 = 2 * it + a := by omega
  have e11 : (((16 * it + 8 * a + 7) % 4 = 0) = False) := eq_false (by omega)
  simp only [step0, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hr, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte, Nat.one_ne_zero]
  refine Go.alu (pc := 208) (ns := [1, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 209) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 210) (ns := [4, 3]) (w := 32) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 211) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 212) (ns := [(adr t.1 0), 32]) (w := (adr t.1 32)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 213) (ns := [(adr t.1 32), 213120]) (w := (adr t.1 213152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 214) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 215) (o := 213152) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 216) (ns := [(1024 * a + 896), 4294966912]) (w := (1024 * a + 512)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 217) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 218) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 219) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.fence (pc := 220) h rfl rfl (by first | rfl | omega) ?_
  refine Go.alu (pc := 221) (ns := [(adr t.1 32), 213056]) (w := (adr t.1 213088)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 222) (ns := [4, 504, (adr t.1 32)]) (w := (adr t.1 2048)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 223) (ns := [(adr t.1 2048), 204800]) (w := (adr t.1 206848)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 224) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 225) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 226) (a := .tokenScales) (o := 206848) (o' := 213088) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfa h hG hT (j := (2 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_sfa hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_sfa h hG hT (j := (2 * a + 1)) (by omega)) (by omega) (by omega)) ?_
  refine Go.alu (pc := 227) (ns := [(adr t.1 2048), 208896]) (w := (adr t.1 210944)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 228) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 229) (a := .weightScales) (o := 210944) (o' := 213088) (c := t.1) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_sfb hG hT (j := (2 * a + 1)) (by omega)) (by omega) (by omega)) rfl (src_sfb hG hT hi (by omega) (by omega) (by omega)) (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_sfb hG hT (j := (2 * a + 1)) (by omega))) (by omega) (by omega)) ?_
  refine Go.alu (pc := 230) (ns := [1024]) (w := 1024) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 231) (c := t.1) (o := 213088) (tx := 1024) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v167 => ?_
  refine Go.sel (b' := [(164, 1152921504606846976), (160, (Y + 64)), (157, (1024 * a + 512)), (153, (adr t.1 32)), (149, 1), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (113, 4), (114, P), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 232) (ns := [(adr t.1 32), 212992]) (w := (adr t.1 213024)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 233) (ns := [(adr t.1 213024), 4278190072]) (w := (adr (ld t.1) 213024)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 234) (ns := [4, 8184, (adr t.1 32)]) (w := (adr t.1 32768)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 235) (ns := [(adr t.1 32768), 8192]) (w := (adr t.1 40960)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 236) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 237) (a := .tokens) (o := 40960) (o' := 213024) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 4)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 4)) (c := 1) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 238) (ns := [4, 13]) (w := 32768) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 239) (ns := [(adr t.1 32768), 32768]) (w := (adr t.1 65536)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 240) (ns := [(adr t.1 65536), 73728]) (w := (adr t.1 139264)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 241) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 242) (a := .weights) (o := 139264) (o' := 213024) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 4)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 4)) (by omega))) (by omega) (by omega)) ?_
  refine Go.taken (pc := 243) (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 247) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 248) (v := (adr t.1 213024)) (v' := (adr (ld t.1) 213024)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 249) (c := (ld t.1)) (o := 213024) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v179 => ?_
  refine Go.alu (pc := 250) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 251) (ns := [4, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 252) (ns := [4, 1]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 253) (ns := [0, 5, 0]) (w := 5) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 254) (ns := [5, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 255) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 256) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 257) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 258) (ns := [5, 3]) (w := 40) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(188, 40), (187, (1 - P)), (186, P), (183, 5), (180, 0), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 259) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 260) (ns := [(adr t.1 0), 40]) (w := (adr t.1 40)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 261) (ns := [(adr t.1 40), 213120]) (w := (adr t.1 213160)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 262) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 263) (o := 213160) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 264) (ns := [(1024 * a + 896), 4294967040]) (w := (1024 * a + 640)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 265) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 266) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 267) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 268) (ns := [(adr t.1 40), 213056]) (w := (adr t.1 213096)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 269) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 270) (c := t.1) (o := 213096) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v200 => ?_
  refine Go.alu (pc := 271) (ns := [(adr t.1 40), 212992]) (w := (adr t.1 213032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 272) (ns := [(adr t.1 213032), 4278190072]) (w := (adr (ld t.1) 213032)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 273) (ns := [5, 8184, (adr t.1 40)]) (w := (adr t.1 40960)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 274) (ns := [(adr t.1 40960), 8192]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 275) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 276) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 277) (a := .tokens) (o := 49152) (o' := 213032) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 5)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 5)) (c := 1) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 278) (ns := [5, 13]) (w := 40960) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 279) (ns := [(adr t.1 40960), 40960]) (w := (adr t.1 81920)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 280) (ns := [(adr t.1 81920), 73728]) (w := (adr t.1 155648)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 281) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 282) (a := .weights) (o := 155648) (o' := 213032) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 5)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 5)) (by omega))) (by omega) (by omega)) ?_
  refine Go.sel (b' := [(201, (adr t.1 213032)), (186, P), (183, 5), (180, 0), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.past (pc := 283) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 284) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 285) (v := (adr t.1 213032)) (v' := (adr (ld t.1) 213032)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 286) (c := (ld t.1)) (o := 213032) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v211 => ?_
  refine Go.jump (pc := 287) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 290) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 291) (ns := [5, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 292) (ns := [5, 1]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 293) (ns := [0, 6, 0]) (w := 6) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 294) (ns := [6, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 295) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 296) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 297) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 298) (ns := [6, 3]) (w := 48) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 299) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 300) (ns := [(adr t.1 0), 48]) (w := (adr t.1 48)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 301) (ns := [(adr t.1 48), 213120]) (w := (adr t.1 213168)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 302) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 303) (o := 213168) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 304) (ns := [(1024 * a + 896), 4294967168]) (w := (1024 * a + 768)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 305) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 306) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 307) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 308) (ns := [(adr t.1 48), 213056]) (w := (adr t.1 213104)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(232, (adr t.1 213104)), (231, (Y + 64)), (228, (1024 * a + 768)), (224, (adr t.1 48)), (220, P), (217, 6), (214, 0), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 309) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 310) (c := t.1) (o := 213104) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v234 => ?_
  refine Go.alu (pc := 311) (ns := [(adr t.1 48), 212992]) (w := (adr t.1 213040)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 312) (ns := [(adr t.1 213040), 4278190072]) (w := (adr (ld t.1) 213040)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 313) (ns := [6, 8184, (adr t.1 48)]) (w := (adr t.1 49152)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 314) (ns := [(adr t.1 49152), 8192]) (w := (adr t.1 57344)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 315) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 316) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 317) (a := .tokens) (o := 57344) (o' := 213040) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 6)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 6)) (c := 1) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 318) (ns := [6, 13]) (w := 49152) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 319) (ns := [(adr t.1 49152), 49152]) (w := (adr t.1 98304)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 320) (ns := [(adr t.1 98304), 73728]) (w := (adr t.1 172032)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 321) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 322) (a := .weights) (o := 172032) (o' := 213040) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 6)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 6)) (by omega))) (by omega) (by omega)) ?_
  refine Go.past (pc := 323) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 324) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 325) (v := (adr t.1 213040)) (v' := (adr (ld t.1) 213040)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 326) (c := (ld t.1)) (o := 213040) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v245 => ?_
  refine Go.jump (pc := 327) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 330) (ns := [1, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 331) (ns := [6, 7]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 332) (ns := [6, 1]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 333) (ns := [0, 7, 0]) (w := 7) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 334) (ns := [7, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b' := [(252, 0), (251, 7), (248, 0), (220, P), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 335) (ns := [1, 0, 0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 336) (ns := [P, 0]) (w := P) (h.text t) rfl rfl rfl rfl rfl (a_xor_zero (by omega)) ?_
  refine Go.alu (pc := 337) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 338) (ns := [7, 3]) (w := 56) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 339) (ns := [t.1 % 2 * 2 ^ 24 + 1024]) (w := (adr t.1 0)) (h.text t) rfl rfl rfl rfl rfl sMov ?_
  refine Go.alu (pc := 340) (ns := [(adr t.1 0), 56]) (w := (adr t.1 56)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 341) (ns := [(adr t.1 56), 213120]) (w := (adr t.1 213176)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 342) (ns := [10000000]) (w := 10000000) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.wait (pc := 343) (o := 213176) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega)) ?_
  refine Go.alu (pc := 344) (ns := [1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 345) (ns := [1, 6]) (w := 64) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 346) (ns := [Y, 64]) (w := (Y + 64)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 347) (ns := [(adr t.1 56), 213056]) (w := (adr t.1 213112)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 348) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.arrive (pc := 349) (c := t.1) (o := 213112) (tx := 0) h rfl rfl (by first | rfl | omega) (.inl ⟨rfl, rfl⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v267 => ?_
  refine Go.alu (pc := 350) (ns := [(adr t.1 56), 212992]) (w := (adr t.1 213048)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 351) (ns := [(adr t.1 213048), 4278190072]) (w := (adr (ld t.1) 213048)) (h.text t) rfl rfl rfl rfl rfl (sLead (by omega) (by omega)) ?_
  refine Go.alu (pc := 352) (ns := [7, 8184, (adr t.1 56)]) (w := (adr t.1 57344)) (h.text t) rfl rfl rfl rfl rfl (sMad (by omega) (by omega)) ?_
  refine Go.alu (pc := 353) (ns := [(adr t.1 57344), 8192]) (w := (adr t.1 65536)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.alu (pc := 354) (ns := [1152921504606846976]) (w := 1152921504606846976) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.policy (pc := 355) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 356) (a := .tokens) (o := 65536) (o' := 213048) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_tokens h hG hT (j := (8 * a + 7)) (c := 1) (by omega) (by decide)) (by omega) (by omega)) rfl (src_tokens hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_tokens hG hT (j := (8 * a + 7)) (c := 1) (by omega) (by decide) h) (by omega) (by omega)) ?_
  refine Go.alu (pc := 357) (ns := [7, 13]) (w := 57344) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 358) (ns := [(adr t.1 57344), 57344]) (w := (adr t.1 114688)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.sel (b' := [(274, (adr t.1 114688)), (272, 1152921504606846976), (269, (adr (ld t.1) 213048)), (268, (adr t.1 213048)), (254, P), (251, 7), (248, 0), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X)), (147, (4 * G + 2 * a + 1)), (148, (1024 * a + 896))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  refine Go.alu (pc := 359) (ns := [(adr t.1 114688), 73728]) (w := (adr t.1 188416)) (h.text t) rfl rfl rfl rfl rfl (sAdd (by omega) (by omega)) ?_
  refine Go.policy (pc := 360) h rfl rfl rfl (by decide) ?_
  refine Go.load (pc := 361) (a := .weights) (o := 188416) (o' := 213048) (c := (ld t.1)) h rfl rfl (by first | rfl | omega) (dA rfl (by omega) (by decide) rfl) rfl (dA rfl (by omega) (by decide) rfl) rfl rfl (by decide) (Within.cast (within_weights hG hT (j := (8 * a + 7)) (by omega)) (by omega) (by omega)) rfl (src_weights hG hT hi (by omega) (by omega) (by omega)) (by decide) (ld_ld _) (fun e => by cases e) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega) (Srcs.cast (written_all h (by decide) (within_weights hG hT (j := (8 * a + 7)) (by omega))) (by omega) (by omega)) ?_
  refine Go.past (pc := 362) (h.text t) rfl rfl rfl rfl ?_
  refine Go.alu (pc := 363) (ns := [0]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.mapa (pc := 364) (v := (adr t.1 213048)) (v' := (adr (ld t.1) 213048)) h rfl rfl rfl rfl (mapaLead h (by omega)) ?_
  refine Go.arrive (pc := 365) (c := (ld t.1)) (o := 213048) (tx := 0) h rfl rfl (by first | rfl | omega) (.inr ⟨rfl, ld_ld _⟩) (dA rfl (by omega) (by decide) rfl) rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v278 => ?_
  refine Go.jump (pc := 366) (h.text t) rfl rfl ?_
  refine Go.alu (pc := 369) (ns := [7, 7]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 370) (ns := [7, 1]) (w := 8) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 371) (ns := [0, 8, 1]) (w := 0) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 372) (ns := [0, 0]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 373) (ns := [1, 0, 1]) (w := 1) (h.text t) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 374) (ns := [P, 1]) (w := (1 - P)) (h.text t) rfl rfl rfl rfl rfl ((a_flip (by omega) (by decide)).trans (by omega)) ?_
  refine Go.alu (pc := 375) (ns := [(1024 * a + 896), 512]) (w := (1024 * a + 1408)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.alu (pc := 376) (ns := [(4 * G + 2 * a + 1), 1]) (w := (4 * G + 2 * a + 2)) (h.text t) rfl rfl rfl rfl rfl ((a_add ..).trans (by omega)) ?_
  refine Go.sel (b' := [(147, (4 * G + 2 * a + 2)), (148, (1024 * a + 1408)), (114, (1 - P)), (113, 0), (0, 1), (5, (k.arg 1)), (11, (k.arg 0)), (12, 1), (15, 0), (94, t.1), (98, 4398048608256), (102, 4398048870400), (106, 4398048083968), (110, 4398048346112), (115, (pre k G)), (116, it), (121, G), (143, (128 * (ρ % (16 * μ) / ω))), (144, Y), (145, X), (146, (7168 * G + X))]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
  exact cont

end
end Lachesis.MoeGemmSecond
