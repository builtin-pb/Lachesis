import LachesisAMD.Model

/-!
Exact gfx1201 encodings, including operands. Each line contains all dwords
of one instruction in program order (uppercase, most significant digit first).
The ELF extractor checks the symbol extent. No ignored suffix or unknown op.
-/

namespace Lachesis.AMD

def decodeLine : String → Option Instr
  | "38000075" => some .orGroup       -- v_or_b32_e32 v0, ttmp9, v0
  | "BE82007E" => some .saveExec      -- s_mov_b32 s2, exec_lo
  | "BF870001" => some .delay         -- s_delay_alu instid0(VALU_DEP_1)
  | "7D940080" => some .cmpxZero      -- v_cmpx_eq_u32_e32 0, v0
  | "BFA5000B" => some (.branchEmpty 11)  -- s_cbranch_execz 11
  | "BF850001" => some .clause        -- s_clause 0x1
  | "F4000080 F8000000" => some .loadValue  -- s_load_b32 s2, s[0:1], 0x0
  | "F4002000 F8000008" => some .loadPtr    -- s_load_b64 s[0:1], s[0:1], 0x8
  | "BFC70000" => some .waitKM        -- s_wait_kmcnt 0x0
  | "CA100080 00000002" => some .dualZero   -- v0 := 0, v1 := s2
  | "CA220002 01000082" => some .dualShift  -- v1 := s2, v0 := v0 << 2
  | "EE068000 00800000 00000000" => some .store -- global_store_b32 v0, v1, s[0:1]
  | "BFB00000" => some .halt          -- s_endpgm
  | _ => none

def boundary : List Instr → Nat → Bool
  | [], _ => false
  | _ :: _, 0 => true
  | op :: rest, n+1 => op.width ≤ n+1 && boundary rest (n+1 - op.width)

def layout : List Instr → Bool
  | [] => false
  | .halt :: rest => rest.isEmpty
  | .branchEmpty n :: rest => boundary rest n && layout rest
  | _ :: rest => layout rest

def decode (text : String) : Option (List Instr) := do
  let lines := (text.splitToList (· == '\n')).filter (· != "")
  let code ← lines.mapM decodeLine
  guard (layout code)
  return code

end Lachesis.AMD
