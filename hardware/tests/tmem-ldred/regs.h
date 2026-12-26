// Register lists for the inline asm of value.cu and orders.cu: RLn names %0..%(n-1); ROn/RIn(b) are r[b..b+n-1] as outputs/inputs;
// NRn is the operand after the list (the reduction), NAn the one after that (the address).
#pragma once
#define RL1 "%0"
#define RO1(b) "=r"(r[b])
#define RI1(b) "r"(r[b])
#define NR1 "%1"
#define NA1 "%2"
#define RL2 "%0,%1"
#define RO2(b) RO1(b), RO1(b + 1)
#define RI2(b) RI1(b), RI1(b + 1)
#define NR2 "%2"
#define NA2 "%3"
#define RL4 "%0,%1,%2,%3"
#define RO4(b) RO2(b), RO2(b + 2)
#define RI4(b) RI2(b), RI2(b + 2)
#define NR4 "%4"
#define NA4 "%5"
#define RL8 "%0,%1,%2,%3,%4,%5,%6,%7"
#define RO8(b) RO4(b), RO4(b + 4)
#define RI8(b) RI4(b), RI4(b + 4)
#define NR8 "%8"
#define NA8 "%9"
#define RG1 "%8,%9,%10,%11,%12,%13,%14,%15"
#define RL16 RL8 "," RG1
#define RO16(b) RO8(b), RO8(b + 8)
#define RI16(b) RI8(b), RI8(b + 8)
#define NR16 "%16"
#define NA16 "%17"
#define RG2 "%16,%17,%18,%19,%20,%21,%22,%23"
#define RG3 "%24,%25,%26,%27,%28,%29,%30,%31"
#define RL32 RL16 "," RG2 "," RG3
#define RO32(b) RO16(b), RO16(b + 16)
#define RI32(b) RI16(b), RI16(b + 16)
#define NR32 "%32"
#define NA32 "%33"
#define RG4 "%32,%33,%34,%35,%36,%37,%38,%39"
#define RG5 "%40,%41,%42,%43,%44,%45,%46,%47"
#define RG6 "%48,%49,%50,%51,%52,%53,%54,%55"
#define RG7 "%56,%57,%58,%59,%60,%61,%62,%63"
#define RL64 RL32 "," RG4 "," RG5 "," RG6 "," RG7
#define RO64(b) RO32(b), RO32(b + 32)
#define RI64(b) RI32(b), RI32(b + 32)
#define NR64 "%64"
#define NA64 "%65"
#define RG8 "%64,%65,%66,%67,%68,%69,%70,%71"
#define RG9 "%72,%73,%74,%75,%76,%77,%78,%79"
#define RG10 "%80,%81,%82,%83,%84,%85,%86,%87"
#define RG11 "%88,%89,%90,%91,%92,%93,%94,%95"
#define RG12 "%96,%97,%98,%99,%100,%101,%102,%103"
#define RG13 "%104,%105,%106,%107,%108,%109,%110,%111"
#define RG14 "%112,%113,%114,%115,%116,%117,%118,%119"
#define RG15 "%120,%121,%122,%123,%124,%125,%126,%127"
#define RL128 RL64 "," RG8 "," RG9 "," RG10 "," RG11 "," RG12 "," RG13 "," RG14 "," RG15
#define RO128(b) RO64(b), RO64(b + 64)
#define RI128(b) RI64(b), RI64(b + 64)
#define NR128 "%128"
#define NA128 "%129"
#define RS32 "%34,%35,%36,%37,%38,%39,%40,%41,%42,%43,%44,%45,%46,%47,%48,%49,%50,%51,%52,%53,%54,%55,%56,%57,%58,%59,%60,%61,%62,%63,%64,%65"  // %34..%65: the stores beside a load of 32 registers, its reduction and its address
#define RIS(r) "r"(r[0]), "r"(r[1]), "r"(r[2]), "r"(r[3]), "r"(r[4]), "r"(r[5]), "r"(r[6]), "r"(r[7]), "r"(r[8]), "r"(r[9]), "r"(r[10]), "r"(r[11]), "r"(r[12]), "r"(r[13]), "r"(r[14]), "r"(r[15]), "r"(r[16]), "r"(r[17]), "r"(r[18]), "r"(r[19]), "r"(r[20]), "r"(r[21]), "r"(r[22]), "r"(r[23]), "r"(r[24]), "r"(r[25]), "r"(r[26]), "r"(r[27]), "r"(r[28]), "r"(r[29]), "r"(r[30]), "r"(r[31])
