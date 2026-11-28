import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-! Further forced primes in the branch isolated by @jakubkrcmar in upstream PR 40060. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 hiding H1 H2 main
private theorem prime_4365089 : Nat.Prime 4365089 := by
  apply lucas_primality 4365089 (12 : ZMod 4365089)
  · change (12 : ZMod 4365089) ^ 4365088 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (4365089:ℕ) - 1 = 2^5 * (7^1 * (13^1 * (1499^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (12 : ZMod 4365089) ^ 2182544 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (12 : ZMod 4365089) ^ 623584 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (12 : ZMod 4365089) ^ 335776 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 1499 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (12 : ZMod 4365089) ^ 2912 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_58689313 : Nat.Prime 58689313 := by
  apply lucas_primality 58689313 (5 : ZMod 58689313)
  · change (5 : ZMod 58689313) ^ 58689312 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (58689313:ℕ) - 1 = 2^5 * (3^1 * (11^1 * (149^1 * (373^1)))) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (5 : ZMod 58689313) ^ 29344656 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (5 : ZMod 58689313) ^ 19563104 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (5 : ZMod 58689313) ^ 5335392 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 149 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (5 : ZMod 58689313) ^ 393888 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 373 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (5 : ZMod 58689313) ^ 157344 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_41609 : Nat.Prime 41609 := by
  apply lucas_primality 41609 (3 : ZMod 41609)
  · change (3 : ZMod 41609) ^ 41608 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (41609:ℕ) - 1 = 2^3 * (7^1 * (743^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 41609) ^ 20804 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 41609) ^ 5944 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 743 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (3 : ZMod 41609) ^ 56 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_332873 : Nat.Prime 332873 := by
  apply lucas_primality 332873 (3 : ZMod 332873)
  · change (3 : ZMod 332873) ^ 332872 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (332873:ℕ) - 1 = 2^3 * (41609^1) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 332873) ^ 166436 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 41609 := (Nat.prime_dvd_prime_iff_eq hq prime_41609).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (3 : ZMod 332873) ^ 8 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_6657461 : Nat.Prime 6657461 := by
  apply lucas_primality 6657461 (2 : ZMod 6657461)
  · change (2 : ZMod 6657461) ^ 6657460 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (6657461:ℕ) - 1 = 2^2 * (5^1 * (332873^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 6657461) ^ 3328730 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 6657461) ^ 1331492 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 332873 := (Nat.prime_dvd_prime_iff_eq hq prime_332873).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (2 : ZMod 6657461) ^ 20 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_33766642193 : Nat.Prime 33766642193 := by
  apply lucas_primality 33766642193 (3 : ZMod 33766642193)
  · change (3 : ZMod 33766642193) ^ 33766642192 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (33766642193:ℕ) - 1 = 2^4 * (317^1 * (6657461^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 33766642193) ^ 16883321096 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 317 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 33766642193) ^ 106519376 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 6657461 := (Nat.prime_dvd_prime_iff_eq hq prime_6657461).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (3 : ZMod 33766642193) ^ 5072 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_38899171806337 : Nat.Prime 38899171806337 := by
  apply lucas_primality 38899171806337 (5 : ZMod 38899171806337)
  · change (5 : ZMod 38899171806337) ^ 38899171806336 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (38899171806337:ℕ) - 1 = 2^7 * (3^2 * (33766642193^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (5 : ZMod 38899171806337) ^ 19449585903168 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (5 : ZMod 38899171806337) ^ 12966390602112 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 33766642193 := (Nat.prime_dvd_prime_iff_eq hq prime_33766642193).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (5 : ZMod 38899171806337) ^ 1152 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_16693 : Nat.Prime 16693 := by
  apply lucas_primality 16693 (2 : ZMod 16693)
  · change (2 : ZMod 16693) ^ 16692 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (16693:ℕ) - 1 = 2^2 * (3^1 * (13^1 * (107^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 16693) ^ 8346 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 16693) ^ 5564 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 16693) ^ 1284 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 107 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (2 : ZMod 16693) ^ 156 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_29416339 : Nat.Prime 29416339 := by
  apply lucas_primality 29416339 (3 : ZMod 29416339)
  · change (3 : ZMod 29416339) ^ 29416338 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (29416339:ℕ) - 1 = 2^1 * (3^3 * (7^1 * (59^1 * (1319^1)))) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 29416339) ^ 14708169 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 29416339) ^ 9805446 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 29416339) ^ 4202334 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 29416339) ^ 498582 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 1319 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (3 : ZMod 29416339) ^ 22302 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_731762088686190817 : Nat.Prime 731762088686190817 := by
  apply lucas_primality 731762088686190817 (5 : ZMod 731762088686190817)
  · change (5 : ZMod 731762088686190817) ^ 731762088686190816 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (731762088686190817:ℕ) - 1 = 2^5 * (3^1 * (19^2 * (43^1 * (16693^1 * (29416339^1))))) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (5 : ZMod 731762088686190817) ^ 365881044343095408 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (5 : ZMod 731762088686190817) ^ 243920696228730272 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (5 : ZMod 731762088686190817) ^ 38513794141378464 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (5 : ZMod 731762088686190817) ^ 17017722992702112 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 16693 := (Nat.prime_dvd_prime_iff_eq hq prime_16693).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (5 : ZMod 731762088686190817) ^ 43836463708512 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 29416339 := (Nat.prime_dvd_prime_iff_eq hq prime_29416339).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (5 : ZMod 731762088686190817) ^ 24876042144 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_44381 : Nat.Prime 44381 := by
  apply lucas_primality 44381 (2 : ZMod 44381)
  · change (2 : ZMod 44381) ^ 44380 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (44381:ℕ) - 1 = 2^2 * (5^1 * (7^1 * (317^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 44381) ^ 22190 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 44381) ^ 8876 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 44381) ^ 6340 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 317 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (2 : ZMod 44381) ^ 140 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_30241 : Nat.Prime 30241 := by
  apply lucas_primality 30241 (11 : ZMod 30241)
  · change (11 : ZMod 30241) ^ 30240 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (30241:ℕ) - 1 = 2^5 * (3^3 * (5^1 * (7^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 30241) ^ 15120 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 30241) ^ 10080 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 30241) ^ 6048 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (11 : ZMod 30241) ^ 4320 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_54667 : Nat.Prime 54667 := by
  apply lucas_primality 54667 (2 : ZMod 54667)
  · change (2 : ZMod 54667) ^ 54666 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (54667:ℕ) - 1 = 2^1 * (3^2 * (3037^1)) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 54667) ^ 27333 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 54667) ^ 18222 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 3037 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (2 : ZMod 54667) ^ 18 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_24307900219 : Nat.Prime 24307900219 := by
  apply lucas_primality 24307900219 (2 : ZMod 24307900219)
  · change (2 : ZMod 24307900219) ^ 24307900218 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (24307900219:ℕ) - 1 = 2^1 * (3^2 * (7^1 * (3529^1 * (54667^1)))) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 24307900219) ^ 12153950109 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 24307900219) ^ 8102633406 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 24307900219) ^ 3472557174 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 3529 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 24307900219) ^ 6888042 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 54667 := (Nat.prime_dvd_prime_iff_eq hq prime_54667).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (2 : ZMod 24307900219) ^ 444654 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_7350952105227791 : Nat.Prime 7350952105227791 := by
  apply lucas_primality 7350952105227791 (11 : ZMod 7350952105227791)
  · change (11 : ZMod 7350952105227791) ^ 7350952105227790 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (7350952105227791:ℕ) - 1 = 2^1 * (5^1 * (30241^1 * (24307900219^1))) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 7350952105227791) ^ 3675476052613895 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 7350952105227791) ^ 1470190421045558 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 30241 := (Nat.prime_dvd_prime_iff_eq hq prime_30241).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 7350952105227791) ^ 243079002190 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 24307900219 := (Nat.prime_dvd_prime_iff_eq hq prime_24307900219).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (11 : ZMod 7350952105227791) ^ 302410 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_9787278161463437771131 : Nat.Prime 9787278161463437771131 := by
  apply lucas_primality 9787278161463437771131 (2 : ZMod 9787278161463437771131)
  · change (2 : ZMod 9787278161463437771131) ^ 9787278161463437771130 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (9787278161463437771131:ℕ) - 1 = 2^1 * (3^1 * (5^1 * (44381^1 * (7350952105227791^1)))) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 9787278161463437771131) ^ 4893639080731718885565 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 9787278161463437771131) ^ 3262426053821145923710 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 9787278161463437771131) ^ 1957455632292687554226 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 44381 := (Nat.prime_dvd_prime_iff_eq hq prime_44381).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 9787278161463437771131) ^ 220528563156833730 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 7350952105227791 := (Nat.prime_dvd_prime_iff_eq hq prime_7350952105227791).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (2 : ZMod 9787278161463437771131) ^ 1331430 ≠ 1
  reduce_mod_char <;> decide

private theorem prime_7941317009635833532183463618657 : Nat.Prime 7941317009635833532183463618657 := by
  apply lucas_primality 7941317009635833532183463618657 (3 : ZMod 7941317009635833532183463618657)
  · change (3 : ZMod 7941317009635833532183463618657) ^ 7941317009635833532183463618656 = 1
    reduce_mod_char <;> decide
  intro q hq hd
  rw [show (7941317009635833532183463618657:ℕ) - 1 = 2^5 * (13^1 * (17^3 * (397^1 * (9787278161463437771131^1)))) by decide] at hd
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 7941317009635833532183463618657) ^ 3970658504817916766091731809328 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 7941317009635833532183463618657) ^ 610870539202756425552574124512 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 7941317009635833532183463618657) ^ 467136294684460796010791977568 ≠ 1
    reduce_mod_char <;> decide
  rcases hq.dvd_mul.mp hd with h | hd
  · have hqeq : q = 397 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 7941317009635833532183463618657) ^ 20003317404624265824139706848 ≠ 1
    reduce_mod_char <;> decide
  have hqeq : q = 9787278161463437771131 := (Nat.prime_dvd_prime_iff_eq hq prime_9787278161463437771131).mp (hq.dvd_of_dvd_pow hd)
  subst q
  change (3 : ZMod 7941317009635833532183463618657) ^ 811391776 ≠ 1
  reduce_mod_char <;> decide

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- In the branch identified by @jakubkrcmar in upstream PR 40060, every
odd prime factor of 65537^16+1 must occur at least twice in n. -/
theorem forced_component_primes {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hW : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (hY : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) (h2 : 2 ∣ n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hF : 65537^2 ∣ n)
    (he : n.factorization 65537 % 32 = 16)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607) :
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS h2
  obtain ⟨succMem,_,uniqueParent,_⟩ := facts hP hK E
  let e := n.factorization 65537
  have shape : 16 * (2 * (e / 32) + 1) = e := by change e % 32 = 16 at he; omega
  have mult := Odd.nat_add_dvd_pow_add_pow ((65537 : ℕ)^16) 1
    (show Odd (2 * (e / 32) + 1) from ⟨e/32,rfl⟩)
  rw [one_pow,← pow_mul,shape] at mult
  have hFd : 65537 ∣ n := (show (65537:ℕ) ∣ 65537^2 by decide).trans hF
  have hcomp : 65537^e+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,add_comm]
    exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
      (Nat.mem_primeFactors.mpr ⟨by norm_num,hFd,hn.2.ne'⟩)
  have divides (p : ℕ) (hp : Nat.Coprime p 2) (h : p ∣ 65537^16+1) : p ∣ n :=
    hp.dvd_mul_left.mp (h.trans (mult.trans hcomp))
  have small {r : ℕ} (hr : r < 128) : r ∉ S := fun h => (not_le_of_gt hr) (hz _ h).1
  have simple {p : ℕ} (hp : p.Prime) (h2p : p ≠ 2) (hd : p ∣ n) (hs : p ∉ S) : p ∈ P :=
    (hmem p).mpr ⟨hp,h2p,hd,hs⟩
  have parent {p r : ℕ} (hpP : p ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ p+1) : r ∣ n := by
    by_cases hm : r ∈ S
    · exact (dvd_pow_self r (by decide : 2 ≠ 0)).trans ((hS r).mp hm).2.2
    · exact ((hmem r).mp (succMem r hr hr2 hm p hpP hd)).2.2.1
  have forbidden {r : ℕ} (hr : r.Prime) (hlt : r < 2100)
      (hbad : ¬ (r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)) :
      ¬ r ∣ n := fun hd => hbad (hsmall r hr hd hlt)
  have force {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n)
      (hr : r.Prime) (hr2 : r ≠ 2) (hm : r ∣ p+1) (hbad : ¬ r ∣ n) : p ∈ S := by
    by_contra h
    exact hbad (parent (simple hp hp2 hd h) hr hr2 hm)
  have m5 := simple (by norm_num : Nat.Prime 5) (by decide) h5 (small (by decide))
  have m19 := simple (by norm_num : Nat.Prime 19) (by decide) h19 (small (by decide))
  have mF := (hS 65537).mpr ⟨by norm_num,by decide,hF⟩
  have m1 := force prime_4365089 (by decide) (divides _ (by decide) (by decide))
    (by norm_num : Nat.Prime 17) (by decide) (by decide) (forbidden (by norm_num) (by decide) (by decide))
  have m3 := force prime_38899171806337 (by decide) (divides _ (by decide) (by decide))
    (by norm_num : Nat.Prime 23) (by decide) (by decide) (forbidden (by norm_num) (by decide) (by decide))
  have m4 := force prime_731762088686190817 (by decide) (divides _ (by decide) (by decide))
    (by norm_num : Nat.Prime 131) (by decide) (by decide) (forbidden (by norm_num) (by decide) (by decide))
  have m5big : 7941317009635833532183463618657 ∈ S := by
    by_contra h
    have hp := simple prime_7941317009635833532183463618657 (by decide) (divides _ (by decide) (by decide)) h
    have eql := uniqueParent 3 (by norm_num) (by decide) (small (by decide)) _ hp 5 m5 (by decide) (by decide)
    exact (by decide : (7941317009635833532183463618657:ℕ) ≠ 5) eql
  have m2 : 58689313 ∈ S := by
    by_contra h
    have hp := simple prime_58689313 (by decide) (divides _ (by decide) (by decide)) h
    have d1 := parent hp (by norm_num : Nat.Prime 4339) (by decide) (by decide)
    have d2 := parent hp (by norm_num : Nat.Prime 6763) (by decide) (by decide)
    have s1 : 4339 ∈ S := by
      by_contra h1
      have hp1 := simple (by norm_num) (by decide) d1 h1
      have eql := uniqueParent 5 (by norm_num) (by decide) (small (by decide)) _ hp1 19 m19 (by decide) (by decide)
      exact (by decide : (4339:ℕ) ≠ 19) eql
    have s2 := force (by norm_num : Nat.Prime 6763) (by decide) d2 (by norm_num : Nat.Prime 89)
      (by decide) (by decide) (forbidden (by norm_num) (by decide) (by decide))
    have sub : ({4339,6763} : Finset ℕ) ⊆ S := by simpa using And.intro s1 s2
    have lower := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => 1/(z : ℚ)) sub (fun _ _ _ => by positivity)
    rw [Finset.sum_insert (by decide),Finset.sum_singleton] at lower
    have sub3 : ({4339,6763,65537} : Finset ℕ) ⊆ S := by simpa using And.intro s1 (And.intro s2 mF)
    have card := Finset.card_le_card sub3
    rw [show ({4339,6763,65537} : Finset ℕ).card = 3 by decide] at card
    have cardq : (3:ℚ) ≤ S.card := by exact_mod_cast card
    have upper := (kernel_reciprocal_bounds S (fun z h => (hz z h).2) hW hY).2
    have bad := mul_le_mul (by linarith only [cardq] : (6:ℚ) ≤ S.card+3) lower (by norm_num) (by positivity)
    linarith only [bad,upper]
  simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
    And.intro mF (And.intro m1 (And.intro m2 (And.intro m3 (And.intro m4 m5big))))

private theorem exists_small_companion (S : Finset ℕ) (hf : 65537 ∈ S) (hcard : S.card ≤ 44)
    (ht : 1/25005 < (∑ z ∈ S, 1/(z : ℚ))) :
    ∃ q ∈ S, q ≠ 65537 ∧ q < 2097185 := by
  by_contra! none
  let E := S.erase 65537
  have hc := Finset.card_erase_add_one hf
  have hEcard : E.card + 1 = S.card := hc
  have he : (E.card : ℚ) ≤ 43 := by exact_mod_cast (by omega : E.card ≤ 43)
  have bound : (∑ z ∈ E, 1/(z : ℚ)) ≤ ∑ _z ∈ E, (1/2097185 : ℚ) := by
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hz
    have hb := none z hm hne
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb)
  have add := Finset.add_sum_erase S (fun z : ℕ => 1/(z : ℚ)) hf
  change 1/(65537:ℚ) + (∑ z ∈ E, 1/(z : ℚ)) = _ at add
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  linarith only [ht,add,bound,he]


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ S.card ∧ S.card ≤ 44 → n.factorization 65537 % 32 ≠ 16 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ S.card ∧ S.card ≤ 44 → n.factorization 65537 % 32 = 16 → 7 ≤ S.card → ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨max a b,?_⟩
  intro n hn hs S hS hz hW h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hY hc h32 hF bounds
  by_cases he : n.factorization 65537 % 32 = 16
  · have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
    have sub := forced_component_primes hn hS hz hW hY h2 h5 h19 hF he hsmall
    have hf := (hS 65537).mpr ⟨by norm_num,by decide,hF⟩
    obtain ⟨q,hq,hne,hlt⟩ := exists_small_companion S hf bounds.2
      (kernel_reciprocal_bounds S (fun z h => (hz z h).2) hW hY).1
    have outside : q ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have card := Finset.card_le_card (Finset.insert_subset hq sub)
    rw [Finset.card_insert_of_notMem outside, show ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ).card = 6 by decide] at card
    exact (hb n hn hs S hS hz hW h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hY hc h32 hF bounds he card sub).trans (le_max_right ..)
  · exact (ha n hn hs S hS hz hW h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hY hc h32 hF bounds he).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
