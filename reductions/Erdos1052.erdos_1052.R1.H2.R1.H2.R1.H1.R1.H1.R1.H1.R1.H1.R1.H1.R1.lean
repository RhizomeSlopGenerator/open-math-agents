import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! The finite companion-prime cases for the two-prime kernel. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 hiding H1 H2 main

/-- With only two repeated primes, the companion of 65537 lies in an
explicit finite interval. Both endpoints use the actual product factors. -/
theorem two_prime_kernel_interval (S : Finset ℕ) (hF : 65537 ∈ S) (hc : S.card = 2)
    (hz : ∀ z ∈ S, S.card+3 ≤ z)
    (hW : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (hY : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    ∃ q : ℕ, S = {65537,q} ∧ 2735 ≤ q ∧ q ≤ 40421 := by
  have hcard := Finset.card_erase_add_one hF
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (by omega : (S.erase 65537).card = 1)
  have hqmem : q ∈ S.erase 65537 := by simp [hq]
  obtain ⟨hne,hqin⟩ := Finset.mem_erase.mp hqmem
  have heq : S = {65537,q} := by rw [← hq,Finset.insert_erase hF]
  have hpos := hz q hqin
  rw [hc] at hpos hW
  rw [heq] at hW hY
  simp only [Finset.prod_insert (by simpa using hne.symm : 65537 ∉ ({q} : Finset ℕ)),
    Finset.prod_singleton,Nat.cast_ofNat] at hW hY
  have hq0 : (0:ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hd : 0 < (q : ℚ)-2-2 := by linarith [(by exact_mod_cast hpos : (5:ℚ) ≤ q)]
  field_simp at hW hY
  refine ⟨q,heq,?_,?_⟩
  · by_contra! h
    have : (q:ℚ) ≤ 2734 := by exact_mod_cast (by omega : q ≤ 2734)
    linarith
  · by_contra! h
    have : (40422:ℚ) ≤ q := by exact_mod_cast (by omega : 40422 ≤ q)
    linarith


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17

/-- Odd primes in the seed divide n. Those congruent to 2 modulo 3,
apart from 5, must be repeated: 5+1 already accounts for the unique 3. -/
private theorem seed_primes {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hbig : ∀ p ∈ S, 128 ≤ p) (h2 : 2 ∣ n) (h5 : 5 ∣ n) :
    ∀ p, p.Prime → p ≠ 2 → p ∣ 2^(padicValNat 2 n)+1 →
      p ∣ n ∧ (p % 3 = 2 → p ≠ 5 → p ∈ S) := by
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS h2
  obtain ⟨_,seed,uniqueParent,_⟩ := facts hP hK E
  have small {p : ℕ} (h : p < 128) : p ∉ S := fun hp => (not_le_of_gt h) (hbig p hp)
  have h5P := (hmem 5).mpr ⟨by norm_num,by decide,h5,small (by decide)⟩
  intro p hp hp2 hseed
  by_cases hs : p ∈ S
  · have hd := ((hS p).mp hs).2.2
    exact ⟨(dvd_pow_self p (by decide : 2 ≠ 0)).trans hd,fun _ _ => hs⟩
  have hpP := seed p hp hp2 hs hseed
  refine ⟨((hmem p).mp hpP).2.2.1,?_⟩
  intro hmod hne
  exact (hne (uniqueParent 3 (by norm_num) (by decide) (small (by decide)) p hpP 5 h5P
    (by omega) (by decide))).elim

/-- In the 16 modulo 32 case, removing three further divisors of the
2-adic exponent. The obstruction to 43 uses both product inequalities. -/
theorem seed_exponent_sieve {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hW : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (hY : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) (h5 : 5 ∣ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (h32 : padicValNat 2 n % 32 = 16) (hF : 65537^2 ∣ n) :
    ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ ¬ 43 ∣ padicValNat 2 n := by
  let a := padicValNat 2 n
  change a % 32 = 16 at h32
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by change 1 ≤ a; omega)
  have root := seed_primes hn hS (fun p hp => (hz p hp).1) h2 h5
  have extend (d : ℕ) (h : a % (2*d) = d) (hd : 0 < d) : 2^d+1 ∣ 2^a+1 := by
    have hex := Nat.div_add_mod a (2*d)
    rw [h] at hex
    have eqn : a = d*(2*(a/(2*d))+1) := by calc
      a = 2*d*(a/(2*d))+d := hex.symm
      _ = _ := by ring
    rw [eqn]
    exact odd_mult ⟨a/(2*d),rfl⟩
  constructor
  · intro hd
    change 3 ∣ a at hd
    have h := (show 193 ∣ 2^48+1 by decide).trans (extend 48 (by omega) (by decide))
    have hs := hsmall 193 (by norm_num) (root 193 (by norm_num) (by decide) h).1 (by decide)
    omega
  constructor
  · intro hd
    change 7 ∣ a at hd
    have h := (show 449 ∣ 2^112+1 by decide).trans (extend 112 (by omega) (by decide))
    have hs := hsmall 449 (by norm_num) (root 449 (by norm_num) (by decide) h).1 (by decide)
    omega
  intro hd
  change 43 ∣ a at hd
  have hf := extend 688 (by omega) (by decide)
  have h2753 := (root 2753 (by norm_num) (by decide)
    ((show 2753 ∣ 2^688+1 by decide).trans hf)).2 (by decide) (by decide)
  have h65537 := (hS 65537).mpr ⟨by norm_num,by decide,hF⟩
  let C : ℕ := (2^688+1)/(2753*65537)
  obtain ⟨p,hp,hpC,hpm⟩ := exists_prime_mod3 C (by dsimp [C]; decide)
  have avoid (q : ℕ) (h : ¬q ∣ C) : p ≠ q := fun e => h (e ▸ hpC)
  have h2' := avoid 2 (by dsimp [C]; decide)
  have h5' := avoid 5 (by dsimp [C]; decide)
  have hdC : C ∣ 2^688+1 := by dsimp [C]; decide
  have hpS := (root p hp h2' (hpC.trans (hdC.trans hf))).2 hpm h5'
  have hu := avoid 2753 (by dsimp [C]; decide)
  have hv := avoid 65537 (by dsimp [C]; decide)
  have hsub : ({p,2753,65537} : Finset ℕ) ⊆ S := by
    simpa using And.intro hpS (And.intro h2753 h65537)
  have hc := Finset.card_le_card hsub
  have card3 : ({p,2753,65537} : Finset ℕ).card = 3 := by simp [hu,hv]
  rw [card3] at hc
  have hi := (kernel_reciprocal_bounds S (fun z hz' => (hz z hz').2) hW hY).2
  have ht : (1 / 2753 : ℚ) ≤ ∑ z ∈ S, 1/(z : ℚ) := by
    simpa using (Finset.single_le_sum (f := fun z : ℕ => 1/(z : ℚ))
      (fun z _ => by positivity) h2753)
  have hk : (3 : ℚ) ≤ S.card := by exact_mod_cast hc
  have hm := mul_le_mul (by linarith : (6 : ℚ) ≤ S.card+3) ht (by norm_num) (by positivity)
  linarith


def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 2735 ≤ q → q ≤ 40421 → q % 3 = 1 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    S = {65537,q} → (¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ ¬ 43 ∣ padicValNat 2 n) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 2735 ≤ q → q ≤ 40421 → q % 3 = 2 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    S = {65537,q} → (¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ ¬ 43 ∣ padicValNat 2 n) → padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2
  let Q := (Finset.Icc 2735 40421).filter Nat.Prime
  have args (v : Q) : v.val.Prime ∧ 2735 ≤ v.val ∧ v.val ≤ 40421 := by
    obtain ⟨h,hp⟩ := Finset.mem_filter.mp v.property
    exact ⟨hp,Finset.mem_Icc.mp h⟩
  have residue (v : Q) : v.val % 3 = 1 ∨ v.val % 3 = 2 := by
    have h := args v
    have nd : ¬3 ∣ v.val := fun hd =>
      (by omega : (3:ℕ) ≠ v.val) ((Nat.prime_dvd_prime_iff_eq (by norm_num) h.1).mp hd)
    omega
  let family (v : Q) := (residue v).elim (h1 v.val (args v).1 (args v).2.1 (args v).2.2)
    (h2 v.val (args v).1 (args v).2.1 (args v).2.2)
  choose A hA using family
  refine ⟨Finset.univ.sup A,?_⟩
  intro n hn hs S hS hsize hW h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hY hcard h32 h65537 hc
  have hf := (hS 65537).mpr ⟨by norm_num,by decide,h65537⟩
  obtain ⟨q,heq,hl,hu⟩ := two_prime_kernel_interval S hf hc (fun z hz => (hsize z hz).2) hW hY
  have hq : q ∈ S := by rw [heq]; simp
  let v : Q := ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu⟩,((hS q).mp hq).1⟩⟩
  have sieve := seed_exponent_sieve hn hS hsize hW hY h5 hsmall h32 h65537
  exact (hA v n hn hs S hS hsize hW h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hY hcard h32 h65537 heq sieve).trans (Finset.le_sup (f := A) (Finset.mem_univ v))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
