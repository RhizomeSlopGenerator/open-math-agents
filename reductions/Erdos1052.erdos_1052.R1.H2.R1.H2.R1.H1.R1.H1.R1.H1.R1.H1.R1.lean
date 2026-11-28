import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-! Bounds on the repeated odd primes and on the 2-adic exponent in Erdős 1052. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- Two elementary symmetric-product estimates. The second is useful before
inverting a product, even when the sum of its increments exceeds one. -/
private theorem product_estimates {ι : Type*} (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) ∧
    (1 - ∑ i ∈ s, x i) * (∏ i ∈ s, (1 + x i)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hxa := hx a (Finset.mem_insert_self ..)
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    obtain ⟨lo,hi⟩ := ih hxs
    let T := ∑ i ∈ s, x i
    let P := ∏ i ∈ s, (1 + x i)
    have ht : 0 ≤ T := Finset.sum_nonneg hxs
    change 1 + T ≤ P at lo
    change (1 - T)*P ≤ 1 at hi
    have hp : 0 ≤ P := by linarith
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    change 1 + (x a + T) ≤ (1 + x a)*P ∧ (1 - (x a + T))*((1 + x a)*P) ≤ 1
    constructor
    · nlinarith only [lo, mul_nonneg hxa (by linarith : 0 ≤ P-1)]
    · have hterm : 0 ≤ (x a)*(x a+T)*P :=
        mul_nonneg (mul_nonneg hxa (add_nonneg hxa ht)) hp
      nlinarith only [hi,hterm]

/-- Reciprocal mass of the odd primes dividing n to exponent at least two,
under the two rational product constraints in the assigned reduction. -/
theorem kernel_reciprocal_bounds (S : Finset ℕ) (hz : ∀ z ∈ S, S.card+3 ≤ z)
    (hW : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (hY : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    1/25005 < (∑ z ∈ S, 1/(z : ℚ)) ∧
      ((S.card : ℚ)+3)*(∑ z ∈ S, 1/(z : ℚ)) ≤ 4/2097 := by
  let k : ℚ := S.card
  have hk : 0 ≤ k := Nat.cast_nonneg _
  let T := ∑ z ∈ S, 1/(z : ℚ)
  have hsz (z) (h : z ∈ S) : k+3 ≤ (z : ℚ) := by dsimp [k]; exact_mod_cast hz z h
  have hy := (product_estimates S (fun z => 5 / (z : ℚ)) (fun z _ => by positivity)).2
  have hsum (c : ℚ) : (∑ z ∈ S, c/(z : ℚ)) = c*T := by
    dsimp [T]; rw [Finset.mul_sum]; simp only [div_eq_mul_inv,one_mul]
  rw [hsum] at hy
  constructor
  · change 1/25005 < T
    by_contra! h
    have hu : (5000/5001 : ℚ) ≤ 1-5*T := by linarith
    have hc := mul_lt_mul_of_pos_left hY (by norm_num : (0:ℚ)<5000/5001)
    have hc' := mul_le_mul_of_nonneg_right hu (le_of_lt ((by norm_num : (0:ℚ)<5001/5000).trans hY))
    linarith only [hy,hc,hc']
  · have kn : 0 ≤ k+3 := by linarith
    have posTerm (z : ℕ) : 0 ≤ (k+3)/(z : ℚ) := div_nonneg kn (Nat.cast_nonneg z)
    have lower := (product_estimates S (fun z => (k+3)/(z : ℚ))
        (fun z _ => posTerm z)).1
    rw [hsum] at lower
    have factor (z) (h : z ∈ S) :
        1 + (k+3)/(z : ℚ) ≤ ((z : ℚ)+1)/((z : ℚ)-2-k) := by
      have hs := hsz z h
      have hd : 0 < (z : ℚ)-2-k := by linarith
      have hp : 0 < (z : ℚ) := by linarith
      apply (le_div_iff₀ hd).mpr
      field_simp
      nlinarith [sq_nonneg k]
    have cmp := Finset.prod_le_prod (s := S) (show ∀ z ∈ S, 0 ≤ 1+(k+3)/(z : ℚ) from fun z _ => add_nonneg zero_le_one (posTerm z)) factor
    change (k+3)*T ≤ 4/2097
    change (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-k))) ≤ 2101/2097 at hW
    linarith only [lower.trans (cmp.trans hW)]

theorem kernel_card_le_44 (S : Finset ℕ) (hz : ∀ z ∈ S, S.card+3 ≤ z)
    (hW : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (hY : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) : S.card ≤ 44 := by
  obtain ⟨lo,hi⟩ := kernel_reciprocal_bounds S hz hW hY
  by_contra! h
  have hc : (45 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 45 ≤ S.card)
  have ht := mul_le_mul_of_nonneg_right (by linarith : (48 : ℚ) ≤ S.card+3) (by linarith : 0 ≤ ∑ z ∈ S, 1/(z : ℚ))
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


/-- When the base is 1 modulo 3, raising it to the prime 65537 introduces
a new prime congruent to 2 modulo 3 in its successor. LTE determines the
overlap with the old prime factors exactly. -/
private theorem fresh_seed_prime (x : ℕ) (heven : Even x) (hx : x % 3 = 1) (hF : 65537 ∣ x+1) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ x^65537+1 ∧ ¬ q ∣ x+1 := by
  have primeF : Nat.Prime 65537 := by norm_num
  letI : Fact (Nat.Prime 65537) := ⟨primeF⟩
  have oddF : Odd (65537 : ℕ) := by decide
  obtain ⟨D,hD⟩ : x+1 ∣ x^65537+1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow x 1 oddF
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have valuation (q : ℕ) (hq : q.Prime) (hodd : Odd q) (hqx : q ∣ x+1) :
      padicValNat q D = padicValNat q 65537 := by
    letI : Fact q.Prime := ⟨hq⟩
    have hno : ¬q ∣ x := fun h => hq.not_dvd_one ((Nat.dvd_add_right h).mp hqx)
    have eqn := padicValNat.pow_add_pow hodd hqx hno oddF
    simp only [one_pow,hD,padicValNat.mul (Nat.succ_ne_zero x) hD0] at eqn
    omega
  have h1 := valuation _ primeF oddF hF
  rw [padicValNat.self (by decide : 1 < 65537)] at h1
  obtain ⟨C,hC⟩ := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 65537 D by omega)
  have hC0 : C ≠ 0 := by rintro rfl; simp at hC; contradiction
  have noF : ¬65537 ∣ C := by
    intro hd
    have pos := one_le_padicValNat_of_dvd hC0 hd
    rw [hC,padicValNat.mul (by decide : (65537:ℕ) ≠ 0) hC0,padicValNat.self (by decide : 1 < 65537)] at h1
    omega
  have hpmod : x^65537 % 3 = 1 := by
    simpa [Nat.ModEq] using (show x ≡ 1 [MOD 3] from hx).pow 65537
  have hmod := congrArg (fun u : ℕ => u % 3) hD
  change (x^65537+1)%3 = ((x+1)*D)%3 at hmod
  rw [Nat.add_mod,hpmod,hC,Nat.mul_mod,Nat.add_mod,hx] at hmod
  have Cm : (65537*C)%3 = (2*(C%3))%3 := Nat.mul_mod ..
  rw [Cm] at hmod
  obtain ⟨q,hq,hqd,hqmod⟩ := exists_prime_mod3 C (by omega)
  have qne : q ≠ 65537 := fun e => noF (e ▸ hqd)
  have qD : q ∣ D := hqd.trans (by rw [hC]; exact dvd_mul_left ..)
  refine ⟨q,hq,hqmod,qD.trans (by rw [hD]; exact dvd_mul_left ..),?_⟩
  intro old
  have q2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨v,hv⟩ := heven
    omega
  letI : Fact q.Prime := ⟨hq⟩
  have hz := valuation q hq (hq.odd_of_ne_two q2) old
  have nd : ¬q ∣ 65537 := fun h => qne ((Nat.prime_dvd_prime_iff_eq hq primeF).mp h)
  rw [padicValNat.eq_zero_of_not_dvd nd] at hz
  exact (Nat.not_lt_zero _) (lt_of_lt_of_le Nat.zero_lt_one ((one_le_padicValNat_of_dvd hD0 qD).trans_eq hz))

/-- Each factor 65537 in the 2-adic exponent requires a distinct additional
repeated odd prime of n. In particular, its multiplicity is at most 43. -/
theorem exponent_fermat_multiplicity {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hW : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (hY : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) (h5 : 5 ∣ n)
    (h32 : padicValNat 2 n % 32 = 16) :
    padicValNat 65537 (padicValNat 2 n) + 1 ≤ S.card ∧ padicValNat 65537 (padicValNat 2 n) ≤ 43 := by
  classical
  let a := padicValNat 2 n
  let t := 2*(a/32)+1
  change a % 32 = 16 at h32
  have hat : a = 16*t := by dsimp [t]; omega
  have tpos : 0 < t := by dsimp [t]; omega
  letI : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let k := padicValNat 65537 t
  have hval : padicValNat 65537 a = k := by
    rw [hat,padicValNat.mul (by decide : (16:ℕ) ≠ 0) tpos.ne',
      padicValNat.eq_zero_of_not_dvd (by decide : ¬(65537:ℕ) ∣ 16),zero_add]
  let X (j : ℕ) := (65536 : ℕ) ^ ((65537 : ℕ)^j)
  let B (j : ℕ) := ((X j + 1).primeFactors).filter (fun q => q % 3 = 2)
  have nextX (j) : X (j+1) = (X j)^65537 := by simp only [X,pow_succ (65537:ℕ),pow_mul]
  have oddP : Odd (65537 : ℕ) := by decide
  have tower (j) : 65537 ∣ X j + 1 := by
    simpa [X] using Odd.nat_add_dvd_pow_add_pow 65536 1 (oddP.pow (n := j))
  have count (j : ℕ) : j+1 ≤ (B j).card := by
    induction j with
    | zero =>
      apply Finset.card_pos.mpr
      refine ⟨65537,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by norm_num,tower 0,by positivity⟩,by decide⟩⟩
    | succ j ih =>
      have evenX : Even (X j) := (show Even (65536:ℕ) by decide).pow_of_ne_zero (by positivity)
      have modX : X j % 3 = 1 := by
        simpa [Nat.ModEq,X] using (show (65536:ℕ) ≡ 1 [MOD 3] by decide).pow (65537^j)
      obtain ⟨q,hq,hqm,hqd,hfresh⟩ := fresh_seed_prime (X j) evenX modX (tower j)
      have growth : X j+1 ∣ X (j+1)+1 := by
        rw [nextX]; simpa using Odd.nat_add_dvd_pow_add_pow (X j) 1 oddP
      have incl : B j ⊆ B (j+1) := by
        intro p hp
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono growth (by positivity) h1,h2⟩
      have newmem : q ∈ B (j+1) := by
        apply Finset.mem_filter.mpr
        exact ⟨Nat.mem_primeFactors.mpr ⟨hq,by rw [nextX]; exact hqd,by positivity⟩,hqm⟩
      have old : q ∉ B j := fun h => hfresh (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl,fun eqn => old (eqn ▸ newmem)⟩)
      omega
  obtain ⟨v,hv⟩ : 65537^k ∣ t := pow_padicValNat_dvd
  have oddt : Odd t := ⟨a/32,rfl⟩
  rw [hv] at oddt
  have oddv := (Nat.odd_mul.mp oddt).2
  have hxdiv : X k+1 ∣ 2^a+1 := by
    have h := Odd.nat_add_dvd_pow_add_pow (X k) 1 oddv
    rw [hat,hv,pow_mul,pow_mul]
    simpa [X] using h
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by change 1 ≤ a; omega)
  have root := seed_primes hn hS (fun p hp => (hz p hp).1) h2 h5
  have seedmod (m : ℕ) (hm : 2^16 ≡ 1 [MOD m]) : 2^a ≡ 1 [MOD m] := by
    rw [hat,pow_mul]; simpa using hm.pow t
  have sub : B k ⊆ S := by
    intro q hq
    obtain ⟨h1,hm⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h1
    have hdd := hd.trans hxdiv
    have nq2 : q ≠ 2 := by
      rintro rfl
      have even : 2 ∣ 2^a := dvd_pow_self _ (by omega : a ≠ 0)
      omega
    have nq5 : q ≠ 5 := by
      rintro rfl
      have mod5 := seedmod 5 (by decide)
      change 2^a % 5 = 1 at mod5
      omega
    exact (root q hp nq2 hdd).2 hm nq5
  have hc := (count k).trans (Finset.card_le_card sub)
  have bound := kernel_card_le_44 S (fun z h => (hz z h).2) hW hY
  change padicValNat 65537 a + 1 ≤ _ ∧ padicValNat 65537 a ≤ 43
  rw [hval]
  exact ⟨hc,by omega⟩

/-- A uniform upper bound on the exponent itself in the subfamily where
its odd part is a power of 65537. -/
theorem exponent_bound_fermat_power {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hW : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (hY : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) (h5 : 5 ∣ n)
    (h32 : padicValNat 2 n % 32 = 16) {j : ℕ} (ha : padicValNat 2 n = 16 * 65537^j) :
    padicValNat 2 n ≤ 16 * 65537^43 := by
  letI : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have hb := (exponent_fermat_multiplicity hn hS hz hW hY h5 h32).2
  rw [ha,padicValNat.mul (by decide : (16:ℕ) ≠ 0) (by positivity),
    padicValNat.eq_zero_of_not_dvd (by decide : ¬(65537:ℕ) ∣ 16),padicValNat.prime_pow,zero_add] at hb
  rw [ha]
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) hb)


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
    S.card = 2 → padicValNat 2 n ≤ A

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
    3 ≤ S.card ∧ S.card ≤ 44 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨max a b,?_⟩
  intro n hn hs S hS hsize hW h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hY hcard h32 h65537
  have bound := kernel_card_le_44 S (fun z hz => (hsize z hz).2) hW hY
  by_cases h : S.card = 2
  · exact (ha n hn hs S hS hsize hW h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hY hcard h32 h65537 h).trans (le_max_left ..)
  · exact (hb n hn hs S hS hsize hW h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hY hcard h32 h65537 ⟨Nat.lt_of_le_of_ne hcard h.symm,bound⟩).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
