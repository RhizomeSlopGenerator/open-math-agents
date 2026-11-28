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
  · exact (hb n hn hs S hS hsize hW h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hY hcard h32 h65537 ⟨Nat.lt_of_le_of_ne hcard (Ne.symm h),bound⟩).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
