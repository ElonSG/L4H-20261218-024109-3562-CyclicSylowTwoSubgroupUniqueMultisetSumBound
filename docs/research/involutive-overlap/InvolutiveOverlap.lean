import Target

open scoped BigOperators

namespace GenkinInvolutiveOverlap

/-- The multiplicity predicate used in the frozen proposition. -/
def UMS {n : ℕ} {G : Type*} [AddCommGroup G] (g : Fin n → G) : Prop :=
  ∀ k : Fin n → ℕ, (∑ i, k i) = n → (∑ i, k i • g i) = ∑ i, g i → ∀ i, k i = 1

private theorem relation_eq_zero {n : ℕ} {G : Type*} [AddCommGroup G]
    {g : Fin n → G} (unique : UMS g) (a : Fin n → ℤ)
    (balanced : ∑ i, a i = 0) (lower : ∀ i, -1 ≤ a i)
    (weighted : ∑ i, a i • g i = 0) : a = 0 := by
  let k (i : Fin n) := (a i + 1).toNat
  have cast (i : Fin n) : (k i : ℤ) = a i + 1 := Int.toNat_of_nonneg (by linarith [lower i])
  have mass : ∑ i, k i = n := by
    exact_mod_cast (show ((∑ i, k i : ℕ) : ℤ) = (n : ℤ) by
      simp [cast, Finset.sum_add_distrib, balanced])
  have value : ∑ i, k i • g i = ∑ i, g i := by
    simp only [← natCast_zsmul, cast, add_zsmul, one_zsmul, Finset.sum_add_distrib]
    rw [weighted, zero_add]
  funext i
  have h := cast i
  rw [unique k mass value i] at h
  change a i = 0
  omega

private theorem exists_both_neg {n : ℕ} {G : Type*} [AddCommGroup G]
    {g : Fin n → G} (unique : UMS g) (a b : Fin n → ℤ)
    (aBound : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (bBound : ∀ i, -1 ≤ b i ∧ b i ≤ 1)
    (aBalance : ∑ i, a i = 0) (bBalance : ∑ i, b i = 0)
    (value : (∑ i, a i • g i) + (∑ i, b i • g i) = 0) (distinct : a ≠ -b) :
    ∃ i, a i = -1 ∧ b i = -1 := by
  by_contra! missing
  have lower (i : Fin n) : -1 ≤ a i + b i := by
    have := missing i
    have := aBound i
    have := bBound i
    omega
  have eq := relation_eq_zero unique (fun i => a i + b i)
    (by simp [Finset.sum_add_distrib, aBalance, bBalance]) lower
    (by simpa only [add_zsmul, Finset.sum_add_distrib] using value)
  apply distinct
  funext i
  have hi := congrFun eq i
  change a i + b i = 0 at hi
  change a i = -(b i)
  omega

/-- Two balanced signed representations of the same involution, distinct up to
sign, must have all four sign patterns on their overlapping supports. -/
theorem overlap_patterns {n : ℕ} {G : Type*} [AddCommGroup G]
    {g : Fin n → G} (unique : UMS g) {t : G} (involution : t + t = 0)
    (a b : Fin n → ℤ)
    (aBound : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (bBound : ∀ i, -1 ≤ b i ∧ b i ≤ 1)
    (aBalance : ∑ i, a i = 0) (bBalance : ∑ i, b i = 0)
    (aValue : ∑ i, a i • g i = t) (bValue : ∑ i, b i • g i = t)
    (different : a ≠ b) (notOpposite : a ≠ -b) :
    (∃ i, a i = 1 ∧ b i = 1) ∧ (∃ i, a i = 1 ∧ b i = -1) ∧
    (∃ i, a i = -1 ∧ b i = 1) ∧ (∃ i, a i = -1 ∧ b i = -1) := by
  have aNegBound (i : Fin n) : -1 ≤ (-a) i ∧ (-a) i ≤ 1 := by
    change -1 ≤ -a i ∧ -a i ≤ 1
    have := aBound i
    omega
  have bNegBound (i : Fin n) : -1 ≤ (-b) i ∧ (-b) i ≤ 1 := by
    change -1 ≤ -b i ∧ -b i ≤ 1
    have := bBound i
    omega
  have aNegBalance : ∑ i, (-a) i = 0 := by simp [Pi.neg_apply, Finset.sum_neg_distrib, aBalance]
  have bNegBalance : ∑ i, (-b) i = 0 := by simp [Pi.neg_apply, Finset.sum_neg_distrib, bBalance]
  have tNeg : -t = t := neg_eq_of_add_eq_zero_right involution
  have aNegValue : ∑ i, (-a) i • g i = t := by
    simp [Pi.neg_apply, Finset.sum_neg_distrib, aValue, tNeg]
  have bNegValue : ∑ i, (-b) i • g i = t := by
    simp [Pi.neg_apply, Finset.sum_neg_distrib, bValue, tNeg]
  have negDifferent : -a ≠ - -b := by
    intro h
    apply notOpposite
    exact (neg_injective h)
  have negNotOpposite : -a ≠ -b := fun h => different (neg_injective h)
  have mm := exists_both_neg unique a b aBound bBound aBalance bBalance (by rw [aValue, bValue, involution]) notOpposite
  have pp := exists_both_neg unique (-a) (-b) aNegBound bNegBound aNegBalance bNegBalance (by rw [aNegValue, bNegValue, involution]) negDifferent
  have pm := exists_both_neg unique (-a) b aNegBound bBound aNegBalance bBalance (by rw [aNegValue, bValue, involution]) negNotOpposite
  have mp := exists_both_neg unique a (-b) aBound bNegBound aBalance bNegBalance (by rw [aValue, bNegValue, involution]) (by simpa only [neg_neg] using different)
  exact ⟨by simpa [Pi.neg_apply, neg_eq_iff_eq_neg] using pp,
    by simpa [Pi.neg_apply, neg_eq_iff_eq_neg] using pm,
    by simpa [Pi.neg_apply, neg_eq_iff_eq_neg] using mp, mm⟩

/-- The overlap contains at least four distinct labels. -/
theorem overlap_card {n : ℕ} {G : Type*} [AddCommGroup G]
    {g : Fin n → G} (unique : UMS g) {t : G} (involution : t + t = 0)
    (a b : Fin n → ℤ)
    (aBound : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (bBound : ∀ i, -1 ≤ b i ∧ b i ≤ 1)
    (aBalance : ∑ i, a i = 0) (bBalance : ∑ i, b i = 0)
    (aValue : ∑ i, a i • g i = t) (bValue : ∑ i, b i • g i = t)
    (different : a ≠ b) (notOpposite : a ≠ -b) :
    4 ≤ (Finset.univ.filter (fun i => a i ≠ 0 ∧ b i ≠ 0)).card := by
  obtain ⟨⟨pp, hpp⟩, ⟨pm, hpm⟩, ⟨mp, hmp⟩, ⟨mm, hmm⟩⟩ :=
    overlap_patterns unique involution a b aBound bBound aBalance bBalance aValue bValue different notOpposite
  have uniqueFirst {i j : Fin n} (hi : a i = 1) (hj : a j = -1) : i ≠ j := by
    rintro rfl
    omega
  have uniqueSecond {i j : Fin n} (hi : b i = 1) (hj : b j = -1) : i ≠ j := by
    rintro rfl
    omega
  have card : ({pp, pm, mp, mm} : Finset (Fin n)).card = 4 := by
    simp [uniqueSecond hpp.2 hpm.2, uniqueFirst hpp.1 hmp.1, uniqueFirst hpp.1 hmm.1,
      uniqueFirst hpm.1 hmp.1, uniqueFirst hpm.1 hmm.1, uniqueSecond hmp.2 hmm.2]
  rw [← card]
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp [Finset.mem_filter, hpp, hpm, hmp, hmm]

#print axioms overlap_patterns
#print axioms overlap_card

end GenkinInvolutiveOverlap
