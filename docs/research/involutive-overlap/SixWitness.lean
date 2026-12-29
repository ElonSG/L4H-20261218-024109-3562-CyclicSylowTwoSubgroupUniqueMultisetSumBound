import InvolutiveOverlap

open scoped BigOperators

namespace GenkinInvolutiveOverlap

abbrev SixGroup := ZMod 2 × ZMod 17 × ZMod 17 × ZMod 17

def six : Fin 6 → SixGroup :=
  ![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, -1, 1, 0), (0, 0, 0, 1), (0, 2, -2, 1)]

def first : Fin 6 → ℤ := ![1, 1, -1, -1, 1, -1]
def second : Fin 6 → ℤ := ![1, -1, 1, -1, 0, 0]

def tau : SixGroup := (1, 0, 0, 0)

private theorem congruences (k : Fin 6 → ℕ) (h : (∑ i, k i • six i) = ∑ i, six i) :
    (2 : ℤ) ∣ (k 0 : ℤ) - 1 ∧
    (17 : ℤ) ∣ (k 1 : ℤ) - k 3 + 2 * k 5 - 2 ∧
    (17 : ℤ) ∣ (k 2 : ℤ) + k 3 - 2 * k 5 ∧
    (17 : ℤ) ∣ (k 4 : ℤ) + k 5 - 2 := by
  have coord₀ := congrArg Prod.fst h
  have coord₁ := congrArg (fun z : SixGroup => z.2.1) h
  have coord₂ := congrArg (fun z : SixGroup => z.2.2.1) h
  have coord₃ := congrArg (fun z : SixGroup => z.2.2.2) h
  simp [Fin.sum_univ_succ, six, nsmul_eq_mul] at coord₀ coord₁ coord₂ coord₃
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  · push_cast
    linear_combination coord₀
  · push_cast
    linear_combination coord₁
  · push_cast
    linear_combination coord₂
  · push_cast
    linear_combination coord₃

/-- The six labels have unique multiset sums in an abelian group of order `9826`. -/
theorem six_ums : UMS six := by
  intro k mass value i
  have total : k 0 + k 1 + k 2 + k 3 + k 4 + k 5 = 6 := by
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using mass
  obtain ⟨parity, firstCoord, secondCoord, thirdCoord⟩ := congruences k value
  have firstEq : (k 1 : ℤ) - k 3 + 2 * k 5 - 2 = 0 := by omega
  have secondEq : (k 2 : ℤ) + k 3 - 2 * k 5 = 0 := by omega
  have thirdEq : (k 4 : ℤ) + k 5 - 2 = 0 := by omega
  have eq0 : k 0 = 1 := by omega
  have eq1 : k 1 = 1 := by omega
  have eq2 : k 2 = 1 := by omega
  have eq3 : k 3 = 1 := by omega
  have eq4 : k 4 = 1 := by omega
  have eq5 : k 5 = 1 := by omega
  fin_cases i <;> first | exact eq0 | exact eq1 | exact eq2 | exact eq3 | exact eq4 | exact eq5

/-- The example realizes the minimum possible overlap of four labels. -/
theorem six_sharp :
    UMS six ∧ tau ≠ 0 ∧ tau + tau = 0 ∧
    (∀ i, -1 ≤ first i ∧ first i ≤ 1) ∧ (∀ i, -1 ≤ second i ∧ second i ≤ 1) ∧
    (∑ i, first i) = 0 ∧ (∑ i, second i) = 0 ∧
    (∑ i, first i • six i) = tau ∧ (∑ i, second i • six i) = tau ∧
    first ≠ second ∧ first ≠ -second ∧
    (Finset.univ.filter (fun i => first i ≠ 0 ∧ second i ≠ 0)).card = 4 := by
  refine ⟨six_ums, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, by decide⟩
  · intro eq
    exact (by decide : first 4 ≠ second 4) (congrFun eq 4)
  · intro eq
    exact (by decide : first 4 ≠ (-second) 4) (congrFun eq 4)

theorem six_cyclic_sylow (P : Sylow 2 (Multiplicative SixGroup)) : IsCyclic P.toSubgroup := by
  have size : Nat.card (Multiplicative SixGroup) = 9826 := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative SixGroup ≃ SixGroup),
      Nat.card_eq_fintype_card]
    norm_num [SixGroup, Fintype.card_prod, ZMod.card]
  have hp : Nat.card P.toSubgroup = 2 := by
    rw [P.card_eq_multiplicity, size, show (9826 : ℕ) = 2 * 17 ^ 3 by norm_num,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 17)]
    simp
  exact isCyclic_of_prime_card hp

#print axioms six_sharp
#print axioms six_cyclic_sylow

end GenkinInvolutiveOverlap
