module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Stable prime ideals in the free unital commutative Rota--Baxter algebra.
The universal property is stated explicitly. Only finite Laurent polynomials
are used in the separating family, including over finite fields. -/

noncomputable section
open LaurentPolynomial
namespace BaxterPrime
universe u

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

def RB (w : K) (P : A →ₗ[K] A) : Prop :=
  ∀ a b, P a * P b = P (a * P b + P a * b + w • (a * b))

def Free (w : K) (P : A →ₗ[K] A) (x : A) : Prop :=
  RB w P ∧ ∀ (B : Type u) [CommRing B] [Algebra K B]
    (R : B →ₗ[K] B), RB w R → ∀ b : B,
      ∃! f : A →ₐ[K] B, f x = b ∧ ∀ a, f (P a) = R (f a)

def Stable (P : A →ₗ[K] A) (I : Ideal A) : Prop := ∀ a ∈ I, P a ∈ I

section Separation
variable {w : K} {P : A →ₗ[K] A} {x : A} (h : Free w P x) (hw : w ≠ 0)

include h hw in
theorem powerset_embedding :
    ∃ F : Set ℕ → Ideal A, (∀ S, (F S).IsPrime ∧ Stable P (F S)) ∧
      ∀ S U, F S ≤ F U ↔ S ⊆ U := by
  sorry

include h hw in
theorem infinite_prime_chain :
    ∃ I : ℕ → Ideal A, StrictMono I ∧ ∀ n, (I n).IsPrime ∧ Stable P (I n) := by
  sorry

end Separation

section ZeroWeight
variable {P : A →ₗ[K] A} (h : RB 0 P)

include h in
theorem zero_power (a : A) (n : ℕ) :
    P a ^ (n + 1) = (n + 1) • P (a * P a ^ n) := by
  sorry

include h in
theorem killed_power (a : A) {p : ℕ} (hp : 0 < p) (hc : (p : K) = 0) : P a ^ p = 0 := by
  sorry

include h in
theorem radical_contains_image {p : ℕ} (hp : 0 < p) (hc : (p : K) = 0)
    {I : Ideal A} (hi : I.IsRadical) (a : A) : P a ∈ I := by
  sorry

end ZeroWeight
end BaxterPrime
