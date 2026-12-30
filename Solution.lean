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

section Laurent
variable {D : Type u} [CommRing D]

def keep : LaurentPolynomial D →+ LaurentPolynomial D :=
  Polynomial.toLaurent.toAddMonoidHom.comp trunc

theorem keep_mono (d : D) (n : ℤ) :
    keep (C d * T n) = if 0 ≤ n then C d * T n else 0 := by
  change Polynomial.toLaurent (trunc _) = _
  rw [trunc_C_mul_T]
  split <;> simp [*]

theorem mono_mul (a b : D) (m n : ℤ) :
    (C a * T m) * (C b * T n) = C (a*b) * T (m+n) := by
  rw [map_mul, T_add]; ring

theorem keep_rb (p q : LaurentPolynomial D) :
    keep p * keep q = keep (p * keep q + keep p * q - p * q) := by
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ h g =>
    simp only [map_add, map_sub, add_mul] at h g ⊢
    rw [h, g]; ring
  | C_mul_T m a =>
    induction q using LaurentPolynomial.induction_on' with
    | add _ _ h g =>
      simp only [map_add, map_sub, mul_add] at h g ⊢
      rw [h, g]; ring
    | C_mul_T n b =>
      simp only [map_add, map_sub, keep_mono]
      split_ifs with hm hn
      · have h : 0 ≤ m+n := by omega
        simp only [mono_mul, keep_mono, ite_eq_left h, add_sub_cancel_right]
      · simp
      · simp
      · have h : ¬ 0 ≤ m+n := by omega
        simp only [mono_mul, keep_mono, ite_eq_right h, zero_mul, mul_zero, map_zero, add_zero, sub_zero]

def proj (K : Type u) [Field K] [Algebra K D] :
    LaurentPolynomial D →ₗ[K] LaurentPolynomial D where
  toFun := keep
  map_add' := map_add keep
  map_smul' c p := by
    change keep (c • p) = c • keep p
    induction p using LaurentPolynomial.induction_on' with
    | add _ _ h g => rw [smul_add, map_add, h, g, map_add, smul_add]
    | C_mul_T m a =>
      rw [Algebra.smul_def, LaurentPolynomial.algebraMap_apply, ← mul_assoc, ← map_mul,
        keep_mono, keep_mono, Algebra.smul_def, LaurentPolynomial.algebraMap_apply]
      split <;> simp only [map_mul, mul_assoc, mul_zero]

theorem scaled_rb [Algebra K D] (w : K) : RB w ((-w) • (proj K (D := D))) := by
  intro p q
  simp only [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm]
  have h : proj K p * proj K q = proj K (p * proj K q + proj K p * q - p*q) := keep_rb p q
  rw [h, ← map_smul, smul_sub, smul_add]
  simp only [neg_smul, sub_neg_eq_add]

end Laurent

abbrev Coefs (K : Type u) [Field K] := MvPolynomial ℕ K
abbrev Target (K : Type u) [Field K] := LaurentPolynomial (Coefs K)

section Probes
variable (K)

def term (i : ℕ) : Target K := C (MvPolynomial.X i) * T (-(i : ℤ)-1)

def probe (s : Finset ℕ) : Target K := T 1 + ∑ i ∈ s, term K i

def mask (s : Finset ℕ) : Target K →ₐ[K] Target K :=
  AddMonoidAlgebra.mapAlgHom ℤ
    (MvPolynomial.aeval (fun i => if i ∈ s then MvPolynomial.X i else 0) :
      Coefs K →ₐ[K] Coefs K)

theorem mask_mono (s : Finset ℕ) (d : Coefs K) (n : ℤ) :
    mask K s (C d * T n) = C (MvPolynomial.aeval
      (fun i => if i ∈ s then MvPolynomial.X i else 0) d) * T n := by
  rw [← single_eq_C_mul_T, mask, AddMonoidAlgebra.mapAlgHom_single, single_eq_C_mul_T]

theorem mask_keep (s : Finset ℕ) (p : Target K) :
    mask K s (keep p) = keep (mask K s p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | C_mul_T n a =>
    rw [keep_mono, mask_mono, keep_mono]
    split <;> simp only [mask_mono, map_zero]

theorem mask_probe {s t : Finset ℕ} (h : s ⊆ t) : mask K s (probe K t) = probe K s := by
  have ht : mask K s (T 1) = T 1 := by
    simpa using mask_mono K s 1 1
  rw [probe, map_add, ht, map_sum, probe]
  congr 1
  calc
    _ = ∑ i ∈ s, mask K s (term K i) := by
      symm
      apply Finset.sum_subset h
      intro i _ hi
      simp only [term, mask_mono, MvPolynomial.aeval_X, ite_eq_right hi, map_zero, zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [term, mask_mono, MvPolynomial.aeval_X, ite_eq_left hi]

theorem keep_probe (s : Finset ℕ) : keep (probe K s) = T 1 := by
  have ht : keep (T 1 : Target K) = T 1 := by simpa using keep_mono (1 : Coefs K) 1
  rw [probe, map_add, ht, map_sum]
  have hz : ∀ i ∈ s, keep (term K i) = 0 := by
    intro i _
    rw [term, keep_mono, ite_eq_right (by omega)]
  rw [Finset.sum_eq_zero hz, add_zero]

end Probes

section Evaluation
variable {w : K} {P : A →ₗ[K] A} {x : A} (h : Free w P x)

def ev (s : Finset ℕ) : A →ₐ[K] Target K :=
  (h.2 (Target K) _ (scaled_rb w) (probe K s)).choose

theorem ev_x (s : Finset ℕ) : ev h s x = probe K s :=
  (h.2 (Target K) _ (scaled_rb w) (probe K s)).choose_spec.1.1

theorem ev_P (s : Finset ℕ) (a : A) : ev h s (P a) = (-w) • keep (ev h s a) :=
  (h.2 (Target K) _ (scaled_rb w) (probe K s)).choose_spec.1.2 a

theorem ev_subset {s t : Finset ℕ} (hst : s ⊆ t) : (mask K s).comp (ev h t) = ev h s := by
  apply (h.2 (Target K) _ (scaled_rb w) (probe K s)).unique
  · constructor
    · rw [AlgHom.comp_apply, ev_x, mask_probe K hst]
    · intro a
      rw [AlgHom.comp_apply, AlgHom.comp_apply, ev_P, map_smul, mask_keep]
      rfl
  · exact ⟨ev_x h s, ev_P h s⟩

def family (S : Set ℕ) : Ideal A :=
  ⨅ (s : Finset ℕ) (_ : ∀ i ∈ s, i ∉ S), RingHom.ker (ev h s)

theorem mem_family (S : Set ℕ) (a : A) :
    a ∈ family h S ↔ ∀ s : Finset ℕ, (∀ i ∈ s, i ∉ S) → ev h s a = 0 := by
  simp only [family, Submodule.mem_iInf, RingHom.mem_ker]

theorem family_stable (S : Set ℕ) : Stable P (family h S) := by
  intro a ha
  rw [mem_family] at ha ⊢
  intro s hs
  rw [ev_P, ha s hs, map_zero, smul_zero]

theorem family_prime (S : Set ℕ) : (family h S).IsPrime := by
  rw [Ideal.isPrime_iff]
  constructor
  · intro heq
    have h1 : (1 : A) ∈ family h S := by rw [heq]; trivial
    have h0 := (mem_family h S 1).mp h1 ∅ (by simp)
    exact one_ne_zero ((map_one _).symm.trans h0)
  · intro a b hab
    rw [mem_family] at hab ⊢
    rw [mem_family]
    by_cases ha : ∀ s : Finset ℕ, (∀ i ∈ s, i ∉ S) → ev h s a = 0
    · exact Or.inl ha
    right
    push Not at ha
    obtain ⟨s, hs, hne⟩ := ha
    intro t ht
    have hu := hab (s ∪ t) (by
      intro i hi
      exact (Finset.mem_union.mp hi).elim (hs i) (ht i))
    rw [map_mul, mul_eq_zero] at hu
    rcases hu with hu | hu
    · exfalso
      apply hne
      rw [← ev_subset h (Finset.subset_union_left (s₁ := s) (s₂ := t)), AlgHom.comp_apply,
        hu, map_zero]
    · rw [← ev_subset h (Finset.subset_union_right (s₁ := s) (s₂ := t)), AlgHom.comp_apply,
        hu, map_zero]

end Evaluation

section Coefficient
variable {D : Type u} [CommRing D]

/-- Extract the coefficient of degree -i-1 as a constant. -/
def readAt (i : ℕ) : LaurentPolynomial D →+ LaurentPolynomial D where
  toFun p := keep (p * T ((i : ℤ)+1)) - keep (p * T i) * T 1
  map_zero' := by simp
  map_add' a b := by simp only [add_mul, map_add]; ring

theorem read_term (i j : ℕ) :
    readAt i (term K j) = if i = j then C (MvPolynomial.X j) else 0 := by
  change keep (term K j * T ((i : ℤ)+1)) - keep (term K j * T i) * T 1 = _
  rw [term, mul_T_assoc, mul_T_assoc, keep_mono, keep_mono]
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      zero_mul, sub_zero]
  · subst j
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      show -(i : ℤ)-1 + (i+1) = 0 by omega, T_zero, mul_one, zero_mul, sub_zero]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      mul_T_assoc, add_assoc, sub_self]

theorem read_sum (s : Finset ℕ) (i : ℕ) :
    readAt i (∑ j ∈ s, term K j) = if i ∈ s then C (MvPolynomial.X i) else 0 := by
  rw [map_sum]
  simp only [read_term, Finset.sum_ite_eq]

theorem nonzero_CX (i : ℕ) : (C (MvPolynomial.X i) : Target K) ≠ 0 := by
  intro h
  have q := congrArg (fun p : Target K => p.coeff 0) h
  simp at q

end Coefficient

section Separation
variable {w : K} {P : A →ₗ[K] A} {x : A} (h : Free w P x) (hw : w ≠ 0)

def witness (w : K) (P : A →ₗ[K] A) (x : A) (i : ℕ) : A :=
  let Q := (-w)⁻¹ • P
  let t := Q x
  Q ((x-t) * t^(i+1)) - Q ((x-t) * t^i) * t

include hw in
theorem eval_witness (s : Finset ℕ) (i : ℕ) :
    ev h s (witness w P x i) = if i ∈ s then C (MvPolynomial.X i) else 0 := by
  have hn (a : A) : ev h s (((-w)⁻¹ • P) a) = keep (ev h s a) := by
    rw [LinearMap.smul_apply, map_smul, ev_P, inv_smul_smul₀ (neg_ne_zero.mpr hw)]
  simp only [witness, map_sub (ev h s), map_mul (ev h s), map_pow (ev h s), hn, ev_x, keep_probe]
  rw [probe, add_sub_cancel_left, T_pow, T_pow, mul_one, mul_one, Nat.cast_add, Nat.cast_one]
  exact read_sum s i

include hw in
theorem witness_mem (S : Set ℕ) (i : ℕ) : witness w P x i ∈ family h S ↔ i ∈ S := by
  rw [mem_family]
  constructor
  · intro hall
    by_contra hi
    have hz := hall {i} (by simpa using hi)
    rw [eval_witness h hw, ite_eq_left (Finset.mem_singleton_self _)] at hz
    exact nonzero_CX i hz
  · intro hi s hs
    rw [eval_witness h hw, ite_eq_right (fun his => hs i his hi)]

include hw in
theorem family_le_iff (S U : Set ℕ) : family h S ≤ family h U ↔ S ⊆ U := by
  constructor
  · intro hle i hi
    exact (witness_mem h hw U i).mp (hle ((witness_mem h hw S i).mpr hi))
  · intro hsu a ha
    rw [mem_family] at ha ⊢
    exact fun s hs => ha s (fun i hi hiS => hs i hi (hsu hiS))

include h hw in
theorem powerset_embedding :
    ∃ F : Set ℕ → Ideal A, (∀ S, (F S).IsPrime ∧ Stable P (F S)) ∧
      ∀ S U, F S ≤ F U ↔ S ⊆ U :=
  ⟨family h, fun S => ⟨family_prime h S, family_stable h S⟩, family_le_iff h hw⟩

include h hw in
theorem infinite_prime_chain :
    ∃ I : ℕ → Ideal A, StrictMono I ∧ ∀ n, (I n).IsPrime ∧ Stable P (I n) := by
  obtain ⟨F, hf, ho⟩ := powerset_embedding h hw
  refine ⟨fun n => F {i | i < n}, ?_, fun _ => hf _⟩
  intro m n hmn
  apply lt_of_le_not_ge
  · exact (ho _ _).mpr (fun _ hi => lt_trans hi hmn)
  · intro hle
    exact (lt_irrefl m) ((ho _ _).mp hle (show m ∈ {i | i < n} from hmn))

end Separation

section ZeroWeight
variable {P : A →ₗ[K] A} (h : RB 0 P)

include h in
theorem zero_power (a : A) (n : ℕ) :
    P a ^ (n + 1) = (n + 1) • P (a * P a ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := h a (a * P a ^ n)
    rw [zero_smul, add_zero] at hr
    calc
      P a ^ (n + 1 + 1) = P a * ((n + 1) • P (a * P a ^ n)) := by
        rw [pow_succ' _ (n+1), ih]
      _ = (n + 1) • P (a * P (a * P a ^ n) + P a * (a * P a ^ n)) := by
        rw [mul_smul_comm, hr]
      _ = P (a * P a ^ (n+1)) + (n + 1) • P (a * P a ^ (n+1)) := by
        rw [map_add, smul_add, ← map_nsmul, ← mul_smul_comm, ← ih,
          show P a * (a * P a ^ n) = a * P a ^ (n+1) by ring]
      _ = _ := by rw [add_smul (n + 1) (1 : ℕ), one_smul, add_comm]

include h in
theorem killed_power (a : A) {p : ℕ} (hp : 0 < p) (hc : (p : K) = 0) : P a ^ p = 0 := by
  have hcA : (p : A) = 0 := by
    rw [← map_natCast (algebraMap K A), hc, map_zero]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [zero_power h a n, nsmul_eq_mul, hcA, zero_mul]

include h in
theorem radical_contains_image {p : ℕ} (hp : 0 < p) (hc : (p : K) = 0)
    {I : Ideal A} (hi : I.IsRadical) (a : A) : P a ∈ I := by
  apply hi
  exact Ideal.mem_radical_iff.mpr ⟨p, by rw [killed_power h a hp hc]; exact I.zero_mem⟩

end ZeroWeight
end BaxterPrime
