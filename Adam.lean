import Mathlib
namespace MomentCompression

open scoped BigOperators
def ema (β initial : ℚ) (x : ℕ → ℚ) : ℕ → ℚ
  | 0 => initial
  | n + 1 => β * ema β initial x n + (1 - β) * x n

theorem ema_closed_form (β initial : ℚ) (x : ℕ → ℚ) (n : ℕ) :
    ema β initial x n =
      β ^ n * initial +
        ∑ i ∈ Finset.range n, (1 - β) * β ^ (n - 1 - i) * x i := by
  induction n with
  | zero => simp [ema]
  | succ n ih =>
    rw [ema, ih, Finset.sum_range_succ, pow_succ, mul_add, Finset.mul_sum]
    have hsum :
        (∑ i ∈ Finset.range n, β * ((1 - β) * β ^ (n - 1 - i) * x i)) =
          ∑ i ∈ Finset.range n, (1 - β) * β ^ (n + 1 - 1 - i) * x i := by
      apply Finset.sum_congr rfl
      intro i hi
      have h : n + 1 - 1 - i = (n - 1 - i) + 1 := by
        have := Finset.mem_range.mp hi
        omega
      rw [h, pow_succ]
      ring
    rw [hsum]
    simp
    ring
theorem adam_closed_forms {d : ℕ} (β₁ β₂ : ℚ) (m₀ v₀ : Fin d → ℚ)
    (g : ℕ → Fin d → ℚ) (T : ℕ) (k : Fin d) :
    ema β₁ (m₀ k) (fun i => g i k) T =
        β₁ ^ T * m₀ k + ∑ i ∈ Finset.range T, (1 - β₁) * β₁ ^ (T - 1 - i) * g i k ∧
    ema β₂ (v₀ k) (fun i => g i k ^ 2) T =
        β₂ ^ T * v₀ k + ∑ i ∈ Finset.range T, (1 - β₂) * β₂ ^ (T - 1 - i) * g i k ^ 2 :=
  ⟨ema_closed_form .., ema_closed_form ..⟩
def positionCoeff (β : ℚ) {T : ℕ} (i : Fin T) : ℚ :=
  (1 - β) * β ^ (T - 1 - (i : ℕ))
theorem ema_closed_form_fin (β initial : ℚ) (x : ℕ → ℚ) (T : ℕ) :
    ema β initial x T =
      β ^ T * initial + ∑ i : Fin T, positionCoeff β i * x i := by
  rw [ema_closed_form]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => (1 - β) * β ^ (T - 1 - i) * x i) T).symm
theorem uniform_scaled_sum {T : ℕ} (hT : 0 < T) (a x : Fin T → ℚ) :
    (∑ i : Fin T, (1 / (T : ℚ)) * ((T : ℚ) * a i) * x i) =
      ∑ i : Fin T, a i * x i := by
  have hTq : (T : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
  apply Finset.sum_congr rfl
  intro i _
  field_simp
def scalarAdamStep (state : ℚ × ℚ × ℚ) (g : ℚ) : ℚ × ℚ × ℚ :=
  let m := state.2.1 / 2 + g / 2
  (state.1 - m / (|g| + 1), m, g ^ 2)
def scalarAdamTwo (g₀ g₁ : ℚ) : ℚ × ℚ × ℚ :=
  scalarAdamStep (scalarAdamStep (0, 0, 0) g₀) g₁

theorem adam_scalar_witness :
    scalarAdamTwo 0 1 = (-1 / 4, 1 / 2, 1) ∧
    scalarAdamTwo 4 (-1) = (-13 / 20, 1 / 2, 1) := by
  norm_num [scalarAdamTwo, scalarAdamStep, abs_of_nonneg, abs_of_neg]

theorem adam_no_endpoint_only_update :
    ¬ ∃ f : ℚ × ℚ → ℚ, ∀ g₀ g₁ : ℚ,
      f (scalarAdamTwo g₀ g₁).2 = (scalarAdamTwo g₀ g₁).1 := by
  rintro ⟨f, hf⟩
  have h₁ := hf 0 1
  have h₂ := hf 4 (-1)
  rw [adam_scalar_witness.1] at h₁
  rw [adam_scalar_witness.2] at h₂
  have h := h₁.symm.trans h₂
  norm_num at h

#print axioms adam_closed_forms
#print axioms adam_scalar_witness
#print axioms adam_no_endpoint_only_update

end MomentCompression
