import Adam
import Sparse

namespace MomentCompression

open scoped BigOperators

def blockInput {d T : ℕ} (g : Fin T → Fin d → ℚ) (i : ℕ) : Fin d → ℚ :=
  if hi : i < T then g ⟨i, hi⟩ else 0
theorem adam_sparse_endpoints {d T : ℕ} (hT : 0 < T) (β₁ β₂ : ℚ)
    (m₀ v₀ : Fin d → ℚ) (g : Fin T → Fin d → ℚ) (c : Fin T → ℚ)
    (hc : ∀ i, 0 ≤ c i) :
    ∃ w : Fin T → ℚ,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (support w).card ≤ 2 * d + 1 ∧
      (∑ i ∈ support w, c i) ≤ ∑ i, c i ∧
      (∑ i, w i * c i) ≤ ∑ i, (1 / (T : ℚ)) * c i ∧
      (∀ k, ema β₁ (m₀ k) (fun i => blockInput g i k) T =
        β₁ ^ T * m₀ k + ∑ i : Fin T, w i * ((T : ℚ) * positionCoeff β₁ i) * g i k) ∧
      (∀ k, ema β₂ (v₀ k) (fun i => blockInput g i k ^ 2) T =
        β₂ ^ T * v₀ k + ∑ i : Fin T, w i * ((T : ℚ) * positionCoeff β₂ i) * g i k ^ 2) := by
  have hTq : (0 : ℚ) < T := by exact_mod_cast hT
  have hpsum : (∑ _ : Fin T, (1 / (T : ℚ))) = 1 := by
    simp [hTq.ne']
  obtain ⟨w, hw, hwsum, _, hwcard, hm, hv, hrecords, hcost⟩ :=
    sparse_moments g (fun i => (T : ℚ) * positionCoeff β₁ i)
      (fun i => (T : ℚ) * positionCoeff β₂ i) c (fun _ => 1 / (T : ℚ))
      hc (fun _ => by positivity) hpsum
  refine ⟨w, hw, hwsum, hwcard, ?_, hcost, ?_, ?_⟩
  · have hsupport : support (fun _ : Fin T => 1 / (T : ℚ)) = Finset.univ := by
      ext i
      simp [support, hT]
    simpa only [hsupport] using hrecords
  · intro k
    rw [ema_closed_form_fin, hm k, uniform_scaled_sum hT]
    simp only [blockInput, Fin.is_lt, dite_eq_left]
  · intro k
    rw [ema_closed_form_fin, hv k, uniform_scaled_sum hT]
    simp only [blockInput, Fin.is_lt, dite_eq_left]
#print axioms adam_sparse_endpoints

end MomentCompression
