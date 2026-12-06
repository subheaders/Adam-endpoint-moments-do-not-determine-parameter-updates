import Mathlib

namespace MomentCompression

open scoped BigOperators

abbrev SharpIndex (d : ℕ) : Type := Option (Fin d × Bool)

theorem card_sharpIndex (d : ℕ) : Fintype.card (SharpIndex d) = 2 * d + 1 := by
  simp [SharpIndex]
  ring

def sharpGrad (d : ℕ) : SharpIndex d → Fin d → ℚ
  | none => fun _ => 0
  | some (j, false) => fun k => if k = j then 1 else 0
  | some (j, true) => fun k => if k = j then 2 else 0

def sharpA (d : ℕ) : SharpIndex d → ℚ := fun _ => 1
def sharpB (d : ℕ) : SharpIndex d → ℚ := fun _ => 1
def sharpWeight (d : ℕ) : SharpIndex d → ℚ := fun _ => (1 : ℚ) / (2 * d + 1 : ℚ)
theorem sharpA_nonneg (d : ℕ) (i : SharpIndex d) : 0 ≤ sharpA d i := by
  norm_num [sharpA]
theorem sharpB_nonneg (d : ℕ) (i : SharpIndex d) : 0 ≤ sharpB d i := by
  norm_num [sharpB]
theorem sharpWeight_pos (d : ℕ) (i : SharpIndex d) : 0 < sharpWeight d i := by
  unfold sharpWeight
  positivity
theorem sharpWeight_nonneg (d : ℕ) (i : SharpIndex d) : 0 ≤ sharpWeight d i :=
  le_of_lt (sharpWeight_pos d i)
theorem sharpWeight_sum (d : ℕ) : ∑ i : SharpIndex d, sharpWeight d i = 1 := by
  simp only [sharpWeight, Finset.sum_const, Finset.card_univ, card_sharpIndex, nsmul_eq_mul]
  have hpos : (2 * (d : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hpos]
theorem sharpWeight_support (d : ℕ) :
    Finset.univ.filter (fun i : SharpIndex d => 0 < sharpWeight d i) = Finset.univ := by
  ext i
  simp [sharpWeight_pos d i]

theorem sharpWeight_support_card (d : ℕ) :
    (Finset.univ.filter (fun i : SharpIndex d => 0 < sharpWeight d i)).card = 2 * d + 1 := by
  rw [sharpWeight_support, Finset.card_univ, card_sharpIndex]

theorem sharp_first_moment_eval (d : ℕ) (w : SharpIndex d → ℚ) (k : Fin d) :
    ∑ i : SharpIndex d, w i * sharpA d i * sharpGrad d i k =
      w (some (k, false)) + 2 * w (some (k, true)) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [sharpA, sharpGrad, mul_one, mul_zero, zero_add, Fintype.sum_bool,
    Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring
theorem sharp_second_moment_eval (d : ℕ) (w : SharpIndex d → ℚ) (k : Fin d) :
    ∑ i : SharpIndex d, w i * sharpB d i * (sharpGrad d i k) ^ 2 =
      w (some (k, false)) + 4 * w (some (k, true)) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have hsq : ∀ (c : ℚ) (j : Fin d),
      (if k = j then c else 0) ^ 2 = if k = j then c ^ 2 else 0 := by
    intro c j
    split_ifs <;> norm_num
  simp only [sharpB, sharpGrad, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add,
    Fintype.sum_bool, hsq, Finset.sum_add_distrib, mul_ite, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  ring
theorem sharp_reweighting_unique (d : ℕ) (w : SharpIndex d → ℚ)
    (hsum : ∑ i, w i = 1)
    (hm1 : ∀ k : Fin d,
      ∑ i, w i * sharpA d i * sharpGrad d i k =
        ∑ i, sharpWeight d i * sharpA d i * sharpGrad d i k)
    (hm2 : ∀ k : Fin d,
      ∑ i, w i * sharpB d i * (sharpGrad d i k) ^ 2 =
        ∑ i, sharpWeight d i * sharpB d i * (sharpGrad d i k) ^ 2) :
    w = sharpWeight d := by
  have hsome : ∀ x : Fin d × Bool, w (some x) = sharpWeight d (some x) := by
    rintro ⟨k, b⟩
    have h1 := hm1 k
    have h2 := hm2 k
    rw [sharp_first_moment_eval, sharp_first_moment_eval] at h1
    rw [sharp_second_moment_eval, sharp_second_moment_eval] at h2
    cases b <;> linarith
  have hnone : w none = sharpWeight d none := by
    have h1 := hsum
    have h2 := sharpWeight_sum d
    rw [Fintype.sum_option] at h1 h2
    have hrest : ∑ x : Fin d × Bool, w (some x) = ∑ x : Fin d × Bool, sharpWeight d (some x) :=
      Finset.sum_congr rfl (fun x _ => hsome x)
    linarith
  funext i
  cases i with
  | none => exact hnone
  | some x => exact hsome x
theorem sharp_reweighting_unique_unit (d : ℕ) (w : SharpIndex d → ℚ)
    (hsum : ∑ i, w i = 1)
    (hm1 : ∀ k : Fin d, ∑ i, w i * sharpGrad d i k = ∑ i, sharpWeight d i * sharpGrad d i k)
    (hm2 : ∀ k : Fin d,
      ∑ i, w i * (sharpGrad d i k) ^ 2 = ∑ i, sharpWeight d i * (sharpGrad d i k) ^ 2) :
    w = sharpWeight d := by
  apply sharp_reweighting_unique d w hsum
  · intro k
    simpa [sharpA] using hm1 k
  · intro k
    simpa [sharpB] using hm2 k
theorem sharp_full_support (d : ℕ) (w : SharpIndex d → ℚ)
    (hsum : ∑ i, w i = 1)
    (hm1 : ∀ k : Fin d,
      ∑ i, w i * sharpA d i * sharpGrad d i k =
        ∑ i, sharpWeight d i * sharpA d i * sharpGrad d i k)
    (hm2 : ∀ k : Fin d,
      ∑ i, w i * sharpB d i * (sharpGrad d i k) ^ 2 =
        ∑ i, sharpWeight d i * sharpB d i * (sharpGrad d i k) ^ 2) :
    Finset.univ.filter (fun i : SharpIndex d => 0 < w i) = Finset.univ ∧
    (Finset.univ.filter (fun i : SharpIndex d => 0 < w i)).card = 2 * d + 1 := by
  have hw : w = sharpWeight d := sharp_reweighting_unique d w hsum hm1 hm2
  subst hw
  exact ⟨sharpWeight_support d, sharpWeight_support_card d⟩
theorem sharp_full_support_zero (w : SharpIndex 0 → ℚ)
    (hsum : ∑ i, w i = 1) :
    w = sharpWeight 0 ∧
    Finset.univ.filter (fun i : SharpIndex 0 => 0 < w i) = Finset.univ ∧
    (Finset.univ.filter (fun i : SharpIndex 0 => 0 < w i)).card = 1 := by
  have hm1 : ∀ k : Fin 0,
      ∑ i, w i * sharpA 0 i * sharpGrad 0 i k =
        ∑ i, sharpWeight 0 i * sharpA 0 i * sharpGrad 0 i k := fun k => Fin.elim0 k
  have hm2 : ∀ k : Fin 0,
      ∑ i, w i * sharpB 0 i * (sharpGrad 0 i k) ^ 2 =
        ∑ i, sharpWeight 0 i * sharpB 0 i * (sharpGrad 0 i k) ^ 2 := fun k => Fin.elim0 k
  have hw := sharp_reweighting_unique 0 w hsum hm1 hm2
  have hsupp := sharp_full_support 0 w hsum hm1 hm2
  exact ⟨hw, hsupp.1, hsupp.2⟩
theorem sharpness_bound_tight (d : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (g : I → Fin d → ℚ) (a b p : I → ℚ),
      (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ p i) ∧
      (∑ i, p i = 1) ∧
      (Finset.univ.filter (fun i => 0 < p i)).card = 2 * d + 1 ∧
      ∀ w : I → ℚ,
        (∀ i, 0 ≤ w i) →
        (∑ i, w i = 1) →
        (∀ k : Fin d, ∑ i, w i * a i * g i k = ∑ i, p i * a i * g i k) →
        (∀ k : Fin d, ∑ i, w i * b i * (g i k) ^ 2 = ∑ i, p i * b i * (g i k) ^ 2) →
        Finset.univ.filter (fun i => 0 < w i) = Finset.univ ∧
        (Finset.univ.filter (fun i => 0 < w i)).card = 2 * d + 1 := by
  refine ⟨SharpIndex d, inferInstance, inferInstance, sharpGrad d, sharpA d, sharpB d,
    sharpWeight d, sharpA_nonneg d, sharpB_nonneg d, sharpWeight_nonneg d,
    sharpWeight_sum d, sharpWeight_support_card d, ?_⟩
  intro w _ hsum hm1 hm2
  exact sharp_full_support d w hsum hm1 hm2
theorem no_universal_strict_reduction :
    ¬ ∃ N : ℕ, ∀ (d : ℕ) (I : Type) [Fintype I] [DecidableEq I]
      (g : I → Fin d → ℚ) (a b p : I → ℚ),
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ p i) →
      (∑ i, p i = 1) →
      N ≤ (Finset.univ.filter (fun i => 0 < p i)).card →
      ∃ w : I → ℚ,
        (∀ i, 0 ≤ w i) ∧
        (∑ i, w i = 1) ∧
        (∀ k : Fin d, ∑ i, w i * a i * g i k = ∑ i, p i * a i * g i k) ∧
        (∀ k : Fin d, ∑ i, w i * b i * (g i k) ^ 2 = ∑ i, p i * b i * (g i k) ^ 2) ∧
        (Finset.univ.filter (fun i => 0 < w i)).card <
          (Finset.univ.filter (fun i => 0 < p i)).card := by
  rintro ⟨N, hN⟩
  have hge : N ≤ (Finset.univ.filter (fun i : SharpIndex N => 0 < sharpWeight N i)).card := by
    rw [sharpWeight_support_card]
    omega
  obtain ⟨w, _, hsum, hm1, hm2, hlt⟩ :=
    hN N (SharpIndex N) (sharpGrad N) (sharpA N) (sharpB N) (sharpWeight N)
      (sharpA_nonneg N) (sharpB_nonneg N) (sharpWeight_nonneg N) (sharpWeight_sum N) hge
  have hfull := (sharp_full_support N w hsum hm1 hm2).2
  rw [hfull, sharpWeight_support_card] at hlt
  exact lt_irrefl _ hlt
theorem no_universal_tenx_compression :
    ¬ ∃ N : ℕ, ∀ (d : ℕ) (I : Type) [Fintype I] [DecidableEq I]
      (g : I → Fin d → ℚ) (a b p : I → ℚ),
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ p i) →
      (∑ i, p i = 1) →
      N ≤ (Finset.univ.filter (fun i => 0 < p i)).card →
      ∃ w : I → ℚ,
        (∀ i, 0 ≤ w i) ∧
        (∑ i, w i = 1) ∧
        (∀ k : Fin d, ∑ i, w i * a i * g i k = ∑ i, p i * a i * g i k) ∧
        (∀ k : Fin d, ∑ i, w i * b i * (g i k) ^ 2 = ∑ i, p i * b i * (g i k) ^ 2) ∧
        10 * (Finset.univ.filter (fun i => 0 < w i)).card ≤
          (Finset.univ.filter (fun i => 0 < p i)).card := by
  rintro ⟨N, hN⟩
  apply no_universal_strict_reduction
  refine ⟨N, ?_⟩
  intro d I _ _ g a b p ha hb hp hsum hcard
  obtain ⟨w, hw, hwsum, hm1, hm2, hten⟩ := hN d I g a b p ha hb hp hsum hcard
  refine ⟨w, hw, hwsum, hm1, hm2, ?_⟩
  have hpos : 0 < (Finset.univ.filter (fun i => 0 < w i)).card := by
    by_contra hzero
    have hempty : Finset.univ.filter (fun i => 0 < w i) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hzero)
    have hle : ∀ i, w i = 0 := by
      intro i
      have hnot : ¬ (0 < w i) := by
        intro hlt
        have : i ∈ Finset.univ.filter (fun j => 0 < w j) := by simp [hlt]
        rw [hempty] at this
        simp at this
      exact le_antisymm (not_lt.mp hnot) (hw i)
    have hsum0 : ∑ i, w i = 0 := Finset.sum_eq_zero (fun i _ => hle i)
    linarith
  omega
theorem no_universal_tenx_compression_div :
    ¬ ∃ N : ℕ, ∀ (d : ℕ) (I : Type) [Fintype I] [DecidableEq I]
      (g : I → Fin d → ℚ) (a b p : I → ℚ),
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ p i) →
      (∑ i, p i = 1) →
      N ≤ (Finset.univ.filter (fun i => 0 < p i)).card →
      ∃ w : I → ℚ,
        (∀ i, 0 ≤ w i) ∧
        (∑ i, w i = 1) ∧
        (∀ k : Fin d, ∑ i, w i * a i * g i k = ∑ i, p i * a i * g i k) ∧
        (∀ k : Fin d, ∑ i, w i * b i * (g i k) ^ 2 = ∑ i, p i * b i * (g i k) ^ 2) ∧
        (Finset.univ.filter (fun i => 0 < w i)).card ≤
          (Finset.univ.filter (fun i => 0 < p i)).card / 10 := by
  rintro ⟨N, hN⟩
  apply no_universal_tenx_compression
  refine ⟨N, ?_⟩
  intro d I _ _ g a b p ha hb hp hsum hcard
  obtain ⟨w, hw, hwsum, hm1, hm2, hdiv⟩ := hN d I g a b p ha hb hp hsum hcard
  refine ⟨w, hw, hwsum, hm1, hm2, ?_⟩
  omega
#print axioms sharp_reweighting_unique
#print axioms sharp_reweighting_unique_unit
#print axioms sharp_full_support
#print axioms sharp_full_support_zero
#print axioms sharpness_bound_tight
#print axioms no_universal_strict_reduction
#print axioms no_universal_tenx_compression
#print axioms no_universal_tenx_compression_div
end MomentCompression
