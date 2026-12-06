import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MomentCompression

def support {I : Type*} [Fintype I] (p : I → ℚ) : Finset I :=
  Finset.univ.filter fun i => 0 < p i

def liftedVec {I : Type*} {d : ℕ} (a b : I → ℚ) (g : I → Fin d → ℚ) (i : I) :
    ℚ × (Fin d → ℚ) × (Fin d → ℚ) :=
  (1, fun k => a i * g i k, fun k => b i * (g i k) ^ 2)

noncomputable def liftedRank {I : Type*} {d : ℕ}
    (a b : I → ℚ) (g : I → Fin d → ℚ) (S : Finset I) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (liftedVec a b g '' (S : Set I)))

theorem liftedRank_mono {I : Type*} {d : ℕ}
    (a b : I → ℚ) (g : I → Fin d → ℚ) {S₁ S₂ : Finset I} (h : S₁ ⊆ S₂) :
    liftedRank a b g S₁ ≤ liftedRank a b g S₂ := by
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  exact Set.image_mono (Finset.coe_subset.mpr h)

theorem liftedRank_le {I : Type*} {d : ℕ}
    (a b : I → ℚ) (g : I → Fin d → ℚ) (S : Finset I) :
    liftedRank a b g S ≤ 2 * d + 1 := by
  have hle : liftedRank a b g S ≤ Module.finrank ℚ (ℚ × (Fin d → ℚ) × (Fin d → ℚ)) :=
    Submodule.finrank_le _
  have hdim : Module.finrank ℚ (ℚ × (Fin d → ℚ) × (Fin d → ℚ)) = 2 * d + 1 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  omega

theorem support_elimination
    {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    (g : I → Fin d → ℚ) (a b c p : I → ℚ)
    (hp : ∀ i, 0 ≤ p i)
    (hcard : liftedRank a b g (support p) < (support p).card) :
    ∃ p' : I → ℚ,
      (∀ i, 0 ≤ p' i) ∧
      (∑ i, p' i = ∑ i, p i) ∧
      support p' ⊂ support p ∧
      (∀ k, ∑ i, p' i * a i * g i k = ∑ i, p i * a i * g i k) ∧
      (∀ k, ∑ i, p' i * b i * (g i k) ^ 2 = ∑ i, p i * b i * (g i k) ^ 2) ∧
      (∑ i, p' i * c i ≤ ∑ i, p i * c i) := by
  set S := support p
  set W : Submodule ℚ (ℚ × (Fin d → ℚ) × (Fin d → ℚ)) :=
    Submodule.span ℚ (liftedVec a b g '' (S : Set I))
  let v : S → W := fun i => ⟨liftedVec a b g i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩
  have hnotlin : ¬ LinearIndependent ℚ v := by
    intro hlin
    have hle : Fintype.card S ≤ Module.finrank ℚ W :=
      LinearIndependent.fintype_card_le_finrank hlin
    rw [Fintype.card_coe] at hle
    exact not_lt_of_ge hle hcard
  rw [Fintype.linearIndependent_iff] at hnotlin
  push Not at hnotlin
  rcases hnotlin with ⟨μ, hμ_sum, ⟨i_nz, hi_nz_mem⟩, hμ_nz⟩
  let lam₀ : I → ℚ := fun i => if h : i ∈ S then μ ⟨i, h⟩ else 0
  have hlam₀_zero : ∀ i, i ∉ S → lam₀ i = 0 := by
    intro i hi
    simp [lam₀, hi]
  have hlam₀_nz : ∃ i ∈ S, lam₀ i ≠ 0 :=
    ⟨i_nz, hi_nz_mem, by simpa [lam₀, hi_nz_mem] using hμ_nz⟩
  have hlam₀_vec : ∑ i, lam₀ i • liftedVec a b g i = 0 := by
    have hcoe : ∑ i : S, μ i • liftedVec a b g i.1 = 0 := by
      have h := congr_arg Subtype.val hμ_sum
      simpa [v] using h
    calc
      ∑ i, lam₀ i • liftedVec a b g i
          = ∑ i ∈ S, lam₀ i • liftedVec a b g i := by
            symm
            apply Finset.sum_subset (Finset.subset_univ S)
            intro i _ hi
            simp [hlam₀_zero i hi]
      _ = ∑ i : S, μ i • liftedVec a b g i.1 := by
            rw [← Finset.sum_attach S (fun i => lam₀ i • liftedVec a b g i)]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [lam₀, i.2]
      _ = 0 := hcoe
  have hlam₀_sum : ∑ i, lam₀ i = 0 := by
    have h := congr_arg Prod.fst hlam₀_vec
    rw [Prod.fst_sum] at h
    simpa [liftedVec] using h
  have hlam₀_m1 : ∀ k, ∑ i, lam₀ i * a i * g i k = 0 := by
    intro k
    have h := congr_arg (fun x => x.2.1 k) hlam₀_vec
    rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply] at h
    simpa [liftedVec, mul_assoc] using h
  have hlam₀_m2 : ∀ k, ∑ i, lam₀ i * b i * (g i k) ^ 2 = 0 := by
    intro k
    have h := congr_arg (fun x => x.2.2 k) hlam₀_vec
    rw [Prod.snd_sum, Prod.snd_sum, Finset.sum_apply] at h
    simpa [liftedVec, mul_assoc] using h
  let lam : I → ℚ := if ∑ i, lam₀ i * c i ≤ 0 then lam₀ else fun i => -lam₀ i
  have hlam_zero : ∀ i, i ∉ S → lam i = 0 := by
    intro i hi
    by_cases h : ∑ j, lam₀ j * c j ≤ 0 <;> simp [lam, h, hlam₀_zero i hi]
  have hlam_nz : ∃ i ∈ S, lam i ≠ 0 := by
    rcases hlam₀_nz with ⟨i, hi, hne⟩
    by_cases h : ∑ j, lam₀ j * c j ≤ 0
    · exact ⟨i, hi, by simpa [lam, h] using hne⟩
    · exact ⟨i, hi, by simpa [lam, h] using neg_ne_zero.mpr hne⟩
  have hlam_sum : ∑ i, lam i = 0 := by
    by_cases h : ∑ j, lam₀ j * c j ≤ 0
    · simpa [lam, h] using hlam₀_sum
    · simp [lam, h, Finset.sum_neg_distrib, hlam₀_sum]
  have hlam_m1 : ∀ k, ∑ i, lam i * a i * g i k = 0 := by
    intro k
    by_cases h : ∑ j, lam₀ j * c j ≤ 0
    · simpa [lam, h] using hlam₀_m1 k
    · simp [lam, h, hlam₀_m1 k]
  have hlam_m2 : ∀ k, ∑ i, lam i * b i * (g i k) ^ 2 = 0 := by
    intro k
    by_cases h : ∑ j, lam₀ j * c j ≤ 0
    · simpa [lam, h] using hlam₀_m2 k
    · simp [lam, h, hlam₀_m2 k]
  have hlam_cost : ∑ i, lam i * c i ≤ 0 := by
    by_cases h : ∑ j, lam₀ j * c j ≤ 0
    · simp [lam, h]
    · have : (∑ i, (-lam₀ i) * c i) = -(∑ i, lam₀ i * c i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      simp only [lam, h, ↓reduceIte, this]
      linarith
  let neg : Finset I := S.filter fun i => lam i < 0
  have hneg : neg.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hnonneg : ∀ i ∈ (Finset.univ : Finset I), 0 ≤ lam i := by
      intro i _
      by_cases hi : i ∈ S
      · by_contra hlt
        push Not at hlt
        have hmem : i ∈ neg := Finset.mem_filter.mpr ⟨hi, hlt⟩
        rw [hne] at hmem
        exact Finset.notMem_empty i hmem
      · rw [hlam_zero i hi]
    have hall : ∀ i ∈ (Finset.univ : Finset I), lam i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hlam_sum
    rcases hlam_nz with ⟨i, _, hi⟩
    exact hi (hall i (Finset.mem_univ i))
  rcases Finset.exists_min_image neg (fun i => p i / (-lam i)) hneg with ⟨i₀, hi₀_neg, hmin⟩
  have hi₀_S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_neg).1
  have hi₀_lam : lam i₀ < 0 := (Finset.mem_filter.mp hi₀_neg).2
  have hi₀_p : 0 < p i₀ := (Finset.mem_filter.mp hi₀_S).2
  let τ : ℚ := p i₀ / (-lam i₀)
  have hτ_pos : 0 < τ := div_pos hi₀_p (neg_pos.mpr hi₀_lam)
  let p' : I → ℚ := fun i => p i + τ * lam i
  refine ⟨p', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · by_cases hlt : lam i < 0
      · have hmem : i ∈ neg := Finset.mem_filter.mpr ⟨hi, hlt⟩
        have hle : τ ≤ p i / (-lam i) := hmin i hmem
        have hpos : 0 < -lam i := neg_pos.mpr hlt
        have hmul : τ * (-lam i) ≤ p i := (le_div_iff₀ hpos).mp hle
        dsimp [p']
        linarith
      · push Not at hlt
        have hmul : 0 ≤ τ * lam i := mul_nonneg (le_of_lt hτ_pos) hlt
        dsimp [p']
        linarith [hp i]
    · dsimp [p']
      rw [hlam_zero i hi, mul_zero, add_zero]
      exact hp i
  · calc
      ∑ i, p' i = ∑ i, p i + τ * ∑ i, lam i := by
        simp only [p', Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i, p i := by rw [hlam_sum, mul_zero, add_zero]
  · rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i₀, hi₀_S, ?_⟩
      intro hmem
      have hpos : 0 < p' i₀ := (Finset.mem_filter.mp hmem).2
      have hzero : p' i₀ = 0 := by
        dsimp [p', τ]
        have hne : lam i₀ ≠ 0 := ne_of_lt hi₀_lam
        field_simp
        ring
      linarith
    · intro i hi
      have hpos : 0 < p' i := (Finset.mem_filter.mp hi).2
      by_contra hnot
      have hp_zero : p i = 0 := by
        have hle : ¬ 0 < p i := by
          intro hlt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        linarith [hp i]
      have hp'_zero : p' i = 0 := by
        dsimp [p']
        rw [hp_zero, hlam_zero i hnot, mul_zero, add_zero]
      linarith
  · intro k
    calc
      ∑ i, p' i * a i * g i k
          = ∑ i, (p i * a i * g i k + τ * (lam i * a i * g i k)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [p']
            ring
      _ = ∑ i, p i * a i * g i k + τ * ∑ i, lam i * a i * g i k := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ i, p i * a i * g i k := by
            rw [hlam_m1 k, mul_zero, add_zero]
  · intro k
    calc
      ∑ i, p' i * b i * (g i k) ^ 2
          = ∑ i, (p i * b i * (g i k) ^ 2 + τ * (lam i * b i * (g i k) ^ 2)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [p']
            ring
      _ = ∑ i, p i * b i * (g i k) ^ 2 + τ * ∑ i, lam i * b i * (g i k) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ i, p i * b i * (g i k) ^ 2 := by
            rw [hlam_m2 k, mul_zero, add_zero]
  · calc
      ∑ i, p' i * c i
          = ∑ i, (p i * c i + τ * (lam i * c i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [p']
            ring
      _ = ∑ i, p i * c i + τ * ∑ i, lam i * c i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ∑ i, p i * c i := by
            nlinarith [hτ_pos, hlam_cost]

bounded by the rank of the lifted moment vectors on `support p`. -/
theorem sparse_moments_rank
    {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    (g : I → Fin d → ℚ) (a b c p : I → ℚ)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∃ w : I → ℚ,
      (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧
      support w ⊆ support p ∧
      (support w).card ≤ liftedRank a b g (support p) ∧
      (∀ k, ∑ i, w i * a i * g i k = ∑ i, p i * a i * g i k) ∧
      (∀ k, ∑ i, w i * b i * (g i k) ^ 2 = ∑ i, p i * b i * (g i k) ^ 2) ∧
      (∑ i ∈ support w, c i ≤ ∑ i ∈ support p, c i) ∧
      (∑ i, w i * c i ≤ ∑ i, p i * c i) := by
  suffices h :
      ∀ n : ℕ, ∀ p : I → ℚ, (support p).card = n → (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
        ∃ w : I → ℚ,
          (∀ i, 0 ≤ w i) ∧
          (∑ i, w i = 1) ∧
          support w ⊆ support p ∧
          (support w).card ≤ liftedRank a b g (support p) ∧
          (∀ k, ∑ i, w i * a i * g i k = ∑ i, p i * a i * g i k) ∧
          (∀ k, ∑ i, w i * b i * (g i k) ^ 2 = ∑ i, p i * b i * (g i k) ^ 2) ∧
          (∑ i ∈ support w, c i ≤ ∑ i ∈ support p, c i) ∧
          (∑ i, w i * c i ≤ ∑ i, p i * c i) by
    exact h (support p).card p rfl hp hsum
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hcard hp hsum
    by_cases hle : (support p).card ≤ liftedRank a b g (support p)
    · exact ⟨p, hp, hsum, Finset.Subset.refl _, hle,
        fun _ => rfl, fun _ => rfl, le_rfl, le_rfl⟩
    · push Not at hle
      rcases support_elimination g a b c p hp hle with
        ⟨p', hp', hsum', hssub, hm1', hm2', hcost'⟩
      have hcard_lt : (support p').card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hssub
      rcases ih (support p').card hcard_lt p' rfl hp' (hsum'.trans hsum) with
        ⟨w, hw, hwsum, hwsub, hwrank, hwm1, hwm2, _, hwcost⟩
      have hsub : support w ⊆ support p := hwsub.trans hssub.subset
      refine ⟨w, hw, hwsum, hsub, ?_, ?_, ?_, ?_, ?_⟩
      · exact hwrank.trans (liftedRank_mono a b g hssub.subset)
      · intro k
        exact (hwm1 k).trans (hm1' k)
      · intro k
        exact (hwm2 k).trans (hm2' k)
      · exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hc i
      · exact hwcost.trans hcost'

theorem sparse_moments
    {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    (g : I → Fin d → ℚ) (a b c p : I → ℚ)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∃ w : I → ℚ,
      (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧
      support w ⊆ support p ∧
      (support w).card ≤ 2 * d + 1 ∧
      (∀ k, ∑ i, w i * a i * g i k = ∑ i, p i * a i * g i k) ∧
      (∀ k, ∑ i, w i * b i * (g i k) ^ 2 = ∑ i, p i * b i * (g i k) ^ 2) ∧
      (∑ i ∈ support w, c i ≤ ∑ i ∈ support p, c i) ∧
      (∑ i, w i * c i ≤ ∑ i, p i * c i) := by
  rcases sparse_moments_rank g a b c p hc hp hsum with
    ⟨w, hw, hwsum, hwsub, hwrank, hwm1, hwm2, hwcost_supp, hwcost⟩
  exact ⟨w, hw, hwsum, hwsub, hwrank.trans (liftedRank_le a b g (support p)),
    hwm1, hwm2, hwcost_supp, hwcost⟩

theorem sparse_moments_tenx_of_rank
    {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    (g : I → Fin d → ℚ) (a b c p : I → ℚ)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hrank : 10 * liftedRank a b g (support p) ≤ (support p).card) :
    ∃ w : I → ℚ,
      (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧
      support w ⊆ support p ∧
      10 * (support w).card ≤ (support p).card ∧
      (∀ k, ∑ i, w i * a i * g i k = ∑ i, p i * a i * g i k) ∧
      (∀ k, ∑ i, w i * b i * (g i k) ^ 2 = ∑ i, p i * b i * (g i k) ^ 2) ∧
      (∑ i ∈ support w, c i ≤ ∑ i ∈ support p, c i) ∧
      (∑ i, w i * c i ≤ ∑ i, p i * c i) := by
  rcases sparse_moments_rank g a b c p hc hp hsum with
    ⟨w, hw, hwsum, hwsub, hwrank, hwm1, hwm2, hwcost_supp, hwcost⟩
  exact ⟨w, hw, hwsum, hwsub, by omega, hwm1, hwm2, hwcost_supp, hwcost⟩

end MomentCompression

#print axioms MomentCompression.support_elimination
#print axioms MomentCompression.sparse_moments_rank
#print axioms MomentCompression.sparse_moments
#print axioms MomentCompression.sparse_moments_tenx_of_rank
