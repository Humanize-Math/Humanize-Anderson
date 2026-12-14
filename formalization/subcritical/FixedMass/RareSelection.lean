import FixedMass.RareProfile
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The finite-exclusion diagonal step and the Riesz step of the
rare-event selection in v9, §6. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace FixedMass

private theorem eventually_exclusion_fraction
    {Ω : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {A B : ℕ → Set Ω} {a b θ : ℝ}
    (hab : a < b) (hθ : 0 < θ)
    (hA : ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a * L n)) ≤ μ n (A n))
    (hB : ∀ᶠ n in atTop, μ n (B n) ≤ ENNReal.ofReal (Real.exp (-b * L n))) :
    ∀ᶠ n in atTop, μ n (B n) ≤ ENNReal.ofReal θ * μ n (A n) := by
  have hL' := (tendsto_atTop.1 hL) (-(Real.log θ) / (b - a))
  filter_upwards [hA, hB, hL'] with n hnA hnB hnL
  have hExp : Real.exp ((a - b) * L n) ≤ θ := by
    rw [← Real.exp_log hθ, Real.exp_le_exp]
    have h := (div_le_iff₀ (sub_pos.mpr hab)).mp hnL
    nlinarith only [h]
  calc
    μ n (B n) ≤ ENNReal.ofReal (Real.exp (-b * L n)) := hnB
    _ = ENNReal.ofReal (Real.exp ((a - b) * L n)) *
        ENNReal.ofReal (Real.exp (-a * L n)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    _ ≤ ENNReal.ofReal θ * μ n (A n) := mul_le_mul' (ENNReal.ofReal_le_ofReal hExp) hnA

/-- Every fixed test can have its own rate and a different positive
tolerance at each finite stage. Select within the rare events and
avoid all exclusions imposed up to that stage. -/
theorem select_outside_exponential_exclusions
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (μ n)]
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (P : ℝ)
    (A : ℕ → Set Ω) (B : ℕ → ℕ → ℕ → Set Ω)
    (hA : ∀ a > P, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a * L n)) ≤ μ n (A n))
    (hB : ∀ stage test : ℕ, ∃ b > P, ∀ᶠ n in atTop,
      μ n (B stage test n) ≤ ENNReal.ofReal (Real.exp (-b * L n))) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Ω), StrictMono ρ ∧
      ∀ stage, ω stage ∈ A (ρ stage) ∧
        ∀ test ≤ stage, ω stage ∉ B stage test (ρ stage) := by
  classical
  have he (stage : ℕ) :
      ∀ᶠ n in atTop, ∃ ω ∈ A n, ∀ test ≤ stage, ω ∉ B stage test n := by
    let θ : ℝ := 1 / (2 * (stage + 1))
    have hθ : 0 < θ := by dsimp [θ]; positivity
    have hEach (j : Fin (stage + 1)) :
        ∀ᶠ n in atTop, μ n (B stage j n) ≤ ENNReal.ofReal θ * μ n (A n) := by
      obtain ⟨b, hb, hBj⟩ := hB stage j
      let a := (P + b) / 2
      exact eventually_exclusion_fraction hL (show a < b by dsimp [a]; linarith) hθ
        (hA a (show P < a by dsimp [a]; linarith)) hBj
    have hPos : ∀ᶠ n in atTop, 0 < μ n (A n) :=
      (hA (P + 1) (by linarith)).mono fun n hn ↦
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hn
    have hAll := (eventually_all_finite (finite_univ : (univ : Set (Fin (stage + 1))).Finite)).2
      (fun j _ ↦ hEach j)
    filter_upwards [hAll, hPos] with n hn hnPos
    have hSmall : μ n (⋃ j : Fin (stage + 1), B stage j n) < μ n (A n) := by
      calc
        μ n (⋃ j : Fin (stage + 1), B stage j n)
          ≤ ∑ j : Fin (stage + 1), μ n (B stage j n) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _j : Fin (stage + 1), ENNReal.ofReal θ * μ n (A n) :=
          Finset.sum_le_sum fun j _ ↦ hn j (mem_univ j)
        _ = ENNReal.ofReal (1 / 2 : ℝ) * μ n (A n) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 2
          dsimp [θ]
          push_cast
          have h : (stage : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        _ < μ n (A n) := by
          conv_rhs => rw [← one_mul (μ n (A n))]
          exact (ENNReal.mul_lt_mul_right (ne_of_gt hnPos) (measure_ne_top (μ n) _)).mpr
            (by norm_num [ENNReal.ofReal_lt_one])
    apply Classical.byContradiction
    intro h
    push_neg at h
    apply (not_le_of_gt hSmall)
    apply measure_mono
    intro x hx
    obtain ⟨j, hj, hjx⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩, hjx⟩
  have hChoose (stage N : ℕ) : ∃ n ≥ N, ∃ ω ∈ A n,
      ∀ test ≤ stage, ω ∉ B stage test n := by
    obtain ⟨n, hn⟩ := ((he stage).and (eventually_ge_atTop N)).exists
    exact ⟨n, hn.2, hn.1⟩
  choose next hNext w hw hwB using hChoose
  let state : ℕ → ℕ := Nat.rec 0 (fun stage prev ↦ next stage prev + 1)
  let ρ := fun stage ↦ next stage (state stage)
  refine ⟨ρ, fun stage ↦ w stage (state stage), strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro stage
    have h := hNext (stage + 1) (state (stage + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) h
  · exact fun stage ↦ ⟨hw stage (state stage), hwB stage (state stage)⟩

/-- Riesz realization of the limiting linear functional and of its
quadratic cost, including the case that it is defined on a closed
subspace of the full space of tests. -/
theorem represented_profile_cost {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : H →ₗ[ℝ] ℝ) {P v : ℝ} (hP : 0 ≤ P) (hv : 0 ≤ v)
    (hBound : ∀ x, ‖F x‖ ≤ Real.sqrt (2 * P * v) * ‖x‖) :
    ∃ h : H, ‖h‖ ^ 2 ≤ 2 * P * v ∧ ∀ x, ⟪h, x⟫_ℝ = F x := by
  let G := F.mkContinuous (Real.sqrt (2 * P * v)) hBound
  let h := (InnerProductSpace.toDual ℝ H).symm G
  have hNorm : ‖h‖ ≤ Real.sqrt (2 * P * v) := by
    rw [show ‖h‖ = ‖G‖ from (InnerProductSpace.toDual ℝ H).symm.norm_map G]
    exact F.mkContinuous_norm_le (Real.sqrt_nonneg _) hBound
  refine ⟨h, ?_, fun x ↦ InnerProductSpace.toDual_symm_apply⟩
  have hh := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  rwa [Real.sq_sqrt (by positivity)] at hh

end FixedMass
