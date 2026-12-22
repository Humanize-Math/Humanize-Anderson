import Critical.AnnulusPowerLayerBound

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}

variable {E : ℕ → UnitTorus → ℝ}
theorem sixteen_finset (he : ∀ i, Continuous (E i)) (s : Finset ℕ) :
    sixteen (fun x => ∑ i ∈ s, E i x) ≤ ∑ i ∈ s, sixteen (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [sixteen]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (sixteen_add (he _) (continuous_finset_sum _ (fun i _ => he i))).trans
      (add_le_add le_rfl ih)

theorem sixteen_range (he : ∀ i, Continuous (E i)) (hij : i ≤ j) (hk : j-i ≤ k)
    (hu : ∀ l ∈ Finset.Ico i (j+1), sixteen (E l)^16 ≤ C) :
    sixteen (fun x => ∑ l ∈ Finset.Ico i (j+1), E l x)^16 ≤ ((k:ℝ)+1)^16*C := by
  have hn : (Finset.Ico i (j+1)).Nonempty :=
    ⟨i,Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hij⟩⟩
  obtain ⟨l,hl,hm⟩ := Finset.exists_max_image (Finset.Ico i (j+1)) (fun l => sixteen (E l)) hn
  have hc : ((Finset.Ico i (j+1)).card:ℝ) ≤ k+1 := by
    rw [Nat.card_Ico]
    exact_mod_cast (show j+1-i ≤ k+1 by omega)
  have he' := (sixteen_finset he (Finset.Ico i (j+1))).trans (Finset.sum_le_card_nsmul _ _ _ hm)
  rw [nsmul_eq_mul] at he'
  have hb := he'.trans (mul_le_mul_of_nonneg_right hc (sixteen_nonneg _))
  refine (pow_le_pow_left₀ (sixteen_nonneg _) hb 16).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hu _ hl) (by positivity)

theorem allowance16_mono {w d x y : ℝ} (h : x ≤ y) :
    allowance16 w d x ≤ allowance16 w d y :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity))

theorem allowance16_nn {w d x : ℝ} (h : 0 ≤ x) : 0 ≤ allowance16 w d x := by
  unfold allowance16
  positivity

end Critical.Shield.Spatial.Quartic
