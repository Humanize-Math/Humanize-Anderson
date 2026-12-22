import PaperAlignment.PowerMicroNet

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Micro
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
open Alarm.OffBall Tangent.Even Tangent.Even.Pieces

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
   {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
   {ε ρ : ℝ} {D : Set UnitTorus} {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def restrictedTest (φ : UnitTorusMollifier) (hε : 0 < ε) (y : UnitTorus) (ρ : ℝ)
    (x : UnitTorus) : RealTorusL2 :=
  localCut (φ.test hε x)
    (show MeasurableSet (Metric.closedBall y ρ) from Metric.isClosed_closedBall.measurableSet)

theorem cut_limits (φ : UnitTorusMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε ρ : ℝ} (hε : 0 < ε), ε ≤ 1 → 0 < ρ → ∀ y : UnitTorus,
      let S := C/ε^2*(ρ/ε)^2
      let g := restrictedTest φ hε y ρ
      (∀ x, ‖g x‖ ≤ S) ∧ (∀ x z, ‖g x - g z‖ ≤ S/(3*ε) * dist x z) := by
  obtain ⟨K,hK,hlip⟩ := test_lipschitz φ
  have hb := mollifierCap_nn φ
  let C := 16 * (mollifierCap φ + 3*K)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro ε ρ hε hu hρ y S g
  constructor
  · intro x
    refine (cut_norm (φ.test hε x) (div_nonneg hb (by positivity)) (test_cap φ hε hu x) y hρ).trans ?_
    unfold S C
    calc
      _ = 16 * mollifierCap φ/ε^2*(ρ/ε)^2 := by field_simp; ring
      _ ≤ _ := by gcongr; linarith
  intro x z
  unfold g restrictedTest
  rw [cut_subtract]
  refine (cut_norm (φ.test hε x - φ.test hε z)
    (by positivity : 0 ≤ K/ε^5 * dist x z) (hlip hε hu x z) y hρ).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  unfold S C
  calc
    _ = 16*(3*K)/ε^2*(ρ/ε)^2/(3*ε) := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

theorem cut_version_tail (φ : UnitTorusMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε ρ : ℝ} (hε : 0 < ε), ε ≤ 1 → 0 < ρ → ∀ (y : UnitTorus) (k : ℕ),
      ∃ ξ : UnitTorus → (ℕ → Ω) → ℝ, (∀ x, ξ x =ᵐ[ν₀] (Seed.copy W k).evaluate
        (restrictedTest φ hε y ρ x)) ∧ (∀ z, Continuous (fun x => ξ x z)) ∧
        ∀ {u : ℝ}, 1 ≤ u →
          (ν₀) {z | ∃ x, 66 * (C/ε^2*(ρ/ε)^2) * u < |ξ x z|} ≤
            ENNReal.ofReal ((2/ε)^4 * (1026*Real.exp (-(u^2)))) := by
  obtain ⟨C,hC,hh⟩ := cut_limits φ
  refine ⟨C,hC,?_⟩
  intro ε ρ hε hu hρ y k
  obtain ⟨hn,hh'⟩ := hh hε hu hρ y
  obtain ⟨ξ,_,he,hc⟩ := cut_version (Seed.copy W k)
    (by positivity : 0 ≤ C/ε^2*(ρ/ε)^2/(3*ε)) hh'
  exact ⟨ξ,he,hc,fun {u} hu' => cut_sup_tail (u:=u) (Seed.copy W k) he hc hε hu
    (by positivity : 0 < C/ε^2*(ρ/ε)^2) hu' hn hh'⟩

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
