import Critical.BornEnergy

/-! Fatou's lemma passes a uniform energy bound through strong
pointwise limits. No common operator norm bound is required. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance densityLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
namespace Density
local notation "ν" => (volume : Measure UnitTorus)
variable {W} {D : UnitTorus → Ω → ℝ} {T : Ω → UnitTorusOperator} {B : ℝ}

open scoped ENNReal

theorem second_limit {ξ : Measure Ω} {U : ℕ → Ω → UnitTorusL2}
    {V : Ω → UnitTorusL2} {C : ℕ → ℝ} {D : ℝ} (hi : ∀ n, Stay.Second ξ (U n) (C n))
    (hs : ∀ᵐ x ∂ξ, Tendsto (fun n => U n x) atTop (𝓝 (V x)))
    (hc : Tendsto C atTop (𝓝 D)) : Stay.Second ξ V D := by
  have hd : 0 ≤ D := ge_of_tendsto hc (.of_forall fun n =>
    (integral_nonneg (fun _ => sq_nonneg _)).trans (hi n).bound)
  have ht : ∀ᵐ x ∂ξ, Tendsto (fun n => ‖U n x‖^2) atTop (𝓝 (‖V x‖^2)) :=
    hs.mono fun _ hx => hx.norm.pow 2
  have hm : AEStronglyMeasurable (fun x => ‖V x‖^2) ξ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).integrable.aestronglyMeasurable) ht
  have hu : (∫⁻ x, ENNReal.ofReal (‖V x‖^2) ∂ξ) ≤ ENNReal.ofReal D := by
    have he : (fun x => ENNReal.ofReal (‖V x‖^2)) =ᵐ[ξ]
        (fun x => liminf (fun n => ENNReal.ofReal (‖U n x‖^2)) atTop) :=
      ht.mono fun _ hx => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le' (fun n => (hi n).integrable.aemeasurable.ennreal_ofReal)).trans ?_
    have hlim : Tendsto (fun n => ENNReal.ofReal (C n)) atTop (𝓝 (ENNReal.ofReal D)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc
    refine le_trans ?_ hlim.liminf_eq.le
    refine liminf_le_liminf (.of_forall fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n).integrable (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hi n).bound
  have hz : Integrable (fun x => ‖V x‖^2) ξ :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr
      (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hz,(ENNReal.ofReal_le_ofReal_iff hd).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hz (.of_forall fun _ => sq_nonneg _)]
  exact hu


end Density
end Critical.Trajectory.FirstContact.Outer
