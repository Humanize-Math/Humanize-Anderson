import Critical.AnnulusPowerWatch
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highStableFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)

theorem Mass16.limit {u : UV} {U : ℕ → UV} (h : Tendsto U atTop (𝓝 u))
    {D : ℝ} (hD : 0 ≤ D) (hh : ∀ n, Mass16 (U n) D) : Mass16 u D := by
  obtain ⟨p,_,hp⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  let b := fun n x => ENNReal.ofReal (‖U (p n) x‖^16)
  have he : (∫⁻ x, ENNReal.ofReal (‖u x‖^16) ∂ν) ≤ ENNReal.ofReal D := by
    have hs : ∀ n, Measurable (b n) := by intro n;exact ((Lp.stronglyMeasurable _).norm.pow 16).measurable.ennreal_ofReal
    refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le hs).trans ?_)
    · filter_upwards [hp] with x he
      exact (ENNReal.tendsto_ofReal (he.norm.pow 16)).liminf_eq.ge
    refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall ?_))
    intro n
    unfold b
    rw [← ofReal_integral_eq_lintegral_ofReal (hh (p n)).1
      (Eventually.of_forall fun _ => by simp)]
    exact ENNReal.ofReal_le_ofReal (hh (p n)).2
  have hn : (0 : UnitTorus → ℝ) ≤ᵐ[ν] (fun x => ‖u x‖^16) :=
    Eventually.of_forall fun _ => by simp
  have hi : Integrable (fun x => ‖u x‖^16) ν :=
    ⟨((Lp.stronglyMeasurable u).norm.pow 16).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hD).mp he⟩

end Critical.Shield.Spatial.Quartic
