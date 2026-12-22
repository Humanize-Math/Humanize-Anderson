import Critical.TransitArcGreenStable
import Critical.AnnulusEvenSums
import FixedMass.QuadraticTightnessTerminalCumulants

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

def localCut (f : RealTorusL2) (hD : MeasurableSet D) : RealTorusL2 :=
  ((Lp.memLp f).indicator hD).toLp _

theorem localCut_ae (f : RealTorusL2) (hD : MeasurableSet D) :
    localCut f hD =ᵐ[(volume : Measure UnitTorus)] D.indicator f :=
  MemLp.coeFn_toLp _

theorem cut_support (f : RealTorusL2) (hD : MeasurableSet D) :
    ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ Dᶜ → (f - localCut f hD) z = 0 := by
  filter_upwards [Lp.coeFn_sub f (localCut f hD),localCut_ae f hD] with z hz ht hu
  rw [hz,Pi.sub_apply,ht,Set.indicator_of_mem (by simpa using hu : z ∈ D),sub_self]

theorem cut_agree (k : ℕ) (f : RealTorusL2) (hD : MeasurableSet D) :
    ∀ᵐ z ∂Twin.law ν₀ (rawInfo W Dᶜ).le,
      (Seed.copy W k).evaluate f z.1 - (Seed.copy W k).evaluate f z.2 =
      (Seed.copy W k).evaluate (localCut f hD) z.1 - (Seed.copy W k).evaluate (localCut f hD) z.2 := by
  have he := (Seed.copy W k).ae_evaluate_sub f (localCut f hD)
  have ht := Twin.same ν₀ (rawInfo W Dᶜ).le (raw_test_measurable W k (cut_support f hD))
  filter_upwards [ht,(Twin.first ν₀ (rawInfo W Dᶜ).le).quasiMeasurePreserving.ae he,
    (Twin.second ν₀ (rawInfo W Dᶜ).le).quasiMeasurePreserving.ae he] with z hz h₁ h₂
  have h := h₁.trans (hz.trans h₂.symm)
  linarith only [h]

theorem cut_bound (k : ℕ) (f : RealTorusL2) (hD : MeasurableSet D) (hn : 0 < n) :
    Bound (Twin.law ν₀ (rawInfo W Dᶜ).le) (2*n)
      (fun z => (Seed.copy W k).evaluate f z.1 - (Seed.copy W k).evaluate f z.2)
      (2*Real.sqrt (2*n)*‖localCut f hD‖) := by
  have hh : 2*n ≠ 0 := by omega
  have hB : Bound ν₀ (2*n) ((Seed.copy W k).evaluate (localCut f hD))
      (Real.sqrt (2*n)*‖localCut f hD‖) := by
    refine Bound.of_moment hh (by positivity)
      ((Seed.copy W k).measurable_evaluate _).aestronglyMeasurable ?_ ?_
    · simpa only [Real.norm_eq_abs] using (Seed.copy W k).integrable_even_abs (localCut f hD) n
    · simpa only [Real.norm_eq_abs] using whiteNoise_terminal_even_abs_moment_le (Seed.copy W k) (localCut f hD) n
  have hx := (hB.lift _ (Twin.first ν₀ (rawInfo W Dᶜ).le)).sub
    (hB.lift _ (Twin.second ν₀ (rawInfo W Dᶜ).le)) hh
  have he : (fun z => (Seed.copy W k).evaluate f z.1 - (Seed.copy W k).evaluate f z.2)
      =ᵐ[Twin.law ν₀ (rawInfo W Dᶜ).le] (fun z => (Seed.copy W k).evaluate (localCut f hD) z.1 -
        (Seed.copy W k).evaluate (localCut f hD) z.2) := cut_agree W k f hD
  exact ⟨by positivity, hx.measured.congr he.symm, (eLpNorm_congr_ae he).le.trans
    (hx.upper.trans_eq (congrArg ENNReal.ofReal (by ring)))⟩

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
