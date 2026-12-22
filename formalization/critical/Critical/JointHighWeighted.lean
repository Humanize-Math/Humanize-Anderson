import Critical.JointHighEnvelope
import Critical.AlarmTestingClock

/-! Only the countable family of weighted compact probes has to be
estimated. This uses the nonlinear approximation from FixedMass. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


def relative (b : Look Ω m) (d : ℕ) := Real.sqrt (b.pastTime d / radiusTime b.x)

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (ω : ℕ → Space Ω) {h : EuclideanRealL2}

theorem lower (j : ℕ) : 1/2*Alarm.shrink q^j ≤ a.radii j := by
  apply Real.le_sqrt_of_sq_le
  rw [depth,mul_pow,← pow_mul,Nat.mul_comm j,pow_mul,shrink_sq,inv_pow,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((by norm_num : ((1:ℝ)/2)^2 ≤ 1/4).trans a.pos.1)
    (inv_nonneg.mpr (pow_nonneg (add_pos zero_lt_one q.setup.ratio).le _))

theorem upper (j : ℕ) : a.radii j ≤ 1 :=
  (a.radii_small j).trans (mul_le_of_le_one_right zero_le_one
    (pow_le_one₀ (shrink_pos q).le (shrink_lt q).le))

theorem heat_pos (j : ℕ) : 0 < 1/8*a.depth j := mul_pos (by norm_num) (a.depth_pos _)

theorem weighted {d : RareWeightedProbeFamily} {G : RareWeightedTestIndex → ℕ → ℝ}
    (hw : Weighted d (a.observed ω) G (fun j n => (v n).relative j))
    (hm : Matches d G a.heat_pos h) :
    ∃ (ρ : ℕ → ℕ) (hρ : StrictMono ρ), (a.sub hρ).Fields (ω ∘ ρ) h := by
  obtain ⟨ρ,T,hρ,hT⟩ := a.observe ω
  have hh := weighted_weak_error ((hw.sub hρ).weak hT)
    a.heat_pos (fun j R Q i k => (hm j R Q i k).comp hρ.tendsto_atTop)
    a.radii_pos a.upper (by norm_num : (0:ℝ) < 1/2) (shrink_pos q) a.lower
    (fun j => (a.ratio j).sqrt.comp hρ.tendsto_atTop)
  refine ⟨ρ,hρ,fun k => ⟨fun j => T j k.asLp,?_,?_⟩⟩
  · intro j g
    simp only [← observed_eq,observed_sub]
    exact hT j k.asLp g
  obtain ⟨A,p,hA,hk⟩ := hh k
  refine ⟨A,p,hA,?_⟩
  intro j g hg hc N hN hgate
  have hb := hk j g hg hc N hN hgate
  dsimp only at hb
  rw [radii_square] at hb ⊢
  exact hb

end Journey
end PointCut.Look
end Critical.Shield.Method
