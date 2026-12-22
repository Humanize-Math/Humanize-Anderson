import Critical.AnnulusEvenCap
import Critical.AnnulusRawPrice

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory
variable {Ω G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup G]
  {μ : Measure Ω} {F : Ω → G} {X : ℝ}

theorem Capped.of_power_four (hi : Integrable (fun z => ‖F z‖^4) μ)
    (hh : (∫ z, ‖F z‖^4 ∂μ) ≤ Real.exp (2*X)) :
    Capped μ 4 F (Real.exp (X/2)) := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable
    (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)
  have he : (fun z => ‖F z‖) = fun z => Real.sqrt (Real.sqrt (‖F z‖^4)) := by
    funext z
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  refine ⟨fun z => ‖F z‖, Bound.of_moment (by decide) (Real.exp_pos _).le ?_ ?_ ?_,
    .of_forall fun _ => le_rfl⟩
  · rw [he]
    exact hm
  · simpa only [norm_norm] using hi
  simp only [norm_norm]
  rw [←Real.exp_nat_mul]
  exact hh.trans_eq (by push_cast;congr 1;ring)

end Critical.Tangent.Even

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcJetResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance arcJetResponseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcJetResponseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local




namespace RawMotion

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

theorem response_caps (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} {j : ℕ}
      (h : s.Room (-A,x,0)) {Γ I : Type} [MeasurableSpace Γ] (d : h.RawMotion j Γ I),
        ∀ l ≤ s.grid.k, Even.Capped ν₀ 4 (d.response l) (Real.exp (crudePrice m*A/2)) := by
  filter_upwards [fourth W φ m B,eventually_ge_atTop (4*φ.radius)] with A hv ha s x j h Γ I _ d l hl
  have he : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,ha,Real.add_one_le_exp A]
  obtain ⟨hi,hb⟩ := hv h he d l hl
  rw [mul_assoc] at hb
  exact Even.Capped.of_power_four hi hb

end RawMotion
end Room
end Gauge
end Critical.Shield.Method.Vary
