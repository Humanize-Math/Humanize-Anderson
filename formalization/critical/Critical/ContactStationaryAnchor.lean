import Critical.ContactStationaryCopies
import Critical.ContactWeight
import Critical.ContactWeightedMean

/-! Fix the first spatial endpoint at zero. The other three or
seven coordinates have ordinary Haar volume. No choice of a
representative of an almost-everywhere density is needed. -/
noncomputable section
namespace Critical.Stay.Source.EndpointKernel
open PAM4D FixedMass MeasureTheory Trajectory.FirstContact.Contact
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance addPair {X : Type*} [MeasurableSpace X] [Add X] [MeasurableAdd X] :
    MeasurableAdd (X × X) :=
  ⟨fun z => (measurable_fst.const_add z.1).prodMk (measurable_snd.const_add z.2),
    fun z => (measurable_fst.add_const z.1).prodMk (measurable_snd.add_const z.2)⟩
local instance : endpointVolume.IsAddLeftInvariant := by
  unfold endpointVolume
  exact Measure.prod.instIsAddLeftInvariant
local instance : (endpointVolume.prod endpointVolume).IsAddLeftInvariant := by
  exact Measure.prod.instIsAddLeftInvariant
set_option maxHeartbeats 370000
local notation "ν" => endpointVolume
local notation "ρ" => (endpointVolume.prod endpointVolume)

theorem anchor_one {f : Edge → ℝ} (hi : Integrable f ν)
    (ht : ∀ z p, f (move z p) = f p) :
    (∫ p, f p ∂ν) = ∫ y, f (0,y) := by
  have he (x : UnitTorus) : (∫ y, f (x,y)) = ∫ y, f (0,y) := by
    rw [← integral_add_left_eq_self (μ := (volume : Measure UnitTorus)) (fun y => f (x,y)) x]
    exact integral_congr_ae (.of_forall fun y => by simpa only [move,add_zero] using ht x (0,y))
  rw [integral_prod _ hi]
  simp_rw [he]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {F : Ω → Edge → ℂ}
  (h : StationaryField Q F) (hr : Regular ν Q F)

def pairPrice (Q : ProbabilityMeasure Ω) (F : Ω → Edge → ℂ) :=
  ∫ y : UnitTorus, ∫ p, ‖cov Q F ((0,y),p)‖ ∂ν

def connectedPrice (Q : ProbabilityMeasure Ω) (F : Ω → Edge → ℂ) :=
  ∫ y : UnitTorus, ∫ p, ∫ r, ‖truncated Q F (((0,y),p),r)‖ ∂ρ ∂ν

include h hr

theorem StationaryField.pair :
    (∫ p, ‖cov Q F p‖ ∂ρ) = pairPrice Q F := by
  have hi : Integrable (cov Q F) ρ := hr.covariance.integral_prod_right
  rw [integral_prod _ hi.norm]
  apply anchor_one hi.norm.integral_prod_left
  intro z p
  change (∫ q, ‖cov Q F (move z p,q)‖ ∂ν) = ∫ q, ‖cov Q F (p,q)‖ ∂ν
  rw [← integral_add_left_eq_self (μ := ν) (fun q => ‖cov Q F (move z p,q)‖) (z,z)]
  exact integral_congr_ae (.of_forall fun q => congrArg norm (h.covariance z (p,q)))

theorem StationaryField.fourth :
    (∫ p, ‖truncated Q F p‖ ∂(ρ).prod ρ) = connectedPrice Q F := by
  have hi : Integrable (truncated Q F) ((ρ).prod ρ) :=
    ((hr.raw.integral_prod_right.sub hr.own.integral_prod_right).sub
      hr.first.integral_prod_right).sub hr.second.integral_prod_right
  let G (p : Two) := ∫ r, ‖truncated Q F (p,r)‖ ∂ρ
  have he (z : UnitTorus) (p : Two) : G (moveTwo z p) = G p := by
    unfold G
    rw [← integral_add_left_eq_self (μ := ρ) (fun r => ‖truncated Q F (moveTwo z p,r)‖)
      ((z,z),(z,z))]
    exact integral_congr_ae (.of_forall fun r => congrArg norm (h.connected z (p,r)))
  rw [integral_prod _ hi.norm]
  have hj : Integrable G ρ := hi.norm.integral_prod_left
  change (∫ p, G p ∂ρ) = _
  rw [integral_prod _ hj]
  apply anchor_one hj.integral_prod_left
  intro z p
  change (∫ q, G (move z p,q) ∂ν) = ∫ q, G (p,q) ∂ν
  rw [← integral_add_left_eq_self (μ := ν) (fun q => G (move z p,q)) (z,z)]
  exact integral_congr_ae (.of_forall fun q => he z (p,q))

end Critical.Stay.Source.EndpointKernel
