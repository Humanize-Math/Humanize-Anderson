import PaperAlignment.PowerMicroBare
import PaperAlignment.PowerMicroQuad
import PaperAlignment.PowerSigmaBase
import PaperAlignment.PowerSigmaSmall

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open Spatial Board.Green
variable [HeatRatio]
theorem scaled_fourth_pair {u v : UV} {D r : ℝ} (hr : 0 < r)
    (hu : MassPower (((r^4:ℝ):ℂ) • u) 4 (D*r^4))
    (hv : MassPower (((r^4:ℝ):ℂ) • v) 4 (D*r^4)) (F : C(UnitTorus, ℂ)) :
    r^6 * ‖⟪u,torusMultiplication F v⟫_ℂ‖ ≤
      Real.sqrt (∫ x, ‖F x‖^2) * Real.sqrt D := by
  have hh := fourth_delta hu hv F
  rw [map_smul,inner_smul_left,inner_smul_right,norm_mul,norm_mul,Complex.norm_conj,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ r^4),
    Real.sqrt_mul' _ (by positivity : 0 ≤ r^4),show r^4 = (r^2)^2 by ring,Real.sqrt_sq (by positivity)] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [hh]

theorem scaled_fourth (b : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) {D r : ℝ}
    (ht : b.S = r^2) (hu : b.S ≤ 1) (hd : 1 ≤ D)
    (hh : PowerArc16 b z D ratioConst) :
    MassPower (((r^4:ℝ):ℂ) • (b.G z (ratioSource b x))) 4 (((ratioConst/β)^2+1)*D*r^4) := by
  have hh' := contact_output ht hd hh (ratio_particle_bound b hu x) 4 (by decide) (by decide)
  rw [map_smul,ht,← pow_mul,mul_right_comm _ (r^4) D] at hh'
  exact hh'

variable (h : s.Room w)
theorem micro_response (hk : k ≤ s.grid.k) (ht : t ∈ s.grid.arc k) (z z' : ℕ → Ω)
    (hs : s.potentialAt k w z - s.potentialAt k w z' =
      s.potentialAt 0 w z - s.potentialAt 0 w z') (p : UnitTorus × UnitTorus)
    (hu : t ≤ 0) {D : ℝ} (hd : 1 ≤ D)
    (h₁ : PowerArc16 (h.contact hk ht) z D ratioConst)
    (h₂ : PowerArc16 (h.contact hk ht) z' D ratioConst) :
    let b := h.contact hk ht
    let r := Real.exp t
    entrySizeRatio b p r z ≤ entrySizeRatio b p r z' +
      Real.sqrt (scaledDiff W φ 0 h.data.i.ε B h.data.i.strength (z,z')) *
        Real.sqrt (((ratioConst/β)^2+1)*D) := by
  intro b r
  have he : b.S = r^2 := h.true_arc_time hk ht
  have htop : b.S ≤ 1 := he.le.trans (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hu))
  have hr : 0 < r := Real.exp_pos _
  apply entry_differenceRatio b p hr
  rw [le_div_iff₀' (by positivity),h.micro_cross hk ht z z' hs]
  exact scaled_fourth_pair hr (scaled_fourth b z' p.1 he htop hd h₂)
    (scaled_fourth b z p.2 he htop hd h₁) (h.bareCut z - h.bareCut z')

end Critical.Shield.Method.Vary.Gauge.Room
end
