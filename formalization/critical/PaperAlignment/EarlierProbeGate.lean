import PaperAlignment.EarlierProbeEstimate
import PaperAlignment.EarlierProbeFee
import PaperAlignment.EarlierRatePair

/-! A one-level estimate for actual inner charges. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierProbeGateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}





variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))




variable {F c ξ U₀ : ℝ} {d}



variable {V V' : Op} {v : Input} {γ η Z E K' : ℝ} {e}

def earlierWeight (s : Gauge W φ m B A) (x : UnitTorus) (R : ℝ) (j : ℕ)
    (Q U : C(UnitTorus,ℝ)) :=
  priceAt s j * earlierPeak x (R/5+Real.sqrt (s.grid.t (j+1))) (U-Q)

theorem earlier_gate_step (p : (h₀).ProbeWindow (obs) x z z' U₀ K' C γ η)
    (g : d.RateGates e x z z' U₀ K F G L c ξ)
    (hj : j < s.grid.firstFace y)
    (hγ : 0 ≤ γ) (hK : 0 ≤ K') (hC : 0 ≤ C)
    (hR : Real.exp y ≤ R) (hU : 8*R ≤ U₀)
    (hη : η ≤ E) (he : Real.exp (-(γ*(R/Real.exp y))) ≤ E)
    (hc : 1/c ≤ E) (hF : Real.exp (-ξ*A) ≤ s.startTime*E)
    (hD : 0 ≤ D) (hp : EarlierOn x (1200*R) (V'-V) D)
    (hS : earlierSlopePrice s j v V V' K' C ≤ Z*s.grid.t (j+1))
    (ha : earlierFormFee s j v V ≤ Z) (hb : earlierFormFee s j v V' ≤ Z) :
    earlierWeight s x R j ((h₀).maskRate j z v V) ((h₀).maskRate j z' v V') ≤
      earlierMultiplier q.setup.M G L C * (Z*E+D) := by
  let t := s.grid.t (j+1)
  have ht := s.grid.pos (j+1)
  have hy := Real.exp_pos y
  have hr := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at hr
  rw [RealAxis.HeatSymbol.time,neg_neg] at hr
  have hw : Real.sqrt t ≤ Real.exp y :=
    Real.sqrt_le_iff.mpr ⟨hy.le, (s.grid.increasing hj e.bound).trans hr⟩
  have hd := g j hj x (by rw [dist_self]; linarith only [hR,hU,hy])
  have hg := zero_le_one.trans hd.cutoff.positive
  have hl := hd.threshold.nonneg
  have hc' := zero_lt_one.trans_le hd.base
  have he' := (Real.exp_pos _).le.trans he
  have h₁ := earlierFormFee_nn s j v V
  have h₂ := earlierFormFee_nn s j v V'
  have h₃ := h₁.trans ha
  have h₄ : (‖V‖+‖V'‖)*(t*C) ≤ earlierSlopePrice s j v V V' K' C := by
    refine le_add_of_nonneg_left ?_
    have hs := s.startTime_pos
    have hu := q.setup.bound
    unfold earlierGraph
    positivity
  have h₅ := (by positivity : 0 ≤ (‖V‖+‖V'‖)*(s.grid.t (j+1)*C)).trans h₄
  have h₆ := hF.trans (mul_le_mul_of_nonneg_right (s.grid.first (j+1) (hj.trans_le e.bound)) he')
  refine le_trans ?_ (earlier_probe_fee q.setup.nonneg hg hl hd.base hC ht h₃ hD h₁ h₂
    (Real.exp_pos _).le h₅ h₆ hc h₄ hS ha hb)
  refine mul_le_mul_of_nonneg_left (earlierPeak_le ?_ ?_) (div_nonneg q.setup.nonneg ht.le)
  · unfold earlierRateFee; positivity
  intro u hu
  have huv : dist u x ≤ U₀/2 := by linarith only [hu,hw,hR,hU,hy]
  rw [ContinuousMap.sub_apply,abs_sub_comm,←Real.norm_eq_abs]
  refine (g j hj u huv).earlier_rate v v V V' (by positivity) (by positivity) ?_
  intro a h₇ l
  exact p.estimate (hj.trans_le e.bound) hj hγ hw hR hU hη he hD hp v
    (by linarith only [dist_triangle a u x,h₇,hu]) l

end Board
end Gauge
end Critical.Shield.Method.Vary