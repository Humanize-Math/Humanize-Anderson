import PaperAlignment.EarlierRate
import PaperAlignment.EarlierActive
import PaperAlignment.EarlierFirstActive

/-! The exact finite cost of all relevant pre-change tests on two samples. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierRateTermsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def RateGates (x : UnitTorus) (z z' : ℕ → Ω) (R K F G L c ξ : ℝ) :=
  ∀ j, ∀ hj : j < s.grid.firstFace y, ∀ u : UnitTorus, dist u x ≤ R/2 →
    d.room.self_of_nhds.SensorPair (hj.trans_le e.bound) z z' u K A F
      (Real.exp (-ξ*A)) G L c

def RateRows (x : UnitTorus) (z z' : ℕ → Ω) (R : ℝ) (I : Finset ℕ)
    (v : Input) (T U : ℕ → Op) (P Q : ℕ → ℝ) :=
  ∀ j ∈ I, ∀ hj : j < s.grid.firstFace y, ∀ u : UnitTorus, dist u x ≤ R/5 + Real.sqrt (s.grid.t (j+1)) →
    ∀ a : UnitTorus, dist a u ≤ Real.sqrt (s.grid.t (j+1)) → ∀ l,
    let f := (m.probes (Real.sqrt (s.grid.t (j+1)))).p l a
    let V := (h₀).earlierRow (hj.trans_le e.bound) z v (T j) f
    let W := (h₀).earlierRow (hj.trans_le e.bound) z' v (U j) f
    |V-W| ≤ P j ∧ |W| ≤ Q j

def rateAmount (s : Gauge W φ m B A) (I : Finset ℕ) (v : Input) (T U : ℕ → Op)
    (P Q : ℕ → ℝ) (G L c ξ : ℝ) :=
  ∑ j ∈ I, priceAt s j * earlierRateFee G L c (P j) (Q j)
    (earlierFormFee s j v (T j)) (earlierFormFee s j v (U j)) (Real.exp (-ξ*A))

variable {d e} {F c ξ U₀ : ℝ}
theorem earlier_charge_terms {e : s.Shot y}
    (h : d.RateGates e x z z' U₀ K F G L c ξ)
    (hU : 4*Real.exp y ≤ U₀) (hR : R ≤ U₀)
    (hi : ∀ j ∈ I, j < s.grid.firstFace y) (v : Input) (T U : ℕ → Op)
    (P Q : ℕ → ℝ) (hP : ∀ j, 0 ≤ P j) (hQ : ∀ j, 0 ≤ Q j)
    (ht : d.RateRows e x z z' R I v T U P Q) :
    innerCharge s x R I (fun j => (h₀).maskRate j z v (T j)) (fun j => (h₀).maskRate j z' v (U j)) ≤
      rateAmount s I v T U P Q G L c ξ := by
  refine Finset.sum_le_sum ?_
  intro j hj
  have ha := hi j hj
  have hb := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at hb
  rw [RealAxis.HeatSymbol.time,neg_neg] at hb
  have hw : Real.sqrt (s.grid.t (j+1)) ≤ Real.exp y :=
    Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, (s.grid.increasing ha e.bound).trans hb⟩
  have hp := h j ha x (by rw [dist_self]; linarith only [hU,Real.exp_pos y])
  have hg := zero_le_one.trans hp.cutoff.positive
  have hl := hp.threshold.nonneg
  have hc := zero_lt_one.trans_le hp.base
  refine mul_le_mul_of_nonneg_left (earlierPeak_le ?_ ?_) (div_nonneg q.setup.nonneg (s.grid.pos _).le)
  · have h₁ := hP j
    have h₂ := hQ j
    have h₃ := earlierFormFee_nn s j v (T j)
    have h₄ := earlierFormFee_nn s j v (U j)
    unfold earlierRateFee
    positivity
  intro u hu
  have hv : dist u x ≤ U₀/2 := by linarith only [hu,hw,hR,hU,Real.exp_pos y]
  rw [ContinuousMap.sub_apply,abs_sub_comm,←Real.norm_eq_abs]
  exact (h j ha u hv).earlier_rate v v (T j) (U j) (hP j) (hQ j) (ht j hj ha u hu)

end Board
end Gauge
end Critical.Shield.Method.Vary