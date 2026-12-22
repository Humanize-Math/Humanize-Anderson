import PaperAlignment.EarlierDirect
import PaperAlignment.EarlierAfford

/-! Every fixed moment of the localized bare response, with exponential accuracy in observation units. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



variable {x : UnitTorus} {z z' : ℕ → Ω}
local notation "UV" => UnitTorusL2
local notation "Q₀" => C(UnitTorus,ℝ)
open Shot

local notation "obsR" => Real.exp y
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e


variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {V : Input} {F : ℝ} {a : PT}



variable {γ η U : ℝ}

theorem bare_delta_moment (hn : 0 < n)
    (ht : Bound ν₀ n (h₀).width (A^5/s.startTime))
    (h : ∀ᵐ p ∂twins W (testing U x), p.1 ∈ (h₀).safe (obs) → p.2 ∈ (h₀).safe (obs) →
      d.NearInputs e V x R (J*Real.exp (-(γ*(R/obsR)))) p.1 p.2)
    (hx : dist x a.1 ≤ R/240) (hy : dist x a.2 ≤ R/240)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hS : (obsA).S ≤ A^i*s.startTime) (hJ : 0 ≤ J)
    (hη : η ≤ earlierDecay q/10) (hγ : η ≤ γ) :
    let G := (h₀).safe (obs)
    let L := initialCost β (earlierC q) (q.setup.potential*A^i) J (2*A^(i+5))
    Capped ((twins W (testing U x)).restrict (G ×ˢ G)) n
      (fun p => d.bareEntry e V a p.2 - d.bareEntry e V a p.1)
      (L * shortSize s V * Real.exp (-(η*(R/obsR)))) := by
  intro G L
  have ha := s.pos
  have hb := q.setup.bound
  have hc : 0 < earlierC q := (Room.compact_pulse q).choose_spec.choose_spec.1
  have hT := s.startTime_pos
  let μ := twins W (testing U x)
  let H := (OffBall.rawInfo W (testing U x)).le
  have hh := initialCost_pair (ν:=μ) q.beta hc.le
    (by positivity : 0 ≤ q.setup.potential*A^i) hJ hn ht (Twin.first ν₀ H) (Twin.second ν₀ H)
    (by positivity : 0 ≤ A^i*s.startTime)
  rw [show A^i*s.startTime*(A^5/s.startTime+A^5/s.startTime) = 2*A^(i+5)
    by rw [pow_add];field_simp;ring] at hh
  have hv := shortSize_nn s V
  have h₁ := (hh.scale (shortSize s V)).scale (Real.exp (-(η*(R/obsR))))
  rw [Real.norm_of_nonneg hv,Real.norm_of_nonneg (Real.exp_pos _).le] at h₁
  refine ⟨_,(h₁.mono_measure Measure.restrict_le_self).mono
    (le_of_eq (by unfold L;ring)),?_⟩
  have hm := (h₀).safe_meas e.bound
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (hm.prod hm)] with p hp hg'
  exact (d.bare_delta e (hp hg'.1 hg'.2) hx hy hg hS hJ hη hγ).trans_eq
    (by simp only [smul_eq_mul];ring)

end Board
end Gauge
end Critical.Shield.Method.Vary