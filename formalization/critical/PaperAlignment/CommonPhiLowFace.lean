import PaperAlignment.CommonPhiLowIntegral
import PaperAlignment.CommonPhiMicroBound

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLowFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel)
variable {κ C η : ℝ}


open Micro
local notation "c₀" => cutoffGreenSymbol (a.grid.t (j+1)) 1

def lowCost (q : Plan β) := (2/(10*q.setup.δ)+2/q.setup.g)*(2+q.setup.g)

theorem lowCost_nonneg (q : Plan β) : 0 ≤ lowCost q := by
  have hd := q.setup.pos
  have hg := q.setup.ratio
  unfold lowCost
  positivity

theorem drift_cap {i : ℕ} (hi : i ≤ a.grid.k) (u : a.grid.arc i)
    {t D : ℝ} (ht : time (-u.val) = t) (ha : |h.capValue hi u| ≤ D) :
    |t*driftRate t (h.faceMean hi u)| ≤ D := by
  have hp := (time_pos _).trans_eq ht
  have he := h.cap_free_bound hi u ht ha
  rw [driftRate,←mul_div_assoc,abs_div,abs_of_nonneg (sq_nonneg (cutoffGreenSymbol t 1)),
    div_le_iff₀ (sq_pos_of_pos (cutoffGreenSymbol_pos hp zero_lt_one)),mul_comm D]
  exact he

theorem low_face (hf : j+1 < a.grid.k)
    (hu : |h.capValue hj.le (arcEnd a j)| ≤ D)
    (hv : |h.capValue hj.le (arcStart a j)| ≤ D) :
    Integrable (fun y => smoothed (α₀) (τ) (h.inverseAt hj y)) (P₀) ∧
    (∫ y, smoothed (α₀) (τ) (h.inverseAt hj y) ∂(P₀)) ≤ lowCost q*D := by
  let Y := h.faceValue hj.le (arcEnd a j)
  let Z := h.faceValue hj.le (arcStart a j)
  have he : h.inverseAt hj = Y.resolved := h.inverseAt_eq hj
  rw [he,lowCost,mul_assoc (2/(δ₀)+2/q.setup.g)]
  have hs : time (-(arcStart a j).val) = a.grid.t j := by
    change time (-a.grid.logPoint j) = _
    rw [a.grid.logPoint_time,min_eq_left hj.le]
  have ht : time (-(arcEnd a j).val) = (τ) := end_time hj
  have hd : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  refine low_mean (h.face_integrable hj.le (arcEnd a j)) (h.face_integrable hj.le (arcStart a j))
    (a.grid.full j hf) q.setup.ratio hd ?_ (h.drift_cap hj.le (arcEnd a j) ht hu)
      (h.drift_cap hj.le (arcStart a j) hs hv)
  intro y
  obtain ⟨hG,hh⟩ := h.allowed.phiSymbol hₐ j
  have hg : (1+q.setup.g)*time (-(arcStart a j).val) = time (-(arcEnd a j).val) := by
    rw [hs,ht,a.grid.full j hf]
  have hh' := low_arc Y y hG hh Z rfl q.setup.ratio hg
  rw [ht,hs] at hh'
  exact hh'

end PhiPlane
end Critical.Shield.Prescribed
