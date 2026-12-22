import PaperAlignment.CommonPhiBornLayer

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiBornSeriesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "f₀" => Mass.unitVector


open Outer

open Trajectory.FirstContact.Born
variable {i : Cutoff} {Q : KineticMatrix} {g T r p : ℝ} (hQ : matrixCube Q (1/8))
local notation "V₀" => bornTrial φ (Seed.copy W 0) i hQ r g

local instance commonPhiBornSeriesTop : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

def responseSeries (i : Cutoff) (hQ : matrixCube Q (1/8)) (r g : ℝ) (j : ℕ) (y : ℕ → Ω) :=
  ∑ l ∈ Finset.range j, h.responseLayer i hQ r g l y

theorem series_control (hr : 0 < r) (hi : i.ε * φ.radius < 1 / 2)
    (hu : amplitudeSq i r g ≤ 1) (hp : 0 ≤ p) (hj : j ≤ a.grid.k)
    (hf : ∀ l < j, ∀ x, (P₀).real (h.fires l x) ≤ p^2) :
    Measurable (h.responseSeries i hQ r g j) ∧
    Stay.Second (P₀) (h.responseSeries i hQ r g j)
      ((j:ℝ)^2*((r*(q.setup.M/a.startTime))^2*((2+6*Outer.energyPrice φ)*p))) := by
  have hh (l) (hl : l < j) :=
    h.layer_control hQ hr hi hu hp (hl.trans_le hj) (hf l hl)
  exact ⟨Finset.measurable_sum _ fun l hl => (hh l (Finset.mem_range.mp hl)).1,
    second_sum (k:=j) (X:=h.responseLayer i hQ r g) (fun l hl => (hh l hl).1)
      (fun l hl => (hh l hl).2)⟩

theorem series_eq (j : ℕ) (y : ℕ → Ω) :
    h.responseSeries i hQ r g j y =
      (r:ℂ) • (h.phase j (restore W y) - h.phase 0 (restore W y)) (V₀ y) := by
  unfold responseSeries
  induction j with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ,ih,h.evolve,
      add_sub_right_comm,ContinuousLinearMap.add_apply,smul_add]
    rfl

end PhiPlane
end Critical.Shield.Prescribed
