import PaperAlignment.CommonPrescribedStrip

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedStripMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

namespace Allowed
open scoped ContinuousMap
local instance commonPrescribedStripMeasSpace : MeasurableSpace C(UnitTorus,ℝ) := borel _
local instance commonPrescribedStripMeasBorel : BorelSpace C(UnitTorus,ℝ) := ⟨rfl⟩
variable (h : Allowed a L x) (hₐ : matrixCube Gₐ (1/8))

theorem strong_pre (j : ℕ) : StronglyMeasurable ((h.strip hₐ).pre j).V := by
  let f := m.rawRule W a.grid (matrixHeat Gₐ hₐ) (⌊n⌋₊:ℝ)
  let d := h.base
  let hn := a.rolling_good.2.1.1
  induction j with
  | zero =>
    exact (Seed.continuous_potential B h.data.i.strength h.data.i.ε (h.data.c-1)).neg.comp_stronglyMeasurable
      (Resampling.field_measurable φ (Seed.copy W 0) h.data.i).stronglyMeasurable
  | succ k ih =>
    let b := ((f.flow a.grid hn d).layer d k).start
    let T := Screen.CutHeat.operator (div_pos (a.grid.pos (k+1)) (sq_pos_of_pos hn))
      (Seed.χ_measurable (a.grid.t (k+1))) (Seed.χ_range (a.grid.t (k+1)))
    let U := Gauge.insertCLM q.setup.M (a.grid.t (k+1)) T
    have he : ((h.strip hₐ).pre (k+1)).V = fun z => b.V z + U (f.m k b z) := by
      funext z
      change _ = b.V z + Screen.correction q.setup.M (a.grid.t (k+1)) T
        (Screen.multiplication (f.m k b z))
      rw [← f.change a.grid hn d k z]
      rfl
    rw [he]
    exact ih.add (U.continuous.comp_stronglyMeasurable (f.meas k b).stronglyMeasurable)

theorem strong_view {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) :
    StronglyMeasurable (h.view hₐ hj hs).resolved :=
  (h.view hₐ hj hs).strong (h.strong_pre hₐ j)

#print axioms strong_view
end Allowed
end Critical.Shield.Prescribed
