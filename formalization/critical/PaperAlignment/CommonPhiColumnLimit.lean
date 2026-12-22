import PaperAlignment.CommonPhiColumnTail
import PaperAlignment.CommonPhiDelayedStrip

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiColumnLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Match Lifts
open Alarm Method
open scoped ScoreNoise ContinuousMap ENNReal
open Tangent.Cylindrical
set_option synthInstance.maxHeartbeats 150000
local instance commonPhiColumnLimitRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiColumnLimitRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Delayed
variable {A x₀ Cₘ J α : ℝ} {M : ℕ} {ha : 0 < α} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}
open PhiPlane (delayTolerance factor)

/-- For each fixed entry of the test list there are arbitrarily early
layers where both means have the required upper bounds and both centered
errors are small in order n. The applied vector is the raw lift of the
fixed test. There is no auxiliary smoothing parameter. -/
def LiftLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ)
    (l : Direct.List) (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ r : ℕ, ∀ η : ℝ, 0 < η → ∃ᶠ u in atTop,
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).LiftAt (terminalFace a)
            (expense m' (sourceExponent m')) J (l.probe r) u n η

omit [StandardBorelSpace Ω] in
theorem LiftLimit.observations (hJ : 1 ≤ J) (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (h : LiftLimit W φ m A x₀ Cₘ J l hB d₀) :
    Observations W φ m A x₀ Cₘ J ha l hB d₀ := by
  intro r d
  have hf := PhiPlane.factor_nonneg hJ hδ
  let D := expense m (sourceExponent m)
  have hp := half_pos (PhiPlane.delayTolerance_pos D hf d)
  obtain ⟨M,hM⟩ := PhiPlane.test_period (l.probe r)
  have he := (PhiPlane.removeError_zero q α (l.probe r)).eventually (ge_mem_nhds hp)
  obtain ⟨u,ht,hu,hε⟩ := ((h r _ hp).and_eventually
    ((eventually_ge_atTop d).and he)).exists
  refine ⟨{u},Finset.singleton_nonempty _,?_,?_⟩
  · intro j hj
    exact (Finset.mem_singleton.mp hj).symm ▸ hu
  filter_upwards [ht] with b hb
  filter_upwards [hb] with B hB'
  filter_upwards [hB',eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((M:ℝ)/β))] with n hn hn' hN
  intro a i c Gₐ M' hsite p
  refine PhiPlane.lift_delay _ hn' rfl hu ?_ hM hN ?_ ?_
  · exact hf
  · exact hε
  · exact hn a i c Gₐ M' hsite p

end Delayed
end Critical.Shield.Prescribed
