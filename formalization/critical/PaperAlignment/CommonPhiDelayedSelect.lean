import PaperAlignment.CommonPhiDelayedSource

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiDelayedSelectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance commonPhiDelayedSelectRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiDelayedSelectRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Delayed
variable {A x₀ Cₘ J α : ℝ} {M : ℕ} {ha : 0 < α} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}

open PhiPlane (BankCover priceAtDelay energyLimit)

theorem select (hJ : 1 ≤ J) (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (h : Observations W φ m A x₀ Cₘ J ha l hB d₀) :
    ∃ (M : ℕ) (U : ℕ → ℕ → Finset ℕ), (∀ i j u, u ∈ U i j → j ≤ u) ∧
      (∀ i j, (U i j).Nonempty) ∧
      ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
        BankCover q m' J M ha l priceAtDelay U ∧
        ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
          (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
          Site a A x₀ Cₘ i c Gₐ M' →
          ∀ p : AnchorSite a i (center i c M') Gₐ,
            (p.interior.phiPlane p.lower p.upper p.matrix).PhysicalJoint (terminalFace a)
              (expense m' (sourceExponent m')) J M ha l priceAtDelay U := by
  unfold Observations at h
  choose U hne hU hA using h
  have hs : ∀ i, Tendsto (priceAtDelay i) atTop (𝓝 0) :=
    fun _ => tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M,hM⟩ := Selection.Shadow.Frame.bank_fixed (energyLimit q) hB d₀
    (mul_pos (by norm_num) q.setup.pos) q.setup.ratio hJ m.pos.le hδ ha l priceAtDelay U hU hs
  refine ⟨M,U,hU,hne,?_⟩
  filter_upwards [eventually_ge_atTop M,finite_stage hA M] with b hb hh
  refine ⟨hM b hb,?_⟩
  filter_upwards [hh] with B hB'
  filter_upwards [hB'] with n hn
  intro a i c Gₐ M' hsite p
  apply PhiPlane.delayed_joint
  exact fun r hr d hd => hn r hr d hd a i c Gₐ M' hsite p

end Delayed
end Critical.Shield.Prescribed
