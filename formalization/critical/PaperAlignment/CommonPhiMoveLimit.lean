import PaperAlignment.CommonPhiMoveBounds
import Critical.ScoreUniform

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMoveLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Delayed
variable [Nonempty Ω] {A x₀ Cₘ J : ℝ} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}


/-- The diagonal estimates do not depend on a test or a delay. -/
def ModeLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).ModesAt (terminalFace a)
            (expense m' (sourceExponent m')) J η C

def VariationLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ : ℝ)
    (l : Direct.List) (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ r : ℕ, ∀ η : ℝ, 0 < η → ∃ᶠ u in atTop,
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).VariationAt (terminalFace a)
            (expense m' (sourceExponent m')) (l.probe r) u n η



variable [StandardBorelSpace Ω]
theorem ModeLimit.spectral (hJ : 0 ≤ J)
    (h : ModeLimit W φ m A x₀ Cₘ J hB d₀)
    (hV : VariationLimit W φ m A x₀ Cₘ l hB d₀) :
    SpectralLimit W φ m A x₀ Cₘ J l hB d₀ := by
  intro r ε hε
  let f := l.probe r
  let η := ε/(4*(‖f.asLp‖^2+1))
  have hη : 0 < η := by unfold η; positivity
  have he : 2*η*‖f.asLp‖^2 ≤ ε/2 := by
    have hh : η*(4*(‖f.asLp‖^2+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hη]
  obtain ⟨C,hC,hMode⟩ := h η hη
  obtain ⟨M,hM⟩ := PhiPlane.test_period f
  have ht : Tendsto (fun u : ℕ => C*‖f.asLp‖ * (TestingScale.energy f/(1+q.setup.g)^u))
      atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < 1+q.setup.g from lt_add_of_pos_right _ q.setup.ratio)).inv_tendsto_atTop
    simpa only [div_eq_mul_inv,mul_zero] using
      (hh.const_mul (TestingScale.energy f)).const_mul (C*‖f.asLp‖)
  refine ((hV r ε hε).and_eventually (ht.eventually
    (ge_mem_nhds (half_pos hε)))).mono ?_
  rintro u ⟨hu,hu'⟩
  filter_upwards [hMode,hu] with b hb hb'
  filter_upwards [hb,hb'] with B hB' hB''
  filter_upwards [hB',hB'',tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((M:ℝ)/β))] with n hn hn' hN
  intro a i c Gₐ M' hsite p
  refine PhiPlane.modes_spectral _ (Selection.family hB d₀ b m).moving hJ hη hC hM hN
    ?_ (hn a i c Gₐ M' hsite p) (hn' a i c Gₐ M' hsite p)
  exact (add_le_add he hu').trans_eq (add_halves ε)

end Delayed
end Critical.Shield.Prescribed
