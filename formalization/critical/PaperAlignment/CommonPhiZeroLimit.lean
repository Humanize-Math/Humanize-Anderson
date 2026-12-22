import PaperAlignment.CommonPhiZeroVariation
import PaperAlignment.CommonPhiZeroPhysical

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiZeroLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [Nonempty Ω]
def SpectralAt (k : ℕ) (D J : ℝ) (f : RareWeakPDETest) (u p : ℕ) (η : ℝ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n, u+1 ≤ j →
    let b := j-(u+1)
    let hb := (Nat.sub_le j (u+1)).trans_lt hj
    let S := restore W ⁻¹' h.safe b
    (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      h.SpectralBounds hb (h.testLift j i f) p (J*‖f.asLp‖^2) η


end PhiPlane

namespace Delayed
variable [Nonempty Ω] {A x₀ Cₘ J : ℝ} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}

/-- The absolute zero Fourier coefficient of the physical mean is no
longer a hypothesis. The bound is supplied by the cap on both faces. -/
def SpectralLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ)
    (l : Direct.List) (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ r : ℕ, ∀ η : ℝ, 0 < η → ∃ᶠ u in atTop,
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).SpectralAt (terminalFace a)
            (expense m' (sourceExponent m')) J (l.probe r) u n η


theorem SpectralLimit.lift (hA : 0 ≤ A)
    (h : SpectralLimit W φ m A x₀ Cₘ J l hB d₀) :
    LiftLimit W φ m A x₀ Cₘ J l hB d₀ := by
  intro r η hη
  refine (h r _ (half_pos hη)).mono fun u hu => ?_
  filter_upwards [hu] with b hb
  filter_upwards [hb] with B hB'
  have ht := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (48*A*‖(l.probe r).asLp‖^2 / (η/2)))
  filter_upwards [hB',ht] with n hn hn'
  intro a i c Gₐ M' hsite p j hj hj' e hu'
  let d := p.interior.phiPlane p.lower p.upper p.matrix
  let k := j-(u+1)
  have hk : k < a.grid.k := (Nat.sub_le _ _).trans_lt hj'
  intro k' hk' S hs
  have he := hn a i c Gₐ M' hsite p j hj hj' e hu' hs
  refine d.raw_spectral hk hη.le ?_ he
  let v := d.testLift j e (l.probe r)
  have hv : ‖v‖ ≤ ‖(l.probe r).asLp‖ :=
    (d.testWindow j e (Classical.arbitrary (Space Ω))).lift_norm _
  refine (p.physical_drift hsite hA ((Nat.sub_le j (u+1)).trans_lt hj) hk v).trans
    (add_le_add_left ?_ _)
  have hp : (0:ℝ) < n := a.pos
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by positivity : 0 ≤ 48*A/n)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm (η/2)]
  exact (div_le_iff₀ (half_pos hη)).mp hn'

end Delayed
end Critical.Shield.Prescribed
