import PaperAlignment.CommonPhiScatterMass
import PaperAlignment.CommonPhiScatterLimit

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiScatterRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "f₀" => Mass.unitVector
variable {k' : Grid 4}

def PointRate (k : ℕ) (D K R : ℝ) (i : Cutoff) : Prop :=
  ∀ b < k, ∀ hb : b < a.grid.k, R*i.ε^2 < a.grid.t (b+1) →
    let S := restore W ⁻¹' h.safe b
    (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      ∀ e ∈ bandSet (α₀) (a.grid.t (b+1)) n i.positive,
        h.responseVariance hb e ≤ K/n

end PhiPlane

namespace Delayed
variable [Nonempty Ω] {A x₀ Cₘ J : ℝ} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}

/-- A sufficient pointwise estimate, stronger than the finite weighted sum. -/
def PointLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ K : ℝ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ c₀ : ℝ, 0 < c₀ →
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).PointRate (terminalFace a)
            (expense m' (sourceExponent m')) K (Real.exp (c₀*Real.sqrt n)) i

omit [Nonempty Ω] in
theorem point_to_variance :
    ∃ C : ℝ, 0 < C ∧ ∀ {K J : ℝ}, 0 ≤ K → C*K ≤ J-1 →
      PointLimit W φ m A x₀ Cₘ K hB d₀ → VarianceLimit W φ m A x₀ Cₘ J hB d₀ := by
  obtain ⟨C,hC,h⟩ := PhiPlane.Micro.band_trace
  refine ⟨C,hC,?_⟩
  intro K J hK hJ hp η hη c₀ hc₀
  filter_upwards [hp c₀ hc₀] with b hb
  filter_upwards [hb] with B hB'
  filter_upwards [hB',eventually_ge_atTop (1:ℕ)] with n hn hn'
  intro a i c Gₐ M' hsite p j hj hj' hu S hs
  have he := hn a i c Gₐ M' hsite p j hj hj' hu hs
  refine (Finset.sum_le_sum (fun e he' =>
    mul_le_mul_of_nonneg_left (he e he') (sq_nonneg _))).trans ?_
  rw [←Finset.sum_mul]
  have hN : 0 < (n:ℝ) := a.pos
  refine (mul_le_mul_of_nonneg_right
    (h (matrixHeat Gₐ p.matrix) (a.grid.pos (j+1)) n hn' i hsite.1.2)
    (div_nonneg hK hN.le)).trans ?_
  rw [mul_assoc,mul_div_cancel₀ _ hN.ne']
  exact hJ.trans (le_add_of_nonneg_right hη.le)

end Delayed
end Critical.Shield.Prescribed
