import PaperAlignment.CommonPhiMicroRate
import PaperAlignment.CommonPhiMicroMesh
import PaperAlignment.CommonPhiConeLimit

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def RadiusSecondAt (k : ℕ) (D J η R ε : ℝ) : Prop :=
  ∀ b < k, ∀ hb : b < a.grid.k, R*ε^2 < a.grid.t (b+1) →
    let S := restore W ⁻¹' h.safe b
    (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      (channel 0 0 (h.faceSecond hb)).re / (a.grid.t (b+1))^2 ≤ J+η

end PhiPlane

namespace Delayed
variable [Nonempty Ω] {A x₀ Cₘ J : ℝ} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}


/-- Only a second moment beyond a growing number of microscopic
lengths is needed. The threshold may depend on the bank, clipping and tolerance. -/
def RadiusSecondLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ η : ℝ, 0 < η → 
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).RadiusSecondAt (terminalFace a)
            (expense m' (sourceExponent m')) J η R i.ε

theorem RadiusSecondLimit.zero (hA : 0 ≤ A) (hC : 0 ≤ Cₘ) (hJ : 1 ≤ J)
    (h : RadiusSecondLimit W φ m A x₀ Cₘ J hB d₀) :
    ZeroSecondLimit W φ m A x₀ Cₘ J hB d₀ := by
  intro η hη
  obtain ⟨d,hd⟩ := PhiPlane.mesh_growth q
  filter_upwards [h η hη] with b hb
  filter_upwards [hb,eventually_ge_atTop (1:ℝ)] with B hB' hB₀
  obtain ⟨R,hR,hr⟩ := hB'
  have ht := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((R*PhiPlane.meshRatio B)^d*AnchorSite.microPrice q A Cₘ/η))
  filter_upwards [hr,ht] with n hn hn'
  intro a i c Gₐ M' hsite p j hj hj' S hs
  by_cases hu : R*i.ε^2 < a.grid.t (j+1)
  · exact hn a i c Gₐ M' hsite p j hj hj' hu hs
  have he := hd (a:=a) (i:=i) hsite.1.1 hR hj' (not_lt.mp hu)
  refine (p.physical_second hsite hA hB₀ hC hj hj').trans (add_le_add hJ ?_)
  rw [div_le_iff₀ a.pos,mul_comm η]
  exact (mul_le_mul_of_nonneg_right he (AnchorSite.microPrice_nonneg q hA hC)).trans
    ((div_le_iff₀ hη).mp hn')

end Delayed
end Critical.Shield.Prescribed
