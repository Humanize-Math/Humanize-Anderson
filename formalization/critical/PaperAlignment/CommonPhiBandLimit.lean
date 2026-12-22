import PaperAlignment.CommonPhiBandPhysical
import PaperAlignment.CommonPhiLowLimit

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiBandLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def BandSecondAt (k : ℕ) (D J η R ε : ℝ) : Prop :=
  ∀ b < k, ∀ hb : b < a.grid.k, R*ε^2 < a.grid.t (b+1) →
    let S := restore W ⁻¹' h.safe b
    (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      (∫ y, bandDefect (α₀) (a.grid.t (b+1)) ε n (h.inverseAt hb y) ∂(P₀)) ≤ J-1+η

end PhiPlane

namespace Delayed
variable [Nonempty Ω] {A x₀ Cₘ J : ℝ} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}


/-- Only the intermediate Fourier band above log(n)/4 in scaled
frequency and below n in squared microscopic frequency remains. -/
def BandSecondLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ J : ℝ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ η : ℝ, 0 < η → 
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).BandSecondAt (terminalFace a)
            (expense m' (sourceExponent m')) J η R i.ε

private theorem two_tails {K D n η : ℝ} (hn : 0 < n) (hη : 0 < η)
    (hu : (K/(η/4))^2 ≤ n) (hv : D/(η/4) ≤ n) :
    Real.sqrt n*(K/n) + D/n ≤ η/2 := by
  have he : K ≤ Real.sqrt n*(η/4) := (div_le_iff₀ (by positivity)).mp
    (Real.le_sqrt_of_sq_le hu)
  have he' := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg n)
  rw [←mul_assoc (Real.sqrt n) (Real.sqrt n),←sq,Real.sq_sqrt hn.le] at he'
  have ha := (div_le_iff₀ (by positivity : 0 < η/4)).mp hv
  rw [←mul_div_assoc,←add_div,div_le_iff₀ hn]
  linarith only [he',ha]

omit [Nonempty Ω] in
theorem BandSecondLimit.high (hA : 0 ≤ A)
    (h : BandSecondLimit W φ m A x₀ Cₘ J hB d₀) :
    HighSecondLimit W φ m A x₀ Cₘ J hB d₀ := by
  intro η hη
  filter_upwards [h _ (half_pos hη)] with b hb
  filter_upwards [hb] with B hB'
  obtain ⟨R,hR,hr⟩ := hB'
  refine ⟨R,hR,?_⟩
  let K := PhiPlane.lowCost q*(48*A)
  let D := PhiPlane.Micro.bandCharge (10*q.setup.δ) (energyPrice q (2+1) B)
  filter_upwards [hr,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((K/(η/4))^2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (D/(η/4)))] with n hn hn' hd
  intro a i c Gₐ M' hsite p j hj hj' hu S hs
  have he := hn a i c Gₐ M' hsite p j hj hj' hu hs
  refine (p.physical_band hsite hj hj' hA).2.trans ?_
  have hε := two_tails a.pos hη hn' hd
  rw [←mul_div_assoc (PhiPlane.lowCost q),add_assoc]
  exact (add_le_add he hε).trans_eq (by ring)

end Delayed
end Critical.Shield.Prescribed
