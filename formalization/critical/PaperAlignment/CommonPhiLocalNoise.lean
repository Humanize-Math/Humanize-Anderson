import PaperAlignment.CommonPhiLocalArc
import PaperAlignment.CommonPhiLocalLimits

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalNoiseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

variable {A Cₘ x₀ : ℝ} {M' : KineticMatrix} {c : ℝ}
  (u : AnchorSite a i (center i c M') Gₐ)
  (hs : Delayed.Site a A x₀ Cₘ i c Gₐ M')
local notation "η₀" => u.interior.phiPlane u.lower u.upper u.matrix


open PhiPlane Micro

open LocalSeed
variable {D T E d : ℝ}

theorem local_noise (hg : ∀ l k, M' l k = M' k l)
    (b : Bank) (hb : m.probes = b.tests) (hH : 4 ≤ m.H) (hδ : 6*(10*q.setup.δ) ≤ 1/4)
    (hD : 0 < D) (hB : D ≤ B) (hC : 0 ≤ Cₘ) (hn : 64*Cₘ/D ≤ n)
    (hm : |c-1| ≤ Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2)
    (hT : 0 < T) (hT' : T*(D+D) ≤ 1/4)
    (htail : ∀ x : UnitTorus, ∀ r ≥ 0, (P₀).real (hot (Seed.copy W 0) φ i D r x) ≤
      (2*r+2)^4 * (1026*Real.exp (-(d*i.length))))
    (he : totalFee q B*n*((2*(detectionSpan m T*n)+2)^4 * (1026*Real.exp (-(d*i.length))))
       ≤ (coupling i.strength i.ε)^2)
    (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ E/i.ε^2)
    (j : ℕ) (hj : j ≤ a.grid.k) (ht : a.grid.t j ≤ T*i.ε^2) (v : a.grid.arc j) :
    |(η₀).capValue hj v| ≤ arcFee q Cₘ E T*(coupling i.strength i.ε)^2 := by
  have hprice := u.physical_mass hD hC hn hm
  refine u.local_arc (E:=(2*(detectionSpan m T*n)+2)^4 * (1026*Real.exp (-(d*i.length)))) hg (hD.le.trans hB) hT (by positivity) hm he hd hj ht ?_ v
  intro l hl x
  have hr := (a.grid.increasing hl hj).trans ht
  exact (measureReal_mono (u.local_active hg b hb hH hδ hD.le hB hprice hT' hr x)).trans
    (htail _ _ (mul_nonneg (span_nonneg m T) a.pos.le))

end AnchorSite
end Critical.Shield.Prescribed
