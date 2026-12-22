import PaperAlignment.CommonPhiRadiusFault
import PaperAlignment.CommonPhiRadiusLimits

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRadiusVariationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [Nonempty Ω]
def RadiusVariation (k : ℕ) (D : ℝ) (f : RareWeakPDETest) (u p : ℕ) (ε R σ : ℝ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n, u+1 ≤ j →
    let b := j-(u+1)
    let hb := (Nat.sub_le j (u+1)).trans_lt hj
    R*σ^2 < a.grid.t (b+1) →
    let S := restore W ⁻¹' h.safe b
    let v := h.testLift j i f
    (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      eLpNorm (h.firstVariation hb v) p ((P₀).restrict S) ≤ ENNReal.ofReal ε ∧
      eLpNorm (h.secondVariation hb v) p ((P₀).restrict S) ≤ ENNReal.ofReal ε

include hj in
theorem delayed_radius {u : ℕ} {R σ : ℝ} (hu : u+1 ≤ j)
    (ht : a.grid.t (j-(u+1)+1) ≤ R*σ^2) :
    (τ) ≤ ((1+q.setup.g)^(u+1)*R)*σ^2 := by
  let k := j-(u+1)+1
  have hh : u+k=j := by unfold k; omega
  have hk : k < a.grid.k := by omega
  have he : a.grid.t j = (1+q.setup.g)^u * a.grid.t k := by
    rw [mesh_product (a:=a) hj,mesh_product (a:=a) hk,←mul_assoc,←pow_add,hh]
  have hg := q.setup.ratio
  refine (a.grid.step j hj).2.trans ?_
  rw [he,pow_succ',mul_assoc ((1+q.setup.g)*(1+q.setup.g)^u),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)

end PhiPlane

namespace Delayed
variable [Nonempty Ω] {A x₀ Cₘ J : ℝ} {l d₀ : Direct.List}
  {hB : 0 ≤ m.width.B}

/-- The fluctuation estimate is needed only far outside the cutoff scale.
The threshold can be chosen separately for each test, tolerance and delay. -/
def RadiusVariationLimit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (A x₀ Cₘ : ℝ)
    (l : Direct.List) (hB : 0 ≤ m.width.B) (d₀ : Direct.List) : Prop :=
  ∀ r : ℕ, ∀ η : ℝ, 0 < η → ∃ᶠ u in atTop, ∃ R : ℝ, 0 < R ∧
    ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (p.interior.phiPlane p.lower p.upper p.matrix).RadiusVariation (terminalFace a)
            (expense m' (sourceExponent m')) (l.probe r) u n η R i.ε

theorem RadiusVariationLimit.costly (hC : 0 ≤ Cₘ) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (h : RadiusVariationLimit W φ m A x₀ Cₘ l hB d₀) :
    CostlyVariationLimit W φ m A x₀ Cₘ l hB d₀ := by
  intro r η hη
  refine (h r η hη).mono ?_
  rintro u ⟨R,hR,hr⟩
  have hg := q.setup.ratio
  have hR' : 0 < (1+q.setup.g)^(u+1)*R := by positivity
  obtain ⟨B₀,_,h₀⟩ := radius_local W φ m (A:=A) (x₀:=x₀) hB d₀ hJ hδ hC hR'
    (expense_pos m (sourceExponent m))
  filter_upwards [hr,h₀] with b hb hb'
  filter_upwards [hb,hb'] with B hB' hB''
  filter_upwards [hB',hB''] with n hn hn'
  intro a i c Gₐ M' hsite p j hj hj' e hu hcost
  apply hn a i c Gₐ M' hsite p j hj hj' e hu
  by_contra ht
  obtain ⟨hc,he⟩ := hn' a i c Gₐ M' hsite p
  apply not_lt_of_ge _ hcost
  exact (measureReal_mono (inter_subset_right.trans
    (he j hj' (PhiPlane.delayed_radius (a:=a) hj' hu (not_lt.mp ht)) e))).trans hc

end Delayed
end Critical.Shield.Prescribed
