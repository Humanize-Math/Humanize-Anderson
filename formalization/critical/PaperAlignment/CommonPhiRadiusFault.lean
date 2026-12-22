import PaperAlignment.CommonPhiRadiusClip

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRadiusFaultFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {R D B₀ : ℝ} {M j : ℕ}
open Alarm

include hs in
theorem radius_fault (hC : 0 ≤ Cₘ) (hR : 0 < R)
    (hB : 0 ≤ B₀) (hB' : B₀ ≤ B)
    (hcost : CostBarrier q m M (R*(B₀+Cₘ))) (hn : (M:ℝ)/β ≤ n)
    (hw : m.width.B/m.C+1 ≤ n) (hj : j < a.grid.k)
    (ht : a.grid.t (j+1) ≤ R*i.ε^2) (e : Fin (a.grid.tiles j).n) :
    (η₀).localFailure j e ⊆ changed φ (Seed.copy W 0) B₀ i := by
  intro z hz
  by_contra hb
  exact not_lt_of_ge (u.seed_small hs hC hR hB hB' hb ht)
    ((η₀).exclude_cost hj z hcost hn hw e hz)

include u in
theorem seed_strength : i.strength ≤ 2*Real.pi := by
  have he : coupling i.strength i.ε * Real.sqrt i.length < 2*Real.pi :=
    u.interior.strength.2
  change i.strength / Real.sqrt i.length * Real.sqrt i.length < _ at he
  rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr i.length_pos).ne'] at he
  exact he.le

end AnchorSite

open Alarm

/-- All failures on a bounded number of microscopic lengths are contained
in the very same clipped-input event, regardless of the observation or tile. -/
theorem radius_local (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {A x₀ Cₘ J R D : ℝ}
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (hC : 0 ≤ Cₘ) (hR : 0 < R) (hD : 0 < D) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ᶠ b in atTop, let m' := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m' B n)
      (i : Cutoff) (c : ℝ) (Gₐ M' : KineticMatrix),
        Delayed.Site a A x₀ Cₘ i c Gₐ M' →
        ∀ p : AnchorSite a i (center i c M') Gₐ,
          (Q₀).real (changed φ (Seed.copy W 0) B₀ i) ≤ Real.exp (-(D+13)*(n:ℝ)) ∧
          ∀ j < a.grid.k, a.grid.t (j+1) ≤ R*i.ε^2 → ∀ e,
            (p.interior.phiPlane p.lower p.upper p.matrix).localFailure j e ⊆
              changed φ (Seed.copy W 0) B₀ i := by
  obtain ⟨B₀,⟨T,ht⟩,hp⟩ := ((OffBall.clipping W φ (by positivity : 0 ≤ D+12)).and
    (eventually_ge_atTop (0:ℝ))).exists
  obtain ⟨M,hM⟩ := Selection.Shadow.Frame.bank_cost (g:=q.setup.g) (PhiPlane.energyLimit q)
    hB d₀ (mul_pos (by norm_num) q.setup.pos) hJ m.pos.le hδ
    (4/3*(6*(4/3*(10*q.setup.δ))+R*(B₀+Cₘ)))
  refine ⟨B₀,hp,?_⟩
  filter_upwards [eventually_ge_atTop M] with b hb
  filter_upwards [eventually_ge_atTop B₀] with B hB'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((M:ℝ)/β)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (m.width.B/m.C+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)] with n hn hw hn'
  intro a i c Gₐ M' hsite p
  refine ⟨(ht i (hn'.trans p.length) p.seed_strength).trans ?_,?_⟩
  · rw [show D+12+1 = D+13 by ring]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left p.length (by linarith only [hD]))
  · intro j hj ht' e
    exact p.radius_fault hsite hC hR hp hB' (hM b hb) hn hw hj ht' e

end Critical.Shield.Prescribed
