import PaperAlignment.CommonPhiPriorDirection

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiGradientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm Method

namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ)
    {j : ℕ} (hj : j ≤ a.grid.k) (z : Space Ω)
local notation "plane₀" => p.interior.phiPlane p.lower p.upper p.matrix

include p in
theorem potential_price :
    q.setup.potential/a.startTime ≤ energyPrice q (2+1) B/i.ε^2 := by
  let i₀ := (record a.pos 0).i
  have he : i₀.length = n := record_length _ _
  have hb : 0 < B := (a.start 0).hb
  have hp : 0 ≤ energyPrice q (2+1) B := by
    have := q.setup.bound
    unfold energyPrice
    positivity
  refine (micro_price q (L:=2+1) (by norm_num) hb i₀).trans ?_
  rw [← mul_one_div,← mul_one_div (energyPrice _ _ _) (i.ε^2),inv_sq,inv_sq,he]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left p.length zero_le_two)) hp

include hj in
theorem gradient_energy {ρ : ℝ} (hρ : 0 < ρ) (u : UnitTorusDomain) :
    ρ^2 * gradientMass u ≤ 2*(ρ^2 * Screen.level (matrixHeat Gₐ p.matrix)
      (Screen.form ((plane₀).layer j z)) (ρ^2) u +
      energyPrice q (2+1) B * (ρ/i.ε)^2 * Screen.mass u) := by
  obtain ⟨hG,hs⟩ := (plane₀).allowed.phiSymbol p.matrix j
  have hd := screened_gradient ((plane₀).stage j) hG hs (matrixHeat Gₐ p.matrix)
    z (sq_pos_of_pos hρ) u
  have hv := ((plane₀).allowed.phiBounded p.matrix hj z).trans p.potential_price
  have h₀ : 0 ≤ Screen.mass u := sq_nonneg _
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg ρ)).trans ?_
  rw [mul_left_comm _ (2:ℝ),mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le_two
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv h₀) (sq_nonneg ρ)).trans_eq ?_
  rw [div_pow];ring

theorem kinetic_motion (hs : -s ∈ a.grid.arc j) (v : State) (D : UnitTorusOperator) :
    let b := p.interior.allowed.phiView p.matrix hj hs
    let d := 10*q.setup.δ
    ‖b.motion z v D‖ / time s ≤
      (8*‖kinetic v‖ * (1+(1+energyPrice q (2+1) B * (Real.exp (-s)/i.ε)^2)/d) +
        ‖D‖*time s/d)/d := by
  intro b d
  have hd : 0 < d := b.pos
  have hv : ‖b.bare.V z‖ ≤ energyPrice q (2+1) B / i.ε^2 :=
    (p.interior.allowed.phiBounded p.matrix hj z).trans p.potential_price
  have he : time s * ‖b.bare.V z‖ ≤ energyPrice q (2+1) B * (Real.exp (-s)/i.ε)^2 := by
    refine (mul_le_mul_of_nonneg_left hv (time_pos _).le).trans_eq ?_
    rw [time,div_pow];ring
  refine (b.motion_bound z v D).trans ?_
  change (8*‖kinetic v‖ * (1+(1+time s*‖b.bare.V z‖)/d) + ‖D‖*time s/d)/d ≤ _
  gcongr

end AnchorSite
end Critical.Shield.Prescribed
