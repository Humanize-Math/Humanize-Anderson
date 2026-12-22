import Critical.TransitBoardJumpCurve

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpSlope : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance boardJumpSlopeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator

variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData

variable [StandardBorelSpace Ω] [Nonempty Ω]

private theorem speed_fee {H σ V : ℝ} (ha : 48 ≤ A) (hh : 0 < H)
    (hs : H ≤ A*σ) (hv : V ≤ Real.exp (4*A)*H) :
    (4*Real.exp (-(9*A))) * V ≤ σ/48 := by
  have ha' : 0 < A := by linarith only [ha]
  have hσ := pos_of_mul_pos_right (hh.trans_le hs) ha'.le
  have h₀ : 192*A ≤ Real.exp (5*A) := by
    rw [show 5*A = 4*A + A by ring,Real.exp_add]
    exact mul_le_mul (by linarith only [Real.add_one_le_exp (4*A),ha])
      (by linarith only [Real.add_one_le_exp A]) ha'.le (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  rw [show (4*Real.exp (-(9*A))) * (Real.exp (4*A)*H) = 4*H / Real.exp (5*A) by
        rw [div_eq_mul_inv,← Real.exp_neg,show -(5*A) = -(9*A)+4*A by ring,Real.exp_add]
        ring,
      div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith only [hs,mul_le_mul_of_nonneg_right h₀ hσ.le]

private theorem jump_fee {H σ T M L K U V W X ε r : ℝ}
    (ha : 48 ≤ A) (_hh : 0 < H) (hs : H ≤ A*σ)
    (hr : 0 < r) (ht : 12*A*(r*|M-L|)*A ≤ H)
    (hk : 48*K ≤ σ) (ht' : T ≤ σ/48)
    (h₁ : |(U-V)/X + r*M| ≤ ε/2 + (K + T))
    (h₂ : |(W-B)/X + r*L| ≤ ε/2 + (K + T)) :
    |((U-W)-(V-B))/X| ≤ (σ/3)/2 + ε := by
  have ha' : 0 < A := by linarith only [ha]
  have he : |r*(M-L)| ≤ σ/12 := by
    rw [abs_mul,abs_of_pos hr]
    have h₁' : 12*A*(r*|M-L|) ≤ σ := by
      exact le_of_mul_le_mul_right ((ht.trans hs).trans_eq (mul_comm A σ)) ha'
    linarith only [h₁',mul_le_mul_of_nonneg_right ha (mul_nonneg hr.le (abs_nonneg (M-L))),
      mul_nonneg hr.le (abs_nonneg (M-L))]
  rw [show ((U-W)-(V-B))/X = ((U-V)/X+r*M - ((W-B)/X+r*L)) - r*(M-L) by ring]
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) he).trans
    (by linarith only [hk,ht']))

theorem jump_slope_laws (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hb : β ≤ 1/100000000) (hm : m.Profiles) :
    ∀ᶠ A in atTop, JumpSlopeLaw W φ m B A := by
  have hβ := q.beta
  filter_upwards [Room.end_mass_switch_laws W φ m B 0 (by linarith only [hb]) hm
    (show 0 < β/100 by positivity) (by linarith only [hβ]),
    large_tests W φ m B hb,eventually_ge_atTop (48:ℝ),
    eventually_ge_atTop (-Real.log β/(2*β))] with
    A hg hL ha hlog s x R u J H t σ r₀ j h X f hi hx fr hsafe hx' hh hs hk hv hf hd hj ht hraw
  have ha' := s.pos
  have hc : ‖forward r₀ x.2.1 X‖ ≤ Real.exp (7*A)*H := hv.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ha])) hh.le)
  have hgap := hg h X hi hx fr hsafe hx' hh.le hc hj ht hraw
  have hl := hL A ⟨le_rfl,by linarith only [ha]⟩ s
  let N := 100*β*A
  have hn : N ≤ A := by
    exact mul_le_of_le_one_left ha'.le (by linarith only [hb])
  have he : -N/100 = -β*A := by unfold N;ring
  have hr : radiusTime (-N/100) ≤ β := by
    rw [he,radiusTime,← Real.exp_nat_mul,← Real.exp_log hβ,Real.exp_le_exp,Real.exp_log hβ]
    push_cast
    linarith only [(div_le_iff₀ (by positivity : 0 < 2*β)).mp hlog]
  have b := hl.later hr
  let p : DeckFace s (-N/100) j :=
    ⟨hj.le,by rw [he,← ht]; exact s.grid.arc_right _⟩
  let q' : DeckFace s (-N/100) (j+1) :=
    ⟨hj,by rw [he,← ht]; exact s.grid.arc_left _⟩
  intro ε hε
  have h₁ := q'.curve_error h b hn fr.around X hsafe hf hd (half_pos hε)
  have h₂ := p.curve_error h b hn fr.around X hsafe hf hd (half_pos hε)
  rw [he] at h₁ h₂
  filter_upwards [h₁,h₂] with u hu hu'
  rw [jumpAt,jumpAt]
  rw [mul_assoc (48:ℝ)] at hk
  exact jump_fee ha hh hs (Mass.pos _) hgap hk (speed_fee ha hh hs hv) hu hu'

end Gauge
end Critical.Shield.Method.Vary
