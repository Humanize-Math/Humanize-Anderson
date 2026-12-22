import Critical.SpatialRestartMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartCenterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartCenterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartCenterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

variable {r : ℕ}

theorem oldMean_probe (hk : k ≤ endIndex) (X : TangentV) (hr : d.Retention)
    (hs : d.SafeCost) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hc : scaling w A (r₀) X ≤ Real.exp (13*A)*H)
    (hd : (load₀).D k X ≤ A^r * H)
    (hT : (2*(|M*Real.log N|+1))^4 ≤ A^12) (x : UnitTorus) :
    ‖d.cubeProbe hk x (d.oldMean hk X)‖ / scaling w A (r₀) X ≤
      A^(r+13)*H/scaling w A (r₀) X/2 := by
  let c := d.oldMean hk X
  have ha := s.pos
  have hA : 4 ≤ A := by linarith only [s.large]
  have h₁ : 1 ≤ A := by linarith only [hA]
  let R := Tangent.Radii.radius N A θ k
  have hr' : 0 < R := d.fit.pos hk
  let Y := 2*A^r*H
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hb (p : PT) : ‖Reading.report (d.site hk).positive c p‖ ≤ Y := by
    refine (d.oldMean_bound hk X hr hs hh hv hc p).trans ?_
    have he := mul_le_mul_of_nonneg_right ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)).trans
      (one_le_pow₀ h₁ (n:=r))) hh
    unfold Y
    linarith only [he,hd]
  let β₀ := Shot.cube R (M*Real.log N) x
  have he : ‖d.cubeProbe hk x c‖ ≤ (2*(|M*Real.log N|+1))^4 * Y := by
    change ‖(R^8)⁻¹ * ∫ p in β₀, (Reading.report (d.site hk).positive c p).re‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ 8)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((norm_setIntegral_le_of_norm_le_const
      (C:=Y) (measure_lt_top _ _) ?_).trans (mul_le_mul_of_nonneg_left
        (Shot.cube_volume hr' (M*Real.log N) x) hy)) (by positivity)).trans_eq ?_
    · intro t _
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hb t)
    field_simp
    ring
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  rw [div_right_comm (A^(r+13)*H)]
  refine div_le_div_of_nonneg_right
    ((he.trans (mul_le_mul_of_nonneg_right hT hy)).trans ?_) hσ.le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),pow_add]
  refine le_trans (b:=4*(A^r*A^12*H)) (le_of_eq (by unfold Y;ring)) ?_
  exact (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ A^r*A^12*H)).trans_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
