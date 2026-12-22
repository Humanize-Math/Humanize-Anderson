import Critical.SpatialRestartGreenProof
import Critical.TransitHeatQuiet
import Critical.TransitHeatQuietPrice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartGreenChanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartGreenChanceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartGreenChanceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartGreenChanceVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

omit [StandardBorelSpace Ω] [Nonempty Ω]

theorem green_ball (hj : j < endIndex) (hu : (rad (j+1))^2/(rad j)^2 ≤ N^(1/10000:ℝ))
    {x : UnitTorus} {z : ℕ → Ω} (h : (h₀).Quiet (ind (j+1)) 1 x z) :
    z ∈ d.greenVacant hj x := by
  intro l hl _ y hy
  obtain ⟨hl,hl'⟩ := Finset.mem_Ico.mp hl
  have hj' := d.restart_level_open (k:=j+1) hj
  have hp := d.fit.pos hj.le
  have hm := d.fit.low
  have hN := d.fit.positive.le
  have ha := s.pos
  have hb : (rad (j+1))^2 ≤ A*(rad j)^2 := by
    refine (div_le_iff₀ (pow_pos hp _)).mp (hu.trans ?_)
    exact (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (1/10000:ℝ) ≤ 1)).trans
      ((Real.rpow_one N).le.trans hm)
  have hc : s.grid.t (ind (j+1)) ≤ A^1*s.grid.t (l+1) := by
    rw [pow_one]
    exact ((d.restart_front (k:=j+1) hj).1.trans hb).trans
      (mul_le_mul_of_nonneg_left (d.level_square hj.le hl (hl'.trans hj')) ha.le)
  have h₂ : (A/2)^2*Real.sqrt (d.site (j:=j+1) hj).S ≤ A^2*Real.sqrt (s.grid.t (ind (j+1))) := by
    have hh := (d.level_square (k:=j+1) hj (le_refl _) hj').trans (s.grid.step _ hj').2
    have h₁ := hh.trans (mul_le_mul_of_nonneg_right
      (show 1+q.setup.g ≤ 16 by linarith only [q.setup.step,q.setup.small]) (s.grid.pos _).le)
    rw [d.site_time,div_pow,show (2:ℝ)^2=4 by norm_num,div_mul_eq_mul_div,
      div_le_iff₀ (by norm_num)]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (sq_nonneg _),mul_pow,Real.sq_sqrt (s.grid.pos _).le]
    exact h₁.trans_eq (by ring)
  exact h l hl' hc y (hy.trans (add_le_add h₂ le_rfl))

theorem green_event (hj : j < endIndex) (hu : (rad (j+1))^2/(rad j)^2 ≤ N^(1/10000:ℝ))
    (hf : (h₀).Few (ind (j+1)) 1 ρ)
    (ht : ∀ x : UnitTorus, (ν₀).real (d.excessive hj κ x) ≤ a₁) (p : PT) :
    (ν₀).real (d.greenFailure hj κ p) ≤ 2*a₁ + ρ := by
  obtain ⟨E,_,he,hz⟩ := hf p
  refine (measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans ((add_le_add (ht _) (ht _)).trans_eq (two_mul _).symm))
    ((measureReal_mono ?_).trans he))
  intro z h
  by_contra hv
  rcases h with h|h
  · exact h (d.green_ball hj hu (hz z hv _ (.inl rfl)))
  · exact h (d.green_ball hj hu (hz z hv _ (.inr rfl)))

end Board
end Gauge
end Critical.Shield.Method.Vary
