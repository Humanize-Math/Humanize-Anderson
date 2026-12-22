import Critical.SpatialRestartPair
import Critical.SpatialRestartEnergy

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartFarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartFarSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartFarBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

variable {r : ℝ} {x : UnitTorus}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "rslot" => level s N θ k
local notation "T₀" => (2*(|M*Real.log N|+1))^4

def BoundPulse (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (b κ C : ℝ) :=
  ∀ y, ‖a.G z (pulseUnit a y)‖ ≤ C*a.S ∧
    ‖Decay.weight (-Decay.radial y b κ) (a.G z (pulseUnit a y))‖ ≤ C*a.S

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem muted_entry (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (y : PT)
    (hu : a.S ≤ 1) (hm : Muted T x (14*r)) (hr : 0 < r) (ht : r ≤ 1)
    (ha : dist x y.1 ≤ r/16) (hb : dist x y.2 ≤ r/16)
    (hw : 0 < b) (h₁ : b ≤ 1) (hk : 0 ≤ κ) (h : BoundPulse a z b κ C) :
    ‖Reading.jump a z T y‖ ≤ 4*(2*Real.exp (-(κ/b*(r/24))) * C^2 * ‖T‖) := by
  let f (z' : UnitTorus) : UnitTorusDomain :=
    ⟨a.G z (pulseUnit a z'),(a.inverse z).inDomain _⟩
  have hh := hm.far hr ht (f y.1) (f y.2) ha hb hw h₁ hk
    (h y.1).1 (h y.2).1 (h y.1).2 (h y.2).2
  apply scaled_cost a z _ y hu
  refine hh.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (show a.S^2 ≤ a.S by rw [sq]; exact mul_le_of_le_one_left a.positive.le hu)
    (by positivity)))
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem muted_line (hk : k ≤ endIndex) (x : UnitTorus) (z : ℕ → Ω) (U : D₀)
    (hm : Muted ((h₀).jointRate (π₀) (rslot) z U) x (A^3 * rad k))
    (hr : A^3 * rad k / 14 ≤ 1) (hu : rad k ≤ 1) (hκ : 0 ≤ κ)
    (h : BoundPulse (d.site hk) z (rad k) κ C)
    (hs : 224*(|M*Real.log N|+1) ≤ A^3)
    (hg : ‖(h₀).jointRate (π₀) (rslot) z‖ ≤ Real.exp (u*A)) :
    ‖d.shortLine hk x z U‖ ≤
      ((T₀)*8*C^2 * Real.exp (u*A + -(κ*A^3/336))) * ‖U‖ := by
  let R := A^3 * rad k / 14
  let T := (h₀).jointRate (π₀) (rslot) z U
  have hu' : (d.site hk).S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [s.pos]))
  have ha := s.pos
  have hb := d.fit.pos hk
  have hh : Muted T x (14*R) := by
    rw [show 14*R = A^3*rad k by unfold R; ring]
    exact hm
  have he : ‖T‖ ≤ Real.exp (u*A)*‖U‖ :=
    ((h₀).jointRate (π₀) (rslot) z).le_of_opNorm_le hg U
  refine (d.entry_price hk z U x
    (show 0 ≤ 4*(2*Real.exp (-(κ/rad k*(R/24))) * C^2 * (Real.exp (u*A)*‖U‖))
      by positivity) ?_).trans_eq ?_
  · intro y hy
    have h₁ : dist x y.1 ≤ rad k/2 := by rw [dist_comm]; exact hy.1.le
    have h₂ : dist x y.2 ≤ rad k/2 + |M*Real.log N| * rad k :=
      (dist_triangle _ _ _).trans (add_le_add h₁ (hy.2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hb.le)))
    have h₃ : rad k/2 + |M*Real.log N| * rad k ≤ R/16 := by
      unfold R
      linarith only [mul_le_mul_of_nonneg_right hs hb.le,hb]
    refine (muted_entry _ z T y hu' hh (by unfold R;positivity) hr
      (h₁.trans ((le_add_of_nonneg_right (by positivity)).trans h₃))
      (h₂.trans h₃) hb hu hκ h).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (by positivity)) (by norm_num)
  rw [Real.exp_add,show κ/rad k*(R/24) = κ*A^3/336 by unfold R; field_simp; ring]
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
