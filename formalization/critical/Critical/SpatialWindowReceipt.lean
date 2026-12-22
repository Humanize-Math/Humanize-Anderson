import Critical.SpatialWindowRelax

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowReceiptFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




variable {D r : ℕ} {a₁ a₂ : ℝ}

open Even.Pieces
variable {χ : ℝ} {e : ℕ}

theorem relaxed_relay (hr : d.Retention) (hs : d.SafeCost) (hj : j < endIndex)
    (hw : w ∈ Plate β J A) (hn : ((j+1:ℕ):ℝ) ≤ A)
    (hc : ∀ i < j+1, ∀ hi : i ≤ endIndex, d.Calibrated hi)
    (hm : |M| ≤ A) (hu : 24 ≤ u)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hp : Price A D 15 ∧ WideMargin A θ D (entryOrder))
    (hd : ∀ i, j-r ≤ i → i ≤ j → (load₀).D i X ≤ A^r * H)
    (he : MeasurableSet E) (ht : RateProbes s K)
    (hχ : 0 < χ) (hg : Regime C N θ)
    (hφ : 2*φ.radius ≤ A) (hm' : m.d.φ.radius ≤ A) (hd' : m.dependency ≤ A)
    (hD : window+3 ≤ D) (hw₁ : pdepth θ (window) ≤ r)
    (hs' : d.UniformGradient (j+1) ht χ E)
    (hb : d.Relaxed hj X r D f n u H χ E) (hx : forward (r₀) w.2.1.2.1 X ≠ 0) :
    d.FrozenRelay hj X (overhead θ D + (r+13) + offsetDegree χ A) f n u H E := by
  intro l hl hy
  have hh := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  have hf := (balancing_norm s.pos.le hx).trans hv
  obtain ⟨hb',hc'⟩ := hb hx l hl hy
  have hu' : 10 ≤ u-14 := by linarith only [hu]
  have h := d.retained_register hr hs hj hl hw hn hc hm hu' hh hv hf hp.1 hd
  have hσ : 0 < (σ₀) := Shot.factor_pos _ _ _ _
  have hA := s.pos
  have one : 1 ≤ strip χ A := Real.one_le_exp_iff.mpr
    (mul_nonneg (half_pos (offset_pos hχ)).le hA.le)
  have he' := Register.increase d h (le_mul_of_one_le_left h.one one)
  have hs₀ : (σ₀) * strip χ A ≤ Real.exp ((27/2)*A)*H := by
    refine (mul_le_mul_of_nonneg_right hf (strip_nn χ A)).trans ?_
    rw [mul_right_comm,strip,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right (offset_le χ) hA.le,hA])) hh
  have ha : ((σ₀) * strip χ A)*(strip χ A*(A^(r+13)*H/(σ₀))) ≤
      A^(r+13+offsetDegree χ A)*H := by
    have hu : strip χ A * strip χ A = Real.exp (offsetGain χ*A) := by
      unfold strip
      rw [← Real.exp_add]
      congr 1
      ring
    rw [pow_add A (r+13)]
    refine le_trans (b:=A^(r+13)*Real.exp (offsetGain χ*A)*H) ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (degree_range hχ (by linarith only [s.large] : 1 < A)).1 (by positivity)) hh)
    rw [← hu]
    exact le_of_eq (by field_simp; ring)
  have hz := d.relaxed_prices he' hb' hp.2 hh (mul_nonneg hσ.le (strip_nn χ A)) hs₀ ha
    he ht hg hφ hm' hd' hD hw₁ hs' hc'
  rwa [sub_add_cancel,← Nat.add_assoc] at hz

end Board
end Gauge
end Critical.Shield.Method.Vary
