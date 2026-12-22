import Critical.SpatialRestartHigh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartUndividedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartUndividedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartUndividedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

private theorem report_ceiling {r ξ Y Z c t : ℝ} (ht : 1 ≤ t) (hZ : 0 < Z)
    (hξ : ξ ≤ Real.exp (8*t)*Z) (hξ' : 0 ≤ ξ)
    (hc : 0 ≤ c) (hu : c ≤ Real.exp (t))
    (hY : Y ≤ Real.exp ((r+11)*t)) :
    c * (Y*ξ + Real.exp ((r+39)*t)*Z) / Z ≤ Real.exp ((r+41)*t) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h₁ : Y*ξ ≤ Real.exp ((r+39)*t)*Z := by
    refine (mul_le_mul hY hξ hξ' (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ht])) hZ.le
  rw [div_le_iff₀ hZ]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) hc).trans ?_
  rw [←two_mul,←mul_assoc c]
  have h₂ : 2 ≤ Real.exp t := by linarith only [ht,Real.add_one_le_exp t]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hu h₂ (by norm_num) (Real.exp_pos _).le)
    (by positivity)).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add,← Real.exp_add]
  ring_nf


theorem mixed_envelope {p : ℕ} (h : d.ThermalReserve p) (hn : p ≠ 0)
    (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ p Y (Real.exp ((historyExponent m+41)*A)) ∧
      ∀ᵐ z ∂ν₀, ∀ t : PT,
        ‖Reading.report (d.site hk).positive (d.current hk (hi.trans hk) X z) t‖ ≤
          scaling w A (r₀) X * ‖Y z‖ := by
  let a := d.site hk
  let σ := scaling w A (r₀) X
  let v := forward (r₀) w.2.1.2.1 X
  let c := Reading.report_bound.choose
  have hc : 0 ≤ c := Reading.report_bound.choose_spec.1
  have ha := a.positive
  have hb := q.beta
  have hv : ‖v‖ ≤ Real.exp (8*A)*σ := by
    unfold σ scaling Shot.factor
    split
    · rename_i h; unfold v;rw [h,norm_zero];positivity
    rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
    exact le_max_right _ _
  have hs : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hh : a.S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [s.pos]))
  have hC := report_ceiling (by linarith only [s.large] : 1 ≤ A) hs hv
    (norm_nonneg _) (by positivity : 0 ≤ c*(4/β^2)) h.retained.report h.retained.first
  have hg := (s.scheduled d.fit d.small hk).bound
  obtain ⟨Y,hY,hy⟩ := d.current_reserve hn hk (hi.trans hk) X (h.jet X _ hg) (h.response X (hi.trans hk) _ hg)
  let L := c*a.S/σ
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨_,(hY.scale L).mono ?_,?_⟩
  · rw [Real.norm_of_nonneg hl]
    refine le_trans (le_of_eq ?_) hC
    unfold L
    change c*a.S/σ*((4/β^2/a.S)*(kineticCost s*‖v‖+
      (Real.exp ((historyExponent m+10)*A)*‖v‖+Real.exp ((historyExponent m+39)*A)*σ))) = _
    field_simp
    ring
  filter_upwards [hy] with z hz
  intro t
  rw [smul_eq_mul,norm_mul,Real.norm_of_nonneg hl]
  refine (Reading.report_bound.choose_spec.2 ha hh (d.current hk (hi.trans hk) X z) t).trans ?_
  have hY' : ‖d.current hk (hi.trans hk) X z‖ ≤ ‖Y z‖ := hz.trans (le_abs_self _)
  refine (mul_le_mul_of_nonneg_left hY' (by positivity : 0 ≤ c*a.S)).trans_eq ?_
  change c*a.S*‖Y z‖ = σ*(c*a.S/σ*‖Y z‖)
  field_simp

/-- The diagonal restart is available on every sample. The bound is
common to all positions, with no restriction to the safe set. -/
theorem full_envelope {p : ℕ} (h : d.ThermalReserve p) (hn : p ≠ 0)
    (hk : k ≤ endIndex) (X : TangentV) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ p Y (Real.exp ((historyExponent m+41)*A)) ∧
      ∀ᵐ z ∂ν₀, ∀ t : PT,
        ‖d.oldPulse hk (le_refl k) X z t‖ + ‖d.oldDifference hk (le_refl k) X z t‖ ≤
          scaling w A (r₀) X * ‖Y z‖ := by
  obtain ⟨Y,hY,hy⟩ := d.mixed_envelope h hn hk (le_refl k) X
  refine ⟨Y,hY,?_⟩
  filter_upwards [hy] with z hz
  intro t
  have he : d.oldDifference hk (le_refl k) X z t = 0 := by
    simp [oldDifference,Reading.jump]
  have hp := d.old_report hk (le_refl k) X z t
  rw [he,sub_zero] at hp
  rw [he,norm_zero,add_zero,←hp]
  exact hz t


end Board
end Gauge
end Critical.Shield.Method.Vary
