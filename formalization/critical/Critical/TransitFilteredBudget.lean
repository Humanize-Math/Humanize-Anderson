import Critical.TransitFilteredMoment

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

theorem budget_layer
    (hc : q.setup.M * (allowance β A*markedAllowance β A v +
      sensorFactor m*markedAllowance β A v*(allowance β A*allowance β A)) ≤ source β A v)
    (he : ∀ l < j₀, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*s.grid.logPoint (l+1)+1))
    (l : ℕ) (ha : l < j₀) (hs : Sensor (y := y) h v V l (markedAllowance β A v))
    (hf : ∀ i, Forward p h l i) (hp : ∀ i, Paired p r h v V l i) :
    ∃ G : (ℕ → Ω) → ℝ, (∀ᵐ z ∂ν, payAt p r h v V l z ≤ G z) ∧
      Paid ν G (price β A y v) := by
  choose F hj using fun i => one_pair p r h v V l ha i hc hs (hf i) (hp i)
  refine ⟨fun z => ∑ j, (h.alarmCell l j).indicator (F j) z,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr (fun j => (hj j).2.2.2)] with z hz
    refine (covered p r h v V l z).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hx : z ∈ h.alarmCell l i
    · simpa only [indicator_of_mem hx] using hz i hx
    · simp [hx]
  have hr j : (ν).real (h.alarmCell l j) ≤ Real.exp ((12/5)*s.grid.logPoint (l+1)+1) :=
    (ENNReal.toReal_mono (measure_ne_top (ν₀) _) (Measure.restrict_le_self _)).trans (he l ha j)
  have ht : s.grid.t (l+1) = Real.exp (2*s.grid.logPoint (l+1)) := by
    have H := s.grid.logPoint_time (l+1)
    rw [min_eq_left (ha.trans_le p.bound), RealAxis.HeatSymbol.time,neg_neg] at H
    rw [two_mul,Real.exp_add,← sq,H]
  have hx : s.grid.logPoint (l+1) ≤ y :=
    (lt_of_not_ge fun hu => not_le.mpr ha (s.grid.first_le hu)).le
  have hc' (i : Fin (s.grid.tiles l).n) :
      0 ≤ source β A v/s.grid.t (l+1)*mass s l i :=
    mul_nonneg (div_nonneg (by unfold source; positivity) (s.grid.pos _).le) (mass_nn _ _ _)
  have hs' : ∑ i, source β A v/s.grid.t (l+1)*mass s l i ≤ source β A v/s.grid.t (l+1) := by
    simp only [← Finset.mul_sum,mass,Room.region_price,mul_one,le_refl]
  intro g hg hg₀ L hl he'
  have hu := cells (h.occupied_meas l) hr hg hg₀ hl he' (fun j => (hj j).2.1)
    (fun j => (hj j).1) hc' (fun j => (hj j).2.2.1) hs' (by positivity)
  exact ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_left (one_price v ht hx) hl)⟩

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
