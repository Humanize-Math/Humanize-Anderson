import Critical.MeterPhases
import Critical.MeterStart
import Critical.MeterInverse

/-! All perturbations are compared at the same fixed observation
time. The two flows use their own kinetic screens for the insertions,
and the two measured inverses both use the identity screen. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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

namespace Gauge
variable (s : Gauge W φ m B A)
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

theorem response_change (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input} (h : s.Room w) (g : s.Room u),
    ∃ D : (ℕ → Ω) → ℝ, Integrable D μ ∧ (∫ z, D z ∂μ) ≤ C*dist w u ∧
      ∀ z, ‖(h.contact hj hy).fixedG z - (g.contact hj hy).fixedG z‖ ≤ D z := by
  obtain ⟨K,hK,hs⟩ := s.start_change
  let M := q.setup.potential/s.startTime
  have hm : 0 ≤ M := div_nonneg q.setup.bound s.startTime_pos.le
  let T := RealAxis.HeatSymbol.time (-y)/(β/2)
  have ht : 0 ≤ T := div_nonneg (RealAxis.HeatSymbol.time_pos _).le (half_pos q.beta).le
  obtain ⟨C,hC,hc⟩ := m.phase_change W s.grid s.rolling_good.2.1.1 j hm
  let L := T*(8*(1+M*T)+T)*C
  have hl : 0 ≤ L := by
    have := zero_le_one.trans hC
    unfold L
    positivity
  refine ⟨L*K,mul_nonneg hl hK,?_⟩
  intro w u h g
  obtain ⟨D,hi,hd,hv⟩ := hs h g
  refine ⟨fun z => L*D z,hi.const_mul L,?_,?_⟩
  · rw [integral_const_mul,mul_assoc L K]
    exact mul_le_mul_of_nonneg_left hd hl
  intro z
  have h₀ := dist_nonneg.trans (hv z).1
  have h₁ (i k) := (h.matrix_dist g i k).trans (hv z).1
  have h₂ : ‖(h.stage j).V (restore W z) - (g.stage j).V (restore W z)‖ ≤ C*D z :=
    hc (restore W z) h.cube g.cube h.source g.source rfl rfl
      (h.stages hj _) (g.stages hj _) h₀ h₁ (hv z).2
  have ha := (h.contact hj hy).fixed_spec h.near q.short z
  have hb := (g.contact hj hy).fixed_spec g.near q.short z
  change _ ≤ L*D z
  unfold L
  rw [mul_assoc _ C]
  exact VaryMatrix.inverse_compare (d := h.stage j) (e := g.stage j)
    (a := Screen.iso) (b := Screen.iso) (s := -y)
    h.cube g.cube (h.kinetic_stage j) (g.kinetic_stage j)
    (mul_nonneg (zero_le_one.trans hC) h₀)
    (fun i k => (h₁ i k).trans (le_mul_of_one_le_left h₀ hC)) h₂ (g.bounded hj _)
    (.inl rfl) ha.1 hb.1 ha.2 hb.2

end Gauge
end Critical.Shield.Method.Vary
