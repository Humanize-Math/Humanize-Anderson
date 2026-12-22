import Critical.TransitLensRoom
import Critical.TransitLensCost
import Critical.MeterResponse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLensMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable (s : Gauge W φ m B A)
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

theorem damp_change (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input} (h : s.Room w) (g : s.Room u),
    ∃ D : (ℕ → Ω) → ℝ, Integrable D μ ∧ (∫ z, D z ∂μ) ≤ C*dist w u ∧
      ∀ z, ‖(h.contact hj hy).d.atDamping σ z - (g.contact hj hy).d.atDamping σ z‖ ≤ D z := by
  obtain ⟨K,hK,hs⟩ := s.start_change
  let M := q.setup.potential/s.startTime
  have hm : 0 ≤ M := div_nonneg q.setup.bound s.startTime_pos.le
  obtain ⟨C,hC,hc⟩ := m.phase_change W s.grid s.rolling_good.2.1.1 j hm
  obtain ⟨U,hU,hu⟩ := Lens.effective_change (Y := ℕ → Ω) q.beta hm (-y) hσ
  have hl := mul_nonneg hU (zero_le_one.trans hC)
  refine ⟨U*C*K,mul_nonneg hl hK,?_⟩
  intro w u h g
  obtain ⟨D,hi,hd,hv⟩ := hs h g
  refine ⟨fun z => U*C*D z,hi.const_mul _,?_,?_⟩
  · rw [integral_const_mul,mul_assoc (U*C) K]
    exact mul_le_mul_of_nonneg_left hd hl
  intro z
  have h₀ := dist_nonneg.trans (hv z).1
  have h₁ (i k) := (h.matrix_dist g i k).trans (hv z).1
  have h₂ : ‖(h.stage j).V (restore W z) - (g.stage j).V (restore W z)‖ ≤ C*D z :=
    hc (restore W z) h.cube g.cube h.source g.source rfl rfl
      (h.stages hj _) (g.stages hj _) h₀ h₁ (hv z).2
  change _ ≤ U*C*D z
  rw [mul_assoc U C]
  exact hu h.cube g.cube (mul_nonneg (zero_le_one.trans hC) h₀)
    (fun i k => (h₁ i k).trans (le_mul_of_one_le_left h₀ hC))
    (h.contact hj hy) (g.contact hj hy) z rfl rfl rfl rfl
    (h.bounded hj _) (g.bounded hj _) h₂

private theorem average_change {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {F G : Y → Operator} (hF : Measurable F) (hG : Measurable G)
    {D : Y → ℝ} (hi : Integrable D ν) (hd : ∀ z, ‖F z-G z‖ ≤ D z)
    {f : Fourier → ℝ} (hf : Controlled Z f)
    (hc : 0 ≤ C) (h : ∀ X Y : Operator, dist (kernel16 X) (kernel16 Y) ≤ C * ‖X-Y‖) :
    |(∫ z, f (realPart (kernel16 (F z))) ∂ν) - (∫ z, f (realPart (kernel16 (G z))) ∂ν)| ≤
      C * (∫ z, D z ∂ν) := by
  have hu {R : Y → Operator} (hm : Measurable R) :
      Integrable (fun z => f (realPart (kernel16 (R z)))) ν := by
    refine (integrable_const (1:ℝ)).mono' ?_ (.of_forall fun z => ?_)
    · exact (hf.continuous.measurable.comp (realPart_lipschitz.continuous.measurable.comp
        (kernel16_continuous.measurable.comp hm))).aestronglyMeasurable
    rw [Real.norm_eq_abs]
    exact hf.bound _
  rw [← integral_sub (hu hF) (hu hG),← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (hf.lip _ _).trans ((realPart_lipschitz.dist_le_mul _ _).trans (by
    rw [NNReal.coe_one,one_mul]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left (hd z) hc)))

theorem test_change (hj : s.grid.firstFace (-Critical.Budget.a*Z) ≤ s.grid.k)
    (hy : -Critical.Budget.a*Z ∈ s.grid.arc (s.grid.firstFace (-Critical.Budget.a*Z))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w u : Input}, s.Room w → s.Room u →
      ∀ f : Fourier → ℝ, Controlled Z f → dist (s.test Z f w) (s.test Z f u) ≤ C*dist w u := by
  obtain ⟨K,hK,hs⟩ := s.damp_change hj hy (σ := Lens.dampRate Z) (Real.exp_pos _)
  obtain ⟨C,hC,hc,_⟩ := RealAxis.kernel16_bounds
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  intro w u h g f hf
  obtain ⟨D,hi,hd,hv⟩ := hs h g
  rw [h.read hj hy hf,g.read hj hy hf,Real.dist_eq,mul_assoc]
  exact (average_change ((h.contact hj hy).d.atDamping_measurable _)
    ((g.contact hj hy).d.atDamping_measurable _) hi hv hf hC hc).trans
    (mul_le_mul_of_nonneg_left hd hC)

end Gauge
end Critical.Shield.Method.Vary
