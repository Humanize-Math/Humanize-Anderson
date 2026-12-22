import PaperAlignment.PowerMicroMiddle

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Board Board.Green Tangent.Even
variable [HeatRatio]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def coldNorm := exists_physicalHeatVector_norm_le_inverse.choose/heatRatio

theorem coldNorm_nonneg : 0 ≤ coldNorm := by
  have hh := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  have hp := heatRatio_pos
  unfold coldNorm
  positivity

theorem cold_norm (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖physicalHeatVector (L:=1) (ratioCold a) x‖ ≤ coldNorm/a.S := by
  have he : a.S*heatRatio ≤ 1 := (mul_le_of_le_one_left heatRatio_pos.le hu).trans
    (heatRatio_le.trans (by norm_num))
  exact (exists_physicalHeatVector_norm_le_inverse.choose_spec.2 (ratioCold a) he x).trans_eq
    (by unfold coldNorm; ring)

theorem initial_field (a : Contact (ℕ → Ω) β) (hb : 0 < β) (z : ℕ → Ω)
    {τ D : ℝ} (hτ : 0 < τ) (hD : 0 ≤ D)
    (ht : a.S ≤ M*τ) (hv : ‖a.b.V z‖ ≤ D/τ) (u : UV) :
    ‖a.field z u‖ ≤ (1+D*M/β)*‖a.b.V z u‖ := by
  have hg : ‖a.G z‖ ≤ a.S/β := (a.solve z).choose_spec.2
  have hc : ‖a.b.V z * a.G z‖ ≤ D*M/β := by
    refine (norm_mul_le _ _).trans ((mul_le_mul hv
      (hg.trans (div_le_div_of_nonneg_right ht hb.le))
      (norm_nonneg _) (div_nonneg hD hτ.le)).trans_eq ?_)
    field_simp <;> ring
  rw [Contact.field,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_neg _).le
    ((a.b.V z * a.G z).le_of_opNorm_le hc _))

def firstScale (q : Plan β) (M C : ℝ) :=
  coldNorm * (1+q.setup.potential*M/β)*coldNorm*C*M

theorem first_kernel (h : s.Room w) (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    (hm : 0 < M) (hτ : Real.exp t^2 ≤ M*s.startTime)
    {C : ℝ} (hc : 0 ≤ C) {n : ℕ}
    (hv : ∀ u : UV, Bound ν₀ n (fun z => s.potentialAt j w z u)
      (‖u‖*(C/(Real.sqrt A*s.startTime)))) (p : UnitTorus × UnitTorus) :
    Bound ν₀ n (entrySizeRatio (h.contact hj.le ht) p (Real.exp t))
      (firstScale q M C/Real.sqrt A) := by
  let a := h.contact hj.le ht
  let f := physicalHeatVector (L:=1) (ratioCold a)
  have he : a.S = Real.exp t^2 := h.true_arc_time hj.le ht
  have hp := s.pos
  have hs := a.positive
  have hu : a.S ≤ 1 := h.shot_unit hj ht
  have hb : a.S ≤ M*s.startTime := he.le.trans hτ
  have hx := cold_norm a hu p.1
  have hy := cold_norm a hu p.2
  have hD := coldNorm_nonneg
  have hq := q.beta
  have hP : 0 ≤ q.setup.potential := by
    have := q.setup.nonneg
    have := q.setup.ratio
    unfold Setup.potential
    positivity
  have h₀ := s.startTime_pos
  let L := 1+q.setup.potential*M/β
  have hL : 0 < L := by unfold L; positivity
  let D := Real.exp t^6*(coldNorm/a.S*L)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ((hv (f p.2)).weighted hd (entry_measRatio a p _).aestronglyMeasurable ?_).mono ?_
  · filter_upwards with z
    have hz : ‖a.b.V z‖ ≤ q.setup.potential/s.startTime := h.bounded hj.le (restore W z)
    have h₁ := initial_field a q.beta z h₀ hP hb hz (f p.2)
    have hg : a.b.V z = s.potentialAt j w z := (h.potential j z).symm
    rw [hg] at h₁
    unfold entrySizeRatio physicalHeatSmoothedKernel
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp t^6 * ‖⟪f p.1, a.field z (f p.2)⟫_ℂ‖)]
    exact (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul hx h₁ (norm_nonneg _) (by positivity))) (by positivity)).trans_eq (by unfold D L f; ring)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (by positivity)) hd).trans ?_
  have h₁ : a.S/s.startTime ≤ M := (div_le_iff₀ h₀).mpr hb
  calc
    _ = coldNorm*L*coldNorm*C/Real.sqrt A*(a.S/s.startTime) := by
      unfold D
      rw [show Real.exp t^6 = a.S^3 by rw [he,← pow_mul]]
      field_simp <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by unfold firstScale L;ring)
end Critical.Shield.Method.Vary.Gauge.Room
end
