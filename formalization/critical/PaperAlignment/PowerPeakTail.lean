import PaperAlignment.PowerPeakWeights
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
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



open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green Tangent.Even

theorem finite_peak_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hM : 0 < M) (hJ : 0 ≤ J)
    (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {R T : ℝ},
      Trajectory.Body.Safe β J A x → Inward (s.sample x) P R T →
      Through (s.sample x) P (-β*A) R →
      ∀ {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
      Real.exp t^2 ≤ M*s.startTime → ∀ p : UnitTorus × UnitTorus,
      (ν₀).real {z | d < entrySizeRatio (h.contact hj.le ht) p (Real.exp t) z}
        ≤ Real.exp (-c*A) := by
  obtain ⟨D,hD,hfoo⟩ := φ.exists_initialNoiseTest_scale
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt M (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  have h₀ := q.setup.nonneg
  have hb := q.beta
  let C := (8*D + 64*J) + K*q.setup.M
  have hC : 0 ≤ C := by unfold C; positivity
  have hP : 0 ≤ q.setup.potential := by
    have := q.setup.ratio
    unfold Setup.potential
    positivity
  have hu : 0 ≤ firstScale q M C := by
    have := coldNorm_nonneg
    unfold firstScale
    positivity
  let η := (d*Real.exp (-1))/(firstScale q M C+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨c,hc,hw⟩ := peak_weight q hη
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hw,
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))] with A ha hcost he
  intro s x h R T hx hi ht j t hj hy hτ p
  obtain ⟨n,hn,hn₁,hn₂,hn₃,hn₄⟩ := hcost
  have hp := s.pos
  have hl : h.data.i.length = A := by rw [data,record_length];simp
  rw [← hl,show Real.exp h.data.i.length = 1/h.data.i.ε from Real.exp_log
    (one_div_pos.mpr h.data.i.positive),lt_div_iff₀ h.data.i.positive,mul_comm] at he
  have hpr := h.peak_potential hx hi ht hj.le hn hη hn₄ hD hJ ha (hfoo _ h.data.i.positive he)
  have hj' := h.finite_steps hj hy hK hτ
  have hbound : barePrice n D J + j*q.setup.M*η*Real.sqrt A ≤ C*(η*Real.sqrt A) := by
    unfold barePrice C
    have hj₁ : (j:ℝ) ≤ K := Nat.cast_le.mpr hj'.le
    linarith only [mul_le_mul_of_nonneg_right hn₃ hD,mul_le_mul_of_nonneg_right hn₂ hJ,
      mul_le_mul_of_nonneg_right hj₁ (show 0 ≤ q.setup.M*η*Real.sqrt A by positivity)]
  have he' := first_kernel h hj hy hM hτ (show 0 ≤ C*(η*Real.sqrt A) by positivity)
    (fun u => (hpr u).mono (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      hbound (mul_nonneg (Real.sqrt_nonneg _) s.startTime_pos.le)) (norm_nonneg _))) p
  have hscale : firstScale q M (C*(η*Real.sqrt A))/Real.sqrt A ≤ d*Real.exp (-1) := by
    calc
      _ = firstScale q M C * η := by unfold firstScale; field_simp <;> ring
      _ ≤ (firstScale q M C+1)*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  refine (tail_relative (by omega) hd (he'.mono hscale)).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith only [hn₁,Nat.cast_nonneg (α:=ℝ) n]
end Critical.Shield.Method.Vary.Gauge.Room
end
