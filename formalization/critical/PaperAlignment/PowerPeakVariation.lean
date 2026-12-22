import PaperAlignment.PowerPeakModulus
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


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green
local notation "PT" => UnitTorus × UnitTorus

theorem bilinear_difference {T : Op} {a b c d : UV} {C E B : ℝ} (hT : ‖T‖ ≤ C)
    (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B)
    (ha : ‖a-c‖ ≤ E) (hd : ‖b-d‖ ≤ E) :
    ‖⟪a,T b⟫_ℂ‖ ≤ ‖⟪c,T d⟫_ℂ‖ + 2*(E*(C*B)) := by
  have he : 0 ≤ E := (norm_nonneg _).trans ha
  have hh : 0 ≤ B := (norm_nonneg _).trans hb
  have hp : 0 ≤ C := (norm_nonneg _).trans hT
  refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl ?_)
  rw [norm_sub_rev,show ⟪a,T b⟫_ℂ - ⟪c,T d⟫_ℂ = ⟪a-c,T b⟫_ℂ + ⟪c,T (b-d)⟫_ℂ by
    rw [inner_sub_left,map_sub,inner_sub_right];abel]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul ha
      ((T.le_of_opNorm_le hT b).trans (mul_le_mul_of_nonneg_left hb hp)) (norm_nonneg _) he))
    ((norm_inner_le_norm _ _).trans (mul_le_mul hc
      ((T.le_of_opNorm_le hT (b-d)).trans (mul_le_mul_of_nonneg_left hd hp)) (norm_nonneg _) hh))).trans_eq
       (by ring))

def movingSize (q : Plan β) (M : ℝ) : ℝ :=
  7684*coldNorm^2*((1+q.setup.potential*M/β)*q.setup.potential*M)

theorem moving_size (h : s.Room w) (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    (hM : 0 < M) (hτ : Real.exp t^2 ≤ M*s.startTime) {δ : ℝ} (hd : δ ≤ 1)
    (p p' : PT) (h₁ : dist p.1 p'.1 ≤ δ*Real.sqrt heatRatio*Real.exp t)
    (h₂ : dist p.2 p'.2 ≤ δ*Real.sqrt heatRatio*Real.exp t) (z : ℕ → Ω) :
    let a := h.contact hj.le ht
    entrySizeRatio a p (Real.exp t) z ≤ entrySizeRatio a p' (Real.exp t) z + movingSize q M *δ := by
  intro a
  have he : a.S = Real.exp t^2 := h.true_arc_time hj.le ht
  have hs : Real.sqrt a.S = Real.exp t := by rw [he, Real.sqrt_sq (Real.exp_pos _).le]
  have hu : a.S ≤ 1 := h.shot_unit hj ht
  have hf := h.balanced_field hj ht hM hτ z
  dsimp only at hf
  have hp := a.positive
  have hh := bilinear_difference hf (cold_norm a hu p.2) (cold_norm a hu p'.1)
    (cold_delta a hu hd p.1 p'.1 (by rw [hs]; exact h₁)) (cold_delta a hu hd p.2 p'.2 (by rw [hs]; exact h₂))
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ Real.exp t^6)).trans_eq ?_
  rw [mul_add]
  refine congrArg₂ (·+·) rfl ?_
  rw [show Real.exp t^6 = a.S^3 by rw [he,← pow_mul]]
  unfold movingSize
  field_simp
  <;> ring
end Critical.Shield.Method.Vary.Gauge.Room
end
