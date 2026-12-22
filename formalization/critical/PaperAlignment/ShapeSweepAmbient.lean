import Critical.TangentFlowPulseAmbient
import PaperAlignment.ShapeSegment

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open TwoLoop.Return.FinitePart (segment)
open scoped FixedMass NNReal InnerProductSpace
local instance shapePulseConeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

private theorem slot_shape_form {Z : Type} [MeasurableSpace Z] (p : Modes.Sample Z)
    {r R ε : ℝ} {x : UnitTorus} {z z' : Z}
    (hu : ∀ f : UnitTorusL2, Inside f x R → r^2*‖p.V z f-p.V z' f‖ ≤ ε*‖f‖) :
    FormError (p.A z) (p.A z') (r^2) ε (testing R x) := by
  intro u h
  rw [Screen.form,Screen.form,← Complex.sub_re,← inner_sub_left,p.apply,p.apply,
    add_sub_add_left_eq_sub,Screen.mass]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _)) (sq_nonneg _)).trans ?_
  rw [← mul_assoc, sq ‖(u:UnitTorusL2)‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu u h) (norm_nonneg _)

theorem segment_pulse_cone (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B : ℝ)
    {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1/4) :
    ∃ D C c : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ A in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w),
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    ∀ {t : ℝ} (ht : 0 < t), t = α*time (-y) →
      let r := Real.sqrt (time (-y))
      PulseCone (h.readTape hj.le hy) ht r D C c := by
  obtain ⟨D,_,c,hD,hH,hc,h₁⟩ := flexible_actions hprof
  have hb : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨U,κ,hU,hκ,h₂⟩ := Mass.kernel_exponential ha q.beta hb
  obtain ⟨V,γ,hV,hγ,h₃⟩ := Contact.pulse_comparison ha q.beta hb hH hc
  refine ⟨D,U+V,min κ γ,hD,by positivity,by positivity,?_⟩
  filter_upwards [h₁,small_sections q.setup.beta,fits q.setup (2*Real.pi)] with A hN hn hf
  intro tₛ htₛ s w h j hj y hy t ht het r
  let a := h.readTape hj.le hy
  let u := s.grid.onArc hj.le hy
  have hw : 0 < r := Real.sqrt_pos.mpr (time_pos (-y))
  have he : a.S=r^2 := (Real.sq_sqrt (time_pos (-y)).le).symm
  obtain ⟨hu,hπ⟩ := hn _ u.short
  change r ≤ 1 at hu
  have ht₀ : s.grid.t j ≤ r^2 := u.before.trans_eq he
  have htime : t = α*r^2 := het.trans (congrArg (α*·) he)
  have hshort : 4*t ≤ 1 := by
    have hu' := mul_le_mul ha' (pow_le_one₀ hw.le hu (n := 2)) (sq_nonneg _) (by norm_num)
    linarith only [htime,hu']
  have hp (z : Critical.Shield.Method.Tape j) : Decay.Prepared (a.b.V z) r heatCost :=
    tape_cost_closed h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 j s.width s.rolling_good j hj.le hw ht₀ z
  constructor
  · intro z x v
    have h₄ := h₂ hw hu hπ ht htime hshort h.cube (a.medium h.cube z rfl he) (hp z) x v
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ r^6)).trans ?_
    rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 6 hw.ne'),neg_mul]
    exact mul_le_mul (le_add_of_nonneg_right hV.le)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (min_le_left _ _) (div_nonneg dist_nonneg hw.le)))) (Real.exp_pos _).le (by positivity)
  · intro R hR z z' x hx v
    have hr := ((mul_pos (zero_lt_one.trans_le hD) hw).trans_le hR).le
    have ht₁ : r^2 ≤ 2*s.grid.t (j+1) := he.symm.trans_le (u.after.trans (mul_le_mul
      (by linarith only [q.setup.small]) (s.grid.step j hj).1 (s.grid.pos _).le (by norm_num)))
    have hfit : Fits q.setup A ⌊A⌋₊ (2*Real.pi) := by
      have hh := hf (record s.pos 0).i (record_length s.pos 0).ge
      rwa [record_length] at hh
    have h₄ := hN h.data.i s.grid h.data.kinetic h.cube s.rolling_good.2.1.1 s.width
      s.rolling_good hfit rfl h.standard j hj (h.read_clip j) hw ht₀ ht₁ hR hx
    refine (h₃ hw hu hπ ht htime hshort h.cube a rfl he z z' (hp z) (hp z') hr
      (slot_shape_form a.b h₄)).trans ?_
    exact mul_le_mul (le_add_of_nonneg_left hU)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (min_le_right _ _) (div_nonneg hr hw.le)))) (Real.exp_pos _).le (by positivity)


open Alarm.OffBall
open Tangent.Even Cubic.Warm

theorem segment_ambient (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B : ℝ) :
    ∃ D C c : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ A in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w),
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.data.i.ε^2 ≤ radiusTime y →
    ∀ {N θ f d G : ℝ}, 1 ≤ N → 0 ≤ θ → f ≤ c → D ≤ d → 0 ≤ G →
      C ≤ (radiusTime y)^3*(G*N^d) →
    ∀ (U : (ℕ → Ω) → Op) (a : ℝ) (v : Input) (p : Ends),
      SlotLocal W (h.adjustedForm U a hj.le hy v (Cubic.Warm.sample p)).value p
        N θ f d (radiusTime y) G := by
  obtain ⟨D,C,c,hD,hC,hc,h₁⟩ := segment_pulse_cone W φ ψ m hprof B
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  let D' := max D (max (Critical.TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩).radius 2)
  have hD' : D ≤ D' := le_max_left _ _
  refine ⟨4*D',C,c/4,by linarith only [hD,hD'],hC,by positivity,?_⟩
  filter_upwards [h₁] with A hA tₛ htₛ s w h j hj y hy hu N θ f d G hn hθ hf hd hg hcost U a v p
  have he : time (-y) = radiusTime y := by rw [time,neg_neg];rfl
  have ht : 0 < radiusTime y/32 := by have := Alarm.Mass.pos y; positivity
  have he' := hA htₛ h hj hy ht (by rw [he]; ring)
  dsimp only at he'
  rw [he] at he'
  have hr : h.data.i.ε^2 ≤ time (-y) := hu.trans_eq he.symm
  have hp := h.read_padding hj hy hr
  rw [he] at hp
  have he'' : PulseCone (h.readTape hj.le hy) ht (Real.sqrt (radiusTime y)) D' C c :=
    ⟨he'.size,fun hR => he'.localize
      ((mul_le_mul_of_nonneg_right hD' (Real.sqrt_nonneg _)).trans hR)⟩
  refine PulseCone.locality h (hj := hj) he'' (Alarm.Mass.pos _) (hD.trans hD') hc hC
    (by linarith only [hf]) hd (hp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.sqrt_nonneg _))) hn hθ hg hcost p _ ?_
  intro z
  rw [h.pulse_read,h.pulse_field]

end Room
end Gauge
end Critical.Shield.Method.Vary
