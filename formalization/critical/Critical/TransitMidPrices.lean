import Critical.TransitLevelSigned
import Critical.TransitMidDamped
import Critical.TransitMidPinned

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMidPricesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}



structure MidPrices (g : Gauge W φ m.half B (scale (j+1))) (Z : ℝ) (x : State) (v : Input) : Prop where
  size : ‖v‖ ≤ Real.exp (8*scale (j+1))
  still : ∀ (p : g.Shot (-Critical.Budget.a*Z)) (h : g.Room (-scale (j+1),x,0))
    (F : Fourier → ℝ), RealAxis.Controlled (scale (j+1)) F →
      |p.signedStill h v F| ≤ Real.exp (-(β/40)*scale (j+1))
  scalar : ∀ n, j ≤ n → n ≤ j+1 → ∀ (p : g.Shot (-β*scale n))
    (h : g.Room (-scale (j+1),x,0)), |p.signed h v| ≤ Real.exp (-(β/40)*scale (j+1))

private theorem mid_price_margin (hb : 0 < β) (hu : β ≤ 1) (hn : 2000/β ≤ scale (j+1)) :
    Real.exp (-(β/40)*scale (j+1)) + 5*Real.exp (-scale (j+1)) ≤
      Real.exp (-(β*scale j)/30)/2 ∧
    Real.exp (-(β*scale j)/30)/2 ≤ Real.exp (-(β/200)*scale (j+1)) := by
  have hp := scale_pos j
  have ht := (div_le_iff₀ hb).mp hn
  rw [scale_succ] at ht ⊢
  have h₀ : Real.exp (-(scale j*2)) ≤ Real.exp (-(β/40)*(scale j*2)) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hu hp.le,hp]
  have h₁ : 12 ≤ Real.exp (-(β*scale j)/30 - -(β/40)*(scale j*2)) := by
    linarith only [ht,Real.add_one_le_exp (-(β*scale j)/30 - -(β/40)*(scale j*2))]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h₁
  refine ⟨by linarith only [h₀,h₁],(half_le_self (Real.exp_pos _).le).trans ?_⟩
  apply Real.exp_le_exp.mpr
  linarith only [ht]

theorem MidPrices.derivatives {X Z : ℝ} (h : g.MidPrices Z (levelState j w y f t)
    (levelVelocity j w y f t))
    (hp : g.LevelPoint w y f t) (hs : g.FreeLevel (levelState j w y f t))
    (hn : 2000/β ≤ scale (j+1))
    (hl : g.MidSetup X Z) :
    (∀ F, RealAxis.Controlled (scale (j+1)) F →
      |deriv (g.levelMid w y Z f F) t| ≤ Real.exp (-(β/200)*scale (j+1))) ∧
    ∀ n, j ≤ n → n ≤ j+1 →
      |deriv (g.levelMeter w y f n) t| ≤ Real.exp (-(β*scale j)/30)/2 := by
  obtain ⟨h₁,h₂⟩ := mid_price_margin q.beta (by linarith only [q.short]) hn
  constructor
  · intro F hF
    obtain ⟨p⟩ := hl.shot
    have hu := hl.middle.interval.2.1.trans hl.middle.interval.2.2
    have hh := p.mid_ray hl hF hs.around h.size (hs.rare p hu _)
      ((add_le_add (h.still p _ F hF) (le_refl _)).trans (h₁.trans h₂))
    have he := p.near_mid hl hF hs.around
    have hstep := Trajectory.Ray.read_deriv (f := levelInput j w y f) (t := t)
      (F := g.still Z F) hh.ray he hp.velocity (Real.exp_pos _).le
    exact hstep
  intro n hn' hn''
  have ha : scale (j+1) ≤ 2*scale n := by
    rw [scale_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (scale_mono hn') (by norm_num)
  have hc := mul_le_mul_of_nonneg_left (scale_mono hn'') (by norm_num : (0:ℝ) ≤ 2)
  have hy : -β*scale n ≤ -(β/2)*scale (j+1) := by
    linarith only [mul_le_mul_of_nonneg_left ha q.beta.le]
  have hp' : Nonempty (g.Shot (-β*scale n)) := by
    rw [show -β*scale n = -(β/2)*(2*scale n) by ring]
    obtain ⟨hi,hj⟩ := g.meter_index ha hc
    exact ⟨⟨hi,hj⟩⟩
  obtain ⟨p⟩ := hp'
  obtain ⟨hr,he⟩ := hs.scalar hl.toLarge p hy h.size
    (fun a => (add_le_add (h.scalar n hn' hn'' p a) (le_refl _)).trans h₁)
  have hv := Trajectory.Ray.read_deriv (f := levelInput j w y f) (t := t)
    (F := g.view (-β*scale n)) hr he hp.velocity (by positivity)
  simpa only [levelInput,levelState,levelMeter,view,neg_neg] using hv

end Gauge
end Critical.Shield.Method.Vary
