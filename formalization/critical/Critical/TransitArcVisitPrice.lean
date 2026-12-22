import Critical.TransitArcVisitRates
import Critical.TransitArcVisitSigned

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcVisitOutputInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 690000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}


variable {a₀ : State} {c : ℝ}



/-- In a visit strip the observation loss exp(8γN) can be paid while retaining
the signed tolerance even at the shortest allowed strip. -/
theorem visit_harmonic_budget {b γ κ : ℝ} (hb : 0 < b)
    (hu : γ ≤ 1/1000) (hk : 400000*κ ≤ γ) :
    ∀ᶠ N in atTop, ∀ {A D : ℝ}, N/3 ≤ A → D ≤ Real.exp (-A/32) →
      D*Shot.harmonicPrice b/(radiusTime (-γ*N))^4 + Real.exp (-A) ≤ signedPrice κ N := by
  filter_upwards [eventually_ge_atTop (1000*(Shot.harmonicPrice b + 1)),
    eventually_ge_atTop (0:ℝ)] with N hn hn' A D ha hd
  have hc := Shot.harmonicPrice_nonneg hb
  have hh : Shot.harmonicPrice b + 1 ≤ Real.exp (N/1000) := by
    linarith only [hn,Real.add_one_le_exp (N/1000)]
  have he : Real.exp (-A/32)/(radiusTime (-γ*N))^4 ≤ Real.exp (-(202*κ)*N-N/1000) := by
    rw [radiusTime,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_sub,Real.exp_le_exp]
    push_cast
    linarith only [ha,hn',mul_le_mul_of_nonneg_right hu hn',mul_le_mul_of_nonneg_right hk hn']
  have he' : Real.exp (-A) ≤ Real.exp (-(202*κ)*N-N/1000) := by
    rw [Real.exp_le_exp]
    linarith only [ha,hn',mul_le_mul_of_nonneg_right hu hn',mul_le_mul_of_nonneg_right hk hn']
  have ht := Mass.pos (-γ*N)
  calc
    _ ≤ Real.exp (-A/32)*Shot.harmonicPrice b/(radiusTime (-γ*N))^4 + Real.exp (-A) := by
      exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hc)
        (pow_nonneg ht.le _)) le_rfl
    _ ≤ Real.exp (-(202*κ)*N-N/1000)*(Shot.harmonicPrice b+1) := by
      rw [mul_add,mul_one,mul_div_right_comm]
      exact add_le_add (mul_le_mul_of_nonneg_right he hc) he'
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,sub_add_cancel,signedPrice]

def Station.transported (z : Station W φ m B γ N n) (h : z.gauge.Room w)
    (v : Input) : Prop :=
  ∃ (U : (ℕ → Ω) → UnitTorusOperator) (D : ℝ),
    z.shot.FixedTransport h U ∧ z.shot.Points h v U D ∧ 0 ≤ D ∧ D ≤ Real.exp (-(n:ℝ)/32)

theorem visit_moved (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hc : ∀ᶠ N in atTop, Core W φ m.half B J V N)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hv : 0 ≤ V) (hb : 4*d.s.β ≤ γ) (hu : γ ≤ 1/1000) (hk : 400000*κ ≤ γ) :
    ∀ᶠ N in atTop, ∀ {M L a b : ℝ} {n : ℕ} {w : Input},
      Visit W φ m B J V N M L n a b w → w.1 ∈ Ioo a b →
      ∀ (z : Station W φ m B γ N n) (hw : ∀ᶠ u in 𝓝 w, z.gauge.Room u)
        {c : ℝ} {a₀ : State}, PhysicalColumn W φ m B M c n w a₀ →
        z.transported hw.self_of_nhds (direction a₀) →
        z.shot.HarmonicSigned hw.self_of_nhds (direction a₀) (signedPrice κ N) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Gauge.account W φ m.half B)
  have hγ : 0 < γ := by linarith only [hb,s.beta]
  filter_upwards [eventually_ge_atTop (12:ℝ),eventually_ge_atTop (3*U),
    visit_safe m hg hc hclip hv hb, visit_harmonic_budget (half_pos s.beta) hu hk,
    strip_time hγ (half_pos (half_pos s.beta)),
    eventually_ge_atTop (3*Shot.transportStart (d.s.β/2/2))]
    with N hn hn' hr he ht hu' M L a b n w h hi z hw c a₀ hp hm
  have h₀ : 0 < N := by linarith only [hn]
  have h₁ := (h.scale_range (by linarith only [hn])).1
  have h₂ : -(n:ℝ) ≤ -γ*N := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hu h₀.le,h₀]
  have ha := hU _ (show U ≤ (n:ℝ) by linarith only [hn',h₁]) z.gauge
  obtain ⟨V',D,htr,hp',hd,hd'⟩ := hm
  rw [Shot.visit_time] at ht
  exact z.shot.harmonic_signed_of_transport hw.self_of_nhds ha h₂ ht hw
    (h.physical_norm hi hn hp) (hr h hi z hw.self_of_nhds)
    (by linarith only [h₁,hu']) htr hp' hd (he h₁ hd')

end Batch
end Critical.Shield.Method.Vary
