import PaperAlignment.FixedRate
import PaperAlignment.FixedMoment
import Critical.TransitMomentReading

/-! All close references, one and the same direction. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}


open Alarm.OffBall
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem reference_estimate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {N X : ℝ} (p : s.Shot (-N/100))
      (h : s.Room w), s.Large X N → A ≤ -w.1 → N ≤ A → A ≤ 2*N →
      (∀ᶠ u in 𝓝 w, s.Room u) → h.Exclusion (s.grid.firstFace (-N/100)) (crudePrice m) →
      ∀ {v : State} {d : ℝ}, ‖direction v‖ ≤ Real.exp (8*A) → ‖kinetic v‖ ≤ A^2 →
        d ≤ Real.exp (-A/9) → p.RefMotions h v (Rate (direction v) A d (-N/100)) →
      (ν₀).real (h.safe (s.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) ∧
      ∀ {x₀ : State} (hx₀ : Allows β w x₀), (∀ᶠ u in 𝓝 w, Allows β u x₀) →
        p.AtReference h hx₀ (direction v) (Real.exp (-A/6000)) := by
  obtain ⟨C,hC,hc'⟩ := ref_input_uniform Ω β q.beta
  obtain ⟨T,ht⟩ := hc
  filter_upwards [ref_moment W φ m B,reference_price C,
    eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|,
    eventually_ge_atTop (600:ℝ)] with A hm ha hT hk h₀
  intro s w N X p h b hw hx hy hW he v d hv hv' hd hstep
  have h₁ : -N/100 ≤ -3 := by linarith only [hy,h₀]
  have hs : (ν₀).real (h.safe (s.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) := by
    refine h.safe_price p.bound hk ?_ he
    have hl : h.data.i.length = -w.1 := record_length h.pos w.2.1
    have hh := ht h.data.i (hT.trans (hw.trans hl.ge)) h.data.size.strength
    refine hh.trans (Real.exp_le_exp.mpr ?_)
    rw [show crudePrice m+2+1 = crudePrice m+3 by ring]
    exact mul_le_mul_of_nonpos_left (hw.trans hl.ge)
      (by linarith only [crudePrice_ge m,abs_nonneg m.badRate])
  refine ⟨hs,?_⟩
  intro x₀ hx₀ hnear
  obtain ⟨U,_,hmot,hk⟩ := hstep
  have hmb := hm p h hx₀ hw (by linarith only [hx]) h₁
  have hr := p.ref_local h b hx₀ hnear hx hW hv hs hmot hC (hc' p h h₁ hx₀) hk
    (one_le_pow₀ (n:=27) (by linarith only [h₀] : 1 ≤ A)) hmb
  have hprice := ha hx hy hv' hd
  exact ⟨fun k hk => (hr.field k hk).trans hprice,hr.mixed.trans hprice⟩


end Shot
end Gauge
end Critical.Shield.Method.Vary
