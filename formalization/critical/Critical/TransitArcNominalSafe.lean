import Critical.TransitArcNominal
import Critical.TransitArcMassPrice
import Critical.TransitArcRate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripArcRegularFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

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

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N


/-- Safety at the common sampling time. This also covers a visit coming from
the strip immediately to the left of an integer. -/
def NominalSafe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J γ N R : ℝ) : Prop :=
  ∀ {M : ℝ}, M ∈ Icc (N/2) (4*N) → ∀ (z : Station W φ m B γ N ⌊M⌋₊)
    {w : Input}, M = -w.1 → Trajectory.Body.Safe (d.s.β/2) J M w.2.1 →
    (∀ᶠ u in 𝓝 w, z.gauge.Room u) ∧
    ((∀ g : Gauge W φ m.half B M, Through (g.sample w.2.1) P (-γ*N) R) →
      ∀ hw : z.gauge.Room w, (ν₀).real (hw.safe (z.gauge.grid.firstFace (-γ*N)))ᶜ ≤
        Real.exp (-(crudePrice m.half+2)*(⌊M⌋₊:ℝ)))

theorem nominal_safe (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hc : ∀ᶠ N in atTop, Core W φ m.half B J R N)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hj : 0 < J) (hb : 2*d.s.β ≤ γ) :
    ∀ᶠ N in atTop, NominalSafe W φ m B J γ N R := by
  obtain ⟨T,ht⟩ := hclip
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hc.and (hg.and
    ((eventually_ge_atTop T).and ((eventually_ge_atTop |s.half.setup.loss.K|).and
    (Gauge.rooms_of_safe W φ m.half B J hg hj)))))
  filter_upwards [eventually_ge_atTop (6:ℝ),eventually_ge_atTop (3*U)]
    with N hn hN M hm z w he hs
  subst M
  have hp : 0 < N := by linarith only [hn]
  have hw : 0 ≤ -w.1 := by linarith only [hp,hm.1]
  have h₀ : U ≤ N/3 := by linarith only [hN]
  have hl := (nominal_range hn hm).1
  have h₁ := h₀.trans hl
  have h₂ := Nat.floor_le hw
  obtain ⟨hT,hK,hr⟩ := (hU _ h₁).2.2
  refine ⟨hr z.gauge h₂ (by rw [Nat.floor_natCast]; exact (Nat.lt_floor_add_one _).le) hs,?_⟩
  intro h hw'
  obtain ⟨g⟩ := (hU _ (h₁.trans h₂)).2.1
  have hy : -γ*N ≤ -(d.s.β/2)*(-w.1) := by
    linarith only [mul_le_mul_of_nonneg_right hb hp.le,mul_le_mul_of_nonneg_left hm.2 s.beta.le]
  have he := (hU _ h₀).1 z.gauge hl hw' g h₂ (by rw [Nat.floor_natCast]) hs z.shot hy (h g)
  refine hw'.safe_price z.shot.bound hK ?_ he
  have hlen : hw'.data.i.length = -w.1 := record_length hw'.pos w.2.1
  refine (ht hw'.data.i (hT.trans (h₂.trans hlen.ge)) hw'.data.size.strength).trans
    (Real.exp_le_exp.mpr ?_)
  rw [show crudePrice m.half+2+1 = crudePrice m.half+3 by ring]
  exact mul_le_mul_of_nonpos_left (h₂.trans hlen.ge)
    (by linarith only [crudePrice_ge m.half,abs_nonneg m.half.badRate])

end Batch
end Critical.Shield.Method.Vary
