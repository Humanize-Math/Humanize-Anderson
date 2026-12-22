import Critical.TransitArcScalarThreeBound
import Critical.TransitArcScalarVelocityBound
import Critical.TransitArcScalarLag

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


theorem norm_three {w x y z u : ℂ} {i : ℕ} {W c : ℝ} (hn : Wide N)
    (hw : 0 ≤ W) (hc : 0 ≤ c)
    (h₁ : ‖w-x‖ ≤ c*(cornerCost N r t (i+2)*W))
    (h₂ : ‖y-z‖ ≤ c*(cornerCost N r t (i+2)*W))
    (h₃ : ‖(z+x)-u‖ ≤ c*(cornerCost N r t (i+2)*W)) :
    ‖(w+y)-u‖ ≤ c*(cornerCost N r t i*W) := by
  rw [show w+y-u = (w-x)+(y-z)+(z+x-u) by ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    h₃).trans ?_)
  have ha := corner_absorb (r:=r) (t:=t) hn (show i+1 ≤ i+2 by omega)
    (show 3 ≤ H by linarith only [hn.2.1])
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hc hw)]

theorem defect_of_terms (hn : Wide N) (hs : 0 < σ)
    (hl : ‖L‖ ≤ 1) (hu : radiusTime t ≤ 1/N)
    (hb : Size μ V N σ) (ht : ThirdCap μ V N σ r t)
    (hp : Products μ a V t σ L (residual N r t/8))
    (k : I) (hm : MeanError μ a V N σ r t L k) (hq : PairError μ a V N σ r t L k) :
    Defect μ a V N σ r t L k := by
  let b := base μ V
  let v := mark μ V σ
  let β := growth μ a t V
  let ν := response μ a t V σ
  let s := radiusTime t
  let X := principal s b v σ L k
  let Y := kineticPart s b σ L k
  obtain ⟨hg,hv⟩ := scalar_velocity hn hs hl hb ht hp
  obtain ⟨h₀,h₁⟩ := lag_bound hn (pos t) hu hl hb.1 hb.2 hg hv k
  obtain ⟨h₂,h₃⟩ := principal_balance s b v β ν σ L k
  have hw := (weight_pos (pos t) k).le
  have ha : ‖X.1 + Y.1 - (plainSlope s b β k:ℂ)‖ ≤ cornerCost N r t 124*weight s k := by
    change ‖(X+Y).1-_‖ ≤ _
    rw [show (X+Y).1 - (plainSlope s b β k:ℂ) = _ from h₂,Complex.norm_real,Real.norm_eq_abs]
    exact h₀
  have hd : ‖X.2 + Y.2 - (σ:ℂ)*markedSlope s b v β ν L k‖ ≤
      σ*(cornerCost N r t 114*weight s k) := by
    change ‖(X+Y).2-_‖ ≤ _
    rw [show (X+Y).2 - (σ:ℂ)*markedSlope s b v β ν L k = _ from h₃,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h₁ hs.le
  constructor
  · have add_one {x y : ℝ} (h : x ≤ y) : x ≤ 1*y := by rwa [one_mul]
    have hh := norm_three (i:=122) (r:=r) (t:=t) hn hw zero_le_one
      (add_one hm.1) (add_one hq.1) (add_one ha)
    rw [one_mul] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  intro he
  exact (norm_three (i:=112) hn hw hs.le (hm.2 he) hq.2 hd).trans
    (le_add_of_nonneg_right (by positivity))

end Critical.Tangent.Cubic.Feed.Scalar
