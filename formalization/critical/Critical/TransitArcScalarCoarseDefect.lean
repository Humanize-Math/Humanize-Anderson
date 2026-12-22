import Critical.TransitArcScalarCoarseCosts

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


structure Central (μ : Measure Ω) (V : Channels Ω) (N σ t : ℝ) : Prop where
  plain : radiusTime t*‖Z μ V 0‖ ≤ 1/Origin.root N^99
  marked : radiusTime t*‖Feed.B μ V 0‖ ≤ σ/Origin.root N^29

theorem Central.rates (hn : Wide N) (hs : 0 < σ)
    (hu : Size μ V N σ) (ht : ThirdCap μ V N σ r t)
    (h : Central μ V N σ t)
    (hq : line μ V 0 0 = central (base μ V) (mark μ V σ) σ)
    (a : RealAxis.HeatSymbol) :
    |growth μ a t V| ≤ cornerCost N r t 91 ∧
    |response μ a t V σ| ≤ cornerCost N r t 17 := by
  have he : Feed.plain μ V 0 0 = (base μ V:ℂ) := congrArg Prod.fst hq
  have hb₀ : ‖Feed.plain μ V 0 0‖ ≤ 1/(H)^99 := by
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact hu.1
  have hv₀ := (center_magnitude hs hq).le.trans (mul_le_mul_of_nonneg_left hu.2 hs.le)
  obtain ⟨hb,hv⟩ := coarse_costs hn hs hb₀ hv₀ h.plain h.marked a r
  obtain ⟨hg,hx⟩ := ht.rotations hn hs a
  constructor
  · rw [growth,Complex.add_re]
    exact (abs_add_le _ _).trans ((add_le_add hg hb).trans
      (corner_combine hn (by decide) r t))
  rw [response,Complex.add_re,add_div]
  exact (abs_add_le _ _).trans ((add_le_add hx hv).trans (corner_combine hn (by decide) r t))

theorem defect_of_rates (hn : Wide N) (hs : 0 < σ)
    (hl : ‖L‖ ≤ 1) (hu : radiusTime t ≤ 1/N)
    (hb : Size μ V N σ) (hg : |growth μ a t V| ≤ cornerCost N r t 91)
    (hv : |response μ a t V σ| ≤ cornerCost N r t 17)
    (k : I) (hm : MeanError μ a V N σ r t L k) (hq : PairError μ a V N σ r t L k) :
    Defect μ a V N σ r t L k := by
  let b := base μ V
  let v := mark μ V σ
  let β := growth μ a t V
  let ν := response μ a t V σ
  let s := radiusTime t
  let X := principal s b v σ L k
  let Y := kineticPart s b σ L k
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
