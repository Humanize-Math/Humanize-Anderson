import Critical.TangentThirdWeighted


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextIntervalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {μ} {D g H R : ℝ} {a : RealAxis.HeatSymbol} {W : ℝ → Channels Ω}
open Set

/-- The diagonal input contains a better estimate only for the zero
frequency of the mean. Higher tangent modes do not enter the disconnected
part of the variance source. -/
structure PieceAt (μ : Measure Ω) (D g H M t : ℝ) (V : Channels Ω) : Prop where
  balanced : Balanced μ V
  rows : ∀ k l, Quote μ V (radiusTime t) D g H k l
  zero : radiusTime t*‖avg μ (V 0 0).value‖ ≤ D*g^2
  zero' : radiusTime t*‖avg μ (V 0 0).tangent‖ ≤ D*(M+g*H)

def bill (g H M : ℝ) := g^3*H + g^2*M

theorem PieceAt.lower {V : Channels Ω} (h : PieceAt μ D g H M t V)
    (hm : 0 ≤ M) :
    radiusTime t*‖lowerOrders μ V 0‖ ≤ 4*D^2*bill g H M := by
  have ht := h.rows 0 0
  refine (scalar_low h.zero ht.second h.zero' ht.second').trans ?_
  unfold bill
  linarith only [show 0 ≤ D^2*g^2*M by positivity]

theorem loopCost_nonneg (hd : 0 ≤ D) : 0 ≤ loopCost D := by
  have := Stay.traceMass_nonneg
  unfold loopCost
  positivity

theorem time_order (h : r ≤ t) : radiusTime r ≤ radiusTime t :=
  pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h) _

theorem differential {f v : ℝ → ℂ} (ht : s ≤ t)
    (hf : ∀ z ∈ Icc s t, HasDerivAt f (v z) z)
    (hb : ∀ z ∈ Icc s t, ‖v z‖ ≤ C) :
    ‖f t-f s‖ ≤ C*(t-s) := by
  have hh := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hf z hz).differentiableAt)
    (C:=C) (fun z hz => by rw [(hf z hz).deriv];exact hb z hz)
    (show s ∈ Icc s t from ⟨le_rfl,ht⟩) (show t ∈ Icc s t from ⟨ht,le_rfl⟩)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)] using hh

structure Smooth (μ : Measure Ω) (a : RealAxis.HeatSymbol) (W : ℝ → Channels Ω)
    (D g H M s t : ℝ) : Prop where
  valid : s ≤ t
  points : ∀ u ∈ Icc s t, PieceAt μ D g H M u (W u)
  third_eq : ∀ k, ∀ u ∈ Icc s t,
    HasDerivAt (fun z => third μ (W z) k) (transport μ a u (W u) k) u
  variance_eq : ∀ u ∈ Icc s t,
    HasDerivAt (fun z => variance μ (W z)) (connected μ a u (W u)) u

theorem Smooth.increment (h : Smooth μ a W D g H M s t) (u : ℝ) (hu : u ∈ Icc s t) :
    Price (radiusTime u) ((u-s)*loopCost D*g^3*H) (third μ (W u)-third μ (W s)) := by
  have ht := (h.points u hu).rows 0 0
  have hd := loopCost_nonneg ht.constant
  have hg := ht.coupling
  have hh := ht.tangent
  have hn := sub_nonneg.mpr hu.1
  refine ⟨pos u,by positivity,fun k => ?_⟩
  have hv (v : ℝ) (h₁ : v ∈ Icc s u) := h.points v ⟨h₁.1,h₁.2.trans hu.2⟩
  refine (differential hu.1 (fun v h₁ => h.third_eq k v ⟨h₁.1,h₁.2.trans hu.2⟩)
    (C:=loopCost D*g^3*H*weight (radiusTime u) k) ?_).trans_eq (by ring)
  intro v h₁
  have h₂ := hv v h₁
  have hp := h₂.balanced.weighted h₂.rows a
  exact ((hp.free (time_order h₁.2)).weaken
    (mul_le_of_le_one_left hp.nonnegative ((div_le_one (pos u)).mpr
      (time_order h₁.2)))).bound k

end Critical.Tangent.Cubic
