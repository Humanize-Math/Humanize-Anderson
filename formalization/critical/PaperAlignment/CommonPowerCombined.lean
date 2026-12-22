import PaperAlignment.CommonPowerPairs
import PaperAlignment.CommonPowerCut

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerCombinedTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Alarm.OffBall.Source Alarm.OffBall.Source.Arc
open Alarm.Mass.Force
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonPowerCombinedTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



variable {ε U : ℝ}

def loss (β C : ℝ) := 2*4^8*variationCost β*2*C

theorem scalar_combine {T X : ℝ} (hw : 0 < w)
    (h : (w^2)^6*|X| ≤ 2*(2*(2*(T*w)))^8*
      ((w^2)^6*(variationCost β*ε)*(2*(C*w^4*(D/w^6)^2))) +
        A*Real.exp (-(γ/2)*T)*(U*w^12)) :
    X ≤ loss β C*T^8*ε*D^2 + A*U*Real.exp (-(γ/2)*T) := by
  apply (le_abs_self _).trans
  apply le_of_mul_le_mul_left _ (show 0 < (w^2)^6 by positivity)
  refine h.trans_eq ?_
  unfold loss
  field_simp
  ring

theorem power_estimate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hprof : m.Profiles) :
    ∃ C A γ : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 < γ ∧ ∀ᶠ M in atTop,
    ∀ (s : Gauge W φ m B M) {J : ℝ} {x : Trajectory.Body} {i : ℕ} {t : ℝ}
      {y : Contact (Space Ω) β},
      Trajectory.Body.Safe β J M x → Face (s.sample x) t i → Solution (s.sample x) i t y →
      y.a.ω = matrixSymbol (G x) →
      ∀ p v : Reference y, v.G = G x → ∀ {d D T : ℝ}, 0 ≤ d → d ≤ 1 →
      (∀ i j, |G x i j - p.G i j| ≤ d) → 0 < T →
      Arc.Entries (supply P) 2 (peeling t) (Real.exp t) y.field D →
      variance (p.measureAt p.G 0 - v.measureAt v.G 0) (supply P) ≤
        C*T^8*d*D^2 + A*Real.exp (-(γ/2)*T) := by
  obtain ⟨A,γ,hA,hγ,h⟩ := delta_fall W φ m B hprof zero_lt_one le_rfl (le_refl 0) zero_lt_one
  obtain ⟨U,hU,hu⟩ := cut_integral (μ := supply P) hγ
  obtain ⟨C,hC,hc⟩ := Arc.convolution
  refine ⟨loss β C,A*U,γ,by unfold loss variationCost; positivity,by positivity,hγ,?_⟩
  filter_upwards [h] with M hm
  intro s J x i t y hx hf hy ha p v hv d D T hd hd' he hT hE
  have hw := Real.exp_pos t
  have hs : y.S = Real.exp t^2 := by rw [←hy.time]; rfl
  have ht : 0 < y.S/16 := by have := y.positive; positivity
  have hv' : v.heat = y.a := by
    have hh : v.heat.ω = y.a.ω := by rw [ha,←hv]; rfl
    generalize v.heat = a at hh ⊢
    generalize y.a = b at hh ⊢
    cases a with | mk x hx hx' =>
      cases b with | mk y hy hy' =>
        change x = y at hh
        subst y
        rfl
  have hE' : Arc.Entries (supply P) 2 ht (Real.exp t) y.field D := by
    rw [←hy.time] at hE
    rw [←hy.time]
    exact hE
  have hh (i j) : |p.G i j - v.G i j| ≤ d := by rw [hv,abs_sub_comm]; exact he _ _
  have hi := spread_mixed p v hy.short hd hh
  have hj := hm s hx hf hy hy.short p v hd hh
  rw [Real.rpow_zero,one_pow,mul_one] at hj
  have hk := (constant_meas p.changed).sub (constant_meas v.changed)
  have hl := hu hw hT hA hi hj
  have hb := spread_average p v hv' (cube x hx.matrix) ha hd hd' he hv hy.short ht P hw (hc hw) hE'
  have hn := hl.trans (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl)
  rw [variance_delta _ hi hk y.positive (mass_difference (hσ := zero_lt_one) (hu := le_rfl)
    p v hy.unit),Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg y.positive.le 6),
    hs] at hn
  rw [measure_zero p hx.matrix ha,measure_zero v hx.matrix ha]
  exact scalar_combine hw hn

end Comparison
end Critical.Shield.Reset
