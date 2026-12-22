import Critical.ShortSpatialScale

/-! No additional inactivity hypothesis is required for the terminal
defect. The thermal spread is absorbed inside the ball associated
to each layer, including the final one. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))

variable (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "τ" => (volume : Measure UnitTorus)
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (spatialLaw hw : Measure UnitTorus)

variable {y y' hw h₁ z} {ω : Ω × ℝ} {K c : ℝ}

theorem Quiet.terminal (h : y.Quiet y' ω) (hw : 0 < w)
    (i : ℕ) (hi : y.m ≤ i) (hi' : i < b.layers.k) (u : UnitTorusL2)
    (hu : ∀ᵐ x ∂τ, x ∉ inputBall N w → u x = 0) :
    (b.layers.layer i).K (fun _ => true) ω ((b.layers.layer i).Φ u) = 0 := by
  let r := Real.sqrt (b.layers.layer i).t
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hn := b.param.hn
  have hm := mul_le_mul (pow_le_pow_right₀ hn (by decide : 3 ≤ 4))
    (h.radii i hi hi') hw.le (show 0 ≤ N^4 from by positivity)
  have he : r ≤ N^4*r := le_mul_of_one_le_left hr (one_le_pow₀ hn)
  have hs : ∀ x ∉ outerBall N r, ∀ v ∈ inputBall N w, r/10 ≤ dist x v := by
    intro x hx v hv
    have hh : 48*(N^4*r) < dist x 0 := lt_of_not_ge hx
    have hd : dist v 0 ≤ N^4*r := (show dist v 0 ≤ N^3*w from hv).trans hm
    linarith only [hh,hd,he,hr,dist_triangle x v 0]
  obtain ⟨run,-⟩ := y.run ω
  exact h.wide i hi' _ (((run.truncated i hi').spread measurableSet_closedBall
    measurableSet_closedBall hs).vanish u hu)

def LiftSize (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) (ω : Ω × ℝ)
    (K c : ℝ) : Prop :=
  (2*Real.sqrt traceC+1)*WeightedSize w c (y.lift hw h₁ z ω) ≤ K

local notation "pay" => Payment (b.layers.k:ℝ) b.layers.B b.layers.δ K c N

def LiftSize.defect (h : y.LiftSize hw h₁ z ω K c) (hq : y.Quiet y' ω)
    (hp : pay) (hl : Real.exp (-N) ≤ w) (hc : 0 < c) : y.Defect hw h₁ z ω K := by
  let u := (y.lift hw h₁ z ω : UnitTorusL2)
  refine ⟨WeightedSize w c u,c,envelope w c,priced w c u,inputBall N w,measurableSet_closedBall,
    (envelope_cont hw c).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    priced_mem hw c u,.of_forall (priced_eq hw c u),envelope_l2 hw hc,le_rfl,
    .of_forall (envelope_out hw hc b.param.hn),hq.terminal hw,hp.end_cost hl,h⟩

def TestSize (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) (ω : Ω × ℝ)
    (K c : ℝ) : Prop :=
  WeightedSize w c (quarter w z ((y.random hw h₁ z).V ω (y.random hw h₁ z).ψ)) ≤ K

theorem TestSize.input (h : y.TestSize hw h₁ z ω K c) (hp : pay)
    (hl : Real.exp (-N) ≤ w) (hc : 0 < c) (hk : 0 < K) : y.InputTail hw h₁ z ω K := by
  unfold TestSize at h
  unfold InputTail
  have he := priced_out hw hc b.param.hn _ h
  refine le_trans (le_of_eq (congrArg Real.sqrt (integral_congr_ae ?_)))
    (he.trans (hp.start_cost hl hk))
  filter_upwards [ae_restrict_of_ae (y.input_ae hw h₁ z ω)] with x hx
  exact congrArg (fun v : ℂ => ‖v‖^2) hx.symm

end Critical.ShortTest.ShortAt
