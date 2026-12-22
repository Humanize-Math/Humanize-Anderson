import Critical.ShortSpatialMiddle
import Critical.ShortSpatialDefect

/-! The two spatial cutoff operators can be chosen once for the
whole experiment. Only the kernel on the larger square is sampled. -/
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

local notation "B₀" => cutWeight hw N
local notation "Q₀" => quarter w z
local notation "T₀" => Sides.T Q₀ (B₀)

def middleBall (N w : ℝ) := Metric.closedBall (0:UnitTorus) (N^4*w)
def middleCut (N w : ℝ) := cellProject (middleBall N w) measurableSet_closedBall

structure Region (ω : Ω × ℝ) (K c : ℝ) : Prop where
  levels : Nonempty (Block (T₀) ((d₀).R ω) (y'.upper ω) N K)
  field : Pointwise hw z ((d₀).V ω) (middleBall N w) N K
  exterior : Rows (Lhs (w := w) y' hw z ω (B₀)) (Rhs b hw z (B₀)) (middleCut N w) N K
  distant : y.Distant hw h₁ z ω (T₀) c
  input : y.TestSize hw h₁ z ω K c
  lift : y.LiftSize hw h₁ z ω K c

variable {y y' hw h₁ z} {ω : Ω × ℝ} {K c : ℝ}

theorem Region.bounds (h : y.Region y' hw h₁ z ω K c) (hq : y.Quiet y' ω)
    (hp : Payment (b.layers.k:ℝ) b.layers.B b.layers.δ K c N)
    (hl : Real.exp (-N) ≤ w) (hc : 0 < c) (hk : 0 < K) :
    y.BoxBounds y' hw h₁ z ω (y.spatialVector hw h₁ z ω) K c :=
  ⟨cutWeight hw N,middleCut N w,cutWeight_norm hw,h.levels,
    ⟨pointwise_middle hw z _ (U := middleBall N w) measurableSet_closedBall h.field⟩,h.exterior,h.distant,
    ⟨(h.input.input hp hl hc hk).tail⟩,⟨h.lift.defect hq hp hl hc⟩⟩

end Critical.ShortTest.ShortAt
