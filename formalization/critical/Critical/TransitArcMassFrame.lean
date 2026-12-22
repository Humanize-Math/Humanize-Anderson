import Critical.TransitArcNominalRate
import Critical.TransitArcTriangle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance nominalIntervalArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


structure MassFrame (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V γ N R κ : ℝ) : Prop where
  positive : 0 < N
  safe : NominalSafe W φ m B J γ N R
  window : ∀ {M : ℝ}, M ∈ Icc (N/2) (4*N) →
    GateMassBound W φ m B J V M ∧ GateMassInterval W φ m B J V M R
  early : ∀ {M : ℝ}, M ≤ 4*N → -γ*N ≤ -(2*d.s.β)*M
  rate : NominalSigned W φ m B J γ N R κ → NominalRate W φ m B J γ N R κ
  cost : ∀ {M a b : ℝ}, M ≤ 4*N → |b-a| ≤ Real.exp (5*d.s.β*M) →
    (b-a)*signedPrice κ N ≤ modePrice κ N/3

theorem mass_frames (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hc : ∀ᶠ N in atTop, Core W φ m.half B J R N)
    (hm : ∀ᶠ M in atTop, GateMassBound W φ m B J V M ∧ GateMassInterval W φ m B J V M R)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hj : 0 < J) (hb : 8*d.s.β ≤ γ) (hu : γ ≤ 1/4) (hb' : 40*d.s.β ≤ κ)
    (hk : 0 < κ) (hk' : 609*κ ≤ 1) :
    ∀ᶠ N in atTop, MassFrame W φ m B J V γ N R κ := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp hm
  have hp := s.beta
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*U),
    nominal_safe m hg hc hclip hj (show 2*d.s.β ≤ γ by linarith only [hb,hp]),
    nominal_rate W φ m B J R (show 0 < γ by linarith only [hb,hp]) hu hk hk',
    third_price hb' hp hk] with N hn hn' hw hr he
  refine ⟨hn,hw,?_,?_,hr hw,he⟩
  · intro M hM
    exact hU M (by linarith only [hn',hM.1])
  intro M hM
  linarith only [mul_le_mul_of_nonneg_right hb hn.le,
    mul_le_mul_of_nonneg_left hM hp.le]

namespace MassFrame
variable (f : MassFrame W φ m B J V γ N R κ)
variable (h : StripRange W φ m B J γ N)
variable (hd : NominalSigned W φ m B J γ N R κ)
include f hd

theorem ordered (hm : M ∈ Icc (N/2) (4*N)) {x y : State}
    (hx : GateState W φ m B J V (2*M) M x) (hy : GateState W φ m B J V (2*M) M y)
    (he : x.2 = y.2) (ho : x.1 ≤ y.1) :
    Meter.LowChange ν₀ N (h.canonical M hm y) (h.canonical M hm x) (modePrice κ N/3) := by
  let z := h.nominal M hm
  let w : Input := (-M,x,0)
  have he' : massInput w y.1 = (-M,y,0) := by
    unfold massInput w
    rw [he]
  have hl := (f.window hm).1 hx hy le_rfl le_rfl he
  have hr := (f.window hm).2 hx hy le_rfl le_rfl he
  have hs (c) (hc : c ∈ Icc x.1 y.1) := Gauge.mass_between hx.safe hy.safe he hc
  change Meter.LowChange ν₀ N (z.modes (-M,y,0)) (z.modes (massInput w x.1)) _
  rw [← he']
  refine z.shot.harmonic_line (w:=w) f.positive ho ?_ ?_ (f.cost hm.2 hl)
  · intro c hc
    exact (f.safe hm z (w:=massInput w c) (neg_neg M).symm (hs c hc)).1
  intro c hc
  exact f.rate hd hm z (hs c (Ioo_subset_Icc_self hc))
    (hr c (Ioo_subset_Icc_self hc) _ (f.early hm.2))

theorem compare (hm : M ∈ Icc (N/2) (4*N)) {x y : State}
    (hx : GateState W φ m B J V (2*M) M x) (hy : GateState W φ m B J V (2*M) M y)
    (he : x.2 = y.2) :
    Meter.LowChange ν₀ N (h.canonical M hm x) (h.canonical M hm y) (modePrice κ N/3) := by
  rcases le_total x.1 y.1 with hxy|hyx
  · exact (f.ordered h hd hm hx hy he hxy).symm
  exact f.ordered h hd hm hy hx he.symm hyx

end MassFrame
end Batch
end Critical.Shield.Method.Vary
