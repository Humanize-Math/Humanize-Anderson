import Critical.TransitArcAlignedLaw
import Critical.TransitArcSliceBudget
import Critical.TransitArcNominalChange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcMassRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def MassRoute (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V γ N κ : ℝ) : Prop :=
  ∀ (h : StripRange W φ m B J γ N) {M : ℝ} (hm : M ∈ Icc (N/2) (4*N)) {x y : State},
    GateState W φ m B J V (2*M) M x → GateState W φ m B J V (2*M) M y →
    x.2 = y.2 → x.1 ≤ y.1 →
    Meter.LowChange ν₀ N (h.canonical M hm x) (h.canonical M hm y) (modePrice κ N/3)

theorem mass_routes (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half B M))
    (hr : ∀ᶠ M in atTop, MassTrack W φ m.half B J R M (γ/2))
    (hb : 40*d.s.β ≤ κ) (hk : 0 < κ) (hk' : 400000*κ ≤ γ)
    (hu : γ ≤ 1/1000) (V : ℝ) :
    ∀ᶠ N in atTop, MassFrame W φ m B J V γ N R κ → MassRoute W φ m B J V γ N κ := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hr.and hg)
  have hγ : 0 < γ := by linarith only [hk,hk']
  filter_upwards [eventually_ge_atTop (2*U),eventually_ge_atTop (3/γ),slice_price hk,
    slice_budget s.beta hb hk hk' hu] with N hn hn' hd hb' f h M hm x y hx hy he ho
  obtain ⟨hr',⟨g⟩⟩ := hU M (by linarith only [hn,hm.1])
  have ht : -M/100 ≤ -γ*N := by
    linarith only [hm.1,f.positive,mul_le_mul_of_nonneg_right hu f.positive.le]
  have ht' : -γ*N ≤ -3 := by linarith only [(div_le_iff₀ hγ).mp hn']
  have ht'' : -γ*N ≤ -(γ/2*M)/2 := by
    linarith only [mul_le_mul_of_nonneg_left hm.2 hγ.le]
  have hu' := f.early hm.2
  have p := g.strip_shot (show -M ≤ -γ*N by linarith only [ht,g.pos])
    (by linarith only [hu',mul_pos s.beta g.pos])
  have hl := (f.window hm).1 hx hy le_rfl le_rfl he
  have hi := (f.window hm).2 hx hy le_rfl le_rfl he
  obtain ⟨a,b,ha,hb'',hc⟩ := hr' hx.safe ho p ht ht' hm.2 ht''
    (fun c h => ⟨Gauge.mass_between hx.safe hy.safe he h,hi c h _ hu' g⟩)
    (hb' hm (sub_nonneg.mpr ho) hl) hd
  have he' : (y.1,x.2) = y := Prod.ext rfl he
  rw [he'] at hb''
  let z := h.nominal M hm
  have h₁ := (f.safe hm z (w:=(-M,x,0)) (neg_neg M).symm hx.safe).1.self_of_nhds
  have h₂ := (f.safe hm z (w:=(-M,y,0)) (neg_neg M).symm hy.safe).1.self_of_nhds
  have h₀ : ⌊M⌋₊ = ⌊(⌊M⌋₊:ℝ)⌋₊ := (Nat.floor_natCast _).symm
  have hM := Nat.floor_le g.pos.le
  exact Reset.low_of_law (z.shot.aligned_law p h₁ hM h₀ ha)
    (z.shot.aligned_law p h₂ hM h₀ hb'') hc

theorem MassRoute.at_time (f : MassRoute W φ m B J V γ N κ)
    (h : StripRange W φ m B J γ N)
    {M M' : ℝ} (hm : M ∈ Icc (N/2) (4*N)) (hm' : M' ∈ Icc (N/2) (4*N))
    {x y : State} (hx : GateState W φ m B J V (2*M) M x)
    (hy : GateState W φ m B J V (2*M') M' y) (ht : M = M') (he : x.2 = y.2) :
    Meter.LowChange ν₀ N (h.canonical M hm x) (h.canonical M' hm' y) (modePrice κ N/3) := by
  subst M'
  rcases le_total x.1 y.1 with hxy|hyx
  · exact f h hm hx hy he hxy
  exact (f h hm hy hx he.symm hyx).symm

end Batch
end Critical.Shield.Method.Vary
