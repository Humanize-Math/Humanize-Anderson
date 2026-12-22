import Critical.TransitArcOverlap

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripMatchArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {h : StripRange W φ m B J γ (scale j)}
    {g : Gauge W φ e B (scale j)} {g' : Gauge W φ e.half B (scale (j+1))}

structure StripMeasurements (h : StripRange W φ m B J γ (scale j)) (V : ℝ)
    (r : Rules) (g : Gauge W φ e B (scale j)) (g' : Gauge W φ e.half B (scale (j+1)))
    (R T A A' D E : ℝ) : Prop where
  pairs : StripPairs h V D E
  lower : ∀ x : StripPoint W φ m B J V (scale j), -x.w.1 = scale j → EndpointChange h g R T A D E x
  upper : ∀ x : StripPoint W φ m B J V (scale j), -x.w.1 = scale (j+1) → EndpointChange h g' R T A' D E x
  motion : ∀ x : StripPoint W φ m B J V (scale j), ∀ {M L a b},
    Visit W φ m B J V (scale j) M L x.n a b x.w → x.w.1 ∈ Ioo a b →
    ∀ v : StripField State, v.Smooth → (r.tests M x.n).Works (r.domain M x.n) v →
      Meter.LowRate ν₀ (scale j) (h.atPoint x).modes x.w (direction (v.joint x.w)) E


theorem StripMeasurements.joined_price (hdata : StripMeasurements h V r g g' R T A A' D E)
    (hc : Meter.Control D C) (he : 0 ≤ E) (x : StripPoint W φ m B J V (scale j)) :
    dist (h.read x) (joined g g' R T A A' (h.picked V) (-x.w.1) x.w.2.1) ≤ (scale j)*C*E := by
  have hx := interior_subset (hdata.pairs.range x)
  unfold joined
  split
  · rename_i h₁
    exact (hdata.lower x h₁).price hc hx
  split
  · rename_i h₂
    exact (hdata.upper x h₂).price hc hx
  exact hdata.pairs.picked hc he x

theorem StripMeasurements.span (hdata : StripMeasurements h V r g g' R T A A' D E)
    (hc : Meter.Control D C) (he : 0 ≤ E) (hu : (scale j)*C*E ≤ localPrice κ (scale j)) :
    LocalSpan W φ m B J V r (scale j) (joined g g' R T A A' (h.picked V)) (localPrice κ (scale j)) := by
  intro L M hm hl hL hu' n hn
  by_cases hh : (scale j)/3 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 4*(scale j)
  · let z := h.station n hh.1 hh.2
    refine ⟨z.read,?_⟩
    intro a b ha hb ht hs w hw hy hx hd
    have hv : Visit W φ m B J V (scale j) M L n a b w :=
      ⟨hm,hl,hL,hu',ha,hb,ht,hs,hw,hy,hx,hd⟩
    let x : StripPoint W φ m B J V (scale j) := ⟨n,w,M,L,a,b,hv⟩
    have h₀ : NearLip z.read w :=
      z.shot.strip_near (h.room hv z) (scale_pos j) hc (hdata.pairs.range x)
    refine ⟨(hdata.joined_price hc he x).trans hu,h₀.continuousAt,fun hi => ⟨h₀,?_⟩⟩
    intro v hsm hw'
    exact (hdata.motion x hv hi v hsm hw').scale (scale_pos j) hc
      (z.shot.rawStrip_near _ (h.room hv z)) (hdata.pairs.range x) hu
  refine ⟨fun _ => 0,?_⟩
  intro a b ha hb ht hs w hw hy hx hd
  have hv : Visit W φ m B J V (scale j) M L n a b w := ⟨hm,hl,hL,hu',ha,hb,ht,hs,hw,hy,hx,hd⟩
  exact (hh (hv.scale_range h.large)).elim

end Batch
end Critical.Shield.Method.Vary
