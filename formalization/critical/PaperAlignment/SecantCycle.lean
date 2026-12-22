import PaperAlignment.SecantTarget

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantCycleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

variable {z₀ : Bounds}

/-- Data on the individual blocks, without an initial, terminal, or global bound. -/
def SecantBlockTests (v : Gauge W φ m B L) (f : ℝ → State) (r : ℝ)
    {h₀ : v.Room (-L,f r,0)} (d : FlatTape h₀ Γ I) (z₀ : Bounds) (e : State) (U : ℝ) : Prop :=
  let X := fixedColumn d.start (f r).2.1 e
  let H := (d.rows z₀).flatHeight d.plan X (1601*U)
  d.Begins z₀ ∧
  (∀ j < d.plan.J, 0 ≤ z₀.F j X) ∧
  (∀ j < d.plan.J, (d.rows z₀).StationaryStep d.plan X H j) ∧
  (∀ j ≤ d.plan.J, ‖(d.rows z₀).z j X‖ ≤ 1601*U + d.plan.slack H) ∧
  (∀ j < d.plan.J, d.plan.R*(|(d.rows z₀).b j X|/d.plan.g) ≤ d.plan.slack H) ∧
  ∀ j, v.terminalCut ≤ j → j < v.grid.k → v.grid.logPoint (j+1) = -β*L →
    RightSlope (fun u => v.jumpAt j (f u)) r ((d.plan.slack H/2)/2)

/-- The mass endpoint and the initial stationary estimates follow from
the zero-mean condition and the first scale on the same path. -/
theorem ZeroMassTrack.walk (h : v.ZeroMassTrack J R T p z c)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hf : HasDerivAt (line₀) e r)
    (fr : v.FreeLevel ((line₀) r)) (b₀ : v.Large X L)
    (hb : β ≤ 1/100000000) (hs : radiusTime (-β*L) ≤ β)
    {h₀ : v.Room (secantInput L (secantPath p z c k i) r)} {d : FlatTape h₀ Γ I}
    (hp : 1 ≤ d.plan.C) (hQ : 1 ≤ Q) (hσ : 0 ≤ σ)
    (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*σ)
    (hk : ‖kinetic e‖ ≤ σ)
    (hc : 1600*d.plan.C ≤ Real.exp (5*L))
    (hC : 400*d.plan.C*(1024/β^2) ≤ 1601*Q)
    (hn : 5000 ≤ L)
    (hstart : FirstStationary W φ m B (J/2) L K hb) (hK : K ≤ d.plan.C)
    (htime : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*L/20)
    (hcost : d.plan.C ≤ C)
    (ht : v.SecantBlockTests (line₀) r d z₀ e (Q*σ)) :
    v.SecantWalk ((line₀) r) e C (Q*σ) := by
  obtain ⟨hi₀,hF,hS,hZ,hB,hJ⟩ := ht
  have hc' := hp.trans hcost
  have hw : 5000 ≤ L^C := hn.trans (Real.self_le_rpow_of_one_le (by linarith only [hn]) hc')
  obtain ⟨_,hsafe,hin⟩ := h.2 _ (segment_mem hi (Ioo_subset_Icc_self hr))
  have hs₀ := hi₀.stationary hstart hin hsafe fr htime hK
  let Y := fixedColumn d.start (pt₀).2.1.2.1 e
  have hD : 0 ≤ (d.rows z₀).D 0 Y := ENNReal.toReal_nonneg
  refine ⟨h₀,Γ,I,_,d,z₀,⟨?_,hs₀,⟨hp,by positivity,hD,hF,?_,hS,hZ,hB⟩⟩,hi₀,hcost⟩
  · linarith only [mul_le_mul_of_nonneg_left hw (zero_le_one.trans hc'),hcost,hp]
  refine h.terminal_charge hi hr hf fr b₀ (by linarith only [hb]) hs d z₀ hp hQ hσ
    hv hk hc hC ?_ hJ
  exact le_add_of_nonneg_right (hD.trans (((d.rows z₀).series Y).le_largest (Nat.zero_le _)))


end Gauge
end Critical.Shield.Method.Vary
