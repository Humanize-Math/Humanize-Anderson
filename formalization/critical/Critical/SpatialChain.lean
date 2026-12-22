import Critical.SpatialLadder

/-! Localized testing of all consecutive faces of the same
trajectory. The event controlling later insertions is stated as
vanishing on test functions, so no support of an operator-valued
version needs to be selected. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

variable {k : ℕ} {Y : ℕ → Contact (Space Ω) β}

def deltaV (a : Course (Space Ω) m) (i : ℕ) (z : Space Ω) :=
  (a.pre (i+1)).V z - (a.pre i).V z

theorem deltaV_adj (a : Course (Space Ω) m) (i : ℕ) (z : Space Ω) :
    (deltaV a i z).adjoint = deltaV a i z := by
  ext u : 1
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,deltaV,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,
    (a.pre (i+1)).symm,(a.pre i).symm]

theorem deltaV_norm (h : a.Origin W₀ φ L B) (z : Space Ω) (hj : j < a.r.k) :
    ‖deltaV a j z‖ ≤ 4*q.setup.M/a.r.t (j+1) := by
  obtain ⟨N,i,c,x,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let d := sample φ (Seed.copy W₀ 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (m.rule W₀ r a ⌊i.length⌋₊).flow r hn d
  let run := f.run d z hp (start.clipped hm _ _) start.good
    (m.geometry W₀ r hG hn d fit rfl (seed_commutes φ (Seed.copy W₀ 0) B i c _) z)
  change ‖(f.layer d (j+1)).start.V z - (f.layer d j).start.V z‖ ≤ _
  rw [Flow.next,CutLayer.sample,add_sub_cancel_left]
  exact run.increment j hj

def Clear (a : Course (Space Ω) m) (z : Space Ω) (k : ℕ) :=
  ∀ i, k ≤ i → i < a.r.k → ∀ u : UnitTorusL2,
    (∀ᵐ y ∂ν, y ∉ Metric.closedBall (0:UnitTorus) (24*a.N^4*Real.sqrt (a.r.t (i+1))) →
      u y = 0) → deltaV a i z u = 0

def box (N w : ℝ) := Metric.closedBall (0:UnitTorus) (24*N^3*w)

structure Chain (a : Course (Space Ω) m) (z : Space Ω) (k : ℕ) (w κ K : ℝ)
    (Y : ℕ → Contact (Space Ω) β) : Prop where
  ladder : Ladder a.r k w
  bottom : a.τ ≤ w^2
  terminal : Real.exp (-a.N) ≤ w
  growth : 20 ≤ a.N
  decay : insCost q * Real.exp (-(κ*a.N^3))*Real.exp (2*a.N) ≤ a.N^(-2:ℝ)
  slope : 0 < κ
  nn : 0 ≤ K
  start : ∀ i, k+i ≤ a.r.k → Frozen a (k+i) (radius a.r k w i) (Y i)
  small : ∀ i, k+i ≤ a.r.k → Small (radius a.r k w i)
  tests : ∀ i, k+i ≤ a.r.k → CellTest a.a ((Y i).G z) a.τ (radius a.r k w i) (1/8) K
  green : ∀ i, k+i ≤ a.r.k → (Y i).WeightedGreen (radius a.r k w i) κ z

theorem Chain.changes (h : Chain a z k w κ K Y) (ha : a.Origin W₀ φ L B)
    (hc : Clear a z k) (hi : k+i < a.r.k)
    {E F : Set UnitTorus} {hE : MeasurableSet E} {hF : MeasurableSet F}
    (he : E ⊆ box a.N w) :
    ‖cellProject E hE * ShortLift.R w ((Y (i+1)).G z) *
      insertion a (k+i) w z * ShortLift.R w ((Y i).G z) * cellProject F hF‖ ≤
      a.N^(-2:ℝ) := by
  have hn := zero_lt_one.trans_le h.ladder.large
  have hj : k+(i+1) ≤ a.r.k := hi
  have ht := h.ladder.next_sq i
  have hp := h.ladder.pos (i+1)
  have heq : Real.sqrt (a.r.t (k+i+1)) = radius a.r k w (i+1) := by
    rw [← ht,Real.sqrt_sq hp.le]
  have hm := deltaV_norm ha z hi
  rw [← ht] at hm
  have hz := hc (k+i) (Nat.le_add_right _ _) hi
  rw [heq] at hz
  have hu : ‖(Y i).G z‖ ≤ radius a.r k w i ^ 2 / β :=
    (show ‖(Y i).G z‖ ≤ (Y i).S/β from ((Y i).solve z).choose_spec.2).trans_eq
      (by rw [(h.start i hi.le).time])
  refine wide_step q h.slope h.growth (h.small i hi.le) (h.small _ hj) h.terminal
    h.decay (deltaV_adj a (k+i) z) hm hz hu (h.green _ hj 0) ?_
  exact he.trans (Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (h.ladder.test hj) (by positivity)))

end Critical.Shield.Spatial
