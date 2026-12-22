import Critical.SpatialBlock
import Critical.ShortLocalMethod

/-! Identification of the radius ladder with the operator values measured
by the two short observations. -/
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

variable {D ξ α : ℝ} {e : Record.Band φ (Seed.copy W₀ 0) N D ξ α}
  {Y : ℕ → Contact (Space Ω) β}
  {v₁ : ShortAt e w} {v₂ : ShortAt e (N^(1/50:ℝ)*w)}


structure Linked (a : Course (Space Ω) m) (e : Record.Band φ (Seed.copy W₀ 0) N D ξ α) :
    Prop where
  length : a.N = N
  rate : e.β = β
  symbol : reference e.p = a.a
  layers : ∀ i, e.atLayer i = a.pre i
  count : e.layers.k = a.r.k
  times : ∀ i, (e.layers.layer i).t = a.r.t (i+1)

theorem Linked.clear (he : Linked a e) (hq : v₁.Quiet v₂ z) :
    Clear a z v₂.m := by
  intro i _ hi u hu
  have hp : i < e.layers.k := he.count.symm ▸ hi
  let r := Real.sqrt (e.layers.layer i).t
  have hn := e.param.hn
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hx : r ≤ N^4*r := le_mul_of_one_le_left hr (one_le_pow₀ hn)
  have hs : ∀ x ∉ outerBall N r, ∀ v ∈ Metric.closedBall (0:UnitTorus) (24*a.N^4*
      Real.sqrt (a.r.t (i+1))), r/10 ≤ dist x v := by
    intro x hx' v hv
    have hh : 48*(N^4*r) < dist x 0 := lt_of_not_ge hx'
    have hm := Metric.mem_closedBall.mp hv
    rw [← he.times,he.length] at hm
    change dist v 0 ≤ 24*N^4*r at hm
    linarith only [hh,hm,hx,hr,dist_triangle x v 0]
  obtain ⟨run,-⟩ := v₁.run z
  have hm := hq.wide i hp _ (((run.truncated i hp).spread measurableSet_closedBall
    measurableSet_closedBall hs).vanish u hu)
  rw [deltaV,ContinuousLinearMap.sub_apply,← he.layers,← he.layers]
  exact sub_eq_zero.mpr (v₁.inactive z i hp u hm)

theorem Linked.mate (he : Linked a e) (hl : v₂.m = l) (h : Chain a z l w κ K Y) :
    v₂.G z = (Y 0).G z := by
  have hm := h.start 0 h.ladder.level.le
  have hh : (Y 0).s = -Real.log (N^(1/50:ℝ)*w) := by
    have ht := hm.time
    simp only [radius,if_true,he.length,Contact.S,HeatSymbol.time] at ht
    have hw := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le e.param.hn) (1/50:ℝ))
      h.ladder.positive
    have hk := (sq_eq_sq₀ (Real.exp_pos _).le hw.le).mp ht
    rw [← hk,Real.log_exp,neg_neg]
  have ht : v₂.T z = (Y 0).T z := by
    rw [ShortAt.T,Contact.T,hh,he.symbol,hm.symbol,hl,he.layers,hm.phase,Nat.add_zero]
  apply (v₂.inverse z).unique
  rw [ht]
  exact (Y 0).inverse z

theorem Linked.finish (he : Linked a e) (hv : PositiveEnd.Evolution e)
    (h : Chain a z l w κ K Y) : PositiveEnd.inverse e z = (Y (a.r.k-l)).G z := by
  have hl := h.ladder.level
  have hm := h.start (a.r.k-l) (by omega)
  have hh : (Y (a.r.k-l)).s = e.β*N := by
    have ht := hm.time
    rw [radius,if_neg (by omega : a.r.k-l ≠ 0),Real.sq_sqrt (a.r.pos _).le,
      Nat.add_sub_of_le hl.le,a.r.stop,Contact.S,HeatSymbol.time,sq,← Real.exp_add,
      Real.exp_injective.eq_iff] at ht
    rw [he.rate,← he.length]
    linarith only [ht]
  have ht : PositiveEnd.T e z = (Y (a.r.k-l)).T z := by
    rw [PositiveEnd.T,Contact.T,hh,he.symbol,hm.symbol,he.count,he.layers,hm.phase,
      Nat.add_sub_of_le hl.le]
  apply (PositiveEnd.inverse_spec e hv z).unique
  change IsDomainInverse (PositiveEnd.T e z) _
  rw [ht]
  exact (Y (a.r.k-l)).inverse z

end Critical.Shield.Spatial
