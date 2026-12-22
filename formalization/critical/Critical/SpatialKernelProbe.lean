import Critical.SpatialKernelResponse
import Critical.SpatialKernelConverge
import Critical.SpatialProbeMoving

/-! Compactness of both inputs of the resolvent identity as the probe
points move in the chart and the kinetic tensor approaches the identity. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

namespace ApproxLift
variable {b : ℕ → Window} {V : ℕ → UnitTorusL2}

theorem small (h : ApproxLift b V f) {Q : ℕ → UnitTorusOperator}
    (hq : Tendsto Q atTop (𝓝 0)) : Tendsto (fun n => Q n (V n)) atTop (𝓝 0) := by
  have hh := hq.norm.mul_const (1 + ‖f‖)
  rw [norm_zero,zero_mul] at hh
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ?_ hh)
  filter_upwards [h.bound] with n hn
  exact ((Q n).le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

theorem multiply (h : ApproxLift b V f) {Q : ℕ → UnitTorusOperator}
    (hq : Tendsto Q atTop (𝓝 1)) : ApproxLift b (fun n => Q n (V n)) f := by
  apply h.congr
  have hh := hq.sub_const 1
  rw [sub_self] at hh
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply] using h.small hh

end ApproxLift

theorem free_close (y : Contact Z β) (hw : 0 < w) (hτ : 0 < τ)
    {Q : UnitTorusOperator}
    (hq : green y.a (w^2) * Q = cutoffGreen 1 (w^2) zero_lt_one (sq_pos_of_pos hw))
    (x u : UnitTorus) :
    ‖freeVector y (w^2) x - Point.High.heat hw hτ u‖ ≤
      ‖adapted y (w^2) x - Q (cutoff hw hτ u)‖ := by
  have hp := sq_pos_of_pos hw
  have hh : ‖green y.a (w^2)‖ ≤ w^2 := by
    have H (s : ℝ) : ‖y.a.shortGreen s‖ ≤ RealAxis.HeatSymbol.time s := by
      unfold shortGreen
      exact torusFourierMultiplier_norm_le _ _ _
    have he := H (-Real.log (Real.sqrt (w^2)))
    rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr hp),Real.sq_sqrt hp.le] at he
    exact he
  have he : green y.a (w^2) (Q (cutoff hw hτ u)) =
      (w^2:ℝ) • Point.High.heat hw hτ u := by
    rw [← ContinuousLinearMap.mul_apply,hq,Point.High.cutoff,map_smul,
      cutoffGreen_rarePhysicalCutoffHeatProbe,Point.High.heat,← Complex.coe_smul,
      smul_smul,← Complex.ofReal_mul,show w^2*w^2=w^4 by ring]
  have hx := (green y.a (w^2)).le_of_opNorm_le hh (adapted y (w^2) x - Q (cutoff hw hτ u))
  rw [map_sub,adapt_green _ hp,he,← smul_sub,norm_smul,Real.norm_of_nonneg hp.le] at hx
  exact le_of_mul_le_mul_left hx hp

variable {Y : ℕ → Contact (Space Ω) β} {X : ℕ → UnitTorus} {ξ : Coordinates 4}
  {ρ : ℕ → ℝ}

theorem adapted_lifts (hs : Tendsto (fun n => (v n).radius) atTop (𝓝 0))
    (hg : Matrices v) (hy : ∀ n, Frozen (v n).p (v n).j (ρ n) (Y n))
    (hl : ∀ n, (v n).time ≤ 4*(Y n).S) (hu : ∀ n, (Y n).S ≤ (v n).time)
    (hτ : 1/16 ≤ τ) (hσ : Tendsto (fun n => (Y n).S/(v n).time) atTop (𝓝 (4*τ)))
    (hx : Tendsto (fun n => dist (site (v n).radius (v n).site.z ξ) (X n)/(v n).radius)
      atTop (𝓝 0)) :
    ∃ p : Point.High.Probe τ ξ,
      ApproxLift (windows v z) (fun n => adapted (Y n) (v n).time (X n)) p.P ∧
      ApproxLift (windows v z) (fun n => freeVector (Y n) (v n).time (X n)) p.K := by
  let w n := (v n).radius
  let u n := site (w n) (v n).site.z ξ
  have hw n : 0 < w n := (v n).radius_pos
  have he n : w n ^ 2 = (v n).time := Real.sq_sqrt ((v n).p.r.pos _).le
  have ht n : 0 < (v n).time := (v n).p.r.pos _
  have h₀ : Tendsto (fun n => (v n).time) atTop (𝓝 0) := by
    simpa only [he,zero_pow (by decide : 2 ≠ 0)] using
      (show Tendsto w atTop (𝓝 0) from hs).pow 2
  have hτ' : 0 < τ := lt_of_lt_of_le (by norm_num) hτ
  obtain ⟨p,hp,hk⟩ := probe_limit hw hτ' hs (fun n => (v n).site.z) ξ
  have hp' : ApproxLift (windows v z) (fun n => cutoff (hw n) hτ' (u n)) p.P :=
    ApproxLift.of_view (fun n => cutoff_real _ _ _) hp
  have hk' : ApproxLift (windows v z) (fun n => Point.High.heat (hw n) hτ' (u n)) p.K := by
    refine ApproxLift.of_view (fun n => ?_) hk
    rw [Point.High.heat,unitTorusL2Conjugation_smul,Complex.conj_ofReal,
      physicalHeatVector_conjugation_eq]
  have hm (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n => cutoff (hw n) hr (X n) - cutoff (hw n) hr (u n)) atTop (𝓝 0) :=
    cutoff_moving hw hr hs (by simpa only [u,w,dist_comm] using hx)
  obtain ⟨e,he',_⟩ := probe_limit hw reserved_pos hs (fun n => (v n).site.z) ξ
  have hr : ApproxLift (windows v z) (fun n => cutoff (hw n) reserved_pos (u n)) e.P :=
    ApproxLift.of_view (fun n => cutoff_real _ _ _) he'
  obtain ⟨G,hG,hg,ha⟩ := hg
  have ha' n : (Y n).a = matrixHeat (G n) (hG n) := (hy n).symbol.trans (ha n)
  obtain ⟨D,hD,hd⟩ := gain_limit hG hg ha' ht h₀ hl hu hτ hσ
  obtain ⟨Q,hQ,hq⟩ := adjust_limit hG hg (fun n => sq_pos_of_pos (hw n))
  have hq' n : green (Y n).a (w n^2) * Q n =
      cutoffGreen 1 (w n^2) zero_lt_one (sq_pos_of_pos (hw n)) := by
    rw [ha']; exact hq n
  have hg' n : adapted (Y n) (v n).time (X n) =
      Q n (cutoff (hw n) hτ' (X n) + D n (cutoff (hw n) reserved_pos (X n))) := by
    rw [← he]
    refine adjust_green _ _ _ _ _ _ (hq' n) ?_
    rw [he]; exact hd n
  have hD' := (hr.congr (hm _ reserved_pos)).small hD
  have hc : ApproxLift (windows v z) (fun n => cutoff (hw n) hτ' (X n) +
      D n (cutoff (hw n) reserved_pos (X n))) p.P := by
    refine (hp'.congr (hm _ hτ')).congr ?_
    simpa only [add_sub_cancel_left] using hD'
  have ha'' : ApproxLift (windows v z) (fun n => adapted (Y n) (v n).time (X n)) p.P := by
    simp_rw [hg']
    exact hc.multiply hQ
  refine ⟨p,ha'',hk'.congr ?_⟩
  have hconv := ha''.sub (hp'.multiply hQ)
  rw [sub_self] at hconv
  unfold ApproxLift at hconv
  simp only [map_zero,sub_zero] at hconv
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
    (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hconv))
  rw [← he]
  exact free_close _ _ _ (hq' _) _ _

end Critical.Shield.Spatial
