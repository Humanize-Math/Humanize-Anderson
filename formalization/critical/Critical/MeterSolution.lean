import Critical.MeterTrack

/-! Continuity of the inverse applied to the constant source in the
graph norm, including changes in the principal Fourier matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

namespace Shot
variable (p : s.Shot y) (z : ℕ → Ω)

private theorem separate (h : s.Room w) (f : UnitTorusDomain) :
    (h.contact p.bound p.arc).fixedOp z f =
      Screen.iso.screened (-y) (matrixKinetic h.data.G h.cube).D f +
        s.potentialAt (s.grid.firstFace y) w z (f:UnitTorusL2) := by
  rw [p.expand,h.kinetic_stage,RealAxis.HeatSymbol.screened_apply,add_right_comm]

private theorem residual (h : s.Room w) (g : s.Room u) :
    ‖(g.contact p.bound p.arc).fixedOp z (p.state u z - p.state w z)‖ ≤
      8*dist u w*‖Screen.iso.screened (-y) (matrixKinetic h.data.G h.cube).D (p.state w z)‖ +
      ‖s.potentialAt (s.grid.firstFace y) u z - s.potentialAt (s.grid.firstFace y) w z‖ *
        ‖(p.state w z:UnitTorusL2)‖ := by
  rw [map_sub,p.solves g,← p.solves h z,norm_sub_rev,p.separate z g,p.separate z h,
    add_sub_add_comm,← ContinuousLinearMap.sub_apply]
  exact (norm_add_le _ _).trans (add_le_add
    (VaryMatrix.screened_change g.cube h.cube dist_nonneg (g.matrix_dist h) (-y)
      (Or.inl rfl) _) (ContinuousLinearMap.le_opNorm _ _))

private theorem estimate (g : s.Room u) (f : UnitTorusDomain) :
    ‖(f:UnitTorusL2)‖ ≤ RealAxis.HeatSymbol.time (-y)/(β/2) *
      ‖(g.contact p.bound p.arc).fixedOp z f‖ := by
  obtain ⟨hr,hh⟩ := (g.contact p.bound p.arc).fixed_spec g.near q.short z
  conv_lhs => rw [← hr.inverse_apply f]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

private theorem principal (g : s.Room u) (f : UnitTorusDomain) (v : State) :
    ‖kineticJet v f‖ ≤ 4*‖kinetic v‖ *
      (2*(‖(g.contact p.bound p.arc).fixedOp z f‖ +
        (q.setup.potential/s.startTime+‖Screen.iso.L (-y)‖)*‖(f:UnitTorusL2)‖)) := by
  let j := s.grid.firstFace y
  let d := g.stage j
  have hh : ‖torusFreeGenerator 1 f‖ ≤ 2*‖d.ref.D f‖ := by
    have hu := norm_sub_norm_le (torusFreeGenerator 1 f) (d.ref.D f)
    rw [norm_sub_rev] at hu
    linarith only [hu,d.ref.near f]
  refine (kineticJet_bound v f).trans (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by positivity))
  let V := s.potentialAt j u z
  let L := Screen.iso.L (-y)
  have he : d.ref.D f = (g.contact p.bound p.arc).fixedOp z f -
      (V (f:UnitTorusL2) + L (f:UnitTorusL2)) := by
    rw [p.expand,add_assoc,add_sub_cancel_right]
  have hb : ‖V‖ ≤ q.setup.potential/s.startTime := by
    rw [show V = _ from g.potential j z]
    exact g.bounded p.bound _
  rw [he,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
      (L.le_opNorm _))))

theorem continuity {a : ℕ → Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => s.potentialAt (s.grid.firstFace y) (a n) z) atTop
      (𝓝 (s.potentialAt (s.grid.firstFace y) w z))) (v : State) :
    Tendsto (fun n => (p.state (a n) z : UnitTorusL2)) atTop
      (𝓝 (p.state w z : UnitTorusL2)) ∧
    Tendsto (fun n => kineticJet v (p.state (a n) z)) atTop (𝓝 (kineticJet v (p.state w z))) := by
  let h := hw.self_of_nhds
  let J := ‖Screen.iso.screened (-y) (matrixKinetic h.data.G h.cube).D (p.state w z)‖
  let r (n : ℕ) := 8*dist (a n) w*J +
    ‖s.potentialAt (s.grid.firstFace y) (a n) z - s.potentialAt (s.grid.firstFace y) w z‖ *
      ‖(p.state w z:UnitTorusL2)‖
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (((ht.dist (tendsto_const_nhds (x := w))).const_mul (8:ℝ)).mul_const J).add
      ((hv.sub (tendsto_const_nhds (x := s.potentialAt (s.grid.firstFace y) w z))).norm.mul_const ‖(p.state w z:UnitTorusL2)‖)
  have hu : Tendsto (fun n => ‖(p.state (a n) z:UnitTorusL2) - (p.state w z:UnitTorusL2)‖)
      atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      _ (show Tendsto (fun n => RealAxis.HeatSymbol.time (-y)/(β/2)*r n)
        atTop (𝓝 0) by simpa using hr.const_mul (RealAxis.HeatSymbol.time (-y)/(β/2)))
    filter_upwards [ht.eventually hw] with n hn
    rw [← Submodule.coe_sub]
    exact (p.estimate z hn _).trans (mul_le_mul_of_nonneg_left (p.residual z h hn)
      (div_nonneg (RealAxis.HeatSymbol.time_pos _).le (half_pos q.beta).le))
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hu,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  let C := q.setup.potential/s.startTime+‖Screen.iso.L (-y)‖
  have h₁ := ((hr.add (hu.const_mul C)).const_mul 2).const_mul (4*‖kinetic v‖)
  rw [mul_zero,add_zero,mul_zero,mul_zero] at h₁
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h₁
  filter_upwards [ht.eventually hw] with n hn
  rw [← map_sub]
  apply (p.principal z hn _ v).trans
  rw [Submodule.coe_sub]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (p.residual z h hn) le_rfl) (by norm_num)) (by positivity)

end Shot
end Gauge
end Critical.Shield.Method.Vary
