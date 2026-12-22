import PaperAlignment.ShapeChordEnergy
import Critical.MeterRegular

/-! Continuity of the screened scalar state along a joint secant of shape
and physical parameters on a fixed grid. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 980000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y) (z : ℕ → Ω)


include p in
theorem reroute (r : Shape) : (F.pinned r).Shot y := ⟨p.bound,p.arc⟩

private theorem dist_tensor (h : (F.pinned r₀).Room w) (g : (F.pinned r₁).Room u) (i j : Fin 4) :
    |h.data.G i j - g.data.G i j| ≤ dist w u := by
  rw [Room.data,Room.data,(values _ _ h.inside).2.2,(values _ _ g.inside).2.2,
    G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
  have hc := norm_le_pi_norm (w.2.1.2.2-u.2.1.2.2) (index i j)
  rw [← dist_eq_norm] at hc
  have hd : dist w.2.1 u.2.1 ≤ dist w u := by
    conv_rhs => rw [Prod.dist_eq,Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  refine hc.trans (le_trans ?_ hd)
  conv_rhs => rw [Prod.dist_eq,Prod.dist_eq]
  exact (le_max_right _ _).trans (le_max_right _ _)

private theorem separate (h : (F.pinned r₀).Room w) (f : UnitTorusDomain) :
    (h.contact p.bound p.arc).fixedOp z f =
      Screen.iso.screened (-y) (matrixKinetic h.data.G h.cube).D f +
        (F.pinned r₀).potentialAt (F.grid.firstFace y) w z (f:UnitTorusL2) := by
  rw [p.expand,show (F.pinned r₀).grid = F.grid from rfl,h.kinetic_stage,RealAxis.HeatSymbol.screened_apply,add_right_comm]

private theorem residual (h : (F.pinned r₀).Room w) (g : (F.pinned r₁).Room u) :
    ‖(g.contact (reroute p r₁).bound (reroute p r₁).arc).fixedOp z ((reroute p r₁).state u z - p.state w z)‖ ≤
      8*dist u w*‖Screen.iso.screened (-y) (matrixKinetic h.data.G h.cube).D (p.state w z)‖ +
      ‖(F.pinned r₁).potentialAt (F.grid.firstFace y) u z - (F.pinned r₀).potentialAt (F.grid.firstFace y) w z‖ *
        ‖(p.state w z:UnitTorusL2)‖ := by
  rw [map_sub,(reroute p r₁).solves g,← p.solves h z,norm_sub_rev,separate (reroute p r₁) z g,separate p z h,
    add_sub_add_comm,← ContinuousLinearMap.sub_apply]
  exact (norm_add_le _ _).trans (add_le_add
    (VaryMatrix.screened_change g.cube h.cube dist_nonneg (dist_tensor g h) (-y)
      (Or.inl rfl) _) (ContinuousLinearMap.le_opNorm _ _))

private theorem estimate (g : (F.pinned r₀).Room u) (f : UnitTorusDomain) :
    ‖(f:UnitTorusL2)‖ ≤ RealAxis.HeatSymbol.time (-y)/(β/2) *
      ‖(g.contact p.bound p.arc).fixedOp z f‖ := by
  obtain ⟨hr,hh⟩ := (g.contact p.bound p.arc).fixed_spec g.near q.short z
  conv_lhs => rw [← hr.inverse_apply f]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

private theorem principal (g : (F.pinned r₀).Room u) (f : UnitTorusDomain) (v : State) :
    ‖kineticJet v f‖ ≤ 4*‖kinetic v‖ *
      (2*(‖(g.contact p.bound p.arc).fixedOp z f‖ +
        (q.setup.potential/(F.pinned r₀).startTime+‖Screen.iso.L (-y)‖)*‖(f:UnitTorusL2)‖)) := by
  let j := (F.pinned r₀).grid.firstFace y
  let d := g.stage j
  have hh : ‖torusFreeGenerator 1 f‖ ≤ 2*‖d.ref.D f‖ := by
    have hu := norm_sub_norm_le (torusFreeGenerator 1 f) (d.ref.D f)
    rw [norm_sub_rev] at hu
    linarith only [hu,d.ref.near f]
  refine (kineticJet_bound v f).trans (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by positivity))
  let V := (F.pinned r₀).potentialAt j u z
  let L := Screen.iso.L (-y)
  have he : d.ref.D f = (g.contact p.bound p.arc).fixedOp z f -
      (V (f:UnitTorusL2) + L (f:UnitTorusL2)) := by
    rw [p.expand,add_assoc,add_sub_cancel_right]
  have hb : ‖V‖ ≤ q.setup.potential/(F.pinned r₀).startTime := by
    rw [show V = _ from g.potential j z]
    exact g.bounded p.bound _
  rw [he,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
      (L.le_opNorm _))))

theorem state_continuity (h : (F.pinned r₀).Room w)
    (ha : ∀ n, (F.pinned (rₐ n)).Room (a n))
    (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (F.pinned (rₐ n)).potentialAt (F.grid.firstFace y) (a n) z) atTop
      (𝓝 ((F.pinned r₀).potentialAt (F.grid.firstFace y) w z))) (v : State) :
    Tendsto (fun n => ((reroute p (rₐ n)).state (a n) z : UnitTorusL2)) atTop
      (𝓝 (p.state w z : UnitTorusL2)) ∧
    Tendsto (fun n => kineticJet v ((reroute p (rₐ n)).state (a n) z)) atTop (𝓝 (kineticJet v (p.state w z))) := by
  let J := ‖Screen.iso.screened (-y) (matrixKinetic h.data.G h.cube).D (p.state w z)‖
  let r (n : ℕ) := 8*dist (a n) w*J +
    ‖(F.pinned (rₐ n)).potentialAt (F.grid.firstFace y) (a n) z - (F.pinned r₀).potentialAt (F.grid.firstFace y) w z‖ *
      ‖(p.state w z:UnitTorusL2)‖
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (((ht.dist (tendsto_const_nhds (x := w))).const_mul (8:ℝ)).mul_const J).add
      ((hv.sub (tendsto_const_nhds (x := (F.pinned r₀).potentialAt (F.grid.firstFace y) w z))).norm.mul_const ‖(p.state w z:UnitTorusL2)‖)
  have hu : Tendsto (fun n => ‖((reroute p (rₐ n)).state (a n) z:UnitTorusL2) - (p.state w z:UnitTorusL2)‖)
      atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      _ (show Tendsto (fun n => RealAxis.HeatSymbol.time (-y)/(β/2)*r n)
        atTop (𝓝 0) by simpa using hr.const_mul (RealAxis.HeatSymbol.time (-y)/(β/2)))
    filter_upwards with n
    rw [← Submodule.coe_sub]
    exact (estimate (reroute p (rₐ n)) z (ha n) _).trans (mul_le_mul_of_nonneg_left (residual p z h (ha n))
      (div_nonneg (RealAxis.HeatSymbol.time_pos _).le (half_pos q.beta).le))
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hu,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  let C := q.setup.potential/(F.pinned r₀).startTime+‖Screen.iso.L (-y)‖
  have h₁ := ((hr.add (hu.const_mul C)).const_mul 2).const_mul (4*‖kinetic v‖)
  rw [mul_zero,add_zero,mul_zero,mul_zero] at h₁
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h₁
  filter_upwards with n
  rw [← map_sub]
  apply (principal (reroute p (rₐ n)) z (ha n) _ v).trans
  rw [Submodule.coe_sub]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (residual p z h (ha n)) le_rfl) (by norm_num)) (by positivity)


end ShapeGauges
end Critical.Shield.Method.Vary
end