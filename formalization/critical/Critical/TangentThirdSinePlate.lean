import Critical.TangentThirdSineTest

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3SinePlateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3SinePlateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Slope Shield.Alarm
open TwoLoop.Return.Difference
namespace Central
local notation "I" => PAM4D.Grid 4
local notation "𝓕" => HilbertBasis.repr (torusOperatorFourierBasis 1)
variable {h : ℝ} {a : UnitTorus} {R : ℝ} (l : Fin 4)

open Shield.Method.Vary.Gauge.Shot
open Trajectory.Body
variable {Q : KineticMatrix} {w s r δ : ℝ} {y : Contact Ω δ} {v : Trajectory.Body}

theorem kinetic_stencil (hv : matrixCube (v.G) 1) (hq : matrixCube Q (1/8))
    (hy : y.a = matrixHeat Q hq) (hw : 0 < w) (ht : y.S=w^2) :
    ThirdLocal.Stencil y (jetFree v Q hq y.S y.positive) w 256 := by
  refine ⟨by norm_num,(jetFree_translated v hq y.positive).norm (by norm_num) (fun k =>
    (GreenJet.symbol_bound zero_le_one hv hq y.positive k).trans (by norm_num)),?_⟩
  intro r hr hr'
  let h := Real.sqrt (y.S*r)
  have he : 0 < h := Real.sqrt_pos.mpr (mul_pos y.positive hr)
  have he' : h^2 = y.S*r := Real.sq_sqrt (mul_pos y.positive hr).le
  have hh : h ≤ w := by
    refine Real.sqrt_le_iff.mpr ⟨hw.le,?_⟩
    rw [ht]
    exact mul_le_of_le_one_right (sq_nonneg _) hr'
  let T := (y.S:ℂ) • packet (v.G) h
  refine ⟨T,?_,?_,?_⟩
  · have hs := y.positive
    refine (norm_smul_le (y.S:ℂ) (packet (v.G) h)).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg hs.le]
    refine (mul_le_mul_of_nonneg_left (packet_norm hv he) hs.le).trans ?_
    rw [he',← mul_div_assoc,mul_div_mul_left _ _ hs.ne']
    exact div_le_div_of_nonneg_right (by norm_num) hr.le
  · intro x f R hf
    unfold T
    rw [ContinuousLinearMap.smul_apply]
    exact ((packet_inside (G:=v.G) he hf).mono (by linarith only [hh])).smul _
  intro u v'
  let M := jetFree v Q hq y.S y.positive
  have hp := identity hv hq hy hr he he'
  have hg (u v' : H) : ⟪normalized y u,v'⟫_ℂ = ⟪u,normalized y v'⟫_ℂ := by
    rw [normalized,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,y.a.sym_short]
  rw [← inner_sub_right,hg,show M v'-T (normalized y v')=(M-T*normalized y) v' from rfl]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((normalized y * (M-T*normalized y)).le_of_opNorm_le hp v') (norm_nonneg _)).trans_eq ?_)
  ring

end Central

end Residual
end Critical.Trajectory.FirstContact.Outer
