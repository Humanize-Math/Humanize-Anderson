import PaperAlignment.CommonAnchorPrices

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorPathUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

open RealAxis RealAxis.HeatSymbol Topology
open Shield.Spatial (measuredResponse)

namespace Reference

def move (p : Reference y) (ha : z.a = y.a) : Reference z :=
  ⟨p.G,p.cube,by rw [ha]; exact p.near⟩

theorem resolvent (p : Reference y) (p' : Reference z)
    (hp : p.heat = p'.heat) (ha : y.a = z.a) (ht : y.s = z.s) (w : Space Ω) :
    p.R w - p'.R w = p.R w * (z.b.V w - y.b.V w) * p'.R w := by
  ext g : 1
  let u : UnitTorusDomain := ⟨p'.R w g,(p'.inverse w).inDomain g⟩
  have hu : p'.operator w u = g := (p'.inverse w).apply_inverse g
  have hh : p'.operator w u - p.operator w u = (z.b.V w - y.b.V w) (p'.R w g) := by
    rw [operator,operator,screened_apply,screened_apply,Sample.apply,Sample.apply,
      y.principal,z.principal,hp,ha,ht,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
    rfl
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,←hh,map_sub,(p.inverse w).inverse_apply u,hu]

theorem response_limit (p : Reference y) (w : Space Ω)
    (Y : ℕ → Contact (Space Ω) β)
    (ha : ∀ n, (Y n).a = y.a) (ht : ∀ n, (Y n).s = y.s)
    (h : Tendsto (fun n => (Y n).b.V w) atTop (𝓝 (y.b.V w))) :
    Tendsto (fun n => measuredResponse (p.move (ha n)) w) atTop
      (𝓝 (measuredResponse p w)) := by
  have hh : Tendsto (fun n => (p.move (ha n)).R w) atTop (𝓝 (p.R w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hv : Tendsto (fun n => ‖y.b.V w - (Y n).b.V w‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := y.b.V w) |>.sub h).norm
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (show Tendsto (fun n => y.S/(β/2) * ‖y.b.V w - (Y n).b.V w‖ *
        ‖p.R w‖) atTop (𝓝 0) by simpa using (hv.const_mul (y.S/(β/2))).mul_const ‖p.R w‖)
    rw [resolvent (p.move (ha n)) p rfl (ha n) (ht n)]
    have he : (Y n).S = y.S := by rw [Contact.S,Contact.S,ht n]
    have hb := (p.move (ha n)).bound w
    rw [he] at hb
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _))
  have hf (n : ℕ) : Shield.Spatial.data (Y n) = Shield.Spatial.data y := by
    rw [Shield.Spatial.data,Shield.Spatial.data,Contact.base,Contact.base,Contact.S,Contact.S,ht n]
  simp only [measuredResponse,hf]
  exact (ContinuousLinearMap.apply ℂ UnitTorusL2 (Shield.Spatial.data y)).continuous.continuousAt.tendsto.comp hh

end Reference
end Critical.Shield.Reset
