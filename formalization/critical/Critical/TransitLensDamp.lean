import Critical.MeterInverse
import Critical.MaskedDamping

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitLensDampInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


variable {G H : KineticMatrix} {ε M σ : ℝ} {Y : Type} [MeasurableSpace Y]
    {d e : Sample Y} {z : Y}

theorem damp_change (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hd : d.ref.D = (matrixKinetic G hG).D) (he : e.ref.D = (matrixKinetic H hH).D)
    (hp : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (hv : ‖d.V z - e.V z‖ ≤ ε)
    (hm : ‖e.V z‖ ≤ M) (hσ : 0 < σ) :
    ‖d.atDamping σ z - e.atDamping σ z‖ ≤ σ⁻¹*(8*(1+(M+σ)*σ⁻¹)+σ⁻¹)*ε := by
  let R := d.atDamping σ z
  let Q := e.atDamping σ z
  let C := σ⁻¹
  let a := Complex.I*(σ:ℂ)
  have hr := d.atDamping_spec σ hσ z
  have hq := e.atDamping_spec σ hσ z
  have hC : 0 ≤ C := by unfold C; positivity
  have hM := (norm_nonneg _).trans hm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro f
  let u : UnitTorusDomain := ⟨Q f,hq.inDomain _⟩
  have hu : ‖(u:UnitTorusL2)‖ ≤ C*‖f‖ := (Q.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (e.atDamping_norm σ hσ z) (norm_nonneg _))
  have hs : RealAxis.damp (e.A z) a u = f := hq.apply_inverse _
  have hi : e.ref.D u = f - (e.V z (u:UnitTorusL2) - a • (u:UnitTorusL2)) := by
    apply eq_sub_of_add_eq
    rw [← add_sub_assoc]
    exact hs
  have hb : ‖e.ref.D u‖ ≤ (1+(M+σ)*C)*‖f‖ := by
    rw [hi,add_mul,one_mul,mul_assoc]
    apply (norm_sub_le _ _).trans
    refine add_le_add le_rfl ((norm_sub_le _ _).trans ?_)
    rw [norm_smul,show ‖a‖ = σ by
      rw [show a = Complex.I*(σ:ℂ) from rfl,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_of_nonneg hσ.le],add_mul]
    exact add_le_add (((e.V z).le_opNorm _).trans (mul_le_mul hm hu (norm_nonneg _) hM))
      (mul_le_mul_of_nonneg_left hu hσ.le)
  have hb' : ‖torusFreeGenerator 1 u‖ ≤ 2*((1+(M+σ)*C)*‖f‖) := by
    have hh := norm_add_le (torusFreeGenerator 1 u - e.ref.D u) (e.ref.D u)
    rw [sub_add_cancel,norm_sub_rev] at hh
    linarith only [hb,hh,e.ref.near u]
  have ht : ‖RealAxis.damp (d.A z) a u - RealAxis.damp (e.A z) a u‖ ≤
      (8*(1+(M+σ)*C)+C)*ε*‖f‖ := by
    change ‖(d.A z u - a • (u:UnitTorusL2)) - (e.A z u - a • (u:UnitTorusL2))‖ ≤ _
    rw [sub_sub_sub_cancel_right,d.apply,e.apply,hd,he,add_sub_add_comm,
      ← ContinuousLinearMap.sub_apply]
    apply (norm_add_le _ _).trans
    exact (add_le_add ((matrixKinetic_change hG hH hp h u).trans
      (mul_le_mul_of_nonneg_left hb' (by positivity)))
      (((d.V z-e.V z).le_opNorm _).trans (mul_le_mul hv hu (norm_nonneg _) hp))).trans_eq
       (by ring)
  have hh : Q f = R (RealAxis.damp (d.A z) a u) := (hr.inverse_apply u).symm
  rw [hs,norm_sub_rev] at ht
  change ‖R f - Q f‖ ≤ C*(8*(1+(M+σ)*C)+C)*ε*‖f‖
  rw [hh,← map_sub]
  exact ((R.le_opNorm _).trans (mul_le_mul (d.atDamping_norm σ hσ z) ht
    (norm_nonneg _) hC)).trans_eq (by ring)

end Critical.Shield.Method.Vary.Lens
