import Critical.RingsKinetic
import Critical.AlarmFinite

/-! A bilinear IMS estimate using two nested cutoffs. The exterior test
is only assumed small in L² on the larger ball. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance slotRingsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "U" => UnitTorusDomain
local notation "H" => UnitTorusL2
variable {r s B E P : ℝ} {x y : UnitTorus} {G : KineticMatrix}
    {u v : U} {f g : H}

theorem kinetic_schwarz (K : Modes.Kinetic) (u v : U) :
    ‖⟪K.D u,(v:H)⟫_ℂ‖ ≤
      Real.sqrt ((⟪K.D u,(u:H)⟫_ℂ).re * (⟪K.D v,(v:H)⟫_ℂ).re) := by
  letI : PreInnerProductSpace.Core ℂ (↥U) := {
    inner := fun x y => ⟪K.D x,(y:H)⟫_ℂ
    conj_inner_symm := fun x y => (inner_conj_symm _ _).trans (K.symm x y).symm
    re_inner_nonneg := fun u => by change 0 ≤ (⟪K.D u,(u:H)⟫_ℂ).re; linarith only [K.lower u,sq_nonneg ‖(u:H)‖]
    add_left := fun x y z => by rw [map_add,inner_add_left]
    smul_left := fun x y r => by rw [map_smul,inner_smul_left] }
  have he : ‖⟪K.D u,(v:H)⟫_ℂ‖ * ‖⟪K.D v,(u:H)⟫_ℂ‖ ≤
      (⟪K.D u,(u:H)⟫_ℂ).re * (⟪K.D v,(v:H)⟫_ℂ).re :=
    InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) u v
  have hh : ‖⟪K.D v,(u:H)⟫_ℂ‖ = ‖⟪K.D u,(v:H)⟫_ℂ‖ := by
    rw [K.symm v u,norm_inner_symm]
  rw [hh,← sq] at he
  exact Real.le_sqrt_of_sq_le he

theorem mass_upper (x : UnitTorus) (r : ℝ) (u : H) : mass x r u ≤ ‖u‖^2 := by
  rw [mass,← complexL2_integral_norm_sq]
  exact setIntegral_le_integral (square_int u) (ae_of_all _ fun _ => sq_nonneg _)

theorem mass_off {v : H} (hg : Alarm.Inside g y s)
    (hd : r + s < dist x y) (hv : ‖v-g‖ ≤ E) : mass x r v ≤ E^2 := by
  have he : mass x r v = mass x r (v-g) := by
    unfold mass
    refine setIntegral_congr_ae measurableSet_closedBall ?_
    filter_upwards [hg,Lp.coeFn_sub v g] with z hz ht hb
    have hh : z ∉ testing s y := by
      intro hi
      linarith only [dist_triangle x z y,dist_comm x z,Metric.mem_closedBall.mp hb,
        Metric.mem_closedBall.mp hi,hd]
    rw [ht,Pi.sub_apply,hz hh,sub_zero]
  rw [he]
  exact (mass_upper _ _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hv 2)

namespace Gate
variable (p : Gate x r B)

theorem cut_near (hf : Alarm.Inside f x r) (hu : ‖(u:H)-f‖ ≤ E) :
    ‖(u:H) - (p.p.cut u:H)‖ ≤ E := by
  refine le_trans ?_ hu
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf,p.p.ae u,Lp.coeFn_sub (u:H) (p.p.cut u:H), Lp.coeFn_sub (u:H) f]
    with z hz ha hb hc
  rw [hb,hc,Pi.sub_apply,Pi.sub_apply,ha]
  by_cases h : z ∈ testing r x
  · rw [(p.inside _ h).1,Complex.ofReal_one,one_mul,sub_self,norm_zero]
    exact norm_nonneg _
  rw [hz h,sub_zero,← one_sub_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (p.p.interval z).2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (p.p.interval z).1)

theorem cut_energy (hG : matrixCube G (1/8)) (hr : 0 < r)
    (hK : ‖(matrixKinetic G hG).D u‖ ≤ P)
    (hE : 0 ≤ E) (hm : mass x (128*r) u ≤ E^2) :
    let D := (matrixKinetic G hG).D
    (⟪D (p.p.cut u),(p.p.cut u:H)⟫_ℂ).re ≤ 24*B^2/r^2*E^2 + P*E := by
  intro D
  have hd := p.kinetic u hr hG
  have hh : Collar.defect D p.p.cut u ≤ 24*B^2/r^2*E^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact hd.trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (mass_nn _ _ _)).trans hm) (by positivity))
  have hs : ‖(p.p.cut (p.p.cut u):H)‖ ≤ E :=
    (p.p.contract _).trans (le_of_sq_le_sq ((p.upper u).trans hm) hE)
  have he : (⟪D u,(p.p.cut (p.p.cut u):H)⟫_ℂ).re ≤ P*E :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul hK hs (norm_nonneg _) ((norm_nonneg _).trans hK)))
  exact (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl he)

end Gate
end Critical.Shield.Rings
