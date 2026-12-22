import Critical.AlarmMaskMobile
import Critical.AlarmMaskFlat

/-! Compact localization of each physical response from the inverse
commutator, at a constant independent of the chosen earlier time. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

open Mass Method

private theorem scale_commutator {δ κ w : ℝ} (hk : Slope δ κ) (hd : 0 < δ)
    (hw : 0 < w) (hu : w ≤ 1) (hπ : 2*Real.pi*w ≤ 1)
    {G : KineticMatrix} {hG : matrixCube G (1/8)}
    {A : RealAxis.HeatSymbol} {D : Kinetic} {s : ℝ} (p : Medium A D s δ)
    (ha : A = matrixHeat G hG) (he : D = matrixKinetic G hG) (hs : s = w^2)
    (hp : Decay.Prepared p.U w heatCost) (χ : C(UnitTorus,ℝ)) {r : ℝ} (hr : 0 < r)
    (hl : ∀ x y, |χ x - χ y| ≤ r*dist x y) :
    ‖Screen.multiplication χ*p.step.R - p.step.R*Screen.multiplication χ‖ ≤
      HalfMask.price δ κ * r * w^3 := by
  subst A D s
  exact HalfMask.inverse_comm hw hu hd hk.1 (hk.2 hw hu hπ hG p hp) χ hr hl

namespace Track
variable {b : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω} (x : Track b ω)

theorem normalized_comm (hr : b.p.Origin W φ L B) {κ : ℝ} (hk : Slope (10*q.setup.δ) κ)
    (hu : b.radius ≤ 1) (hπ : 2*Real.pi*b.radius ≤ 1) (d : ℕ) {c : Lens} {r : ℝ}
    (hc : c.Flat r) (hp : 0 < r) (hw₁ : b.radius*(c.width+1) < 1/2)
    (hw₂ : b.radius*(c.width+1/r) < 1/2) (f : EuclideanRealL2) :
    ‖b.localizer c ((x.level d).output f) - (x.level d).output (c.act f)‖ ≤
      HalfMask.price (10*q.setup.δ) κ * r * ‖f‖ := by
  let w := Real.sqrt (x.level d).s
  have hw : 0 < w := Real.sqrt_pos.mpr (x.level d).stage.pos
  have he : (x.level d).s = w^2 := (Real.sq_sqrt (x.level d).stage.pos.le).symm
  have hw' : w ≤ b.radius := Real.sqrt_le_sqrt (x.prior d)
  have hj : b.j-d < b.p.r.k := (Nat.sub_le _ _).trans_lt b.inside
  obtain ⟨G,hG,hD,hA⟩ := hr.represent (b.j-d)
  have h : Decay.Prepared (x.medium d).U w heatCost := hr.prepared hj ω hw
    (((b.p.r.step _ hj).1.trans_eq (x.medium_time d).symm).trans_eq he)
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  let C := HalfMask.price (10*q.setup.δ) κ
  have hC : 0 ≤ C := HalfMask.price_pos hd hk.1
  let M := b.localizer c
  let R := (x.medium d).step.R
  have hm : ‖M*R-R*M‖ ≤ C*(r/b.radius)*w^3 :=
    scale_commutator hk hd hw (hw'.trans hu)
      ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans hπ) (x.medium d)
      hA hD he h _ (div_pos hp b.radius_pos) (hc.physical hp b.radius_pos hw₂ b.site.z)
  let y := (b.site.window ω).view.adjoint f
  have hy : ‖y‖ ≤ ‖f‖ := (b.site.window ω).lift_norm f
  have hl (g : EuclideanRealL2) :
      (x.level d).output g = R (b.time⁻¹ • (b.site.window ω).view.adjoint g) := by
    unfold R
    rw [x.inverse_medium]
    rfl
  rw [hl,hl,b.lift_cut ω c hw₁ f]
  have hv : b.time⁻¹ • M y = M (b.time⁻¹ • y) :=
    ((M.restrictScalars ℝ).map_smul b.time⁻¹ y).symm
  have ht : 0 < b.time := b.p.r.pos _
  have hb := b.radius_pos
  change ‖M (R (b.time⁻¹ • y)) - R (b.time⁻¹ • M y)‖ ≤ _
  rw [hv]
  refine ((M*R-R*M).le_of_opNorm_le hm (b.time⁻¹ • y)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hw' 3)
    (show 0 ≤ C*(r/b.radius) by positivity))
    (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ht.le)) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ,show b.radius^2=b.time from Real.sq_sqrt ht.le]
  change C*(r/b.radius)*(b.time*b.radius)*(b.time⁻¹*‖f‖) = C*r*‖f‖
  field_simp
  ring

end Track

theorem Visit.inside_localizer (b : Visit (law P : Measure (Space Ω)) scope)
    (c : Lens) (u : UnitTorusL2) :
    Inside (b.localizer c u) b.site.z (b.radius*c.width) := by
  filter_upwards [HalfMask.point (c.onTorus b.radius b.site.z) u] with y hy h'
  rw [localizer,hy]
  by_cases hh : c.onTorus b.radius b.site.z y = 0
  · rw [hh,Complex.ofReal_zero,zero_mul]
  have he := c.extent (c.torus_nonzero b.site.z b.radius y hh)
  have ht := b.chart_dist (Lens.coord b.radius b.site.z y)
  rw [Visit.chart,Lens.project b.site.z b.radius_pos,dist_comm] at ht
  exact (h' (ht.trans (mul_le_mul_of_nonneg_left he b.radius_pos.le))).elim

end Critical.Shield.Alarm
