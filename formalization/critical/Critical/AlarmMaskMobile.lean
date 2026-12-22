import Critical.AlarmMaskAligned
import Critical.AlarmMaskChartLift

/-! No commutator hypothesis on the selected paths. The actual
earlier response is bounded and commutes with every fixed rescaled
Lipschitz cutoff in the iterated limit. -/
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


namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}

theorem small_radius (a : TestingScale (windows v z)) :
    Tendsto (fun n => (v n).radius) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using a.vanishing.sqrt

theorem ready_radius (a : TestingScale (windows v z)) (c : Lens) :
    ∀ᶠ p in rareIteratedLimit, (v p.2).radius*(c.width+1) < 1/2 ∧
      (v p.2).radius ≤ 1 ∧ 2*Real.pi*(v p.2).radius ≤ 1 := by
  have ht := (small_radius a).comp iterated_second
  have ht₁ := ht.mul_const (c.width+1)
  have ht₂ := ht.const_mul (2*Real.pi)
  rw [zero_mul] at ht₁
  rw [mul_zero] at ht₂
  filter_upwards [ht₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    ht.eventually (gt_mem_nhds zero_lt_one),
    ht₂.eventually (gt_mem_nhds zero_lt_one)] with p h₁ h₂ h₃
  exact ⟨h₁,h₂.le,h₃.le⟩

private theorem close_cut {A B : ℕ × ℕ → Beam}
    (h : ∀ f, Tendsto (fun p => A p f - B p f) rareIteratedLimit (𝓝 0))
    (c : Lens) (f : EuclideanRealL2)
    (ht : Tendsto (fun p => B p (c.act f) - (v p.2).localizer c (B p f))
      rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p => A p (c.act f) - (v p.2).localizer c (A p f))
      rareIteratedLimit (𝓝 0) := by
  have he : Tendsto (fun p => (v p.2).localizer c (A p f-B p f))
      rareIteratedLimit (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun p => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (h f)))
    exact HalfMask.contract _ (c.torus_range _ _) _
  have hx := ((h (c.act f)).add ht).sub he
  rw [zero_add,sub_zero] at hx
  exact hx.congr fun i => by rw [map_sub]; abel

theorem Aligned.cut (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)
    (c : Lens) (f : EuclideanRealL2) :
    Tendsto (fun p => x.inverseLift d p (c.act f) -
      (v p.2).localizer c (x.inverseLift d p f)) rareIteratedLimit (𝓝 0) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨κ,hκ⟩ := Mass.slope hd
  let C := HalfMask.price (10*q.setup.δ) κ
  have hC : 0 ≤ C := HalfMask.price_pos hd hκ.1
  have ht := (a.small.sqrt.const_mul (C*c.slope)).mul_const ‖f‖
  rw [Real.sqrt_zero,mul_zero,zero_mul] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [ready_radius a c] with p hp
  let r := (x.track p.2).medium (d+p.1)
  let s := ((x.track p.2).level (d+p.1)).s
  let t := (v p.2).radius
  let M := (v p.2).localizer c
  let u := (windows v z p.2).view.adjoint f
  have hs : 0 < s := r.step.pos
  have ht : 0 < t := (v p.2).radius_pos
  have hf : ‖u‖ ≤ ‖f‖ := (windows v z p.2).lift_norm f
  have hl : (windows v z p.2).view.adjoint (c.act f) = M u :=
    (v p.2).lift_cut _ _ hp.1 f
  have hm : ‖M*r.step.R - r.step.R*M‖ ≤ C*(c.slope/t)*Real.sqrt s^3 :=
    (x.track p.2).inverse_comm (hr p.2) hκ hp.2.1 hp.2.2 (d+p.1) c
  change ‖r.step.R ((s⁻¹:ℝ) • (windows v z p.2).view.adjoint (c.act f)) -
    M (r.step.R ((s⁻¹:ℝ) • u))‖ ≤ _
  have hv : s⁻¹ • M u = M (s⁻¹ • u) := ((M.restrictScalars ℝ).map_smul s⁻¹ u).symm
  rw [hl,hv,norm_sub_rev]
  have hc := c.slope_pos
  refine ((M*r.step.R-r.step.R*M).le_of_opNorm_le hm (s⁻¹ • u)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),b.time p,Real.sqrt_div hs.le]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hs.le)) (by positivity)).trans_eq ?_
  change C*(c.slope/t)*Real.sqrt s^3*(s⁻¹*‖f‖) = C*c.slope*(Real.sqrt s/t)*‖f‖
  rw [pow_succ,Real.sq_sqrt hs.le]
  field_simp
  ring

def Aligned.mobile (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B) :
    x.Mobile d a false where
  K := Medium.ceiling a.α (10*q.setup.δ)
  nonneg := Medium.ceiling_nonneg b.pos (mul_pos (by norm_num) q.setup.pos)
  size := b.size hr
  cuts c f := close_cut (b.approx hr) c f (b.cut hr c f)

def rawMobile (x : Series v z) (d : ℕ) (a : TestingScale (windows v z)) :
    x.Mobile d a true where
  K := 1
  nonneg := zero_le_one
  size := .of_forall fun p => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f =>
    ((a.contract p _).trans ((windows v z p.2).lift_norm f)).trans_eq (one_mul _).symm
  cuts := by
    intro c f
    refine close_cut (A := x.distorted d a true)
      (B := fun p => (windows v z p.2).view.adjoint) (v := v) ?_ c f ?_
    · intro k
      exact a.remove_all k
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [ready_radius a c] with p hp
      have he : (windows v z p.2).view.adjoint (c.act f) =
          (v p.2).localizer c ((windows v z p.2).view.adjoint f) :=
        (v p.2).lift_cut (z p.2) c hp.1 f
      exact (sub_eq_zero.mpr he).symm

end Series
end Critical.Shield.Alarm
