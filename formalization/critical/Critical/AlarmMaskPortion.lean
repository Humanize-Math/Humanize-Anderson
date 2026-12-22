import Critical.AlarmMaskMass
import Critical.AlarmMaskBall

/-! A physical cell of the half mask only sees inputs within twice
its radius. For a localized input, only the lit cells near the
observation centre can contribute. -/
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


open Metric Mass

namespace Visit
variable (b : Visit (law P : Measure (Space Ω)) scope) (hv : Regular b.p)
    (ω : Space Ω) (i : ℕ)

def cover (i : ℕ) : Seed.Cover (b.cellRadius i) := b.p.r.tiles (b.prev i)

theorem half_ae (u : UnitTorusL2) :
    let t := b.p.r.t (b.prev i+1)
    let σ := t/(⌊b.p.i.length⌋₊:ℝ)^2
    let a := (b.paint W hv).m (b.prev i) ω
    ∀ᵐ x ∂(volume : Measure UnitTorus), b.half W hv ω i u x =
      (Real.sqrt (b.factor i):ℂ)*((Real.sqrt (a x):ℂ)*
        (∫ y, Screen.CutHeat.kernel σ (Seed.χ t) (x,y) * u y)) := by
  intro t σ a
  have hs : 0 < σ := div_pos (b.p.r.pos _) (sq_pos_of_pos (b.nPos hv))
  have he : ∀ᵐ x ∂(volume : Measure UnitTorus), b.spread hv i u x =
      ∫ y, Screen.CutHeat.kernel σ (Seed.χ t) (x,y) * u y :=
    boundedIntegralKernelOperator_coe (Screen.CutHeat.kernel_measurable σ (Seed.χ_measurable t))
      (torusHeatKernel_bounded (L := 1) hs).choose_spec.1
      (fun z => (Screen.CutHeat.kernel_norm_le σ (Seed.χ_range t) z).trans
        ((torusHeatKernel_bounded (L := 1) hs).choose_spec.2 z)) u
  let m := Screen.multiplication (HalfMask.root a) (b.spread hv i u)
  filter_upwards [he,HalfMask.point (HalfMask.root a) (b.spread hv i u),
    Lp.coeFn_smul (Real.sqrt (b.factor i):ℂ) m] with x hx hy hz
  change (((Real.sqrt (b.factor i):ℂ) • m : UnitTorusL2) x) = _
  rw [hz,Pi.smul_apply,smul_eq_mul]
  unfold m
  rw [hy,hx]
  rfl

theorem portion (j : Fin (b.cover i).n) (u : UnitTorusL2) :
    ‖slice (b.cover i) j (b.half W hv ω i u)‖ ≤
      ‖b.half W hv ω i‖ * ‖HalfMask.cut ((b.cover i).center j) (2*b.cellRadius i) u‖ := by
  let p := b.cover i
  let w := b.cellRadius i
  let S := closedBall (p.center j) (2*w)
  let v := HalfMask.cut (p.center j) (2*w) u
  have hv' : ⇑v =ᵐ[(volume : Measure UnitTorus)] S.indicator u :=
    by unfold v HalfMask.cut; exact MemLp.coeFn_toLp _
  let T := b.half W hv ω i
  have h : slice p j (T u) = slice p j (T v) := by
    apply Lp.ext
    filter_upwards [slice_ae p j (T u),slice_ae p j (T v),
      b.half_ae (W := W) hv ω i u,b.half_ae (W := W) hv ω i v] with x hx hy h₁ h₂
    rw [hx,hy]
    by_cases hz : x ∈ p.label ⁻¹' ({j} : Set (Fin p.n))
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      unfold T
      rw [h₁,h₂]
      congr 2
      apply integral_congr_ae
      filter_upwards [hv'] with y he
      by_cases h : y ∈ S
      · rw [he,Set.indicator_of_mem h]
      have hd : 2*w < dist y (p.center j) := lt_of_not_ge h
      have hb : dist x (p.center j) ≤ w := site_radius p j hz
      have hw : 0 < w := b.cellRadius_pos _
      have ht : w/10 ≤ dist x y := by
        linarith only [hd,hb,hw,dist_triangle y x (p.center j),dist_comm x y]
      rw [Screen.CutHeat.kernel,Seed.χ_outer (b.p.r.pos _) x y ht,Complex.ofReal_zero,
        zero_mul,zero_mul,zero_mul]
    · rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz]
  rw [h]
  exact (slice_norm p j _).trans (T.le_opNorm v)

theorem quiet (j : Fin (b.cover i).n) (hj : j ∉ b.lit W hv 1 (b.prev i) ω)
    (u : UnitTorusL2) {R : ℝ} (hu : Inside u b.site.z R)
    (hh : R + 2*b.cellRadius i < b.p.i.length*b.cellRadius i) :
    slice (b.cover i) j (b.half W hv ω i u) = 0 := by
  classical
  let p := b.cover i
  let w := b.cellRadius i
  apply Lp.ext
  filter_upwards [slice_ae p j (b.half W hv ω i u),b.half_ae (W := W) hv ω i u,
    Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx hy hz
  rw [hx,hz,Pi.zero_apply]
  by_cases he : x ∈ p.label ⁻¹' ({j} : Set (Fin p.n))
  · rw [Set.indicator_of_mem he,hy]
    by_cases hm : (b.paint W hv).m (b.prev i) ω x = 0
    · rw [hm,Real.sqrt_zero,Complex.ofReal_zero,zero_mul,mul_zero]
    have hn : b.p.i.length*w ≤ dist b.site.z (p.center j) := by
      by_contra! h
      apply hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,x,he,hm⟩
      rw [mem_ball,pow_one]
      exact h
    suffices ∀ σ : ℝ, (∫ y, Screen.CutHeat.kernel σ (Seed.χ (b.p.r.t (b.prev i+1))) (x,y) * u y) = 0 by
      rw [this,mul_zero,mul_zero]
    intro σ
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu] with y h
    rw [Pi.zero_apply]
    by_cases hd : y ∈ testing R b.site.z
    · have h₀ : dist y b.site.z ≤ R := hd
      have hb : dist x (p.center j) ≤ w := site_radius p j he
      have hw : 0 < w := b.cellRadius_pos _
      change R+2*w < b.p.i.length*w at hh
      have ht : w/10 ≤ dist x y := by
        linarith only [h₀,hb,hw,hn,hh,dist_triangle b.site.z y (p.center j),
          dist_triangle y x (p.center j),dist_comm x y,dist_comm y b.site.z]
      rw [Screen.CutHeat.kernel,Seed.χ_outer (b.p.r.pos _) x y ht,Complex.ofReal_zero,zero_mul,zero_mul]
    · rw [h hd,mul_zero]
  · rw [Set.indicator_of_not_mem he]

end Visit
end Critical.Shield.Alarm
