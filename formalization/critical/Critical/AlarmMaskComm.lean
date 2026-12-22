import Critical.AlarmMaskHeat

/-! The scale of each mask cancels against its heat radius in the
commutator. The loss is thus small uniformly in the insertion index. -/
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

namespace Visit
variable (b : Visit (law P : Measure (Space Ω)) scope) (hv : Regular b.p)

def localizer (c : Lens) := Screen.multiplication (c.onTorus b.radius b.site.z)

theorem localizer_symmetric (c : Lens) (u w : UnitTorusL2) :
    ⟪b.localizer c u,w⟫_ℝ = ⟪u,b.localizer c w⟫_ℝ := by
  rw [localizer,real_pair,real_pair,HalfMask.symmetric]

theorem detect (ω : Space Ω) (i : ℕ) (c : Lens) (u : UnitTorusL2)
    (hu : b.localizer c (b.half W hv ω i u) ≠ 0) :
    ∃ x, c.cut x ≠ 0 ∧ b.plate W hv ω i x ≠ 0 := by
  by_cases hi : i < b.j
  · have hh : Screen.multiplication (c.onTorus b.radius b.site.z)
        (Screen.multiplication (HalfMask.root ((b.paint W hv).m (b.prev i) ω))
          (b.spread hv i u)) ≠ 0 := by
      intro he
      apply hu
      rw [half,HalfMask.op,localizer,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.mul_apply,map_smul,he,smul_zero]
    obtain ⟨y,hy,hm⟩ := HalfMask.detect _ _ _ hh
    refine ⟨Lens.coord b.radius b.site.z y,c.torus_nonzero b.site.z b.radius y hy,?_⟩
    rw [plate,if_pos hi,chart,Lens.project b.site.z b.radius_pos]
    have hM : 0 < q.setup.M := lt_of_lt_of_le (by norm_num) q.setup.amp
    exact mul_ne_zero (mul_pos hM (div_pos (b.p.r.pos _) (b.p.r.pos _))).ne' hm
  · rw [b.half_empty hv hi,ContinuousLinearMap.zero_apply,map_zero] at hu
    exact (hu rfl).elim

theorem comm (ω : Space Ω) (i : ℕ) (c : Lens) (u : UnitTorusL2) :
    ‖b.half W hv ω i (b.localizer c u) - b.localizer c (b.half W hv ω i u)‖ ≤
      (Real.sqrt q.setup.M*c.slope*(4*Real.exp 2)/(⌊b.p.i.length⌋₊:ℝ))*‖u‖ := by
  have hn := b.nPos hv
  have ht := b.p.r.pos (b.prev i+1)
  have hc := c.slope_pos
  have hr := b.radius_pos
  by_cases hi : i < b.j
  · have hh := HalfMask.heat_comm (div_pos ht (sq_pos_of_pos hn))
      (Seed.χ_continuous (b.p.r.t (b.prev i+1))) (Seed.χ_range _) (div_pos hc hr) _
      (c.torus_lip b.site.z hr) u
    let a := (b.paint W hv).m (b.prev i) ω
    have ha : ∀ x, HalfMask.root a x ∈ Set.Icc (0:ℝ) 1 :=
      fun x => ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr ((b.paint W hv).range _ _ _).2⟩
    have hp : Real.sqrt (b.factor i) = Real.sqrt q.setup.M * (b.radius/b.cellRadius i) := by
      rw [factor,if_pos hi,Real.sqrt_mul q.setup.nonneg,
        Real.sqrt_div (show 0 ≤ b.time from (b.p.r.pos _).le)]
      rfl
    have hw := b.cellRadius_pos i
    rw [half,HalfMask.op,localizer,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      map_smul,HalfMask.commute (c.onTorus _ _),← smul_sub,← map_sub,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((HalfMask.contract _ ha _).trans hh)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [hp,Real.sqrt_div ht.le,Real.sqrt_sq hn.le]
    change Real.sqrt q.setup.M * (b.radius/b.cellRadius i) *
      (c.slope / b.radius * (b.cellRadius i/(⌊b.p.i.length⌋₊:ℝ)) *
      (4*Real.exp 2)*‖u‖) = _
    field_simp
    ring
  · rw [b.half_empty hv hi,ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply,
      map_zero,sub_zero,norm_zero]
    positivity

end Visit
end Critical.Shield.Alarm
