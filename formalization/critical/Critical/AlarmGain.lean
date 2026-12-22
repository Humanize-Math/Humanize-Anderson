import Critical.AlarmWaves

/-! No small moment is needed for the linear projection step. The
large-diameter bound already controls the integrated covariance with a
constant. A wider interior will recover the missing power of L in the
strip contribution. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

theorem integrated_mixing {γ D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {t r : ℝ} {ht : 0 < t} (_ : Kernel μ V ht),
      0 < r → Mixing μ V ht r D γ → weighted_integral μ V ht r ≤ C := by
  obtain ⟨B,hB,hIntegral⟩ := exists_weighted_cumulant_crude_integral_le hγ 3
  refine ⟨B*D, by positivity, ?_⟩
  intro Z _ μ _ V t r ht k hr hFar
  let d := r^(4*3)
  have hd : 0 < d := pow_pos hr _
  have hx (z) : ‖(d:ℂ)*k.relative z‖ ≤
      D*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r))) := by
    unfold d
    rw [← slot_cumulant k r z]
    exact hFar z
  have hi := hIntegral hr (le_refl 0) hD hD
    (fun z => (d:ℂ)*k.relative z) (measurable_const.mul k.measurable)
    (fun z => (hx z).trans (mul_le_of_le_one_right hD
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ.le
        (div_nonneg (uvVertexDiameter_nonneg _) hr.le)))))) hx
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le] at hi
  have he : (∫ z, uvScaledExteriorWeight r 8 z * (d * ‖k.relative z‖)) =
      d * (∫ z, uvScaledExteriorWeight r 8 z * ‖k.relative z‖) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ mul_left_comm (uvScaledExteriorWeight r 8 z) d ‖k.relative z‖)
  rw [he] at hi
  refine (le_of_mul_le_mul_left hi hd).trans_eq ?_
  norm_num

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B α : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem Visit.Retained.uniform (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hp : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop)
    {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) (hα : 0 < α) (he : Tendsto u atTop (𝓝 α))
    (hd : DiagonalTail (α/2) (2*α)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n in atTop,
      weighted_integral (law P : Measure (Space Ω)) (step n).effective
        (mul_pos (hu n) (b n).positive) (length b n^(-20:ℝ)*(b n).radius) ≤ H := by
  obtain ⟨C,γ,hC,hγ,hM⟩ := physical_mixing W φ m L B hα hd
  obtain ⟨D,hD,hI⟩ := integrated_mixing hγ hC
  have hh : ∀ᶠ n in atTop, u n ∈ Set.Icc (α/2) (2*α) :=
    he.eventually (Icc_mem_nhds (by linarith) (by linarith))
  refine ⟨D,hD,?_⟩
  filter_upwards [hl.eventually hM,hh] with n hm hi
  let v := b n
  let z := step n
  have hc : v.p.Blended P (hu n) C γ := by
    suffices ∀ p : Course (Space Ω) m, p.Origin W φ L B → length b n = p.i.length →
        p.Blended P (hu n) C γ from this _ (h n) rfl
    rintro p ⟨N,i,c,x,G,hG,hs,r,fit,start,hp,hm',_,rfl⟩ he'
    exact hm (x := x) hG hs r fit start hp hm' he' (hu n) hi
  have ha (l) (hl : l < z.k) (i) :
      (law P : Measure (Space Ω)).real (v.p.site l i).event ≤
        Real.exp (-(β/2)*v.p.i.length) := by
    have hh := v.prior_cost (h n).regular l (hl.trans_le z.prior) i
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  have hw := mul_pos (Real.rpow_pos_of_pos v.p.i.length_pos (-20)) v.radius_pos
  obtain ⟨k⟩ := z.physical_kernel (h n) hp (mul_pos (hu n) v.positive)
  exact hI k hw (hc z.k (z.prior.trans_lt v.inside) hw z.start z.next.le ha z.stage k)

end Critical.Shield.Alarm

