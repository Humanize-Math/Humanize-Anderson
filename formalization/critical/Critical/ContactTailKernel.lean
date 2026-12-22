import Critical.ContactTailMoment
import Critical.ShortSpatialDecay

/-! A polynomial tail estimate in the physical length units. The
same fourth-power volume is used for either endpoint. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter ShortTest.ShortAt
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {F : Ω → UnitTorus × UnitTorus → ℂ} {g H U w K : ℝ}

def majorant (w U : ℝ) (z : UnitTorus × UnitTorus) :=
  U / w^4 * decay w 16 z.1 z.2

structure TailRows (Q : ProbabilityMeasure Ω)
    (F : Ω → UnitTorus × UnitTorus → ℂ) (w g H U : ℝ) : Prop where
  cutoff : ∀ z p, ‖F z p‖ ≤ majorant w U p
  exceptional : ∀ p, (Q : Measure Ω).real {z | H*g*majorant w U p < ‖F z p‖} ≤ g^58

variable (hw : 0 < w) (hu : 0 ≤ U)

include hw in
theorem majorant_cont : Continuous (majorant w U) := by
  unfold majorant decay
  exact continuous_const.mul (continuous_const.div
    ((continuous_const.add ((continuous_snd.dist continuous_fst).div_const w)).pow _)
    (fun _ => by positivity))

theorem majorant_symm (x y : UnitTorus) : majorant w U (x,y) = majorant w U (y,x) := by
  simp only [majorant,decay,dist_comm]

include hw hu

theorem majorant_row (x : UnitTorus) : (∫ y, majorant w U (x,y)) ≤ 32*U := by
  simp only [majorant,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (decay_mass hw le_rfl x) (by positivity : 0 ≤ U/w^4)).trans_eq
    (by field_simp; ring)

theorem envelope_of_point (hb : ∀ z p, ‖F z p‖ ≤ majorant w U p)
    (he : ∀ p, (∫ z, ‖F z p‖^58 ∂(Q : Measure Ω)) ≤ (2*H*majorant w U p*g)^58) (hg : 0 < g) (hh : 1 ≤ H)
    (hm : Measurable (Function.uncurry F))
    (hk : (2*(32*U)^2*g)^2*(1+64*H*U)^58 ≤ K/4) :
    Nonempty (Envelope Q F g K) := by
  have hp := zero_lt_one.trans_le hh
  have h₀ (p) : 0 ≤ majorant w U p :=
    mul_nonneg (by positivity) (decay_pos hw 16 _ _).le
  have hr (x : UnitTorus) :
      (∫ y, 2*H*majorant w U (x,y)*g) ≤ 64*H*U*g := by
    rw [integral_mul_const,integral_const_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (majorant_row hw hu x)
      (by positivity : 0 ≤ 2*H)) hg.le).trans_eq (by ring)
  refine ⟨⟨fun p => 2*H*majorant w U p*g,
    (measurable_const.mul (majorant_cont (U := U) hw).measurable).mul measurable_const,
    fun p => mul_nonneg (mul_nonneg (by positivity) (h₀ p)) hg.le,
    2*H*(U/w^4)*g,?_,64*H*U,by positivity,hr,?_,?_,32*U,by positivity,?_,hk⟩⟩
  · intro p
    have hc : majorant w U p ≤ U/w^4 :=
      mul_le_of_le_one_right (by positivity) (decay_le_one hw 16 _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) hg.le
  · intro y
    simp_rw [fun x => majorant_symm (w := w) (U := U) x y]
    exact hr y
  · exact he
  · intro z x
    have hi : Integrable (fun y => majorant w U (x,y)) :=
      ((majorant_cont hw).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hF : Measurable (fun y => F z (x,y)) :=
      hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hj : Integrable (fun y => F z (x,y)) := hi.mono' hF.aestronglyMeasurable
      (.of_forall fun _ => hb z _)
    exact (integral_mono hj.norm hi (fun _ => hb z _)).trans (majorant_row hw hu x)

theorem TailRows.envelope (h : TailRows Q F w g H U) (hg : 0 < g) (hh : 1 ≤ H)
    (hm : Measurable (Function.uncurry F))
    (hk : (2*(32*U)^2*g)^2*(1+64*H*U)^58 ≤ K/4) :
    Nonempty (Envelope Q F g K) := by
  refine envelope_of_point hw hu h.cutoff ?_ hg hh hm hk
  intro p
  have h₀ : 0 ≤ majorant w U p :=
    mul_nonneg (by positivity) (decay_pos hw 16 _ _).le
  exact moment58 (hm.comp (measurable_id.prodMk measurable_const)) h₀ hg.le hh
    (fun z => h.cutoff z p) (h.exceptional p)

end Critical.Stay.Source
