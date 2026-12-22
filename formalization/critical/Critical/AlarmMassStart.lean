import Critical.AlarmMassNoiseCell
import Critical.AlarmMassLocal
import Critical.AlarmTapeCost
import Critical.AlarmAgreement

/-! Initial term at a finite cutoff. The local construction works on
every completed tape, while its expectations use only the actual law. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 920000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  {w B δ κ D H : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
  (c : ℝ) (b : Cover w) (p : Tape 0 → Medium a d (w^2) δ)

def initialSquare (p : Medium a d (w^2) δ) :=
  (⟪p.U unitVector,p.step.R (p.U unitVector)⟫_ℂ).re

def baseError (δ κ : ℝ) :=
  2*remote δ κ 1*((16+2*greenCost δ κ 1)/4)

def baseMoment (δ κ w : ℝ) (i : Cutoff) (c D : ℝ) :=
  greenCost δ κ 1 ^ 2 * (((4*w)^4)^2 * noisePrice i (c-1) D)

def baseCost (δ κ w H : ℝ) (i : Cutoff) (c D : ℝ) :=
  regionalCost (baseMoment δ κ w i c D)
    (baseError δ κ * Real.exp (-(κ/3/16)*H)) (4*greenCost δ κ 1) H (κ/3/16)

theorem initial_local (hj : 0 < r.k) (hB : 0 ≤ B)
    (hD : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2)
    (hH : 8 ≤ H) (hpad : 8*m.padding φ i r 0 ≤ H*w)
    (he : ∀ u, (p u).U = (base i B c d 0).V u)
    (hp : ∀ u, StartSite (p u) κ) :
    Nonempty (LocalCells W φ i m r 0 b
      (fun z => initialSquare (p (m.data W φ i r 0 z)))
      (baseMoment δ κ w i c D) (baseError δ κ) (4*greenCost δ κ 1) H (κ/3)) := by
  let U := base i B c d 0
  let Z := m.data W φ i r 0
  have hw := (hp 0).lower
  have hu := (hp 0).upper
  have hd := (hp 0).gap
  have hk := (hp 0).slope
  have hg := greenCost_nonneg hd κ 1
  have hr := remote_nonneg hd κ 1
  have hM : 0 ≤ ((4*w)^4)^2 * noisePrice i (c-1) D :=
    mul_nonneg (sq_nonneg _) (noisePrice_nonneg i _ _)
  have hz : Measurable Z := m.data_measurable W φ i r 0
  have hm : Measurable (fun u => (p u).U unitVector) := by
    simp_rw [he]
    exact U.meas _
  have hR : Measurable (fun u => (p u).step.R) :=
    U.inverse_measurable (Screen.corr a (w^2)) (fun u => snapshot_inverse U (p u) rfl (he u))
  have hF (k) : Measurable (fun u => term b k (p u)) := by
    have hh := measurable_operator_apply_random (fun u => (p u).step.R)
      (fun v => hR.apply_continuousLinearMap v) hm
    have h₀ : Continuous (fun z : UnitTorusL2 × UnitTorusL2 => (⟪z.1,z.2⟫_ℂ).re) :=
      Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
    exact (h₀.measurable.comp (((slice_continuous b k).measurable.comp hm).prodMk hh)).div_const _
  refine ⟨⟨hj,hw,hu,by unfold baseMoment; exact mul_nonneg (sq_nonneg _) hM,
    by unfold baseError; positivity,by positivity,by linarith only [hH],by positivity,hpad,
    (fun k u => term b k (p u)),(fun _ => term_sum b _ hw),hF,
    (fun k u => (hp u).size_term b k),?_,?_⟩⟩
  · intro k
    have hi (l) : Integrable (fun z => ‖slice b l ((p (Z z)).U unitVector)‖^4) (supply P) := by
      have hh := (((slice_continuous b l).measurable.comp hm).comp hz).norm
      refine memLp_one_iff_integrable.mp (MemLp.of_bound
        (hh.pow_const 4).aestronglyMeasurable (2^4) ?_)
      filter_upwards with z
      change ‖‖slice b l ((p (Z z)).U unitVector)‖^4‖ ≤ _
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hp _).amplitude b l) 4
    have ht : Integrable (fun z => term b k (p (Z z))^2) (supply P) := by
      refine (MemLp.of_bound (p := 2) (((hF k).comp hz).aestronglyMeasurable) (4*greenCost δ κ 1)
        (.of_forall fun z => ?_)).integrable_sq
      rw [Real.norm_eq_abs]
      exact (hp _).size_term b k
    refine term_second b k (fun z => p (Z z)) hw hu hk (fun z => hp _) hM hi ?_ ht
    intro l
    have hh := hi l
    simp_rw [he] at hh ⊢
    exact cell_fourth W φ i m r (c-1) b l hw hB hD hh
  · intro k R hR u v hv
    have h₀ : w ≤ R := by linarith only [mul_le_mul_of_nonneg_right hH hw.le,hR]
    refine (hp u).local_term b k (hp v) h₀ ?_
    intro f hf
    rw [he,he]
    have hh : ∀ s, ∀ z ∈ testing (R + m.cost r 1 0) (b.center k),
        (u s z).re = (v s z).re := by
      rw [cost,Finset.range_zero,Finset.sum_empty,add_zero]
      exact hv
    exact agreement i m r B c d a zero_lt_one 0 le_rfl 0 hh f hf

theorem initial_cost (hj : 0 < r.k) (hB : 0 ≤ B)
    (hD : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2)
    (hH : 8 ≤ H) (hpad : 8*m.padding φ i r 0 ≤ H*w)
    (he : ∀ u, (p u).U = (base i B c d 0).V u)
    (hp : ∀ u, StartSite (p u) κ) (b : Cover w) :
    ∃ c₀ : ℝ, (∫ z, (initialSquare (p (m.data W φ i r 0 z))-c₀)^2 ∂(supply P)) ≤
      baseCost δ κ w H i c D :=
  (initial_local W φ i m r c b p hj hB hD hH hpad he hp).some.regions.square

end Critical.Shield.Alarm.Mass
