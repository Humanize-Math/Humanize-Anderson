import Critical.AlarmMassInserted
import Critical.LocalMaskScale

/-! The mean jumps are also negligible. The volume factor of
one cell cancels the number of cells before the earlier activation
probability is used. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N τ n κ : ℝ} {s : Setup β}
    {i : Cutoff} {m : Method s} {r : Mesh s N τ}
    {L B c H J : ℝ} {hn : 0 < n} {j : ℕ}
    {G : KineticMatrix} {hG : matrixCube G (1/8)}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)

theorem rare_first {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {w D P : ℝ} (b : Cover w) (i : Fin b.n) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < D)
    (hP : 0 ≤ P) (A : Fin b.n → Set Z) (hm : ∀ j, MeasurableSet (A j))
    (ha : ∀ j, μ.real (A j) ≤ P) (F : Z → ℝ) (hf : Measurable F)
    (hB : 0 ≤ B) (hb : ∀ z, |F z| ≤ B)
    (hn : ∀ z, (∀ j ∈ neighborhood b i D, z ∉ A j) → F z = 0) :
    |∫ z, F z ∂μ| ≤ B*(2*D+1)^4*P := by
  let s := neighborhood b i D
  let G (j) := (A j).indicator (fun _ => B)
  have hg (j) : Integrable (G j) μ := (integrable_const _).indicator (hm j)
  have he (j) : (∫ z, G j z ∂μ) ≤ B*P := by
    unfold G
    rw [integral_indicator (hm j),setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (ha j) hB
  have hi : Integrable F μ := (integrable_const B).mono' hf.aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hh : (∫ z, |F z| ∂μ) ≤ ∫ z, (∑ j ∈ s, G j z) ∂μ := by
    refine integral_mono hi.abs (integrable_finset_sum s (fun j _ => hg j)) ?_
    intro z
    have h₀ (j) (_ : j ∈ s) : 0 ≤ G j z := Set.indicator_nonneg (fun _ _ => hB) _
    by_cases hz : ∀ j ∈ s, z ∉ A j
    · change |F z| ≤ _
      rw [hn z hz,abs_zero]
      exact Finset.sum_nonneg h₀
    push_neg at hz
    obtain ⟨j,hj,hz⟩ := hz
    refine le_trans ?_ (Finset.single_le_sum h₀ hj)
    change |F z| ≤ (A j).indicator (fun _ => B) z
    rw [Set.indicator_of_mem hz]
    exact hb z
  rw [integral_finset_sum s (fun j _ => hg j)] at hh
  refine (abs_integral_le_integral_abs).trans
    (hh.trans ((Finset.sum_le_sum (s := s) fun j _ => he j).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (nearby b i hw hu hd)
    (mul_nonneg hB hP)).trans_eq (by ring)

namespace Crossing
variable (h : Crossing i m r B c hn j hG κ)

theorem observed_first (hJ : 0 ≤ J)
    (ha : ∀ l, (supply P).real (m.active W φ i r B c (matrixKinetic G hG)
      (matrixHeat G hG) hn j l) ≤ J) :
    (crossRadius r j)^2 * |∫ z, h.observed W φ z ∂(supply P)| ≤ jumpSize s κ*(2*4+1)^4*J := by
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let w := crossRadius r j
  let b := r.tiles j
  let A := m.active W φ i r B c d a hn j
  let Z := m.data W φ i r j
  let F (k : Fin b.n) (u) := impact b k (h.post u) (h.pre u)
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hu : w ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact r.unit _ h.valid.le⟩
  have ha' (k) : MeasurableSet (A k) := CellsData.event_measurable _ _
  have hf (k u) : |F k u| ≤ jumpSize s κ := (h.impact_cell u k).bound
  have hM : 0 ≤ 4*s.M := mul_nonneg (by norm_num) s.nonneg
  have hs : 0 ≤ jumpSize s κ := mul_nonneg hM (sq_nonneg _)
  have hi (k : Fin b.n) : Integrable (fun z => F k (Z z)) (supply P) := by
    refine (integrable_const (jumpSize s κ)).mono'
      ((h.measurable k).comp (m.data_measurable W φ i r j)).aestronglyMeasurable ?_
    exact .of_forall (fun z => by rw [Real.norm_eq_abs]; exact hf k (Z z))
  have hz (k : Fin b.n) : |∫ z, F k (Z z) ∂(supply P)| ≤ jumpSize s κ*(2*4+1)^4*J := by
    refine rare_first b k hw hu (by norm_num : (0:ℝ) < 4) hJ A ha' ha
      (fun z => F k (Z z)) ((h.measurable k).comp (m.data_measurable W φ i r j))
      hs (fun z => hf k (Z z)) ?_
    intro z hn'
    apply Impact.vanish
    intro f h'
    apply sub_eq_zero.mp
    rw [← ContinuousLinearMap.sub_apply,h.jump]
    refine (insertion_cell i m r B c d a hn j k (Z z) f h').2 ?_
    intro k' hk'
    have h₀ : z ∉ m.active W φ i r B c d a hn j k' := hn' k' hk'
    rw [m.active_eq] at h₀
    exact h₀
  have eq (z) : h.observed W φ z = w^2 * ∑ k, F k (Z z) :=
    impact_sum b (h.post (Z z)) (h.pre (Z z)) hw
  simp_rw [eq]
  rw [integral_const_mul,integral_finset_sum _ (fun k _ => hi k),abs_mul,
    abs_of_nonneg (sq_nonneg _),← mul_assoc,show (crossRadius r j)^2*w^2 = w^4 by
      change w^2*w^2 = w^4
      ring]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun k _ => hz k))) (by positivity : 0 ≤ w^4)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    mul_comm (w^4)]
  exact mul_le_of_le_one_left (by positivity) (b.number hw hu)

end Crossing
end Critical.Shield.Alarm.Mass
