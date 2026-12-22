import Critical.ContactArcEdge
import Critical.ContactNoise

/-! The mean insertion bound on the original noises. First use the
finite tape law, then sum the localized impacts under the independent
replacement of the constant mode. -/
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

namespace EdgeChange
variable (h : EdgeChange i m r B c hn j hG κ)

def payment (u : Tape j) := face (h.post u) (h.pre u)

theorem measured : Measurable h.payment := by
  let w := crossRadius r j
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have he (u) : h.payment u = w^2 * ∑ k, impact (r.tiles j) k (h.post u) (h.pre u) :=
    impact_sum _ _ _ hw
  rw [funext he]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ => h.measurable k)

theorem observed_first (hJ : 0 ≤ J)
    (ha : ∀ l, (supply P).real (m.active W φ i r B c (matrixKinetic G hG)
      (matrixHeat G hG) hn j l) ≤ J) :
    (crossRadius r j)^2 * |∫ z, h.payment (m.data W φ i r j (restore W z)) ∂(Seed.product P : Measure (ℕ → Ω))| ≤ jumpSize s κ*(2*4+1)^4*J := by
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let w := crossRadius r j
  let b := r.tiles j
  let A := m.active W φ i r B c d a hn j
  let Z := m.data W φ i r j
  let F (k : Fin b.n) (u) := impact b k (h.post u) (h.pre u)
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hu : w ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact r.unit _ h.valid⟩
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
  have ha₁ := m.data_measurable W φ i r j
  have ha₂ := ha₁.comp (restore_measurable W)
  have hmap := congrArg (fun μ : Measure (Tape j) => ∫ y, h.payment y ∂μ)
    (m.restore_law W φ i r j)
  dsimp only at hmap
  rw [integral_map ha₂.aemeasurable h.measured.aestronglyMeasurable,
    integral_map ha₁.aemeasurable h.measured.aestronglyMeasurable] at hmap
  simp only [Function.comp_apply] at hmap
  rw [hmap]
  have eq (z) : h.payment (Z z) = w^2 * ∑ k, F k (Z z) :=
    impact_sum b (h.post (Z z)) (h.pre (Z z)) hw
  change w^2 * |∫ z, h.payment (Z z) ∂(supply P)| ≤ _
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


end EdgeChange
end Critical.Shield.Alarm.Mass
