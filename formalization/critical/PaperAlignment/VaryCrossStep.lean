import PaperAlignment.VaryCrossLimit
import Critical.ReadoutPairs

/-!
Physical rectangles and common-mass measurements imply the scalar
dyadic step. Both record paths are arbitrary at this stage.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Lifts
open scoped FixedMass
local instance varyCrossStepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

theorem cross_cost {A C δ η : ℝ} (hA : 0 ≤ A) (hC : A ≤ C)
    (hη : η ≤ δ) (j : ℕ) :
    A * scale j ^ (-δ) ≤ C * scale j ^ (-η) := by
  have hn : 1 ≤ scale j := by
    simpa [scale] using (scale_mono (Nat.zero_le j))
  exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hη))
    (Real.rpow_nonneg (scale_pos j).le _) (hA.trans hC)

private theorem cross_more_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {A B : ℝ} (h : Secant.Piece f v A) (hb : A ≤ B) :
    Secant.Piece f v B := by
  obtain ⟨D,hd,hm⟩ := h.diff
  refine ⟨h.cont,h.lip,D,hd,?_⟩
  filter_upwards [hm] with t ht
  exact fun hi => (ht hi).trans hb

private theorem cross_more_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y v : E} {A B J K : ℝ} (h : Secant.Chain x y v A J) (hb : A ≤ B) (hk : J ≤ K) :
    Secant.Chain x y v B K := by
  obtain ⟨k,z,f,θ,e,hx,hy,ht,he,hp⟩ := h
  refine ⟨k,z,f,θ,e,hx,hy,ht,he.trans hk,?_⟩
  intro i hi
  obtain ⟨hθ,hf,hj⟩ := hp i hi
  exact ⟨hθ,cross_more_piece hf (mul_le_mul_of_nonneg_left hb hθ),hj⟩

private theorem cross_more_rectangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N A B J K y z : ℝ} {G H : E} (h : Secant.Rectangle N A J y z G H)
    (hn : 0 ≤ N) (hb : A ≤ B) (hk : J ≤ K) : Secant.Rectangle N B K y z G H := by
  obtain ⟨a,b,c,d,D,U,hj,h₁,h₂,hl,hr⟩ := h
  refine ⟨a,b,c,d,D,U,hj.trans hk,cross_more_chain h₁ ?_ hk,cross_more_chain h₂ ?_ hk,hl,hr⟩
  all_goals exact mul_le_mul_of_nonneg_right hb (by unfold Secant.weight; positivity)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {q : Chart} {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

theorem cross_step (u : ℝ) {A C δ η ρ κ c : ℝ} (hA : 1 ≤ A)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hκ : 0 < κ) (hc : 0 < c)
    (hAC : A ≤ C) (hE : 16 ≤ C) (hF : 2*LinearFlow.factor A ≤ C)
    (hpeak : 12*GaussianShift.peak ≤ C) (hd : η ≤ δ) :
    ∀ᶠ j in atTop, ∀ (b : PairDirections) (p z : ℕ → Record.Box),
      q.PairStep φ W b p z j A δ ρ κ c →
      let S := scheme (q.model φ W) φ W u
      let D := Record.Box.records.coordinates
      Scheme.Step C η ρ κ c j (D.Y p z) (D.G p z) (S.delta p z)
        (dist (S.coarse j (p j)) (S.coarse j (z j))) := by
  have hC := (zero_lt_one.trans_le hA).trans_le hAC
  filter_upwards [LinearFlow.Comparison.rectangle hA hδ hκ,
    Lifts.eventually_small hC hρ hc] with j hrect hsmall
  rintro b p z ⟨hr,hl,ht⟩
  let S := scheme (q.model φ W) φ W u
  let D := Record.Box.records.coordinates
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)
  have hα : A/4 * scale j ^ (-ρ) ≤ C/4 * scale j ^ (-ρ) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hAC (by norm_num))
      (Real.rpow_nonneg (scale_pos j).le _)
  suffices hh : Lifts.Pair C η ρ κ c j (D.Y p z) G (S.delta p z)
      (dist (S.coarse j (p j)) (S.coarse j (z j))) from hh.step hC hκ hsmall
  refine ⟨cross_more_rectangle (hrect _ _ _ _ hr) (scale_pos j).le ?_ ?_,
    fun h => (hl h).interface hα (Real.exp_pos _).le,
    fun h => ((ht h).align hα).alignment.translation hpeak (Real.exp_pos _).le⟩
  · have hf : 0 ≤ 2*LinearFlow.factor A := by
      have ha := zero_lt_one.trans_le hA
      unfold LinearFlow.factor LinearFlow.loss
      positivity
    linarith only [cross_cost hf hF hd j]
  · rw [neg_mul (4:ℝ) κ]
    linarith only [mul_le_mul_of_nonneg_right hE (Real.exp_pos (-(4*κ)*scale j)).le]

end Critical.Trajectory.Chart
