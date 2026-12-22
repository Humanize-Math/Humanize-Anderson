import PaperAlignment.VaryCrossTrace
import PaperAlignment.VaryCrossChoose

/-! Testing a fixed translated reference path against one other physical
array. The two sides need not use the same matrix at the cutoff. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance varyCrossPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

/-- The two paths are tested only on the common *full* dyadic steps.
No quantitative relation between their terminal masses is required. -/
def CrossPair (i : ℕ → Cutoff) (Z : ℕ → ℕ → Record.Box) : Prop :=
  ∀ a : ℝ, ∃ (b : PairDirections) (A δ ρ κ c : ℝ),
    1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      q.PairStep φ W b (q.record (i n) ((q.plan (i n)).base+(i n).width*a)) (Z n)
        j A δ ρ κ c

variable {q φ W} {i : ℕ → Cutoff} {Z : ℕ → ℕ → Record.Box} {u : ℝ}

theorem CrossPair.bounds (hp : q.CrossPair φ W i Z) (h : q.SinglePath u)
    (hi : Tendsto i atTop (Cutoff.approach u)) (hz : CrossTrace u Z) (a : ℝ) :
    let S := scheme (q.model φ W) φ W u
    S.CrossBounds Record.Box.records.coordinates u (fun n => S.data (i n) a) Z := by
  obtain ⟨e,D,τ,he,hD,hτ,ht⟩ := h.cross_trace hi a
  obtain ⟨f,E,ω,hf,hE,hω,ht'⟩ := hz
  obtain ⟨b,A,δ,ρ,κ,c,hA,hδ,hρ,hκ,hc,hs⟩ := hp a
  let B := max (2*LinearFlow.factor A) 16
  let C := max (2*(D+E)) (max B (max A (12*GaussianShift.peak)))
  let η := min τ (min ω δ)
  have hDE : 2*(D+E) ≤ C := le_max_left _ _
  have hDC : D ≤ C := by linarith only [hDE,hD,hE]
  have hEC : E ≤ C := by linarith only [hDE,hD,hE]
  have hB : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hAC : A ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK : 12*GaussianShift.peak ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hη : 0 < η := lt_min hτ (lt_min hω hδ)
  have h₁ : η ≤ τ := min_le_left _ _
  have h₂ : η ≤ ω := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : η ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hx := cross_step (q := q) (φ := φ) (W := W) u hA hδ hρ hκ hc hAC
    ((le_max_right _ _).trans hB) ((le_max_left _ _).trans hB) hK h₃
  refine ⟨e,f,C,η,ρ,κ,c,he,hf,hD.trans_le hDC,hη,hρ,hκ,hc,?_⟩
  filter_upwards [ht,ht',hs,hx] with j hj hj' hk hl
  filter_upwards [hj,hj',hk] with n hn hn' hd
  refine ⟨⟨hn.1.1,hn.1.2.trans (add_le_add (cross_cost hD.le hDC h₁ j) le_rfl)⟩,
    ⟨hn'.1.1,hn'.1.2.trans (add_le_add (cross_cost hE.le hEC h₂ j) le_rfl)⟩,?_,hl b _ _ hd⟩
  let p := q.record (i n) ((q.plan (i n)).base+(i n).width*a)
  change |‖(Z n j).coordinates - (p j).coordinates‖| ≤ (C/2)/scale j
  rw [abs_of_nonneg (norm_nonneg _)]
  refine ((norm_sub_le _ _).trans (add_le_add hn'.2 hn.2)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hDE]) (scale_pos j).le

end Critical.Trajectory.Chart
