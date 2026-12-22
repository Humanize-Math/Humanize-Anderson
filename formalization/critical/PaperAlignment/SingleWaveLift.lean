import PaperAlignment.SingleWaveMask
import Critical.NodeObservable

/-! Part II, §19. Integrate the absolute change from each empty mask. Layer
joins are on the same sample, so the resulting estimates telescope in L¹. -/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass
open ExtraLift Collar
local instance singleWaveLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private theorem waveIncrement {n : ℕ} (B : Cells.Mask n → ℝ) {d : ℝ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (Level B t d)) :
    |B (fun _ => true) - B (fun _ => false)| ≤ d := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := Cells.mean B) (f' := Cells.slope B) (a := 0) (b := 1)
    (fun t _ => (Cells.mean_derivative B t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact (h t ⟨ht.1,ht.2.le⟩).some.slope)
    1 (Set.right_mem_Icc.mpr zero_le_one)
  rwa [Real.norm_eq_abs,Cells.zero,Cells.one,sub_zero,mul_one] at hh


variable (f₀ : RealVector)
variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {b : Activation r}
    {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    {A : Ω → Hamiltonian} {N C β : ℝ} {p : Insertions (μ : Measure Ω) A N C β}
    {m i j k : ℕ}


def waveMean (s : Schedule c) (i : ℕ) (μ : ProbabilityMeasure Ω)
    (p : Insertions (μ : Measure Ω) A N C β) (l j k : ℕ)
    (v : Cells.Mask (p.cells l)) : ℝ :=
  ∫ ω, |waveObs f₀ s i ((p.layer l).sample v).A j k ω -
    waveObs f₀ s i ((p.layer l).sample (fun _ => false)).A j k ω| ∂(μ : Measure Ω)

theorem wave_step {l : ℕ} (hl : l < p.k) (hi : 4 ≤ scale i)
    (h : ∃ a : ActiveRadius s.β (scale i), ∀ t ∈ Set.Icc (0:ℝ) 1,
      Nonempty (WaveMask f₀ b i a (waveMean f₀ s i μ p l j k) t)) :
    (∫ ω, |waveObs f₀ s i (p.layer (l+1)).start.A j k ω -
      waveObs f₀ s i (p.layer l).start.A j k ω| ∂(μ : Measure Ω)) ≤ b.perLevel i := by
  obtain ⟨q,hq⟩ := h
  have hc := waveIncrement (waveMean f₀ s i μ p l j k)
    (fun t ht => ⟨(hq t ht).some.level⟩)
  have he : waveMean f₀ s i μ p l j k (fun _ => false) = 0 := by
    simp [waveMean]
  rw [he,sub_zero,mul_assoc] at hc
  refine le_trans ?_ (hc.trans (add_le_add (mul_le_mul_of_nonneg_left
    (q.weighted (s.positive.trans s.damping) hi) (b.coefficient_nonneg i)) le_rfl))
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  rw [waveMean,CutLayer.sample_empty]
  apply integral_congr_ae
  filter_upwards [p.finish] with ω hω
  simp only [waveObs,nodes,hω.some.join l hl]

theorem wave_lift {stop : ℕ} (hm : m ≤ stop) (hs' : stop ≤ p.k) (hc : p.loss.K * N ≤ b.C * scale i)
    (hi : 4 ≤ scale i) (hs : Node.Small s i)
    (hb : b.C * scale i * b.perLevel i ≤ r.liftCost i)
    (h : ∀ l, m ≤ l → l < stop → ∃ a : ActiveRadius s.β (scale i),
      ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (WaveMask f₀ b i a
        (waveMean f₀ s i μ p l (j+1) (k+1)) t)) :
    (∫ ω, |waveObs f₀ s i (p.layer m).start.A (j+1) (k+1) ω -
      waveObs f₀ s i (p.layer stop).start.A (j+1) (k+1) ω| ∂(μ : Measure Ω)) ≤
      r.liftCost i := by
  let F (l : ℕ) := waveObs f₀ s i (p.layer l).start.A (j+1) (k+1)
  have hf (l : ℕ) : Integrable (F l) (μ : Measure Ω) :=
    (integrable_const (1:ℝ)).mono'
      (Node.measured_wave f₀ s i j k (p.layer l).start).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (Node.waveUnit f₀ ω s i j k _ hs))
  have hi' (l : ℕ) (hml : m ≤ l) (hl : l ≤ stop) :
      (∫ ω, |F m ω - F l ω| ∂(μ : Measure Ω)) ≤ (l:ℝ) * b.perLevel i := by
    induction l, hml using Nat.le_induction with
    | base =>
      simp only [sub_self,abs_zero,integral_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (b.perLevel_nonneg i)
    | succ l hml ih =>
      have hstep := wave_step f₀ (lt_of_lt_of_le hl hs') hi (h l hml hl)
      refine le_trans (integral_mono (((hf m).sub (hf (l+1))).abs)
        ((((hf m).sub (hf l)).abs).add (((hf (l+1)).sub (hf l)).abs))
        (fun ω => ?_)) ?_
      · exact (abs_sub_le (F m ω) (F l ω) (F (l+1) ω)).trans_eq
          (congrArg (fun z => |F m ω - F l ω| + z) (abs_sub_comm _ _))
      rw [integral_add' (((hf m).sub (hf l)).abs) (((hf (l+1)).sub (hf l)).abs)]
      refine (add_le_add (ih (Nat.le_of_succ_le hl)) hstep).trans_eq ?_
      rw [Nat.cast_succ,add_mul,one_mul]
  exact (hi' _ hm le_rfl).trans
    ((mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs').trans (p.count.trans hc)) (b.perLevel_nonneg i)).trans hb)

end Critical.Readout
