import Critical.StayOriginal
import Critical.StayBudget
import Critical.StayCell
import Critical.MaskedStages
import Critical.RecordShift

/-! Mask changes up to the actual stopping level. Only scalar changes
are charged. In particular there is no spectral count after the stop. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass Readout MeasureTheory Modes Finset
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}

theorem clip_score {F G : Ω → ℂ} {E : Set Ω} (hE : MeasurableSet E)
    (hf : Measurable F) (hg : Measurable G)
    (hp : ∀ x, 0 ≤ (F x).im) (hq : ∀ x, 0 ≤ (G x).im)
    (he : ∀ᵐ x ∂(Q : Measure Ω), x ∉ E → F x = G x) :
    |M Q F - M Q G| ≤ 2*(Q : Measure Ω).real E := by
  have hi := H_integrable Q hf.aemeasurable (.of_forall hp)
  have hj := H_integrable Q hg.aemeasurable (.of_forall hq)
  rw [M,M,← integral_sub hi hj,← Real.norm_eq_abs]
  have hb : Integrable (E.indicator (fun _ => (2:ℝ))) (Q : Measure Ω) :=
    (integrable_const _).indicator hE
  refine (norm_integral_le_of_norm_le hb ?_).trans_eq ?_
  · filter_upwards [he] with x hx
    by_cases h : x ∈ E
    · rw [Set.indicator_of_mem h]
      exact (norm_sub_le _ _).trans ((add_le_add (H_bounds _ (hp x)).2.1
        (H_bounds _ (hq x)).2.1).trans_eq (by norm_num))
    · rw [Set.indicator_of_not_mem h,hx h,sub_self,norm_zero]
  · rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_comm]

def maskedScore (Q : ProbabilityMeasure Ω) {n : ℕ} (a : CutLayer Ω n)
    (D : UnitTorusOperator) (g : ℝ) (f : UnitTorusL2) (m : Cells.Mask n) :=
  M Q (twoEntry (a.sample m) D (g^(5/4:ℝ)) (g^5) f)

variable {L N K δ : ℝ}
  (p : Record.Point N L) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
  (y : Contact Ω δ) (f : UnitTorusL2)

structure Stopped (K : ℝ) where
  m : ℕ
  cells : ℕ → ℕ
  layer : ∀ i, CutLayer Ω (cells i)
  bad : Set Ω
  meas : MeasurableSet bad
  rare : (Q : Measure Ω).real bad ≤ Real.exp (-N)
  initial : ∀ᵐ x ∂(Q : Measure Ω), x ∉ bad →
    (layer 0).start.A x = p.direct.A (φ.sample W p.i.ε x)
  join : ∀ i < m, ∀ x, ((layer i).sample (fun _ => true)).A x =
    (layer (i+1)).start.A x
  last : (layer m).start = y.b
  count : (m:ℝ) ≤ K*N
  sites : ∀ i < m, ∀ t ∈ Set.Icc (0:ℝ) 1,
    ∃ c : Cell (maskedScore Q (layer i) y.P p.g f) t f p.g K δ N, c.P = y.P

namespace Stopped
variable {p φ W y f} (h : Stopped p φ W y f K)

theorem empty (i : ℕ) :
    maskedScore Q (h.layer i) y.P p.g f (fun _ => false) =
    M Q (twoEntry (h.layer i).start y.P (p.g^(5/4:ℝ)) (p.g^5) f) := by
  rw [maskedScore,CutLayer.sample_empty]

theorem change (i : ℕ) (hi : i < h.m) :
    maskedScore Q (h.layer i) y.P p.g f (fun _ => true) =
      maskedScore Q (h.layer (i+1)) y.P p.g f (fun _ => false) := by
  rw [h.empty,maskedScore]
  apply congrArg (M Q)
  funext x
  rw [twoEntry,twoEntry,two,two,h.join i hi x]

theorem clipping :
    |M Q (Original.lifted p φ W y.P (p.g^(5/4:ℝ)) (p.g^5) f) -
      M Q (twoEntry (h.layer 0).start y.P (p.g^(5/4:ℝ)) (p.g^5) f)| ≤
        2*Real.exp (-N) := by
  have hp := half_symm y.a y.s
  have hη := (Real.rpow_pos_of_pos p.g_positive (5/4:ℝ)).le
  have hσ := pow_pos p.g_positive 5
  have hu := φ.measurable_sample W p.i.ε
  refine le_trans (clip_score (Q := Q) h.meas
    ((two_measurable p.direct hp hη hσ f).comp hu)
    (two_measurable _ hp hη hσ f)
    (fun x => two_nonneg _ hp hη hσ f _) (two_nonneg _ hp hη hσ f) ?_)
    (mul_le_mul_of_nonneg_left h.rare (by norm_num))
  filter_upwards [h.initial] with x hx
  intro hn
  change twoEntry p.direct y.P _ _ f (φ.sample W p.i.ε x) = _
  rw [twoEntry,twoEntry,two,two,hx hn]

def lift (hk : 0 < K) (hn : 4 ≤ N) (hu : p.g ≤ 1) :
    ExtraLift Q Q
      (fun x => H (twoEntry (h.layer 0).start y.P (p.g^(5/4:ℝ)) (p.g^5) f x))
      (fun x => H (y.entry (p.g^(5/4:ℝ)) (p.g^5) f x))
      (K*N*levelCost K δ N) where
  k := h.m
  cells := h.cells
  B i := maskedScore Q (h.layer i) y.P p.g f
  d _ := levelCost K δ N
  first := h.empty 0
  last := by rw [h.empty,h.last]; rfl
  join := h.change
  level i hi t ht := by
    obtain ⟨q,-⟩ := h.sites i hi t ht
    obtain ⟨l⟩ := q.level p.g_positive hu hk y.pos hn
    exact ⟨{ l with total := l.total.trans (level_le q.a hk y.pos hn) }⟩
  budget := by
    rw [sum_const,card_range,nsmul_eq_mul]
    have hn' : 0 < N := by linarith
    exact mul_le_mul_of_nonneg_right h.count (by unfold levelCost; positivity)

include h in
theorem comparison (hk : 0 < K) (hn : 4 ≤ N) (hu : p.g ≤ 1) :
    |M Q (realEntry (RecordContour.original p φ W) f) -
      M Q (y.entry (p.g^(5/4:ℝ)) (p.g^5) f)| ≤
        Real.exp (1/2)*((p.g^(5/4:ℝ)+p.g^5)/p.g) +
          (2*Real.exp (-N) + K*N*levelCost K δ N) := by
  have hh := Original.compare (half_symm y.a y.s)
    (Real.rpow_pos_of_pos p.g_positive (5/4:ℝ)).le (pow_pos p.g_positive 5)
    p φ W (half_contract y.a y.s) f
  have h₁ := h.clipping
  have h₂ : |M Q (twoEntry (h.layer 0).start y.P (p.g^(5/4:ℝ)) (p.g^5) f) -
      M Q (y.entry (p.g^(5/4:ℝ)) (p.g^5) f)| ≤ K*N*levelCost K δ N :=
    (h.lift hk hn hu).bound
  exact (abs_sub_le _ _ _).trans (add_le_add hh
    ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)))

end Stopped
end Critical.Trajectory.FirstContact
