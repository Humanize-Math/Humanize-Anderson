import Critical.AlarmColumnTape

/-! Locality of observables on the actual prefix tape implies
exponential two-versus-one mixing by compact spatial splicing. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set Function Seed Method
open scoped FixedMass ComplexConjugate
local instance columnSplicesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)


theorem column_mix (hj : j < r.k) {M E D α w : ℝ} (hw : 0 < w) (hd : 0 < D)
    (hp : w + m.padding φ i r j ≤ D*w/12)
    (f : UnitTorus → Tape j → ℂ) (hf : ∀ p, Measurable (f p)) (hm : 0 ≤ M)
    (hb : ∀ p u, ‖f p u‖ ≤ M)
    (hz : ∀ p, (∫ z, f p (m.data W φ i r j z) ∂(supply P)) = 0)
    (hl : ∀ p R, D*w/4 ≤ R → ∀ u v : Tape j,
      (∀ a, ∀ x ∈ Metric.closedBall p R, (u a x).re = (v a x).re) →
      ‖f p u - f p v‖ ≤ E * Real.exp (-(4*α * (R/w)))) :
    ColumnMix (supply P) (fun z p => f p (m.data W φ i r j z)) M E D α w := by
  let z := m.data W φ i r j
  have he := m.data_measurable W φ i r j
  have hu (p) : CBound (fun a => f p (z a)) M := ⟨(hf p).comp he,hm,fun _ => hb p _⟩
  refine ⟨hu,?_⟩
  intro p q u R hR h₁ h₂
  let F (y a) := f y (splice y (R/4) w (z a))
  have hs (y) : CBound (F y) M :=
    ⟨(hf y).comp ((measurable_splice _ _ _).comp he),hm,fun _ => hb y _⟩
  have ht (y a) : ‖f y (z a) - F y a‖ ≤ E * Real.exp (-(α * (R/w))) :=
    (hl y (R/4) (by linarith only [hR]) (z a) _ (splice_inner hw (z a))).trans_eq
      (by rw [show 4*α*(R/4/w) = α*(R/w) by ring])
  have hg : R/3+R/3 < R := by linarith only [mul_pos hd hw,hR]
  refine ⟨hu p,hu q,hu u,hz p,F p,F q,F u,hs p,hs q,hs u,?_,ht p,ht q,ht u⟩
  exact isolated_reads W φ i m r j hj p q u (R := R/4) hw
    (by linarith only [hp,hR]) (hg.trans_le h₁) (hg.trans_le h₂) f hf

end Critical.Shield.Alarm.Mass
