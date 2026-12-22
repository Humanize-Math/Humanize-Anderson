import Critical.AlarmScaleSplice
import Critical.AlarmScaleConnector
import Critical.AlarmScaleSmooth

/-! Locality for the regularized derivative uses precisely the tape
of the original field. Both constants are chosen before the arc. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set Modes OffBall
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance scaleRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {p : Course (Space Ω) m} {n j : ℕ} {x w H γ A c : ℝ}

private theorem conjugate (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation f) k =
      conj ((torusOperatorFourierBasis 1).repr f (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    torusOperatorFourierBasis_apply,← inner_unitTorusL2Conjugation,
    unitTorusL2Conjugation_mode,neg_neg]

private theorem even_symbol (G : KineticMatrix) (k : Grid 4) :
    matrixSymbol G (-k) = matrixSymbol G k := by
  simp only [matrixSymbol,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_mul,neg_neg]

theorem connector_real {G : KineticMatrix} (hG : matrixCube G (1/8))
    (x : ℝ) (v : UnitTorusL2) :
    unitTorusL2Conjugation (connector (matrixHeat G hG) x v) =
      connector (matrixHeat G hG) x (unitTorusL2Conjugation v) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [conjugate,repr_connector,repr_connector,conjugate,map_mul,Complex.conj_ofReal]
  simp only [multiplier,matrixHeat,even_symbol]

theorem local_raise {F : Tape j → OffBall.Test} (h : OffBall.Source.Local F w H γ)
    (hu : H ≤ A) : OffBall.Source.Local F w A γ := by
  constructor
  · intro s u v
    exact (h.decay s u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity))
  · intro R hR z s t he x y hx hy
    exact (h.near R hR z s t he x y hx hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity))

theorem common_local (hh : 0 ≤ H) (hg : 0 < γ) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)),
    ∀ x : ℝ, Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
    ∀ {j : ℕ} {F : Tape j → OffBall.Test}, OffBall.Source.Local F (Real.exp x) H γ →
      OffBall.Source.Local F (Real.exp x) B b ∧
      OffBall.Source.Local (OffBall.Source.triple (peeled (matrixHeat G hG) x) ∘ F)
        (Real.exp x) B b := by
  obtain ⟨D,c,hD,hc,hm⟩ := peeled_bound
  obtain ⟨E,d,hE,hd,he⟩ := OffBall.Source.local_flow hc hg hD hh
  refine ⟨max H E,min γ d,le_max_of_le_left hh,lt_min hg hd,?_⟩
  intro G hG x hw hπ j F hf
  have ht := he (Real.exp_pos _) (hm hG x hw hπ) hf
  exact ⟨local_raise (hf.slower (Real.exp_pos _) hh (min_le_left _ _)) (le_max_left _ _),
    local_raise (ht.slower (Real.exp_pos _) hE (min_le_right _ _)) (le_max_right _ _)⟩

theorem vary_spreads (hh : 0 ≤ H) (hg : 0 < γ) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      (φ : UnitTorusMollifier) {β : ℝ} {q : Seed.Plan β} {m : Method q.setup}
      {p : Course (Space Ω) m} {j : ℕ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (x : ℝ), Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      ∀ V : Space Ω → UnitTorusOperator,
      (∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ) →
      (∀ z f, unitTorusL2Conjugation (V z f) = V z (unitTorusL2Conjugation f)) →
      OffBall.Source.HasTape W φ m p j (Real.exp x) H γ (OffBall.Source.raw (peeling x) ∘ V) →
      j < p.r.k → ∀ A : ℝ, 32*Real.pi ≤ A → m.padding φ p.i p.r j ≤ A*Real.exp x →
      ∀ n ≤ 4, ∀ i : Fin n,
      Spread (pace b) (Real.exp x) (tally A B b n)
        (physicalHeatCumulant (supply P) (peeling x)
          (vary V (fun z => V z * connector (matrixHeat G hG) x * V z) i)) := by
  obtain ⟨B,b,hB,hb,hu⟩ := common_local hh hg
  refine ⟨B,b,hB,hb,?_⟩
  intro Ω _ P W φ β q m p j G hG x hw hπ V hs hr ht hj A ha hp n hn i
  obtain ⟨F,hF,hL,he⟩ := ht
  obtain ⟨h₁,h₂⟩ := hu hG x hw hπ hL
  refine spread_tape_array (p := p) (W := W) (φ := φ) ?_ ?_ hj ha hp hB hb hn
  · intro l
    by_cases h : l = i
    · rw [vary,if_pos h]
      refine ⟨_,OffBall.Source.triple_measurable hF _,h₂,?_⟩
      funext z
      simp only [comp_apply]
      rw [peeled_pair _ _ _ (hs z) (hr z)]
      exact congrArg _ (congrFun he z)
    · rw [vary,if_neg h]
      exact ⟨_,hF,h₁,he⟩
  · intro l z f
    by_cases h : l = i
    · simp only [vary,if_pos h,ContinuousLinearMap.mul_apply,hr,connector_real]
    · simp only [vary,if_neg h,hr]

end Critical.Shield.Alarm.Mass.Force
