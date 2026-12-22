import PaperAlignment.PrefixThinKernel
import PaperAlignment.PrefixThermalTensor
import Critical.AlarmScaleRates

/-! Common exponential localization for the input slots and the slot containing the true velocity. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall OffBall.Source Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance thinSpreadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance thinSpreadProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {p : Course (Space Ω) m} {n j : ℕ} {x w H γ A c : ℝ}
theorem spread_tape_array_σ {V : Fin n → Space Ω → UnitTorusOperator}
    (h : ∀ i, OffBall.Source.HasTape W φ m p j (Real.exp x) H γ
      (OffBall.Source.raw (short_time x) ∘ V i))
    (hr : ∀ i z f, unitTorusL2Conjugation (V i z f) = V i z (unitTorusL2Conjugation f))
    (hj : j < p.r.k) (ha : 32*Real.pi ≤ A)
    (hp : m.padding φ p.i p.r j ≤ A*Real.exp x)
    (hh : 0 ≤ H) (hg : 0 < γ) (hn : n ≤ 4) :
    Spread (pace γ) (Real.exp x) (tally A H γ n)
      (physicalHeatCumulant (law P : Measure (Space Ω)) (short_time x) V) := by
  choose F hF hL he using h
  let T := m.restoredTape W φ p.i p.r j
  let D := m.data W φ p.i p.r j
  let ν := (Seed.product P : Measure (ℕ → Ω))
  have hs : SpatialSplit ν T (A*Real.exp x) :=
    fun l a _ hR hD => m.spatial_split W φ p.i p.r j hj l a hR (hp.trans hD)
  have ht : Measurable T := m.restoredTape_meas W φ p.i p.r j
  have hd : Measurable D := m.data_measurable W φ p.i p.r j
  have ht' : MeasurePreserving T ν ((supply P).map D) :=
    ⟨ht,m.restore_law W φ p.i p.r j⟩
  have hd' : MeasurePreserving D (supply P) ((supply P).map D) := ⟨hd,rfl⟩
  have hu := spread_array ht hs hF hL (Real.exp_pos _) hh hg ha hn
  intro z i k
  have hz (i) := (sample_slots (hF i) (hL i) (Real.exp_pos _) hh hg ha z).meas i
  have e := hu z i k
  dsimp only at e
  rw [uvOrderedCumulant_comp_measurePreserving ht' (fun i => samples (F i) z i) hz,
    ← uvOrderedCumulant_comp_measurePreserving hd' (fun i => samples (F i) z i) hz] at e
  refine le_trans (le_of_eq ?_) e
  apply congrArg norm
  unfold physicalHeatCumulant
  apply congrArg (uvOrderedCumulant _)
  funext l u
  change _ = (F l (D u) (z (l,false),z (l,true)) : ℂ)
  have hf : OffBall.Source.raw (short_time x) (V l u) = F l (D u) := congrFun (he l) u
  rw [← hf]
  exact (physicalHeatSmoothedKernel_real_of_conjugation (short_time x) (V l u) (hr l u) _ _).symm

theorem common_local_σ (hh : 0 ≤ H) (hg : 0 < γ) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)),
    ∀ x : ℝ, Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
    ∀ {j : ℕ} {F : Tape j → OffBall.Test}, OffBall.Source.Local F (Real.exp x) H γ →
      OffBall.Source.Local F (Real.exp x) B b ∧
      OffBall.Source.Local (OffBall.Source.triple (thinLink (matrixHeat G hG) x) ∘ F)
        (Real.exp x) B b := by
  obtain ⟨D,c,hD,hc,hm⟩ := thinLink_bound
  obtain ⟨E,d,hE,hd,he⟩ := OffBall.Source.local_flow hc hg hD hh
  refine ⟨max H E,min γ d,le_max_of_le_left hh,lt_min hg hd,?_⟩
  intro G hG x hw hπ j F hf
  have ht := he (Real.exp_pos _) (hm hG x hw hπ) hf
  exact ⟨local_raise (hf.slower (Real.exp_pos _) hh (min_le_left _ _)) (le_max_left _ _),
    local_raise (ht.slower (Real.exp_pos _) hE (min_le_right _ _)) (le_max_right _ _)⟩

theorem vary_spreads_σ (hh : 0 ≤ H) (hg : 0 < γ) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      (φ : UnitTorusMollifier) {β : ℝ} {q : Seed.Plan β} {m : Method q.setup}
      {p : Course (Space Ω) m} {j : ℕ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (x : ℝ), Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      ∀ V : Space Ω → UnitTorusOperator,
      (∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ) →
      (∀ z f, unitTorusL2Conjugation (V z f) = V z (unitTorusL2Conjugation f)) →
      OffBall.Source.HasTape W φ m p j (Real.exp x) H γ (OffBall.Source.raw (short_time x) ∘ V) →
      j < p.r.k → ∀ A : ℝ, 32*Real.pi ≤ A → m.padding φ p.i p.r j ≤ A*Real.exp x →
      ∀ n ≤ 4, ∀ i : Fin n,
      Spread (pace b) (Real.exp x) (tally A B b n)
        (physicalHeatCumulant (supply P) (short_time x)
          (vary V (fun z => V z * connector (matrixHeat G hG) x * V z) i)) := by
  obtain ⟨B,b,hB,hb,hu⟩ := common_local_σ hh hg
  refine ⟨B,b,hB,hb,?_⟩
  intro Ω _ P W φ β q m p j G hG x hw hπ V hs hr ht hj A ha hp n hn i
  obtain ⟨F,hF,hL,he⟩ := ht
  obtain ⟨h₁,h₂⟩ := hu hG x hw hπ hL
  refine spread_tape_array_σ (p := p) (W := W) (φ := φ) ?_ ?_ hj ha hp hB hb hn
  · intro l
    by_cases h : l = i
    · rw [vary,if_pos h]
      refine ⟨_,OffBall.Source.triple_measurable hF _,h₂,?_⟩
      funext z
      simp only [comp_apply]
      rw [thinLink_pair _ _ _ (hs z) (hr z)]
      exact congrArg _ (congrFun he z)
    · rw [vary,if_neg h]
      exact ⟨_,hF,h₁,he⟩
  · intro l z f
    by_cases h : l = i
    · simp only [vary,if_pos h,ContinuousLinearMap.mul_apply,hr,connector_real]
    · simp only [vary,if_neg h,hr]

end Critical.Shield.Alarm.Mass.Force
