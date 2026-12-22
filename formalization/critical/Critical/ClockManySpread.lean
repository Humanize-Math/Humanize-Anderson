import Critical.ClockManySlots

/-! Common tape and exponential separation for the six-slot families. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance manySpliceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {p : Course (Space Ω) m} {n j : ℕ} {x w H γ A : ℝ}

def paceSix (γ : ℝ) := γ/(32*Real.pi)/128

theorem paceSix_pos (hg : 0 < γ) : 0 < paceSix γ := by unfold paceSix; positivity

theorem spread_six_array {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {T : Z → Tape j} (ht : Measurable T) (hs : SpatialSplit μ T (A*w))
    {F : Fin n → Tape j → OffBall.Test}
    (hf : ∀ i, Measurable (OffBall.Source.joint (F i)))
    (h : ∀ i, OffBall.Source.Local (F i) w H γ) (hw : 0 < w) (hh : 0 ≤ H) (hg : 0 < γ)
    (ha : 32*Real.pi ≤ A) (hn : n ≤ 6) :
    Spread (n := n) (paceSix γ) w (tally A H γ n)
      (fun z => uvOrderedCumulant μ (fun i => samples (F i) z i ∘ T)) := by
  rintro z ⟨i,u⟩ ⟨k,v⟩
  have hu : 0 < A := lt_of_lt_of_le (by positivity) ha
  have hslt : Method.Cluster.Slots (fun i => samples (F i) z i)
      (fun i => z (i,false)) (fun i => z (i,true)) w (A*w) (2*H/w^6) (γ/(32*Real.pi)) :=
    ⟨fun i => (sample_slots (hf i) (h i) hw hh hg ha z).meas i,
     fun i => (sample_slots (hf i) (h i) hw hh hg ha z).size i,
     fun {_} hR i => (sample_slots (hf i) (h i) hw hh hg ha z).near hR i⟩
  have e := hslt.every hw (by positivity)
    (by positivity) hu hs ht i k (!u) (!v)
  dsimp only at e
  rw [show (if (!u) = true then z (i,false) else z (i,true)) = z (i,u) by cases u <;> rfl,
      show (if (!v) = true then z (k,false) else z (k,true)) = z (k,v) by cases v <;> rfl,
      Fintype.card_fin,div_pow,← pow_mul,← mul_div_assoc] at e
  refine e.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (by positivity))))
      (div_nonneg (tally_nonneg hh A γ n) (by positivity)))
  have ht' : Method.Cluster.Slots.span (Fin n) ≤ 128 := by
    rw [Method.Cluster.Slots.span,Fintype.card_fin]
    have hn' : (n:ℝ) ≤ 6 := by exact_mod_cast hn
    linarith
  exact div_le_div_of_nonneg_left (by positivity) (Method.Cluster.Slots.span_pos _) ht'

theorem spread_six_tape_array {V : Fin n → Space Ω → UnitTorusOperator}
    (h : ∀ i, OffBall.Source.HasTape W φ m p j (Real.exp x) H γ
      (OffBall.Source.raw (peeling x) ∘ V i))
    (hr : ∀ i z f, unitTorusL2Conjugation (V i z f) = V i z (unitTorusL2Conjugation f))
    (hj : j < p.r.k) (ha : 32*Real.pi ≤ A)
    (hp : m.padding φ p.i p.r j ≤ A*Real.exp x)
    (hh : 0 ≤ H) (hg : 0 < γ) (hn : n ≤ 6) :
    Spread (paceSix γ) (Real.exp x) (tally A H γ n)
      (physicalHeatCumulant (law P : Measure (Space Ω)) (peeling x) V) := by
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
  have hu := spread_six_array ht hs hF hL (Real.exp_pos _) hh hg ha hn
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
  have hf : OffBall.Source.raw (peeling x) (V l u) = F l (D u) := congrFun (he l) u
  rw [← hf]
  exact (physicalHeatSmoothedKernel_real_of_conjugation (peeling x) (V l u) (hr l u) _ _).symm

open Modes OffBall

theorem vary_six (hh : 0 ≤ H) (hg : 0 < γ) :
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
      ∀ n ≤ 6, ∀ i : Fin n,
      Spread (paceSix b) (Real.exp x) (tally A B b n)
        (physicalHeatCumulant (supply P) (peeling x)
          (vary V (fun z => V z * connector (matrixHeat G hG) x * V z) i)) := by
  obtain ⟨B,b,hB,hb,hu⟩ := common_local hh hg
  refine ⟨B,b,hB,hb,?_⟩
  intro Ω _ P W φ β q m p j G hG x hw hπ V hs hr ht hj A ha hp n hn i
  obtain ⟨F,hF,hL,he⟩ := ht
  obtain ⟨h₁,h₂⟩ := hu hG x hw hπ hL
  refine spread_six_tape_array (p := p) (W := W) (φ := φ) ?_ ?_ hj ha hp hB hb hn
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



