import PaperAlignment.PrefixWidth
import Critical.AlarmEndTape
import Critical.AlarmEndPhysical

/-! At the chosen smoothing time, keep all endpoint slots and the original law of the white noise tape. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall OffBall.Source Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance shortTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance shortTapeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

section
variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}
def tensor_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) (z : Ends I) :=
  physicalHeatCumulant μ (short_time x) (fun _ : I => V) z
namespace Inputs
variable (h : Inputs V D a x)
include h

theorem tensor_cont_σ (μ : Measure Z) [IsProbabilityMeasure μ] :
    Continuous (tensor_σ (I := I) μ V x) := by
  obtain ⟨B,hB⟩ := h.field.bound
  exact continuous_physicalHeatCumulant_of_operator_bound μ (short_time x) (abs_nonneg B)
    (fun _ => V) (fun _ => h.measurable) fun _ z => (hB z).trans (le_abs_self _)
end Inputs
end

section
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)

def Stationary_σ {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (V : Z → UnitTorusOperator)
    (x : ℝ) : Prop :=
  ∀ (n : ℕ) (a : UnitTorus) (z : Ends (Fin n)),
    tensor_σ μ V x (fun i => z i+a) = tensor_σ μ V x z

theorem tape_stationary_σ {V : Space Ω → UnitTorusOperator}
    (T : Tape j → UnitTorusOperator) (hm : ∀ f, Measurable (fun u => T u f))
    (hv : ∀ z, V z = T (m.data W φ i r j z))
    (hc : ∀ a u f, T (move a u) (torusTranslationIsometry a f) =
      torusTranslationIsometry a (T u f)) (x : ℝ) :
    Stationary_σ (supply P) V x := by
  intro n a z
  let D := m.data W φ i r j
  let ν := (supply P).map D
  let f (z : Ends (Fin n)) (u : Tape j) (l : Fin n) :=
    physicalHeatSmoothedKernel (short_time x) (T u) (z (l,false),z (l,true))
  have hf (z : Ends (Fin n)) : Measurable (f z) :=
    measurable_pi_lambda _ fun l => (innerSL ℂ (physicalHeatVector (short_time x) (z (l,false)))).measurable.comp
      (hm (physicalHeatVector (short_time x) (z (l,true))))
  have pl : MeasurePreserving D (supply P) ν := ⟨m.data_measurable W φ i r j,rfl⟩
  have pr : MeasurePreserving (move a ∘ D) (supply P) ν := (tape_preserving W φ i m r j a).comp pl
  let y (l) := z l+a
  have he : f y ∘ (move a ∘ D) = f z ∘ D := by
    funext u l
    simp only [comp_apply,f,y,physicalHeatSmoothedKernel]
    rw [add_comm _ a,add_comm _ a,← physicalHeatVector_translate,← physicalHeatVector_translate,
      hc,(torusTranslationIsometry a).inner_map_map]
  have ht (w : Ends (Fin n)) : tensor_σ (supply P) V x w =
      uvOrderedCumulant (supply P) (fun l u => f w (D u) l) := by
    simp only [tensor_σ,physicalHeatCumulant,hv,f,D]
  rw [ht,ht]
  apply uvOrderedCumulant_eq_of_joint_law
  · intro l
    exact (measurable_pi_apply l).comp ((hf y).comp pl.measurable)
  · intro l
    exact (measurable_pi_apply l).comp ((hf z).comp pl.measurable)
  · change (supply P).map (f y ∘ D) = (supply P).map (f z ∘ D)
    rw [← he,← Measure.map_map (hf y) pl.measurable,← Measure.map_map (hf y) pr.measurable,
      pr.map_eq,pl.map_eq]
end

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {p : Course (Space Ω) m} {n j : ℕ} {x H γ A : ℝ}

theorem spread_tape_σ {V : Space Ω → UnitTorusOperator}
    (h : OffBall.Source.HasTape W φ m p j (Real.exp x) H γ
      (OffBall.Source.raw (short_time x) ∘ V))
    (hr : ∀ z f, unitTorusL2Conjugation (V z f) = V z (unitTorusL2Conjugation f))
    (hj : j < p.r.k) (ha : 32*Real.pi ≤ A)
    (hp : m.padding φ p.i p.r j ≤ A*Real.exp x)
    (hh : 0 ≤ H) (hg : 0 < γ) (hn : n ≤ 4) :
    Spread (pace γ) (Real.exp x) (tally A H γ n)
      (tensor_σ (I := Fin n) (law P : Measure (Space Ω)) V x) := by
  obtain ⟨F,hF,hL,he⟩ := h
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
  have hu := spread_samples ht hs hF hL (Real.exp_pos _) hh hg ha hn
  intro z i k
  have hz := (sample_slots hF hL (Real.exp_pos _) hh hg ha z).meas
  have e := hu z i k
  dsimp only at e
  rw [uvOrderedCumulant_comp_measurePreserving ht' _ hz,
    ← uvOrderedCumulant_comp_measurePreserving hd' _ hz] at e
  refine le_trans (le_of_eq ?_) e
  apply congrArg norm
  unfold tensor_σ physicalHeatCumulant
  apply congrArg (uvOrderedCumulant _)
  funext l u
  change _ = (F (D u) (z (l,false),z (l,true)) : ℂ)
  have hf : OffBall.Source.raw (short_time x) (V u) = F (D u) := congrFun he u
  rw [← hf]
  exact (physicalHeatSmoothedKernel_real_of_conjugation (short_time x) (V u) (hr u) _ _).symm


end Critical.Shield.Alarm.Mass.Force
