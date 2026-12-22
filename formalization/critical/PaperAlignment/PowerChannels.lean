import PaperAlignment.PowerEnd
import PaperAlignment.PowerEnvelope

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenChannelsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment Powers
variable (eP : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}







theorem resolved_boundsEven (o : Optic (Space Ω) β) (q : Plan β) (C ξ : ℝ)
    (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ B D, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {j n k : ℕ} {t M L H b d : ℝ} {G : KineticMatrix}
      {hG : matrixCube G (1/8)} {z : Space Ω},
      Channel a W₀ j (Real.exp t) M hG → ∀ v : UnitTorusDomain,
      loss q (ticks a) ≤ 1/2 → leak q (ticks a) ≤ 1 →
      ‖v.val‖ ≤ C*Real.exp t^2 → ‖(a.pre j).A z v‖ ≤ C →
      (∀ i ≤ n, a.τ ≤ stage t i) → 0 < d → d ≤ 1 → 0 ≤ b →
      1 ≤ L → Real.exp (b*k+H) ≤ L →
      Growth (bare o hG v t) (extra o a j t z v) n b H →
      BoundsEven eP o (reads hG v t) (bare o hG v t) (extra o a j t z v)
        (payment o a W₀ j t d ξ z) t n k (Real.exp (priceFactor o q ξ))
        B D (initialFeeEven eP o C) L (leak q (ticks a)) := by
  obtain ⟨B,hB,he⟩ := extra_budgetEven eP (W₀:=W₀) o q C
  obtain ⟨D,hD,hu⟩ := envelope_energyEven eP o
  refine ⟨B,D,hB,hD,?_⟩
  intro m a j n k t M L H b d G hG z h v hl hl' hv hs ht hp hp' hb hL hr hg
  refine ⟨Real.one_le_exp_iff.mpr (price_nn _ _ _),hB,hD,initialFeeEven_nn eP _ _,hL,
    leak_nn _ _,hl',read_topEven eP o (h.small.shrink (Real.exp_pos _) (by linarith only [Real.exp_pos t])) hv,fun _ _ hij => read_monoEven eP _ _ _ hij,
    ?_,extra_nn _ _ _ _ _ _,extra_cts _ _ _ _ _ _,⟨b,H,hb,hr,hg⟩,?_,
    payment_price o h hp hp' ξ z,?_,?_⟩
  · intro i x
    have hh := env_ge (b:=0) (slope_pos o t i).le (finite_read hG v t i) x x
    rw [add_zero,show window (slope o t i) x x = 1 by simp [window],one_mul] at hh
    exact hh
  · intro i _
    exact hu hG v (step_small h i)
  · intro i hi hi'
    exact majorized o h z v i hi' (ht _ hi) hp hp' ξ
  · intro i hi hi'
    exact he h v hl hs hi' (ht _ hi.le)


section
variable {eP : ℕ}
variable {o : Optic Z β} {H d L J R A δ K T : ℝ} {F : ℕ → Field}
  {U E p : ℕ → UnitTorus → ℝ}


theorem BoundsEven.merge {p' : ℕ → UnitTorus → ℝ}
    (h : BoundsEven eP o F U E p t n k A B C R L δ)
    (h' : BoundsEven eP o F U E p' t n k A B C R L δ) :
    BoundsEven eP o F U E (fun i x => min (p i x) (p' i x)) t n k A B C R L δ := by
  refine ⟨h.limit,h.error,h.smooth,h.first,h.cap,h.loss,h.small,h.start,h.monotone,h.field,
    h.extra,h.cont,h.growth,h.main,?_,?_,h.tail⟩
  · intro j x
    exact ⟨le_min (h.price j x).1 (h'.price j x).1,(min_le_left _ _).trans (h.price j x).2⟩
  intro i hi hl x
  rcases le_total (p i x) (p' i x) with hle|hle
  · rw [min_eq_left hle]
    exact h.change i hi hl x
  · rw [min_eq_right hle]
    exact h'.change i hi hl x


end
end Critical.Shield.Spatial.Quartic
