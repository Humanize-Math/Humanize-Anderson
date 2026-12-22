import PaperAlignment.PrefixThermalGains
import PaperAlignment.PrefixThermalMirror

/-! The covariance at the first contact is even as a relative profile. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance thinReflection1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

variable {r : Track v}


open Force Force.Mean Force.Mean.PairPath
variable {A R U T : ℝ}

theorem seed_even_σ (v : Visit (law P : Measure (Space Ω)) scope) (h : v.p.Origin W φ L B) :
    (full v).SeedEven_σ := by
  intro z
  have he : Segment.site coarseCovarianceOrder (-z) =
      Neg.neg ∘ Segment.site coarseCovarianceOrder z := by
    funext j
    unfold Segment.site
    simp only [Function.comp_apply]
    generalize coarseCovarianceOrder j = k
    refine Fin.cases ?_ (fun u => ?_) k
    · simp
    · simp
  unfold curve_σ
  rw [Function.comp_apply,Function.comp_apply,he]
  exact Boot.initial_tensor_even_σ (v:=v) h _

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
