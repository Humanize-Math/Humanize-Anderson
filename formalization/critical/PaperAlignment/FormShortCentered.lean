import Critical.JointScanCentered
import PaperAlignment.FormShortProbe

/-! Transfer the two-end statistic by the actual translation of the response. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance thinSelection91Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

variable {α T : ℝ} (ha : 0 < α)

theorem comparison_law_σ (h : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (a : Base v) (j : ℕ) (hj : a.p ≤ v.j-j)
    (e g : Endpoint) (he : tsupport e.f ⊆ rareCenteredOpenCell (1/v.radius))
    (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/v.radius))
    (d : Probe_σ v.radius T)
    (hd : ∀ V, d.eval V = (weight e g)⁻¹ *
      Flux.pair (profile ha v j e he) (profile ha v j g hg) V) (t : ℝ) :
    (supply P).real {z | t < |(weight e g)⁻¹ * comparison ha a j e.test g.test z|} =
      (supply P).real {z | t < |gain_σ a j d z|} := by
  let c := (weight e g)⁻¹
  let F := profile ha v j e he
  let G := profile ha v j g hg
  let T := torusTranslationIsometry v.site.z
  have hc : ∀ V z,
      c * centeredKernelStatistic (supply P) (sample ha v j e.test g.test V) z =
        amount (supply P) c (T F) (T G) V z := by
    intro V z
    simp only [amount,centeredKernelStatistic,sample_eq ha j e g he hg,mul_sub,integral_const_mul]
    rfl
  have hh : ∀ V z, centeredKernelStatistic (supply P) (fun u => d.eval (V u)) z =
      amount (supply P) c F G V z := by
    intro V z
    simp only [centeredKernelStatistic,amount,hd]
    rfl
  have h₀ : v.j-j ≤ (full v).k := Nat.sub_le _ _
  have hx : top v j ∈ Icc ((full v).logRadius (v.j-j)) ((full v).logRadius (v.j-j+1)) :=
    right_mem_Icc.mpr ((full v).ordered _ h₀)
  have heq := coupled_law (full v) h hmv hj h₀ a.inside hx c F G v.site.z t
  dsimp only at heq
  rw [top_field h.regular] at heq
  change (supply P).real {z | t < |c * comparison ha a j e.test g.test z|} = _
  simp only [comparison,gain_σ,reading_σ,mul_sub,hc,hh]
  exact heq

end Critical.Shield.Alarm.OffBall.Source.Scan
