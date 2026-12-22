import Critical.JointScanFirstShift
import PaperAlignment.FormShortFirstCells

/-! Translation to the centered cell for the microscopic probe. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance thinSelection121Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ


open Scan Mass
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {p : Course (Space Ω) m}

variable {T α : ℝ} (hα : 0 < α)

theorem test_law_σ (h : v.p.Born W φ L B c) (hmv : MovingProbes m)
    (j : ℕ) (e g : Endpoint) (he : tsupport e.f ⊆ rareCenteredOpenCell (1/v.radius))
    (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/v.radius))
    (d : Scan.Probe_σ v.radius T)
    (hd : ∀ V, d.eval V = (Scan.weight e g)⁻¹ *
      Flux.pair (Scan.profile hα v j e he) (Scan.profile hα v j g hg) V) (t : ℝ) :
    (supply P).real {z | t < |(Scan.weight e g)⁻¹ * centered hα v j e.test g.test z|} =
      (supply P).real {z | t < |test_σ v d z|} := by
  let c := (Scan.weight e g)⁻¹
  let F := Scan.profile hα v j e he
  let G := Scan.profile hα v j g hg
  let T := torusTranslationIsometry v.site.z
  have hc : ∀ z, c * centered hα v j e.test g.test z =
        Scan.amount (supply P) c (T F) (T G) (first v) z := by
    intro z
    simp only [centered,Scan.amount,centeredKernelStatistic,sample_eq hα j e g he hg,mul_sub,integral_const_mul]
    rfl
  have hh : test_σ v d = Scan.amount (supply P) c F G (first v) := by
    simp only [test_σ,Scan.amount,hd]
    rfl
  change (supply P).real {z | t < |c * centered hα v j e.test g.test z|} = _
  simp only [hc,hh]
  exact shift h hmv c F G v.site.z t

end Critical.Shield.Alarm.OffBall.Source.Boot
