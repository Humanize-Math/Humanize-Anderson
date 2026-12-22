import PaperAlignment.KineticActivated
import PaperAlignment.FormConsequences

/-! Weighted lists on a single schedule and the first-exit bad sets. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series Readout Shield.Alarm.OffBall Shield.Method ProbabilityTheory
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingScheduleUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}


variable {F : KineticMatrix} {x : Series v z} {κ α : ℝ} (h : F.det ≠ 0)

variable {M : ℝ} {Y : ℕ → Space Ω → ℕ → ℝ}

theorem selected_formdom {H₀ : ℝ} {hr : ∀ n, (v n).p.Origin W φ L B}
    {E : ℕ → Set (Space Ω)} {b : Schedule v} {d : Marks v (ticket H₀) J}
    (a : ProfileSelection hr b d Y E V) (hg : FixedLimit F v)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hv : ‖V‖ ≤ (1-κ)*sharpConstant (Fᵀ*F))
    (i : ℕ) : Domain hg.det a.operators.x a.sparse V κ i :=
  fixed_formdom (fun n => hr (a.ρ n))
    (b.timing.steps.comp a.mono.tendsto_atTop)
    (hg.sub a.mono) a.sparse b.pos b.small a.weighted a.matched hk hk' hv i

theorem fixed_schedule (b : Schedule v)
    (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (hg : FixedLimit F v)
    (hc : Changes v M b.a b.pos Y) (hm : Marks v M J) :
    ∃ d : Faults v M, ∀ ρ z V (h₀ : Shield.Alarm.Along b.target Y d.bad ρ z V)
      (hf : Focus hr ρ z) (x : Series (v ∘ ρ) z),
        Activated hg.det x (hf.sparse hl h₀.mono) V J := by
  obtain ⟨cf,hcf⟩ := hc.faults
  obtain ⟨mf,hmf⟩ := hm.faults
  obtain ⟨d,hd⟩ := cf.two mf
  refine ⟨d,?_⟩
  intro ρ z V h₀ hf x
  obtain ⟨hs,ht⟩ := hd ρ z h₀.avoid
  have hu := b.timing.steps.comp h₀.mono.tendsto_atTop
  have hp : Tendsto (fun n => (windows (v ∘ ρ) z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period (b := v ∘ ρ)
      (hl.comp h₀.mono.tendsto_atTop) (fun n => (hr (ρ n)).high)
  have hx := weighted_moved_cube (fun n => hr (ρ n)) hu (hg.sub h₀.mono)
    (hf.sparse hl h₀.mono) b.pos b.small (hcf ρ z h₀.mono hs x) (b.matching h₀ x)
  have hy := Series.mark_countable (fun n => hr (ρ n)) hu hp hm.pos hm.nonnegative hm.upper
      hm.probes (hmf ρ z h₀.mono ht x)

  exact activated (fun n => hr (ρ n)) (hf.sparse hl h₀.mono) (hg.sub h₀.mono)
    hx (fun _ => ⟨id,strictMono_id,hy⟩)

#print axioms fixed_schedule
#print axioms selected_formdom
end Critical.Modes.Anisotropic
