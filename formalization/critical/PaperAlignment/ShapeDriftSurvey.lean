import PaperAlignment.ShapeDriftCloud

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDSurvey : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {κ H Q y R : ℝ} {k : ℕ}
open TwoLoop.Return.FinitePart (segment)
open Alarm.OffBall.Source
variable [StandardBorelSpace Ω] [Nonempty Ω]

open VaryMatrix Tangent
namespace Board
theorem shape_frozen_survey (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {H u c : ℝ} (hc : SegmentClipping W φ ψ H B) (hu : 0 ≤ u) (hp : 0 ≤ c)
    (hu' : 256*((u+1)+2) ≤ H) (hp' : 256*(c+11)+10 ≤ H)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∃ χ > 0, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Icc (0:ℝ) 1} {x : State} {τ M : ℝ}
      (d : Board (F.pinned r₀) (-A,x,0) A τ M), (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
      ∀ {k} (_hk : k ≤ Tangent.Radii.count A A τ),
        d.FrozenSurvey k f n u χ c
          (d.room.self_of_nhds.frozenCloud (level (F.pinned r₀) A τ k) n (f+2+2*(4*n))) := by
  filter_upwards [segment_tests_cloud W φ ψ m hb hf hc (by positivity) hp' hT hh hδ hβ] with R hr
  intro J
  obtain ⟨χ,hχ,n,hn,h⟩ := hr (2*J)
  refine ⟨χ,hχ,n,hn,fun f => ?_⟩
  let V := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [h (f+2+2*(4*n)),eventually_ge_atTop (20*V/β)] with A hA h₃ F rₛ x τ M d hx hv k hk
  let s := F.pinned rₛ
  let g := d.room.self_of_nhds
  have hw : -(-A,x,(0:State)).1 = A := neg_neg A
  have hg : Trajectory.Body.Safe β (2*J) A x := by simpa only [neg_neg] using hx.2.2
  have ht := hA rₛ.property g hw hg hv (d.level_open hk).le
    ((s.scheduled d.fit d.small hk).arc.1.trans (d.radius_upper hk))
  have hV : V ≤ β*A/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm V,mul_comm β]
    exact (div_le_iff₀ q.beta).mp h₃
  refine ⟨?_,g.frozenCloud_meas _ _ _,?_,fun _ hn => of_not_not hn,?_⟩
  · intro l hl i
    have ha := g.frozen_active (y:=Real.log (Tangent.Radii.radius A A τ k))
      hw hg hV ht.1 (d.level_open hk).le l hl i
    exact ha.trans (Real.exp_le_exp.mpr (by linarith only [s.pos,d.radius_upper hk]))
  · exact ht.2.trans_eq (by congr 1; ring)
  · exact g.frozen_cells hw hg hχ hu' (by positivity) ht.1 (d.level_open hk).le

end Board
end Gauge
end Critical.Shield.Method.Vary
end
