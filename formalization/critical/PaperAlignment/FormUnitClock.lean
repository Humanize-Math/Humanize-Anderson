import PaperAlignment.FormUnitRatio

/-! The limiting macroscopic clock is unchanged, and the previous radii are geometric. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance clockSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}

variable [ζ₀ : PrefixWidth]



variable {v : ℕ → Visit (supply P) (CourseRange W φ m L B)} {X : ℕ → Set (Space Ω)}
  {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)} {zero : Bool}


open Critical.Form.Units
variable {b : ThermalChoice W φ v H p X} {a : b.Spatial} {z : ℕ → ℕ → Ω}

namespace Ratio

variable (s : Ratio)

theorem geometric (b : ThermalChoice W φ v H p X) (d : ℕ) :
    s.η b (d+1) = Real.sqrt b.selected.operators.x.α /
      (Real.sqrt (1+q.setup.g)^d * s.c) := by
  have hx : Real.sqrt ((1+q.setup.g)^d) = Real.sqrt (1+q.setup.g)^d := by
    have hg := q.setup.ratio
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),← pow_mul,
      Nat.mul_comm, pow_mul,Real.sq_sqrt (by positivity)]
  rw [η,Series.depth,Series.scale,Real.sqrt_div b.selected.operators.x.pos.le,
    hx,← div_div]

theorem clock (b : ThermalChoice W φ v H p X) (a : b.Spatial) {ι : ℕ → ℕ}
    (hi : StrictMono ι) :
    Tendsto (fun n =>
      let w := b.records (a.ξ (ι n))
      Seed.elapsed w.p.i w.p.τ ((s.r n*w.radius)^2)) atTop (𝓝 (1+b.x-b.M)) := by
  let w n := b.records (a.ξ (ι n))
  have ht := (a.mono.comp hi).tendsto_atTop
  have hc := b.clock.relative_time.comp (b.selected.mono.tendsto_atTop.comp ht)
  have hl : Tendsto (fun n => (w n).p.i.length) atTop atTop :=
    b.selected.sparse.large.comp ht
  have hd := (s.limit.log s.pos.ne').div_atTop hl
  have he := hc.add hd
  rw [add_zero] at he
  refine he.congr' (.of_forall fun n => ?_)
  change Seed.elapsed (w n).p.i (w n).p.τ (w n).time + Real.log (s.r n)/(w n).p.i.length =
    Seed.elapsed (w n).p.i (w n).p.τ ((s.r n*(w n).radius)^2)
  have hp : 0 < (w n).p.τ := (w n).p.r.start ▸ (w n).p.r.pos 0
  have hr := (w n).radius_pos
  have hs := s.positive n
  rw [Seed.elapsed,Seed.elapsed,Real.sqrt_sq (by positivity : 0 ≤ s.r n*(w n).radius),
    mul_div_assoc,Real.log_mul hs.ne' (div_pos hr (Real.sqrt_pos.mpr hp)).ne',add_div,add_comm]
  rfl

end Ratio
end Critical.Shield.Alarm.Selection
