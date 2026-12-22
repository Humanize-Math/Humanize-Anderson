import Critical.AlarmEndBottom

/-! Low-order data along the actual retained path. The covariance
remainder is kept separate from the mass and covariance costs. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance scaleLowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

structure Lower (r : v.Retained) : Prop where
  first : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.cost 0 x (Force.tensor (I := Fin 1) (law P : Measure (Space Ω)) (r.field j x) x) ≤
      Force.budget v.p.i.length * Force.small v.p.i.length^7
  second : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.cost 0 x (Force.tensor (I := Fin 2) (law P : Measure (Space Ω)) (r.field j x) x) ≤
      Force.budget v.p.i.length * (Force.small v.p.i.length^7/2)

def Remainder (r : v.Retained) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.cost 0 x (Force.residualPair (law P : Measure (Space Ω)) (r.field j x)
      x (r.profile j x)) ≤ Force.budget v.p.i.length *
      min (Force.small v.p.i.length^11 + Force.small v.p.i.length^7*Real.exp (-(x-r.logRadius 0)))
        (Force.small v.p.i.length^7/2)

end Critical.Shield.Alarm.Visit.Retained
