import PaperAlignment.SingleWaveLayer
import PaperAlignment.SingleWaveLift
import Critical.NodeReadout
import Critical.RollingFirst

/-! Part II, §19. The wave comparison uses the *same* mesh and initial
regularization.  Its stopping radius is the square of the mass radius.
Changing the comparison budget does not change the mesh. -/
noncomputable section
namespace Critical.Readout.LocalPlan
open PAM4D FixedMass MeasureTheory Modes Filter
set_option maxHeartbeats 590000

variable {c : ℝ} (d : LocalPlan c)

structure Wave : Prop where
  beta : d.s.β = d.s.b/1000000000

namespace Wave
variable {d} (h : Wave d)

def scheme : Schedule (2*c) where
  n := d.s.n
  b := d.s.b
  β := 2*d.s.β
  ι := d.s.ι
  positive := d.s.positive
  damping := by linarith only [d.s.damping,d.positive]
  intermediate := by linarith only [d.positive,h.beta]
  margin := by linarith only [d.s.margin,d.positive,d.s.intermediate,d.s.positive]

def rates : Rates h.scheme.budget where
  B := d.rates.B
  t := d.t
  η := d.rates.η
  nonneg := d.rates.nonneg
  lift := d.rates.lift
  returnMargin := by
    change 8*(2*d.s.β) < (d.s.b/10000)/2
    linarith only [d.positive,h.beta]
  order := by
    change 2*(2*d.s.β) < ((d.s.n:ℝ)-1)*d.s.ι
    linarith only [d.positive,d.order]

def activity : Activation h.rates where
  C := d.activity.C
  p := d.power
  K := 4*h.scheme.β+h.rates.η+1
  nonneg := d.activity.nonneg
  lower := d.activity.lower
  margin := by
    change d.rates.η + 10*d.s.ι < 2*d.s.β/10
    linarith only [d.positive,d.choice.lift]
  exception := lt_add_one _

theorem ceiling : h.activity.K ≤ 6 := by
  change 4*(2*d.s.β)+d.s.β/40+1 ≤ 6
  linarith only [h.beta,d.upper]

theorem square (j : ℕ) : h.scheme.d j = (d.s.d j)^2 := by
  change Real.exp (-(2*d.s.β)*scale j) = _
  rw [Schedule.d,sq,←Real.exp_add]
  congr 1
  ring

theorem radius : ∀ᶠ j in atTop, h.scheme.r j = d.s.r j := by
  filter_upwards [Readout.separated h.scheme.intermediate,Readout.separated d.s.intermediate] with j hj hk
  rw [Schedule.r,Schedule.d,if_pos hj,Schedule.r,Schedule.d,if_pos hk]
  rfl

end Wave
end Critical.Readout.LocalPlan
